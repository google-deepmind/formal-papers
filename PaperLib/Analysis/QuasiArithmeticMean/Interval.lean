module

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Order.IntermediateValue

/-!
# General-Interval Quasi-Arithmetic Means

This module develops Kolmogorov–Nagumo quasi-arithmetic means on arbitrary convex real intervals
`I ⊆ ℝ` via `Real.invOnSet`, together with explicit counterexample and sharpness witnesses:

1. **General-Interval Quasi-Arithmetic Means**: `MeasureTheory.quasiArithmeticMeanOn g I f μ`
   evaluates `Real.invOnSet g I` at `(μ.real Set.univ)⁻¹ * ∫ x, g (f x) ∂μ`. We establish
   `μ`-a.e. and generator-restriction congruence, mapping `g` back to the normalized integral,
   internality (`quasiArithmeticMeanOn_mem_of_mem_ae`), `μ`-a.e. upper and lower bounds,
   constancy/idempotency, monotonicity, and affine invariance under `t ↦ α * g t + β` (`α ≠ 0`).
2. **Concrete Benchmark and Sharpness Witnesses**:
   - `MeasureTheory.arctan_not_homogeneous_witness`: on `Bool` with uniform probability measure,
     `quasiArithmeticMeanOn Real.arctan (Set.Ioi 0)` fails positive homogeneity at scale `2` on
     `(1 / 2, 1)`, while `u ↦ Real.arctan u⁻¹` is strictly convex on `(0, ∞)`.
   - `MeasureTheory.rpow_neg_two_lt_harmonic_witness`: for `g(t) = t ^ (-2 : ℝ)`,
     `u ↦ g u⁻¹` is strictly convex on `(0, ∞)`, and on `Bool` with uniform probability measure
     and `f = (1, 2)`, `quasiArithmeticMeanOn g (Set.Ioi 0) f μ` is strictly less than the
     harmonic mean `quasiArithmeticMeanOn (fun t ↦ t⁻¹) (Set.Ioi 0) f μ`.

## Main declarations

* General-interval quasi-arithmetic means: `MeasureTheory.quasiArithmeticMeanOn`,
  `MeasureTheory.quasiArithmeticMeanOn_def`, `MeasureTheory.quasiArithmeticMeanOn_congr_ae`,
  `MeasureTheory.quasiArithmeticMeanOn_congr_gen`, `MeasureTheory.map_quasiArithmeticMeanOn`,
  `MeasureTheory.quasiArithmeticMeanOn_mem_of_mem_ae`,
  `MeasureTheory.le_quasiArithmeticMeanOn_of_ae_le`,
  `MeasureTheory.quasiArithmeticMeanOn_le_of_ae_le`, `MeasureTheory.quasiArithmeticMeanOn_const`,
  `MeasureTheory.quasiArithmeticMeanOn_eq_of_ae_eq_const`,
  `MeasureTheory.quasiArithmeticMeanOn_mono`, `MeasureTheory.quasiArithmeticMeanOn_affine`.
* Concrete witnesses: `MeasureTheory.arctan_not_homogeneous_witness`,
  `MeasureTheory.rpow_neg_two_lt_harmonic_witness`.

## References

* Daniel Lazarev, *A Structural Characterization of Entropy Functionals*, arXiv:2608.13917
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Private Measure and Witness Helpers -/

section InternalHelpers

private lemma qam_measureReal_univ_ne_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [NeZero μ] [IsFiniteMeasure μ] : μ.real Set.univ ≠ 0 :=
  ENNReal.toReal_ne_zero.mpr ⟨NeZero.ne _, measure_ne_top μ _⟩

private lemma qam_bool_uniform_neZero :
    NeZero ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool)) := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 0 := by rw [h]; rfl
  rw [smul_apply, Measure.count_univ] at h1
  norm_num at h1

private lemma qam_bool_uniform_isFiniteMeasure :
    IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool)) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.count_univ]
  exact ENNReal.mul_lt_top (by simp) (by simp)

private lemma qam_bool_uniform_integral_div (h : Bool → ℝ) :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
    (μ.real Set.univ)⁻¹ * ∫ b, h b ∂μ = (h true + h false) / 2 := by
  intro μ
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [measureReal_def, smul_apply, Measure.count_univ]
    norm_num
  have h_int : ∫ b, h b ∂μ = (1 / 2 : ℝ) * (h true + h false) := by
    rw [integral_smul_measure, integral_count, Fintype.sum_bool, smul_eq_mul]
    norm_num
  rw [hμ_univ, inv_one, one_mul, h_int]
  ring

end InternalHelpers

/-! ### 1. General-Interval Quasi-Arithmetic Means -/

/-- The Kolmogorov–Nagumo quasi-arithmetic mean `g⁻¹ ((μ.real Set.univ)⁻¹ * ∫ x, g (f x) ∂μ)`
with generator `g` on an interval `I ⊆ ℝ`, defined via `Real.invOnSet g I`. -/
noncomputable def quasiArithmeticMeanOn {α : Type*} [MeasurableSpace α]
    (g : ℝ → ℝ) (I : Set ℝ) (f : α → ℝ) (μ : Measure α) : ℝ :=
  Real.invOnSet g I ((μ.real Set.univ)⁻¹ * ∫ x, g (f x) ∂μ)

/-- Definitional expansion of `MeasureTheory.quasiArithmeticMeanOn`. -/
theorem quasiArithmeticMeanOn_def {α : Type*} [MeasurableSpace α]
    (g : ℝ → ℝ) (I : Set ℝ) (f : α → ℝ) (μ : Measure α) :
    quasiArithmeticMeanOn g I f μ =
      Real.invOnSet g I ((μ.real Set.univ)⁻¹ * ∫ x, g (f x) ∂μ) :=
  rfl

/-- `quasiArithmeticMeanOn` respects `μ`-a.e. equality of functions. -/
theorem quasiArithmeticMeanOn_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℝ → ℝ} {I : Set ℝ} {f₁ f₂ : α → ℝ} (h : f₁ =ᵐ[μ] f₂) :
    quasiArithmeticMeanOn g I f₁ μ = quasiArithmeticMeanOn g I f₂ μ := by
  simp only [quasiArithmeticMeanOn_def]
  rw [integral_congr_ae (h.mono fun _ hx ↦ by rw [hx])]

/-- `quasiArithmeticMeanOn` depends only on the values of the generator `g` on `I` whenever
`f x ∈ I` `μ`-a.e. -/
theorem quasiArithmeticMeanOn_congr_gen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ : ℝ → ℝ} {I : Set ℝ} (hg : Set.EqOn g₁ g₂ I) {f : α → ℝ}
    (hf : ∀ᵐ x ∂μ, f x ∈ I) :
    quasiArithmeticMeanOn g₁ I f μ = quasiArithmeticMeanOn g₂ I f μ := by
  simp only [quasiArithmeticMeanOn_def]
  rw [Real.invOnSet_congr hg, integral_congr_ae (hf.mono fun _ hx ↦ hg hx)]

/-- Applying the generator `g` to `quasiArithmeticMeanOn g I f μ` recovers the normalized
integral `(μ.real Set.univ)⁻¹ * ∫ x, g (f x) ∂μ`. -/
theorem map_quasiArithmeticMeanOn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] [IsFiniteMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g I)
    {f : α → ℝ} (hf_mem : ∀ᵐ x ∂μ, f x ∈ I)
    (hgf_int : Integrable (fun x ↦ g (f x)) μ) :
    g (quasiArithmeticMeanOn g I f μ) = (μ.real Set.univ)⁻¹ * ∫ x, g (f x) ∂μ := by
  rw [quasiArithmeticMeanOn_def]
  exact Real.apply_invOnSet_of_mem_image
    (integral_div_measure_mem_image hI hg_cont hf_mem hgf_int)

/-- Internality of `quasiArithmeticMeanOn`: if `f` takes values `μ`-a.e. in a convex set `I ⊆ ℝ`
and `g` is continuous on `I` with `g ∘ f` integrable, then `quasiArithmeticMeanOn g I f μ ∈ I`. -/
theorem quasiArithmeticMeanOn_mem_of_mem_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] [IsFiniteMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g I)
    {f : α → ℝ} (hf_mem : ∀ᵐ x ∂μ, f x ∈ I)
    (hgf_int : Integrable (fun x ↦ g (f x)) μ) :
    quasiArithmeticMeanOn g I f μ ∈ I := by
  rw [quasiArithmeticMeanOn_def]
  exact Real.invOnSet_mem_of_mem_image
    (integral_div_measure_mem_image hI hg_cont hf_mem hgf_int)

/-- The quasi-arithmetic mean of a constant `c ∈ I` with respect to a nonzero finite measure
equals `c` whenever the generator is strictly monotone or strictly antitone on `I`. -/
@[simp]
theorem quasiArithmeticMeanOn_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] [IsFiniteMeasure μ] {g : ℝ → ℝ} {I : Set ℝ}
    (hg : StrictMonoOn g I ∨ StrictAntiOn g I)
    {c : ℝ} (hc : c ∈ I) :
    quasiArithmeticMeanOn g I (fun _ ↦ c) μ = c := by
  have hg_inj : Set.InjOn g I := hg.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  have hμ : μ.real Set.univ ≠ 0 := qam_measureReal_univ_ne_zero μ
  rw [quasiArithmeticMeanOn_def, integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hμ,
    one_mul]
  exact Real.invOnSet_apply_of_injOn hg_inj hc

/-- Idempotency of `quasiArithmeticMeanOn` for `μ`-a.e. constant functions. -/
theorem quasiArithmeticMeanOn_eq_of_ae_eq_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] [IsFiniteMeasure μ] {g : ℝ → ℝ} {I : Set ℝ}
    (hg : StrictMonoOn g I ∨ StrictAntiOn g I)
    {f : α → ℝ} {c : ℝ} (hc : c ∈ I) (hfc : f =ᵐ[μ] fun _ ↦ c) :
    quasiArithmeticMeanOn g I f μ = c := by
  rw [quasiArithmeticMeanOn_congr_ae hfc, quasiArithmeticMeanOn_const hg hc]

/-- Monotonicity of quasi-arithmetic means: if `f₁` and `f₂` take values `μ`-a.e. in a convex set
`I ⊆ ℝ` with `f₁ ≤ᵐ[μ] f₂`, then `quasiArithmeticMeanOn g I f₁ μ ≤ quasiArithmeticMeanOn g I f₂ μ`
for any continuous, strictly monotone or strictly antitone generator `g` on `I`. -/
theorem quasiArithmeticMeanOn_mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] [IsFiniteMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g I) (hg_mono : StrictMonoOn g I ∨ StrictAntiOn g I)
    {f₁ f₂ : α → ℝ} (hf₁_mem : ∀ᵐ x ∂μ, f₁ x ∈ I) (hf₂_mem : ∀ᵐ x ∂μ, f₂ x ∈ I)
    (hle : f₁ ≤ᵐ[μ] f₂)
    (hgf₁_int : Integrable (fun x ↦ g (f₁ x)) μ)
    (hgf₂_int : Integrable (fun x ↦ g (f₂ x)) μ) :
    quasiArithmeticMeanOn g I f₁ μ ≤ quasiArithmeticMeanOn g I f₂ μ := by
  have hy₁ : (μ.real Set.univ)⁻¹ * ∫ x, g (f₁ x) ∂μ ∈ g '' I :=
    integral_div_measure_mem_image hI hg_cont hf₁_mem hgf₁_int
  have hy₂ : (μ.real Set.univ)⁻¹ * ∫ x, g (f₂ x) ∂μ ∈ g '' I :=
    integral_div_measure_mem_image hI hg_cont hf₂_mem hgf₂_int
  have hμ_nn : 0 ≤ (μ.real Set.univ)⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  rw [quasiArithmeticMeanOn_def, quasiArithmeticMeanOn_def]
  rcases hg_mono with hg | hg
  · have h_int_le : (μ.real Set.univ)⁻¹ * ∫ x, g (f₁ x) ∂μ ≤
        (μ.real Set.univ)⁻¹ * ∫ x, g (f₂ x) ∂μ := by
      refine mul_le_mul_of_nonneg_left (integral_mono_ae hgf₁_int hgf₂_int ?_) hμ_nn
      filter_upwards [hf₁_mem, hf₂_mem, hle] with x hx₁ hx₂ hle'
      exact hg.monotoneOn hx₁ hx₂ hle'
    exact (Real.strictMonoOn_invOnSet hg).monotoneOn hy₁ hy₂ h_int_le
  · have h_int_le : (μ.real Set.univ)⁻¹ * ∫ x, g (f₂ x) ∂μ ≤
        (μ.real Set.univ)⁻¹ * ∫ x, g (f₁ x) ∂μ := by
      refine mul_le_mul_of_nonneg_left (integral_mono_ae hgf₂_int hgf₁_int ?_) hμ_nn
      filter_upwards [hf₁_mem, hf₂_mem, hle] with x hx₁ hx₂ hle'
      exact hg.antitoneOn hx₁ hx₂ hle'
    exact (Real.strictAntiOn_invOnSet hg).antitoneOn hy₂ hy₁ h_int_le

/-- Upper bound for `quasiArithmeticMeanOn`: if `b ∈ I` and `f x ≤ b` `μ`-a.e., then
`quasiArithmeticMeanOn g I f μ ≤ b`. -/
theorem quasiArithmeticMeanOn_le_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] [IsFiniteMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g I) (hg_mono : StrictMonoOn g I ∨ StrictAntiOn g I)
    {f : α → ℝ} (hf_mem : ∀ᵐ x ∂μ, f x ∈ I)
    (hgf_int : Integrable (fun x ↦ g (f x)) μ)
    {b : ℝ} (hb : b ∈ I) (hle : ∀ᵐ x ∂μ, f x ≤ b) :
    quasiArithmeticMeanOn g I f μ ≤ b := by
  have hle_mean := quasiArithmeticMeanOn_mono hI hg_cont hg_mono hf_mem
    (Eventually.of_forall fun _ ↦ hb) hle hgf_int (integrable_const (g b))
  rwa [quasiArithmeticMeanOn_const hg_mono hb] at hle_mean

/-- Lower bound for `quasiArithmeticMeanOn`: if `a ∈ I` and `a ≤ f x` `μ`-a.e., then
`a ≤ quasiArithmeticMeanOn g I f μ`. -/
theorem le_quasiArithmeticMeanOn_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] [IsFiniteMeasure μ] {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g I) (hg_mono : StrictMonoOn g I ∨ StrictAntiOn g I)
    {f : α → ℝ} (hf_mem : ∀ᵐ x ∂μ, f x ∈ I)
    (hgf_int : Integrable (fun x ↦ g (f x)) μ)
    {a : ℝ} (ha : a ∈ I) (hle : ∀ᵐ x ∂μ, a ≤ f x) :
    a ≤ quasiArithmeticMeanOn g I f μ := by
  have hle_mean := quasiArithmeticMeanOn_mono hI hg_cont hg_mono
    (Eventually.of_forall fun _ ↦ ha) hf_mem hle (integrable_const (g a)) hgf_int
  rwa [quasiArithmeticMeanOn_const hg_mono ha] at hle_mean

/-- Affine invariance of quasi-arithmetic means: replacing `g` by `t ↦ α * g t + β` with `α ≠ 0`
leaves `quasiArithmeticMeanOn` unchanged. -/
theorem quasiArithmeticMeanOn_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NeZero μ] [IsFiniteMeasure μ] {g : ℝ → ℝ} {I : Set ℝ}
    (hg_mono : StrictMonoOn g I ∨ StrictAntiOn g I)
    {α β : ℝ} (hα : α ≠ 0) {f : Ω → ℝ}
    (hgf_int : Integrable (fun x ↦ g (f x)) μ) :
    quasiArithmeticMeanOn (fun t ↦ α * g t + β) I f μ =
      quasiArithmeticMeanOn g I f μ := by
  have hμ : μ.real Set.univ ≠ 0 := qam_measureReal_univ_ne_zero μ
  have h_int : ∫ x, (α * g (f x) + β) ∂μ = α * ∫ x, g (f x) ∂μ + μ.real Set.univ * β := by
    rw [integral_add (hgf_int.const_mul α) (integrable_const β), integral_const_mul,
      integral_const, smul_eq_mul]
  set y : ℝ := (μ.real Set.univ)⁻¹ * ∫ x, g (f x) ∂μ
  have hy_aff : (μ.real Set.univ)⁻¹ * ∫ x, (α * g (f x) + β) ∂μ = α * y + β := by
    rw [h_int, mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
    dsimp [y]
    ring
  rw [quasiArithmeticMeanOn_def, quasiArithmeticMeanOn_def, hy_aff]
  let g₁ : ℝ → ℝ := fun t ↦ α * g t + β
  have hg_inj : Set.InjOn g I := hg_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  have hg₁_inj : Set.InjOn g₁ I := fun x hx y' hy' hxy ↦
    hg_inj hx hy' (mul_left_cancel₀ hα (add_right_cancel hxy))
  classical
  by_cases hy_img : y ∈ g '' I
  · obtain ⟨x, hx, hxy⟩ := hy_img
    have hy_def : (μ.real Set.univ)⁻¹ * ∫ z, g (f z) ∂μ = g x := hxy.symm
    have hgx : g₁ x = α * y + β := by simp [g₁, hxy]
    rw [← hgx, hy_def, Real.invOnSet_apply_of_injOn hg₁_inj hx,
      Real.invOnSet_apply_of_injOn hg_inj hx]
  · have hy₁_img : α * y + β ∉ g₁ '' I := by
      rintro ⟨x, hx, hxy⟩
      exact hy_img ⟨x, hx, mul_left_cancel₀ hα (add_right_cancel hxy)⟩
    have h1 : ¬ ∃ x ∈ I, g₁ x = α * y + β := fun h ↦ hy₁_img h
    have h2 : ¬ ∃ x ∈ I, g x = y := fun h ↦ hy_img h
    rw [Real.invOnSet_def, Real.invOnSet_def, Function.invFunOn_neg h1, Function.invFunOn_neg h2]

/-! ### 2. Concrete Benchmark and Sharpness Witnesses -/

/-- Witness that the `Real.arctan` quasi-arithmetic mean on `(0, ∞)` is not positively
homogeneous of degree `1`, even though `u ↦ Real.arctan u⁻¹` is strictly convex on `(0, ∞)`
(so it universally dominates the harmonic mean). On `Bool` with uniform probability measure
`(1 / 2 : ℝ≥0∞) • Measure.count`, scaling `f = (1 / 2, 1)` by `2` yields
`M_arctan(2 * f, μ) ≠ 2 * M_arctan(f, μ)`. -/
theorem arctan_not_homogeneous_witness :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
    quasiArithmeticMeanOn Real.arctan (Set.Ioi 0)
      (fun b ↦ 2 * if b then (1 / 2 : ℝ) else 1) μ ≠
      2 * quasiArithmeticMeanOn Real.arctan (Set.Ioi 0)
        (fun b ↦ if b then (1 / 2 : ℝ) else 1) μ ∧
      StrictConvexOn ℝ (Set.Ioi 0) (fun u ↦ Real.arctan u⁻¹) := by
  intro μ
  have hμ_ne : NeZero μ := qam_bool_uniform_neZero
  have hμ_fin : IsFiniteMeasure μ := qam_bool_uniform_isFiniteMeasure
  refine ⟨?_, ?_⟩
  · let f₁ : Bool → ℝ := fun b ↦ if b then (1 / 2 : ℝ) else 1
    let f₂ : Bool → ℝ := fun b ↦ 2 * if b then (1 / 2 : ℝ) else 1
    set m₁ := quasiArithmeticMeanOn Real.arctan (Set.Ioi 0) f₁ μ
    set m₂ := quasiArithmeticMeanOn Real.arctan (Set.Ioi 0) f₂ μ
    intro hm_eq
    change m₂ = 2 * m₁ at hm_eq
    have hf₁_mem : ∀ᵐ b ∂μ, f₁ b ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun b ↦ by cases b <;> norm_num [f₁]
    have hf₂_mem : ∀ᵐ b ∂μ, f₂ b ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun b ↦ by cases b <;> norm_num [f₂]
    have hm₁_mem : m₁ ∈ Set.Ioi (0 : ℝ) :=
      quasiArithmeticMeanOn_mem_of_mem_ae (convex_Ioi 0) Real.continuous_arctan.continuousOn
        hf₁_mem Integrable.of_finite
    have hm₂_mem : m₂ ∈ Set.Ioi (0 : ℝ) :=
      quasiArithmeticMeanOn_mem_of_mem_ae (convex_Ioi 0) Real.continuous_arctan.continuousOn
        hf₂_mem Integrable.of_finite
    have harctan_m₁ : Real.arctan m₁ = (Real.arctan (1 / 2) + Real.arctan 1) / 2 := by
      have hmap := map_quasiArithmeticMeanOn (convex_Ioi 0) Real.continuous_arctan.continuousOn
        hf₁_mem Integrable.of_finite
      rw [qam_bool_uniform_integral_div] at hmap
      simpa [m₁, f₁] using hmap
    have harctan_m₂ : Real.arctan m₂ = (Real.arctan 1 + Real.arctan 2) / 2 := by
      have hmap := map_quasiArithmeticMeanOn (convex_Ioi 0) Real.continuous_arctan.continuousOn
        hf₂_mem Integrable.of_finite
      rw [qam_bool_uniform_integral_div] at hmap
      have htrue : f₂ true = 1 := by norm_num [f₂]
      have hfalse : f₂ false = 2 := by norm_num [f₂]
      simpa [m₂, htrue, hfalse] using hmap
    have hm₁_lt_one : m₁ < 1 := by
      rw [← Real.arctan_lt_arctan_iff, harctan_m₁]
      have h_lt : Real.arctan (1 / 2) < Real.arctan 1 :=
        Real.arctan_strictMono (by norm_num)
      linarith
    have hm₂_gt_one : 1 < m₂ := by
      rw [← Real.arctan_lt_arctan_iff, harctan_m₂]
      have h_lt : Real.arctan 1 < Real.arctan 2 :=
        Real.arctan_strictMono (by norm_num)
      linarith
    have h_two_m₁ : Real.arctan (2 * m₁ / (1 - m₁ ^ 2)) = Real.arctan 3 := by
      have h1 : 2 * Real.arctan m₁ = Real.arctan (2 * m₁ / (1 - m₁ ^ 2)) :=
        Real.two_mul_arctan (by linarith [hm₁_mem.out]) hm₁_lt_one
      have h2 : Real.arctan (1 / 2) + Real.arctan 1 = Real.arctan 3 := by
        rw [Real.arctan_add (by norm_num : (1 / 2 : ℝ) * 1 < 1)]
        norm_num
      linarith
    have h_eq1 : 3 * m₁ ^ 2 + 2 * m₁ - 3 = 0 := by
      have hfrac := Real.arctan_injective h_two_m₁
      have hden : 1 - m₁ ^ 2 ≠ 0 := by nlinarith [hm₁_mem.out, hm₁_lt_one]
      rw [div_eq_iff hden] at hfrac
      linarith
    have h_two_m₂ : Real.arctan (2 * m₂ / (1 - m₂ ^ 2)) = Real.arctan (-3) := by
      have h1 : 2 * Real.arctan m₂ = Real.arctan (2 * m₂ / (1 - m₂ ^ 2)) + Real.pi :=
        Real.two_mul_arctan_add_pi hm₂_gt_one
      have h2 : Real.arctan 1 + Real.arctan 2 = Real.arctan (-3) + Real.pi := by
        rw [Real.arctan_add_eq_add_pi (by norm_num : (1 : ℝ) < 1 * 2) zero_lt_one]
        norm_num
      linarith
    have h_eq2 : 3 * m₂ ^ 2 - 2 * m₂ - 3 = 0 := by
      have hfrac := Real.arctan_injective h_two_m₂
      have hden : 1 - m₂ ^ 2 ≠ 0 := by nlinarith [hm₂_gt_one]
      rw [div_eq_iff hden] at hfrac
      linarith
    rw [hm_eq] at h_eq2
    have hm₁_val : m₁ = 3 / 4 := by linarith
    rw [hm₁_val] at h_eq1
    norm_num at h_eq1
  · have h_cont : ContinuousOn (fun u : ℝ ↦ Real.arctan u⁻¹) (Set.Ioi 0) :=
      Real.continuous_arctan.comp_continuousOn (continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx)
    have h_deriv : ∀ x ∈ interior (Set.Ioi (0 : ℝ)),
        deriv (fun u : ℝ ↦ Real.arctan u⁻¹) x = -(1 + x ^ 2)⁻¹ := by
      intro x hx
      rw [interior_Ioi] at hx
      have h_ev : (fun u : ℝ ↦ Real.arctan u⁻¹) =ᶠ[𝓝 x] fun u : ℝ ↦ Real.pi / 2 - Real.arctan u :=
        eventually_of_mem (Ioi_mem_nhds hx.out) fun u hu ↦ Real.arctan_inv_of_pos hu
      have hd : HasDerivAt (fun u : ℝ ↦ Real.pi / 2 - Real.arctan u) (-(1 + x ^ 2)⁻¹) x := by
        convert (Real.hasDerivAt_arctan x).const_sub (Real.pi / 2) using 1
        ring
      exact (hd.congr_of_eventuallyEq h_ev).deriv
    have h_mono :
        StrictMonoOn (deriv (fun u : ℝ ↦ Real.arctan u⁻¹)) (interior (Set.Ioi (0 : ℝ))) := by
      intro x hx y hy hxy
      rw [h_deriv x hx, h_deriv y hy]
      rw [interior_Ioi] at hx hy
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hlt : 1 + x ^ 2 < 1 + y ^ 2 := by nlinarith [hx.out, hy.out]
      exact neg_lt_neg (inv_strictAnti₀ hpos hlt)
    exact h_mono.strictConvexOn_of_deriv (convex_Ioi 0) h_cont

/-- Witness that harmonic-mean domination fails when `u ↦ g u⁻¹` is strictly convex rather than
concave for a decreasing generator: for `g(t) = t ^ (-2 : ℝ)`, `u ↦ g u⁻¹` is strictly convex on
`(0, ∞)`, and on `Bool` with uniform probability measure and `f = (1, 2)`,
`quasiArithmeticMeanOn g (Set.Ioi 0) f μ < quasiArithmeticMeanOn (fun t ↦ t⁻¹) (Set.Ioi 0) f μ`. -/
theorem rpow_neg_two_lt_harmonic_witness :
    let g : ℝ → ℝ := fun t ↦ t ^ (-2 : ℝ)
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
    let f : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else 2
    StrictConvexOn ℝ (Set.Ioi 0) (fun u ↦ g u⁻¹) ∧
      quasiArithmeticMeanOn g (Set.Ioi 0) f μ <
        quasiArithmeticMeanOn (fun t ↦ t⁻¹) (Set.Ioi 0) f μ := by
  intro g μ f
  have hμ_ne : NeZero μ := qam_bool_uniform_neZero
  have hμ_fin : IsFiniteMeasure μ := qam_bool_uniform_isFiniteMeasure
  refine ⟨?_, ?_⟩
  · have h_sq : StrictConvexOn ℝ (Set.Ioi 0) (fun u : ℝ ↦ u ^ (2 : ℝ)) :=
      StrictConvexOn.subset (strictConvexOn_rpow (by norm_num : (1 : ℝ) < 2))
        Set.Ioi_subset_Ici_self (convex_Ioi 0)
    refine StrictConvexOn.congr h_sq ?_
    intro u hu
    change u ^ (2 : ℝ) = (u⁻¹) ^ (-2 : ℝ)
    rw [Real.inv_rpow hu.out.le, ← Real.rpow_neg hu.out.le, neg_neg]
  · have hg_cont : ContinuousOn g (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi 0) :=
      continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx
    have hf_mem : ∀ᵐ b ∂μ, f b ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun b ↦ by cases b <;> norm_num [f]
    set m₁ := quasiArithmeticMeanOn g (Set.Ioi 0) f μ
    set m₂ := quasiArithmeticMeanOn (fun t ↦ t⁻¹) (Set.Ioi 0) f μ
    have hm₁_mem : m₁ ∈ Set.Ioi (0 : ℝ) :=
      quasiArithmeticMeanOn_mem_of_mem_ae (convex_Ioi 0) hg_cont hf_mem Integrable.of_finite
    have hm₂_mem : m₂ ∈ Set.Ioi (0 : ℝ) :=
      quasiArithmeticMeanOn_mem_of_mem_ae (convex_Ioi 0) hinv_cont hf_mem
        Integrable.of_finite
    have hm₁_pow : m₁ ^ (-2 : ℝ) = 5 / 8 := by
      have hmap := map_quasiArithmeticMeanOn (convex_Ioi 0) hg_cont hf_mem
        Integrable.of_finite
      rw [qam_bool_uniform_integral_div] at hmap
      have htrue : g (f true) = 1 := by norm_num [g, f]
      have hfalse : g (f false) = 1 / 4 := by norm_num [g, f]
      rw [htrue, hfalse] at hmap
      linarith
    have hm₁_sq : m₁ ^ 2 = 8 / 5 := by
      have h_eq : m₁ ^ (-2 : ℝ) = (m₁ ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm₁_mem.out.le,
          Real.rpow_natCast]
      rw [h_eq] at hm₁_pow
      have h_inv := congrArg Inv.inv hm₁_pow
      rw [inv_inv] at h_inv
      linarith
    have hm₂_val : m₂ = 4 / 3 := by
      have hmap := map_quasiArithmeticMeanOn (convex_Ioi 0) hinv_cont hf_mem
        Integrable.of_finite
      rw [qam_bool_uniform_integral_div] at hmap
      have htrue : (f true)⁻¹ = 1 := by norm_num [f]
      have hfalse : (f false)⁻¹ = 1 / 2 := by norm_num [f]
      rw [htrue, hfalse] at hmap
      have h_inv := congrArg Inv.inv hmap
      rw [inv_inv] at h_inv
      linarith
    nlinarith [hm₁_mem.out, hm₂_mem.out]

end MeasureTheory
