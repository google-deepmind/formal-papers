module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Quantitative Ingham Inequality: Frequency Separation, Canonical Core, and Kernels
Canonical core for Ingham's (1936) nonharmonic trigonometric inequalities under standard Lean
axioms: `Fourier.freqGap`, `Fourier.IsUniformlySeparated`, `Fourier.inghamLowerConst`,
`Fourier.inghamUpperConst`, `Fourier.inghamIntervalLowerConst`, `Fourier.inghamIntervalUpperConst`,
`Fourier.inghamExpSum`, the arbitrary-interval core (`Fourier.ingham_lower_bound_finset`,
`Fourier.ingham_upper_bound_finset`, `Fourier.ingham_bounds_finset`), `Fourier.tentKernel`,
`Fourier.ingham_upper_bound`, `Fourier.inghamCosWindow`, and `Fourier.inghamPsi`.

## References
* Diana Carbajal, José Luis Romero, *Model agnostic signal encoding by leaky integrate and fire,
  performance and uncertainty*, arXiv:2412.12994 (2024) (source licensed under CC BY 4.0). -/

public section
noncomputable section
open Complex MeasureTheory Real Set Filter Finset
open scoped FourierTransform ComplexConjugate ENNReal InnerProductSpace Topology

namespace Fourier

/-! ### 1. Uniform Frequency Separation -/

section Separation

/-- Uniform pairwise frequency gap `⨅ i, ⨅ j, ⨅ (_ : i ≠ j), ENNReal.ofReal |μ i - μ j|`. -/
@[expose] def freqGap {ι : Type*} (μ : ι → ℝ) : ℝ≥0∞ :=
  ⨅ (i : ι) (j : ι) (_ : i ≠ j), ENNReal.ofReal |μ i - μ j|

/-- Definitional equation for `Fourier.freqGap`. -/
theorem freqGap_def {ι : Type*} (μ : ι → ℝ) :
    freqGap μ = ⨅ (i : ι) (j : ι) (_ : i ≠ j), ENNReal.ofReal |μ i - μ j| := rfl

/-- Pointwise bound `freqGap μ ≤ ENNReal.ofReal |μ i - μ j|` for distinct indices `i ≠ j`. -/
theorem freqGap_le_of_ne {ι : Type*} {μ : ι → ℝ} {i j : ι} (hij : i ≠ j) :
    freqGap μ ≤ ENNReal.ofReal |μ i - μ j| := iInf_le_of_le i (iInf_le_of_le j (iInf_le _ hij))

/-- Lower-bound characterization of `Fourier.freqGap` by `ENNReal.ofReal δ`. -/
theorem ofReal_le_freqGap_iff {ι : Type*} {μ : ι → ℝ} {δ : ℝ} :
    ENNReal.ofReal δ ≤ freqGap μ ↔ ∀ i j : ι, i ≠ j → δ ≤ |μ i - μ j| := by
  rw [freqGap_def]; simp only [le_iInf_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ENNReal.ofReal_le_ofReal (h i j hij)⟩
  rcases le_or_gt δ 0 with hδ | hδ
  · exact hδ.trans (abs_nonneg _)
  · exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp (h i j hij)

/-- Invariance of `Fourier.freqGap` under index reparametrization by `σ : ι' ≃ ι`. -/
@[simp, grind =] theorem freqGap_comp_equiv {ι ι' : Type*} (μ : ι → ℝ) (σ : ι' ≃ ι) :
    freqGap (μ ∘ σ) = freqGap μ := by
  refine le_antisymm (le_iInf fun i ↦ le_iInf fun j ↦ le_iInf fun hij ↦ ?_)
    (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hij' ↦ freqGap_le_of_ne (σ.injective.ne hij'))
  simpa [Function.comp_apply] using freqGap_le_of_ne (μ := μ ∘ σ)
    (show σ.symm i ≠ σ.symm j from fun h ↦ hij (by simpa using congrArg σ h))

/-- Anti-monotonicity of `Fourier.freqGap` along an injective index map `f : ι' → ι`. -/
theorem freqGap_le_comp_of_injective {ι ι' : Type*} (μ : ι → ℝ) {f : ι' → ι}
    (hf : Function.Injective f) : freqGap μ ≤ freqGap (μ ∘ f) :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hij' ↦ freqGap_le_of_ne (μ := μ) (hf.ne hij')

/-- A family `μ : ι → ℝ` with strictly positive uniform frequency gap is injective. -/
theorem injective_of_freqGap_pos {ι : Type*} {μ : ι → ℝ} (h : 0 < freqGap μ) :
    Function.Injective μ := fun i j hij ↦ by
  by_contra hne; have hle := freqGap_le_of_ne (μ := μ) hne
  rw [hij, sub_self, abs_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle; exact h.ne' hle

/-- For the canonical integer cast `(Int.cast : ℤ → ℝ)`, the uniform frequency gap equals `1`. -/
@[simp, grind =] theorem freqGap_intCast : freqGap (Int.cast : ℤ → ℝ) = 1 := by
  refine le_antisymm
    (by simpa using freqGap_le_of_ne (μ := (Int.cast : ℤ → ℝ)) (i := 1) (j := 0) (by decide)) ?_
  rw [← ENNReal.ofReal_one, ofReal_le_freqGap_iff]; intro i j hij
  simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using
    (Int.cast_le (R := ℝ)).mpr (Int.one_le_abs (sub_ne_zero.mpr hij))

/-- `s : ι → ℝ` is `δ`-uniformly separated if `ENNReal.ofReal δ ≤ freqGap s`. -/
@[expose] def IsUniformlySeparated {ι : Type*} (δ : ℝ) (s : ι → ℝ) : Prop :=
  ENNReal.ofReal δ ≤ freqGap s

/-- Characterization of `Fourier.IsUniformlySeparated`. -/
@[simp, grind =] theorem isUniformlySeparated_iff {ι : Type*} {δ : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ s ↔ ∀ ⦃j k : ι⦄, j ≠ k → δ ≤ |s j - s k| := ofReal_le_freqGap_iff

/-- Definitional equation for `Fourier.IsUniformlySeparated`. -/
theorem isUniformlySeparated_def {ι : Type*} (δ : ℝ) (s : ι → ℝ) :
    IsUniformlySeparated δ s = (∀ ⦃j k : ι⦄, j ≠ k → δ ≤ |s j - s k|) :=
  propext isUniformlySeparated_iff

/-- Equivalence between subtype `IsUniformlySeparated` on `S : Finset ι` and `Finset` separation. -/
theorem isUniformlySeparated_subtype_iff {ι : Type*} (S : Finset ι) (δ : ℝ) (ξ : ι → ℝ) :
    IsUniformlySeparated δ (fun k : S ↦ ξ k.val) ↔ ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k| :=
  isUniformlySeparated_iff.trans ⟨fun h j hj k hk hjk ↦
      h (j := ⟨j, hj⟩) (k := ⟨k, hk⟩) (fun e ↦ hjk (congrArg Subtype.val e)),
    fun h ⟨j, hj⟩ ⟨k, hk⟩ hjk ↦ h j hj k hk (Subtype.coe_ne_coe.mpr hjk)⟩

/-- Pairwise distance bound extracted from `Fourier.IsUniformlySeparated`. -/
theorem IsUniformlySeparated.le_abs_sub {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) {j k : ι} (hjk : j ≠ k) : δ ≤ |s j - s k| :=
  isUniformlySeparated_iff.mp hs hjk

/-- Monotonicity of `Fourier.IsUniformlySeparated` in decreasing separation threshold `δ`. -/
theorem IsUniformlySeparated.mono {ι : Type*} {δ δ' : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (hδ : δ' ≤ δ) : IsUniformlySeparated δ' s :=
  (ENNReal.ofReal_le_ofReal hδ).trans hs

/-- Every real family is `δ`-uniformly separated for nonpositive `δ ≤ 0`. -/
theorem isUniformlySeparated_of_nonpos {ι : Type*} {δ : ℝ} (hδ : δ ≤ 0) (s : ι → ℝ) :
    IsUniformlySeparated δ s := by simp [IsUniformlySeparated, ENNReal.ofReal_of_nonpos hδ]

/-- Every real family indexed by a subsingleton type is `δ`-uniformly separated. -/
theorem isUniformlySeparated_of_subsingleton {ι : Type*} [Subsingleton ι] (δ : ℝ) (s : ι → ℝ) :
    IsUniformlySeparated δ s :=
  isUniformlySeparated_iff.mpr fun _ _ hjk ↦ False.elim (hjk (Subsingleton.elim _ _))

/-- Precomposing with an injective map preserves `δ`-uniform separation. -/
theorem IsUniformlySeparated.comp_injective {ι κ : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) {f : κ → ι} (hf : Function.Injective f) :
    IsUniformlySeparated δ (s ∘ f) := hs.trans (freqGap_le_comp_of_injective s hf)

/-- Equivalence invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_comp_equiv_iff {ι κ : Type*} {δ : ℝ} {s : ι → ℝ} (e : κ ≃ ι) :
    IsUniformlySeparated δ (s ∘ e) ↔ IsUniformlySeparated δ s := by simp [IsUniformlySeparated]

/-- Shifting a frequency family by `+ c` preserves `δ`-uniform separation. -/
theorem IsUniformlySeparated.add_const {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) : IsUniformlySeparated δ (fun k ↦ s k + c) :=
  isUniformlySeparated_iff.mpr fun _ _ h ↦ by simpa using hs.le_abs_sub h

/-- Right-shift invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_add_const_iff {ι : Type*} {δ c : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ (fun k ↦ s k + c) ↔ IsUniformlySeparated δ s :=
  ⟨fun h ↦ by simpa using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Left-adding `c` preserves `δ`-uniform separation. -/
theorem IsUniformlySeparated.const_add {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) : IsUniformlySeparated δ (fun k ↦ c + s k) := by
  simpa only [add_comm c] using hs.add_const c

/-- Left-shift invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_const_add_iff {ι : Type*} {δ c : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ (fun k ↦ c + s k) ↔ IsUniformlySeparated δ s := by
  simp only [add_comm c, isUniformlySeparated_add_const_iff]

/-- Subtracting `c` preserves `δ`-uniform separation. -/
theorem IsUniformlySeparated.sub_const {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) : IsUniformlySeparated δ (fun k ↦ s k - c) := by
  simpa only [sub_eq_add_neg] using hs.add_const (-c)

/-- Subtraction-shift invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_sub_const_iff {ι : Type*} {δ c : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ (fun k ↦ s k - c) ↔ IsUniformlySeparated δ s := by
  simp only [sub_eq_add_neg, isUniformlySeparated_add_const_iff]

/-- Negating a frequency family preserves `δ`-uniform separation. -/
theorem IsUniformlySeparated.neg {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) : IsUniformlySeparated δ (fun k ↦ -s k) :=
  isUniformlySeparated_iff.mpr fun _ _ h ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hs.le_abs_sub h

/-- Negation invariance of `δ`-uniform frequency separation. -/
theorem isUniformlySeparated_neg_iff {ι : Type*} {δ : ℝ} {s : ι → ℝ} :
    IsUniformlySeparated δ (fun k ↦ -s k) ↔ IsUniformlySeparated δ s :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Left-scaling by `c` converts `δ`-separation into `(|c| * δ)`-separation. -/
theorem IsUniformlySeparated.const_mul {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) : IsUniformlySeparated (|c| * δ) (fun k ↦ c * s k) :=
  isUniformlySeparated_iff.mpr fun _ _ h ↦ by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hs.le_abs_sub h) (abs_nonneg c)

/-- Equivalence of uniform separation under scaling by a nonzero real constant `c ≠ 0`. -/
theorem isUniformlySeparated_const_mul_iff {ι : Type*} {δ c : ℝ} {s : ι → ℝ} (hc : c ≠ 0) :
    IsUniformlySeparated (|c| * δ) (fun k ↦ c * s k) ↔ IsUniformlySeparated δ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul c⟩; have hinv := h.const_mul c⁻¹
  rw [abs_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul] at hinv
  simpa [← mul_assoc, inv_mul_cancel₀ hc] using hinv

/-- Right-scaling by `c` converts `δ`-separation into `(δ * |c|)`-separation. -/
theorem IsUniformlySeparated.mul_const {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hs : IsUniformlySeparated δ s) (c : ℝ) : IsUniformlySeparated (δ * |c|) (fun k ↦ s k * c) := by
  simpa only [mul_comm _ c, mul_comm δ |c|] using hs.const_mul c

/-- Any `δ`-uniformly separated real family with `0 < δ` is injective. -/
theorem IsUniformlySeparated.injective {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hs : IsUniformlySeparated δ s) : Function.Injective s :=
  injective_of_freqGap_pos (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) hs)

/-- Any index type `ι` admitting a `δ`-uniformly separated map (`0 < δ`) is countable. -/
theorem IsUniformlySeparated.countable {ι : Type*} {δ : ℝ} {s : ι → ℝ}
    (hδ : 0 < δ) (hs : IsUniformlySeparated δ s) : Countable ι := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine Function.Injective.countable (f := fun k : ι ↦ ⌊s k / (δ / 2)⌋) fun j k hfl ↦ ?_
  by_contra hne; dsimp only at hfl
  have hj1 := Int.floor_le (s j / (δ / 2)); have hj2 := Int.lt_floor_add_one (s j / (δ / 2))
  have hk1 := Int.floor_le (s k / (δ / 2)); have hk2 := Int.lt_floor_add_one (s k / (δ / 2))
  rw [hfl] at hj1 hj2
  have hlt : |s j / (δ / 2) - s k / (δ / 2)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos hδ2, div_lt_one hδ2] at hlt; linarith [hs.le_abs_sub hne]

/-- Positive witness: `k ↦ (k : ℝ)` on `ℤ` is `1`-uniformly separated. -/
theorem isUniformlySeparated_intCast : IsUniformlySeparated 1 (fun k : ℤ ↦ (k : ℝ)) := by
  rw [IsUniformlySeparated, ENNReal.ofReal_one, freqGap_intCast]

/-- Negative witness: on `[Nontrivial ι]`, a constant map fails `δ`-separation for `0 < δ`. -/
theorem not_isUniformlySeparated_const {ι : Type*} [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    ¬ IsUniformlySeparated δ (fun _ : ι ↦ c) := fun hs ↦ by
  obtain ⟨j, k, hjk⟩ := exists_pair_ne ι; have := hs.le_abs_sub hjk; simp at this; linarith

/-- Concrete negative witness on `Fin 2`: `0 : Fin 2 → ℝ` is not `1`-uniformly separated. -/
theorem not_isUniformlySeparated_zero_finTwo :
    ¬ IsUniformlySeparated 1 (fun _ : Fin 2 ↦ (0 : ℝ)) := not_isUniformlySeparated_const one_pos 0

end Separation

/-! ### 2. Ingham Constants and Exponential Sums -/

section ConstantsAndExpSum

/-- Explicit lower constant in Ingham's inequality for separation `δ > 1`. -/
@[expose] def inghamLowerConst (δ : ℝ) : ℝ :=
  if δ ≤ 2 then (Real.pi ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3) else Real.pi ^ 2 / 64

/-- Definitional unfolding of `Fourier.inghamLowerConst`. -/
theorem inghamLowerConst_def (δ : ℝ) : inghamLowerConst δ =
    if δ ≤ 2 then (Real.pi ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3) else Real.pi ^ 2 / 64 := rfl

/-- Evaluation of `Fourier.inghamLowerConst` on `δ ≤ 2`. -/
theorem inghamLowerConst_le_two {δ : ℝ} (hδ : δ ≤ 2) :
    inghamLowerConst δ = (Real.pi ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3) := ite_eq_left hδ

/-- Evaluation of `Fourier.inghamLowerConst` on `2 < δ`. -/
theorem inghamLowerConst_gt_two {δ : ℝ} (hδ : 2 < δ) :
    inghamLowerConst δ = Real.pi ^ 2 / 64 := ite_eq_right (not_le_of_gt hδ)

/-- For `2 ≤ δ`, `Real.pi ^ 2 / 64 ≤ inghamLowerConst δ`. -/
theorem inghamLowerConst_two_le {δ : ℝ} (hδ : 2 ≤ δ) : Real.pi ^ 2 / 64 ≤ inghamLowerConst δ := by
  rcases hδ.eq_or_lt with rfl | hgt
  · rw [inghamLowerConst_le_two le_rfl]; nlinarith [sq_nonneg Real.pi]
  · rw [inghamLowerConst_gt_two hgt]

/-- For `1 < δ`, `0 < inghamLowerConst δ`. -/
theorem inghamLowerConst_pos {δ : ℝ} (hδ : 1 < δ) : 0 < inghamLowerConst δ := by
  have := Real.pi_pos; by_cases hle : δ ≤ 2
  · rw [inghamLowerConst_le_two hle]
    exact mul_pos (by positivity) (div_pos (by nlinarith) (by positivity))
  · rw [inghamLowerConst_gt_two (lt_of_not_ge hle)]; positivity

/-- For `0 < δ < 1`, `inghamLowerConst δ < 0`. -/
theorem inghamLowerConst_neg_of_pos_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    inghamLowerConst δ < 0 := by
  rw [inghamLowerConst_le_two (by linarith)]; have := Real.pi_pos
  exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by nlinarith) (by positivity))

/-- Explicit upper constant `2 * (1 + 1 / (3 * δ ^ 2))` in Ingham's inequality. -/
@[expose] def inghamUpperConst (δ : ℝ) : ℝ := 2 * (1 + 1 / (3 * δ ^ 2))

/-- Definitional unfolding of `Fourier.inghamUpperConst`. -/
theorem inghamUpperConst_def (δ : ℝ) : inghamUpperConst δ = 2 * (1 + 1 / (3 * δ ^ 2)) := rfl

/-- `Fourier.inghamUpperConst δ` is strictly positive for every `δ : ℝ`. -/
theorem inghamUpperConst_pos (δ : ℝ) : 0 < inghamUpperConst δ := by
  rw [inghamUpperConst_def]; positivity

/-- Comparison with the Jam–Saba upper constant: for `1 ≤ δ`,
`inghamUpperConst δ ≤ 2 * (δ + 1) / δ`. -/
theorem inghamUpperConst_le_jamSaba {δ : ℝ} (hδ : 1 ≤ δ) :
    inghamUpperConst δ ≤ 2 * (δ + 1) / δ := by
  rw [inghamUpperConst_def]; have hδ0 : 0 < δ := by linarith
  have hle : 1 / (3 * δ ^ 2) ≤ 1 / δ := (div_le_div_iff₀ (by positivity) hδ0).mpr (by nlinarith)
  linarith [show 2 * (1 + 1 / δ) = 2 * (δ + 1) / δ by field_simp [hδ0.ne']]

/-- Ratio bound: for `1 < δ`,
`(2 * (δ + 1) / δ) / inghamLowerConst δ ≤ (256 / π ^ 2) / min (δ - 1) 1`. -/
theorem inghamUpperConst_div_inghamLowerConst_le {δ : ℝ} (hδ : 1 < δ) :
    (2 * (δ + 1) / δ) / inghamLowerConst δ ≤ (256 / Real.pi ^ 2) / min (δ - 1) 1 := by
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos; have hδ0 : 0 < δ := by linarith
  by_cases hle : δ ≤ 2
  · rw [min_eq_left (by linarith), inghamLowerConst_le_two hle, show (2 * (δ + 1) / δ) /
        ((Real.pi ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3)) = (16 * δ ^ 2 / Real.pi ^ 2) / (δ - 1) by
      have : δ - 1 ≠ 0 := by linarith
      have : δ + 1 ≠ 0 := by linarith
      rw [show δ ^ 2 - 1 = (δ - 1) * (δ + 1) by ring]; field_simp [hδ0.ne', hpi.ne']; ring]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith) hpi.le) (by linarith)
  · rw [min_eq_right (by linarith), inghamLowerConst_gt_two (lt_of_not_ge hle), div_one,
      show (2 * (δ + 1) / δ) / (Real.pi ^ 2 / 64) = (128 * (δ + 1) / δ) / Real.pi ^ 2 by
        field_simp [hδ0.ne', hpi.ne']; ring]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hδ0).mpr (by linarith)) hpi.le

/-- Ingham's sharp lower constant `(2 * τ / π) * (1 - 4 * π ^ 2 / (τ ^ 2 * δ ^ 2))`. -/
@[expose] def inghamIntervalLowerConst (τ δ : ℝ) : ℝ :=
  (2 * τ / Real.pi) * (1 - 4 * Real.pi ^ 2 / (τ ^ 2 * δ ^ 2))

/-- Definitional equation for `Fourier.inghamIntervalLowerConst`. -/
theorem inghamIntervalLowerConst_def (τ δ : ℝ) : inghamIntervalLowerConst τ δ =
    (2 * τ / Real.pi) * (1 - 4 * Real.pi ^ 2 / (τ ^ 2 * δ ^ 2)) := rfl

/-- Strict positivity of `Fourier.inghamIntervalLowerConst τ δ` for `2 * π / δ < τ`. -/
theorem inghamIntervalLowerConst_pos {τ δ : ℝ} (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) :
    0 < inghamIntervalLowerConst τ δ := by
  have := Real.pi_pos; have := (div_lt_iff₀ hδ).mp hτ; have : 0 < τ := lt_trans (by positivity) hτ
  rw [inghamIntervalLowerConst_def]
  exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith)))

/-- At the critical threshold `τ = 2 * π / δ` (`0 < δ`), `inghamIntervalLowerConst` vanishes. -/
theorem inghamIntervalLowerConst_eq_zero {δ : ℝ} (hδ : 0 < δ) :
    inghamIntervalLowerConst (2 * Real.pi / δ) δ = 0 := by
  have := Real.pi_ne_zero; have := hδ.ne'; rw [inghamIntervalLowerConst_def]; field_simp; ring

/-- Subcritical negativity witness: for `0 < δ` and `0 < τ < 2 * π / δ`,
`inghamIntervalLowerConst τ δ < 0`. -/
theorem inghamIntervalLowerConst_neg {τ δ : ℝ} (hδ : 0 < δ) (hτ₀ : 0 < τ)
    (hτ : τ < 2 * Real.pi / δ) : inghamIntervalLowerConst τ δ < 0 := by
  have := Real.pi_pos; have := (lt_div_iff₀ hδ).mp hτ; rw [inghamIntervalLowerConst_def]
  exact mul_neg_of_pos_of_neg (by positivity)
    (sub_neg.mpr ((one_lt_div (by positivity)).mpr (by nlinarith [mul_pos hτ₀ hδ])))

/-- Explicit upper Bessel constant `12 * τ / π + 16 / δ`. -/
@[expose] def inghamIntervalUpperConst (τ δ : ℝ) : ℝ := 12 * τ / Real.pi + 16 / δ

/-- Definitional equation for `Fourier.inghamIntervalUpperConst`. -/
theorem inghamIntervalUpperConst_def (τ δ : ℝ) :
    inghamIntervalUpperConst τ δ = 12 * τ / Real.pi + 16 / δ := rfl

/-- Strict positivity of `Fourier.inghamIntervalUpperConst τ δ` for all `0 < δ` and `0 < τ`. -/
theorem inghamIntervalUpperConst_pos {τ δ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    0 < inghamIntervalUpperConst τ δ := by
  have := Real.pi_pos; rw [inghamIntervalUpperConst_def]; positivity

/-- For every `0 < δ` and `0 < τ`, `inghamIntervalLowerConst τ δ < inghamIntervalUpperConst τ δ`. -/
theorem inghamIntervalLowerConst_lt_inghamIntervalUpperConst {τ δ : ℝ} (hδ : 0 < δ)
    (hτ : 0 < τ) : inghamIntervalLowerConst τ δ < inghamIntervalUpperConst τ δ := by
  have hpi := Real.pi_pos; rw [inghamIntervalLowerConst_def, inghamIntervalUpperConst_def]
  have hle : (2 * τ / Real.pi) * (1 - 4 * Real.pi ^ 2 / (τ ^ 2 * δ ^ 2)) ≤ 2 * τ / Real.pi := by
    nlinarith [show 0 ≤ (2 * τ / Real.pi) * (4 * Real.pi ^ 2 / (τ ^ 2 * δ ^ 2)) by positivity]
  linarith [div_lt_div_of_pos_right (by linarith : 2 * τ < 12 * τ) hpi,
    show 0 < 16 / δ by positivity]

/-- Finite complex exponential sum `∑ k ∈ S, c k * exp (2π i (ξ k * t))`. -/
@[expose] def inghamExpSum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))

/-- Definitional unfolding of `Fourier.inghamExpSum`. -/
theorem inghamExpSum_def {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    inghamExpSum S c ξ t =
      ∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ)) := rfl

@[simp] theorem inghamExpSum_empty {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    inghamExpSum ∅ c ξ t = 0 := by simp [inghamExpSum_def]

@[simp] theorem inghamExpSum_zero_right {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) :
    inghamExpSum S c ξ 0 = ∑ k ∈ S, c k := by simp [inghamExpSum_def]

/-- Negating frequencies turns `inghamExpSum` into `∑ k ∈ S, c k * exp (-2π i (ξ k * t))`. -/
theorem inghamExpSum_neg_freq {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    inghamExpSum S c (-ξ) t =
      ∑ k ∈ S, c k * Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ)) := by
  simp only [inghamExpSum_def, Pi.neg_apply, neg_mul, Complex.ofReal_neg, mul_neg]

/-- Translating `t ↦ u + h₀` shifts the phases of `inghamExpSum` into the coefficients. -/
theorem inghamExpSum_add {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (u h₀ : ℝ) :
    inghamExpSum S c ξ (u + h₀) = inghamExpSum S
        (fun k ↦ c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * h₀ : ℝ) : ℂ))) ξ u := by
  simp only [inghamExpSum_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc (c k), ← Complex.exp_add]; congr 2; push_cast; ring

/-- Continuity of `inghamExpSum` in `t`. -/
theorem continuous_inghamExpSum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) :
    Continuous (inghamExpSum S c ξ) := by unfold inghamExpSum; fun_prop

/-- Expansion of `‖inghamExpSum S c ξ t‖ ^ 2` into a double sum over `S × S`. -/
theorem norm_inghamExpSum_sq_eq_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    ‖inghamExpSum S c ξ t‖ ^ 2 = ∑ j ∈ S, ∑ k ∈ S, ((c j * starRingEnd ℂ (c k)) *
      Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * t : ℝ) : ℂ))).re := by
  rw [show ‖inghamExpSum S c ξ t‖ ^ 2 = (inghamExpSum S c ξ t * starRingEnd ℂ
      (inghamExpSum S c ξ t)).re by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re], inghamExpSum_def, map_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

end ConstantsAndExpSum

/-! ### 3. Canonical Hilbert-space Arbitrary-Interval Ingham Core -/

section CosineKernelCore

private lemma exists_orderEquiv_gap_of_sep {ι : Type*} (F : Finset ι) (s : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → δ ≤ |s j - s k|) :
    ∃ e : Fin F.card ≃ {k : ι // k ∈ F}, ∀ m n : Fin F.card,
        ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ) : ℝ) * δ ≤ |s (e m).val - s (e n).val| := by
  classical
  have hinj : Set.InjOn s F := fun a ha b hb hab ↦ by
    by_contra hne; have := hsep a ha b hb hne; rw [hab, sub_self, abs_zero] at this; linarith
  have hcard : (F.image s).card = F.card := Finset.card_image_of_injOn hinj
  let σ := (F.image s).orderEmbOfFin hcard
  let hmem := fun m ↦ Finset.mem_image.mp (Finset.orderEmbOfFin_mem (F.image s) hcard m)
  let eFun : Fin F.card → {k : ι // k ∈ F} := fun m ↦ ⟨(hmem m).choose, (hmem m).choose_spec.1⟩
  have hs_e : ∀ m, s (eFun m).val = σ m := fun m ↦ (hmem m).choose_spec.2
  let e : Fin F.card ≃ {k : ι // k ∈ F} := Equiv.ofBijective eFun
    ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨fun m₁ m₂ heq ↦ σ.injective
      (by rw [← hs_e m₁, ← hs_e m₂, congrArg (fun x : {k : ι // k ∈ F} ↦ s x.val) heq]), by simp⟩)
  have hmono : StrictMono (fun m ↦ s (e m).val) := fun m₁ m₂ hlt ↦ by
    change s (eFun m₁).val < s (eFun m₂).val; rw [hs_e, hs_e]; exact σ.strictMono hlt
  have hle_gap : ∀ {a b : Fin F.card},
      a ≤ b → ((b.val - a.val : ℕ) : ℝ) * δ ≤ s (e b).val - s (e a).val := fun {a b} hab ↦ by
    suffices ∀ d (r : Fin F.card), r.val = a.val + d → (d : ℝ) * δ ≤ s (e r).val - s (e a).val from
      this (b.val - a.val) b (Nat.add_sub_of_le (Fin.le_def.mp hab)).symm
    intro d; induction d with
    | zero => intro r hr; obtain rfl : a = r := Fin.ext (by omega); simp
    | succ d ih =>
      intro r hr; let r' : Fin F.card := ⟨a.val + d, by omega⟩
      have hr'r : r' < r := Fin.lt_def.mpr (by dsimp [r']; omega)
      have hstep := hsep (e r).val (e r).property (e r').val (e r').property
        (Subtype.coe_injective.ne (e.injective.ne hr'r.ne'))
      rw [abs_of_pos (sub_pos.mpr (hmono hr'r))] at hstep; push_cast; linarith [ih r' rfl]
  refine ⟨e, fun m n ↦ ?_⟩; rcases le_total m n with hmn | hnm
  · rw [show Int.natAbs ((m : ℤ) - (n : ℤ)) = n.val - m.val by have := Fin.le_def.mp hmn; omega,
      abs_sub_comm]; exact (hle_gap hmn).trans (le_abs_self _)
  · rw [show Int.natAbs ((m : ℤ) - (n : ℤ)) = m.val - n.val by have := Fin.le_def.mp hnm; omega]
    exact (hle_gap hnm).trans (le_abs_self _)

private lemma sum_fin_erase_natAbs_le {n : ℕ} (a : Fin n) {g : ℕ → ℝ}
    (hg : ∀ k ∈ Finset.Ico 1 n, 0 ≤ g k) {B : ℝ} (hB : ∑ k ∈ Finset.Ico 1 n, g k ≤ B) :
    ∑ b ∈ Finset.univ.erase a, g (Int.natAbs ((b : ℤ) - (a : ℤ))) ≤ 2 * B := by
  let S₁ := Finset.univ.filter fun b : Fin n ↦ b.val < a.val
  let S₂ := Finset.univ.filter fun b : Fin n ↦ a.val < b.val
  have hdir : ∀ (S : Finset (Fin n)) (f : Fin n → ℕ),
      (∀ b ∈ S, Int.natAbs ((b : ℤ) - (a : ℤ)) = f b) → Set.InjOn f S →
      S.image f ⊆ Finset.Ico 1 n → ∑ b ∈ S, g (Int.natAbs ((b : ℤ) - (a : ℤ))) ≤ B :=
    fun S f hf hinj hsub ↦ by
      rw [show ∑ b ∈ S, g (Int.natAbs ((b : ℤ) - (a : ℤ))) = ∑ b ∈ S, g (f b) from
          Finset.sum_congr rfl fun b hb ↦ by rw [hf b hb], ← Finset.sum_image hinj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hg k hk).trans hB
  have h1 := hdir S₁ (fun b ↦ a.val - b.val) (fun _ hb ↦ by simp [S₁] at hb; omega)
    (fun _ h1 _ h2 e ↦ Fin.ext (by simp [S₁] at h1 h2; dsimp at e; omega)) fun _ hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
      simp [S₁] at hb; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have h2 := hdir S₂ (fun b ↦ b.val - a.val) (fun _ hb ↦ by simp [S₂] at hb; omega)
    (fun _ h1 _ h2 e ↦ Fin.ext (by simp [S₂] at h1 h2; dsimp at e; omega)) fun _ hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
      simp [S₂] at hb; exact Finset.mem_Ico.mpr ⟨by omega, by have := b.isLt; omega⟩
  rw [show Finset.univ.erase a = S₁ ∪ S₂ by ext b; simp [S₁, S₂, Fin.ext_iff],
    Finset.sum_union (by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega)]; linarith

private lemma sum_Ico_recip_sub_eq (M : ℕ) :
    ∑ k ∈ Finset.Ico 1 (M + 1), (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) + 1)) =
      1 - 1 / (2 * (M : ℝ) + 1) := by
  induction M with | zero => simp | succ r ihr =>
    rw [Finset.sum_Ico_succ_top (by omega), ihr]; push_cast; ring

/-- Explicit cosine-kernel Fourier integral at every non-resonant frequency `τ * |ξ| ≠ π`. -/
theorem integral_cos_mul_cexp_of_ne {τ ξ : ℝ} (hτ : 0 < τ) (hξ : τ * |ξ| ≠ Real.pi) :
    (∫ t in (-τ / 2)..(τ / 2),
      (Real.cos (Real.pi * t / τ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
      ((2 * Real.pi * τ * Real.cos (ξ * τ / 2) / (Real.pi ^ 2 - τ ^ 2 * ξ ^ 2) : ℝ) : ℂ) := by
  set ω : ℝ := Real.pi / τ; have hτ0 : τ ≠ 0 := hτ.ne'
  have hpi_sq : Real.pi ^ 2 - τ ^ 2 * ξ ^ 2 ≠ 0 := fun h0 ↦ hξ <|
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [mul_pow, sq_abs]; linarith)).resolve_right
      (by linarith [mul_nonneg hτ.le (abs_nonneg ξ), Real.pi_pos])
  have hdenR : ω ^ 2 - ξ ^ 2 ≠ 0 := by
    rw [show ω ^ 2 - ξ ^ 2 = (Real.pi ^ 2 - τ ^ 2 * ξ ^ 2) / τ ^ 2 by dsimp [ω]; field_simp [hτ0]]
    exact div_ne_zero hpi_sq (pow_ne_zero 2 hτ0)
  let G : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
    ((ω : ℂ) * (Real.sin (ω * t) : ℂ) + Complex.I * (ξ : ℂ) * (Real.cos (ω * t) : ℂ)) /
    ((ω ^ 2 - ξ ^ 2 : ℝ) : ℂ)
  have hderiv : ∀ t ∈ Set.uIcc (-τ / 2) (τ / 2), HasDerivAt G
      ((Real.cos (Real.pi * t / τ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) t :=
    fun t _ ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ)))
          ((Complex.I * (ξ : ℂ)) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).ofReal_comp.const_mul (Complex.I * (ξ : ℂ))).cexp
      have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      refine ((hexp.mul ((((Real.hasDerivAt_sin (ω * t)).comp t hlin).ofReal_comp.const_mul
        (ω : ℂ)).add ((((Real.hasDerivAt_cos (ω * t)).comp t hlin).ofReal_comp).const_mul
          (Complex.I * (ξ : ℂ))))).div_const ((ω ^ 2 - ξ ^ 2 : ℝ) : ℂ)).congr_deriv ?_
      dsimp only [Pi.add_apply, Function.comp_def]
      rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hdenR),
        show Real.pi * t / τ = ω * t by dsimp [ω]; ring]
      simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_neg]
      linear_combination (ξ : ℂ) ^ 2 * (Real.cos (ω * t) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * Complex.I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable
      (by fun_prop) _ _)]
  simp only [G, show ω * (τ / 2) = Real.pi / 2 by dsimp [ω]; field_simp [hτ0],
    show ω * (-τ / 2) = -(Real.pi / 2) by dsimp [ω]; field_simp [hτ0], Real.sin_pi_div_two,
    Real.cos_pi_div_two, Real.sin_neg, Real.cos_neg, Complex.ofReal_one, Complex.ofReal_zero,
    Complex.ofReal_neg, mul_one, mul_zero, add_zero]
  rw [← sub_div, show Complex.exp (Complex.I * (ξ : ℂ) * ((τ / 2 : ℝ) : ℂ)) * (ω : ℂ) -
      Complex.exp (Complex.I * (ξ : ℂ) * ((-τ / 2 : ℝ) : ℂ)) * ((ω : ℂ) * -1) =
      (ω : ℂ) * (2 * (Real.cos (ξ * τ / 2) : ℂ)) by
    rw [Complex.ofReal_cos, Complex.cos, show Complex.I * (ξ : ℂ) * ((τ / 2 : ℝ) : ℂ) =
        ((ξ * τ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, show Complex.I * (ξ : ℂ) *
        ((-τ / 2 : ℝ) : ℂ) = -((ξ * τ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]; ring,
    show (ω : ℂ) * (2 * (Real.cos (ξ * τ / 2) : ℂ)) / ((ω ^ 2 - ξ ^ 2 : ℝ) : ℂ) =
      ((ω * (2 * Real.cos (ξ * τ / 2)) / (ω ^ 2 - ξ ^ 2) : ℝ) : ℂ) by push_cast; rfl]
  congr 1; dsimp [ω]; field_simp [hτ0, hdenR, hpi_sq]

/-- Cosine-kernel Fourier integral at zero frequency `ξ = 0`. -/
theorem integral_cos_mul_cexp_zero {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in (-τ / 2)..(τ / 2),
      (Real.cos (Real.pi * t / τ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ))) =
      ((2 * τ / Real.pi : ℝ) : ℂ) := by
  rw [integral_cos_mul_cexp_of_ne hτ (by rw [abs_zero, mul_zero]; exact Real.pi_ne_zero.symm)]
  congr 1; simp only [zero_mul, zero_div, Real.cos_zero, mul_one, zero_pow two_ne_zero, mul_zero,
    sub_zero]; field_simp [Real.pi_ne_zero]

private lemma cos_pi_mul_div_nonneg {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Icc (-τ / 2) (τ / 2)) :
    0 ≤ Real.cos (Real.pi * t / τ) := Real.cos_nonneg_of_mem_Icc
  ⟨(le_div_iff₀ hτ).mpr (by nlinarith [Real.pi_pos, ht.1]),
    (div_le_iff₀ hτ).mpr (by nlinarith [Real.pi_pos, ht.2])⟩

private lemma one_le_two_mul_cos_pi_mul_div {L t : ℝ} (hL : 0 < L) (ht : |t| ≤ L / 3) :
    1 ≤ 2 * Real.cos (Real.pi * t / L) := by
  have habs : |Real.pi * t / L| ≤ Real.pi / 3 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL, div_le_iff₀ hL]
    nlinarith [Real.pi_pos]
  have hcos := Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
  rw [Real.cos_abs, Real.cos_pi_div_three] at hcos; linarith

private lemma abs_cosineKernel_le {L δ ξ : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hL : 2 * Real.pi / δ < L) (hn : 1 ≤ n) (hξ : (n : ℝ) * δ ≤ |ξ|) :
    |2 * Real.pi * L * Real.cos (ξ * L / 2) / (Real.pi ^ 2 - L ^ 2 * ξ ^ 2)| ≤
      (2 * L / Real.pi) * (1 / ((L * δ / Real.pi) ^ 2 * (n : ℝ) ^ 2 - 1)) := by
  have hpi := Real.pi_pos; have hL0 : 0 < L := lt_trans (by positivity) hL
  have hmul : 2 * Real.pi < L * δ := (div_lt_iff₀ hδ).mp hL
  have hnd : 0 < L ^ 2 * ((n : ℝ) * δ) ^ 2 - Real.pi ^ 2 := by
    have : 2 * Real.pi < L * ((n : ℝ) * δ) := lt_of_lt_of_le hmul
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ.le (by exact_mod_cast hn)) hL0.le)
    nlinarith [sq_nonneg Real.pi]
  have hle : L ^ 2 * ((n : ℝ) * δ) ^ 2 - Real.pi ^ 2 ≤ L ^ 2 * ξ ^ 2 - Real.pi ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hξ 2; rw [sq_abs] at this; nlinarith
  have hγ : (L * δ / Real.pi) ^ 2 * (n : ℝ) ^ 2 - 1 ≠ 0 := fun hz ↦ by
    have h1 : Real.pi ^ 2 * ((L * δ / Real.pi) ^ 2 * (n : ℝ) ^ 2 - 1) =
        L ^ 2 * ((n : ℝ) * δ) ^ 2 - Real.pi ^ 2 := by field_simp [hpi.ne']
    rw [hz, mul_zero] at h1; linarith
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity),
    abs_of_neg (show Real.pi ^ 2 - L ^ 2 * ξ ^ 2 < 0 by linarith), neg_sub]
  calc 2 * Real.pi * L * |Real.cos (ξ * L / 2)| / (L ^ 2 * ξ ^ 2 - Real.pi ^ 2)
      ≤ 2 * Real.pi * L * 1 / (L ^ 2 * ξ ^ 2 - Real.pi ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
          (by positivity)) (lt_of_lt_of_le hnd hle).le
    _ ≤ 2 * Real.pi * L * 1 / (L ^ 2 * ((n : ℝ) * δ) ^ 2 - Real.pi ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hnd hle
    _ = (2 * L / Real.pi) * (1 / ((L * δ / Real.pi) ^ 2 * (n : ℝ) ^ 2 - 1)) := by
        field_simp [hpi.ne', hnd.ne', hγ]

private lemma row_sum_cosineKernel_le {N : ℕ} {L δ : ℝ} {s : Fin N → ℝ}
    (hδ : 0 < δ) (hL : 2 * Real.pi / δ < L)
    (hgap : ∀ m n : Fin N, ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ) : ℝ) * δ ≤ |s m - s n|)
    (m : Fin N) :
    (∑ r ∈ Finset.univ.erase m, |2 * Real.pi * L * Real.cos ((s r - s m) * L / 2) /
        (Real.pi ^ 2 - L ^ 2 * (s r - s m) ^ 2)|) ≤
      (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) := by
  have hpi := Real.pi_pos; have hL_pos : 0 < L := lt_trans (by positivity) hL
  set γ : ℝ := L * δ / Real.pi
  have hγ : 2 < γ := by dsimp [γ]; rw [lt_div_iff₀ hpi]; linarith [(div_lt_iff₀ hδ).mp hL]
  have hγ_sq : 4 < γ ^ 2 := by nlinarith
  let g : ℕ → ℝ := fun k ↦ (2 * L / Real.pi) * (1 / (γ ^ 2 * (k : ℝ) ^ 2 - 1))
  have hg_nn : ∀ k ∈ Finset.Ico 1 N, 0 ≤ g k := fun k hk ↦ by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have : 0 < γ ^ 2 * (k : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hsum_Ico : ∑ k ∈ Finset.Ico 1 N, g k ≤ (2 * L / Real.pi) * (2 / γ ^ 2) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
    · obtain ⟨M, hNM⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; rw [hNM]
      calc ∑ k ∈ Finset.Ico 1 (M + 1), g k
          ≤ ∑ k ∈ Finset.Ico 1 (M + 1), (2 * L / Real.pi) *
              ((2 / γ ^ 2) * (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) + 1))) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
              have hd1 : 0 < γ ^ 2 * (k : ℝ) ^ 2 - 1 := by nlinarith
              have hd2 : 0 < 4 * (k : ℝ) ^ 2 - 1 := by nlinarith
              refine mul_le_mul_of_nonneg_left ((show 1 / (γ ^ 2 * (k : ℝ) ^ 2 - 1) ≤
                (4 / γ ^ 2) * (1 / (4 * (k : ℝ) ^ 2 - 1)) by
                  rw [mul_one_div, div_div, div_le_div_iff₀ hd1 (mul_pos (by positivity) hd2)]
                  nlinarith).trans_eq ?_) (by positivity)
              rw [show 4 * (k : ℝ) ^ 2 - 1 = (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1) by ring]
              field_simp [show 2 * (k : ℝ) - 1 ≠ 0 by linarith,
                show 2 * (k : ℝ) + 1 ≠ 0 by linarith, show γ ^ 2 ≠ 0 by positivity]; ring
        _ = (2 * L / Real.pi) * ((2 / γ ^ 2) * (1 - 1 / (2 * (M : ℝ) + 1))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, sum_Ico_recip_sub_eq]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
            (by linarith [show (0 : ℝ) ≤ 1 / (2 * (M : ℝ) + 1) by positivity])) (by positivity)
  calc _ ≤ ∑ r ∈ Finset.univ.erase m, g (Int.natAbs ((r : ℤ) - (m : ℤ))) :=
        Finset.sum_le_sum fun r hr ↦ abs_cosineKernel_le hδ hL (Int.natAbs_pos.mpr (sub_ne_zero.mpr
          (Nat.cast_injective.ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hr))))) (hgap r m)
    _ ≤ 2 * ((2 * L / Real.pi) * (2 / γ ^ 2)) := sum_fin_erase_natAbs_le m hg_nn hsum_Ico
    _ = _ := by dsimp [γ]; field_simp [hpi.ne', hL_pos.ne', hδ.ne']; ring

section HilbertFinsetCore
variable {ι : Type*} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

private lemma norm_exp_sum_sq_eq (F : Finset ι) (s : ι → ℝ) (w : ι → U) (t : ℝ) :
    ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2 = ∑ j ∈ F, ∑ k ∈ F,
      ((Complex.exp (Complex.I * ((s k - s j : ℝ) : ℂ) * (t : ℂ))) * ⟪w j, w k⟫_ℂ).re := by
  let v : ι → U := fun k ↦ Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k
  rw [show ‖∑ k ∈ F, v k‖ ^ 2 = (⟪∑ j ∈ F, v j, ∑ k ∈ F, v k⟫_ℂ).re by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (∑ k ∈ F, v k)).symm, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [v]
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.exp_conj, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_add]
  congr 3; push_cast; ring

private lemma abs_weighted_norm_exp_sum_sq_sub_le_fin {N : ℕ} {L δ : ℝ} {s' : Fin N → ℝ}
    (hδ : 0 < δ) (hL : 2 * Real.pi / δ < L)
    (hgap : ∀ m n : Fin N, ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℕ) : ℝ) * δ ≤ |s' m - s' n|)
    (w' : Fin N → U) :
    |(∫ t in (-L / 2)..(L / 2), Real.cos (Real.pi * t / L) *
          ‖∑ m : Fin N, Complex.exp (Complex.I * (s' m : ℂ) * (t : ℂ)) • w' m‖ ^ 2) -
      (2 * L / Real.pi) * ∑ m : Fin N, ‖w' m‖ ^ 2| ≤
      (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) * ∑ m : Fin N, ‖w' m‖ ^ 2 := by
  have hL_pos : 0 < L := lt_trans (by positivity) hL
  let H : ℝ → ℝ := fun ξ ↦ 2 * Real.pi * L * Real.cos (ξ * L / 2) / (Real.pi ^ 2 - L ^ 2 * ξ ^ 2)
  let term : Fin N → Fin N → ℝ → ℝ := fun m r t ↦ Real.cos (Real.pi * t / L) *
    (Complex.exp (Complex.I * ((s' r - s' m : ℝ) : ℂ) * (t : ℂ)) * ⟪w' m, w' r⟫_ℂ).re
  have hterm_int : ∀ m r : Fin N, (∫ t in (-L / 2)..(L / 2), term m r t) =
      if r = m then (2 * L / Real.pi) * ‖w' m‖ ^ 2 else H (s' r - s' m) * (⟪w' m, w' r⟫_ℂ).re :=
    fun m r ↦ by
      have hre := intervalIntegral.intervalIntegral_re (μ := volume) (a := -L / 2) (b := L / 2)
        ((by fun_prop : Continuous fun t : ℝ ↦ ⟪w' m, w' r⟫_ℂ *
          ((Real.cos (Real.pi * t / L) : ℂ) * Complex.exp
            (Complex.I * ((s' r - s' m : ℝ) : ℂ) * (t : ℂ)))).intervalIntegrable _ _)
      rw [show (fun t : ℝ ↦ term m r t) = fun t : ℝ ↦ (⟪w' m, w' r⟫_ℂ * ((Real.cos
            (Real.pi * t / L) : ℂ) * Complex.exp (Complex.I * ((s' r - s' m : ℝ) : ℂ) *
              (t : ℂ)))).re from funext fun t ↦ by
          dsimp [term]; rw [← Complex.re_ofReal_mul]; congr 1; ring]
      simp only [RCLike.re_to_complex, intervalIntegral.integral_const_mul] at hre; rw [hre]
      by_cases hrm : r = m
      · subst hrm; rw [ite_eq_left rfl, sub_self, integral_cos_mul_cexp_zero hL_pos, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, show (⟪w' r, w' r⟫_ℂ).re =
            ‖w' r‖ ^ 2 by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (w' r), mul_comm]
      · rw [ite_eq_right hrm]
        have hne_pi : L * |s' r - s' m| ≠ Real.pi := by
          have hmul : 2 * Real.pi < L * δ := (div_lt_iff₀ hδ).mp hL
          have hn1 : (1 : ℝ) ≤ (Int.natAbs ((r : ℤ) - (m : ℤ)) : ℝ) := Nat.one_le_cast.mpr
            (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hrm))))
          linarith [Real.pi_pos, mul_le_mul_of_nonneg_left (by nlinarith [hgap r m] :
            δ ≤ |s' r - s' m|) hL_pos.le]
        rw [integral_cos_mul_cexp_of_ne hL_pos hne_pi, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  have hint_expand : (∫ t in (-L / 2)..(L / 2), Real.cos (Real.pi * t / L) *
        ‖∑ m : Fin N, Complex.exp (Complex.I * (s' m : ℂ) * (t : ℂ)) • w' m‖ ^ 2) =
      (2 * L / Real.pi) * ∑ m : Fin N, ‖w' m‖ ^ 2 +
        ∑ m : Fin N, ∑ r ∈ Finset.univ.erase m, H (s' r - s' m) * (⟪w' m, w' r⟫_ℂ).re := by
    have hg_cont : ∀ m r : Fin N, Continuous (term m r) := fun _ _ ↦ by dsimp [term]; fun_prop
    rw [show (fun t : ℝ ↦ Real.cos (Real.pi * t / L) * ‖∑ m : Fin N, Complex.exp
          (Complex.I * (s' m : ℂ) * (t : ℂ)) • w' m‖ ^ 2) = fun t : ℝ ↦ ∑ m : Fin N,
          ∑ r : Fin N, term m r t from funext fun t ↦ by
          simp_rw [norm_exp_sum_sq_eq, Finset.mul_sum]; rfl,
      intervalIntegral.integral_finsetSum (f := fun m t ↦ ∑ r : Fin N, term m r t)
        fun m _ ↦ (show (∑ r : Fin N, term m r) = fun t ↦ ∑ r : Fin N, term m r t from
          funext fun _ ↦ by simp) ▸ IntervalIntegrable.sum Finset.univ fun r _ ↦
            (hg_cont m r).intervalIntegrable _ _, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := term m) fun r _ ↦
        (hg_cont m r).intervalIntegrable _ _]
    simp_rw [hterm_int m]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ite_eq_left rfl]
    congr 1; exact Finset.sum_congr rfl fun r hr ↦ ite_eq_right (Finset.ne_of_mem_erase hr)
  rw [hint_expand, add_sub_cancel_left]
  have hsymm : (∑ m : Fin N, ∑ r ∈ Finset.univ.erase m, |H (s' r - s' m)| * ‖w' r‖ ^ 2) =
      ∑ r : Fin N, ∑ m ∈ Finset.univ.erase r, |H (s' m - s' r)| * ‖w' r‖ ^ 2 := by
    simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
    rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [H]
    rw [show (s' r - s' m) * L / 2 = -((s' m - s' r) * L / 2) by ring, Real.cos_neg,
      show (s' r - s' m) ^ 2 = (s' m - s' r) ^ 2 by ring]
  have hrow := row_sum_cosineKernel_le hδ hL hgap
  calc _ ≤ ∑ m : Fin N, ∑ r ∈ Finset.univ.erase m,
          |H (s' r - s' m)| * ((‖w' m‖ ^ 2 + ‖w' r‖ ^ 2) / 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun m _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans <|
              (norm_inner_le_norm _ _).trans <| by nlinarith [sq_nonneg (‖w' m‖ - ‖w' r‖)])
              (abs_nonneg _)
    _ = (1 / 2) * ∑ m : Fin N, (∑ r ∈ Finset.univ.erase m, |H (s' r - s' m)|) * ‖w' m‖ ^ 2 +
          (1 / 2) * ∑ r : Fin N, (∑ m ∈ Finset.univ.erase r, |H (s' m - s' r)|) * ‖w' r‖ ^ 2 := by
        simp_rw [fun m r ↦ show |H (s' r - s' m)| * ((‖w' m‖ ^ 2 + ‖w' r‖ ^ 2) / 2) =
            ((|H (s' r - s' m)| * ‖w' m‖ ^ 2) + (|H (s' r - s' m)| * ‖w' r‖ ^ 2)) / 2 by ring,
          ← Finset.sum_div, Finset.sum_add_distrib, add_div, hsymm, one_div_mul_eq_div,
          Finset.sum_mul]
    _ ≤ (1 / 2) * ∑ m : Fin N, ((2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2))) *
            ‖w' m‖ ^ 2 + (1 / 2) * ∑ r : Fin N, ((2 * L / Real.pi) *
              (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2))) * ‖w' r‖ ^ 2 := by
        gcongr with m _ r _; exacts [hrow m, hrow r]
    _ = _ := by rw [← Finset.mul_sum]; ring

private lemma abs_weighted_norm_exp_sum_sq_sub_le {L δ : ℝ} {s : ι → ℝ} (F : Finset ι)
    (hδ : 0 < δ) (hL : 2 * Real.pi / δ < L)
    (hsep : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → δ ≤ |s j - s k|) (w : ι → U) :
    |(∫ t in (-L / 2)..(L / 2), Real.cos (Real.pi * t / L) *
          ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2) -
      (2 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2| ≤
      (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) * ∑ k ∈ F, ‖w k‖ ^ 2 := by
  obtain ⟨e, hgap⟩ := exists_orderEquiv_gap_of_sep F s hδ hsep
  let s' : Fin F.card → ℝ := fun m ↦ s (e m).val; let w' : Fin F.card → U := fun m ↦ w (e m).val
  simp_rw [show ∀ t : ℝ, ∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k =
      ∑ m : Fin F.card, Complex.exp (Complex.I * (s' m : ℂ) * (t : ℂ)) • w' m from fun t ↦ by
    rw [← Finset.sum_attach F]; exact (Equiv.sum_comp e fun x : {k : ι // k ∈ F} ↦
      Complex.exp (Complex.I * (s x.val : ℂ) * (t : ℂ)) • w x.val).symm,
    show ∑ k ∈ F, ‖w k‖ ^ 2 = ∑ m : Fin F.card, ‖w' m‖ ^ 2 from by
      rw [← Finset.sum_attach F]
      exact (Equiv.sum_comp e fun x : {k : ι // k ∈ F} ↦ ‖w x.val‖ ^ 2).symm]
  exact abs_weighted_norm_exp_sum_sq_sub_le_fin hδ hL hgap w'

private lemma integral_shift_center (a τ : ℝ) (s : ι → ℝ) (u : ι → U) (F : Finset ι) :
    (∫ t in a..(a + τ), ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2) =
      ∫ t in (-τ / 2)..(τ / 2), ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) •
        (Complex.exp (Complex.I * (s k : ℂ) * ((a + τ / 2 : ℝ) : ℂ)) • u k)‖ ^ 2 := by
  have hcomp := intervalIntegral.integral_comp_add_right (f := fun t : ℝ ↦
      ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2)
    (a := -τ / 2) (b := τ / 2) (a + τ / 2)
  rw [show -τ / 2 + (a + τ / 2) = a by ring, show τ / 2 + (a + τ / 2) = a + τ by ring] at hcomp
  rw [← hcomp]; refine intervalIntegral.integral_congr fun t _ ↦ ?_; congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma sum_norm_phase_shift_sq (c : ℝ) (s : ι → ℝ) (u : ι → U) (F : Finset ι) :
    (∑ k ∈ F, ‖Complex.exp (Complex.I * (s k : ℂ) * (c : ℂ)) • u k‖ ^ 2) = ∑ k ∈ F, ‖u k‖ ^ 2 :=
  Finset.sum_congr rfl fun k _ ↦ by
    rw [norm_smul, show Complex.I * (s k : ℂ) * (c : ℂ) = ((s k * c : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Canonical finite-sum Ingham lower bound on `[a, a + τ]` with `Finset` separation. -/
theorem ingham_lower_bound_finset_of_sep {τ δ : ℝ} {s : ι → ℝ} (a : ℝ) (F : Finset ι)
    (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ)
    (hsep : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → δ ≤ |s j - s k|) (u : ι → U) :
    inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2 ≤
      ∫ t in a..(a + τ),
        ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2 := by
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  let w : ι → U := fun k ↦ Complex.exp (Complex.I * (s k : ℂ) * ((a + τ / 2 : ℝ) : ℂ)) • u k
  rw [integral_shift_center a τ s u F, ← sum_norm_phase_shift_sq (a + τ / 2) s u F]
  have hcore := (abs_sub_le_iff.mp (abs_weighted_norm_exp_sum_sq_sub_le F hδ hτ hsep w)).2
  have hlow : inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖w k‖ ^ 2 ≤ ∫ t in (-τ / 2)..(τ / 2),
      Real.cos (Real.pi * t / τ) *
        ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2 := by
    rw [inghamIntervalLowerConst_def]; linarith
  exact hlow.trans (intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable
      (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun _ _ ↦
    mul_le_of_le_one_left (sq_nonneg _) (Real.cos_le_one _))

/-- **Ingham's sharp lower bound for finite Hilbert-space exponential sums** (Ingham 1936). -/
theorem ingham_lower_bound_finset {τ δ : ℝ} {s : ι → ℝ} (a : ℝ)
    (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s)
    (u : ι → U) (F : Finset ι) :
    inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2 ≤
      ∫ t in a..(a + τ),
        ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2 :=
  ingham_lower_bound_finset_of_sep a F hδ hτ (fun _ _ _ _ hjk ↦ hs.le_abs_sub hjk) u

/-- General cosine-kernel Bessel upper bound on `[a, a + τ]` for `L > 2π / δ`, `τ ≤ L`. -/
theorem ingham_upper_bound_finset_of_cos_le {a τ δ L c_cos : ℝ} {s : ι → ℝ} (F : Finset ι)
    (hδ : 0 < δ) (hτ : 0 < τ) (hL : 2 * Real.pi / δ < L) (hτL : τ ≤ L) (hc_pos : 0 < c_cos)
    (hc_cos : ∀ t ∈ Set.Icc (-τ / 2) (τ / 2), c_cos ≤ Real.cos (Real.pi * t / L))
    (hsep : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → δ ≤ |s j - s k|) (u : ι → U) :
    (∫ t in a..(a + τ),
      ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2) ≤
      (4 * L / (Real.pi * c_cos)) * ∑ k ∈ F, ‖u k‖ ^ 2 := by
  have hpi := Real.pi_pos; have hL_pos : 0 < L := lt_trans (by positivity) hL
  let w : ι → U := fun k ↦ Complex.exp (Complex.I * (s k : ℂ) * ((a + τ / 2 : ℝ) : ℂ)) • u k
  rw [integral_shift_center a τ s u F, ← sum_norm_phase_shift_sq (a + τ / 2) s u F]
  let Φ : ℝ → ℝ := fun t ↦ Real.cos (Real.pi * t / L) *
    ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2
  have hstep1 : (∫ t in (-τ / 2)..(τ / 2),
      ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • w k‖ ^ 2) ≤
      c_cos⁻¹ * ∫ t in (-τ / 2)..(τ / 2), Φ t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable
      (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
    dsimp [Φ]; rw [← mul_assoc]; refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [← inv_mul_cancel₀ hc_pos.ne']
    exact mul_le_mul_of_nonneg_left (hc_cos t ht) (inv_nonneg.mpr hc_pos.le)
  have hstep2 : (∫ t in (-τ / 2)..(τ / 2), Φ t) ≤ ∫ t in (-L / 2)..(L / 2), Φ t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦
        mul_nonneg (cos_pi_mul_div_nonneg hL_pos ⟨ht.1.le, ht.2⟩) (sq_nonneg _)))
      ((by fun_prop : Continuous Φ).intervalIntegrable _ _)
  have hcore := (abs_sub_le_iff.mp (abs_weighted_norm_exp_sum_sq_sub_le F hδ hL hsep w)).1
  have hfrac : 4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2) ≤ 1 := by
    have := (div_lt_iff₀ hδ).mp hL; exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hstep3 : (∫ t in (-L / 2)..(L / 2), Φ t) ≤ (4 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2 := by
    have hle : (2 * L / Real.pi) * (4 * Real.pi ^ 2 / (L ^ 2 * δ ^ 2)) * ∑ k ∈ F, ‖w k‖ ^ 2 ≤
        (2 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrac (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [Φ]
    linarith [show 2 * L / Real.pi * ∑ k ∈ F, ‖w k‖ ^ 2 +
        2 * L / Real.pi * ∑ k ∈ F, ‖w k‖ ^ 2 = (4 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2 by ring]
  calc _ ≤ c_cos⁻¹ * ∫ t in (-L / 2)..(L / 2), Φ t :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hc_pos.le))
    _ ≤ c_cos⁻¹ * ((4 * L / Real.pi) * ∑ k ∈ F, ‖w k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep3 (inv_nonneg.mpr hc_pos.le)
    _ = (4 * L / (Real.pi * c_cos)) * ∑ k ∈ F, ‖w k‖ ^ 2 := by
        rw [← mul_assoc]; congr 1; field_simp [hpi.ne', hc_pos.ne']

/-- **Uniform Bessel upper bound for finite Hilbert-space exponential sums**. -/
theorem ingham_upper_bound_finset {τ δ : ℝ} {s : ι → ℝ} (a : ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : IsUniformlySeparated δ s)
    (u : ι → U) (F : Finset ι) :
    (∫ t in a..(a + τ),
      ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2) ≤
      inghamIntervalUpperConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2 := by
  have hpi := Real.pi_pos; set L : ℝ := 3 * τ / 2 + 2 * Real.pi / δ
  have hL : 2 * Real.pi / δ < L := by dsimp [L]; linarith
  have hτL : τ ≤ L := by dsimp [L]; linarith [div_pos (mul_pos two_pos hpi) hδ]
  have hcos : ∀ t ∈ Set.Icc (-τ / 2) (τ / 2), (1 / 2 : ℝ) ≤ Real.cos (Real.pi * t / L) :=
    fun t ht ↦ by
      have ht_abs : |t| ≤ L / 3 := (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans
        (by dsimp [L]; linarith [div_pos (mul_pos two_pos hpi) hδ])
      linarith [one_le_two_mul_cos_pi_mul_div (lt_trans (by positivity) hL) ht_abs]
  refine (ingham_upper_bound_finset_of_cos_le F hδ hτ hL hτL (by norm_num) hcos
    (fun _ _ _ _ hjk ↦ hs.le_abs_sub hjk) u).trans_eq ?_
  congr 1; rw [inghamIntervalUpperConst_def]; dsimp [L]; field_simp [hpi.ne', hδ.ne']; ring

/-- Combined two-sided Ingham inequality for finite Hilbert-space exponential sums when
`0 < δ` and `2 * π / δ < τ`. -/
theorem ingham_bounds_finset {τ δ : ℝ} {s : ι → ℝ} (a : ℝ)
    (hδ : 0 < δ) (hτ : 2 * Real.pi / δ < τ) (hs : IsUniformlySeparated δ s)
    (u : ι → U) (F : Finset ι) :
    inghamIntervalLowerConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2 ≤
        (∫ t in a..(a + τ),
          ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2) ∧
      (∫ t in a..(a + τ),
        ‖∑ k ∈ F, Complex.exp (Complex.I * (s k : ℂ) * (t : ℂ)) • u k‖ ^ 2) ≤
        inghamIntervalUpperConst τ δ * ∑ k ∈ F, ‖u k‖ ^ 2 :=
  ⟨ingham_lower_bound_finset a hδ hτ hs u F,
    ingham_upper_bound_finset a hδ (lt_trans (by positivity) hτ) hs u F⟩

end HilbertFinsetCore

end CosineKernelCore

/-! ### 4. Tent Kernel and Ingham Upper Bound -/

section UpperBound

/-- Tent (Fejér-type) kernel `w(t) = max (1 - |t|) 0`, supported on `[-1, 1]`. -/
@[expose] def tentKernel (t : ℝ) : ℝ := max (1 - |t|) 0

/-- Definitional unfolding of `Fourier.tentKernel`. -/
theorem tentKernel_def (t : ℝ) : tentKernel t = max (1 - |t|) 0 := rfl

@[simp] theorem tentKernel_zero : tentKernel 0 = 1 := by simp [tentKernel_def]

/-- `tentKernel` is everywhere nonnegative. -/
theorem tentKernel_nonneg (t : ℝ) : 0 ≤ tentKernel t := le_max_right _ _

/-- `tentKernel` is bounded below by `1 / 2` on `[-1 / 2, 1 / 2]`. -/
theorem half_le_tentKernel {t : ℝ} (ht : |t| ≤ 1 / 2) : 1 / 2 ≤ tentKernel t :=
  le_max_of_le_left (by linarith)

/-- `tentKernel` vanishes for `1 ≤ |t|`. -/
theorem tentKernel_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : tentKernel t = 0 :=
  max_eq_right (by linarith)

/-- `tentKernel` is continuous on `ℝ`. -/
theorem continuous_tentKernel : Continuous tentKernel := by unfold tentKernel; fun_prop

/-- `tentKernel` is integrable on `ℝ`. -/
theorem integrable_tentKernel : Integrable tentKernel := by
  refine continuous_tentKernel.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun t ht ↦ ?_)
  by_contra hmem; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
  exact ht (tentKernel_eq_zero_of_one_le_abs (hmem.elim
    (fun h ↦ le_trans (by linarith) (neg_le_abs t)) (fun h ↦ h.le.trans (le_abs_self t))))

private lemma intervalIntegral_one_sub_mul_cos_zero_one (η : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (2 * Real.pi * η * t) =
      Real.sinc (Real.pi * η) ^ 2 / 2 := by
  by_cases hη : η = 0
  · subst hη; simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - t) t :=
      fun t _ ↦ ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
  · set a : ℝ := 2 * Real.pi * η
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hη
    let F : ℝ → ℝ := fun t ↦ (1 - t) * Real.sin (a * t) / a - Real.cos (a * t) / a ^ 2
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * Real.cos (a * t)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a t := by
          simpa using (hasDerivAt_id t).const_mul a
        refine ((h1.mul ((Real.hasDerivAt_sin (a * t)).comp t hlin)).div_const a |>.sub
          (((Real.hasDerivAt_cos (a * t)).comp t hlin).div_const (a ^ 2))).congr_deriv ?_
        dsimp only [Function.comp_def]; field_simp [ha]; ring
    rw [show (fun t : ℝ ↦ (1 - t) * Real.cos (2 * Real.pi * η * t)) =
          fun t ↦ (1 - t) * Real.cos (a * t) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hcos_sq : 1 - Real.cos a = 2 * Real.sin (Real.pi * η) ^ 2 := by
      rw [show a = 2 * (Real.pi * η) by simp [a]; ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * η)]
    have hpiη : Real.pi * η ≠ 0 := mul_ne_zero Real.pi_ne_zero hη
    rw [show F 1 = -Real.cos a / a ^ 2 by simp [F, neg_div],
      show F 0 = -1 / a ^ 2 by simp [F, neg_div], Real.sinc_of_ne_zero hpiη,
      show -Real.cos a / a ^ 2 - -1 / a ^ 2 = (1 - Real.cos a) / a ^ 2 by ring,
      hcos_sq, show a = 2 * (Real.pi * η) by simp [a]; ring]; field_simp [hpiη]

/-- Explicit interval-integral identity for the tent kernel against a complex exponential:
`∫ t in (-1)..1, (tentKernel t : ℂ) * exp (2π i η t) = Real.sinc (π * η) ^ 2`. -/
theorem integral_tentKernel_mul_cexp (η : ℝ) :
    ∫ t in (-1 : ℝ)..1, (tentKernel t : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) =
        ((Real.sinc (Real.pi * η) ^ 2 : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦
    (tentKernel t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    ((continuous_ofReal.comp continuous_tentKernel).mul (by fun_prop)).intervalIntegrable a b
  change ∫ t in (-1 : ℝ)..1, f t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1)]
  have hneg : ∫ t in (-1 : ℝ)..0, f t = ∫ t in (0 : ℝ)..1,
      ((1 - t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) := by
    have hsub := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1)
    rw [neg_zero] at hsub; rw [← hsub]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htk : tentKernel (-t) = 1 - t := by
      rw [tentKernel_def, abs_neg, abs_of_nonneg ht.1]; exact max_eq_left (by linarith [ht.2])
    dsimp only [f]; rw [htk]; congr 2; push_cast; ring
  have hpos : ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1,
      ((1 - t : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htk : tentKernel t = 1 - t := by
      rw [tentKernel_def, abs_of_nonneg ht.1]; exact max_eq_left (by linarith [ht.2])
    dsimp only [f]; rw [htk]
  rw [hneg, hpos, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hcos : (fun t : ℝ ↦
      ((1 - t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) +
      ((1 - t : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ (((2 : ℝ) * ((1 - t) * Real.cos (2 * Real.pi * η * t)) : ℝ) : ℂ) := by
    ext t; rw [show -2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ) =
          ((-(2 * Real.pi * η * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ) =
          ((2 * Real.pi * η * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hcos, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral_one_sub_mul_cos_zero_one]; congr 1; ring

/-- The Fourier transform of `tentKernel` is `Real.sinc (π * η) ^ 2`. -/
theorem fourier_tentKernel_eq (η : ℝ) :
    𝓕 (fun t : ℝ ↦ (tentKernel t : ℂ)) η = ((Real.sinc (Real.pi * η) ^ 2 : ℝ) : ℂ) := by
  have h1 : 𝓕 (fun t : ℝ ↦ (tentKernel t : ℂ)) η = ∫ t : ℝ, (tentKernel t : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((-η) * t : ℝ) : ℂ)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  have hsupp : ∫ t : ℝ, (tentKernel t : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((-η) * t : ℝ) : ℂ)) =
      ∫ t in Set.Ioc (-1 : ℝ) 1, (tentKernel t : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((-η) * t : ℝ) : ℂ)) := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    simp [tentKernel_eq_zero_of_one_le_abs (ht.elim
      (fun h ↦ le_trans (by linarith) (neg_le_abs t)) (fun h ↦ h.le.trans (le_abs_self t)))]
  rw [h1, hsupp, ← intervalIntegral.integral_of_le (by norm_num),
    integral_tentKernel_mul_cexp (-η), mul_neg, Real.sinc_neg]

/-- Summing `Real.sinc (π * (ξ j - ξ k)) ^ 2` over a `δ`-separated finite set `S` yields at most
`1 + 1 / (3 * δ ^ 2)`. -/
theorem sum_sinc_sq_le_of_separated {ι : Type*} (S : Finset ι) (ξ : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) {j : ι} (hj : j ∈ S) :
    ∑ k ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 ≤ 1 + 1 / (3 * δ ^ 2) := by
  obtain ⟨e, hgap⟩ := exists_orderEquiv_gap_of_sep S ξ hδ hsep
  let a : Fin S.card := e.symm ⟨j, hj⟩; have ha_eq : ξ (e a).val = ξ j := by simp [a]
  rw [show ∑ k ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 =
      ∑ b : Fin S.card, Real.sinc (Real.pi * (ξ j - ξ (e b).val)) ^ 2 by
    rw [← Finset.sum_attach S]; exact (Equiv.sum_comp e fun x : {k : ι // k ∈ S} ↦
      Real.sinc (Real.pi * (ξ j - ξ x.val)) ^ 2).symm,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), ha_eq, sub_self, mul_zero,
    Real.sinc_zero, one_pow]
  have hterm : ∀ b ∈ Finset.univ.erase a, Real.sinc (Real.pi * (ξ j - ξ (e b).val)) ^ 2 ≤
      (1 / (Real.pi ^ 2 * δ ^ 2)) * ((1 : ℝ) / (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) ^ 2) :=
    fun b hb ↦ by
      have hdist : (0 : ℝ) < (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) := Nat.cast_pos.mpr
        (Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h ↦
          (Finset.mem_erase.mp hb).1 (Fin.ext (by omega))))
      have hab_gap : (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) * δ ≤ |ξ j - ξ (e b).val| := by
        simpa [ha_eq, abs_sub_comm] using hgap a b
      have hne0 : ξ j - ξ (e b).val ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hab_gap; linarith [mul_pos hdist hδ]
      have hsinc : Real.sinc (Real.pi * (ξ j - ξ (e b).val)) ^ 2 ≤
          1 / (Real.pi ^ 2 * |ξ j - ξ (e b).val| ^ 2) := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hne0), div_pow, sq_abs]
        refine div_le_div₀ zero_le_one ?_ (by positivity) (le_of_eq (by ring))
        rw [← sq_abs (Real.sin _)]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
      exact hsinc.trans <| (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hab_gap 2) (sq_nonneg _))).trans_eq (by ring)
  have hzeta := sum_fin_erase_natAbs_le a (g := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)
    (fun _ _ ↦ by positivity) ((Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega) :
        Finset.Ico 1 S.card ⊆ Finset.range (S.card + 1)) fun _ _ _ ↦ by positivity).trans
      (sum_le_hasSum (Finset.range (S.card + 1)) (fun _ _ ↦ by positivity) hasSum_zeta_two))
  have hoff : ∑ b ∈ Finset.univ.erase a, Real.sinc (Real.pi * (ξ j - ξ (e b).val)) ^ 2 ≤
      1 / (3 * δ ^ 2) := calc
    _ ≤ (1 / (Real.pi ^ 2 * δ ^ 2)) * ∑ b ∈ Finset.univ.erase a,
          (1 : ℝ) / (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (1 / (Real.pi ^ 2 * δ ^ 2)) * (2 * (Real.pi ^ 2 / 6)) :=
        mul_le_mul_of_nonneg_left hzeta (by positivity)
    _ = 1 / (3 * δ ^ 2) := by have := Real.pi_ne_zero; field_simp; ring
  linarith

private lemma ingham_upper_bound_centered {ι : Type*} (S : Finset ι) (d : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 ≤
      inghamUpperConst δ * ∑ k ∈ S, ‖d k‖ ^ 2 := by
  have hc := (continuous_inghamExpSum S d ξ).norm.pow 2
  have h1 : ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 ≤
      2 * ∫ u in (-1 / 2 : ℝ)..(1 / 2), tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      (((continuous_tentKernel.mul hc).const_mul 2).intervalIntegrable _ _) fun u hu ↦ ?_
    have hw : (1 : ℝ) ≤ 2 * tentKernel u := by
      linarith [half_le_tentKernel (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have h2 : ∫ u in (-1 / 2 : ℝ)..(1 / 2), tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2 ≤
      ∫ u in (-1 : ℝ)..1, tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u _ ↦
        mul_nonneg (tentKernel_nonneg u) (sq_nonneg _)))
      ((continuous_tentKernel.mul hc).intervalIntegrable (-1) 1)
  let g : ι → ι → ℝ → ℝ := fun j k u ↦ ((d j * starRingEnd ℂ (d k)) * ((tentKernel u : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ)))).re
  have hce : ∀ j k : ι, Continuous fun u : ℝ ↦ (tentKernel u : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ)) :=
    fun _ _ ↦ (Complex.continuous_ofReal.comp continuous_tentKernel).mul (by fun_prop)
  have hg_cont : ∀ j k : ι, Continuous (g j k) :=
    fun j k ↦ Complex.continuous_re.comp (continuous_const.mul (hce j k))
  have hexpand : ∫ u in (-1 : ℝ)..1, tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2 =
      ∑ j ∈ S, ∑ k ∈ S, (d j * starRingEnd ℂ (d k)).re * Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 := by
    rw [show (fun u : ℝ ↦ tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2) = fun u : ℝ ↦ ∑ j ∈ S,
          ∑ k ∈ S, g j k u from funext fun u ↦ by
          simp_rw [norm_inghamExpSum_sq_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl
            fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              dsimp [g]; rw [← Complex.re_ofReal_mul]; congr 1; ring,
      intervalIntegral.integral_finsetSum (μ := volume) (f := fun j u ↦ ∑ k ∈ S, g j k u)
        fun j _ ↦ (show (∑ k ∈ S, g j k) = fun u ↦ ∑ k ∈ S, g j k u from funext fun _ ↦ by simp) ▸
          IntervalIntegrable.sum S fun k _ ↦ (hg_cont j k).intervalIntegrable (-1) 1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (μ := volume) (f := g j) fun k _ ↦
      (hg_cont j k).intervalIntegrable (-1) 1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hre := intervalIntegral.intervalIntegral_re (μ := volume)
      (((hce j k).intervalIntegrable (-1 : ℝ) 1).const_mul (d j * starRingEnd ℂ (d k)))
    simp only [intervalIntegral.integral_const_mul, RCLike.re_to_complex] at hre
    rw [show (fun u ↦ g j k u) = fun u ↦ ((d j * starRingEnd ℂ (d k)) * ((tentKernel u : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ)))).re from rfl,
      hre, integral_tentKernel_mul_cexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hs : ∀ a ∈ S, (‖d a‖ ^ 2 / 2) * ∑ b ∈ S, Real.sinc (Real.pi * (ξ a - ξ b)) ^ 2 ≤
      ((1 + 1 / (3 * δ ^ 2)) / 2) * ‖d a‖ ^ 2 := fun a ha ↦ by
    linarith [mul_le_mul_of_nonneg_left (sum_sinc_sq_le_of_separated S ξ hδ hsep ha)
      (by positivity : 0 ≤ ‖d a‖ ^ 2 / 2)]
  have hbound : ∑ j ∈ S, ∑ k ∈ S, (d j * starRingEnd ℂ (d k)).re *
      Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 ≤ (1 + 1 / (3 * δ ^ 2)) * ∑ k ∈ S, ‖d k‖ ^ 2 := calc
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, ((‖d j‖ ^ 2 + ‖d k‖ ^ 2) / 2) * Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (by
          have := (Complex.re_le_norm (d j * starRingEnd ℂ (d k))).trans_eq
            (by rw [norm_mul, Complex.norm_conj])
          nlinarith [sq_nonneg (‖d j‖ - ‖d k‖)]) (sq_nonneg _)
    _ = (∑ j ∈ S, (‖d j‖ ^ 2 / 2) * ∑ k ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2) +
          (∑ k ∈ S, (‖d k‖ ^ 2 / 2) * ∑ j ∈ S, Real.sinc (Real.pi * (ξ k - ξ j)) ^ 2) := by
        simp_rw [add_div, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show ξ j - ξ k = -(ξ k - ξ j) by ring, mul_neg, Real.sinc_neg]
    _ ≤ (∑ j ∈ S, ((1 + 1 / (3 * δ ^ 2)) / 2) * ‖d j‖ ^ 2) +
          (∑ k ∈ S, ((1 + 1 / (3 * δ ^ 2)) / 2) * ‖d k‖ ^ 2) :=
        add_le_add (Finset.sum_le_sum hs) (Finset.sum_le_sum hs)
    _ = (1 + 1 / (3 * δ ^ 2)) * ∑ k ∈ S, ‖d k‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  rw [inghamUpperConst_def]; linarith [h1, h2, hexpand, hbound]

/-- Centering and phase-absorption identity reducing `∫ t in Icc h (h + 1), ‖inghamExpSum‖^2`
to `[-1 / 2, 1 / 2]` while preserving termwise coefficient norms. -/
theorem integral_Icc_unit_norm_inghamExpSum_sq {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (ξ : ι → ℝ) (h : ℝ) :
    (∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S (fun k ↦ c k *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ k * (h + 1 / 2) : ℝ) : ℂ))) ξ u‖ ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    show h = (-1 / 2 : ℝ) + (h + 1 / 2) by ring,
    show (-1 / 2 : ℝ) + (h + 1 / 2) + 1 = (1 / 2 : ℝ) + (h + 1 / 2) by ring,
    ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [inghamExpSum_add, show (-1 / 2 : ℝ) + (h + 1 / 2) + 1 / 2 = h + 1 / 2 by ring]

/-- **Quantitative Ingham upper bound**: for `δ > 0`, any finite `δ`-separated `ξ` on `S`,
complex coefficients `c`, and `h : ℝ`,
`∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 ≤ inghamUpperConst δ * ∑ k ∈ S, ‖c k‖ ^ 2`. -/
theorem ingham_upper_bound {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    ∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 ≤
      inghamUpperConst δ * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  let d : ι → ℂ := fun k ↦
    c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * (h + 1 / 2) : ℝ) : ℂ))
  have hd_norm : ∑ k ∈ S, ‖d k‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
    dsimp [d]; rw [norm_mul, show 2 * Real.pi * Complex.I * ((ξ k * (h + 1 / 2) : ℝ) : ℂ) =
      ((2 * Real.pi * (ξ k * (h + 1 / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [integral_Icc_unit_norm_inghamExpSum_sq, ← hd_norm]
  exact ingham_upper_bound_centered S d ξ hδ hsep

/-- Negative-sign version of **Ingham's upper bound** for `∑ k ∈ S, c k * exp (-2π i ξ k t)`. -/
theorem ingham_upper_bound_neg {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    ∫ t in Set.Icc h (h + 1),
        ‖∑ k ∈ S, c k * Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))‖ ^ 2 ≤
      inghamUpperConst δ * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  simpa only [inghamExpSum_neg_freq] using ingham_upper_bound S c (-ξ) hδ (fun j hj k hk hne ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hsep j hj k hk hne) h

/-- Jam–Saba upper bound corollary for `1 ≤ δ`:
`∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 ≤ (2 * (δ + 1) / δ) * ∑ k ∈ S, ‖c k‖ ^ 2`. -/
theorem ingham_upper_bound_ge_one {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 1 ≤ δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    ∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 ≤
      (2 * (δ + 1) / δ) * ∑ k ∈ S, ‖c k‖ ^ 2 :=
  (ingham_upper_bound S c ξ (by linarith) hsep h).trans (mul_le_mul_of_nonneg_right
    (inghamUpperConst_le_jamSaba hδ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Negative-sign Jam–Saba upper bound corollary for `1 ≤ δ`. -/
theorem ingham_upper_bound_ge_one_neg {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 1 ≤ δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    ∫ t in Set.Icc h (h + 1),
        ‖∑ k ∈ S, c k * Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))‖ ^ 2 ≤
      (2 * (δ + 1) / δ) * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  simpa only [inghamExpSum_neg_freq] using ingham_upper_bound_ge_one S c (-ξ) hδ
    (fun _ hj _ hk hne ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hsep _ hj _ hk hne) h

end UpperBound

/-! ### 5. Cosine Window and Sign-Changing Lower Kernel -/

section CosineWindow

/-- Compactly supported cosine profile `u(η) = cos (π η) * 1_{[-1/2, 1/2]}(η)`. -/
@[expose] def inghamCosProfile (η : ℝ) : ℂ :=
  if |η| ≤ 1 / 2 then (Real.cos (Real.pi * η) : ℂ) else 0

/-- Definitional unfolding of `Fourier.inghamCosProfile`. -/
theorem inghamCosProfile_def (η : ℝ) :
    inghamCosProfile η = if |η| ≤ 1 / 2 then (Real.cos (Real.pi * η) : ℂ) else 0 := rfl

@[simp] theorem inghamCosProfile_zero : inghamCosProfile 0 = 1 := by norm_num [inghamCosProfile_def]

/-- Derivative-paired sine profile `v(η) = (i / 2) * sin (π η) * 1_{[-1/2, 1/2]}(η)`. -/
@[expose] def inghamSinProfile (η : ℝ) : ℂ :=
  if |η| ≤ 1 / 2 then (Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ) else 0

/-- Definitional unfolding of `Fourier.inghamSinProfile`. -/
theorem inghamSinProfile_def (η : ℝ) : inghamSinProfile η =
    if |η| ≤ 1 / 2 then (Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ) else 0 := rfl

@[simp] theorem inghamSinProfile_zero : inghamSinProfile 0 = 0 := by norm_num [inghamSinProfile_def]

/-- Ingham's Fourier cosine window `w(t) = 𝓕 inghamCosProfile t`. -/
@[expose] def inghamCosWindow (t : ℝ) : ℂ := 𝓕 inghamCosProfile t

/-- Definitional unfolding of `Fourier.inghamCosWindow`. -/
theorem inghamCosWindow_def (t : ℝ) : inghamCosWindow t = 𝓕 inghamCosProfile t := rfl

private lemma mem_Icc_half_iff_abs_le (η : ℝ) :
    η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ↔ |η| ≤ 1 / 2 :=
  ⟨fun h ↦ abs_le.mpr ⟨by linarith [h.1], h.2⟩,
    fun h ↦ ⟨by linarith [(abs_le.mp h).1], (abs_le.mp h).2⟩⟩

private lemma profile_aesm_integrable_memLp {f : ℝ → ℂ} (hf_cont : Continuous f) :
    let g : ℝ → ℂ := fun η ↦ if |η| ≤ 1 / 2 then f η else 0
    AEStronglyMeasurable g ∧ Integrable g ∧ MemLp g 2 := by
  intro g; have hge : g = (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f := by
    ext η; by_cases h : |η| ≤ 1 / 2
    · rw [Set.indicator_of_mem ((mem_Icc_half_iff_abs_le η).mpr h)]; exact ite_eq_left h
    · rw [Set.indicator_of_notMem fun hc ↦ h ((mem_Icc_half_iff_abs_le η).mp hc)]
      exact ite_eq_right h
  have hm : AEStronglyMeasurable g := hge ▸ hf_cont.aestronglyMeasurable.indicator measurableSet_Icc
  have hsq : (fun η ↦ ‖g η‖ ^ 2) =
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun η ↦ ‖f η‖ ^ 2) := by
    ext η; rw [hge]; by_cases hmη : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · simp only [Set.indicator_of_mem hmη]
    · simp only [Set.indicator_of_notMem hmη, norm_zero, zero_pow two_ne_zero]
  exact ⟨hm, hge ▸ hf_cont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc,
    (memLp_two_iff_integrable_sq_norm hm).mpr (hsq ▸
      (hf_cont.norm.pow 2).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc)⟩

private lemma cosP : AEStronglyMeasurable inghamCosProfile ∧ Integrable inghamCosProfile ∧
    MemLp inghamCosProfile 2 := profile_aesm_integrable_memLp (by fun_prop)

private lemma sinP : AEStronglyMeasurable inghamSinProfile ∧ Integrable inghamSinProfile ∧
    MemLp inghamSinProfile 2 := profile_aesm_integrable_memLp (by fun_prop)

private lemma fourier_Icc_half_eq {g f : ℝ → ℂ} (hg_on : ∀ η, |η| ≤ 1 / 2 → g η = f η)
    (hg_off : ∀ η, ¬ |η| ≤ 1 / 2 → g η = 0) (t : ℝ) : 𝓕 g t = ∫ η in (-1 / 2 : ℝ)..(1 / 2),
      f η * Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (f := fun η ↦ Complex.exp ((-2 * Real.pi * η * t : ℝ) * Complex.I) • g η) fun η hη ↦ by
      rw [hg_off η fun h ↦ hη ((mem_Icc_half_iff_abs_le η).mpr h), smul_zero],
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr fun η hη ↦ ?_; rw [Set.uIcc_of_le (by norm_num)] at hη
  rw [hg_on η ((mem_Icc_half_iff_abs_le η).mp hη), smul_eq_mul, mul_comm]; congr 2; push_cast; ring

private lemma mul_inghamCosWindow_eq_fourier_inghamSinProfile (t : ℝ) :
    (t : ℂ) * inghamCosWindow t = 𝓕 inghamSinProfile t := by
  have hFsin : 𝓕 inghamSinProfile t = ∫ η in (-1 / 2 : ℝ)..(1 / 2), ((Complex.I / 2) *
      (Real.sin (Real.pi * η) : ℂ)) * Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) :=
    fourier_Icc_half_eq (fun _ h ↦ ite_eq_left h) (fun _ h ↦ ite_eq_right h) t
  have hWcos : inghamCosWindow t = ∫ η in (-1 / 2 : ℝ)..(1 / 2), (Real.cos (Real.pi * η) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) :=
    fourier_Icc_half_eq (fun _ h ↦ ite_eq_left h) (fun _ h ↦ ite_eq_right h) t
  by_cases ht : t = 0
  · subst ht; rw [Complex.ofReal_zero, zero_mul, hFsin, intervalIntegral.integral_congr
        (g := fun η : ℝ ↦ (Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ)) fun η _ ↦ by
      simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one],
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hd : ∀ η ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ -Real.cos (Real.pi * x) / Real.pi) (Real.sin (Real.pi * η)) η :=
      fun η _ ↦ (((Real.hasDerivAt_cos (Real.pi * η)).comp η (by
        simpa using (hasDerivAt_id η).const_mul Real.pi)).neg.div_const Real.pi).congr_deriv
          (by field_simp [Real.pi_ne_zero])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
        (by fun_prop) _ _), show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]; simp
  · let a : ℂ := -2 * Real.pi * Complex.I * (t : ℂ)
    have ha : a ≠ 0 := by simp [a, Real.pi_ne_zero, Complex.I_ne_zero, ht]
    let u : ℝ → ℂ := fun η ↦ (Real.cos (Real.pi * η) : ℂ)
    let u' : ℝ → ℂ := fun η ↦ -(Real.pi : ℂ) * (Real.sin (Real.pi * η) : ℂ)
    let v : ℝ → ℂ := fun η ↦ Complex.exp (a * (η : ℂ)) / a
    let v' : ℝ → ℂ := fun η ↦ Complex.exp (a * (η : ℂ))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := u) (u' := u') (v := v) (v' := v') (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (fun η _ ↦ (((Real.hasDerivAt_cos (Real.pi * η)).comp η (by
        simpa using (hasDerivAt_id η).const_mul Real.pi)).ofReal_comp).congr_deriv
          (by dsimp [u']; push_cast; ring))
      (fun η _ ↦ (((hasDerivAt_id η).ofReal_comp.const_mul a).cexp.div_const a).congr_deriv
        (by dsimp [v']; simp only [mul_one]; exact mul_div_cancel_right₀ _ ha))
      ((by fun_prop : Continuous u').intervalIntegrable _ _)
      ((by fun_prop : Continuous v').intervalIntegrable _ _)
    have hu1 : u (1 / 2) = 0 := by
      simp only [u, mul_one_div, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hu2 : u (-1 / 2) = 0 := by
      simp only [u, neg_div, mul_neg, mul_one_div, Real.cos_neg, Real.cos_pi_div_two,
        Complex.ofReal_zero]
    rw [hu1, hu2, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hlhs : inghamCosWindow t = ∫ η in (-1 / 2 : ℝ)..(1 / 2), u η * v' η := by
      rw [hWcos]; exact intervalIntegral.integral_congr fun η _ ↦ by
        simp only [u, v', a]; congr 2; push_cast; ring
    have hrhs : -∫ η in (-1 / 2 : ℝ)..(1 / 2), u' η * v η = (t : ℂ)⁻¹ * 𝓕 inghamSinProfile t := by
      rw [hFsin, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_; simp only [u', v, a]
      rw [show Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (η : ℂ)) by congr 1; push_cast; ring]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Complex.ofReal_ne_zero.mpr ht, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hlhs, hibp, hrhs, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_mul]

private lemma norm_inghamCosWindow_le (t : ℝ) : ‖inghamCosWindow t‖ ≤ 2 / Real.pi := by
  rw [inghamCosWindow_def, fourier_Icc_half_eq (g := inghamCosProfile) (f := fun η ↦
    (Real.cos (Real.pi * η) : ℂ)) (fun _ h ↦ ite_eq_left h) (fun _ h ↦ ite_eq_right h) t]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq ?_
  have hd : ∀ η ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x) / Real.pi) (Real.cos (Real.pi * η)) η :=
    fun η _ ↦ (((Real.hasDerivAt_sin (Real.pi * η)).comp η (by
      simpa using (hasDerivAt_id η).const_mul Real.pi)).div_const Real.pi).congr_deriv
        (by field_simp [Real.pi_ne_zero])
  rw [show ∫ η in (-1 / 2 : ℝ)..(1 / 2), ‖(Real.cos (Real.pi * η) : ℂ) * Complex.exp
      (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))‖ = ∫ η in (-1 / 2 : ℝ)..(1 / 2),
        Real.cos (Real.pi * η) from intervalIntegral.integral_congr fun η hη ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hη
      rw [norm_mul, show -2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ) = ((0 - 2 * Real.pi *
          (η * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
          ⟨by nlinarith [Real.pi_pos, hη.1], by nlinarith [Real.pi_pos, hη.2]⟩)],
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop)
      _ _), show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
    show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]; ring

private lemma parseval_fourier_sq_mul_cexp {g : ℝ → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2)
    (ζ : ℝ) : Integrable (fun t : ℝ ↦ ‖𝓕 g t‖ ^ 2) ∧ ∫ t : ℝ, Complex.exp
      (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) * ((‖𝓕 g t‖ ^ 2 : ℝ) : ℂ) =
        ∫ η : ℝ, starRingEnd ℂ (g η) * g (η + ζ) := by
  have hf_memLp : MemLp (𝓕 g) 2 := hg1.memLp_fourier_two hg2
  refine ⟨(memLp_two_iff_integrable_sq_norm hf_memLp.aestronglyMeasurable).mp hf_memLp, ?_⟩
  let g_s : ℝ → ℂ := fun η ↦ g (η + ζ); have hg_s1 : Integrable g_s := hg1.comp_add_right ζ
  have hg_s2 : MemLp g_s 2 := hg2.comp_measurePreserving (measurePreserving_add_right volume ζ)
  have hF_s : ∀ t : ℝ, 𝓕 g_s t =
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) * 𝓕 g t := fun t ↦ by
    simp only [Real.fourier_real_eq, g_s]
    rw [show ∫ η : ℝ, 𝐞 (-(η * t)) • g (η + ζ) = ∫ y : ℝ, 𝐞 (-((y - ζ) * t)) • g y by
        simpa only [add_sub_cancel_right] using
          integral_add_right_eq_self (fun y : ℝ ↦ 𝐞 (-((y - ζ) * t)) • g y) ζ (μ := volume),
      ← show ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) •
        (𝐞 (-(y * t)) • g y) = Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) *
        ∫ y : ℝ, 𝐞 (-(y * t)) • g y from by rw [integral_smul, smul_eq_mul]]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change ((𝐞 (-((y - ζ) * t)) : ℂ) * g y) =
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) * ((𝐞 (-(y * t)) : ℂ) * g y)
    rw [show (𝐞 (-((y - ζ) * t)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) * (𝐞 (-(y * t)) : ℂ) by
      simp only [Real.fourierChar_apply, ← Complex.exp_add]; congr 1; push_cast; ring, mul_assoc]
  have hlhs : inner ℂ (𝓕 (hg2.toLp g)) (𝓕 (hg_s2.toLp g_s)) = ∫ t : ℝ, Complex.exp
      (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) * ((‖𝓕 g t‖ ^ 2 : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg1.coeFn_fourier_toLp hg2, hg_s1.coeFn_fourier_toLp hg_s2] with t ht1 ht2
    rw [ht1, ht2, hF_s t, RCLike.inner_apply', mul_comm (starRingEnd ℂ (𝓕 g t)), mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hrhs : inner ℂ (hg2.toLp g) (hg_s2.toLp g_s) = ∫ η : ℝ, starRingEnd ℂ (g η) * g (η + ζ) := by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp, hg_s2.coeFn_toLp] with η h1 h2; rw [h1, h2, RCLike.inner_apply']
  rw [← hlhs, ← hrhs, MeasureTheory.Lp.inner_fourier_eq (hg2.toLp g) (hg_s2.toLp g_s)]

private lemma integral_fourier_norm_sq_eq_Icc {g : ℝ → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2)
    (hsupp : ∀ η, 1 / 2 < |η| → g η = 0) :
    ∫ t : ℝ, ‖𝓕 g t‖ ^ 2 = ∫ η in (-1 / 2 : ℝ)..(1 / 2), ‖g η‖ ^ 2 := by
  have h := (parseval_fourier_sq_mul_cexp hg1 hg2 0).2
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_zero] at h
  rw [show ∫ η : ℝ, starRingEnd ℂ (g η) * g η = ∫ η : ℝ, ((‖g η‖ ^ 2 : ℝ) : ℂ) from
    integral_congr_ae (.of_forall fun η ↦ by
      dsimp only; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow])]
    at h
  change (∫ t : ℝ, Complex.ofRealCLM (‖𝓕 g t‖ ^ 2)) = (∫ η : ℝ, Complex.ofRealCLM (‖g η‖ ^ 2)) at h
  rw [← (Complex.ofRealCLM.integral_comp_comm (parseval_fourier_sq_mul_cexp hg1 hg2 0).1).symm,
    ← (Complex.ofRealCLM.integral_comp_comm
      ((memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2)).symm] at h
  have hre : ∫ x : ℝ, ‖𝓕 g x‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
    simpa [Complex.ofRealCLM_apply] using congrArg Complex.re h
  rw [hre, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))
      fun η hη ↦ by rw [hsupp η (lt_of_not_ge fun hle ↦ hη ((mem_Icc_half_iff_abs_le η).mpr hle)),
        norm_zero, zero_pow two_ne_zero], integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]

private lemma integral_half_add_mul_cos_two_pi (a b : ℝ) :
    ∫ η in (-1 / 2 : ℝ)..(1 / 2), (a + b * Real.cos (2 * Real.pi * η)) = a := by
  have hd : ∀ η ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ ↦ a * x + b * (Real.sin (2 * Real.pi * x) / (2 * Real.pi)))
        (a + b * Real.cos (2 * Real.pi * η)) η := fun η _ ↦
    (((hasDerivAt_id η).const_mul a).add ((((Real.hasDerivAt_sin (2 * Real.pi * η)).comp η (by
      simpa using (hasDerivAt_id η).const_mul (2 * Real.pi))).div_const
        (2 * Real.pi)).const_mul b)).congr_deriv (by field_simp [Real.pi_ne_zero])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop)
      _ _), show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
    show 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi by ring, Real.sin_neg, Real.sin_pi]; ring

private lemma integrable_cosWin_sq : Integrable (fun t : ℝ ↦ ‖inghamCosWindow t‖ ^ 2) :=
  (parseval_fourier_sq_mul_cexp cosP.2.1 cosP.2.2 0).1

private lemma integral_cosWin_sq : ∫ t : ℝ, ‖inghamCosWindow t‖ ^ 2 = 1 / 2 := by
  rw [show (fun t : ℝ ↦ ‖inghamCosWindow t‖ ^ 2) = fun t ↦ ‖𝓕 inghamCosProfile t‖ ^ 2 from rfl,
    integral_fourier_norm_sq_eq_Icc cosP.2.1 cosP.2.2 fun _ h ↦ ite_eq_right (not_le_of_gt h),
    intervalIntegral.integral_congr (f := fun η ↦ ‖inghamCosProfile η‖ ^ 2)
      (g := fun η ↦ (1 / 2 : ℝ) + (1 / 2) * Real.cos (2 * Real.pi * η)) fun η hη ↦ ?_,
    integral_half_add_mul_cos_two_pi]
  dsimp only; rw [Set.uIcc_of_le (by norm_num)] at hη
  rw [inghamCosProfile_def, ite_eq_left ((mem_Icc_half_iff_abs_le η).mp hη), Complex.norm_real,
    Real.norm_eq_abs, sq_abs, show 2 * Real.pi * η = 2 * (Real.pi * η) by ring, Real.cos_two_mul]
  ring

private lemma integrable_t_sq_cosWin_sq :
    Integrable (fun t : ℝ ↦ t ^ 2 * ‖inghamCosWindow t‖ ^ 2) :=
  (parseval_fourier_sq_mul_cexp sinP.2.1 sinP.2.2 0).1.congr (.of_forall fun t ↦ by
    dsimp only; rw [← mul_inghamCosWindow_eq_fourier_inghamSinProfile, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs])

private lemma integral_t_sq_cosWin_sq : ∫ t : ℝ, t ^ 2 * ‖inghamCosWindow t‖ ^ 2 = 1 / 8 := by
  rw [show (fun t : ℝ ↦ t ^ 2 * ‖inghamCosWindow t‖ ^ 2) = fun t ↦ ‖𝓕 inghamSinProfile t‖ ^ 2 from
      funext fun t ↦ by rw [← mul_inghamCosWindow_eq_fourier_inghamSinProfile, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs],
    integral_fourier_norm_sq_eq_Icc sinP.2.1 sinP.2.2 fun _ h ↦ ite_eq_right (not_le_of_gt h),
    intervalIntegral.integral_congr (f := fun η ↦ ‖inghamSinProfile η‖ ^ 2)
      (g := fun η ↦ (1 / 8 : ℝ) + (-1 / 8) * Real.cos (2 * Real.pi * η)) fun η hη ↦ ?_,
    integral_half_add_mul_cos_two_pi]
  dsimp only; rw [Set.uIcc_of_le (by norm_num)] at hη
  rw [inghamSinProfile_def, ite_eq_left ((mem_Icc_half_iff_abs_le η).mp hη), norm_mul, norm_div,
    norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    show 2 * Real.pi * η = 2 * (Real.pi * η) by ring, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (Real.pi * η)]

private lemma integral_cexp_mul_fourier_sq_eq_zero_of_supp {g : ℝ → ℂ} (hg1 : Integrable g)
    (hg2 : MemLp g 2) (hsupp : ∀ η : ℝ, 1 / 2 < |η| → g η = 0) {ζ : ℝ} (hζ : 1 ≤ |ζ|) :
    ∫ t : ℝ, ((‖𝓕 g t‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) = 0 := by
  have hae : (fun η : ℝ ↦ starRingEnd ℂ (g η) * g (η + ζ)) =ᵐ[volume] 0 := by
    filter_upwards [(ae_iff.mpr (by simp : volume {η : ℝ | ¬ η ≠ -1 / 2} = 0)).and
      (ae_iff.mpr (by simp : volume {η : ℝ | ¬ η ≠ 1 / 2} = 0))] with η ⟨hη1, hη2⟩
    change starRingEnd ℂ (g η) * g (η + ζ) = 0; by_cases h1 : 1 / 2 < |η|
    · rw [hsupp η h1, map_zero, zero_mul]
    · have hη_lt : |η| < 1 / 2 := (le_of_not_gt h1).lt_of_ne fun heq ↦ by
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp heq with rfl | rfl <;> norm_num at *
      have htri := abs_sub_abs_le_abs_sub ζ (-η); rw [sub_neg_eq_add, add_comm, abs_neg] at htri
      rw [hsupp (η + ζ) (by linarith), mul_zero]
  have h := (parseval_fourier_sq_mul_cexp hg1 hg2 ζ).2
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero] at h
  rw [← h]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [mul_comm])

/-- Ingham's sign-changing lower test function `ψ(δ, t) = ((δ / 2)^2 - t^2) * ‖w(t)‖^2`. -/
@[expose] def inghamPsi (δ t : ℝ) : ℝ := ((δ / 2) ^ 2 - t ^ 2) * ‖inghamCosWindow t‖ ^ 2

/-- Definitional unfolding of `Fourier.inghamPsi`. -/
theorem inghamPsi_def (δ t : ℝ) :
    inghamPsi δ t = ((δ / 2) ^ 2 - t ^ 2) * ‖inghamCosWindow t‖ ^ 2 := rfl

@[simp] theorem inghamPsi_zero_left (t : ℝ) :
    inghamPsi 0 t = -t ^ 2 * ‖inghamCosWindow t‖ ^ 2 := by simp [inghamPsi_def]

/-- Upper pointwise domination of `inghamPsi δ` by `(δ ^ 2 / π ^ 2) * 1_{[-δ / 2, δ / 2]}`
for `0 ≤ δ`. -/
theorem inghamPsi_le {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : inghamPsi δ t ≤ (δ ^ 2 / Real.pi ^ 2) *
    (Set.Icc (-δ / 2) (δ / 2)).indicator (fun _ ↦ (1 : ℝ)) t := by
  rw [inghamPsi_def]; by_cases ht : t ∈ Set.Icc (-δ / 2) (δ / 2)
  · rw [Set.indicator_of_mem ht, mul_one]
    have hw := (pow_le_pow_left₀ (norm_nonneg _) (norm_inghamCosWindow_le t) 2).trans_eq
      (by ring : (2 / Real.pi) ^ 2 = 4 / Real.pi ^ 2)
    exact (mul_le_mul (sub_le_self _ (sq_nonneg t)) hw (sq_nonneg _) (by positivity)).trans_eq
      (by ring)
  · rw [Set.indicator_of_notMem ht, mul_zero]; rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    exact mul_nonpos_of_nonpos_of_nonneg (by rcases ht with h | h <;> nlinarith) (sq_nonneg _)

/-- Integrability of `inghamPsi δ` on `ℝ`. -/
theorem integrable_inghamPsi (δ : ℝ) : Integrable (inghamPsi δ) :=
  (show inghamPsi δ = fun t : ℝ ↦ (δ / 2) ^ 2 * ‖inghamCosWindow t‖ ^ 2 -
      t ^ 2 * ‖inghamCosWindow t‖ ^ 2 from funext fun t ↦ by rw [inghamPsi_def]; ring) ▸
    (integrable_cosWin_sq.const_mul _).sub integrable_t_sq_cosWin_sq

/-- Total integral of `inghamPsi δ` on `ℝ`: `(δ ^ 2 - 1) / 8`. -/
theorem integral_inghamPsi (δ : ℝ) : ∫ t : ℝ, inghamPsi δ t = (δ ^ 2 - 1) / 8 := by
  rw [show inghamPsi δ = fun t : ℝ ↦ (δ / 2) ^ 2 * ‖inghamCosWindow t‖ ^ 2 -
      t ^ 2 * ‖inghamCosWindow t‖ ^ 2 from funext fun t ↦ by rw [inghamPsi_def]; ring,
    integral_sub (integrable_cosWin_sq.const_mul _) integrable_t_sq_cosWin_sq, integral_const_mul,
    integral_cosWin_sq, integral_t_sq_cosWin_sq]; ring

private lemma integrable_real_mul_cexp {f : ℝ → ℝ} (hf : Integrable f) (η : ℝ) : Integrable
    (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))) :=
  hf.abs.mono' (hf.ofReal.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))).aestronglyMeasurable)
    (.of_forall fun t ↦ by rw [norm_mul, show 2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ) =
      ((2 * Real.pi * (η * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs])

/-- Integrability of `inghamPsi δ t * exp (2π i η t)` on `ℝ`. -/
theorem integrable_inghamPsi_mul_cexp (δ η : ℝ) : Integrable (fun t : ℝ ↦
    (inghamPsi δ t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))) :=
  integrable_real_mul_cexp (integrable_inghamPsi δ) η

/-- Vanishing of the Fourier transform of `inghamPsi δ` on `|ζ| ≥ 1`. -/
theorem integral_inghamPsi_mul_cexp_eq_zero (δ : ℝ) {ζ : ℝ} (hζ : 1 ≤ |ζ|) :
    ∫ t : ℝ, (inghamPsi δ t : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) = 0 := by
  have h1 := integral_cexp_mul_fourier_sq_eq_zero_of_supp cosP.2.1 cosP.2.2
    (fun _ hη ↦ ite_eq_right (not_le_of_gt hη)) hζ
  have h2' : ∫ t : ℝ, ((t ^ 2 * ‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi *
      Complex.I * ((ζ * t : ℝ) : ℂ)) = 0 := by
    rw [← integral_cexp_mul_fourier_sq_eq_zero_of_supp sinP.2.1 sinP.2.2
      (fun _ hη ↦ ite_eq_right (not_le_of_gt hη)) hζ]
    refine integral_congr_ae (.of_forall fun t ↦ by
      dsimp only; rw [← mul_inghamCosWindow_eq_fourier_inghamSinProfile, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs])
  rw [show (fun t : ℝ ↦ (inghamPsi δ t : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        ((ζ * t : ℝ) : ℂ))) = fun t : ℝ ↦ ((δ / 2 : ℝ) : ℂ) ^ 2 *
        (((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
          ((ζ * t : ℝ) : ℂ))) - ((t ^ 2 * ‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) from
      funext fun t ↦ by rw [inghamPsi_def]; push_cast; ring,
    integral_sub ((integrable_real_mul_cexp integrable_cosWin_sq ζ).const_mul _)
      (integrable_real_mul_cexp integrable_t_sq_cosWin_sq ζ), integral_const_mul,
    show ∫ t : ℝ, ((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
      ((ζ * t : ℝ) : ℂ)) = 0 from h1, h2', mul_zero, sub_zero]

end CosineWindow

end Fourier
