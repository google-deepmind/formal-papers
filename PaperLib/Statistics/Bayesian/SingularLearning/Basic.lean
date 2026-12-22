module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Local Asymptotic Equivalence and Local Learning Coefficients (RLCT)

This module develops the analytic foundations of Watanabe's singular learning theory on finite
real coordinate spaces `ι → ℝ`:

1. **Local asymptotic equivalence (`LocalAsympEquivAt`)**: two real-valued functions `f, g` on a
   topological space satisfy `f ≍ g` near `x₀` if there exist constants `0 < c, C` such that
   `c * g x ≤ f x ≤ C * g x` eventually in `𝓝 x₀`. We establish reflexivity, symmetry,
   transitivity, closure under sums, products, positive continuous weights, continuous pullbacks,
   and the unit equivalence `1 + ∑ i, (A i x) ^ 2 ≍ 1`.
2. **Weighted and unweighted local learning coefficients (`HasWeightedLocalRLCTAt`,
   `HasLocalRLCTAt`)**: for a function `K : (ι → ℝ) → ℝ` and a weight `w : (ι → ℝ) → ℝ` around
   `x₀`, the pair `(lam, m) ∈ [0, ∞) × ℕ⁺` is the local learning coefficient (real log canonical
   threshold) and multiplicity if for every sufficiently small open neighborhood `U` of `x₀`, the
   weighted sublevel volume `∫⁻ x in {x ∈ U | K x < ε}, ENNReal.ofReal (w x)` has two-sided
   asymptotic order `Θ(ε ^ lam * (-Real.log ε) ^ (m - 1))` as `ε → 0⁺`.
3. **Uniqueness and invariance**: uniqueness of `(lam, m)`, extractors `localRLCT` and
   `localMultiplicity`, invariance under `LocalAsympEquivAt`, positive continuous weights,
   coordinate relabeling (`Equiv`), translation, `C¹` local diffeomorphisms via the multivariable
   Jacobian formula, unused coordinates, and the identically zero function `(0, 1)`.

## Main declarations

- `PaperLib.ProbabilityTheory.LocalAsympEquivAt`, `localAsympEquivAt_def`, `localAsympEquivAt_iff`,
  `localAsympEquivAt_refl`, `LocalAsympEquivAt.symm`, `LocalAsympEquivAt.trans`,
  `LocalAsympEquivAt.add`, `localAsympEquivAt_sum`, `LocalAsympEquivAt.mul`,
  `localAsympEquivAt_one_of_continuousAt_pos`, `localAsympEquivAt_one_add_sum_sq`.
- `PaperLib.ProbabilityTheory.weightedSublevelVolume`, `PaperLib.ProbabilityTheory.sublevelVolume`,
  `PaperLib.ProbabilityTheory.HasWeightedLocalRLCTAt`, `PaperLib.ProbabilityTheory.HasLocalRLCTAt`,
  `PaperLib.ProbabilityTheory.localRLCT`, `PaperLib.ProbabilityTheory.localMultiplicity`.
- `PaperLib.ProbabilityTheory.HasWeightedLocalRLCTAt.unique`,
  `PaperLib.ProbabilityTheory.HasLocalRLCTAt.unique`,
  `PaperLib.ProbabilityTheory.HasLocalRLCTAt.localRLCT_eq`,
  `PaperLib.ProbabilityTheory.HasLocalRLCTAt.localMultiplicity_eq`.
- `PaperLib.ProbabilityTheory.HasWeightedLocalRLCTAt.congr_asympEquiv`,
  `PaperLib.ProbabilityTheory.HasLocalRLCTAt.congr_asympEquiv`,
  `PaperLib.ProbabilityTheory.hasWeightedLocalRLCTAt_iff_of_continuousAt_pos`,
  `PaperLib.ProbabilityTheory.hasLocalRLCTAt_const_zero`,
  `PaperLib.ProbabilityTheory.HasWeightedLocalRLCTAt.comp_equiv`,
  `PaperLib.ProbabilityTheory.HasLocalRLCTAt.comp_equiv`,
  `PaperLib.ProbabilityTheory.hasLocalRLCTAt_comp_add_right_iff`,
  `PaperLib.ProbabilityTheory.HasLocalRLCTAt.comp_contDiffAt`,
  `PaperLib.ProbabilityTheory.HasLocalRLCTAt.of_comp_contDiffAt`,
  `PaperLib.ProbabilityTheory.hasLocalRLCTAt_comp_contDiffAt_iff`,
  `PaperLib.ProbabilityTheory.HasLocalRLCTAt.sum_inl`.
- Non-vacuity and negative witnesses:
  `PaperLib.ProbabilityTheory.exists_localAsympEquivAt_and_not`,
  `PaperLib.ProbabilityTheory.exists_hasLocalRLCTAt_const_zero_and_not`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Local asymptotic equivalence -/

section LocalAsympEquiv

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two functions `f, g : X → ℝ` are **locally asymptotically equivalent** at `x₀` (written
`f ≍ g` near `x₀`) if there exist positive constants `c, C > 0` such that
`c * g x ≤ f x ≤ C * g x` eventually in `𝓝 x₀`. -/
def LocalAsympEquivAt (f g : X → ℝ) (x₀ : X) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in 𝓝 x₀, c * g x ≤ f x ∧ f x ≤ C * g x

/-- Definitional unfolding of `LocalAsympEquivAt`. -/
lemma localAsympEquivAt_def (f g : X → ℝ) (x₀ : X) :
    LocalAsympEquivAt f g x₀ =
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in 𝓝 x₀, c * g x ≤ f x ∧ f x ≤ C * g x) := by rfl

/-- Characterization of `LocalAsympEquivAt`. -/
@[grind =]
theorem localAsympEquivAt_iff {f g : X → ℝ} {x₀ : X} :
    LocalAsympEquivAt f g x₀ ↔
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in 𝓝 x₀, c * g x ≤ f x ∧ f x ≤ C * g x := Iff.rfl

/-- Local asymptotic equivalence is reflexive. -/
theorem localAsympEquivAt_refl (f : X → ℝ) (x₀ : X) : LocalAsympEquivAt f f x₀ :=
  ⟨1, 1, one_pos, one_pos, Eventually.of_forall fun _ ↦ by simp⟩

/-- Local asymptotic equivalence is symmetric. -/
@[symm]
theorem LocalAsympEquivAt.symm {f g : X → ℝ} {x₀ : X} (h : LocalAsympEquivAt f g x₀) :
    LocalAsympEquivAt g f x₀ := by
  rcases h with ⟨c, C, hc, hC, hfg⟩
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr hC, inv_pos.mpr hc, ?_⟩
  filter_upwards [hfg] with x ⟨hl, hu⟩
  exact ⟨(inv_mul_le_iff₀ hC).mpr hu, (le_inv_mul_iff₀ hc).mpr hl⟩

/-- Local asymptotic equivalence is transitive. -/
@[trans]
theorem LocalAsympEquivAt.trans {f g h : X → ℝ} {x₀ : X}
    (h₁ : LocalAsympEquivAt f g x₀) (h₂ : LocalAsympEquivAt g h x₀) :
    LocalAsympEquivAt f h x₀ := by
  rcases h₁ with ⟨c₁, C₁, hc₁, hC₁, hfg⟩
  rcases h₂ with ⟨c₂, C₂, hc₂, hC₂, hgh⟩
  refine ⟨c₁ * c₂, C₁ * C₂, mul_pos hc₁ hc₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hfg, hgh] with x ⟨hl₁, hu₁⟩ ⟨hl₂, hu₂⟩
  exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hl₂ hc₁.le).trans hl₁,
    hu₁.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu₂ hC₁.le)⟩

/-- Functions that agree eventually near `x₀` are locally asymptotically equivalent at `x₀`. -/
theorem localAsympEquivAt_of_eventuallyEq {f g : X → ℝ} {x₀ : X} (h : f =ᶠ[𝓝 x₀] g) :
    LocalAsympEquivAt f g x₀ :=
  ⟨1, 1, one_pos, one_pos, by filter_upwards [h] with x hx; simp [hx]⟩

/-- Local asymptotic equivalence transfers along eventually-equal left and right functions. -/
theorem LocalAsympEquivAt.congr {f₁ f₂ g₁ g₂ : X → ℝ} {x₀ : X}
    (h : LocalAsympEquivAt f₁ g₁ x₀) (hf : f₁ =ᶠ[𝓝 x₀] f₂) (hg : g₁ =ᶠ[𝓝 x₀] g₂) :
    LocalAsympEquivAt f₂ g₂ x₀ :=
  (localAsympEquivAt_of_eventuallyEq hf.symm).trans
    (h.trans (localAsympEquivAt_of_eventuallyEq hg))

/-- Multiplying by a positive constant preserves local asymptotic equivalence. -/
theorem localAsympEquivAt_const_mul {f : X → ℝ} {x₀ : X} {a : ℝ} (ha : 0 < a) :
    LocalAsympEquivAt (fun x ↦ a * f x) f x₀ :=
  ⟨a, a, ha, ha, Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Addition of two locally asymptotically equivalent pairs of eventually nonnegative functions. -/
theorem LocalAsympEquivAt.add {f₁ g₁ f₂ g₂ : X → ℝ} {x₀ : X}
    (h₁ : LocalAsympEquivAt f₁ g₁ x₀) (h₂ : LocalAsympEquivAt f₂ g₂ x₀)
    (hg₁ : ∀ᶠ x in 𝓝 x₀, 0 ≤ g₁ x) (hg₂ : ∀ᶠ x in 𝓝 x₀, 0 ≤ g₂ x) :
    LocalAsympEquivAt (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) x₀ := by
  rcases h₁ with ⟨c₁, C₁, hc₁, hC₁, hfg₁⟩
  rcases h₂ with ⟨c₂, C₂, hc₂, hC₂, hfg₂⟩
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, lt_max_of_lt_left hC₁, ?_⟩
  filter_upwards [hfg₁, hfg₂, hg₁, hg₂] with x ⟨hl₁, hu₁⟩ ⟨hl₂, hu₂⟩ h0₁ h0₂
  constructor
  · rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) h0₁).trans hl₁)
      ((mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) h0₂).trans hl₂)
  · rw [mul_add]
    exact add_le_add (hu₁.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) h0₁))
      (hu₂.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) h0₂))

/-- Finite sums of locally asymptotically equivalent eventually nonnegative functions are locally
asymptotically equivalent. -/
theorem localAsympEquivAt_sum {α : Type*} (s : Finset α) {f g : α → X → ℝ} {x₀ : X}
    (h : ∀ i ∈ s, LocalAsympEquivAt (f i) (g i) x₀)
    (hg : ∀ i ∈ s, ∀ᶠ x in 𝓝 x₀, 0 ≤ g i x) :
    LocalAsympEquivAt (fun x ↦ ∑ i ∈ s, f i x) (fun x ↦ ∑ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using localAsympEquivAt_refl (fun _ : X ↦ (0 : ℝ)) x₀
  | insert a t ha ih =>
    have ha_eq : LocalAsympEquivAt (f a) (g a) x₀ := h a (Finset.mem_insert_self a t)
    have ht_eq : LocalAsympEquivAt (fun x ↦ ∑ i ∈ t, f i x) (fun x ↦ ∑ i ∈ t, g i x) x₀ :=
      ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hgt : ∀ᶠ x in 𝓝 x₀, 0 ≤ ∑ i ∈ t, g i x := by
      have hall : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ t, 0 ≤ g i x :=
        (Filter.eventually_all_finset t).mpr fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      filter_upwards [hall] with x hx
      exact Finset.sum_nonneg hx
    simpa [Finset.sum_insert ha] using ha_eq.add ht_eq (hg a (Finset.mem_insert_self a t)) hgt

/-- Multiplication of two locally asymptotically equivalent pairs of eventually nonnegative
functions. -/
theorem LocalAsympEquivAt.mul {f₁ g₁ f₂ g₂ : X → ℝ} {x₀ : X}
    (h₁ : LocalAsympEquivAt f₁ g₁ x₀) (h₂ : LocalAsympEquivAt f₂ g₂ x₀)
    (hg₁ : ∀ᶠ x in 𝓝 x₀, 0 ≤ g₁ x) (hg₂ : ∀ᶠ x in 𝓝 x₀, 0 ≤ g₂ x) :
    LocalAsympEquivAt (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) x₀ := by
  rcases h₁ with ⟨c₁, C₁, hc₁, hC₁, hfg₁⟩
  rcases h₂ with ⟨c₂, C₂, hc₂, hC₂, hfg₂⟩
  refine ⟨c₁ * c₂, C₁ * C₂, mul_pos hc₁ hc₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hfg₁, hfg₂, hg₁, hg₂] with x ⟨hl₁, hu₁⟩ ⟨hl₂, hu₂⟩ h0₁ h0₂
  have hf₁ : 0 ≤ f₁ x := (mul_nonneg hc₁.le h0₁).trans hl₁
  have hf₂ : 0 ≤ f₂ x := (mul_nonneg hc₂.le h0₂).trans hl₂
  constructor
  · calc c₁ * c₂ * (g₁ x * g₂ x) = (c₁ * g₁ x) * (c₂ * g₂ x) := by ring
      _ ≤ f₁ x * f₂ x := mul_le_mul hl₁ hl₂ (mul_nonneg hc₂.le h0₂) hf₁
  · calc f₁ x * f₂ x ≤ (C₁ * g₁ x) * (C₂ * g₂ x) :=
        mul_le_mul hu₁ hu₂ hf₂ (mul_nonneg hC₁.le h0₁)
      _ = C₁ * C₂ * (g₁ x * g₂ x) := by ring

/-- A function continuous and strictly positive at `x₀` is locally asymptotically equivalent to the
constant function `1` at `x₀`. -/
theorem localAsympEquivAt_one_of_continuousAt_pos {h : X → ℝ} {x₀ : X}
    (hcont : ContinuousAt h x₀) (hpos : 0 < h x₀) :
    LocalAsympEquivAt h (fun _ ↦ 1) x₀ := by
  refine ⟨h x₀ / 2, 2 * h x₀, half_pos hpos, by linarith, ?_⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, h x₀ / 2 < h x :=
    hcont.eventually (Ioi_mem_nhds (by linarith))
  have h2 : ∀ᶠ x in 𝓝 x₀, h x < 2 * h x₀ :=
    hcont.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [h1, h2] with x hx1 hx2
  simp [hx1.le, hx2.le]

/-- Multiplying an eventually nonnegative function by a function continuous and strictly positive at
`x₀` preserves local asymptotic equivalence. -/
theorem localAsympEquivAt_mul_left_of_continuousAt_pos {h f : X → ℝ} {x₀ : X}
    (hcont : ContinuousAt h x₀) (hpos : 0 < h x₀) (hf : ∀ᶠ x in 𝓝 x₀, 0 ≤ f x) :
    LocalAsympEquivAt (fun x ↦ h x * f x) f x₀ := by
  have h1 := (localAsympEquivAt_one_of_continuousAt_pos hcont hpos).mul
    (localAsympEquivAt_refl f x₀) (Eventually.of_forall fun _ ↦ zero_le_one) hf
  simpa using h1

/-- Multiplying an eventually nonnegative function on the right by a function continuous and
strictly positive at `x₀` preserves local asymptotic equivalence. -/
theorem localAsympEquivAt_mul_right_of_continuousAt_pos {f h : X → ℝ} {x₀ : X}
    (hcont : ContinuousAt h x₀) (hpos : 0 < h x₀) (hf : ∀ᶠ x in 𝓝 x₀, 0 ≤ f x) :
    LocalAsympEquivAt (fun x ↦ f x * h x) f x₀ := by
  simpa [mul_comm] using localAsympEquivAt_mul_left_of_continuousAt_pos hcont hpos hf

/-- Pullback of local asymptotic equivalence along a map continuous at `y₀`. -/
theorem LocalAsympEquivAt.comp_continuousAt {f g : X → ℝ} {φ : Y → X} {y₀ : Y}
    (h : LocalAsympEquivAt f g (φ y₀)) (hφ : ContinuousAt φ y₀) :
    LocalAsympEquivAt (f ∘ φ) (g ∘ φ) y₀ := by
  rcases h with ⟨c, C, hc, hC, hfg⟩
  exact ⟨c, C, hc, hC, hφ.eventually hfg⟩

/-- Adding a finite sum of squares of continuous functions to `1` yields a function locally
asymptotically equivalent to `1`. -/
theorem localAsympEquivAt_one_add_sum_sq {α : Type*} (s : Finset α) {A : α → X → ℝ} {x₀ : X}
    (hA : ∀ i ∈ s, ContinuousAt (A i) x₀) :
    LocalAsympEquivAt (fun x ↦ 1 + ∑ i ∈ s, (A i x) ^ 2) (fun _ ↦ 1) x₀ := by
  apply localAsympEquivAt_one_of_continuousAt_pos
  · have hcont_sum : ContinuousAt (fun x ↦ ∑ i ∈ s, (A i x) ^ 2) x₀ := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert a t ha ih =>
        have h1 : (fun x ↦ ∑ i ∈ insert a t, (A i x) ^ 2) =
            fun x ↦ (A a x) ^ 2 + ∑ i ∈ t, (A i x) ^ 2 := by
          funext x; exact Finset.sum_insert ha
        rw [h1]
        exact ((hA a (Finset.mem_insert_self a t)).pow 2).add
          (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
    exact continuousAt_const.add hcont_sum
  · have hsum : 0 ≤ ∑ i ∈ s, (A i x₀) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Non-vacuity and non-tautology witness for `LocalAsympEquivAt` on `ℝ`. -/
theorem exists_localAsympEquivAt_and_not :
    LocalAsympEquivAt (fun x : ℝ ↦ 2 * x ^ 2) (fun x : ℝ ↦ x ^ 2) 0 ∧
      ¬ LocalAsympEquivAt (fun x : ℝ ↦ x ^ 4) (fun x : ℝ ↦ x ^ 2) 0 := by
  refine ⟨localAsympEquivAt_const_mul (by norm_num), ?_⟩
  rintro ⟨c, _, hc, _, hev⟩
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  set x : ℝ := min (δ / 2) (Real.sqrt (c / 2))
  have hx_pos : 0 < x := lt_min (half_pos hδ) (Real.sqrt_pos.mpr (half_pos hc))
  have hx_lt : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hle := (hball hx_lt).1
  have hx_sq_le : x ^ 2 ≤ c / 2 := by
    calc x ^ 2 ≤ (Real.sqrt (c / 2)) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (c / 2)]) (min_le_right _ _)
      _ = c / 2 := Real.sq_sqrt (half_pos hc).le
  have h1 : x ^ 4 ≤ (c / 2) * x ^ 2 := by
    calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ (c / 2) * x ^ 2 := mul_le_mul_of_nonneg_right hx_sq_le (sq_nonneg x)
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  nlinarith

end LocalAsympEquiv

/-! ### Asymptotic helpers for `ε ^ lam * (-log ε) ^ k` -/

section PowerLogAsymptotics

private lemma neg_log_pos_of_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < -Real.log ε :=
  neg_pos.mpr (Real.log_neg hε0 hε1)

/-- Strict positivity of the Watanabe asymptotic scale `ε ^ lam * (-log ε) ^ k` for `0 < ε < 1`. -/
lemma rpow_mul_neg_log_pow_pos {lam : ℝ} {k : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < ε ^ lam * (-Real.log ε) ^ k :=
  mul_pos (Real.rpow_pos_of_pos hε0 lam) (pow_pos (neg_log_pos_of_lt_one hε0 hε1) k)

private lemma tendsto_neg_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] (0 : ℝ)) atTop :=
  Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- Rescaling `ε ↦ a * ε` (`a > 0`) alters `ε ^ lam * (-log ε) ^ k` by a factor tending to
`a ^ lam` as `ε → 0⁺`. -/
lemma tendsto_rescale_rpow_neg_log_pow {lam a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun ε : ℝ ↦
        ((a * ε) ^ lam * (-Real.log (a * ε)) ^ k) / (ε ^ lam * (-Real.log ε) ^ k))
      (𝓝[>] (0 : ℝ)) (𝓝 (a ^ lam)) := by
  have hdiv_zero : Tendsto (fun ε : ℝ ↦ Real.log a / (-Real.log ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_log_nhdsGT_zero
  have hratio : Tendsto (fun ε : ℝ ↦ (1 - Real.log a / (-Real.log ε)) ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_zero
    rw [sub_zero] at h1
    simpa using h1.pow k
  have hmain : Tendsto (fun ε : ℝ ↦ a ^ lam * (1 - Real.log a / (-Real.log ε)) ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 (a ^ lam)) := by
    simpa using hratio.const_mul (a ^ lam)
  refine hmain.congr' ?_
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, hlt1] with ε (hε0 : (0 : ℝ) < ε) hε1
  have hlog_ne : -Real.log ε ≠ 0 := (neg_log_pos_of_lt_one hε0 hε1).ne'
  have hrpow_ne : ε ^ lam ≠ 0 := (Real.rpow_pos_of_pos hε0 lam).ne'
  rw [Real.mul_rpow ha.le hε0.le, Real.log_mul ha.ne' hε0.ne']
  have hsub : -(Real.log a + Real.log ε) = (-Real.log ε) * (1 - Real.log a / (-Real.log ε)) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hlog_ne]
    ring
  rw [hsub, mul_pow]
  field_simp [hrpow_ne, hlog_ne]

/-- For any `δ > 0` and `k : ℕ`, `ε ^ δ * (-Real.log ε) ^ k → 0` as `ε → 0⁺`. -/
lemma tendsto_rpow_mul_neg_log_pow_nhdsGT_zero {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun ε : ℝ ↦ ε ^ δ * (-Real.log ε) ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / (k + 1 : ℕ) by positivity)
  have hcomp : Tendsto (fun ε : ℝ ↦ Real.log ε⁻¹ / (ε⁻¹) ^ (δ / (k + 1 : ℕ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h1.tendsto_div_nhds_zero.comp tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun ε : ℝ ↦ (Real.log ε⁻¹ / (ε⁻¹) ^ (δ / (k + 1 : ℕ))) ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ k)) := hcomp.pow k
  have hrem : Tendsto (fun ε : ℝ ↦ ε ^ (δ / (k + 1 : ℕ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ (δ / (k + 1 : ℕ))) 0 :=
      Real.continuousAt_rpow_const 0 (δ / (k + 1 : ℕ)) (Or.inr (by positivity))
    have h0 : (0 : ℝ) ^ (δ / (k + 1 : ℕ)) = 0 := Real.zero_rpow (by positivity)
    rw [ContinuousAt, h0] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun ε : ℝ ↦
      (Real.log ε⁻¹ / (ε⁻¹) ^ (δ / (k + 1 : ℕ))) ^ k * ε ^ (δ / (k + 1 : ℕ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ k * 0)) := hpow.mul hrem
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε0 : (0 : ℝ) < ε)
  rw [Real.log_inv, div_pow, ← Real.rpow_natCast ((ε⁻¹) ^ _),
    ← Real.rpow_mul (inv_nonneg.mpr hε0.le), Real.inv_rpow hε0.le, div_inv_eq_mul,
    mul_assoc, ← Real.rpow_add hε0]
  have hexp : δ / (↑(k + 1) : ℝ) * (k : ℝ) + δ / (↑(k + 1) : ℝ) = δ := by
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hk]
  rw [hexp, mul_comm]

/-- Lexicographic order comparison of `ε ^ lam * (-log ε) ^ k` as `ε → 0⁺`. -/
lemma eq_of_rpow_neg_log_pow_bounds {lam₁ lam₂ : ℝ} {k₁ k₂ : ℕ}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      c * (ε ^ lam₁ * (-Real.log ε) ^ k₁) ≤ C * (ε ^ lam₂ * (-Real.log ε) ^ k₂)) :
    lam₂ < lam₁ ∨ (lam₁ = lam₂ ∧ k₁ ≤ k₂) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hlam_le, hne⟩
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  rcases lt_or_eq_of_le hlam_le with hlam_lt | hlam_eq
  · have hzero := tendsto_rpow_mul_neg_log_pow_nhdsGT_zero (sub_pos.mpr hlam_lt) k₂
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ε ^ (lam₂ - lam₁) * (-Real.log ε) ^ k₂ < c / C :=
      hzero.eventually (Iio_mem_nhds (div_pos hc hC))
    have hge1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ -Real.log ε :=
      tendsto_neg_log_nhdsGT_zero.eventually (Filter.eventually_ge_atTop 1)
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [self_mem_nhdsWithin, hlt1, hge1, hbound, hsmall] with
        ε (hε0 : (0 : ℝ) < ε) _ hlog1 hb hs
      have h1 : (1 : ℝ) ≤ (-Real.log ε) ^ k₁ := one_le_pow₀ hlog1
      have hrpow_pos : 0 < ε ^ lam₁ := Real.rpow_pos_of_pos hε0 lam₁
      have hstep : c * ε ^ lam₁ ≤ C * (ε ^ lam₂ * (-Real.log ε) ^ k₂) := by
        calc c * ε ^ lam₁ = c * (ε ^ lam₁ * 1) := by ring
          _ ≤ c * (ε ^ lam₁ * (-Real.log ε) ^ k₁) := by gcongr
          _ ≤ C * (ε ^ lam₂ * (-Real.log ε) ^ k₂) := hb
      have hdiv : c / C ≤ ε ^ (lam₂ - lam₁) * (-Real.log ε) ^ k₂ := by
        rw [Real.rpow_sub hε0, div_mul_eq_mul_div, div_le_div_iff₀ hC hrpow_pos]
        linarith
      linarith
    exact absurd hev.exists (by simp)
  · subst hlam_eq
    have hk_lt : k₂ < k₁ := hne rfl
    have hge : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), C / c + 1 ≤ -Real.log ε :=
      tendsto_neg_log_nhdsGT_zero.eventually (Filter.eventually_ge_atTop (C / c + 1))
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [self_mem_nhdsWithin, hlt1, hge, hbound] with
        ε (hε0 : (0 : ℝ) < ε) hε1 hlog_ge hb
      have hlog_pos : 0 < -Real.log ε := neg_log_pos_of_lt_one hε0 hε1
      have hrpow_pos : 0 < ε ^ lam₁ := Real.rpow_pos_of_pos hε0 lam₁
      have hpow_pos : 0 < (-Real.log ε) ^ k₂ := pow_pos hlog_pos k₂
      have hlog_ge1 : (1 : ℝ) ≤ -Real.log ε := by
        have : 0 < C / c := div_pos hC hc
        linarith
      have hpow_ge : (-Real.log ε) ^ (k₂ + 1) ≤ (-Real.log ε) ^ k₁ :=
        pow_le_pow_right₀ hlog_ge1 hk_lt
      have hb' : c * (-Real.log ε) ^ k₁ ≤ C * (-Real.log ε) ^ k₂ :=
        le_of_mul_le_mul_left (a := ε ^ lam₁) (by linarith) hrpow_pos
      have hstep : (c * (-Real.log ε)) * (-Real.log ε) ^ k₂ ≤ C * (-Real.log ε) ^ k₂ := by
        calc (c * (-Real.log ε)) * (-Real.log ε) ^ k₂
            = c * (-Real.log ε) ^ (k₂ + 1) := by rw [pow_succ]; ring
          _ ≤ c * (-Real.log ε) ^ k₁ := mul_le_mul_of_nonneg_left hpow_ge hc.le
          _ ≤ C * (-Real.log ε) ^ k₂ := hb'
      have hmul : c * (-Real.log ε) ≤ C := le_of_mul_le_mul_right hstep hpow_pos
      have hle : -Real.log ε ≤ C / c := (le_div_iff₀' hc).mpr hmul
      linarith
    exact absurd hev.exists (by simp)

/-- Rescaling the threshold `ε ↦ a * ε` (`a > 0`) preserves two-sided `ε ^ lam * (-log ε) ^ k`
asymptotics. -/
lemma eventually_rescale_rpow_neg_log_pow {lam a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (a ^ lam / 2) * (ε ^ lam * (-Real.log ε) ^ k) ≤
        (a * ε) ^ lam * (-Real.log (a * ε)) ^ k ∧
      (a * ε) ^ lam * (-Real.log (a * ε)) ^ k ≤
        (2 * a ^ lam) * (ε ^ lam * (-Real.log ε) ^ k) := by
  have ht := tendsto_rescale_rpow_neg_log_pow (lam := lam) ha k
  have hpos : 0 < a ^ lam := Real.rpow_pos_of_pos ha lam
  have h1 := ht.eventually (Ioo_mem_nhds (by linarith : a ^ lam / 2 < a ^ lam)
    (by linarith : a ^ lam < 2 * a ^ lam))
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, hlt1, h1] with ε (hε0 : (0 : ℝ) < ε) hε1 ⟨hl, hu⟩
  have hden : 0 < ε ^ lam * (-Real.log ε) ^ k := rpow_mul_neg_log_pow_pos hε0 hε1
  exact ⟨(le_div_iff₀ hden).mp hl.le, (div_le_iff₀ hden).mp hu.le⟩

end PowerLogAsymptotics

/-! ### Weighted and unweighted local learning coefficients (RLCT) -/

section LocalRLCT

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weighted sublevel volume `∫⁻ x in {x ∈ U | K x < ε}, ENNReal.ofReal (w x)` in `ℝ≥0∞`. -/
noncomputable def weightedSublevelVolume (K w : (ι → ℝ) → ℝ) (U : Set (ι → ℝ)) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x ∈ U | K x < ε}, ENNReal.ofReal (w x)

/-- Definitional unfolding of `weightedSublevelVolume`. -/
lemma weightedSublevelVolume_def (K w : (ι → ℝ) → ℝ) (U : Set (ι → ℝ)) (ε : ℝ) :
    weightedSublevelVolume K w U ε = ∫⁻ x in {x ∈ U | K x < ε}, ENNReal.ofReal (w x) := by rfl

/-- Unweighted sublevel volume `volume {x ∈ U | K x < ε}` in `ℝ≥0∞`. -/
noncomputable def sublevelVolume (K : (ι → ℝ) → ℝ) (U : Set (ι → ℝ)) (ε : ℝ) : ℝ≥0∞ :=
  volume {x ∈ U | K x < ε}

/-- Definitional unfolding of `sublevelVolume`. -/
lemma sublevelVolume_def (K : (ι → ℝ) → ℝ) (U : Set (ι → ℝ)) (ε : ℝ) :
    sublevelVolume K U ε = volume {x ∈ U | K x < ε} := by rfl

/-- The unweighted sublevel volume equals the weighted sublevel volume with constant weight `1`. -/
@[simp, grind =]
theorem weightedSublevelVolume_one (K : (ι → ℝ) → ℝ) (U : Set (ι → ℝ)) (ε : ℝ) :
    weightedSublevelVolume K (fun _ ↦ 1) U ε = sublevelVolume K U ε := by
  simp [weightedSublevelVolume_def, sublevelVolume_def]

/-- Monotonicity of `weightedSublevelVolume` in the domain `U`. -/
theorem weightedSublevelVolume_mono_set {K w : (ι → ℝ) → ℝ} {U V : Set (ι → ℝ)}
    (hUV : U ⊆ V) (ε : ℝ) :
    weightedSublevelVolume K w U ε ≤ weightedSublevelVolume K w V ε :=
  lintegral_mono_set fun _ ⟨hxU, hxK⟩ ↦ ⟨hUV hxU, hxK⟩

/-- Monotonicity of `sublevelVolume` in the domain `U`. -/
theorem sublevelVolume_mono_set {K : (ι → ℝ) → ℝ} {U V : Set (ι → ℝ)}
    (hUV : U ⊆ V) (ε : ℝ) :
    sublevelVolume K U ε ≤ sublevelVolume K V ε :=
  measure_mono fun _ ⟨hxU, hxK⟩ ↦ ⟨hUV hxU, hxK⟩

/-- Pointwise comparison of `weightedSublevelVolume` in the weight `w` on a measurable domain `U`
(with no measurability requirement on `K`). -/
theorem weightedSublevelVolume_mono_weight {K w₁ w₂ : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : MeasurableSet U)
    (hw : ∀ x ∈ U, ENNReal.ofReal (w₁ x) ≤ ENNReal.ofReal (w₂ x)) (ε : ℝ) :
    weightedSublevelVolume K w₁ U ε ≤ weightedSublevelVolume K w₂ U ε := by
  rw [weightedSublevelVolume_def, weightedSublevelVolume_def]
  have hae_U : ∀ᵐ x ∂volume.restrict U, ENNReal.ofReal (w₁ x) ≤ ENNReal.ofReal (w₂ x) :=
    (ae_restrict_iff' hU).mpr (Eventually.of_forall hw)
  have hle_m : volume.restrict {x ∈ U | K x < ε} ≤ volume.restrict U :=
    Measure.restrict_mono (sep_subset U _) le_rfl
  exact lintegral_mono_ae ((Measure.absolutelyContinuous_of_le hle_m) hae_U)

/-- The predicate `HasWeightedLocalRLCTAt K w x₀ lam m` states that `(lam, m)` (`0 ≤ lam`,
`1 ≤ m`) is the local learning coefficient (real log canonical threshold) and multiplicity of `K`
at `x₀` with weight `w`, characterized by two-sided sublevel volume asymptotics
`Θ(ε ^ lam * (-log ε) ^ (m - 1))` as `ε → 0⁺` on every sufficiently small open neighborhood of
`x₀`. -/
def HasWeightedLocalRLCTAt (K w : (ι → ℝ) → ℝ) (x₀ : ι → ℝ) (lam : ℝ) (m : ℕ) : Prop :=
  0 ≤ lam ∧ 1 ≤ m ∧
    ∃ U₀ ∈ 𝓝 x₀, ∀ U : Set (ι → ℝ), IsOpen U → x₀ ∈ U → U ⊆ U₀ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤
            weightedSublevelVolume K w U ε ∧
          weightedSublevelVolume K w U ε ≤
            ENNReal.ofReal (C * (ε ^ lam * (-Real.log ε) ^ (m - 1)))

/-- Definitional unfolding of `HasWeightedLocalRLCTAt`. -/
lemma hasWeightedLocalRLCTAt_def (K w : (ι → ℝ) → ℝ) (x₀ : ι → ℝ) (lam : ℝ) (m : ℕ) :
    HasWeightedLocalRLCTAt K w x₀ lam m =
      (0 ≤ lam ∧ 1 ≤ m ∧
        ∃ U₀ ∈ 𝓝 x₀, ∀ U : Set (ι → ℝ), IsOpen U → x₀ ∈ U → U ⊆ U₀ →
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
            ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
              ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤
                weightedSublevelVolume K w U ε ∧
              weightedSublevelVolume K w U ε ≤
                ENNReal.ofReal (C * (ε ^ lam * (-Real.log ε) ^ (m - 1)))) := by rfl

/-- Characterization of `HasWeightedLocalRLCTAt`. -/
@[grind =]
theorem hasWeightedLocalRLCTAt_iff {K w : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ} :
    HasWeightedLocalRLCTAt K w x₀ lam m ↔
      0 ≤ lam ∧ 1 ≤ m ∧
        ∃ U₀ ∈ 𝓝 x₀, ∀ U : Set (ι → ℝ), IsOpen U → x₀ ∈ U → U ⊆ U₀ →
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
            ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
              ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤
                weightedSublevelVolume K w U ε ∧
              weightedSublevelVolume K w U ε ≤
                ENNReal.ofReal (C * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := Iff.rfl

/-- Unweighted local learning coefficient and multiplicity predicate `HasLocalRLCTAt K x₀ lam m`. -/
def HasLocalRLCTAt (K : (ι → ℝ) → ℝ) (x₀ : ι → ℝ) (lam : ℝ) (m : ℕ) : Prop :=
  HasWeightedLocalRLCTAt K (fun _ ↦ 1) x₀ lam m

/-- Definitional unfolding of `HasLocalRLCTAt`. -/
lemma hasLocalRLCTAt_def (K : (ι → ℝ) → ℝ) (x₀ : ι → ℝ) (lam : ℝ) (m : ℕ) :
    HasLocalRLCTAt K x₀ lam m = HasWeightedLocalRLCTAt K (fun _ ↦ 1) x₀ lam m := by rfl

/-- Characterization of `HasLocalRLCTAt` directly in terms of `sublevelVolume`. -/
@[grind =]
theorem hasLocalRLCTAt_iff {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ} :
    HasLocalRLCTAt K x₀ lam m ↔
      0 ≤ lam ∧ 1 ≤ m ∧
        ∃ U₀ ∈ 𝓝 x₀, ∀ U : Set (ι → ℝ), IsOpen U → x₀ ∈ U → U ⊆ U₀ →
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
            ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
              ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤ sublevelVolume K U ε ∧
              sublevelVolume K U ε ≤
                ENNReal.ofReal (C * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := by
  simp [HasLocalRLCTAt, HasWeightedLocalRLCTAt]

/-- Criterion for `HasWeightedLocalRLCTAt` from a cofinal family of small boxes around `x₀`:
if there exists `r₀ > 0` such that on every open `L∞`-ball `Metric.ball x₀ r` (`0 < r ≤ r₀`),
`weightedSublevelVolume K w (Metric.ball x₀ r) ε = Θ(ε ^ lam * (-log ε) ^ (m - 1))`, then
`HasWeightedLocalRLCTAt K w x₀ lam m` holds for ALL open neighborhoods `U ⊆ Metric.ball x₀ r₀`. -/
theorem hasWeightedLocalRLCTAt_of_ball {K w : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ}
    (hlam : 0 ≤ lam) (hm : 1 ≤ m) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤
            weightedSublevelVolume K w (Metric.ball x₀ r) ε ∧
          weightedSublevelVolume K w (Metric.ball x₀ r) ε ≤
            ENNReal.ofReal (C * (ε ^ lam * (-Real.log ε) ^ (m - 1)))) :
    HasWeightedLocalRLCTAt K w x₀ lam m := by
  refine ⟨hlam, hm, Metric.ball x₀ r₀, Metric.ball_mem_nhds x₀ hr₀, ?_⟩
  intro U hUopen hxU hUsub
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hUopen x₀ hxU
  set r := min r₁ r₀
  have hr_pos : 0 < r := lt_min hr₁_pos hr₀
  have hr_sub : Metric.ball x₀ r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left r₁ r₀)).trans hr₁_sub
  rcases hball r hr_pos (min_le_right r₁ r₀) with ⟨c, _, hc, _, hlow⟩
  rcases hball r₀ hr₀ le_rfl with ⟨_, C, _, hC, hhigh⟩
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hlow, hhigh] with ε hl hh
  exact ⟨hl.1.trans (weightedSublevelVolume_mono_set hr_sub ε),
    (weightedSublevelVolume_mono_set hUsub ε).trans hh.2⟩

/-- Box criterion for unweighted `HasLocalRLCTAt`. -/
theorem hasLocalRLCTAt_of_ball {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ}
    (hlam : 0 ≤ lam) (hm : 1 ≤ m) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤
            sublevelVolume K (Metric.ball x₀ r) ε ∧
          sublevelVolume K (Metric.ball x₀ r) ε ≤
            ENNReal.ofReal (C * (ε ^ lam * (-Real.log ε) ^ (m - 1)))) :
    HasLocalRLCTAt K x₀ lam m := by
  refine hasWeightedLocalRLCTAt_of_ball hlam hm hr₀ fun r hr hrr₀ ↦ ?_
  simpa using hball r hr hrr₀

/-- Uniqueness of the weighted local learning coefficient and multiplicity `(lam, m)`. -/
theorem HasWeightedLocalRLCTAt.unique {K w : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    {lam₁ lam₂ : ℝ} {m₁ m₂ : ℕ}
    (h₁ : HasWeightedLocalRLCTAt K w x₀ lam₁ m₁)
    (h₂ : HasWeightedLocalRLCTAt K w x₀ lam₂ m₂) :
    lam₁ = lam₂ ∧ m₁ = m₂ := by
  rcases h₁ with ⟨_, hm₁, U₁, hU₁, h1⟩
  rcases h₂ with ⟨_, hm₂, U₂, hU₂, h2⟩
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  rcases h1 U hU_open hxU (hU_sub.trans inter_subset_left) with ⟨c₁, C₁, hc₁, hC₁, hb₁⟩
  rcases h2 U hU_open hxU (hU_sub.trans inter_subset_right) with ⟨c₂, C₂, hc₂, hC₂, hb₂⟩
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  have h12 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      c₁ * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1)) ≤
        C₂ * (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1)) := by
    filter_upwards [self_mem_nhdsWithin, hlt1, hb₁, hb₂] with ε (hε0 : (0 : ℝ) < ε) hε1 b1 b2
    have hpos₂ : 0 < C₂ * (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1)) :=
      mul_pos hC₂ (rpow_mul_neg_log_pow_pos hε0 hε1)
    exact (ENNReal.ofReal_le_ofReal_iff hpos₂.le).mp (b1.1.trans b2.2)
  have h21 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      c₂ * (ε ^ lam₂ * (-Real.log ε) ^ (m₂ - 1)) ≤
        C₁ * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1)) := by
    filter_upwards [self_mem_nhdsWithin, hlt1, hb₁, hb₂] with ε (hε0 : (0 : ℝ) < ε) hε1 b1 b2
    have hpos₁ : 0 < C₁ * (ε ^ lam₁ * (-Real.log ε) ^ (m₁ - 1)) :=
      mul_pos hC₁ (rpow_mul_neg_log_pow_pos hε0 hε1)
    exact (ENNReal.ofReal_le_ofReal_iff hpos₁.le).mp (b2.1.trans b1.2)
  rcases eq_of_rpow_neg_log_pow_bounds hc₁ hC₂ h12 with hlt | ⟨heq, hk12⟩
  · rcases eq_of_rpow_neg_log_pow_bounds hc₂ hC₁ h21 with hgt | ⟨heq, _⟩
    · exact absurd (hlt.trans hgt) (lt_irrefl _)
    · linarith
  · rcases eq_of_rpow_neg_log_pow_bounds hc₂ hC₁ h21 with hgt | ⟨_, hk21⟩
    · linarith
    · exact ⟨heq, by omega⟩

/-- Uniqueness of the unweighted local learning coefficient and multiplicity `(lam, m)`. -/
theorem HasLocalRLCTAt.unique {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    {lam₁ lam₂ : ℝ} {m₁ m₂ : ℕ}
    (h₁ : HasLocalRLCTAt K x₀ lam₁ m₁) (h₂ : HasLocalRLCTAt K x₀ lam₂ m₂) :
    lam₁ = lam₂ ∧ m₁ = m₂ :=
  HasWeightedLocalRLCTAt.unique h₁ h₂

/-- Noncomputable extractor for the local learning coefficient `λ(x₀)` of `K` at `x₀` (returning `0`
if no local RLCT exists). -/
noncomputable def localRLCT (K : (ι → ℝ) → ℝ) (x₀ : ι → ℝ) : ℝ :=
  @dite _ (∃ lam m, HasLocalRLCTAt K x₀ lam m) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Noncomputable extractor for the local multiplicity `m(x₀)` of `K` at `x₀` (returning `0`
if no local RLCT exists). -/
noncomputable def localMultiplicity (K : (ι → ℝ) → ℝ) (x₀ : ι → ℝ) : ℕ :=
  @dite _ (∃ lam m, HasLocalRLCTAt K x₀ lam m) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (Classical.choose_spec h)) (fun _ ↦ 0)

/-- If `HasLocalRLCTAt K x₀ lam m`, then `localRLCT K x₀ = lam`. -/
theorem HasLocalRLCTAt.localRLCT_eq {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ}
    (h : HasLocalRLCTAt K x₀ lam m) : localRLCT K x₀ = lam := by
  have hex : ∃ lam' m', HasLocalRLCTAt K x₀ lam' m' := ⟨lam, m, h⟩
  simp only [localRLCT, dite_eq_left_of_eq_true (eq_true hex)]
  exact ((Classical.choose_spec (Classical.choose_spec hex)).unique h).1

/-- If `HasLocalRLCTAt K x₀ lam m`, then `localMultiplicity K x₀ = m`. -/
theorem HasLocalRLCTAt.localMultiplicity_eq {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ}
    (h : HasLocalRLCTAt K x₀ lam m) : localMultiplicity K x₀ = m := by
  have hex : ∃ lam' m', HasLocalRLCTAt K x₀ lam' m' := ⟨lam, m, h⟩
  simp only [localMultiplicity, dite_eq_left_of_eq_true (eq_true hex)]
  exact ((Classical.choose_spec (Classical.choose_spec hex)).unique h).2

/-- Invariance of `HasWeightedLocalRLCTAt` under `LocalAsympEquivAt` of both `K` and `w`. -/
theorem HasWeightedLocalRLCTAt.congr_asympEquiv {K₁ K₂ w₁ w₂ : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    {lam : ℝ} {m : ℕ}
    (hK : LocalAsympEquivAt K₁ K₂ x₀) (hw : LocalAsympEquivAt w₁ w₂ x₀)
    (h : HasWeightedLocalRLCTAt K₂ w₂ x₀ lam m) :
    HasWeightedLocalRLCTAt K₁ w₁ x₀ lam m := by
  rcases h with ⟨hlam, hm, U₀, hU₀, hbound⟩
  rcases hK with ⟨a₁, a₂, ha₁, ha₂, hKev⟩
  rcases hw with ⟨b₁, b₂, hb₁, hb₂, hwev⟩
  refine ⟨hlam, hm, U₀ ∩ ({x | a₁ * K₂ x ≤ K₁ x ∧ K₁ x ≤ a₂ * K₂ x} ∩
    {x | b₁ * w₂ x ≤ w₁ x ∧ w₁ x ≤ b₂ * w₂ x}),
    Filter.inter_mem hU₀ (Filter.inter_mem hKev hwev), ?_⟩
  intro U hUopen hxU hUsub
  rcases hbound U hUopen hxU (hUsub.trans inter_subset_left) with ⟨c, C, hc, hC, hb⟩
  have hK_on : ∀ x ∈ U, a₁ * K₂ x ≤ K₁ x ∧ K₁ x ≤ a₂ * K₂ x :=
    fun x hx ↦ (hUsub hx).2.1
  have hw_on : ∀ x ∈ U, b₁ * w₂ x ≤ w₁ x ∧ w₁ x ≤ b₂ * w₂ x :=
    fun x hx ↦ (hUsub hx).2.2
  have ha₂_inv : 0 < a₂⁻¹ := inv_pos.mpr ha₂
  have ha₁_inv : 0 < a₁⁻¹ := inv_pos.mpr ha₁
  have hscale_tendsto : ∀ {s : ℝ}, 0 < s →
      Tendsto (fun ε : ℝ ↦ s * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := fun {s} hs ↦ by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun ε : ℝ ↦ s * ε) (𝓝 (0 : ℝ)) (𝓝 (s * 0)) :=
        (continuous_const.mul continuous_id).continuousAt
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
      exact mul_pos hs hε
  have hb_low := ((hscale_tendsto ha₂_inv).eventually hb).mono fun ε hε ↦ hε.1
  have hb_high := ((hscale_tendsto ha₁_inv).eventually hb).mono fun ε hε ↦ hε.2
  have hr₂ := eventually_rescale_rpow_neg_log_pow (lam := lam) ha₂_inv (m - 1)
  have hr₁ := eventually_rescale_rpow_neg_log_pow (lam := lam) ha₁_inv (m - 1)
  refine ⟨b₁ * c * ((a₂⁻¹) ^ lam / 2), b₂ * C * (2 * (a₁⁻¹) ^ lam),
    by positivity, by positivity, ?_⟩
  filter_upwards [hb_low, hb_high, hr₂, hr₁] with ε hbl hbh hsc₂ hsc₁
  constructor
  · have hsub : {x ∈ U | K₂ x < a₂⁻¹ * ε} ⊆ {x ∈ U | K₁ x < ε} := fun x ⟨hxU, hxK⟩ ↦
      ⟨hxU, (hK_on x hxU).2.trans_lt ((lt_inv_mul_iff₀ ha₂).mp hxK)⟩
    have hle_real : c * ((a₂⁻¹) ^ lam / 2 * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤
        c * ((a₂⁻¹ * ε) ^ lam * (-Real.log (a₂⁻¹ * ε)) ^ (m - 1)) :=
      mul_le_mul_of_nonneg_left hsc₂.1 hc.le
    calc ENNReal.ofReal (b₁ * c * ((a₂⁻¹) ^ lam / 2) * (ε ^ lam * (-Real.log ε) ^ (m - 1)))
        = ENNReal.ofReal b₁ *
            ENNReal.ofReal (c * ((a₂⁻¹) ^ lam / 2 * (ε ^ lam * (-Real.log ε) ^ (m - 1)))) := by
          rw [← ENNReal.ofReal_mul hb₁.le]; congr 1; ring
      _ ≤ ENNReal.ofReal b₁ *
            ENNReal.ofReal (c * ((a₂⁻¹ * ε) ^ lam * (-Real.log (a₂⁻¹ * ε)) ^ (m - 1))) := by
          gcongr
      _ ≤ ENNReal.ofReal b₁ * weightedSublevelVolume K₂ w₂ U (a₂⁻¹ * ε) := by
          gcongr
      _ = weightedSublevelVolume K₂ (fun x ↦ b₁ * w₂ x) U (a₂⁻¹ * ε) := by
          rw [weightedSublevelVolume_def, weightedSublevelVolume_def,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr with x
          rw [← ENNReal.ofReal_mul hb₁.le]
      _ ≤ weightedSublevelVolume K₂ w₁ U (a₂⁻¹ * ε) :=
          weightedSublevelVolume_mono_weight hUopen.measurableSet
            (fun x hx ↦ ENNReal.ofReal_le_ofReal (hw_on x hx).1) _
      _ ≤ weightedSublevelVolume K₁ w₁ U ε := lintegral_mono_set hsub
  · have hsub : {x ∈ U | K₁ x < ε} ⊆ {x ∈ U | K₂ x < a₁⁻¹ * ε} := fun x ⟨hxU, hxK⟩ ↦
      ⟨hxU, (lt_inv_mul_iff₀ ha₁).mpr ((hK_on x hxU).1.trans_lt hxK)⟩
    have hle_real : C * ((a₁⁻¹ * ε) ^ lam * (-Real.log (a₁⁻¹ * ε)) ^ (m - 1)) ≤
        C * (2 * (a₁⁻¹) ^ lam * (ε ^ lam * (-Real.log ε) ^ (m - 1))) :=
      mul_le_mul_of_nonneg_left hsc₁.2 hC.le
    calc weightedSublevelVolume K₁ w₁ U ε
        ≤ weightedSublevelVolume K₁ (fun x ↦ b₂ * w₂ x) U ε :=
          weightedSublevelVolume_mono_weight hUopen.measurableSet
            (fun x hx ↦ ENNReal.ofReal_le_ofReal (hw_on x hx).2) _
      _ ≤ weightedSublevelVolume K₂ (fun x ↦ b₂ * w₂ x) U (a₁⁻¹ * ε) :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal b₂ * weightedSublevelVolume K₂ w₂ U (a₁⁻¹ * ε) := by
          rw [weightedSublevelVolume_def, weightedSublevelVolume_def,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr with x
          rw [ENNReal.ofReal_mul hb₂.le]
      _ ≤ ENNReal.ofReal b₂ *
            ENNReal.ofReal (C * ((a₁⁻¹ * ε) ^ lam * (-Real.log (a₁⁻¹ * ε)) ^ (m - 1))) := by
          gcongr
      _ ≤ ENNReal.ofReal b₂ *
            ENNReal.ofReal (C * (2 * (a₁⁻¹) ^ lam * (ε ^ lam * (-Real.log ε) ^ (m - 1)))) := by
          gcongr
      _ = ENNReal.ofReal (b₂ * C * (2 * (a₁⁻¹) ^ lam) * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := by
          rw [← ENNReal.ofReal_mul hb₂.le]; congr 1; ring

/-- Invariance of unweighted `HasLocalRLCTAt` under `LocalAsympEquivAt`. -/
theorem HasLocalRLCTAt.congr_asympEquiv {K₁ K₂ : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    {lam : ℝ} {m : ℕ}
    (hK : LocalAsympEquivAt K₁ K₂ x₀) (h : HasLocalRLCTAt K₂ x₀ lam m) :
    HasLocalRLCTAt K₁ x₀ lam m :=
  HasWeightedLocalRLCTAt.congr_asympEquiv hK (localAsympEquivAt_refl _ x₀) h

/-- A continuous strictly positive weight `w` at `x₀` does not change the local RLCT or
multiplicity. -/
theorem hasWeightedLocalRLCTAt_iff_of_continuousAt_pos {K w : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    {lam : ℝ} {m : ℕ} (hw : ContinuousAt w x₀) (hw_pos : 0 < w x₀) :
    HasWeightedLocalRLCTAt K w x₀ lam m ↔ HasLocalRLCTAt K x₀ lam m := by
  have hweq := localAsympEquivAt_one_of_continuousAt_pos hw hw_pos
  exact ⟨fun h ↦ HasWeightedLocalRLCTAt.congr_asympEquiv (localAsympEquivAt_refl K x₀) hweq.symm h,
    fun h ↦ HasWeightedLocalRLCTAt.congr_asympEquiv (localAsympEquivAt_refl K x₀) hweq h⟩

/-- The identically zero function has local learning coefficient `0` and multiplicity `1` at any
point `x₀ : ι → ℝ` (including when `ι` is empty). -/
theorem hasLocalRLCTAt_const_zero (x₀ : ι → ℝ) :
    HasLocalRLCTAt (fun _ : ι → ℝ ↦ (0 : ℝ)) x₀ 0 1 := by
  refine hasLocalRLCTAt_of_ball le_rfl le_rfl one_pos fun r hr _ ↦ ?_
  have hvol_pos : 0 < volume (Metric.ball x₀ r) := Metric.measure_ball_pos volume x₀ hr
  have hvol_lt : volume (Metric.ball x₀ r) < ⊤ := MeasureTheory.measure_ball_lt_top
  set v : ℝ := (volume (Metric.ball x₀ r)).toReal
  have hv_pos : 0 < v := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  refine ⟨v, v, hv_pos, hv_pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
  have hset : {x ∈ Metric.ball x₀ r | (0 : ℝ) < ε} = Metric.ball x₀ r := by
    ext x; simp [hε]
  simp only [sublevelVolume_def, hset, Real.rpow_zero, Nat.sub_self, pow_zero, mul_one,
    ENNReal.ofReal_toReal hvol_lt.ne, v, le_rfl, and_self]

/-- Non-vacuity and non-tautology witness for `HasLocalRLCTAt`: the constant zero function on
`Fin 1 → ℝ` has local RLCT `(0, 1)` and does not have `(1, 1)` or `(0, 2)`. -/
theorem exists_hasLocalRLCTAt_const_zero_and_not :
    HasLocalRLCTAt (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) 0 0 1 ∧
      ¬ HasLocalRLCTAt (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) 0 1 1 ∧
      ¬ HasLocalRLCTAt (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) 0 0 2 := by
  have h0 := hasLocalRLCTAt_const_zero (0 : Fin 1 → ℝ)
  refine ⟨h0, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (h0.unique h).1; norm_num at this
  · have := (h0.unique h).2; omega

/-- Coordinate relabeling invariance of `HasWeightedLocalRLCTAt` along `e : κ ≃ ι`. -/
theorem HasWeightedLocalRLCTAt.comp_equiv {K w : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ}
    (h : HasWeightedLocalRLCTAt K w x₀ lam m) (e : κ ≃ ι) :
    HasWeightedLocalRLCTAt (fun y ↦ K (y ∘ e.symm)) (fun y ↦ w (y ∘ e.symm)) (x₀ ∘ e) lam m := by
  let φ : (κ → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  let φt : (κ → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.piCongrLeft (Y := fun _ : ι ↦ ℝ) e
  have hmp : MeasurePreserving φ volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e
  have hφ_apply : ∀ y : κ → ℝ, φ y = y ∘ e.symm := fun y ↦ by
    funext i; simp [φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hφt_eq : (φt : (κ → ℝ) → (ι → ℝ)) = φ := by
    funext y i
    rw [hφ_apply]
    change Equiv.piCongrLeft (fun _ : ι ↦ ℝ) e y i = y (e.symm i)
    simp [Equiv.piCongrLeft]
  have hφ_x₀ : φ (x₀ ∘ e) = x₀ := by
    rw [hφ_apply]; funext i; simp
  rcases h with ⟨hlam, hm, U₀, hU₀, hbound⟩
  refine ⟨hlam, hm, φt ⁻¹' U₀,
    φt.continuous.continuousAt.preimage_mem_nhds (by rwa [hφt_eq, hφ_x₀]), ?_⟩
  intro U hUopen hxU hUsub
  have himg_open : IsOpen (φt '' U) := φt.isOpenMap U hUopen
  have himg_mem : x₀ ∈ φt '' U := ⟨x₀ ∘ e, hxU, by rw [hφt_eq, hφ_x₀]⟩
  have himg_sub : φt '' U ⊆ U₀ := image_subset_iff.mpr hUsub
  rcases hbound (φt '' U) himg_open himg_mem himg_sub with ⟨c, C, hc, hC, hb⟩
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hb] with ε hε
  have hvol : weightedSublevelVolume (fun y ↦ K (y ∘ e.symm)) (fun y ↦ w (y ∘ e.symm)) U ε =
      weightedSublevelVolume K w (φt '' U) ε := by
    rw [weightedSublevelVolume_def, weightedSublevelVolume_def]
    have hset : φ '' {y ∈ U | K (y ∘ e.symm) < ε} = {x ∈ φt '' U | K x < ε} := by
      ext x
      simp only [mem_image, mem_ofPred_eq, hφt_eq]
      constructor
      · rintro ⟨y, ⟨hyU, hyK⟩, rfl⟩
        exact ⟨⟨y, hyU, rfl⟩, by rwa [hφ_apply]⟩
      · rintro ⟨⟨y, hyU, rfl⟩, hxK⟩
        exact ⟨y, ⟨hyU, by rwa [← hφ_apply]⟩, rfl⟩
    rw [← hset, ← hmp.setLIntegral_comp_emb φ.measurableEmbedding]
    congr with y
    rw [hφ_apply]
  rwa [hvol]

/-- Coordinate relabeling invariance of unweighted `HasLocalRLCTAt` along `e : κ ≃ ι`. -/
theorem HasLocalRLCTAt.comp_equiv {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ}
    (h : HasLocalRLCTAt K x₀ lam m) (e : κ ≃ ι) :
    HasLocalRLCTAt (fun y ↦ K (y ∘ e.symm)) (x₀ ∘ e) lam m :=
  HasWeightedLocalRLCTAt.comp_equiv h e

/-- Translation invariance:
`HasLocalRLCTAt (fun z ↦ K (z + x₀)) 0 lam m ↔ HasLocalRLCTAt K x₀ lam m`. -/
theorem hasLocalRLCTAt_comp_add_right_iff {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ} :
    HasLocalRLCTAt (fun z ↦ K (z + x₀)) 0 lam m ↔ HasLocalRLCTAt K x₀ lam m := by
  have shift : ∀ (F : (ι → ℝ) → ℝ) (p a : ι → ℝ),
      HasLocalRLCTAt F (p + a) lam m → HasLocalRLCTAt (fun z ↦ F (z + a)) p lam m := by
    intro F p a h
    rw [hasLocalRLCTAt_iff] at h ⊢
    rcases h with ⟨hlam, hm, U₀, hU₀, hbound⟩
    let τ : (ι → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.addRight a
    refine ⟨hlam, hm, τ ⁻¹' U₀, τ.continuous.continuousAt.preimage_mem_nhds hU₀, ?_⟩
    intro U hUopen hpU hUsub
    rcases hbound (τ '' U) (τ.isOpenMap U hUopen) ⟨p, hpU, rfl⟩
      (image_subset_iff.mpr hUsub) with ⟨c, C, hc, hC, hb⟩
    refine ⟨c, C, hc, hC, ?_⟩
    filter_upwards [hb] with ε hε
    have hvol : sublevelVolume (fun z ↦ F (z + a)) U ε = sublevelVolume F (τ '' U) ε := by
      simp only [sublevelVolume_def]
      have hset : (fun z ↦ z + a) '' {z ∈ U | F (z + a) < ε} = {x ∈ τ '' U | F x < ε} := by
        ext x
        simp only [τ, Homeomorph.coe_addRight, mem_image, mem_ofPred_eq]
        constructor
        · rintro ⟨z, ⟨hzU, hzF⟩, rfl⟩
          exact ⟨⟨z, hzU, rfl⟩, hzF⟩
        · rintro ⟨⟨z, hzU, rfl⟩, hxF⟩
          exact ⟨z, ⟨hzU, hxF⟩, rfl⟩
      rw [← hset, image_add_right, measure_preimage_add_right]
    rwa [hvol]
  constructor
  · intro h
    have h' := shift (fun z ↦ K (z + x₀)) x₀ (-x₀) (by simpa using h)
    simpa [add_assoc] using h'
  · intro h
    exact shift K 0 x₀ (by simpa using h)

/-- Forward translation invariance `HasLocalRLCTAt K x₀ lam m → HasLocalRLCTAt (K (· + x₀)) 0`. -/
theorem HasLocalRLCTAt.comp_add_right {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} {lam : ℝ} {m : ℕ}
    (h : HasLocalRLCTAt K x₀ lam m) :
    HasLocalRLCTAt (fun z ↦ K (z + x₀)) 0 lam m :=
  hasLocalRLCTAt_comp_add_right_iff.mpr h

/-- Invariance of `HasLocalRLCTAt` under a `C¹` local diffeomorphism `φ : (ι → ℝ) → (ι → ℝ)` around
`y₀` (with `ContDiffAt ℝ 1 φ y₀` and invertible derivative `f' : (ι → ℝ) ≃L[ℝ] (ι → ℝ)` at `y₀`,
for measurable `K`). -/
theorem HasLocalRLCTAt.comp_contDiffAt {K : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → (ι → ℝ)}
    {y₀ : ι → ℝ} {f' : (ι → ℝ) ≃L[ℝ] (ι → ℝ)} {lam : ℝ} {m : ℕ}
    (hKm : Measurable K) (hφ : ContDiffAt ℝ 1 φ y₀)
    (hf' : HasFDerivAt φ (f' : (ι → ℝ) →L[ℝ] (ι → ℝ)) y₀)
    (h : HasLocalRLCTAt K (φ y₀) lam m) :
    HasLocalRLCTAt (K ∘ φ) y₀ lam m := by
  let e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ) := hφ.toOpenPartialHomeomorph φ hf' one_ne_zero
  have hy₀_src : y₀ ∈ e.source := hφ.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  have he_eq : (e : (ι → ℝ) → (ι → ℝ)) = φ := hφ.toOpenPartialHomeomorph_coe hf' one_ne_zero
  have hdet₀ : 0 < |(f' : (ι → ℝ) →L[ℝ] (ι → ℝ)).det| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' f'.toLinearEquiv).ne_zero
  obtain ⟨W₁, hW₁_nhds, hφ_c1⟩ := hφ.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨W₂, hW₂_sub, hW₂_open, hy₀_W₂⟩ := mem_nhds_iff.mp hW₁_nhds
  have hcont_det : ContinuousAt (fun y ↦ |(fderiv ℝ φ y).det|) y₀ := by
    have hcont_fd : ContinuousAt (fderiv ℝ φ) y₀ :=
      ((hφ_c1.mono hW₂_sub).continuousOn_fderiv_of_isOpen hW₂_open le_rfl).continuousAt
        (hW₂_open.mem_nhds hy₀_W₂)
    exact (continuous_abs.comp ContinuousLinearMap.continuous_det).continuousAt.comp hcont_fd
  have hdet_y₀ : |(fderiv ℝ φ y₀).det| = |(f' : (ι → ℝ) →L[ℝ] (ι → ℝ)).det| := by
    rw [hf'.fderiv]
  set d₀ : ℝ := |(f' : (ι → ℝ) →L[ℝ] (ι → ℝ)).det|
  have hdet_bounds : ∀ᶠ y in 𝓝 y₀, d₀ / 2 ≤ |(fderiv ℝ φ y).det| ∧
      |(fderiv ℝ φ y).det| ≤ 2 * d₀ := by
    have hmem : Ioo (d₀ / 2) (2 * d₀) ∈ 𝓝 ((fun y ↦ |(fderiv ℝ φ y).det|) y₀) := by
      dsimp only
      rw [hdet_y₀]
      exact Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hcont_det.eventually hmem] with y hy
    exact ⟨hy.1.le, hy.2.le⟩
  rw [hasLocalRLCTAt_iff] at h ⊢
  rcases h with ⟨hlam, hm, U₀, hU₀, hbound⟩
  have hpre_U₀ : e ⁻¹' U₀ ∈ 𝓝 y₀ :=
    (e.continuousAt hy₀_src).preimage_mem_nhds (by rwa [he_eq])
  refine ⟨hlam, hm, e.source ∩ (W₂ ∩ (e ⁻¹' U₀ ∩
    {y | d₀ / 2 ≤ |(fderiv ℝ φ y).det| ∧ |(fderiv ℝ φ y).det| ≤ 2 * d₀})),
    Filter.inter_mem (e.open_source.mem_nhds hy₀_src)
      (Filter.inter_mem (hW₂_open.mem_nhds hy₀_W₂) (Filter.inter_mem hpre_U₀ hdet_bounds)), ?_⟩
  intro V hVopen hyV hVsub
  have hV_src : V ⊆ e.source := hVsub.trans inter_subset_left
  have hV_W₂ : V ⊆ W₂ := fun y hy ↦ (hVsub hy).2.1
  have hV_U₀ : φ '' V ⊆ U₀ := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_pre : y ∈ e ⁻¹' U₀ := (hVsub hy).2.2.1
    rwa [mem_preimage, he_eq] at hy_pre
  have hV_det : ∀ y ∈ V, d₀ / 2 ≤ |(fderiv ℝ φ y).det| ∧ |(fderiv ℝ φ y).det| ≤ 2 * d₀ :=
    fun y hy ↦ (hVsub hy).2.2.2
  have hφV_open : IsOpen (φ '' V) := by
    rw [← he_eq]
    exact e.isOpen_image_of_subset_source hVopen hV_src
  have hφV_mem : φ y₀ ∈ φ '' V := ⟨y₀, hyV, rfl⟩
  rcases hbound (φ '' V) hφV_open hφV_mem hV_U₀ with ⟨c, C, hc, hC, hb⟩
  refine ⟨c / (2 * d₀), C / (d₀ / 2), by positivity, by positivity, ?_⟩
  filter_upwards [hb] with ε ⟨hbl, hbh⟩
  set s := {y ∈ V | K (φ y) < ε}
  have hs_meas : MeasurableSet s := by
    have hφV_cont : Continuous (V.domRestrict φ) :=
      continuousOn_iff_continuous_domRestrict.mp (hφ_c1.mono (hV_W₂.trans hW₂_sub)).continuousOn
    have hA_meas : MeasurableSet {x : ι → ℝ | K x < ε} := measurableSet_lt hKm measurable_const
    have hpre_meas : MeasurableSet (V.domRestrict φ ⁻¹' {x : ι → ℝ | K x < ε}) :=
      hA_meas.preimage hφV_cont.measurable
    have himg_meas :=
      (MeasurableEmbedding.subtypeVal hVopen.measurableSet).measurableSet_image.mpr hpre_meas
    have heq_s : ((↑) '' (V.domRestrict φ ⁻¹' {x : ι → ℝ | K x < ε})) = s := by
      ext y
      simp only [s, mem_image, mem_preimage, mem_ofPred_eq, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hyV, hK⟩ ↦ ⟨hyV, hK⟩, fun ⟨hyV, hK⟩ ↦ ⟨hyV, hK⟩⟩
    rwa [heq_s] at himg_meas
  have hs_inj : InjOn φ s := by
    have hinj : InjOn e s := e.injOn.mono (fun y hy ↦ hV_src hy.1)
    rwa [he_eq] at hinj
  have hs_deriv : ∀ y ∈ s, HasFDerivWithinAt φ (fderiv ℝ φ y) s y := fun y hy ↦ by
    have hdiff : DifferentiableAt ℝ φ y :=
      ((hφ_c1.mono hW₂_sub).differentiableOn one_ne_zero).differentiableAt
        (hW₂_open.mem_nhds (hV_W₂ hy.1))
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  have himg_s : φ '' s = {x ∈ φ '' V | K x < ε} := by
    ext x
    simp only [s, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hyV, hyK⟩, rfl⟩
      exact ⟨⟨y, hyV, rfl⟩, hyK⟩
    · rintro ⟨⟨y, hyV, rfl⟩, hxK⟩
      exact ⟨y, ⟨hyV, hxK⟩, rfl⟩
  have hjac : sublevelVolume K (φ '' V) ε = ∫⁻ y in s, ENNReal.ofReal |(fderiv ℝ φ y).det| := by
    rw [sublevelVolume_def, ← himg_s,
      (lintegral_abs_det_fderiv_eq_addHaar_image volume hs_meas hs_deriv hs_inj).symm]
  have hjac_upper : sublevelVolume K (φ '' V) ε ≤
      ENNReal.ofReal (2 * d₀) * sublevelVolume (K ∘ φ) V ε := by
    rw [hjac, sublevelVolume_def]
    calc ∫⁻ y in s, ENNReal.ofReal |(fderiv ℝ φ y).det|
        ≤ ∫⁻ _ in s, ENNReal.ofReal (2 * d₀) :=
          setLIntegral_mono' hs_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hV_det y hy.1).2
      _ = ENNReal.ofReal (2 * d₀) * volume s := by simp
  have hjac_lower : ENNReal.ofReal (d₀ / 2) * sublevelVolume (K ∘ φ) V ε ≤
      sublevelVolume K (φ '' V) ε := by
    rw [hjac, sublevelVolume_def]
    calc ENNReal.ofReal (d₀ / 2) * volume s
        = ∫⁻ _ in s, ENNReal.ofReal (d₀ / 2) := by simp
      _ ≤ ∫⁻ y in s, ENNReal.ofReal |(fderiv ℝ φ y).det| :=
          setLIntegral_mono' hs_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hV_det y hy.1).1
  constructor
  · have hstep : ENNReal.ofReal (2 * d₀) *
        ENNReal.ofReal (c / (2 * d₀) * (ε ^ lam * (-Real.log ε) ^ (m - 1))) ≤
        ENNReal.ofReal (2 * d₀) * sublevelVolume (K ∘ φ) V ε := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have heq : 2 * d₀ * (c / (2 * d₀) * (ε ^ lam * (-Real.log ε) ^ (m - 1))) =
          c * (ε ^ lam * (-Real.log ε) ^ (m - 1)) := by
        field_simp [hdet₀.ne']
      rw [heq]
      exact hbl.trans hjac_upper
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp hstep
  · have hstep : ENNReal.ofReal (d₀ / 2) * sublevelVolume (K ∘ φ) V ε ≤
        ENNReal.ofReal (d₀ / 2) *
          ENNReal.ofReal (C / (d₀ / 2) * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have heq : d₀ / 2 * (C / (d₀ / 2) * (ε ^ lam * (-Real.log ε) ^ (m - 1))) =
          C * (ε ^ lam * (-Real.log ε) ^ (m - 1)) := by
        field_simp [hdet₀.ne']
      rw [heq]
      exact hjac_lower.trans hbh
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp hstep

/-- Symmetric direction of `C¹` local diffeomorphism invariance: if `K` is measurable, `K ∘ φ` has
local RLCT `(lam, m)` at `y₀`, and `φ` is a `C¹` local diffeomorphism around `y₀`, then `K` has
local RLCT `(lam, m)` at `φ y₀`. -/
theorem HasLocalRLCTAt.of_comp_contDiffAt {K : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → (ι → ℝ)}
    {y₀ : ι → ℝ} {f' : (ι → ℝ) ≃L[ℝ] (ι → ℝ)} {lam : ℝ} {m : ℕ}
    (hKm : Measurable K) (hφ : ContDiffAt ℝ 1 φ y₀)
    (hf' : HasFDerivAt φ (f' : (ι → ℝ) →L[ℝ] (ι → ℝ)) y₀)
    (h : HasLocalRLCTAt (K ∘ φ) y₀ lam m) :
    HasLocalRLCTAt K (φ y₀) lam m := by
  have hs : HasStrictFDerivAt φ (f' : (ι → ℝ) →L[ℝ] (ι → ℝ)) y₀ :=
    hφ.hasStrictFDerivAt hf' one_ne_zero
  let e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ) := hφ.toOpenPartialHomeomorph φ hf' one_ne_zero
  have hy₀_src : y₀ ∈ e.source := hφ.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  have hφy₀_tgt : φ y₀ ∈ e.target := hφ.image_mem_toOpenPartialHomeomorph_target hf' one_ne_zero
  have he_eq : (e : (ι → ℝ) → (ι → ℝ)) = φ := hφ.toOpenPartialHomeomorph_coe hf' one_ne_zero
  have hsymm_c1 : ContDiffAt ℝ 1 e.symm (φ y₀) := hφ.to_localInverse hf' one_ne_zero
  have hsymm_fd : HasFDerivAt e.symm (f'.symm : (ι → ℝ) →L[ℝ] (ι → ℝ)) (φ y₀) :=
    hs.to_localInverse.hasFDerivAt
  have hsymm_pt : e.symm (φ y₀) = y₀ := by
    have h1 := e.left_inv hy₀_src
    rwa [he_eq] at h1
  let Kloc : (ι → ℝ) → ℝ := Set.indicator e.source (K ∘ φ)
  have hKloc_meas : Measurable Kloc := by
    have hφ_cont : Continuous (e.source.domRestrict φ) := by
      rw [← he_eq]
      exact continuousOn_iff_continuous_domRestrict.mp e.continuousOn
    refine measurable_of_Iio fun a ↦ ?_
    have hpre : MeasurableSet (e.source.domRestrict φ ⁻¹' {x | K x < a}) :=
      (measurableSet_lt hKm measurable_const).preimage hφ_cont.measurable
    have himg : MeasurableSet (((↑) : e.source → ι → ℝ) ''
        (e.source.domRestrict φ ⁻¹' {x | K x < a})) :=
      (MeasurableEmbedding.subtypeVal e.open_source.measurableSet).measurableSet_image.mpr hpre
    have himg_eq : (((↑) : e.source → ι → ℝ) ''
        (e.source.domRestrict φ ⁻¹' {x | K x < a})) = {y ∈ e.source | K (φ y) < a} := by
      ext y
      simp only [mem_image, mem_preimage, mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨hy, hK⟩ ↦ ⟨hy, hK⟩, fun ⟨hy, hK⟩ ↦ ⟨hy, hK⟩⟩
    rw [himg_eq] at himg
    by_cases ha0 : (0 : ℝ) < a
    · have hset : Kloc ⁻¹' Iio a = {y ∈ e.source | K (φ y) < a} ∪ e.sourceᶜ := by
        ext y
        by_cases hy : y ∈ e.source <;> simp [Kloc, Set.indicator_of_mem, Set.indicator_of_notMem,
          hy, ha0]
      rw [hset]
      exact himg.union e.open_source.measurableSet.compl
    · have hset : Kloc ⁻¹' Iio a = {y ∈ e.source | K (φ y) < a} := by
        ext y
        by_cases hy : y ∈ e.source <;> simp [Kloc, Set.indicator_of_mem, Set.indicator_of_notMem,
          hy, ha0]
      rw [hset]
      exact himg
  have hKloc : HasLocalRLCTAt Kloc (e.symm (φ y₀)) lam m := by
    rw [hsymm_pt]
    refine h.congr_asympEquiv (localAsympEquivAt_of_eventuallyEq ?_)
    filter_upwards [e.open_source.mem_nhds hy₀_src] with y hy
    simp [Kloc, Set.indicator_of_mem hy]
  have hpull := hKloc.comp_contDiffAt hKloc_meas hsymm_c1 hsymm_fd
  refine hpull.congr_asympEquiv (localAsympEquivAt_of_eventuallyEq ?_)
  filter_upwards [e.open_target.mem_nhds hφy₀_tgt] with x hx
  simp only [Function.comp_apply, Kloc]
  have hx_src : e.symm x ∈ e.source := e.map_target hx
  rw [Set.indicator_of_mem hx_src]
  simp only [Function.comp_apply]
  have hright := e.right_inv hx
  rw [he_eq] at hright
  rw [hright]

/-- Biconditional `C¹` local diffeomorphism invariance of `HasLocalRLCTAt`: if `K` is measurable and
`φ` is `C¹` at `y₀` with invertible Fréchet derivative, then `K ∘ φ` has local RLCT `(lam, m)` at
`y₀` if and only if `K` has local RLCT `(lam, m)` at `φ y₀`. -/
theorem hasLocalRLCTAt_comp_contDiffAt_iff {K : (ι → ℝ) → ℝ} {φ : (ι → ℝ) → (ι → ℝ)}
    {y₀ : ι → ℝ} {f' : (ι → ℝ) ≃L[ℝ] (ι → ℝ)} {lam : ℝ} {m : ℕ}
    (hKm : Measurable K) (hφ : ContDiffAt ℝ 1 φ y₀)
    (hf' : HasFDerivAt φ (f' : (ι → ℝ) →L[ℝ] (ι → ℝ)) y₀) :
    HasLocalRLCTAt (K ∘ φ) y₀ lam m ↔ HasLocalRLCTAt K (φ y₀) lam m :=
  ⟨fun h ↦ h.of_comp_contDiffAt hKm hφ hf', fun h ↦ h.comp_contDiffAt hKm hφ hf'⟩

/-- Adding unused coordinates `κ` leaves the local learning coefficient and multiplicity unchanged:
if `K : (ι → ℝ) → ℝ` has local RLCT `(lam, m)` at `x₀`, then `z ↦ K (z ∘ Sum.inl)` on `ι ⊕ κ → ℝ`
has local RLCT `(lam, m)` at `Sum.elim x₀ y₀`. -/
theorem HasLocalRLCTAt.sum_inl {K : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} (y₀ : κ → ℝ)
    {lam : ℝ} {m : ℕ} (h : HasLocalRLCTAt K x₀ lam m) :
    HasLocalRLCTAt (fun z : ι ⊕ κ → ℝ ↦ K (z ∘ Sum.inl)) (Sum.elim x₀ y₀) lam m := by
  rw [hasLocalRLCTAt_iff] at h
  rcases h with ⟨hlam, hm, U₀, hU₀, hbound⟩
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU₀
  refine hasLocalRLCTAt_of_ball hlam hm hr₀ fun r hr hrr₀ ↦ ?_
  rcases hbound (Metric.ball x₀ r) Metric.isOpen_ball (Metric.mem_ball_self hr)
    ((Metric.ball_subset_ball hrr₀).trans hr₀_sub) with ⟨c, C, hc, hC, hb⟩
  have hvol_y_pos : 0 < volume (Metric.ball y₀ r) := Metric.measure_ball_pos volume y₀ hr
  have hvol_y_lt : volume (Metric.ball y₀ r) < ⊤ := MeasureTheory.measure_ball_lt_top
  set vy : ℝ := (volume (Metric.ball y₀ r)).toReal
  have hvy_pos : 0 < vy := ENNReal.toReal_pos hvol_y_pos.ne' hvol_y_lt.ne
  let ψ : ((ι → ℝ) × (κ → ℝ)) ≃ᵐ (ι ⊕ κ → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)).symm
  have hmp : MeasurePreserving ψ (volume.prod volume) volume :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ ↦ ℝ)
  refine ⟨c * vy, C * vy, mul_pos hc hvy_pos, mul_pos hC hvy_pos, ?_⟩
  filter_upwards [hb] with ε ⟨hbl, hbh⟩
  have hvol_eq : sublevelVolume (fun z : ι ⊕ κ → ℝ ↦ K (z ∘ Sum.inl))
      (Metric.ball (Sum.elim x₀ y₀) r) ε =
      sublevelVolume K (Metric.ball x₀ r) ε * ENNReal.ofReal vy := by
    rw [sublevelVolume_def, sublevelVolume_def, ENNReal.ofReal_toReal hvol_y_lt.ne,
      ← Measure.prod_prod]
    have hset : ψ ⁻¹' {z ∈ Metric.ball (Sum.elim x₀ y₀) r | K (z ∘ Sum.inl) < ε} =
        {x ∈ Metric.ball x₀ r | K x < ε} ×ˢ Metric.ball y₀ r := by
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, Metric.mem_ball, dist_pi_lt_iff hr,
        Sum.forall, ψ, MeasurableEquiv.sumPiEquivProdPi]
      constructor
      · rintro ⟨⟨hx, hy⟩, hK⟩
        exact ⟨⟨hx, hK⟩, hy⟩
      · rintro ⟨⟨hx, hK⟩, hy⟩
        exact ⟨⟨hx, hy⟩, hK⟩
    rw [← hmp.measure_preimage_emb ψ.measurableEmbedding, hset]
  rw [hvol_eq]
  constructor
  · calc ENNReal.ofReal (c * vy * (ε ^ lam * (-Real.log ε) ^ (m - 1)))
        = ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (m - 1))) * ENNReal.ofReal vy := by
          rw [← ENNReal.ofReal_mul' hvy_pos.le]; congr 1; ring
      _ ≤ sublevelVolume K (Metric.ball x₀ r) ε * ENNReal.ofReal vy := by gcongr
  · calc sublevelVolume K (Metric.ball x₀ r) ε * ENNReal.ofReal vy
        ≤ ENNReal.ofReal (C * (ε ^ lam * (-Real.log ε) ^ (m - 1))) * ENNReal.ofReal vy := by
          gcongr
      _ = ENNReal.ofReal (C * vy * (ε ^ lam * (-Real.log ε) ^ (m - 1))) := by
          rw [← ENNReal.ofReal_mul' hvy_pos.le]; congr 1; ring

end LocalRLCT

end PaperLib.ProbabilityTheory
