module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.Maximum

/-!
# Gaussian Width, Sudakov Minoration, Borell–TIS Concentration, and Talagrand's Growth Condition

Finite-dimensional Gaussian geometry for Talagrand's majorizing measures theorem on `Fin d → ℝ`:
Euclidean distance and Gaussian width, Sudakov minoration with explicit constant `1 / 200`,
Borell–TIS sub-Gaussian concentration for finite Gaussian maxima via Lipschitz Gaussian
concentration (`LipschitzWith.hasSubgaussianMGF_stdGaussian_sub_integral`), Talagrand's growth
condition, and Talagrand's abstract partitioning tree construction yielding an admissible chaining
sequence controlled by `gaussianWidth`.

## Main declarations

* `ProbabilityTheory.euclideanDist`, `euclideanDist_def`, `euclideanDist_nonneg`,
  `euclideanDist_self`, `euclideanDist_comm`, `euclideanDist_triangle`,
  `euclideanDist_eq_norm_toLp_sub`.
* `ProbabilityTheory.gaussianWidth`, `gaussianWidth_def`, `gaussianWidth_empty`,
  `gaussianWidth_singleton`, `gaussianWidth_nonneg`, `gaussianWidth_mono`,
  `gaussianWidth_translate`.
* `ProbabilityTheory.sudakov_minoration`: Sudakov minoration (`c_S = 1 / 200`).
* `ProbabilityTheory.hasSubgaussianMGF_sup'_sub_integral_pi_gaussianReal`: Borell–TIS
  sub-Gaussian concentration for finite Gaussian maxima.
* `ProbabilityTheory.talagrand_growth_condition`: Talagrand's growth condition (`r₀ = 1600`,
  `c_G = 1 / 400`).
* `ProbabilityTheory.exists_admissible_chaining_le_gaussianWidth`: Talagrand's abstract
  partitioning theorem (`C_MM = 200000000`).
* `ProbabilityTheory.exists_fin_two_gaussianWidth_witness`: non-vacuity witness on `Fin 2 → ℝ`.
-/

public section

noncomputable section

open MeasureTheory Real
open scoped BigOperators NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Euclidean Distance and Gaussian Width on `Fin d → ℝ` -/

section BasicDefs

/-- The Euclidean ($L^2$) distance between two vectors in `Fin d → ℝ`. -/
def euclideanDist (d : ℕ) (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)

/-- Definitional unfolding of `euclideanDist`. -/
theorem euclideanDist_def (d : ℕ) (x y : Fin d → ℝ) :
    euclideanDist d x y = Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2) := by rfl

/-- `euclideanDist` coincides with the `EuclideanSpace ℝ (Fin d)` norm of the difference. -/
theorem euclideanDist_eq_norm_toLp_sub (d : ℕ) (x y : Fin d → ℝ) :
    euclideanDist d x y = ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
  rw [euclideanDist_def, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])

@[simp] theorem euclideanDist_self (d : ℕ) (x : Fin d → ℝ) : euclideanDist d x x = 0 := by
  simp [euclideanDist_def]

theorem euclideanDist_nonneg (d : ℕ) (x y : Fin d → ℝ) : 0 ≤ euclideanDist d x y :=
  Real.sqrt_nonneg _

theorem euclideanDist_comm (d : ℕ) (x y : Fin d → ℝ) :
    euclideanDist d x y = euclideanDist d y x := by
  rw [euclideanDist_def, euclideanDist_def]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by ring)

theorem euclideanDist_triangle (d : ℕ) (x y z : Fin d → ℝ) :
    euclideanDist d x z ≤ euclideanDist d x y + euclideanDist d y z := by
  simp only [euclideanDist_eq_norm_toLp_sub]
  simpa only [sub_add_sub_cancel] using
    norm_add_le (WithLp.toLp 2 x - WithLp.toLp 2 y) (WithLp.toLp 2 y - WithLp.toLp 2 z)

@[simp] theorem euclideanDist_eq_zero {d : ℕ} {x y : Fin d → ℝ} :
    euclideanDist d x y = 0 ↔ x = y := by
  rw [euclideanDist_eq_norm_toLp_sub, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h,
    fun h ↦ by subst h; rfl⟩

/-- The Gaussian width of a finite subset `A ⊆ Fin d → ℝ`, defined as
`𝔼[sup_{t ∈ A} ∑ i, g i * t i]` under the standard i.i.d. Gaussian product measure (and `0` for the
empty set). -/
def gaussianWidth (d : ℕ) (A : Finset (Fin d → ℝ)) : ℝ :=
  if hA : A.Nonempty then
    ∫ g, A.sup' hA (fun t ↦ ∑ i : Fin d, g i * t i)
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
  else 0

/-- Definitional unfolding of `gaussianWidth`. -/
theorem gaussianWidth_def (d : ℕ) (A : Finset (Fin d → ℝ)) :
    gaussianWidth d A =
      if hA : A.Nonempty then
        ∫ g, A.sup' hA (fun t ↦ ∑ i : Fin d, g i * t i)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      else 0 := by rfl

@[simp] theorem gaussianWidth_empty (d : ℕ) : gaussianWidth d ∅ = 0 := by simp [gaussianWidth_def]

private lemma integrable_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun g : ι → ℝ ↦ g i) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp
    ((memLp_id_gaussianReal 1).integrable le_rfl).aestronglyMeasurable).mpr
    ((memLp_id_gaussianReal 1).integrable le_rfl)

private lemma integral_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) :
    ∫ g : ι → ℝ, g i ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
  have h := integral_map (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1)
    hmp.measurable.aemeasurable (f := fun x : ℝ ↦ x) continuous_id.aestronglyMeasurable
  rw [hmp.map_eq, integral_id_gaussianReal] at h; exact h.symm

private lemma integrable_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ ∑ i : ι, g i * t i) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  integrable_finsetSum Finset.univ fun i _ ↦ (integrable_eval_pi_gaussianReal i).mul_const (t i)

private lemma integral_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    ∫ g : ι → ℝ, (∑ i : ι, g i * t i) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_eval_pi_gaussianReal i).mul_const (t i)]
  simp [integral_mul_const, integral_eval_pi_gaussianReal]

private lemma integrable_sup'_linear_finset {d : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) :
    Integrable (fun g : Fin d → ℝ ↦ A.sup' hA (fun t ↦ ∑ i : Fin d, g i * t i))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum A fun t _ ↦ (integrable_linear_pi_gaussianReal t).norm).mono'
    (Continuous.finset_sup'_apply hA fun t _ ↦ by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  obtain ⟨t₀, ht₀, hsup⟩ := Finset.exists_mem_eq_sup' hA (fun t ↦ ∑ i : Fin d, g i * t i)
  rw [Real.norm_eq_abs, hsup]
  exact Finset.single_le_sum (f := fun t ↦ ‖∑ i : Fin d, g i * t i‖) (fun _ _ ↦ norm_nonneg _) ht₀

@[simp] theorem gaussianWidth_singleton (d : ℕ) (t : Fin d → ℝ) : gaussianWidth d {t} = 0 := by
  rw [gaussianWidth_def, dite_eq_left (Finset.singleton_nonempty t)]
  simpa using integral_linear_pi_gaussianReal t

/-- The Gaussian width of any finite subset of `Fin d → ℝ` is nonnegative. -/
theorem gaussianWidth_nonneg (d : ℕ) (A : Finset (Fin d → ℝ)) : 0 ≤ gaussianWidth d A := by
  rw [gaussianWidth_def]
  by_cases hA : A.Nonempty
  · rw [dite_eq_left hA]; obtain ⟨t₀, ht₀⟩ := hA
    have hle := integral_mono (integrable_linear_pi_gaussianReal t₀)
      (integrable_sup'_linear_finset ⟨t₀, ht₀⟩)
      fun g ↦ Finset.le_sup' (fun t ↦ ∑ i : Fin d, g i * t i) ht₀
    rwa [integral_linear_pi_gaussianReal] at hle
  · simp [hA]

/-- `gaussianWidth` is monotone with respect to subset inclusion. -/
theorem gaussianWidth_mono (d : ℕ) {A B : Finset (Fin d → ℝ)} (hAB : A ⊆ B) :
    gaussianWidth d A ≤ gaussianWidth d B := by
  by_cases hA : A.Nonempty
  · rw [gaussianWidth_def, gaussianWidth_def, dite_eq_left hA, dite_eq_left (hA.mono hAB)]
    exact integral_mono (integrable_sup'_linear_finset hA)
      (integrable_sup'_linear_finset (hA.mono hAB))
      fun g ↦ Finset.sup'_le hA _ fun t ht ↦
        Finset.le_sup' (fun s ↦ ∑ i : Fin d, g i * s i) (hAB ht)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, gaussianWidth_empty]; exact gaussianWidth_nonneg d B

/-- Translating a finite subset of `Fin d → ℝ` by a fixed vector leaves its Gaussian width
unchanged. -/
theorem gaussianWidth_translate (d : ℕ) (A : Finset (Fin d → ℝ)) (c : Fin d → ℝ) :
    gaussianWidth d (A.image fun t ↦ fun i ↦ t i + c i) = gaussianWidth d A := by
  classical
  by_cases hA : A.Nonempty
  · have hAc : (A.image fun t ↦ fun i ↦ t i + c i).Nonempty := hA.image _
    rw [gaussianWidth_def, gaussianWidth_def, dite_eq_left hAc, dite_eq_left hA]
    have hpt (g : Fin d → ℝ) :
        (A.image fun t ↦ fun i ↦ t i + c i).sup' hAc (fun s ↦ ∑ i : Fin d, g i * s i) =
          A.sup' hA (fun t ↦ ∑ i : Fin d, g i * t i) + ∑ i : Fin d, g i * c i := by
      rw [Finset.sup'_image]
      refine le_antisymm (Finset.sup'_le hA _ fun t ht ↦ ?_) ?_
      · simp_rw [Function.comp_apply, mul_add, Finset.sum_add_distrib]
        exact add_le_add_left (Finset.le_sup' (fun s ↦ ∑ i : Fin d, g i * s i) ht) _
      · obtain ⟨t₀, ht₀, hsup⟩ := Finset.exists_mem_eq_sup' hA (fun t ↦ ∑ i : Fin d, g i * t i)
        rw [hsup, ← Finset.sum_add_distrib, show ∑ i : Fin d, (g i * t₀ i + g i * c i) =
            ∑ i : Fin d, g i * (t₀ i + c i) by simp_rw [mul_add]]
        exact Finset.le_sup' (fun t ↦ ∑ i : Fin d, g i * (t i + c i)) ht₀
    simp_rw [hpt]
    rw [integral_add (integrable_sup'_linear_finset hA) (integrable_linear_pi_gaussianReal c),
      integral_linear_pi_gaussianReal, add_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp

/-- Translating by `-c` leaves `gaussianWidth` unchanged. -/
theorem gaussianWidth_sub_const (d : ℕ) (A : Finset (Fin d → ℝ)) (c : Fin d → ℝ) :
    gaussianWidth d (A.image fun t ↦ fun i ↦ t i - c i) = gaussianWidth d A := by
  simpa [sub_eq_add_neg] using gaussianWidth_translate d A (fun i ↦ -c i)

end BasicDefs

/-! ### 2. Sudakov Minoration -/

section SudakovMinoration

private lemma sqrt_log_card_div_le_integral_sup'_pi_gaussianReal {ι : Type*} [Fintype ι]
    [Nonempty ι] :
    √(Real.log (Fintype.card ι)) / 128 ≤
      ∫ h : ι → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ h i)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h := integral_map (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1)
    hmp.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [hmp.map_eq] at h
  have htau := TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_stdGaussian (ι := ι)
  have hle : √(Real.log (Fintype.card ι)) / 128 ≤ √(Real.log (Fintype.card ι)) / 110 := by
    have : 0 ≤ √(Real.log (Fintype.card ι)) := Real.sqrt_nonneg _
    linarith
  exact hle.trans (htau.trans_eq h)

/-- **Sudakov minoration.** If `A ⊆ Fin d → ℝ` is a finite set whose distinct elements are pairwise
at Euclidean distance at least `a ≥ 0`, then
`(1 / 200) * a * √(log |A|) ≤ gaussianWidth d A`. -/
theorem sudakov_minoration (d : ℕ) (A : Finset (Fin d → ℝ)) {a : ℝ} (ha : 0 ≤ a)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → a ≤ euclideanDist d x y) :
    (1 / 200 : ℝ) * a * √(Real.log A.card) ≤ gaussianWidth d A := by
  classical
  by_cases hA : A.Nonempty
  · have : Nonempty A := hA.to_subtype
    let B : A → Fin d → ℝ := fun x i ↦ x.val i
    let C : A → A → ℝ := fun x y ↦ if x = y then a / √2 else 0
    have hcomp : ∀ x y : A, ∑ z : A, (C x z - C y z) ^ 2 ≤ ∑ i : Fin d, (B x i - B y i) ^ 2 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; simp
      · have hsq : a ^ 2 ≤ ∑ i : Fin d, (x.val i - y.val i) ^ 2 := by
          rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
          exact pow_le_pow_left₀ ha (hsep x.val x.property y.val y.property
              (Subtype.coe_ne_coe.mpr hxy)) 2
        have hC_sum : ∑ z : A, (C x z - C y z) ^ 2 = a ^ 2 := by
          have hterm (z : A) : (C x z - C y z) ^ 2 =
              (if z = x then (a / √2) ^ 2 else 0) + (if z = y then (a / √2) ^ 2 else 0) := by
            by_cases hzx : z = x
            · subst hzx; simp [C, hxy, Ne.symm hxy]
            · by_cases hzy : z = y
              · subst hzy; simp [C, hxy, Ne.symm hxy]
              · simp [C, hzx, hzy, Ne.symm hzx, Ne.symm hzy]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [div_pow, Real.sq_sqrt zero_le_two]; ring
        rwa [hC_sum]
    have hsf := TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal C B hcomp
    have hC_eval (h : A → ℝ) :
        (Finset.univ.sup' Finset.univ_nonempty fun x : A ↦ ∑ z : A, C x z * h z) =
          (a / √2) * Finset.univ.sup' Finset.univ_nonempty (fun x : A ↦ h x) := by
      simp_rw [show ∀ x : A, ∑ z : A, C x z * h z = (a / √2) * h x from fun x ↦ by simp [C]]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun z : A ↦ h z) (Finset.mem_univ x))
          (div_nonneg ha (Real.sqrt_nonneg 2))) ?_
      obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z : A ↦ h z)
      rw [hx₀]; exact Finset.le_sup' (fun z : A ↦ (a / √2) * h z) (Finset.mem_univ x₀)
    have hB_eval (g : Fin d → ℝ) :
        (Finset.univ.sup' Finset.univ_nonempty fun x : A ↦ ∑ i : Fin d, B x i * g i) =
          A.sup' hA (fun t ↦ ∑ i : Fin d, g i * t i) :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ by
          simp_rw [B, mul_comm (x.val _)]; exact Finset.le_sup'
              (fun t ↦ ∑ i : Fin d, g i * t i) x.property)
        (Finset.sup'_le hA _ fun t ht ↦ by
          simp_rw [mul_comm (g _)]
          exact Finset.le_sup' (fun x : A ↦ ∑ i : Fin d, B x i * g i) (Finset.mem_univ ⟨t, ht⟩))
    simp_rw [hC_eval, hB_eval] at hsf; rw [integral_const_mul] at hsf
    rw [gaussianWidth_def, dite_eq_left hA]
    have hlb := sqrt_log_card_div_le_integral_sup'_pi_gaussianReal (ι := A)
    rw [Fintype.card_coe] at hlb
    have hsqrt2 : √2 ≤ 200 / 128 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hconst : (1 / 200 : ℝ) ≤ (1 / √2) * (1 / 128) := by
      have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
      rw [one_div_mul_one_div, one_div_le_one_div (by norm_num) (by positivity)]; linarith
    have hprod : (1 / 200 : ℝ) * a * √(Real.log A.card) ≤
        (a / √2) * (√(Real.log A.card) / 128) := by
      have hlog_nn : 0 ≤ √(Real.log A.card) := Real.sqrt_nonneg _
      exact (by gcongr : (1 / 200 : ℝ) * a * √(Real.log A.card) ≤
        ((1 / √2) * (1 / 128)) * a * √(Real.log A.card)).trans_eq (by ring)
    exact hprod.trans
      ((mul_le_mul_of_nonneg_left hlb (div_nonneg ha (Real.sqrt_nonneg 2))).trans hsf)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp

end SudakovMinoration

/-! ### 3. Borell–TIS Concentration for Finite Gaussian Maxima -/

section BorellTIS

/-- **Borell–TIS sub-Gaussian concentration for finite Gaussian maxima.**
If `A ⊆ Fin d → ℝ` is nonempty and every `t ∈ A` satisfies `euclideanDist d t t₀ ≤ R`, then the
centered maximum `g ↦ sup_{t ∈ A} ∑ i, g i * (t i - t₀ i) - 𝔼[sup_{t ∈ A} ∑ i, g i * (t i - t₀ i)]`
is sub-Gaussian with variance proxy `(NNReal.pi ^ 2 / 4) * R²` under the standard i.i.d. Gaussian
product measure. -/
theorem hasSubgaussianMGF_sup'_sub_integral_pi_gaussianReal
    {d : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) (t₀ : Fin d → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hRad : ∀ t ∈ A, euclideanDist d t t₀ ≤ R) :
    let γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    let M : (Fin d → ℝ) → ℝ := fun g ↦ A.sup' hA fun t ↦ ∑ i : Fin d, g i * (t i - t₀ i)
    HasSubgaussianMGF (fun g ↦ M g - ∫ g', M g' ∂γ)
      (NNReal.pi ^ 2 / 4 * (Real.toNNReal R) ^ 2) γ := by
  intro γ M
  set μE : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  set ME : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ A.sup' hA fun t ↦ ∑ i : Fin d, x i * (t i - t₀ i)
  set K : ℝ≥0 := Real.toNNReal R
  set c : ℝ≥0 := NNReal.pi ^ 2 / 4 * K ^ 2
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) γ μE :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hME_lip : LipschitzWith K ME := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal R hR]
    have hsub (u v : EuclideanSpace ℝ (Fin d)) : ME u - ME v ≤ R * ‖u - v‖ := by
      obtain ⟨t, ht, hsup⟩ :=
        Finset.exists_mem_eq_sup' hA fun t ↦ ∑ i : Fin d, u i * (t i - t₀ i)
      have hv : ∑ i : Fin d, v i * (t i - t₀ i) ≤ ME v :=
        Finset.le_sup' (fun s ↦ ∑ i : Fin d, v i * (s i - t₀ i)) ht
      have hdiff : ∑ i : Fin d, u i * (t i - t₀ i) - ∑ i : Fin d, v i * (t i - t₀ i) =
          ⟪u - v, WithLp.toLp 2 t - WithLp.toLp 2 t₀⟫ := by
        rw [← Finset.sum_sub_distrib, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
      calc ME u - ME v
          ≤ ∑ i : Fin d, u i * (t i - t₀ i) - ∑ i : Fin d, v i * (t i - t₀ i) := by linarith
        _ = ⟪u - v, WithLp.toLp 2 t - WithLp.toLp 2 t₀⟫ := hdiff
        _ ≤ ‖u - v‖ * ‖WithLp.toLp 2 t - WithLp.toLp 2 t₀‖ := real_inner_le_norm _ _
        _ = ‖u - v‖ * euclideanDist d t t₀ := by rw [euclideanDist_eq_norm_toLp_sub]
        _ ≤ ‖u - v‖ * R := mul_le_mul_of_nonneg_left (hRad t ht) (norm_nonneg _)
        _ = R * ‖u - v‖ := mul_comm _ _
    exact abs_sub_le_iff.mpr ⟨hsub x y, by simpa only [norm_sub_rev] using hsub y x⟩
  have hME_cont : Continuous ME := hME_lip.continuous
  have hM_int_eq : ∫ g', M g' ∂γ = ∫ x', ME x' ∂μE := by
    have h := integral_map (μ := γ) hmp.measurable.aemeasurable hME_cont.aestronglyMeasurable
    rw [hmp.map_eq] at h; exact h.symm
  have hE : HasSubgaussianMGF (fun x ↦ ME x - ∫ x', ME x' ∂μE) c μE :=
    hME_lip.hasSubgaussianMGF_stdGaussian_sub_integral
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · have hintE := hE.integrable_exp_mul u
    rw [show (fun g ↦ Real.exp (u * (M g - ∫ g', M g' ∂γ))) =
        (fun x ↦ Real.exp (u * (ME x - ∫ x', ME x' ∂μE))) ∘ WithLp.toLp 2 from
          funext fun g ↦ by simp only [Function.comp_apply, hM_int_eq]; rfl]
    exact (hmp.integrable_comp hintE.aestronglyMeasurable).mpr hintE
  · rw [mgf]
    have hcont_exp : Continuous (fun x ↦ Real.exp (u * (ME x - ∫ x', ME x' ∂μE))) :=
      Real.continuous_exp.comp (continuous_const.mul (hME_cont.sub continuous_const))
    have hmap := integral_map (μ := γ) hmp.measurable.aemeasurable hcont_exp.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    have heq_int : ∫ g, Real.exp (u * (M g - ∫ g', M g' ∂γ)) ∂γ =
        ∫ x, Real.exp (u * (ME x - ∫ x', ME x' ∂μE)) ∂μE := by
      rw [hmap]; exact integral_congr_ae (ae_of_all _ fun g ↦ by simp only [hM_int_eq]; rfl)
    rw [heq_int]; exact hE.mgf_le u

end BorellTIS

/-! ### 4. Talagrand's Growth Condition -/

section TalagrandGrowth

/-- **Talagrand's growth condition for Gaussian width.**
With universal constants `r₀ = 1600` and `c_G = 1 / 400`, if `t : Fin m → (Fin d → ℝ)` (`m ≥ 2`)
are pairwise `a`-separated (`a > 0`) and `A : Fin m → Finset (Fin d → ℝ)` are nonempty sets with
every `s ∈ A i` at Euclidean distance at most `a / 1600` from `t i`, then
`(1 / 400) * a * √(log m) + min_i gaussianWidth d (A i) ≤ gaussianWidth d (⋃ i, A i)`. -/
theorem talagrand_growth_condition {d m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a)
    (t : Fin m → (Fin d → ℝ))
    (hsep : ∀ i j : Fin m, i ≠ j → a ≤ euclideanDist d (t i) (t j))
    (A : Fin m → Finset (Fin d → ℝ)) (hAne : ∀ i : Fin m, (A i).Nonempty)
    (hRad : ∀ i : Fin m, ∀ s ∈ A i, euclideanDist d s (t i) ≤ a / 1600) :
    (1 / 400 : ℝ) * a * √(Real.log m) +
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
          (fun i : Fin m ↦ gaussianWidth d (A i)) ≤
      gaussianWidth d (Finset.univ.biUnion A) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  set U : Finset (Fin d → ℝ) := Finset.univ.biUnion A
  have hUne : U.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := huniv; exact (hAne i₀).mono (Finset.subset_biUnion_of_mem A hi₀)
  let X : Fin m → (Fin d → ℝ) → ℝ :=
    fun i g ↦ (A i).sup' (hAne i) fun s ↦ ∑ k : Fin d, g k * (s k - t i k)
  let Y : Fin m → (Fin d → ℝ) → ℝ := fun i g ↦ X i g - ∫ g', X i g' ∂γ
  have hEX (i : Fin m) : ∫ g, X i g ∂γ = gaussianWidth d (A i) := by
    have htr := gaussianWidth_sub_const d (A i) (t i)
    rw [gaussianWidth_def, dite_eq_left ((hAne i).image _)] at htr
    rw [← htr]
    exact integral_congr_ae (ae_of_all _ fun g ↦ by dsimp only [X]; rw [Finset.sup'_image]; rfl)
  set c_B : ℝ≥0 := NNReal.pi ^ 2 / 4 * (Real.toNNReal (a / 1600)) ^ 2
  have hY_sub (i : Fin m) : HasSubgaussianMGF (Y i) c_B γ :=
    hasSubgaussianMGF_sup'_sub_integral_pi_gaussianReal (hAne i) (t i) (by positivity) (hRad i)
  set minW : ℝ := Finset.univ.inf' huniv (fun i : Fin m ↦ gaussianWidth d (A i))
  have hpt (g : Fin d → ℝ) :
      (Finset.univ.sup' huniv fun i : Fin m ↦ ∑ k : Fin d, g k * t i k) + minW -
          (Finset.univ.sup' huniv fun i : Fin m ↦ |Y i g|) ≤
        U.sup' hUne (fun u ↦ ∑ k : Fin d, g k * u k) := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' huniv (fun i : Fin m ↦ ∑ k : Fin d, g k * t i k)
    obtain ⟨s, hs, hs_sup⟩ :=
      Finset.exists_mem_eq_sup' (hAne j) (fun s ↦ ∑ k : Fin d, g k * (s k - t j k))
    have hsplit : ∑ k : Fin d, g k * s k =
        (∑ k : Fin d, g k * t j k) + ∑ k : Fin d, g k * (s k - t j k) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hU_ge := Finset.le_sup' (fun u ↦ ∑ k : Fin d, g k * u k)
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hs⟩)
    have hmin_le : minW ≤ ∫ g', X j g' ∂γ :=
      (Finset.inf'_le (fun i : Fin m ↦ gaussianWidth d (A i)) (Finset.mem_univ j)).trans_eq
        (hEX j).symm
    have hY_le : -Y j g ≤ Finset.univ.sup' huniv (fun i : Fin m ↦ |Y i g|) :=
      (neg_le_abs _).trans (Finset.le_sup' (fun i : Fin m ↦ |Y i g|) (Finset.mem_univ j))
    dsimp only [Y] at hY_le; linarith
  have hT_img : (Finset.univ.image t).Nonempty := huniv.image t
  have hsup_t_eq (g : Fin d → ℝ) :
      (Finset.univ.sup' huniv fun i : Fin m ↦ ∑ k : Fin d, g k * t i k) =
        (Finset.univ.image t).sup' hT_img (fun u ↦ ∑ k : Fin d, g k * u k) := by
    rw [Finset.sup'_image]; rfl
  have hint_t : Integrable (fun g ↦ Finset.univ.sup' huniv fun i : Fin m ↦ ∑ k : Fin d, g k * t i k)
      γ := by simp_rw [hsup_t_eq]; exact integrable_sup'_linear_finset hT_img
  have hint_t_add : Integrable (fun g ↦
      (Finset.univ.sup' huniv fun i : Fin m ↦ ∑ k : Fin d, g k * t i k) + minW) γ :=
    hint_t.add (integrable_const minW)
  have hint_absY := integrable_sup'_abs_of_hasSubgaussianMGF huniv fun i _ ↦ hY_sub i
  have hint_mono : ∫ g, (((Finset.univ.sup' huniv fun i : Fin m ↦ ∑ k : Fin d, g k * t i k) +
      minW) - (Finset.univ.sup' huniv fun i : Fin m ↦ |Y i g|)) ∂γ ≤
      ∫ g, U.sup' hUne (fun u ↦ ∑ k : Fin d, g k * u k) ∂γ :=
    integral_mono (hint_t_add.sub hint_absY) (integrable_sup'_linear_finset hUne) hpt
  rw [integral_sub hint_t_add hint_absY, integral_add hint_t (integrable_const minW),
    integral_const, probReal_univ, one_smul] at hint_mono
  have ht_inj : Function.Injective t := fun i j hij ↦ by
    by_contra hne; have := hsep i j hne; rw [hij, euclideanDist_self] at this; linarith
  have hT_sep : ∀ x ∈ Finset.univ.image t, ∀ y ∈ Finset.univ.image t,
      x ≠ y → a ≤ euclideanDist d x y := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hsep i j fun hij ↦ hxy (congrArg t hij)
  have hsud := sudakov_minoration d (Finset.univ.image t) ha.le hT_sep
  rw [Finset.card_image_of_injective _ ht_inj, Finset.card_univ, Fintype.card_fin,
    gaussianWidth_def, dite_eq_left hT_img] at hsud
  have hT_int_eq := integral_congr_ae (μ := γ) (ae_of_all _ hsup_t_eq)
  have hpisier := integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF huniv fun i _ ↦ hY_sub i
  rw [Finset.card_univ, Fintype.card_fin] at hpisier
  have hpisier_le : √(2 * (c_B : ℝ) * Real.log (2 * (m : ℝ))) ≤
      (1 / 400 : ℝ) * a * √(Real.log m) := by
    have hlog_2m : Real.log (2 * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [Real.log_mul two_ne_zero hm_pos.ne']
      linarith [Real.log_le_log zero_lt_two (by exact_mod_cast hm : (2 : ℝ) ≤ m)]
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hpi2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hcB_val : (c_B : ℝ) = π ^ 2 / 4 * (a / 1600) ^ 2 := by
      simp only [c_B, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
        NNReal.coe_real_pi, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ a / 1600)]
    rw [hcB_val]
    have hrad : 2 * (π ^ 2 / 4 * (a / 1600) ^ 2) * Real.log (2 * (m : ℝ)) ≤
        ((1 / 400 : ℝ) * a) ^ 2 * Real.log (m : ℝ) := by
      have h1 : 2 * (π ^ 2 / 4 * (a / 1600) ^ 2) * Real.log (2 * (m : ℝ)) ≤
          2 * (16 / 4 * (a / 1600) ^ 2) * (2 * Real.log (m : ℝ)) :=
        (mul_le_mul_of_nonneg_left hlog_2m (by positivity)).trans (by gcongr)
      linarith [show 2 * (16 / 4 * (a / 1600) ^ 2) * (2 * Real.log (m : ℝ)) =
        ((1 / 400 : ℝ) * a) ^ 2 * Real.log (m : ℝ) by ring]
    calc √(2 * (π ^ 2 / 4 * (a / 1600) ^ 2) * Real.log (2 * (m : ℝ)))
        ≤ √(((1 / 400 : ℝ) * a) ^ 2 * Real.log (m : ℝ)) := Real.sqrt_le_sqrt hrad
      _ = (1 / 400 : ℝ) * a * √(Real.log (m : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [gaussianWidth_def, dite_eq_left hUne]; linarith

end TalagrandGrowth

/-! ### 5. Talagrand's Abstract Partitioning Theorem -/

section AbstractPartitioning

private def ballFilter (d : ℕ) (A : Finset (Fin d → ℝ)) (c : Fin d → ℝ) (ρ : ℝ) :
    Finset (Fin d → ℝ) := A.filter fun s ↦ euclideanDist d s c ≤ ρ

private lemma ballFilter_subset (d : ℕ) (A : Finset (Fin d → ℝ)) (c : Fin d → ℝ) (ρ : ℝ) :
    ballFilter d A c ρ ⊆ A := Finset.filter_subset _ _

private lemma mem_ballFilter_iff {d : ℕ} {A : Finset (Fin d → ℝ)} {c : Fin d → ℝ} {ρ : ℝ}
    {s : Fin d → ℝ} : s ∈ ballFilter d A c ρ ↔ s ∈ A ∧ euclideanDist d s c ≤ ρ := Finset.mem_filter

private lemma self_mem_ballFilter {d : ℕ} {A : Finset (Fin d → ℝ)} {c : Fin d → ℝ} {ρ : ℝ}
    (hc : c ∈ A) (hρ : 0 ≤ ρ) : c ∈ ballFilter d A c ρ := mem_ballFilter_iff.mpr ⟨hc, by simp [hρ]⟩

private abbrev partScale : ℝ := 3200

/-- Greedy ball-packing loop: iteratively picks up to `k` centers maximizing the Gaussian width
of the radius-`r^{-(j+2)}` ball and carves out the radius-`r^{-(j+1)}/2` ball. -/
private def greedyLoop (d : ℕ) (j : ℤ) :
    ℕ → Finset (Fin d → ℝ) →
      List ((Fin d → ℝ) × Finset (Fin d → ℝ) × Finset (Fin d → ℝ)) × Finset (Fin d → ℝ)
  | 0, B => ([], B)
  | k + 1, B =>
    if hB : B.Nonempty then
      let score : (Fin d → ℝ) → ℝ :=
        fun t ↦ gaussianWidth d (ballFilter d B t (partScale ^ (-(j + 2))))
      let t := Classical.choose (Finset.exists_max_image B score hB)
      let C := ballFilter d B t (partScale ^ (-(j + 1)) / 2)
      let res := greedyLoop d j k (B \ C)
      ((t, B, C) :: res.1, res.2)
    else ([], B)

private lemma greedyLoop_inv (d : ℕ) (j : ℤ) (k : ℕ) (B : Finset (Fin d → ℝ)) :
    let res := greedyLoop d j k B
    res.1.length ≤ k ∧ res.2 ⊆ B ∧
    (∀ q ∈ res.1, q.1 ∈ q.2.1 ∧ q.2.1 ⊆ B ∧
      q.2.2 = ballFilter d q.2.1 q.1 (partScale ^ (-(j + 1)) / 2) ∧
      (∀ x ∈ q.2.1,
        gaussianWidth d (ballFilter d q.2.1 x (partScale ^ (-(j + 2)))) ≤
        gaussianWidth d (ballFilter d q.2.1 q.1 (partScale ^ (-(j + 2)))))) ∧
    (∀ x ∈ B, x ∈ res.2 ∨ ∃ q ∈ res.1, x ∈ q.2.2) ∧
    (res.2.Nonempty → res.1.length = k) ∧
    (∀ i i' : ℕ, (hi : i < res.1.length) → (hi' : i' < res.1.length) → i < i' →
      res.1[i'].2.1 ⊆ res.1[i].2.1 \ res.1[i].2.2) ∧
    (∀ q ∈ res.1, res.2 ⊆ q.2.1 \ q.2.2) := by
  classical
  induction k generalizing B with
  | zero => simp [greedyLoop]
  | succ k ih =>
    by_cases hB : B.Nonempty
    · let score : (Fin d → ℝ) → ℝ :=
        fun t ↦ gaussianWidth d (ballFilter d B t (partScale ^ (-(j + 2))))
      set t := Classical.choose (Finset.exists_max_image B score hB)
      have ht_spec := Classical.choose_spec (Finset.exists_max_image B score hB)
      set C := ballFilter d B t (partScale ^ (-(j + 1)) / 2)
      obtain ⟨hlen, hsub_end, hmem_q, hcov, hfull, hchain, hend_sub⟩ := ih (B \ C)
      have hgl : greedyLoop d j (k + 1) B =
          ((t, B, C) :: (greedyLoop d j k (B \ C)).1, (greedyLoop d j k (B \ C)).2) := by
        simp [greedyLoop, hB, t, C, score]
      dsimp only; rw [hgl]
      refine ⟨by simpa using Nat.succ_le_succ hlen, hsub_end.trans Finset.sdiff_subset,
        ?_, ?_, fun hne ↦ by simp [hfull hne], ?_, fun q hq ↦ by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hsub_end
          · exact hend_sub q hq'⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨ht_spec.1, le_rfl, rfl, ht_spec.2⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hmem_q q hq'
          exact ⟨h1, h2.trans Finset.sdiff_subset, h3, h4⟩
      · intro x hx
        by_cases hxC : x ∈ C
        · exact Or.inr ⟨(t, B, C), List.mem_cons_self, hxC⟩
        · rcases hcov x (Finset.mem_sdiff.mpr ⟨hx, hxC⟩) with h1 | ⟨q, hq, hxq⟩
          · exact Or.inl h1
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hxq⟩
      · intro i i' hi hi' hlt
        cases i with
        | zero =>
          cases i' with
          | zero => omega
          | succ i' => simpa using (hmem_q _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi'))).2.1
        | succ i =>
          cases i' with
          | zero => omega
          | succ i' =>
            exact hchain i i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
              (Nat.lt_of_succ_lt_succ hlt)
    · have hgl : greedyLoop d j (k + 1) B = ([], B) := by simp [greedyLoop, hB]
      dsimp only; rw [hgl]
      exact ⟨Nat.zero_le _, le_rfl, by simp, fun x hx ↦ Or.inl hx,
        fun hne ↦ absurd hne hB, fun _ _ hi _ _ ↦ absurd hi (Nat.not_lt_zero _), by simp⟩

private lemma exists_greedy_split {d : ℕ} (A : Finset (Fin d → ℝ)) (j : ℤ) (M : ℕ) (hM : 2 ≤ M) :
    ∃ (children : List (Finset (Fin d → ℝ) × ℤ)),
      children.length ≤ M ∧
      (∀ p ∈ children, p.1.Nonempty ∧ p.1 ⊆ A ∧ (p.2 = j ∨ p.2 = j + 1)) ∧
      (∀ x ∈ A, ∃ p ∈ children, x ∈ p.1) ∧
      (∀ p ∈ children, p.2 = j + 1 →
        ∀ x ∈ p.1, ∀ y ∈ p.1, euclideanDist d x y ≤ partScale ^ (-(j + 1))) ∧
      (∀ p ∈ children, p.2 = j →
        ∀ t ∈ p.1,
          (1 / 800 : ℝ) * (partScale ^ (-(j + 1))) * √(Real.log M) +
            gaussianWidth d (ballFilter d p.1 t (partScale ^ (-(j + 2)))) ≤
          gaussianWidth d A) := by
  classical
  have hr_pos : (0 : ℝ) < partScale := by norm_num [partScale]
  have hrad1_pos : (0 : ℝ) < partScale ^ (-(j + 1)) := zpow_pos hr_pos _
  have hrad2_pos : (0 : ℝ) < partScale ^ (-(j + 2)) := zpow_pos hr_pos _
  obtain ⟨hlen, hBend_sub, hmem_q, hcov, hfull, hchain, hend_sub⟩ :=
    greedyLoop_inv d j (M - 1) A
  set res := greedyLoop d j (M - 1) A
  let carved : List (Finset (Fin d → ℝ) × ℤ) := res.1.map fun q ↦ (q.2.2, j + 1)
  let children : List (Finset (Fin d → ℝ) × ℤ) :=
    if res.2.Nonempty then (res.2, j) :: carved else carved
  have hmem_ch (p : Finset (Fin d → ℝ) × ℤ) (hp : p ∈ children) :
      (res.2.Nonempty ∧ p = (res.2, j)) ∨ p ∈ carved := by
    by_cases hrem : res.2.Nonempty
    · simp only [children, hrem, ite_true, List.mem_cons] at hp
      exact hp.imp (fun h ↦ ⟨hrem, h⟩) id
    · simp only [children, hrem, ite_false] at hp; exact Or.inr hp
  refine ⟨children, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hrem : res.2.Nonempty <;> simp [children, hrem, carved] <;> omega
  · intro p hp
    rcases hmem_ch p hp with ⟨hrem, rfl⟩ | hp'
    · exact ⟨hrem, hBend_sub, Or.inl rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨h1, h2, h3, _⟩ := hmem_q q hq
      exact ⟨⟨q.1, h3 ▸ self_mem_ballFilter h1 (by positivity)⟩,
        (h3 ▸ ballFilter_subset d q.2.1 q.1 _).trans h2, Or.inr rfl⟩
  · intro x hx
    rcases hcov x hx with hrem_x | ⟨q, hq, hxq⟩
    · exact ⟨(res.2, j), by simp [children, show res.2.Nonempty from ⟨x, hrem_x⟩], hrem_x⟩
    · have hmc : (q.2.2, j + 1) ∈ carved := List.mem_map.mpr ⟨q, hq, rfl⟩
      exact ⟨(q.2.2, j + 1), by by_cases hrem : res.2.Nonempty <;> simp [children, hrem, hmc], hxq⟩
  · intro p hp hp_scale x hx y hy
    rcases hmem_ch p hp with ⟨_, rfl⟩ | hp'
    · omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨_, _, h3, _⟩ := hmem_q q hq; rw [h3] at hx hy
      calc euclideanDist d x y
          ≤ euclideanDist d x q.1 + euclideanDist d q.1 y := euclideanDist_triangle d x q.1 y
        _ = euclideanDist d x q.1 + euclideanDist d y q.1 := by rw [euclideanDist_comm d q.1 y]
        _ ≤ partScale ^ (-(j + 1)) / 2 + partScale ^ (-(j + 1)) / 2 :=
            add_le_add (mem_ballFilter_iff.mp hx).2 (mem_ballFilter_iff.mp hy).2
        _ = partScale ^ (-(j + 1)) := add_halves _
  · intro p hp hp_scale t ht
    rcases hmem_ch p hp with ⟨hrem, rfl⟩ | hp'
    · have hlen_eq : res.1.length = M - 1 := hfull hrem
      let centers : Fin M → (Fin d → ℝ) := fun idx ↦
        if hlt : idx.val < res.1.length then res.1[idx.val].1 else t
      let sets : Fin M → Finset (Fin d → ℝ) := fun idx ↦
        if hlt : idx.val < res.1.length then
          ballFilter d res.1[idx.val].2.1 res.1[idx.val].1 (partScale ^ (-(j + 2)))
        else ballFilter d res.2 t (partScale ^ (-(j + 2)))
      have hsep : ∀ idx₁ idx₂ : Fin M, idx₁ ≠ idx₂ →
          partScale ^ (-(j + 1)) / 2 ≤ euclideanDist d (centers idx₁) (centers idx₂) := by
        have hpair : ∀ idx₁ idx₂ : Fin M, idx₁.val < idx₂.val →
            partScale ^ (-(j + 1)) / 2 ≤ euclideanDist d (centers idx₁) (centers idx₂) := by
          intro idx₁ idx₂ hlt
          have h1 : idx₁.val < res.1.length := by omega
          have hq1 := hmem_q res.1[idx₁.val] (List.getElem_mem h1)
          have hnot_in : centers idx₂ ∉ res.1[idx₁.val].2.2 ∧
              centers idx₂ ∈ res.1[idx₁.val].2.1 := by
            by_cases h2 : idx₂.val < res.1.length
            · have hm := Finset.mem_sdiff.mp
                (hchain idx₁.val idx₂.val h1 h2 hlt (hmem_q _ (List.getElem_mem h2)).1)
              simpa [centers, h2] using ⟨hm.2, hm.1⟩
            · have hm := Finset.mem_sdiff.mp (hend_sub _ (List.getElem_mem h1) ht)
              simpa [centers, h2] using ⟨hm.2, hm.1⟩
          simp only [centers, h1, dite_eq_left]
          rw [hq1.2.2.1, mem_ballFilter_iff] at hnot_in; push Not at hnot_in
          rw [euclideanDist_comm]; exact (hnot_in.1 hnot_in.2).le
        intro idx₁ idx₂ hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hpair idx₁ idx₂ hlt
        · rw [euclideanDist_comm]; exact hpair idx₂ idx₁ hgt
      have hRad_eq : partScale ^ (-(j + 2)) = (partScale ^ (-(j + 1)) / 2) / 1600 := by
        rw [show -(j + 2) = -(j + 1) - 1 by ring, zpow_sub₀ hr_pos.ne', zpow_one]
        norm_num [partScale]; ring
      have hsets_ne : ∀ idx : Fin M, (sets idx).Nonempty := fun idx ↦ by
        by_cases hlt : idx.val < res.1.length
        · simp only [sets, hlt, dite_eq_left]
          exact ⟨res.1[idx.val].1,
            self_mem_ballFilter (hmem_q _ (List.getElem_mem hlt)).1 hrad2_pos.le⟩
        · simp only [sets, hlt, dite_false]; exact ⟨t, self_mem_ballFilter ht hrad2_pos.le⟩
      have hsets_rad : ∀ idx : Fin M, ∀ s ∈ sets idx,
          euclideanDist d s (centers idx) ≤ (partScale ^ (-(j + 1)) / 2) / 1600 := fun idx s hs ↦ by
        rw [← hRad_eq]; by_cases hlt : idx.val < res.1.length <;>
          simp only [sets, centers, hlt, dite_eq_left, dite_false] at hs ⊢ <;>
          exact (mem_ballFilter_iff.mp hs).2
      have hsets_sub : Finset.univ.biUnion sets ⊆ A := fun x hx ↦ by
        obtain ⟨idx, _, hx_set⟩ := Finset.mem_biUnion.mp hx
        by_cases hlt : idx.val < res.1.length
        · simp only [sets, hlt, dite_eq_left] at hx_set
          exact (hmem_q _ (List.getElem_mem hlt)).2.1 (ballFilter_subset _ _ _ _ hx_set)
        · simp only [sets, hlt, dite_false] at hx_set
          exact hBend_sub (ballFilter_subset _ _ _ _ hx_set)
      have hmin_ge : gaussianWidth d (ballFilter d res.2 t (partScale ^ (-(j + 2)))) ≤
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
            (fun idx : Fin M ↦ gaussianWidth d (sets idx)) :=
        Finset.le_inf' _ _ fun idx _ ↦ by
          by_cases hlt : idx.val < res.1.length
          · simp only [sets, hlt, dite_eq_left]
            have hsub_rem : res.2 ⊆ res.1[idx.val].2.1 :=
              (hend_sub _ (List.getElem_mem hlt)).trans Finset.sdiff_subset
            have hball_sub : ballFilter d res.2 t (partScale ^ (-(j + 2))) ⊆
                ballFilter d res.1[idx.val].2.1 t (partScale ^ (-(j + 2))) := fun x hx ↦
              mem_ballFilter_iff.mpr ⟨hsub_rem (mem_ballFilter_iff.mp hx).1,
                (mem_ballFilter_iff.mp hx).2⟩
            exact (gaussianWidth_mono d hball_sub).trans
              ((hmem_q _ (List.getElem_mem hlt)).2.2.2 t (hsub_rem ht))
          · simp only [sets, hlt, dite_false]; exact le_rfl
      have hgrow := talagrand_growth_condition hM (half_pos hrad1_pos) centers hsep sets
        hsets_ne hsets_rad
      have hmono_A := gaussianWidth_mono d hsets_sub
      linarith
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp'; omega

private lemma exists_initial_scale {d : ℕ} {T : Finset (Fin d → ℝ)} (hT : T.Nonempty)
    (hcard : 2 ≤ T.card) :
    ∃ j₀ : ℤ,
      (∀ x ∈ T, ∀ y ∈ T, euclideanDist d x y ≤ partScale ^ (-j₀)) ∧
      partScale ^ (-j₀) ≤ partScale * 200 * (1 / √(Real.log 2)) * gaussianWidth d T := by
  classical
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hmax⟩ :=
    Finset.exists_max_image (T ×ˢ T) (fun p ↦ euclideanDist d p.1 p.2) (hT.product hT)
  set D : ℝ := euclideanDist d x₀ y₀
  have hD_le (x : Fin d → ℝ) (hx : x ∈ T) (y : Fin d → ℝ) (hy : y ∈ T) :
      euclideanDist d x y ≤ D := hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hD_pos : 0 < D := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    exact (lt_of_le_of_ne (euclideanDist_nonneg d u v)
      (Ne.symm (mt euclideanDist_eq_zero.mp huv))).trans_le (hD_le u hu v hv)
  have hx₀_ne_y₀ : x₀ ≠ y₀ := fun heq ↦ by
    have : D = 0 := by simp [D, heq]
    linarith
  have hpair_sub : ({x₀, y₀} : Finset (Fin d → ℝ)) ⊆ T := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (Finset.mem_product.mp hxy₀).1
    · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_product.mp hxy₀).2
  have hpair_sep : ∀ x ∈ ({x₀, y₀} : Finset (Fin d → ℝ)),
      ∀ y ∈ ({x₀, y₀} : Finset (Fin d → ℝ)), x ≠ y → D ≤ euclideanDist d x y := by
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hy']
    · rw [Finset.mem_singleton.mp hx'] at hne ⊢
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · rw [euclideanDist_comm]
      · rw [Finset.mem_singleton.mp hy'] at hne; exact absurd rfl hne
  have hsud := sudakov_minoration d {x₀, y₀} hD_pos.le hpair_sep
  rw [Finset.card_pair hx₀_ne_y₀] at hsud
  have hW_ge : (1 / 200 : ℝ) * D * √(Real.log 2) ≤ gaussianWidth d T :=
    hsud.trans (gaussianWidth_mono d hpair_sub)
  have hr_gt_one : (1 : ℝ) < partScale := by norm_num [partScale]
  have hr_pos : (0 : ℝ) < partScale := zero_lt_one.trans hr_gt_one
  have hlogr_pos : 0 < Real.log partScale := Real.log_pos hr_gt_one
  set k : ℤ := ⌈Real.log D / Real.log partScale⌉
  refine ⟨-k, ?_, ?_⟩
  · intro x hx y hy; rw [neg_neg]
    exact (hD_le x hx y hy).trans <| by
      rw [← Real.exp_log hD_pos, ← Real.rpow_intCast, Real.rpow_def_of_pos hr_pos, mul_comm]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hlogr_pos).mp (Int.le_ceil _))
  · rw [neg_neg]
    have hlog_lt : ((k : ℝ) - 1) * Real.log partScale < Real.log D :=
      (lt_div_iff₀ hlogr_pos).mp (by
        linarith [Int.ceil_lt_add_one (Real.log D / Real.log partScale)])
    have hrk_le : partScale ^ k ≤ partScale * D := by
      have h1 : partScale ^ (k - 1) ≤ D := by
        rw [← Real.exp_log hD_pos, ← Real.rpow_intCast, Real.rpow_def_of_pos hr_pos,
          Int.cast_sub, Int.cast_one, mul_comm]
        exact (Real.exp_lt_exp.mpr hlog_lt).le
      rw [show k = (k - 1) + 1 by ring, zpow_add_one₀ hr_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h1 hr_pos.le
    have hlog2_pos : 0 < √(Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
    have hD_le_W : D ≤ 200 * (1 / √(Real.log 2)) * gaussianWidth d T :=
      calc D = (D * √(Real.log 2)) * (1 / √(Real.log 2)) := by field_simp
        _ ≤ (200 * gaussianWidth d T) * (1 / √(Real.log 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 200 * (1 / √(Real.log 2)) * gaussianWidth d T := by ring
    exact hrk_le.trans <| (mul_le_mul_of_nonneg_left hD_le_W hr_pos.le).trans_eq (by ring)

private lemma talagrand_flat_sum_bound {r c : ℝ} (hr : 4 ≤ r) (hc : 0 < c)
    (j : ℕ → ℤ) (W : ℕ → ℝ) (hW_nn : ∀ n, 0 ≤ W n) (hW_dec : ∀ n, W (n + 1) ≤ W n)
    (hgrow_le : ∀ n, j (n + 1) = j n → c * (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-(j n + 1)) ≤ W n)
    (hgrow_jump : ∀ n m, j (n + 1) = j n → j n + 2 ≤ j m →
      c * (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-(j n + 1)) + W m ≤ W n) (N : ℕ) :
    ∑ n ∈ (Finset.range N).filter fun n ↦ j (n + 1) = j n,
        (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-j n) ≤ (8 * r / c) * W 0 := by
  classical
  have hr_pos : 0 < r := by linarith
  have hW_anti : Antitone W := antitone_nat_of_succ_le hW_dec
  have hstep_zpow (z : ℤ) : r ^ (-(z + 1)) = r ^ (-z) / r := by
    rw [show -(z + 1) = -z - 1 by ring, zpow_sub₀ hr_pos.ne', zpow_one]
  have hgeom_sum (M : ℕ) :
      ∑ n ∈ Finset.range (M + 1), (2 : ℝ) ^ ((n : ℝ) / 2) ≤ 4 * (2 : ℝ) ^ ((M : ℝ) / 2) := by
    induction M with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two,
        mul_comm _ ((2 : ℝ) ^ ((1 : ℝ) / 2)), ← Real.sqrt_eq_rpow]
      have : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
      have : (4 / 3 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) zero_le_two]; norm_num
      nlinarith
  set flat : Finset ℕ := (Finset.range N).filter fun n ↦ j (n + 1) = j n
  set scales : Finset ℤ := flat.image j
  rw [(Finset.sum_fiberwise_of_maps_to (fun _ hn ↦ Finset.mem_image_of_mem j hn) _).symm]
  have hfiber_ne (s : ℤ) (hs : s ∈ scales) : (flat.filter (fun n ↦ j n = s)).Nonempty := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hs; exact ⟨n, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
  let maxIdx (s : ℤ) : ℕ :=
    if hs : s ∈ scales then (flat.filter (fun n ↦ j n = s)).max' (hfiber_ne s hs) else 0
  have hmax_mem (s : ℤ) (hs : s ∈ scales) : maxIdx s ∈ flat ∧ j (maxIdx s) = s := by
    simpa [maxIdx, hs] using Finset.mem_filter.mp (Finset.max'_mem _ (hfiber_ne s hs))
  have hfiber_le (s : ℤ) (hs : s ∈ scales) :
      ∑ n ∈ flat.filter (fun n ↦ j n = s), (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-j n) ≤
        4 * ((2 : ℝ) ^ ((maxIdx s : ℝ) / 2) * r ^ (-s)) := by
    have hsub : flat.filter (fun n ↦ j n = s) ⊆ Finset.range (maxIdx s + 1) := fun n hn ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      simpa [maxIdx, hs] using Finset.le_max' (flat.filter (fun n ↦ j n = s)) n hn
    calc _ = (∑ n ∈ flat.filter (fun n ↦ j n = s), (2 : ℝ) ^ ((n : ℝ) / 2)) * r ^ (-s) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
      _ ≤ (4 * (2 : ℝ) ^ ((maxIdx s : ℝ) / 2)) * r ^ (-s) := mul_le_mul_of_nonneg_right
          ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (hgeom_sum (maxIdx s))) (zpow_nonneg hr_pos.le _)
      _ = _ := by ring
  have hparity (P : Finset ℤ) (hP_sub : P ⊆ scales)
      (hP_gap : ∀ s₁ ∈ P, ∀ s₂ ∈ P, s₁ < s₂ → s₁ + 2 ≤ s₂) :
      ∑ s ∈ P, c * (2 : ℝ) ^ ((maxIdx s : ℝ) / 2) * r ^ (-(s + 1)) ≤ W 0 := by
    suffices hgen : ∀ (k : ℕ) (Q : Finset ℤ), Q.card = k → Q ⊆ scales →
        (∀ s₁ ∈ Q, ∀ s₂ ∈ Q, s₁ < s₂ → s₁ + 2 ≤ s₂) → ∀ hQ : Q.Nonempty,
          ∑ s ∈ Q, c * (2 : ℝ) ^ ((maxIdx s : ℝ) / 2) * r ^ (-(s + 1)) ≤
            W (maxIdx (Q.min' hQ)) by
      by_cases hP : P.Nonempty
      · exact (hgen P.card P rfl hP_sub hP_gap hP).trans (hW_anti (Nat.zero_le _))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.sum_empty]; exact hW_nn 0
    intro k; induction k with
    | zero => intro Q hQ _ _ hne; exact absurd hQ hne.card_pos.ne'
    | succ k ih =>
      intro Q hcard hQ_sub hQ_gap hQ
      set s₀ := Q.min' hQ; have hs₀ : s₀ ∈ Q := Finset.min'_mem Q hQ
      rw [← Finset.add_sum_erase _ _ hs₀]
      have hm₀ := hmax_mem s₀ (hQ_sub hs₀)
      have hfl₀ : j (maxIdx s₀ + 1) = j (maxIdx s₀) := (Finset.mem_filter.mp hm₀.1).2
      by_cases hQ' : (Q.erase s₀).Nonempty
      · set s₁ := (Q.erase s₀).min' hQ'; have hs₁ := Finset.min'_mem _ hQ'
        have hs₁Q := Finset.mem_of_mem_erase hs₁; have hm₁ := hmax_mem s₁ (hQ_sub hs₁Q)
        have hih := ih (Q.erase s₀) (by rw [Finset.card_erase_of_mem hs₀, hcard]; omega)
          ((Finset.erase_subset _ _).trans hQ_sub)
          (fun a ha b hb hlt ↦
            hQ_gap a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hlt) hQ'
        have hstep := hgrow_jump (maxIdx s₀) (maxIdx s₁) hfl₀ (by
          rw [hm₀.2, hm₁.2]
          exact hQ_gap s₀ hs₀ s₁ hs₁Q
            (lt_of_le_of_ne (Finset.min'_le Q s₁ hs₁Q) (Finset.ne_of_mem_erase hs₁).symm))
        rw [hm₀.2] at hstep; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hQ', Finset.sum_empty, add_zero]
        have hstep := hgrow_le (maxIdx s₀) hfl₀; rwa [hm₀.2] at hstep
  have hsp := (Finset.sum_filter_add_sum_filter_not scales (fun s : ℤ ↦ s % 2 = 0)
    (fun s ↦ c * (2 : ℝ) ^ ((maxIdx s : ℝ) / 2) * r ^ (-(s + 1)))).symm
  have hev := hparity (scales.filter fun s ↦ s % 2 = 0) (Finset.filter_subset _ _) fun _ h₁ _ h₂ _ ↦
    by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
  have hod := hparity (scales.filter fun s ↦ s % 2 ≠ 0) (Finset.filter_subset _ _) fun _ h₁ _ h₂ _ ↦
    by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
  have hsc : ∑ s ∈ scales, c * (2 : ℝ) ^ ((maxIdx s : ℝ) / 2) * r ^ (-(s + 1)) ≤ 2 * W 0 := by
    linarith
  have hraw : ∑ s ∈ scales, (2 : ℝ) ^ ((maxIdx s : ℝ) / 2) * r ^ (-s) ≤ (2 * r / c) * W 0 := by
    have hrew : ∑ s ∈ scales, c * (2 : ℝ) ^ ((maxIdx s : ℝ) / 2) * r ^ (-(s + 1)) =
        (c / r) * ∑ s ∈ scales, (2 : ℝ) ^ ((maxIdx s : ℝ) / 2) * r ^ (-s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hstep_zpow s]; ring
    rw [hrew] at hsc
    calc _ = (r / c) * ((c / r) * ∑ s ∈ scales, (2 : ℝ) ^ ((maxIdx s : ℝ) / 2) * r ^ (-s)) := by
          field_simp
      _ ≤ (r / c) * (2 * W 0) := mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = _ := by ring
  exact ((Finset.sum_le_sum fun s hs ↦ hfiber_le s hs).trans_eq (Finset.mul_sum ..).symm).trans <|
    (mul_le_mul_of_nonneg_left hraw (by norm_num)).trans_eq (by ring)

/-- Branch telescoping bound for Talagrand's partitioning tree. -/
private lemma talagrand_branch_sum_bound {r c : ℝ} (hr : 4 ≤ r) (hc : 0 < c)
    (j : ℕ → ℤ) (W : ℕ → ℝ) (hW_nn : ∀ n, 0 ≤ W n)
    (hj_mono : ∀ n, j n ≤ j (n + 1)) (hj_step : ∀ n, j (n + 1) ≤ j n + 1)
    (hW_dec : ∀ n, W (n + 1) ≤ W n)
    (hgrow_le : ∀ n, j (n + 1) = j n → c * (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-(j n + 1)) ≤ W n)
    (hgrow_jump : ∀ n m, j (n + 1) = j n → j n + 2 ≤ j m →
      c * (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-(j n + 1)) + W m ≤ W n) (N : ℕ) :
    ∑ n ∈ Finset.range N, (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-j n) ≤
      2 * r ^ (-j 0) + (16 * √2 * r / c) * W 0 := by
  classical
  have hr_pos : 0 < r := by linarith
  have hsqrt2_le : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hstep_pow (n : ℕ) :
      (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) = √2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two, mul_comm,
      ← Real.sqrt_eq_rpow]
  have hstep_zpow (z : ℤ) : r ^ (-(z + 1)) = r ^ (-z) / r := by
    rw [show -(z + 1) = -z - 1 by ring, zpow_sub₀ hr_pos.ne', zpow_one]
  set flat : Finset ℕ := (Finset.range N).filter fun n ↦ j (n + 1) = j n
  have hfb := talagrand_flat_sum_bound hr hc j W hW_nn hW_dec hgrow_le hgrow_jump N
  set a : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-j n)
  have ha (n : ℕ) : 0 ≤ a n := by positivity
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have := hW_nn 0; have := zpow_nonneg hr_pos.le (-j 0); positivity
  | succ M =>
    have hsplit : ∑ n ∈ Finset.range (M + 1), a n = a 0 + ∑ n ∈ Finset.range M, a (n + 1) := by
      rw [Finset.sum_range_succ', add_comm]
    have hst (n : ℕ) : a (n + 1) ≤ (1 / 2) * a n + if j (n + 1) = j n then √2 * a n else 0 := by
      by_cases hfl : j (n + 1) = j n
      · simp only [hfl, ite_true]
        have : a (n + 1) = √2 * a n := by dsimp only [a]; rw [hstep_pow n, hfl]; ring
        linarith [ha n]
      · simp only [hfl, ite_false, add_zero]
        have hinc : j (n + 1) = j n + 1 := by have := hj_mono n; have := hj_step n; omega
        rw [show a (n + 1) = (√2 / r) * a n by
          dsimp only [a]; rw [hstep_pow n, hinc, hstep_zpow]; ring]
        exact mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ hr_pos zero_lt_two).mpr (by linarith)) (ha n)
    have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.range M) ↦ hst n
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at h1
    have hsubM : Finset.range M ⊆ Finset.range (M + 1) := Finset.range_mono (Nat.le_succ M)
    have hp1 := Finset.sum_le_sum_of_subset_of_nonneg hsubM fun n _ _ ↦ ha n
    have hp2 : ∑ n ∈ (Finset.range M).filter (fun n ↦ j (n + 1) = j n), √2 * a n ≤
        √2 * ∑ n ∈ flat, a n := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ hsubM) fun n _ _ ↦ ha n) (Real.sqrt_nonneg 2)
    have ha0 : a 0 = r ^ (-j 0) := by simp [a]
    have hfb' : √2 * ∑ n ∈ flat, a n ≤ (8 * √2 * r / c) * W 0 :=
      (mul_le_mul_of_nonneg_left hfb (Real.sqrt_nonneg 2)).trans_eq (by ring)
    have h16 : (16 * √2 * r / c) * W 0 = 2 * ((8 * √2 * r / c) * W 0) := by ring
    linarith

private def splitNodeAux (d : ℕ) (n : ℕ) (p : Finset (Fin d → ℝ) × ℤ) :
    List (Finset (Fin d → ℝ) × ℤ) :=
  Classical.choose (exists_greedy_split p.1 p.2 (2 ^ (2 ^ n)) (le_trans (by norm_num : 2 ≤ 2 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow n 2 (by norm_num)))))

private def treeLevel (d : ℕ) (T : Finset (Fin d → ℝ)) (j₀ : ℤ) :
    ℕ → List (Finset (Fin d → ℝ) × ℤ)
  | 0 => [(T, j₀)]
  | n + 1 => (treeLevel d T j₀ n).flatMap (splitNodeAux d n)

private lemma treeLevel_props {d : ℕ} {T : Finset (Fin d → ℝ)} {j₀ : ℤ} (hT : T.Nonempty)
    (hj₀_diam : ∀ x ∈ T, ∀ y ∈ T, euclideanDist d x y ≤ partScale ^ (-j₀)) :
    (∀ n, ∀ p ∈ treeLevel d T j₀ n, p.1.Nonempty ∧ p.1 ⊆ T) ∧
    (∀ n, ∀ p ∈ treeLevel d T j₀ n,
      ∀ x ∈ p.1, ∀ y ∈ p.1, euclideanDist d x y ≤ partScale ^ (-p.2)) ∧
    (∀ n, (treeLevel d T j₀ n).length ≤ 2 ^ (2 ^ n - 1)) := by
  have hsp (n : ℕ) (p : Finset (Fin d → ℝ) × ℤ) := Classical.choose_spec
    (exists_greedy_split p.1 p.2 (2 ^ (2 ^ n)) (le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow n 2 (by norm_num)))))
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · induction n with
    | zero => intro p hp; simp only [treeLevel, List.mem_singleton] at hp; subst hp
              exact ⟨hT, le_rfl⟩
    | succ n ih =>
      intro q hq; obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hq
      obtain ⟨h1, h2, _⟩ := (hsp n p).2.1 q hc; exact ⟨h1, h2.trans (ih p hp).2⟩
  · induction n with
    | zero => intro p hp; simp only [treeLevel, List.mem_singleton] at hp; subst hp; exact hj₀_diam
    | succ n ih =>
      intro q hq x hx y hy; obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hq
      obtain ⟨_, hm, _, hd, _⟩ := hsp n p; obtain ⟨_, hs, hsc⟩ := hm q hc
      rcases hsc with e | e
      · rw [e]; exact ih p hp x (hs hx) y (hs hy)
      · rw [e]; exact hd q hc e x hx y hy
  · induction n with
    | zero => simp [treeLevel]
    | succ n ih =>
      have hfl : ∀ L : List (Finset (Fin d → ℝ) × ℤ),
          (∀ p ∈ L, (splitNodeAux d n p).length ≤ 2 ^ (2 ^ n)) →
          (L.flatMap (splitNodeAux d n)).length ≤ L.length * 2 ^ (2 ^ n) := fun L hL ↦ by
        induction L with
        | nil => simp
        | cons a l ihl =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have := hL a List.mem_cons_self
          have := ihl fun p hp ↦ hL p (List.mem_cons_of_mem _ hp); omega
      have hpow : 2 ^ (2 ^ n - 1) * 2 ^ (2 ^ n) = 2 ^ (2 ^ (n + 1) - 1) := by
        rw [← pow_add]; congr 1; have := Nat.one_le_pow n 2 (by norm_num); rw [pow_succ]; omega
      exact ((hfl _ fun p _ ↦ (hsp n p).1).trans (Nat.mul_le_mul_right _ ih)).trans_eq hpow

private lemma treeLevel_branch_bound {d : ℕ} {T : Finset (Fin d → ℝ)} {j₀ : ℤ}
    {S : ℕ → Finset (Fin d → ℝ)} (hSne : ∀ n, (S n).Nonempty)
    (hlevel_diam : ∀ n, ∀ p ∈ treeLevel d T j₀ n,
      ∀ x ∈ p.1, ∀ y ∈ p.1, euclideanDist d x y ≤ partScale ^ (-p.2))
    (hS_rep : ∀ n, ∀ p ∈ treeLevel d T j₀ n, ∃ s ∈ S n, s ∈ p.1)
    (hj₀_width : partScale ^ (-j₀) ≤ partScale * 200 * (1 / √(Real.log 2)) * gaussianWidth d T)
    {t : Fin d → ℝ} (ht : t ∈ T) :
    ∑' n : ℕ, (2 : ℝ) ^ ((n : ℝ) / 2) * (S n).inf' (hSne n) (fun s ↦ euclideanDist d t s) ≤
      (200000000 : ℝ) * gaussianWidth d T := by
  classical
  have hsp (n : ℕ) (p : Finset (Fin d → ℝ) × ℤ) :=
    Classical.choose_spec (exists_greedy_split p.1 p.2 (2 ^ (2 ^ n))
      (le_trans (by norm_num : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow n 2 (by norm_num)))))
  let nextNode (n : ℕ) (prev : {p : Finset (Fin d → ℝ) × ℤ // p ∈ treeLevel d T j₀ n ∧ t ∈ p.1}) :
      {p : Finset (Fin d → ℝ) × ℤ // p ∈ treeLevel d T j₀ (n + 1) ∧ t ∈ p.1} :=
    let hc := (hsp n prev.val).2.2.1 t prev.property.2
    ⟨Classical.choose hc, by simp only [treeLevel, List.mem_flatMap]; exact ⟨prev.val,
        prev.property.1,
      (Classical.choose_spec hc).1⟩, (Classical.choose_spec hc).2⟩
  let br : ∀ n, {p : Finset (Fin d → ℝ) × ℤ // p ∈ treeLevel d T j₀ n ∧ t ∈ p.1} :=
    Nat.rec ⟨(T, j₀), by simp [treeLevel], ht⟩ nextNode
  set j : ℕ → ℤ := fun n ↦ (br n).val.2
  set W : ℕ → ℝ := fun n ↦ gaussianWidth d (br n).val.1
  have hbc (n : ℕ) := (Classical.choose_spec ((hsp n (br n).val).2.2.1 t (br n).property.2)).1
  have hbs (n : ℕ) := ((hsp n (br n).val).2.1 (br (n + 1)).val (hbc n)).2.1
  have hjc (n : ℕ) := ((hsp n (br n).val).2.1 (br (n + 1)).val (hbc n)).2.2
  have hjm (n : ℕ) : j n ≤ j (n + 1) := by dsimp only [j]; rcases hjc n with h | h <;> omega
  have hjs (n : ℕ) : j (n + 1) ≤ j n + 1 := by dsimp only [j]; rcases hjc n with h | h <;> omega
  have hba : ∀ {a b : ℕ}, a ≤ b → (br b).val.1 ⊆ (br a).val.1 := fun hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact (hbs _).trans ih
  have hslp (n : ℕ) : √(Real.log ((2 : ℝ) ^ (2 ^ n : ℕ))) =
      √(Real.log 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.log_pow, Real.sqrt_mul (by positivity), mul_comm, Nat.cast_pow, Nat.cast_ofNat]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two]
    ring_nf
  set c_e : ℝ := (1 / 800 : ℝ) * √(Real.log 2)
  have hce : 0 < c_e := mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))
  have hgc (n : ℕ) (hfl : j (n + 1) = j n) :
      c_e * (2 : ℝ) ^ ((n : ℝ) / 2) * partScale ^ (-(j n + 1)) +
        gaussianWidth d (ballFilter d (br (n + 1)).val.1 t (partScale ^ (-(j n + 2)))) ≤ W n := by
    have h := (hsp n (br n).val).2.2.2.2 (br (n + 1)).val (hbc n) hfl t (br (n + 1)).property.2
    push_cast at h; rw [hslp n] at h
    have : (1 / 800 : ℝ) * partScale ^ (-(j n + 1)) * (√(Real.log 2) * (2 : ℝ) ^ ((n : ℝ) / 2))
        = c_e * (2 : ℝ) ^ ((n : ℝ) / 2) * partScale ^ (-(j n + 1)) := by dsimp only [c_e]; ring
    linarith
  have hgj (n m : ℕ) (hfl : j (n + 1) = j n) (hjm' : j n + 2 ≤ j m) :
      c_e * (2 : ℝ) ^ ((n : ℝ) / 2) * partScale ^ (-(j n + 1)) + W m ≤ W n := by
    have hnm : n + 1 ≤ m := by
      by_contra hlt; push Not at hlt; have := monotone_nat_of_le_succ hjm hlt.le; omega
    have hsb : (br m).val.1 ⊆ ballFilter d (br (n + 1)).val.1 t (partScale ^ (-(j n + 2))) :=
      fun x hx ↦ mem_ballFilter_iff.mpr ⟨hba hnm hx,
        (hlevel_diam m (br m).val (br m).property.1 x hx t (br m).property.2).trans
          (zpow_le_zpow_right₀ (by norm_num [partScale] : (1 : ℝ) ≤ partScale)
            (show -(j m) ≤ -(j n + 2) by omega))⟩
    linarith [hgc n hfl, gaussianWidth_mono d hsb]
  have hterm_le (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) / 2) *
      (S n).inf' (hSne n) (fun s ↦ euclideanDist d t s) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) *
        partScale ^ (-j n) := by
    obtain ⟨s, hsS, hs_br⟩ := hS_rep n (br n).val (br n).property.1
    exact mul_le_mul_of_nonneg_left ((Finset.inf'_le (fun u ↦ euclideanDist d t u) hsS).trans
      (hlevel_diam n (br n).val (br n).property.1 t (br n).property.2 s hs_br)) (by positivity)
  have hterm_nn (n : ℕ) : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) *
      (S n).inf' (hSne n) (fun s ↦ euclideanDist d t s) :=
    mul_nonneg (by positivity) (Finset.le_inf' (hSne n) _ fun s _ ↦ euclideanDist_nonneg d t s)
  have hpartial (N : ℕ) : ∑ n ∈ Finset.range N, (2 : ℝ) ^ ((n : ℝ) / 2) *
      (S n).inf' (hSne n) (fun s ↦ euclideanDist d t s) ≤
      2 * partScale ^ (-j₀) + (16 * √2 * partScale / c_e) * gaussianWidth d T :=
    (Finset.sum_le_sum fun n _ ↦ hterm_le n).trans <|
      talagrand_branch_sum_bound (by norm_num [partScale]) hce j W
        (fun _ ↦ gaussianWidth_nonneg d _) hjm hjs (fun n ↦ gaussianWidth_mono d (hbs n))
        (fun n hfl ↦ by linarith [hgc n hfl,
          gaussianWidth_nonneg d (ballFilter d (br (n + 1)).val.1 t (partScale ^ (-(j n + 2))))])
        hgj N
  have htsum_le := (summable_of_sum_range_le hterm_nn hpartial).tsum_le_of_sum_range_le hpartial
  have hl2 : (1 / 2 : ℝ) ≤ √(Real.log 2) :=
    (Real.le_sqrt (by norm_num) (by linarith [Real.log_two_gt_d9])).mpr
      (by linarith [Real.log_two_gt_d9])
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hi2 : 1 / √(Real.log 2) ≤ 2 :=
    (div_le_iff₀ (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))).mpr (by linarith)
  have hW0 := gaussianWidth_nonneg d T
  have hB1 : 2 * partScale ^ (-j₀) ≤ 2560000 * gaussianWidth d T :=
    ((mul_le_mul_of_nonneg_left hj₀_width zero_le_two).trans
      (by gcongr : 2 * (partScale * 200 * (1 / √(Real.log 2)) * gaussianWidth d T) ≤
        2 * (partScale * 200 * 2 * gaussianWidth d T))).trans_eq (by norm_num [partScale]; ring)
  have hcg : (1 / 1600 : ℝ) ≤ c_e := by dsimp only [c_e]; linarith
  have hB2 : (16 * √2 * partScale / c_e) * gaussianWidth d T ≤ 163840000 * gaussianWidth d T :=
    mul_le_mul_of_nonneg_right
      (((by gcongr : 16 * √2 * partScale / c_e ≤ 16 * 2 * partScale / c_e).trans
        (by gcongr : 16 * 2 * partScale / c_e ≤ 16 * 2 * partScale / (1 / 1600))).trans_eq
        (by norm_num [partScale])) hW0
  linarith

/-- **Talagrand's Abstract Partitioning Theorem**.
For every dimension `d : ℕ` and every nonempty finite set `T : Finset (Fin d → ℝ)`, there exists
a nested admissible sequence `S : ℕ → Finset (Fin d → ℝ)` with `S n ⊆ T`, `S n ⊆ S (n + 1)`,
`|S 0| = 1`, `|S n| ≤ 2^(2^n)`, and
`∑' n : ℕ, 2^(n / 2) * inf_{s ∈ S n} euclideanDist d t s ≤ C_MM * gaussianWidth d T`
for every `t ∈ T`, with explicit universal constant `C_MM = 200000000`. -/
theorem exists_admissible_chaining_le_gaussianWidth (d : ℕ) (T : Finset (Fin d → ℝ))
    (hT : T.Nonempty) :
    ∃ (S : ℕ → Finset (Fin d → ℝ)) (hSne : ∀ n, (S n).Nonempty),
      (∀ n, S n ⊆ T) ∧
      (∀ n, S n ⊆ S (n + 1)) ∧
      (S 0).card = 1 ∧
      (∀ n, (S n).card ≤ 2 ^ (2 ^ n)) ∧
      ∀ t ∈ T,
        ∑' n : ℕ, (2 : ℝ) ^ ((n : ℝ) / 2) *
            (S n).inf' (hSne n) (fun s ↦ euclideanDist d t s) ≤
          (200000000 : ℝ) * gaussianWidth d T := by
  classical
  by_cases hcard : T.card ≤ 1
  · obtain ⟨t₀, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard hT.card_pos)
    refine ⟨fun _ ↦ {t₀}, fun _ ↦ Finset.singleton_nonempty t₀, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      by simp, fun n ↦ by rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (by norm_num),
      fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; simp⟩
  push Not at hcard
  obtain ⟨j₀, hj₀_diam, hj₀_width⟩ := exists_initial_scale hT hcard
  obtain ⟨hlevel_ne, hlevel_diam, hlevel_len⟩ := treeLevel_props hT hj₀_diam
  let nodeReps (n : ℕ) : Finset (Fin d → ℝ) :=
    ((treeLevel d T j₀ n).attach.map fun p ↦ Classical.choose
        (hlevel_ne n p.val p.property).1).toFinset
  have hreps_sub (n : ℕ) : nodeReps n ⊆ T := fun s hs ↦ by
    simp only [nodeReps, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Subtype.exists] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    exact (hlevel_ne n p hp).2 (Classical.choose_spec (hlevel_ne n p hp).1)
  have hreps_card (n : ℕ) : (nodeReps n).card ≤ (treeLevel d T j₀ n).length :=
    (List.toFinset_card_le _).trans (by simp)
  have hreps_mem (n : ℕ) (p : Finset (Fin d → ℝ) × ℤ) (hp : p ∈ treeLevel d T j₀ n) :
      ∃ s ∈ nodeReps n, s ∈ p.1 :=
    ⟨Classical.choose (hlevel_ne n p hp).1, by
      simp only [nodeReps, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
        Subtype.exists]
      exact ⟨p, hp, rfl⟩, Classical.choose_spec (hlevel_ne n p hp).1⟩
  let S : ℕ → Finset (Fin d → ℝ) := fun n ↦ (Finset.range (n + 1)).biUnion nodeReps
  have hS_sub (n : ℕ) : S n ⊆ T := fun s hs ↦ by
    obtain ⟨k, _, hsk⟩ := Finset.mem_biUnion.mp hs; exact hreps_sub k hsk
  have hS_mono (n : ℕ) : S n ⊆ S (n + 1) := fun s hs ↦ by
    obtain ⟨k, hk, hsk⟩ := Finset.mem_biUnion.mp hs
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hsk⟩
  have hS0_card : (S 0).card = 1 := by
    have hle : (nodeReps 0).card ≤ 1 := (hreps_card 0).trans (by simp [treeLevel])
    obtain ⟨s, hs, _⟩ := hreps_mem 0 (T, j₀) (by simp [treeLevel])
    have := Finset.Nonempty.card_pos ⟨s, hs⟩; rw [show S 0 = nodeReps 0 by simp [S]]; omega
  have hSne (n : ℕ) : (S n).Nonempty :=
    (Finset.card_pos.mp (by omega : 0 < (S 0).card)).mono
      (monotone_nat_of_le_succ hS_mono (Nat.zero_le n))
  have hS_card (n : ℕ) : (S n).card ≤ 2 ^ (2 ^ n) := by
    have hsum_pow : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), 2 ^ (2 ^ k - 1) ≤ 2 ^ (2 ^ m) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hhalf : 2 ^ (2 ^ (m + 1) - 1) + 2 ^ (2 ^ (m + 1) - 1) = 2 ^ (2 ^ (m + 1)) := by
          rw [← two_mul, ← pow_succ']; congr 1
          have := Nat.one_le_pow (m + 1) 2 (by norm_num); omega
        have hle1 : 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ (m + 1) - 1) := Nat.pow_le_pow_right (by norm_num) <| by
          have := Nat.one_le_pow m 2 (by norm_num); rw [pow_succ]; omega
        omega
    exact (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun k _ ↦ (hreps_card k).trans (hlevel_len k))).trans (hsum_pow n)
  exact ⟨S, hSne, hS_sub, hS_mono, hS0_card, hS_card, fun t ht ↦
    treeLevel_branch_bound hSne hlevel_diam (fun n p hp ↦ by
      obtain ⟨s, hs, hsp⟩ := hreps_mem n p hp
      exact ⟨s, Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hs⟩, hsp⟩)
      hj₀_width ht⟩

end AbstractPartitioning

/-! ### 6. Non-Vacuity Witness on `Fin 2 → ℝ` -/

section NonVacuity

/-- Explicit non-vacuity witness on `Fin 2 → ℝ`: the two-point set `T = {0, e₀}` has strictly
positive Gaussian width and satisfies Sudakov minoration. -/
theorem exists_fin_two_gaussianWidth_witness :
    ∃ T : Finset (Fin 2 → ℝ), T.Nonempty ∧ 0 < gaussianWidth 2 T ∧
      (1 / 200 : ℝ) * 1 * √(Real.log T.card) ≤ gaussianWidth 2 T := by
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let T : Finset (Fin 2 → ℝ) := {0, e₀}
  have hne : (0 : Fin 2 → ℝ) ≠ e₀ := fun h ↦ by have := congrFun h 0; simp [e₀] at this
  have hdist : euclideanDist 2 0 e₀ = 1 := by rw [euclideanDist_def, Fin.sum_univ_two]; simp [e₀]
  have hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 : ℝ) ≤ euclideanDist 2 x y := by
    intro x hx y hy hxy
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rw [hdist]
    · rw [euclideanDist_comm, hdist]
    · exact absurd rfl hxy
  have hsud := sudakov_minoration 2 T zero_le_one hsep
  have hpos : 0 < (1 / 200 : ℝ) * 1 * √(Real.log T.card) := by
    rw [Finset.card_pair hne, Nat.cast_ofNat]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))
  exact ⟨T, Finset.insert_nonempty _ _, hpos.trans_le hsud, hsud⟩

end NonVacuity

end ProbabilityTheory
