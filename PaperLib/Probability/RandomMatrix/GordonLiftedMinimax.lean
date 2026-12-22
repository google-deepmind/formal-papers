module

public import PaperLib.Probability.RandomMatrix.SmoothMinimax
public import TauCeti.Probability.Distributions.Gaussian.Concentration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Lifted Gordon Minimax Gaussian Comparison and Exponential-Moment Bounds

Finite-index Gordon minimax Gaussian comparison inequalities (both in expectation and in
exponential moments for partially lifted random duality) via smooth log-sum-exp approximations
and Gaussian integration by parts, together with `1 × 1` sharpness identities.

## Main declarations

* `ProbabilityTheory.integral_inf'_sup'_le_pi_gaussianReal`:
  finite-index Gordon minimax Gaussian comparison theorem with deterministic drift.
* `ProbabilityTheory.integral_exp_neg_inf'_sup'_le_mul_exp_pi_gaussianReal`,
  `ProbabilityTheory.integral_exp_neg_inf'_sup'_le_pi_gaussianReal`:
  finite-index lifted (exponential-moment) Gordon minimax comparison theorems with variance-gap
  exponential factor.
* `ProbabilityTheory.integral_inf'_sup'_singleton_eq`,
  `ProbabilityTheory.integral_exp_neg_inf'_sup'_singleton_eq`:
  exact `1 × 1` Gaussian minimax and variance-gap sharpness identities.

## References

* Mihailo Stojnic, *Deep ReLU networks -- injectivity capacity upper bounds*, arXiv:2412.19677
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open TauCeti.Probability (integrable_abs_gaussianReal)
open scoped BigOperators NNReal

namespace ProbabilityTheory

section FiniteGordonMinimax

private lemma abs_add_abs_sub_le (a b : ℝ) : |a| ≤ |a - b| + |b| := by
  calc |a| = |(a - b) + b| := by ring_nf
    _ ≤ |a - b| + |b| := abs_add_le _ _

private lemma abs_coord_le_exp_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ι) :
    |x a| ≤ Real.exp (1 * ∑ a' : ι, |x a'|) := by
  rw [one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans <| (Real.add_one_le_exp |x a|).trans <|
    Real.exp_le_exp.mpr (Finset.single_le_sum (f := fun a' ↦ |x a'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))

private def rowQuadForm {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ)
    (Z : I → J → ℝ) (f : I → J → J → ℝ) : ℝ :=
  ∑ i : I, softminWeight α (fun i' ↦ lseMax β (Z i')) i *
    ∑ j : J, ∑ j' : J, lseMaxWeight β (Z i) j * lseMaxWeight β (Z i) j' * f i j j'

private def crossQuadForm {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ)
    (Z : I → J → ℝ) (f : I → J → I → J → ℝ) : ℝ :=
  ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
    smoothMinimaxWeight α β Z i j * smoothMinimaxWeight α β Z i' j' * f i j i' j'

private lemma continuous_rowQuadForm {I J X : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [TopologicalSpace X] (α β : ℝ)
    {Z : X → I → J → ℝ} (hZ : ∀ i j, Continuous (fun x ↦ Z x i j))
    (f : I → J → J → ℝ) :
    Continuous (fun x ↦ rowQuadForm α β (Z x) f) := by
  have h1 := fun i ↦ continuous_softminWeight α β hZ i
  have h2 := fun i j ↦ continuous_lseMaxWeight β (hZ i) j
  dsimp only [rowQuadForm]; fun_prop

private lemma continuous_crossQuadForm {I J X : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [TopologicalSpace X] (α β : ℝ)
    {Z : X → I → J → ℝ} (hZ : ∀ i j, Continuous (fun x ↦ Z x i j))
    (f : I → J → I → J → ℝ) :
    Continuous (fun x ↦ crossQuadForm α β (Z x) f) := by
  have h1 := fun i j ↦ continuous_smoothMinimaxWeight α β hZ i j
  dsimp only [crossQuadForm]; fun_prop

private lemma abs_rowQuadForm_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (Z : I → J → ℝ) (f : I → J → J → ℝ) :
    |rowQuadForm α β Z f| ≤ ∑ i : I, ∑ j : J, ∑ j' : J, |f i j j'| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (softminWeight_nonneg _ _ _)]
  have hu1 : softminWeight α (fun i' ↦ lseMax β (Z i')) i ≤ 1 := by
    rw [softminWeight_eq_lseMaxWeight]; exact lseMaxWeight_le_one α _ i
  have hinner : |∑ j : J, ∑ j' : J,
      lseMaxWeight β (Z i) j * lseMaxWeight β (Z i) j' * f i j j'| ≤
      ∑ j : J, ∑ j' : J, |f i j j'| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦ ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg (lseMaxWeight_nonneg _ _ _),
      abs_of_nonneg (lseMaxWeight_nonneg _ _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_mul (lseMaxWeight_le_one _ _ _) (lseMaxWeight_le_one _ _ _)
        (lseMaxWeight_nonneg _ _ _) zero_le_one).trans_eq (one_mul 1))
  exact (mul_le_of_le_one_left (abs_nonneg _) hu1).trans hinner

private lemma abs_crossQuadForm_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (Z : I → J → ℝ) (f : I → J → I → J → ℝ) :
    |crossQuadForm α β Z f| ≤ ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J, |f i j i' j'| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i' _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j' _ ↦ ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _),
    abs_of_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_mul (smoothMinimaxWeight_le_one _ _ _ _ _) (smoothMinimaxWeight_le_one _ _ _ _ _)
      (smoothMinimaxWeight_nonneg _ _ _ _ _) zero_le_one).trans_eq (one_mul 1))

private lemma rowQuadForm_mono {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (Z : I → J → ℝ) {f g : I → J → J → ℝ}
    (hfg : ∀ i j j', f i j j' ≤ g i j j') :
    rowQuadForm α β Z f ≤ rowQuadForm α β Z g :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
    Finset.sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_left (hfg i j j')
      (mul_nonneg (lseMaxWeight_nonneg _ _ _) (lseMaxWeight_nonneg _ _ _)))
    (softminWeight_nonneg _ _ _)

private lemma crossQuadForm_nonneg {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (Z : I → J → ℝ) {f : I → J → I → J → ℝ}
    (hf : ∀ i i' j j', 0 ≤ f i j i' j') :
    0 ≤ crossQuadForm α β Z f :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun j' _ ↦ mul_nonneg (mul_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _)
      (smoothMinimaxWeight_nonneg _ _ _ _ _)) (hf i i' j j')

private lemma crossQuadForm_const {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (Z : I → J → ℝ) (r : ℝ) :
    crossQuadForm α β Z (fun _ _ _ _ ↦ r) = r := by
  dsimp only [crossQuadForm]; simp_rw [← Finset.sum_mul]
  have hsum : ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
      smoothMinimaxWeight α β Z i j * smoothMinimaxWeight α β Z i' j' = 1 := by
    calc ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J,
          smoothMinimaxWeight α β Z i j * smoothMinimaxWeight α β Z i' j'
        = ∑ i : I, ∑ j : J, smoothMinimaxWeight α β Z i j *
            ∑ i' : I, ∑ j' : J, smoothMinimaxWeight α β Z i' j' := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans <|
            Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          exact (Finset.mul_sum Finset.univ (smoothMinimaxWeight α β Z i')
            (smoothMinimaxWeight α β Z i j)).symm
      _ = 1 := by simp [sum_smoothMinimaxWeight]
  rw [hsum, one_mul]

private lemma crossQuadForm_add {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ)
    (Z : I → J → ℝ) (f g : I → J → I → J → ℝ) :
    crossQuadForm α β Z (fun i j i' j' ↦ f i j i' j' + g i j i' j') =
      crossQuadForm α β Z f + crossQuadForm α β Z g := by
  simp only [crossQuadForm, mul_add, Finset.sum_add_distrib]

private lemma crossQuadForm_sub {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ)
    (Z : I → J → ℝ) (f g : I → J → I → J → ℝ) :
    crossQuadForm α β Z (fun i j i' j' ↦ f i j i' j' - g i j i' j') =
      crossQuadForm α β Z f - crossQuadForm α β Z g := by
  simp only [crossQuadForm, mul_sub, Finset.sum_sub_distrib]

private lemma crossQuadForm_const_mul {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ)
    (Z : I → J → ℝ) (r : ℝ) (f : I → J → I → J → ℝ) :
    crossQuadForm α β Z (fun i j i' j' ↦ r * f i j i' j') = r * crossQuadForm α β Z f := by
  simp only [crossQuadForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring

private lemma sum_sum_abs_linear_le {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    (C : I → J → ι → ℝ) (x : ι → ℝ) :
    ∑ i : I, ∑ j : J, |∑ a : ι, C i j a * x a| ≤
      (∑ i : I, ∑ j : J, ∑ a : ι, |C i j a|) * ∑ a' : ι, |x a'| := by
  calc ∑ i : I, ∑ j : J, |∑ a : ι, C i j a * x a|
      ≤ ∑ i : I, ∑ j : J, ∑ a : ι, |C i j a| * ∑ a' : ι, |x a'| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a' ↦ |x a'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)) (abs_nonneg _))
    _ = _ := by simp only [← Finset.sum_mul]

private lemma abs_trig_comb_le (a b x y : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |x| + 1 * |y| := by gcongr
    _ = |x| + |y| := by ring

private lemma gordon_slice_ibp_eq {I J ι₁ ι₂ : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (d : I → J → ℝ) (θ α β c : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 ≤ c)
    (hE_int : ∀ K : ℝ, Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      Real.exp (-c * smoothMinimax α β (fun i j ↦
        Real.cos θ * (∑ a : ι₁, A i j a * p.1 a) +
          Real.sin θ * (∑ b : ι₂, B i j b * p.2 b) + d i j)) *
      Real.exp (K * ∑ a : ι₁, |p.1 a|) * Real.exp (K * ∑ b : ι₂, |p.2 b|))
      ((Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1))) :
    let μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
    let μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
    let Z : (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ := fun p i j ↦
      Real.cos θ * (∑ a : ι₁, A i j a * p.1 a) +
        Real.sin θ * (∑ b : ι₂, B i j b * p.2 b) + d i j
    let E : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun p ↦ Real.exp (-c * smoothMinimax α β (Z p))
    let rA : I → J → J → ℝ := fun i j j' ↦ ∑ a : ι₁, (A i j a - A i j' a) ^ 2
    let rB : I → J → J → ℝ := fun i j j' ↦ ∑ b : ι₂, (B i j b - B i j' b) ^ 2
    let cA : I → J → I → J → ℝ := fun i j i' j' ↦ ∑ a : ι₁, (A i j a - A i' j' a) ^ 2
    let cB : I → J → I → J → ℝ := fun i j i' j' ↦ ∑ b : ι₂, (B i j b - B i' j' b) ^ 2
    let iA : I → J → I → J → ℝ := fun i j i' j' ↦ ∑ a : ι₁, A i j a * A i' j' a
    let iB : I → J → I → J → ℝ := fun i j i' j' ↦ ∑ b : ι₂, B i j b * B i' j' b
    ∫ p, E p * ∑ i : I, ∑ j : J, smoothMinimaxWeight α β (Z p) i j *
        (-Real.sin θ * (∑ a : ι₁, A i j a * p.1 a) +
          Real.cos θ * (∑ b : ι₂, B i j b * p.2 b)) ∂(μ₁.prod μ₂) =
      ∫ p, E p * (Real.sin θ * Real.cos θ) *
        (((α + β) / 2) * (rowQuadForm α β (Z p) rB - rowQuadForm α β (Z p) rA) -
          (α / 2) * (crossQuadForm α β (Z p) cB - crossQuadForm α β (Z p) cA) -
          c * (crossQuadForm α β (Z p) iB - crossQuadForm α β (Z p) iA)) ∂(μ₁.prod μ₂) := by
  classical
  intro μ₁ μ₂ Z E rA rB cA cB iA iB
  have hZ_cont (i : I) (j : J) : Continuous (fun p ↦ Z p i j) := by dsimp [Z]; fun_prop
  have hE_cont : Continuous E :=
    continuous_exp.comp (continuous_const.mul (continuous_smoothMinimax α β hZ_cont))
  have hw_cont (i : I) (j : J) : Continuous (fun p ↦ smoothMinimaxWeight α β (Z p) i j) :=
    continuous_smoothMinimaxWeight α β hZ_cont i j
  have hE_base : Integrable E (μ₁.prod μ₂) := by simpa [E, Z] using hE_int 0
  have hrow_int (f : I → J → J → ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      E p * (Real.sin θ * Real.cos θ) * rowQuadForm α β (Z p) f) (μ₁.prod μ₂) := by
    refine (hE_base.const_mul (|Real.sin θ * Real.cos θ| *
        ∑ i : I, ∑ j : J, ∑ j' : J, |f i j j'|)).mono'
      ((hE_cont.mul continuous_const).mul
        (continuous_rowQuadForm α β hZ_cont f)).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc E p * |Real.sin θ * Real.cos θ| * |rowQuadForm α β (Z p) f|
        ≤ E p * |Real.sin θ * Real.cos θ| * ∑ i : I, ∑ j : J, ∑ j' : J, |f i j j'| := by
          gcongr; exact abs_rowQuadForm_le α β (Z p) f
      _ = _ := by ring
  have hcross_int (f : I → J → I → J → ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      E p * (Real.sin θ * Real.cos θ) * crossQuadForm α β (Z p) f) (μ₁.prod μ₂) := by
    refine (hE_base.const_mul (|Real.sin θ * Real.cos θ| *
        ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J, |f i j i' j'|)).mono'
      ((hE_cont.mul continuous_const).mul
        (continuous_crossQuadForm α β hZ_cont f)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc E p * |Real.sin θ * Real.cos θ| * |crossQuadForm α β (Z p) f|
        ≤ E p * |Real.sin θ * Real.cos θ| *
            ∑ i : I, ∑ i' : I, ∑ j : J, ∑ j' : J, |f i j i' j'| := by
          gcongr; exact abs_crossQuadForm_le α β (Z p) f
      _ = _ := by ring
  have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      E p * ∑ i : I, ∑ j : J, ∑ b : ι₂,
        B i j b * (p.2 b * smoothMinimaxWeight α β (Z p) i j)) (μ₁.prod μ₂) := by
    have hrw : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ E p * ∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (p.2 b * smoothMinimaxWeight α β (Z p) i j)) =
        fun p ↦ ∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (p.2 b * (E p * smoothMinimaxWeight α β (Z p) i j)) := by
      ext p; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrw]
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ ?_
    refine ((hE_int 1).const_mul |B i j b|).mono'
      (continuous_const.mul (((continuous_apply b).comp continuous_snd).mul
        (hE_cont.mul (hw_cont i j)))).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _)]
    have hw1 : |p.2 b| * (E p * smoothMinimaxWeight α β (Z p) i j) ≤
        Real.exp (1 * ∑ b' : ι₂, |p.2 b'|) * (E p * 1) :=
      mul_le_mul (abs_coord_le_exp_sum_abs p.2 b)
        (mul_le_mul_of_nonneg_left (smoothMinimaxWeight_le_one _ _ _ _ _) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (smoothMinimaxWeight_nonneg _ _ _ _ _))
        (Real.exp_pos _).le
    calc |B i j b| * (|p.2 b| * (E p * smoothMinimaxWeight α β (Z p) i j))
        ≤ |B i j b| * (Real.exp (1 * ∑ b' : ι₂, |p.2 b'|) * (E p * 1)) :=
          mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
      _ ≤ |B i j b| * (E p * Real.exp (1 * ∑ a : ι₁, |p.1 a|) *
            Real.exp (1 * ∑ b' : ι₂, |p.2 b'|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1e : 1 ≤ Real.exp (1 * ∑ a : ι₁, |p.1 a|) :=
            Real.one_le_exp (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          calc Real.exp (1 * ∑ b' : ι₂, |p.2 b'|) * (E p * 1)
              = E p * 1 * Real.exp (1 * ∑ b' : ι₂, |p.2 b'|) := by ring
            _ ≤ E p * Real.exp (1 * ∑ a : ι₁, |p.1 a|) *
                  Real.exp (1 * ∑ b' : ι₂, |p.2 b'|) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1e (Real.exp_pos _).le) (Real.exp_pos _).le
  have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      E p * ∑ i : I, ∑ j : J, ∑ a : ι₁,
        A i j a * (p.1 a * smoothMinimaxWeight α β (Z p) i j)) (μ₁.prod μ₂) := by
    have hrw : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ E p * ∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (p.1 a * smoothMinimaxWeight α β (Z p) i j)) =
        fun p ↦ ∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (p.1 a * (E p * smoothMinimaxWeight α β (Z p) i j)) := by
      ext p; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hrw]
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ ?_
    refine ((hE_int 1).const_mul |A i j a|).mono'
      (continuous_const.mul (((continuous_apply a).comp continuous_fst).mul
        (hE_cont.mul (hw_cont i j)))).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (smoothMinimaxWeight_nonneg _ _ _ _ _)]
    have hw1 : |p.1 a| * (E p * smoothMinimaxWeight α β (Z p) i j) ≤
        Real.exp (1 * ∑ a' : ι₁, |p.1 a'|) * (E p * 1) :=
      mul_le_mul (abs_coord_le_exp_sum_abs p.1 a)
        (mul_le_mul_of_nonneg_left (smoothMinimaxWeight_le_one _ _ _ _ _) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (smoothMinimaxWeight_nonneg _ _ _ _ _))
        (Real.exp_pos _).le
    calc |A i j a| * (|p.1 a| * (E p * smoothMinimaxWeight α β (Z p) i j))
        ≤ |A i j a| * (Real.exp (1 * ∑ a' : ι₁, |p.1 a'|) * (E p * 1)) :=
          mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
      _ ≤ |A i j a| * (E p * Real.exp (1 * ∑ a' : ι₁, |p.1 a'|) *
            Real.exp (1 * ∑ b : ι₂, |p.2 b|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1e : 1 ≤ Real.exp (1 * ∑ b : ι₂, |p.2 b|) :=
            Real.one_le_exp (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          calc Real.exp (1 * ∑ a' : ι₁, |p.1 a'|) * (E p * 1)
              = E p * Real.exp (1 * ∑ a' : ι₁, |p.1 a'|) * 1 := by ring
            _ ≤ E p * Real.exp (1 * ∑ a' : ι₁, |p.1 a'|) *
                  Real.exp (1 * ∑ b : ι₂, |p.2 b|) :=
              mul_le_mul_of_nonneg_left h1e
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hY_part : Real.cos θ * ∫ p, E p * ∑ i : I, ∑ j : J, ∑ b : ι₂,
        B i j b * (p.2 b * smoothMinimaxWeight α β (Z p) i j) ∂(μ₁.prod μ₂) =
      ∫ p, E p * (Real.sin θ * Real.cos θ) *
        (((α + β) / 2) * rowQuadForm α β (Z p) rB - (α / 2) * crossQuadForm α β (Z p) cB -
          c * crossQuadForm α β (Z p) iB) ∂(μ₁.prod μ₂) := by
    rw [integral_prod _ hY_sum_int, ← integral_const_mul]
    have hrhs_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        E p * (Real.sin θ * Real.cos θ) * (((α + β) / 2) * rowQuadForm α β (Z p) rB -
          (α / 2) * crossQuadForm α β (Z p) cB -
          c * crossQuadForm α β (Z p) iB)) (μ₁.prod μ₂) :=
      (((hrow_int rB).const_mul ((α + β) / 2)).sub
        (((hcross_int cB).const_mul (α / 2)).add ((hcross_int iB).const_mul c))).congr
        (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    rw [integral_prod _ hrhs_int]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    have hibp := integral_smoothMinimax_exp_ibp_factor B
      (fun i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) + d i j) (Real.sin θ) α β c hα hβ hc
    have hZeq (h : ι₂ → ℝ) :
        (fun i j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) +
          (Real.cos θ * (∑ a : ι₁, A i j a * g a) + d i j)) = Z (g, h) := by
      funext i j; simp only [Z]; ring
    have hZrow (h : ι₂ → ℝ) (i' : I) :
        (fun j ↦ Real.sin θ * (∑ b : ι₂, B i' j b * h b) +
          (Real.cos θ * (∑ a : ι₁, A i' j a * g a) + d i' j)) = Z (g, h) i' := by
      funext j; simp only [Z]; ring
    simp_rw [hZeq, hZrow] at hibp
    have hibp' : ∫ h : ι₂ → ℝ, E (g, h) * ∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (h b * smoothMinimaxWeight α β (Z (g, h)) i j) ∂μ₂ =
        ∫ h : ι₂ → ℝ, E (g, h) * Real.sin θ *
          (((α + β) / 2) * rowQuadForm α β (Z (g, h)) rB -
            (α / 2) * crossQuadForm α β (Z (g, h)) cB -
            c * crossQuadForm α β (Z (g, h)) iB) ∂μ₂ :=
      hibp
    rw [hibp', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    dsimp only; ring
  have hX_part : Real.sin θ * ∫ p, E p * ∑ i : I, ∑ j : J, ∑ a : ι₁,
        A i j a * (p.1 a * smoothMinimaxWeight α β (Z p) i j) ∂(μ₁.prod μ₂) =
      ∫ p, E p * (Real.sin θ * Real.cos θ) *
        (((α + β) / 2) * rowQuadForm α β (Z p) rA - (α / 2) * crossQuadForm α β (Z p) cA -
          c * crossQuadForm α β (Z p) iA) ∂(μ₁.prod μ₂) := by
    rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul]
    have hrhs_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        E p * (Real.sin θ * Real.cos θ) * (((α + β) / 2) * rowQuadForm α β (Z p) rA -
          (α / 2) * crossQuadForm α β (Z p) cA -
          c * crossQuadForm α β (Z p) iA)) (μ₁.prod μ₂) :=
      (((hrow_int rA).const_mul ((α + β) / 2)).sub
        (((hcross_int cA).const_mul (α / 2)).add ((hcross_int iA).const_mul c))).congr
        (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
    rw [integral_prod_symm _ hrhs_int]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
    have hibp := integral_smoothMinimax_exp_ibp_factor A
      (fun i j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) + d i j) (Real.cos θ) α β c hα hβ hc
    have hZeq (g : ι₁ → ℝ) :
        (fun i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) +
          (Real.sin θ * (∑ b : ι₂, B i j b * h b) + d i j)) = Z (g, h) := by
      funext i j; simp only [Z]; ring
    have hZrow (g : ι₁ → ℝ) (i' : I) :
        (fun j ↦ Real.cos θ * (∑ a : ι₁, A i' j a * g a) +
          (Real.sin θ * (∑ b : ι₂, B i' j b * h b) + d i' j)) = Z (g, h) i' := by
      funext j; simp only [Z]; ring
    simp_rw [hZeq, hZrow] at hibp
    have hibp' : ∫ g : ι₁ → ℝ, E (g, h) * ∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (g a * smoothMinimaxWeight α β (Z (g, h)) i j) ∂μ₁ =
        ∫ g : ι₁ → ℝ, E (g, h) * Real.cos θ *
          (((α + β) / 2) * rowQuadForm α β (Z (g, h)) rA -
            (α / 2) * crossQuadForm α β (Z (g, h)) cA -
            c * crossQuadForm α β (Z (g, h)) iA) ∂μ₁ :=
      hibp
    rw [hibp', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only; ring
  have hsplit : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ E p * ∑ i : I, ∑ j : J,
        smoothMinimaxWeight α β (Z p) i j *
          (-Real.sin θ * (∑ a : ι₁, A i j a * p.1 a) +
            Real.cos θ * (∑ b : ι₂, B i j b * p.2 b))) =
      fun p ↦ Real.cos θ * (E p * ∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (p.2 b * smoothMinimaxWeight α β (Z p) i j)) -
        Real.sin θ * (E p * ∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (p.1 a * smoothMinimaxWeight α β (Z p) i j)) := by
    ext p; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hsplit, integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
    integral_const_mul, integral_const_mul, hY_part, hX_part]
  have hIB : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      E p * (Real.sin θ * Real.cos θ) * (((α + β) / 2) * rowQuadForm α β (Z p) rB -
        (α / 2) * crossQuadForm α β (Z p) cB -
        c * crossQuadForm α β (Z p) iB)) (μ₁.prod μ₂) :=
    (((hrow_int rB).const_mul ((α + β) / 2)).sub
      (((hcross_int cB).const_mul (α / 2)).add ((hcross_int iB).const_mul c))).congr
      (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hIA : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      E p * (Real.sin θ * Real.cos θ) * (((α + β) / 2) * rowQuadForm α β (Z p) rA -
        (α / 2) * crossQuadForm α β (Z p) cA -
        c * crossQuadForm α β (Z p) iA)) (μ₁.prod μ₂) :=
    (((hrow_int rA).const_mul ((α + β) / 2)).sub
      (((hcross_int cA).const_mul (α / 2)).add ((hcross_int iA).const_mul c))).congr
      (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
  rw [← integral_sub hIB hIA]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)

private lemma integral_smoothMinimax_le_of_gordon {I J ι₁ ι₂ : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (d : I → J → ℝ)
    (hcross : ∀ i i' : I, ∀ j j' : J,
      ∑ a : ι₁, (A i j a - A i' j' a) ^ 2 ≤ ∑ b : ι₂, (B i j b - B i' j' b) ^ 2)
    (hrow : ∀ i : I, ∀ j j' : J,
      ∑ b : ι₂, (B i j b - B i j' b) ^ 2 ≤ ∑ a : ι₁, (A i j a - A i j' a) ^ 2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ h, smoothMinimax α β (fun i j ↦ (∑ b : ι₂, B i j b * h b) + d i j)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, smoothMinimax α β (fun i j ↦ (∑ a : ι₁, A i j a * g a) + d i j)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → J → (ι₁ → ℝ) → ℝ := fun i j g ↦ ∑ a : ι₁, A i j a * g a
  let Y : I → J → (ι₂ → ℝ) → ℝ := fun i j h ↦ ∑ b : ι₂, B i j b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ :=
    fun θ p i j ↦ Real.cos θ * X i j p.1 + Real.sin θ * Y i j p.2 + d i j
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, smoothMinimax α β (Z θ p) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) (i : I) (j : J) : Continuous (fun p ↦ Z θ p i j) := by
    dsimp [Z, X, Y]; fun_prop
  have hsm_cont (θ : ℝ) : Continuous (fun p ↦ smoothMinimax α β (Z θ p)) :=
    continuous_smoothMinimax α β (hZ_cont θ)
  have hw_cont (θ : ℝ) (i : I) (j : J) : Continuous (fun p ↦ smoothMinimaxWeight α β (Z θ p) i j) :=
    continuous_smoothMinimaxWeight α β (hZ_cont θ) i j
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, ∑ j : J, (|X i j p.1| + |Y i j p.2| + |d i j|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (((integrable_linear_pi_gaussianReal (A i j)).comp_fst (ν := μ₂)).add
        ((integrable_linear_pi_gaussianReal (B i j)).comp_snd (μ := μ₁))).add
        (integrable_const |d i j|)
  have hF_int (θ : ℝ) : Integrable (fun p ↦ smoothMinimax α β (Z θ p)) (μ₁.prod μ₂) := by
    refine (hbound_int.add (integrable_const (α⁻¹ * Real.log (Fintype.card I) +
        β⁻¹ * Real.log (Fintype.card J)))).mono'
      (hsm_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (Z θ p i))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z θ p i₀)
    have hM : |Z θ p i₀ j₀| ≤ ∑ i : I, ∑ j : J, (|X i j p.1| + |Y i j p.2| + |d i j|) := by
      have hterm : |Z θ p i₀ j₀| ≤ |X i₀ j₀ p.1| + |Y i₀ j₀ p.2| + |d i₀ j₀| :=
        (abs_add_le _ _).trans (add_le_add
          (abs_trig_comb_le _ _ _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)) le_rfl)
      exact hterm.trans <|
        (Finset.single_le_sum (f := fun j ↦ |X i₀ j p.1| + |Y i₀ j p.2| + |d i₀ j|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j₀)).trans
          (Finset.single_le_sum (f := fun i ↦ ∑ j : J, (|X i j p.1| + |Y i j p.2| + |d i j|))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i₀))
    calc |smoothMinimax α β (Z θ p)|
        ≤ |smoothMinimax α β (Z θ p) - Z θ p i₀ j₀| + |Z θ p i₀ j₀| := abs_add_abs_sub_le _ _
      _ ≤ (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) +
          ∑ i : I, ∑ j : J, (|X i j p.1| + |Y i j p.2| + |d i j|) :=
          add_le_add (by simpa [hi₀, hj₀] using abs_smoothMinimax_sub_inf'_sup'_le hα hβ (Z θ p)) hM
      _ = _ := add_comm _ _
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, ∑ j : J, smoothMinimaxWeight α β (Z θ p) i j *
      (-Real.sin θ * X i j p.1 + Real.cos θ * Y i j p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) := by have h1 := hw_cont θ; dsimp only [F', X, Y]; fun_prop
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hsm_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ hasDerivAt_smoothMinimax hα hβ fun i j ↦
        (((Real.hasDerivAt_cos t).mul_const (X i j p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y i j p.2))).add_const (d i j))).2
    rw [Real.norm_eq_abs]
    refine (abs_sum_smoothMinimaxWeight_le α β (Z t p)
      (fun i j ↦ -Real.sin t * X i j p.1 + Real.cos t * Y i j p.2)).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    have h1 := abs_trig_comb_le (-Real.sin t) (Real.cos t) (X i j p.1) (Y i j p.2)
      (by rw [abs_neg]; exact Real.abs_sin_le_one t) (Real.abs_cos_le_one t)
    linarith [abs_nonneg (d i j)]
  have hderiv_nonpos (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : deriv φ θ ≤ 0 := by
    rw [(hderiv_φ θ).deriv]
    have hE_int (K : ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        Real.exp (-0 * smoothMinimax α β (Z θ p)) *
        Real.exp (K * ∑ a : ι₁, |p.1 a|) * Real.exp (K * ∑ b : ι₂, |p.2 b|)) (μ₁.prod μ₂) := by
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
      exact (integrable_exp_sum_abs_pi_gaussianReal K).mul_prod
        (integrable_exp_sum_abs_pi_gaussianReal K)
    have hibp := gordon_slice_ibp_eq A B d θ α β 0 hα hβ le_rfl hE_int
    dsimp only at hibp
    have hcongr : ∫ p, F' θ p ∂(μ₁.prod μ₂) =
        ∫ p, (Real.sin θ * Real.cos θ) *
          (((α + β) / 2) *
              (rowQuadForm α β (Z θ p) (fun i j j' ↦ ∑ b : ι₂, (B i j b - B i j' b) ^ 2) -
                rowQuadForm α β (Z θ p) (fun i j j' ↦ ∑ a : ι₁, (A i j a - A i j' a) ^ 2)) -
            (α / 2) *
              (crossQuadForm α β (Z θ p) (fun i j i' j' ↦ ∑ b : ι₂, (B i j b - B i' j' b) ^ 2) -
                crossQuadForm α β (Z θ p) (fun i j i' j' ↦ ∑ a : ι₁, (A i j a - A i' j' a) ^ 2)))
          ∂(μ₁.prod μ₂) := by
      calc ∫ p, F' θ p ∂(μ₁.prod μ₂)
          = ∫ p, Real.exp (-0 * smoothMinimax α β (Z θ p)) * ∑ i : I, ∑ j : J,
              smoothMinimaxWeight α β (Z θ p) i j *
                (-Real.sin θ * X i j p.1 + Real.cos θ * Y i j p.2) ∂(μ₁.prod μ₂) := by
            simp [F', X, Y]
        _ = _ := hibp.trans (integral_congr_ae (ae_of_all _ fun p ↦ by
            dsimp only [Z, X, Y]; simp))
    rw [hcongr]
    refine integral_nonpos fun p ↦ ?_
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h1 : rowQuadForm α β (Z θ p) (fun i j j' ↦ ∑ b : ι₂, (B i j b - B i j' b) ^ 2) ≤
        rowQuadForm α β (Z θ p) (fun i j j' ↦ ∑ a : ι₁, (A i j a - A i j' a) ^ 2) :=
      rowQuadForm_mono α β (Z θ p) hrow
    have h2 : 0 ≤ crossQuadForm α β (Z θ p) (fun i j i' j' ↦
        ∑ b : ι₂, (B i j b - B i' j' b) ^ 2 - ∑ a : ι₁, (A i j a - A i' j' a) ^ 2) :=
      crossQuadForm_nonneg α β (Z θ p) fun i i' j j' ↦ sub_nonneg.mpr (hcross i i' j j')
    have h2' : crossQuadForm α β (Z θ p) (fun i j i' j' ↦ ∑ a : ι₁, (A i j a - A i' j' a) ^ 2) ≤
        crossQuadForm α β (Z θ p) (fun i j i' j' ↦ ∑ b : ι₂, (B i j b - B i' j' b) ^ 2) := by
      rw [crossQuadForm_sub] at h2; linarith
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsin hcos) ?_; nlinarith
  have hanti : AntitoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonpos θ (interior_subset hθ))
  have hle := hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, smoothMinimax α β (fun i j ↦ (∑ a : ι₁, A i j a * g a) + d i j) ∂μ₁ := by
    dsimp only [φ, Z, X, Y]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z, X, Y] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) =
      ∫ h, smoothMinimax α β (fun i j ↦ (∑ b : ι₂, B i j b * h b) + d i j) ∂μ₂ := by
    dsimp only [φ, Z, X, Y]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z, X, Y] using hF_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at hle

private lemma integrable_inf'_sup'_linear_pi_gaussianReal {I J ι : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) (d : I → J → ℝ) :
    Integrable (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * x a) + d i j)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * x a) + d i j) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_linear_pi_gaussianReal (C i j)).add (integrable_const |d i j|)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ (∑ a : ι, C i j a * x a) + d i j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ (∑ a : ι, C i₀ j a * x a) + d i₀ j)
  rw [hi₀, hj₀]
  exact ((abs_add_le _ _).trans <|
    (Finset.single_le_sum (f := fun j ↦ |∑ a : ι, C i₀ j a * x a| + |d i₀ j|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j₀)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j : J, (|∑ a : ι, C i j a * x a| + |d i j|))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i₀)))

private lemma integrable_smoothMinimax_linear_pi_gaussianReal {I J ι : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) (d : I → J → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x : ι → ℝ ↦ smoothMinimax α β fun i j ↦ (∑ a : ι, C i j a * x a) + d i j)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ι → ℝ ↦
      smoothMinimax α β fun i j ↦ (∑ a : ι, C i j a * x a) + d i j) :=
    continuous_smoothMinimax α β fun i j ↦ by fun_prop
  refine (((integrable_inf'_sup'_linear_pi_gaussianReal C d).abs).add
      (integrable_const (α⁻¹ * Real.log (Fintype.card I) +
        β⁻¹ * Real.log (Fintype.card J)))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
  have hsm := abs_smoothMinimax_sub_inf'_sup'_le hα hβ
    (fun i j ↦ (∑ a : ι, C i j a * x a) + d i j)
  exact (abs_add_abs_sub_le _ _).trans (by linarith)

/-- **Gordon's Minimax Gaussian Comparison Theorem (finite index set).**
If centered Gaussian processes `X_{i,j} = ∑_a A_{i,j,a} g_a` and `Y_{i,j} = ∑_b B_{i,j,b} h_b`
satisfy `𝔼[(X_{i,j} - X_{i',j'})^2] ≤ 𝔼[(Y_{i,j} - Y_{i',j'})^2]` for all `(i, j), (i', j')` and
`𝔼[(Y_{i,j} - Y_{i,j'})^2] ≤ 𝔼[(X_{i,j} - X_{i,j'})^2]` whenever `i = i'`, then for any
deterministic drift `d : I → J → ℝ`,
`𝔼[min_i max_j (Y_{i,j} + d_{i,j})] ≤ 𝔼[min_i max_j (X_{i,j} + d_{i,j})]`. -/
theorem integral_inf'_sup'_le_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (d : I → J → ℝ)
    (hcross : ∀ i i' : I, ∀ j j' : J,
      ∑ a : ι₁, (A i j a - A i' j' a) ^ 2 ≤ ∑ b : ι₂, (B i j b - B i' j' b) ^ 2)
    (hrow : ∀ i : I, ∀ j j' : J,
      ∑ b : ι₂, (B i j b - B i j' b) ^ 2 ≤ ∑ a : ι₁, (A i j a - A i j' a) ^ 2) :
    ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + d i j)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hX_int := integrable_inf'_sup'_linear_pi_gaussianReal A d
  have hY_int := integrable_inf'_sup'_linear_pi_gaussianReal B d
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c₁ : ℝ := Real.log (Fintype.card I)
  set c₂ : ℝ := Real.log (Fintype.card J)
  have hc₁ : 0 ≤ c₁ := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  have hc₂ : 0 ≤ c₂ := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))
  set α : ℝ := 2 * (c₁ + 1) / ε
  set β : ℝ := 2 * (c₂ + 1) / ε
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  have h1 : ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + d i j) ∂μ₂ -
      α⁻¹ * c₁ ≤
      ∫ h, smoothMinimax α β (fun i j ↦ (∑ b : ι₂, B i j b * h b) + d i j) ∂μ₂ := by
    have hsub := integral_sub hY_int (integrable_const (α⁻¹ * c₁))
    rw [integral_const, probReal_univ, one_smul] at hsub
    rw [← hsub]
    refine integral_mono (hY_int.sub (integrable_const _))
      (integrable_smoothMinimax_linear_pi_gaussianReal B d hα hβ) fun h ↦ ?_
    have hinf_le : (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + d i j) ≤
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ lseMax β fun j ↦
          (∑ b : ι₂, B i j b * h b) + d i j :=
      Finset.le_inf' _ _ fun i _ ↦ (Finset.inf'_le (fun i' ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i' j b * h b) + d i' j)
          (Finset.mem_univ i)).trans (sup'_le_lseMax hβ _)
    have hsm_ge := inf'_sub_le_softmin hα
      (fun i ↦ lseMax β fun j ↦ (∑ b : ι₂, B i j b * h b) + d i j)
    dsimp only [Pi.sub_apply]
    rw [smoothMinimax_def]
    linarith
  have h2 : ∫ g, smoothMinimax α β (fun i j ↦ (∑ a : ι₁, A i j a * g a) + d i j) ∂μ₁ ≤
      (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j) ∂μ₁) +
      β⁻¹ * c₂ := by
    calc ∫ g, smoothMinimax α β (fun i j ↦ (∑ a : ι₁, A i j a * g a) + d i j) ∂μ₁
        ≤ ∫ g, ((Finset.univ.inf' Finset.univ_nonempty fun i ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j) +
            β⁻¹ * c₂) ∂μ₁ := by
          refine integral_mono (integrable_smoothMinimax_linear_pi_gaussianReal A d hα hβ)
            (hX_int.add (integrable_const _)) fun g ↦ ?_
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦
              (∑ a : ι₁, A i j a * g a) + d i j)
          rw [smoothMinimax_def]
          refine (softmin_le_inf' hα _).trans <|
            (Finset.inf'_le (fun i ↦ lseMax β fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j)
              (Finset.mem_univ i₀)).trans ?_
          rw [hi₀]; exact lseMax_le_sup'_add hβ _
      _ = _ := by
          rw [integral_add hX_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hcomp := integral_smoothMinimax_le_of_gordon A B d hcross hrow hα hβ
  have hαc : α⁻¹ * c₁ ≤ ε / 2 := by
    rw [show α⁻¹ * c₁ = (ε / 2) * (c₁ / (c₁ + 1)) by dsimp only [α]; field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have hβc : β⁻¹ * c₂ ≤ ε / 2 := by
    rw [show β⁻¹ * c₂ = (ε / 2) * (c₂ / (c₂ + 1)) by dsimp only [β]; field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  linarith

private lemma integrable_exp_neg_inf'_sup'_pi_gaussianReal {I J ι : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) (d : I → J → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (-c * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * x a) + d i j)))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ι → ℝ ↦
      Real.exp (-c * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * x a) + d i j))) :=
    continuous_exp.comp (continuous_const.mul (Continuous.finset_inf'_apply Finset.univ_nonempty
      fun i _ ↦ Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop))
  let M_C : ℝ := ∑ i : I, ∑ j : J, ∑ a : ι, |C i j a|
  let M_d : ℝ := ∑ i : I, ∑ j : J, |d i j|
  refine ((integrable_exp_sum_abs_pi_gaussianReal (c * M_C)).const_mul (Real.exp (c * M_d))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ (∑ a : ι, C i j a * x a) + d i j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ (∑ a : ι, C i₀ j a * x a) + d i₀ j)
  have h1 : |∑ a : ι, C i₀ j₀ a * x a| ≤ M_C * ∑ a : ι, |x a| :=
    ((Finset.single_le_sum (f := fun j ↦ |∑ a : ι, C i₀ j a * x a|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j : J, |∑ a : ι, C i j a * x a|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))).trans
      (sum_sum_abs_linear_le C x)
  have h2 : |d i₀ j₀| ≤ M_d :=
    (Finset.single_le_sum (f := fun j ↦ |d i₀ j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j : J, |d i j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
  have hM : -(∑ a : ι, C i₀ j₀ a * x a + d i₀ j₀) ≤ M_d + M_C * ∑ a : ι, |x a| := by
    linarith [neg_le_abs (∑ a : ι, C i₀ j₀ a * x a), neg_le_abs (d i₀ j₀)]
  rw [hi₀, hj₀]
  calc Real.exp (-c * ((∑ a : ι, C i₀ j₀ a * x a) + d i₀ j₀))
      ≤ Real.exp (c * M_d + (c * M_C) * ∑ a : ι, |x a|) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp (c * M_d) * Real.exp ((c * M_C) * ∑ a : ι, |x a|) := Real.exp_add _ _

private lemma integral_exp_neg_smoothMinimax_le_of_gordon {I J ι₁ ι₂ : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (d : I → J → ℝ) (v c : ℝ)
    (hc : 0 < c) {α β : ℝ} (hα : c ≤ α) (hβ : 0 < β)
    (hcov : ∀ i i' : I, ∀ j j' : J,
      (∑ b : ι₂, B i j b * B i' j' b) - (∑ a : ι₁, A i j a * A i' j' a) ≤ v)
    (hdiag : ∀ i : I, ∀ j : J,
      v ≤ (∑ b : ι₂, B i j b ^ 2) - (∑ a : ι₁, A i j a ^ 2))
    (hrow : ∀ i : I, ∀ j j' : J,
      ∑ b : ι₂, (B i j b - B i j' b) ^ 2 ≤ ∑ a : ι₁, (A i j a - A i j' a) ^ 2) :
    ∫ g, Real.exp (-c * smoothMinimax α β (fun i j ↦ (∑ a : ι₁, A i j a * g a) + d i j))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      Real.exp (-c ^ 2 * v / 2) *
        ∫ h, Real.exp (-c * smoothMinimax α β (fun i j ↦ (∑ b : ι₂, B i j b * h b) + d i j))
          ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  have hα_pos : 0 < α := hc.trans_le hα
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → J → (ι₁ → ℝ) → ℝ := fun i j g ↦ ∑ a : ι₁, A i j a * g a
  let Y : I → J → (ι₂ → ℝ) → ℝ := fun i j h ↦ ∑ b : ι₂, B i j b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ :=
    fun θ p i j ↦ Real.cos θ * X i j p.1 + Real.sin θ * Y i j p.2 + d i j
  let E : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦ Real.exp (-c * smoothMinimax α β (Z θ p))
  let Φ : ℝ → ℝ := fun θ ↦ ∫ p, E θ p ∂(μ₁.prod μ₂)
  let Ψ : ℝ → ℝ := fun θ ↦ Real.exp (-c ^ 2 * v * Real.sin θ ^ 2 / 2) * Φ θ
  have hZ_cont (θ : ℝ) (i : I) (j : J) : Continuous (fun p ↦ Z θ p i j) := by
    dsimp [Z, X, Y]; fun_prop
  have hE_cont (θ : ℝ) : Continuous (E θ) :=
    continuous_exp.comp (continuous_const.mul (continuous_smoothMinimax α β (hZ_cont θ)))
  have hw_cont (θ : ℝ) (i : I) (j : J) : Continuous (fun p ↦ smoothMinimaxWeight α β (Z θ p) i j) :=
    continuous_smoothMinimaxWeight α β (hZ_cont θ) i j
  let C₀ : ℝ := α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)
  let M_A : ℝ := ∑ i : I, ∑ j : J, ∑ a : ι₁, |A i j a|
  let M_B : ℝ := ∑ i : I, ∑ j : J, ∑ b : ι₂, |B i j b|
  let M_d : ℝ := ∑ i : I, ∑ j : J, |d i j|
  have hE_le (t : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
      E t p ≤ Real.exp (c * (C₀ + M_d)) *
        Real.exp ((c * M_A) * ∑ a : ι₁, |p.1 a|) * Real.exp ((c * M_B) * ∑ b : ι₂, |p.2 b|) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (Z t p i))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z t p i₀)
    have hsm : |smoothMinimax α β (Z t p)| ≤ C₀ + ∑ i : I, ∑ j : J, |Z t p i j| := by
      have hM : |Z t p i₀ j₀| ≤ ∑ i : I, ∑ j : J, |Z t p i j| :=
        (Finset.single_le_sum (f := fun j ↦ |Z t p i₀ j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j₀)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j : J, |Z t p i j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
      exact (abs_add_abs_sub_le _ _).trans
        (add_le_add
          (by simpa [hi₀, hj₀] using abs_smoothMinimax_sub_inf'_sup'_le hα_pos hβ (Z t p)) hM)
    have hZsum : ∑ i : I, ∑ j : J, |Z t p i j| ≤
        M_A * (∑ a : ι₁, |p.1 a|) + M_B * (∑ b : ι₂, |p.2 b|) + M_d := by
      calc ∑ i : I, ∑ j : J, |Z t p i j|
          ≤ ∑ i : I, ∑ j : J, (|X i j p.1| + |Y i j p.2| + |d i j|) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans
              (add_le_add (abs_trig_comb_le _ _ _ _ (Real.abs_cos_le_one t) (Real.abs_sin_le_one t))
                le_rfl)
        _ ≤ _ := by
            dsimp only [X, Y, M_d]
            simp_rw [Finset.sum_add_distrib]
            exact add_le_add
              (add_le_add (sum_sum_abs_linear_le A p.1) (sum_sum_abs_linear_le B p.2)) le_rfl
    have hexp : -c * smoothMinimax α β (Z t p) ≤
        c * (C₀ + M_d) + (c * M_A) * (∑ a : ι₁, |p.1 a|) + (c * M_B) * (∑ b : ι₂, |p.2 b|) := by
      have hneg : -smoothMinimax α β (Z t p) ≤ |smoothMinimax α β (Z t p)| := neg_le_abs _
      nlinarith
    calc E t p ≤ Real.exp (c * (C₀ + M_d) + (c * M_A) * (∑ a : ι₁, |p.1 a|) +
          (c * M_B) * (∑ b : ι₂, |p.2 b|)) := Real.exp_le_exp.mpr hexp
      _ = _ := by rw [Real.exp_add, Real.exp_add]
  have hprod_int (k₁ k₂ : ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      Real.exp (k₁ * ∑ a : ι₁, |p.1 a|) * Real.exp (k₂ * ∑ b : ι₂, |p.2 b|)) (μ₁.prod μ₂) :=
    (integrable_exp_sum_abs_pi_gaussianReal k₁).mul_prod (integrable_exp_sum_abs_pi_gaussianReal k₂)
  have hE_int_K (θ K : ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      E θ p * Real.exp (K * ∑ a : ι₁, |p.1 a|) *
        Real.exp (K * ∑ b : ι₂, |p.2 b|)) (μ₁.prod μ₂) := by
    refine ((hprod_int (c * M_A + K) (c * M_B + K)).const_mul (Real.exp (c * (C₀ + M_d)))).mono'
      (((hE_cont θ).mul (by fun_prop : Continuous _)).mul
        (by fun_prop : Continuous _)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc E θ p * Real.exp (K * ∑ a : ι₁, |p.1 a|) * Real.exp (K * ∑ b : ι₂, |p.2 b|)
        ≤ (Real.exp (c * (C₀ + M_d)) * Real.exp ((c * M_A) * ∑ a : ι₁, |p.1 a|) *
            Real.exp ((c * M_B) * ∑ b : ι₂, |p.2 b|)) *
          Real.exp (K * ∑ a : ι₁, |p.1 a|) * Real.exp (K * ∑ b : ι₂, |p.2 b|) := by
          gcongr; exact hE_le θ p
      _ = Real.exp (c * (C₀ + M_d)) *
            (Real.exp ((c * M_A + K) * ∑ a : ι₁, |p.1 a|) *
              Real.exp ((c * M_B + K) * ∑ b : ι₂, |p.2 b|)) := by
          simp only [← Real.exp_add]; congr 1; ring
  have hE_int (θ : ℝ) : Integrable (E θ) (μ₁.prod μ₂) := by simpa using hE_int_K θ 0
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    -c * (E θ p * ∑ i : I, ∑ j : J, smoothMinimaxWeight α β (Z θ p) i j *
      (-Real.sin θ * X i j p.1 + Real.cos θ * Y i j p.2))
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      (c * (M_A + M_B + 1) * Real.exp (c * (C₀ + M_d))) *
        (Real.exp ((c * M_A + 1) * ∑ a : ι₁, |p.1 a|) *
          Real.exp ((c * M_B + 1) * ∑ b : ι₂, |p.2 b|))) (μ₁.prod μ₂) :=
    (hprod_int (c * M_A + 1) (c * M_B + 1)).const_mul _
  have hderiv_Φ (θ : ℝ) : HasDerivAt Φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) := by
      have h1 := hE_cont θ; have h2 := hw_cont θ; dsimp only [F', X, Y]; fun_prop
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hE_cont t).aestronglyMeasurable)
      (hE_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ by
        have hd := (Real.hasDerivAt_exp _).comp t
          ((hasDerivAt_smoothMinimax hα_pos hβ fun i j ↦
            (((Real.hasDerivAt_cos t).mul_const (X i j p.1)).fun_add
              ((Real.hasDerivAt_sin t).mul_const (Y i j p.2))).add_const (d i j)).const_mul (-c))
        convert hd using 1
        · rfl
        · dsimp only [F', E, Z]; ring)).2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hc,
      abs_of_pos (by dsimp only [E]; exact Real.exp_pos _)]
    have hsum_le : |∑ i : I, ∑ j : J, smoothMinimaxWeight α β (Z t p) i j *
          (-Real.sin t * X i j p.1 + Real.cos t * Y i j p.2)| ≤
        M_A * (∑ a : ι₁, |p.1 a|) + M_B * (∑ b : ι₂, |p.2 b|) := by
      refine (abs_sum_smoothMinimaxWeight_le α β (Z t p) _).trans ?_
      calc ∑ i : I, ∑ j : J, |-Real.sin t * X i j p.1 + Real.cos t * Y i j p.2|
          ≤ ∑ i : I, ∑ j : J, (|X i j p.1| + |Y i j p.2|) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_trig_comb_le
              (-Real.sin t) (Real.cos t) (X i j p.1) (Y i j p.2)
              (by rw [abs_neg]; exact Real.abs_sin_le_one t) (Real.abs_cos_le_one t)
        _ ≤ _ := by
            simp_rw [Finset.sum_add_distrib]
            exact add_le_add (sum_sum_abs_linear_le A p.1) (sum_sum_abs_linear_le B p.2)
    set S₁ : ℝ := ∑ a : ι₁, |p.1 a|
    set S₂ : ℝ := ∑ b : ι₂, |p.2 b|
    have hMA0 : 0 ≤ M_A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hMB0 : 0 ≤ M_B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hpoly : M_A * S₁ + M_B * S₂ ≤ (M_A + M_B + 1) * (Real.exp S₁ * Real.exp S₂) := by
      have h1 : S₁ ≤ Real.exp S₁ :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp S₁)
      have h2 : S₂ ≤ Real.exp S₂ :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp S₂)
      have h1e : 1 ≤ Real.exp S₁ := Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have h2e : 1 ≤ Real.exp S₂ := Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hS1_le : S₁ ≤ Real.exp S₁ * Real.exp S₂ :=
        h1.trans (le_mul_of_one_le_right (Real.exp_pos _).le h2e)
      have hS2_le : S₂ ≤ Real.exp S₁ * Real.exp S₂ :=
        h2.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1e)
      nlinarith
    calc c * (E t p * |∑ i : I, ∑ j : J, smoothMinimaxWeight α β (Z t p) i j *
          (-Real.sin t * X i j p.1 + Real.cos t * Y i j p.2)|)
        ≤ c * ((Real.exp (c * (C₀ + M_d)) * Real.exp ((c * M_A) * S₁) * Real.exp ((c * M_B) * S₂)) *
            ((M_A + M_B + 1) * (Real.exp S₁ * Real.exp S₂))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hE_le t p) (hsum_le.trans hpoly)
            (abs_nonneg _) ?_) hc.le
          positivity
      _ = (c * (M_A + M_B + 1) * Real.exp (c * (C₀ + M_d))) *
            (Real.exp ((c * M_A + 1) * S₁) * Real.exp ((c * M_B + 1) * S₂)) := by
          have h1 : Real.exp ((c * M_A) * S₁) * Real.exp S₁ = Real.exp ((c * M_A + 1) * S₁) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp ((c * M_B) * S₂) * Real.exp S₂ = Real.exp ((c * M_B + 1) * S₂) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← h1, ← h2]; ring
  have hderiv_Ψ (θ : ℝ) : HasDerivAt Ψ
      (Real.exp (-c ^ 2 * v * Real.sin θ ^ 2 / 2) *
        (∫ p, F' θ p ∂(μ₁.prod μ₂) - c ^ 2 * v * Real.sin θ * Real.cos θ * Φ θ)) θ := by
    have hexp_der : HasDerivAt (fun t ↦ Real.exp (-c ^ 2 * v * Real.sin t ^ 2 / 2))
        (Real.exp (-c ^ 2 * v * Real.sin θ ^ 2 / 2) *
          (-c ^ 2 * v * Real.sin θ * Real.cos θ)) θ := by
      have hs : HasDerivAt (fun t ↦ -c ^ 2 * v * Real.sin t ^ 2 / 2)
          (-c ^ 2 * v * Real.sin θ * Real.cos θ) θ := by
        convert (((Real.hasDerivAt_sin θ).pow 2).const_mul (-c ^ 2 * v)).div_const 2 using 1
        ring
      exact (Real.hasDerivAt_exp _).comp θ hs
    convert hexp_der.mul (hderiv_Φ θ) using 1; ring
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv Ψ θ := by
    rw [(hderiv_Ψ θ).deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    let rA : I → J → J → ℝ := fun i j j' ↦ ∑ a : ι₁, (A i j a - A i j' a) ^ 2
    let rB : I → J → J → ℝ := fun i j j' ↦ ∑ b : ι₂, (B i j b - B i j' b) ^ 2
    let cA : I → J → I → J → ℝ := fun i j i' j' ↦ ∑ a : ι₁, (A i j a - A i' j' a) ^ 2
    let cB : I → J → I → J → ℝ := fun i j i' j' ↦ ∑ b : ι₂, (B i j b - B i' j' b) ^ 2
    let iA : I → J → I → J → ℝ := fun i j i' j' ↦ ∑ a : ι₁, A i j a * A i' j' a
    let iB : I → J → I → J → ℝ := fun i j i' j' ↦ ∑ b : ι₂, B i j b * B i' j' b
    have hibp := gordon_slice_ibp_eq A B d θ α β c hα_pos hβ hc.le (hE_int_K θ)
    dsimp only at hibp
    have hF'eq : ∫ p, F' θ p ∂(μ₁.prod μ₂) =
        -c * ∫ p, E θ p * (Real.sin θ * Real.cos θ) *
          (((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA) -
            (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) -
            c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA)) ∂(μ₁.prod μ₂) := by
      simp only [F', integral_const_mul]; exact congrArg (-c * ·) hibp
    have hVeq : c ^ 2 * v * Real.sin θ * Real.cos θ * Φ θ =
        c * ∫ p, E θ p * (Real.sin θ * Real.cos θ) * (c * v) ∂(μ₁.prod μ₂) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    have hI_main : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        E θ p * (Real.sin θ * Real.cos θ) *
          (((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA) -
            (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) -
            c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA))) (μ₁.prod μ₂) := by
      let M_tot : ℝ := ((α + β) / 2) * ((∑ i, ∑ j, ∑ j', |rB i j j'|) +
          ∑ i, ∑ j, ∑ j', |rA i j j'|) +
        (α / 2) * ((∑ i, ∑ i', ∑ j, ∑ j', |cB i j i' j'|) +
          ∑ i, ∑ i', ∑ j, ∑ j', |cA i j i' j'|) +
        c * ((∑ i, ∑ i', ∑ j, ∑ j', |iB i j i' j'|) +
          ∑ i, ∑ i', ∑ j, ∑ j', |iA i j i' j'|)
      have hcont_main : Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          E θ p * (Real.sin θ * Real.cos θ) *
            (((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA) -
              (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) -
              c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA))) := by
        have h1 := hE_cont θ
        have h2 := continuous_rowQuadForm α β (hZ_cont θ) rB
        have h3 := continuous_rowQuadForm α β (hZ_cont θ) rA
        have h4 := continuous_crossQuadForm α β (hZ_cont θ) cB
        have h5 := continuous_crossQuadForm α β (hZ_cont θ) cA
        have h6 := continuous_crossQuadForm α β (hZ_cont θ) iB
        have h7 := continuous_crossQuadForm α β (hZ_cont θ) iA
        fun_prop
      refine ((hE_int θ).const_mul (|Real.sin θ * Real.cos θ| * M_tot)).mono'
        hcont_main.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA| ≤
          (∑ i, ∑ j, ∑ j', |rB i j j'|) + ∑ i, ∑ j, ∑ j', |rA i j j'| :=
        (abs_sub _ _).trans (add_le_add (abs_rowQuadForm_le _ _ _ _) (abs_rowQuadForm_le _ _ _ _))
      have h2 : |crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA| ≤
          (∑ i, ∑ i', ∑ j, ∑ j', |cB i j i' j'|) + ∑ i, ∑ i', ∑ j, ∑ j', |cA i j i' j'| :=
        (abs_sub _ _).trans
          (add_le_add (abs_crossQuadForm_le _ _ _ _) (abs_crossQuadForm_le _ _ _ _))
      have h3 : |crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA| ≤
          (∑ i, ∑ i', ∑ j, ∑ j', |iB i j i' j'|) + ∑ i, ∑ i', ∑ j, ∑ j', |iA i j i' j'| :=
        (abs_sub _ _).trans
          (add_le_add (abs_crossQuadForm_le _ _ _ _) (abs_crossQuadForm_le _ _ _ _))
      have hsub : |((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA) -
            (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) -
            c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA)| ≤ M_tot := by
        calc _ ≤ |((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA) -
              (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA)| +
              |c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA)| := abs_sub _ _
          _ ≤ |((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA)| +
              |(α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA)| +
              |c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA)| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = ((α + β) / 2) * |rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA| +
              (α / 2) * |crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA| +
              c * |crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA| := by
              rw [abs_mul, abs_mul, abs_mul,
                abs_of_pos (div_pos (add_pos hα_pos hβ) two_pos),
                abs_of_pos (half_pos hα_pos), abs_of_pos hc]
          _ ≤ M_tot := by dsimp only [M_tot]; gcongr
      calc E θ p * |Real.sin θ * Real.cos θ| *
            |((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA) -
              (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) -
              c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA)|
          ≤ E θ p * |Real.sin θ * Real.cos θ| * M_tot := by gcongr
        _ = _ := by ring
    have hI_V : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        E θ p * (Real.sin θ * Real.cos θ) * (c * v)) (μ₁.prod μ₂) :=
      ((hE_int θ).const_mul (Real.sin θ * Real.cos θ * (c * v))).congr
        (ae_of_all _ fun p ↦ by ring)
    have hsub : -c * (∫ p, E θ p * (Real.sin θ * Real.cos θ) *
          (((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA) -
            (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) -
            c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA)) ∂(μ₁.prod μ₂)) -
        c * (∫ p, E θ p * (Real.sin θ * Real.cos θ) * (c * v) ∂(μ₁.prod μ₂)) =
        c * ∫ p, (-(E θ p * (Real.sin θ * Real.cos θ) * (c * v)) -
          E θ p * (Real.sin θ * Real.cos θ) *
            (((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA) -
              (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) -
              c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA)))
          ∂(μ₁.prod μ₂) := by
      have hint_sub := integral_sub hI_V.neg hI_main
      simp only [Pi.neg_apply, integral_neg] at hint_sub
      rw [hint_sub]
      ring
    rw [hF'eq, hVeq, hsub]
    refine mul_nonneg hc.le (integral_nonneg fun p ↦ ?_)
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hrow_le : rowQuadForm α β (Z θ p) rB ≤ rowQuadForm α β (Z θ p) rA :=
      rowQuadForm_mono α β (Z θ p) hrow
    have hcross_pos : 0 ≤ crossQuadForm α β (Z θ p) (fun i j i' j' ↦
        ((α / 2) * cB i j i' j' + c * iB i j i' j') -
          ((α / 2) * cA i j i' j' + c * iA i j i' j') - c * v) := by
      refine crossQuadForm_nonneg α β (Z θ p) fun i i' j j' ↦ ?_
      set cb := iB i j i' j'
      set ca := iA i j i' j'
      set db := iB i j i j
      set da := iA i j i j
      set db' := iB i' j' i' j'
      set da' := iA i' j' i' j'
      have hsqB : cB i j i' j' = db + db' - 2 * cb := by
        dsimp only [cB, iB, db, db', cb]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsqA : cA i j i' j' = da + da' - 2 * ca := by
        dsimp only [cA, iA, da, da', ca]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hid : ((α / 2) * (db + db' - 2 * cb) + c * cb) -
            ((α / 2) * (da + da' - 2 * ca) + c * ca) - c * v =
          (α / 2) * (((db - da) - v) + ((db' - da') - v)) + (α - c) * (v - (cb - ca)) := by ring
      rw [hsqB, hsqA, hid]
      have hd1 : 0 ≤ (db - da) - v := sub_nonneg.mpr (by simpa [db, da, iB, iA, sq] using hdiag i j)
      have hd2 : 0 ≤ (db' - da') - v :=
        sub_nonneg.mpr (by simpa [db', da', iB, iA, sq] using hdiag i' j')
      have hc1 : 0 ≤ v - (cb - ca) := sub_nonneg.mpr (hcov i i' j j')
      have hac : 0 ≤ α - c := sub_nonneg.mpr hα
      positivity
    have hcross_eq : crossQuadForm α β (Z θ p) (fun i j i' j' ↦
          ((α / 2) * cB i j i' j' + c * iB i j i' j') -
            ((α / 2) * cA i j i' j' + c * iA i j i' j') - c * v) =
        (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) +
          c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA) - c * v := by
      rw [crossQuadForm_sub, crossQuadForm_sub, crossQuadForm_add, crossQuadForm_add,
        crossQuadForm_const_mul, crossQuadForm_const_mul, crossQuadForm_const_mul,
        crossQuadForm_const_mul, crossQuadForm_const]
      ring
    have hcomb : 0 ≤ ((α + β) / 2) * (rowQuadForm α β (Z θ p) rA - rowQuadForm α β (Z θ p) rB) +
        ((α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) +
          c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA) - c * v) :=
      add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hrow_le)) (hcross_eq ▸ hcross_pos)
    have hid2 : -(E θ p * (Real.sin θ * Real.cos θ) * (c * v)) -
          E θ p * (Real.sin θ * Real.cos θ) *
            (((α + β) / 2) * (rowQuadForm α β (Z θ p) rB - rowQuadForm α β (Z θ p) rA) -
              (α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) -
              c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA)) =
        E θ p * (Real.sin θ * Real.cos θ) *
          (((α + β) / 2) * (rowQuadForm α β (Z θ p) rA - rowQuadForm α β (Z θ p) rB) +
            ((α / 2) * (crossQuadForm α β (Z θ p) cB - crossQuadForm α β (Z θ p) cA) +
              c * (crossQuadForm α β (Z θ p) iB - crossQuadForm α β (Z θ p) iA) - c * v)) := by
      ring
    rw [hid2]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hsin hcos)) hcomb
  have hmono : MonotoneOn Ψ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_Ψ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_Ψ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have hle := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hΨ0 : Ψ 0 =
      ∫ g, Real.exp (-c * smoothMinimax α β (fun i j ↦ (∑ a : ι₁, A i j a * g a) + d i j)) ∂μ₁ := by
    dsimp only [Ψ, Φ, E, Z, X, Y]
    simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, Real.cos_zero, one_mul]
    rw [integral_prod _ (by simpa [E, Z, X, Y] using hE_int 0)]; simp [integral_const]
  have hΨpi : Ψ (Real.pi / 2) = Real.exp (-c ^ 2 * v / 2) *
      ∫ h, Real.exp (-c * smoothMinimax α β (fun i j ↦ (∑ b : ι₂, B i j b * h b) + d i j)) ∂μ₂ := by
    dsimp only [Ψ, Φ, E, Z, X, Y]
    simp only [Real.sin_pi_div_two, one_pow, mul_one, Real.cos_pi_div_two, zero_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [E, Z, X, Y] using hE_int (Real.pi / 2))]
    simp [integral_const]
  rwa [hΨ0, hΨpi] at hle

/-- **Lifted (Exponential-Moment) Gordon Minimax Comparison Theorem with Variance Gap.**
If centered Gaussian processes `X_{i,j} = ∑_a A_{i,j,a} g_a` and `Y_{i,j} = ∑_b B_{i,j,b} h_b`
satisfy `Cov(Y_{i,j}, Y_{i',j'}) - Cov(X_{i,j}, X_{i',j'}) ≤ v` everywhere,
`Var(Y_{i,j}) - Var(X_{i,j}) ≥ v` on the diagonal, and
`𝔼[(Y_{i,j} - Y_{i,j'})^2] ≤ 𝔼[(X_{i,j} - X_{i,j'})^2]` whenever `i = i'`, then for any
`c ≥ 0` and deterministic drift `d : I → J → ℝ`,
`𝔼[exp (-c min_i max_j (X_{i,j} + d_{i,j}))] ≤`
`exp (-c² v / 2) 𝔼[exp (-c min_i max_j (Y_{i,j} + d_{i,j}))]`. -/
theorem integral_exp_neg_inf'_sup'_le_mul_exp_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (d : I → J → ℝ) (v c : ℝ) (hc : 0 ≤ c)
    (hcov : ∀ i i' : I, ∀ j j' : J,
      (∑ b : ι₂, B i j b * B i' j' b) - (∑ a : ι₁, A i j a * A i' j' a) ≤ v)
    (hdiag : ∀ i : I, ∀ j : J,
      v ≤ (∑ b : ι₂, B i j b ^ 2) - (∑ a : ι₁, A i j a ^ 2))
    (hrow : ∀ i : I, ∀ j j' : J,
      ∑ b : ι₂, (B i j b - B i j' b) ^ 2 ≤ ∑ a : ι₁, (A i j a - A i j' a) ^ 2) :
    ∫ g, Real.exp (-c * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      Real.exp (-c ^ 2 * v / 2) *
        ∫ h, Real.exp (-c * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + d i j))
          ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [integral_const]
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  set M_X : (ι₁ → ℝ) → ℝ := fun g ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j
  set M_Y : (ι₂ → ℝ) → ℝ := fun h ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + d i j
  have hX_int := integrable_exp_neg_inf'_sup'_pi_gaussianReal A d hc
  have hY_int := integrable_exp_neg_inf'_sup'_pi_gaussianReal B d hc
  let ε : ℕ → ℝ := fun k ↦
    (max c ((k : ℝ) + 1))⁻¹ * Real.log (Fintype.card I) +
      ((k : ℝ) + 1)⁻¹ * Real.log (Fintype.card J)
  have h_seq (k : ℕ) : ∫ g, Real.exp (-c * M_X g) ∂μ₁ ≤
      Real.exp (2 * c * ε k) * Real.exp (-c ^ 2 * v / 2) * ∫ h, Real.exp (-c * M_Y h) ∂μ₂ := by
    set α : ℝ := max c ((k : ℝ) + 1)
    set β : ℝ := (k : ℝ) + 1
    have hα_c : c ≤ α := le_max_left _ _
    have hα_pos : 0 < α := hcpos.trans_le hα_c
    have hβ_pos : 0 < β := by positivity
    let S_X : (ι₁ → ℝ) → ℝ :=
      fun g ↦ smoothMinimax α β (fun i j ↦ (∑ a : ι₁, A i j a * g a) + d i j)
    let S_Y : (ι₂ → ℝ) → ℝ :=
      fun h ↦ smoothMinimax α β (fun i j ↦ (∑ b : ι₂, B i j b * h b) + d i j)
    have hSX_int : Integrable (fun g ↦ Real.exp (-c * S_X g)) μ₁ := by
      refine (hX_int.const_mul (Real.exp (c * ε k))).mono'
        (continuous_exp.comp (continuous_const.mul
          (continuous_smoothMinimax α β fun i j ↦ by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have herr := (abs_le.mp (abs_smoothMinimax_sub_inf'_sup'_le hα_pos hβ_pos
        (fun i j ↦ (∑ a : ι₁, A i j a * g a) + d i j))).1
      change -ε k ≤ S_X g - M_X g at herr
      nlinarith
    have h1 : ∫ g, Real.exp (-c * M_X g) ∂μ₁ ≤
        Real.exp (c * ε k) * ∫ g, Real.exp (-c * S_X g) ∂μ₁ := by
      rw [← integral_const_mul]
      refine integral_mono hX_int (hSX_int.const_mul _) fun g ↦ ?_
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have herr := (abs_le.mp (abs_smoothMinimax_sub_inf'_sup'_le hα_pos hβ_pos
        (fun i j ↦ (∑ a : ι₁, A i j a * g a) + d i j))).2
      change S_X g - M_X g ≤ ε k at herr
      nlinarith
    have h2 : ∫ h, Real.exp (-c * S_Y h) ∂μ₂ ≤
        Real.exp (c * ε k) * ∫ h, Real.exp (-c * M_Y h) ∂μ₂ := by
      rw [← integral_const_mul]
      have hSY_int : Integrable (fun h ↦ Real.exp (-c * S_Y h)) μ₂ := by
        refine (hY_int.const_mul (Real.exp (c * ε k))).mono'
          (continuous_exp.comp (continuous_const.mul
            (continuous_smoothMinimax α β fun i j ↦ by fun_prop))).aestronglyMeasurable
          (ae_of_all _ fun h ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have herr := (abs_le.mp (abs_smoothMinimax_sub_inf'_sup'_le hα_pos hβ_pos
          (fun i j ↦ (∑ b : ι₂, B i j b * h b) + d i j))).1
        change -ε k ≤ S_Y h - M_Y h at herr
        nlinarith
      refine integral_mono hSY_int (hY_int.const_mul _) fun h ↦ ?_
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have herr := (abs_le.mp (abs_smoothMinimax_sub_inf'_sup'_le hα_pos hβ_pos
        (fun i j ↦ (∑ b : ι₂, B i j b * h b) + d i j))).1
      change -ε k ≤ S_Y h - M_Y h at herr
      nlinarith
    have hsm := integral_exp_neg_smoothMinimax_le_of_gordon
      A B d v c hcpos hα_c hβ_pos hcov hdiag hrow
    have hexp2 : Real.exp (c * ε k) * (Real.exp (-c ^ 2 * v / 2) * Real.exp (c * ε k)) =
        Real.exp (2 * c * ε k) * Real.exp (-c ^ 2 * v / 2) := by
      calc Real.exp (c * ε k) * (Real.exp (-c ^ 2 * v / 2) * Real.exp (c * ε k))
          = (Real.exp (c * ε k) * Real.exp (c * ε k)) * Real.exp (-c ^ 2 * v / 2) := by ring
        _ = Real.exp (2 * c * ε k) * Real.exp (-c ^ 2 * v / 2) := by
            rw [← Real.exp_add]; congr 2; ring
    calc ∫ g, Real.exp (-c * M_X g) ∂μ₁
        ≤ Real.exp (c * ε k) * ∫ g, Real.exp (-c * S_X g) ∂μ₁ := h1
      _ ≤ Real.exp (c * ε k) * (Real.exp (-c ^ 2 * v / 2) * ∫ h, Real.exp (-c * S_Y h) ∂μ₂) :=
          mul_le_mul_of_nonneg_left hsm (Real.exp_pos _).le
      _ ≤ Real.exp (c * ε k) * (Real.exp (-c ^ 2 * v / 2) *
            (Real.exp (c * ε k) * ∫ h, Real.exp (-c * M_Y h) ∂μ₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = (Real.exp (c * ε k) * (Real.exp (-c ^ 2 * v / 2) * Real.exp (c * ε k))) *
            ∫ h, Real.exp (-c * M_Y h) ∂μ₂ := by ring
      _ = _ := by rw [hexp2]
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (max c ((k : ℝ) + 1))⁻¹ * Real.log (Fintype.card I))
        Filter.atTop (nhds (0 * Real.log (Fintype.card I))) := by
      refine Filter.Tendsto.mul_const _ (tendsto_inv_atTop_zero.comp ?_)
      exact Filter.tendsto_atTop_mono (fun k ↦ le_max_right c ((k : ℝ) + 1))
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * Real.log (Fintype.card J))
        Filter.atTop (nhds (0 * Real.log (Fintype.card J))) :=
      Filter.Tendsto.mul_const _ (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [ε] using h1.add h2
  have hrhs_tend : Filter.Tendsto (fun k : ℕ ↦
      Real.exp (2 * c * ε k) * Real.exp (-c ^ 2 * v / 2) * ∫ h, Real.exp (-c * M_Y h) ∂μ₂)
      Filter.atTop (nhds (Real.exp (-c ^ 2 * v / 2) * ∫ h, Real.exp (-c * M_Y h) ∂μ₂)) := by
    have hexp : Filter.Tendsto (fun k : ℕ ↦ Real.exp (2 * c * ε k))
        Filter.atTop (nhds (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp (by simpa using hε_tend.const_mul (2 * c))
    simpa only [Real.exp_zero, one_mul] using
      (hexp.mul_const (Real.exp (-c ^ 2 * v / 2))).mul_const (∫ h, Real.exp (-c * M_Y h) ∂μ₂)
  exact ge_of_tendsto hrhs_tend (Filter.Eventually.of_forall h_seq)

/-- **Variance-Matched Lifted Gordon Minimax Comparison Theorem.**
When `Var(X_{i,j}) = Var(Y_{i,j})` for all `(i, j)` in addition to the standard Gordon increment
inequalities, for every `c ≥ 0`,
`𝔼[exp (-c min_i max_j (X_{i,j} + d_{i,j}))] ≤ 𝔼[exp (-c min_i max_j (Y_{i,j} + d_{i,j}))]`. -/
theorem integral_exp_neg_inf'_sup'_le_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (d : I → J → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hvar : ∀ i : I, ∀ j : J, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hcross : ∀ i i' : I, ∀ j j' : J,
      ∑ a : ι₁, (A i j a - A i' j' a) ^ 2 ≤ ∑ b : ι₂, (B i j b - B i' j' b) ^ 2)
    (hrow : ∀ i : I, ∀ j j' : J,
      ∑ b : ι₂, (B i j b - B i j' b) ^ 2 ≤ ∑ a : ι₁, (A i j a - A i j' a) ^ 2) :
    ∫ g, Real.exp (-c * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, Real.exp (-c * (Finset.univ.inf' Finset.univ_nonempty fun i ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + d i j))
          ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  have hcov (i i' : I) (j j' : J) :
      (∑ b : ι₂, B i j b * B i' j' b) - (∑ a : ι₁, A i j a * A i' j' a) ≤ 0 := by
    have hcr := hcross i i' j j'
    have hsqB : ∑ b : ι₂, (B i j b - B i' j' b) ^ 2 =
        (∑ b : ι₂, B i j b ^ 2) + (∑ b : ι₂, B i' j' b ^ 2) -
          2 * ∑ b : ι₂, B i j b * B i' j' b := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hmul : ∑ x : ι₂, 2 * B i j x * B i' j' x = 2 * ∑ x : ι₂, B i j x * B i' j' x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul]; ring
    have hsqA : ∑ a : ι₁, (A i j a - A i' j' a) ^ 2 =
        (∑ a : ι₁, A i j a ^ 2) + (∑ a : ι₁, A i' j' a ^ 2) -
          2 * ∑ a : ι₁, A i j a * A i' j' a := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hmul : ∑ x : ι₁, 2 * A i j x * A i' j' x = 2 * ∑ x : ι₁, A i j x * A i' j' x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul]; ring
    linarith [hvar i j, hvar i' j']
  have hdiag (i : I) (j : J) : (0 : ℝ) ≤ (∑ b : ι₂, B i j b ^ 2) - (∑ a : ι₁, A i j a ^ 2) := by
    rw [hvar i j, sub_self]
  simpa using integral_exp_neg_inf'_sup'_le_mul_exp_pi_gaussianReal A B d 0 c hc hcov hdiag hrow

/-- **1 × 1 Sharpness Witness (Expectation).**
For a `1 × 1` index set, `𝔼[min_{i : Fin 1} max_{j : Fin 1} (∑ k, a k g k + d)] = d`. -/
theorem integral_inf'_sup'_singleton_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (d : ℝ) :
    ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ (∑ k : ι, a k * g k) + d)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = d := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hsimp : (fun g : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ (∑ k : ι, a k * g k) + d) =
      fun g ↦ (∑ k : ι, a k * g k) + d := by
    ext g; simp
  rw [hsimp]
  have hid_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (integrable_abs_gaussianReal 0 1).mono' continuous_id.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs])
  have hterm (k : ι) : Integrable (fun g : ι → ℝ ↦ a k * g k) μ :=
    (((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).integrable_comp
      hid_int.aestronglyMeasurable).mpr hid_int).const_mul (a k)
  have hsum_int : Integrable (fun g : ι → ℝ ↦ ∑ k : ι, a k * g k) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ hterm k
  rw [integral_add hsum_int (integrable_const d), integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun k _ ↦ hterm k]
  have hzero : ∑ k : ι, ∫ g : ι → ℝ, a k * g k ∂μ = 0 := Finset.sum_eq_zero fun k _ ↦ by
    have hev : ∫ g : ι → ℝ, g k ∂μ = ∫ y : ℝ, y ∂gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).hasLaw.integral_comp
        continuous_id.aestronglyMeasurable
    rw [integral_const_mul, hev, integral_id_gaussianReal, mul_zero]
  rw [hzero, zero_add]

/-- **1 × 1 Sharpness Witness (Exponential Moment Variance Gap).**
For a `1 × 1` index set,
`𝔼[exp (-c (∑ k, a k g k + d))] = exp (-c d + c² (∑ k, a k²) / 2)`,
matching the exact variance-gap exponent in `integral_exp_neg_inf'_sup'_le_mul_exp_pi_gaussianReal`.
-/
theorem integral_exp_neg_inf'_sup'_singleton_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (d c : ℝ) :
    ∫ g, Real.exp (-c * (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ (∑ k : ι, a k * g k) + d))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      Real.exp (-c * d + c ^ 2 * (∑ k : ι, a k ^ 2) / 2) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hprod_fn :
      (fun g : ι → ℝ ↦ Real.exp (-c * (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ (∑ k : ι, a k * g k) + d))) =
      fun g ↦ Real.exp (-c * d) * ∏ k : ι, Real.exp ((-c * a k) * g k) := by
    ext g
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton,
      Finset.sup'_singleton, mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum]
    rw [mul_comm (Real.exp (-c * d))]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 1; ring
  rw [hprod_fn, integral_const_mul,
    integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ gaussianReal 0 1)
      (fun k (t : ℝ) ↦ Real.exp ((-c * a k) * t))]
  have hgauss (r : ℝ) : ∫ t : ℝ, Real.exp (r * t) ∂gaussianReal 0 1 = Real.exp (r ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) r
  simp_rw [hgauss, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hsq : ∑ k : ι, (-c * a k) ^ 2 / 2 = c ^ 2 * (∑ k : ι, a k ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq]

private lemma inf'_prod_bool_eq_min_zero {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun p : I × Bool ↦ if p.2 then f p.1 else 0) =
      min 0 (Finset.univ.inf' Finset.univ_nonempty f) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · obtain ⟨i₀⟩ := ‹Nonempty I›
      exact (Finset.inf'_le (fun p : I × Bool ↦ if p.2 then f p.1 else 0)
        (Finset.mem_univ (i₀, false))).trans_eq rfl
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      exact (Finset.inf'_le (fun p : I × Bool ↦ if p.2 then f p.1 else 0)
        (Finset.mem_univ (i, true))).trans_eq rfl
  · refine Finset.le_inf' _ _ fun p _ ↦ ?_
    rcases p with ⟨i, _ | _⟩
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_univ i))

private lemma min_zero_sub_eq_neg_max_zero_sub (m lam : ℝ) :
    min 0 (m - lam) = -max 0 (lam - m) := by
  rcases le_total m lam with h | h
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring

private lemma inf'_sup'_prod_bool_eq {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) (d : I → J → ℝ)
    (lam : ℝ) (x : ι → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun p : I × Bool ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (∑ a : ι, (if p.2 then C p.1 j a else 0) * x a) +
          (if p.2 then d p.1 j - lam else 0)) =
    -max 0 (lam - (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * x a) + d i j)) := by
  have hsup (p : I × Bool) :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (∑ a : ι, (if p.2 then C p.1 j a else 0) * x a) +
          (if p.2 then d p.1 j - lam else 0)) =
      if p.2 then (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (∑ a : ι, C p.1 j a * x a) + d p.1 j) - lam else 0 := by
    rcases p with ⟨i, _ | _⟩
    · simp
    · simp only [↓reduceIte]
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · linarith [Finset.le_sup' (fun j' ↦ (∑ a : ι, C i j' a * x a) + d i j')
          (Finset.mem_univ j)]
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j' ↦ (∑ a : ι, C i j' a * x a) + d i j')
        rw [hj₀]
        exact (Finset.le_sup' (fun j ↦ (∑ a : ι, C i j a * x a) + (d i j - lam))
          (Finset.mem_univ j₀)).trans_eq' (by ring)
  simp_rw [hsup]
  rw [inf'_prod_bool_eq_min_zero (fun i : I ↦
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * x a) + d i j) - lam)]
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * x a) + d i j) - lam) =
      (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (∑ a : ι, C i j a * x a) + d i j) - lam := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (∑ a : ι, C i j a * x a) + d i j)
      rw [hi₀]
      exact Finset.inf'_le (fun i : I ↦ (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (∑ a : ι, C i j a * x a) + d i j) - lam) (Finset.mem_univ i₀)
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      linarith [Finset.inf'_le (fun i' : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (∑ a : ι, C i' j a * x a) + d i' j) (Finset.mem_univ i)]
  rw [hinf, min_zero_sub_eq_neg_max_zero_sub]

/-- **Gordon Lower-Tail Expectation Comparison.**
Under Gordon's minimax increment inequalities together with `Var(X_{i,j}) ≤ Var(Y_{i,j})`,
for every threshold `lam : ℝ`,
`𝔼[max 0 (lam - min_i max_j (X_{i,j} + d_{i,j}))] ≤`
`𝔼[max 0 (lam - min_i max_j (Y_{i,j} + d_{i,j}))]`. -/
theorem integral_max_zero_sub_inf'_sup'_le_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (d : I → J → ℝ) (lam : ℝ)
    (hdiag : ∀ i : I, ∀ j : J, ∑ a : ι₁, A i j a ^ 2 ≤ ∑ b : ι₂, B i j b ^ 2)
    (hcross : ∀ i i' : I, ∀ j j' : J,
      ∑ a : ι₁, (A i j a - A i' j' a) ^ 2 ≤ ∑ b : ι₂, (B i j b - B i' j' b) ^ 2)
    (hrow : ∀ i : I, ∀ j j' : J,
      ∑ b : ι₂, (B i j b - B i j' b) ^ 2 ≤ ∑ a : ι₁, (A i j a - A i j' a) ^ 2) :
    ∫ g, max 0 (lam - (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, max 0 (lam - (Finset.univ.inf' Finset.univ_nonempty fun i ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + d i j))
          ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  let A' : (I × Bool) → J → ι₁ → ℝ := fun p j a ↦ if p.2 then A p.1 j a else 0
  let B' : (I × Bool) → J → ι₂ → ℝ := fun p j b ↦ if p.2 then B p.1 j b else 0
  let d' : (I × Bool) → J → ℝ := fun p j ↦ if p.2 then d p.1 j - lam else 0
  have hcross' : ∀ p p' : I × Bool, ∀ j j' : J,
      ∑ a : ι₁, (A' p j a - A' p' j' a) ^ 2 ≤ ∑ b : ι₂, (B' p j b - B' p' j' b) ^ 2 := by
    rintro ⟨i, b₁⟩ ⟨i', b₂⟩ j j'
    rcases b₁ with _ | _ <;> rcases b₂ with _ | _
    · simp [A', B']
    · simp [A', B', hdiag i' j']
    · simp [A', B', hdiag i j]
    · simp [A', B', hcross i i' j j']
  have hrow' : ∀ p : I × Bool, ∀ j j' : J,
      ∑ b : ι₂, (B' p j b - B' p j' b) ^ 2 ≤ ∑ a : ι₁, (A' p j a - A' p j' a) ^ 2 := by
    rintro ⟨i, b₁⟩ j j'
    rcases b₁ with _ | _
    · simp [A', B']
    · simp [A', B', hrow i j j']
  have hcmp := integral_inf'_sup'_le_pi_gaussianReal A' B' d' hcross' hrow'
  have hrewA (g : ι₁ → ℝ) := inf'_sup'_prod_bool_eq A d lam g
  have hrewB (h : ι₂ → ℝ) := inf'_sup'_prod_bool_eq B d lam h
  simp only [A', B', d'] at hcmp
  simp_rw [hrewA, hrewB, integral_neg] at hcmp
  linarith

/-- **Gordon Lower-Tail Probability Comparison.**
Under Gordon's minimax increment inequalities together with `Var(X_{i,j}) ≤ Var(Y_{i,j})`,
for any `lam : ℝ` and `0 < ε`,
`ℙ(min_i max_j (X_{i,j} + d_{i,j}) ≤ lam - ε) ≤`
`ε⁻¹ * 𝔼[max 0 (lam - min_i max_j (Y_{i,j} + d_{i,j}))]`. -/
theorem measureReal_inf'_sup'_le_sub_le_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (d : I → J → ℝ) (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdiag : ∀ i : I, ∀ j : J, ∑ a : ι₁, A i j a ^ 2 ≤ ∑ b : ι₂, B i j b ^ 2)
    (hcross : ∀ i i' : I, ∀ j j' : J,
      ∑ a : ι₁, (A i j a - A i' j' a) ^ 2 ≤ ∑ b : ι₂, (B i j b - B i' j' b) ^ 2)
    (hrow : ∀ i : I, ∀ j j' : J,
      ∑ b : ι₂, (B i j b - B i j' b) ^ 2 ≤ ∑ a : ι₁, (A i j a - A i j' a) ^ 2) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j) ≤
          lam - ε} ≤
      ε⁻¹ * ∫ h, max 0 (lam - (Finset.univ.inf' Finset.univ_nonempty fun i ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + d i j))
          ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set M_X : (ι₁ → ℝ) → ℝ := fun g ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + d i j
  have hX_cont : Continuous M_X :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  have h_int : Integrable (fun g ↦ max 0 (lam - M_X g)) μ₁ :=
    (integrable_const (0 : ℝ)).sup ((integrable_const lam).sub
      (integrable_inf'_sup'_linear_pi_gaussianReal A d))
  have hsub : {g | M_X g ≤ lam - ε} ⊆ {g | ε ≤ max 0 (lam - M_X g)} := by
    intro g hg; simp only [Set.mem_ofPred_eq, le_max_iff] at hg ⊢; exact Or.inr (by linarith)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ le_max_left _ _)
    h_int ε
  have hcomp := integral_max_zero_sub_inf'_sup'_le_pi_gaussianReal A B d lam hdiag hcross hrow
  rw [le_inv_mul_iff₀ hε]
  calc ε * μ₁.real {g | M_X g ≤ lam - ε}
      ≤ ε * μ₁.real {g | ε ≤ max 0 (lam - M_X g)} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε.le
    _ ≤ ∫ g, max 0 (lam - M_X g) ∂μ₁ := hmarkov
    _ ≤ _ := hcomp

end FiniteGordonMinimax

end ProbabilityTheory
