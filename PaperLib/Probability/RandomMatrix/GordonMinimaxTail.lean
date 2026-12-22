module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gordon's Probabilistic Minimax Gaussian Comparison Theorem

Probabilistic minimax comparison inequalities for centered Gaussian processes with additive
deterministic drift, proved under standard Lean axioms via Kahane's smooth interpolation method
and multivariate Gaussian integration by parts.

Given centered Gaussian fields `X_{i, j} = ∑_a A_{i, j, a} g_a` and
`Y_{i, j} = ∑_b B_{i, j, b} h_b` driven by independent standard normal coordinates with equal
pointwise variances, larger within-row covariances for `Y` (`j₁ ≠ j₂`), and larger across-row
covariances for `X` (`i₁ ≠ i₂`), the minimax functional `inf_i sup_j (Y_{i, j} + c_{i, j})` is
stochastically dominated in upper tail by `inf_i sup_j (X_{i, j} + c_{i, j})`. Both finite-index
formulations (strict and non-strict thresholds) and separable topological index formulations (in
`EReal` and, under samplewise lower boundedness, in `ℝ`) are established, together with a
non-degenerate `2 × 2` witness and a variance-mismatch counterexample demonstrating sharpness of
the equal-variance hypothesis.

## Main declarations

* `ProbabilityTheory.measureReal_inf_sup_gt_le_pi_gaussianReal`
* `ProbabilityTheory.measureReal_inf_sup_ge_le_pi_gaussianReal`
* `ProbabilityTheory.measureReal_iInf_iSup_gt_le_pi_gaussianReal`
* `ProbabilityTheory.measureReal_iInf_iSup_real_gt_le_pi_gaussianReal`
* `ProbabilityTheory.gordon_minimax_two_by_two_witness`
* `ProbabilityTheory.exists_variance_mismatch_violates_gordon_minimax`

## References

* Mihailo Stojnic, *Capacity of the treelike sign perceptrons neural networks with one hidden
  layer – RDT based upper bounds*, arXiv:2312.08244 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory ProbabilityTheory

/-! ### 1. Smooth cutoff approximation of the finite minimax indicator -/

private noncomputable def gordonStep (k : ℕ) (u : ℝ) : ℝ :=
  Real.smoothTransition (((k : ℝ) + 1) * u)

private lemma one_sub_gordonStep_mem_Icc (k : ℕ) (u : ℝ) :
    0 ≤ 1 - gordonStep k u ∧ 1 - gordonStep k u ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self 1 (Real.smoothTransition.nonneg _)⟩

private lemma deriv_gordonStep_eq (k : ℕ) (u : ℝ) :
    deriv (gordonStep k) u =
      deriv Real.smoothTransition (((k : ℝ) + 1) * u) * ((k : ℝ) + 1) := by
  have hlin := ((hasDerivAt_id' u).const_mul ((k : ℝ) + 1)).smoothTransition.deriv
  change deriv (fun y ↦ Real.smoothTransition (((k : ℝ) + 1) * y)) u = _
  rw [hlin, mul_one]

private lemma deriv_gordonStep_nonneg (k : ℕ) (u : ℝ) : 0 ≤ deriv (gordonStep k) u :=
  (show Monotone (gordonStep k) from fun _ _ hab ↦
    Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left hab (by positivity))).deriv_nonneg

private lemma contDiff_deriv_gordonStep (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (gordonStep k)) :=
  (contDiff_infty_iff_deriv.mp
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).2

@[local fun_prop]
private lemma continuous_gordonStep (k : ℕ) : Continuous (gordonStep k) :=
  Real.smoothTransition.continuous.comp (by fun_prop)

@[local fun_prop]
private lemma continuous_deriv_gordonStep (k : ℕ) : Continuous (deriv (gordonStep k)) :=
  (contDiff_deriv_gordonStep k).continuous

private lemma hasDerivAt_deriv_gordonStep (k : ℕ) (u : ℝ) :
    HasDerivAt (deriv (gordonStep k)) (deriv (deriv (gordonStep k)) u) u :=
  ((contDiff_deriv_gordonStep k).differentiable (by simp)).differentiableAt.hasDerivAt

@[local fun_prop]
private lemma continuous_deriv_deriv_gordonStep (k : ℕ) :
    Continuous (deriv (deriv (gordonStep k))) :=
  (contDiff_infty_iff_deriv.mp (contDiff_deriv_gordonStep k)).2.continuous

private lemma exists_abs_deriv_gordonStep_le (k : ℕ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ u, |deriv (gordonStep k) u| ≤ M₁) ∧ (∀ u, |deriv (deriv (gordonStep k)) u| ≤ M₂) := by
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨L₂, hL₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  set s : ℝ := (k : ℝ) + 1
  have hs : 0 ≤ s := by positivity
  have hL₁_nn : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  have hL₂_nn : 0 ≤ L₂ := (norm_nonneg _).trans (hL₂ 0)
  have hd2 (u : ℝ) : deriv (deriv (gordonStep k)) u =
      deriv (deriv Real.smoothTransition) (s * u) * s * s := by
    have hd1 : Differentiable ℝ (deriv Real.smoothTransition) :=
      (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2.differentiable (by simp)
    have hcomp := (((hd1 (s * u)).hasDerivAt).comp u ((hasDerivAt_id' u).const_mul s)).mul_const s
    have hcomp' : deriv (fun x ↦ deriv Real.smoothTransition (s * x) * s) u =
        deriv (deriv Real.smoothTransition) (s * u) * (s * 1) * s := hcomp.deriv
    have heq : (fun x ↦ deriv Real.smoothTransition (s * x) * s) = deriv (gordonStep k) :=
      funext fun x ↦ (deriv_gordonStep_eq k x).symm
    rw [← heq, hcomp']; ring
  refine ⟨L₁ * s, L₂ * s * s, by positivity, by positivity, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [deriv_gordonStep_eq, abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hL₁ (s * u)) hs
  · rw [hd2 u, abs_mul, abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hL₂ (s * u)) hs) hs

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t₀ : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t) (∑ i ∈ s, (∏ j ∈ s.erase i, f j t₀) * f' i) t₀ := by
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const t₀ (1 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    refine ((hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a)]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

private lemma prod_mem_Icc_zero_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 :=
  ⟨Finset.prod_nonneg fun i hi ↦ (hf i hi).1,
    Finset.prod_le_one₀ (fun i hi ↦ (hf i hi).1) fun i hi ↦ (hf i hi).2⟩

private lemma abs_unit_mul_le {a b M : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : |b| ≤ M) : |a * b| ≤ M := by
  rw [abs_mul, abs_of_nonneg ha.1]; exact (mul_le_of_le_one_left (abs_nonneg b) ha.2).trans hb

@[local fun_prop]
private lemma continuous_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

@[local fun_prop]
private lemma continuous_finset_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def gordonRowProd {I J : Type*} [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i : I) (z : I → J → ℝ) : ℝ :=
  ∏ j : J, (1 - gordonStep k (z i j + c i j - t))

private noncomputable def gordonSmooth {I J : Type*} [Fintype I] [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (z : I → J → ℝ) : ℝ :=
  ∏ i : I, (1 - gordonRowProd k c t i z)

private lemma one_sub_gordonRowProd_mem_Icc {I J : Type*} [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i : I) (z : I → J → ℝ) :
    0 ≤ 1 - gordonRowProd k c t i z ∧ 1 - gordonRowProd k c t i z ≤ 1 := by
  have h := prod_mem_Icc_zero_one Finset.univ fun j _ ↦
    one_sub_gordonStep_mem_Icc k (z i j + c i j - t)
  exact ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩

private lemma gordonSmooth_mem_Icc {I J : Type*} [Fintype I] [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (z : I → J → ℝ) :
    0 ≤ gordonSmooth k c t z ∧ gordonSmooth k c t z ≤ 1 :=
  prod_mem_Icc_zero_one Finset.univ fun i _ ↦ one_sub_gordonRowProd_mem_Icc k c t i z

private lemma continuous_gordonSmooth {I J : Type*} [Fintype I] [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) : Continuous fun z ↦ gordonSmooth k c t z := by
  dsimp only [gordonSmooth, gordonRowProd]; fun_prop

private noncomputable def gordonOuterSub {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (z : I → J → ℝ) : ℝ :=
  ∏ i ∈ Finset.univ.erase i₁, (1 - gordonRowProd k c t i z)

private noncomputable def gordonInnerSub {I J : Type*} [DecidableEq J] [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (j₁ : J) (z : I → J → ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase j₁, (1 - gordonStep k (z i₁ j + c i₁ j - t))

private lemma gordonOuterSub_mem_Icc {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (z : I → J → ℝ) :
    0 ≤ gordonOuterSub k c t i₁ z ∧ gordonOuterSub k c t i₁ z ≤ 1 :=
  prod_mem_Icc_zero_one _ fun i _ ↦ one_sub_gordonRowProd_mem_Icc k c t i z

private lemma gordonInnerSub_mem_Icc {I J : Type*} [DecidableEq J] [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (j₁ : J) (z : I → J → ℝ) :
    0 ≤ gordonInnerSub k c t i₁ j₁ z ∧ gordonInnerSub k c t i₁ j₁ z ≤ 1 :=
  prod_mem_Icc_zero_one _ fun j _ ↦ one_sub_gordonStep_mem_Icc k (z i₁ j + c i₁ j - t)

private lemma hasDerivAt_one_sub_gordonStep_path {I J : Type*} (k : ℕ) (c : I → J → ℝ) (t : ℝ)
    (i : I) (j : J) {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s₀ : ℝ}
    (hz : HasDerivAt (fun s ↦ z s i j) (z' i j) s₀) :
    HasDerivAt (fun s ↦ 1 - gordonStep k (z s i j + c i j - t))
      (-(deriv (gordonStep k) (z s₀ i j + c i j - t) * z' i j)) s₀ := by
  have hlin := (((hz.add_const (c i j)).sub_const t).const_mul ((k : ℝ) + 1)).smoothTransition
  have heq : deriv Real.smoothTransition (((k : ℝ) + 1) * (z s₀ i j + c i j - t)) *
      (((k : ℝ) + 1) * z' i j) = deriv (gordonStep k) (z s₀ i j + c i j - t) * z' i j := by
    rw [deriv_gordonStep_eq, mul_assoc]
  exact (heq ▸ hlin).const_sub 1

private lemma hasDerivAt_one_sub_gordonRowProd {I J : Type*} [DecidableEq J] [Fintype J]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i : I) {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s₀ : ℝ}
    (hz : ∀ j, HasDerivAt (fun s ↦ z s i j) (z' i j) s₀) :
    HasDerivAt (fun s ↦ 1 - gordonRowProd k c t i (z s))
      (∑ j : J, gordonInnerSub k c t i j (z s₀) *
        deriv (gordonStep k) (z s₀ i j + c i j - t) * z' i j) s₀ := by
  refine ((hasDerivAt_finset_prod Finset.univ fun j _ ↦
    hasDerivAt_one_sub_gordonStep_path k c t i j (hz j)).const_sub 1).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [gordonInnerSub]; ring

section Grid

variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

private noncomputable def gordonPartial
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (j₁ : J) (z : I → J → ℝ) : ℝ :=
  gordonOuterSub k c t i₁ z *
    (gordonInnerSub k c t i₁ j₁ z * deriv (gordonStep k) (z i₁ j₁ + c i₁ j₁ - t))

private noncomputable def gordonHessDiff (k : ℕ) (c : I → J → ℝ) (t : ℝ)
    (i₁ : I) (j₁ : J) (i₂ : I) (j₂ : J) (z : I → J → ℝ) : ℝ :=
  (∏ i ∈ (Finset.univ.erase i₁).erase i₂, (1 - gordonRowProd k c t i z)) *
    (gordonInnerSub k c t i₁ j₁ z * (gordonInnerSub k c t i₂ j₂ z *
      (deriv (gordonStep k) (z i₁ j₁ + c i₁ j₁ - t) *
        deriv (gordonStep k) (z i₂ j₂ + c i₂ j₂ - t))))

private noncomputable def gordonHessSame
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (j₁ j₂ : J) (z : I → J → ℝ) : ℝ :=
  gordonOuterSub k c t i₁ z *
    ((∏ j ∈ (Finset.univ.erase j₁).erase j₂, (1 - gordonStep k (z i₁ j + c i₁ j - t))) *
      (deriv (gordonStep k) (z i₁ j₁ + c i₁ j₁ - t) *
        deriv (gordonStep k) (z i₁ j₂ + c i₁ j₂ - t)))

private noncomputable def gordonHessDiag
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (j₁ : J) (z : I → J → ℝ) : ℝ :=
  gordonOuterSub k c t i₁ z *
    (gordonInnerSub k c t i₁ j₁ z * deriv (deriv (gordonStep k)) (z i₁ j₁ + c i₁ j₁ - t))

private noncomputable def gordonDirDeriv (k : ℕ) (c : I → J → ℝ) (t : ℝ)
    (i₁ : I) (j₁ : J) (v : I → J → ℝ) (z : I → J → ℝ) : ℝ :=
  (∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : J, gordonHessDiff k c t i₁ j₁ i₂ j₂ z * v i₂ j₂) -
    (∑ j₂ ∈ Finset.univ.erase j₁, gordonHessSame k c t i₁ j₁ j₂ z * v i₁ j₂) +
    gordonHessDiag k c t i₁ j₁ z * v i₁ j₁

private lemma gordonHessDiff_nonneg (k : ℕ) (c : I → J → ℝ) (t : ℝ)
    (i₁ : I) (j₁ : J) (i₂ : I) (j₂ : J) (z : I → J → ℝ) :
    0 ≤ gordonHessDiff k c t i₁ j₁ i₂ j₂ z :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ (one_sub_gordonRowProd_mem_Icc k c t i z).1)
    (mul_nonneg (gordonInnerSub_mem_Icc k c t i₁ j₁ z).1
      (mul_nonneg (gordonInnerSub_mem_Icc k c t i₂ j₂ z).1
        (mul_nonneg (deriv_gordonStep_nonneg k _) (deriv_gordonStep_nonneg k _))))

private lemma gordonHessSame_nonneg
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (j₁ j₂ : J) (z : I → J → ℝ) :
    0 ≤ gordonHessSame k c t i₁ j₁ j₂ z :=
  mul_nonneg (gordonOuterSub_mem_Icc k c t i₁ z).1
    (mul_nonneg (Finset.prod_nonneg fun j _ ↦
        (one_sub_gordonStep_mem_Icc k (z i₁ j + c i₁ j - t)).1)
      (mul_nonneg (deriv_gordonStep_nonneg k _) (deriv_gordonStep_nonneg k _)))

private lemma abs_gordonPartial_le (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (j₁ : J)
    {M₁ : ℝ} (hM₁ : ∀ u, |deriv (gordonStep k) u| ≤ M₁) (z : I → J → ℝ) :
    |gordonPartial k c t i₁ j₁ z| ≤ M₁ :=
  abs_unit_mul_le (gordonOuterSub_mem_Icc k c t i₁ z)
    (abs_unit_mul_le (gordonInnerSub_mem_Icc k c t i₁ j₁ z) (hM₁ _))

private lemma continuous_gordonPartial (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (j₁ : J) :
    Continuous fun z ↦ gordonPartial k c t i₁ j₁ z := by
  dsimp only [gordonPartial, gordonOuterSub, gordonInnerSub, gordonRowProd]; fun_prop

private lemma continuous_and_bdd_gordonDirDeriv (k : ℕ) (c : I → J → ℝ) (t : ℝ)
    (i₁ : I) (j₁ : J) (v : I → J → ℝ) :
    Continuous (fun z ↦ gordonDirDeriv k c t i₁ j₁ v z) ∧
      ∃ B : ℝ, ∀ z, |gordonDirDeriv k c t i₁ j₁ v z| ≤ B := by
  obtain ⟨M₁, M₂, _, _, hM₁, hM₂⟩ := exists_abs_deriv_gordonStep_le k
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  refine ⟨by
    dsimp only [gordonDirDeriv, gordonHessDiff, gordonHessSame, gordonHessDiag,
      gordonOuterSub, gordonInnerSub, gordonRowProd]; fun_prop,
    ⟨(∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : J, M₁ * M₁ * |v i₂ j₂|) +
      (∑ j₂ ∈ Finset.univ.erase j₁, M₁ * M₁ * |v i₁ j₂|) + M₂ * |v i₁ j₁|, fun z ↦ ?_⟩⟩
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₂ _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ _ ↦ ?_)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact abs_unit_mul_le
      (prod_mem_Icc_zero_one _ fun i _ ↦ one_sub_gordonRowProd_mem_Icc k c t i z)
      (abs_unit_mul_le (gordonInnerSub_mem_Icc k c t i₁ j₁ z)
        (abs_unit_mul_le (gordonInnerSub_mem_Icc k c t i₂ j₂ z)
          ((abs_mul _ _).trans_le (mul_le_mul (hM₁ _) (hM₁ _) (abs_nonneg _) hM₁_nn))))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ _ ↦ ?_)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact abs_unit_mul_le (gordonOuterSub_mem_Icc k c t i₁ z)
      (abs_unit_mul_le (prod_mem_Icc_zero_one _ fun j _ ↦
          one_sub_gordonStep_mem_Icc k (z i₁ j + c i₁ j - t))
        ((abs_mul _ _).trans_le (mul_le_mul (hM₁ _) (hM₁ _) (abs_nonneg _) hM₁_nn)))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_unit_mul_le (gordonOuterSub_mem_Icc k c t i₁ z)
        (abs_unit_mul_le (gordonInnerSub_mem_Icc k c t i₁ j₁ z) (hM₂ _))) (abs_nonneg _)

private lemma hasDerivAt_gordonSmooth (k : ℕ) (c : I → J → ℝ) (t : ℝ)
    {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s₀ : ℝ}
    (hz : ∀ i j, HasDerivAt (fun s ↦ z s i j) (z' i j) s₀) :
    HasDerivAt (fun s ↦ gordonSmooth k c t (z s))
      (∑ i₁ : I, ∑ j₁ : J, gordonPartial k c t i₁ j₁ (z s₀) * z' i₁ j₁) s₀ := by
  refine (hasDerivAt_finset_prod Finset.univ fun i _ ↦
    hasDerivAt_one_sub_gordonRowProd k c t i (hz i)).congr_deriv ?_
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j₁ _ ↦ by dsimp only [gordonPartial, gordonOuterSub]; ring

private lemma hasDerivAt_gordonPartial (k : ℕ) (c : I → J → ℝ) (t : ℝ) (i₁ : I) (j₁ : J)
    {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s₀ : ℝ}
    (hz : ∀ i j, HasDerivAt (fun s ↦ z s i j) (z' i j) s₀) :
    HasDerivAt (fun s ↦ gordonPartial k c t i₁ j₁ (z s))
      (gordonDirDeriv k c t i₁ j₁ z' (z s₀)) s₀ := by
  have houter := hasDerivAt_finset_prod (Finset.univ.erase i₁) fun i₂ _ ↦
    hasDerivAt_one_sub_gordonRowProd k c t i₂ (hz i₂)
  have hinner := hasDerivAt_finset_prod (Finset.univ.erase j₁) fun j₂ _ ↦
    hasDerivAt_one_sub_gordonStep_path k c t i₁ j₂ (hz i₁ j₂)
  have hder := (hasDerivAt_deriv_gordonStep k (z s₀ i₁ j₁ + c i₁ j₁ - t)).comp s₀
    (((hz i₁ j₁).add_const (c i₁ j₁)).sub_const t)
  refine (houter.mul (hinner.mul hder)).congr_deriv ?_
  have h1 : (∑ i₂ ∈ Finset.univ.erase i₁,
        (∏ i ∈ (Finset.univ.erase i₁).erase i₂, (1 - gordonRowProd k c t i (z s₀))) *
          ∑ j₂ : J, gordonInnerSub k c t i₂ j₂ (z s₀) *
            deriv (gordonStep k) (z s₀ i₂ j₂ + c i₂ j₂ - t) * z' i₂ j₂) *
      (gordonInnerSub k c t i₁ j₁ (z s₀) * deriv (gordonStep k) (z s₀ i₁ j₁ + c i₁ j₁ - t)) =
      ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : J,
        gordonHessDiff k c t i₁ j₁ i₂ j₂ (z s₀) * z' i₂ j₂ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by dsimp only [gordonHessDiff]; ring
  have h2 : gordonOuterSub k c t i₁ (z s₀) *
      ((∑ j₂ ∈ Finset.univ.erase j₁,
        (∏ j ∈ (Finset.univ.erase j₁).erase j₂, (1 - gordonStep k (z s₀ i₁ j + c i₁ j - t))) *
          (-(deriv (gordonStep k) (z s₀ i₁ j₂ + c i₁ j₂ - t) * z' i₁ j₂))) *
        deriv (gordonStep k) (z s₀ i₁ j₁ + c i₁ j₁ - t)) =
      -(∑ j₂ ∈ Finset.univ.erase j₁, gordonHessSame k c t i₁ j₁ j₂ (z s₀) * z' i₁ j₂) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by dsimp only [gordonHessSame]; ring
  have h3 : gordonOuterSub k c t i₁ (z s₀) *
      (gordonInnerSub k c t i₁ j₁ (z s₀) *
        (deriv (deriv (gordonStep k)) (z s₀ i₁ j₁ + c i₁ j₁ - t) * z' i₁ j₁)) =
      gordonHessDiag k c t i₁ j₁ (z s₀) * z' i₁ j₁ := by dsimp only [gordonHessDiag]; ring
  dsimp only [Pi.mul_apply, Function.comp_apply, gordonDirDeriv, gordonOuterSub,
    gordonInnerSub] at h1 h2 h3 ⊢
  rw [mul_add, h1, h2, h3]; ring

/-! ### 2. Kahane–Gordon Gaussian interpolation -/

private noncomputable def gordonQuadTerm {ι : Type*} [Fintype ι]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (C : I → J → ι → ℝ) (z : I → J → ℝ) : ℝ :=
  ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, C i₁ j₁ a * gordonDirDeriv k c t i₁ j₁ (fun i j ↦ C i j a) z

private lemma gordonQuadTerm_eq {ι : Type*} [Fintype ι]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (C : I → J → ι → ℝ) (z : I → J → ℝ) :
    gordonQuadTerm k c t C z = ∑ i₁ : I, ∑ j₁ : J,
      ((∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : J,
          gordonHessDiff k c t i₁ j₁ i₂ j₂ z * ∑ a : ι, C i₁ j₁ a * C i₂ j₂ a) -
        (∑ j₂ ∈ Finset.univ.erase j₁,
          gordonHessSame k c t i₁ j₁ j₂ z * ∑ a : ι, C i₁ j₁ a * C i₁ j₂ a) +
        gordonHessDiag k c t i₁ j₁ z * ∑ a : ι, C i₁ j₁ a * C i₁ j₁ a) := by
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have hterm (a : ι) : C i₁ j₁ a * gordonDirDeriv k c t i₁ j₁ (fun i j ↦ C i j a) z =
      (∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : J,
        gordonHessDiff k c t i₁ j₁ i₂ j₂ z * (C i₁ j₁ a * C i₂ j₂ a)) -
      (∑ j₂ ∈ Finset.univ.erase j₁,
        gordonHessSame k c t i₁ j₁ j₂ z * (C i₁ j₁ a * C i₁ j₂ a)) +
      gordonHessDiag k c t i₁ j₁ z * (C i₁ j₁ a * C i₁ j₁ a) := by
    dsimp only [gordonDirDeriv]; rw [mul_add, mul_sub]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) (by ring)
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
    · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) (Finset.mul_sum _ _ _).symm
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j₂ _ ↦ (Finset.mul_sum _ _ _).symm
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j₂ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma integrable_gordonQuadTerm_comp {α ι : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [Fintype ι] {ν : Measure α} [IsFiniteMeasure ν]
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (C : I → J → ι → ℝ) (r : ℝ)
    {Z : α → I → J → ℝ} (hZ : Continuous Z) :
    Integrable (fun x ↦ r * gordonQuadTerm k c t C (Z x)) ν := by
  have hb (i₁ : I) (j₁ : J) (a : ι) :=
    continuous_and_bdd_gordonDirDeriv k c t i₁ j₁ (fun i j ↦ C i j a)
  choose B hB using fun i₁ j₁ a ↦ (hb i₁ j₁ a).2
  have hcont : Continuous (fun x ↦ r * gordonQuadTerm k c t C (Z x)) :=
    continuous_const.mul <| continuous_finset_sum Finset.univ fun i₁ _ ↦
      continuous_finset_sum Finset.univ fun j₁ _ ↦ continuous_finset_sum Finset.univ fun a _ ↦
        continuous_const.mul (((hb i₁ j₁ a).1).comp hZ)
  refine (integrable_const (|r| * ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, |C i₁ j₁ a| * B i₁ j₁ a)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun i₁ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun j₁ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun a _ ↦ ?_) (abs_nonneg r)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB i₁ j₁ a (Z x)) (abs_nonneg _)

private lemma integrable_weighted_gordonPartial {α ι : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [Fintype ι] {ν : Measure α}
    (k : ℕ) (c : I → J → ℝ) (t : ℝ) (C : I → J → ι → ℝ) {φ : ι → α → ℝ}
    (hφ_cont : ∀ a, Continuous (φ a)) (hφ_int : ∀ a, Integrable (fun x ↦ |φ a x|) ν)
    {Z : α → I → J → ℝ} (hZ : Continuous Z) :
    Integrable (fun x ↦ ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι,
      C i₁ j₁ a * (φ a x * gordonPartial k c t i₁ j₁ (Z x))) ν := by
  obtain ⟨M₁, _, _, _, hM₁, _⟩ := exists_abs_deriv_gordonStep_le k
  refine integrable_finsetSum Finset.univ fun i₁ _ ↦ integrable_finsetSum Finset.univ fun j₁ _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ ?_
  refine (((hφ_int a).const_mul M₁).mono'
    ((hφ_cont a).mul ((continuous_gordonPartial k c t i₁ j₁).comp hZ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)).const_mul _
  dsimp only [Pi.mul_apply, Function.comp_apply]; rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
  exact mul_le_mul_of_nonneg_left (abs_gordonPartial_le k c t i₁ j₁ hM₁ (Z x)) (abs_nonneg _)

end Grid

private lemma integral_sum_univ₃ {α ι₁ ι₂ ι₃ : Type*} [MeasurableSpace α]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] {μ : Measure α} {f : ι₁ → ι₂ → ι₃ → α → ℝ}
    (hf : ∀ i j k, Integrable (f i j k) μ) :
    ∫ x, (∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, f i j k x) ∂μ =
      ∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, ∫ x, f i j k x ∂μ := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hf i j k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hf i j k]
  exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hf i j k

private lemma integrable_abs_eval_pi_gaussian {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussian {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, v a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussian a).const_mul |v a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma integral_gordon_ibp_factor {I J ι : Type*} [DecidableEq I] [DecidableEq J]
    [Fintype I] [Fintype J] [Fintype ι] (k : ℕ) (c : I → J → ℝ) (t : ℝ)
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → J → ℝ := fun g i j ↦ s * (∑ a : ι, C i j a * g a) + y i j
    ∫ g, (∑ i₁ : I, ∑ j₁ : J, ∑ a : ι,
        C i₁ j₁ a * (g a * gordonPartial k c t i₁ j₁ (Z g))) ∂μ =
      ∫ g, s * gordonQuadTerm k c t C (Z g) ∂μ := by
  classical
  intro μ Z
  obtain ⟨M₁, _, _, _, hM₁, _⟩ := exists_abs_deriv_gordonStep_le k
  have hZ_cont : Continuous Z := by dsimp [Z]; fun_prop
  have hb (i₁ : I) (j₁ : J) (a : ι) :=
    continuous_and_bdd_gordonDirDeriv k c t i₁ j₁ (fun i j ↦ C i j a)
  choose B hB using fun i₁ j₁ a ↦ (hb i₁ j₁ a).2
  let dF (i₁ : I) (j₁ : J) (a : ι) (g : ι → ℝ) : ℝ :=
    s * gordonDirDeriv k c t i₁ j₁ (fun i j ↦ C i j a) (Z g)
  have hdF_cont (i₁ : I) (j₁ : J) (a : ι) : Continuous (dF i₁ j₁ a) :=
    continuous_const.mul (((hb i₁ j₁ a).1).comp hZ_cont)
  have hdF_bdd (i₁ : I) (j₁ : J) (a : ι) (g : ι → ℝ) : |dF i₁ j₁ a g| ≤ |s| * B i₁ j₁ a := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB i₁ j₁ a (Z g)) (abs_nonneg s)
  have hfib (i₁ : I) (j₁ : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i₁ j₁ a * (g a * gordonPartial k c t i₁ j₁ (Z g))) μ :=
    (((integrable_abs_eval_pi_gaussian a).const_mul M₁).mono'
      ((continuous_apply a).mul
        ((continuous_gordonPartial k c t i₁ j₁).comp hZ_cont)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (abs_gordonPartial_le k c t i₁ j₁ hM₁ (Z g))
          (abs_nonneg _))).const_mul _
  have hdF_int (i₁ : I) (j₁ : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i₁ j₁ a * dF i₁ j₁ a g) μ :=
    ((integrable_const (|s| * B i₁ j₁ a)).mono' (hdF_cont i₁ j₁ a).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs]; exact hdF_bdd i₁ j₁ a g)).const_mul _
  have hIBP (i₁ : I) (j₁ : J) (a : ι) :
      ∫ g, g a * gordonPartial k c t i₁ j₁ (Z g) ∂μ = ∫ g, dF i₁ j₁ a g ∂μ := by
    refine TauCeti.Probability.integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      ((continuous_gordonPartial k c t i₁ j₁).comp hZ_cont) (hdF_cont i₁ j₁ a)
      (fun g ↦ abs_gordonPartial_le k c t i₁ j₁ hM₁ (Z g)) (hdF_bdd i₁ j₁ a) fun g u₀ ↦ ?_
    have hZ_der (i : I) (j : J) :
        HasDerivAt (fun u ↦ Z (Function.update g a u) i j) (s * C i j a) u₀ := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C i j a' * Function.update g a u a' =
          C i j a * u + ∑ a' ∈ Finset.univ.erase a, C i j a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      simp_rw [Z, hdecomp]
      exact (((mul_one (C i j a) ▸ (hasDerivAt_id' u₀).const_mul (C i j a)).add_const _).const_mul
        s).add_const (y i j)
    refine (hasDerivAt_gordonPartial k c t i₁ j₁ hZ_der).congr_deriv ?_
    dsimp only [dF, gordonDirDeriv]; rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) (by ring)
    · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
    · exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [integral_sum_univ₃ hfib]
  calc ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, ∫ g, C i₁ j₁ a * (g a * gordonPartial k c t i₁ j₁ (Z g)) ∂μ
      = ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, ∫ g, C i₁ j₁ a * dF i₁ j₁ a g ∂μ :=
        Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
          Finset.sum_congr rfl fun a _ ↦ by
            rw [integral_const_mul, hIBP i₁ j₁ a, ← integral_const_mul]
    _ = ∫ g, (∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, C i₁ j₁ a * dF i₁ j₁ a g) ∂μ :=
        (integral_sum_univ₃ hdF_int).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
        dsimp only [gordonQuadTerm, dF]; simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
          Finset.sum_congr rfl fun a _ ↦ by ring)

private lemma integral_gordonSmooth_le {I J ι₁ ι₂ : Type*} [Fintype I] [Fintype J]
    [Fintype ι₁] [Fintype ι₂] (k : ℕ) (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (c : I → J → ℝ) (t : ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, (A i j a) ^ 2 = ∑ b : ι₂, (B i j b) ^ 2)
    (hcov_same : ∀ i j₁ j₂, j₁ ≠ j₂ →
      ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcov_diff : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a) :
    ∫ h, gordonSmooth k c t (fun i j ↦ ∑ b : ι₂, B i j b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, gordonSmooth k c t (fun i j ↦ ∑ a : ι₁, A i j a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  classical
  obtain ⟨M₁, _, hM₁_nn, _, hM₁, _⟩ := exists_abs_deriv_gordonStep_le k
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → J → (ι₁ → ℝ) → ℝ := fun i j g ↦ ∑ a : ι₁, A i j a * g a
  let Y : I → J → (ι₂ → ℝ) → ℝ := fun i j h ↦ ∑ b : ι₂, B i j b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ :=
    fun θ p i j ↦ Real.cos θ * X i j p.1 + Real.sin θ * Y i j p.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, gordonSmooth k c t (Z θ p) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) : Continuous (Z θ) := by dsimp [Z, X, Y]; fun_prop
  have hF_int (θ : ℝ) : Integrable (fun p ↦ gordonSmooth k c t (Z θ p)) (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono'
      ((continuous_gordonSmooth k c t).comp (hZ_cont θ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gordonSmooth_mem_Icc k c t (Z θ p)).1]
        exact (gordonSmooth_mem_Icc k c t (Z θ p)).2)
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, ∑ j : J, M₁ * (|X i j p.1| + |Y i j p.2|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (((integrable_abs_linear_pi_gaussian (A i j)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gaussian (B i j)).comp_snd (μ := μ₁))).const_mul M₁
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i₁ : I, ∑ j₁ : J, gordonPartial k c t i₁ j₁ (Z θ p) *
      (-Real.sin θ * X i₁ j₁ p.1 + Real.cos θ * Y i₁ j₁ p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_finset_sum Finset.univ fun i₁ _ ↦ continuous_finset_sum Finset.univ fun j₁ _ ↦
        ((continuous_gordonPartial k c t i₁ j₁).comp (hZ_cont θ)).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun s ↦
        ((continuous_gordonSmooth k c t).comp (hZ_cont s)).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p s _ ↦ ?_)
      hbound_int (Filter.Eventually.of_forall fun p s _ ↦ hasDerivAt_gordonSmooth k c t fun i j ↦
        ((Real.hasDerivAt_cos s).mul_const (X i j p.1)).add
          ((Real.hasDerivAt_sin s).mul_const (Y i j p.2)))).2
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₁ _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ ↦ ?_)
    rw [abs_mul]
    have hvel : |-Real.sin s * X i₁ j₁ p.1 + Real.cos s * Y i₁ j₁ p.2| ≤
        |X i₁ j₁ p.1| + |Y i₁ j₁ p.2| := by
      calc |-Real.sin s * X i₁ j₁ p.1 + Real.cos s * Y i₁ j₁ p.2|
          ≤ |-Real.sin s| * |X i₁ j₁ p.1| + |Real.cos s| * |Y i₁ j₁ p.2| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ 1 * |X i₁ j₁ p.1| + 1 * |Y i₁ j₁ p.2| := by
            gcongr
            · rw [abs_neg]; exact Real.abs_sin_le_one s
            · exact Real.abs_cos_le_one s
        _ = |X i₁ j₁ p.1| + |Y i₁ j₁ p.2| := by ring
    exact mul_le_mul (abs_gordonPartial_le k c t i₁ j₁ hM₁ _) hvel (abs_nonneg _) hM₁_nn
  have hderiv_nonpos (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : deriv φ θ ≤ 0 := by
    rw [(hderiv_φ θ).deriv]
    have hQB := integrable_gordonQuadTerm_comp (ν := μ₁.prod μ₂) k c t B
      (Real.sin θ * Real.cos θ) (hZ_cont θ)
    have hQA := integrable_gordonQuadTerm_comp (ν := μ₁.prod μ₂) k c t A
      (Real.sin θ * Real.cos θ) (hZ_cont θ)
    have hY_sum_int := integrable_weighted_gordonPartial (ν := μ₁.prod μ₂) k c t B
      (φ := fun b p ↦ p.2 b) (fun b ↦ (continuous_apply b).comp continuous_snd)
      (fun b ↦ (integrable_abs_eval_pi_gaussian b).comp_snd (μ := μ₁)) (hZ_cont θ)
    have hX_sum_int := integrable_weighted_gordonPartial (ν := μ₁.prod μ₂) k c t A
      (φ := fun a p ↦ p.1 a) (fun a ↦ (continuous_apply a).comp continuous_fst)
      (fun a ↦ (integrable_abs_eval_pi_gaussian a).comp_fst (ν := μ₂)) (hZ_cont θ)
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        (Real.cos θ * ∑ i₁ : I, ∑ j₁ : J, ∑ b : ι₂,
          B i₁ j₁ b * (p.2 b * gordonPartial k c t i₁ j₁ (Z θ p))) -
        Real.sin θ * ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι₁,
          A i₁ j₁ a * (p.1 a * gordonPartial k c t i₁ j₁ (Z θ p)) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i₁ : I, ∑ j₁ : J, ∑ b : ι₂,
          B i₁ j₁ b * (p.2 b * gordonPartial k c t i₁ j₁ (Z θ p)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * gordonQuadTerm k c t B (Z θ p) ∂(μ₁.prod μ₂) := by
      rw [← integral_const_mul, integral_prod _ (hY_sum_int.const_mul _), integral_prod _ hQB]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only; rw [integral_const_mul]
      have hibp :=
        integral_gordon_ibp_factor k c t B (fun i j ↦ Real.cos θ * X i j g) (Real.sin θ)
      have hZeq (h : ι₂ → ℝ) :
          (fun i j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) + Real.cos θ * X i j g) =
            Z θ (g, h) := by funext i j; simp [Z, Y, add_comm]
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι₁,
          A i₁ j₁ a * (p.1 a * gordonPartial k c t i₁ j₁ (Z θ p)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * gordonQuadTerm k c t A (Z θ p) ∂(μ₁.prod μ₂) := by
      rw [← integral_const_mul, integral_prod_symm _ (hX_sum_int.const_mul _),
        integral_prod_symm _ hQA]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
      dsimp only; rw [integral_const_mul]
      have hibp :=
        integral_gordon_ibp_factor k c t A (fun i j ↦ Real.sin θ * Y i j h) (Real.cos θ)
      have hZeq (g : ι₁ → ℝ) :
          (fun i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) + Real.sin θ * Y i j h) =
            Z θ (g, h) := rfl
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part, ← integral_sub hQB hQA]
    refine integral_nonpos fun p ↦ ?_
    change Real.sin θ * Real.cos θ * gordonQuadTerm k c t B (Z θ p) -
      Real.sin θ * Real.cos θ * gordonQuadTerm k c t A (Z θ p) ≤ 0
    rw [← mul_sub, gordonQuadTerm_eq, gordonQuadTerm_eq, ← Finset.sum_sub_distrib]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsin hcos) (Finset.sum_nonpos fun i₁ _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonpos fun j₁ _ ↦ ?_
    have hdiag : ∑ b : ι₂, B i₁ j₁ b * B i₁ j₁ b = ∑ a : ι₁, A i₁ j₁ a * A i₁ j₁ a := by
      simpa only [sq] using (hvar i₁ j₁).symm
    rw [hdiag]
    have hdiff_le := Finset.sum_le_sum fun i₂ (hi₂ : i₂ ∈ Finset.univ.erase i₁) ↦
      Finset.sum_le_sum fun j₂ (_ : j₂ ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hcov_diff i₁ i₂ j₁ j₂ (Finset.ne_of_mem_erase hi₂).symm)
          (gordonHessDiff_nonneg k c t i₁ j₁ i₂ j₂ (Z θ p))
    have hsame_le := Finset.sum_le_sum fun j₂ (hj₂ : j₂ ∈ Finset.univ.erase j₁) ↦
      mul_le_mul_of_nonneg_left (hcov_same i₁ j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm)
        (gordonHessSame_nonneg k c t i₁ j₁ j₂ (Z θ p))
    linarith
  have hanti : AntitoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonpos θ (interior_subset hθ))
  have hle := hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, gordonSmooth k c t (fun i j ↦ X i j g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, gordonSmooth k c t (fun i j ↦ Y i j h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at hle

/-! ### 3. Finite-index Gordon probabilistic minimax theorems -/

private lemma tendsto_gordonSmooth_indicator {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (c : I → J → ℝ) (t : ℝ) (z : I → J → ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ gordonSmooth k c t z) Filter.atTop
      (nhds (Set.indicator {w : I → J → ℝ |
        t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ w i j + c i j} 1 z)) := by
  let S : Set (I → J → ℝ) := {w | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ w i j + c i j}
  change Filter.Tendsto (fun k : ℕ ↦ gordonSmooth k c t z) Filter.atTop (nhds (S.indicator 1 z))
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz, Pi.one_apply]
    have hz' : t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j + c i j := hz
    have hrow (i : I) : ∃ K : ℕ, ∀ k ≥ K, 1 - gordonRowProd k c t i z = 1 := by
      have hi := (Finset.lt_inf'_iff Finset.univ_nonempty).mp hz' i (Finset.mem_univ i)
      obtain ⟨j₀, _, hj₀⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hi
      have hδ : 0 < z i j₀ + c i j₀ - t := sub_pos.mpr hj₀
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (z i j₀ + c i j₀ - t))
      refine ⟨K, fun k hk ↦ ?_⟩
      have hge : 1 ≤ ((k : ℝ) + 1) * (z i j₀ + c i j₀ - t) := by
        have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        exact (div_le_iff₀ hδ).mp (by linarith)
      have hzero : gordonRowProd k c t i z = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) <| by
        simp [gordonStep, Real.smoothTransition.one_of_one_le hge]
      simp [hzero]
    choose K hK using hrow
    refine tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨Finset.univ.sup K, fun k hk ↦ ?_⟩)
    exact (Finset.prod_eq_one fun i _ ↦
      hK i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)).symm
  · rw [Set.indicator_of_notMem hz]
    have hz' : ¬ (t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j + c i j) := hz
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j + c i j)
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i₀ j + c i₀ j) ≤ t :=
      hi₀ ▸ le_of_not_gt hz'
    refine tendsto_const_nhds.congr fun k ↦ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    have hrow_one : gordonRowProd k c t i₀ z = 1 := Finset.prod_eq_one fun j _ ↦ by
      have hj := (Finset.le_sup' (fun j' ↦ z i₀ j' + c i₀ j') (Finset.mem_univ j)).trans hsup_le
      have hnp : ((k : ℝ) + 1) * (z i₀ j + c i₀ j - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hj)
      simp [gordonStep, Real.smoothTransition.zero_of_nonpos hnp]
    simp [hrow_one]

private lemma tendsto_integral_gordonSmooth {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) (c : I → J → ℝ) (t : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ ∫ x, gordonSmooth k c t (fun i j ↦ ∑ a : ι, C i j a * x a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1))
      Filter.atTop
      (nhds ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {x | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j})) := by
  let S : Set (ι → ℝ) := {x | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j}
  have hC_cont : Continuous fun x : ι → ℝ ↦ fun i j ↦ ∑ a : ι, C i j a * x a := by fun_prop
  have hminimax_cont : Continuous fun x : ι → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  rw [← integral_indicator_one (isOpen_lt continuous_const hminimax_cont).measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ ((continuous_gordonSmooth k c t).comp hC_cont).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gordonSmooth_mem_Icc k c t _).1]
      exact (gordonSmooth_mem_Icc k c t _).2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa [S, Set.indicator_apply] using
    tendsto_gordonSmooth_indicator c t (fun i j ↦ ∑ a : ι, C i j a * x a)

/-- **Gordon's probabilistic minimax Gaussian comparison theorem (finite index sets, strict
threshold).** For centered Gaussian fields `X_{i, j} = ∑_a A_{i, j, a} g_a` and
`Y_{i, j} = ∑_b B_{i, j, b} h_b` with equal pointwise variances, larger within-row covariances for
`Y`, and larger across-row covariances for `X`, the upper tail probability of
`inf_i sup_j (Y_{i, j} + c_{i, j})` above `t` is bounded by that of
`inf_i sup_j (X_{i, j} + c_{i, j})`. -/
theorem measureReal_inf_sup_gt_le_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (c : I → J → ℝ) (t : ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, (A i j a) ^ 2 = ∑ b : ι₂, (B i j b) ^ 2)
    (hcov_same : ∀ i j₁ j₂, j₁ ≠ j₂ →
      ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcov_diff : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a) :
    (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j} ≤
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j} :=
  le_of_tendsto_of_tendsto (tendsto_integral_gordonSmooth B c t)
    (tendsto_integral_gordonSmooth A c t)
    (Filter.Eventually.of_forall fun k ↦
      integral_gordonSmooth_le k A B c t hvar hcov_same hcov_diff)

private lemma tendsto_measureReal_inf_sup_sub_inv {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) (c : I → J → ℝ) (t : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {x | t - 1 / ((k : ℝ) + 1) < Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j})
      Filter.atTop
      (nhds ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {x | t ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j})) := by
  let ν : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let Φ : (ι → ℝ) → ℝ := fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j
  have hΦ_cont : Continuous Φ :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  let E : ℕ → Set (ι → ℝ) := fun k ↦ {x | t - 1 / ((k : ℝ) + 1) < Φ x}
  have hE_meas (k : ℕ) : NullMeasurableSet (E k) ν :=
    (isOpen_lt continuous_const hΦ_cont).measurableSet.nullMeasurableSet
  have hE_anti : Antitone E := fun k₁ k₂ hk x hx ↦ by
    have hdiv : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hx' : t - 1 / ((k₂ : ℝ) + 1) < Φ x := hx
    exact lt_of_le_of_lt (by linarith) hx'
  have hiInter : (⋂ k : ℕ, E k) = {x | t ≤ Φ x} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, E]
    refine ⟨fun hx ↦ le_of_not_gt fun hlt ↦ ?_, fun hx k ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); linarith [hx k]
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hm := tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top ν _⟩
  rw [hiInter] at hm
  simpa only [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hm

/-- **Gordon's probabilistic minimax Gaussian comparison theorem (finite index sets, closed
threshold).** Non-strict `t ≤ inf_i sup_j` counterpart of
`measureReal_inf_sup_gt_le_pi_gaussianReal`, obtained by monotone intersection over thresholds
`t - 1 / (k + 1)`. -/
theorem measureReal_inf_sup_ge_le_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (c : I → J → ℝ) (t : ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, (A i j a) ^ 2 = ∑ b : ι₂, (B i j b) ^ 2)
    (hcov_same : ∀ i j₁ j₂, j₁ ≠ j₂ →
      ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcov_diff : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a) :
    (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | t ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j} ≤
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | t ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j} :=
  le_of_tendsto_of_tendsto (tendsto_measureReal_inf_sup_sub_inv B c t)
    (tendsto_measureReal_inf_sup_sub_inv A c t)
    (Filter.Eventually.of_forall fun k ↦
      measureReal_inf_sup_gt_le_pi_gaussianReal A B c (t - 1 / ((k : ℝ) + 1))
        hvar hcov_same hcov_diff)

/-! ### 4. Separable continuous-index Gordon probabilistic minimax theorems -/

private lemma ereal_le_coe_of_forall_pos_add {x : EReal} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((a + ε : ℝ) : EReal)) : x ≤ (a : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le.mpr (EReal.coe_lt_top _))
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦
      EReal.coe_le_coe_iff.mp (h ε hε))

private lemma continuous_ciSup_compact {I J : Type*} [TopologicalSpace I]
    [TopologicalSpace J] [CompactSpace J] [Nonempty J]
    {f : I → J → ℝ} (hf : Continuous fun p : I × J ↦ f p.1 p.2) :
    Continuous fun i : I ↦ ⨆ j : J, f i j := by
  rw [continuous_iff_continuousAt]; intro i₀; rw [ContinuousAt, Metric.tendsto_nhds]
  have hbdd (i : I) : BddAbove (Set.range (f i)) :=
    (isCompact_range (hf.comp (Continuous.prodMk_right i))).bddAbove
  intro ε hε
  have hloc (j : J) : ∃ U ∈ nhds i₀, ∃ V ∈ nhds j,
      ∀ i' ∈ U, ∀ j' ∈ V, |f i' j' - f i₀ j| < ε / 3 := by
    have hcont := (Metric.tendsto_nhds.mp (hf.continuousAt (x := (i₀, j)))) (ε / 3) (by linarith)
    rw [nhds_prod_eq] at hcont
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp hcont
    exact ⟨{i' | U i'}, hU, {j' | V j'}, hV, fun i' hi' j' hj' ↦ by
      simpa [Real.dist_eq] using hUV hi' hj'⟩
  choose U hU V hV hUV using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun j ↦ interior (V j))
    (fun _ ↦ isOpen_interior) fun j _ ↦
      Set.mem_iUnion.mpr ⟨j, mem_interior_iff_mem_nhds.mpr (hV j)⟩
  filter_upwards [(Filter.biInter_finset_mem s).mpr fun j _ ↦ hU j] with i hi
  have hdiff (j' : J) : |f i j' - f i₀ j'| ≤ 2 * ε / 3 := by
    obtain ⟨j, hjs, hj'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ j'))
    have hj'V : j' ∈ V j := interior_subset hj'
    have h1 := hUV j i (Set.mem_iInter₂.mp hi j hjs) j' hj'V
    have h2 := hUV j i₀ (mem_of_mem_nhds (hU j)) j' hj'V
    linarith [abs_sub_le (f i j') (f i₀ j) (f i₀ j'), abs_sub_comm (f i₀ j) (f i₀ j')]
  have hle1 : (⨆ j' : J, f i j') ≤ (⨆ j' : J, f i₀ j') + 2 * ε / 3 :=
    ciSup_le fun j' ↦ by linarith [(abs_le.mp (hdiff j')).2, le_ciSup (hbdd i₀) j']
  have hle2 : (⨆ j' : J, f i₀ j') ≤ (⨆ j' : J, f i j') + 2 * ε / 3 :=
    ciSup_le fun j' ↦ by linarith [(abs_le.mp (hdiff j')).1, le_ciSup (hbdd i) j']
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma iSup_ereal_eq_coe_ciSup_and_dense {J : Type*} [TopologicalSpace J]
    [CompactSpace J] [Nonempty J] {eJ : ℕ → J} (heJ : DenseRange eJ)
    {g : J → ℝ} (hg : Continuous g) :
    (⨆ j : J, ((g j : ℝ) : EReal)) = ((⨆ j : J, g j : ℝ) : EReal) ∧
      (⨆ n : ℕ, ((g (eJ n) : ℝ) : EReal)) = ((⨆ j : J, g j : ℝ) : EReal) := by
  have hbdd : BddAbove (Set.range g) := (isCompact_range hg).bddAbove
  obtain ⟨j₀, _, hj₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  have hmax : ⨆ j : J, g j = g j₀ :=
    le_antisymm (ciSup_le fun j ↦ hj₀ (Set.mem_univ j)) (le_ciSup hbdd j₀)
  have h1 : (⨆ j : J, ((g j : ℝ) : EReal)) = ((⨆ j : J, g j : ℝ) : EReal) :=
    le_antisymm (iSup_le fun j ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hbdd j))
      (hmax ▸ le_iSup (fun j : J ↦ ((g j : ℝ) : EReal)) j₀)
  refine ⟨h1, le_antisymm (iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hbdd (eJ n))) ?_⟩
  rw [hmax]
  have hle : ∀ ε : ℝ, 0 < ε → ((g j₀ - ε : ℝ) : EReal) ≤ ⨆ n : ℕ, ((g (eJ n) : ℝ) : EReal) := by
    intro ε hε
    have hmem : j₀ ∈ {j : J | g j₀ - ε < g j} := sub_lt_self (g j₀) hε
    obtain ⟨n, hn⟩ := heJ.exists_mem_open (isOpen_lt continuous_const hg) ⟨j₀, hmem⟩
    exact (EReal.coe_le_coe_iff.mpr (le_of_lt hn)).trans
      (le_iSup (fun m : ℕ ↦ ((g (eJ m) : ℝ) : EReal)) n)
  cases htop : (⨆ n : ℕ, ((g (eJ n) : ℝ) : EReal)) using EReal.rec with
  | bot => exact absurd (hle 1 zero_lt_one) (by rw [htop]; exact not_le.mpr (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦ by
      have h' := hle ε hε; rw [htop, EReal.coe_le_coe_iff] at h'; linarith

private lemma iInf_iSup_ereal_eq_dense {I J : Type*} [TopologicalSpace I]
    [TopologicalSpace J] [CompactSpace J] [Nonempty J]
    {eI : ℕ → I} (heI : DenseRange eI) {eJ : ℕ → J} (heJ : DenseRange eJ)
    {f : I → J → ℝ} (hf : Continuous fun p : I × J ↦ f p.1 p.2) :
    (⨅ i : I, ⨆ j : J, ((f i j : ℝ) : EReal)) =
      ⨅ r : ℕ, ⨆ n : ℕ, ((f (eI r) (eJ n) : ℝ) : EReal) := by
  let M : I → ℝ := fun i ↦ ⨆ j : J, f i j
  have hM_cont : Continuous M := continuous_ciSup_compact hf
  have hJ1 (i : I) : (⨆ j : J, ((f i j : ℝ) : EReal)) = (M i : EReal) :=
    (iSup_ereal_eq_coe_ciSup_and_dense heJ (hf.comp (Continuous.prodMk_right i))).1
  have hJ2 (r : ℕ) : (⨆ n : ℕ, ((f (eI r) (eJ n) : ℝ) : EReal)) = (M (eI r) : EReal) :=
    (iSup_ereal_eq_coe_ciSup_and_dense heJ (hf.comp (Continuous.prodMk_right (eI r)))).2
  simp_rw [hJ1, hJ2]
  refine le_antisymm (le_iInf fun r ↦ iInf_le (fun i : I ↦ (M i : EReal)) (eI r))
    (le_iInf fun i₀ ↦ ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_)
  have hmem : i₀ ∈ {i : I | M i < M i₀ + ε} := lt_add_of_pos_right (M i₀) hε
  obtain ⟨r, hr⟩ := heI.exists_mem_open (isOpen_lt hM_cont continuous_const) ⟨i₀, hmem⟩
  exact (iInf_le (fun r' : ℕ ↦ (M (eI r') : EReal)) r).trans
    (EReal.coe_le_coe_iff.mpr (le_of_lt hr))

private def prefixImage {α : Type*} [DecidableEq α] (e : ℕ → α) (N : ℕ) : Finset α :=
  (Finset.range (N + 1)).image e

private lemma mem_prefixImage {α : Type*} [DecidableEq α] {e : ℕ → α} {N : ℕ} {x : α} :
    x ∈ prefixImage e N ↔ ∃ k < N + 1, e k = x := by simp [prefixImage]

private instance instNonemptyPrefixImage {α : Type*} [DecidableEq α] (e : ℕ → α) (N : ℕ) :
    Nonempty (prefixImage e N) :=
  ⟨⟨e 0, mem_prefixImage.mpr ⟨0, Nat.zero_lt_succ N, rfl⟩⟩⟩

private lemma tendsto_finset_gordon_L {Ω I J : Type*} [MeasurableSpace Ω] [DecidableEq I]
    [DecidableEq J] {μ : Measure Ω} [IsFiniteMeasure μ]
    (eI : ℕ → I) (eJ : ℕ → J) (F : Ω → I → J → ℝ) (t' : ℝ) (R : ℕ) :
    Filter.Tendsto
      (fun L : ℕ ↦ μ.real {x | t' < Finset.univ.inf' Finset.univ_nonempty
        fun i : prefixImage eI R ↦ Finset.univ.sup' Finset.univ_nonempty
          fun j : prefixImage eJ L ↦ F x i j})
      Filter.atTop
      (nhds (μ.real {x | ∀ r < R + 1, (t' : EReal) < ⨆ n : ℕ, (F x (eI r) (eJ n) : EReal)})) := by
  let E (L : ℕ) : Set Ω :=
    {x | t' < Finset.univ.inf' Finset.univ_nonempty fun i : prefixImage eI R ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : prefixImage eJ L ↦ F x i j}
  have hE_iff (L : ℕ) (x : Ω) :
      x ∈ E L ↔ ∀ r < R + 1, ∃ n < L + 1, t' < F x (eI r) (eJ n) := by
    simp only [E, Set.mem_ofPred_eq, Finset.lt_inf'_iff, Finset.lt_sup'_iff, Finset.mem_univ,
      true_imp_iff, true_and, Subtype.forall, Subtype.exists, mem_prefixImage]
    refine ⟨fun h r hr ↦ ?_, ?_⟩
    · obtain ⟨_, ⟨n, hn, rfl⟩, hlt⟩ := h (eI r) ⟨r, hr, rfl⟩; exact ⟨n, hn, hlt⟩
    · rintro h _ ⟨r, hr, rfl⟩
      obtain ⟨n, hn, hlt⟩ := h r hr; exact ⟨eJ n, ⟨n, hn, rfl⟩, hlt⟩
  have hmono : Monotone E := fun L₁ L₂ hL x hx ↦ by
    rw [hE_iff] at hx ⊢
    exact fun r hr ↦ by
      obtain ⟨n, hn, hlt⟩ := hx r hr
      exact ⟨n, Nat.lt_of_lt_of_le hn (Nat.add_le_add_right hL 1), hlt⟩
  have hU_eq : (⋃ L : ℕ, E L) =
      {x | ∀ r < R + 1, (t' : EReal) < ⨆ n : ℕ, (F x (eI r) (eJ n) : EReal)} := by
    ext x
    simp only [Set.mem_iUnion, hE_iff, Set.mem_ofPred_eq, lt_iSup_iff, EReal.coe_lt_coe_iff]
    refine ⟨fun ⟨L, hL⟩ r hr ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨n, _, hn⟩ := hL r hr; exact ⟨n, hn⟩
    · choose n hn using fun r : Fin (R + 1) ↦ h r r.isLt
      exact ⟨Finset.univ.sup n, fun r hr ↦ ⟨n ⟨r, hr⟩,
        Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ (Fin.mk r hr))),
        hn ⟨r, hr⟩⟩⟩
  rw [← hU_eq]
  simpa only [Measure.real, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hmono)

/-- **Gordon's probabilistic minimax Gaussian comparison theorem (separable topological index
spaces, `EReal`-valued minimax).** For separable nonempty `I`, compact separable nonempty `J`, and
continuous coefficient fields `A`, `B`, and `c` on `I × J` satisfying equal pointwise variances,
larger within-row covariances for `Y`, and larger across-row covariances for `X`, the upper tail
probability of `⨅ i, ⨆ j, (Y_{i, j} + c_{i, j})` above `t` in `EReal` is bounded by that of
`⨅ i, ⨆ j, (X_{i, j} + c_{i, j})`. -/
theorem measureReal_iInf_iSup_gt_le_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [TopologicalSpace I] [TopologicalSpace.SeparableSpace I] [Nonempty I]
    [TopologicalSpace J] [TopologicalSpace.SeparableSpace J] [CompactSpace J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (c : I → J → ℝ) (t : ℝ)
    (hA_cont : ∀ a, Continuous (fun p : I × J ↦ A p.1 p.2 a))
    (hB_cont : ∀ b, Continuous (fun p : I × J ↦ B p.1 p.2 b))
    (hc_cont : Continuous (fun p : I × J ↦ c p.1 p.2))
    (hvar : ∀ i j, ∑ a : ι₁, (A i j a) ^ 2 = ∑ b : ι₂, (B i j b) ^ 2)
    (hcov_same : ∀ i j₁ j₂, j₁ ≠ j₂ →
      ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcov_diff : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a) :
    (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | (t : EReal) < ⨅ i : I, ⨆ j : J, ((∑ b : ι₂, B i j b * h b + c i j : ℝ) : EReal)} ≤
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | (t : EReal) <
          ⨅ i : I, ⨆ j : J, ((∑ a : ι₁, A i j a * g a + c i j : ℝ) : EReal)} := by
  classical
  obtain ⟨eI, heI⟩ := TopologicalSpace.exists_dense_seq I
  obtain ⟨eJ, heJ⟩ := TopologicalSpace.exists_dense_seq J
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let FX (g : ι₁ → ℝ) (i : I) (j : J) : ℝ := ∑ a : ι₁, A i j a * g a + c i j
  let FY (h : ι₂ → ℝ) (i : I) (j : J) : ℝ := ∑ b : ι₂, B i j b * h b + c i j
  have hFX_cont (g : ι₁ → ℝ) : Continuous fun p : I × J ↦ FX g p.1 p.2 :=
    (continuous_finset_sum Finset.univ fun a _ ↦ (hA_cont a).mul continuous_const).add hc_cont
  have hFY_cont (h : ι₂ → ℝ) : Continuous fun p : I × J ↦ FY h p.1 p.2 :=
    (continuous_finset_sum Finset.univ fun b _ ↦ (hB_cont b).mul continuous_const).add hc_cont
  have hsetX : {g | (t : EReal) < ⨅ i : I, ⨆ j : J, (FX g i j : EReal)} =
      {g | (t : EReal) < ⨅ r : ℕ, ⨆ n : ℕ, (FX g (eI r) (eJ n) : EReal)} := by
    ext g; simp only [Set.mem_ofPred_eq, iInf_iSup_ereal_eq_dense heI heJ (hFX_cont g)]
  have hsetY : {h | (t : EReal) < ⨅ i : I, ⨆ j : J, (FY h i j : EReal)} =
      {h | (t : EReal) < ⨅ r : ℕ, ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal)} := by
    ext h; simp only [Set.mem_ofPred_eq, iInf_iSup_ereal_eq_dense heI heJ (hFY_cont h)]
  rw [hsetY, hsetX]
  have hstep (t' : ℝ) :
      μ₂.real {h | (t' : EReal) < ⨅ r : ℕ, ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal)} ≤
        μ₁.real {g | (t' : EReal) ≤ ⨅ r : ℕ, ⨆ n : ℕ, (FX g (eI r) (eJ n) : EReal)} := by
    have hU_le (R : ℕ) :
        μ₂.real {h | ∀ r < R + 1, (t' : EReal) < ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal)} ≤
          μ₁.real {g | ∀ r < R + 1, (t' : EReal) < ⨆ n : ℕ, (FX g (eI r) (eJ n) : EReal)} := by
      refine le_of_tendsto_of_tendsto (tendsto_finset_gordon_L eI eJ FY t' R)
        (tendsto_finset_gordon_L eI eJ FX t' R) (Filter.Eventually.of_forall fun L ↦ ?_)
      exact measureReal_inf_sup_gt_le_pi_gaussianReal
        (fun i : prefixImage eI R ↦ fun j : prefixImage eJ L ↦ A i j)
        (fun i : prefixImage eI R ↦ fun j : prefixImage eJ L ↦ B i j)
        (fun i : prefixImage eI R ↦ fun j : prefixImage eJ L ↦ c i j) t' (fun i j ↦ hvar i j)
        (fun i j₁ j₂ hj ↦ hcov_same i j₁ j₂ (Subtype.coe_ne_coe.mpr hj))
        (fun i₁ i₂ j₁ j₂ hi ↦ hcov_diff i₁ i₂ j₁ j₂ (Subtype.coe_ne_coe.mpr hi))
    let VX (R : ℕ) : Set (ι₁ → ℝ) :=
      {g | ∀ r < R + 1, (t' : EReal) ≤ ⨆ n : ℕ, (FX g (eI r) (eJ n) : EReal)}
    have hVX_meas (R : ℕ) : NullMeasurableSet (VX R) μ₁ := by
      have hVX_eq : VX R = ⋂ r : Fin (R + 1),
          {g : ι₁ → ℝ | (t' : EReal) ≤ ⨆ n : ℕ, (FX g (eI r) (eJ n) : EReal)} := by
        ext g; simp only [VX, Set.mem_ofPred_eq, Set.mem_iInter, Fin.forall_iff]
      rw [hVX_eq]
      exact (MeasurableSet.iInter fun r : Fin (R + 1) ↦ measurableSet_le measurable_const
        (.iSup fun n ↦ (by dsimp [FX]; fun_prop : Continuous _).measurable.coe_real_ereal)
        ).nullMeasurableSet
    have hVX_anti : Antitone VX := fun R₁ R₂ hR g hg r hr ↦
      hg r (Nat.lt_of_lt_of_le hr (Nat.add_le_add_right hR 1))
    have hVX_inter : (⋂ R : ℕ, VX R) =
        {g | (t' : EReal) ≤ ⨅ r : ℕ, ⨆ n : ℕ, (FX g (eI r) (eJ n) : EReal)} := by
      ext g; simp only [Set.mem_iInter, VX, Set.mem_ofPred_eq, le_iInf_iff]
      exact ⟨fun h r ↦ h r r (Nat.lt_succ_self r), fun h _ r _ ↦ h r⟩
    have htVX : Filter.Tendsto (fun R ↦ μ₁.real (VX R)) Filter.atTop
        (nhds (μ₁.real {g | (t' : EReal) ≤ ⨅ r : ℕ, ⨆ n : ℕ, (FX g (eI r) (eJ n) : EReal)})) := by
      have hm := tendsto_measure_iInter_atTop hVX_meas hVX_anti ⟨0, measure_ne_top μ₁ _⟩
      rw [hVX_inter] at hm
      simpa only [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal (measure_ne_top μ₁ _)).comp hm
    refine ge_of_tendsto htVX (Filter.Eventually.of_forall fun R ↦ ?_)
    have hsubY : {h | (t' : EReal) < ⨅ r : ℕ, ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal)} ⊆
        {h | ∀ r < R + 1, (t' : EReal) < ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal)} :=
      fun h hh r _ ↦ lt_of_lt_of_le hh (iInf_le _ r)
    have hsubX : {g | ∀ r < R + 1, (t' : EReal) < ⨆ n : ℕ, (FX g (eI r) (eJ n) : EReal)} ⊆
        VX R := fun g hg r hr ↦ le_of_lt (hg r hr)
    exact (measureReal_mono hsubY).trans ((hU_le R).trans (measureReal_mono hsubX))
  let SY (m : ℕ) : Set (ι₂ → ℝ) :=
    {h | ((t + 1 / ((m : ℝ) + 1) : ℝ) : EReal) <
      ⨅ r : ℕ, ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal)}
  have hSY_mono : Monotone SY := fun m₁ m₂ hm h hh ↦ by
    have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hh' : ((t + 1 / ((m₁ : ℝ) + 1) : ℝ) : EReal) <
        ⨅ r : ℕ, ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal) := hh
    exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith)) hh'
  have hSY_union : (⋃ m : ℕ, SY m) =
      {h | (t : EReal) < ⨅ r : ℕ, ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal)} := by
    ext h; simp only [Set.mem_iUnion, SY, Set.mem_ofPred_eq]
    refine ⟨fun ⟨m, hm⟩ ↦ lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr
      (lt_add_of_pos_right t (by positivity))) (le_of_lt hm), fun hz ↦ ?_⟩
    cases hz_eq : (⨅ r : ℕ, ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal)) using EReal.rec with
    | bot => rw [hz_eq] at hz; exact absurd hz (not_lt.mpr bot_le)
    | top => exact ⟨0, EReal.coe_lt_top _⟩
    | coe y =>
      rw [hz_eq, EReal.coe_lt_coe_iff] at hz
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      exact ⟨m, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have htSY : Filter.Tendsto (fun m ↦ μ₂.real (SY m)) Filter.atTop
      (nhds (μ₂.real {h | (t : EReal) < ⨅ r : ℕ, ⨆ n : ℕ, (FY h (eI r) (eJ n) : EReal)})) := by
    rw [← hSY_union]
    simpa only [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ₂ _)).comp (tendsto_measure_iUnion_atTop hSY_mono)
  refine le_of_tendsto htSY (Filter.Eventually.of_forall fun m ↦ ?_)
  refine (hstep (t + 1 / ((m : ℝ) + 1))).trans (measureReal_mono fun g hg ↦ ?_)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right t (by positivity))) hg

/-- **Gordon's probabilistic minimax Gaussian comparison theorem (separable topological index
spaces, `ℝ`-valued minimax).** Real-valued conditional-lattice specialization of
`measureReal_iInf_iSup_gt_le_pi_gaussianReal` when `i ↦ ⨆ j, (∑ A_{i, j, a} g_a + c_{i, j})` and
`i ↦ ⨆ j, (∑ B_{i, j, b} h_b + c_{i, j})` are samplewise bounded below on `I`. -/
theorem measureReal_iInf_iSup_real_gt_le_pi_gaussianReal
    {I J ι₁ ι₂ : Type*} [TopologicalSpace I] [TopologicalSpace.SeparableSpace I] [Nonempty I]
    [TopologicalSpace J] [TopologicalSpace.SeparableSpace J] [CompactSpace J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (c : I → J → ℝ) (t : ℝ)
    (hA_cont : ∀ a, Continuous (fun p : I × J ↦ A p.1 p.2 a))
    (hB_cont : ∀ b, Continuous (fun p : I × J ↦ B p.1 p.2 b))
    (hc_cont : Continuous (fun p : I × J ↦ c p.1 p.2))
    (hvar : ∀ i j, ∑ a : ι₁, (A i j a) ^ 2 = ∑ b : ι₂, (B i j b) ^ 2)
    (hcov_same : ∀ i j₁ j₂, j₁ ≠ j₂ →
      ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcov_diff : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a)
    (hbddX : ∀ g : ι₁ → ℝ,
      BddBelow (Set.range fun i : I ↦ ⨆ j : J, (∑ a : ι₁, A i j a * g a + c i j)))
    (hbddY : ∀ h : ι₂ → ℝ,
      BddBelow (Set.range fun i : I ↦ ⨆ j : J, (∑ b : ι₂, B i j b * h b + c i j))) :
    (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | t < ⨅ i : I, ⨆ j : J, (∑ b : ι₂, B i j b * h b + c i j)} ≤
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | t < ⨅ i : I, ⨆ j : J, (∑ a : ι₁, A i j a * g a + c i j)} := by
  obtain ⟨eJ, heJ⟩ := TopologicalSpace.exists_dense_seq J
  have hcoe_eq {f : I → J → ℝ} (hf : Continuous fun p : I × J ↦ f p.1 p.2)
      (hbdd : BddBelow (Set.range fun i : I ↦ ⨆ j : J, f i j)) :
      (⨅ i : I, ⨆ j : J, ((f i j : ℝ) : EReal)) = ((⨅ i : I, ⨆ j : J, f i j : ℝ) : EReal) := by
    let M : I → ℝ := fun i ↦ ⨆ j : J, f i j
    have hsup (i : I) : (⨆ j : J, ((f i j : ℝ) : EReal)) = (M i : EReal) :=
      (iSup_ereal_eq_coe_ciSup_and_dense heJ (hf.comp (Continuous.prodMk_right i))).1
    simp_rw [hsup]
    refine le_antisymm ?_ (le_iInf fun i ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd i))
    obtain ⟨b, hb⟩ := hbdd
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hbot : (b : EReal) ≤ ⨅ i : I, (M i : EReal) :=
      le_iInf fun i ↦ EReal.coe_le_coe_iff.mpr (hb ⟨i, rfl⟩)
    have htop : (⨅ i : I, (M i : EReal)) ≤ (M i₀ : EReal) := iInf_le _ i₀
    cases hz : (⨅ i : I, (M i : EReal)) using EReal.rec with
    | bot => rw [hz] at hbot; exact absurd hbot (not_le.mpr (EReal.bot_lt_coe b))
    | top => rw [hz] at htop; exact absurd htop (not_le.mpr (EReal.coe_lt_top _))
    | coe y =>
      exact EReal.coe_le_coe_iff.mpr (le_ciInf fun i ↦
        EReal.coe_le_coe_iff.mp (hz ▸ iInf_le (fun i' : I ↦ (M i' : EReal)) i))
  have hsetX : {g : ι₁ → ℝ | t < ⨅ i : I, ⨆ j : J, (∑ a : ι₁, A i j a * g a + c i j)} =
      {g | (t : EReal) < ⨅ i : I, ⨆ j : J, ((∑ a : ι₁, A i j a * g a + c i j : ℝ) : EReal)} := by
    ext g
    have hf : Continuous fun p : I × J ↦ ∑ a : ι₁, A p.1 p.2 a * g a + c p.1 p.2 :=
      (continuous_finset_sum Finset.univ fun a _ ↦ (hA_cont a).mul continuous_const).add hc_cont
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcoe_eq hf (hbddX g), EReal.coe_lt_coe_iff]
  have hsetY : {h : ι₂ → ℝ | t < ⨅ i : I, ⨆ j : J, (∑ b : ι₂, B i j b * h b + c i j)} =
      {h | (t : EReal) < ⨅ i : I, ⨆ j : J, ((∑ b : ι₂, B i j b * h b + c i j : ℝ) : EReal)} := by
    ext h
    have hf : Continuous fun p : I × J ↦ ∑ b : ι₂, B p.1 p.2 b * h b + c p.1 p.2 :=
      (continuous_finset_sum Finset.univ fun b _ ↦ (hB_cont b).mul continuous_const).add hc_cont
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcoe_eq hf (hbddY h), EReal.coe_lt_coe_iff]
  rw [hsetY, hsetX]
  exact measureReal_iInf_iSup_gt_le_pi_gaussianReal A B c t
    hA_cont hB_cont hc_cont hvar hcov_same hcov_diff

/-! ### 5. Non-vacuity and equal-variance sharpness witnesses -/

/-- **Non-vacuity witness on `Fin 2 × Fin 2` with strict covariance separation.** Constructs two
`2 × 2` centered Gaussian fields with independent matrix entries plus row-shared versus
column-shared standard normal components, verifying all hypotheses of
`measureReal_inf_sup_gt_le_pi_gaussianReal` with strictly positive within-row and across-row
covariance gaps and concluding the minimax tail comparison for every drift `c` and level `t`. -/
theorem gordon_minimax_two_by_two_witness :
    ∃ (A B : Fin 2 → Fin 2 → (Fin 2 × Fin 2) ⊕ Fin 2 → ℝ),
      (∀ i j, ∑ a, (A i j a) ^ 2 = 2 ∧ ∑ a, (A i j a) ^ 2 = ∑ b, (B i j b) ^ 2) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → ∑ a, A i j₁ a * A i j₂ a < ∑ b, B i j₁ b * B i j₂ b) ∧
      (∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → ∑ b, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a, A i₁ j₁ a * A i₂ j₂ a) ∧
      (∃ i₁ i₂ j, i₁ ≠ i₂ ∧ ∑ b, B i₁ j b * B i₂ j b < ∑ a, A i₁ j a * A i₂ j a) ∧
      ∀ (c : Fin 2 → Fin 2 → ℝ) (t : ℝ),
        (Measure.pi fun _ : (Fin 2 × Fin 2) ⊕ Fin 2 ↦ gaussianReal 0 1).real
            {h | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
              Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b, B i j b * h b + c i j} ≤
          (Measure.pi fun _ : (Fin 2 × Fin 2) ⊕ Fin 2 ↦ gaussianReal 0 1).real
            {g | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
              Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a, A i j a * g a + c i j} := by
  let A : Fin 2 → Fin 2 → (Fin 2 × Fin 2) ⊕ Fin 2 → ℝ := fun i j q ↦
    match q with
    | Sum.inl p => if p = (i, j) then 1 else 0
    | Sum.inr s => if s = j then 1 else 0
  let B : Fin 2 → Fin 2 → (Fin 2 × Fin 2) ⊕ Fin 2 → ℝ := fun i j q ↦
    match q with
    | Sum.inl p => if p = (i, j) then 1 else 0
    | Sum.inr r => if r = i then 1 else 0
  have hvarA (i j : Fin 2) : ∑ a, (A i j a) ^ 2 = 2 := by
    fin_cases i <;> fin_cases j <;> simp [A, Fintype.sum_sum_type] <;> norm_num
  have hvarB (i j : Fin 2) : ∑ b, (B i j b) ^ 2 = 2 := by
    fin_cases i <;> fin_cases j <;> simp [B, Fintype.sum_sum_type] <;> norm_num
  have hsame (i j₁ j₂ : Fin 2) (hj : j₁ ≠ j₂) :
      ∑ a, A i j₁ a * A i j₂ a < ∑ b, B i j₁ b * B i j₂ b := by
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
      (try exact absurd rfl hj) <;> simp [A, B, Fintype.sum_sum_type]
  have hdiff (i₁ i₂ j₁ j₂ : Fin 2) (hi : i₁ ≠ i₂) :
      ∑ b, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a, A i₁ j₁ a * A i₂ j₂ a := by
    fin_cases i₁ <;> fin_cases i₂ <;> (try exact absurd rfl hi) <;>
      fin_cases j₁ <;> fin_cases j₂ <;> simp [A, B, Fintype.sum_sum_type]
  refine ⟨A, B, fun i j ↦ ⟨hvarA i j, (hvarA i j).trans (hvarB i j).symm⟩, hsame, hdiff,
    ⟨0, 1, 0, by decide, ?_⟩, fun c t ↦ measureReal_inf_sup_gt_le_pi_gaussianReal A B c t
      (fun i j ↦ (hvarA i j).trans (hvarB i j).symm)
      (fun i j₁ j₂ hj ↦ (hsame i j₁ j₂ hj).le) hdiff⟩
  simp [A, B, Fintype.sum_sum_type]

/-- **Sharpness of the equal-variance hypothesis.** When the equal-variance condition `hvar` in
`measureReal_inf_sup_gt_le_pi_gaussianReal` is omitted, the minimax tail inequality can fail even
when both off-diagonal covariance hypotheses hold. -/
theorem exists_variance_mismatch_violates_gordon_minimax :
    ∃ (A B : Fin 1 → Fin 1 → Fin 1 → ℝ) (c : Fin 1 → Fin 1 → ℝ) (t : ℝ),
      (∀ i j₁ j₂, j₁ ≠ j₂ → ∑ a, A i j₁ a * A i j₂ a ≤ ∑ b, B i j₁ b * B i j₂ b) ∧
      (∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → ∑ b, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a, A i₁ j₁ a * A i₂ j₂ a) ∧
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real
          {g | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a, A i j a * g a + c i j} <
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real
          {h | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b, B i j b * h b + c i j} := by
  refine ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ 1, fun _ _ ↦ 0, 0,
    fun _ j₁ j₂ hj ↦ absurd (Subsingleton.elim j₁ j₂) hj,
    fun i₁ i₂ _ _ hi ↦ absurd (Subsingleton.elim i₁ i₂) hi, ?_⟩
  have hLHS : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real
      {g : Fin 1 → ℝ | (0 : ℝ) < Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ ∑ a : Fin 1, (0 : ℝ) * g a + 0} =
      0 := by
    have hempty : {g : Fin 1 → ℝ | (0 : ℝ) < Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ ∑ a : Fin 1, (0 : ℝ) * g a + 0} =
        ∅ := by ext g; simp
    rw [hempty, measureReal_empty]
  have hRHS_eq : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real
      {h : Fin 1 → ℝ | (0 : ℝ) < Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ ∑ b : Fin 1, (1 : ℝ) * h b + 0} =
      (gaussianReal 0 1).real (Set.Ioi 0) := by
    have hset : {h : Fin 1 → ℝ | (0 : ℝ) < Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ ∑ b : Fin 1, (1 : ℝ) * h b + 0} =
        (fun h : Fin 1 → ℝ ↦ h 0) ⁻¹' Set.Ioi 0 := by ext h; simp
    have hmp := (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
    have hval : gaussianReal 0 1 (Set.Ioi 0) =
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)
          ((fun h : Fin 1 → ℝ ↦ h 0) ⁻¹' Set.Ioi 0) :=
      calc gaussianReal 0 1 (Set.Ioi 0)
          = ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (Function.eval 0)) (Set.Ioi 0) :=
            congrArg (· (Set.Ioi 0)) hmp.symm
        _ = (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)
              ((fun h : Fin 1 → ℝ ↦ h 0) ⁻¹' Set.Ioi 0) :=
            Measure.map_apply (continuous_apply 0).measurable measurableSet_Ioi
    rw [hset, Measure.real, Measure.real, hval]
  rw [hLHS, hRHS_eq]
  by_contra hle
  have hIoi0 : gaussianReal 0 1 (Set.Ioi 0) = 0 :=
    (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp
      (le_antisymm (not_lt.mp hle) measureReal_nonneg)
  have hmap_neg : (gaussianReal (0 : ℝ) (1 : NNReal)).map ((-1 : ℝ) * ·) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal)) (-1 : ℝ)
  have hIio0 : gaussianReal 0 1 (Set.Iio 0) = 0 := by
    have hpre : ((-1 : ℝ) * ·) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by ext x; simp
    rw [← hmap_neg,
      Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ (-1 : ℝ) * x) measurableSet_Iio,
      hpre, hIoi0]
  have hae : (fun x : ℝ ↦ |x|) =ᶠ[ae (gaussianReal 0 1)] fun _ ↦ (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x : ℝ | ¬ |x| = 0} = Set.Iio 0 ∪ Set.Ioi 0 := by
      ext x
      simp only [Set.mem_ofPred_eq, abs_eq_zero, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      exact ne_iff_lt_or_gt
    exact hsub ▸ measure_union_null hIio0 hIoi0
  have hint0 : ∫ x : ℝ, |x| ∂gaussianReal 0 1 = 0 := by
    rw [integral_congr_ae hae, integral_zero]
  have hint_pos : 0 < ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
    rw [TauCeti.Probability.integral_abs_gaussianReal]
    exact Real.sqrt_pos.mpr (by positivity)
  linarith

end ProbabilityTheory
