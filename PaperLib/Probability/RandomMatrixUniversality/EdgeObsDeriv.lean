module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeGreenDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Higher Derivatives and Sharp Bounds for Smooth Edge Observables

Builds the product/composition calculus (`m ≤ 5`) for `edgeSmoothObs` and its coordinate partial
derivative `edgeObsPartial`:

* `ProbabilityTheory.edgeObsPartial` and the trigonometric path derivative
  `ProbabilityTheory.hasDerivAt_edgeSmoothObs_trig`.
* Explicit Leibniz product rules (`m ≤ 5`), Faà di Bruno chain rules (`m ≤ 5`), and
  inductive product scaling / small-`Ψ` derivative bounds.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff Matrix

namespace ProbabilityTheory

/-! ### Section 1: Partial Observable `edgeObsPartial` and Elementary Calculus Rules (`m ≤ 5`) -/

section ProductCompositionCalculus

/-- Partial derivative of `edgeObs k` with respect to coordinate `r : Fin k`. -/
def edgeObsPartial (k : ℕ) (r : Fin k) (v : Fin k → ℝ) : ℝ :=
  deriv (chiCutoff r.val) (v r) * ∏ q ∈ Finset.univ.erase r, chiCutoff q.val (v q)

/-- Definitional expansion of `edgeObsPartial`. -/
theorem edgeObsPartial_def (k : ℕ) (r : Fin k) (v : Fin k → ℝ) :
    edgeObsPartial k r v =
      deriv (chiCutoff r.val) (v r) * ∏ q ∈ Finset.univ.erase r, chiCutoff q.val (v q) := by rfl

/-- For `k = 1`, `edgeObsPartial 1 0 v` simplifies to `deriv (chiCutoff 0) (v 0)`. -/
@[simp] theorem edgeObsPartial_fin_one (v : Fin 1 → ℝ) :
    edgeObsPartial 1 0 v = deriv (chiCutoff 0) (v 0) := by
  simp [edgeObsPartial_def]

/-- `edgeObsPartial k r` is continuous. -/
theorem continuous_edgeObsPartial (k : ℕ) (r : Fin k) : Continuous (edgeObsPartial k r) := by
  have h1 : Continuous (fun v : Fin k → ℝ ↦ deriv (chiCutoff r.val) (v r)) :=
    ((contDiff_chiCutoff r.val).continuous_deriv (by simp)).comp (continuous_apply r)
  have h2 : ∀ s : Finset (Fin k),
      Continuous (fun v : Fin k → ℝ ↦ ∏ q ∈ s, chiCutoff q.val (v q)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((contDiff_chiCutoff a.val).continuous.comp (continuous_apply a)).mul ih
  have hfun : edgeObsPartial k r = fun v ↦
      deriv (chiCutoff r.val) (v r) * ∏ q ∈ Finset.univ.erase r, chiCutoff q.val (v q) :=
    funext (edgeObsPartial_def k r)
  rw [hfun]
  exact h1.mul (h2 (Finset.univ.erase r))

/-- Uniform bound on `|edgeObsPartial k r v|` independent of `k`, `r`, and `v`. -/
theorem exists_bound_edgeObsPartial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : Fin k) (v : Fin k → ℝ), |edgeObsPartial k r v| ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_iteratedDeriv_chiCutoff 1
  refine ⟨C, hC_nn, fun k r v ↦ ?_⟩
  rw [edgeObsPartial_def, abs_mul]
  have hprod_nn : 0 ≤ ∏ q ∈ Finset.univ.erase r, chiCutoff q.val (v q) :=
    Finset.prod_nonneg fun q _ ↦ chiCutoff_nonneg q.val (v q)
  have hprod_le1 : ∏ q ∈ Finset.univ.erase r, chiCutoff q.val (v q) ≤ 1 := by
    have haux : ∀ s : Finset (Fin k), ∏ q ∈ s, chiCutoff q.val (v q) ≤ 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        calc chiCutoff a.val (v a) * ∏ q ∈ s, chiCutoff q.val (v q)
            ≤ 1 * 1 := mul_le_mul (chiCutoff_le_one a.val (v a)) ih
              (Finset.prod_nonneg fun q _ ↦ chiCutoff_nonneg q.val (v q)) zero_le_one
          _ = 1 := one_mul 1
    exact haux (Finset.univ.erase r)
  rw [abs_of_nonneg hprod_nn]
  have hd : |deriv (chiCutoff r.val) (v r)| ≤ C := by
    simpa [iteratedDeriv_one] using hC r.val (v r)
  calc |deriv (chiCutoff r.val) (v r)| * ∏ q ∈ Finset.univ.erase r, chiCutoff q.val (v q)
      ≤ C * 1 := mul_le_mul hd hprod_le1 hprod_nn hC_nn
    _ = C := mul_one C

private lemma hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f t) t := by
  have hd : DifferentiableAt ℝ (iteratedDeriv n f) t :=
    (hf.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top n)).differentiableAt
  simpa [iteratedDeriv_succ] using hd.hasDerivAt

private lemma hasDerivAt_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt f (iteratedDeriv 1 f t) t := by
  simpa only [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv_of_contDiff hf 0 t

private lemma iteratedDeriv_fun_mul_one {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (t : ℝ) :
    iteratedDeriv 1 (fun s ↦ f s * g s) t =
      iteratedDeriv 1 f t * g t + f t * iteratedDeriv 1 g t := by
  have h := (hasDerivAt_of_contDiff hf t).fun_mul (hasDerivAt_of_contDiff hg t)
  rw [iteratedDeriv_one, h.deriv]

private lemma iteratedDeriv_fun_mul_two {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ f s * g s) t =
      iteratedDeriv 2 f t * g t + 2 * iteratedDeriv 1 f t * iteratedDeriv 1 g t +
        f t * iteratedDeriv 2 g t := by
  have h1 : iteratedDeriv 1 (fun s ↦ f s * g s) =
      fun s ↦ iteratedDeriv 1 f s * g s + f s * iteratedDeriv 1 g s :=
    funext (iteratedDeriv_fun_mul_one hf hg)
  rw [iteratedDeriv_succ, h1]
  have hd := ((hasDerivAt_iteratedDeriv_of_contDiff hf 1 t).fun_mul
      (hasDerivAt_of_contDiff hg t)).fun_add
    ((hasDerivAt_of_contDiff hf t).fun_mul
      (hasDerivAt_iteratedDeriv_of_contDiff hg 1 t))
  rw [hd.deriv]; ring

private lemma iteratedDeriv_fun_mul_three {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    iteratedDeriv 3 (fun s ↦ f s * g s) t =
      iteratedDeriv 3 f t * g t + 3 * iteratedDeriv 2 f t * iteratedDeriv 1 g t +
        3 * iteratedDeriv 1 f t * iteratedDeriv 2 g t + f t * iteratedDeriv 3 g t := by
  have h2 : iteratedDeriv 2 (fun s ↦ f s * g s) =
      fun s ↦ (iteratedDeriv 2 f s * g s + 2 * (iteratedDeriv 1 f s * iteratedDeriv 1 g s)) +
        f s * iteratedDeriv 2 g s :=
    funext fun s ↦ by rw [iteratedDeriv_fun_mul_two hf hg s]; ring
  rw [iteratedDeriv_succ, h2]
  have hd1 := (hasDerivAt_iteratedDeriv_of_contDiff hf 2 t).fun_mul
    (hasDerivAt_of_contDiff hg t)
  have hd2 := ((hasDerivAt_iteratedDeriv_of_contDiff hf 1 t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hg 1 t)).const_mul (2 : ℝ)
  have hd3 := (hasDerivAt_of_contDiff hf t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hg 2 t)
  rw [((hd1.fun_add hd2).fun_add hd3).deriv]; ring

private lemma iteratedDeriv_fun_mul_four {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    iteratedDeriv 4 (fun s ↦ f s * g s) t =
      iteratedDeriv 4 f t * g t + 4 * iteratedDeriv 3 f t * iteratedDeriv 1 g t +
        6 * iteratedDeriv 2 f t * iteratedDeriv 2 g t +
        4 * iteratedDeriv 1 f t * iteratedDeriv 3 g t + f t * iteratedDeriv 4 g t := by
  have h3 : iteratedDeriv 3 (fun s ↦ f s * g s) =
      fun s ↦ ((iteratedDeriv 3 f s * g s + 3 * (iteratedDeriv 2 f s * iteratedDeriv 1 g s)) +
        3 * (iteratedDeriv 1 f s * iteratedDeriv 2 g s)) + f s * iteratedDeriv 3 g s :=
    funext fun s ↦ by rw [iteratedDeriv_fun_mul_three hf hg s]; ring
  rw [iteratedDeriv_succ, h3]
  have hd1 := (hasDerivAt_iteratedDeriv_of_contDiff hf 3 t).fun_mul
    (hasDerivAt_of_contDiff hg t)
  have hd2 := ((hasDerivAt_iteratedDeriv_of_contDiff hf 2 t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hg 1 t)).const_mul (3 : ℝ)
  have hd3 := ((hasDerivAt_iteratedDeriv_of_contDiff hf 1 t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hg 2 t)).const_mul (3 : ℝ)
  have hd4 := (hasDerivAt_of_contDiff hf t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hg 3 t)
  rw [(((hd1.fun_add hd2).fun_add hd3).fun_add hd4).deriv]; ring

private lemma iteratedDeriv_fun_mul_five {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    iteratedDeriv 5 (fun s ↦ f s * g s) t =
      iteratedDeriv 5 f t * g t + 5 * iteratedDeriv 4 f t * iteratedDeriv 1 g t +
        10 * iteratedDeriv 3 f t * iteratedDeriv 2 g t +
        10 * iteratedDeriv 2 f t * iteratedDeriv 3 g t +
        5 * iteratedDeriv 1 f t * iteratedDeriv 4 g t + f t * iteratedDeriv 5 g t := by
  have h4 : iteratedDeriv 4 (fun s ↦ f s * g s) =
      fun s ↦ (((iteratedDeriv 4 f s * g s + 4 * (iteratedDeriv 3 f s * iteratedDeriv 1 g s)) +
        6 * (iteratedDeriv 2 f s * iteratedDeriv 2 g s)) +
        4 * (iteratedDeriv 1 f s * iteratedDeriv 3 g s)) + f s * iteratedDeriv 4 g s :=
    funext fun s ↦ by rw [iteratedDeriv_fun_mul_four hf hg s]; ring
  rw [iteratedDeriv_succ, h4]
  have hd1 := (hasDerivAt_iteratedDeriv_of_contDiff hf 4 t).fun_mul
    (hasDerivAt_of_contDiff hg t)
  have hd2 := ((hasDerivAt_iteratedDeriv_of_contDiff hf 3 t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hg 1 t)).const_mul (4 : ℝ)
  have hd3 := ((hasDerivAt_iteratedDeriv_of_contDiff hf 2 t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hg 2 t)).const_mul (6 : ℝ)
  have hd4 := ((hasDerivAt_iteratedDeriv_of_contDiff hf 1 t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hg 3 t)).const_mul (4 : ℝ)
  have hd5 := (hasDerivAt_of_contDiff hf t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hg 4 t)
  rw [((((hd1.fun_add hd2).fun_add hd3).fun_add hd4).fun_add hd5).deriv]; ring

private lemma hasDerivAt_iteratedDeriv_comp {φ h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hh : ContDiff ℝ ∞ h) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv m φ (h s))
      (iteratedDeriv (m + 1) φ (h t) * iteratedDeriv 1 h t) t := by
  have h1 := hasDerivAt_iteratedDeriv_of_contDiff hφ m (h t)
  have h2 := hasDerivAt_of_contDiff hh t
  exact h1.comp t h2

/-- First-order chain rule for smooth real functions. -/
theorem jeIteratedDeriv_comp_one {φ h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    iteratedDeriv 1 (fun s ↦ φ (h s)) t =
      iteratedDeriv 1 φ (h t) * iteratedDeriv 1 h t := by
  have h := (hasDerivAt_of_contDiff hφ (h t)).comp t (hasDerivAt_of_contDiff hh t)
  rw [iteratedDeriv_one]; exact h.deriv

/-- Second-order chain rule for smooth real functions. -/
theorem jeIteratedDeriv_comp_two {φ h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ φ (h s)) t =
      iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t ^ 2 +
        iteratedDeriv 1 φ (h t) * iteratedDeriv 2 h t := by
  have h1 : iteratedDeriv 1 (fun s ↦ φ (h s)) =
      fun s ↦ iteratedDeriv 1 φ (h s) * iteratedDeriv 1 h s :=
    funext (jeIteratedDeriv_comp_one hφ hh)
  rw [iteratedDeriv_succ, h1]
  have hd := (hasDerivAt_iteratedDeriv_comp hφ hh 1 t).fun_mul
    (hasDerivAt_iteratedDeriv_of_contDiff hh 1 t)
  rw [hd.deriv]; ring

/-- Third-order chain rule for smooth real functions. -/
theorem jeIteratedDeriv_comp_three {φ h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    iteratedDeriv 3 (fun s ↦ φ (h s)) t =
      iteratedDeriv 3 φ (h t) * iteratedDeriv 1 h t ^ 3 +
        3 * iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t +
        iteratedDeriv 1 φ (h t) * iteratedDeriv 3 h t := by
  have h2 : iteratedDeriv 2 (fun s ↦ φ (h s)) =
      fun s ↦ iteratedDeriv 2 φ (h s) * (iteratedDeriv 1 h s * iteratedDeriv 1 h s) +
        iteratedDeriv 1 φ (h s) * iteratedDeriv 2 h s :=
    funext fun s ↦ by rw [jeIteratedDeriv_comp_two hφ hh s]; ring
  rw [iteratedDeriv_succ, h2]
  have hh1 := hasDerivAt_iteratedDeriv_of_contDiff hh 1 t
  have hh2 := hasDerivAt_iteratedDeriv_of_contDiff hh 2 t
  have hd1 := (hasDerivAt_iteratedDeriv_comp hφ hh 2 t).fun_mul (hh1.fun_mul hh1)
  have hd2 := (hasDerivAt_iteratedDeriv_comp hφ hh 1 t).fun_mul hh2
  rw [(hd1.fun_add hd2).deriv]; ring

/-- Fourth-order chain rule for smooth real functions. -/
theorem jeIteratedDeriv_comp_four {φ h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    iteratedDeriv 4 (fun s ↦ φ (h s)) t =
      iteratedDeriv 4 φ (h t) * iteratedDeriv 1 h t ^ 4 +
        6 * iteratedDeriv 3 φ (h t) * iteratedDeriv 1 h t ^ 2 * iteratedDeriv 2 h t +
        3 * iteratedDeriv 2 φ (h t) * iteratedDeriv 2 h t ^ 2 +
        4 * iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t * iteratedDeriv 3 h t +
        iteratedDeriv 1 φ (h t) * iteratedDeriv 4 h t := by
  have h3 : iteratedDeriv 3 (fun s ↦ φ (h s)) =
      fun s ↦ (iteratedDeriv 3 φ (h s) *
          (iteratedDeriv 1 h s * (iteratedDeriv 1 h s * iteratedDeriv 1 h s)) +
        3 * (iteratedDeriv 2 φ (h s) * (iteratedDeriv 1 h s * iteratedDeriv 2 h s))) +
        iteratedDeriv 1 φ (h s) * iteratedDeriv 3 h s :=
    funext fun s ↦ by rw [jeIteratedDeriv_comp_three hφ hh s]; ring
  rw [iteratedDeriv_succ, h3]
  have hh1 := hasDerivAt_iteratedDeriv_of_contDiff hh 1 t
  have hh2 := hasDerivAt_iteratedDeriv_of_contDiff hh 2 t
  have hh3 := hasDerivAt_iteratedDeriv_of_contDiff hh 3 t
  have hd1 := (hasDerivAt_iteratedDeriv_comp hφ hh 3 t).fun_mul
    (hh1.fun_mul (hh1.fun_mul hh1))
  have hd2 := ((hasDerivAt_iteratedDeriv_comp hφ hh 2 t).fun_mul
    (hh1.fun_mul hh2)).const_mul (3 : ℝ)
  have hd3 := (hasDerivAt_iteratedDeriv_comp hφ hh 1 t).fun_mul hh3
  rw [((hd1.fun_add hd2).fun_add hd3).deriv]; ring

/-- Fifth-order chain rule for smooth real functions. -/
theorem jeIteratedDeriv_comp_five {φ h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    iteratedDeriv 5 (fun s ↦ φ (h s)) t =
      iteratedDeriv 5 φ (h t) * iteratedDeriv 1 h t ^ 5 +
        10 * iteratedDeriv 4 φ (h t) * iteratedDeriv 1 h t ^ 3 * iteratedDeriv 2 h t +
        15 * iteratedDeriv 3 φ (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t ^ 2 +
        10 * iteratedDeriv 3 φ (h t) * iteratedDeriv 1 h t ^ 2 * iteratedDeriv 3 h t +
        10 * iteratedDeriv 2 φ (h t) * iteratedDeriv 2 h t * iteratedDeriv 3 h t +
        5 * iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t * iteratedDeriv 4 h t +
        iteratedDeriv 1 φ (h t) * iteratedDeriv 5 h t := by
  have h4 : iteratedDeriv 4 (fun s ↦ φ (h s)) =
      fun s ↦ (((iteratedDeriv 4 φ (h s) *
            ((iteratedDeriv 1 h s * iteratedDeriv 1 h s) *
              (iteratedDeriv 1 h s * iteratedDeriv 1 h s)) +
          6 * (iteratedDeriv 3 φ (h s) *
            ((iteratedDeriv 1 h s * iteratedDeriv 1 h s) * iteratedDeriv 2 h s))) +
          3 * (iteratedDeriv 2 φ (h s) * (iteratedDeriv 2 h s * iteratedDeriv 2 h s))) +
          4 * (iteratedDeriv 2 φ (h s) * (iteratedDeriv 1 h s * iteratedDeriv 3 h s))) +
          iteratedDeriv 1 φ (h s) * iteratedDeriv 4 h s :=
    funext fun s ↦ by rw [jeIteratedDeriv_comp_four hφ hh s]; ring
  rw [iteratedDeriv_succ, h4]
  have hh1 := hasDerivAt_iteratedDeriv_of_contDiff hh 1 t
  have hh2 := hasDerivAt_iteratedDeriv_of_contDiff hh 2 t
  have hh3 := hasDerivAt_iteratedDeriv_of_contDiff hh 3 t
  have hh4 := hasDerivAt_iteratedDeriv_of_contDiff hh 4 t
  have hh1sq := hh1.fun_mul hh1
  have hd1 := (hasDerivAt_iteratedDeriv_comp hφ hh 4 t).fun_mul (hh1sq.fun_mul hh1sq)
  have hd2 := ((hasDerivAt_iteratedDeriv_comp hφ hh 3 t).fun_mul
    (hh1sq.fun_mul hh2)).const_mul (6 : ℝ)
  have hd3 := ((hasDerivAt_iteratedDeriv_comp hφ hh 2 t).fun_mul
    (hh2.fun_mul hh2)).const_mul (3 : ℝ)
  have hd4 := ((hasDerivAt_iteratedDeriv_comp hφ hh 2 t).fun_mul
    (hh1.fun_mul hh3)).const_mul (4 : ℝ)
  have hd5 := (hasDerivAt_iteratedDeriv_comp hφ hh 1 t).fun_mul hh4
  rw [((((hd1.fun_add hd2).fun_add hd3).fun_add hd4).fun_add hd5).deriv]; ring

/-- Product rule for a `Finset` product of differentiable real functions. -/
theorem hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u : ℝ ↦ ∏ i ∈ s, f i u)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.fun_mul hih
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

/-- Chain rule for `u ↦ edgeObs k (fun r ↦ h r u)`. -/
theorem hasDerivAt_edgeObs_comp {k : ℕ} {h : Fin k → ℝ → ℝ} {h' : Fin k → ℝ} {t : ℝ}
    (hh : ∀ r : Fin k, HasDerivAt (h r) (h' r) t) :
    HasDerivAt (fun u : ℝ ↦ edgeObs k (fun r ↦ h r u))
      (∑ r : Fin k, edgeObsPartial k r (fun q ↦ h q t) * h' r) t := by
  have hfun : (fun u : ℝ ↦ edgeObs k (fun r ↦ h r u)) =
      fun u ↦ ∏ r : Fin k, chiCutoff r.val (h r u) :=
    funext fun u ↦ edgeObs_def k _
  rw [hfun]
  have hcomp : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun u ↦ chiCutoff r.val (h r u))
        (deriv (chiCutoff r.val) (h r t) * h' r) t := fun r _ ↦
    ((contDiff_chiCutoff r.val).differentiable (by simp) (h r t)).hasDerivAt.comp t (hh r)
  have hprod := hasDerivAt_finset_prod_real Finset.univ
    (fun r u ↦ chiCutoff r.val (h r u)) (fun r ↦ deriv (chiCutoff r.val) (h r t) * h' r) hcomp
  refine hprod.congr_deriv ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [edgeObsPartial_def]; ring

/-- Smoothness of a `Finset` product of `C^∞` functions. -/
private lemma contDiff_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Coordinate line `t ↦ edgeSmoothObs a b η (Function.update x p t)` is `C^∞`. -/
theorem contDiff_edgeSmoothObs_line {N k : ℕ} (x : UpperTri N → ℝ) (p : UpperTri N)
    (a : Fin k → ℝ) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ edgeSmoothObs a b η (Function.update x p t)) := by
  have hfun : (fun t : ℝ ↦ edgeSmoothObs a b η (Function.update x p t)) =
      fun t ↦ ∏ r : Fin k, chiCutoff r.val
        (edgeCountSmooth (symmMatrixOfUpper N (Function.update x p 0) +
          t • Matrix.symmElementary p.val.1 p.val.2) (a r) b η) :=
    funext fun t ↦ by rw [edgeSmoothObs_def, edgeObs_def, symmMatrixOfUpper_update_eq]
  rw [hfun]
  refine contDiff_finset_prod_real Finset.univ _ fun r _ ↦ (contDiff_chiCutoff r.val).comp ?_
  exact contDiff_edgeCountSmooth_perturbed
    (isHermitian_symmMatrixOfUpper N (Function.update x p 0))
    (Matrix.isHermitian_symmElementary p.val.1 p.val.2) hη

/-- Coordinate line of `edgeObsPartial k r` along `Function.update x p t` is `C^∞`. -/
theorem contDiff_edgeObsPartial_line {N k : ℕ} (x : UpperTri N → ℝ) (p : UpperTri N) (r : Fin k)
    (a : Fin k → ℝ) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ edgeObsPartial k r
      (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p t)) (a q) b η)) := by
  have hfun : (fun t : ℝ ↦ edgeObsPartial k r
        (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p t)) (a q) b η)) =
      fun t ↦ deriv (chiCutoff r.val)
          (edgeCountSmooth (symmMatrixOfUpper N (Function.update x p 0) +
            t • Matrix.symmElementary p.val.1 p.val.2) (a r) b η) *
        ∏ q ∈ Finset.univ.erase r, chiCutoff q.val
          (edgeCountSmooth (symmMatrixOfUpper N (Function.update x p 0) +
            t • Matrix.symmElementary p.val.1 p.val.2) (a q) b η) := by
    funext t
    rw [edgeObsPartial_def]
    congr 1
    · rw [symmMatrixOfUpper_update_eq]
    · refine Finset.prod_congr rfl fun q _ ↦ by rw [symmMatrixOfUpper_update_eq]
  rw [hfun]
  have hcd_h : ∀ q : Fin k, ContDiff ℝ ∞ (fun t : ℝ ↦ edgeCountSmooth
      (symmMatrixOfUpper N (Function.update x p 0) +
        t • Matrix.symmElementary p.val.1 p.val.2) (a q) b η) := fun q ↦
    contDiff_edgeCountSmooth_perturbed
      (isHermitian_symmMatrixOfUpper N (Function.update x p 0))
      (Matrix.isHermitian_symmElementary p.val.1 p.val.2) hη
  have hcd_d : ContDiff ℝ ∞ (deriv (chiCutoff r.val)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_chiCutoff r.val)).2
  exact (hcd_d.comp (hcd_h r)).mul
    (contDiff_finset_prod_real (Finset.univ.erase r) _ fun q _ ↦
      (contDiff_chiCutoff q.val).comp (hcd_h q))

/-- Derivative of `edgeSmoothObs` along the trigonometric interpolation path
`Z(θ) = cos θ • x + sin θ • y`, expressed as a sum over upper-triangular coordinates `p`. -/
theorem hasDerivAt_edgeSmoothObs_trig {N k : ℕ} (x y : UpperTri N → ℝ)
    (a : Fin k → ℝ) (b : ℝ) {η : ℝ} (hη : 0 < η) (θ : ℝ) :
    let Z : ℝ → UpperTri N → ℝ := fun u p ↦ Real.cos u * x p + Real.sin u * y p
    let W : UpperTri N → ℝ := fun p ↦ -Real.sin θ * x p + Real.cos θ * y p
    HasDerivAt (fun u : ℝ ↦ edgeSmoothObs a b η (Z u))
      (∑ p : UpperTri N, W p *
        deriv (fun s : ℝ ↦ edgeSmoothObs a b η (Function.update (Z θ) p s)) (Z θ p)) θ := by
  intro Z W
  have hfun : (fun u : ℝ ↦ edgeSmoothObs a b η (Z u)) =
      fun u ↦ edgeObs k (fun r ↦ edgeCountSmooth (symmMatrixOfUpper N (Z u)) (a r) b η) :=
    funext fun u ↦ edgeSmoothObs_def a b η (Z u)
  rw [hfun]
  have hcomp := hasDerivAt_edgeObs_comp (h := fun r u ↦
      edgeCountSmooth (symmMatrixOfUpper N (Z u)) (a r) b η)
    (fun r ↦ hasDerivAt_edgeCountSmooth_trig x y hη θ)
  refine hcomp.congr_deriv ?_
  have hcoord : ∀ p : UpperTri N,
      deriv (fun s : ℝ ↦ edgeSmoothObs a b η (Function.update (Z θ) p s)) (Z θ p) =
      ∑ r : Fin k, edgeObsPartial k r
          (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Z θ)) (a q) b η) *
        deriv (fun s : ℝ ↦ edgeCountSmooth
          (symmMatrixOfUpper N (Function.update (Z θ) p s)) (a r) b η) (Z θ p) := fun p ↦ by
    have hf : (fun s : ℝ ↦ edgeSmoothObs a b η (Function.update (Z θ) p s)) =
        fun s ↦ edgeObs k (fun r ↦ edgeCountSmooth
          (symmMatrixOfUpper N (Function.update (Z θ) p s)) (a r) b η) :=
      funext fun s ↦ edgeSmoothObs_def a b η _
    rw [hf]
    have hdh : ∀ r : Fin k, HasDerivAt (fun s : ℝ ↦ edgeCountSmooth
        (symmMatrixOfUpper N (Function.update (Z θ) p s)) (a r) b η)
        (deriv (fun s : ℝ ↦ edgeCountSmooth
          (symmMatrixOfUpper N (Function.update (Z θ) p s)) (a r) b η) (Z θ p)) (Z θ p) := by
      intro r
      have hcd : ContDiff ℝ ∞ (fun s : ℝ ↦ edgeCountSmooth
          (symmMatrixOfUpper N (Function.update (Z θ) p s)) (a r) b η) := by
        have heq : (fun s : ℝ ↦ edgeCountSmooth
            (symmMatrixOfUpper N (Function.update (Z θ) p s)) (a r) b η) =
          fun s ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update (Z θ) p 0) +
            s • Matrix.symmElementary p.val.1 p.val.2) (a r) b η :=
          funext fun s ↦ by rw [symmMatrixOfUpper_update_eq]
        rw [heq]
        exact contDiff_edgeCountSmooth_perturbed
          (isHermitian_symmMatrixOfUpper N (Function.update (Z θ) p 0))
          (Matrix.isHermitian_symmElementary p.val.1 p.val.2) hη
      exact (hcd.differentiable (by simp) (Z θ p)).hasDerivAt
    have hd := (hasDerivAt_edgeObs_comp hdh).deriv
    simpa only [Function.update_eq_self] using hd
  simp_rw [hcoord, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

end ProductCompositionCalculus

/-! ### Section 2: Deterministic and `IsGoodEdgeResolvent` Derivative Bounds -/

section DerivativeBounds

/-- Triangle inequality for the difference of two bounded real numbers. -/
theorem abs_sub_le_add_of_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

/-- Triangle inequality for three bounded real summands. -/
theorem abs_add3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a + b + c| ≤ A + B + C :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

/-- Triangle inequality for four bounded real summands. -/
theorem abs_add4_le {a b c d A B C D : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) :
    |a + b + c + d| ≤ A + B + C + D :=
  (abs_add_le _ _).trans (add_le_add (abs_add3_le ha hb hc) hd)

/-- Triangle inequality for five bounded real summands. -/
theorem abs_add5_le {a b c d e A B C D E : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) (he : |e| ≤ E) :
    |a + b + c + d + e| ≤ A + B + C + D + E :=
  (abs_add_le _ _).trans (add_le_add (abs_add4_le ha hb hc hd) he)

/-- Triangle inequality for six bounded real summands. -/
theorem abs_add6_le {a b c d e f A B C D E F : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) (he : |e| ≤ E) (hf : |f| ≤ F) :
    |a + b + c + d + e + f| ≤ A + B + C + D + E + F :=
  (abs_add_le _ _).trans (add_le_add (abs_add5_le ha hb hc hd he) hf)

/-- Triangle inequality for seven bounded real summands. -/
theorem abs_add7_le {a b c d e f g A B C D E F G : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) (he : |e| ≤ E)
    (hf : |f| ≤ F) (hg : |g| ≤ G) :
    |a + b + c + d + e + f + g| ≤ A + B + C + D + E + F + G :=
  (abs_add_le _ _).trans (add_le_add (abs_add6_le ha hb hc hd he hf) hg)

/-- Product bound `|c * x * y| ≤ c * A * B` for nonnegative `c, A`. -/
theorem abs_cmul2_le {c x y A B : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hx : |x| ≤ A) (hy : |y| ≤ B) : |c * x * y| ≤ c * A * B := by
  rw [abs_mul, abs_mul, abs_of_nonneg hc]
  have h1 := mul_le_mul hx hy (abs_nonneg _) hA
  calc c * |x| * |y| = c * (|x| * |y|) := by ring
    _ ≤ c * (A * B) := mul_le_mul_of_nonneg_left h1 hc
    _ = c * A * B := by ring

/-- Product bound `|c * x * y * z| ≤ c * A * B * C` for nonnegative `c, A, B`. -/
theorem abs_cmul3_le {c x y z A B C : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : |x| ≤ A) (hy : |y| ≤ B) (hz : |z| ≤ C) : |c * x * y * z| ≤ c * A * B * C := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
  have h1 := mul_le_mul hx hy (abs_nonneg _) hA
  have h2 := mul_le_mul h1 hz (abs_nonneg _) (mul_nonneg hA hB)
  calc c * |x| * |y| * |z| = c * (|x| * |y| * |z|) := by ring
    _ ≤ c * (A * B * C) := mul_le_mul_of_nonneg_left h2 hc
    _ = c * A * B * C := by ring

/-- Uniform bound on derivatives of `chiCutoff` of order `≤ 6`. -/
theorem exists_bound_chiCutoff_derivs :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (n : ℕ) (x : ℝ) (j : ℕ), j ≤ 6 →
      |iteratedDeriv j (chiCutoff n) x| ≤ M := by
  obtain ⟨C0, hC0_nn, hC0⟩ := exists_bound_iteratedDeriv_chiCutoff 0
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_bound_iteratedDeriv_chiCutoff 1
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_bound_iteratedDeriv_chiCutoff 2
  obtain ⟨C3, hC3_nn, hC3⟩ := exists_bound_iteratedDeriv_chiCutoff 3
  obtain ⟨C4, hC4_nn, hC4⟩ := exists_bound_iteratedDeriv_chiCutoff 4
  obtain ⟨C5, hC5_nn, hC5⟩ := exists_bound_iteratedDeriv_chiCutoff 5
  obtain ⟨C6, hC6_nn, hC6⟩ := exists_bound_iteratedDeriv_chiCutoff 6
  refine ⟨1 + C0 + C1 + C2 + C3 + C4 + C5 + C6, by linarith, fun n x j hj ↦ ?_⟩
  interval_cases j
  · linarith [hC0 n x]
  · linarith [hC1 n x]
  · linarith [hC2 n x]
  · linarith [hC3 n x]
  · linarith [hC4 n x]
  · linarith [hC5 n x]
  · linarith [hC6 n x]

/-- Scaling bound on `m ≤ 5` derivatives of a smooth composition `φ ∘ h`. -/
theorem abs_iteratedDeriv_comp_le_scale {φ h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hh : ContDiff ℝ ∞ h) {t M α : ℝ} (hM : 1 ≤ M) (hα : 1 ≤ α)
    (hφ_bd : ∀ j ≤ 5, |iteratedDeriv j φ (h t)| ≤ M)
    (hh_bd : ∀ j, 1 ≤ j → j ≤ 5 → |iteratedDeriv j h t| ≤ α ^ j) :
    ∀ m ≤ 5, |iteratedDeriv m (fun s ↦ φ (h s)) t| ≤ 52 * M * α ^ m := by
  have h0 : |iteratedDeriv 0 φ (h t)| ≤ M := hφ_bd 0 (by omega)
  have h1 : |iteratedDeriv 1 φ (h t)| ≤ M := hφ_bd 1 (by omega)
  have h2 : |iteratedDeriv 2 φ (h t)| ≤ M := hφ_bd 2 (by omega)
  have h3 : |iteratedDeriv 3 φ (h t)| ≤ M := hφ_bd 3 (by omega)
  have h4 : |iteratedDeriv 4 φ (h t)| ≤ M := hφ_bd 4 (by omega)
  have h5 : |iteratedDeriv 5 φ (h t)| ≤ M := hφ_bd 5 (by omega)
  have d1 : |iteratedDeriv 1 h t| ≤ α := by simpa using hh_bd 1 (by omega) (by omega)
  have d2 : |iteratedDeriv 2 h t| ≤ α ^ 2 := hh_bd 2 (by omega) (by omega)
  have d3 : |iteratedDeriv 3 h t| ≤ α ^ 3 := hh_bd 3 (by omega) (by omega)
  have d4 : |iteratedDeriv 4 h t| ≤ α ^ 4 := hh_bd 4 (by omega) (by omega)
  have d5 : |iteratedDeriv 5 h t| ≤ α ^ 5 := hh_bd 5 (by omega) (by omega)
  have hα0 : 0 ≤ α := by linarith
  have hM0 : 0 ≤ M := by linarith
  have dp : ∀ j : ℕ, |iteratedDeriv 1 h t ^ j| ≤ α ^ j := fun j ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) d1 j
  have d2p : |iteratedDeriv 2 h t ^ 2| ≤ α ^ 4 := by
    rw [abs_pow]
    calc |iteratedDeriv 2 h t| ^ 2 ≤ (α ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) d2 2
      _ = α ^ 4 := by ring
  have hmul : ∀ {x y A B : ℝ}, 0 ≤ A → |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun hA hx hy ↦ by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hA
  intro m hm
  have hMα : 0 ≤ M * α ^ m := by positivity
  interval_cases m
  · rw [iteratedDeriv_zero, pow_zero, mul_one]; rw [iteratedDeriv_zero] at h0; linarith
  · rw [jeIteratedDeriv_comp_one hφ hh t, pow_one]
    have t1 := hmul hM0 h1 d1
    linarith [mul_nonneg hM0 hα0]
  · rw [jeIteratedDeriv_comp_two hφ hh t]
    have t1 := hmul hM0 h2 (dp 2)
    have t2 := hmul hM0 h1 d2
    exact (abs_add_le _ _).trans (by linarith)
  · rw [jeIteratedDeriv_comp_three hφ hh t]
    have t1 := hmul hM0 h3 (dp 3)
    have t2 : |3 * iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t| ≤
        3 * (M * α ^ 3) :=
      (abs_cmul3_le (by norm_num) hM0 hα0 h2 d1 d2).trans (le_of_eq (by ring))
    have t3 := hmul hM0 h1 d3
    exact (abs_add3_le t1 t2 t3).trans (by linarith)
  · rw [jeIteratedDeriv_comp_four hφ hh t]
    have t1 := hmul hM0 h4 (dp 4)
    have t2 : |6 * iteratedDeriv 3 φ (h t) * iteratedDeriv 1 h t ^ 2 * iteratedDeriv 2 h t| ≤
        6 * (M * α ^ 4) :=
      (abs_cmul3_le (by norm_num) hM0 (by positivity) h3 (dp 2) d2).trans (le_of_eq (by ring))
    have t3 : |3 * iteratedDeriv 2 φ (h t) * iteratedDeriv 2 h t ^ 2| ≤ 3 * (M * α ^ 4) :=
      (abs_cmul2_le (by norm_num) hM0 h2 d2p).trans (le_of_eq (by ring))
    have t4 : |4 * iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t * iteratedDeriv 3 h t| ≤
        4 * (M * α ^ 4) :=
      (abs_cmul3_le (by norm_num) hM0 hα0 h2 d1 d3).trans (le_of_eq (by ring))
    have t5 := hmul hM0 h1 d4
    exact (abs_add5_le t1 t2 t3 t4 t5).trans (by linarith)
  · rw [jeIteratedDeriv_comp_five hφ hh t]
    have t1 := hmul hM0 h5 (dp 5)
    have t2 : |10 * iteratedDeriv 4 φ (h t) * iteratedDeriv 1 h t ^ 3 * iteratedDeriv 2 h t| ≤
        10 * (M * α ^ 5) :=
      (abs_cmul3_le (by norm_num) hM0 (by positivity) h4 (dp 3) d2).trans (le_of_eq (by ring))
    have t3 : |15 * iteratedDeriv 3 φ (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t ^ 2| ≤
        15 * (M * α ^ 5) :=
      (abs_cmul3_le (by norm_num) hM0 hα0 h3 d1 d2p).trans (le_of_eq (by ring))
    have t4 : |10 * iteratedDeriv 3 φ (h t) * iteratedDeriv 1 h t ^ 2 * iteratedDeriv 3 h t| ≤
        10 * (M * α ^ 5) :=
      (abs_cmul3_le (by norm_num) hM0 (by positivity) h3 (dp 2) d3).trans (le_of_eq (by ring))
    have t5 : |10 * iteratedDeriv 2 φ (h t) * iteratedDeriv 2 h t * iteratedDeriv 3 h t| ≤
        10 * (M * α ^ 5) :=
      (abs_cmul3_le (by norm_num) hM0 (by positivity) h2 d2 d3).trans (le_of_eq (by ring))
    have t6 : |5 * iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t * iteratedDeriv 4 h t| ≤
        5 * (M * α ^ 5) :=
      (abs_cmul3_le (by norm_num) hM0 hα0 h2 d1 d4).trans (le_of_eq (by ring))
    have t7 := hmul hM0 h1 d5
    exact (abs_add7_le t1 t2 t3 t4 t5 t6 t7).trans (by linarith)

private lemma abs_iteratedDeriv_mul_le_scale {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {t A B α : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hf_bd : ∀ j ≤ 5, |iteratedDeriv j f t| ≤ A * α ^ j)
    (hg_bd : ∀ j ≤ 5, |iteratedDeriv j g t| ≤ B * α ^ j) :
    ∀ m ≤ 5, |iteratedDeriv m (fun s ↦ f s * g s) t| ≤ 32 * A * B * α ^ m := by
  have hterm : ∀ {i j m : ℕ}, i ≤ 5 → j ≤ 5 → i + j = m →
      |iteratedDeriv i f t * iteratedDeriv j g t| ≤ A * B * α ^ m := by
    intro i j m hi hj hij
    rw [abs_mul]
    calc |iteratedDeriv i f t| * |iteratedDeriv j g t|
        ≤ (A * α ^ i) * (B * α ^ j) :=
          mul_le_mul (hf_bd i hi) (hg_bd j hj) (abs_nonneg _) (by positivity)
      _ = A * B * α ^ (i + j) := by rw [pow_add]; ring
      _ = A * B * α ^ m := by rw [hij]
  have hcterm : ∀ {c : ℝ} {i j m : ℕ}, 0 ≤ c → i ≤ 5 → j ≤ 5 → i + j = m →
      |c * iteratedDeriv i f t * iteratedDeriv j g t| ≤ c * (A * B * α ^ m) := by
    intro c i j m hc hi hj hij
    rw [mul_assoc, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hterm hi hj hij) hc
  have h0g : ∀ {m : ℕ}, m ≤ 5 → |iteratedDeriv m f t * g t| ≤ A * B * α ^ m := by
    intro m hm
    simpa only [iteratedDeriv_zero] using hterm (i := m) (j := 0) (m := m) hm (by omega) rfl
  have hf0 : ∀ {m : ℕ}, m ≤ 5 → |f t * iteratedDeriv m g t| ≤ A * B * α ^ m := by
    intro m hm
    simpa only [iteratedDeriv_zero] using
      hterm (i := 0) (j := m) (m := m) (by omega) hm (Nat.zero_add m)
  intro m hm
  have hnn : 0 ≤ A * B * α ^ m := by positivity
  interval_cases m
  · rw [iteratedDeriv_zero, pow_zero, mul_one]
    have h0 := hterm (i := 0) (j := 0) (m := 0) (by omega) (by omega) rfl
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at h0
    linarith [mul_nonneg hA hB]
  · rw [iteratedDeriv_fun_mul_one hf hg t]
    exact (abs_add_le _ _).trans (by linarith [h0g (m := 1) (by omega), hf0 (m := 1) (by omega)])
  · rw [iteratedDeriv_fun_mul_two hf hg t]
    have t2 := hcterm (c := 2) (i := 1) (j := 1) (m := 2) (by norm_num) (by omega) (by omega) rfl
    exact (abs_add3_le (h0g (by omega)) t2 (hf0 (by omega))).trans (by linarith)
  · rw [iteratedDeriv_fun_mul_three hf hg t]
    have t2 := hcterm (c := 3) (i := 2) (j := 1) (m := 3) (by norm_num) (by omega) (by omega) rfl
    have t3 := hcterm (c := 3) (i := 1) (j := 2) (m := 3) (by norm_num) (by omega) (by omega) rfl
    exact (abs_add4_le (h0g (by omega)) t2 t3 (hf0 (by omega))).trans (by linarith)
  · rw [iteratedDeriv_fun_mul_four hf hg t]
    have t2 := hcterm (c := 4) (i := 3) (j := 1) (m := 4) (by norm_num) (by omega) (by omega) rfl
    have t3 := hcterm (c := 6) (i := 2) (j := 2) (m := 4) (by norm_num) (by omega) (by omega) rfl
    have t4 := hcterm (c := 4) (i := 1) (j := 3) (m := 4) (by norm_num) (by omega) (by omega) rfl
    exact (abs_add5_le (h0g (by omega)) t2 t3 t4 (hf0 (by omega))).trans (by linarith)
  · rw [iteratedDeriv_fun_mul_five hf hg t]
    have t2 := hcterm (c := 5) (i := 4) (j := 1) (m := 5) (by norm_num) (by omega) (by omega) rfl
    have t3 := hcterm (c := 10) (i := 3) (j := 2) (m := 5) (by norm_num) (by omega) (by omega) rfl
    have t4 := hcterm (c := 10) (i := 2) (j := 3) (m := 5) (by norm_num) (by omega) (by omega) rfl
    have t5 := hcterm (c := 5) (i := 1) (j := 4) (m := 5) (by norm_num) (by omega) (by omega) rfl
    exact (abs_add6_le (h0g (by omega)) t2 t3 t4 t5 (hf0 (by omega))).trans (by linarith)

private lemma contDiff_finset_prod_tail {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf_cd : ∀ q ∈ insert a s, ContDiff ℝ ∞ (f q)) :
    ContDiff ℝ ∞ (f a) ∧ ContDiff ℝ ∞ (fun u ↦ ∏ q ∈ s, f q u) :=
  ⟨hf_cd a (Finset.mem_insert_self a s),
    contDiff_finset_prod_real s f fun q hq ↦ hf_cd q (Finset.mem_insert_of_mem hq)⟩

/-- Scaling bound on `m ≤ 5` derivatives of a finite product. -/
theorem abs_iteratedDeriv_prod_le_scale {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {t B α : ℝ} (hB : 0 ≤ B) (hα : 1 ≤ α)
    (hf_cd : ∀ q ∈ s, ContDiff ℝ ∞ (f q))
    (hf_bd : ∀ q ∈ s, ∀ j ≤ 5, |iteratedDeriv j (f q) t| ≤ B * α ^ j) :
    ∀ m ≤ 5, |iteratedDeriv m (fun u ↦ ∏ q ∈ s, f q u) t| ≤ (32 * B) ^ s.card * α ^ m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m _
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
    rcases m with _ | m
    · simp [iteratedDeriv_zero]
    · rw [iteratedDeriv_succ']
      simp [deriv_const', pow_nonneg (by linarith : (0 : ℝ) ≤ α)]
  | insert a s ha ih =>
    obtain ⟨hfa_cd, hQ_cd⟩ := contDiff_finset_prod_tail a s f hf_cd
    simp_rw [Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha, pow_succ']
    have hQ_bd := ih (fun q hq ↦ hf_cd q (Finset.mem_insert_of_mem hq))
      (fun q hq ↦ hf_bd q (Finset.mem_insert_of_mem hq))
    intro m hm
    have hmul := abs_iteratedDeriv_mul_le_scale hfa_cd hQ_cd hB (by positivity)
      (by linarith : (0 : ℝ) ≤ α) (hf_bd a (Finset.mem_insert_self a s)) hQ_bd m hm
    linarith

/-- Product bounds up to order `3` under small-`Ψ` derivative hypotheses. -/
theorem prod_good_bounds_three {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {t K Ψ : ℝ} (hK : 1 ≤ K) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ ≤ 1)
    (hf_cd : ∀ q ∈ s, ContDiff ℝ ∞ (f q))
    (hf_bd : ∀ q ∈ s, |f q t| ≤ K ∧ |iteratedDeriv 1 (f q) t| ≤ K * Ψ ∧
      |iteratedDeriv 2 (f q) t| ≤ K * Ψ ∧ |iteratedDeriv 3 (f q) t| ≤ K) :
    let P : ℝ → ℝ := fun u ↦ ∏ q ∈ s, f q u
    let B : ℝ := (8 * K) ^ s.card
    |P t| ≤ B ∧ |iteratedDeriv 1 P t| ≤ B * Ψ ∧
      |iteratedDeriv 2 P t| ≤ B * Ψ ∧ |iteratedDeriv 3 P t| ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_, ?_, ?_⟩
    · rw [iteratedDeriv_one]; simp [deriv_const', hΨ0.le]
    · rw [iteratedDeriv_succ']; simp [deriv_const', hΨ0.le]
    · rw [iteratedDeriv_succ']; simp [deriv_const']
  | insert a s ha ih =>
    obtain ⟨hfa_cd, hQ_cd⟩ := contDiff_finset_prod_tail a s f hf_cd
    simp_rw [Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha, pow_succ']
    rcases hf_bd a (Finset.mem_insert_self a s) with ⟨fa0, fa1, fa2, fa3⟩
    rcases ih (fun q hq ↦ hf_cd q (Finset.mem_insert_of_mem hq))
      (fun q hq ↦ hf_bd q (Finset.mem_insert_of_mem hq)) with ⟨Q0, Q1, Q2, Q3⟩
    set B : ℝ := (8 * K) ^ s.card
    have hB0 : 0 ≤ B := by positivity
    have hK0 : 0 ≤ K := by linarith
    have hKB : 0 ≤ K * B := mul_nonneg hK0 hB0
    have hKBΨ : 0 ≤ K * B * Ψ := mul_nonneg hKB hΨ0.le
    have hΨsq_le : Ψ ^ 2 ≤ Ψ := by nlinarith
    have hΨsq_one : Ψ ^ 2 ≤ 1 := by nlinarith
    have hm10 : ∀ {u v : ℝ}, |u| ≤ K * Ψ → |v| ≤ B → |u * v| ≤ K * B * Ψ := by
      intro u v hu hv
      rw [abs_mul]
      calc |u| * |v| ≤ (K * Ψ) * B := mul_le_mul hu hv (abs_nonneg _) (by positivity)
        _ = K * B * Ψ := by ring
    have hm01 : ∀ {u v : ℝ}, |u| ≤ K → |v| ≤ B * Ψ → |u * v| ≤ K * B * Ψ := by
      intro u v hu hv
      rw [abs_mul]
      calc |u| * |v| ≤ K * (B * Ψ) := mul_le_mul hu hv (abs_nonneg _) hK0
        _ = K * B * Ψ := by ring
    have hm11_Ψ : ∀ {c u v : ℝ}, 0 ≤ c → |u| ≤ K * Ψ → |v| ≤ B * Ψ →
        |c * u * v| ≤ c * (K * B * Ψ) := by
      intro c u v hc hu hv
      have h1 := abs_cmul2_le hc (by positivity) hu hv
      have h2 : K * B * Ψ ^ 2 ≤ K * B * Ψ := mul_le_mul_of_nonneg_left hΨsq_le hKB
      have h3 : c * (K * B * Ψ ^ 2) ≤ c * (K * B * Ψ) := mul_le_mul_of_nonneg_left h2 hc
      have h4 : c * (K * Ψ) * (B * Ψ) = c * (K * B * Ψ ^ 2) := by ring
      linarith
    have hm11_1 : ∀ {c u v : ℝ}, 0 ≤ c → |u| ≤ K * Ψ → |v| ≤ B * Ψ →
        |c * u * v| ≤ c * (K * B) := by
      intro c u v hc hu hv
      have h1 := abs_cmul2_le hc (by positivity) hu hv
      have h2 : K * B * Ψ ^ 2 ≤ K * B := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hΨsq_one hKB
      have h3 : c * (K * B * Ψ ^ 2) ≤ c * (K * B) := mul_le_mul_of_nonneg_left h2 hc
      have h4 : c * (K * Ψ) * (B * Ψ) = c * (K * B * Ψ ^ 2) := by ring
      linarith
    have h0 : |f a t * ∏ q ∈ s, f q t| ≤ 8 * K * B := by
      rw [abs_mul]
      have := mul_le_mul fa0 Q0 (abs_nonneg _) hK0
      linarith
    have h1 : |iteratedDeriv 1 (fun u ↦ f a u * ∏ q ∈ s, f q u) t| ≤ 8 * K * B * Ψ := by
      rw [iteratedDeriv_fun_mul_one hfa_cd hQ_cd t]
      exact (abs_add_le _ _).trans (by linarith [hm10 fa1 Q0, hm01 fa0 Q1])
    have h2 : |iteratedDeriv 2 (fun u ↦ f a u * ∏ q ∈ s, f q u) t| ≤ 8 * K * B * Ψ := by
      rw [iteratedDeriv_fun_mul_two hfa_cd hQ_cd t]
      exact (abs_add3_le (hm10 fa2 Q0) (hm11_Ψ (by norm_num) fa1 Q1) (hm01 fa0 Q2)).trans
        (by linarith)
    have h3 : |iteratedDeriv 3 (fun u ↦ f a u * ∏ q ∈ s, f q u) t| ≤ 8 * K * B := by
      rw [iteratedDeriv_fun_mul_three hfa_cd hQ_cd t]
      have t1 : |iteratedDeriv 3 (f a) t * ∏ q ∈ s, f q t| ≤ K * B := by
        rw [abs_mul]; exact mul_le_mul fa3 Q0 (abs_nonneg _) hK0
      have t4 : |f a t * iteratedDeriv 3 (fun u ↦ ∏ q ∈ s, f q u) t| ≤ K * B := by
        rw [abs_mul]; exact mul_le_mul fa0 Q3 (abs_nonneg _) hK0
      exact (abs_add4_le t1 (hm11_1 (by norm_num) fa2 Q1)
        (hm11_1 (by norm_num) fa1 Q2) t4).trans (by linarith)
    exact ⟨h0, h1, h2, h3⟩

/-- Product bounds up to order `5` with third-derivative leading sum. -/
theorem prod_good_bounds_five {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (L : ι → ℝ) {t K Ψ : ℝ} (hK : 1 ≤ K) (hΨ0 : 0 < Ψ) (hΨ1 : Ψ ≤ 1)
    (hf_cd : ∀ q ∈ s, ContDiff ℝ ∞ (f q))
    (hf_bd : ∀ q ∈ s, |f q t| ≤ K ∧ |iteratedDeriv 1 (f q) t| ≤ K * Ψ ∧
      |iteratedDeriv 2 (f q) t| ≤ K * Ψ ∧ |iteratedDeriv 3 (f q) t| ≤ K * Ψ ∧
      |iteratedDeriv 4 (f q) t| ≤ K * Ψ ∧ |iteratedDeriv 5 (f q) t| ≤ K ∧
      |iteratedDeriv 3 (f q) t - L q| ≤ K * Ψ ^ 2) :
    let P : ℝ → ℝ := fun u ↦ ∏ q ∈ s, f q u
    let B : ℝ := (32 * K) ^ s.card
    |P t| ≤ B ∧ |iteratedDeriv 1 P t| ≤ B * Ψ ∧ |iteratedDeriv 2 P t| ≤ B * Ψ ∧
      |iteratedDeriv 3 P t| ≤ B * Ψ ∧ |iteratedDeriv 4 P t| ≤ B * Ψ ∧
      |iteratedDeriv 5 P t| ≤ B ∧
      |iteratedDeriv 3 P t - ∑ r ∈ s, L r * ∏ q ∈ s.erase r, f q t| ≤ B * Ψ ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [iteratedDeriv_one]; simp [deriv_const', hΨ0.le]
    · rw [iteratedDeriv_succ']; simp [deriv_const', hΨ0.le]
    · rw [iteratedDeriv_succ']; simp [deriv_const', hΨ0.le]
    · rw [iteratedDeriv_succ']; simp [deriv_const', hΨ0.le]
    · rw [iteratedDeriv_succ']; simp [deriv_const']
    · rw [iteratedDeriv_succ']; simp [deriv_const', sq_nonneg Ψ]
  | insert a s ha ih =>
    obtain ⟨hfa_cd, hQ_cd⟩ := contDiff_finset_prod_tail a s f hf_cd
    simp_rw [Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha, pow_succ']
    rcases hf_bd a (Finset.mem_insert_self a s) with ⟨fa0, fa1, fa2, fa3, fa4, fa5, faL⟩
    rcases ih (fun q hq ↦ hf_cd q (Finset.mem_insert_of_mem hq))
      (fun q hq ↦ hf_bd q (Finset.mem_insert_of_mem hq)) with
      ⟨Q0, Q1, Q2, Q3, Q4, Q5, QL⟩
    set B : ℝ := (32 * K) ^ s.card
    have hB0 : 0 ≤ B := by positivity
    have hK0 : 0 ≤ K := by linarith
    have hKB : 0 ≤ K * B := mul_nonneg hK0 hB0
    have hKBΨ : 0 ≤ K * B * Ψ := mul_nonneg hKB hΨ0.le
    have hKBΨ2 : 0 ≤ K * B * Ψ ^ 2 := mul_nonneg hKB (sq_nonneg Ψ)
    have hΨsq_le : Ψ ^ 2 ≤ Ψ := by nlinarith
    have hΨsq_one : Ψ ^ 2 ≤ 1 := by nlinarith
    have hm10 : ∀ {u v : ℝ}, |u| ≤ K * Ψ → |v| ≤ B → |u * v| ≤ K * B * Ψ := by
      intro u v hu hv
      rw [abs_mul]
      calc |u| * |v| ≤ (K * Ψ) * B := mul_le_mul hu hv (abs_nonneg _) (by positivity)
        _ = K * B * Ψ := by ring
    have hm01 : ∀ {u v : ℝ}, |u| ≤ K → |v| ≤ B * Ψ → |u * v| ≤ K * B * Ψ := by
      intro u v hu hv
      rw [abs_mul]
      calc |u| * |v| ≤ K * (B * Ψ) := mul_le_mul hu hv (abs_nonneg _) hK0
        _ = K * B * Ψ := by ring
    have hm11_Ψ2 : ∀ {u v : ℝ}, |u| ≤ K * Ψ → |v| ≤ B * Ψ → |u * v| ≤ K * B * Ψ ^ 2 := by
      intro u v hu hv
      rw [abs_mul]
      calc |u| * |v| ≤ (K * Ψ) * (B * Ψ) := mul_le_mul hu hv (abs_nonneg _) (by positivity)
        _ = K * B * Ψ ^ 2 := by ring
    have hm11_Ψ : ∀ {c u v : ℝ}, 0 ≤ c → |u| ≤ K * Ψ → |v| ≤ B * Ψ →
        |c * u * v| ≤ c * (K * B * Ψ) := by
      intro c u v hc hu hv
      rw [mul_assoc, abs_mul, abs_of_nonneg hc]
      have h1 : K * B * Ψ ^ 2 ≤ K * B * Ψ := mul_le_mul_of_nonneg_left hΨsq_le hKB
      exact mul_le_mul_of_nonneg_left ((hm11_Ψ2 hu hv).trans h1) hc
    have hm11_1 : ∀ {c u v : ℝ}, 0 ≤ c → |u| ≤ K * Ψ → |v| ≤ B * Ψ →
        |c * u * v| ≤ c * (K * B) := by
      intro c u v hc hu hv
      rw [mul_assoc, abs_mul, abs_of_nonneg hc]
      have h1 : K * B * Ψ ^ 2 ≤ K * B := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hΨsq_one hKB
      exact mul_le_mul_of_nonneg_left ((hm11_Ψ2 hu hv).trans h1) hc
    have h0 : |f a t * ∏ q ∈ s, f q t| ≤ 32 * K * B := by
      rw [abs_mul]; linarith [mul_le_mul fa0 Q0 (abs_nonneg _) hK0]
    have h1 : |iteratedDeriv 1 (fun u ↦ f a u * ∏ q ∈ s, f q u) t| ≤ 32 * K * B * Ψ := by
      rw [iteratedDeriv_fun_mul_one hfa_cd hQ_cd t]
      exact (abs_add_le _ _).trans (by linarith [hm10 fa1 Q0, hm01 fa0 Q1])
    have h2 : |iteratedDeriv 2 (fun u ↦ f a u * ∏ q ∈ s, f q u) t| ≤ 32 * K * B * Ψ := by
      rw [iteratedDeriv_fun_mul_two hfa_cd hQ_cd t]
      exact (abs_add3_le (hm10 fa2 Q0) (hm11_Ψ (by norm_num) fa1 Q1) (hm01 fa0 Q2)).trans
        (by linarith)
    have h3 : |iteratedDeriv 3 (fun u ↦ f a u * ∏ q ∈ s, f q u) t| ≤ 32 * K * B * Ψ := by
      rw [iteratedDeriv_fun_mul_three hfa_cd hQ_cd t]
      exact (abs_add4_le (hm10 fa3 Q0) (hm11_Ψ (by norm_num) fa2 Q1)
        (hm11_Ψ (by norm_num) fa1 Q2) (hm01 fa0 Q3)).trans (by linarith)
    have h4 : |iteratedDeriv 4 (fun u ↦ f a u * ∏ q ∈ s, f q u) t| ≤ 32 * K * B * Ψ := by
      rw [iteratedDeriv_fun_mul_four hfa_cd hQ_cd t]
      exact (abs_add5_le (hm10 fa4 Q0) (hm11_Ψ (by norm_num) fa3 Q1)
        (hm11_Ψ (by norm_num) fa2 Q2) (hm11_Ψ (by norm_num) fa1 Q3) (hm01 fa0 Q4)).trans
        (by linarith)
    have h5 : |iteratedDeriv 5 (fun u ↦ f a u * ∏ q ∈ s, f q u) t| ≤ 32 * K * B := by
      rw [iteratedDeriv_fun_mul_five hfa_cd hQ_cd t]
      have t1 : |iteratedDeriv 5 (f a) t * ∏ q ∈ s, f q t| ≤ K * B := by
        rw [abs_mul]; exact mul_le_mul fa5 Q0 (abs_nonneg _) hK0
      have t6 : |f a t * iteratedDeriv 5 (fun u ↦ ∏ q ∈ s, f q u) t| ≤ K * B := by
        rw [abs_mul]; exact mul_le_mul fa0 Q5 (abs_nonneg _) hK0
      exact (abs_add6_le t1 (hm11_1 (by norm_num) fa4 Q1) (hm11_1 (by norm_num) fa3 Q2)
        (hm11_1 (by norm_num) fa2 Q3) (hm11_1 (by norm_num) fa1 Q4) t6).trans (by linarith)
    have hL : |iteratedDeriv 3 (fun u ↦ f a u * ∏ q ∈ s, f q u) t -
        ∑ r ∈ insert a s, L r * ∏ q ∈ (insert a s).erase r, f q t| ≤ 32 * K * B * Ψ ^ 2 := by
      have hsum : ∑ r ∈ insert a s, L r * ∏ q ∈ (insert a s).erase r, f q t =
          L a * (∏ q ∈ s, f q t) + f a t * ∑ r ∈ s, L r * ∏ q ∈ s.erase r, f q t := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hra : r ≠ a := fun h ↦ ha (h ▸ hr)
        rw [Finset.erase_insert_of_ne hra.symm,
          Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
        ring
      rw [iteratedDeriv_fun_mul_three hfa_cd hQ_cd t, hsum]
      set S := ∑ r ∈ s, L r * ∏ q ∈ s.erase r, f q t
      have hrearr : (iteratedDeriv 3 (f a) t * (∏ q ∈ s, f q t) +
          3 * iteratedDeriv 2 (f a) t * iteratedDeriv 1 (fun u ↦ ∏ q ∈ s, f q u) t +
          3 * iteratedDeriv 1 (f a) t * iteratedDeriv 2 (fun u ↦ ∏ q ∈ s, f q u) t +
          f a t * iteratedDeriv 3 (fun u ↦ ∏ q ∈ s, f q u) t) -
          (L a * (∏ q ∈ s, f q t) + f a t * S) =
          (iteratedDeriv 3 (f a) t - L a) * (∏ q ∈ s, f q t) +
          3 * (iteratedDeriv 2 (f a) t * iteratedDeriv 1 (fun u ↦ ∏ q ∈ s, f q u) t) +
          3 * (iteratedDeriv 1 (f a) t * iteratedDeriv 2 (fun u ↦ ∏ q ∈ s, f q u) t) +
          f a t * (iteratedDeriv 3 (fun u ↦ ∏ q ∈ s, f q u) t - S) := by ring
      rw [hrearr]
      have t1 : |(iteratedDeriv 3 (f a) t - L a) * ∏ q ∈ s, f q t| ≤ K * B * Ψ ^ 2 := by
        rw [abs_mul]
        calc _ ≤ (K * Ψ ^ 2) * B := mul_le_mul faL Q0 (abs_nonneg _) (by positivity)
          _ = K * B * Ψ ^ 2 := by ring
      have t2 : |3 * (iteratedDeriv 2 (f a) t *
          iteratedDeriv 1 (fun u ↦ ∏ q ∈ s, f q u) t)| ≤ 3 * (K * B * Ψ ^ 2) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left (hm11_Ψ2 fa2 Q1) (by norm_num)
      have t3 : |3 * (iteratedDeriv 1 (f a) t *
          iteratedDeriv 2 (fun u ↦ ∏ q ∈ s, f q u) t)| ≤ 3 * (K * B * Ψ ^ 2) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left (hm11_Ψ2 fa1 Q2) (by norm_num)
      have t4 : |f a t * (iteratedDeriv 3 (fun u ↦ ∏ q ∈ s, f q u) t - S)| ≤
          K * B * Ψ ^ 2 := by
        rw [abs_mul]
        calc _ ≤ K * (B * Ψ ^ 2) := mul_le_mul fa0 QL (abs_nonneg _) hK0
          _ = K * B * Ψ ^ 2 := by ring
      exact (abs_add4_le t1 t2 t3 t4).trans (by linarith)
    exact ⟨h0, h1, h2, h3, h4, h5, hL⟩

end DerivativeBounds

end ProbabilityTheory
