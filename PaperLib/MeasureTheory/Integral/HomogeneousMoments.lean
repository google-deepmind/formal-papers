module

public import PaperLib.MeasureTheory.Integral.BathtubPrinciple
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Homogeneous Sublevel-Set Moments and Closed-Form $\ell^p$-Ball Moments

Lasserre's homogeneous moment theorem relating Lebesgue monomial integrals over the unit sublevel
set $\{x \in \mathbb{R}^n : h(x) \le 1\}$ of a positively homogeneous function $h$ to exponential
integrals over $\mathbb{R}^n$, together with sign rigidity of the homogeneity degree and
closed-form Gamma and Beta formulas for all monomial moments and volumes of unit and scaled
$\ell^p$ balls in $\mathbb{R}^n$.

## Main declarations

- `MeasureTheory.IsPositivelyHomogeneousOffZero`: positive homogeneity off the origin, bridged to
  `MeasureTheory.IsPositivelyHomogeneous` (`IsPositivelyHomogeneous.isPositivelyHomogeneousOffZero`,
  `IsPositivelyHomogeneousOffZero.isPositivelyHomogeneous_of_map_zero`).
- `MeasureTheory.monomialEval`, `MeasureTheory.homogeneousSublevelSet`,
  `MeasureTheory.lpNormPow`, `MeasureTheory.unitLpBall`: multivariate monomials, homogeneous unit
  sublevel sets, $\ell^p$-norm powers, and unit $\ell^p$ balls on `EuclideanSpace ℝ (Fin n)`.
- `MeasureTheory.isCompact_unitLpBall`, `MeasureTheory.volume_unitLpBall_lt_top`: compactness and
  finite Lebesgue measure of the unit $\ell^p$ ball for $p > 0$.
- `MeasureTheory.pos_of_isPositivelyHomogeneousOffZero_of_volume_lt_top`: sign rigidity forcing
  $d > 0$ whenever $n \ge 1$, $d \ne 0$, and $\lambda(\{x : h(x) \le 1\}) < \infty$.
- `MeasureTheory.integrable_monomialEval_mul_exp_neg_iff_integrableOn`,
  `MeasureTheory.setIntegral_homogeneousSublevelSet_monomialEval_eq`,
  `MeasureTheory.setIntegral_homogeneousSublevelSet_monomialEval_eq_of_ne_zero`: Lasserre's
  integrability equivalence and homogeneous moment identity.
- `MeasureTheory.integral_monomialEval_mul_exp_neg_lpNormPow_eq_prod`,
  `MeasureTheory.integral_pow_mul_exp_neg_rpow_abs_eq_zero_of_odd`,
  `MeasureTheory.integral_pow_mul_exp_neg_rpow_abs_eq_gamma_mul_of_even`,
  `MeasureTheory.integral_pow_mul_exp_neg_rpow_abs_eq_of_even`: coordinate factorization and
  one-dimensional odd/even exponential moments.
- `MeasureTheory.setIntegral_unitLpBall_monomialEval_eq_zero_of_odd`,
  `MeasureTheory.setIntegral_unitLpBall_monomialEval_eq_of_even`,
  `MeasureTheory.volume_real_unitLpBall`, `MeasureTheory.volume_real_smul_unitLpBall`,
  `MeasureTheory.setIntegral_unitLpBall_two_monomialEval_two_mul_eq_beta`,
  `MeasureTheory.volume_real_unitLpBall_two_four`: closed-form $\ell^p$-ball moments, volumes,
  bivariate Beta representation, and bivariate $\ell^4$-disk area.
-/

@[expose] public section

open Finset MeasureTheory Real Set
open scoped Pointwise

namespace MeasureTheory

/-! ### Positive homogeneity off zero -/

section HomogeneityOffZero

variable {E : Type*}

/-- A function $h : E \to \mathbb{R}$ is positively homogeneous off zero of degree
$d \in \mathbb{R}$ if $h(t \cdot x) = t^d h(x)$ for all $x \ne 0$ and all $t > 0$. -/
def IsPositivelyHomogeneousOffZero [Zero E] [SMul ℝ E] (d : ℝ) (h : E → ℝ) : Prop :=
  ∀ ⦃x : E⦄, x ≠ 0 → ∀ ⦃t : ℝ⦄, 0 < t → h (t • x) = t ^ d * h x

lemma isPositivelyHomogeneousOffZero_def [Zero E] [SMul ℝ E] (d : ℝ) (h : E → ℝ) :
    IsPositivelyHomogeneousOffZero d h =
      (∀ ⦃x : E⦄, x ≠ 0 → ∀ ⦃t : ℝ⦄, 0 < t → h (t • x) = t ^ d * h x) := rfl

@[simp, grind =] lemma isPositivelyHomogeneousOffZero_iff [Zero E] [SMul ℝ E]
    {d : ℝ} {h : E → ℝ} :
    IsPositivelyHomogeneousOffZero d h ↔
      ∀ ⦃x : E⦄, x ≠ 0 → ∀ ⦃t : ℝ⦄, 0 < t → h (t • x) = t ^ d * h x := Iff.rfl

/-- Global positive homogeneity (`IsPositivelyHomogeneous`) implies positive homogeneity off
zero. -/
lemma IsPositivelyHomogeneous.isPositivelyHomogeneousOffZero [Zero E] [SMul ℝ E]
    {d : ℝ} {h : E → ℝ} (hh : IsPositivelyHomogeneous d h) :
    IsPositivelyHomogeneousOffZero d h :=
  fun x _ _ ht ↦ hh ht x

/-- If $h$ is positively homogeneous off zero of degree $d$ and $h(0) = 0$, then $h$ is globally
positively homogeneous of degree $d$. -/
lemma IsPositivelyHomogeneousOffZero.isPositivelyHomogeneous_of_map_zero
    [Zero E] [SMulZeroClass ℝ E] {d : ℝ} {h : E → ℝ}
    (hh : IsPositivelyHomogeneousOffZero d h) (h0 : h 0 = 0) :
    IsPositivelyHomogeneous d h := by
  intro t ht x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero, h0, mul_zero]
  · exact hh hx ht

/-- For $d > 0$, a function is globally positively homogeneous of degree $d$ if and only if it is
positively homogeneous off zero of degree $d$ and vanishes at $0$. -/
lemma isPositivelyHomogeneous_iff_offZero_and_map_zero [Zero E] [SMulZeroClass ℝ E]
    {d : ℝ} (hd : 0 < d) {h : E → ℝ} :
    IsPositivelyHomogeneous d h ↔ IsPositivelyHomogeneousOffZero d h ∧ h 0 = 0 :=
  ⟨fun hh ↦ ⟨hh.isPositivelyHomogeneousOffZero, hh.map_zero hd⟩,
    fun ⟨hh, h0⟩ ↦ hh.isPositivelyHomogeneous_of_map_zero h0⟩

/-- Pointwise sum of functions positively homogeneous off zero of degree $d$. -/
lemma IsPositivelyHomogeneousOffZero.add [Zero E] [SMul ℝ E] {d : ℝ} {f g : E → ℝ}
    (hf : IsPositivelyHomogeneousOffZero d f) (hg : IsPositivelyHomogeneousOffZero d g) :
    IsPositivelyHomogeneousOffZero d (fun x ↦ f x + g x) :=
  fun _ hx _ ht ↦ by simp only [hf hx ht, hg hx ht, mul_add]

/-- Scalar multiple of a function positively homogeneous off zero of degree $d$. -/
lemma IsPositivelyHomogeneousOffZero.const_mul [Zero E] [SMul ℝ E] {d c : ℝ} {h : E → ℝ}
    (hh : IsPositivelyHomogeneousOffZero d h) :
    IsPositivelyHomogeneousOffZero d (fun x ↦ c * h x) :=
  fun _ hx _ ht ↦ by simp only [hh hx ht, mul_left_comm]

/-- Positive non-vacuity witness for `IsPositivelyHomogeneousOffZero` on any nontrivial normed
space. -/
theorem exists_isPositivelyHomogeneousOffZero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (d : ℝ) : ∃ h : E → ℝ, h ≠ 0 ∧ IsPositivelyHomogeneousOffZero d h :=
  let ⟨h, hne, hh⟩ := exists_isPositivelyHomogeneous E d
  ⟨h, hne, hh.isPositivelyHomogeneousOffZero⟩

/-- Negative non-tautology witness for `IsPositivelyHomogeneousOffZero`: on any nontrivial real
vector space, the constant function $1$ is not positively homogeneous off zero of degree
$d \ne 0$. -/
theorem exists_not_isPositivelyHomogeneousOffZero (E : Type*) [Zero E] [SMul ℝ E] [Nontrivial E]
    {d : ℝ} (hd : d ≠ 0) : ∃ h : E → ℝ, h ≠ 0 ∧ ¬ IsPositivelyHomogeneousOffZero d h := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 x), fun hh ↦ ?_⟩
  have h2 := hh hx zero_lt_two
  rw [mul_one] at h2
  rcases hd.lt_or_gt with hd_neg | hd_pos
  · exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hd_neg).ne h2.symm
  · exact (Real.one_lt_rpow one_lt_two hd_pos).ne' h2.symm

end HomogeneityOffZero

/-! ### Monomials, homogeneous sublevel sets, and $\ell^p$ balls -/

section MonomialsAndLpBalls

/-- Evaluation of the multivariate monomial $x^k = \prod_{i=1}^n x_i^{k_i}$ on
`EuclideanSpace ℝ (Fin n)`. -/
def monomialEval {n : ℕ} (k : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, x i ^ k i

lemma monomialEval_def {n : ℕ} (k : Fin n → ℕ) :
    monomialEval k = fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, x i ^ k i := rfl

@[simp, grind =] lemma monomialEval_apply {n : ℕ} (k : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : monomialEval k x = ∏ i : Fin n, x i ^ k i := rfl

@[grind =] lemma monomialEval_zero_exp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    monomialEval (0 : Fin n → ℕ) x = 1 := by simp [monomialEval_apply]

lemma monomialEval_smul {n : ℕ} (k : Fin n → ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    monomialEval k (t • x) = t ^ (∑ i : Fin n, k i) * monomialEval k x := by
  simp only [monomialEval_apply, PiLp.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum]

/-- Every multivariate monomial is positively homogeneous of degree $\sum_i k_i$. -/
lemma isPositivelyHomogeneous_monomialEval {n : ℕ} (k : Fin n → ℕ) :
    IsPositivelyHomogeneous ((∑ i : Fin n, k i : ℕ) : ℝ) (monomialEval k) := fun _ _ x ↦ by
  rw [monomialEval_smul, Real.rpow_natCast]

/-- Every multivariate monomial is continuous on `EuclideanSpace ℝ (Fin n)`. -/
lemma continuous_monomialEval {n : ℕ} (k : Fin n → ℕ) : Continuous (monomialEval k) := by
  rw [monomialEval_def]; fun_prop

/-- Every multivariate monomial is Borel measurable on `EuclideanSpace ℝ (Fin n)`. -/
lemma measurable_monomialEval {n : ℕ} (k : Fin n → ℕ) : Measurable (monomialEval k) :=
  (continuous_monomialEval k).measurable

/-- The unit sublevel set $\{x \in \mathbb{R}^n : h(x) \le 1\}$ associated to $h$. -/
def homogeneousSublevelSet {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | h x ≤ 1}

lemma homogeneousSublevelSet_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    homogeneousSublevelSet h = {x | h x ≤ 1} := rfl

@[simp, grind =] lemma mem_homogeneousSublevelSet_iff {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ homogeneousSublevelSet h ↔ h x ≤ 1 := Iff.rfl

lemma measurableSet_homogeneousSublevelSet {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Measurable h) : MeasurableSet (homogeneousSublevelSet h) := hh measurableSet_Iic

lemma isClosed_homogeneousSublevelSet {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Continuous h) : IsClosed (homogeneousSublevelSet h) := isClosed_le hh continuous_const

/-- The $\ell^p$-norm power $x \mapsto \sum_{i=1}^n |x_i|^p$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lpNormPow {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i| ^ p

lemma lpNormPow_def {n : ℕ} (p : ℝ) :
    (lpNormPow p : EuclideanSpace ℝ (Fin n) → ℝ) = fun x ↦ ∑ i : Fin n, |x i| ^ p := rfl

@[simp, grind =] lemma lpNormPow_apply {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpNormPow p x = ∑ i : Fin n, |x i| ^ p := rfl

lemma lpNormPow_nonneg {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lpNormPow p x :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

lemma lpNormPow_zero {n : ℕ} {p : ℝ} (hp : 0 < p) :
    lpNormPow p (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [lpNormPow_apply, Real.zero_rpow hp.ne']

/-- For every $p \in \mathbb{R}$, `lpNormPow p` is positively homogeneous of degree $p$. -/
lemma isPositivelyHomogeneous_lpNormPow {n : ℕ} (p : ℝ) :
    IsPositivelyHomogeneous p (lpNormPow p : EuclideanSpace ℝ (Fin n) → ℝ) := fun _ ht x ↦ by
  simp only [lpNormPow_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht,
    Real.mul_rpow ht.le (abs_nonneg _), mul_sum]

/-- For $p \ge 0$, `lpNormPow p` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
lemma continuous_lpNormPow {n : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Continuous (lpNormPow p : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [lpNormPow_def]; fun_prop (disch := intro _; exact Or.inr hp)

/-- The unit $\ell^p$ ball $B_p^n = \{x \in \mathbb{R}^n : \sum_{i=1}^n |x_i|^p \le 1\}$. -/
noncomputable def unitLpBall (n : ℕ) (p : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  homogeneousSublevelSet (lpNormPow p)

lemma unitLpBall_def (n : ℕ) (p : ℝ) :
    unitLpBall n p = homogeneousSublevelSet (lpNormPow p) := rfl

@[simp, grind =] lemma mem_unitLpBall_iff {n : ℕ} {p : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitLpBall n p ↔ ∑ i : Fin n, |x i| ^ p ≤ 1 := Iff.rfl

/-- Positive membership witness: for $p > 0$, the origin belongs to `unitLpBall n p`. -/
lemma zero_mem_unitLpBall (n : ℕ) {p : ℝ} (hp : 0 < p) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ unitLpBall n p := by
  simp [mem_unitLpBall_iff, Real.zero_rpow hp.ne']

/-- Negative membership witness: for $n \ge 1$ and $p > 0$, $2 e_0 \notin B_p^n$. -/
lemma exists_not_mem_unitLpBall (n : ℕ) [NeZero n] {p : ℝ} (hp : 0 < p) :
    ∃ x : EuclideanSpace ℝ (Fin n), x ∉ unitLpBall n p := by
  refine ⟨EuclideanSpace.single (0 : Fin n) (2 : ℝ), ?_⟩
  rw [mem_unitLpBall_iff, not_le, Finset.sum_eq_single (0 : Fin n)]
  · simpa [EuclideanSpace.single] using Real.one_lt_rpow one_lt_two hp
  · intro i _ hi; simp [EuclideanSpace.single, hi, Real.zero_rpow hp.ne']
  · intro h0; exact (h0 (mem_univ _)).elim

lemma abs_apply_le_one_of_mem_unitLpBall {n : ℕ} {p : ℝ} (hp : 0 < p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitLpBall n p) (i : Fin n) : |x i| ≤ 1 := by
  have hle : |x i| ^ p ≤ 1 :=
    (Finset.single_le_sum (f := fun j : Fin n ↦ |x j| ^ p)
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (mem_univ i)).trans hx
  by_contra hgt; push Not at hgt; exact not_lt_of_ge hle (Real.one_lt_rpow hgt hp)

lemma isClosed_unitLpBall (n : ℕ) {p : ℝ} (hp : 0 ≤ p) : IsClosed (unitLpBall n p) :=
  isClosed_homogeneousSublevelSet (continuous_lpNormPow hp)

lemma unitLpBall_subset_closedBall (n : ℕ) {p : ℝ} (hp : 0 < p) :
    unitLpBall n p ⊆ Metric.closedBall 0 √(n : ℝ) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖x i‖ ^ 2
      ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]
        have habs := abs_apply_le_one_of_mem_unitLpBall hp hx i
        nlinarith [abs_nonneg (x i)]
    _ = (n : ℝ) := by simp

/-- For $p > 0$, the unit $\ell^p$ ball `unitLpBall n p` is compact. -/
theorem isCompact_unitLpBall (n : ℕ) {p : ℝ} (hp : 0 < p) : IsCompact (unitLpBall n p) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) √(n : ℝ)).of_isClosed_subset
    (isClosed_unitLpBall n hp.le) (unitLpBall_subset_closedBall n hp)

/-- For $p > 0$, the unit $\ell^p$ ball `unitLpBall n p` has finite Lebesgue measure. -/
theorem volume_unitLpBall_lt_top (n : ℕ) {p : ℝ} (hp : 0 < p) : volume (unitLpBall n p) < ⊤ :=
  (isCompact_unitLpBall n hp).measure_lt_top

end MonomialsAndLpBalls

/-! ### Sign rigidity of the homogeneity degree -/

section SignRigidity

/-- **Sign rigidity for positively homogeneous functions with finite sublevel volume**: in dimension
$n \ge 1$, if $h : \mathbb{R}^n \to \mathbb{R}$ is positively homogeneous off zero of degree
$d \ne 0$ and $\lambda(\{x : h(x) \le 1\}) < \infty$, then $d > 0$. -/
theorem pos_of_isPositivelyHomogeneousOffZero_of_volume_lt_top {n : ℕ} [NeZero n] {d : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hd : d ≠ 0) (hh : IsPositivelyHomogeneousOffZero d h)
    (hvol : volume (homogeneousSublevelSet h) < ⊤) : 0 < d := by
  by_contra hnot
  have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hnot) hd
  set B := homogeneousSublevelSet h
  have hcover : (Set.univ \ {(0 : EuclideanSpace ℝ (Fin n))}) ⊆
      ⋃ m : ℕ, (((m : ℝ) + 1)⁻¹) • B := by
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx
    have htend : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ d * h x) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ d) Filter.atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (neg_pos.mpr hd_neg)).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
          fun m ↦ by simp [Function.comp_apply, neg_neg]
      simpa using h1.mul_const (h x)
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hm_pos.ne'), inv_inv]
    change h (((m : ℝ) + 1) • x) ≤ 1
    rw [hh hx0 hm_pos]; exact hm.le
  have hB_pos : volume B ≠ 0 := fun hB0 ↦ by
    have hunion0 : volume (⋃ m : ℕ, (((m : ℝ) + 1)⁻¹) • B) = 0 :=
      measure_iUnion_null fun m ↦ by rw [Measure.addHaar_smul, hB0, mul_zero]
    have huniv : volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      rw [← Set.sdiff_union_of_subset (Set.subset_univ ({0} : Set _))]
      exact le_antisymm ((measure_union_le _ _).trans
        (by rw [measure_mono_null hcover hunion0, measure_singleton, add_zero])) bot_le
    exact ENNReal.zero_ne_top (huniv.symm.trans (measure_univ_of_isAddLeftInvariant volume))
  have h2sub : (2 : ℝ) • (B \ {0}) ⊆ B := by
    rintro y ⟨x, ⟨hxB, hx0⟩, rfl⟩
    change h ((2 : ℝ) • x) ≤ 1
    rw [hh (by simpa using hx0) zero_lt_two]
    have h2d_le : (2 : ℝ) ^ d ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hd_neg).le
    rcases le_or_gt (h x) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos zero_lt_two d).le hneg).trans
        zero_le_one
    · exact (mul_le_of_le_one_left hpos.le h2d_le).trans hxB
  have hle : volume ((2 : ℝ) • (B \ {0})) ≤ volume B := measure_mono h2sub
  rw [Measure.addHaar_smul, measure_sdiff_null (measure_singleton _), finrank_euclideanSpace_fin]
    at hle
  have h2pow_gt : (1 : ENNReal) < ENNReal.ofReal |(2 : ℝ) ^ n| := by
    rw [abs_of_pos (pow_pos zero_lt_two n), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos zero_lt_two n)).mpr
      (one_lt_pow₀ one_lt_two (NeZero.ne n))
  have hstrict : volume B < ENNReal.ofReal |(2 : ℝ) ^ n| * volume B := by
    rw [mul_comm]; simpa only [mul_one] using ENNReal.mul_lt_mul_right hB_pos hvol.ne h2pow_gt
  exact not_lt_of_ge hle hstrict

end SignRigidity

/-! ### Lasserre's homogeneous moment theorem -/

section LasserreMoment

private lemma Ioi_zero_inter_Ici_ae_eq {a : ℝ} (ha : 0 ≤ a) :
    Set.Ioi (0 : ℝ) ∩ Set.Ici a =ᵐ[volume] Set.Ioi a := by
  have hsub : Set.Ioi a ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici a := fun t ht ↦ ⟨ha.trans_lt ht, ht.le⟩
  have hdiff : (Set.Ioi (0 : ℝ) ∩ Set.Ici a) \ Set.Ioi a ⊆ {a} := by
    rintro t ⟨⟨_, hle⟩, hnot⟩; rw [Set.mem_Ioi, not_lt] at hnot; exact le_antisymm hnot hle
  exact ae_eq_set.mpr
    ⟨measure_mono_null hdiff (measure_singleton a),
      measure_mono_null (fun t ht ↦ (ht.2 (hsub ht.1)).elim) measure_empty⟩

private lemma sublevel_eq_smul_homogeneousSublevelSet {n : ℕ} {d : ℝ} (hd : 0 < d)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsPositivelyHomogeneousOffZero d h) (h0 : h 0 = 0)
    {t : ℝ} (ht : 0 < t) :
    {x : EuclideanSpace ℝ (Fin n) | h x ≤ t} = (t ^ d⁻¹) • homogeneousSublevelSet h := by
  have hr_pos : 0 < t ^ d⁻¹ := Real.rpow_pos_of_pos ht d⁻¹
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', mem_homogeneousSublevelSet_iff,
    Set.mem_ofPred_eq]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero, h0]; exact ⟨fun _ ↦ zero_le_one, fun _ ↦ ht.le⟩
  · rw [hh hx (inv_pos.mpr hr_pos), Real.inv_rpow hr_pos.le, ← Real.rpow_mul ht.le,
      inv_mul_cancel₀ hd.ne', Real.rpow_one, inv_mul_le_iff₀ ht, mul_one]

private lemma integral_Ioi_rpow_mul_exp_neg {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ s * exp (-t)) = Gamma (1 + s) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (by linarith) zero_lt_one
  rw [add_sub_cancel_right, one_div, inv_one, Real.one_rpow, one_mul, add_comm s 1] at h1
  simpa only [one_mul] using h1

private lemma lintegral_indicator_exp_neg {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (h_nonneg : ∀ x, 0 ≤ h x) (k : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (∫⁻ t in Set.Ioi (0 : ℝ),
      Set.indicator {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ p.2}
        (fun p ↦ ENNReal.ofReal (|monomialEval k p.1| * exp (-p.2))) (x, t)) =
      ENNReal.ofReal |monomialEval k x * exp (-h x)| := by
  have hIoi : (∫⁻ t in Set.Ioi (h x), ENNReal.ofReal (exp (-t))) =
      ENNReal.ofReal (exp (-h x)) := by
    have hint : IntegrableOn (fun t : ℝ ↦ exp (-t)) (Set.Ioi (h x)) := by
      simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (h x)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t ↦ (exp_pos (-t)).le),
      integral_exp_neg_Ioi]
  have hind : (fun t : ℝ ↦ Set.indicator {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ p.2}
      (fun p ↦ ENNReal.ofReal (|monomialEval k p.1| * exp (-p.2))) (x, t)) =
      Set.indicator (Set.Ici (h x)) (fun t ↦ ENNReal.ofReal (|monomialEval k x| * exp (-t))) := by
    ext t; by_cases ht : h x ≤ t <;> simp [ht]
  rw [hind, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Set.inter_comm, setLIntegral_congr (Ioi_zero_inter_Ici_ae_eq (h_nonneg x)),
    abs_mul, abs_of_pos (exp_pos _), ENNReal.ofReal_mul (abs_nonneg _), ← hIoi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext t; rw [ENNReal.ofReal_mul (abs_nonneg _)]

private lemma setIntegral_sublevel_monomialEval {n : ℕ} {d : ℝ} (hd : 0 < d)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsPositivelyHomogeneousOffZero d h) (h0 : h 0 = 0)
    (k : Fin n → ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x in {x : EuclideanSpace ℝ (Fin n) | h x ≤ t}, monomialEval k x) =
      t ^ ((n + ∑ i : Fin n, k i : ℝ) / d) *
        ∫ y in homogeneousSublevelSet h, monomialEval k y := by
  have hr_pos : 0 < t ^ d⁻¹ := Real.rpow_pos_of_pos ht d⁻¹
  rw [sublevel_eq_smul_homogeneousSublevelSet hd hh h0 ht]
  have hcomp := Measure.setIntegral_comp_smul_of_pos volume (monomialEval k)
    (homogeneousSublevelSet h) hr_pos
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  have hscaled : (∫ x in (t ^ d⁻¹) • homogeneousSublevelSet h, monomialEval k x) =
      (t ^ d⁻¹) ^ n * ∫ y in homogeneousSublevelSet h, monomialEval k ((t ^ d⁻¹) • y) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_pos hr_pos n).ne', one_mul]
  rw [hscaled]
  simp_rw [monomialEval_smul, integral_const_mul]
  rw [← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast (t ^ d⁻¹) n, ← Real.rpow_natCast (t ^ d⁻¹) (∑ i : Fin n, k i),
    ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
  congr 1; push_cast; ring

private lemma setLIntegral_sublevel_abs_monomialEval {n : ℕ} {d : ℝ} (hd : 0 < d)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsPositivelyHomogeneousOffZero d h)
    (hh_meas : Measurable h) (h0 : h 0 = 0) (k : Fin n → ℕ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | h x ≤ t}, ENNReal.ofReal |monomialEval k x|) =
      ENNReal.ofReal (t ^ ((n + ∑ i : Fin n, k i : ℝ) / d)) *
        ∫⁻ y in homogeneousSublevelSet h, ENNReal.ofReal |monomialEval k y| := by
  have hr_pos : 0 < t ^ d⁻¹ := Real.rpow_pos_of_pos ht d⁻¹
  rw [sublevel_eq_smul_homogeneousSublevelSet hd hh h0 ht]
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smul (Units.mk0 (t ^ d⁻¹) hr_pos.ne')).toMeasurableEquiv
  have hpre : e ⁻¹' ((t ^ d⁻¹) • homogeneousSublevelSet h) = homogeneousSublevelSet h := by
    ext y; exact Set.smul_mem_smul_set_iff₀ hr_pos.ne' (homogeneousSublevelSet h) y
  have hmeas_sB : MeasurableSet ((t ^ d⁻¹) • homogeneousSublevelSet h) := by
    rw [← sublevel_eq_smul_homogeneousSublevelSet hd hh h0 ht]; exact hh_meas measurableSet_Iic
  have h1 := lintegral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (Set.indicator ((t ^ d⁻¹) • homogeneousSublevelSet h)
      (fun x ↦ ENNReal.ofReal |monomialEval k x|)) e
  rw [show Measure.map e (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal |((t ^ d⁻¹) ^ n)⁻¹| • volume by
        change Measure.map (fun y ↦ (t ^ d⁻¹) • y) volume = _
        rw [Measure.map_addHaar_smul volume hr_pos.ne', finrank_euclideanSpace_fin],
    lintegral_smul_measure, lintegral_indicator hmeas_sB, smul_eq_mul] at h1
  have hcomp_ind : (fun x ↦ Set.indicator ((t ^ d⁻¹) • homogeneousSublevelSet h)
      (fun x ↦ ENNReal.ofReal |monomialEval k x|) (e x)) =
      Set.indicator (homogeneousSublevelSet h)
        (fun y ↦ ENNReal.ofReal ((t ^ d⁻¹) ^ (∑ i : Fin n, k i)) *
          ENNReal.ofReal |monomialEval k y|) := by
    ext y
    by_cases hy : y ∈ homogeneousSublevelSet h
    · have hey : e y ∈ (t ^ d⁻¹) • homogeneousSublevelSet h := by rwa [← Set.mem_preimage, hpre]
      rw [Set.indicator_of_mem hey, Set.indicator_of_mem hy]
      change ENNReal.ofReal |monomialEval k ((t ^ d⁻¹) • y)| = _
      rw [monomialEval_smul, abs_mul, abs_of_pos (pow_pos hr_pos _),
        ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
    · have hey : e y ∉ (t ^ d⁻¹) • homogeneousSublevelSet h := by rwa [← Set.mem_preimage, hpre]
      rw [Set.indicator_of_notMem hey, Set.indicator_of_notMem hy]
  rw [hcomp_ind, lintegral_indicator (measurableSet_homogeneousSublevelSet hh_meas),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have hc_pos : 0 < (t ^ d⁻¹) ^ n := pow_pos hr_pos n
  have hmul_cancel : ENNReal.ofReal ((t ^ d⁻¹) ^ n) * ENNReal.ofReal |((t ^ d⁻¹) ^ n)⁻¹| = 1 := by
    rw [abs_of_pos (inv_pos.mpr hc_pos), ← ENNReal.ofReal_mul hc_pos.le,
      mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
  calc (∫⁻ x in (t ^ d⁻¹) • homogeneousSublevelSet h, ENNReal.ofReal |monomialEval k x|)
      = ENNReal.ofReal ((t ^ d⁻¹) ^ n) * (ENNReal.ofReal |((t ^ d⁻¹) ^ n)⁻¹| *
          ∫⁻ x in (t ^ d⁻¹) • homogeneousSublevelSet h, ENNReal.ofReal |monomialEval k x|) := by
        rw [← mul_assoc, hmul_cancel, one_mul]
    _ = ENNReal.ofReal (t ^ ((n + ∑ i : Fin n, k i : ℝ) / d)) *
          ∫⁻ y in homogeneousSublevelSet h, ENNReal.ofReal |monomialEval k y| := by
        rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le]
        congr 2
        rw [← Real.rpow_natCast (t ^ d⁻¹) n, ← Real.rpow_natCast (t ^ d⁻¹) (∑ i : Fin n, k i),
          ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        congr 1; push_cast; ring

private lemma lintegral_abs_monomialEval_mul_exp_neg {n : ℕ} {d : ℝ} (hd : 0 < d)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsPositivelyHomogeneousOffZero d h)
    (hh_meas : Measurable h) (h_nonneg : ∀ x, 0 ≤ h x) (h0 : h 0 = 0) (k : Fin n → ℕ) :
    (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |monomialEval k x * exp (-h x)|) =
      ENNReal.ofReal (Gamma (1 + (n + ∑ i : Fin n, k i : ℝ) / d)) *
        ∫⁻ y in homogeneousSublevelSet h, ENNReal.ofReal |monomialEval k y| := by
  have hmeas_fn : Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
      Set.indicator {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ p.2}
        (fun p ↦ ENNReal.ofReal (|monomialEval k p.1| * exp (-p.2))) (x, t)) :=
    Measurable.indicator
      ((((continuous_abs.comp (continuous_monomialEval k)).measurable.comp measurable_fst).mul
        (measurable_exp.comp measurable_snd.neg)).ennreal_ofReal)
      (measurableSet_le (hh_meas.comp measurable_fst) measurable_snd)
  simp_rw [← lintegral_indicator_exp_neg h_nonneg k]
  rw [lintegral_lintegral_swap hmeas_fn.aemeasurable]
  set s : ℝ := (n + ∑ i : Fin n, k i : ℝ) / d
  have hs_nonneg : 0 ≤ s := by positivity
  have hgamma_lin : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ s * exp (-t))) =
      ENNReal.ofReal (Gamma (1 + s)) := by
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ s * exp (-t)) (Set.Ioi 0) := by
      simpa only [add_sub_cancel_right, one_mul] using
        TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < s + 1) zero_lt_one
    rw [← ofReal_integral_eq_lintegral_ofReal hint ?_, integral_Ioi_rpow_mul_exp_neg hs_nonneg]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (Real.rpow_nonneg ht.le s) (exp_pos _).le
  have hmeas_s : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ s * exp (-t)) := by fun_prop
  rw [← hgamma_lin, ← lintegral_mul_const _ hmeas_s]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  calc (∫⁻ x : EuclideanSpace ℝ (Fin n),
        Set.indicator {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ p.2}
          (fun p ↦ ENNReal.ofReal (|monomialEval k p.1| * exp (-p.2))) (x, t))
      = ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | h x ≤ t},
          ENNReal.ofReal (|monomialEval k x| * exp (-t)) := by
        rw [← lintegral_indicator (s := {x : EuclideanSpace ℝ (Fin n) | h x ≤ t})
          (hh_meas measurableSet_Iic)]
        refine lintegral_congr fun x ↦ ?_; by_cases hx : h x ≤ t <;> simp [hx]
    _ = ENNReal.ofReal (exp (-t)) *
          ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | h x ≤ t}, ENNReal.ofReal |monomialEval k x| := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext x; rw [mul_comm |monomialEval k x|, ENNReal.ofReal_mul (exp_pos _).le]
    _ = ENNReal.ofReal (t ^ s * exp (-t)) *
          ∫⁻ y in homogeneousSublevelSet h, ENNReal.ofReal |monomialEval k y| := by
        rw [setLIntegral_sublevel_abs_monomialEval hd hh hh_meas h0 k ht, ← mul_assoc,
          ← ENNReal.ofReal_mul (exp_pos _).le, mul_comm (exp (-t))]

/-- Integrability equivalence in Lasserre's homogeneous moment theorem: for $d > 0$ and nonnegative
measurable $h : \mathbb{R}^n \to \mathbb{R}$ positively homogeneous off zero of degree $d$ with
$h(0) = 0$, the exponential-weighted monomial $x \mapsto x^k e^{-h(x)}$ is integrable on
$\mathbb{R}^n$ if and only if $x^k$ is integrable on $\{x : h(x) \le 1\}$. -/
theorem integrable_monomialEval_mul_exp_neg_iff_integrableOn {n : ℕ} {d : ℝ} (hd : 0 < d)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsPositivelyHomogeneousOffZero d h)
    (hh_meas : Measurable h) (h_nonneg : ∀ x, 0 ≤ h x) (h0 : h 0 = 0) (k : Fin n → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ monomialEval k x * exp (-h x)) ↔
      IntegrableOn (monomialEval k) (homogeneousSublevelSet h) := by
  have hmeas_lhs : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ monomialEval k x * exp (-h x)) volume :=
    ((measurable_monomialEval k).mul (measurable_exp.comp hh_meas.neg)).aestronglyMeasurable
  have hmeas_rhs : AEStronglyMeasurable (monomialEval k)
      (volume.restrict (homogeneousSublevelSet h)) :=
    (measurable_monomialEval k).aestronglyMeasurable
  have hΓ_ne0 : ENNReal.ofReal (Gamma (1 + (n + ∑ i : Fin n, k i : ℝ) / d)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Gamma_pos_of_pos (by positivity))).ne'
  simp only [Integrable, IntegrableOn, hasFiniteIntegral_iff_norm, Real.norm_eq_abs, hmeas_lhs,
    hmeas_rhs, true_and, lintegral_abs_monomialEval_mul_exp_neg hd hh hh_meas h_nonneg h0 k]
  exact ⟨fun hlt ↦ (ENNReal.mul_lt_top_iff.mp hlt).elim (fun h ↦ h.2)
      (fun h ↦ h.elim (fun h0 ↦ (hΓ_ne0 h0).elim) (fun h0 ↦ h0 ▸ ENNReal.zero_lt_top)),
    fun hlt ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt⟩

/-- **Lasserre's homogeneous moment theorem (any dimension $n \in \mathbb{N}$ with $h(0) = 0$)**:
for $d > 0$, nonnegative measurable $h : \mathbb{R}^n \to \mathbb{R}$ positively homogeneous off
zero of degree $d$ with $h(0) = 0$, and any multi-index $k : \mathrm{Fin}\,n \to \mathbb{N}$,
$$\int_{\{h \le 1\}} x^k\,dx =
  \Gamma\!\left(1 + \frac{n + \sum_i k_i}{d}\right)^{-1} \int_{\mathbb{R}^n} x^k e^{-h(x)}\,dx.$$ -/
theorem setIntegral_homogeneousSublevelSet_monomialEval_eq_of_map_zero {n : ℕ} {d : ℝ}
    (hd : 0 < d) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsPositivelyHomogeneousOffZero d h)
    (hh_meas : Measurable h) (h_nonneg : ∀ x, 0 ≤ h x) (h0 : h 0 = 0) (k : Fin n → ℕ) :
    (∫ x in homogeneousSublevelSet h, monomialEval k x) =
      (Gamma (1 + (n + ∑ i : Fin n, k i : ℝ) / d))⁻¹ *
        ∫ x, monomialEval k x * exp (-h x) := by
  have hΓ_pos : 0 < Gamma (1 + (n + ∑ i : Fin n, k i : ℝ) / d) := Gamma_pos_of_pos (by positivity)
  by_cases hint_B : IntegrableOn (monomialEval k) (homogeneousSublevelSet h)
  · have hint_exp : Integrable (fun x ↦ monomialEval k x * exp (-h x)) :=
      (integrable_monomialEval_mul_exp_neg_iff_integrableOn hd hh hh_meas h_nonneg h0 k).mpr hint_B
    let R : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | h p.1 ≤ p.2}
    let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
      Set.indicator R (fun p ↦ monomialEval k p.1 * exp (-p.2)) (x, t)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F)
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (Measurable.indicator (((measurable_monomialEval k).comp measurable_fst).mul
        (measurable_exp.comp measurable_snd.neg))
        (measurableSet_le (hh_meas.comp measurable_fst) measurable_snd)).aestronglyMeasurable
    have hF_int : Integrable (Function.uncurry F)
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      refine ⟨hF_meas, ?_⟩
      rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hF_meas.norm.aemeasurable.ennreal_ofReal]
      have hnorm : ∀ x : EuclideanSpace ℝ (Fin n),
          (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ‖Function.uncurry F (x, t)‖) =
            ENNReal.ofReal |monomialEval k x * exp (-h x)| := fun x ↦ by
        rw [← lintegral_indicator_exp_neg h_nonneg k x]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        by_cases ht : (x, t) ∈ R
        · simp only [Function.uncurry_apply_pair, F]
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul,
            abs_of_pos (exp_pos (-t))]
        · simp only [Function.uncurry_apply_pair, F]
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero,
            ENNReal.ofReal_zero]
      simp_rw [hnorm]
      simpa only [hasFiniteIntegral_iff_norm, Real.norm_eq_abs] using hint_exp.2
    have hinner_x : ∀ x : EuclideanSpace ℝ (Fin n),
        (∫ t in Set.Ioi (0 : ℝ), F x t) = monomialEval k x * exp (-h x) := fun x ↦ by
      have hind : (fun t : ℝ ↦ F x t) =
          Set.indicator (Set.Ici (h x)) (fun t ↦ monomialEval k x * exp (-t)) := by
        ext t; by_cases ht : h x ≤ t <;> simp [F, R, ht]
      rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Set.inter_comm, setIntegral_congr_set (Ioi_zero_inter_Ici_ae_eq (h_nonneg x)),
        integral_const_mul, integral_exp_neg_Ioi]
    have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∫ x : EuclideanSpace ℝ (Fin n), F x t) =
          (t ^ ((n + ∑ i : Fin n, k i : ℝ) / d) * exp (-t)) *
            ∫ y in homogeneousSublevelSet h, monomialEval k y := fun t ht ↦ by
      calc (∫ x : EuclideanSpace ℝ (Fin n), F x t)
          = ∫ x in {x : EuclideanSpace ℝ (Fin n) | h x ≤ t}, monomialEval k x * exp (-t) := by
            rw [← integral_indicator (s := {x : EuclideanSpace ℝ (Fin n) | h x ≤ t})
              (hh_meas measurableSet_Iic)]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            by_cases hx : h x ≤ t <;> simp [F, R, hx]
        _ = (∫ x in {x : EuclideanSpace ℝ (Fin n) | h x ≤ t}, monomialEval k x) * exp (-t) :=
            integral_mul_const _ _
        _ = (t ^ ((n + ∑ i : Fin n, k i : ℝ) / d) * exp (-t)) *
              ∫ y in homogeneousSublevelSet h, monomialEval k y := by
            rw [setIntegral_sublevel_monomialEval hd hh h0 k ht]; ring
    have hswap : (∫ x, monomialEval k x * exp (-h x)) =
        Gamma (1 + (n + ∑ i : Fin n, k i : ℝ) / d) *
          ∫ y in homogeneousSublevelSet h, monomialEval k y := by
      calc (∫ x, monomialEval k x * exp (-h x))
          = ∫ x, ∫ t in Set.Ioi (0 : ℝ), F x t := by simp_rw [hinner_x]
        _ = ∫ t in Set.Ioi (0 : ℝ), ∫ x, F x t := integral_integral_swap hF_int
        _ = ∫ t in Set.Ioi (0 : ℝ),
              (t ^ ((n + ∑ i : Fin n, k i : ℝ) / d) * exp (-t)) *
                ∫ y in homogeneousSublevelSet h, monomialEval k y :=
            setIntegral_congr_fun measurableSet_Ioi hinner_t
        _ = Gamma (1 + (n + ∑ i : Fin n, k i : ℝ) / d) *
              ∫ y in homogeneousSublevelSet h, monomialEval k y := by
            rw [integral_mul_const, integral_Ioi_rpow_mul_exp_neg (by positivity)]
    rw [hswap, ← mul_assoc, inv_mul_cancel₀ hΓ_pos.ne', one_mul]
  · have hnot_exp : ¬ Integrable (fun x ↦ monomialEval k x * exp (-h x)) := fun he ↦ hint_B
      ((integrable_monomialEval_mul_exp_neg_iff_integrableOn hd hh hh_meas h_nonneg h0 k).mp he)
    rw [integral_undef hint_B, integral_undef hnot_exp, mul_zero]

/-- **Lasserre's homogeneous moment theorem (dimension $n \ge 1$, $d > 0$)**: the value $h(0)$ is
irrelevant on the null point $\{0\} \subset \mathbb{R}^n$, so for any nonnegative measurable
$h : \mathbb{R}^n \to \mathbb{R}$ positively homogeneous off zero of degree $d > 0$,
$$\int_{\{h \le 1\}} x^k\,dx =
  \Gamma\!\left(1 + \frac{n + \sum_i k_i}{d}\right)^{-1} \int_{\mathbb{R}^n} x^k e^{-h(x)}\,dx.$$ -/
theorem setIntegral_homogeneousSublevelSet_monomialEval_eq {n : ℕ} [NeZero n] {d : ℝ}
    (hd : 0 < d) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsPositivelyHomogeneousOffZero d h)
    (hh_meas : Measurable h) (h_nonneg : ∀ x, 0 ≤ h x) (k : Fin n → ℕ) :
    (∫ x in homogeneousSublevelSet h, monomialEval k x) =
      (Gamma (1 + (n + ∑ i : Fin n, k i : ℝ) / d))⁻¹ *
        ∫ x, monomialEval k x * exp (-h x) := by
  classical
  let h' : EuclideanSpace ℝ (Fin n) → ℝ := Function.update h 0 0
  have hh'_hom : IsPositivelyHomogeneousOffZero d h' := fun x hx t ht ↦ by
    simp only [h', Function.update_of_ne hx, Function.update_of_ne (smul_ne_zero ht.ne' hx)]
    exact hh hx ht
  have hh'_meas : Measurable h' := by
    refine measurable_of_measurable_on_compl_singleton (0 : EuclideanSpace ℝ (Fin n)) ?_
    have hdom : ({x : EuclideanSpace ℝ (Fin n) | x ≠ 0}).domRestrict h' =
        h ∘ ((↑) : {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} → EuclideanSpace ℝ (Fin n)) := by
      ext ⟨x, hx⟩; have hx0 : x ≠ 0 := hx; simp [h', Function.update_of_ne hx0]
    rw [hdom]; exact hh_meas.comp measurable_subtypeVal
  have hae_set : homogeneousSublevelSet h =ᵐ[volume] homogeneousSublevelSet h' := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩ <;>
    · refine measure_mono_null (t := {(0 : EuclideanSpace ℝ (Fin n))}) ?_ (measure_singleton 0)
      intro x hx; by_contra hx0; exact hx.2 (by simpa [h', Function.update_of_ne hx0] using hx.1)
  have hae_fn : (fun x ↦ monomialEval k x * exp (-h x)) =ᵐ[volume]
      fun x ↦ monomialEval k x * exp (-h' x) := by
    filter_upwards [ae_iff.mpr (by simp : volume {x : EuclideanSpace ℝ (Fin n) | ¬ x ≠ 0} = 0)]
      with x hx; simp [h', hx]
  rw [setIntegral_congr_set hae_set, integral_congr_ae hae_fn]
  exact setIntegral_homogeneousSublevelSet_monomialEval_eq_of_map_zero hd hh'_hom hh'_meas
    (fun x ↦ by by_cases hx : x = 0 <;> simp [h', hx, h_nonneg x]) (by simp [h']) k

/-- **Lasserre's homogeneous moment theorem under $d \ne 0$ and $\lambda(\{h \le 1\}) < \infty$**:
combines sign rigidity (`pos_of_isPositivelyHomogeneousOffZero_of_volume_lt_top`) with
`setIntegral_homogeneousSublevelSet_monomialEval_eq`. -/
theorem setIntegral_homogeneousSublevelSet_monomialEval_eq_of_ne_zero {n : ℕ} [NeZero n] {d : ℝ}
    (hd : d ≠ 0) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsPositivelyHomogeneousOffZero d h)
    (hh_meas : Measurable h) (h_nonneg : ∀ x, 0 ≤ h x)
    (hvol : volume (homogeneousSublevelSet h) < ⊤) (k : Fin n → ℕ) :
    (∫ x in homogeneousSublevelSet h, monomialEval k x) =
      (Gamma (1 + (n + ∑ i : Fin n, k i : ℝ) / d))⁻¹ *
        ∫ x, monomialEval k x * exp (-h x) :=
  setIntegral_homogeneousSublevelSet_monomialEval_eq
    (pos_of_isPositivelyHomogeneousOffZero_of_volume_lt_top hd hh hvol) hh hh_meas h_nonneg k

end LasserreMoment

/-! ### Closed-form $\ell^p$-ball moments and volumes -/

section LpBallMoments

/-- Fubini coordinate factorization of $\int_{\mathbb{R}^n} x^k e^{-\|x\|_p^p}\,dx$ on
`EuclideanSpace ℝ (Fin n)`. -/
theorem integral_monomialEval_mul_exp_neg_lpNormPow_eq_prod {n : ℕ} (p : ℝ) (k : Fin n → ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin n), monomialEval k x * exp (-lpNormPow p x)) =
      ∏ i : Fin n, ∫ t : ℝ, t ^ k i * exp (-|t| ^ p) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin n) ↦ monomialEval k x * exp (-lpNormPow p x))]
  have hprod : (fun x : Fin n → ℝ ↦
      monomialEval k (WithLp.toLp 2 x) * exp (-lpNormPow p (WithLp.toLp 2 x))) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, (x i ^ k i * exp (-|x i| ^ p)) := by
    ext x
    simp only [monomialEval_apply, lpNormPow_apply, ← Finset.sum_neg_distrib, Real.exp_sum,
      Finset.prod_mul_distrib]
  rw [hprod]
  exact integral_fintype_prod_volume_eq_prod fun i t ↦ t ^ k i * exp (-|t| ^ p)

/-- For any odd natural number $m$ and $p \in \mathbb{R}$,
$\int_{-\infty}^{+\infty} t^m e^{-|t|^p}\,dt = 0$. -/
theorem integral_pow_mul_exp_neg_rpow_abs_eq_zero_of_odd {m : ℕ} (hm : Odd m) (p : ℝ) :
    (∫ t : ℝ, t ^ m * exp (-|t| ^ p)) = 0 := by
  have hneg := integral_neg_eq_self (fun t : ℝ ↦ t ^ m * exp (-|t| ^ p)) volume
  have hodd : (fun t : ℝ ↦ (-t) ^ m * exp (-|-t| ^ p)) =
      fun t : ℝ ↦ -(t ^ m * exp (-|t| ^ p)) := by ext t; rw [hm.neg_pow, abs_neg, neg_mul]
  rw [hodd, integral_neg] at hneg
  linarith

/-- For $p > 0$ and any even $m \in \mathbb{N}$, the one-dimensional exponential moment reduces to
the Gamma-weighted interval moment $\Gamma(1 + (1 + m)/p) \cdot \frac{2}{m + 1}$. -/
theorem integral_pow_mul_exp_neg_rpow_abs_eq_gamma_mul_of_even {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : Even m) :
    (∫ t : ℝ, t ^ m * exp (-|t| ^ p)) =
      Gamma (1 + (1 + (m : ℝ)) / p) * (2 / (m + 1 : ℝ)) := by
  have habs_eq : (fun t : ℝ ↦ t ^ m * exp (-|t| ^ p)) =
      fun t : ℝ ↦ |t| ^ (m : ℝ) * exp (-|t| ^ p) := by ext t; rw [Real.rpow_natCast, hm.pow_abs]
  rw [habs_eq, integral_comp_abs (f := fun u : ℝ ↦ u ^ (m : ℝ) * exp (-u ^ p)),
    integral_rpow_mul_exp_neg_rpow hp (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < m)]
  have hpos : 0 < ((m : ℝ) + 1) / p := by positivity
  rw [add_comm 1 ((1 + (m : ℝ)) / p), add_comm (1 : ℝ) (m : ℝ), Gamma_add_one hpos.ne']
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hp0 : p ≠ 0 := hp.ne'
  field_simp

/-- Closed-form evaluation of the one-dimensional even $\ell^p$-exponential moment: for $p > 0$
and even $m \in \mathbb{N}$,
$\int_{-\infty}^{+\infty} t^m e^{-|t|^p}\,dt = \frac{2}{p}\,\Gamma((1 + m)/p)$. -/
theorem integral_pow_mul_exp_neg_rpow_abs_eq_of_even {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : Even m) :
    (∫ t : ℝ, t ^ m * exp (-|t| ^ p)) = (2 / p) * Gamma ((1 + (m : ℝ)) / p) := by
  rw [integral_pow_mul_exp_neg_rpow_abs_eq_gamma_mul_of_even hp hm]
  have hpos : 0 < (1 + (m : ℝ)) / p := by positivity
  rw [add_comm 1 ((1 + (m : ℝ)) / p), Gamma_add_one hpos.ne']
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hp0 : p ≠ 0 := hp.ne'
  field_simp; ring

/-- Vanishing of odd Lebesgue moments on the unit $\ell^p$ ball $B_p^n$: if $p > 0$ and at least
one exponent $k_i$ is odd, then $\int_{B_p^n} x^k\,dx = 0$. -/
theorem setIntegral_unitLpBall_monomialEval_eq_zero_of_odd {n : ℕ} {p : ℝ} (hp : 0 < p)
    {k : Fin n → ℕ} (hk : ∃ i : Fin n, Odd (k i)) :
    (∫ x in unitLpBall n p, monomialEval k x) = 0 := by
  rw [unitLpBall_def,
    setIntegral_homogeneousSublevelSet_monomialEval_eq_of_map_zero hp
      (isPositivelyHomogeneous_lpNormPow p).isPositivelyHomogeneousOffZero
      (continuous_lpNormPow hp.le).measurable (lpNormPow_nonneg p) (lpNormPow_zero hp) k,
    integral_monomialEval_mul_exp_neg_lpNormPow_eq_prod]
  rcases hk with ⟨i, hi⟩
  rw [Finset.prod_eq_zero (mem_univ i) (integral_pow_mul_exp_neg_rpow_abs_eq_zero_of_odd hi p),
    mul_zero]

/-- **Closed-form even Lebesgue moments on the unit $\ell^p$ ball $B_p^n$**: for $p > 0$ and any
multi-index $k : \mathrm{Fin}\,n \to \mathbb{N}$ with every $k_i$ even,
$$\int_{B_p^n} \prod_{i=1}^n x_i^{k_i}\,dx =
  \frac{2^n}{p^n}\,\Gamma\!\left(1 + \frac{n + \sum_i k_i}{p}\right)^{-1}
    \prod_{i=1}^n \Gamma\!\left(\frac{1 + k_i}{p}\right).$$ -/
theorem setIntegral_unitLpBall_monomialEval_eq_of_even {n : ℕ} {p : ℝ} (hp : 0 < p)
    {k : Fin n → ℕ} (hk : ∀ i : Fin n, Even (k i)) :
    (∫ x in unitLpBall n p, monomialEval k x) =
      (2 ^ n / p ^ n) * (Gamma (1 + (n + ∑ i : Fin n, k i : ℝ) / p))⁻¹ *
        ∏ i : Fin n, Gamma ((1 + (k i : ℝ)) / p) := by
  rw [unitLpBall_def,
    setIntegral_homogeneousSublevelSet_monomialEval_eq_of_map_zero hp
      (isPositivelyHomogeneous_lpNormPow p).isPositivelyHomogeneousOffZero
      (continuous_lpNormPow hp.le).measurable (lpNormPow_nonneg p) (lpNormPow_zero hp) k,
    integral_monomialEval_mul_exp_neg_lpNormPow_eq_prod]
  have hprod : (∏ i : Fin n, ∫ t : ℝ, t ^ k i * exp (-|t| ^ p)) =
      (2 ^ n / p ^ n) * ∏ i : Fin n, Gamma ((1 + (k i : ℝ)) / p) := by
    calc (∏ i : Fin n, ∫ t : ℝ, t ^ k i * exp (-|t| ^ p))
        = ∏ i : Fin n, ((2 / p) * Gamma ((1 + (k i : ℝ)) / p)) :=
          Finset.prod_congr rfl fun i _ ↦ integral_pow_mul_exp_neg_rpow_abs_eq_of_even hp (hk i)
      _ = (2 ^ n / p ^ n) * ∏ i : Fin n, Gamma ((1 + (k i : ℝ)) / p) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            div_pow]
  rw [hprod]; ring

/-- **Closed-form Lebesgue volume of the unit $\ell^p$ ball $B_p^n$**: for $p > 0$,
$$\lambda(B_p^n) = \frac{2^n}{p^n}\,\Gamma\!\left(1 + \frac{n}{p}\right)^{-1}
  \Gamma\!\left(\frac{1}{p}\right)^n.$$ -/
theorem volume_real_unitLpBall (n : ℕ) {p : ℝ} (hp : 0 < p) :
    volume.real (unitLpBall n p) =
      (2 ^ n / p ^ n) * (Gamma (1 + (n : ℝ) / p))⁻¹ * Gamma (1 / p) ^ n := by
  have hone : volume.real (unitLpBall n p) =
      ∫ x in unitLpBall n p, monomialEval (0 : Fin n → ℕ) x := by simp
  rw [hone, setIntegral_unitLpBall_monomialEval_eq_of_even (k := (0 : Fin n → ℕ)) hp
    (fun _ ↦ Even.zero)]
  simp [Finset.prod_const]

/-- Scaling formula for the Lebesgue volume of the dilated $\ell^p$ ball $r \cdot B_p^n$ ($r \ge 0$,
$p \in \mathbb{R}$): $\lambda(r \cdot B_p^n) = r^n \lambda(B_p^n)$. -/
theorem volume_real_smul_unitLpBall (n : ℕ) (p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • unitLpBall n p) = r ^ n * volume.real (unitLpBall n p) := by
  rw [Measure.real, Measure.addHaar_smul_of_nonneg volume hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr n)]
  rfl

/-- **Bivariate Beta-function formula for even moments on $B_p^2$**: for $p > 0$ and
$k : \mathrm{Fin}\,2 \to \mathbb{N}$,
$$\int_{B_p^2} x_0^{2 k_0} x_1^{2 k_1}\,dx =
  \frac{2}{(1 + k_0 + k_1) p}\,B\!\left(\frac{1 + 2 k_0}{p}, \frac{1 + 2 k_1}{p}\right).$$ -/
theorem setIntegral_unitLpBall_two_monomialEval_two_mul_eq_beta {p : ℝ} (hp : 0 < p)
    (k : Fin 2 → ℕ) :
    (∫ x in unitLpBall 2 p, monomialEval (fun i ↦ 2 * k i) x) =
      (2 / ((1 + (k 0 : ℝ) + (k 1 : ℝ)) * p)) *
        ProbabilityTheory.beta ((1 + 2 * (k 0 : ℝ)) / p) ((1 + 2 * (k 1 : ℝ)) / p) := by
  rw [setIntegral_unitLpBall_monomialEval_eq_of_even hp (fun i ↦ ⟨k i, two_mul (k i)⟩)]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    ProbabilityTheory.beta]
  have hsum_arg : (1 + 2 * (k 0 : ℝ)) / p + (1 + 2 * (k 1 : ℝ)) / p =
      (2 + (2 * (k 0 : ℝ) + 2 * (k 1 : ℝ))) / p := by ring
  have hpos_arg : 0 < (2 + (2 * (k 0 : ℝ) + 2 * (k 1 : ℝ))) / p := by positivity
  rw [hsum_arg, add_comm (1 : ℝ) ((2 + (2 * (k 0 : ℝ) + 2 * (k 1 : ℝ))) / p),
    Gamma_add_one hpos_arg.ne']
  have hdenom : 1 + (k 0 : ℝ) + (k 1 : ℝ) ≠ 0 := by positivity
  have hp0 : p ≠ 0 := hp.ne'
  have hΓ_ne : Gamma ((2 + (2 * (k 0 : ℝ) + 2 * (k 1 : ℝ))) / p) ≠ 0 :=
    (Gamma_pos_of_pos hpos_arg).ne'
  field_simp; ring

/-- **Area of the bivariate unit $\ell^4$ disk**:
$\lambda(B_4^2) = \frac{\Gamma(1/4)^2}{2 \sqrt{\pi}}$. -/
theorem volume_real_unitLpBall_two_four :
    volume.real (unitLpBall 2 4) = Gamma (1 / 4) ^ 2 / (2 * √Real.pi) := by
  rw [volume_real_unitLpBall 2 (by norm_num : (0 : ℝ) < 4)]
  have hhalf : (1 : ℝ) + ((2 : ℕ) : ℝ) / 4 = 1 / 2 + 1 := by norm_num
  rw [hhalf, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp; ring

end LpBallMoments

end MeasureTheory
