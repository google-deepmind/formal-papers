module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Multivariate Probability Generating Functions, Marginals, and Coordinate First Moments

This module defines multivariate probability generating functions
`ProbabilityTheory.multivariatePGF` on finite coordinate types, their formal coordinate partial
derivative series `ProbabilityTheory.multivariatePGFPartialDeriv`, and the finite coordinate
first-moment predicate `ProbabilityTheory.HasFiniteCoordFirstMoment`. It proves absolute
summability on $[-1, 1]^\iota$, integral and subset-marginal identities, bridges to
`TauCeti.Probability.pgf`, continuity, comparable-segment convexity in $[0, 1]^\iota$, monomial
subgradient and product-complement bounds, and guarded convergence and monotonicity of formal
partial derivative series.

## Main declarations

- `ProbabilityTheory.hasSum_pmf_toReal`, `ProbabilityTheory.summable_pmf_toReal`,
  `ProbabilityTheory.tsum_pmf_toReal`: real summation of point masses of any `PMF α` to $1$.
- `ProbabilityTheory.multivariatePGF`: multivariate probability generating function
  $G_p(x) = \sum_{k \in \mathbb{N}^\iota} p(k) \prod_{i \in \iota} x_i^{k_i}$ of `p : PMF (ι → ℕ)`.
- `ProbabilityTheory.multivariatePGF_piecewise_one`,
  `ProbabilityTheory.multivariatePGF_singleton_piecewise_eq_pgf`,
  `ProbabilityTheory.iIndepFun.multivariatePGF_eq_prod_pgf`: subset marginals and bridges to
  `TauCeti.Probability.pgf`.
- `ProbabilityTheory.sum_partial_mul_sub_le_prod_pow_sub_prod_pow`,
  `ProbabilityTheory.prod_pow_sub_prod_pow_le_sum_partial_mul_sub`,
  `ProbabilityTheory.min_add_sum_partial_le_one_sub_prod_one_sub_pow`: monomial subgradient and
  product-complement inequalities.
- `ProbabilityTheory.HasFiniteCoordFirstMoment`: summability predicate for $\sum_k p(k) k_j$.
- `ProbabilityTheory.multivariatePGFPartialDeriv`: formal $j$-th partial derivative series of $G_p$.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section PMFToReal

/-- The real point masses `(p a).toReal` of any `p : PMF α` have unconditional sum `1`. -/
theorem hasSum_pmf_toReal {α : Type*} (p : PMF α) : HasSum (fun a : α ↦ (p a).toReal) 1 := by
  have h_lift : HasSum (fun a : α ↦ (p a).toNNReal) 1 := by
    rw [← ENNReal.hasSum_coe]
    simpa [ENNReal.coe_toNNReal (p.apply_ne_top _)] using p.hasSum_coe_one
  exact NNReal.hasSum_coe.mpr h_lift

/-- The real point masses `(p a).toReal` of any `p : PMF α` form a summable family in `ℝ`. -/
theorem summable_pmf_toReal {α : Type*} (p : PMF α) : Summable (fun a : α ↦ (p a).toReal) :=
  (hasSum_pmf_toReal p).summable

/-- The unconditional real series of point masses `(p a).toReal` of any `p : PMF α` equals `1`. -/
@[simp]
theorem tsum_pmf_toReal {α : Type*} (p : PMF α) : (∑' a : α, (p a).toReal) = 1 :=
  (hasSum_pmf_toReal p).tsum_eq

private lemma abs_le_one_of_nonneg_of_le_one {ι : Type*} {x : ι → ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (i : ι) : |x i| ≤ 1 :=
  abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hx0 i), hx1 i⟩

private lemma abs_piecewise_one_le_one {ι : Type*} {S : Set ι} [DecidablePred (· ∈ S)]
    {x : ι → ℝ} (hx : ∀ i ∈ S, |x i| ≤ 1) (i : ι) : |S.piecewise x 1 i| ≤ 1 := by
  by_cases hi : i ∈ S <;> simp [hi, hx]

end PMFToReal

section MultivariatePGF

variable {ι : Type*} [Fintype ι]

/-- The multivariate probability generating function
$G_p(x) = \sum_{k \in \mathbb{N}^\iota} p(k) \prod_{i \in \iota} x_i^{k_i}$ of `p : PMF (ι → ℕ)`
on a finite index type $\iota$, evaluated at $x : \iota \to \mathbb{R}$. -/
noncomputable def multivariatePGF (p : PMF (ι → ℕ)) (x : ι → ℝ) : ℝ :=
  ∑' k : ι → ℕ, (p k).toReal * ∏ i : ι, x i ^ k i

/-- Function-level unfolding formula for `ProbabilityTheory.multivariatePGF`. -/
lemma multivariatePGF_def (p : PMF (ι → ℕ)) :
    multivariatePGF p = fun x : ι → ℝ ↦ ∑' k : ι → ℕ, (p k).toReal * ∏ i : ι, x i ^ k i := (rfl)

/-- Pointwise series formula for `ProbabilityTheory.multivariatePGF` (left untagged for `simp`). -/
lemma multivariatePGF_apply (p : PMF (ι → ℕ)) (x : ι → ℝ) :
    multivariatePGF p x = ∑' k : ι → ℕ, (p k).toReal * ∏ i : ι, x i ^ k i := rfl

private lemma abs_prod_pow_le_one {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) (k : ι → ℕ) :
    |∏ i : ι, x i ^ k i| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hx i)

private lemma prod_pow_nonneg {x : ι → ℝ} (hx : ∀ i : ι, 0 ≤ x i) (k : ι → ℕ) :
    0 ≤ ∏ i : ι, x i ^ k i :=
  Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _

/-- For `p : PMF (ι → ℕ)` on a finite type $\iota$ and $x \in [-1, 1]^\iota$, the norm series
$\sum_{k \in \mathbb{N}^\iota} \|p(k) \prod_{i \in \iota} x_i^{k_i}\|$ is summable. -/
theorem summable_norm_pmf_mul_prod_pow (p : PMF (ι → ℕ)) {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    Summable (fun k : ι → ℕ ↦ ‖(p k).toReal * ∏ i : ι, x i ^ k i‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (summable_pmf_toReal p)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_prod_pow_le_one hx k)

/-- For `p : PMF (ι → ℕ)` on a finite type $\iota$ and $x \in [-1, 1]^\iota$, the series
$\sum_{k \in \mathbb{N}^\iota} p(k) \prod_{i \in \iota} x_i^{k_i}$ is summable. -/
theorem summable_pmf_mul_prod_pow (p : PMF (ι → ℕ)) {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    Summable (fun k : ι → ℕ ↦ (p k).toReal * ∏ i : ι, x i ^ k i) :=
  (summable_norm_pmf_mul_prod_pow p hx).of_norm

/-- Summability of the defining series of `ProbabilityTheory.multivariatePGF` on $[0, 1]^\iota$. -/
lemma summable_pmf_mul_prod_pow_of_mem_Icc (p : PMF (ι → ℕ)) {x : ι → ℝ}
    (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    Summable (fun k : ι → ℕ ↦ (p k).toReal * ∏ i : ι, x i ^ k i) :=
  summable_pmf_mul_prod_pow p (abs_le_one_of_nonneg_of_le_one hx.1 hx.2)

/-- Whenever $x \ge 0$ coordinatewise and the defining series of `multivariatePGF p x` is summable,
`multivariatePGF p x` is nonnegative. -/
theorem multivariatePGF_nonneg_of_summable (p : PMF (ι → ℕ)) {x : ι → ℝ} (hx : 0 ≤ x)
    (hsum : Summable (fun k : ι → ℕ ↦ (p k).toReal * ∏ i : ι, x i ^ k i)) :
    0 ≤ multivariatePGF p x := by
  rw [multivariatePGF_apply]
  exact hsum.hasSum.nonneg fun k ↦ mul_nonneg ENNReal.toReal_nonneg (prod_pow_nonneg hx k)

/-- On the coordinatewise unit cube $[0, 1]^\iota$, `multivariatePGF p x` is nonnegative. -/
theorem multivariatePGF_nonneg (p : PMF (ι → ℕ)) {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    0 ≤ multivariatePGF p x :=
  multivariatePGF_nonneg_of_summable p hx.1 (summable_pmf_mul_prod_pow_of_mem_Icc p hx)

/-- For a finite index type $\iota$ and any $x \in [-1, 1]^\iota$, $|G_p(x)| \le 1$. -/
theorem abs_multivariatePGF_le_one (p : PMF (ι → ℕ)) {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    |multivariatePGF p x| ≤ 1 := by
  rw [multivariatePGF_apply, ← tsum_pmf_toReal p, abs_le]
  have hs := summable_pmf_mul_prod_pow p hx
  have hp := summable_pmf_toReal p
  refine ⟨?_, hs.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
    ((le_abs_self _).trans (abs_prod_pow_le_one hx k))) hp⟩
  rw [← tsum_neg]
  exact hp.neg.tsum_le_tsum
    (fun k ↦ by nlinarith [(abs_le.mp (abs_prod_pow_le_one hx k)).1,
      ENNReal.toReal_nonneg (a := p k)]) hs

/-- For a finite index type $\iota$ and $x \in [0, 1]^\iota$, $G_p(x) \le 1$. -/
theorem multivariatePGF_le_one (p : PMF (ι → ℕ)) {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    multivariatePGF p x ≤ 1 :=
  (le_abs_self _).trans (abs_multivariatePGF_le_one p (abs_le_one_of_nonneg_of_le_one hx.1 hx.2))

/-- For a finite index type $\iota$ and $x \in [0, 1]^\iota$, $G_p(x) \in [0, 1]$. -/
theorem multivariatePGF_mem_Icc (p : PMF (ι → ℕ)) {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    multivariatePGF p x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨multivariatePGF_nonneg p hx, multivariatePGF_le_one p hx⟩

/-- Normalization $G_p(1) = 1$ at the all-ones vector on a finite index type $\iota$. -/
@[simp, grind =]
theorem multivariatePGF_one (p : PMF (ι → ℕ)) : multivariatePGF p 1 = 1 := by
  simp [multivariatePGF_apply]

/-- Evaluation at the zero vector $G_p(0) = p(0)$ on a finite index type $\iota$. -/
@[simp, grind =]
theorem multivariatePGF_zero (p : PMF (ι → ℕ)) : multivariatePGF p 0 = (p 0).toReal := by
  rw [multivariatePGF_apply, tsum_eq_single 0]
  · simp
  · intro k hk
    have ⟨i, hi⟩ : ∃ i : ι, k i ≠ 0 := by by_contra! h; exact hk (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]

/-- Evaluating `multivariatePGF` on `PMF.pure k₀` yields $\prod_{i \in \iota} x_i^{(k_0)_i}$ at
every $x \in \mathbb{R}^\iota$. -/
@[simp, grind =]
theorem multivariatePGF_pure (k₀ : ι → ℕ) (x : ι → ℝ) :
    multivariatePGF (PMF.pure k₀) x = ∏ i : ι, x i ^ k₀ i := by
  classical
  rw [multivariatePGF_apply, tsum_eq_single k₀]
  · simp
  · intro k hk
    simp [PMF.pure_apply, hk]

/-- Coordinatewise monotonicity of `ProbabilityTheory.multivariatePGF` on $[0, 1]^\iota$: if
$0 \le x \le y \le 1$, then $G_p(x) \le G_p(y)$. -/
theorem multivariatePGF_mono (p : PMF (ι → ℕ)) {x y : ι → ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    multivariatePGF p x ≤ multivariatePGF p y := by
  rw [multivariatePGF_apply, multivariatePGF_apply]
  refine (summable_pmf_mul_prod_pow_of_mem_Icc p ⟨hx0, hxy.trans hy1⟩).tsum_le_tsum (fun k ↦ ?_)
    (summable_pmf_mul_prod_pow_of_mem_Icc p ⟨hx0.trans hxy, hy1⟩)
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx0 i) _)
    fun i _ ↦ pow_le_pow_left₀ (hx0 i) (hxy i) (k i)) ENNReal.toReal_nonneg

/-- Bochner integral representation of `ProbabilityTheory.multivariatePGF` with respect to
`p.toMeasure` on a finite index type $\iota$ when $|x_i| \le 1$ for all $i \in \iota$. -/
theorem multivariatePGF_eq_integral (p : PMF (ι → ℕ)) {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    multivariatePGF p x = ∫ k : ι → ℕ, (∏ i : ι, x i ^ k i) ∂p.toMeasure := by
  have hint : Integrable (fun k : ι → ℕ ↦ ∏ i : ι, x i ^ k i) p.toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun k ↦ (Real.norm_eq_abs _).trans_le (abs_prod_pow_le_one hx k))
  rw [PMF.integral_eq_tsum p _ hint, multivariatePGF_apply]
  rfl

/-- Marginalization of `ProbabilityTheory.multivariatePGF` on a finite index type $\iota$:
evaluating $G_p$ at `S.piecewise x 1` equals the multivariate PGF of `p.map S.domRestrict`
evaluated at `S.domRestrict x` whenever $|x_i| \le 1$ for all $i \in S$. -/
theorem multivariatePGF_piecewise_one (p : PMF (ι → ℕ)) (S : Set ι) [DecidablePred (· ∈ S)]
    {x : ι → ℝ} (hx : ∀ i ∈ S, |x i| ≤ 1) :
    multivariatePGF p (S.piecewise x 1) =
      multivariatePGF (p.map S.domRestrict) (S.domRestrict x) := by
  have hdom : ∀ i : S, |S.domRestrict x i| ≤ 1 := fun i ↦ hx i.val i.property
  rw [multivariatePGF_eq_integral p (abs_piecewise_one_le_one hx),
    multivariatePGF_eq_integral (p.map S.domRestrict) hdom,
    ← PMF.toMeasure_map S.domRestrict p Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  have hsplit : (∏ i : ι, (S.piecewise x 1 i) ^ k i) =
      ∏ i ∈ Finset.univ.filter (· ∈ S), x i ^ k i := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have h1 : ∏ i ∈ Finset.univ.filter (· ∈ S), (S.piecewise x 1 i) ^ k i =
        ∏ i ∈ Finset.univ.filter (· ∈ S), x i ^ k i :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Set.piecewise_eq_of_mem _ _ _ (Finset.mem_filter.mp hi).2]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), (S.piecewise x 1 i) ^ k i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [Set.piecewise_eq_of_notMem _ _ _ (Finset.mem_filter.mp hi).2, Pi.one_apply, one_pow]
    rw [h1, h2, mul_one]
  dsimp only
  rw [hsplit]
  exact Finset.prod_subtype (Finset.univ.filter (· ∈ S)) (fun _ ↦ Finset.mem_filter.trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩) (fun i : ι ↦ x i ^ k i)

/-- Evaluating `multivariatePGF p` at `S.piecewise 0 1` yields the probability under `p.toMeasure`
that all coordinates in $S$ vanish. -/
theorem multivariatePGF_piecewise_zero_one (p : PMF (ι → ℕ)) (S : Set ι) [DecidablePred (· ∈ S)] :
    multivariatePGF p (S.piecewise 0 1) =
      p.toMeasure.real {k : ι → ℕ | ∀ i ∈ S, k i = 0} := by
  rw [multivariatePGF_piecewise_one p S (fun _ _ ↦ by simp)]
  have hzero : S.domRestrict (0 : ι → ℝ) = 0 := rfl
  rw [hzero, multivariatePGF_zero, ← PMF.toMeasure_apply_singleton _ 0
    (MeasurableSet.singleton 0), ← PMF.toMeasure_map S.domRestrict p Measurable.of_discrete,
    Measure.real, Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton 0)]
  congr 2
  ext k
  simp [Set.domRestrict, funext_iff]

/-- Single-coordinate specialization on a finite index type $\iota$: for $|z| \le 1$, evaluating
`multivariatePGF p` at `Set.piecewise {i} (Function.const ι z) 1` recovers
`TauCeti.Probability.pgf` of $k \mapsto k_i$ under `p.toMeasure`. -/
theorem multivariatePGF_singleton_piecewise_eq_pgf (p : PMF (ι → ℕ)) (i : ι)
    [DecidablePred (· ∈ ({i} : Set ι))] {z : ℝ} (hz : |z| ≤ 1) :
    multivariatePGF p (Set.piecewise {i} (Function.const ι z) 1) =
      TauCeti.Probability.pgf (fun k : ι → ℕ ↦ k i) p.toMeasure z := by
  have hpw : ∀ j : ι, |Set.piecewise {i} (Function.const ι z) 1 j| ≤ 1 :=
    abs_piecewise_one_le_one fun _ _ ↦ hz
  rw [multivariatePGF_eq_integral p hpw, TauCeti.Probability.pgf_def]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    have hj : j ∉ ({i} : Set ι) := by simpa using hji
    simp [Set.piecewise_eq_of_notMem _ _ _ hj]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Single-coordinate marginal specialization on a finite index type $\iota$: for $|z| \le 1$,
evaluating `multivariatePGF p` at `Set.piecewise {i} (Function.const ι z) 1` recovers
`TauCeti.Probability.pgf id` of `(p.map (fun k ↦ k i)).toMeasure`. -/
theorem multivariatePGF_singleton_piecewise_eq_pgf_map (p : PMF (ι → ℕ)) (i : ι)
    [DecidablePred (· ∈ ({i} : Set ι))] {z : ℝ} (hz : |z| ≤ 1) :
    multivariatePGF p (Set.piecewise {i} (Function.const ι z) 1) =
      TauCeti.Probability.pgf id (p.map (fun k : ι → ℕ ↦ k i)).toMeasure z := by
  rw [multivariatePGF_singleton_piecewise_eq_pgf p i hz,
    ← TauCeti.Probability.pgf_map Measurable.of_discrete.aemeasurable,
    PMF.toMeasure_map (fun k : ι → ℕ ↦ k i) p Measurable.of_discrete]

/-- Factorization of `multivariatePGF p` when coordinate projections are mutually independent under
`p.toMeasure`: for $|x_i| \le 1$, `multivariatePGF p x` equals the product of
`TauCeti.Probability.pgf (fun k ↦ k i) p.toMeasure (x i)`. -/
theorem iIndepFun.multivariatePGF_eq_prod_pgf (p : PMF (ι → ℕ))
    (h_indep : iIndepFun (fun (i : ι) (k : ι → ℕ) ↦ k i) p.toMeasure)
    {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    multivariatePGF p x =
      ∏ i : ι, TauCeti.Probability.pgf (fun k : ι → ℕ ↦ k i) p.toMeasure (x i) := by
  rw [multivariatePGF_eq_integral p hx,
    h_indep.integral_fun_prod_comp (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)]
  exact Finset.prod_congr rfl fun i _ ↦ (TauCeti.Probability.pgf_def _ _ _).symm

/-- Marginal-law factorization of `multivariatePGF p` when coordinate projections are mutually
independent under `p.toMeasure`: for $|x_i| \le 1$, `multivariatePGF p x` equals the product of
`TauCeti.Probability.pgf id` of `(p.map (fun k ↦ k i)).toMeasure`. -/
theorem iIndepFun.multivariatePGF_eq_prod_pgf_map (p : PMF (ι → ℕ))
    (h_indep : iIndepFun (fun (i : ι) (k : ι → ℕ) ↦ k i) p.toMeasure)
    {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    multivariatePGF p x =
      ∏ i : ι, TauCeti.Probability.pgf id (p.map (fun k : ι → ℕ ↦ k i)).toMeasure (x i) := by
  rw [h_indep.multivariatePGF_eq_prod_pgf p hx]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← TauCeti.Probability.pgf_map Measurable.of_discrete.aemeasurable,
    PMF.toMeasure_map (fun k : ι → ℕ ↦ k i) p Measurable.of_discrete]

/-- Continuity of `ProbabilityTheory.multivariatePGF` on $[-1, 1]^\iota$. -/
theorem continuousOn_multivariatePGF_Icc_neg_one_one (p : PMF (ι → ℕ)) :
    ContinuousOn (multivariatePGF p) (Set.Icc (-1 : ι → ℝ) 1) := by
  rw [multivariatePGF_def]
  refine continuousOn_tsum
    (fun k ↦ (continuous_const.mul
      (continuous_finsetProd Finset.univ fun i _ ↦ (continuous_apply i).pow (k i))).continuousOn)
    (summable_pmf_toReal p) fun k x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg
    (abs_prod_pow_le_one (fun i ↦ abs_le.mpr ⟨hx.1 i, hx.2 i⟩) k)

/-- Continuity of `ProbabilityTheory.multivariatePGF` on $[0, 1]^\iota$. -/
theorem continuousOn_multivariatePGF (p : PMF (ι → ℕ)) :
    ContinuousOn (multivariatePGF p) (Set.Icc (0 : ι → ℝ) 1) :=
  (continuousOn_multivariatePGF_Icc_neg_one_one p).mono fun x hx ↦
    ⟨fun i ↦ (by norm_num : (-1 : ℝ) ≤ 0).trans (hx.1 i), hx.2⟩

/-- Convexity of `multivariatePGF p` along coordinatewise comparable segments in $[0, 1]^\iota$: if
$x, y \in [0, 1]^\iota$ satisfy $x \le y$ or $y \le x$, and $a, b \ge 0$ satisfy $a + b = 1$, then
$G_p(a x + b y) \le a G_p(x) + b G_p(y)$. -/
theorem multivariatePGF_convex_on_comparable (p : PMF (ι → ℕ)) {x y : ι → ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hcomp : x ≤ y ∨ y ≤ x) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    multivariatePGF p (a • x + b • y) ≤ a * multivariatePGF p x + b * multivariatePGF p y := by
  have hcomb_mem : a • x + b • y ∈ Set.Icc (0 : ι → ℝ) 1 := by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), fun i ↦ ?_⟩
    calc a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx1 i) ha) (mul_le_mul_of_nonneg_left (hy1 i) hb)
      _ = 1 := by linarith
  have hsx := summable_pmf_mul_prod_pow_of_mem_Icc p ⟨hx0, hx1⟩
  have hsy := summable_pmf_mul_prod_pow_of_mem_Icc p ⟨hy0, hy1⟩
  have hsc := summable_pmf_mul_prod_pow_of_mem_Icc p hcomb_mem
  rw [multivariatePGF_apply, multivariatePGF_apply, multivariatePGF_apply,
    ← tsum_mul_left, ← tsum_mul_left, ← (hsx.mul_left a).tsum_add (hsy.mul_left b)]
  refine hsc.tsum_le_tsum (fun k ↦ ?_) ((hsx.mul_left a).add (hsy.mul_left b))
  have hmono : ∀ s : Finset ι,
      ∏ i ∈ s, (a * x i + b * y i) ^ k i ≤
        a * (∏ i ∈ s, x i ^ k i) + b * (∏ i ∈ s, y i ^ k i) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [hab]
    | insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      have hconv_j : (a * x j + b * y j) ^ k j ≤ a * x j ^ k j + b * y j ^ k j := by
        simpa [smul_eq_mul] using (convexOn_pow (k j)).2 (hx0 j) (hy0 j) ha hb hab
      have h_cheb : (a * x j ^ k j + b * y j ^ k j) *
          (a * (∏ i ∈ s, x i ^ k i) + b * (∏ i ∈ s, y i ^ k i)) ≤
          a * (x j ^ k j * ∏ i ∈ s, x i ^ k i) + b * (y j ^ k j * ∏ i ∈ s, y i ^ k i) := by
        have hdiff : 0 ≤ (x j ^ k j - y j ^ k j) *
            ((∏ i ∈ s, x i ^ k i) - ∏ i ∈ s, y i ^ k i) := by
          rcases hcomp with hxy | hyx
          · exact mul_nonneg_of_nonpos_of_nonpos
              (sub_nonpos.mpr (pow_le_pow_left₀ (hx0 j) (hxy j) _))
              (sub_nonpos.mpr (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx0 i) _)
                fun i _ ↦ pow_le_pow_left₀ (hx0 i) (hxy i) _))
          · exact mul_nonneg
              (sub_nonneg.mpr (pow_le_pow_left₀ (hy0 j) (hyx j) _))
              (sub_nonneg.mpr (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hy0 i) _)
                fun i _ ↦ pow_le_pow_left₀ (hy0 i) (hyx i) _))
        have hid : a * (x j ^ k j * ∏ i ∈ s, x i ^ k i) +
            b * (y j ^ k j * ∏ i ∈ s, y i ^ k i) -
            (a * x j ^ k j + b * y j ^ k j) *
              (a * (∏ i ∈ s, x i ^ k i) + b * (∏ i ∈ s, y i ^ k i)) =
            a * b * ((x j ^ k j - y j ^ k j) *
              ((∏ i ∈ s, x i ^ k i) - ∏ i ∈ s, y i ^ k i)) := by
          have hb_eq : b = 1 - a := by linarith
          subst hb_eq; ring
        nlinarith [mul_nonneg ha hb]
      calc (a * x j + b * y j) ^ k j * ∏ i ∈ s, (a * x i + b * y i) ^ k i
          ≤ (a * x j ^ k j + b * y j ^ k j) *
              (a * (∏ i ∈ s, x i ^ k i) + b * (∏ i ∈ s, y i ^ k i)) :=
            mul_le_mul hconv_j ih
              (Finset.prod_nonneg fun i _ ↦ pow_nonneg
                (add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))) _)
              (add_nonneg (mul_nonneg ha (pow_nonneg (hx0 j) _))
                (mul_nonneg hb (pow_nonneg (hy0 j) _)))
        _ ≤ a * (x j ^ k j * ∏ i ∈ s, x i ^ k i) + b * (y j ^ k j * ∏ i ∈ s, y i ^ k i) := h_cheb
  have h1 := mul_le_mul_of_nonneg_left (hmono Finset.univ) (ENNReal.toReal_nonneg (a := p k))
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm, mul_assoc] using h1

end MultivariatePGF

section MonomialSubgradient

variable {ι : Type*} [DecidableEq ι]

private lemma sum_partial_erase_insert {a : ι} {s : Finset ι} (ha : a ∉ s)
    (z w : ι → ℝ) (k : ι → ℕ) :
    ∑ j ∈ s, (k j : ℝ) * z j ^ (k j - 1) * (∏ i ∈ (insert a s).erase j, z i ^ k i) * w j =
      z a ^ k a * ∑ j ∈ s, (k j : ℝ) * z j ^ (k j - 1) * (∏ i ∈ s.erase j, z i ^ k i) * w j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.erase_insert_of_ne (fun (haj : a = j) ↦ ha (haj ▸ hj)),
    Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
  ring

/-- Monomial lower-subgradient bound on $s$ (with truncating subtraction $k_j - 1$): if
$0 \le y_i \le x_i$ on $s$, then $\sum_{j \in s} k_j y_j^{k_j - 1} (\prod_{i \in s \setminus \{j\}}
y_i^{k_i}) (x_j - y_j) \le \prod_{i \in s} x_i^{k_i} - \prod_{i \in s} y_i^{k_i}$. -/
theorem sum_partial_mul_sub_le_prod_pow_sub_prod_pow (s : Finset ι)
    {x y : ι → ℝ} (hy0 : ∀ i ∈ s, 0 ≤ y i) (hyx : ∀ i ∈ s, y i ≤ x i) (k : ι → ℕ) :
    ∑ j ∈ s, (k j : ℝ) * y j ^ (k j - 1) * (∏ i ∈ s.erase j, y i ^ k i) * (x j - y j) ≤
      ∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hy0_a : 0 ≤ y a := hy0 a (Finset.mem_insert_self a s)
    have hyx_a : y a ≤ x a := hyx a (Finset.mem_insert_self a s)
    have hy0_s : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi)
    have hyx_s : ∀ i ∈ s, y i ≤ x i := fun i hi ↦ hyx i (Finset.mem_insert_of_mem hi)
    have ihs := ih hy0_s hyx_s
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      Finset.erase_insert ha, sum_partial_erase_insert ha y (fun j ↦ x j - y j) k]
    have hpow : (k a : ℝ) * y a ^ (k a - 1) * (x a - y a) ≤ x a ^ k a - y a ^ k a := by
      have hgeom := geom_sum₂_mul_of_le hyx_a (k a)
      have hsum_ge : (k a : ℝ) * y a ^ (k a - 1) ≤
          ∑ m ∈ Finset.range (k a), y a ^ m * x a ^ (k a - 1 - m) := by
        rw [← geom_sum₂_self (y a) (k a)]
        exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hy0_a hyx_a _) (pow_nonneg hy0_a _)
      have hmul := mul_le_mul_of_nonneg_right hsum_ge (sub_nonneg.mpr hyx_a)
      rwa [hgeom] at hmul
    have h1 : (k a : ℝ) * y a ^ (k a - 1) * (∏ i ∈ s, y i ^ k i) * (x a - y a) ≤
        (x a ^ k a - y a ^ k a) * ∏ i ∈ s, y i ^ k i := by
      calc (k a : ℝ) * y a ^ (k a - 1) * (∏ i ∈ s, y i ^ k i) * (x a - y a)
          = ((k a : ℝ) * y a ^ (k a - 1) * (x a - y a)) * ∏ i ∈ s, y i ^ k i := by ring
        _ ≤ (x a ^ k a - y a ^ k a) * ∏ i ∈ s, y i ^ k i :=
            mul_le_mul_of_nonneg_right hpow
              (Finset.prod_nonneg fun i hi ↦ pow_nonneg (hy0_s i hi) _)
    have h2 : y a ^ k a * ∑ j ∈ s, (k j : ℝ) * y j ^ (k j - 1) *
          (∏ i ∈ s.erase j, y i ^ k i) * (x j - y j) ≤
        x a ^ k a * (∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i) :=
      (mul_le_mul_of_nonneg_left ihs (pow_nonneg hy0_a _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0_a hyx_a _)
          (sub_nonneg.mpr (Finset.prod_le_prod₀ (fun i hi ↦ pow_nonneg (hy0_s i hi) _)
            fun i hi ↦ pow_le_pow_left₀ (hy0_s i hi) (hyx_s i hi) _)))
    linarith

/-- Monomial upper-subgradient bound on $s$ (with truncating subtraction $k_j - 1$): if
$0 \le y_i \le x_i$ on $s$, then $\prod_{i \in s} x_i^{k_i} - \prod_{i \in s} y_i^{k_i} \le
\sum_{j \in s} k_j x_j^{k_j - 1} (\prod_{i \in s \setminus \{j\}} x_i^{k_i}) (x_j - y_j)$. -/
theorem prod_pow_sub_prod_pow_le_sum_partial_mul_sub (s : Finset ι)
    {x y : ι → ℝ} (hy0 : ∀ i ∈ s, 0 ≤ y i) (hyx : ∀ i ∈ s, y i ≤ x i) (k : ι → ℕ) :
    ∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i ≤
      ∑ j ∈ s, (k j : ℝ) * x j ^ (k j - 1) * (∏ i ∈ s.erase j, x i ^ k i) * (x j - y j) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hy0_a : 0 ≤ y a := hy0 a (Finset.mem_insert_self a s)
    have hyx_a : y a ≤ x a := hyx a (Finset.mem_insert_self a s)
    have hx0_a : 0 ≤ x a := hy0_a.trans hyx_a
    have hy0_s : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi)
    have hyx_s : ∀ i ∈ s, y i ≤ x i := fun i hi ↦ hyx i (Finset.mem_insert_of_mem hi)
    have ihs := ih hy0_s hyx_s
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      Finset.erase_insert ha, sum_partial_erase_insert ha x (fun j ↦ x j - y j) k]
    have hpow : x a ^ k a - y a ^ k a ≤ (k a : ℝ) * x a ^ (k a - 1) * (x a - y a) := by
      have hgeom := geom_sum₂_mul_of_le hyx_a (k a)
      have hsum_le : ∑ m ∈ Finset.range (k a), y a ^ m * x a ^ (k a - 1 - m) ≤
          (k a : ℝ) * x a ^ (k a - 1) := by
        rw [← geom_sum₂_self (x a) (k a)]
        exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hy0_a hyx_a _) (pow_nonneg hx0_a _)
      have hmul := mul_le_mul_of_nonneg_right hsum_le (sub_nonneg.mpr hyx_a)
      rwa [hgeom] at hmul
    have h1 : (x a ^ k a - y a ^ k a) * ∏ i ∈ s, x i ^ k i ≤
        (k a : ℝ) * x a ^ (k a - 1) * (∏ i ∈ s, x i ^ k i) * (x a - y a) := by
      calc (x a ^ k a - y a ^ k a) * ∏ i ∈ s, x i ^ k i
          ≤ ((k a : ℝ) * x a ^ (k a - 1) * (x a - y a)) * ∏ i ∈ s, x i ^ k i :=
            mul_le_mul_of_nonneg_right hpow
              (Finset.prod_nonneg fun i hi ↦ pow_nonneg ((hy0_s i hi).trans (hyx_s i hi)) _)
        _ = (k a : ℝ) * x a ^ (k a - 1) * (∏ i ∈ s, x i ^ k i) * (x a - y a) := by ring
    have h2 : y a ^ k a * (∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i) ≤
        x a ^ k a * ∑ j ∈ s, (k j : ℝ) * x j ^ (k j - 1) *
          (∏ i ∈ s.erase j, x i ^ k i) * (x j - y j) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0_a hyx_a _)
        (sub_nonneg.mpr (Finset.prod_le_prod₀ (fun i hi ↦ pow_nonneg (hy0_s i hi) _)
          fun i hi ↦ pow_le_pow_left₀ (hy0_s i hi) (hyx_s i hi) _))).trans
        (mul_le_mul_of_nonneg_left ihs (pow_nonneg hx0_a _))
    linarith

/-- Product-complement lower bound on $s$: if $x_i \in [0, 1]$ on $s$, $i_0 \in s$ minimizes $x_i$
on $s$, and $k_i \ne 0$ for some $i \in s$, then $x_{i_0} + \sum_{j \in s} (x_j - x_{i_0}) k_j
(1 - x_j)^{k_j - 1} \prod_{i \in s \setminus \{j\}} (1 - x_i)^{k_i} \le 1 - \prod_{i \in s}
(1 - x_i)^{k_i}$. -/
theorem min_add_sum_partial_le_one_sub_prod_one_sub_pow (s : Finset ι)
    {x : ι → ℝ} (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hmin : ∀ i ∈ s, x i₀ ≤ x i) {k : ι → ℕ} (hk : ∃ i ∈ s, k i ≠ 0) :
    x i₀ + ∑ j ∈ s, (x j - x i₀) * (k j : ℝ) * (1 - x j) ^ (k j - 1) *
        (∏ i ∈ s.erase j, (1 - x i) ^ k i) ≤ 1 - ∏ i ∈ s, (1 - x i) ^ k i := by
  have hy0 : ∀ i ∈ s, 0 ≤ 1 - x i := fun i hi ↦ sub_nonneg.mpr (hx1 i hi)
  have hyx : ∀ i ∈ s, 1 - x i ≤ 1 - x i₀ := fun i hi ↦ sub_le_sub_left (hmin i hi) 1
  have hsub := sum_partial_mul_sub_le_prod_pow_sub_prod_pow s hy0 hyx k
  rw [Finset.prod_pow_eq_pow_sum s k (1 - x i₀)] at hsub
  rcases hk with ⟨i₁, hi₁, hki₁⟩
  have hsum_ne : ∑ i ∈ s, k i ≠ 0 := fun h0 ↦
    hki₁ (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₁).trans h0.le))
  have hpow_le : (1 - x i₀) ^ (∑ i ∈ s, k i) ≤ 1 - x i₀ :=
    pow_le_of_le_one (hy0 i₀ hi₀) (sub_le_self 1 (hx0 i₀ hi₀)) hsum_ne
  have hsum_eq : ∑ j ∈ s, (x j - x i₀) * (k j : ℝ) * (1 - x j) ^ (k j - 1) *
        (∏ i ∈ s.erase j, (1 - x i) ^ k i) =
      ∑ j ∈ s, (k j : ℝ) * (1 - x j) ^ (k j - 1) *
        (∏ i ∈ s.erase j, (1 - x i) ^ k i) * ((1 - x i₀) - (1 - x j)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq]
  linarith

end MonomialSubgradient

section HasFiniteCoordFirstMoment

variable {ι : Type*}

/-- Predicate asserting that `p : PMF (ι → ℕ)` on an arbitrary index type $\iota$ has finite $j$-th
coordinate first moment, i.e., $\sum_{k \in \mathbb{N}^\iota} p(k) k_j$ is summable in
$\mathbb{R}$. -/
def HasFiniteCoordFirstMoment (p : PMF (ι → ℕ)) (j : ι) : Prop :=
  Summable (fun k : ι → ℕ ↦ (p k).toReal * (k j : ℝ))

/-- Propositional unfolding equality for `ProbabilityTheory.HasFiniteCoordFirstMoment`. -/
lemma hasFiniteCoordFirstMoment_def (p : PMF (ι → ℕ)) (j : ι) :
    HasFiniteCoordFirstMoment p j = Summable (fun k : ι → ℕ ↦ (p k).toReal * (k j : ℝ)) := (rfl)

/-- Equivalence characterizing `HasFiniteCoordFirstMoment p j` by summability of
$k \mapsto p(k) k_j$. -/
@[simp, grind =]
lemma hasFiniteCoordFirstMoment_iff (p : PMF (ι → ℕ)) (j : ι) :
    HasFiniteCoordFirstMoment p j ↔ Summable (fun k : ι → ℕ ↦ (p k).toReal * (k j : ℝ)) := Iff.rfl

/-- Every Dirac point mass `PMF.pure k₀` has finite first moment in every coordinate $j$. -/
@[grind .]
theorem hasFiniteCoordFirstMoment_pure (k₀ : ι → ℕ) (j : ι) :
    HasFiniteCoordFirstMoment (PMF.pure k₀) j := by
  classical
  rw [hasFiniteCoordFirstMoment_iff]
  refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
  simp only [Finset.mem_singleton] at hk
  simp [PMF.pure_apply, hk]

/-- Joint positive witness on a `[Nontrivial]` index type for `HasFiniteCoordFirstMoment`. -/
theorem exists_nontrivial_hasFiniteCoordFirstMoment :
    ∃ (ι : Type) (_ : Nontrivial ι) (p : PMF (ι → ℕ)) (j : ι), HasFiniteCoordFirstMoment p j :=
  ⟨Fin 2, inferInstance, PMF.pure (fun _ ↦ 1), 0, hasFiniteCoordFirstMoment_pure (fun _ ↦ 1) 0⟩

/-- On any index type $\iota$ and coordinate $j \in \iota$, there exists `p : PMF (ι → ℕ)` failing
`HasFiniteCoordFirstMoment p j`. -/
theorem exists_not_hasFiniteCoordFirstMoment (j : ι) :
    ∃ p : PMF (ι → ℕ), ¬ HasFiniteCoordFirstMoment p j := by
  classical
  let w : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / (((n + 1 : ℝ)) * ((n + 2 : ℝ))))
  have hw_hasSum : HasSum (fun n : ℕ ↦ 1 / (((n + 1 : ℝ)) * ((n + 2 : ℝ)))) 1 := by
    have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (((n + 1 : ℝ)) * ((n + 2 : ℝ)))) =
        1 - 1 / ((N + 1 : ℝ)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp; ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    simp_rw [htel]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hw_enn : HasSum w 1 := by
    let u : ℕ → ℝ≥0 := fun n ↦ ⟨1 / (((n + 1 : ℝ)) * ((n + 2 : ℝ))), by positivity⟩
    have h_eq : w = fun n ↦ (u n : ℝ≥0∞) :=
      funext fun _ ↦ ENNReal.ofReal_eq_coe_nnreal (by positivity)
    rw [h_eq]
    exact ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp hw_hasSum)
  let q : PMF ℕ := ⟨w, hw_enn⟩
  let emb : ℕ → (ι → ℕ) := fun n i ↦ if i = j then n + 1 else 0
  have hemb_inj : Function.Injective emb := fun m n hmn ↦ by simpa [emb] using congr_fun hmn j
  refine ⟨q.map emb, ?_⟩
  rw [hasFiniteCoordFirstMoment_iff]
  intro hsum
  have hcomp : Summable (fun n : ℕ ↦ ((q.map emb) (emb n)).toReal * ((emb n j : ℕ) : ℝ)) :=
    hsum.comp_injective hemb_inj
  have hmap_eq : ∀ n : ℕ, (q.map emb) (emb n) = w n := fun n ↦ by
    rw [PMF.map_apply, tsum_eq_single n]
    · simp only [↓reduceIte]; rfl
    · intro m hmn; simp [hemb_inj.ne hmn.symm]
  have hterm : (fun n : ℕ ↦ ((q.map emb) (emb n)).toReal * ((emb n j : ℕ) : ℝ)) =
      fun n : ℕ ↦ 1 / ((n + 2 : ℝ)) := by
    ext n
    rw [hmap_eq n]
    simp only [w, emb, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [ENNReal.toReal_ofReal (by positivity)]
    have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hterm] at hcomp
  have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / ((n : ℝ))) 2).mp
  exact Real.not_summable_one_div_natCast (hshift (by simpa [add_assoc] using hcomp))

/-- Joint negative witness on a `[Nontrivial]` index type for `HasFiniteCoordFirstMoment`. -/
theorem exists_nontrivial_not_hasFiniteCoordFirstMoment :
    ∃ (ι : Type) (_ : Nontrivial ι) (p : PMF (ι → ℕ)) (j : ι), ¬ HasFiniteCoordFirstMoment p j :=
  let ⟨p, hp⟩ := exists_not_hasFiniteCoordFirstMoment (0 : Fin 2)
  ⟨Fin 2, inferInstance, p, 0, hp⟩

/-- Finite coordinate first moments descend to subset marginals `p.map S.domRestrict`. -/
lemma HasFiniteCoordFirstMoment.map_domRestrict {p : PMF (ι → ℕ)} {S : Set ι} {i : S}
    (hp : HasFiniteCoordFirstMoment p i.val) :
    HasFiniteCoordFirstMoment (p.map S.domRestrict) i := by
  classical
  rw [hasFiniteCoordFirstMoment_iff] at hp ⊢
  have h1 : ∑' k : ι → ℕ, p k * (k i.val : ℝ≥0∞) ≠ ⊤ := by
    have h_eq : ∀ k : ι → ℕ, p k * (k i.val : ℝ≥0∞) =
        ENNReal.ofReal ((p k).toReal * (k i.val : ℝ)) := fun k ↦ by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (p.apply_ne_top k), ENNReal.ofReal_natCast]
    simp_rw [h_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hp]
    exact ENNReal.ofReal_ne_top
  have h2 : (∑' m : S → ℕ, (p.map S.domRestrict) m * (m i : ℝ≥0∞)) =
      ∑' k : ι → ℕ, p k * (k i.val : ℝ≥0∞) := by
    simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_eq_single (S.domRestrict k)]
    · simp only [↓reduceIte, Set.domRestrict_apply]
    · intro m hm; simp only [hm, ↓reduceIte, zero_mul]
  exact (ENNReal.summable_toReal (h2 ▸ h1)).congr fun m ↦ by simp [ENNReal.toReal_mul]

/-- Integrability of $k \mapsto k_j$ under `p.toMeasure` on a finite type $\iota$ when
`HasFiniteCoordFirstMoment p j` holds. -/
theorem HasFiniteCoordFirstMoment.integrable_coord [Finite ι]
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j) :
    Integrable (fun k : ι → ℕ ↦ (k j : ℝ)) p.toMeasure := by
  cases nonempty_fintype ι
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_countable']
  have h_eq : ∀ k : ι → ℕ, ‖(k j : ℝ)‖ₑ * p.toMeasure {k} =
      ENNReal.ofReal ((p k).toReal * (k j : ℝ)) := fun k ↦ by
    rw [PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (p.apply_ne_top k), mul_comm]
    congr 1; simp
  simp_rw [h_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hp]
  exact ENNReal.ofReal_lt_top

end HasFiniteCoordFirstMoment

section MultivariatePGFPartialDeriv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Formal $j$-th partial derivative series of `multivariatePGF p` on a finite type $\iota$ (with
truncating subtraction $k_j - 1$): $(\partial_j G_p)(x) = \sum_k p(k) k_j x_j^{k_j - 1}
\prod_{i \in \iota \setminus \{j\}} x_i^{k_i}$. -/
noncomputable def multivariatePGFPartialDeriv (p : PMF (ι → ℕ)) (j : ι) (x : ι → ℝ) : ℝ :=
  ∑' k : ι → ℕ, (p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
    ∏ i ∈ Finset.univ.erase j, x i ^ k i)

/-- Function-level unfolding formula for `ProbabilityTheory.multivariatePGFPartialDeriv`. -/
lemma multivariatePGFPartialDeriv_def (p : PMF (ι → ℕ)) (j : ι) :
    multivariatePGFPartialDeriv p j = fun x : ι → ℝ ↦
      ∑' k : ι → ℕ, (p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
        ∏ i ∈ Finset.univ.erase j, x i ^ k i) := (rfl)

/-- Pointwise series formula for `multivariatePGFPartialDeriv` (left untagged for `simp`). -/
lemma multivariatePGFPartialDeriv_apply (p : PMF (ι → ℕ)) (j : ι) (x : ι → ℝ) :
    multivariatePGFPartialDeriv p j x =
      ∑' k : ι → ℕ, (p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
        ∏ i ∈ Finset.univ.erase j, x i ^ k i) := rfl

private lemma norm_partialDerivSummand_le (p : PMF (ι → ℕ)) (j : ι) (k : ι → ℕ)
    {x : ι → ℝ} {M : ℝ} (hx : ∀ i : ι, |x i| ≤ 1) (hM : (k j : ℝ) * |x j| ^ (k j - 1) ≤ M) :
    ‖(p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
      ∏ i ∈ Finset.univ.erase j, x i ^ k i)‖ ≤ (p k).toReal * M := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (k j)), abs_pow, Finset.abs_prod]
  have hprod : ∏ i ∈ Finset.univ.erase j, |x i ^ k i| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      (abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) (hx i))
  calc (p k).toReal * ((k j : ℝ) * |x j| ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, |x i ^ k i|)
      ≤ (p k).toReal * ((k j : ℝ) * |x j| ^ (k j - 1) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by positivity))
          ENNReal.toReal_nonneg
    _ ≤ (p k).toReal * M := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hM ENNReal.toReal_nonneg

private lemma partialDerivSummand_mono (p : PMF (ι → ℕ)) (j : ι)
    {x y : ι → ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (k : ι → ℕ) :
    (p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ k i) ≤
      (p k).toReal * ((k j : ℝ) * y j ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, y i ^ k i) :=
  mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx0 j) (hxy j) _) (Nat.cast_nonneg _))
    (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx0 i) _)
      fun i _ ↦ pow_le_pow_left₀ (hx0 i) (hxy i) _)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx0 i) _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ((hx0 j).trans (hxy j)) _))) ENNReal.toReal_nonneg

/-- Evaluating `multivariatePGFPartialDeriv p j` at $0$ recovers $p(e_j)$ at `Pi.single j 1`. -/
@[simp, grind =]
theorem multivariatePGFPartialDeriv_zero (p : PMF (ι → ℕ)) (j : ι) :
    multivariatePGFPartialDeriv p j 0 = (p (Pi.single j 1)).toReal := by
  rw [multivariatePGFPartialDeriv_apply, tsum_eq_single (Pi.single j 1)]
  · have hprod : ∏ i ∈ Finset.univ.erase j, (0 : ℝ) ^ (Pi.single j 1 : ι → ℕ) i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), pow_zero]
    simp [hprod]
  · intro k hk
    by_cases hkj : k j = 1
    · have ⟨i, hi, hki⟩ : ∃ i ∈ Finset.univ.erase j, k i ≠ 0 := by
        by_contra! h0; apply hk; ext i
        by_cases hij : i = j
        · subst hij; simp [hkj]
        · rw [h0 i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), Pi.single_eq_of_ne hij]
      rw [Finset.prod_eq_zero hi (zero_pow hki), mul_zero, mul_zero]
    · rcases eq_or_ne (k j) 0 with h0 | hgt
      · simp [h0]
      · have hsub : k j - 1 ≠ 0 := by omega
        simp [zero_pow hsub]

/-- Evaluating `multivariatePGFPartialDeriv` on `PMF.pure k₀` yields
$(k_0)_j x_j^{(k_0)_j - 1} \prod_{i \ne j} x_i^{(k_0)_i}$ at every $x \in \mathbb{R}^\iota$. -/
@[simp, grind =]
theorem multivariatePGFPartialDeriv_pure (k₀ : ι → ℕ) (j : ι) (x : ι → ℝ) :
    multivariatePGFPartialDeriv (PMF.pure k₀) j x =
      (k₀ j : ℝ) * x j ^ (k₀ j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ k₀ i := by
  rw [multivariatePGFPartialDeriv_apply, tsum_eq_single k₀]
  · simp
  · intro k hk; simp [PMF.pure_apply, hk]

/-- Whenever $x \ge 0$ coordinatewise and the defining series of
`multivariatePGFPartialDeriv p j x` is summable, `multivariatePGFPartialDeriv p j x` is
nonnegative. -/
theorem multivariatePGFPartialDeriv_nonneg_of_summable (p : PMF (ι → ℕ)) (j : ι)
    {x : ι → ℝ} (hx : 0 ≤ x)
    (hsum : Summable (fun k : ι → ℕ ↦ (p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
      ∏ i ∈ Finset.univ.erase j, x i ^ k i))) :
    0 ≤ multivariatePGFPartialDeriv p j x := by
  rw [multivariatePGFPartialDeriv_apply]
  exact hsum.hasSum.nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx j) _))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _))

/-- Under `HasFiniteCoordFirstMoment p j`, the formal $j$-th partial derivative series at $1$ has
sum $\sum_{k \in \mathbb{N}^\iota} p(k) k_j$. -/
theorem HasFiniteCoordFirstMoment.hasSum_multivariatePGFPartialDeriv_one
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j) :
    HasSum (fun k : ι → ℕ ↦ (p k).toReal * ((k j : ℝ) * (1 : ℝ) ^ (k j - 1) *
        ∏ i ∈ Finset.univ.erase j, (1 : ℝ) ^ k i))
      (∑' k : ι → ℕ, (p k).toReal * (k j : ℝ)) :=
  hp.hasSum.congr fun _ ↦ by simp

/-- Under `HasFiniteCoordFirstMoment p j`, evaluating `multivariatePGFPartialDeriv p j` at $1$
equals $\sum_{k \in \mathbb{N}^\iota} p(k) k_j$. -/
theorem HasFiniteCoordFirstMoment.multivariatePGFPartialDeriv_one_eq_tsum
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j) :
    multivariatePGFPartialDeriv p j 1 = ∑' k : ι → ℕ, (p k).toReal * (k j : ℝ) :=
  hp.hasSum_multivariatePGFPartialDeriv_one.tsum_eq

/-- Under `HasFiniteCoordFirstMoment p j`, evaluating `multivariatePGFPartialDeriv p j` at $1$
equals $\int k_j \, d\mu_p(k)$ with respect to `p.toMeasure`. -/
theorem HasFiniteCoordFirstMoment.multivariatePGFPartialDeriv_one_eq_integral
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j) :
    multivariatePGFPartialDeriv p j 1 = ∫ k : ι → ℕ, (k j : ℝ) ∂p.toMeasure := by
  rw [PMF.integral_eq_tsum p _ hp.integrable_coord, hp.multivariatePGFPartialDeriv_one_eq_tsum]
  rfl

/-- Without moment assumptions, the norm series of `multivariatePGFPartialDeriv p j x` is summable
whenever $|x_i| \le 1$ for all $i \in \iota$ and $|x_j| < 1$. -/
theorem summable_norm_multivariatePGFPartialDeriv_of_abs_lt_one (p : PMF (ι → ℕ))
    (j : ι) {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) (hxj : |x j| < 1) :
    Summable (fun k : ι → ℕ ↦ ‖(p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
      ∏ i ∈ Finset.univ.erase j, x i ^ k i)‖) := by
  have hgeom : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |x j| ^ n) := by
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * |x j| ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by simpa [Real.norm_eq_abs] using hxj)
    simpa [add_mul] using h1.add (summable_geometric_of_lt_one (abs_nonneg _) hxj)
  let M : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * |x j| ^ n
  have hM : ∀ n : ℕ, (n : ℝ) * |x j| ^ (n - 1) ≤ M := fun n ↦ by
    cases n with
    | zero => simp only [CharP.cast_eq_zero, zero_mul]; exact tsum_nonneg fun _ ↦ by positivity
    | succ m => simpa [M] using hgeom.le_tsum m fun _ _ ↦ by positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_partialDerivSummand_le p j k hx (hM (k j)))
    ((summable_pmf_toReal p).mul_right M)

/-- Without moment assumptions, the $j$-th partial derivative series of `multivariatePGF p` is
summable whenever $|x_i| \le 1$ for all $i \in \iota$ and $|x_j| < 1$. -/
theorem summable_multivariatePGFPartialDeriv_of_abs_lt_one (p : PMF (ι → ℕ))
    (j : ι) {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) (hxj : |x j| < 1) :
    Summable (fun k : ι → ℕ ↦ (p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
      ∏ i ∈ Finset.univ.erase j, x i ^ k i)) :=
  (summable_norm_multivariatePGFPartialDeriv_of_abs_lt_one p j hx hxj).of_norm

/-- Under `HasFiniteCoordFirstMoment p j`, the norm series of `multivariatePGFPartialDeriv p j x`
is summable at every $x \in [-1, 1]^\iota$. -/
theorem HasFiniteCoordFirstMoment.summable_norm_multivariatePGFPartialDeriv
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j)
    {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    Summable (fun k : ι → ℕ ↦ ‖(p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
      ∏ i ∈ Finset.univ.erase j, x i ^ k i)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_partialDerivSummand_le p j k hx
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg _) (hx j)))) hp

/-- Under `HasFiniteCoordFirstMoment p j`, the $j$-th partial derivative series of
`multivariatePGF p` is summable at every $x \in [-1, 1]^\iota$. -/
theorem HasFiniteCoordFirstMoment.summable_multivariatePGFPartialDeriv
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j)
    {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    Summable (fun k : ι → ℕ ↦ (p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
      ∏ i ∈ Finset.univ.erase j, x i ^ k i)) :=
  (hp.summable_norm_multivariatePGFPartialDeriv hx).of_norm

/-- Nonnegativity of `multivariatePGFPartialDeriv p j x` whenever $x \ge 0$, $|x_i| \le 1$ for all
$i \in \iota$, and $|x_j| < 1$. -/
theorem multivariatePGFPartialDeriv_nonneg_of_abs_lt_one (p : PMF (ι → ℕ)) (j : ι)
    {x : ι → ℝ} (hx0 : 0 ≤ x) (hx : ∀ i : ι, |x i| ≤ 1) (hxj : |x j| < 1) :
    0 ≤ multivariatePGFPartialDeriv p j x :=
  multivariatePGFPartialDeriv_nonneg_of_summable p j hx0
    (summable_multivariatePGFPartialDeriv_of_abs_lt_one p j hx hxj)

/-- Nonnegativity of `multivariatePGFPartialDeriv p j x` at $x \in [0, 1]^\iota$ with $x_j < 1$. -/
theorem multivariatePGFPartialDeriv_nonneg_of_lt_one (p : PMF (ι → ℕ)) (j : ι)
    {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) (hxj : x j < 1) :
    0 ≤ multivariatePGFPartialDeriv p j x :=
  multivariatePGFPartialDeriv_nonneg_of_abs_lt_one p j hx.1
    (abs_le_one_of_nonneg_of_le_one hx.1 hx.2) ((abs_of_nonneg (hx.1 j)).symm ▸ hxj)

/-- Under `HasFiniteCoordFirstMoment p j`, `multivariatePGFPartialDeriv p j` is nonnegative on
$[0, 1]^\iota$. -/
theorem HasFiniteCoordFirstMoment.multivariatePGFPartialDeriv_nonneg
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j)
    {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    0 ≤ multivariatePGFPartialDeriv p j x :=
  multivariatePGFPartialDeriv_nonneg_of_summable p j hx.1
    (hp.summable_multivariatePGFPartialDeriv (abs_le_one_of_nonneg_of_le_one hx.1 hx.2))

/-- Monotonicity of `multivariatePGFPartialDeriv p j` when $0 \le x \le y \le 1$ and $y_j < 1$. -/
theorem multivariatePGFPartialDeriv_mono_of_lt_one (p : PMF (ι → ℕ)) (j : ι)
    {x y : ι → ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) (hyj : y j < 1) :
    multivariatePGFPartialDeriv p j x ≤ multivariatePGFPartialDeriv p j y :=
  (summable_multivariatePGFPartialDeriv_of_abs_lt_one p j
    (abs_le_one_of_nonneg_of_le_one hx0 (hxy.trans hy1))
    ((abs_of_nonneg (hx0 j)).symm ▸ (hxy j).trans_lt hyj)).tsum_le_tsum
    (partialDerivSummand_mono p j hx0 hxy)
    (summable_multivariatePGFPartialDeriv_of_abs_lt_one p j
      (abs_le_one_of_nonneg_of_le_one (hx0.trans hxy) hy1)
      ((abs_of_nonneg ((hx0 j).trans (hxy j))).symm ▸ hyj))

/-- Monotonicity of `multivariatePGFPartialDeriv p j` on $[0, 1]^\iota$ under
`HasFiniteCoordFirstMoment p j`. -/
theorem HasFiniteCoordFirstMoment.multivariatePGFPartialDeriv_mono
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j)
    {x y : ι → ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    multivariatePGFPartialDeriv p j x ≤ multivariatePGFPartialDeriv p j y :=
  (hp.summable_multivariatePGFPartialDeriv
    (abs_le_one_of_nonneg_of_le_one hx0 (hxy.trans hy1))).tsum_le_tsum
    (partialDerivSummand_mono p j hx0 hxy)
    (hp.summable_multivariatePGFPartialDeriv
      (abs_le_one_of_nonneg_of_le_one (hx0.trans hxy) hy1))

end MultivariatePGFPartialDeriv

end ProbabilityTheory
