module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Approximation.SimplexBernstein.PeriodicModulus
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Corominas Non-Polynomiality and Mhaskar Quantitative Shallow Network Rates

Quantitative approximation theory for single-hidden-layer (shallow) neural networks on
symmetric Euclidean cubes `[-R, R]^d` (`ShallowNetwork.closedCube d R`): Corominas's smooth
non-polynomiality theorem, fixed-width `(K + 1)^d ≤ M` grid finite-difference multivariate
polynomial synthesis, explicit-constant coordinate-degree $C^1$ Chebyshev–Jackson rates, Mhaskar's
$O(M^{-1/d})$ shallow network uniform approximation rates, and positive/sharpness witnesses.

## Main declarations

* `ShallowNetwork.exists_polynomial_of_forall_exists_iteratedDeriv_eq_zero`,
  `ShallowNetwork.exists_forall_iteratedDeriv_ne_zero_of_not_polynomial`,
  `ShallowNetwork.exists_forall_iteratedDeriv_ne_zero_iff_not_polynomial`,
  `ShallowNetwork.not_exists_polynomial_of_bounded_nonconstant`,
  `ShallowNetwork.tanh_not_polynomial`: Corominas's theorem and `Real.tanh` non-polynomiality.
* `ShallowNetwork.closedCube`, `ShallowNetwork.c1CubeNorm`,
  `ShallowNetwork.c1CubeNorm_le_of_bounds`, `ShallowNetwork.abs_le_c1CubeNorm`,
  `ShallowNetwork.norm_fderivWithin_le_c1CubeNorm`, `ShallowNetwork.mhaskarConst`,
  `ShallowNetwork.mhaskarConst_def`, `ShallowNetwork.four_le_mhaskarConst`,
  `ShallowNetwork.mhaskarConst_pos`, `ShallowNetwork.mhaskarConst_mono`:
  symmetric closed cubes, $C^1$ norm API, and explicit dimension-only Mhaskar constant.
* `ShallowNetwork.exists_params_sup_sub_mvPoly_lt_of_iteratedDeriv_ne_zero`,
  `ShallowNetwork.exists_params_sup_sub_mvPoly_lt`: fixed-width grid polynomial synthesis.
* `MvPolynomial.exists_degreeOf_le_sup_sub_le_of_contDiffOn_closedCube`: explicit-constant
  coordinate-degree $C^1$ Chebyshev–Jackson rate on `closedCube d R`.
* `ShallowNetwork.bddBelow_image_univ_sSup_abs_eval_sub`,
  `ShallowNetwork.exists_mu_inf_sup_sub_le_of_contDiffOn_closedCube`,
  `ShallowNetwork.exists_mu_iInf_sup_sub_le_of_contDiffOn_closedCube`,
  `ShallowNetwork.exists_mu_params_sup_sub_le_add_of_contDiffOn_closedCube`,
  `ShallowNetwork.exists_params_sup_sub_le_mhaskarConst`,
  `ShallowNetwork.exists_mu_params_sup_sub_le_of_c1CubeNorm_le`: Mhaskar $O(M^{-1/d})$ rates.
* `ShallowNetwork.witness_corominas_tanh`, `ShallowNetwork.witness_mhaskar_rate_tanh_fin2`,
  `ShallowNetwork.witness_sq_activation_cube_err_ge_quarter`,
  `ShallowNetwork.witness_sq_activation_not_lt_quarter`: positive and sharpness witnesses.

## References

* Mario Sperl, Luca Saluzzi, Dante Kalise, Lars Grüne, *Separable Approximations of Optimal
  Value Functions and Their Representation by Neural Networks*, arXiv:2502.08559 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Finset InnerProductSpace NNReal Real

namespace ShallowNetwork

/-! ### Section 1: Corominas's non-polynomiality theorem -/

private lemma cdOfTop {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {n : ℕ∞} :
    ContDiff ℝ (n : WithTop ℕ∞) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
private lemma contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) :=
  contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞)) fun j _ ↦ by
    have hcomp : iteratedDeriv j (iteratedDeriv m f) = iteratedDeriv (j + m) f := by
      induction j with | zero => simp | succ j ih => simp [iteratedDeriv_succ, ih, Nat.succ_add]
    rw [hcomp]
    exact hf.differentiable_iteratedDeriv _ (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
private lemma contDiff_poly_eval (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i from
    funext Polynomial.eval_eq_sum_range]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
private lemma iteratedDeriv_poly_eq_zero_of_gt (p : Polynomial ℝ) {m : ℕ}
    (hm : p.natDegree < m) (x : ℝ) : iteratedDeriv m (fun t : ℝ ↦ p.eval t) x = 0 := by
  rw [show (fun t : ℝ ↦ p.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i from
    funext Polynomial.eval_eq_sum_range,
    iteratedDeriv_fun_sum (f := fun i t ↦ p.coeff i * t ^ i) fun i _ ↦
      (cdOfTop (contDiff_const.mul (contDiff_id.pow i))).contDiffAt]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul, mul_zero]
private lemma eq_sum_taylor_of_iteratedDeriv_eq_zero_on {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I) (N : ℕ)
    (hzero : ∀ y ∈ I, iteratedDeriv N g y = 0) {t : ℝ} (ht : t ∈ I) :
    g t = ∑ i ∈ Finset.range N, (i.factorial : ℝ)⁻¹ * iteratedDeriv i g c * (t - c) ^ i := by
  cases N with
  | zero => simpa [iteratedDeriv_zero] using hzero t ht
  | succ n =>
    rcases eq_or_ne c t with rfl | hct
    · rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [sub_self, zero_pow hi])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]; simp [iteratedDeriv_zero]
    · obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hct
        (cdOfTop (n := (n + 1 : ℕ)) hg).contDiffOn
      rw [hzero x' (hI.ordConnected.uIcc_subset hc ht ⟨hx'.1.le, hx'.2.le⟩), zero_mul, zero_div,
        sub_eq_zero, taylor_within_apply] at hrem
      rw [hrem]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hct)
        (cdOfTop (n := (i : ℕ)) hg).contDiffAt left_mem_uIcc]; simp [smul_eq_mul]; ring
private lemma poly_eq_of_forall_iteratedDeriv_eq {p₁ p₂ : Polynomial ℝ} (a : ℝ)
    (h : ∀ m : ℕ,
      iteratedDeriv m (fun u ↦ p₁.eval u) a = iteratedDeriv m (fun u ↦ p₂.eval u) a) :
    p₁ = p₂ := by
  set N := max p₁.natDegree p₂.natDegree + 1
  refine Polynomial.funext fun t ↦ ?_
  rw [eq_sum_taylor_of_iteratedDeriv_eq_zero_on (contDiff_poly_eval p₁) convex_univ (mem_univ a) N
      (fun y _ ↦ iteratedDeriv_poly_eq_zero_of_gt p₁ (by omega) y) (mem_univ t),
    eq_sum_taylor_of_iteratedDeriv_eq_zero_on (contDiff_poly_eval p₂) convex_univ (mem_univ a) N
      (fun y _ ↦ iteratedDeriv_poly_eq_zero_of_gt p₂ (by omega) y) (mem_univ t)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]
private lemma iteratedDeriv_poly_eq_zero_of_forall_ge {p : Polynomial ℝ} {k₀ : ℕ} (a : ℝ)
    (h : ∀ m ≥ k₀, iteratedDeriv m (fun u ↦ p.eval u) a = 0) (x : ℝ) :
    iteratedDeriv k₀ (fun u ↦ p.eval u) x = 0 := by
  set N := max k₀ (p.natDegree + 1)
  have hrep : (fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦
      ∑ i ∈ Finset.range k₀,
        (i.factorial : ℝ)⁻¹ * iteratedDeriv i (fun u ↦ p.eval u) a * (t - a) ^ i :=
    funext fun t ↦ by
      rw [eq_sum_taylor_of_iteratedDeriv_eq_zero_on (contDiff_poly_eval p) convex_univ
        (mem_univ a) N (fun y _ ↦ iteratedDeriv_poly_eq_zero_of_gt p (by omega) y) (mem_univ t)]
      symm; refine Finset.sum_subset (Finset.range_mono (le_max_left k₀ _)) fun i hi hnot ↦ ?_
      rw [Finset.mem_range] at hi hnot; rw [h i (by omega), mul_zero, zero_mul]
  rw [hrep, iteratedDeriv_fun_sum (f := fun i t ↦
      (i.factorial : ℝ)⁻¹ * iteratedDeriv i (fun u ↦ p.eval u) a * (t - a) ^ i) fun i _ ↦
    (cdOfTop (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow i))).contDiffAt]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_sub_const k₀ (fun z : ℝ ↦ z ^ i) a) x, iteratedDeriv_pow,
    Nat.descFactorial_eq_zero_iff_lt.mpr hi, Nat.cast_zero, zero_mul, mul_zero]
private lemma iteratedDeriv_eqOn_Icc_of_eqOn_Ioo {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) {a b : ℝ} (hab : a < b)
    (heq : ∀ y ∈ Ioo a b, f₁ y = f₂ y) (m : ℕ) :
    EqOn (iteratedDeriv m f₁) (iteratedDeriv m f₂) (Icc a b) := by
  have hIoo : EqOn (iteratedDeriv m f₁) (iteratedDeriv m f₂) (Ioo a b) := fun y hy ↦
    Filter.EventuallyEq.iteratedDeriv_eq m
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) heq)
  rw [← closure_Ioo hab.ne]
  exact hIoo.closure (contDiff_iteratedDeriv_top hf₁ m).continuous
    (contDiff_iteratedDeriv_top hf₂ m).continuous
private def localPolySet (σ : ℝ → ℝ) : Set ℝ :=
  {x : ℝ | ∃ ε > 0, ∃ p : Polynomial ℝ, ∀ y ∈ Ioo (x - ε) (x + ε), σ y = p.eval y}
private lemma isOpen_localPolySet (σ : ℝ → ℝ) : IsOpen (localPolySet σ) := by
  rw [Metric.isOpen_iff]; rintro x ⟨ε, hε, p, hp⟩; refine ⟨ε, hε, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
  exact ⟨min (z - (x - ε)) (x + ε - z), lt_min (by linarith) (by linarith), p, fun y hy ↦
    hp y ⟨by linarith [hy.1, min_le_left (z - (x - ε)) (x + ε - z)],
      by linarith [hy.2, min_le_right (z - (x - ε)) (x + ε - z)]⟩⟩

private lemma exists_poly_eq_on_of_subset_localPolySet {σ : ℝ → ℝ}
    {S : Set ℝ} (hS_open : IsOpen S) (hS_conn : IsPreconnected S) (hSU : S ⊆ localPolySet σ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ S, σ x = p.eval x := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  · let V : Polynomial ℝ → Set ℝ := fun p ↦
      {x ∈ S | ∃ ε > 0, ∀ y ∈ Ioo (x - ε) (x + ε), σ y = p.eval y}
    have hV_open (p : Polynomial ℝ) : IsOpen (V p) := by
      rw [Metric.isOpen_iff]; rintro x ⟨hxS, ε₁, hε₁, hp₁⟩
      obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.mp hS_open x hxS
      set ε := min ε₁ ε₂; refine ⟨ε, lt_min hε₁ hε₂, fun z hz ↦ ?_⟩
      have hzS : z ∈ S := hball (Metric.ball_subset_ball (min_le_right _ _) hz)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
      set δ := min (z - (x - ε)) (x + ε - z)
      refine ⟨hzS, δ, lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
      have := min_le_left (z - (x - ε)) (x + ε - z); have := min_le_right (z - (x - ε)) (x + ε - z)
      have := min_le_left ε₁ ε₂; exact hp₁ y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hV_disj {p₁ p₂ : Polynomial ℝ} (hne : p₁ ≠ p₂) : Disjoint (V p₁) (V p₂) := by
      rw [Set.disjoint_left]; rintro z ⟨-, ε₁, hε₁, hp₁⟩ ⟨-, ε₂, hε₂, hp₂⟩; apply hne
      set ε := min ε₁ ε₂; have hε : 0 < ε := lt_min hε₁ hε₂
      have heq : ∀ y ∈ Ioo (z - ε) (z + ε), p₁.eval y = p₂.eval y := fun y hy ↦
        (hp₁ y ⟨by linarith [hy.1, min_le_left ε₁ ε₂],
          by linarith [hy.2, min_le_left ε₁ ε₂]⟩).symm.trans
          (hp₂ y ⟨by linarith [hy.1, min_le_right ε₁ ε₂],
            by linarith [hy.2, min_le_right ε₁ ε₂]⟩)
      exact poly_eq_of_forall_iteratedDeriv_eq z fun m ↦
        iteratedDeriv_eqOn_Icc_of_eqOn_Ioo (contDiff_poly_eval p₁) (contDiff_poly_eval p₂)
          (by linarith) heq m ⟨by linarith, by linarith⟩
    obtain ⟨ε₀, hε₀, p₀, hp₀⟩ := hSU hx₀
    let W : Set ℝ := ⋃ (q : Polynomial ℝ) (_ : q ≠ p₀), V q
    have hW_open : IsOpen W := isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦ hV_open q
    have hSW : S ⊆ V p₀ ∪ W := fun x hx ↦ by
      obtain ⟨ε, hε, q, hq⟩ := hSU hx
      by_cases hqp : q = p₀
      · subst hqp; exact Or.inl ⟨hx, ε, hε, hq⟩
      · exact Or.inr (mem_iUnion₂.mpr ⟨q, hqp, hx, ε, hε, hq⟩)
    have hW_empty : ¬ (S ∩ W).Nonempty := fun hWne ↦ by
      rcases hS_conn (V p₀) W (hV_open p₀) hW_open hSW ⟨x₀, hx₀, hx₀, ε₀, hε₀, hp₀⟩ hWne with
        ⟨z, _, hzV, hzW⟩
      rcases mem_iUnion₂.mp hzW with ⟨q, hqp, hzq⟩
      exact Set.disjoint_left.mp (hV_disj hqp.symm) hzV hzq
    refine ⟨p₀, fun x hx ↦ ?_⟩
    rcases hSW hx with ⟨_, ε, hε, hp⟩ | hxW
    · exact hp x ⟨by linarith, by linarith⟩
    · exact False.elim (hW_empty ⟨x, hx, hxW⟩)

private lemma exists_ne_near_of_mem_compl_localPolySet {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {x : ℝ} (hx : x ∈ (localPolySet σ)ᶜ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ (localPolySet σ)ᶜ, y ≠ x ∧ |y - x| < δ := by
  by_contra h; push Not at h
  have hleft : Ioo (x - δ) x ⊆ localPolySet σ := fun y hy ↦ by
    by_contra hyF; have hge := h y hyF (ne_of_lt hy.2)
    rw [abs_of_neg (by linarith [hy.2])] at hge; linarith [hy.1]
  have hright : Ioo x (x + δ) ⊆ localPolySet σ := fun y hy ↦ by
    by_contra hyF; have hge := h y hyF (ne_of_gt hy.1)
    rw [abs_of_pos (by linarith [hy.1])] at hge; linarith [hy.2]
  obtain ⟨p₁, hp₁⟩ := exists_poly_eq_on_of_subset_localPolySet isOpen_Ioo isPreconnected_Ioo hleft
  obtain ⟨p₂, hp₂⟩ := exists_poly_eq_on_of_subset_localPolySet isOpen_Ioo isPreconnected_Ioo hright
  obtain rfl : p₁ = p₂ := poly_eq_of_forall_iteratedDeriv_eq x fun m ↦
    (iteratedDeriv_eqOn_Icc_of_eqOn_Ioo hσ (contDiff_poly_eval p₁) (by linarith) hp₁ m
      ⟨by linarith, le_rfl⟩).symm.trans
    (iteratedDeriv_eqOn_Icc_of_eqOn_Ioo hσ (contDiff_poly_eval p₂) (by linarith) hp₂ m
      ⟨le_rfl, by linarith⟩)
  refine hx ⟨δ, hδ, p₁, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · exact hp₁ y ⟨hy.1, hlt⟩
  · simpa [iteratedDeriv_zero] using iteratedDeriv_eqOn_Icc_of_eqOn_Ioo hσ (contDiff_poly_eval p₁)
      (by linarith) hp₁ 0 ⟨by linarith, le_rfl⟩
  · exact hp₂ y ⟨hgt, hy.2⟩

private lemma deriv_eq_zero_on_compl_localPolySet_inter_Ioo {σ g : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {α β : ℝ} (hg : Differentiable ℝ g)
    (hzero : ∀ t ∈ (localPolySet σ)ᶜ ∩ Ioo α β, g t = 0)
    {t : ℝ} (ht : t ∈ (localPolySet σ)ᶜ ∩ Ioo α β) : deriv g t = 0 := by
  set δ₀ := min (t - α) (β - t)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith [ht.2.1]) (by linarith [ht.2.2])
  choose y hyF hyne hydist using fun n : ℕ ↦
    exists_ne_near_of_mem_compl_localPolySet hσ ht.1
      (lt_min hδ₀ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  have hyI (n : ℕ) : y n ∈ Ioo α β := by
    have hd := (hydist n).trans_le (min_le_left _ _); rw [abs_lt] at hd
    exact ⟨by linarith [min_le_left (t - α) (β - t)], by linarith [min_le_right (t - α) (β - t)]⟩
  have hytend : Tendsto y atTop (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Eventually.of_forall hyne⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
    refine (hydist n).trans (lt_of_le_of_lt (min_le_right _ _) ?_)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_le (α := ℝ).mpr hn, (div_lt_iff₀ hε).mp hN]
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hg t).hasDerivAt).comp hytend
  rw [show (slope g t ∘ y) = fun _ : ℕ ↦ (0 : ℝ) from funext fun n ↦ by
    simp [Function.comp_apply, slope_def_field, hzero (y n) ⟨hyF n, hyI n⟩, hzero t ht]] at hslope
  exact tendsto_nhds_unique hslope tendsto_const_nhds

/-- Contrapositive of Corominas's theorem: if a smooth function `σ : ℝ → ℝ` has at every point
`t : ℝ` some vanishing derivative `iteratedDeriv k σ t = 0`, then `σ` is globally a polynomial. -/
theorem exists_polynomial_of_forall_exists_iteratedDeriv_eq_zero {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hzero : ∀ t : ℝ, ∃ k : ℕ, iteratedDeriv k σ t = 0) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t := by
  set F : Set ℝ := (localPolySet σ)ᶜ
  have hF_closed : IsClosed F := (isOpen_localPolySet σ).isClosed_compl
  rcases F.eq_empty_or_nonempty with hF_emp | hF_ne
  · obtain ⟨p, hp⟩ := exists_poly_eq_on_of_subset_localPolySet isOpen_univ isPreconnected_univ
      (compl_empty_iff.mp hF_emp).symm.subset
    exact ⟨p, fun t ↦ hp t (mem_univ t)⟩
  · exfalso
    have : Nonempty F := F.nonempty_coe_sort.mpr hF_ne
    have : CompleteSpace F := hF_closed.completeSpace_coe
    have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace F :=
      PseudoMetricSpace.toIsCompletelyPseudoMetrizableSpace
    have : BaireSpace F := BaireSpace.of_completelyPseudoMetrizable
    let E : ℕ → Set F := fun k ↦ {x : F | iteratedDeriv k σ x.val = 0}
    have hE_closed (k : ℕ) : IsClosed (E k) :=
      isClosed_eq ((contDiff_iteratedDeriv_top hσ k).continuous.comp continuous_subtypeVal)
        continuous_const
    obtain ⟨k₀, x₀, hx₀_int⟩ := nonempty_interior_of_iUnion_of_closed hE_closed
      (by ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact hzero x.val)
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    set α := x₀.val - r; set β := x₀.val + r
    have hx₀I : x₀.val ∈ F ∩ Ioo α β := ⟨x₀.property, by linarith, by linarith⟩
    have hbase : ∀ t ∈ F ∩ Ioo α β, iteratedDeriv k₀ σ t = 0 := fun t ⟨htF, htI⟩ ↦ by
      have hdist : (⟨t, htF⟩ : F) ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
      exact interior_subset (hball hdist)
    have hhigher : ∀ j : ℕ, ∀ t ∈ F ∩ Ioo α β, iteratedDeriv (j + k₀) σ t = 0 := fun j ↦ by
      induction j with
      | zero => simpa using hbase
      | succ j ih =>
        intro t ht; rw [show j + 1 + k₀ = (j + k₀) + 1 by omega, iteratedDeriv_succ]
        exact deriv_eq_zero_on_compl_localPolySet_inter_Ioo hσ
          ((contDiff_iteratedDeriv_top hσ (j + k₀)).differentiable (by simp)) ih ht
    have hge : ∀ m ≥ k₀, ∀ t ∈ F ∩ Ioo α β, iteratedDeriv m σ t = 0 := fun m hm t ht ↦ by
      rw [show m = (m - k₀) + k₀ by omega]; exact hhigher (m - k₀) t ht
    have hallI : ∀ x ∈ Ioo α β, iteratedDeriv k₀ σ x = 0 := fun x hxI ↦ by
      by_cases hxF : x ∈ F; · exact hbase x ⟨hxF, hxI⟩
      rcases lt_or_gt_of_ne (fun h : x = x₀.val ↦ hxF (h ▸ x₀.property)) with hlt | hgt
      · set K := F ∩ Icc x x₀.val
        have hK_bdd : BddBelow K := bddBelow_Icc.mono inter_subset_right
        set b := sInf K
        have hbK : b ∈ K := (hF_closed.inter isClosed_Icc).csInf_mem
          ⟨x₀.val, x₀.property, hlt.le, le_rfl⟩ hK_bdd
        have hxb : x < b := lt_of_le_of_ne hbK.2.1 fun h ↦ hxF (h ▸ hbK.1)
        obtain ⟨p, hp⟩ := exists_poly_eq_on_of_subset_localPolySet isOpen_Ioo isPreconnected_Ioo
          fun y hy ↦ by_contra fun hyF ↦
            not_lt_of_ge (csInf_le hK_bdd ⟨hyF, hy.1.le, hy.2.le.trans hbK.2.2⟩) hy.2
        have hp_b (m : ℕ) (hm : m ≥ k₀) : iteratedDeriv m (fun u ↦ p.eval u) b = 0 := by
          rw [← iteratedDeriv_eqOn_Icc_of_eqOn_Ioo hσ (contDiff_poly_eval p) hxb hp m
            ⟨hxb.le, le_rfl⟩]
          exact hge m hm b ⟨hbK.1, by linarith [hxI.1, hbK.2.1], by linarith [hx₀I.2.2, hbK.2.2]⟩
        rw [iteratedDeriv_eqOn_Icc_of_eqOn_Ioo hσ (contDiff_poly_eval p) hxb hp k₀ ⟨le_rfl, hxb.le⟩]
        exact iteratedDeriv_poly_eq_zero_of_forall_ge b hp_b x
      · set K := F ∩ Icc x₀.val x
        have hK_bdd : BddAbove K := bddAbove_Icc.mono inter_subset_right
        set a := sSup K
        have haK : a ∈ K := (hF_closed.inter isClosed_Icc).csSup_mem
          ⟨x₀.val, x₀.property, le_rfl, hgt.le⟩ hK_bdd
        have hax : a < x := lt_of_le_of_ne haK.2.2 fun h ↦ hxF (h ▸ haK.1)
        obtain ⟨p, hp⟩ := exists_poly_eq_on_of_subset_localPolySet isOpen_Ioo isPreconnected_Ioo
          fun y hy ↦ by_contra fun hyF ↦
            not_lt_of_ge (le_csSup hK_bdd ⟨hyF, haK.2.1.trans hy.1.le, hy.2.le⟩) hy.1
        have hp_a (m : ℕ) (hm : m ≥ k₀) : iteratedDeriv m (fun u ↦ p.eval u) a = 0 := by
          rw [← iteratedDeriv_eqOn_Icc_of_eqOn_Ioo hσ (contDiff_poly_eval p) hax hp m
            ⟨le_rfl, hax.le⟩]
          exact hge m hm a ⟨haK.1, by linarith [hx₀I.2.1, haK.2.1], by linarith [hxI.2, haK.2.2]⟩
        rw [iteratedDeriv_eqOn_Icc_of_eqOn_Ioo hσ (contDiff_poly_eval p) hax hp k₀ ⟨hax.le, le_rfl⟩]
        exact iteratedDeriv_poly_eq_zero_of_forall_ge a hp_a x
    refine x₀.property ⟨r, hr_pos, ∑ i ∈ Finset.range k₀,
      Polynomial.C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i σ x₀.val) *
        (Polynomial.X - Polynomial.C x₀.val) ^ i, fun y hy ↦ ?_⟩
    change σ y = Polynomial.evalRingHom y _
    simp only [map_sum, map_mul, map_pow, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    exact eq_sum_taylor_of_iteratedDeriv_eq_zero_on hσ (convex_Ioo α β) hx₀I.2 k₀ hallI hy

/-- **Corominas's non-polynomiality theorem**: if `σ : ℝ → ℝ` is smooth (`C^∞`) and not globally
equal to any polynomial, then there exists a single point `t₀ : ℝ` at which all iterated
derivatives `iteratedDeriv k σ t₀` (`k : ℕ`) are nonzero. -/
theorem exists_forall_iteratedDeriv_ne_zero_of_not_polynomial {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) :
    ∃ t₀ : ℝ, ∀ k : ℕ, iteratedDeriv k σ t₀ ≠ 0 := by
  by_contra h; push Not at h
  exact hnp (exists_polynomial_of_forall_exists_iteratedDeriv_eq_zero hσ h)

/-- **Characterization of smooth non-polynomial real functions**: for `σ : ℝ → ℝ` of class `C^∞`,
`σ` is not a polynomial if and only if there exists `t₀ : ℝ` such that `iteratedDeriv k σ t₀ ≠ 0`
for every `k : ℕ`. -/
theorem exists_forall_iteratedDeriv_ne_zero_iff_not_polynomial {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) :
    (∃ t₀ : ℝ, ∀ k : ℕ, iteratedDeriv k σ t₀ ≠ 0) ↔
      ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t := by
  refine ⟨fun ⟨t₀, ht₀⟩ ⟨p, hp⟩ ↦ ?_, exists_forall_iteratedDeriv_ne_zero_of_not_polynomial hσ⟩
  rw [show σ = fun t ↦ p.eval t from funext hp] at ht₀
  exact ht₀ (p.natDegree + 1) (iteratedDeriv_poly_eq_zero_of_gt p (Nat.lt_succ_self _) t₀)

/-- Every bounded non-constant real function is not globally equal to a polynomial. -/
theorem not_exists_polynomial_of_bounded_nonconstant {σ : ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, |σ t| ≤ B) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t := by
  rintro ⟨p, hp⟩; obtain ⟨B, hB⟩ := hbdd; obtain ⟨t₁, t₂, hne⟩ := hnc
  have hdeg : p.degree ≤ 0 := Polynomial.isBoundedUnder_abs_atTop_iff.mp
    ⟨B, eventually_map.mpr (Eventually.of_forall fun t ↦ by rw [← hp t]; exact hB t)⟩
  exact hne (by rw [hp t₁, hp t₂, Polynomial.eq_C_of_degree_le_zero hdeg]; simp)

/-- The hyperbolic tangent activation `Real.tanh` is not a polynomial. -/
theorem tanh_not_polynomial : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, Real.tanh t = p.eval t :=
  not_exists_polynomial_of_bounded_nonconstant ⟨1, abs_tanh_le_one⟩ ⟨0, 1, tanh_nonconstant⟩

/-! ### Section 2: Symmetric Euclidean cubes and $C^1$ cube norm -/

/-- Symmetric closed cube `[-R, R]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def closedCube (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-R) R}

/-- Definitional equation for `ShallowNetwork.closedCube`. -/
theorem closedCube_def (d : ℕ) (R : ℝ) :
    closedCube d R = {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-R) R} := by rfl

@[simp, grind =] theorem mem_closedCube_iff {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube d R ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc (-R) R := by rfl

/-- When `0 ≤ R`, the origin belongs to `closedCube d R`. -/
theorem zero_mem_closedCube {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ closedCube d R :=
  fun _ ↦ ⟨by simpa using neg_nonpos.mpr hR, by simpa using hR⟩

/-- When `0 ≤ R`, `closedCube d R` is nonempty. -/
theorem nonempty_closedCube {d : ℕ} {R : ℝ} (hR : 0 ≤ R) : (closedCube d R).Nonempty :=
  ⟨0, zero_mem_closedCube hR⟩

/-- `closedCube d R` is compact for all `d : ℕ` and `R : ℝ`. -/
theorem isCompact_closedCube (d : ℕ) (R : ℝ) : IsCompact (closedCube d R) := by
  have heq : closedCube d R = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R) := by
    ext x; simp only [mem_closedCube_iff, mem_image, Set.mem_pi, mem_univ, forall_true_left]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- `closedCube d R` is convex for all `d : ℕ` and `R : ℝ`. -/
theorem convex_closedCube (d : ℕ) (R : ℝ) : Convex ℝ (closedCube d R) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (-R) R (hx i) (hy i) ha hb hab

/-- When `0 < R`, `closedCube d R` has the `UniqueDiffOn` property. -/
theorem uniqueDiffOn_closedCube (d : ℕ) {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (closedCube d R) := by
  refine uniqueDiffOn_convex (convex_closedCube d R) ⟨0, mem_interior.mpr ?_⟩
  refine ⟨{x | ∀ i : Fin d, x.ofLp i ∈ Set.Ioo (-R) R},
    fun x hx i ↦ Ioo_subset_Icc_self (hx i), ?_,
    fun _ ↦ ⟨by simpa using neg_lt_zero.mpr hR, by simpa using hR⟩⟩
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Ioo (-R) R} =
      ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (-R) R by ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- The $C^1$ norm of `f : EuclideanSpace ℝ (Fin d) → ℝ` on `closedCube d R`, defined as the sum
of the uniform supremum of `|f x|` and of `‖fderivWithin ℝ f (closedCube d R) x‖`. -/
noncomputable def c1CubeNorm (d : ℕ) (R : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' closedCube d R) +
    sSup ((fun x ↦ ‖fderivWithin ℝ f (closedCube d R) x‖) '' closedCube d R)

/-- Definitional equation for `ShallowNetwork.c1CubeNorm`. -/
theorem c1CubeNorm_def (d : ℕ) (R : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    c1CubeNorm d R f = sSup ((fun x ↦ |f x|) '' closedCube d R) +
      sSup ((fun x ↦ ‖fderivWithin ℝ f (closedCube d R) x‖) '' closedCube d R) := by rfl

/-- `c1CubeNorm d R f` is always nonnegative. -/
theorem c1CubeNorm_nonneg (d : ℕ) (R : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ c1CubeNorm d R f :=
  add_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))
    (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))

/-- For continuous `g` on `closedCube d R`, `(|g ·|) '' closedCube d R` is bounded above. -/
theorem bddAbove_image_abs_closedCube {d : ℕ} {R : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (closedCube d R)) :
    BddAbove ((fun x ↦ |g x|) '' closedCube d R) :=
  ((isCompact_closedCube d R).image_of_continuousOn hg.abs).bddAbove

/-- For `0 < R` and `C^1` `f` on `closedCube d R`, derivative norms are bounded above. -/
theorem bddAbove_image_norm_fderivWithin_closedCube {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f (closedCube d R)) :
    BddAbove ((fun x ↦ ‖fderivWithin ℝ f (closedCube d R) x‖) '' closedCube d R) :=
  ((isCompact_closedCube d R).image_of_continuousOn
    (hf.continuousOn_fderivWithin (uniqueDiffOn_closedCube d hR) le_rfl).norm).bddAbove

/-- Derivative-supremum bound `sSup (‖fderivWithin‖ '' closedCube d R) ≤ c1CubeNorm d R f`. -/
theorem sSup_norm_fderivWithin_le_c1CubeNorm (d : ℕ) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sSup ((fun x ↦ ‖fderivWithin ℝ f (closedCube d R) x‖) '' closedCube d R) ≤
      c1CubeNorm d R f := by
  rw [c1CubeNorm_def]
  linarith [Real.sSup_nonneg (s := (fun x ↦ |f x|) '' closedCube d R)
    (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)]

/-- Pointwise value bound `|f x| ≤ c1CubeNorm d R f` for continuous `f` on `closedCube d R`. -/
theorem abs_le_c1CubeNorm {d : ℕ} {R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closedCube d R)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedCube d R) : |f x| ≤ c1CubeNorm d R f := by
  rw [c1CubeNorm_def]
  linarith [le_csSup (bddAbove_image_abs_closedCube hf) ⟨x, hx, rfl⟩,
    Real.sSup_nonneg (s := (fun y ↦ ‖fderivWithin ℝ f (closedCube d R) y‖) '' closedCube d R)
      (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)]

/-- Pointwise derivative bound `‖fderivWithin ℝ f (closedCube d R) x‖ ≤ c1CubeNorm d R f` for
`0 < R` and `C^1` `f` on `closedCube d R`. -/
theorem norm_fderivWithin_le_c1CubeNorm {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f (closedCube d R))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d R) :
    ‖fderivWithin ℝ f (closedCube d R) x‖ ≤ c1CubeNorm d R f :=
  (le_csSup (bddAbove_image_norm_fderivWithin_closedCube hR hf) ⟨x, hx, rfl⟩).trans
    (sSup_norm_fderivWithin_le_c1CubeNorm d R f)

/-- Upper-bound criterion `c1CubeNorm d R f ≤ B₀ + B₁` from pointwise bounds on `closedCube d R`
when `0 ≤ R`. -/
theorem c1CubeNorm_le_of_bounds {d : ℕ} {R B₀ B₁ : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : ∀ x ∈ closedCube d R, |f x| ≤ B₀)
    (hf₁ : ∀ x ∈ closedCube d R, ‖fderivWithin ℝ f (closedCube d R) x‖ ≤ B₁) :
    c1CubeNorm d R f ≤ B₀ + B₁ := by
  rw [c1CubeNorm_def]
  exact add_le_add
    (csSup_le ((nonempty_closedCube hR).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hf₀ x hx))
    (csSup_le ((nonempty_closedCube hR).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hf₁ x hx))

/-- Explicit Mhaskar quantitative approximation constant depending only on input dimension `d`. -/
noncomputable def mhaskarConst (d : ℕ) : ℝ :=
  4 * (2 * ((∑ l ∈ Finset.range d, (2 : ℝ) ^ l) *
    (2 * (1 + 2 * (Real.pi ^ 2 / 4) ^ 2) * (2 * Real.pi))) + 1)

/-- Definitional formula for `ShallowNetwork.mhaskarConst`. -/
theorem mhaskarConst_def (d : ℕ) : mhaskarConst d =
    4 * (2 * ((∑ l ∈ Finset.range d, (2 : ℝ) ^ l) *
      (2 * (1 + 2 * (Real.pi ^ 2 / 4) ^ 2) * (2 * Real.pi))) + 1) := rfl

/-- Explicit lower bound `4 ≤ ShallowNetwork.mhaskarConst d`. -/
theorem four_le_mhaskarConst (d : ℕ) : 4 ≤ mhaskarConst d := by
  rw [mhaskarConst_def]
  linarith [show 0 ≤ (∑ l ∈ Finset.range d, (2 : ℝ) ^ l) *
    (2 * (1 + 2 * (Real.pi ^ 2 / 4) ^ 2) * (2 * Real.pi)) by positivity]

/-- Positivity `0 < ShallowNetwork.mhaskarConst d`. -/
theorem mhaskarConst_pos (d : ℕ) : 0 < mhaskarConst d := by linarith [four_le_mhaskarConst d]

/-- Monotonicity of `ShallowNetwork.mhaskarConst` in the input dimension `d`. -/
theorem mhaskarConst_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : mhaskarConst d₁ ≤ mhaskarConst d₂ := by
  rw [mhaskarConst_def, mhaskarConst_def]; gcongr

/-! ### Section 3: Fixed-width grid finite-difference polynomial synthesis -/

private noncomputable def binomSign (n k : ℕ) : ℝ := (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ)
private lemma binomSign_zero_left (k : ℕ) : binomSign 0 k = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk; · simp [binomSign]
  simp [binomSign, hk, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
private lemma binomSign_succ_succ (n j : ℕ) :
    binomSign (n + 1) (j + 1) = binomSign n j - binomSign n (j + 1) := by
  simp only [binomSign, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
  rcases lt_trichotomy j n with hlt | rfl | hgt
  · rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring
  · simp
  · rw [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]; simp
private lemma sum_range_binomSign_succ {K n : ℕ} (hn : n < K) (ψ : ℕ → ℝ) :
    ∑ k ∈ Finset.range (K + 1), binomSign (n + 1) k * ψ k =
      ∑ k ∈ Finset.range (K + 1), binomSign n k * (ψ (k + 1) - ψ k) := by
  have hbnK : binomSign n K = 0 := by simp [binomSign, Nat.choose_eq_zero_of_lt hn]
  have lhs_eq : ∑ k ∈ Finset.range (K + 1), binomSign (n + 1) k * ψ k =
      (∑ j ∈ Finset.range K, binomSign n j * ψ (j + 1)) -
        (∑ j ∈ Finset.range K, binomSign n (j + 1) * ψ (j + 1)) - binomSign n 0 * ψ 0 := by
    rw [Finset.sum_range_succ' _ K, show binomSign (n + 1) 0 = -binomSign n 0 by
        simp [binomSign, pow_succ],
      Finset.sum_congr rfl (fun j _ ↦ by rw [binomSign_succ_succ, sub_mul]),
      Finset.sum_sub_distrib]; ring
  have rhs_eq : ∑ k ∈ Finset.range (K + 1), binomSign n k * (ψ (k + 1) - ψ k) =
      (∑ j ∈ Finset.range K, binomSign n j * ψ (j + 1)) -
        ((∑ j ∈ Finset.range K, binomSign n (j + 1) * ψ (j + 1)) + binomSign n 0 * ψ 0) := by
    conv_lhs => rw [Finset.sum_range_succ _ K, hbnK, zero_mul, add_zero,
      Finset.sum_congr rfl (fun j _ ↦ mul_sub (binomSign n j) (ψ (j + 1)) (ψ j)),
      Finset.sum_sub_distrib]
    congr 1; rw [← Finset.sum_range_succ' (fun j ↦ binomSign n j * ψ j) K,
      Finset.sum_range_succ, hbnK, zero_mul, add_zero]
  rw [lhs_eq, rhs_eq]; ring
private noncomputable def gridBinom {d K : ℕ} (α : Fin d → ℕ) (κ : Fin d → Fin (K + 1)) : ℝ :=
  ∏ i : Fin d, binomSign (α i) (κ i).val
private noncomputable def gridFwdDiff {d K : ℕ} (α : Fin d → ℕ) (h : ℝ) (x : Fin d → ℝ)
    (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ κ : Fin d → Fin (K + 1), gridBinom α κ * g (u + h * ∑ i : Fin d, (κ i : ℝ) * x i)
private lemma gridFwdDiff_zero {d K : ℕ} (h : ℝ) (x : Fin d → ℝ) (g : ℝ → ℝ) (u : ℝ) :
    gridFwdDiff (K := K) (0 : Fin d → ℕ) h x g u = g u := by
  rw [gridFwdDiff, Finset.sum_eq_single (0 : Fin d → Fin (K + 1))]
  · simp [gridBinom, binomSign_zero_left]
  · intro κ _ hκ
    have hex : ∃ i : Fin d, κ i ≠ 0 := by by_contra hall; push Not at hall; exact hκ (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have h0 : gridBinom (0 : Fin d → ℕ) κ = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (by
      have hne : (κ i₀).val ≠ 0 := fun h ↦ hi₀ (Fin.ext h); simp [binomSign_zero_left, hne])
    rw [h0, zero_mul]
  · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
private lemma gridFwdDiff_update_succ {d K : ℕ} (α : Fin d → ℕ) (j : Fin d) (hj : α j < K)
    (h : ℝ) (x : Fin d → ℝ) (g : ℝ → ℝ) (u : ℝ) :
    gridFwdDiff (K := K) (Function.update α j (α j + 1)) h x g u =
      gridFwdDiff (K := K) α h x g (u + h * x j) - gridFwdDiff (K := K) α h x g u := by
  classical
  let e := (Equiv.piSplitAt j (fun _ : Fin d ↦ Fin (K + 1))).symm
  have hsum (β : Fin d → ℕ) (v : ℝ) : gridFwdDiff (K := K) β h x g v =
      ∑ κ' : {i : Fin d // i ≠ j} → Fin (K + 1),
        (∏ i : {i : Fin d // i ≠ j}, binomSign (β i.val) (κ' i).val) *
          ∑ k : Fin (K + 1), binomSign (β j) k.val *
            g (v + h * ((k.val : ℝ) * x j + ∑ i : {i : Fin d // i ≠ j}, (κ' i : ℝ) * x i.val)) := by
    rw [gridFwdDiff, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ' _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hej : e (k, κ') j = k := by simp [e]
    have hprod : gridBinom β (e (k, κ')) =
        binomSign (β j) k.val * ∏ i : {i : Fin d // i ≠ j}, binomSign (β i.val) (κ' i).val := by
      rw [gridBinom, Fintype.prod_eq_mul_prod_subtype_ne _ j, hej]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp [e, i.property]
    have hlin : (∑ i : Fin d, ((e (k, κ') i : ℕ) : ℝ) * x i) =
        (k.val : ℝ) * x j + ∑ i : {i : Fin d // i ≠ j}, ((κ' i : ℕ) : ℝ) * x i.val := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j, hej]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, i.property]
    rw [hprod, hlin]; ring
  rw [hsum, hsum, hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun κ' _ ↦ ?_
  rw [show (∏ i : {i : Fin d // i ≠ j}, binomSign (Function.update α j (α j +
      1) i.val) (κ' i).val) =
      ∏ i : {i : Fin d // i ≠ j}, binomSign (α i.val) (κ' i).val from
    Finset.prod_congr rfl fun i _ ↦ by rw [Function.update_of_ne i.property],
    Function.update_self, ← mul_sub]; congr 1
  let ψ : ℕ → ℝ := fun k ↦
    g (u + h * ((k : ℝ) * x j + ∑ i : {i : Fin d // i ≠ j}, (κ' i : ℝ) * x i.val))
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ binomSign (α j + 1) k * ψ k), sum_range_binomSign_succ hj,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ binomSign (α j) k * (ψ (k + 1) - ψ k)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_sub]; congr 2; dsimp only [ψ]; congr 1; push_cast; ring
private lemma deriv_gridFwdDiff {d K : ℕ} (α : Fin d → ℕ) (h : ℝ) (x : Fin d → ℝ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (u : ℝ) :
    deriv (gridFwdDiff (K := K) α h x g) u = gridFwdDiff (K := K) α h x (deriv g) u := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun κ _ ↦ by
    have hin : HasDerivAt (fun v : ℝ ↦ v + h * ∑ i : Fin d, (κ i : ℝ) * x i) 1 u := by
      simpa using (hasDerivAt_id u).add_const (h * ∑ i : Fin d, (κ i : ℝ) * x i)
    simpa using ((hd _).hasDerivAt.comp u hin).const_mul (gridBinom α κ)).deriv
private lemma exists_gridFwdDiff_eq_iteratedDeriv {d K : ℕ} {h : ℝ} (hh : 0 < h)
    (x : Fin d → ℝ) :
    ∀ (m : ℕ) (α : Fin d → ℕ), (∑ i : Fin d, α i = m) → (∀ i : Fin d, α i ≤ K) →
      ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ u : ℝ,
        ∃ ξ : ℝ, |ξ - u| ≤ h * ∑ i : Fin d, (α i : ℝ) * |x i| ∧
          gridFwdDiff (K := K) α h x g u =
            h ^ m * (∏ i : Fin d, x i ^ α i) * iteratedDeriv m g ξ := by
  intro m; induction m with
  | zero =>
    intro α hsum _ g _ u
    obtain rfl : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
    exact ⟨u, by simp, by simp [gridFwdDiff_zero]⟩
  | succ n ih =>
    classical
    intro α hsum hαK g hg u
    obtain ⟨j, _, hj_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne (Nat.succ_ne_zero n))
    have hj_pos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr hj_ne
    let α' : Fin d → ℕ := Function.update α j (α j - 1)
    have hα_eq : α = Function.update α' j (α' j + 1) := by
      ext i; rcases eq_or_ne i j with rfl | hij
      · simp [α', Nat.sub_add_cancel hj_pos]
      · simp [α', hij]
    have hα'j_lt : α' j < K := by have := hαK j; simp only [α', Function.update_self]; omega
    have hsum' : ∑ i : Fin d, α' i = n := by
      have := Fintype.sum_eq_add_sum_subtype_ne α j; have := Fintype.sum_eq_add_sum_subtype_ne α' j
      have : (∑ i : {i : Fin d // i ≠ j}, α' i.val) = ∑ i : {i : Fin d // i ≠ j}, α i.val :=
        Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne i.property _ _
      have : α' j = α j - 1 := Function.update_self j (α j - 1) α; omega
    have hα'K : ∀ i : Fin d, α' i ≤ K := fun i ↦ by
      rcases eq_or_ne i j with rfl | hij; · exact hα'j_lt.le
      simp [α', hij, hαK i]
    rw [hα_eq, gridFwdDiff_update_succ α' j hα'j_lt h x g u, ← hα_eq]
    rcases eq_or_ne (x j) 0 with hxj0 | hxj_ne
    · have hprod0 : (∏ i : Fin d, x i ^ α i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hxj0, zero_pow hj_ne])
      exact ⟨u, by rw [sub_self, abs_zero]; positivity, by simp [hxj0, hprod0]⟩
    · set φ := gridFwdDiff (K := K) α' h x g
      have hφ_diff : Differentiable ℝ φ := fun v ↦ DifferentiableAt.fun_sum fun κ _ ↦
        ((hg.differentiable (by simp) _).comp v
          (differentiableAt_id.add (differentiableAt_const _))).const_mul _
      obtain ⟨c, hc_dist, hc_eq⟩ : ∃ c : ℝ,
          |c - u| ≤ h * |x j| ∧ φ (u + h * x j) - φ u = (h * x j) * deriv φ c := by
        have hstep_ne : h * x j ≠ 0 := mul_ne_zero hh.ne' hxj_ne
        rcases lt_or_gt_of_ne hstep_ne with hneg | hpos
        · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope φ (by linarith : u + h * x j < u)
            hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
          exact ⟨c, by
            rw [abs_of_neg (by linarith [hc.2]), abs_of_neg (by nlinarith [hh, hneg])]
            linarith [hc.1], by rw [hcd]; field_simp [hstep_ne]; ring⟩
        · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope φ (by linarith : u < u + h * x j)
            hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
          exact ⟨c, by
            rw [abs_of_pos (by linarith [hc.1]), abs_of_pos (by nlinarith [hh, hpos])]
            linarith [hc.2], by rw [hcd]; field_simp [hstep_ne]; ring⟩
      obtain ⟨ξ, hξ_dist, hξ_eq⟩ := ih α' hsum' hα'K
        (by simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_top hg 1) c
      have hsum_x : (∑ i : Fin d, (α' i : ℝ) * |x i|) + |x j| =
          ∑ i : Fin d, (α i : ℝ) * |x i| := by
        rw [Fintype.sum_eq_add_sum_subtype_ne (fun i ↦ (α' i : ℝ) * |x i|) j,
          Fintype.sum_eq_add_sum_subtype_ne (fun i ↦ (α i : ℝ) * |x i|) j]
        have hrest : (∑ i : {i : Fin d // i ≠ j}, (α' i.val : ℝ) * |x i.val|) =
            ∑ i : {i : Fin d // i ≠ j}, (α i.val : ℝ) * |x i.val| :=
          Finset.sum_congr rfl fun i _ ↦ by simp [α', i.property]
        simp only [α', Function.update_self, Nat.cast_sub hj_pos, Nat.cast_one, hrest]; ring
      have hprod_x : x j * (∏ i : Fin d, x i ^ α' i) = ∏ i : Fin d, x i ^ α i := by
        rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ x i ^ α' i) j,
          Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ x i ^ α i) j]
        have hrest : (∏ i : {i : Fin d // i ≠ j}, x i.val ^ α' i.val) =
            ∏ i : {i : Fin d // i ≠ j}, x i.val ^ α i.val :=
          Finset.prod_congr rfl fun i _ ↦ by simp [α', i.property]
        rw [hrest, show α' j = α j - 1 from Function.update_self j (α j - 1) α,
          ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj_pos]
      refine ⟨ξ, ?_, ?_⟩
      · calc |ξ - u| = |(ξ - c) + (c - u)| := by ring_nf
          _ ≤ |ξ - c| + |c - u| := abs_add_le _ _
          _ ≤ h * (∑ i : Fin d, (α' i : ℝ) * |x i|) + h * |x j| := add_le_add hξ_dist hc_dist
          _ = h * ∑ i : Fin d, (α i : ℝ) * |x i| := by rw [← mul_add, hsum_x]
      · rw [hc_eq, deriv_gridFwdDiff α' h x hg c, hξ_eq, ← iteratedDeriv_succ', pow_succ',
          ← hprod_x]; ring

/-- **Fixed-width grid polynomial synthesis (pointwise derivative hypothesis)**: if `σ : ℝ → ℝ`
is smooth (`C^∞`) and `t₀ : ℝ` satisfies `∀ k : ℕ, iteratedDeriv k σ t₀ ≠ 0`, then for all
`d K M : ℕ` with `(K + 1) ^ d ≤ M`, every `R > 0`, every `p : MvPolynomial (Fin d) ℝ` of coordinate
degree at most `K` in each variable, and every `η > 0`, there exists `θ : Params d M` such that
`|eval σ θ x - MvPolynomial.eval x.ofLp p| < η` for all `x ∈ closedCube d R`. -/
theorem exists_params_sup_sub_mvPoly_lt_of_iteratedDeriv_ne_zero {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {t₀ : ℝ} (ht₀ : ∀ k : ℕ, iteratedDeriv k σ t₀ ≠ 0)
    {d K M : ℕ} (hM : (K + 1) ^ d ≤ M) {R : ℝ} (hR : 0 < R)
    (p : MvPolynomial (Fin d) ℝ) (hp : ∀ i : Fin d, p.degreeOf i ≤ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ θ : Params d M, ∀ x ∈ closedCube d R, |eval σ θ x - MvPolynomial.eval x.ofLp p| < η := by
  classical
  have hαK (α : Fin d →₀ ℕ) (hα : α ∈ p.support) (i : Fin d) : α i ≤ K :=
    (MvPolynomial.degreeOf_le_iff.mp (hp i)) α hα
  set N_supp : ℝ := (p.support.card : ℝ) + 1
  have hN_pos : 0 < N_supp := by positivity
  have hδ_ex (α : Fin d →₀ ℕ) : ∃ δ > 0, ∀ ξ : ℝ, |ξ - t₀| < δ →
      |iteratedDeriv (∑ i : Fin d, α i) σ ξ - iteratedDeriv (∑ i : Fin d, α i) σ t₀| <
        (η / N_supp) * |iteratedDeriv (∑ i : Fin d, α i) σ t₀| /
          ((|p.coeff α| + 1) * (R ^ (∑ i : Fin d, α i) + 1)) := by
    set m := ∑ i : Fin d, α i
    set target := (η / N_supp) * |iteratedDeriv m σ t₀| / ((|p.coeff α| + 1) * (R ^ m + 1))
    have htarget : 0 < target := by have := abs_pos.mpr (ht₀ m); positivity
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
      (contDiff_iteratedDeriv_top hσ m).continuous.continuousAt target htarget
    exact ⟨δ, hδ, fun ξ hξ ↦ by simpa [Real.dist_eq] using hcont hξ⟩
  choose δ hδ_pos hδ_spec using hδ_ex
  set δ_min : ℝ := (insert 1 (p.support.image δ)).min' (Finset.insert_nonempty _ _)
  have hδ_min_le (α : Fin d →₀ ℕ) (hα : α ∈ p.support) : δ_min ≤ δ α :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ hα))
  have hδ_min_pos : 0 < δ_min := by
    rw [Finset.lt_min'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img; · exact zero_lt_one
    · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hr_img; exact hδ_pos α
  set h : ℝ := δ_min / (2 * ((d : ℝ) * (K : ℝ) * R + 1))
  have hh_pos : 0 < h := by positivity
  have hh_bound : h * ((d : ℝ) * (K : ℝ) * R) < δ_min := by
    dsimp only [h]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : 0 ≤ (d : ℝ) * (K : ℝ) * R := by positivity
    nlinarith
  let eGrid : Fin ((K + 1) ^ d) ≃ (Fin d → Fin (K + 1)) :=
    (finCongr (by simp [Fintype.card_pi])).symm.trans
      (Fintype.equivFin (Fin d → Fin (K + 1))).symm
  let wGrid (κ : Fin d → Fin (K + 1)) : ℝ :=
    ∑ α ∈ p.support, p.coeff α * (iteratedDeriv (∑ i : Fin d, α i) σ t₀)⁻¹ *
      ((h ^ (∑ i : Fin d, α i))⁻¹ * gridBinom (fun i ↦ α i) κ)
  let P₀ : Params d ((K + 1) ^ d) :=
    { weights := fun idx ↦ wGrid (eGrid idx)
      dirs := fun idx ↦ h • WithLp.toLp 2 (fun i : Fin d ↦ ((eGrid idx i : ℕ) : ℝ))
      biases := fun _ ↦ t₀ }
  refine ⟨P₀.pad M, fun x hx ↦ ?_⟩
  rw [eval_pad σ P₀ hM x, eval_def]
  have hinner (κ : Fin d → Fin (K + 1)) :
      ridgeAtom σ (h • WithLp.toLp 2 (fun i : Fin d ↦ ((κ i : ℕ) : ℝ))) t₀ x =
        σ (t₀ + h * ∑ i : Fin d, ((κ i : ℕ) : ℝ) * x.ofLp i) := by
    rw [ridgeAtom_def, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, RCLike.conj_to_real]; congr 1
    rw [show (∑ i : Fin d, x.ofLp i * ((κ i : ℕ) : ℝ)) =
      ∑ i : Fin d, ((κ i : ℕ) : ℝ) * x.ofLp i from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    ring
  have heval_P₀ : (∑ idx : Fin ((K + 1) ^ d),
      P₀.weights idx * ridgeAtom σ (P₀.dirs idx) (P₀.biases idx) x) =
      ∑ α ∈ p.support, p.coeff α * (iteratedDeriv (∑ i : Fin d, α i) σ t₀)⁻¹ *
        ((h ^ (∑ i : Fin d, α i))⁻¹ * gridFwdDiff (K := K) (fun i ↦ α i) h x.ofLp σ t₀) := by
    dsimp only [P₀]
    rw [Equiv.sum_comp eGrid
      (fun κ ↦ wGrid κ * ridgeAtom σ (h • WithLp.toLp 2 fun i ↦ ((κ i : ℕ) : ℝ)) t₀ x)]
    simp_rw [hinner, wGrid, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [gridFwdDiff, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ _ ↦ by ring
  have heval_p : MvPolynomial.eval x.ofLp p =
      ∑ α ∈ p.support, p.coeff α * ∏ i : Fin d, x.ofLp i ^ α i := by
    rw [MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun α _ ↦ congrArg (p.coeff α * ·) ?_
    exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [heval_P₀, heval_p, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ α ∈ p.support,
        |p.coeff α * (iteratedDeriv (∑ i : Fin d, α i) σ t₀)⁻¹ *
          ((h ^ (∑ i : Fin d, α i))⁻¹ * gridFwdDiff (K := K) (fun i ↦ α i) h x.ofLp σ t₀) -
            p.coeff α * ∏ i : Fin d, x.ofLp i ^ α i|
      ≤ ∑ _α ∈ p.support, η / N_supp := Finset.sum_le_sum fun α hα ↦ by
        set m := ∑ i : Fin d, α i
        obtain ⟨ξ, hξ_dist, hξ_eq⟩ := exists_gridFwdDiff_eq_iteratedDeriv (K := K) hh_pos x.ofLp
          m (fun i ↦ α i) rfl (hαK α hα) hσ t₀
        have hξ_lt : |ξ - t₀| < δ α := by
          have hsum_le : ∑ i : Fin d, (α i : ℝ) * |x.ofLp i| ≤ (d : ℝ) * (K : ℝ) * R :=
            (Finset.sum_le_sum fun i _ ↦ mul_le_mul (Nat.cast_le.mpr (hαK α hα i))
              (abs_le.mpr (hx i)) (abs_nonneg _) (Nat.cast_nonneg K)).trans_eq (by
              simp [mul_assoc])
          exact (hξ_dist.trans (mul_le_mul_of_nonneg_left hsum_le hh_pos.le)).trans_lt
            (hh_bound.trans_le (hδ_min_le α hα))
        have hpow_ne : h ^ m ≠ 0 := pow_ne_zero m hh_pos.ne'
        have hd_ne : iteratedDeriv m σ t₀ ≠ 0 := ht₀ m
        rw [show p.coeff α * (iteratedDeriv m σ t₀)⁻¹ *
              ((h ^ m)⁻¹ * gridFwdDiff (K := K) (fun i ↦ α i) h x.ofLp σ t₀) -
              p.coeff α * (∏ i : Fin d, x.ofLp i ^ α i) =
            p.coeff α * (∏ i : Fin d, x.ofLp i ^ α i) * (iteratedDeriv m σ t₀)⁻¹ *
              (iteratedDeriv m σ ξ - iteratedDeriv m σ t₀) by
          rw [hξ_eq]; field_simp [hpow_ne, hd_ne], abs_mul, abs_mul, abs_mul, abs_inv]
        have hprod_le : |∏ i : Fin d, x.ofLp i ^ α i| ≤ R ^ m := by
          rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]; gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx i)) (α i)
        have hcoeff_lt : |p.coeff α| * |∏ i : Fin d, x.ofLp i ^ α i| ≤
            (|p.coeff α| + 1) * (R ^ m + 1) :=
          mul_le_mul (by linarith) (hprod_le.trans (by linarith)) (abs_nonneg _) (by positivity)
        have hd_pos : 0 < |iteratedDeriv m σ t₀| := abs_pos.mpr hd_ne
        calc |p.coeff α| * |∏ i : Fin d, x.ofLp i ^ α i| * |iteratedDeriv m σ t₀|⁻¹ *
              |iteratedDeriv m σ ξ - iteratedDeriv m σ t₀|
            ≤ ((|p.coeff α| + 1) * (R ^ m + 1)) * |iteratedDeriv m σ t₀|⁻¹ *
                ((η / N_supp) * |iteratedDeriv m σ t₀| / ((|p.coeff α| + 1) * (R ^ m + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_lt (inv_nonneg.mpr hd_pos.le))
                (hδ_spec α ξ hξ_lt).le (abs_nonneg _) (by positivity)
          _ = η / N_supp := by
              have hden_ne : (|p.coeff α| + 1) * (R ^ m + 1) ≠ 0 := by positivity
              field_simp [hd_pos.ne', hden_ne]
    _ < η := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [N_supp]
        rw [mul_div_assoc', div_lt_iff₀ hN_pos]; linarith

/-- **Fixed-width grid polynomial synthesis for smooth non-polynomial activations**: given
`σ : ℝ → ℝ` with `ContDiff ℝ ∞ σ` and not equal to any polynomial, for all `d K M : ℕ` with
`(K + 1) ^ d ≤ M`, `R > 0`, `p : MvPolynomial (Fin d) ℝ` with `∀ i, p.degreeOf i ≤ K`, and
`η > 0`, there exists `θ : Params d M` approximating `p` uniformly within `< η` on
`closedCube d R`. -/
theorem exists_params_sup_sub_mvPoly_lt {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t)
    {d K M : ℕ} (hM : (K + 1) ^ d ≤ M) {R : ℝ} (hR : 0 < R)
    (p : MvPolynomial (Fin d) ℝ) (hp : ∀ i : Fin d, p.degreeOf i ≤ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ θ : Params d M, ∀ x ∈ closedCube d R, |eval σ θ x - MvPolynomial.eval x.ofLp p| < η := by
  obtain ⟨t₀, ht₀⟩ := exists_forall_iteratedDeriv_ne_zero_of_not_polynomial hσ hnp
  exact exists_params_sup_sub_mvPoly_lt_of_iteratedDeriv_ne_zero hσ ht₀ hM hR p hp hη

end ShallowNetwork

/-! ### Section 4: Explicit-constant $C^1$ Chebyshev–Jackson rate on `closedCube d R` -/

namespace MvPolynomial

private noncomputable instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
private noncomputable def cosLift : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨Real.cos_periodic.lift, continuous_coinduced_dom.mpr Real.continuous_cos⟩
private lemma cosLift_coe (θ : ℝ) : cosLift (θ : AddCircle (2 * Real.pi)) = Real.cos θ := rfl
private lemma cosLift_neg (u : AddCircle (2 * Real.pi)) : cosLift (-u) = cosLift u := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  change cosLift (-(θ : AddCircle (2 * Real.pi))) = cosLift (θ : AddCircle (2 * Real.pi))
  rw [← AddCircle.coe_neg, cosLift_coe, cosLift_coe, Real.cos_neg]
private noncomputable def sliceMap {d : ℕ} (i : Fin d)
    (Φ : C(Fin d → AddCircle (2 * Real.pi), ℂ))
    (u : Fin d → AddCircle (2 * Real.pi)) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun t ↦ Φ (Function.update u i t), Φ.continuous.comp (continuous_const.update i continuous_id)⟩
private lemma sliceMap_update_self {d : ℕ} (i : Fin d) (Φ : C(Fin d → AddCircle (2 * Real.pi), ℂ))
    (u : Fin d → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
    sliceMap i Φ (Function.update u i t) = sliceMap i Φ u := by
  ext s; simp [sliceMap, Function.update_idem]
private noncomputable def firstCoordJacksonOp {d : ℕ} (m : ℕ) (i : Fin d)
    (Φ : C(Fin d → AddCircle (2 * Real.pi), ℂ)) : C(Fin d → AddCircle (2 * Real.pi), ℂ) where
  toFun u := ∫ w : AddCircle (2 * Real.pi),
    AddCircle.powerFejerKernel (T := 2 * Real.pi) m 2 w *
      Φ (Function.update u i (u i + w)) ∂AddCircle.haarAddCircle
  continuous_toFun := by
    set Ker : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨AddCircle.powerFejerKernel (T := 2 * Real.pi) m 2,
        AddCircle.continuous_powerFejerKernel m 2⟩
    exact continuous_of_dominated (μ := AddCircle.haarAddCircle) (bound := fun _ ↦ ‖Ker‖ * ‖Φ‖)
      (fun u ↦ (by fun_prop : Continuous fun w : AddCircle (2 * Real.pi) ↦
        AddCircle.powerFejerKernel (T := 2 * Real.pi) m 2 w *
          Φ (Function.update u i (u i + w))).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun w ↦ by
        rw [norm_mul]; exact mul_le_mul (Ker.norm_coe_le_norm w) (Φ.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg Ker))
      (integrable_const _) (Eventually.of_forall fun w ↦ continuous_const.mul
        (Φ.continuous.comp (continuous_id.update i ((continuous_apply i).add continuous_const))))
private lemma firstCoordJacksonOp_eq_integral {d : ℕ} (m : ℕ) (i : Fin d)
    (Φ : C(Fin d → AddCircle (2 * Real.pi), ℂ)) (u : Fin d → AddCircle (2 * Real.pi)) :
    firstCoordJacksonOp m i Φ u = ∫ w : AddCircle (2 * Real.pi),
      AddCircle.powerFejerKernel (T := 2 * Real.pi) m 2 w *
        Φ (Function.update u i (u i + w)) ∂AddCircle.haarAddCircle := rfl
private lemma firstCoordJacksonOp_eq_genJacksonOp {d : ℕ} (m : ℕ) (i : Fin d)
    (Φ : C(Fin d → AddCircle (2 * Real.pi), ℂ)) (u : Fin d → AddCircle (2 * Real.pi)) :
    firstCoordJacksonOp m i Φ u =
      AddCircle.genJacksonOp (T := 2 * Real.pi) m 1 2 (sliceMap i Φ u) (u i) := by
  rw [firstCoordJacksonOp_eq_integral, AddCircle.genJacksonOp_apply]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [Finset.Icc_self, Finset.sum_singleton]; simp [sliceMap]
private lemma firstCoordJacksonOp_sub {d : ℕ} (m : ℕ) (i : Fin d)
    (Φ₁ Φ₂ : C(Fin d → AddCircle (2 * Real.pi), ℂ)) :
    firstCoordJacksonOp m i (Φ₁ - Φ₂) =
      firstCoordJacksonOp m i Φ₁ - firstCoordJacksonOp m i Φ₂ := by
  ext u; simp only [sub_apply, firstCoordJacksonOp_eq_integral]
  rw [← integral_sub
    ((by fun_prop : Continuous fun w ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((by fun_prop : Continuous fun w ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
private lemma norm_firstCoordJacksonOp_le {d m : ℕ} (hm : 1 ≤ m) (i : Fin d)
    (Φ : C(Fin d → AddCircle (2 * Real.pi), ℂ)) :
    ‖firstCoordJacksonOp m i Φ‖ ≤ 2 * ‖Φ‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]; intro u; rw [firstCoordJacksonOp_eq_genJacksonOp]
  have h1 := AddCircle.norm_genJacksonOp_le hm 1 2 (sliceMap i Φ u); rw [pow_one] at h1
  exact ((AddCircle.genJacksonOp m 1 2 (sliceMap i Φ u)).norm_coe_le_norm (u i)).trans
    (h1.trans (mul_le_mul_of_nonneg_left
      ((ContinuousMap.norm_le _ (norm_nonneg Φ)).mpr fun _ ↦ Φ.norm_coe_le_norm _) zero_le_two))
private lemma firstCoordJacksonOp_even {d : ℕ} (m : ℕ) (i j : Fin d)
    {Φ : C(Fin d → AddCircle (2 * Real.pi), ℂ)}
    (heven : ∀ j u t, Φ (Function.update u j (-t)) = Φ (Function.update u j t))
    (u : Fin d → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
    firstCoordJacksonOp m i Φ (Function.update u j (-t)) =
      firstCoordJacksonOp m i Φ (Function.update u j t) := by
  rcases eq_or_ne j i with rfl | hji
  · rw [firstCoordJacksonOp_eq_genJacksonOp, firstCoordJacksonOp_eq_genJacksonOp,
      sliceMap_update_self, sliceMap_update_self, Function.update_self, Function.update_self]
    exact AddCircle.genJacksonOp_even m 1 2 (fun s ↦ heven j u s) t
  · simp only [firstCoordJacksonOp_eq_integral, Function.update_of_ne (Ne.symm hji)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only; congr 1; rw [Function.update_comm hji, Function.update_comm hji]; exact heven j _ t
private lemma firstCoordJacksonOp_indep {d : ℕ} (m : ℕ) (i j : Fin d) (hji : j ≠ i)
    {Φ : C(Fin d → AddCircle (2 * Real.pi), ℂ)}
    (hindep : ∀ u t, Φ (Function.update u j t) = Φ u)
    (u : Fin d → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
    firstCoordJacksonOp m i Φ (Function.update u j t) = firstCoordJacksonOp m i Φ u := by
  simp only [firstCoordJacksonOp_eq_integral, Function.update_of_ne (Ne.symm hji)]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; congr 1; rw [Function.update_comm hji]; exact hindep _ t
private noncomputable def coordFourierCoeffRe {d : ℕ} (i : Fin d) (k : ℤ)
    (G_op : C(Fin d → AddCircle (2 * Real.pi), ℂ)) : C(Fin d → AddCircle (2 * Real.pi), ℂ) where
  toFun u := ((AddCircle.fourierCoeff (T :=
      2 * Real.pi) (fun t ↦ G_op (Function.update u i t)) k).re : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (Complex.continuous_re.comp <|
    (continuous_of_dominated (μ := AddCircle.haarAddCircle) (bound := fun _ ↦ ‖G_op‖)
      (fun u ↦ (by fun_prop : Continuous fun w : AddCircle (2 * Real.pi) ↦
        AddCircle.fourier (T :=
            2 * Real.pi) (-k) w * G_op (Function.update u i w)).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun w ↦ by
        rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]; exact
            G_op.norm_coe_le_norm _)
      (integrable_const _) (Eventually.of_forall fun w ↦ continuous_const.mul
        (G_op.continuous.comp (continuous_id.update i continuous_const)))).congr
      fun _ ↦ by simp [AddCircle.fourierCoeff])
private lemma re_eq_sum_fourierCoeff_chebyshev {N : ℕ} {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) N) (heven : ∀ u, Q (-u) = Q u) (θ : ℝ) :
    (Q (θ : AddCircle (2 * Real.pi))).re = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (AddCircle.fourierCoeff (T := 2 * Real.pi) Q k).re *
        (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) := by
  set b := AddCircle.trigPolyBasis (T := 2 * Real.pi) N; set c := b.repr ⟨Q, hQ⟩
  have hsum : Q = ∑ k : Finset.Icc (-(N : ℤ)) N, c k • AddCircle.fourier (T :=
      2 * Real.pi) k.val := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, AddCircle.coe_trigPolyBasis, b, c]
      using congrArg Subtype.val (b.sum_repr ⟨Q, hQ⟩).symm
  have lhs_eq : (Q (θ : AddCircle (2 * Real.pi))).re = ∑ k : Finset.Icc (-(N : ℤ)) N,
      (AddCircle.fourierCoeff (T := 2 * Real.pi) Q k.val).re *
        (Polynomial.Chebyshev.T ℝ k.val).eval (Real.cos θ) := by
    conv_lhs => rw [show Q (θ : AddCircle (2 * Real.pi)) = ((1 / 2 : ℝ) : ℂ) *
      (Q (θ : AddCircle (2 * Real.pi)) + Q (-(θ : AddCircle (2 * Real.pi)))) by
      rw [heven]; push_cast; ring, ← AddCircle.coe_neg, hsum]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum,
      Polynomial.Chebyshev.T_real_cos]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : AddCircle.fourierCoeff (T := 2 * Real.pi) (⇑Q) k.val = c k :=
      (AddCircle.trigPolyBasis_repr_apply (T := 2 * Real.pi) N ⟨Q, hQ⟩ k).symm
    set z : ℂ := ((k.val : ℝ) * θ : ℂ)
    rw [hck, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply,
      show 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (θ : ℂ) / (2 * Real.pi : ℝ) =
          z * Complex.I by
        dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * ((-θ : ℝ) : ℂ) / (2 * Real.pi : ℝ) =
          -(z * Complex.I) by
        dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show c k * Complex.exp (z * Complex.I) + c k * Complex.exp (-(z * Complex.I)) =
          c k * (2 * Complex.cos z) by rw [Complex.cos]; field_simp,
      show Complex.cos z = (Real.cos ((k.val : ℝ) * θ) : ℂ) by
        rw [Complex.ofReal_cos]; congr 1; dsimp only [z]; push_cast; rfl,
      show (((1 / 2 : ℝ) : ℂ) * (c k * (2 * (Real.cos ((k.val : ℝ) * θ) : ℂ)))) =
          c k * (Real.cos ((k.val : ℝ) * θ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact lhs_eq.trans (Finset.sum_attach (Finset.Icc (-(N : ℤ)) N) fun k ↦
    (AddCircle.fourierCoeff (T :=
        2 * Real.pi) Q k).re * (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ))

private noncomputable def chebCoordPoly {d : ℕ} (R : ℝ) (i₀ : Fin d) (k : ℤ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ l ∈ Finset.range ((Polynomial.Chebyshev.T ℝ k).natDegree + 1),
    C ((Polynomial.Chebyshev.T ℝ k).coeff l * R⁻¹ ^ l) * X i₀ ^ l

private lemma chebCoordPoly_props {d N₁ : ℕ} {R : ℝ} (hR : 0 < R) (i₀ : Fin d)
    (k : Finset.Icc (-(N₁ : ℤ)) N₁) :
    (chebCoordPoly R i₀ k.val).degreeOf i₀ ≤ N₁ ∧
      (∀ j : Fin d, j ≠ i₀ → (chebCoordPoly R i₀ k.val).degreeOf j = 0) ∧
      ∀ u : Fin d → AddCircle (2 * Real.pi),
        MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (chebCoordPoly R i₀ k.val) =
          (Polynomial.Chebyshev.T ℝ k.val).eval (cosLift (u i₀)) := by
  refine ⟨(degreeOf_sum_le i₀ _ _).trans (Finset.sup_le fun l hl ↦ ?_), fun j hj ↦ ?_, fun u ↦ ?_⟩
  · rw [Finset.mem_range, Polynomial.Chebyshev.natDegree_T] at hl
    have hk := Finset.mem_Icc.mp k.property
    exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X_self_pow]; omega)
  · exact Nat.eq_zero_of_le_zero ((degreeOf_sum_le j _ _).trans (Finset.sup_le fun l _ ↦
      (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X_pow_of_ne l hj])))
  · rw [chebCoordPoly, map_sum, Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, eval_C, map_pow, eval_X, mul_pow, mul_assoc,
      inv_pow, inv_mul_cancel_left₀ (pow_ne_zero l hR.ne')]

private lemma eval_update_of_degreeOf_eq_zero {d : ℕ} {q : MvPolynomial (Fin d) ℝ} {i₀ : Fin d}
    (hq : q.degreeOf i₀ = 0) (v : Fin d → ℝ) (s : ℝ) :
    MvPolynomial.eval (Function.update v i₀ s) q = MvPolynomial.eval v q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun α hα ↦ congrArg (q.coeff α * ·) ?_
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne fun h ↦ by
    subst h
    exact (Finsupp.mem_support_iff.mp hj)
      (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support j hα).trans hq.le))]

private lemma eq_apply_zero_of_forall_update_eq {d : ℕ} {α β : Type*} [Zero α] {Φ : (Fin d → α) → β}
    (hindep : ∀ (j : Fin d) u t, Φ (Function.update u j t) = Φ u) (u : Fin d → α) :
    Φ u = Φ 0 := by
  have hupd (n : ℕ) (hn : n ≤ d) : Φ (fun i : Fin d ↦ if i.val < n then 0 else u i) = Φ u := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show (fun i : Fin d ↦ if i.val < k + 1 then 0 else u i) =
          Function.update (fun i : Fin d ↦ if i.val < k then 0 else u i) ⟨k, hn⟩ 0 by
        ext i; rcases eq_or_ne i ⟨k, hn⟩ with rfl | hik; · simp
        rw [Function.update_of_ne hik]; have : i.val ≠ k := fun h ↦ hik (Fin.ext h)
        by_cases hlt : i.val < k <;> simp [hlt, show (i.val < k + 1) ↔ i.val < k by omega],
        hindep ⟨k, hn⟩ _ 0, ih (by omega)]
  simpa only [Fin.is_lt, ↓reduceIte, Pi.zero_def] using (hupd d le_rfl).symm

private lemma exists_mvPoly_degreeOf_le_re_sub_le {d m : ℕ} (hm : 1 ≤ m) {R E : ℝ}
    (hR : 0 < R) {F : C(Fin d → AddCircle (2 * Real.pi), ℂ)} (hF_im : ∀ u, (F u).im = 0)
    (hF_even : ∀ (j : Fin d) u t, F (Function.update u j (-t)) = F (Function.update u j t))
    (hF_err : ∀ i : Fin d, ‖F - firstCoordJacksonOp m i F‖ ≤ E) :
    ∃ P : MvPolynomial (Fin d) ℝ, (∀ i : Fin d, P.degreeOf i ≤ 2 * (m - 1)) ∧
      ∀ u : Fin d → AddCircle (2 * Real.pi),
        |(F u).re - MvPolynomial.eval (fun i ↦ R * cosLift (u i)) P| ≤
          (∑ l ∈ Finset.range d, (2 : ℝ) ^ l) * E := by
  set N₁ : ℕ := 2 * (m - 1)
  have hstage : ∀ n : ℕ, n ≤ d →
      ∃ H_n : C(Fin d → AddCircle (2 * Real.pi), ℂ),
        ‖F - H_n‖ ≤ (∑ l ∈ Finset.range n, (2 : ℝ) ^ l) * E ∧
        ∃ (ι : Type) (_ : Fintype ι) (Ps : ι → MvPolynomial (Fin d) ℝ)
          (Φs : ι → C(Fin d → AddCircle (2 * Real.pi), ℂ)),
          (∀ q (j : Fin d), (Ps q).degreeOf j ≤ N₁) ∧
          (∀ q (j : Fin d), n ≤ j.val → (Ps q).degreeOf j = 0) ∧
          (∀ q u, (Φs q u).im = 0) ∧
          (∀ q (j : Fin d) u t, Φs q (Function.update u j (-t)) = Φs q (Function.update u j t)) ∧
          (∀ q (j : Fin d), j.val < n → ∀ u t, Φs q (Function.update u j t) = Φs q u) ∧
          (∀ u, H_n u = ∑ q : ι,
            ((MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (Ps q) : ℝ) : ℂ) * Φs q u) := by
    intro n; induction n with
    | zero =>
      exact fun _ ↦ ⟨F, by simp, PUnit, inferInstance, fun _ ↦ 1, fun _ ↦ F,
        fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ ↦ hF_im, fun _ ↦ hF_even,
        fun _ _ hj ↦ by omega, fun _ ↦ by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨H_n, hH_err, ι, hfin, Ps, Φs, hdeg, hdeg0, hreal, heven, hindep, hexp⟩ :=
        ih (by omega)
      let i₀ : Fin d := ⟨n, hn⟩
      refine ⟨firstCoordJacksonOp m i₀ H_n, ?_, ?_⟩
      · rw [show F - firstCoordJacksonOp m i₀ H_n =
          (F - firstCoordJacksonOp m i₀ F) + firstCoordJacksonOp m i₀ (F - H_n) by
          rw [firstCoordJacksonOp_sub]; abel]
        refine (norm_add_le _ _).trans ((add_le_add (hF_err i₀)
          ((norm_firstCoordJacksonOp_le hm i₀ _).trans
            (mul_le_mul_of_nonneg_left hH_err zero_le_two))).trans_eq ?_)
        rw [show (∑ l ∈ Finset.range (n + 1), (2 : ℝ) ^ l) =
            1 + 2 * ∑ l ∈ Finset.range n, (2 : ℝ) ^ l by
          rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ pow_succ' 2 l]; ring
      · let K_idx := Finset.Icc (-(N₁ : ℤ)) N₁
        let Ps' (pk : ι × K_idx) : MvPolynomial (Fin d) ℝ :=
          Ps pk.1 * chebCoordPoly R i₀ pk.2.val
        let Φs' (pk : ι × K_idx) : C(Fin d → AddCircle (2 * Real.pi), ℂ) :=
          coordFourierCoeffRe i₀ pk.2.val (firstCoordJacksonOp m i₀ (Φs pk.1))
        refine ⟨ι × K_idx, inferInstance, Ps', Φs', fun pk j ↦ ?_, fun pk j hj ↦ ?_,
          fun _ _ ↦ Complex.ofReal_im _, fun pk j u t ↦ ?_, fun pk j hj u t ↦ ?_, fun u ↦ ?_⟩
        · refine (degreeOf_mul_le j _ _).trans ?_
          rcases eq_or_ne j i₀ with rfl | hji
          · rw [hdeg0 pk.1 i₀ le_rfl, zero_add]; exact (chebCoordPoly_props hR i₀ pk.2).1
          · rw [(chebCoordPoly_props hR i₀ pk.2).2.1 j hji, add_zero]; exact hdeg pk.1 j
        · have hji : j ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hj
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le j _ _).trans ?_)
          rw [hdeg0 pk.1 j (by omega), (chebCoordPoly_props hR i₀ pk.2).2.1 j hji]
        · dsimp only [Φs', coordFourierCoeffRe, ContinuousMap.coe_mk]; congr 2
          rcases eq_or_ne j i₀ with rfl | hji
          · simp only [Function.update_idem]
          · simp only [AddCircle.fourierCoeff]
            refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
            dsimp only; congr 1; rw [Function.update_comm hji, Function.update_comm hji]
            exact firstCoordJacksonOp_even m i₀ j (heven pk.1) _ t
        · dsimp only [Φs', coordFourierCoeffRe, ContinuousMap.coe_mk]; congr 2
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjn | hjn
          · obtain rfl : j = i₀ := Fin.ext hjn; simp only [Function.update_idem]
          · have hji : j ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hjn
            simp only [AddCircle.fourierCoeff]
            refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
            dsimp only; congr 1; rw [Function.update_comm hji]
            exact firstCoordJacksonOp_indep m i₀ j hji (hindep pk.1 j hjn) _ t
        · have hP_const (q : ι) (t : AddCircle (2 * Real.pi)) :
              MvPolynomial.eval (fun i ↦ R * cosLift ((Function.update u i₀ t) i)) (Ps q) =
                MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (Ps q) := by
            rw [show (fun i ↦ R * cosLift ((Function.update u i₀ t) i)) =
                Function.update (fun i ↦ R * cosLift (u i)) i₀ (R * cosLift t) by
              ext i; by_cases hi : i = i₀ <;> simp [hi]]
            exact eval_update_of_degreeOf_eq_zero (hdeg0 q i₀ le_rfl) _ _
          have hT_lin : firstCoordJacksonOp m i₀ H_n u = ∑ q : ι,
              ((MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (Ps q) : ℝ) : ℂ) *
                firstCoordJacksonOp m i₀ (Φs q) u := by
            simp only [firstCoordJacksonOp_eq_integral, hexp, Finset.mul_sum]
            simp_rw [hP_const,
              mul_left_comm (AddCircle.powerFejerKernel (T := 2 * Real.pi) m 2 _)]
            rw [integral_finsetSum _ fun _ _ ↦ (by fun_prop : Continuous fun w ↦
              _).integrable_of_hasCompactSupport (.of_compactSpace _)]
            exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
          rw [hT_lin, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          set sl_q := sliceMap i₀ (Φs q) u
          set Q_sl := AddCircle.genJacksonOp (T := 2 * Real.pi) m 1 2 sl_q
          have hQ_eq (t : AddCircle (2 * Real.pi)) :
              Q_sl t = firstCoordJacksonOp m i₀ (Φs q) (Function.update u i₀ t) := by
            rw [firstCoordJacksonOp_eq_genJacksonOp, sliceMap_update_self, Function.update_self]
          obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk'_surjective _ (u i₀)
          have hθ' : (θ : AddCircle (2 * Real.pi)) = u i₀ := hθ
          have hQ_re : (Q_sl (u i₀)).re = ∑ k : K_idx,
              (AddCircle.fourierCoeff (T := 2 * Real.pi)
                (fun t ↦ firstCoordJacksonOp m i₀ (Φs q) (Function.update u i₀ t)) k.val).re *
              MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (chebCoordPoly R i₀ k.val) := by
            rw [← hθ', re_eq_sum_fourierCoeff_chebyshev
              (AddCircle.genJacksonOp_mem_trigPolySubspace hm 1 2 sl_q)
              (fun s ↦ AddCircle.genJacksonOp_even m 1 2 (fun s' ↦ heven q i₀ u s') s) θ,
              ← Finset.sum_attach]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [(chebCoordPoly_props hR i₀ k).2.2 u, ← hθ', cosLift_coe,
              show AddCircle.fourierCoeff (T := 2 * Real.pi) (⇑Q_sl) k.val = _ by rw [funext hQ_eq]]
          have hQ_val : firstCoordJacksonOp m i₀ (Φs q) u = ∑ k : K_idx,
              ((MvPolynomial.eval (fun i ↦ R * cosLift (u i)) (chebCoordPoly R i₀ k.val) : ℝ) : ℂ) *
                Φs' (q, k) u := by
            refine Complex.ext ?_ ?_
            · rw [show (firstCoordJacksonOp m i₀ (Φs q) u).re = (Q_sl (u i₀)).re by
                  rw [hQ_eq, Function.update_eq_self], hQ_re, Complex.re_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by
                simp [Φs', coordFourierCoeffRe, mul_comm]
            · rw [firstCoordJacksonOp_eq_genJacksonOp,
                AddCircle.genJacksonOp_im_eq_zero m 1 2 (fun _ ↦ hreal q _) (u i₀),
                Complex.im_sum]
              exact (Finset.sum_eq_zero fun k _ ↦ by simp [Φs', coordFourierCoeffRe]).symm
          rw [hQ_val, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [Ps']; rw [map_mul, Complex.ofReal_mul]; ring
  obtain ⟨H_d, hH_err, ι, hfin, Ps, Φs, hdeg, -, -, -, hindep, hexp⟩ := hstage d le_rfl
  refine ⟨∑ q : ι, C (Φs q 0).re * Ps q, fun i ↦ (degreeOf_sum_le i _ _).trans
      (Finset.sup_le fun q _ ↦ (degreeOf_mul_le i _ _).trans
        (by rw [degreeOf_C, zero_add]; exact hdeg q i)), fun u ↦ ?_⟩
  rw [← show (H_d u).re = MvPolynomial.eval (fun i ↦ R * cosLift (u i))
      (∑ q : ι, C (Φs q 0).re * Ps q) by
    rw [hexp u, Complex.re_sum, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [eq_apply_zero_of_forall_update_eq (fun j ↦ hindep q j j.isLt) u, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, map_mul, eval_C, mul_comm],
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (((F - H_d).norm_coe_le_norm u).trans hH_err)

private lemma exists_degreeOf_le_sup_sub_le_explicit (d : ℕ) {R : ℝ} (hR : 0 < R) (K : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f (ShallowNetwork.closedCube d R)) :
    ∃ p : MvPolynomial (Fin d) ℝ, (∀ i : Fin d, p.degreeOf i ≤ K) ∧
      ∀ x ∈ ShallowNetwork.closedCube d R,
        |f x - MvPolynomial.eval x.ofLp p| ≤ (ShallowNetwork.mhaskarConst d / 4) * R *
          ((K : ℝ) + 1)⁻¹ * sSup ((fun y ↦ ‖fderivWithin ℝ f
            (ShallowNetwork.closedCube d R) y‖) '' ShallowNetwork.closedCube d R) := by
  set C₁ : ℝ := 2 * (1 + 2 * (Real.pi ^ 2 / 4) ^ 2) * (2 * Real.pi)
  have hCJ_eq : ShallowNetwork.mhaskarConst d / 4 =
      2 * ((∑ l ∈ Finset.range d, (2 : ℝ) ^ l) * C₁) + 1 := by
    rw [ShallowNetwork.mhaskarConst_def]; ring
  set Q := ShallowNetwork.closedCube d R
  set L : ℝ := sSup ((fun y ↦ ‖fderivWithin ℝ f Q y‖) '' Q)
  have hL_bdd := ShallowNetwork.bddAbove_image_norm_fderivWithin_closedCube hR hf
  have hL_nonneg : 0 ≤ L :=
    (norm_nonneg _).trans (le_csSup hL_bdd ⟨0, ShallowNetwork.zero_mem_closedCube hR.le, rfl⟩)
  have hlip : ∀ x ∈ Q, ∀ y ∈ Q, |f y - f x| ≤ L * ‖y - x‖ := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderivWithin_le
      (hf.differentiableOn (by simp)) (fun z hz ↦ le_csSup hL_bdd ⟨z, hz, rfl⟩)
      (ShallowNetwork.convex_closedCube d R) hx hy
  let mapR : (Fin d → AddCircle (2 * Real.pi)) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ WithLp.toLp 2 (fun i : Fin d ↦ R * cosLift (u i))
  have hmapR_mem (u : Fin d → AddCircle (2 * Real.pi)) : mapR u ∈ Q := fun i ↦ by
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk'_surjective _ (u i)
    have hθ' : (θ : AddCircle (2 * Real.pi)) = u i := hθ
    change R * cosLift (u i) ∈ Set.Icc (-R) R; rw [← hθ', cosLift_coe]
    exact ⟨by nlinarith [Real.neg_one_le_cos θ, hR], by nlinarith [Real.cos_le_one θ, hR]⟩
  have hmapR_cont : Continuous mapR := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_const.mul (cosLift.continuous.comp (continuous_apply i)))
  let F : C(Fin d → AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun u ↦ (f (mapR u) : ℂ),
      Complex.continuous_ofReal.comp (hf.continuousOn.comp_continuous hmapR_cont hmapR_mem)⟩
  set m : ℕ := K / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hF_err (i : Fin d) : ‖F - firstCoordJacksonOp m i F‖ ≤ C₁ * L * R * (m : ℝ)⁻¹ := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro u
    set sl := sliceMap i F u
    rw [show (F - firstCoordJacksonOp m i F) u = (sl - AddCircle.genJacksonOp m 1 2 sl) (u i) by
      simp only [sub_apply, firstCoordJacksonOp_eq_genJacksonOp]
      change F u - _ = F (Function.update u i (u i)) - _; rw [Function.update_eq_self]]
    refine ((sl - AddCircle.genJacksonOp m 1 2 sl).norm_coe_le_norm (u i)).trans
      ((AddCircle.norm_sub_genJacksonOp_le hm (by omega : 1 + 2 ≤ 2 * 2) sl).trans ?_)
    have hmod : AddCircle.smoothModulus 1 sl (2 * Real.pi / (m : ℝ)) ≤
        L * R * (2 * Real.pi / (m : ℝ)) := by
      refine AddCircle.smoothModulus_le 1 sl (2 * Real.pi / (m : ℝ)) fun h x hh ↦ ?_
      rw [max_eq_right (by positivity)] at hh
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      change ‖AddCircle.iterDiff 1 h sl (θ : AddCircle (2 * Real.pi))‖ ≤ _
      rw [AddCircle.iterDiff_succ, AddCircle.iterDiff_zero, AddCircle.iterDiff_zero,
        ← AddCircle.coe_add]
      set u₁ := Function.update u i (θ : AddCircle (2 * Real.pi))
      set u₂ := Function.update u i ((θ + h : ℝ) : AddCircle (2 * Real.pi))
      change ‖((f (mapR u₁) : ℝ) : ℂ) - (f (mapR u₂) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hdiff_vec : mapR u₁ - mapR u₂ =
          EuclideanSpace.single i (R * (Real.cos θ - Real.cos (θ + h))) := by
        ext j; rcases eq_or_ne j i with rfl | hij
        · dsimp only [u₁, u₂, mapR, EuclideanSpace.single]
          simp only [PiLp.sub_apply, Function.update_self, cosLift_coe, PiLp.single_eq_same]; ring
        · simp [u₁, u₂, mapR, EuclideanSpace.single, hij]
      have hnorm_le : ‖mapR u₁ - mapR u₂‖ ≤ R * |h| := by
        rw [hdiff_vec, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos hR]
        refine mul_le_mul_of_nonneg_left ?_ hR.le
        exact (Real.abs_cos_sub_cos_le θ (θ + h)).trans_eq (by rw [sub_add_cancel_left, abs_neg])
      calc |f (mapR u₁) - f (mapR u₂)| ≤ L * ‖mapR u₁ - mapR u₂‖ :=
            hlip _ (hmapR_mem _) _ (hmapR_mem _)
        _ ≤ L * (R * |h|) := mul_le_mul_of_nonneg_left hnorm_le hL_nonneg
        _ ≤ L * R * (2 * Real.pi / (m : ℝ)) := by
            have : 0 ≤ L * R := mul_nonneg hL_nonneg hR.le; nlinarith
    refine (mul_le_mul_of_nonneg_left hmod (by positivity)).trans_eq ?_
    dsimp only [C₁]; rw [div_eq_mul_inv]; ring
  obtain ⟨p, hp_deg, hp_err⟩ := exists_mvPoly_degreeOf_le_re_sub_le hm hR
    (fun _ ↦ Complex.ofReal_im _) (fun j u t ↦ by
      change ((f (mapR (Function.update u j (-t))) : ℝ) : ℂ) = _
      congr 2; ext i; rcases eq_or_ne i j with rfl | hij
      · simp [mapR, cosLift_neg]
      · simp [mapR, hij]) hF_err
  refine ⟨p, fun i ↦ (hp_deg i).trans (by
    rw [show m - 1 = K / 2 by omega]; exact Nat.mul_div_le K 2), fun x hx ↦ ?_⟩
  let u : Fin d → AddCircle (2 * Real.pi) :=
    fun i ↦ (Real.arccos (x.ofLp i / R) : AddCircle (2 * Real.pi))
  have hcos_u (i : Fin d) : R * cosLift (u i) = x.ofLp i := by
    have hbd : -1 ≤ x.ofLp i / R ∧ x.ofLp i / R ≤ 1 := abs_le.mp <| by
      rw [abs_div, abs_of_pos hR]; exact (div_le_one hR).mpr (abs_le.mpr (hx i))
    dsimp only [u]; rw [cosLift_coe, Real.cos_arccos hbd.1 hbd.2, mul_div_cancel₀ _ hR.ne']
  have hmap_u : mapR u = x := by ext i; exact hcos_u i
  rw [← show (F u).re = f x by simp [F, hmap_u],
    ← show MvPolynomial.eval (fun i ↦ R * cosLift (u i)) p = MvPolynomial.eval x.ofLp p by
      simp_rw [hcos_u]]
  have hm_inv : (m : ℝ)⁻¹ ≤ 2 * ((K : ℝ) + 1)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hm_pos, show 2 * ((K : ℝ) + 1)⁻¹ * (m : ℝ) =
      (2 * (m : ℝ)) / ((K : ℝ) + 1) by ring, one_le_div (by positivity)]
    exact_mod_cast (by omega : K + 1 ≤ 2 * m)
  calc |(F u).re - MvPolynomial.eval (fun i ↦ R * cosLift (u i)) p|
      ≤ (∑ l ∈ Finset.range d, (2 : ℝ) ^ l) * (C₁ * L * R * (m : ℝ)⁻¹) := hp_err u
    _ ≤ (∑ l ∈ Finset.range d, (2 : ℝ) ^ l) * (C₁ * L * R * (2 * ((K : ℝ) + 1)⁻¹)) := by
      gcongr
    _ = 2 * ((∑ l ∈ Finset.range d, (2 : ℝ) ^ l) * C₁) * (R * ((K : ℝ) + 1)⁻¹ * L) := by ring
    _ ≤ (ShallowNetwork.mhaskarConst d / 4) * R * ((K : ℝ) + 1)⁻¹ * L := by
      rw [hCJ_eq]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by positivity)).trans_eq (by ring)

/-- **Explicit-constant coordinate-degree $C^1$ Chebyshev–Jackson rate on `closedCube d R`**:
for every dimension `d : ℕ`, there exists `C_J > 0` (depending only on `d`) such that for all
`R > 0`, `K : ℕ`, and `f : EuclideanSpace ℝ (Fin d) → ℝ` with `ContDiffOn ℝ 1 f (closedCube d R)`,
there exists `p : MvPolynomial (Fin d) ℝ` with `∀ i : Fin d, p.degreeOf i ≤ K` and
`|f x - MvPolynomial.eval x.ofLp p| ≤ C_J * R * ((K : ℝ) + 1)⁻¹ * sup_{y ∈ closedCube d R} ‖Df(y)‖`
for all `x ∈ closedCube d R`. -/
theorem exists_degreeOf_le_sup_sub_le_of_contDiffOn_closedCube (d : ℕ) :
    ∃ C_J > 0, ∀ {R : ℝ}, 0 < R → ∀ (K : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiffOn ℝ 1 f (ShallowNetwork.closedCube d R) →
        ∃ p : MvPolynomial (Fin d) ℝ, (∀ i : Fin d, p.degreeOf i ≤ K) ∧
          ∀ x ∈ ShallowNetwork.closedCube d R,
            |f x - MvPolynomial.eval x.ofLp p| ≤ C_J * R * ((K : ℝ) + 1)⁻¹ *
              sSup ((fun y ↦ ‖fderivWithin ℝ f (ShallowNetwork.closedCube d R) y‖) ''
                ShallowNetwork.closedCube d R) :=
  ⟨ShallowNetwork.mhaskarConst d / 4, by linarith [ShallowNetwork.four_le_mhaskarConst d],
    fun {R} hR K {f} hf ↦ exists_degreeOf_le_sup_sub_le_explicit d hR K hf⟩

end MvPolynomial

/-! ### Section 5: Mhaskar quantitative $O(M^{-1/d})$ shallow network rates and witnesses -/

namespace ShallowNetwork

/-- The supremum of `|eval σ θ x - f x|` over `closedCube d R` is always nonnegative. -/
theorem sSup_abs_eval_sub_nonneg (d M : ℕ) (R : ℝ) (σ : ℝ → ℝ) (θ : Params d M)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ sSup ((fun x ↦ |eval σ θ x - f x|) '' closedCube d R) :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

/-- Explicit `BddBelow` guard for the range of uniform errors over `θ : Params d M`. -/
theorem bddBelow_range_sSup_abs_eval_sub (d M : ℕ) (R : ℝ) (σ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    BddBelow (Set.range fun θ : Params d M ↦
      sSup ((fun x ↦ |eval σ θ x - f x|) '' closedCube d R)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact sSup_abs_eval_sub_nonneg d M R σ θ f⟩

/-- Explicit `BddBelow` guard for the image of `Set.univ` under the uniform network error. -/
theorem bddBelow_image_univ_sSup_abs_eval_sub (d M : ℕ) (R : ℝ) (σ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    BddBelow ((fun θ : Params d M ↦
      sSup ((fun x ↦ |eval σ θ x - f x|) '' closedCube d R)) '' Set.univ) := by
  rw [Set.image_univ]; exact bddBelow_range_sSup_abs_eval_sub d M R σ f

private lemma exists_nat_pow_le_and_inv_le_rpow {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    ∃ K : ℕ, (K + 1) ^ d ≤ M ∧ ((K : ℝ) + 1)⁻¹ ≤ 2 * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  let S := (Finset.range (M + 1)).filter fun k ↦ (k + 1) ^ d ≤ M
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    simpa using hM⟩⟩
  set K := S.max' hS_ne
  have hM_lt : M < (K + 2) ^ d := by
    by_contra hle; push Not at hle
    have hK2_le : K + 2 ≤ M := (Nat.le_self_pow (by omega : d ≠ 0) (K + 2)).trans hle
    exact absurd (Finset.le_max' S (K + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by simpa [Nat.add_assoc] using hle⟩)) (by omega)
  refine ⟨K, (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hrpow : (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * ((K : ℝ) + 1) := by
    have hbase : (M : ℝ) ≤ (2 * ((K : ℝ) + 1)) ^ d :=
      (by exact_mod_cast hM_lt.le : (M : ℝ) ≤ ((K + 2 : ℕ) : ℝ) ^ d).trans
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d)
    refine (Real.rpow_le_rpow hM_pos.le hbase (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne',
      Real.rpow_one]
  rw [show -(1 : ℝ) / (d : ℝ) = -((1 : ℝ) / (d : ℝ)) by ring, Real.rpow_neg hM_pos.le,
    inv_le_iff_one_le_mul₀ (by positivity), show 2 * ((M : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ *
      ((K : ℝ) + 1) = (2 * ((K : ℝ) + 1)) / (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) by ring,
    one_le_div (Real.rpow_pos_of_pos hM_pos _)]
  exact hrpow

private lemma exists_params_sup_sub_le_add_half {d : ℕ} (hd : 1 ≤ d) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t)
    {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 1 ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f (closedCube d R))
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ θ : Params d M, ∀ x ∈ closedCube d R, |eval σ θ x - f x| ≤
      (mhaskarConst d / 2) * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * c1CubeNorm d R f + ε' := by
  obtain ⟨K, hKM, hK_inv⟩ := exists_nat_pow_le_and_inv_le_rpow hd hM
  obtain ⟨p, hp_deg, hp_err⟩ := MvPolynomial.exists_degreeOf_le_sup_sub_le_explicit d hR K hf
  obtain ⟨θ, hθ⟩ := exists_params_sup_sub_mvPoly_lt hσ hnp hKM hR p hp_deg hε'
  refine ⟨θ, fun x hx ↦ ?_⟩
  set L := sSup ((fun y ↦ ‖fderivWithin ℝ f (closedCube d R) y‖) '' closedCube d R)
  have hL_nonneg : 0 ≤ L := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have h2 := mul_le_mul (mul_le_mul (le_max_right 1 R) hK_inv (by positivity) (by positivity))
    (sSup_norm_fderivWithin_le_c1CubeNorm d R f) hL_nonneg (by positivity)
  have h4 : 0 ≤ mhaskarConst d / 4 := div_nonneg (mhaskarConst_pos d).le (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h2 h4
  have hpoly_le : (mhaskarConst d / 4) * R * ((K : ℝ) + 1)⁻¹ * L ≤
      (mhaskarConst d / 2) * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * c1CubeNorm d R f := by
    linarith [show (mhaskarConst d / 4) * (R * ((K : ℝ) + 1)⁻¹ * L) =
        (mhaskarConst d / 4) * R * ((K : ℝ) + 1)⁻¹ * L by ring,
      show (mhaskarConst d / 4) * (max 1 R * (2 * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) *
        c1CubeNorm d R f) = (mhaskarConst d / 2) * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) *
        c1CubeNorm d R f by ring]
  linarith [abs_sub_le (eval σ θ x) (MvPolynomial.eval x.ofLp p) (f x), (hθ x hx).le,
    hp_err x hx, hpoly_le, abs_sub_comm (f x) (MvPolynomial.eval x.ofLp p)]

/-- **Mhaskar quantitative shallow network rate (achieved `ε'`-parameter form)**: for every `d ≥ 1`,
there exists `μ_d > 0` depending only on `d` such that for every smooth non-polynomial `σ : ℝ → ℝ`,
every `R > 0`, every width `M ≥ 1`, every `f` with `ContDiffOn ℝ 1 f (closedCube d R)`, and every
`ε' > 0`, there exists `θ : Params d M` achieving uniform error at most
`μ_d * max 1 R * M ^ (-1 / d) * c1CubeNorm d R f + ε'` on `closedCube d R`. -/
theorem exists_mu_params_sup_sub_le_add_of_contDiffOn_closedCube {d : ℕ} (hd : 1 ≤ d) :
    ∃ μ_d > 0, ∀ {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ →
      (¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) →
      ∀ {R : ℝ}, 0 < R → ∀ {M : ℕ}, 1 ≤ M →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ 1 f (closedCube d R) →
      ∀ {ε' : ℝ}, 0 < ε' → ∃ θ : Params d M, ∀ x ∈ closedCube d R, |eval σ θ x - f x| ≤
        μ_d * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * c1CubeNorm d R f + ε' :=
  ⟨mhaskarConst d / 2, div_pos (mhaskarConst_pos d) two_pos,
    fun {σ} hσ hnp {R} hR {M} hM {f} hf {ε'} hε' ↦ exists_params_sup_sub_le_add_half hd
      (σ := σ) hσ hnp (R := R) hR (M := M) hM (f := f) hf (ε' := ε') hε'⟩

/-- **Mhaskar (1996) quantitative shallow network approximation rate (`sInf` form)**: for every
`d ≥ 1`, there exists `μ_d > 0` depending only on `d` such that for every smooth non-polynomial
activation `σ : ℝ → ℝ`, every `R > 0`, every width `M ≥ 1`, and every `f` with
`ContDiffOn ℝ 1 f (closedCube d R)`,
`sInf ((fun θ : Params d M ↦ sSup ((|eval σ θ · - f ·|) '' closedCube d R)) '' univ) ≤
  μ_d * max 1 R * M ^ (-1 / d) * c1CubeNorm d R f`. -/
theorem exists_mu_inf_sup_sub_le_of_contDiffOn_closedCube {d : ℕ} (hd : 1 ≤ d) :
    ∃ μ_d > 0, ∀ {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ →
      (¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) →
      ∀ {R : ℝ}, 0 < R → ∀ {M : ℕ}, 1 ≤ M →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ 1 f (closedCube d R) →
        sInf ((fun θ : Params d M ↦
          sSup ((fun x ↦ |eval σ θ x - f x|) '' closedCube d R)) '' Set.univ) ≤
          μ_d * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * c1CubeNorm d R f := by
  refine ⟨mhaskarConst d / 2, div_pos (mhaskarConst_pos d) two_pos,
    fun {σ} hσ hnp {R} hR {M} hM {f} hf ↦ le_of_forall_pos_le_add fun ε' hε' ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := exists_params_sup_sub_le_add_half hd hσ hnp hR hM hf hε'
  exact (csInf_le (bddBelow_image_univ_sSup_abs_eval_sub d _ _ _ _) ⟨θ, mem_univ θ, rfl⟩).trans
    (csSup_le ((nonempty_closedCube hR.le).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hθ x hx))

/-- **Mhaskar quantitative shallow network approximation rate (`⨅` form)**. -/
theorem exists_mu_iInf_sup_sub_le_of_contDiffOn_closedCube {d : ℕ} (hd : 1 ≤ d) :
    ∃ μ_d > 0, ∀ {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ →
      (¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) →
      ∀ {R : ℝ}, 0 < R → ∀ {M : ℕ}, 1 ≤ M →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ 1 f (closedCube d R) →
        (⨅ θ : Params d M, sSup ((fun x ↦ |eval σ θ x - f x|) '' closedCube d R)) ≤
          μ_d * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * c1CubeNorm d R f := by
  obtain ⟨μ_d, hμ_pos, hinf⟩ := exists_mu_inf_sup_sub_le_of_contDiffOn_closedCube hd
  exact ⟨μ_d, hμ_pos, fun {σ} hσ hnp {R} hR {M} hM {f} hf ↦ by
    rw [← sInf_range, ← Set.image_univ]; exact hinf hσ hnp hR hM hf⟩

/-- **Mhaskar quantitative shallow network rate (explicit `mhaskarConst d` form)**: for every
`d ≥ 1`, every smooth non-polynomial `σ : ℝ → ℝ`, every `R > 0`, every `M ≥ 1`, every `f` with
`ContDiffOn ℝ 1 f (closedCube d R)`, and every `C_f > 0` with `c1CubeNorm d R f ≤ C_f`, there
exists `θ : Params d M` satisfying
`|eval σ θ x - f x| ≤ mhaskarConst d * max 1 R * M ^ (-1 / d) * C_f` for all
`x ∈ closedCube d R`. -/
theorem exists_params_sup_sub_le_mhaskarConst {d : ℕ} (hd : 1 ≤ d) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t)
    {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 1 ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f (closedCube d R))
    {C_f : ℝ} (hCf : 0 < C_f) (hle : c1CubeNorm d R f ≤ C_f) :
    ∃ θ : Params d M, ∀ x ∈ closedCube d R, |eval σ θ x - f x| ≤
      mhaskarConst d * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * C_f := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hμ_pos : 0 < mhaskarConst d / 2 := div_pos (mhaskarConst_pos d) two_pos
  set ε' := (mhaskarConst d / 2) * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * C_f
  obtain ⟨θ, hθ⟩ := exists_params_sup_sub_le_add_half hd hσ hnp hR hM hf (ε' := ε') (by positivity)
  refine ⟨θ, fun x hx ↦ (hθ x hx).trans ?_⟩
  have hmono : (mhaskarConst d / 2) * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) *
      c1CubeNorm d R f ≤ ε' := mul_le_mul_of_nonneg_left hle (by positivity)
  dsimp only [ε'] at hmono ⊢; linarith

/-- **Mhaskar quantitative shallow network rate (achieved `C_f > 0` bound form)**: for every
`d ≥ 1`, there exists `μ'_d > 0` depending only on `d` such that for every smooth non-polynomial
`σ : ℝ → ℝ`, every `R > 0`, every `M ≥ 1`, every `f` with `ContDiffOn ℝ 1 f (closedCube d R)`, and
every `C_f > 0` with `c1CubeNorm d R f ≤ C_f`, there exists `θ : Params d M` satisfying
`|eval σ θ x - f x| ≤ μ'_d * max 1 R * M ^ (-1 / d) * C_f` for all `x ∈ closedCube d R`. -/
theorem exists_mu_params_sup_sub_le_of_c1CubeNorm_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ μ'_d > 0, ∀ {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ →
      (¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) →
      ∀ {R : ℝ}, 0 < R → ∀ {M : ℕ}, 1 ≤ M →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ 1 f (closedCube d R) →
      ∀ {C_f : ℝ}, 0 < C_f → c1CubeNorm d R f ≤ C_f →
        ∃ θ : Params d M, ∀ x ∈ closedCube d R,
          |eval σ θ x - f x| ≤ μ'_d * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * C_f :=
  ⟨mhaskarConst d, mhaskarConst_pos d, fun {σ} hσ hnp {R} hR {M} hM {f} hf {C_f} hCf hle ↦
    exists_params_sup_sub_le_mhaskarConst hd (σ := σ) hσ hnp (R := R) hR (M := M) hM (f := f) hf
      (C_f := C_f) hCf hle⟩

/-! ### Positive `Real.tanh` witnesses and polynomial-activation sharpness counterexample -/

/-- Corominas witness for `Real.tanh`: there exists `t₀ : ℝ` at which all derivatives of
`Real.tanh` are nonzero. -/
theorem witness_corominas_tanh : ∃ t₀ : ℝ, ∀ k : ℕ, iteratedDeriv k Real.tanh t₀ ≠ 0 :=
  exists_forall_iteratedDeriv_ne_zero_of_not_polynomial contDiff_tanh tanh_not_polynomial

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: shallow `Real.tanh` networks
approximate `(x₀, x₁) ↦ x₀ + x₁ ^ 2` on `closedCube 2 1` at quantitative rate `O(M ^ (-1 / 2))`. -/
theorem witness_mhaskar_rate_tanh_fin2 :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M → ∃ θ : Params 2 M, ∀ x ∈ closedCube 2 1,
      |eval Real.tanh θ x - (x.ofLp 0 + (x.ofLp 1) ^ 2)| ≤ C * (M : ℝ) ^ (-(1 : ℝ) / 2) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0 + (x.ofLp 1) ^ 2
  have hf : ContDiffOn ℝ 1 f (closedCube 2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffOn
  set C_f := c1CubeNorm 2 1 f + 1
  have hCf_pos : 0 < C_f := lt_of_le_of_lt (c1CubeNorm_nonneg 2 1 f) (lt_add_one _)
  refine ⟨mhaskarConst 2 * C_f, mul_pos (mhaskarConst_pos 2) hCf_pos, fun M hM ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := exists_params_sup_sub_le_mhaskarConst (d := 2) (by omega) contDiff_tanh
    tanh_not_polynomial zero_lt_one hM hf hCf_pos (le_add_of_nonneg_right zero_le_one)
  exact ⟨θ, fun x hx ↦ (hθ x hx).trans_eq (by rw [max_self]; norm_num; ring)⟩

/-- **Sharpness counterexample for non-polynomiality**: for the quadratic polynomial activation
`σ(t) = t ^ 2`, every width `M : ℕ` and every parameter tuple `θ : Params 1 M` incurs uniform error
at least `1 / 4` when approximating `x ↦ (x.ofLp 0) ^ 3` on `closedCube 1 1`. -/
theorem witness_sq_activation_cube_err_ge_quarter (M : ℕ) (θ : Params 1 M) :
    ∃ x ∈ closedCube 1 1, 1 / 4 ≤ |eval (fun t ↦ t ^ 2) θ x - (x.ofLp 0) ^ 3| := by
  by_contra h; push Not at h
  let pt (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  have hpt_mem {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : pt t ∈ closedCube 1 1 := fun i ↦ by
    fin_cases i; simpa [pt] using ht
  let g (t : ℝ) : ℝ := eval (fun s ↦ s ^ 2) θ (pt t)
  have hg_quad (t : ℝ) : g t = ∑ i : Fin M,
      θ.weights i * (((θ.dirs i).ofLp 0) * t + θ.biases i) ^ 2 := by
    simp only [g, eval_def, ridgeAtom_def, pt, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad_id : g 1 - g (-1) - 2 * g (1 / 2) + 2 * g (-(1 / 2)) = 0 := by
    simp only [hg_quad, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ ↦ by ring
  let e (t : ℝ) : ℝ := g t - t ^ 3
  have he_lt {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |e t| < 1 / 4 := by
    simpa [e, g, pt] using h (pt t) (hpt_mem ht)
  have hlin : -e 1 + e (-1) + 2 * e (1 / 2) - 2 * e (-(1 / 2)) = 3 / 2 := by
    dsimp only [e]; linear_combination -hquad_id
  linarith [abs_lt.mp (he_lt (t := 1) (by norm_num)), abs_lt.mp (he_lt (t := -1) (by norm_num)),
    abs_lt.mp (he_lt (t := 1 / 2) (by norm_num)), abs_lt.mp (he_lt (t := -(1 / 2)) (by norm_num))]

/-- No shallow network of any width `M : ℕ` with quadratic activation `fun t ↦ t ^ 2` can
approximate `x ↦ (x.ofLp 0) ^ 3` within `< 1 / 4` uniformly on `closedCube 1 1`. -/
theorem witness_sq_activation_not_lt_quarter :
    ¬ ∃ (M : ℕ) (θ : Params 1 M), ∀ x ∈ closedCube 1 1,
      |eval (fun t ↦ t ^ 2) θ x - (x.ofLp 0) ^ 3| < 1 / 4 := by
  rintro ⟨M, θ, hθ⟩
  obtain ⟨x, hx, hge⟩ := witness_sq_activation_cube_err_ge_quarter M θ; linarith [hθ x hx]

end ShallowNetwork
