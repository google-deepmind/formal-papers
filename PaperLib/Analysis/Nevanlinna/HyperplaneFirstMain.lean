module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.ProjectiveCurve
public import PaperLib.Analysis.Nevanlinna.ShimizuAhlfors
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Topology.ComplexProjectiveSpace.Charts

/-!
# First Main Theorem for Coordinate Hyperplanes in Complex Projective Space

This module develops the value-distribution counting and proximity functions for entire
holomorphic curves $f : \mathbb{C} \to \mathbb{CP}^n$ relative to the coordinate hyperplanes
$H_k = \{Z_k = 0\}$ ($k : \mathrm{Fin}\,(n + 1)$) and establishes the Coordinate Hyperplane First
Main Theorem comparing the Shimizu–Ahlfors characteristic $T(r, f)$ to
$m(r, H_k, f) + N(r, H_k, f)$.

## Main declarations

- `ValueDistribution.coordHyperplaneZeroMult`,
  `ValueDistribution.coordHyperplaneZeroMult_def`,
  `ValueDistribution.coordHyperplaneZeroMult_eq`,
  `ValueDistribution.coordHyperplaneZeroMult_ofMeromorphicTuple_zero`,
  `ValueDistribution.coordHyperplaneZeroMult_ofMeromorphicTuple_zero_le_sum`:
  intersection multiplicity of $f$ with the coordinate hyperplane $H_k = \{Z_k = 0\}$ and its
  evaluation on canonical Weierstrass lifts of meromorphic tuples.
- `ValueDistribution.coordHyperplaneCounting`,
  `ValueDistribution.coordHyperplaneCounting_def`,
  `ValueDistribution.coordHyperplaneCounting_eq`,
  `ValueDistribution.coordHyperplaneCounting_nonneg`,
  `ValueDistribution.coordHyperplaneCounting_mono`,
  `ValueDistribution.coordHyperplaneCounting_ofMeromorphicTuple_zero_le`:
  unintegrated hyperplane counting function $n(r, H_k, f)$ with nonnegativity, monotonicity, and
  comparison to component pole counting.
- `ValueDistribution.coordHyperplaneIntCounting`,
  `ValueDistribution.coordHyperplaneIntCounting_def`,
  `ValueDistribution.coordHyperplaneIntCounting_eq`,
  `ValueDistribution.coordHyperplaneIntCounting_one`,
  `ValueDistribution.coordHyperplaneIntCounting_nonneg`,
  `ValueDistribution.coordHyperplaneIntCounting_monoOn`,
  `ValueDistribution.coordHyperplaneIntCounting_le_counting_mul_log`:
  integrated hyperplane counting function $N(r, H_k, f)$, representation via `logCounting`,
  vanishing at $r = 1$, nonnegativity, monotonicity, and growth estimate
  $N(r, H_k, f) \le n(r, H_k, f) \log r$.
- `ValueDistribution.coordHyperplaneProximity`,
  `ValueDistribution.coordHyperplaneProximity_def`,
  `ValueDistribution.coordHyperplaneProximity_nonneg`,
  `ValueDistribution.coordHyperplaneProximity_le_log_sqrt_of_ratio_le_one`,
  `ValueDistribution.coordHyperplaneProximity_le_sqrt_of_ratio_le_one`:
  hyperplane proximity function $m(r, H_k, f)$ and uniform affine-ratio bounds.
- `ValueDistribution.shimizuAhlforsChar_eq_coordHyperplaneProximity_add_counting_sub`,
  `ValueDistribution.shimizuAhlforsChar_le_coordHyperplaneProximity_add_counting`:
  the Coordinate Hyperplane First Main Theorem
  $T(r, f) = m(r, H_k, f) + N(r, H_k, f) - m(1, H_k, f)$ and the inequality
  $T(r, f) \le m(r, H_k, f) + N(r, H_k, f)$ for $r \ge 1$.
- Benchmarks: `ValueDistribution.coordHyperplaneZeroMult_const`,
  `ValueDistribution.coordHyperplaneCounting_const`,
  `ValueDistribution.coordHyperplaneIntCounting_const`,
  `ValueDistribution.coordHyperplaneProximity_const`,
  `ValueDistribution.coordHyperplaneProximity_const_affineOrigin`,
  `ValueDistribution.coordHyperplaneZeroMult_projLineId_zero`,
  `ValueDistribution.coordHyperplaneZeroMult_projLineId_one_at_zero`.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Zhangchi Chen, Dinh Tuan Huynh, Song-Yan Xie, *Universal Entire Curves in Projective Spaces
  with Slow Growth*, arXiv:2304.04929 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open TauCeti.ComplexProjectiveSpace

namespace ValueDistribution

/-! ### 1. Hyperplane Intersection Multiplicity and Counting Functions -/

section Counting

/-- Intersection multiplicity of an entire curve $f : \mathbb{C} \to \mathbb{CP}^n$ with the
$k$-th coordinate hyperplane $H_k = \{Z_k = 0\}$ at $z \in \mathbb{C}$. -/
def coordHyperplaneZeroMult {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) (z : ℂ) : ℕ :=
  zeroMultiplicity ((exists_reducedRepresentation f).some.coords k) z

/-- Unfolding identity for `ValueDistribution.coordHyperplaneZeroMult`. -/
theorem coordHyperplaneZeroMult_def {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) (z : ℂ) :
    coordHyperplaneZeroMult f k z =
      zeroMultiplicity ((exists_reducedRepresentation f).some.coords k) z := by
  rfl

/-- `coordHyperplaneZeroMult f k z` equals the zero multiplicity of the $k$-th coordinate of
any reduced representation of $f$. -/
theorem coordHyperplaneZeroMult_eq {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) (k : Fin (n + 1)) (z : ℂ) :
    coordHyperplaneZeroMult f k z = zeroMultiplicity (rep.coords k) z :=
  (exists_reducedRepresentation f).some.zeroMultiplicity_eq rep k z

/-- For the canonical Weierstrass lift of a meromorphic tuple, intersection multiplicity with
$H_0$ at $z$ equals the maximum pole order of the components at $z$. -/
theorem coordHyperplaneZeroMult_ofMeromorphicTuple_zero {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hh : ∀ j, Meromorphic (h j)) (z : ℂ) :
    coordHyperplaneZeroMult (ofMeromorphicTuple h hh).1 0 z =
      Finset.univ.sup (fun j ↦ poleMultiplicity (h j) z) := by
  rw [coordHyperplaneZeroMult_eq (ofMeromorphicTuple h hh).2 0 z,
    ofMeromorphicTuple_zeroMultiplicity_zero]

/-- For the canonical Weierstrass lift of a meromorphic tuple, intersection multiplicity with
$H_0$ at $z$ is at most the sum of component pole multiplicities at $z$. -/
theorem coordHyperplaneZeroMult_ofMeromorphicTuple_zero_le_sum {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hh : ∀ j, Meromorphic (h j)) (z : ℂ) :
    coordHyperplaneZeroMult (ofMeromorphicTuple h hh).1 0 z ≤
      ∑ j : Fin n, poleMultiplicity (h j) z := by
  rw [coordHyperplaneZeroMult_eq (ofMeromorphicTuple h hh).2 0 z]
  exact ofMeromorphicTuple_zeroMultiplicity_zero_le_sum h hh z

/-- Unintegrated counting function $n(r, H_k, f)$ counting zeros of the $k$-th coordinate of a
reduced representation in the closed disk $\overline{B}(0, r)$ with multiplicity. -/
def coordHyperplaneCounting {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) (r : ℝ) : ℝ :=
  unintegratedCounting ((exists_reducedRepresentation f).some.coords k)⁻¹ r

/-- Unfolding identity for `ValueDistribution.coordHyperplaneCounting`. -/
theorem coordHyperplaneCounting_def {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) (r : ℝ) :
    coordHyperplaneCounting f k r =
      unintegratedCounting ((exists_reducedRepresentation f).some.coords k)⁻¹ r := by
  rfl

/-- `coordHyperplaneCounting f k r` equals `unintegratedCounting (rep.coords k)⁻¹ r` for any
reduced representation `rep` of `f`. -/
theorem coordHyperplaneCounting_eq {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) (k : Fin (n + 1)) (r : ℝ) :
    coordHyperplaneCounting f k r = unintegratedCounting (rep.coords k)⁻¹ r := by
  rw [coordHyperplaneCounting_def]
  refine le_antisymm ?_ ?_
  · refine unintegratedCounting_mono_of_pointwise fun z _ ↦ ?_
    simp only [poleMultiplicity_inv_eq_zeroMultiplicity]
    exact ((exists_reducedRepresentation f).some.zeroMultiplicity_eq rep k z).le
  · refine unintegratedCounting_mono_of_pointwise fun z _ ↦ ?_
    simp only [poleMultiplicity_inv_eq_zeroMultiplicity]
    exact ((exists_reducedRepresentation f).some.zeroMultiplicity_eq rep k z).symm.le

/-- Nonnegativity of `coordHyperplaneCounting f k r` for all $r \in \mathbb{R}$. -/
theorem coordHyperplaneCounting_nonneg {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1))
    (r : ℝ) : 0 ≤ coordHyperplaneCounting f k r := by
  rw [coordHyperplaneCounting_def]
  exact unintegratedCounting_nonneg _ r

/-- Monotonicity of `coordHyperplaneCounting f k` in the radius $r$. -/
theorem coordHyperplaneCounting_mono {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) :
    Monotone (coordHyperplaneCounting f k) := by
  intro r₁ r₂ hr
  rw [coordHyperplaneCounting_def, coordHyperplaneCounting_def]
  exact unintegratedCounting_mono _ hr

private lemma finite_pole_support_closedBall (g : ℂ → ℂ) (r : ℝ) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity g z}.Finite := by
  refine (Function.locallyFinsuppWithin.finiteSupport
    ((MeromorphicOn.divisor g univ).toClosedBall r)
    (isCompact_closedBall (0 : ℂ) |r|)).subset fun z hz ↦ ?_
  have hzr : z ∈ closedBall (0 : ℂ) |r| :=
    closedBall_subset_closedBall (le_abs_self r) hz.1
  rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
  intro h0
  have hpm : poleMultiplicity g z = 0 := by
    rw [poleMultiplicity_def, h0]
    simp
  exact hz.2.ne' hpm

/-- Unintegrated $H_0$-counting function of `ofMeromorphicTuple h hh` is bounded above by the
sum of the unintegrated pole counting functions of the components $h_j$. -/
theorem coordHyperplaneCounting_ofMeromorphicTuple_zero_le {n : ℕ} (h : Fin n → ℂ → ℂ)
    (hh : ∀ j, Meromorphic (h j)) (r : ℝ) :
    coordHyperplaneCounting (ofMeromorphicTuple h hh).1 0 r ≤
      ∑ j : Fin n, unintegratedCounting (h j) r := by
  classical
  let F := ofMeromorphicTuple h hh
  rw [coordHyperplaneCounting_eq F.2 0 r]
  have hfin0 := finite_pole_support_closedBall (F.2.coords 0)⁻¹ r
  have hfinj : ∀ j : Fin n,
      {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity (h j) z}.Finite :=
    fun j ↦ finite_pole_support_closedBall (h j) r
  let s : Finset ℂ :=
    hfin0.toFinset ∪ Finset.univ.biUnion (fun j : Fin n ↦ (hfinj j).toFinset)
  let t : Finset ℂ := s.filter (· ∈ closedBall (0 : ℂ) r)
  have ht_sub : (t : Set ℂ) ⊆ closedBall (0 : ℂ) r := fun z hz ↦
    (Finset.mem_filter.mp hz).2
  have ht0 : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧
      (poleMultiplicity (F.2.coords 0)⁻¹ z : ℝ) ≠ 0} ⊆ t := by
    rintro z ⟨hzB, hz0⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (hfin0.mem_toFinset.mpr ⟨hzB, Nat.pos_of_ne_zero (by exact_mod_cast hz0)⟩), hzB⟩)
  have htj : ∀ j : Fin n, {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧
      (poleMultiplicity (h j) z : ℝ) ≠ 0} ⊆ t := by
    rintro j z ⟨hzB, hz0⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        (hfinj j).mem_toFinset.mpr ⟨hzB, Nat.pos_of_ne_zero (by exact_mod_cast hz0)⟩⟩), hzB⟩)
  rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset _ ht0 ht_sub]
  simp_rw [unintegratedCounting_def]
  have hrewrite : ∀ j : Fin n,
      (∑ᶠ z ∈ closedBall (0 : ℂ) r, (poleMultiplicity (h j) z : ℝ)) =
        ∑ z ∈ t, (poleMultiplicity (h j) z : ℝ) := fun j ↦
    finsum_mem_eq_sum_of_subset _ (htj j) ht_sub
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [poleMultiplicity_inv_eq_zeroMultiplicity]
  exact_mod_cast ofMeromorphicTuple_zeroMultiplicity_zero_le_sum h hh z

/-- Integrated coordinate hyperplane counting function
$N(r, H_k, f) = \int_1^r n(t, H_k, f) / t \, dt$. -/
def coordHyperplaneIntCounting {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) (r : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..r, coordHyperplaneCounting f k t / t

/-- Unfolding identity for `ValueDistribution.coordHyperplaneIntCounting`. -/
theorem coordHyperplaneIntCounting_def {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1))
    (r : ℝ) :
    coordHyperplaneIntCounting f k r = ∫ t in (1 : ℝ)..r, coordHyperplaneCounting f k t / t := by
  rfl

/-- Representation of `coordHyperplaneIntCounting f k r` via `ValueDistribution.logCounting`
of the $k$-th coordinate of any reduced representation for $r \ge 1$. -/
theorem coordHyperplaneIntCounting_eq {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) (k : Fin (n + 1)) {r : ℝ} (hr : 1 ≤ r) :
    coordHyperplaneIntCounting f k r =
      logCounting (rep.coords k) 0 r - logCounting (rep.coords k) 0 1 := by
  rw [coordHyperplaneIntCounting_def]
  simp_rw [coordHyperplaneCounting_eq rep k]
  rw [integral_unintegratedCounting_div_eq_logCounting_sub (rep.coords k)⁻¹ zero_lt_one hr,
    logCounting_inv]

/-- Integrated counting function vanishes at radius `r = 1`. -/
@[simp]
theorem coordHyperplaneIntCounting_one {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) :
    coordHyperplaneIntCounting f k 1 = 0 := by
  rw [coordHyperplaneIntCounting_def, intervalIntegral.integral_same]

/-- Nonnegativity of `coordHyperplaneIntCounting f k r` for $r \ge 1$. -/
theorem coordHyperplaneIntCounting_nonneg {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1))
    {r : ℝ} (hr : 1 ≤ r) : 0 ≤ coordHyperplaneIntCounting f k r := by
  rw [coordHyperplaneIntCounting_def]
  exact intervalIntegral.integral_nonneg hr fun t ht ↦
    div_nonneg (coordHyperplaneCounting_nonneg f k t) (by linarith [ht.1])

/-- Monotonicity of `coordHyperplaneIntCounting f k` on $[1, \infty)$. -/
theorem coordHyperplaneIntCounting_monoOn {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) :
    MonotoneOn (coordHyperplaneIntCounting f k) (Set.Ici 1) := by
  intro r₁ hr₁ r₂ hr₂ h12
  let rep := (exists_reducedRepresentation f).some
  rw [coordHyperplaneIntCounting_eq rep k (mem_Ici.mp hr₁),
    coordHyperplaneIntCounting_eq rep k (mem_Ici.mp hr₂)]
  have hr₁_pos : r₁ ∈ Set.Ioi (0 : ℝ) := zero_lt_one.trans_le (mem_Ici.mp hr₁)
  have hr₂_pos : r₂ ∈ Set.Ioi (0 : ℝ) := zero_lt_one.trans_le (mem_Ici.mp hr₂)
  exact sub_le_sub_right (logCounting_monotoneOn hr₁_pos hr₂_pos h12) _

/-- Growth bound $N(r, H_k, f) \le n(r, H_k, f) \log r$ for $r \ge 1$. -/
theorem coordHyperplaneIntCounting_le_counting_mul_log {n : ℕ} (f : EntireCurve n)
    (k : Fin (n + 1)) {r : ℝ} (hr : 1 ≤ r) :
    coordHyperplaneIntCounting f k r ≤ coordHyperplaneCounting f k r * Real.log r := by
  let rep := (exists_reducedRepresentation f).some
  rw [coordHyperplaneIntCounting_eq rep k hr, coordHyperplaneCounting_eq rep k r]
  have hinv : logCounting (rep.coords k) 0 r - logCounting (rep.coords k) 0 1 =
      logCounting (rep.coords k)⁻¹ ⊤ r - logCounting (rep.coords k)⁻¹ ⊤ 1 := by
    rw [logCounting_inv]
  rw [hinv]
  simpa [div_one] using
    logCounting_sub_le_unintegratedCounting_mul_log_div (rep.coords k)⁻¹ zero_lt_one hr

end Counting

/-! ### 2. Hyperplane Proximity Function -/

section Proximity

/-- Hyperplane proximity function
$m(r, H_k, f) = \frac{1}{2\pi} \int_0^{2\pi} \log \sqrt{1 + \sum_{j \ne k} |f_j/f_k|^2}\, d\theta$
measuring spherical proximity of $f(r e^{i\theta})$ to the coordinate hyperplane $H_k$. -/
def coordHyperplaneProximity {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) (r : ℝ) : ℝ :=
  Real.circleAverage
    (fun w ↦ Real.log (Real.sqrt (1 +
      ∑ j : Fin n, ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2)))
    0 r

/-- Unfolding identity for `ValueDistribution.coordHyperplaneProximity`. -/
theorem coordHyperplaneProximity_def {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1)) (r : ℝ) :
    coordHyperplaneProximity f k r =
      Real.circleAverage
        (fun w ↦ Real.log (Real.sqrt (1 +
          ∑ j : Fin n, ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2)))
        0 r := by
  rfl

private lemma one_le_one_add_sum_norm_ratio_sq {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1))
    (w : ℂ) :
    1 ≤ 1 + ∑ j : Fin n,
      ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2 :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `coordHyperplaneProximity f k r` for all $r \in \mathbb{R}$. -/
theorem coordHyperplaneProximity_nonneg {n : ℕ} (f : EntireCurve n) (k : Fin (n + 1))
    (r : ℝ) : 0 ≤ coordHyperplaneProximity f k r := by
  rw [coordHyperplaneProximity_def]
  refine Real.circleAverage_nonneg_of_nonneg fun w _ ↦ ?_
  exact Real.log_nonneg (Real.one_le_sqrt.mpr (one_le_one_add_sum_norm_ratio_sq f k w))

private lemma analyticAt_coord {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) (k : Fin (n + 1)) (z : ℂ) :
    AnalyticAt ℂ (rep.coords k) z :=
  (rep.differentiable k).differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)

private lemma reducedRep_potential_eq_add_proximity {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) (k : Fin (n + 1)) {w : ℂ} (hw : rep.coords k w ≠ 0) :
    (2 : ℝ)⁻¹ * Real.log (∑ i : Fin (n + 1), ‖rep.coords i w‖ ^ 2) =
      Real.log ‖rep.coords k w‖ +
        Real.log (Real.sqrt (1 + ∑ j : Fin n,
          ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2)) := by
  have hnorm_pos : 0 < ‖rep.coords k w‖ := norm_pos_iff.mpr hw
  have hnorm_sq_ne : ‖rep.coords k w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  have hratio : ∀ j : Fin n,
      TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w) =
        rep.coords (k.succAbove j) w / rep.coords k w := fun j ↦ by
    rw [rep.eq_ofHomogeneous w, ratio_ofHomogeneous]
  have hsum :
      ∑ i : Fin (n + 1), ‖rep.coords i w‖ ^ 2 =
        ‖rep.coords k w‖ ^ 2 * (1 + ∑ j : Fin n,
          ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2) := by
    rw [Fin.sum_univ_succAbove _ k, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hratio j, norm_div, div_pow, mul_div_cancel₀ _ hnorm_sq_ne]
  have hB_pos : 0 < 1 + ∑ j : Fin n,
      ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2 :=
    zero_lt_one.trans_le (one_le_one_add_sum_norm_ratio_sq f k w)
  rw [hsum, Real.log_mul hnorm_sq_ne hB_pos.ne', Real.log_pow, Real.log_sqrt hB_pos.le]
  push_cast
  ring

private lemma reducedRep_ne_zero_codiscrete_sphere {n : ℕ} {f : EntireCurve n}
    (rep : ReducedRepresentation f) (k : Fin (n + 1))
    (hk : ∃ z₀ : ℂ, f z₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen k) (s : ℝ) :
    ∀ᶠ w in Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |s|), rep.coords k w ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hk
  rw [rep.eq_ofHomogeneous z₀, ofHomogeneous_mem_affineOpen_iff] at hz₀
  have hmero : MeromorphicOn (rep.coords k) univ := fun z _ ↦
    (analyticAt_coord rep k z).meromorphicAt
  have hord_z₀ : meromorphicOrderAt (rep.coords k) z₀ ≠ ⊤ := by
    rw [(analyticAt_coord rep k z₀).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz₀]
    exact WithTop.zero_ne_top
  have hord : ∀ z : ℂ, meromorphicOrderAt (rep.coords k) z ≠ ⊤ := fun z ↦
    (hmero.exists_meromorphicOrderAt_ne_top_iff_forall_mem isConnected_univ).mp
      ⟨z₀, mem_univ z₀, hord_z₀⟩ z (mem_univ z)
  have hmero_sphere : MeromorphicOn (rep.coords k) (Metric.sphere (0 : ℂ) |s|) :=
    fun u _ ↦ (analyticAt_coord rep k u).meromorphicAt
  exact hmero_sphere.codiscreteWithin_setOfPred_ne_zero (fun u _ ↦ hord u)

private lemma continuous_potential {n : ℕ} {f : EntireCurve n} (rep : ReducedRepresentation f) :
    Continuous (fun w : ℂ ↦ (2 : ℝ)⁻¹ * Real.log (∑ i : Fin (n + 1), ‖rep.coords i w‖ ^ 2)) := by
  have hterm : ∀ i : Fin (n + 1), Continuous (fun w : ℂ ↦ ‖rep.coords i w‖ ^ 2) := fun i ↦
    ((rep.differentiable i).continuous.norm).pow 2
  have hS_cont : Continuous (fun w : ℂ ↦ ∑ i : Fin (n + 1), ‖rep.coords i w‖ ^ 2) := by
    fun_prop
  have hS_ne : ∀ w : ℂ, ∑ i : Fin (n + 1), ‖rep.coords i w‖ ^ 2 ≠ 0 := fun w ↦ by
    obtain ⟨i, hi⟩ := rep.coprime w
    have hpos : 0 < ‖rep.coords i w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
    exact (lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun j _ ↦ sq_nonneg ‖rep.coords j w‖) (Finset.mem_univ i))).ne'
  exact continuous_const.mul (hS_cont.log hS_ne)

private lemma circleIntegrable_coordHyperplaneProximity {n : ℕ} (f : EntireCurve n)
    (k : Fin (n + 1)) (r : ℝ) :
    CircleIntegrable
      (fun w ↦ Real.log (Real.sqrt (1 +
        ∑ j : Fin n, ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2)))
      0 r := by
  by_cases hk : ∃ z₀ : ℂ, f z₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen k
  · let rep := (exists_reducedRepresentation f).some
    let u : ℂ → ℝ := fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ i : Fin (n + 1), ‖rep.coords i w‖ ^ 2)
    let l : ℂ → ℝ := fun w ↦ Real.log ‖rep.coords k w‖
    have hu_int : CircleIntegrable u 0 r :=
      (continuous_potential rep).continuousOn.circleIntegrable'
    have hl_mero : MeromorphicOn (rep.coords k) (Metric.sphere (0 : ℂ) |r|) := fun z _ ↦
      (analyticAt_coord rep k z).meromorphicAt
    have hl_int : CircleIntegrable l 0 r := hl_mero.circleIntegrable_log_norm
    have hev :
        (fun w ↦ u w - l w) =ᶠ[Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |r|)]
          fun w ↦ Real.log (Real.sqrt (1 + ∑ j : Fin n,
            ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2)) := by
      filter_upwards [reducedRep_ne_zero_codiscrete_sphere rep k hk r] with w hw
      have h := reducedRep_potential_eq_add_proximity rep k hw
      dsimp only [u, l]
      linarith
    exact (hu_int.sub hl_int).congr_codiscreteWithin hev
  · push Not at hk
    have hzero :
        (fun w ↦ Real.log (Real.sqrt (1 + ∑ j : Fin n,
          ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2))) =
          fun _ ↦ (0 : ℝ) := by
      funext w
      have hr0 : ∀ j : Fin n,
          TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w) = 0 := fun j ↦ by
        obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n (f w)
        have hvk : v.val k = 0 := by
          by_contra hne
          exact hk w (hv ▸ (mk_mem_affineOpen_iff k v).mpr hne)
        rw [← hv, ratio_mk, hvk, div_zero]
      simp [hr0]
    rw [hzero]
    exact circleIntegrable_const 0 0 r

/-- Uniform proximity upper bound `m(r, H_k, f) ≤ log √(n + 1)` when all affine coordinate ratios
`f_j / f_k` have modulus at most `1` on the circle `|w| = |r|`. -/
theorem coordHyperplaneProximity_le_log_sqrt_of_ratio_le_one {n : ℕ} (f : EntireCurve n)
    (k : Fin (n + 1)) (r : ℝ)
    (hM : ∀ w ∈ Metric.sphere (0 : ℂ) |r|, ∀ j : Fin n,
      ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ≤ 1) :
    coordHyperplaneProximity f k r ≤ Real.log (Real.sqrt ((n : ℝ) + 1)) := by
  rw [coordHyperplaneProximity_def]
  refine Real.circleAverage_mono_on_of_le_circle (circleIntegrable_coordHyperplaneProximity f k r)
    fun w hw ↦ ?_
  have hsum :
      1 + ∑ j : Fin n, ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2 ≤
        (n : ℝ) + 1 := by
    have hsum_j :
        ∑ j : Fin n, ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2 ≤
          (n : ℝ) := by
      calc
        ∑ j : Fin n, ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2
            ≤ ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ by
                have h1 :
                    ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2 ≤
                      (1 : ℝ) ^ 2 := by
                  have hnorm := norm_nonneg (ratio k (k.succAbove j) (f w))
                  exact sq_le_sq' (by linarith) (hM w hw j)
                simpa using h1
        _ = (n : ℝ) := by simp
    linarith
  have hsqrt_pos :
      0 < Real.sqrt (1 + ∑ j : Fin n,
        ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_one_add_sum_norm_ratio_sq f k w))
  exact Real.log_le_log hsqrt_pos (Real.sqrt_le_sqrt hsum)

/-- Uniform proximity upper bound `m(r, H_k, f) ≤ √(n + 1)` when all affine coordinate ratios
`f_j / f_k` have modulus at most `1` on `|w| = |r|`. -/
theorem coordHyperplaneProximity_le_sqrt_of_ratio_le_one {n : ℕ} (f : EntireCurve n)
    (k : Fin (n + 1)) (r : ℝ)
    (hM : ∀ w ∈ Metric.sphere (0 : ℂ) |r|, ∀ j : Fin n,
      ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ≤ 1) :
    coordHyperplaneProximity f k r ≤ Real.sqrt ((n : ℝ) + 1) := by
  have hlog := coordHyperplaneProximity_le_log_sqrt_of_ratio_le_one f k r hM
  have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  linarith [Real.log_le_sub_one_of_pos hpos]

end Proximity

/-! ### 3. Coordinate Hyperplane First Main Theorem -/

section FirstMainTheorem

private lemma circleAverage_potential_eq_circleAverage_log_add_proximity {n : ℕ}
    {f : EntireCurve n} (rep : ReducedRepresentation f) (k : Fin (n + 1))
    (hk : ∃ z₀ : ℂ, f z₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen k)
    {s : ℝ} (hs : s ≠ 0) :
    Real.circleAverage
      (fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ i : Fin (n + 1), ‖rep.coords i w‖ ^ 2)) 0 s =
        Real.circleAverage (fun w ↦ Real.log ‖rep.coords k w‖) 0 s +
          coordHyperplaneProximity f k s := by
  let l : ℂ → ℝ := fun w ↦ Real.log ‖rep.coords k w‖
  let p : ℂ → ℝ := fun w ↦ Real.log (Real.sqrt (1 +
    ∑ j : Fin n, ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) (f w)‖ ^ 2))
  have hl_int : CircleIntegrable l 0 s :=
    MeromorphicOn.circleIntegrable_log_norm (fun z _ ↦ (analyticAt_coord rep k z).meromorphicAt)
  have hp_int : CircleIntegrable p 0 s := circleIntegrable_coordHyperplaneProximity f k s
  have hev :
      (fun w ↦ (2 : ℝ)⁻¹ * Real.log (∑ i : Fin (n + 1), ‖rep.coords i w‖ ^ 2))
        =ᶠ[Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |s|)] fun w ↦ l w + p w := by
    filter_upwards [reducedRep_ne_zero_codiscrete_sphere rep k hk s] with w hw
    exact reducedRep_potential_eq_add_proximity rep k hw
  rw [Real.circleAverage_congr_codiscreteWithin hev hs,
    Real.circleAverage_fun_add hl_int hp_int, coordHyperplaneProximity_def]

private lemma logCounting_top_eq_zero_of_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (r : ℝ) : logCounting g ⊤ r = 0 := by
  have han : AnalyticOnNhd ℂ g univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hnonneg : 0 ≤ MeromorphicOn.divisor g univ :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg han
  have hneg : (MeromorphicOn.divisor g univ)⁻ = 0 := by
    ext z
    rw [Function.locallyFinsuppWithin.negPart_apply, negPart_eq_zero.mpr (hnonneg z)]
    rfl
  rw [logCounting_top, hneg, map_zero, Pi.zero_apply]

/-- **Coordinate Hyperplane First Main Theorem**: for any entire holomorphic curve
$f : \mathbb{C} \to \mathbb{CP}^n$ whose image is not contained in the coordinate hyperplane
$H_k = \{Z_k = 0\}$, and for every $r \ge 1$,
$T(r, f) = m(r, H_k, f) + N(r, H_k, f) - m(1, H_k, f)$. -/
theorem shimizuAhlforsChar_eq_coordHyperplaneProximity_add_counting_sub {n : ℕ}
    (f : EntireCurve n) (k : Fin (n + 1))
    (hk : ∃ z₀ : ℂ, f z₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen k)
    {r : ℝ} (hr : 1 ≤ r) :
    shimizuAhlforsChar f r =
      coordHyperplaneProximity f k r + coordHyperplaneIntCounting f k r -
        coordHyperplaneProximity f k 1 := by
  let rep := (exists_reducedRepresentation f).some
  have hr_ne : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hmero : Meromorphic (rep.coords k) := fun z ↦
    (analyticAt_coord rep k z).meromorphicAt
  have hjensen : ∀ s : ℝ, s ≠ 0 →
      Real.circleAverage (fun w ↦ Real.log ‖rep.coords k w‖) 0 s =
        logCounting (rep.coords k) 0 s +
          Real.log ‖meromorphicTrailingCoeffAt (rep.coords k) 0‖ := fun s hs ↦ by
    have h1 := ValueDistribution.logCounting_zero_sub_logCounting_top_eq_circleAverage_sub_const
      hmero hs
    simp only [Pi.sub_apply, logCounting_top_eq_zero_of_differentiable (rep.differentiable k),
      sub_zero] at h1
    linarith
  rw [shimizuAhlforsChar_eq_circleAverage_sub rep hr,
    circleAverage_potential_eq_circleAverage_log_add_proximity rep k hk hr_ne,
    circleAverage_potential_eq_circleAverage_log_add_proximity rep k hk one_ne_zero,
    hjensen r hr_ne, hjensen 1 one_ne_zero, coordHyperplaneIntCounting_eq rep k hr]
  ring

/-- **Coordinate Hyperplane First Main Inequality**: for any entire holomorphic curve
$f : \mathbb{C} \to \mathbb{CP}^n$ not lying identically in $H_k = \{Z_k = 0\}$ and $r \ge 1$,
$T(r, f) \le m(r, H_k, f) + N(r, H_k, f)$. -/
theorem shimizuAhlforsChar_le_coordHyperplaneProximity_add_counting {n : ℕ}
    (f : EntireCurve n) (k : Fin (n + 1))
    (hk : ∃ z₀ : ℂ, f z₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen k)
    {r : ℝ} (hr : 1 ≤ r) :
    shimizuAhlforsChar f r ≤
      coordHyperplaneProximity f k r + coordHyperplaneIntCounting f k r := by
  rw [shimizuAhlforsChar_eq_coordHyperplaneProximity_add_counting_sub f k hk hr]
  linarith [coordHyperplaneProximity_nonneg f k 1]

end FirstMainTheorem

/-! ### 4. Base and Sharpness Benchmarks -/

section Benchmarks

/-- Base benchmark: every constant projective curve has zero intersection multiplicity with every
coordinate hyperplane everywhere on $\mathbb{C}$. -/
@[simp]
theorem coordHyperplaneZeroMult_const {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n)
    (k : Fin (n + 1)) (z : ℂ) :
    coordHyperplaneZeroMult (EntireCurve.const p) k z = 0 := by
  obtain ⟨l, hl⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p
  let c : Fin (n + 1) → ℂ :=
    Fin.insertNth (α := fun _ ↦ ℂ) l 1 (fun j ↦ ratio l (l.succAbove j) p)
  have hcop : ∃ j, c j ≠ 0 := ⟨l, by simp [c]⟩
  let rep : ReducedRepresentation (EntireCurve.const p) :=
    { coords := fun j _ ↦ c j
      differentiable := fun _ ↦ differentiable_const _
      coprime := fun _ ↦ hcop
      eq_ofHomogeneous := fun _ ↦ by
        rw [EntireCurve.const_apply]
        have hp : ofHomogeneous c hcop = p := by
          rw [← affineParam_ratio l hl]
          exact ofHomogeneous_insertNth_one l _
        exact hp.symm }
  rw [coordHyperplaneZeroMult_eq rep k z]
  change zeroMultiplicity (fun _ : ℂ ↦ c k) z = 0
  exact zeroMultiplicity_const (c k) z

/-- Base benchmark: every constant projective curve has zero unintegrated counting function
relative to every coordinate hyperplane. -/
@[simp]
theorem coordHyperplaneCounting_const {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n)
    (k : Fin (n + 1)) (r : ℝ) :
    coordHyperplaneCounting (EntireCurve.const p) k r = 0 := by
  rw [coordHyperplaneCounting_def, unintegratedCounting_def]
  simp only [poleMultiplicity_inv_eq_zeroMultiplicity, ← coordHyperplaneZeroMult_def,
    coordHyperplaneZeroMult_const]
  simp

/-- Base benchmark: every constant projective curve has zero integrated counting function
relative to every coordinate hyperplane. -/
@[simp]
theorem coordHyperplaneIntCounting_const {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n)
    (k : Fin (n + 1)) (r : ℝ) :
    coordHyperplaneIntCounting (EntireCurve.const p) k r = 0 := by
  rw [coordHyperplaneIntCounting_def]
  simp

/-- Base benchmark: the hyperplane proximity function of a constant curve `EntireCurve.const p`
equals the constant $\log\sqrt{1 + \sum_{j \ne k} |(p_j/p_k)|^2}$ independent of $r$. -/
@[simp]
theorem coordHyperplaneProximity_const {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n)
    (k : Fin (n + 1)) (r : ℝ) :
    coordHyperplaneProximity (EntireCurve.const p) k r =
      Real.log (Real.sqrt (1 + ∑ j : Fin n,
        ‖TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j) p‖ ^ 2)) := by
  rw [coordHyperplaneProximity_def]
  simp only [EntireCurve.const_apply]
  exact Real.circleAverage_const _ 0 r

/-- Vanishing proximity benchmark at the $k$-th standard affine origin
`affineParam k 0 = [0 : ... : 1 : ... : 0]`. -/
theorem coordHyperplaneProximity_const_affineOrigin {n : ℕ} (k : Fin (n + 1)) (r : ℝ) :
    coordHyperplaneProximity
      (EntireCurve.const (TauCeti.ComplexProjectiveSpace.affineParam k 0)) k r = 0 := by
  simp

/-- Separation benchmark on $\mathbb{CP}^1$: the curve $z \mapsto [1 : z]$ has zero
intersection multiplicity with $H_0 = \{Z_0 = 0\}$ everywhere on $\mathbb{C}$. -/
@[simp]
theorem coordHyperplaneZeroMult_projLineId_zero (z : ℂ) :
    coordHyperplaneZeroMult EntireCurve.projLineId 0 z = 0 := by
  rw [coordHyperplaneZeroMult_eq ReducedRepresentation.projLineId 0 z]
  change zeroMultiplicity (fun _ : ℂ ↦ (1 : ℂ)) z = 0
  exact zeroMultiplicity_const 1 z

/-- Separation benchmark on $\mathbb{CP}^1$: the curve $z \mapsto [1 : z]$ intersects
$H_1 = \{Z_1 = 0\}$ with multiplicity $1$ at $z = 0$. -/
@[simp]
theorem coordHyperplaneZeroMult_projLineId_one_at_zero :
    coordHyperplaneZeroMult EntireCurve.projLineId 1 0 = 1 := by
  rw [coordHyperplaneZeroMult_eq ReducedRepresentation.projLineId 1 0]
  change zeroMultiplicity (id : ℂ → ℂ) 0 = 1
  rw [zeroMultiplicity_def]
  have hmero : MeromorphicOn (id : ℂ → ℂ) univ := fun z _ ↦ analyticAt_id.meromorphicAt
  rw [hmero.divisor_apply (mem_univ 0), meromorphicOrderAt_id]
  simp

end Benchmarks

end ValueDistribution
