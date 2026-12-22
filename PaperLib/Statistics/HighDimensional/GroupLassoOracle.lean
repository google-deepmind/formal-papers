/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hilbert-Block Group Lasso Duality, Proximal Soft-Thresholding, and RSC Oracle Bounds

This module develops the variational, algorithmic, and non-asymptotic statistical estimation theory
of weighted Hilbert-block group-lasso regularized M-estimators under standard Lean axioms. All
deterministic definitions and recovery bounds are stated universe-polymorphically over an arbitrary
group index type `G` and real inner-product blocks `E : G → Type*`, enabling direct instantiation
both on Euclidean vector blocks `EuclideanSpace ℝ (Fin (d g))` and on matrix blocks
`Matrix (R g) (C g) ℝ` equipped with the Frobenius inner product.

## Main definitions

* `Optimization.groupLassoNormOn`: weighted Hilbert-block group-lasso functional
  restricted to a finite subset of groups `S : Finset G`.
* `Optimization.groupLassoNorm`: full weighted Hilbert-block group-lasso norm over a
  finite group index type `G`.
* `Optimization.groupLassoDualNorm`: dual weighted block-supremum norm
  `max_{g ∈ G} (‖z g‖ / w g)`.
* `Optimization.groupCompatibility`: active-set subspace compatibility constant
  `√(∑ g ∈ S, w g ^ 2)`.
* `Optimization.weightedBlockSoftThreshold`: closed-form Hilbert-block soft-thresholding
  proximal operator `max (1 - τ / ‖v‖) 0 • v`.

## Main results

* `Optimization.convexOn_groupLassoNorm`,
  `Optimization.groupLassoNorm_decomposable`,
  `Optimization.groupLassoNorm_add_ge_sub`,
  `Optimization.groupLassoDualNorm_le_iff`,
  `Optimization.abs_sum_inner_le_groupLassoDualNorm_mul`,
  `Optimization.groupLassoNormOn_le_groupCompatibility_mul`: convexity, decomposability,
  reverse-triangle lower bound, generalized Hölder duality, scaling laws, and subspace
  compatibility.
* `Optimization.mm_descent_of_quadratic_majorant`,
  `Optimization.norm_weightedBlockSoftThreshold`,
  `Optimization.isMinOn_weightedBlockSoftThreshold`,
  `Optimization.isMinOn_groupLasso_prox`: monotone descent of majorize–minimization
  proximal steps and global optimality of closed-form Hilbert-block soft-thresholding.
* `Optimization.groupLasso_cone_bound`,
  `PaperLib.Optimization.groupLasso_rsc_norm_sub_le_of_bregman_rsc`,
  `Optimization.groupLasso_rsc_norm_sub_le`,
  `Optimization.groupLasso_rsc_norm_sub_le_of_convexOn`: compatibility-cone localization
  and localized Restricted Strong Convexity (RSC) estimation error bounds.
* `ProbabilityTheory.measureReal_exists_norm_ge_of_isSubgaussianVec`,
  `ProbabilityTheory.probReal_groupLassoDualNorm_le_ge_of_isSubgaussianVec`:
  high-probability group-lasso dual-norm concentration for sub-Gaussian Euclidean group score
  vectors via metric `(1 / 3)`-net covering and finite union bounds.
* `Optimization.exists_fin2_groupLasso_rsc_recovery`,
  `Optimization.exists_cone_bound_failure_of_dualNorm_gt`,
  `ProbabilityTheory.exists_fin2_subgaussian_groupScore_concentration`: non-vacuity and
  dual-threshold sharpness benchmarks on two-group two-dimensional Euclidean block spaces.

## References

* M. Yuan and Y. Lin (2006), *Model selection and estimation in regression with grouped variables*,
  J. R. Stat. Soc. Ser. B Stat. Methodol. **68**(1), 49–67,
  doi:10.1111/j.1467-9868.2005.00532.x.
* K. Lounici, M. Pontil, S. van de Geer, and A. B. Tsybakov (2011), *Oracle inequalities and
  optimal inference under group sparsity*, Ann. Statist. **39**(4), 2164–2204,
  doi:10.1214/11-AOS896.
* P. Bühlmann and S. van de Geer (2011), *Statistics for High-Dimensional Data*, Springer, Berlin,
  doi:10.1007/978-3-642-20192-9.
* S. N. Negahban, P. Ravikumar, M. J. Wainwright, and B. Yu (2012), *A unified framework for
  high-dimensional analysis of M-estimators with decomposable regularizers*, Statist. Sci.
  **27**(4), 538–557, doi:10.1214/12-STS400.
* T. Hastie, R. Tibshirani, and M. J. Wainwright (2015), *Statistical Learning with Sparsity*,
  Chapman and Hall/CRC, doi:10.1201/b18401.
* M. J. Wainwright (2019), *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, Chapter 9, doi:10.1017/9781108627771.
* Hongru Zhao, Aaron J. Molstad, Adam J. Rothman, *Subspace decompositions for association
  structure learning in multivariate categorical response regression*, arXiv:2410.04356 (2024)
  (source licensed under CC BY 4.0).

## Tags

group lasso, decomposable regularizer, block soft-thresholding, restricted strong convexity,
oracle inequality, sub-Gaussian concentration
-/

public section

open MeasureTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Weighted Hilbert-Block Group-Lasso Norm, Dual Norm, and Compatibility -/

section GroupLassoNormOn

variable {G : Type*} {E : G → Type*} [∀ g, SeminormedAddCommGroup (E g)]

namespace Optimization

/-- Weighted Hilbert-block group-lasso functional $\Omega_S(x) = \sum_{g \in S} w_g \|x_g\|$
restricted to a finite subset of groups `S : Finset G`. -/
@[expose] def groupLassoNormOn (S : Finset G) (w : G → ℝ) (x : ∀ g, E g) : ℝ :=
  ∑ g ∈ S, w g * ‖x g‖

/-- Definitional expansion of `Optimization.groupLassoNormOn`. -/
theorem groupLassoNormOn_def (S : Finset G) (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNormOn S w x = ∑ g ∈ S, w g * ‖x g‖ := by rfl

@[simp, grind =] theorem groupLassoNormOn_empty (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNormOn ∅ w x = 0 := by
  simp [groupLassoNormOn_def]

@[simp, grind =] theorem groupLassoNormOn_zero (S : Finset G) (w : G → ℝ) :
    groupLassoNormOn S w (0 : ∀ g, E g) = 0 := by
  simp [groupLassoNormOn_def]

@[simp, grind =] theorem groupLassoNormOn_neg (S : Finset G) (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNormOn S w (-x) = groupLassoNormOn S w x := by
  simp [groupLassoNormOn_def]

@[simp, grind =] theorem groupLassoNormOn_smul [∀ g, NormedSpace ℝ (E g)]
    (S : Finset G) (w : G → ℝ) (c : ℝ) (x : ∀ g, E g) :
    groupLassoNormOn S w (c • x) = |c| * groupLassoNormOn S w x := by
  simp only [groupLassoNormOn_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `Optimization.groupLassoNormOn` under nonnegative weights on `S`. -/
theorem groupLassoNormOn_nonneg {S : Finset G} {w : G → ℝ} (hw : ∀ g ∈ S, 0 ≤ w g)
    (x : ∀ g, E g) : 0 ≤ groupLassoNormOn S w x :=
  Finset.sum_nonneg fun g hg ↦ mul_nonneg (hw g hg) (norm_nonneg (x g))

/-- Subadditivity of `Optimization.groupLassoNormOn` under nonnegative weights on `S`. -/
theorem groupLassoNormOn_add_le {S : Finset G} {w : G → ℝ} (hw : ∀ g ∈ S, 0 ≤ w g)
    (x y : ∀ g, E g) :
    groupLassoNormOn S w (x + y) ≤ groupLassoNormOn S w x + groupLassoNormOn S w y := by
  simp only [groupLassoNormOn_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g hg ↦
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw g hg)).trans_eq (mul_add _ _ _)

private lemma ray_comb [∀ g, NormedSpace ℝ (E g)] (xStar delta : ∀ g, E g) (t : ℝ) :
    xStar + t • delta = (1 - t) • xStar + t • (xStar + delta) := by
  ext g
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, sub_smul, one_smul, smul_add]
  abel

end Optimization

section

open Optimization

namespace PaperLib.Optimization

@[simp, grind =] theorem groupLassoNormOn_singleton (g : G) (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNormOn {g} w x = w g * ‖x g‖ := by
  simp [groupLassoNormOn_def]

/-- Monotonicity of `Optimization.groupLassoNormOn` in the active group subset under
nonnegative weights on the larger subset. -/
@[gcongr]
theorem groupLassoNormOn_mono {S T : Finset G} (hST : S ⊆ T) {w : G → ℝ}
    (hw : ∀ g ∈ T, 0 ≤ w g) (x : ∀ g, E g) :
    groupLassoNormOn S w x ≤ groupLassoNormOn T w x :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun g hg _ ↦ mul_nonneg (hw g hg) (norm_nonneg (x g))

/-- Linear scaling of `Optimization.groupLassoNormOn` under uniform weight scaling. -/
theorem groupLassoNormOn_const_mul_weights (S : Finset G) (c : ℝ) (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNormOn S (fun g ↦ c * w g) x = c * groupLassoNormOn S w x := by
  simp only [groupLassoNormOn_def, mul_assoc, Finset.mul_sum]

end PaperLib.Optimization

end

end GroupLassoNormOn

section GroupLassoNorm

variable {G : Type*} [Fintype G] {E : G → Type*} [∀ g, SeminormedAddCommGroup (E g)]

namespace Optimization

/-- Full weighted Hilbert-block group-lasso norm $\Omega(x) = \sum_{g \in G} w_g \|x_g\|$ over a
finite group index type `G`. -/
@[expose] def groupLassoNorm (w : G → ℝ) (x : ∀ g, E g) : ℝ :=
  groupLassoNormOn Finset.univ w x

/-- Definitional sum expansion of `Optimization.groupLassoNorm`. -/
theorem groupLassoNorm_def (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNorm w x = ∑ g : G, w g * ‖x g‖ := by rfl

/-- `Optimization.groupLassoNorm` coincides with `Optimization.groupLassoNormOn`
on `Finset.univ`. -/
theorem groupLassoNorm_eq_groupLassoNormOn_univ (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNorm w x = groupLassoNormOn Finset.univ w x := by rfl

@[simp, grind =] theorem groupLassoNorm_zero (w : G → ℝ) :
    groupLassoNorm w (0 : ∀ g, E g) = 0 := groupLassoNormOn_zero Finset.univ w

@[simp, grind =] theorem groupLassoNorm_neg (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNorm w (-x) = groupLassoNorm w x := groupLassoNormOn_neg Finset.univ w x

@[simp, grind =] theorem groupLassoNorm_smul [∀ g, NormedSpace ℝ (E g)]
    (w : G → ℝ) (c : ℝ) (x : ∀ g, E g) :
    groupLassoNorm w (c • x) = |c| * groupLassoNorm w x :=
  groupLassoNormOn_smul Finset.univ w c x

/-- Nonnegativity of `Optimization.groupLassoNorm` under nonnegative weights. -/
theorem groupLassoNorm_nonneg {w : G → ℝ} (hw : ∀ g, 0 ≤ w g) (x : ∀ g, E g) :
    0 ≤ groupLassoNorm w x := groupLassoNormOn_nonneg (fun g _ ↦ hw g) x

/-- Subadditivity of `Optimization.groupLassoNorm` under nonnegative weights. -/
theorem groupLassoNorm_add_le {w : G → ℝ} (hw : ∀ g, 0 ≤ w g) (x y : ∀ g, E g) :
    groupLassoNorm w (x + y) ≤ groupLassoNorm w x + groupLassoNorm w y :=
  groupLassoNormOn_add_le (fun g _ ↦ hw g) x y

/-- Convexity of `Optimization.groupLassoNorm` on the full block space under nonnegative
weights. -/
theorem convexOn_groupLassoNorm [∀ g, NormedSpace ℝ (E g)] {w : G → ℝ} (hw : ∀ g, 0 ≤ w g) :
    ConvexOn ℝ Set.univ (groupLassoNorm (E := E) w) := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
  (groupLassoNorm_add_le hw (a • x) (b • y)).trans_eq <| by
    simp only [groupLassoNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]⟩

private lemma groupLassoNorm_ray_le [∀ g, NormedSpace ℝ (E g)] {w : G → ℝ} (hw : ∀ g, 0 ≤ w g)
    (xStar delta : ∀ g, E g) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    groupLassoNorm w (xStar + t • delta) ≤
      (1 - t) * groupLassoNorm w xStar + t * groupLassoNorm w (xStar + delta) := by
  rw [ray_comb]
  exact (groupLassoNorm_add_le hw _ _).trans_eq <| by
    rw [groupLassoNorm_smul, groupLassoNorm_smul, abs_of_nonneg (sub_nonneg.mpr ht1),
      abs_of_nonneg ht0]

/-- Linear scaling of `Optimization.groupLassoNorm` with respect to uniform weight
scaling. -/
theorem groupLassoNorm_const_mul_weights (c : ℝ) (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNorm (fun g ↦ c * w g) x = c * groupLassoNorm w x :=
  PaperLib.Optimization.groupLassoNormOn_const_mul_weights Finset.univ c w x

/-- Exact active/complement decomposability $\Omega(x) = \Omega_S(x) + \Omega_{S^c}(x)$ across any
group subset `S : Finset G`. -/
theorem groupLassoNorm_decomposable [DecidableEq G] (S : Finset G) (w : G → ℝ) (x : ∀ g, E g) :
    groupLassoNorm w x = groupLassoNormOn S w x + groupLassoNormOn Sᶜ w x := by
  simp only [groupLassoNorm_def, groupLassoNormOn_def]
  exact (Finset.sum_add_sum_compl S fun g ↦ w g * ‖x g‖).symm

/-- Reverse-triangle decomposability lower bound: when `xStar` is supported on `S`
(`∀ g ∉ S, xStar g = 0`) and `w ≥ 0`, every perturbation `delta` satisfies
$\Omega(x^* + \Delta) \ge \Omega(x^*) - \Omega_S(\Delta) + \Omega_{S^c}(\Delta)$. -/
theorem groupLassoNorm_add_ge_sub [DecidableEq G] {S : Finset G} {w : G → ℝ}
    (hw : ∀ g, 0 ≤ w g) {xStar : ∀ g, E g} (hsupp : ∀ g ∉ S, xStar g = 0) (delta : ∀ g, E g) :
    groupLassoNorm w xStar - groupLassoNormOn S w delta + groupLassoNormOn Sᶜ w delta ≤
      groupLassoNorm w (xStar + delta) := by
  rw [groupLassoNorm_decomposable S w (xStar + delta)]
  have hcompl0 : groupLassoNormOn Sᶜ w xStar = 0 :=
    Finset.sum_eq_zero fun g hg ↦ by rw [hsupp g (Finset.mem_compl.mp hg), norm_zero, mul_zero]
  have hcompl_add : groupLassoNormOn Sᶜ w (xStar + delta) = groupLassoNormOn Sᶜ w delta :=
    Finset.sum_congr rfl fun g hg ↦ by
      rw [Pi.add_apply, hsupp g (Finset.mem_compl.mp hg), zero_add]
  have hxStar_eq : groupLassoNorm w xStar = groupLassoNormOn S w xStar := by
    rw [groupLassoNorm_decomposable S w xStar, hcompl0, add_zero]
  have htri := groupLassoNormOn_add_le (S := S) (fun g _ ↦ hw g) (xStar + delta) (-delta)
  rw [groupLassoNormOn_neg, show (xStar + delta) + -delta = xStar by ext g; simp] at htri
  linarith

end Optimization

section

open Optimization

namespace PaperLib.Optimization

/-- Any restricted group-lasso functional is bounded above by the full group-lasso norm under
nonnegative weights. -/
theorem groupLassoNormOn_le_groupLassoNorm (S : Finset G) {w : G → ℝ} (hw : ∀ g, 0 ≤ w g)
    (x : ∀ g, E g) : groupLassoNormOn S w x ≤ groupLassoNorm w x :=
  groupLassoNormOn_mono (Finset.subset_univ S) (fun g _ ↦ hw g) x

end PaperLib.Optimization

end

end GroupLassoNorm

namespace Optimization

/-- Definiteness of `Optimization.groupLassoNorm` on normed blocks under strictly positive
weights. -/
theorem groupLassoNorm_eq_zero_iff {G : Type*} [Fintype G] {E : G → Type*}
    [∀ g, NormedAddCommGroup (E g)] {w : G → ℝ} (hw : ∀ g, 0 < w g) (x : ∀ g, E g) :
    groupLassoNorm w x = 0 ↔ x = 0 := by
  rw [groupLassoNorm_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun g _ ↦ mul_nonneg (hw g).le (norm_nonneg (x g)))]
  exact ⟨fun h ↦ funext fun g ↦
    norm_eq_zero.mp ((mul_eq_zero.mp (h g (Finset.mem_univ g))).resolve_left (hw g).ne'),
    fun hx ↦ by simp [hx]⟩

end Optimization

section GroupLassoDualNorm

variable {G : Type*} [Fintype G] [Nonempty G] {E : G → Type*} [∀ g, SeminormedAddCommGroup (E g)]

namespace Optimization

/-- Dual Hilbert-block group-lasso norm $\Omega^*(z) = \max_{g \in G} (\|z_g\| / w_g)$ over a
nonempty finite group index type `G`. -/
@[expose] noncomputable def groupLassoDualNorm (w : G → ℝ) (z : ∀ g, E g) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun g ↦ ‖z g‖ / w g

/-- Definitional expansion of `Optimization.groupLassoDualNorm`. -/
theorem groupLassoDualNorm_def (w : G → ℝ) (z : ∀ g, E g) :
    groupLassoDualNorm w z = Finset.univ.sup' Finset.univ_nonempty fun g ↦ ‖z g‖ / w g := by rfl

@[simp, grind =] theorem groupLassoDualNorm_zero (w : G → ℝ) :
    groupLassoDualNorm w (0 : ∀ g, E g) = 0 := by
  simp [groupLassoDualNorm_def]

@[simp, grind =] theorem groupLassoDualNorm_neg (w : G → ℝ) (z : ∀ g, E g) :
    groupLassoDualNorm w (-z) = groupLassoDualNorm w z := by
  simp [groupLassoDualNorm_def]

/-- Each weighted block ratio $\|z_g\| / w_g$ is bounded above by `groupLassoDualNorm w z`. -/
theorem div_le_groupLassoDualNorm (w : G → ℝ) (z : ∀ g, E g) (g : G) :
    ‖z g‖ / w g ≤ groupLassoDualNorm w z :=
  Finset.le_sup' (fun g' ↦ ‖z g'‖ / w g') (Finset.mem_univ g)

/-- Nonnegativity of `Optimization.groupLassoDualNorm` under nonnegative weights. -/
theorem groupLassoDualNorm_nonneg {w : G → ℝ} (hw : ∀ g, 0 ≤ w g) (z : ∀ g, E g) :
    0 ≤ groupLassoDualNorm w z :=
  let ⟨g₀⟩ := ‹Nonempty G›
  (div_nonneg (norm_nonneg (z g₀)) (hw g₀)).trans (div_le_groupLassoDualNorm w z g₀)

/-- Upper-bound characterization of `Optimization.groupLassoDualNorm` under positive
weights: $\Omega^*(z) \le t \iff \forall g,\, \|z_g\| \le t w_g$. -/
theorem groupLassoDualNorm_le_iff {w : G → ℝ} (hw : ∀ g, 0 < w g) {z : ∀ g, E g} {t : ℝ} :
    groupLassoDualNorm w z ≤ t ↔ ∀ g, ‖z g‖ ≤ t * w g := by
  simp only [groupLassoDualNorm_def, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun g ↦ div_le_iff₀ (hw g)

/-- Inverse homogeneity of `Optimization.groupLassoDualNorm` under positive weight
scaling. -/
theorem groupLassoDualNorm_const_mul_weights {c : ℝ} (hc : 0 < c) (w : G → ℝ) (z : ∀ g, E g) :
    groupLassoDualNorm (fun g ↦ c * w g) z = c⁻¹ * groupLassoDualNorm w z := by
  refine le_antisymm ?_ ?_
  · rw [groupLassoDualNorm_def, Finset.sup'_le_iff]
    intro g _
    have hterm : ‖z g‖ / (c * w g) = c⁻¹ * (‖z g‖ / w g) := by
      rw [div_mul_eq_div_div_swap, inv_eq_one_div]
      ring
    exact hterm ▸ mul_le_mul_of_nonneg_left (div_le_groupLassoDualNorm w z g) (inv_nonneg.mpr hc.le)
  · have hmul : groupLassoDualNorm w z ≤ c * groupLassoDualNorm (fun g ↦ c * w g) z := by
      rw [groupLassoDualNorm_def, Finset.sup'_le_iff]
      intro g _
      have hterm : ‖z g‖ / w g = c * (‖z g‖ / (c * w g)) := by field_simp [hc.ne']
      exact hterm ▸ mul_le_mul_of_nonneg_left (div_le_groupLassoDualNorm (fun g' ↦ c * w g') z g)
        hc.le
    exact (mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc.le)).trans_eq
      (inv_mul_cancel_left₀ hc.ne' _)

/-- Generalized Hölder inequality between block inner products and weighted group-lasso / dual
norms: for positive weights $w_g > 0$,
$\left|\sum_{g \in G} \langle z_g, d_g \rangle\right| \le \Omega^*(z)\,\Omega(d)$. -/
theorem abs_sum_inner_le_groupLassoDualNorm_mul [∀ g, InnerProductSpace ℝ (E g)]
    {w : G → ℝ} (hw : ∀ g, 0 < w g) (z d : ∀ g, E g) :
    |∑ g : G, inner ℝ (z g) (d g)| ≤ groupLassoDualNorm w z * groupLassoNorm w d := by
  calc |∑ g : G, inner ℝ (z g) (d g)|
      ≤ ∑ g : G, |inner ℝ (z g) (d g)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : G, (‖z g‖ / w g) * (w g * ‖d g‖) := Finset.sum_le_sum fun g _ ↦
        (show (‖z g‖ / w g) * (w g * ‖d g‖) = ‖z g‖ * ‖d g‖ by field_simp [(hw g).ne']).symm ▸
          abs_real_inner_le_norm (z g) (d g)
    _ ≤ ∑ g : G, groupLassoDualNorm w z * (w g * ‖d g‖) := Finset.sum_le_sum fun g _ ↦
        mul_le_mul_of_nonneg_right (div_le_groupLassoDualNorm w z g)
          (mul_nonneg (hw g).le (norm_nonneg (d g)))
    _ = groupLassoDualNorm w z * groupLassoNorm w d := by
        rw [← Finset.mul_sum, groupLassoNorm_def]

end Optimization

section

open Optimization

namespace PaperLib.Optimization

@[simp, grind =] theorem groupLassoDualNorm_smul [∀ g, NormedSpace ℝ (E g)]
    (w : G → ℝ) (c : ℝ) (z : ∀ g, E g) :
    groupLassoDualNorm w (c • z) = |c| * groupLassoDualNorm w z := by
  refine le_antisymm ?_ ?_
  · rw [groupLassoDualNorm_def, Finset.sup'_le_iff]
    intro g _
    have hterm : ‖(c • z) g‖ / w g = |c| * (‖z g‖ / w g) := by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact hterm ▸ mul_le_mul_of_nonneg_left (div_le_groupLassoDualNorm w z g) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hmul : groupLassoDualNorm w z ≤ |c|⁻¹ * groupLassoDualNorm w (c • z) := by
        rw [groupLassoDualNorm_def, Finset.sup'_le_iff]
        intro g _
        have hterm : ‖z g‖ / w g = |c|⁻¹ * (‖(c • z) g‖ / w g) := by
          rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_div_assoc,
            inv_mul_cancel_left₀ (abs_ne_zero.mpr hc)]
        exact hterm ▸ mul_le_mul_of_nonneg_left (div_le_groupLassoDualNorm w (c • z) g)
          (inv_nonneg.mpr (abs_nonneg c))
      exact (mul_le_mul_of_nonneg_left hmul (abs_nonneg c)).trans_eq
        (mul_inv_cancel_left₀ (abs_ne_zero.mpr hc) _)

end PaperLib.Optimization

end

end GroupLassoDualNorm

section GroupCompatibility

variable {G : Type*}

namespace Optimization

/-- Active-set subspace compatibility constant $\Psi(S) = \sqrt{\sum_{g \in S} w_g^2}$ for a group
subset `S : Finset G`. -/
@[expose] noncomputable def groupCompatibility (S : Finset G) (w : G → ℝ) : ℝ :=
  Real.sqrt (∑ g ∈ S, w g ^ 2)

/-- Definitional expansion of `Optimization.groupCompatibility`. -/
theorem groupCompatibility_def (S : Finset G) (w : G → ℝ) :
    groupCompatibility S w = Real.sqrt (∑ g ∈ S, w g ^ 2) := by rfl

@[simp, grind =] theorem groupCompatibility_empty (w : G → ℝ) :
    groupCompatibility (∅ : Finset G) w = 0 := by
  simp [groupCompatibility_def]

/-- Nonnegativity of `Optimization.groupCompatibility`. -/
theorem groupCompatibility_nonneg (S : Finset G) (w : G → ℝ) :
    0 ≤ groupCompatibility S w := Real.sqrt_nonneg _

/-- Whenever $w_g = 1$ for every $g \in S$, the compatibility constant $\Psi(S)$ equals
$\sqrt{|S|}$. -/
theorem groupCompatibility_ones {S : Finset G} {w : G → ℝ} (hw : ∀ g ∈ S, w g = 1) :
    groupCompatibility S w = Real.sqrt S.card := by
  rw [groupCompatibility_def, Finset.sum_congr rfl fun g hg ↦ by rw [hw g hg, one_pow]]
  simp

@[simp, grind =] theorem groupCompatibility_const_one (S : Finset G) :
    groupCompatibility S (fun _ ↦ (1 : ℝ)) = Real.sqrt S.card :=
  groupCompatibility_ones fun _ _ ↦ rfl

/-- Positive homogeneity of `Optimization.groupCompatibility` under weight scaling by
$c \ge 0$. -/
theorem groupCompatibility_const_mul {c : ℝ} (hc : 0 ≤ c) (S : Finset G) (w : G → ℝ) :
    groupCompatibility S (fun g ↦ c * w g) = c * groupCompatibility S w := by
  rw [groupCompatibility_def, groupCompatibility_def,
    show (∑ g ∈ S, (c * w g) ^ 2) = c ^ 2 * ∑ g ∈ S, w g ^ 2 by
      simp_rw [mul_pow, ← Finset.mul_sum],
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Cauchy–Schwarz subspace compatibility inequality: for every group subset `S : Finset G`,
weight vector `w : G → ℝ`, and block tuple `d : ∀ g, E g`,
$\Omega_S(d) \le \Psi(S)\,\sqrt{\sum_{g \in G} \|d_g\|^2}$. -/
theorem groupLassoNormOn_le_groupCompatibility_mul [Fintype G] {E : G → Type*}
    [∀ g, SeminormedAddCommGroup (E g)] (S : Finset G) (w : G → ℝ) (d : ∀ g, E g) :
    groupLassoNormOn S w d ≤ groupCompatibility S w * Real.sqrt (∑ g : G, ‖d g‖ ^ 2) := by
  have hsq : groupLassoNormOn S w d ^ 2 ≤ (∑ g ∈ S, w g ^ 2) * (∑ g : G, ‖d g‖ ^ 2) := by
    rw [groupLassoNormOn_def]
    exact (Finset.sum_mul_sq_le_sq_mul_sq S w (fun g ↦ ‖d g‖)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun g ↦ sq_nonneg ‖d g‖)
        (Finset.sum_nonneg fun g _ ↦ sq_nonneg (w g)))
  rw [groupCompatibility_def, ← Real.sqrt_mul (Finset.sum_nonneg fun g _ ↦ sq_nonneg (w g))]
  exact Real.le_sqrt_of_sq_le hsq

end Optimization

section

open Optimization

namespace PaperLib.Optimization

@[simp, grind =] theorem groupCompatibility_singleton (g : G) (w : G → ℝ) :
    groupCompatibility ({g} : Finset G) w = |w g| := by
  simp [groupCompatibility_def, Real.sqrt_sq_eq_abs]

/-- Monotonicity of `Optimization.groupCompatibility` in the active group subset. -/
@[gcongr]
theorem groupCompatibility_mono {S T : Finset G} (hST : S ⊆ T) (w : G → ℝ) :
    groupCompatibility S w ≤ groupCompatibility T w :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hST fun g _ _ ↦ sq_nonneg (w g))

end PaperLib.Optimization

end

end GroupCompatibility

/-! ### 2. Majorize–Minimization Descent and Hilbert-Block Soft-Thresholding -/

section ProximalGradient

namespace Optimization

/-- Monotone descent for majorize–minimization proximal gradient steps on any real inner-product
space `H`: if `loss` admits a global quadratic upper majorant at `xCurr` with curvature `L > 0` and
`xNext` minimizes the proximal surrogate $x \mapsto \frac{1}{2}\|x - (x_{\mathrm{curr}} -
L^{-1} g)\|^2 + \frac{\lambda}{L}\mathrm{pen}(x)$, then
$\mathrm{loss}(x_{\mathrm{next}}) + \lambda\,\mathrm{pen}(x_{\mathrm{next}}) \le
\mathrm{loss}(x_{\mathrm{curr}}) + \lambda\,\mathrm{pen}(x_{\mathrm{curr}})$. -/
theorem mm_descent_of_quadratic_majorant {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {loss pen : H → ℝ} {grad xCurr xNext : H} {L lam : ℝ} (hL : 0 < L)
    (hmaj : ∀ x, loss x ≤ loss xCurr + inner ℝ grad (x - xCurr) + (L / 2) * ‖x - xCurr‖ ^ 2)
    (hprox : ∀ x,
      (1 / 2 : ℝ) * ‖xNext - (xCurr - L⁻¹ • grad)‖ ^ 2 + (lam / L) * pen xNext ≤
        (1 / 2 : ℝ) * ‖x - (xCurr - L⁻¹ • grad)‖ ^ 2 + (lam / L) * pen x) :
    loss xNext + lam * pen xNext ≤ loss xCurr + lam * pen xCurr := by
  have h1 := hmaj xNext
  have h2 := hprox xCurr
  have hL_ne : L ≠ 0 := hL.ne'
  have hid1 : ‖xCurr - (xCurr - L⁻¹ • grad)‖ ^ 2 = (L⁻¹) ^ 2 * ‖grad‖ ^ 2 := by
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hid2 : ‖xNext - (xCurr - L⁻¹ • grad)‖ ^ 2 =
      ‖xNext - xCurr‖ ^ 2 + 2 * L⁻¹ * inner ℝ grad (xNext - xCurr) + (L⁻¹) ^ 2 * ‖grad‖ ^ 2 := by
    rw [show xNext - (xCurr - L⁻¹ • grad) = (xNext - xCurr) + L⁻¹ • grad by abel,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm (xNext - xCurr) grad,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hid1, hid2] at h2
  have hscaled := mul_le_mul_of_nonneg_left h2 hL.le
  have ha : L * ((1 / 2 : ℝ) * (‖xNext - xCurr‖ ^ 2 + 2 * L⁻¹ * inner ℝ grad (xNext - xCurr) +
        (L⁻¹) ^ 2 * ‖grad‖ ^ 2) + (lam / L) * pen xNext) =
      inner ℝ grad (xNext - xCurr) + (L / 2) * ‖xNext - xCurr‖ ^ 2 + lam * pen xNext +
        (L / 2) * ((L⁻¹) ^ 2 * ‖grad‖ ^ 2) := by
    field_simp [hL_ne]
    ring
  have hb : L * ((1 / 2 : ℝ) * ((L⁻¹) ^ 2 * ‖grad‖ ^ 2) + (lam / L) * pen xCurr) =
      lam * pen xCurr + (L / 2) * ((L⁻¹) ^ 2 * ‖grad‖ ^ 2) := by
    field_simp [hL_ne]
    ring
  linarith

/-- Closed-form Hilbert-block soft-thresholding operator
$\mathcal{T}_\tau(v) = \max(1 - \tau / \|v\|, 0)\,v$ on a real normed space `H`. -/
@[expose] noncomputable def weightedBlockSoftThreshold {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (tau : ℝ) (v : H) : H :=
  max (1 - tau / ‖v‖) 0 • v

/-- Definitional expansion of `Optimization.weightedBlockSoftThreshold`. -/
theorem weightedBlockSoftThreshold_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (tau : ℝ) (v : H) : weightedBlockSoftThreshold tau v = max (1 - tau / ‖v‖) 0 • v := by rfl

@[simp, grind =] theorem weightedBlockSoftThreshold_zero_right {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (tau : ℝ) :
    weightedBlockSoftThreshold tau (0 : H) = 0 := by
  simp [weightedBlockSoftThreshold_def]

@[simp, grind =] theorem weightedBlockSoftThreshold_zero_left {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (v : H) :
    weightedBlockSoftThreshold 0 v = v := by
  simp [weightedBlockSoftThreshold_def]

/-- Exact zero-thresholding region: whenever $\|v\| \le \tau$,
`Optimization.weightedBlockSoftThreshold tau v = 0`. -/
@[simp, grind =] theorem weightedBlockSoftThreshold_eq_zero_of_norm_le {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {tau : ℝ} {v : H} (hv : ‖v‖ ≤ tau) :
    weightedBlockSoftThreshold tau v = 0 := by
  rw [weightedBlockSoftThreshold_def]
  by_cases hv0 : v = 0
  · simp [hv0]
  · rw [max_eq_right (by linarith [(one_le_div (norm_pos_iff.mpr hv0)).mpr hv]), zero_smul]

/-- Norm shrinkage formula $\|\mathcal{T}_\tau(v)\| = \max(\|v\| - \tau, 0)$ for $\tau \ge 0$. -/
theorem norm_weightedBlockSoftThreshold {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {tau : ℝ} (htau : 0 ≤ tau) (v : H) :
    ‖weightedBlockSoftThreshold tau v‖ = max (‖v‖ - tau) 0 := by
  by_cases hle : ‖v‖ ≤ tau
  · rw [weightedBlockSoftThreshold_eq_zero_of_norm_le hle, norm_zero, max_eq_right (by linarith)]
  · push Not at hle
    have hv_pos : 0 < ‖v‖ := htau.trans_lt hle
    have hs_pos : 0 < 1 - tau / ‖v‖ := sub_pos.mpr ((div_lt_one hv_pos).mpr hle)
    rw [weightedBlockSoftThreshold_def, max_eq_left hs_pos.le, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs_pos, max_eq_left (sub_pos.mpr hle).le]
    field_simp [hv_pos.ne']

/-- Exact global proximal optimality of `Optimization.weightedBlockSoftThreshold` on any
real inner-product space `H`: for every $\tau \ge 0$ and $v, u \in H$,
$\frac{1}{2}\|\mathcal{T}_\tau(v) - v\|^2 + \tau\|\mathcal{T}_\tau(v)\| \le
\frac{1}{2}\|u - v\|^2 + \tau\|u\|$. -/
theorem isMinOn_weightedBlockSoftThreshold {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {tau : ℝ} (htau : 0 ≤ tau) (v u : H) :
    (1 / 2 : ℝ) * ‖weightedBlockSoftThreshold tau v - v‖ ^ 2 +
        tau * ‖weightedBlockSoftThreshold tau v‖ ≤
      (1 / 2 : ℝ) * ‖u - v‖ ^ 2 + tau * ‖u‖ := by
  have hcs : inner ℝ u v ≤ ‖v‖ * ‖u‖ := real_inner_comm v u ▸ real_inner_le_norm v u
  have hexpand : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  by_cases hle : ‖v‖ ≤ tau
  · rw [weightedBlockSoftThreshold_eq_zero_of_norm_le hle, zero_sub, norm_neg, norm_zero,
      mul_zero, add_zero, hexpand]
    linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg u), sq_nonneg ‖u‖]
  · push Not at hle
    have hv_pos : 0 < ‖v‖ := htau.trans_lt hle
    have hs_pos : 0 < 1 - tau / ‖v‖ := sub_pos.mpr ((div_lt_one hv_pos).mpr hle)
    let s : ℝ := 1 - tau / ‖v‖
    have hT : weightedBlockSoftThreshold tau v = s • v := by
      rw [weightedBlockSoftThreshold_def, max_eq_left hs_pos.le]
    have hsub : s • v - v = (-(tau / ‖v‖)) • v := by
      nth_rw 2 [← one_smul ℝ v]
      rw [← sub_smul]
      congr 1
      dsimp only [s]
      ring
    have hnormSq : ‖s • v - v‖ ^ 2 = tau ^ 2 := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg htau hv_pos.le), div_mul_cancel₀ tau hv_pos.ne']
    have hnorm : ‖s • v‖ = ‖v‖ - tau := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      field_simp [hv_pos.ne']
    rw [hT, hnormSq, hnorm, hexpand]
    nlinarith [sq_nonneg (‖u‖ + tau - ‖v‖)]

/-- Block-separable proximal optimality for `Optimization.groupLassoNorm`: applying
`weightedBlockSoftThreshold (lam * w g) (v g)` blockwise minimizes
$u \mapsto \frac{1}{2}\sum_{g \in G} \|u_g - v_g\|^2 + \lambda\,\Omega(u)$. -/
theorem isMinOn_groupLasso_prox {G : Type*} [Fintype G] {E : G → Type*}
    [∀ g, NormedAddCommGroup (E g)] [∀ g, InnerProductSpace ℝ (E g)]
    {lam : ℝ} (hlam : 0 ≤ lam) {w : G → ℝ} (hw : ∀ g, 0 ≤ w g) (v u : ∀ g, E g) :
    (1 / 2 : ℝ) * (∑ g : G, ‖weightedBlockSoftThreshold (lam * w g) (v g) - v g‖ ^ 2) +
        lam * groupLassoNorm w (fun g ↦ weightedBlockSoftThreshold (lam * w g) (v g)) ≤
      (1 / 2 : ℝ) * (∑ g : G, ‖u g - v g‖ ^ 2) + lam * groupLassoNorm w u := by
  simp only [groupLassoNorm_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ ↦ by
    simpa only [mul_assoc] using
      isMinOn_weightedBlockSoftThreshold (mul_nonneg hlam (hw g)) (v g) (u g)

end Optimization

section

open Optimization

namespace PaperLib.Optimization

@[simp, grind =] theorem weightedBlockSoftThreshold_neg {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (tau : ℝ) (v : H) :
    weightedBlockSoftThreshold tau (-v) = -weightedBlockSoftThreshold tau v := by
  simp only [weightedBlockSoftThreshold_def, norm_neg, smul_neg]

/-- Non-expansiveness at the origin: $\|\mathcal{T}_\tau(v)\| \le \|v\|$ for $\tau \ge 0$. -/
theorem norm_weightedBlockSoftThreshold_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {tau : ℝ} (htau : 0 ≤ tau) (v : H) :
    ‖weightedBlockSoftThreshold tau v‖ ≤ ‖v‖ := by
  rw [norm_weightedBlockSoftThreshold htau]
  exact max_le (sub_le_self _ htau) (norm_nonneg v)

end PaperLib.Optimization

end

end ProximalGradient

/-! ### 3. Deterministic Restricted Strong Convexity Cone and Oracle Recovery Bounds -/

section DeterministicOracle

variable {G : Type*} [Fintype G] [Nonempty G] {E : G → Type*}
  [∀ g, SeminormedAddCommGroup (E g)] [∀ g, InnerProductSpace ℝ (E g)]

namespace Optimization

private lemma bregman_sub_pen_le_of_dual [DecidableEq G] {S : Finset G} {w : G → ℝ}
    (hw : ∀ g, 0 < w g) {xStar delta : ∀ g, E g} (hsupp : ∀ g ∉ S, xStar g = 0)
    {loss : (∀ g, E g) → ℝ} {grad : ∀ g, E g} {lam : ℝ} (hlam : 0 ≤ lam)
    (hdual : groupLassoDualNorm w grad ≤ lam / 2)
    (hopt : loss (xStar + delta) + lam * groupLassoNorm w (xStar + delta) ≤
      loss xStar + lam * groupLassoNorm w xStar) :
    loss (xStar + delta) - loss xStar - ∑ g : G, inner ℝ (grad g) (delta g) ≤
      (3 * lam / 2) * groupLassoNormOn S w delta - (lam / 2) * groupLassoNormOn Sᶜ w delta := by
  have hinner : -∑ g : G, inner ℝ (grad g) (delta g) ≤ (lam / 2) * groupLassoNorm w delta := by
    linarith [neg_le_abs (∑ g : G, inner ℝ (grad g) (delta g)),
      abs_sum_inner_le_groupLassoDualNorm_mul hw grad delta,
      mul_le_mul_of_nonneg_right hdual (groupLassoNorm_nonneg (fun g ↦ (hw g).le) delta)]
  have hlam_pen := mul_le_mul_of_nonneg_left
    (groupLassoNorm_add_ge_sub (fun g ↦ (hw g).le) hsupp delta) hlam
  rw [groupLassoNorm_decomposable S w delta] at hinner
  linarith

/-- Compatibility-cone localization for group-lasso regularized M-estimators: whenever
$\Omega^*(\mathrm{grad}) \le \lambda / 2$, `xStar` is supported on `S`, the first-order Bregman
remainder is nonnegative at `delta`, and `xStar + delta` does not increase the penalized objective,
the error `delta` satisfies $\Omega_{S^c}(\Delta) \le 3\,\Omega_S(\Delta)$ and
$\Omega(\Delta) \le 4\,\Psi(S)\,\sqrt{\sum_{g \in G} \|\Delta_g\|^2}$. -/
theorem groupLasso_cone_bound [DecidableEq G] {S : Finset G} {w : G → ℝ} (hw : ∀ g, 0 < w g)
    {xStar delta : ∀ g, E g} (hsupp : ∀ g ∉ S, xStar g = 0)
    {loss : (∀ g, E g) → ℝ} {grad : ∀ g, E g} {lam : ℝ} (hlam : 0 < lam)
    (hconv : 0 ≤ loss (xStar + delta) - loss xStar - ∑ g : G, inner ℝ (grad g) (delta g))
    (hdual : groupLassoDualNorm w grad ≤ lam / 2)
    (hopt : loss (xStar + delta) + lam * groupLassoNorm w (xStar + delta) ≤
      loss xStar + lam * groupLassoNorm w xStar) :
    groupLassoNormOn Sᶜ w delta ≤ 3 * groupLassoNormOn S w delta ∧
      groupLassoNorm w delta ≤
        4 * groupCompatibility S w * Real.sqrt (∑ g : G, ‖delta g‖ ^ 2) := by
  have hb := bregman_sub_pen_le_of_dual hw hsupp hlam.le hdual hopt
  have hcone := le_of_mul_le_mul_left
    (show (lam / 2) * groupLassoNormOn Sᶜ w delta ≤ (lam / 2) * (3 * groupLassoNormOn S w delta) by
      linarith) (half_pos hlam)
  refine ⟨hcone, ?_⟩
  rw [groupLassoNorm_decomposable S w delta]
  linarith [groupLassoNormOn_le_groupCompatibility_mul S w delta]

end Optimization

section

open Optimization

namespace PaperLib.Optimization

/-- Pointwise Restricted Strong Convexity (RSC) curvature error bound: whenever the Bregman
remainder satisfies the RSC inequality directly at `delta` with curvature `kappa > 0` and tolerance
`0 ≤ tau` obeying $96\,\tau\,\Psi(S)^2 \le \kappa$, the estimation error obeys the tighter bound
$\sqrt{\sum_{g \in G} \|\Delta_g\|^2} \le \frac{9}{2}\,\lambda\,\Psi(S) / \kappa$. -/
theorem groupLasso_rsc_norm_sub_le_of_bregman_rsc {S : Finset G} {w : G → ℝ} (hw : ∀ g, 0 < w g)
    {xStar delta : ∀ g, E g} (hsupp : ∀ g ∉ S, xStar g = 0)
    {loss : (∀ g, E g) → ℝ} {grad : ∀ g, E g}
    {lam kappa tau : ℝ} (hlam : 0 < lam) (hkappa : 0 < kappa) (htau : 0 ≤ tau)
    (hcompat : 96 * tau * groupCompatibility S w ^ 2 ≤ kappa)
    (hconv : 0 ≤ loss (xStar + delta) - loss xStar - ∑ g : G, inner ℝ (grad g) (delta g))
    (hdual : groupLassoDualNorm w grad ≤ lam / 2)
    (hrsc : (kappa / 2) * (∑ g : G, ‖delta g‖ ^ 2) - tau * groupLassoNorm w delta ^ 2 ≤
      loss (xStar + delta) - loss xStar - ∑ g : G, inner ℝ (grad g) (delta g))
    (hopt : loss (xStar + delta) + lam * groupLassoNorm w (xStar + delta) ≤
      loss xStar + lam * groupLassoNorm w xStar) :
    Real.sqrt (∑ g : G, ‖delta g‖ ^ 2) ≤ (9 / 2 : ℝ) * lam * groupCompatibility S w / kappa := by
  classical
  set nd : ℝ := Real.sqrt (∑ g : G, ‖delta g‖ ^ 2) with hnd_def
  have hnd_sq : nd ^ 2 = ∑ g : G, ‖delta g‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun g _ ↦ sq_nonneg ‖delta g‖)
  by_cases hnd0 : nd = 0
  · rw [hnd0]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hlam.le) (groupCompatibility_nonneg S w)) hkappa.le
  have hnd_pos : 0 < nd := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnd0)
  -- Step 1: Upper-bound the Bregman remainder via compatibility-cone localization.
  have ⟨_, hcone⟩ := groupLasso_cone_bound hw hsupp hlam hconv hdual hopt
  rw [← hnd_def] at hcone
  have hupper : loss (xStar + delta) - loss xStar - ∑ g : G, inner ℝ (grad g) (delta g) ≤
      (3 * lam / 2) * groupCompatibility S w * nd := by
    have hb := bregman_sub_pen_le_of_dual hw hsupp hlam.le hdual hopt
    have hSc_nn : 0 ≤ (lam / 2) * groupLassoNormOn Sᶜ w delta :=
      mul_nonneg (half_pos hlam).le (groupLassoNormOn_nonneg (S := Sᶜ) (fun g _ ↦ (hw g).le) delta)
    have hcs := groupLassoNormOn_le_groupCompatibility_mul S w delta
    rw [← hnd_def] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 3 * lam / 2 by positivity)
    rw [← mul_assoc] at hmul
    linarith
  -- Step 2: Absorb the RSC tolerance term into `(kappa / 6) * nd ^ 2` and divide by `nd > 0`.
  have hpen_sq : tau * groupLassoNorm w delta ^ 2 ≤ tau * (4 * groupCompatibility S w * nd) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (groupLassoNorm_nonneg (fun g ↦ (hw g).le) delta) hcone 2) htau
  have hpen_kappa : tau * (4 * groupCompatibility S w * nd) ^ 2 ≤ (kappa / 6) * nd ^ 2 := by
    rw [show tau * (4 * groupCompatibility S w * nd) ^ 2 =
      ((96 * tau * groupCompatibility S w ^ 2) / 6) * nd ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcompat (by norm_num)) (sq_nonneg nd)
  have hquad : (kappa / 3) * nd * nd ≤ ((3 * lam / 2) * groupCompatibility S w) * nd := by
    rw [← hnd_sq] at hrsc
    nlinarith
  have hdiv_nd := le_of_mul_le_mul_right hquad hnd_pos
  rw [le_div_iff₀ hkappa]
  linarith

end PaperLib.Optimization

end

namespace Optimization

/-- Localized Restricted Strong Convexity (RSC) estimation error bound for group-lasso M-estimators:
if `loss` is convex at `xStar` and along the segment `[xStar, xStar + delta]`, satisfies RSC on the
Hilbert ball $\sqrt{\sum_g \|d_g\|^2} \le R$ with radius `rad > 0`, curvature `kappa > 0`, and
tolerance `0 ≤ tau` obeying $96\,\tau\,\Psi(S)^2 \le \kappa$ and
$\lambda\,\Psi(S) \le R\kappa / 6$, and if $\Omega^*(\mathrm{grad}) \le \lambda / 2$, then
$\sqrt{\sum_{g \in G} \|\Delta_g\|^2} \le 6\,\lambda\,\Psi(S) / \kappa$. -/
theorem groupLasso_rsc_norm_sub_le {S : Finset G} {w : G → ℝ} (hw : ∀ g, 0 < w g)
    {xStar delta : ∀ g, E g} (hsupp : ∀ g ∉ S, xStar g = 0)
    {loss : (∀ g, E g) → ℝ} {grad : ∀ g, E g}
    {lam rad kappa tau : ℝ} (hlam : 0 < lam) (hrad : 0 < rad)
    (hkappa : 0 < kappa) (htau : 0 ≤ tau)
    (hcompat : 96 * tau * groupCompatibility S w ^ 2 ≤ kappa)
    (hsmall : lam * groupCompatibility S w ≤ rad * kappa / 6)
    (hconv : ∀ d : ∀ g, E g, 0 ≤ loss (xStar + d) - loss xStar - ∑ g : G, inner ℝ (grad g) (d g))
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      loss (xStar + t • delta) ≤ (1 - t) * loss xStar + t * loss (xStar + delta))
    (hdual : groupLassoDualNorm w grad ≤ lam / 2)
    (hrsc : ∀ d : ∀ g, E g, Real.sqrt (∑ g : G, ‖d g‖ ^ 2) ≤ rad →
      (kappa / 2) * (∑ g : G, ‖d g‖ ^ 2) - tau * groupLassoNorm w d ^ 2 ≤
        loss (xStar + d) - loss xStar - ∑ g : G, inner ℝ (grad g) (d g))
    (hopt : loss (xStar + delta) + lam * groupLassoNorm w (xStar + delta) ≤
      loss xStar + lam * groupLassoNorm w xStar) :
    Real.sqrt (∑ g : G, ‖delta g‖ ^ 2) ≤ 6 * lam * groupCompatibility S w / kappa := by
  -- Step 1: Localize `delta` inside the RSC ball of radius `rad` by radial contradiction.
  have hwithin : Real.sqrt (∑ g : G, ‖delta g‖ ^ 2) ≤ rad := by
    by_contra hgt
    push Not at hgt
    let ndelta : ℝ := Real.sqrt (∑ g : G, ‖delta g‖ ^ 2)
    have hndelta_pos : 0 < ndelta := hrad.trans hgt
    let t : ℝ := rad / ndelta
    have ht_pos : 0 < t := div_pos hrad hndelta_pos
    have ht_le : t ≤ 1 := (div_le_one hndelta_pos).mpr hgt.le
    let dtilde : ∀ g, E g := t • delta
    have hnorm_tilde : Real.sqrt (∑ g : G, ‖dtilde g‖ ^ 2) = rad := by
      have hsum : (∑ g : G, ‖dtilde g‖ ^ 2) = t ^ 2 * ndelta ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun g _ ↦ sq_nonneg ‖delta g‖), Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by
          dsimp only [dtilde, Pi.smul_apply]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow]
      rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le, Real.sqrt_sq hndelta_pos.le]
      exact div_mul_cancel₀ rad hndelta_pos.ne'
    have hdtilde_opt : loss (xStar + dtilde) + lam * groupLassoNorm w (xStar + dtilde) ≤
        loss xStar + lam * groupLassoNorm w xStar := by
      have hloss_t := hseg t ht_pos.le ht_le
      have hpen_t := mul_le_mul_of_nonneg_left
        (groupLassoNorm_ray_le (fun g ↦ (hw g).le) xStar delta ht_pos.le ht_le) hlam.le
      dsimp only [dtilde]
      linarith [mul_le_mul_of_nonneg_left hopt ht_pos.le]
    have hcontra := PaperLib.Optimization.groupLasso_rsc_norm_sub_le_of_bregman_rsc hw hsupp hlam
      hkappa htau hcompat (hconv dtilde) hdual (hrsc dtilde hnorm_tilde.le) hdtilde_opt
    rw [hnorm_tilde, le_div_iff₀ hkappa] at hcontra
    linarith [mul_pos hrad hkappa]
  -- Step 2: Apply the pointwise RSC curvature bound inside the ball.
  have htight := PaperLib.Optimization.groupLasso_rsc_norm_sub_le_of_bregman_rsc hw hsupp hlam
    hkappa htau hcompat (hconv delta) hdual (hrsc delta hwithin) hopt
  have hnn : 0 ≤ lam * groupCompatibility S w := mul_nonneg hlam.le (groupCompatibility_nonneg S w)
  exact htight.trans (div_le_div_of_nonneg_right (by linarith) hkappa.le)

/-- Specialization of `Optimization.groupLasso_rsc_norm_sub_le` when `loss` satisfies
global convexity `ConvexOn ℝ Set.univ loss`. -/
theorem groupLasso_rsc_norm_sub_le_of_convexOn {S : Finset G} {w : G → ℝ} (hw : ∀ g, 0 < w g)
    {xStar delta : ∀ g, E g} (hsupp : ∀ g ∉ S, xStar g = 0)
    {loss : (∀ g, E g) → ℝ} {grad : ∀ g, E g}
    {lam rad kappa tau : ℝ} (hlam : 0 < lam) (hrad : 0 < rad)
    (hkappa : 0 < kappa) (htau : 0 ≤ tau)
    (hcompat : 96 * tau * groupCompatibility S w ^ 2 ≤ kappa)
    (hsmall : lam * groupCompatibility S w ≤ rad * kappa / 6)
    (hloss_conv : ConvexOn ℝ Set.univ loss)
    (hconv : ∀ d : ∀ g, E g, 0 ≤ loss (xStar + d) - loss xStar - ∑ g : G, inner ℝ (grad g) (d g))
    (hdual : groupLassoDualNorm w grad ≤ lam / 2)
    (hrsc : ∀ d : ∀ g, E g, Real.sqrt (∑ g : G, ‖d g‖ ^ 2) ≤ rad →
      (kappa / 2) * (∑ g : G, ‖d g‖ ^ 2) - tau * groupLassoNorm w d ^ 2 ≤
        loss (xStar + d) - loss xStar - ∑ g : G, inner ℝ (grad g) (d g))
    (hopt : loss (xStar + delta) + lam * groupLassoNorm w (xStar + delta) ≤
      loss xStar + lam * groupLassoNorm w xStar) :
    Real.sqrt (∑ g : G, ‖delta g‖ ^ 2) ≤ 6 * lam * groupCompatibility S w / kappa := by
  refine groupLasso_rsc_norm_sub_le hw hsupp hlam hrad hkappa htau hcompat hsmall hconv
    (fun t ht0 ht1 ↦ ?_) hdual hrsc hopt
  rw [ray_comb]
  exact hloss_conv.2 (Set.mem_univ xStar) (Set.mem_univ (xStar + delta))
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

end Optimization

end DeterministicOracle

/-! ### 4. High-Probability Sub-Gaussian Group Dual-Norm Concentration -/

namespace ProbabilityTheory

section GroupDualConcentration

private lemma log_seven_le_two : Real.log 7 ≤ 2 := by
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hmul : (2.718 : ℝ) * 2.718 < Real.exp 1 * Real.exp 1 :=
    mul_lt_mul' hexp1.le hexp1 (by norm_num) (by positivity)
  rw [← Real.exp_add, one_add_one_eq_two] at hmul
  exact Real.log_exp 2 ▸ Real.log_le_log (by norm_num) (by linarith)

private lemma measure_norm_ge_le_seven_pow_mul_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)} {c : ℝ≥0}
    (hZ : IsSubgaussianVec Z c μ) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖Z ω‖} ≤ 7 ^ d * Real.exp (-2 * t ^ 2 / (9 * c)) := by
  obtain ⟨N, hNne, hNsub, hcover, hcard⟩ :=
    exists_finset_isCover_closedBall_card_le d (ε := (1 / 3 : ℝ≥0)) (by norm_num)
  have hcard7 : (N.card : ℝ) ≤ 7 ^ d := by
    rwa [show (1 + 2 / ((1 / 3 : ℝ≥0) : ℝ)) = 7 by norm_num] at hcard
  calc μ.real {ω | t ≤ ‖Z ω‖}
      ≤ N.card * Real.exp (-((1 - ((1 / 3 : ℝ≥0) : ℝ)) * t) ^ 2 / (2 * c)) :=
        hZ.measure_norm_ge_le_of_isCover_sphere hNne hNsub (by norm_num)
          (hcover.anti Metric.sphere_subset_closedBall) hc ht
    _ = N.card * Real.exp (-2 * t ^ 2 / (9 * c)) := by congr 2; push_cast; ring
    _ ≤ 7 ^ d * Real.exp (-2 * t ^ 2 / (9 * c)) :=
        mul_le_mul_of_nonneg_right hcard7 (Real.exp_pos _).le

private lemma aemeasurable_norm_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)} {c : ℝ≥0}
    (hZ : IsSubgaussianVec Z c μ) : AEMeasurable (fun ω ↦ ‖Z ω‖) μ := by
  have hsum : AEMeasurable (fun ω ↦ ∑ j : Fin d, (Z ω j) ^ 2) μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (hZ.hasSubgaussianMGF_coord_euclideanSpace j).aemeasurable.pow_const 2
  exact (show (fun ω ↦ ‖Z ω‖) = fun ω ↦ Real.sqrt (∑ j : Fin d, (Z ω j) ^ 2) by
    ext ω
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]) ▸
      continuous_sqrt.measurable.comp_aemeasurable hsum

private lemma measureReal_group_norm_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Fintype G] [Nonempty G] {dg m n : ℕ} (hdm : dg ≤ m) (hn : 0 < n)
    {wg sigma B B' xi : ℝ} (hwg : 0 < wg) (hsigma : 0 < sigma)
    (hB : 6 ≤ B) (hB'2 : B' ≤ 2) (hxi : 1 ≤ xi)
    {Zg : Ω → EuclideanSpace ℝ (Fin dg)}
    (hZg : IsSubgaussianVec Zg ⟨(wg * sigma) ^ 2 / (n : ℝ), by positivity⟩ μ) :
    let lam : ℝ := xi * B * sigma *
      (Real.sqrt ((m : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))
    μ.real {ω | (lam / 2) * wg ≤ ‖Zg ω‖} ≤
      (Fintype.card G : ℝ)⁻¹ *
        Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) := by
  intro lam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card G : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := G))
  have hsum_nonneg : 0 ≤ (m : ℝ) + Real.log (Fintype.card G : ℝ) := by positivity
  have hlam_nonneg : 0 ≤ lam :=
    mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hxi) (by linarith)) hsigma.le)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- Step 1: Apply the metric `(1 / 3)`-net tail bound on the single Euclidean block.
  have hc : 0 < (⟨(wg * sigma) ^ 2 / (n : ℝ), by positivity⟩ : ℝ≥0) :=
    div_pos (sq_pos_of_pos (mul_pos hwg hsigma)) hn_pos
  have hsingle := measure_norm_ge_le_seven_pow_mul_exp hZg hc
    (mul_nonneg (div_nonneg hlam_nonneg zero_le_two) hwg.le)
  have h7pow : (7 : ℝ) ^ dg ≤ Real.exp (2 * (m : ℝ)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 7 ^ dg), Real.log_pow]
    exact Real.exp_le_exp.mpr (by nlinarith [log_seven_le_two,
      (Nat.cast_le.mpr hdm : ((dg : ℕ) : ℝ) ≤ m)])
  -- Step 2: Simplify the Gaussian exponent and dominate `2 m` plus `log |G|`.
  have hexp_simpl : -2 * ((lam / 2) * wg) ^ 2 / (9 * ((wg * sigma) ^ 2 / (n : ℝ))) =
      -(xi ^ 2 * B ^ 2 / 18) *
        (Real.sqrt (m : ℝ) + Real.sqrt (Real.log (Fintype.card G : ℝ))) ^ 2 := by
    have hnum : (lam / 2) * wg = (xi * B / 2) * (wg * sigma) *
        (Real.sqrt (m : ℝ) + Real.sqrt (Real.log (Fintype.card G : ℝ))) / Real.sqrt n := by
      dsimp only [lam]
      rw [Real.sqrt_div (Nat.cast_nonneg m), Real.sqrt_div hlog_nonneg]
      ring
    have hden : (9 : ℝ) * ((wg * sigma) ^ 2 / (n : ℝ)) =
        9 * (wg * sigma) ^ 2 / (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg n), mul_div_assoc]
    rw [hnum, hden]
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hwg.ne', hsigma.ne']
    ring
  have hsq_lb : (m : ℝ) + Real.log (Fintype.card G : ℝ) ≤
      (Real.sqrt (m : ℝ) + Real.sqrt (Real.log (Fintype.card G : ℝ))) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hlog_nonneg]
    nlinarith [mul_nonneg (Real.sqrt_nonneg m)
      (Real.sqrt_nonneg (Real.log (Fintype.card G : ℝ)))]
  have hexp_bound : 2 * (m : ℝ) + -(xi ^ 2 * B ^ 2 / 18) *
        (Real.sqrt (m : ℝ) + Real.sqrt (Real.log (Fintype.card G : ℝ))) ^ 2 ≤
      -Real.log (Fintype.card G : ℝ) +
        -B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)) := by
    have hcoef : 2 + B' * (xi - 1) ^ 2 ≤ xi ^ 2 * B ^ 2 / 18 := by
      have hB2 : 2 * xi ^ 2 ≤ xi ^ 2 * B ^ 2 / 18 := by
        have : (36 : ℝ) ≤ B ^ 2 := by nlinarith
        nlinarith [sq_nonneg xi]
      have hxi2 : 2 + B' * (xi - 1) ^ 2 ≤ 2 * xi ^ 2 := by
        have : (xi - 1) ^ 2 ≤ xi ^ 2 - 1 := by nlinarith
        nlinarith [sq_nonneg (xi - 1)]
      exact hxi2.trans hB2
    linarith [mul_le_mul_of_nonneg_right hcoef hsum_nonneg,
      mul_le_mul_of_nonneg_left hsq_lb (show 0 ≤ xi ^ 2 * B ^ 2 / 18 by positivity)]
  refine hsingle.trans ?_
  calc 7 ^ dg * Real.exp (-2 * ((lam / 2) * wg) ^ 2 / (9 * ((wg * sigma) ^ 2 / (n : ℝ))))
      ≤ Real.exp (2 * (m : ℝ)) *
          Real.exp (-2 * ((lam / 2) * wg) ^ 2 / (9 * ((wg * sigma) ^ 2 / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right h7pow (Real.exp_pos _).le
    _ = Real.exp (2 * (m : ℝ) + -(xi ^ 2 * B ^ 2 / 18) *
          (Real.sqrt (m : ℝ) + Real.sqrt (Real.log (Fintype.card G : ℝ))) ^ 2) := by
        rw [hexp_simpl, Real.exp_add]
    _ ≤ Real.exp (-Real.log (Fintype.card G : ℝ) +
          -B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) :=
        Real.exp_le_exp.mpr hexp_bound
    _ = (Fintype.card G : ℝ)⁻¹ *
          Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]

/-- Finite union-bound and metric $(1/3)$-net concentration inequality for sub-Gaussian Euclidean
group score vectors: if each group $g \in G$ has dimension $d_g \le m$ and score vector
$Z_g : \Omega \to \mathbb{R}^{d_g}$ with variance proxy $c_g = (w_g \sigma)^2 / n$ ($n \ge 1$,
$w_g > 0$, $\sigma > 0$), then for $\xi \ge 1$, $B \ge 6$, $B' \le 2$, and
$\lambda = \xi B \sigma (\sqrt{m / n} + \sqrt{\log|G| / n})$,
$\mu^{\mathrm{real}}\{\omega \mid \exists g \in G,\, (\lambda / 2) w_g \le \|Z_g(\omega)\|\} \le
\exp(-B'(\xi - 1)^2 (m + \log|G|))$. -/
theorem measureReal_exists_norm_ge_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {G : Type*} [Fintype G] [Nonempty G]
    {d : G → ℕ} {m n : ℕ} (hm : ∀ g, d g ≤ m) (hn : 0 < n)
    {w : G → ℝ} (hw : ∀ g, 0 < w g) {sigma B B' xi : ℝ}
    (hsigma : 0 < sigma) (hB : 6 ≤ B) (hB'2 : B' ≤ 2) (hxi : 1 ≤ xi)
    (Z : ∀ g, Ω → EuclideanSpace ℝ (Fin (d g)))
    (hZ : ∀ g, IsSubgaussianVec (Z g) ⟨(w g * sigma) ^ 2 / (n : ℝ), by positivity⟩ μ) :
    let lam : ℝ := xi * B * sigma *
      (Real.sqrt ((m : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))
    μ.real {ω | ∃ g : G, (lam / 2) * w g ≤ ‖Z g ω‖} ≤
      Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) := by
  intro lam
  -- Step 1: Decompose the existential event as a finite union over `g : G`.
  rw [show {ω | ∃ g : G, (lam / 2) * w g ≤ ‖Z g ω‖} =
    ⋃ g : G, {ω | (lam / 2) * w g ≤ ‖Z g ω‖} by ext ω; simp [Set.mem_iUnion]]
  have hunion := measureReal_iUnion_fintype_le (μ := μ) fun g : G ↦ {ω | (lam / 2) * w g ≤ ‖Z g ω‖}
  -- Step 2: Bound each group uniformly by `|G|⁻¹ * exp(...)` and sum over `G`.
  have hterm_le : ∀ g : G, μ.real {ω | (lam / 2) * w g ≤ ‖Z g ω‖} ≤
      (Fintype.card G : ℝ)⁻¹ *
        Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) :=
    fun g ↦ measureReal_group_norm_ge_le (G := G) (hm g) hn (hw g) hsigma hB hB'2 hxi (hZ g)
  refine hunion.trans ((Finset.sum_le_sum fun g _ ↦ hterm_le g).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- High-probability complementary event bound for `Optimization.groupLassoDualNorm`: under
the hypotheses of `ProbabilityTheory.measureReal_exists_norm_ge_of_isSubgaussianVec`, the
score control event $\{\Omega^*(Z(\omega)) \le \lambda / 2\}$ holds with probability at least
$1 - \exp(-B'(\xi - 1)^2 (m + \log|G|))$. -/
theorem probReal_groupLassoDualNorm_le_ge_of_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Type*} [Fintype G] [Nonempty G]
    {d : G → ℕ} {m n : ℕ} (hm : ∀ g, d g ≤ m) (hn : 0 < n)
    {w : G → ℝ} (hw : ∀ g, 0 < w g) {sigma B B' xi : ℝ}
    (hsigma : 0 < sigma) (hB : 6 ≤ B) (hB'2 : B' ≤ 2) (hxi : 1 ≤ xi)
    (Z : ∀ g, Ω → EuclideanSpace ℝ (Fin (d g)))
    (hZ : ∀ g, IsSubgaussianVec (Z g) ⟨(w g * sigma) ^ 2 / (n : ℝ), by positivity⟩ μ) :
    let lam : ℝ := xi * B * sigma *
      (Real.sqrt ((m : ℝ) / (n : ℝ)) + Real.sqrt (Real.log (Fintype.card G : ℝ) / (n : ℝ)))
    1 - Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) ≤
      μ.real {ω | Optimization.groupLassoDualNorm w (fun g ↦ Z g ω) ≤ lam / 2} := by
  intro lam
  have htail := measureReal_exists_norm_ge_of_isSubgaussianVec hm hn hw hsigma hB hB'2 hxi Z hZ
  dsimp only at htail
  let E_strict : Set Ω := {ω | ∃ g : G, (lam / 2) * w g < ‖Z g ω‖}
  have hnm : NullMeasurableSet E_strict μ :=
    (show E_strict = ⋃ g : G, {ω | (lam / 2) * w g < ‖Z g ω‖} by ext ω; simp [E_strict]) ▸
      NullMeasurableSet.iUnion fun g ↦
        (aemeasurable_norm_of_isSubgaussianVec (hZ g)).nullMeasurable measurableSet_Ioi
  have hcompl : {ω | Optimization.groupLassoDualNorm w (fun g ↦ Z g ω) ≤ lam / 2} = E_strictᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, E_strict,
      Optimization.groupLassoDualNorm_le_iff hw, not_exists, not_lt]
  have hmono : μ.real E_strict ≤ μ.real {ω | ∃ g : G, (lam / 2) * w g ≤ ‖Z g ω‖} :=
    measureReal_mono (fun _ ⟨g, hg⟩ ↦ ⟨g, hg.le⟩) (measure_ne_top μ _)
  rw [hcompl, probReal_compl_eq_one_sub₀ hnm]
  linarith

end GroupDualConcentration

end ProbabilityTheory

/-! ### 5. Concrete Non-Vacuity and Sharpness Benchmarks on Two-Group Euclidean Blocks -/

namespace Optimization

section Benchmarks

private lemma quadLoss_bregman (y xStar d : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    ((1 / 2 : ℝ) * ∑ g : Fin 2, ‖(xStar + d) g - y g‖ ^ 2) -
      ((1 / 2 : ℝ) * ∑ g : Fin 2, ‖xStar g - y g‖ ^ 2) -
      ∑ g : Fin 2, inner ℝ (xStar g - y g) (d g) =
      (1 / 2 : ℝ) * ∑ g : Fin 2, ‖d g‖ ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [show (xStar + d) g - y g = (xStar g - y g) + d g by
    simp only [Pi.add_apply]; exact add_sub_right_comm _ _ _, norm_add_sq_real]
  ring

private lemma quadLoss_bregman_nonneg (y xStar d : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ((1 / 2 : ℝ) * ∑ g : Fin 2, ‖(xStar + d) g - y g‖ ^ 2) -
      ((1 / 2 : ℝ) * ∑ g : Fin 2, ‖xStar g - y g‖ ^ 2) -
      ∑ g : Fin 2, inner ℝ (xStar g - y g) (d g) :=
  (quadLoss_bregman y xStar d).symm ▸
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun g _ ↦ sq_nonneg ‖d g‖)

private lemma quadLoss_seg (y xStar delta : Fin 2 → EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 2 : ℝ) * (∑ g : Fin 2, ‖(xStar + t • delta) g - y g‖ ^ 2) ≤
      (1 - t) * ((1 / 2 : ℝ) * ∑ g : Fin 2, ‖xStar g - y g‖ ^ 2) +
        t * ((1 / 2 : ℝ) * ∑ g : Fin 2, ‖(xStar + delta) g - y g‖ ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  let a := xStar g - y g
  let b := delta g
  rw [show (xStar + t • delta) g - y g = a + t • b by
      simp only [a, b, Pi.add_apply, Pi.smul_apply]; abel,
    show (xStar + delta) g - y g = a + b by
      simp only [a, b, Pi.add_apply]; abel,
    show xStar g - y g = a from rfl, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, mul_pow]
  nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1), sq_nonneg ‖b‖]

/-- Concrete non-vacuous instantiation of `Optimization.weightedBlockSoftThreshold`,
`Optimization.isMinOn_weightedBlockSoftThreshold`,
`Optimization.groupLasso_cone_bound`, and
`Optimization.groupLasso_rsc_norm_sub_le` on two-group two-dimensional Euclidean blocks
`Fin 2 → EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_fin2_groupLasso_rsc_recovery :
    let S : Finset (Fin 2) := {0}
    let w : Fin 2 → ℝ := fun _ ↦ 1
    ∃ (xStar delta : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (loss : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ)
      (grad : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      xStar ≠ 0 ∧ delta ≠ 0 ∧ (∀ g ∉ S, xStar g = 0) ∧
      (loss (xStar + delta) + (1 / 2 : ℝ) * groupLassoNorm w (xStar + delta) ≤
        loss xStar + (1 / 2 : ℝ) * groupLassoNorm w xStar) ∧
      groupLassoDualNorm w grad ≤ (1 / 2 : ℝ) / 2 ∧
      groupLassoNormOn Sᶜ w delta ≤ 3 * groupLassoNormOn S w delta ∧
      Real.sqrt (∑ g : Fin 2, ‖delta g‖ ^ 2) ≤ 6 * (1 / 2 : ℝ) * groupCompatibility S w / 1 := by
  intro S w
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let xStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun g ↦ if g = 0 then (2 : ℝ) • e0 else 0
  let noise : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun g ↦ if g = 0 then 0 else (1 / 8 : ℝ) • e0
  let y := xStar + noise
  let lam : ℝ := 1 / 2
  let xHat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun g ↦ weightedBlockSoftThreshold (lam * w g) (y g)
  let delta := xHat - xStar
  let loss : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ∑ g : Fin 2, ‖x g - y g‖ ^ 2
  let grad : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun g ↦ xStar g - y g
  -- Step 1: Verify nontriviality of `xStar` and `delta` along with active support `S = {0}`.
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have hn : ‖xStar 0‖ = 2 := by simp [xStar, norm_smul, he0_norm]
    rw [congr_fun h0 0, Pi.zero_apply, norm_zero] at hn
    norm_num at hn
  have hdelta_ne : delta ≠ 0 := fun h0 ↦ by
    have hy0 : y 0 = (2 : ℝ) • e0 := by simp [y, xStar, noise]
    have hyn : ‖y 0‖ = 2 := by rw [hy0, norm_smul, Real.norm_eq_abs, he0_norm]; norm_num
    have hxHat0 : xHat 0 = (3 / 2 : ℝ) • e0 := by
      simp only [xHat, weightedBlockSoftThreshold_def, lam, w, mul_one]
      rw [hyn, hy0, show max (1 - (1 / 2 : ℝ) / 2) 0 = (3 / 4 : ℝ) by
        rw [max_eq_left (by norm_num)]; norm_num, smul_smul]
      norm_num
    have hd0 : ‖delta 0‖ = 1 / 2 := by
      have hsub : delta 0 = (-1 / 2 : ℝ) • e0 := by
        simp only [delta, Pi.sub_apply, hxHat0, xStar, ↓reduceIte]
        rw [← sub_smul]
        norm_num
      rw [hsub, norm_smul, Real.norm_eq_abs, he0_norm]
      norm_num
    rw [congr_fun h0 0, Pi.zero_apply, norm_zero] at hd0
    norm_num at hd0
  have hsupp : ∀ g ∉ S, xStar g = 0 := fun g hg ↦ by simp [xStar, show g ≠ 0 by simpa [S] using hg]
  have hw_pos : ∀ g : Fin 2, 0 < w g := fun _ ↦ zero_lt_one
  -- Step 2: Check dual score control, proximal optimality, RSC, and apply the oracle bounds.
  have hdual : groupLassoDualNorm w grad ≤ lam / 2 := by
    rw [groupLassoDualNorm_le_iff hw_pos]
    intro g
    by_cases hg : g = 0
    · subst hg
      rw [show grad 0 = 0 by simp [grad, y, noise], norm_zero]
      norm_num [lam, w]
    · have hg1 : grad g = (-1 / 8 : ℝ) • e0 := by
        simp only [grad, y, xStar, noise, Pi.add_apply, hg, ↓reduceIte, zero_add, zero_sub]
        rw [← neg_smul]
        norm_num
      rw [hg1, norm_smul, Real.norm_eq_abs, he0_norm]
      norm_num [lam, w]
  have hconv : ∀ d, 0 ≤ loss (xStar + d) - loss xStar - ∑ g : Fin 2, inner ℝ (grad g) (d g) :=
    fun d ↦ quadLoss_bregman_nonneg y xStar d
  have hopt : loss (xStar + delta) + lam * groupLassoNorm w (xStar + delta) ≤
      loss xStar + lam * groupLassoNorm w xStar := by
    rw [show xStar + delta = xHat from add_sub_cancel xStar xHat]
    exact isMinOn_groupLasso_prox (by norm_num [lam]) (fun _ ↦ zero_le_one) y xStar
  have hrsc : ∀ d, Real.sqrt (∑ g : Fin 2, ‖d g‖ ^ 2) ≤ 4 →
      ((1 : ℝ) / 2) * (∑ g : Fin 2, ‖d g‖ ^ 2) - 0 * groupLassoNorm w d ^ 2 ≤
        loss (xStar + d) - loss xStar - ∑ g : Fin 2, inner ℝ (grad g) (d g) := fun d _ ↦ by
    have hb : loss (xStar + d) - loss xStar - ∑ g : Fin 2, inner ℝ (grad g) (d g) =
        (1 / 2 : ℝ) * ∑ g : Fin 2, ‖d g‖ ^ 2 := quadLoss_bregman y xStar d
    rw [hb]
    linarith
  have hpsi : groupCompatibility S w = 1 := by
    rw [groupCompatibility_const_one]
    simp [S]
  have hcone := (groupLasso_cone_bound hw_pos hsupp (by norm_num [lam]) (hconv delta) hdual hopt).1
  have hrsc_bound := groupLasso_rsc_norm_sub_le hw_pos hsupp (lam := lam) (rad := 4)
    (kappa := 1) (tau := 0) (by norm_num [lam]) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hpsi]; norm_num) (by rw [hpsi]; norm_num [lam]) hconv
    (fun _ ht0 ht1 ↦ quadLoss_seg y xStar delta ht0 ht1) hdual hrsc hopt
  exact ⟨xStar, delta, loss, grad, hxStar_ne, hdelta_ne, hsupp, hopt, hdual, hcone, hrsc_bound⟩

/-- Sharpness of the dual-norm score hypothesis $\Omega^*(\mathrm{grad}) \le \lambda / 2$ in
`Optimization.groupLasso_cone_bound`: when an inactive-group score exceeds the penalty
threshold, the global M-estimator concentrates on $S^c$ and violates
$\Omega_{S^c}(\Delta) \le 3\,\Omega_S(\Delta)$. -/
theorem exists_cone_bound_failure_of_dualNorm_gt :
    let S : Finset (Fin 2) := {0}
    let w : Fin 2 → ℝ := fun _ ↦ 1
    ∃ (xStar delta : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (loss : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ)
      (grad : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      delta ≠ 0 ∧ (∀ g ∉ S, xStar g = 0) ∧
      (∀ d, 0 ≤ loss (xStar + d) - loss xStar - ∑ g : Fin 2, inner ℝ (grad g) (d g)) ∧
      (∀ x, loss (xStar + delta) + groupLassoNorm w (xStar + delta) ≤
        loss x + groupLassoNorm w x) ∧
      1 < groupLassoDualNorm w grad ∧
      ¬ (groupLassoNormOn Sᶜ w delta ≤ 3 * groupLassoNormOn S w delta) := by
  intro S w
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let xStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun g ↦ if g = 0 then 0 else (2 : ℝ) • e0
  let delta : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun g ↦ weightedBlockSoftThreshold 1 (y g)
  let loss : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ∑ g : Fin 2, ‖x g - y g‖ ^ 2
  let grad : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun g ↦ xStar g - y g
  -- Step 1: Evaluate the block soft-thresholding minimizer `delta = (0, e0)`.
  have hdelta0 : delta 0 = 0 := by simp [delta, y]
  have hdelta1 : delta 1 = e0 := by
    have hy1 : y 1 = (2 : ℝ) • e0 := by simp [y]
    have hyn1 : ‖y 1‖ = 2 := by rw [hy1, norm_smul, Real.norm_eq_abs, he0_norm]; norm_num
    simp only [delta, weightedBlockSoftThreshold_def]
    rw [hyn1, hy1, show max (1 - (1 : ℝ) / 2) 0 = (1 / 2 : ℝ) by
      rw [max_eq_left (by norm_num)]; norm_num, smul_smul]
    norm_num
  have hdelta_ne : delta ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 1
    rw [hdelta1, Pi.zero_apply] at h
    rw [h, norm_zero] at he0_norm
    norm_num at he0_norm
  -- Step 2: Verify convexity, global optimality, `1 < Ω*(grad)`, and cone-bound violation.
  have hconv : ∀ d, 0 ≤ loss (xStar + d) - loss xStar - ∑ g : Fin 2, inner ℝ (grad g) (d g) :=
    fun d ↦ quadLoss_bregman_nonneg y xStar d
  have hmin : ∀ x,
      loss (xStar + delta) + groupLassoNorm w (xStar + delta) ≤ loss x + groupLassoNorm w x :=
    fun x ↦ by
      simpa [xStar, loss, delta, one_mul] using
        isMinOn_groupLasso_prox (lam := 1) zero_le_one (w := w) (fun _ ↦ zero_le_one) y x
  have hdual_gt : 1 < groupLassoDualNorm w grad := by
    have hgrad1 : grad 1 = (-2 : ℝ) • e0 := by
      simp only [grad, xStar, Pi.zero_apply, zero_sub, y, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte]
      rw [← neg_smul]
    have hg1 : ‖grad 1‖ / w 1 = 2 := by
      rw [hgrad1, norm_smul, Real.norm_eq_abs, he0_norm]
      norm_num [w]
    linarith [div_le_groupLassoDualNorm w grad 1]
  have hcone_fail : ¬ (groupLassoNormOn Sᶜ w delta ≤ 3 * groupLassoNormOn S w delta) := by
    have hS : groupLassoNormOn S w delta = 0 := by
      simp [S, PaperLib.Optimization.groupLassoNormOn_singleton, hdelta0]
    have hSc : groupLassoNormOn Sᶜ w delta = 1 := by
      rw [show Sᶜ = ({1} : Finset (Fin 2)) by decide,
        PaperLib.Optimization.groupLassoNormOn_singleton, hdelta1, he0_norm]
      norm_num [w]
    rw [hS, hSc]
    norm_num
  exact ⟨xStar, delta, loss, grad, hdelta_ne, fun _ _ ↦ rfl, hconv, hmin, hdual_gt, hcone_fail⟩

end Benchmarks

end Optimization

namespace ProbabilityTheory

section SubgaussianBenchmark

/-- Concrete non-vacuous instantiation of
`ProbabilityTheory.measureReal_exists_norm_ge_of_isSubgaussianVec` on
`rademacherProductMeasure (Fin 2)` with almost-surely nonzero two-dimensional group scores. -/
theorem exists_fin2_subgaussian_groupScore_concentration :
    let μ := rademacherProductMeasure (Fin 2)
    let w : Fin 2 → ℝ := fun g ↦ if g = 0 then 1 else 2
    ∃ Z : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2),
      (∀ g : Fin 2, ¬ Z g =ᵐ[μ] 0) ∧
      (∀ g : Fin 2, IsSubgaussianVec (Z g) ⟨(w g * 1) ^ 2 / (4 : ℝ), by positivity⟩ μ) ∧
      let lam : ℝ := 2 * 6 * 1 *
        (Real.sqrt ((2 : ℝ) / 4) + Real.sqrt (Real.log (Fintype.card (Fin 2) : ℝ) / 4))
      μ.real {ω | ∃ g : Fin 2, (lam / 2) * w g ≤ ‖Z g ω‖} ≤
        Real.exp (-1 * (2 - 1 : ℝ) ^ 2 * (2 + Real.log (Fintype.card (Fin 2) : ℝ))) := by
  intro μ w
  let Z : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun g ω ↦ (w g / 2) • rademacherEuclideanVec (Fin 2) ω
  have hw_pos : ∀ g : Fin 2, 0 < w g := fun g ↦ by by_cases hg : g = 0 <;> simp [w, hg]
  have hZ_ne : ∀ g : Fin 2, ¬ Z g =ᵐ[μ] 0 := fun g hae ↦ by
    apply not_ae_eq_zero_rademacherEuclideanVec_fin_two
    filter_upwards [hae] with ω hω
    exact (smul_eq_zero.mp hω).resolve_left (div_ne_zero (hw_pos g).ne' two_ne_zero)
  have hZ_subG : ∀ g : Fin 2,
      IsSubgaussianVec (Z g) ⟨(w g * 1) ^ 2 / (4 : ℝ), by positivity⟩ μ := fun g ↦ by
    have hrad := (isSubgaussianVec_rademacherEuclideanVec (Fin 2)).const_smul (w g / 2)
    have hproxy : ‖w g / 2‖₊ ^ 2 * (1 : ℝ≥0) = ⟨(w g * 1) ^ 2 / (4 : ℝ), by positivity⟩ := by
      ext
      change (‖w g / 2‖₊ : ℝ) ^ 2 * 1 = (w g * 1) ^ 2 / 4
      rw [coe_nnNorm, Real.norm_eq_abs, sq_abs]
      ring
    exact hproxy ▸ hrad
  exact ⟨Z, hZ_ne, hZ_subG, measureReal_exists_norm_ge_of_isSubgaussianVec (μ := μ) (G := Fin 2)
    (d := fun _ ↦ 2) (m := 2) (n := 4) (fun _ ↦ le_rfl) (by norm_num) hw_pos
    (sigma := 1) (B := 6) (B' := 1) (xi := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Z hZ_subG⟩

end SubgaussianBenchmark

end ProbabilityTheory
