module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.ProjectionBody
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.Convex.L1Ball
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Canonical $\ell_q^n$ Unit Balls and Centered Regular Simplices

This module defines the canonical convex bodies in `EuclideanSpace ℝ (Fin n)` and in the
zero-sum hyperplane $\mathcal{H}_0 = \{x \in \mathbb{R}^{n + 1} \mid \sum_i x_i = 0\}$ needed for
explicit $L_p$-projection body formulas and normalized projection ratios:

- `ConvexBody.lpUnitBall`: the closed $\ell_q^n$ unit ball
  $B_q^n = \{x \in \mathbb{R}^n \mid \sum_{i = 1}^n |x_i|^q \le 1\}$ for $1 \le q < \infty$, with
  positive volume (`ConvexBody.volume_real_lpUnitBall_pos`), dual $\ell_{q^*}$ support function
  (`ConvexBody.innerSupportFun_lpUnitBall`), and coordinate hyperplane projection identity
  `ConvexBody.projArea_lpUnitBall_basis` ($\mathrm{vol}_{n - 1}(P_{e_i^\perp} B_q^n) =
  \mathrm{vol}_{n - 1}(B_q^{n - 1})$).
- `ConvexBody.linfUnitBall`: the closed $\ell_\infty^n$ unit cube
  $B_\infty^n = \{x \in \mathbb{R}^n \mid \forall i, |x_i| \le 1\} = [-1, 1]^n$, with exact
  support function (`ConvexBody.innerSupportFun_linfUnitBall`), volume $2^n$
  (`ConvexBody.volume_real_linfUnitBall`), and coordinate projection area
  (`ConvexBody.projArea_linfUnitBall_basis`).
- `ConvexBody.l1UnitBall`: the closed $\ell_1^n$ cross-polytope
  $B_1^n = \{x \in \mathbb{R}^n \mid \sum_{i = 1}^n |x_i| \le 1\}$, with exact support function
  (`ConvexBody.innerSupportFun_l1UnitBall`) and volume $2^n / n!$
  (`ConvexBody.volume_real_l1UnitBall`).
- `ConvexBody.zeroSumSubspace`: the $n$-dimensional subspace
  $\mathcal{H}_0 = \{x \in \mathbb{R}^{n + 1} \mid \sum_{i = 1}^{n + 1} x_i = 0\}$.
- `ConvexBody.centeredSimplex`: the centered regular $n$-simplex
  $\Delta_c^n = \{x \in \mathcal{H}_0 \mid \forall i, x_i \ge -1/(n + 1)\}$ of edge length
  $\sqrt{2}$, together with its unit outer facet normals (`ConvexBody.centeredSimplexNormal`),
  support-function values (`ConvexBody.innerSupportFun_centeredSimplex_normal`), and exact
  $n$-dimensional volume $\mathrm{vol}_n(\Delta_c^n) = \sqrt{n + 1} / n!$
  (`ConvexBody.volume_real_centeredSimplex`).

## Main declarations

- `ConvexBody.lpUnitBall`, `ConvexBody.innerSupportFun_lpUnitBall`,
  `ConvexBody.projArea_lpUnitBall_basis`, `ConvexBody.volume_real_lpUnitBall_pos`:
  $\ell_q^n$ unit ball API.
- `ConvexBody.linfUnitBall`, `ConvexBody.innerSupportFun_linfUnitBall`,
  `ConvexBody.volume_real_linfUnitBall`, `ConvexBody.projArea_linfUnitBall_basis`:
  $\ell_\infty^n$ unit cube API.
- `ConvexBody.l1UnitBall`, `ConvexBody.innerSupportFun_l1UnitBall`,
  `ConvexBody.volume_real_l1UnitBall`: $\ell_1^n$ cross-polytope API.
- `ConvexBody.zeroSumSubspace`, `ConvexBody.centeredSimplex`,
  `ConvexBody.centeredSimplexNormal`, `ConvexBody.innerSupportFun_centeredSimplex_normal`,
  `ConvexBody.volume_real_centeredSimplex`: zero-sum hyperplane and centered regular simplex API.
- `ConvexBody.lqPotential`, `ConvexBody.lqGrad`,
  `ConvexBody.outerNormal_lpUnitBall_eq_normalize_lqGrad`: smooth $\ell_q$ potential, gradient,
  and reduced-boundary outer normal API ($1 < q < \infty$).
-/

open MeasureTheory Metric Module Set TopologicalSpace Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Pointwise symmDiff Topology

namespace ConvexBody

public noncomputable section

/-! ### Private geometric helpers -/

/-- An affine hyperplane `{x | ⟪x, u⟫ = c}` has zero ambient Lebesgue measure for any nonzero
vector `u`. -/
private lemma volume_setOf_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : u ≠ 0) (c : ℝ) :
    (volume : Measure E) {x : E | ⟪x, u⟫_ℝ = c} = 0 := by
  let S : AffineSubspace ℝ E :=
    AffineSubspace.mk' ((c / ‖u‖ ^ 2) • u) (ℝ ∙ u)ᗮ
  have hS_eq : (S : Set E) = {x : E | ⟪x, u⟫_ℝ = c} := by
    ext x
    simp only [S, SetLike.mem_coe, AffineSubspace.mem_mk',
      vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, mem_ofPred_eq]
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [div_mul_cancel₀ _ hnorm, sub_eq_zero]
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : (c / ‖u‖ ^ 2) • u + u ∈ S := htop.symm ▸ trivial
    rw [← SetLike.mem_coe, hS_eq, mem_ofPred_eq, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hmem
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [div_mul_cancel₀ _ hnorm] at hmem
    linarith [pow_pos (norm_pos_iff.mpr hu) 2]
  rw [← hS_eq]
  exact Measure.addHaar_affineSubspace volume S hS_ne_top

/-- The canonical linear isometry equivalence identifying `(ℝ ∙ e_i)ᗮ ⊆ ℝ^{n + 1}` with `ℝ^n`
by deleting coordinate `i` via `Fin.succAbove`. -/
private def orthogonalSingleEquiv (n : ℕ) (i : Fin (n + 1)) :
    (ℝ ∙ (EuclideanSpace.single i (1 : ℝ)))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 (fun j : Fin n ↦ (y : EuclideanSpace ℝ (Fin (n + 1))) (i.succAbove j))
  map_add' y z := by ext j; rfl
  map_smul' c y := by ext j; rfl
  invFun z :=
    ⟨WithLp.toLp 2 (i.insertNth (0 : ℝ) (fun j : Fin n ↦ z j)), by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_single_right]
      simp⟩
  left_inv y := by
    ext k
    have hyi : (y : EuclideanSpace ℝ (Fin (n + 1))) i = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
    by_cases hk : k = i
    · subst hk; simp [hyi]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp
  right_inv z := by ext j; simp
  norm_map' y := by
    have hyi : (y : EuclideanSpace ℝ (Fin (n + 1))) i = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
    change ‖WithLp.toLp 2 (fun j : Fin n ↦ (y : EuclideanSpace ℝ (Fin (n + 1))) (i.succAbove j))‖ =
      ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_succAbove _ i, hyi, norm_zero, zero_pow two_ne_zero, zero_add]

/-! ### $\ell_q^n$ unit balls -/

section LpUnitBall

/-- The canonical closed $\ell_q^n$ unit ball
$B_q^n = \left\{x \in \mathbb{R}^n \;\middle|\; \sum_{i = 1}^n |x_i|^q \le 1\right\}$
for $1 \le q < \infty$, viewed as a `ConvexBody` in `EuclideanSpace ℝ (Fin n)`. -/
def lpUnitBall (n : ℕ) (q : ℝ) (hq : 1 ≤ q) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |x i| ^ q ≤ 1}
  convex' := by
    intro x hx y hy a b ha hb hab
    rw [mem_ofPred_eq]
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hconv := convexOn_rpow hq
    have hcoord : ∀ i : Fin n, |(a • x + b • y) i| ^ q ≤ a * |x i| ^ q + b * |y i| ^ q := by
      intro i
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      calc |a * x i + b * y i| ^ q
          ≤ (a * |x i| + b * |y i|) ^ q := Real.rpow_le_rpow (abs_nonneg _)
              ((abs_add_le _ _).trans_eq (by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])) hq_pos.le
        _ ≤ a * |x i| ^ q + b * |y i| ^ q :=
            hconv.2 (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) ha hb hab
    calc ∑ i : Fin n, |(a • x + b • y) i| ^ q
        ≤ ∑ i : Fin n, (a * |x i| ^ q + b * |y i| ^ q) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = a * (∑ i : Fin n, |x i| ^ q) + b * (∑ i : Fin n, |y i| ^ q) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (mem_ofPred_eq.mp hx) ha)
          (mul_le_mul_of_nonneg_left (mem_ofPred_eq.mp hy) hb)
      _ = 1 := by linarith
  isCompact' := by
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |x i| ^ q) := by
        fun_prop (disch := positivity)
      exact isClosed_le hcont continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt n, fun x hx ↦ ?_⟩
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have hcoord : ∀ i : Fin n, ‖x i‖ ^ 2 ≤ 1 := by
        intro i
        have hxi : |x i| ^ q ≤ 1 :=
          le_trans (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Finset.mem_univ i)) (mem_ofPred_eq.mp hx)
        have hle1 : |x i| ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have : (1 : ℝ) < |x i| ^ q := Real.one_lt_rpow hgt hq_pos
          linarith
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (x i)]
      calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (n : ℝ) := by simp
  nonempty' := ⟨0, by
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    simp [Real.zero_rpow hq_pos.ne']⟩

/-- Coercion of `ConvexBody.lpUnitBall` to a set. -/
@[simp, grind =]
theorem coe_lpUnitBall (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    (lpUnitBall n q hq : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |x i| ^ q ≤ 1} := by
  rfl

/-- Membership criterion for `ConvexBody.lpUnitBall`. -/
@[simp, grind =]
theorem mem_lpUnitBall {n : ℕ} {q : ℝ} {hq : 1 ≤ q} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpUnitBall n q hq ↔ ∑ i : Fin n, |x i| ^ q ≤ 1 := by
  rfl

/-- The origin belongs to the interior of `ConvexBody.lpUnitBall n q hq`. -/
theorem zero_mem_interior_lpUnitBall (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (lpUnitBall n q hq : Set (EuclideanSpace ℝ (Fin n))) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |x i| ^ q) := by
    fun_prop (disch := positivity)
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |x i| ^ q < 1} :=
    isOpen_lt hcont continuous_const
  have hsub : {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |x i| ^ q < 1} ⊆
      (lpUnitBall n q hq : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [coe_lpUnitBall]
    exact fun _ hx ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hx))
  exact interior_maximal hsub hopen (by simp [Real.zero_rpow hq_pos.ne'])

/-- The $\ell_q^n$ unit ball has strictly positive $n$-dimensional Lebesgue measure. -/
theorem volume_real_lpUnitBall_pos (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (lpUnitBall n q hq : Set _) := by
  have hfin : volume (lpUnitBall n q hq : Set (EuclideanSpace ℝ (Fin n))) ≠ ∞ :=
    (lpUnitBall n q hq).isBounded.measure_lt_top.ne
  have hpos : 0 < volume (lpUnitBall n q hq : Set (EuclideanSpace ℝ (Fin n))) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨0, zero_mem_interior_lpUnitBall n q hq⟩)
      (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' hfin

/-- For $1 < q < \infty$ with Hölder conjugate $q^* = q / (q - 1)$, the support function of
`ConvexBody.lpUnitBall n q hq` is the dual $\ell_{q^*}$ norm
$h_{B_q^n}(u) = \left(\sum_{i = 1}^n |u_i|^{q^*}\right)^{1 / q^*}$. -/
theorem innerSupportFun_lpUnitBall (n : ℕ) {q : ℝ} (hq : 1 < q)
    (u : EuclideanSpace ℝ (Fin n)) :
    (lpUnitBall n q hq.le).innerSupportFun u =
      (∑ i : Fin n, |u i| ^ (q / (q - 1))) ^ ((q - 1) / q) := by
  set q' : ℝ := q / (q - 1)
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hq'_pos : 0 < q' := div_pos hq_pos hqm1
  have hconj : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    dsimp only [q']
    field_simp
    ring
  have hinv : q'⁻¹ = (q - 1) / q := by
    dsimp only [q']; rw [inv_div]
  rw [← hinv]
  refine le_antisymm ?_ ?_
  · refine innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hsum_le : ∑ i : Fin n, u i * x i ≤ ∑ i : Fin n, |x i| * |u i| :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ |x i|) (fun i ↦ |u i|) hconj
    simp_rw [abs_abs, one_div] at hholder
    have hx_pow : (∑ i : Fin n, |x i| ^ q) ^ q⁻¹ ≤ 1 :=
      Real.rpow_le_one (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (mem_lpUnitBall.mp hx) (inv_nonneg.mpr hq_pos.le)
    calc ∑ i : Fin n, u i * x i ≤ ∑ i : Fin n, |x i| * |u i| := hsum_le
      _ ≤ (∑ i : Fin n, |x i| ^ q) ^ q⁻¹ * (∑ i : Fin n, |u i| ^ q') ^ q'⁻¹ := hholder
      _ ≤ 1 * (∑ i : Fin n, |u i| ^ q') ^ q'⁻¹ :=
          mul_le_mul_of_nonneg_right hx_pow
            (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      _ = (∑ i : Fin n, |u i| ^ q') ^ q'⁻¹ := one_mul _
  · by_cases hu : u = 0
    · subst hu
      simp [Real.zero_rpow hq'_pos.ne', Real.zero_rpow (inv_ne_zero hq'_pos.ne')]
    · set S : ℝ := ∑ i : Fin n, |u i| ^ q'
      have hS_pos : 0 < S := by
        have hex : ∃ i : Fin n, u i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hu (by ext i; exact hall i)
        obtain ⟨i₀, hi₀⟩ := hex
        exact lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi₀) q')
          (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀))
      -- Maximize `⟪x, u⟫` at `x_i = sign(u_i) |u_i|^{q' - 1} / S^{1/q}`.
      let x : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun i : Fin n ↦
          (if 0 ≤ u i then (1 : ℝ) else -1) * |u i| ^ (q' - 1) * S ^ (-q⁻¹))
      have hqm1_eq : (q' - 1) * q = q' := by
        dsimp only [q']; field_simp; ring
      have hx_mem : x ∈ lpUnitBall n q hq.le := by
        rw [mem_lpUnitBall]
        have hterm : ∀ i : Fin n, |x i| ^ q = |u i| ^ q' * S⁻¹ := fun i ↦ by
          have habs : |x i| = |u i| ^ (q' - 1) * S ^ (-q⁻¹) := by
            change |(if 0 ≤ u i then (1 : ℝ) else -1) * |u i| ^ (q' - 1) * S ^ (-q⁻¹)| = _
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              abs_of_nonneg (Real.rpow_nonneg hS_pos.le _)]
            split_ifs <;> simp
          rw [habs, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg hS_pos.le _),
            ← Real.rpow_mul (abs_nonneg _), hqm1_eq,
            ← Real.rpow_mul hS_pos.le, neg_mul, inv_mul_cancel₀ hq_pos.ne', Real.rpow_neg_one]
        simp_rw [hterm]
        rw [← Finset.sum_mul, mul_inv_cancel₀ hS_pos.ne']
      have hinner : ⟪x, u⟫_ℝ = S ^ q'⁻¹ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        have hterm : ∀ i : Fin n, u i * x i = |u i| ^ q' * S ^ (-q⁻¹) := fun i ↦ by
          change u i * ((if 0 ≤ u i then (1 : ℝ) else -1) * |u i| ^ (q' - 1) * S ^ (-q⁻¹)) = _
          have hsign : u i * (if 0 ≤ u i then (1 : ℝ) else -1) = |u i| := by
            split_ifs with h
            · rw [mul_one, abs_of_nonneg h]
            · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
          have hmul : u i * ((if 0 ≤ u i then (1 : ℝ) else -1) * |u i| ^ (q' - 1) * S ^ (-q⁻¹)) =
              (u i * (if 0 ≤ u i then (1 : ℝ) else -1)) * |u i| ^ (q' - 1) * S ^ (-q⁻¹) := by ring
          rw [hmul, hsign]
          by_cases hui : u i = 0
          · simp [hui, Real.zero_rpow hq'_pos.ne']
          · rw [← Real.rpow_one_add' (abs_nonneg _) (by linarith : (1 : ℝ) + (q' - 1) ≠ 0),
              add_sub_cancel]
        have hsum_eq : (∑ i : Fin n, u.ofLp i * (star x.ofLp) i) =
            ∑ i : Fin n, |u i| ^ q' * S ^ (-q⁻¹) :=
          Finset.sum_congr rfl fun i _ ↦ by simpa using hterm i
        rw [hsum_eq, ← Finset.sum_mul]
        calc S * S ^ (-q⁻¹) = S ^ (1 : ℝ) * S ^ (-q⁻¹) := by rw [Real.rpow_one]
          _ = S ^ (1 + -q⁻¹) := (Real.rpow_add hS_pos 1 (-q⁻¹)).symm
          _ = S ^ q'⁻¹ := by
              congr 1
              have hinv_add := hconj.inv_add_inv_eq_one
              linarith
      exact hinner ▸ (lpUnitBall n q hq.le).inner_le_innerSupportFun u hx_mem

/-- Coordinate hyperplane projection area of `ConvexBody.lpUnitBall (n + 1) q hq`: projecting
$B_q^{n + 1}$ orthogonally onto the coordinate hyperplane $e_i^\perp$ produces an isometric copy
of $B_q^n$, so `projArea` at $e_i$ equals $\mathrm{vol}_n(B_q^n)$. -/
theorem projArea_lpUnitBall_basis (n : ℕ) (q : ℝ) (hq : 1 ≤ q) (i : Fin (n + 1)) :
    (lpUnitBall (n + 1) q hq).projArea (EuclideanSpace.single i (1 : ℝ)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (lpUnitBall n q hq : Set _) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [projArea_def]
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  rw [hnorm, one_mul]
  let e := orthogonalSingleEquiv n i
  have hpre : e ⁻¹' (lpUnitBall n q hq : Set (EuclideanSpace ℝ (Fin n))) =
      Subtype.val ⁻¹'
        ((ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.starProjection ''
          (lpUnitBall (n + 1) q hq : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    ext y
    simp only [mem_preimage, SetLike.mem_coe, mem_lpUnitBall, mem_image]
    have hyi : (y : EuclideanSpace ℝ (Fin (n + 1))) i = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      rw [EuclideanSpace.inner_single_right] at h
      simpa using h
    constructor
    · intro hy
      refine ⟨(y : EuclideanSpace ℝ (Fin (n + 1))), ?_,
        Submodule.starProjection_eq_self_iff.mpr y.property⟩
      rw [Fin.sum_univ_succAbove _ i, hyi, abs_zero, Real.zero_rpow hq_pos.ne', zero_add]
      exact hy
    · rintro ⟨x, hx, hxy⟩
      have hcoord : ∀ j : Fin n,
          (y : EuclideanSpace ℝ (Fin (n + 1))) (i.succAbove j) = x (i.succAbove j) := by
        intro j
        have hsub : x - (y : EuclideanSpace ℝ (Fin (n + 1))) ∈
            ℝ ∙ (EuclideanSpace.single i (1 : ℝ)) := by
          rw [← hxy]
          have hmem := (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.sub_starProjection_mem_orthogonal x
          rwa [Submodule.orthogonal_orthogonal] at hmem
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
        have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v (i.succAbove j)) ht
        have hsing : (EuclideanSpace.single i (1 : ℝ)) (i.succAbove j) = 0 := by
          simp [Fin.succAbove_ne]
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hsing, mul_zero] at hk
        linarith
      change ∑ j : Fin n, |(y : EuclideanSpace ℝ (Fin (n + 1))) (i.succAbove j)| ^ q ≤ 1
      simp_rw [hcoord]
      rw [Fin.sum_univ_succAbove _ i] at hx
      linarith [Real.rpow_nonneg (abs_nonneg (x i)) q]
  rw [← hpre, measureReal_def, measureReal_def,
    e.measurePreserving.measure_preimage
      (lpUnitBall n q hq).isClosed.measurableSet.nullMeasurableSet]

/-- The $\ell_q$ potential $\Phi(x) = \sum_{i = 1}^n |x_i|^q$ on `EuclideanSpace ℝ (Fin n)`. -/
def lqPotential (n : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i| ^ q

/-- Explicit unfolding of `ConvexBody.lqPotential`. -/
theorem lqPotential_def (n : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lqPotential n q x = ∑ i : Fin n, |x i| ^ q := by
  rfl

/-- The explicit gradient vector field $G_i(x) = q |x_i|^{q - 1} \mathrm{sign}(x_i)$ of
`ConvexBody.lqPotential n q` ($q > 1$). -/
def lqGrad (n : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ q * |x i| ^ (q - 1) * Real.sign (x i)

/-- Explicit unfolding of `ConvexBody.lqGrad`. -/
theorem lqGrad_def (n : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lqGrad n q x = WithLp.toLp 2 fun i : Fin n ↦ q * |x i| ^ (q - 1) * Real.sign (x i) := by
  rfl

private lemma hasDerivAt_abs_rpow_eq_sign {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * |t| ^ (q - 1) * Real.sign t) t := by
  have hd := hasDerivAt_abs_rpow t hq
  convert hd using 1
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < |t| := abs_pos.mpr ht.ne
    have hteq : t = -|t| := by rw [abs_of_neg ht, neg_neg]
    rw [Real.sign_of_neg ht, mul_neg_one]
    calc -(q * |t| ^ (q - 1)) = -(q * (|t| ^ (q - 2) * |t| ^ (1 : ℝ))) := by
          rw [← Real.rpow_add hpos]; ring_nf
      _ = q * |t| ^ (q - 2) * -|t| := by rw [Real.rpow_one]; ring
      _ = q * |t| ^ (q - 2) * t := by rw [← hteq]
  · rw [Real.sign_zero, mul_zero, mul_zero]
  · have hteq : t = |t| := (abs_of_pos ht).symm
    rw [Real.sign_of_pos ht, mul_one]
    calc q * |t| ^ (q - 1) = q * (|t| ^ (q - 2) * |t| ^ (1 : ℝ)) := by
          rw [← Real.rpow_add (abs_pos.mpr ht.ne')]; ring_nf
      _ = q * |t| ^ (q - 2) * |t| := by rw [Real.rpow_one, mul_assoc]
      _ = q * |t| ^ (q - 2) * t := by rw [← hteq]

/-- Continuity of $t \mapsto q |t|^{q - 1} \mathrm{sign}(t)$ for $q > 1$. -/
theorem continuous_abs_rpow_sub_one_sign {q : ℝ} (hq : 1 < q) :
    Continuous fun t : ℝ ↦ q * |t| ^ (q - 1) * Real.sign t := by
  have hd : ∀ t, (deriv (fun s : ℝ ↦ |s| ^ q) t) = q * |t| ^ (q - 1) * Real.sign t :=
    fun t ↦ (hasDerivAt_abs_rpow_eq_sign hq t).deriv
  simp_rw [← hd]
  have h1 : ContDiff ℝ 1 (fun s : ℝ ↦ ‖s‖ ^ q) := contDiff_norm_rpow hq
  simpa only [Real.norm_eq_abs] using h1.continuous_deriv le_rfl

/-- Fréchet derivative of `ConvexBody.lqPotential` for $q > 1$. -/
theorem hasFDerivAt_lqPotential {n : ℕ} {q : ℝ} (hq : 1 < q) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lqPotential n q) (innerSL ℝ (lqGrad n q x)) x := by
  let p_i : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hp_apply : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin n)), p_i i v = v i := fun _ _ ↦ rfl
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ |y i| ^ q)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (q * |x i| ^ (q - 1) * Real.sign (x i))).comp (p_i i)) x := fun i ↦
    ((hasDerivAt_abs_rpow_eq_sign hq (p_i i x)).hasFDerivAt).comp x (p_i i).hasFDerivAt
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  convert hsum using 1
  · ext y; simp [lqPotential]
  · ext v
    simp only [sum_apply, ContinuousLinearMap.comp_apply, hp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, lqGrad]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Continuity of `ConvexBody.lqPotential` for $q > 1$. -/
theorem continuous_lqPotential (n : ℕ) {q : ℝ} (hq : 1 < q) :
    Continuous (lqPotential n q) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq.le
  unfold lqPotential
  fun_prop (disch := positivity)

/-- Continuity of `ConvexBody.lqGrad` for $q > 1$. -/
theorem continuous_lqGrad (n : ℕ) {q : ℝ} (hq : 1 < q) :
    Continuous (lqGrad n q) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact (continuous_abs_rpow_sub_one_sign hq).comp
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous

/-- Positive $(q - 1)$-homogeneity of `ConvexBody.lqGrad`. -/
theorem lqGrad_smul {n : ℕ} {q : ℝ} {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin n)) :
    lqGrad n q (r • x) = r ^ (q - 1) • lqGrad n q x := by
  ext i
  simp only [lqGrad, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr,
    Real.mul_rpow hr.le (abs_nonneg _)]
  have hsign : Real.sign (r * x i) = Real.sign (x i) := by
    rcases lt_trichotomy (x i) 0 with h | h | h
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hr h), Real.sign_of_neg h]
    · rw [h, mul_zero, Real.sign_zero]
    · rw [Real.sign_of_pos (mul_pos hr h), Real.sign_of_pos h]
  rw [hsign]; ring

/-- On the topological boundary of $B_q^n$ ($q > 1$), the $\ell_q$ potential equals $1$. -/
theorem lqPotential_eq_one_of_mem_frontier {n : ℕ} {q : ℝ} (hq : 1 < q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (lpUnitBall n q hq.le : Set _)) :
    lqPotential n q x = 1 := by
  have hcl : x ∈ (lpUnitBall n q hq.le : Set _) := by
    have h1 := hx.1; rwa [(lpUnitBall n q hq.le).isClosed.closure_eq] at h1
  have hle : lqPotential n q x ≤ 1 := by simpa [lqPotential] using hcl
  by_contra hne
  have hlt : lqPotential n q x < 1 := lt_of_le_of_ne hle hne
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | lqPotential n q y < 1} :=
    isOpen_lt (continuous_lqPotential n hq) continuous_const
  have hsub : {y : EuclideanSpace ℝ (Fin n) | lqPotential n q y < 1} ⊆
      (lpUnitBall n q hq.le : Set _) := fun y hy ↦ by
    rw [SetLike.mem_coe, mem_lpUnitBall]; exact le_of_lt hy
  exact hx.2 (mem_interior.mpr ⟨_, hsub, hopen, hlt⟩)

/-- Whenever $\Phi(x) > 0$ ($q > 1$), the gradient `lqGrad n q x` is nonzero. -/
theorem lqGrad_ne_zero_of_lqPotential_pos {n : ℕ} {q : ℝ} (hq : 1 < q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < lqPotential n q x) :
    lqGrad n q x ≠ 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.ne'
  have hxi : x i ≠ 0 := fun h0 ↦ hi (by simp [h0, Real.zero_rpow hq0.ne'])
  intro hg
  have hgi : (lqGrad n q x) i = 0 := by rw [hg]; simp
  simp only [lqGrad] at hgi
  exact mul_ne_zero
    (mul_ne_zero hq0.ne' (Real.rpow_pos_of_pos (abs_pos.mpr hxi) _).ne')
    (mt Real.sign_eq_zero_iff.mp hxi) hgi

/-- Support function of $B_q^n$ evaluated at the gradient `lqGrad n q x` ($q > 1$). -/
theorem innerSupportFun_lqGrad {n : ℕ} {q : ℝ} (hq : 1 < q) (x : EuclideanSpace ℝ (Fin n)) :
    (lpUnitBall n q hq.le).innerSupportFun (lqGrad n q x) =
      q * (lqPotential n q x) ^ ((q - 1) / q) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [innerSupportFun_lpUnitBall n hq]
  have hterm : ∀ i : Fin n, |(lqGrad n q x) i| ^ (q / (q - 1)) =
      q ^ (q / (q - 1)) * |x i| ^ q := fun i ↦ by
    dsimp only [lqGrad]
    by_cases hxi : x i = 0
    · simp [hxi, Real.zero_rpow hq1.ne', Real.zero_rpow (div_pos hq0 hq1).ne',
        Real.zero_rpow hq0.ne']
    · have hsign : |Real.sign (x i)| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero (x i) hxi with h | h <;> simp [h]
      rw [abs_mul, abs_mul, hsign, mul_one, abs_of_pos hq0,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.mul_rpow hq0.le (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq1.ne']
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hq0.le _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hq0.le,
    show q / (q - 1) * ((q - 1) / q) = 1 by field_simp [hq1.ne', hq0.ne'],
    Real.rpow_one, lqPotential]

/-- For $n \ge 2$ and $q > 1$, at every reduced-boundary point of $B_q^n$ the BV outer unit normal
equals the normalized gradient $\nabla \Phi(x) / \|\nabla \Phi(x)\|_2$. -/
theorem outerNormal_lpUnitBall_eq_normalize_lqGrad {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 < q)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      (lpUnitBall n q hq.le : Set _)) :
    TauCeti.outerNormal volume ⊤ (lpUnitBall n q hq.le : Set _) x =
      ‖lqGrad n q x‖⁻¹ • lqGrad n q x := by
  have hfront : x ∈ frontier (lpUnitBall n q hq.le : Set _) := by
    simpa using TauCeti.reducedBoundary_subset_frontier hx
  have hPhi1 : lqPotential n q x = 1 := lqPotential_eq_one_of_mem_frontier hq hfront
  have hg_ne : lqGrad n q x ≠ 0 :=
    lqGrad_ne_zero_of_lqPotential_pos hq (by rw [hPhi1]; exact zero_lt_one)
  have hgnorm_pos : 0 < ‖lqGrad n q x‖ := norm_pos_iff.mpr hg_ne
  set w : EuclideanSpace ℝ (Fin n) := ‖lqGrad n q x‖⁻¹ • lqGrad n q x
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgnorm_pos.le),
      inv_mul_cancel₀ hgnorm_pos.ne']
  set ν := TauCeti.outerNormal volume ⊤ (lpUnitBall n q hq.le : Set _) x
  have hν_norm : ‖ν‖ = 1 := TauCeti.norm_outerNormal hx
  by_contra hne
  have hlt_inner : ⟪w, ν⟫_ℝ < 1 := by
    by_contra hge; push Not at hge
    have hcs : ⟪w, ν⟫_ℝ ≤ 1 := by
      calc ⟪w, ν⟫_ℝ ≤ |⟪w, ν⟫_ℝ| := le_abs_self _
        _ ≤ ‖w‖ * ‖ν‖ := abs_real_inner_le_norm w ν
        _ = 1 := by rw [hw_norm, hν_norm, mul_one]
    have hnorm_sub : ‖ν - w‖ ^ 2 = 0 := by
      rw [norm_sub_pow_two_real, hν_norm, hw_norm, real_inner_comm w ν, le_antisymm hcs hge]; ring
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub)))
  let y₀ : EuclideanSpace ℝ (Fin n) := ((1 : ℝ) / 2) • (w - ν)
  have hy₀_ν : ⟪y₀, ν⟫_ℝ < 0 := by
    simp only [y₀, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hν_norm,
      one_pow]; linarith
  have hy₀_w : 0 < ⟪y₀, w⟫_ℝ := by
    simp only [y₀, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hw_norm,
      one_pow]; rw [real_inner_comm w ν]; linarith
  have hy₀_ball : y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
    rw [mem_ball_zero_iff]
    calc ‖y₀‖ = (1 / 2 : ℝ) * ‖w - ν‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (‖w‖ + ‖ν‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le w ν) (by positivity)
      _ < 2 := by rw [hw_norm, hν_norm]; norm_num
  have hpos : (0 : ℝ≥0∞) < (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ({y | ⟪y, ν⟫_ℝ < 0 ∧ 0 < ⟪y, w⟫_ℝ} ∩ Metric.closedBall 0 2) := by
    have hopen : IsOpen ({y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫_ℝ < 0} ∩
        ({y | 0 < ⟪y, w⟫_ℝ} ∩ Metric.ball 0 2)) :=
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
          Metric.isOpen_ball)
    refine (hopen.measure_pos volume ⟨y₀, hy₀_ν, hy₀_w, hy₀_ball⟩).trans_le
      (measure_mono fun y hy ↦ ⟨⟨hy.1, hy.2.1⟩, Metric.ball_subset_closedBall hy.2.2⟩)
  have hsupp_half : ∀ r : ℝ, 0 < r → ∀ y : EuclideanSpace ℝ (Fin n),
      x + r • y ∈ (lpUnitBall n q hq.le : Set _) → ⟪y, w⟫_ℝ ≤ 0 := by
    intro r hr y hy
    have hcurve : HasDerivAt (fun s : ℝ ↦ x + s • (r • y)) (r • y) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r • y)).const_add x
    have hd : HasDerivAt (fun s : ℝ ↦ lqPotential n q (x + s • (r • y)))
        ⟪lqGrad n q x, r • y⟫_ℝ (0 : ℝ) := by
      have hf := hasFDerivAt_lqPotential hq (x + (0 : ℝ) • (r • y))
      simpa only [Function.comp_def, innerSL_apply_apply, zero_smul, add_zero] using
        hf.comp_hasDerivAt (0 : ℝ) hcurve
    have hslope : ∀ s : ℝ, 0 < s → s ≤ 1 →
        (lqPotential n q (x + s • (r • y)) - lqPotential n q x) / s ≤ 0 := by
      intro s hs hs1
      have hmem_s : x + s • (r • y) ∈ (lpUnitBall n q hq.le : Set _) := by
        have hcomb : x + s • (r • y) = (1 - s) • x + s • (x + r • y) := by module
        rw [hcomb]
        have hxK : x ∈ (lpUnitBall n q hq.le : Set _) := by
          have h1 := hfront.1
          rwa [(lpUnitBall n q hq.le).isClosed.closure_eq] at h1
        exact (lpUnitBall n q hq.le).convex hxK hy (sub_nonneg.mpr hs1) hs.le (by ring)
      have hle1 : lqPotential n q (x + s • (r • y)) ≤ 1 := by simpa [lqPotential] using hmem_s
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hPhi1]) hs.le
    have hderiv_le : ⟪lqGrad n q x, r • y⟫_ℝ ≤ 0 := by
      have hsub_nhds : Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun s hs ↦ hs.1
      have htend := hd.tendsto_slope_zero_right.mono_left (nhdsWithin_mono 0 hsub_nhds)
      have : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioo zero_ne_one])
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [smul_eq_mul, div_eq_inv_mul] using hslope s hs.1 hs.2.le
    rw [real_inner_smul_right, real_inner_comm] at hderiv_le
    simpa [w, real_inner_smul_right] using mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr hgnorm_pos.le) (nonpos_of_mul_nonpos_right hderiv_le hr)
  have hfinrank : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_euclideanSpace_fin]
  have hblow := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
    hfinrank hx (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2)
  refine not_le_of_gt hpos (ge_of_tendsto hblow ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact measure_mono fun y ⟨⟨hyν, hyw⟩, hyB⟩ ↦
    ⟨Or.inr ⟨hyν, fun hmem ↦ not_le_of_gt hyw (hsupp_half r hr y hmem)⟩, hyB⟩

end LpUnitBall

/-! ### $\ell_\infty^n$ unit cube -/

section LinfUnitBall

/-- The canonical closed $\ell_\infty^n$ unit ball (hypercube)
$B_\infty^n = [-1, 1]^n = \{x \in \mathbb{R}^n \mid \forall i, |x_i| \le 1\}$, viewed as a
`ConvexBody` in `EuclideanSpace ℝ (Fin n)`. -/
def linfUnitBall (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1}
  convex' := by
    have hEq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} =
        ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| ≤ 1} := by
      ext x; simp
    rw [hEq]
    refine convex_iInter fun i ↦ ?_
    intro x hx y hy a b ha hb hab
    rw [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (mem_ofPred_eq.mp hx) ha)
          (mul_le_mul_of_nonneg_left (mem_ofPred_eq.mp hy) hb)
      _ = 1 := by linarith
  isCompact' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hEq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} =
          ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| ≤ 1} := by ext x; simp
      rw [hEq]
      exact isClosed_iInter fun i ↦
        isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt n, fun x hx ↦ ?_⟩
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hi := (mem_ofPred_eq.mp hx) i
            rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x i)]
        _ = (n : ℝ) := by simp
  nonempty' := ⟨0, by simp⟩

/-- Coercion of `ConvexBody.linfUnitBall` to a set. -/
@[simp, grind =]
theorem coe_linfUnitBall (n : ℕ) :
    (linfUnitBall n : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} := by
  rfl

/-- Membership criterion for `ConvexBody.linfUnitBall`. -/
@[simp, grind =]
theorem mem_linfUnitBall {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ linfUnitBall n ↔ ∀ i : Fin n, |x i| ≤ 1 := by
  rfl

/-- The origin belongs to the interior of `ConvexBody.linfUnitBall n`. -/
theorem zero_mem_interior_linfUnitBall (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (linfUnitBall n : Set (EuclideanSpace ℝ (Fin n))) := by
  have hopen : IsOpen (⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| < 1}) :=
    isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const
  have hsub : (⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| < 1}) ⊆
      (linfUnitBall n : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [coe_linfUnitBall]
    exact fun _ hx ↦ mem_ofPred_eq.mpr fun i ↦ le_of_lt (mem_ofPred_eq.mp (mem_iInter.mp hx i))
  exact interior_maximal hsub hopen (by simp)

/-- The support function of `ConvexBody.linfUnitBall n` is the $\ell_1$ norm
$h_{B_\infty^n}(u) = \sum_{i = 1}^n |u_i|$. -/
@[simp]
theorem innerSupportFun_linfUnitBall (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    (linfUnitBall n).innerSupportFun u = ∑ i : Fin n, |u i| := by
  refine le_antisymm ?_ ?_
  · refine innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    calc ∑ i : Fin n, u i * x i ≤ ∑ i : Fin n, |u i * x i| :=
          Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : Fin n, |u i| * |x i| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin n, |u i| * 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (mem_linfUnitBall.mp hx i) (abs_nonneg _)
      _ = ∑ i : Fin n, |u i| := by simp_rw [mul_one]
  · let x : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n ↦ if 0 ≤ u i then (1 : ℝ) else -1)
    have hx : x ∈ linfUnitBall n := by
      rw [mem_linfUnitBall]
      intro i
      change |if 0 ≤ u i then (1 : ℝ) else -1| ≤ 1
      split_ifs <;> norm_num
    have hinner : ⟪x, u⟫_ℝ = ∑ i : Fin n, |u i| := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change u i * (if 0 ≤ u i then (1 : ℝ) else -1) = |u i|
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    exact hinner ▸ (linfUnitBall n).inner_le_innerSupportFun u hx

/-- The $n$-dimensional Lebesgue measure of the unit cube `ConvexBody.linfUnitBall n` is $2^n$. -/
theorem volume_real_linfUnitBall (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (linfUnitBall n : Set _) = (2 : ℝ) ^ n := by
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      (linfUnitBall n : Set (EuclideanSpace ℝ (Fin n))) =
      Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp [abs_le, Pi.le_def, forall_and]
  rw [measureReal_def,
    ← hmp.measure_preimage (linfUnitBall n).isClosed.measurableSet.nullMeasurableSet,
    hpre, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_two]

/-- Coordinate hyperplane projection area of `ConvexBody.linfUnitBall (n + 1)`: projecting
$B_\infty^{n + 1}$ onto $e_i^\perp$ gives an isometric copy of $B_\infty^n$, with volume $2^n$. -/
theorem projArea_linfUnitBall_basis (n : ℕ) (i : Fin (n + 1)) :
    (linfUnitBall (n + 1)).projArea (EuclideanSpace.single i (1 : ℝ)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (linfUnitBall n : Set _) := by
  rw [projArea_def]
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  rw [hnorm, one_mul]
  let e := orthogonalSingleEquiv n i
  have hpre : e ⁻¹' (linfUnitBall n : Set (EuclideanSpace ℝ (Fin n))) =
      Subtype.val ⁻¹'
        ((ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.starProjection ''
          (linfUnitBall (n + 1) : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    ext y
    simp only [mem_preimage, SetLike.mem_coe, mem_linfUnitBall, mem_image]
    have hyi : (y : EuclideanSpace ℝ (Fin (n + 1))) i = 0 := by
      have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      rw [EuclideanSpace.inner_single_right] at h
      simpa using h
    constructor
    · intro hy
      refine ⟨(y : EuclideanSpace ℝ (Fin (n + 1))), ?_,
        Submodule.starProjection_eq_self_iff.mpr y.property⟩
      intro k
      by_cases hk : k = i
      · subst hk; simp [hyi]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        exact hy j
    · rintro ⟨x, hx, hxy⟩ j
      have hsub : x - (y : EuclideanSpace ℝ (Fin (n + 1))) ∈
          ℝ ∙ (EuclideanSpace.single i (1 : ℝ)) := by
        rw [← hxy]
        have hmem := (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.sub_starProjection_mem_orthogonal x
        rwa [Submodule.orthogonal_orthogonal] at hmem
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v (i.succAbove j)) ht
      have hsing : (EuclideanSpace.single i (1 : ℝ)) (i.succAbove j) = 0 := by
        simp [Fin.succAbove_ne]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hsing, mul_zero] at hk
      have heq : (y : EuclideanSpace ℝ (Fin (n + 1))) (i.succAbove j) = x (i.succAbove j) := by
        linarith
      change |(y : EuclideanSpace ℝ (Fin (n + 1))) (i.succAbove j)| ≤ 1
      rw [heq]
      exact hx (i.succAbove j)
  rw [← hpre, measureReal_def, measureReal_def,
    e.measurePreserving.measure_preimage (linfUnitBall n).isClosed.measurableSet.nullMeasurableSet]

end LinfUnitBall

/-! ### $\ell_1^n$ cross-polytope -/

section L1UnitBall

/-- The canonical closed $\ell_1^n$ unit ball (cross-polytope)
$B_1^n = \left\{x \in \mathbb{R}^n \;\middle|\; \sum_{i = 1}^n |x_i| \le 1\right\}$, defined as
`ConvexBody.lpUnitBall n 1 le_rfl`. -/
def l1UnitBall (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  lpUnitBall n 1 le_rfl

/-- Explicit unfolding of `ConvexBody.l1UnitBall`. -/
theorem l1UnitBall_def (n : ℕ) : l1UnitBall n = lpUnitBall n 1 le_rfl := by
  rfl

/-- Coercion of `ConvexBody.l1UnitBall` to a set. -/
@[simp, grind =]
theorem coe_l1UnitBall (n : ℕ) :
    (l1UnitBall n : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |x i| ≤ 1} := by
  ext x
  simp [l1UnitBall]

/-- Membership criterion for `ConvexBody.l1UnitBall`. -/
@[simp, grind =]
theorem mem_l1UnitBall {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ l1UnitBall n ↔ ∑ i : Fin n, |x i| ≤ 1 := by
  simp [l1UnitBall]

/-- The origin belongs to the interior of `ConvexBody.l1UnitBall n`. -/
theorem zero_mem_interior_l1UnitBall (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (l1UnitBall n : Set (EuclideanSpace ℝ (Fin n))) :=
  zero_mem_interior_lpUnitBall n 1 le_rfl

/-- The support function of `ConvexBody.l1UnitBall (n + 1)` is the $\ell_\infty$ norm
$h_{B_1^{n + 1}}(u) = \sup_{i} |u_i|$. -/
@[simp]
theorem innerSupportFun_l1UnitBall (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (l1UnitBall (n + 1)).innerSupportFun u =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ |u i|)
  refine le_antisymm ?_ ?_
  · refine innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    have hM_nn : 0 ≤ M :=
      le_trans (abs_nonneg (u 0)) (Finset.le_sup' (fun i ↦ |u i|) (Finset.mem_univ 0))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    calc ∑ i : Fin (n + 1), u i * x i ≤ ∑ i : Fin (n + 1), |u i * x i| :=
          Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : Fin (n + 1), |u i| * |x i| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin (n + 1), M * |x i| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_univ i))
            (abs_nonneg _)
      _ = M * ∑ i : Fin (n + 1), |x i| := (Finset.mul_sum _ _ _).symm
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (mem_l1UnitBall.mp hx) hM_nn
      _ = M := mul_one M
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ |u i|)
    let s : ℝ := if 0 ≤ u i₀ then 1 else -1
    have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    let x : EuclideanSpace ℝ (Fin (n + 1)) := s • EuclideanSpace.single i₀ 1
    have hx : x ∈ l1UnitBall (n + 1) := by
      rw [mem_l1UnitBall]
      have hsum : ∑ i : Fin (n + 1), |x i| = |s| := by
        rw [Finset.sum_eq_single i₀]
        · simp [x]
        · intro j _ hji; simp [x, hji]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum, hs_abs]
    have hinner : ⟪x, u⟫_ℝ = M := by
      rw [show x = s • EuclideanSpace.single i₀ 1 from rfl, real_inner_smul_left,
        EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [show M = |u i₀| from hi₀]
      dsimp only [s]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    exact hinner ▸ (l1UnitBall (n + 1)).inner_le_innerSupportFun u hx

/-- The $n$-dimensional Lebesgue measure of the cross-polytope `ConvexBody.l1UnitBall n` is
$2^n / n!$. -/
theorem volume_real_l1UnitBall (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (l1UnitBall n : Set _) =
      (2 : ℝ) ^ n / (n.factorial : ℝ) := by
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      (l1UnitBall n : Set (EuclideanSpace ℝ (Fin n))) =
      TauCeti.l1Ball (Fin n) := by
    ext x; simp [TauCeti.mem_l1Ball]
  rw [measureReal_def,
    ← hmp.measure_preimage (l1UnitBall n).isClosed.measurableSet.nullMeasurableSet,
    hpre, TauCeti.volume_l1Ball, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]

end L1UnitBall

/-! ### Zero-sum hyperplane and centered regular simplex -/

section CenteredSimplex

/-- The zero-sum Euclidean hyperplane
$\mathcal{H}_0 = \left\{x \in \mathbb{R}^m \;\middle|\; \sum_{i = 1}^m x_i = 0\right\}$,
realized as the orthogonal complement of the all-ones vector in `EuclideanSpace ℝ (Fin m)`. -/
def zeroSumSubspace (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  (ℝ ∙ (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))))ᗮ

/-- Membership criterion for `ConvexBody.zeroSumSubspace`. -/
@[simp, grind =]
theorem mem_zeroSumSubspace {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ zeroSumSubspace m ↔ ∑ i : Fin m, x i = 0 := by
  rw [zeroSumSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp

/-- The dimension of `ConvexBody.zeroSumSubspace (n + 1)` is `n`. -/
@[simp]
theorem finrank_zeroSumSubspace (n : ℕ) :
    finrank ℝ (zeroSumSubspace (n + 1)) = n := by
  have hone_ne : (WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) h
    simp at this
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton hone_ne

/-- The centered regular $n$-simplex
$$\Delta_c^n = \Delta_n - \mathrm{bar}(\Delta_n)
  = \left\{x \in \mathcal{H}_0 \;\middle|\; \forall i \in \{1, \dots, n + 1\},\;
    x_i \ge -\frac{1}{n + 1}\right\}$$
of side length $\sqrt{2}$, viewed intrinsically as a `ConvexBody` in
`zeroSumSubspace (n + 1)`. -/
def centeredSimplex (n : ℕ) : ConvexBody (zeroSumSubspace (n + 1)) where
  carrier := {x : zeroSumSubspace (n + 1) |
    ∀ i : Fin (n + 1), -(1 / ((n : ℝ) + 1)) ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) i}
  convex' := by
    intro x hx y hy a b ha hb hab i
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hxi := (mem_ofPred_eq.mp hx) i
    have hyi := (mem_ofPred_eq.mp hy) i
    calc -(1 / ((n : ℝ) + 1)) = (a + b) * (-(1 / ((n : ℝ) + 1))) := by rw [hab, one_mul]
      _ = a * (-(1 / ((n : ℝ) + 1))) + b * (-(1 / ((n : ℝ) + 1))) := add_mul a b _
      _ ≤ a * (x : EuclideanSpace ℝ (Fin (n + 1))) i +
            b * (y : EuclideanSpace ℝ (Fin (n + 1))) i :=
          add_le_add (mul_le_mul_of_nonneg_left hxi ha) (mul_le_mul_of_nonneg_left hyi hb)
  isCompact' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hEq : {x : zeroSumSubspace (n + 1) |
          ∀ i : Fin (n + 1), -(1 / ((n : ℝ) + 1)) ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) i} =
          ⋂ i : Fin (n + 1), {x : zeroSumSubspace (n + 1) |
            -(1 / ((n : ℝ) + 1)) ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) i} := by ext x; simp
      rw [hEq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const
        ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt (n + 1), fun x hx ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      have hcoord : ∀ i : Fin (n + 1), |(x : EuclideanSpace ℝ (Fin (n + 1))) i| ≤ 1 := by
        intro i
        have hlow := (mem_ofPred_eq.mp hx) i
        have hsum : ∑ j : Fin (n + 1), (x : EuclideanSpace ℝ (Fin (n + 1))) j = 0 :=
          mem_zeroSumSubspace.mp x.property
        have herase : -((n : ℝ) / ((n : ℝ) + 1)) ≤
            ∑ j ∈ Finset.univ.erase i, (x : EuclideanSpace ℝ (Fin (n + 1))) j := by
          calc -((n : ℝ) / ((n : ℝ) + 1))
              = (n : ℝ) * (-(1 / ((n : ℝ) + 1))) := by ring
            _ = ∑ _ ∈ Finset.univ.erase i, -(1 / ((n : ℝ) + 1)) := by simp
            _ ≤ ∑ j ∈ Finset.univ.erase i, (x : EuclideanSpace ℝ (Fin (n + 1))) j :=
                Finset.sum_le_sum fun j _ ↦ (mem_ofPred_eq.mp hx) j
        have hxi_eq : (x : EuclideanSpace ℝ (Fin (n + 1))) i =
            -∑ j ∈ Finset.univ.erase i, (x : EuclideanSpace ℝ (Fin (n + 1))) j := by
          linarith [Finset.add_sum_erase Finset.univ
            (fun j ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) j) (Finset.mem_univ i)]
        have hup : (x : EuclideanSpace ℝ (Fin (n + 1))) i ≤ 1 := by
          have : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        have hlow1 : -1 ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) i := by
          have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        exact abs_le.mpr ⟨hlow1, hup⟩
      change ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤ Real.sqrt (n + 1)
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i : Fin (n + 1), ‖(x : EuclideanSpace ℝ (Fin (n + 1))) i‖ ^ 2
          ≤ ∑ _ : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            nlinarith [hcoord i, abs_nonneg ((x : EuclideanSpace ℝ (Fin (n + 1))) i)]
        _ = (n : ℝ) + 1 := by simp [Nat.cast_add, Nat.cast_one]
  nonempty' := ⟨0, fun _ ↦ by
    simp only [one_div, ZeroMemClass.coe_zero, PiLp.zero_apply, Left.neg_nonpos_iff, inv_nonneg]
    positivity⟩

/-- Coercion of `ConvexBody.centeredSimplex` to a set. -/
@[simp, grind =]
theorem coe_centeredSimplex (n : ℕ) :
    (centeredSimplex n : Set (zeroSumSubspace (n + 1))) =
      {x : zeroSumSubspace (n + 1) |
        ∀ i : Fin (n + 1), -(1 / ((n : ℝ) + 1)) ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) i} := by
  rfl

/-- Membership criterion for `ConvexBody.centeredSimplex`. -/
@[simp, grind =]
theorem mem_centeredSimplex {n : ℕ} {x : zeroSumSubspace (n + 1)} :
    x ∈ centeredSimplex n ↔
      ∀ i : Fin (n + 1), -(1 / ((n : ℝ) + 1)) ≤ (x : EuclideanSpace ℝ (Fin (n + 1))) i := by
  rfl

/-- The origin (barycenter) lies in the interior of `ConvexBody.centeredSimplex n`. -/
theorem zero_mem_interior_centeredSimplex (n : ℕ) :
    (0 : zeroSumSubspace (n + 1)) ∈
      interior (centeredSimplex n : Set (zeroSumSubspace (n + 1))) := by
  have hopen : IsOpen (⋂ i : Fin (n + 1), {x : zeroSumSubspace (n + 1) |
      -(1 / ((n : ℝ) + 1)) < (x : EuclideanSpace ℝ (Fin (n + 1))) i}) :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal)
  have hsub : (⋂ i : Fin (n + 1), {x : zeroSumSubspace (n + 1) |
      -(1 / ((n : ℝ) + 1)) < (x : EuclideanSpace ℝ (Fin (n + 1))) i}) ⊆
      (centeredSimplex n : Set (zeroSumSubspace (n + 1))) := by
    rw [coe_centeredSimplex]
    exact fun _ hx ↦ mem_ofPred_eq.mpr fun i ↦ le_of_lt (mem_ofPred_eq.mp (mem_iInter.mp hx i))
  refine interior_maximal hsub hopen ?_
  rw [mem_iInter]
  intro i
  rw [mem_ofPred_eq]
  simp only [ZeroMemClass.coe_zero, PiLp.zero_apply, neg_lt_zero]
  positivity

/-- The $i$-th unit outer normal to the centered regular simplex $\Delta_c^n$ inside
`zeroSumSubspace (n + 1)`:
$$u_i = \sqrt{\frac{n + 1}{n}} \left(-e_i + \frac{1}{n + 1} \mathbf{1}\right).$$ -/
def centeredSimplexNormal (n : ℕ) (i : Fin (n + 1)) : zeroSumSubspace (n + 1) :=
  ⟨Real.sqrt (((n : ℝ) + 1) / n) •
      (-EuclideanSpace.single i (1 : ℝ) +
        (1 / ((n : ℝ) + 1)) • WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))),
    by
      rw [mem_zeroSumSubspace]
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsingle : ∑ j : Fin (n + 1), (EuclideanSpace.single i (1 : ℝ)) j = 1 := by
        rw [Finset.sum_eq_single i] <;> simp +contextual
      rw [hsingle]
      have h0 : -(1 : ℝ) + 1 / ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * 1) = 0 := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
      change Real.sqrt (((n : ℝ) + 1) / n) *
          (-(1 : ℝ) + 1 / ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * 1)) = 0
      rw [h0, mul_zero]⟩

/-- Diagonal coordinate of `ConvexBody.centeredSimplexNormal n i`. -/
@[simp]
theorem coe_centeredSimplexNormal_self (n : ℕ) (i : Fin (n + 1)) :
    (centeredSimplexNormal n i : EuclideanSpace ℝ (Fin (n + 1))) i =
      Real.sqrt (((n : ℝ) + 1) / n) * (-1 + 1 / ((n : ℝ) + 1)) := by
  simp [centeredSimplexNormal]; ring

/-- Off-diagonal coordinate of `ConvexBody.centeredSimplexNormal n i`. -/
theorem coe_centeredSimplexNormal_of_ne (n : ℕ) {i j : Fin (n + 1)} (hji : j ≠ i) :
    (centeredSimplexNormal n i : EuclideanSpace ℝ (Fin (n + 1))) j =
      Real.sqrt (((n : ℝ) + 1) / n) * (1 / ((n : ℝ) + 1)) := by
  simp [centeredSimplexNormal, hji]

/-- Inner product of any vector `a ∈ zeroSumSubspace (n + 1)` with the `i`-th unit outer normal:
$\langle a, u_i \rangle = -\sqrt{\frac{n + 1}{n}} \, a_i$. -/
theorem inner_centeredSimplexNormal {n : ℕ} (a : zeroSumSubspace (n + 1)) (i : Fin (n + 1)) :
    ⟪a, centeredSimplexNormal n i⟫_ℝ =
      -Real.sqrt (((n : ℝ) + 1) / n) * (a : EuclideanSpace ℝ (Fin (n + 1))) i := by
  change ⟪(a : EuclideanSpace ℝ (Fin (n + 1))), (centeredSimplexNormal n i :
    EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ = _
  simp only [centeredSimplexNormal, real_inner_smul_right, inner_add_right, inner_neg_right,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
  have hone : ⟪(a : EuclideanSpace ℝ (Fin (n + 1))),
      WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simpa using mem_zeroSumSubspace.mp a.property
  rw [hone, mul_zero, add_zero]; ring

/-- For $n \ge 1$, each `centeredSimplexNormal n i` is a unit vector in
`zeroSumSubspace (n + 1)`. -/
theorem norm_centeredSimplexNormal {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    ‖centeredSimplexNormal n i‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ‖centeredSimplexNormal n i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_centeredSimplexNormal, coe_centeredSimplexNormal_self]
    have hmul : -Real.sqrt (((n : ℝ) + 1) / n) *
        (Real.sqrt (((n : ℝ) + 1) / n) * (-1 + 1 / ((n : ℝ) + 1))) =
        (Real.sqrt (((n : ℝ) + 1) / n)) ^ 2 * (1 - 1 / ((n : ℝ) + 1)) := by ring
    rw [hmul, Real.sq_sqrt (by positivity)]; field_simp; ring
  nlinarith [norm_nonneg (centeredSimplexNormal n i)]

/-- For $n \ge 1$, the outer normals `centeredSimplexNormal n` are pairwise distinct. -/
theorem injective_centeredSimplexNormal {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (centeredSimplexNormal n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt (((n : ℝ) + 1) / n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  intro i j hij
  by_contra hne
  have hi := congrArg (fun v : zeroSumSubspace (n + 1) ↦
    (v : EuclideanSpace ℝ (Fin (n + 1))) i) hij
  rw [coe_centeredSimplexNormal_self, coe_centeredSimplexNormal_of_ne n hne] at hi
  linarith [mul_left_cancel₀ hsqrt_ne hi]

/-- For $n \ge 1$, the support value of `centeredSimplex n` at its $i$-th unit outer normal is
$h_{\Delta_c^n}(u_i) = \frac{1}{\sqrt{n (n + 1)}}$. -/
@[simp]
theorem innerSupportFun_centeredSimplex_normal {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (centeredSimplex n).innerSupportFun (centeredSimplexNormal n i) =
      1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hval : Real.sqrt (((n : ℝ) + 1) / n) * (1 / ((n : ℝ) + 1)) =
      1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le]
    have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    field_simp; linarith
  rw [← hval]
  refine le_antisymm (innerSupportFun_le_iff.mpr fun x hx ↦ ?_) ?_
  · rw [inner_centeredSimplexNormal]
    nlinarith [mem_centeredSimplex.mp hx i, Real.sqrt_nonneg (((n : ℝ) + 1) / n)]
  · obtain ⟨j, hji⟩ : ∃ j : Fin (n + 1), j ≠ i := by
      by_cases hi0 : i = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp [hi0] at this⟩
      · exact ⟨0, Ne.symm hi0⟩
    let v : zeroSumSubspace (n + 1) :=
      ⟨EuclideanSpace.single j (1 : ℝ) -
          (1 / ((n : ℝ) + 1)) • WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ)), by
        rw [mem_zeroSumSubspace]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hsingle : ∑ k : Fin (n + 1), (EuclideanSpace.single j (1 : ℝ)) k = 1 := by
          rw [Finset.sum_eq_single j] <;> simp +contextual
        rw [hsingle]
        change (1 : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 0
        rw [Nat.cast_add, Nat.cast_one]; field_simp; ring⟩
    have hv_mem : v ∈ centeredSimplex n := fun k ↦ by
      by_cases hkj : k = j <;> simp [v, hkj]
    have hv_inner : ⟪v, centeredSimplexNormal n i⟫_ℝ =
        Real.sqrt (((n : ℝ) + 1) / n) * (1 / ((n : ℝ) + 1)) := by
      rw [inner_centeredSimplexNormal, show (v : EuclideanSpace ℝ (Fin (n + 1))) i =
        -(1 / ((n : ℝ) + 1)) by simp [v, Ne.symm hji]]; ring
    exact hv_inner ▸ (centeredSimplex n).inner_le_innerSupportFun _ hv_mem

/-- Intrinsic $m$-dimensional volume of the centered regular simplex $\Delta_c^m$ in
`zeroSumSubspace (m + 1)`:
$$\mathrm{vol}_m(\Delta_c^m) = \frac{\sqrt{m + 1}}{m!}.$$ -/
theorem volume_real_centeredSimplex (m : ℕ) :
    (volume : Measure (zeroSumSubspace (m + 1))).real (centeredSimplex m : Set _) =
      Real.sqrt ((m : ℝ) + 1) / (m.factorial : ℝ) := by
  set N : ℝ := (m : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  let ones : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ (1 : ℝ))
  let e : EuclideanSpace ℝ (Fin (m + 1)) := (Real.sqrt N)⁻¹ • ones
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrtN_pos), EuclideanSpace.norm_eq]
    have hsum : ∑ _ : Fin (m + 1), ‖(1 : ℝ)‖ ^ 2 = N := by simp [N, Nat.cast_add, Nat.cast_one]
    rw [hsum, inv_mul_cancel₀ hsqrtN_pos.ne']
  have hspan_eq : (ℝ ∙ e)ᗮ = zeroSumSubspace (m + 1) := by
    rw [zeroSumSubspace,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hsqrtN_pos.ne'))]
  let T : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x | (∀ i : Fin (m + 1), 0 ≤ x i) ∧ ∑ i : Fin (m + 1), x i ≤ 1}
  have hT_meas : MeasurableSet T := by
    have hEq : T = (⋂ i : Fin (m + 1), {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x i}) ∩
        {x : EuclideanSpace ℝ (Fin (m + 1)) | ∑ i : Fin (m + 1), x i ≤ 1} := by
      ext x; simp [T]
    rw [hEq]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
      (PiLp.continuous_apply 2 _ i).measurable).inter
      (measurableSet_le (Finset.measurable_sum _ fun i _ ↦
        (PiLp.continuous_apply 2 _ i).measurable) measurable_const)
  have hvol_T : volume T = ENNReal.ofReal (1 / ((m + 1).factorial : ℝ)) := by
    let T' : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      {x | (∀ i : Fin (m + 1), 0 < x i) ∧ ∑ i : Fin (m + 1), x i ≤ 1}
    have hT'_meas : MeasurableSet T' := by
      have hEq : T' = (⋂ i : Fin (m + 1), {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 < x i}) ∩
          {x : EuclideanSpace ℝ (Fin (m + 1)) | ∑ i : Fin (m + 1), x i ≤ 1} := by
        ext x; simp [T']
      rw [hEq]
      exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
        (PiLp.continuous_apply 2 _ i).measurable).inter
        (measurableSet_le (Finset.measurable_sum _ fun i _ ↦
          (PiLp.continuous_apply 2 _ i).measurable) measurable_const)
    have hT_diff_null : volume (T \ T') = 0 := by
      have hsub : T \ T' ⊆ ⋃ i : Fin (m + 1),
          {x : EuclideanSpace ℝ (Fin (m + 1)) | ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0} := by
        intro x ⟨⟨hx0, hxs⟩, hxnot⟩
        rw [mem_iUnion]
        by_contra hall
        push Not at hall
        apply hxnot
        refine ⟨fun i ↦ lt_of_le_of_ne (hx0 i) ?_, hxs⟩
        intro h0
        apply hall i
        rw [mem_ofPred_eq, EuclideanSpace.inner_single_right]
        simp [h0]
      exact measure_mono_null hsub (measure_iUnion_null fun i ↦
        volume_setOf_inner_eq_zero (by
          intro h
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i) h
          simp at this) 0)
    have hvol_T_eq_T' : volume T = volume T' := by
      have hsubT : T' ⊆ T := fun x hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2⟩
      have hunion : T = T' ∪ (T \ T') := (union_sdiff_cancel hsubT).symm
      rw [hunion, measure_union disjoint_sdiff_self_right (hT_meas.diff hT'_meas),
        hT_diff_null, add_zero]
    let flip : (Fin (m + 1) → Bool) →
        (EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) := fun ε ↦
      { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (if ε i then (1 : ℝ) else -1) * x i)
        map_add' := fun x y ↦ by ext i; simp [mul_add]
        map_smul' := fun c x ↦ by
          ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (if ε i then (1 : ℝ) else -1) * x i)
        left_inv := fun x ↦ by
          ext i; simp only [← mul_assoc]
          cases ε i <;> simp
        right_inv := fun x ↦ by
          ext i; simp only [← mul_assoc]
          cases ε i <;> simp
        norm_map' := fun x ↦ by
          simp only [EuclideanSpace.norm_eq]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          cases ε i <;> simp }
    have hdisj : Pairwise fun ε₁ ε₂ : Fin (m + 1) → Bool ↦
        Disjoint (flip ε₁ '' T') (flip ε₂ '' T') := by
      intro ε₁ ε₂ hne
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      apply hne; ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i) hxy
      simp only [flip, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp] at hi
      have hxp := hx.1 i
      have hyp := hy.1 i
      cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp_all <;> linarith
    have hunion_sub : (⋃ ε : Fin (m + 1) → Bool, flip ε '' T') ⊆
        (l1UnitBall (m + 1) : Set _) := by
      rintro _ hx
      obtain ⟨ε, x, hxT', rfl⟩ := mem_iUnion.mp hx
      rw [SetLike.mem_coe, mem_l1UnitBall]
      have habs : ∀ i : Fin (m + 1), |(flip ε x) i| = x i := fun i ↦ by
        simp only [flip, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp, abs_mul, abs_of_pos (hxT'.1 i)]
        cases ε i <;> simp
      simp_rw [habs]
      exact hxT'.2
    have hdiff_l1 : volume ((l1UnitBall (m + 1) : Set _) \
        ⋃ ε : Fin (m + 1) → Bool, flip ε '' T') = 0 := by
      have hsub : (l1UnitBall (m + 1) : Set _) \
          (⋃ ε : Fin (m + 1) → Bool, flip ε '' T') ⊆
          ⋃ i : Fin (m + 1), {x : EuclideanSpace ℝ (Fin (m + 1)) |
            ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0} := by
        intro x ⟨hxB, hxnot⟩
        rw [mem_iUnion]
        by_contra hall
        push Not at hall
        have hne0 : ∀ i, x i ≠ 0 := fun i h0 ↦ hall i (by
          rw [mem_ofPred_eq, EuclideanSpace.inner_single_right]; simp [h0])
        apply hxnot
        rw [mem_iUnion]
        let ε : Fin (m + 1) → Bool := fun i ↦ decide (0 < x i)
        refine ⟨ε, WithLp.toLp 2 (fun i ↦ |x i|),
          ⟨fun i ↦ abs_pos.mpr (hne0 i), mem_l1UnitBall.mp hxB⟩, ?_⟩
        ext i
        simp only [flip, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp, ε]
        rcases lt_or_gt_of_ne (hne0 i) with hneg | hpos
        · simp [not_lt.mpr hneg.le, abs_of_neg hneg]
        · simp [hpos, abs_of_pos hpos]
      exact measure_mono_null hsub (measure_iUnion_null fun i ↦
        volume_setOf_inner_eq_zero (by
          intro h
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v i) h
          simp at this) 0)
    have hl1_vol : volume (l1UnitBall (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      rw [← ENNReal.ofReal_toReal (l1UnitBall (m + 1)).isBounded.measure_lt_top.ne]
      exact congrArg ENNReal.ofReal (volume_real_l1UnitBall (m + 1))
    have hsum_vol : volume (l1UnitBall (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
        (2 : ℝ≥0∞) ^ (m + 1) * volume T' := by
      have hmeas_im : ∀ ε, MeasurableSet (flip ε '' T') := fun ε ↦
        (flip ε).toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
          hT'_meas
      have hunion_eq : (l1UnitBall (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
          (⋃ ε, flip ε '' T') ∪
            ((l1UnitBall (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) \
              ⋃ ε, flip ε '' T') :=
        (union_sdiff_cancel hunion_sub).symm
      rw [hunion_eq, measure_union disjoint_sdiff_self_right
          ((l1UnitBall (m + 1)).isClosed.measurableSet.diff (MeasurableSet.iUnion hmeas_im)),
        hdiff_l1, add_zero, measure_iUnion hdisj hmeas_im]
      have him_eq : ∀ ε, volume (flip ε '' T') = volume T' := fun ε ↦ by
        have hEq : flip ε '' T' = (flip ε).symm ⁻¹' T' := by
          ext x
          exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨(flip ε).symm x, hx, by simp⟩⟩
        rw [hEq]
        exact (flip ε).symm.measurePreserving.measure_preimage hT'_meas.nullMeasurableSet
      simp_rw [him_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hvol_T_eq_T']
    rw [hl1_vol, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat] at hsum_vol
    have h2ne0 : ((2 : ℝ≥0∞) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2netop : ((2 : ℝ≥0∞) ^ (m + 1)) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [one_div]
    exact (ENNReal.mul_right_inj h2ne0 h2netop).mp hsum_vol.symm
  have hslice_eq : volume T =
      volume (centeredSimplex m : Set (zeroSumSubspace (m + 1))) *
        ENNReal.ofReal (1 / (N * Real.sqrt N)) := by
    let iso : (ℝ ∙ e)ᗮ ≃ₗᵢ[ℝ] zeroSumSubspace (m + 1) :=
      LinearIsometryEquiv.ofEq (ℝ ∙ e)ᗮ (zeroSumSubspace (m + 1)) hspan_eq
    have hcav : volume T =
        ∫⁻ t : ℝ, volume {y : zeroSumSubspace (m + 1) |
          (y : EuclideanSpace ℝ (Fin (m + 1))) + t • e ∈ T} := by
      rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he_norm hT_meas.nullMeasurableSet]
      refine lintegral_congr fun t ↦ ?_
      have hpre : iso ⁻¹' {y : zeroSumSubspace (m + 1) |
          (y : EuclideanSpace ℝ (Fin (m + 1))) + t • e ∈ T} =
          {y : (ℝ ∙ e)ᗮ | (y : EuclideanSpace ℝ (Fin (m + 1))) + t • e ∈ T} := by
        ext y; rfl
      rw [← hpre]
      have hmeas_sec : MeasurableSet {y : zeroSumSubspace (m + 1) |
          (y : EuclideanSpace ℝ (Fin (m + 1))) + t • e ∈ T} :=
        hT_meas.preimage (continuous_subtypeVal.add continuous_const).measurable
      exact iso.measurePreserving.measure_preimage hmeas_sec.nullMeasurableSet
    have hsec : ∀ᵐ t : ℝ ∂volume,
        volume {y : zeroSumSubspace (m + 1) |
          (y : EuclideanSpace ℝ (Fin (m + 1))) + t • e ∈ T} =
        (Ioc (0 : ℝ) (1 / Real.sqrt N)).indicator
          (fun t ↦ ENNReal.ofReal ((t * Real.sqrt N) ^ m) *
            volume (centeredSimplex m : Set (zeroSumSubspace (m + 1)))) t := by
      have hnot0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hnot0] with t ht0
      set s : ℝ := t * Real.sqrt N
      have hcoord : ∀ y : zeroSumSubspace (m + 1), ∀ i : Fin (m + 1),
          ((y : EuclideanSpace ℝ (Fin (m + 1))) + t • e) i =
            (y : EuclideanSpace ℝ (Fin (m + 1))) i + s / N := fun y i ↦ by
        simp only [e, ones, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one, s]
        congr 1
        have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
        calc t * (Real.sqrt N)⁻¹
            = (t * Real.sqrt N) / (Real.sqrt N * Real.sqrt N) := by field_simp
          _ = t * Real.sqrt N / N := by rw [hsq]
      have hsum_coord : ∀ y : zeroSumSubspace (m + 1),
          ∑ i : Fin (m + 1), ((y : EuclideanSpace ℝ (Fin (m + 1))) + t • e) i = s := fun y ↦ by
        simp_rw [hcoord y]
        rw [Finset.sum_add_distrib, mem_zeroSumSubspace.mp y.property, zero_add, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : ((m + 1 : ℕ) : ℝ) = N := by simp [N, Nat.cast_add, Nat.cast_one]
        rw [this, mul_div_cancel₀ _ hN_pos.ne']
      by_cases ht : t ∈ Ioc (0 : ℝ) (1 / Real.sqrt N)
      · rw [indicator_of_mem ht]
        have ht_pos : 0 < t := ht.1
        have hs_pos : 0 < s := mul_pos ht_pos hsqrtN_pos
        have hs_le1 : s ≤ 1 :=
          (mul_le_mul_of_nonneg_right ht.2 hsqrtN_pos.le).trans_eq
            (one_div_mul_cancel hsqrtN_pos.ne')
        have hset_eq : {y : zeroSumSubspace (m + 1) |
            (y : EuclideanSpace ℝ (Fin (m + 1))) + t • e ∈ T} =
            s • (centeredSimplex m : Set (zeroSumSubspace (m + 1))) := by
          ext y
          rw [mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hs_pos.ne', coe_centeredSimplex,
            mem_ofPred_eq]
          change ((∀ i : Fin (m + 1), 0 ≤ ((y : EuclideanSpace ℝ (Fin (m + 1))) + t • e) i) ∧
              ∑ i : Fin (m + 1), ((y : EuclideanSpace ℝ (Fin (m + 1))) + t • e) i ≤ 1) ↔
            ∀ i : Fin (m + 1), -(1 / N) ≤ (s⁻¹ • y : EuclideanSpace ℝ (Fin (m + 1))) i
          rw [hsum_coord y, and_iff_left hs_le1]
          simp only [hcoord y, PiLp.smul_apply, smul_eq_mul]
          refine forall_congr' fun i ↦ ?_
          constructor <;> intro hi
          · have h1 := mul_le_mul_of_nonneg_left (neg_le_iff_add_nonneg.mpr hi)
              (inv_nonneg.mpr hs_pos.le)
            have h2 : s⁻¹ * -(s / N) = -(1 / N) := by field_simp
            linarith
          · have := mul_le_mul_of_nonneg_left hi hs_pos.le
            rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, mul_neg, mul_one_div] at this
            linarith
        rw [hset_eq,
          Measure.addHaar_smul volume s (centeredSimplex m : Set (zeroSumSubspace (m + 1))),
          finrank_zeroSumSubspace m, abs_of_pos (pow_pos hs_pos m)]
      · rw [indicator_of_notMem ht]
        have hempty : {y : zeroSumSubspace (m + 1) |
            (y : EuclideanSpace ℝ (Fin (m + 1))) + t • e ∈ T} = ∅ := by
          ext y
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro ⟨hy0, hys⟩
          rw [hsum_coord y] at hys
          have hs_nn : 0 ≤ s := by
            rw [← hsum_coord y]
            exact Finset.sum_nonneg fun i _ ↦ hy0 i
          have ht_pos : 0 < t :=
            lt_of_le_of_ne (nonneg_of_mul_nonneg_left hs_nn hsqrtN_pos) ht0.symm
          have ht_le : t ≤ 1 / Real.sqrt N := (le_div_iff₀ hsqrtN_pos).mpr hys
          exact ht ⟨ht_pos, ht_le⟩
        rw [hempty, measure_empty]
    rw [hcav, lintegral_congr_ae hsec, lintegral_indicator measurableSet_Ioc,
      lintegral_mul_const _ (by fun_prop), mul_comm]
    congr 1
    have hint : IntegrableOn (fun t : ℝ ↦ (t * Real.sqrt N) ^ m) (Ioc 0 (1 / Real.sqrt N)) :=
      (((continuous_id.mul continuous_const).pow m).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        pow_nonneg (mul_nonneg ht.1.le hsqrtN_pos.le) m)]
    congr 1
    rw [← intervalIntegral.integral_of_le (by positivity)]
    have hftc : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ ↦ (x * Real.sqrt N) ^ (m + 1) / (N * Real.sqrt N))
          ((t * Real.sqrt N) ^ m) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.sqrt N) (Real.sqrt N) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.sqrt N)
      have h2 := (h1.pow (m + 1)).div_const (N * Real.sqrt N)
      convert h2 using 1
      have hN_eq : ((m + 1 : ℕ) : ℝ) = N := by simp [N, Nat.cast_add, Nat.cast_one]
      rw [Nat.add_sub_cancel, hN_eq]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hftc t)
      (((continuous_id.mul continuous_const).pow m).intervalIntegrable _ _)]
    rw [one_div_mul_cancel hsqrtN_pos.ne', one_pow, zero_mul, zero_pow (Nat.succ_ne_zero m),
      zero_div, sub_zero]
  have hfin : volume (centeredSimplex m : Set (zeroSumSubspace (m + 1))) ≠ ∞ :=
    (centeredSimplex m).isBounded.measure_lt_top.ne
  rw [hvol_T] at hslice_eq
  have hreal := congrArg ENNReal.toReal hslice_eq
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  change 1 / ((m + 1).factorial : ℝ) =
    (volume : Measure (zeroSumSubspace (m + 1))).real (centeredSimplex m : Set _) *
      (1 / (N * Real.sqrt N)) at hreal
  have hfac : ((m + 1).factorial : ℝ) = N * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; simp [N, Nat.cast_add, Nat.cast_one]
  have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [hfac] at hreal
  have hmul : 1 / (N * (m.factorial : ℝ)) * (N * Real.sqrt N) =
      (volume : Measure (zeroSumSubspace (m + 1))).real (centeredSimplex m : Set _) *
        (1 / (N * Real.sqrt N)) * (N * Real.sqrt N) :=
    congrArg (fun z : ℝ ↦ z * (N * Real.sqrt N)) hreal
  rw [mul_assoc, one_div_mul_cancel (by positivity), mul_one] at hmul
  rw [← hmul]
  field_simp

end CenteredSimplex

end

end ConvexBody
