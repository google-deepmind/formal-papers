module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Circumcenter
public import TauCeti.Analysis.Sobolev.W1p.Convex
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Simplicial $W^{2,\infty}$ Representatives and Anisotropic $P^1$ Lagrange Interpolation

This module develops simplex altitude–diameter geometry, nodal $P^1$ Lagrange interpolation,
canonical $C^{1,1}$ representatives of $W^{2,\infty}$ functions up to simplex vertices and faces,
and the general $d$-dimensional anisotropic $h_T^2 / \bar{h}_T$ $W^{1,\infty}$ gradient
interpolation error bound under standard Lean axioms:

1. **Simplex open interior, minimal altitude, and Euclidean height**: `simplexOpenInterior`
   (convex and nonempty for $d \ge 1$), `simplexMinAltitude`, identification
   `simplexAltitude T i = T.height i`, maximum-edge formula for `Metric.diam T.closedInterior`,
   `diam_closedInterior_le_two_mul_circumradius`, and `simplexMinAltitude T ≤ Metric.diam ...`.
2. **Vertex $P^1$ Lagrange interpolant and $C^{1,1}$ Sobolev representatives**:
   `simplexLinearInterp` with nodal Kronecker property, affine reproduction, constant gradient
   formula, and anchor-vertex Taylor remainder identity
   `sum_smul_affineGrad_barycentricCoord_sub_eq`,
   together with `w2InfRep` and `w2InfGradRep` extending the precise representatives of
   $u \in W^{2,\infty}(\mathrm{int}(T))$ continuously and Lipschitz-boundedly to
   `T.closedInterior` with sharp $(1/2)\,\|D^2 u\|_{L^\infty}\,\|y - x\|^2$ Taylor remainder
   `abs_w2InfRep_taylor_sub_le` and interior Fréchet differentiability
   `hasFDerivAt_w2InfRep_of_mem_interior`.
3. **General $d$-simplex $(h^2 / \bar{h})$ $W^{1,\infty}$ interpolation bound**: bidirectional
   bridge between pointwise `w2InfGradRep` bounds on `T.closedInterior` and `L^∞` Sobolev gradient
   norms on `simplexOpenInterior T`, yielding for all $d \ge 1$ the gradient error bound
   $(1 + d / 2)\,(h_T^2 / \bar{h}_T)\,\|D^2 u\|_{L^\infty(T)}$.

## Main declarations

* `FiniteElement.simplexOpenInterior`, `FiniteElement.simplexOpenInterior_nonempty`,
  `FiniteElement.simplexMinAltitude`, `FiniteElement.simplexAltitude_eq_height`,
  `FiniteElement.diam_closedInterior_eq_sup_dist`,
  `FiniteElement.diam_closedInterior_le_two_mul_circumradius`,
  `FiniteElement.simplexMinAltitude_le_diam`.
* `FiniteElement.simplexLinearInterp`, `FiniteElement.gradient_simplexLinearInterp`,
  `FiniteElement.sum_smul_affineGrad_barycentricCoord_sub_eq`.
* `FiniteElement.w2InfRep`, `FiniteElement.w2InfGradRep`,
  `FiniteElement.w2InfRep_eq_on_closedInterior_of_continuousOn`,
  `FiniteElement.w2InfGradRep_eq_on_closedInterior_of_continuousOn`,
  `FiniteElement.lipschitzOnWith_w2InfGradRep`, `FiniteElement.abs_w2InfRep_taylor_sub_le`,
  `FiniteElement.hasFDerivAt_w2InfRep_of_mem_interior`.
* `FiniteElement.norm_gradient_sub_const_le_of_w2InfGradRep_le`,
  `FiniteElement.norm_w2InfGradRep_sub_le_norm_gradient_sub_const`,
  `FiniteElement.norm_w2InfGradRep_sub_interp_le`,
  `FiniteElement.norm_gradient_sub_simplexLinearInterp_le`.

## References

* Antoine Quiriny, Václav Kučera, Jonathan Lambrechts, Nicolas Moës, Jean-François Remacle, *The
  Tempered Finite Element Method*, arXiv:2411.17564 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FiniteElement

open Bornology ContinuousLinearMap EuclideanGeometry Filter Function MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Simplex Open Interior, Minimal Altitude, and Altitude–Diameter Geometry -/

section SimplexGeometry

variable {d : ℕ}

/-- The open interior `interior T.closedInterior` of a `d`-simplex `T` bundled as an element of
`TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))`. -/
@[expose] def simplexOpenInterior (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨interior T.closedInterior, isOpen_interior⟩

theorem simplexOpenInterior_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexOpenInterior T = ⟨interior T.closedInterior, isOpen_interior⟩ := rfl

@[simp, grind =]
theorem coe_simplexOpenInterior (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d))) = interior T.closedInterior := rfl

@[simp, grind =]
theorem mem_simplexOpenInterior_iff {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ simplexOpenInterior T ↔ x ∈ interior T.closedInterior := Iff.rfl

/-- Lebesgue measure restricted to `simplexOpenInterior T` is a finite measure. -/
instance instIsFiniteMeasureRestrictSimplexOpenInterior
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsFiniteMeasure
      (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply_univ, coe_simplexOpenInterior]
    exact (measure_mono interior_subset).trans_lt (isCompact_closedInterior T).measure_lt_top

private lemma convex_closedInterior (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Convex ℝ T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior]
  exact convex_convexHull ℝ (Set.range T.points)

/-- The open interior of a `d`-simplex is convex. -/
theorem convex_simplexOpenInterior (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Convex ℝ (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d))) :=
  (convex_closedInterior T).interior

/-- For `d ≥ 1`, `simplexOpenInterior T` is nonempty. -/
theorem simplexOpenInterior_nonempty [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, coe_simplexOpenInterior] at h
  have hcl := closure_interior_closedInterior T
  rw [h, closure_empty] at hcl
  exact T.nonempty_closedInterior.ne_empty hcl.symm

/-- Minimal altitude `min_i h_i(T)` of a `d`-simplex `T`. -/
@[expose] def simplexMinAltitude (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (simplexAltitude T)

theorem simplexMinAltitude_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexMinAltitude T = Finset.univ.inf' Finset.univ_nonempty (simplexAltitude T) := rfl

/-- For `d ≥ 1`, `simplexMinAltitude T` is strictly positive. -/
theorem simplexMinAltitude_pos [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < simplexMinAltitude T := by
  rw [simplexMinAltitude_def, Finset.lt_inf'_iff]
  intro i _
  exact simplexAltitude_pos T i

/-- `simplexMinAltitude T` bounds every individual altitude `simplexAltitude T i` from below. -/
theorem simplexMinAltitude_le_simplexAltitude
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexMinAltitude T ≤ simplexAltitude T i :=
  Finset.inf'_le (simplexAltitude T) (Finset.mem_univ i)

@[simp, grind =]
theorem le_simplexMinAltitude_iff {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {c : ℝ} :
    c ≤ simplexMinAltitude T ↔ ∀ i : Fin (d + 1), c ≤ simplexAltitude T i := by
  rw [simplexMinAltitude_def, Finset.le_inf'_iff]
  simp

private lemma eq_sum_barycentricCoord_smul (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin (d + 1), barycentricCoord T i x • T.points i = x := by
  have hx : Finset.univ.affineCombination ℝ T.points (fun i ↦ barycentricCoord T i x) = x := by
    simpa only [barycentricCoord_def, simplexAffineBasis_def] using
      (simplexAffineBasis T).affineCombination_coord_eq_self x
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord T x)] at hx

private lemma barycentricCoord_eq_zero_of_mem_affineSpan_faceOpposite [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points)) :
    barycentricCoord T i p = 0 := by
  obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hp
  rw [Finset.univ.map_affineCombination _ _ hw1,
    Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  let k' : Fin d := Fin.cast (Nat.sub_one_add_one (NeZero.ne d)) k
  have hk : (T.faceOpposite i).points k = T.points (i.succAbove k') :=
    T.faceOpposite_point_eq_point_succAbove i k
  have hne : i ≠ i.succAbove k' := (Fin.succAbove_ne i k').symm
  simp [hk, barycentricCoord_apply_vertex, hne]

/-- The gradient-norm altitude `simplexAltitude T i = ‖∇λ_i‖⁻¹` equals the Euclidean orthogonal
height `T.height i = dist (T.points i) (T.altitudeFoot i)` opposite vertex `i`. -/
theorem simplexAltitude_eq_height [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexAltitude T i = T.height i := by
  have hfoot0 : barycentricCoord T i (T.altitudeFoot i) = 0 :=
    barycentricCoord_eq_zero_of_mem_affineSpan_faceOpposite T i
      (T.altitudeFoot_mem_affineSpan_faceOpposite i)
  have hgrad_pos : 0 < ‖affineGrad (barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  have hle₁ : simplexAltitude T i ≤ T.height i := by
    have hin := inner_affineGrad_sub (barycentricCoord T i) (T.altitudeFoot i) (T.points i)
    simp only [barycentricCoord_apply_vertex, ↓reduceIte, hfoot0, sub_zero] at hin
    have hcs := real_inner_le_norm (affineGrad (barycentricCoord T i))
      (T.points i - T.altitudeFoot i)
    rw [hin, ← dist_eq_norm] at hcs
    change 1 ≤ ‖affineGrad (barycentricCoord T i)‖ * T.height i at hcs
    rw [simplexAltitude_def, inv_le_iff_one_le_mul₀' hgrad_pos]
    linarith
  have hle₂ : T.height i ≤ simplexAltitude T i := by
    let q : EuclideanSpace ℝ (Fin d) :=
      T.points i + simplexAltitude T i • simplexOutwardNormal T i
    have hq_i : barycentricCoord T i q = 0 := by
      have hin := inner_affineGrad_sub (barycentricCoord T i) (T.points i) q
      simp only [barycentricCoord_apply_vertex, ↓reduceIte] at hin
      have hsub : q - T.points i =
          -((simplexAltitude T i) ^ 2) • affineGrad (barycentricCoord T i) := by
        simp only [q, add_sub_cancel_left, simplexOutwardNormal_def, smul_smul, mul_neg, sq]
      rw [hsub, real_inner_smul_right, real_inner_self_eq_norm_sq, simplexAltitude_def,
        inv_pow, neg_mul, inv_mul_cancel₀ (pow_ne_zero 2 hgrad_pos.ne')] at hin
      linarith
    have hq_sum : ∑ j ∈ ({i}ᶜ : Finset (Fin (d + 1))), barycentricCoord T j q = 1 := by
      have htot := sum_barycentricCoord T q
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hq_i, zero_add] at htot
      convert htot using 2; ext j; simp [eq_comm]
    have hq_eq :
        ∑ j ∈ ({i}ᶜ : Finset (Fin (d + 1))), barycentricCoord T j q • T.points j = q := by
      have htot := eq_sum_barycentricCoord_smul T q
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hq_i, zero_smul, zero_add] at htot
      convert htot using 2; ext j; simp [eq_comm]
    have horth : ⟪q - T.altitudeFoot i, T.points i - T.altitudeFoot i⟫ = 0 := by
      have hdecomp : q - T.altitudeFoot i =
          ∑ j ∈ ({i}ᶜ : Finset (Fin (d + 1))),
            barycentricCoord T j q • (T.points j - T.altitudeFoot i) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, hq_eq, ← Finset.sum_smul, hq_sum, one_smul]
      rw [hdecomp, sum_inner]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i ≠ j := by simpa [eq_comm] using hj
      rw [real_inner_smul_left]
      have hz := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij
      simp only [vsub_eq_sub] at hz
      rw [hz, mul_zero]
    have hpyth : ⟪T.points i - q, T.points i - T.altitudeFoot i⟫ = (T.height i) ^ 2 := by
      have hsplit : T.points i - q =
          (T.points i - T.altitudeFoot i) - (q - T.altitudeFoot i) := by abel
      rw [hsplit, inner_sub_left, horth, sub_zero, real_inner_self_eq_norm_sq, ← dist_eq_norm]
      rfl
    have hnorm_q : ‖T.points i - q‖ = simplexAltitude T i := by
      dsimp only [q]
      rw [sub_add_cancel_left, norm_neg, norm_smul, norm_simplexOutwardNormal, mul_one,
        Real.norm_of_nonneg (simplexAltitude_pos T i).le]
    have hcs := real_inner_le_norm (T.points i - q) (T.points i - T.altitudeFoot i)
    rw [hpyth, hnorm_q, ← dist_eq_norm] at hcs
    change (T.height i) ^ 2 ≤ simplexAltitude T i * T.height i at hcs
    nlinarith [T.height_pos i]
  exact le_antisymm hle₁ hle₂

/-- The Euclidean diameter of `T.closedInterior` equals the maximum pairwise vertex distance. -/
theorem diam_closedInterior_eq_sup_dist (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Metric.diam T.closedInterior =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (d + 1) × Fin (d + 1) ↦ dist (T.points p.1) (T.points p.2)) := by
  set M := Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (d + 1) × Fin (d + 1) ↦ dist (T.points p.1) (T.points p.2))
  have hM0 : 0 ≤ M := by
    have h00 := Finset.le_sup'
      (f := fun p : Fin (d + 1) × Fin (d + 1) ↦ dist (T.points p.1) (T.points p.2))
      (Finset.mem_univ ((0, 0) : Fin (d + 1) × Fin (d + 1)))
    linarith [dist_nonneg (x := T.points 0) (y := T.points 0)]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le hM0 fun x hx y hy ↦ ?_
    have hx0 := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx
    have hy0 := (mem_closedInterior_iff_barycentricCoord_nonneg T y).mp hy
    have hvy : ∀ i : Fin (d + 1), ‖T.points i - y‖ ≤ M := fun i ↦ by
      have hdecomp : T.points i - y =
          ∑ j : Fin (d + 1), barycentricCoord T j y • (T.points i - T.points j) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_barycentricCoord,
          one_smul, eq_sum_barycentricCoord_smul]
      rw [hdecomp]
      calc ‖∑ j : Fin (d + 1), barycentricCoord T j y • (T.points i - T.points j)‖
          ≤ ∑ j : Fin (d + 1), ‖barycentricCoord T j y • (T.points i - T.points j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin (d + 1), barycentricCoord T j y * M := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hy0 j), ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup'
                (f := fun p : Fin (d + 1) × Fin (d + 1) ↦ dist (T.points p.1) (T.points p.2))
                (Finset.mem_univ (i, j)))
              (hy0 j)
        _ = M := by rw [← Finset.sum_mul, sum_barycentricCoord, one_mul]
    have hxdecomp : x - y =
        ∑ i : Fin (d + 1), barycentricCoord T i x • (T.points i - y) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, eq_sum_barycentricCoord_smul,
        ← Finset.sum_smul, sum_barycentricCoord, one_smul]
    rw [dist_eq_norm, hxdecomp]
    calc ‖∑ i : Fin (d + 1), barycentricCoord T i x • (T.points i - y)‖
        ≤ ∑ i : Fin (d + 1), ‖barycentricCoord T i x • (T.points i - y)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (d + 1), barycentricCoord T i x * M := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hx0 i)]
          exact mul_le_mul_of_nonneg_left (hvy i) (hx0 i)
      _ = M := by rw [← Finset.sum_mul, sum_barycentricCoord, one_mul]
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
      (T.point_mem_closedInterior p.1) (T.point_mem_closedInterior p.2)

/-- The diameter of any simplex `T` is at most twice its circumradius `2 * T.circumradius`. -/
theorem diam_closedInterior_le_two_mul_circumradius
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Metric.diam T.closedInterior ≤ 2 * T.circumradius := by
  rw [diam_closedInterior_eq_sup_dist]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  calc dist (T.points p.1) (T.points p.2)
      ≤ dist (T.points p.1) T.circumcenter + dist T.circumcenter (T.points p.2) :=
        dist_triangle _ _ _
    _ = T.circumradius + T.circumradius := by
        rw [T.dist_circumcenter_eq_circumradius p.1, T.dist_circumcenter_eq_circumradius' p.2]
    _ = 2 * T.circumradius := by ring

/-- Every altitude `simplexAltitude T i` (`d ≥ 1`) is at most `Metric.diam T.closedInterior`. -/
private theorem simplexAltitude_le_diam [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexAltitude T i ≤ Metric.diam T.closedInterior := by
  let j : Fin (d + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ else 0
  have hij : i ≠ j := by
    by_cases hi0 : i = 0
    · subst hi0; simp [j, Fin.ext_iff]
    · simp [j, hi0]
  have hin := inner_affineGrad_sub (barycentricCoord T i) (T.points j) (T.points i)
  simp only [barycentricCoord_apply_vertex, ite_true, hij, ite_false, sub_zero] at hin
  have hcs := real_inner_le_norm (affineGrad (barycentricCoord T i)) (T.points i - T.points j)
  rw [hin, ← dist_eq_norm] at hcs
  have hgrad_pos : 0 < ‖affineGrad (barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  have hdist_pos : 0 < dist (T.points i) (T.points j) :=
    dist_pos.mpr (T.independent.injective.ne hij)
  have halt_le : simplexAltitude T i ≤ dist (T.points i) (T.points j) := by
    rw [simplexAltitude_def, inv_le_iff_one_le_mul₀' hgrad_pos]
    linarith
  exact halt_le.trans (Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
    (T.point_mem_closedInterior i) (T.point_mem_closedInterior j))

/-- The minimal altitude `simplexMinAltitude T` (`d ≥ 1`) never exceeds the simplex diameter. -/
theorem simplexMinAltitude_le_diam [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexMinAltitude T ≤ Metric.diam T.closedInterior :=
  (simplexMinAltitude_le_simplexAltitude T 0).trans (simplexAltitude_le_diam T 0)

end SimplexGeometry

/-! ### 2. Vertex `P¹` Lagrange Interpolant and `C^{1,1}` `W^{2,∞}` Representatives -/

section W2InfAndLinearInterp

variable {d : ℕ}

/-- Vertex `P¹` Lagrange interpolant `I_T f(x) = ∑ i, λ_i(x) f(v_i)` on a `d`-simplex `T`. -/
@[expose] def simplexLinearInterp (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin (d + 1), barycentricCoord T i x * f (T.points i)

theorem simplexLinearInterp_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    simplexLinearInterp T f =
      fun x ↦ ∑ i : Fin (d + 1), barycentricCoord T i x * f (T.points i) := rfl

@[simp, grind =]
theorem simplexLinearInterp_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexLinearInterp T f x = ∑ i : Fin (d + 1), barycentricCoord T i x * f (T.points i) := rfl

/-- `simplexLinearInterp T f` interpolates `f` at every vertex `T.points j`. -/
@[grind =]
theorem simplexLinearInterp_apply_vertex (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin (d + 1)) :
    simplexLinearInterp T f (T.points j) = f (T.points j) := by
  simp [simplexLinearInterp_apply, barycentricCoord_apply_vertex]

/-- Difference formula `(I_T f)(y) - (I_T f)(x) = ⟪∑ i, f(v_i) • ∇λ_i, y - x⟫`. -/
theorem simplexLinearInterp_sub_eq_inner (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    simplexLinearInterp T f y - simplexLinearInterp T f x =
      ⟪∑ i : Fin (d + 1), f (T.points i) • affineGrad (barycentricCoord T i), y - x⟫ := by
  rw [simplexLinearInterp_apply, simplexLinearInterp_apply, ← Finset.sum_sub_distrib, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_affineGrad_sub]
  ring

/-- `simplexLinearInterp T f` belongs to the polynomial space `Module.polyFunSubmodule _ 1`. -/
theorem simplexLinearInterp_mem_polyFunSubmodule
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    simplexLinearInterp T f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1 := by
  have haff : ∀ p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      (p : EuclideanSpace ℝ (Fin d) → ℝ) ∈
        Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1 := fun p ↦ by
    rw [Module.mem_polyFunSubmodule_euclidean_iff]
    refine ⟨MvPolynomial.C (p 0) +
        ∑ m : Fin d, MvPolynomial.C ((affineGrad p).ofLp m) * MvPolynomial.X m, ?_, fun x ↦ ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact MvPolynomial.totalDegree_finsetSum_le fun m _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · have hsub := inner_affineGrad_sub p 0 x
      simp only [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct] at hsub
      simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]
      have hcomm : ∑ m : Fin d, (affineGrad p).ofLp m * x.ofLp m =
          ∑ m : Fin d, x.ofLp m * (affineGrad p).ofLp m :=
        Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      linarith
  have heq : simplexLinearInterp T f =
      ∑ i : Fin (d + 1),
        f (T.points i) • (barycentricCoord T i : EuclideanSpace ℝ (Fin d) → ℝ) := by
    ext x
    simp [simplexLinearInterp_apply, mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (haff (barycentricCoord T i))

/-- `simplexLinearInterp T` reproduces every affine map `p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ`. -/
theorem simplexLinearInterp_affine_eq (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexLinearInterp T p x = p x := by
  have hx : Finset.univ.affineCombination ℝ T.points (fun i ↦ barycentricCoord T i x) = x := by
    simpa only [barycentricCoord_def, simplexAffineBasis_def] using
      (simplexAffineBasis T).affineCombination_coord_eq_self x
  conv_rhs => rw [← hx, Finset.univ.map_affineCombination _ _ (sum_barycentricCoord T x),
    Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord T x)]
  simp [simplexLinearInterp_apply, smul_eq_mul]

/-- Exact Fréchet derivative of `simplexLinearInterp T f` at any `x`. -/
theorem hasFDerivAt_simplexLinearInterp (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (simplexLinearInterp T f)
      (innerSL ℝ (∑ i : Fin (d + 1), f (T.points i) • affineGrad (barycentricCoord T i))) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero : (fun h : EuclideanSpace ℝ (Fin d) ↦
      simplexLinearInterp T f (x + h) - simplexLinearInterp T f x -
        innerSL ℝ
          (∑ i : Fin (d + 1), f (T.points i) • affineGrad (barycentricCoord T i)) h) = 0 := by
    ext h
    rw [Pi.zero_apply, simplexLinearInterp_sub_eq_inner, add_sub_cancel_left,
      innerSL_apply_apply, sub_self]
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- Constant `fderiv` formula for `simplexLinearInterp T f`. -/
theorem fderiv_simplexLinearInterp (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (simplexLinearInterp T f) x =
      innerSL ℝ (∑ i : Fin (d + 1), f (T.points i) • affineGrad (barycentricCoord T i)) :=
  (hasFDerivAt_simplexLinearInterp T f x).fderiv

/-- Constant Euclidean `gradient` formula for `simplexLinearInterp T f`. -/
theorem gradient_simplexLinearInterp (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (simplexLinearInterp T f) x =
      ∑ i : Fin (d + 1), f (T.points i) • affineGrad (barycentricCoord T i) := by
  rw [gradient, fderiv_simplexLinearInterp]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective (by ext v; simp)

/-- Exact algebraic decomposition of the interpolated gradient minus an arbitrary vector `g₀`
around any chosen anchor vertex `T.points i₀`. -/
theorem sum_smul_affineGrad_barycentricCoord_sub_eq
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g₀ : EuclideanSpace ℝ (Fin d)) (i₀ : Fin (d + 1)) :
    (∑ i : Fin (d + 1), f (T.points i) • affineGrad (barycentricCoord T i)) - g₀ =
      ∑ i : Fin (d + 1),
        (f (T.points i) - f (T.points i₀) - ⟪g₀, T.points i - T.points i₀⟫) •
          affineGrad (barycentricCoord T i) := by
  let L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (f (T.points i₀)) +
      ((innerSL ℝ g₀).toLinearMap.toAffineMap -
        AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) ⟪g₀, T.points i₀⟫)
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin d),
      L y = f (T.points i₀) + ⟪g₀, y - T.points i₀⟫ := fun y ↦ by
    simp [L, inner_sub_right]
  have hL_grad : ∑ i : Fin (d + 1), L (T.points i) • affineGrad (barycentricCoord T i) = g₀ := by
    apply ext_inner_right ℝ
    intro w
    have hdiff := simplexLinearInterp_sub_eq_inner T L (T.points i₀) (T.points i₀ + w)
    rw [simplexLinearInterp_affine_eq, simplexLinearInterp_affine_eq, hL_apply, hL_apply,
      add_sub_cancel_left] at hdiff
    simpa [sub_self, inner_zero_right] using hdiff.symm
  conv_lhs => rw [← hL_grad, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_smul, hL_apply]
  congr 1
  ring

private lemma denseInducing_inclusion_interior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsDenseInducing (Set.inclusion (interior_subset (s := T.closedInterior))) := by
  have hue := (isUniformEmbedding_set_inclusion
    (interior_subset (s := T.closedInterior))).isUniformInducing
  refine hue.isDenseInducing ?_
  rw [denseRange_inclusion_iff, closure_interior_closedInterior]

/-- Uniform extension of a function from `interior T.closedInterior` to `T.closedInterior`
(extended by `0` outside `T.closedInterior`). -/
private noncomputable def extendClosedInterior [NeZero d] {F : Type*} [NormedAddCommGroup F]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : F := by
  classical
  exact if hx : x ∈ T.closedInterior then
    (denseInducing_inclusion_interior T).extend
      (fun y : interior T.closedInterior ↦ f y.val) ⟨x, hx⟩
  else 0

private lemma extendClosedInterior_eq_on_interior [NeZero d] {F : Type*} [NormedAddCommGroup F]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : UniformContinuousOn f (interior T.closedInterior))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior T.closedInterior) :
    extendClosedInterior T f x = f x := by
  have hx_cl : x ∈ T.closedInterior := interior_subset hx
  simp only [extendClosedInterior, hx_cl, ↓reduceDIte]
  have huc : UniformContinuous (fun y : interior T.closedInterior ↦ f y.val) :=
    uniformContinuousOn_iff_restrict.mp hf
  have heq : (⟨x, hx_cl⟩ : T.closedInterior) =
      Set.inclusion interior_subset (⟨x, hx⟩ : interior T.closedInterior) := rfl
  rw [heq]
  exact uniformly_extend_of_ind
    (isUniformEmbedding_set_inclusion interior_subset).isUniformInducing
    (denseInducing_inclusion_interior T).dense huc ⟨x, hx⟩

private lemma continuousOn_extendClosedInterior [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : UniformContinuousOn f (interior T.closedInterior)) :
    ContinuousOn (extendClosedInterior T f) T.closedInterior := by
  rw [continuousOn_iff_continuous_domRestrict]
  have huc : UniformContinuous (fun y : interior T.closedInterior ↦ f y.val) :=
    uniformContinuousOn_iff_restrict.mp hf
  have hcont := (uniformContinuous_uniformly_extend
    (isUniformEmbedding_set_inclusion (interior_subset (s := T.closedInterior))).isUniformInducing
    (denseInducing_inclusion_interior T).dense huc).continuous
  refine hcont.congr fun x ↦ ?_
  simp [Set.domRestrict, extendClosedInterior, x.property]

private lemma lipschitzOnWith_extendClosedInterior [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LipschitzOnWith K f (interior T.closedInterior)) :
    LipschitzOnWith K (extendClosedInterior T f) T.closedInterior := by
  have hcont := continuousOn_extendClosedInterior T hf.uniformContinuousOn
  rw [← closure_interior_closedInterior T] at hcont ⊢
  rw [lipschitzOnWith_closure_iff hcont]
  intro x hx y hy
  rw [extendClosedInterior_eq_on_interior T hf.uniformContinuousOn hx,
    extendClosedInterior_eq_on_interior T hf.uniformContinuousOn hy]
  exact hf hx hy

/-- Continuous Lipschitz representative on `T.closedInterior` of a `W^{1,∞}` function on
`simplexOpenInterior T`. -/
private noncomputable def w1InfRep [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (v : TauCeti.W1p volume (simplexOpenInterior T) ∞) : EuclideanSpace ℝ (Fin d) → ℝ :=
  extendClosedInterior T
    (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value v))

private lemma lipschitzOnWith_preciseRep_w1p
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (v : TauCeti.W1p volume (simplexOpenInterior T) ∞) :
    LipschitzOnWith ‖TauCeti.W1p.gradient v‖₊
      (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value v))
      (interior T.closedInterior) :=
  TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex v
    (convex_simplexOpenInterior T) subset_rfl

private lemma continuousOn_w1InfRep [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (v : TauCeti.W1p volume (simplexOpenInterior T) ∞) :
    ContinuousOn (w1InfRep T v) T.closedInterior :=
  continuousOn_extendClosedInterior T (lipschitzOnWith_preciseRep_w1p T v).uniformContinuousOn

private lemma lipschitzOnWith_w1InfRep [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (v : TauCeti.W1p volume (simplexOpenInterior T) ∞) :
    LipschitzOnWith ‖TauCeti.W1p.gradient v‖₊ (w1InfRep T v) T.closedInterior :=
  lipschitzOnWith_extendClosedInterior T (lipschitzOnWith_preciseRep_w1p T v)

private lemma w1InfRep_eq_preciseRep_on_interior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (v : TauCeti.W1p volume (simplexOpenInterior T) ∞)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior T.closedInterior) :
    w1InfRep T v x =
      TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value v) x :=
  extendClosedInterior_eq_on_interior T
    (lipschitzOnWith_preciseRep_w1p T v).uniformContinuousOn hx

private lemma w1InfRep_ae_eq [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (v : TauCeti.W1p volume (simplexOpenInterior T) ∞) :
    (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (simplexOpenInterior T)] w1InfRep T v := by
  filter_upwards [TauCeti.W1p.ae_eq_preciseRepresentative v,
    ae_restrict_mem (simplexOpenInterior T).isOpen.measurableSet] with x hx hx_mem
  rw [hx, w1InfRep_eq_preciseRep_on_interior T v hx_mem]

private lemma w1InfRep_eq_on_closedInterior_of_continuousOn [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (v : TauCeti.W1p volume (simplexOpenInterior T) ∞)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g T.closedInterior)
    (hae : (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (simplexOpenInterior T)] g) :
    Set.EqOn (w1InfRep T v) g T.closedInterior := by
  have heq_int : Set.EqOn (w1InfRep T v) g (interior T.closedInterior) := fun x hx ↦ by
    rw [w1InfRep_eq_preciseRep_on_interior T v hx]
    exact TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn
      isOpen_interior (TauCeti.W1p.hasWeakFDerivOn v).locallyIntegrableOn hae
      (hg.mono interior_subset) hx
  intro x hx
  rw [← closure_interior_closedInterior T, mem_closure_iff_seq_limit] at hx
  obtain ⟨s, hs_mem, hs_lim⟩ := hx
  have hs_cl : ∀ n, s n ∈ T.closedInterior := fun n ↦ interior_subset (hs_mem n)
  have hx_cl : x ∈ T.closedInterior :=
    (isClosed_closedInterior T).mem_of_tendsto hs_lim (Filter.Eventually.of_forall hs_cl)
  have h_w : Tendsto (fun n ↦ w1InfRep T v (s n)) atTop (𝓝 (w1InfRep T v x)) :=
    ((continuousOn_w1InfRep T v x hx_cl).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Filter.Eventually.of_forall hs_cl⟩)
  have h_g : Tendsto (fun n ↦ g (s n)) atTop (𝓝 (g x)) :=
    ((hg x hx_cl).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Filter.Eventually.of_forall hs_cl⟩)
  exact tendsto_nhds_unique h_w (h_g.congr' (Filter.Eventually.of_forall fun n ↦
    (heq_int (hs_mem n)).symm))

/-- Continuous representative on `T.closedInterior` (extended by `0` outside `T.closedInterior`)
of `u ∈ W^{2,∞}(simplexOpenInterior T)`. -/
def w2InfRep [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) : EuclideanSpace ℝ (Fin d) → ℝ :=
  w1InfRep T (TauCeti.Wkp.firstOrder 1 u)

/-- On `interior T.closedInterior`, `w2InfRep T u` coincides with the Lebesgue precise
representative of `W1p.value (Wkp.firstOrder 1 u)`. -/
theorem w2InfRep_eq_preciseRepresentative_of_mem_interior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior T.closedInterior) :
    w2InfRep T u x =
      TauCeti.MeasureTheory.preciseRepresentative volume
        (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u)) x :=
  w1InfRep_eq_preciseRep_on_interior T (TauCeti.Wkp.firstOrder 1 u) hx

/-- Outside `T.closedInterior`, `w2InfRep T u` vanishes. -/
theorem w2InfRep_eq_zero_of_notMem [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ T.closedInterior) :
    w2InfRep T u x = 0 := by
  simp [w2InfRep, w1InfRep, extendClosedInterior, hx]

/-- `w2InfRep T u` is continuous on `T.closedInterior`. -/
theorem continuousOn_w2InfRep [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    ContinuousOn (w2InfRep T u) T.closedInterior :=
  continuousOn_w1InfRep T (TauCeti.Wkp.firstOrder 1 u)

/-- `w2InfRep T u` is Lipschitz on `T.closedInterior` with constant `‖∇u‖_{L^∞}`. -/
theorem lipschitzOnWith_w2InfRep [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    LipschitzOnWith ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖₊
      (w2InfRep T u) T.closedInterior :=
  lipschitzOnWith_w1InfRep T (TauCeti.Wkp.firstOrder 1 u)

/-- `w2InfRep T u` agrees almost everywhere on `simplexOpenInterior T` with `Wkp.value 2 u`. -/
theorem w2InfRep_ae_eq [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (simplexOpenInterior T)] w2InfRep T u := by
  rw [← TauCeti.Wkp.value_firstOrder 1 u]
  exact w1InfRep_ae_eq T (TauCeti.Wkp.firstOrder 1 u)

/-- Uniqueness of `w2InfRep T u` on `T.closedInterior` for any `ContinuousOn` representative. -/
theorem w2InfRep_eq_on_closedInterior_of_continuousOn [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g T.closedInterior)
    (hae : (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (simplexOpenInterior T)] g) :
    Set.EqOn (w2InfRep T u) g T.closedInterior := by
  refine w1InfRep_eq_on_closedInterior_of_continuousOn T (TauCeti.Wkp.firstOrder 1 u) hg ?_
  rwa [TauCeti.Wkp.value_firstOrder 1 u]

private noncomputable def gradInnerCompCLM (v : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
  ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap).comp
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) ℝ (innerSL ℝ v))

/-- Directional `W^{1,∞}` projection `x ↦ ⟪∇u(x), v⟫` of `u ∈ W^{2,∞}(simplexOpenInterior T)`. -/
private noncomputable def gradInnerW1p
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    (v : EuclideanSpace ℝ (Fin d)) : TauCeti.W1p volume (simplexOpenInterior T) ∞ := by
  let G := TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)
  let H := TauCeti.Wkp.iteratedGradient 1 u
  let Lv : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ v
  have hLvG : MemLp (fun x ↦ Lv (G x)) ∞ (volume.restrict (simplexOpenInterior T)) :=
    Lv.comp_memLp' (Lp.memLp G)
  have hDv : MemLp (fun x ↦ gradInnerCompCLM v (H x)) ∞
    (volume.restrict (simplexOpenInterior T)) :=
    (gradInnerCompCLM v).comp_memLp' (Lp.memLp H)
  have hGH : TauCeti.HasWeakFDerivOn volume (simplexOpenInterior T) G H := by
    dsimp only [G, H]
    rw [TauCeti.Wkp.gradient_firstOrder_one u]
    exact TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  have hweak : TauCeti.HasWeakFDerivOn volume (simplexOpenInterior T)
      (hLvG.toLp (fun x ↦ Lv (G x)))
      (fun x ↦ innerSL ℝ ((hDv.toLp (fun y ↦ gradInnerCompCLM v (H y))) x)) := by
    refine ((hGH.clm_comp Lv).congr_ae hLvG.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hDv.coeFn_toLp] with x hx
    ext w
    rw [hx]
    simp only [gradInnerCompCLM, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      ContinuousLinearMap.compL_apply, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
    rfl
  exact TauCeti.W1p.mk _ _ hweak

private lemma gradInnerW1p_value_ae
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    (v : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.W1p.value (gradInnerW1p T u v) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (simplexOpenInterior T)]
      fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, v⟫ := by
  have hLvG : MemLp
      (fun x ↦ innerSL ℝ v (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x)) ∞
      (volume.restrict (simplexOpenInterior T)) :=
    (innerSL ℝ v).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)))
  dsimp only [gradInnerW1p]
  rw [TauCeti.W1p.value_mk]
  filter_upwards [hLvG.coeFn_toLp] with x hx
  rw [hx, innerSL_apply_apply, real_inner_comm]

private lemma norm_gradient_gradInnerW1p_le
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖TauCeti.W1p.gradient (gradInnerW1p T u v)‖ ≤
      ‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖v‖ := by
  have hDv : MemLp (fun x ↦ gradInnerCompCLM v (TauCeti.Wkp.iteratedGradient 1 u x)) ∞
      (volume.restrict (simplexOpenInterior T)) :=
    (gradInnerCompCLM v).comp_memLp' (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 u))
  dsimp only [gradInnerW1p]
  rw [TauCeti.W1p.gradient_mk]
  refine MeasureTheory.Lp.norm_le_of_ae_bound_top (by positivity) ?_
  filter_upwards [hDv.coeFn_toLp,
    MeasureTheory.Lp.ae_norm_le_norm_top (TauCeti.Wkp.iteratedGradient 1 u)] with x hx hH
  rw [hx]
  have hiso : ‖gradInnerCompCLM v (TauCeti.Wkp.iteratedGradient 1 u x)‖ =
      ‖(innerSL ℝ v).comp (TauCeti.Wkp.iteratedGradient 1 u x)‖ := by
    dsimp only [gradInnerCompCLM, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      ContinuousLinearMap.compL_apply]
    exact LinearIsometryEquiv.norm_map _ _
  calc ‖gradInnerCompCLM v (TauCeti.Wkp.iteratedGradient 1 u x)‖
      = ‖(innerSL ℝ v).comp (TauCeti.Wkp.iteratedGradient 1 u x)‖ := hiso
    _ ≤ ‖innerSL ℝ v‖ * ‖TauCeti.Wkp.iteratedGradient 1 u x‖ := opNorm_comp_le _ _
    _ = ‖v‖ * ‖TauCeti.Wkp.iteratedGradient 1 u x‖ := by
        rw [show innerSL ℝ v = InnerProductSpace.toDual ℝ _ v from rfl,
          LinearIsometryEquiv.norm_map]
    _ ≤ ‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖v‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hH (norm_nonneg v)

/-- Continuous Lipschitz gradient representative on `T.closedInterior` of
`u ∈ W^{2,∞}(simplexOpenInterior T)`. -/
def w2InfGradRep [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun m : Fin d ↦
    w1InfRep T (gradInnerW1p T u (EuclideanSpace.single m (1 : ℝ))) x

private lemma w2InfGradRep_def [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) (x : EuclideanSpace ℝ (Fin d)) :
    w2InfGradRep T u x =
      WithLp.toLp 2 fun m : Fin d ↦
        w1InfRep T (gradInnerW1p T u (EuclideanSpace.single m (1 : ℝ))) x := rfl

/-- `w2InfGradRep T u` is continuous on `T.closedInterior`. -/
theorem continuousOn_w2InfGradRep [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    ContinuousOn (w2InfGradRep T u) T.closedInterior := by
  have hpi : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        fun m : Fin d ↦ w1InfRep T (gradInnerW1p T u (EuclideanSpace.single m (1 : ℝ))) x)
      T.closedInterior :=
    continuousOn_pi.mpr fun m ↦ continuousOn_w1InfRep T _
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn hpi

/-- `w2InfGradRep T u` agrees almost everywhere on `simplexOpenInterior T` with
`W1p.gradient (Wkp.firstOrder 1 u)`. -/
theorem w2InfGradRep_ae_eq [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict
      (simplexOpenInterior T)] w2InfGradRep T u := by
  have hall : ∀ m : Fin d, ∀ᵐ x ∂volume.restrict (simplexOpenInterior T),
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x).ofLp m =
        (w2InfGradRep T u x).ofLp m := fun m ↦ by
    filter_upwards [w1InfRep_ae_eq T (gradInnerW1p T u (EuclideanSpace.single m (1 : ℝ))),
      gradInnerW1p_value_ae T u (EuclideanSpace.single m (1 : ℝ))] with x h1 h2
    change _ = w1InfRep T (gradInnerW1p T u (EuclideanSpace.single m (1 : ℝ))) x
    rw [← h1, h2]
    simp [EuclideanSpace.inner_single_right]
  filter_upwards [ae_all_iff.mpr hall] with x hx
  ext m
  exact hx m

/-- Uniqueness of `w2InfGradRep T u` on `T.closedInterior` for any `ContinuousOn` vector field
agreeing almost everywhere on `simplexOpenInterior T` with `W1p.gradient (Wkp.firstOrder 1 u)`. -/
theorem w2InfGradRep_eq_on_closedInterior_of_continuousOn [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : ContinuousOn G T.closedInterior)
    (hae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict
      (simplexOpenInterior T)] G) :
    Set.EqOn (w2InfGradRep T u) G T.closedInterior := by
  intro x hx
  ext m
  have hm_cont : ContinuousOn (fun y ↦ (G y).ofLp m) T.closedInterior :=
    (EuclideanSpace.proj m).continuous.comp_continuousOn hG
  have hm_ae : (TauCeti.W1p.value
      (gradInnerW1p T u (EuclideanSpace.single m (1 : ℝ))) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (simplexOpenInterior T)]
      fun y ↦ (G y).ofLp m := by
    filter_upwards [gradInnerW1p_value_ae T u (EuclideanSpace.single m (1 : ℝ)), hae]
      with y hy1 hy2
    rw [hy1, hy2]
    simp [EuclideanSpace.inner_single_right]
  exact w1InfRep_eq_on_closedInterior_of_continuousOn T
    (gradInnerW1p T u (EuclideanSpace.single m (1 : ℝ))) hm_cont hm_ae hx

/-- For every direction `v`, `x ↦ ⟪w2InfGradRep T u x, v⟫` is Lipschitz on `T.closedInterior`
with constant `‖Wkp.iteratedGradient 1 u‖₊ * ‖v‖₊`. -/
theorem lipschitzOnWith_inner_w2InfGradRep [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) (v : EuclideanSpace ℝ (Fin d)) :
    LipschitzOnWith (‖TauCeti.Wkp.iteratedGradient 1 u‖₊ * ‖v‖₊)
      (fun x ↦ ⟪w2InfGradRep T u x, v⟫) T.closedInterior := by
  have hcont : ContinuousOn (fun x ↦ ⟪w2InfGradRep T u x, v⟫) T.closedInterior :=
    (continuousOn_w2InfGradRep T u).inner continuousOn_const
  have hae : (TauCeti.W1p.value (gradInnerW1p T u v) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (simplexOpenInterior T)] fun x ↦ ⟪w2InfGradRep T u x, v⟫ := by
    filter_upwards [gradInnerW1p_value_ae T u v, w2InfGradRep_ae_eq T u] with x hx1 hx2
    rw [hx1, hx2]
  have heq := w1InfRep_eq_on_closedInterior_of_continuousOn T (gradInnerW1p T u v) hcont hae
  have hlip : LipschitzOnWith ‖TauCeti.W1p.gradient (gradInnerW1p T u v)‖₊
      (fun x ↦ ⟪w2InfGradRep T u x, v⟫) T.closedInterior :=
    fun x hx y hy ↦ by
      rw [← heq hx, ← heq hy]
      exact lipschitzOnWith_w1InfRep T (gradInnerW1p T u v) hx hy
  refine hlip.weaken ?_
  exact_mod_cast norm_gradient_gradInnerW1p_le T u v

/-- `w2InfGradRep T u` is vector-valued Lipschitz on `T.closedInterior` with sharp constant
`‖Wkp.iteratedGradient 1 u‖₊`. -/
theorem lipschitzOnWith_w2InfGradRep [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    LipschitzOnWith ‖TauCeti.Wkp.iteratedGradient 1 u‖₊ (w2InfGradRep T u) T.closedInterior := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  set w := w2InfGradRep T u x - w2InfGradRep T u y
  rcases eq_or_ne w 0 with hw0 | hw_ne
  · rw [dist_eq_norm, show w2InfGradRep T u x - w2InfGradRep T u y = w from rfl, hw0, norm_zero]
    positivity
  · have hdir := (lipschitzOnWith_inner_w2InfGradRep T u w).dist_le_mul x hx y hy
    rw [Real.dist_eq, ← inner_sub_left] at hdir
    have hsq : ‖w‖ ^ 2 ≤ (‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖w‖) * dist x y := by
      have h1 : ‖w‖ ^ 2 = |⟪w, w⟫| := by
        rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
      rw [h1]
      exact hdir.trans_eq (by push_cast; ring)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    rw [dist_eq_norm]
    change ‖w‖ ≤ ↑‖TauCeti.Wkp.iteratedGradient 1 u‖₊ * dist x y
    rw [coe_nnNorm]
    exact le_of_mul_le_mul_left (by nlinarith) hw_pos

/-- Fundamental line-integral identity along segments inside `interior T.closedInterior`. -/
private lemma w2InfRep_sub_eq_intervalIntegral_of_mem_interior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior T.closedInterior)
    (hy : y ∈ interior T.closedInterior) :
    w2InfRep T u y - w2InfRep T u x =
      ∫ t in (0 : ℝ)..1, ⟪w2InfGradRep T u (x + t • (y - x)), y - x⟫ := by
  let Ω := simplexOpenInterior T
  let u₁ := TauCeti.Wkp.firstOrder 1 u
  let f := (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (w2InfRep T u)
  let G := (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator
    (fun z ↦ innerSL ℝ (w2InfGradRep T u z))
  have hf : MemLp f ∞ volume := by
    rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
    exact (Lp.memLp (TauCeti.W1p.value u₁)).ae_eq
      (TauCeti.Wkp.value_firstOrder 1 u ▸ w2InfRep_ae_eq T u)
  have hG₀ : MemLp (fun z ↦ innerSL ℝ (w2InfGradRep T u z)) ∞ (volume.restrict Ω) :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      ((Lp.memLp (TauCeti.W1p.gradient u₁)).ae_eq (w2InfGradRep_ae_eq T u))
  have hG : MemLp G ∞ volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hG₀
  have hweak : TauCeti.HasWeakFDerivOn volume Ω f G := by
    refine (((TauCeti.W1p.hasWeakFDerivOn u₁).congr_ae
      (TauCeti.Wkp.value_firstOrder 1 u ▸ w2InfRep_ae_eq T u)).congr_ae_deriv ?_).indicator
    filter_upwards [w2InfGradRep_ae_eq T u] with z hz
    rw [hz]
  have hbound : ∀ᵐ z ∂volume, ‖G z‖ ≤ ‖TauCeti.W1p.gradient u₁‖ := by
    have hae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
      ((MeasureTheory.Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient u₁)).mp
        ((w2InfGradRep_ae_eq T u).mono fun z hz hle ↦ hz ▸ hle))
    filter_upwards [hae] with z hz
    by_cases hzΩ : z ∈ Ω
    · have hnorm : ‖innerSL ℝ (w2InfGradRep T u z)‖ = ‖w2InfGradRep T u z‖ := by
        rw [show innerSL ℝ (w2InfGradRep T u z) =
          InnerProductSpace.toDual ℝ _ (w2InfGradRep T u z) from rfl,
          LinearIsometryEquiv.norm_map]
      simpa [G, hzΩ, hnorm] using hz hzΩ
    · simp only [G, indicator_of_notMem hzΩ, norm_zero]; exact norm_nonneg _
  obtain ⟨δ, hδ, hδΩ⟩ := (TauCeti.isCompact_segment ℝ x y).exists_cthickening_subset_open
    Ω.isOpen ((convex_simplexOpenInterior T).segment_subset hx hy)
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking hδ
  have hsupp (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ segment ℝ x y)
      (w : EuclideanSpace ℝ (Fin d)) (hw : w ∈ tsupport ((ρ n).normed volume)) :
      z - w ∈ Ω := by
    apply hδΩ
    apply mem_cthickening_of_dist_le _ z δ _ hz
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    rw [(ρ n).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hw
    simp only [ρ, ContDiffBump.rOut_shrinking] at hw
    exact hw.trans (div_le_self hδ.le (by simp))
  let fn (n : ℕ) := (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hfn_smooth (n : ℕ) : ContDiff ℝ ∞ (fn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ n).contDiff_normed (hf.locallyIntegrable le_top)
  have hlim_f (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ Ω) :
      Tendsto (fun n ↦ fn n z) atTop (𝓝 (w2InfRep T u z)) := by
    have hcont : ContinuousAt f z :=
      (((continuousOn_w2InfRep T u).mono interior_subset).continuousAt
        (Ω.isOpen.mem_nhds hz)).congr
        (Filter.EventuallyEq.symm ((Ω.isOpen.eventually_mem hz).mono fun w hw ↦
          indicator_of_mem hw _))
    simpa only [fn, f, indicator_of_mem hz] using
      ContDiffBump.convolution_tendsto_right (ContDiffBump.tendsto_rOut_shrinking hδ)
        (Filter.Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable)
        (hcont.tendsto.comp tendsto_snd) (tendsto_const_nhds (x := z))
  have hseg_mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • (y - x) ∈ segment ℝ x y := by
    rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
  have hftc (n : ℕ) :
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fn n) (x + t • (y - x)) (y - x)) = fn n y - fn n x := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ fn n (x + s • (y - x)))
          (fderiv ℝ (fn n) (x + t • (y - x)) (y - x)) t := fun t _ ↦ by
      have hg : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      exact ((hfn_smooth n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hg
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ fderiv ℝ (fn n) (x + t • (y - x)) (y - x)) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      have hc1 : Continuous (fun t : ℝ ↦ x + t • (y - x)) := by fun_prop
      have hc2 : Continuous (fderiv ℝ (fn n)) := (hfn_smooth n).continuous_fderiv (by simp)
      exact (hc2.comp hc1).clm_apply continuous_const
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hfderiv_eq (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ segment ℝ x y) :
      fderiv ℝ (fn n) z = ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] G) z := by
    dsimp only [fn]
    rw [← convolution_flip, hweak.fderiv_convolution_right (hf.locallyIntegrable le_top)
      (hG.locallyIntegrable le_top) _ (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed z
      (hsupp n z hz), convolution_flip]
  have hfderiv_le (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ (fn n) z (y - x)‖ ≤ ‖TauCeti.W1p.gradient u₁‖ * ‖y - x‖ := by
    refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hfderiv_eq n z hz, convolution_def]
    calc ‖∫ w, lsmul ℝ ℝ ((ρ n).normed volume w) (G (z - w)) ∂volume‖
        ≤ ∫ w, (ρ n).normed volume w * ‖TauCeti.W1p.gradient u₁‖ ∂volume := by
          apply norm_integral_le_of_norm_le ((ρ n).integrable_normed.mul_const _)
          filter_upwards [((volume.measurePreserving_sub_left z).quasiMeasurePreserving.ae
            hbound)] with w hw
          simpa only [lsmul_apply, norm_smul, Real.norm_of_nonneg ((ρ n).nonneg_normed w)] using
            mul_le_mul_of_nonneg_left hw ((ρ n).nonneg_normed w)
      _ = ‖TauCeti.W1p.gradient u₁‖ := by
          rw [integral_mul_const, (ρ n).integral_normed, one_mul]
  have hlim_int : Tendsto
      (fun n ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ (fn n) (x + t • (y - x)) (y - x))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, ⟪w2InfGradRep T u (x + t • (y - x)), y - x⟫)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖TauCeti.W1p.gradient u₁‖ * ‖y - x‖) ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      have hc1 : Continuous (fun t : ℝ ↦ x + t • (y - x)) := by fun_prop
      have hc2 : Continuous (fderiv ℝ (fn n)) := (hfn_smooth n).continuous_fderiv (by simp)
      exact ((hc2.comp hc1).clm_apply continuous_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun n ↦ ae_of_all _ fun t ht ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hfderiv_le n _ (hseg_mem t ⟨ht.1.le, ht.2⟩)
    · refine ae_of_all _ fun t ht ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hzt_seg : x + t • (y - x) ∈ segment ℝ x y := hseg_mem t ⟨ht.1.le, ht.2⟩
      have hzt_Ω : x + t • (y - x) ∈ Ω :=
        (convex_simplexOpenInterior T).segment_subset hx hy hzt_seg
      have hcontG : ContinuousAt G (x + t • (y - x)) := by
        have hc_in : ContinuousOn (fun z ↦ innerSL ℝ (w2InfGradRep T u z)) Ω :=
          (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn
            ((continuousOn_w2InfGradRep T u).mono interior_subset)
        exact (hc_in.continuousAt (Ω.isOpen.mem_nhds hzt_Ω)).congr
          (Filter.EventuallyEq.symm ((Ω.isOpen.eventually_mem hzt_Ω).mono fun w hw ↦
            indicator_of_mem hw _))
      have hconv_G : Tendsto
          (fun n ↦ ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] G) (x + t • (y - x)))
          atTop (𝓝 (innerSL ℝ (w2InfGradRep T u (x + t • (y - x))))) := by
        simpa only [G, indicator_of_mem hzt_Ω] using
          ContDiffBump.convolution_tendsto_right (ContDiffBump.tendsto_rOut_shrinking hδ)
            (Filter.Eventually.of_forall fun _ ↦ hG.aestronglyMeasurable)
            (hcontG.tendsto.comp tendsto_snd) (tendsto_const_nhds (x := x + t • (y - x)))
      have happly :=
        (ContinuousLinearMap.apply ℝ ℝ (y - x)).continuous.tendsto _ |>.comp hconv_G
      simp only [Function.comp_def, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply] at happly
      exact happly.congr fun n ↦ by simp only [hfderiv_eq n _ hzt_seg]
  have hlim_sub : Tendsto (fun n ↦ fn n y - fn n x) atTop
      (𝓝 (w2InfRep T u y - w2InfRep T u x)) := (hlim_f y hy).sub (hlim_f x hx)
  exact tendsto_nhds_unique (hlim_sub.congr fun n ↦ (hftc n).symm) hlim_int

/-- Sharp `C^{1,1}` first-order Taylor remainder bound for `w2InfRep T u` on `T.closedInterior`:
`|u(y) - u(x) - ⟪∇u(x), y - x⟫| ≤ (1 / 2) * ‖D²u‖_{L^∞} * ‖y - x‖ ^ 2`. -/
theorem abs_w2InfRep_taylor_sub_le [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T.closedInterior) (hy : y ∈ T.closedInterior) :
    |w2InfRep T u y - w2InfRep T u x - ⟪w2InfGradRep T u x, y - x⟫| ≤
      (1 / 2) * ‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖y - x‖ ^ 2 := by
  have hint_case : ∀ {a b : EuclideanSpace ℝ (Fin d)},
      a ∈ interior T.closedInterior → b ∈ interior T.closedInterior →
      |w2InfRep T u b - w2InfRep T u a - ⟪w2InfGradRep T u a, b - a⟫| ≤
        (1 / 2) * ‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖b - a‖ ^ 2 := by
    intro a b ha hb
    rw [w2InfRep_sub_eq_intervalIntegral_of_mem_interior T u ha hb]
    have hconst : (∫ t in (0 : ℝ)..1, ⟪w2InfGradRep T u a, b - a⟫) =
        ⟪w2InfGradRep T u a, b - a⟫ := by simp
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ ⟪w2InfGradRep T u (a + t • (b - a)), b - a⟫) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      have hmaps : Set.MapsTo (fun t : ℝ ↦ a + t • (b - a)) (Set.Icc 0 1) T.closedInterior :=
        fun t ht ↦ interior_subset ((convex_simplexOpenInterior T).segment_subset ha hb
          (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩))
      exact ((continuousOn_w2InfGradRep T u).comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hmaps).inner
        continuousOn_const
    rw [← hconst, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    have hle_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖⟪w2InfGradRep T u (a + t • (b - a)), b - a⟫ - ⟪w2InfGradRep T u a, b - a⟫‖ ≤
          (‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖b - a‖ ^ 2) * t := fun t ht ↦ by
      have hzt : a + t • (b - a) ∈ T.closedInterior :=
        interior_subset ((convex_simplexOpenInterior T).segment_subset ha hb
          (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩))
      have hlip := (lipschitzOnWith_inner_w2InfGradRep T u (b - a)).dist_le_mul
        (a + t • (b - a)) hzt a (interior_subset ha)
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hlip
      refine hlip.trans ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      push_cast
      exact le_of_eq (by ring)
    have hlin_int : IntervalIntegrable
        (fun t : ℝ ↦ (‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖b - a‖ ^ 2) * t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    calc |∫ t in (0 : ℝ)..1,
          (⟪w2InfGradRep T u (a + t • (b - a)), b - a⟫ - ⟪w2InfGradRep T u a, b - a⟫)|
        ≤ ∫ t in (0 : ℝ)..1,
            ‖⟪w2InfGradRep T u (a + t • (b - a)), b - a⟫ - ⟪w2InfGradRep T u a, b - a⟫‖ := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖b - a‖ ^ 2) * t :=
          intervalIntegral.integral_mono_on zero_le_one
            (hint1.sub intervalIntegrable_const).norm hlin_int hle_pt
      _ = (1 / 2) * ‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖b - a‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
  rw [← closure_interior_closedInterior T, mem_closure_iff_seq_limit] at hx hy
  obtain ⟨sx, hsx_mem, hsx_lim⟩ := hx
  obtain ⟨sy, hsy_mem, hsy_lim⟩ := hy
  have hsx_cl : ∀ n, sx n ∈ T.closedInterior := fun n ↦ interior_subset (hsx_mem n)
  have hsy_cl : ∀ n, sy n ∈ T.closedInterior := fun n ↦ interior_subset (hsy_mem n)
  have hx_cl : x ∈ T.closedInterior :=
    (isClosed_closedInterior T).mem_of_tendsto hsx_lim (Filter.Eventually.of_forall hsx_cl)
  have hy_cl : y ∈ T.closedInterior :=
    (isClosed_closedInterior T).mem_of_tendsto hsy_lim (Filter.Eventually.of_forall hsy_cl)
  have htx : Tendsto (fun n ↦ w2InfRep T u (sx n)) atTop (𝓝 (w2InfRep T u x)) :=
    ((continuousOn_w2InfRep T u x hx_cl).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hsx_lim, Filter.Eventually.of_forall hsx_cl⟩)
  have hty : Tendsto (fun n ↦ w2InfRep T u (sy n)) atTop (𝓝 (w2InfRep T u y)) :=
    ((continuousOn_w2InfRep T u y hy_cl).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hsy_lim, Filter.Eventually.of_forall hsy_cl⟩)
  have htg : Tendsto (fun n ↦ w2InfGradRep T u (sx n)) atTop (𝓝 (w2InfGradRep T u x)) :=
    ((continuousOn_w2InfGradRep T u x hx_cl).tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hsx_lim, Filter.Eventually.of_forall hsx_cl⟩)
  have htlhs : Tendsto
      (fun n ↦ |w2InfRep T u (sy n) - w2InfRep T u (sx n) -
        ⟪w2InfGradRep T u (sx n), sy n - sx n⟫|)
      atTop (𝓝 |w2InfRep T u y - w2InfRep T u x - ⟪w2InfGradRep T u x, y - x⟫|) :=
    ((hty.sub htx).sub (htg.inner (hsy_lim.sub hsx_lim))).abs
  have htrhs : Tendsto
      (fun n ↦ (1 / 2) * ‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖sy n - sx n‖ ^ 2)
      atTop (𝓝 ((1 / 2) * ‖TauCeti.Wkp.iteratedGradient 1 u‖ * ‖y - x‖ ^ 2)) :=
    tendsto_const_nhds.mul (((hsy_lim.sub hsx_lim).norm).pow 2)
  exact le_of_tendsto_of_tendsto htlhs htrhs
    (Filter.Eventually.of_forall fun n ↦ hint_case (hsx_mem n) (hsy_mem n))

/-- At every interior point `x ∈ interior T.closedInterior`, `w2InfRep T u` is Fréchet
differentiable with derivative `innerSL ℝ (w2InfGradRep T u x)`. -/
theorem hasFDerivAt_w2InfRep_of_mem_interior [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior T.closedInterior) :
    HasFDerivAt (w2InfRep T u) (innerSL ℝ (w2InfGradRep T u x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set M := ‖TauCeti.Wkp.iteratedGradient 1 u‖
  let δ : ℝ := min r (ε / (M + 1))
  have hδ_pos : 0 < δ := lt_min hr_pos (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hx_add : x + h ∈ T.closedInterior := by
    apply interior_subset
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh.trans_le (min_le_left _ _)
  have htay := abs_w2InfRep_taylor_sub_le T u (interior_subset hx) hx_add
  rw [add_sub_cancel_left] at htay
  rw [Real.norm_eq_abs, innerSL_apply_apply]
  have hh_le : ‖h‖ ≤ ε / (M + 1) := hh.le.trans (min_le_right _ _)
  have hM_le : (1 / 2) * M * ‖h‖ ≤ ε := by
    calc (1 / 2) * M * ‖h‖ ≤ M * (ε / (M + 1)) := by
          have : (1 / 2) * M ≤ M :=
            by linarith [norm_nonneg (TauCeti.Wkp.iteratedGradient 1 u)]
          exact (mul_le_mul_of_nonneg_right this (norm_nonneg h)).trans
            (mul_le_mul_of_nonneg_left hh_le (norm_nonneg _))
      _ = ε * (M / (M + 1)) := by ring
      _ ≤ ε * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hε.le
          rw [div_le_one (by positivity)]
          linarith
      _ = ε := mul_one ε
  calc |w2InfRep T u (x + h) - w2InfRep T u x - ⟪w2InfGradRep T u x, h⟫|
      ≤ ((1 / 2) * M * ‖h‖) * ‖h‖ := by
        simpa [M, sq, mul_assoc] using htay
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg h)

end W2InfAndLinearInterp

/-! ### 3. General `d`-Simplex `h² / h̄` `W^{1,∞}` Interpolation Estimate -/

section GeneralSimplexInterp

variable {d : ℕ} [NeZero d]

/-- Any pointwise bound on `‖w2InfGradRep T u x - G‖` over `T.closedInterior` lifts to the `L^∞`
Sobolev gradient norm on `simplexOpenInterior T`. -/
theorem norm_gradient_sub_const_le_of_w2InfGradRep_le
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    (G : EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ x ∈ T.closedInterior, ‖w2InfGradRep T u x - G‖ ≤ C) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) G‖ ≤ C := by
  refine MeasureTheory.Lp.norm_le_of_ae_bound_top hC ?_
  filter_upwards [MeasureTheory.Lp.coeFn_sub
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))
      (MeasureTheory.Lp.const ∞
        (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) G),
    w2InfGradRep_ae_eq T u,
    MeasureTheory.Lp.coeFn_const ∞
      (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) G,
    ae_restrict_mem (simplexOpenInterior T).isOpen.measurableSet]
    with x hsub hgrad hconst hx_mem
  rw [hsub, Pi.sub_apply, hgrad, hconst]
  exact hpt x (interior_subset hx_mem)

/-- Conversely, for every `x ∈ T.closedInterior` and constant vector `G`, the pointwise norm
`‖w2InfGradRep T u x - G‖` is bounded above by the `L^∞` Sobolev gradient error norm on
`simplexOpenInterior T`. -/
theorem norm_w2InfGradRep_sub_le_norm_gradient_sub_const
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    (G : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ T.closedInterior) :
    ‖w2InfGradRep T u x - G‖ ≤
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) G‖ := by
  set N := ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
    MeasureTheory.Lp.const ∞
      (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) G‖
  have hint_le : ∀ {y : EuclideanSpace ℝ (Fin d)}, y ∈ interior T.closedInterior →
      ‖w2InfGradRep T u y - G‖ ≤ N := by
    intro y hy
    by_contra hlt
    push Not at hlt
    let V : Set (EuclideanSpace ℝ (Fin d)) :=
      interior T.closedInterior ∩ {z | N < ‖w2InfGradRep T u z - G‖}
    have hV_open : IsOpen V := by
      have hc : ContinuousOn (fun z ↦ ‖w2InfGradRep T u z - G‖) (interior T.closedInterior) :=
        (((continuousOn_w2InfGradRep T u).mono interior_subset).sub continuousOn_const).norm
      exact hc.isOpen_inter_preimage isOpen_interior isOpen_Ioi
    have hyV : y ∈ V := ⟨hy, hlt⟩
    have hV_sub : V ⊆ (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.inter_subset_left
    have hae_le :
        ∀ᵐ z ∂volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d))),
          ‖w2InfGradRep T u z - G‖ ≤ N := by
      filter_upwards [MeasureTheory.Lp.ae_norm_le_norm_top
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
            MeasureTheory.Lp.const ∞
              (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) G),
        MeasureTheory.Lp.coeFn_sub
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))
          (MeasureTheory.Lp.const ∞
            (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) G),
        w2InfGradRep_ae_eq T u,
        MeasureTheory.Lp.coeFn_const ∞
          (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) G]
        with z hle hsub hgrad hconst
      rwa [hsub, Pi.sub_apply, hgrad, hconst] at hle
    have hV_zero :
        (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d)))) V = 0 :=
      measure_mono_null (fun z hz ↦ not_le.mpr hz.2) (ae_iff.mp hae_le)
    rw [Measure.restrict_apply' (simplexOpenInterior T).isOpen.measurableSet,
      Set.inter_eq_self_of_subset_left hV_sub] at hV_zero
    exact hV_open.measure_ne_zero volume ⟨y, hyV⟩ hV_zero
  rw [← closure_interior_closedInterior T, mem_closure_iff_seq_limit] at hx
  obtain ⟨s, hs_mem, hs_lim⟩ := hx
  have hs_cl : ∀ n, s n ∈ T.closedInterior := fun n ↦ interior_subset (hs_mem n)
  have hx_cl : x ∈ T.closedInterior :=
    (isClosed_closedInterior T).mem_of_tendsto hs_lim (Filter.Eventually.of_forall hs_cl)
  have ht : Tendsto (fun n ↦ ‖w2InfGradRep T u (s n) - G‖) atTop
      (𝓝 ‖w2InfGradRep T u x - G‖) := by
    have htg : Tendsto (fun n ↦ w2InfGradRep T u (s n)) atTop (𝓝 (w2InfGradRep T u x)) :=
      ((continuousOn_w2InfGradRep T u x hx_cl).tendsto).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Filter.Eventually.of_forall hs_cl⟩)
    exact (htg.sub tendsto_const_nhds).norm
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ hint_le (hs_mem n))

/-- Pointwise `W^{1,∞}` Lagrange interpolation bound on a `d`-simplex (`d ≥ 1`):
for all `x ∈ T.closedInterior`, the error is at most `(1 + d/2) * (h² / h̄) * ‖D²u‖_∞`. -/
theorem norm_w2InfGradRep_sub_interp_le
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T.closedInterior) :
    ‖w2InfGradRep T u x -
        ∑ i : Fin (d + 1), w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i)‖ ≤
      (1 + (d : ℝ) / 2) * ((Metric.diam T.closedInterior) ^ 2 / simplexMinAltitude T) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  set M := ‖TauCeti.Wkp.iteratedGradient 1 u‖
  set h := Metric.diam T.closedInterior
  set hmin := simplexMinAltitude T
  set G_I := ∑ i : Fin (d + 1), w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i)
  set g₀ := w2InfGradRep T u (T.points 0)
  have hM0 : 0 ≤ M := norm_nonneg _
  have hhmin_pos : 0 < hmin := simplexMinAltitude_pos T
  have hh_pos : 0 < h := diam_closedInterior_pos T
  have hhmin_le_h : hmin ≤ h := simplexMinAltitude_le_diam T
  have hrem_sum : ‖G_I - g₀‖ ≤ ((d : ℝ) / 2) * (h ^ 2 / hmin) * M := by
    rw [sum_smul_affineGrad_barycentricCoord_sub_eq T (w2InfRep T u) g₀ 0]
    let rem (i : Fin (d + 1)) : ℝ :=
      w2InfRep T u (T.points i) - w2InfRep T u (T.points 0) - ⟪g₀, T.points i - T.points 0⟫
    have hrem0 : rem 0 = 0 := by simp [rem]
    have herase : ∑ i : Fin (d + 1), rem i • affineGrad (barycentricCoord T i) =
        ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)),
          rem i • affineGrad (barycentricCoord T i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1))), hrem0, zero_smul,
        zero_add]
    rw [herase]
    calc ‖∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)),
            rem i • affineGrad (barycentricCoord T i)‖
        ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)),
            ‖rem i • affineGrad (barycentricCoord T i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.univ.erase (0 : Fin (d + 1)), ((1 / 2) * M * h ^ 2) * hmin⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hdist : ‖T.points i - T.points 0‖ ≤ h :=
            dist_eq_norm (T.points i) (T.points 0) ▸
              Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
                (T.point_mem_closedInterior i) (T.point_mem_closedInterior 0)
          have hri : |rem i| ≤ (1 / 2) * M * h ^ 2 :=
            (abs_w2InfRep_taylor_sub_le T u (T.point_mem_closedInterior 0)
              (T.point_mem_closedInterior i)).trans
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (by positivity))
          have hgrad_le : ‖affineGrad (barycentricCoord T i)‖ ≤ hmin⁻¹ :=
            (le_inv_comm₀ hhmin_pos
              (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i))).mp
              (simplexMinAltitude_le_simplexAltitude T i)
          exact mul_le_mul hri hgrad_le (norm_nonneg _) (by positivity)
      _ = ((d : ℝ) / 2) * (h ^ 2 / hmin) * M := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, div_eq_mul_inv]
          ring
  have hosc : ‖w2InfGradRep T u x - g₀‖ ≤ 1 * (h ^ 2 / hmin) * M := by
    have hlip := (lipschitzOnWith_w2InfGradRep T u).dist_le_mul x hx
      (T.points 0) (T.point_mem_closedInterior 0)
    rw [dist_eq_norm, coe_nnNorm] at hlip
    have hdist : dist x (T.points 0) ≤ h :=
      Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx (T.point_mem_closedInterior 0)
    have hh_le : h ≤ h ^ 2 / hmin :=
      (le_div_iff₀ hhmin_pos).mpr (sq h ▸ mul_le_mul_of_nonneg_left hhmin_le_h hh_pos.le)
    calc ‖w2InfGradRep T u x - g₀‖ ≤ M * dist x (T.points 0) := hlip
      _ ≤ M * h := mul_le_mul_of_nonneg_left hdist hM0
      _ ≤ M * (h ^ 2 / hmin) := mul_le_mul_of_nonneg_left hh_le hM0
      _ = 1 * (h ^ 2 / hmin) * M := by ring
  calc ‖w2InfGradRep T u x - G_I‖
      = ‖(w2InfGradRep T u x - g₀) - (G_I - g₀)‖ := by congr 1; abel
    _ ≤ ‖w2InfGradRep T u x - g₀‖ + ‖G_I - g₀‖ := norm_sub_le _ _
    _ ≤ 1 * (h ^ 2 / hmin) * M + ((d : ℝ) / 2) * (h ^ 2 / hmin) * M := add_le_add hosc hrem_sum
    _ = (1 + (d : ℝ) / 2) * (h ^ 2 / hmin) * M := by ring

/-- `L^∞` Sobolev gradient interpolation error bound on a `d`-simplex (`d ≥ 1`). -/
theorem norm_gradient_sub_simplexLinearInterp_le
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin d))))
          (∑ i : Fin (d + 1),
            w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i))‖ ≤
      (1 + (d : ℝ) / 2) * ((Metric.diam T.closedInterior) ^ 2 / simplexMinAltitude T) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  have hhmin : 0 < simplexMinAltitude T := simplexMinAltitude_pos T
  exact norm_gradient_sub_const_le_of_w2InfGradRep_le T u _ (by positivity) fun x hx ↦
    norm_w2InfGradRep_sub_interp_le T u hx

end GeneralSimplexInterp

end FiniteElement
