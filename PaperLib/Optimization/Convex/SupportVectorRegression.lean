module

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Epsilon-Insensitive Support Vector Regression, Kernel Gram Dual QPs, and KKT Optimality

Coordinate-free, dimension-independent mathematical foundations of Vapnik's
$\varepsilon$-insensitive Support Vector Regression ($\varepsilon$-SVR; Vapnik 1995; Smola and
Schölkopf 2004) over arbitrary real inner product feature spaces `H` (requiring zero
finite-dimensionality assumptions on `H`) and finite sample index types `ι`:

1. **Vapnik's $\varepsilon$-insensitive loss & two-sided tube slacks**: `epsInsensitiveLoss`,
   symmetry, vanishing locus (`|u| ≤ ε`), antitonicity in `ε`, perturbation subadditivity,
   `LipschitzWith 1`, continuity, convexity on `ℝ`, two-sided tube slack characterization
   `IsEpsTubeSlack`, minimal slacks `posTubeSlack` and `negTubeSlack`, epigraph optimality, and
   slack complementarity (`posTubeSlack_mul_negTubeSlack`).
2. **Primal $\varepsilon$-SVR in a real inner product feature space**: affine predictor
   `svrLinearPredictor`, unconstrained regularized risk `svrRegularizedRisk`, slack feasibility
   `IsSVRPrimalFeasible` / `svrPrimalFeasibleSet`, slack objective `svrPrimalSlackObj`, exact norm
   curvature identity and strict convexity of `w ↦ (1 / 2) * ‖w‖ ^ 2`, joint convexity, exact
   equivalence between unconstrained risk minimization and slack-constrained minimization for
   `0 ≤ C` and `0 ≤ ε`, and uniqueness of the optimal feature weight `w*`.
3. **Kernel Gram dual quadratic program & global attainment**: sample Gram matrix `svrGramMatrix`,
   positive semidefiniteness from feature maps (`posSemidef_svrGramMatrix_of_inner_eq`), net dual
   vector `svrNetDual`, kernel predictor `svrKernelPredictor`, dual box-hyperplane polytope
   `IsSVRDualFeasible` / `svrDualFeasibleSet` (convexity, closedness, compactness, and emptiness
   for `C < 0`), dual objective `svrDualObj`, stacked minimization objective `svrDualMinObj`, exact
   block-QP reduction (`svrDualMinObj_eq_qpObj`) to `Optimization.qpObj` with `svrDualHessian` and
   `svrDualLinearVec`, dual convexity/concavity, and Weierstrass attainment.
4. **Representer formula, exact primal-dual gap identity, weak duality & KKT optimality**: dual
   weight `svrDualWeight`, squared-norm Gram identity (`norm_svrDualWeight_sq`), representer
   predictor identity (`svrLinearPredictor_svrDualWeight`), unconditional 5-term primal-dual gap
   decomposition (`svrPrimalSlackObj_sub_svrDualObj_eq`), weak duality, zero-gap equivalence with
   `IsSVRKKT`, simultaneous primal/dual/risk optimality, multiplier disjointness (`0 < ε`), exact
   minimal KKT slacks (`0 < C`), and kernel intercept recovery at unbounded support vectors.
5. **Concrete `Fin 2` witnesses & sharpness counterexamples**: active soft-margin KKT witness on
   `EuclideanSpace ℝ (Fin 1)` with nonzero `w`, net duals, and slacks; non-unique intercept `b`
   inside a positive `ε`-tube; and sharpness of `0 ≤ C` and `0 ≤ ε`.

## Main declarations

- `PaperLib.Optimization.epsInsensitiveLoss`, `PaperLib.Optimization.IsEpsTubeSlack`,
  `PaperLib.Optimization.posTubeSlack`, `PaperLib.Optimization.negTubeSlack`,
  `PaperLib.Optimization.lipschitzWith_epsInsensitiveLoss`,
  `PaperLib.Optimization.convexOn_epsInsensitiveLoss`,
  `PaperLib.Optimization.posTubeSlack_add_negTubeSlack`,
  `PaperLib.Optimization.posTubeSlack_mul_negTubeSlack`.
- `PaperLib.Optimization.svrLinearPredictor`, `PaperLib.Optimization.svrRegularizedRisk`,
  `PaperLib.Optimization.IsSVRPrimalFeasible`, `PaperLib.Optimization.svrPrimalFeasibleSet`,
  `PaperLib.Optimization.svrPrimalSlackObj`, `PaperLib.Optimization.convexOn_svrRegularizedRisk`,
  `PaperLib.Optimization.convex_svrPrimalFeasibleSet`,
  `PaperLib.Optimization.convexOn_svrPrimalSlackObj`,
  `PaperLib.Optimization.isMinOn_svrRegularizedRisk_iff_svrPrimalSlackObj`,
  `PaperLib.Optimization.eq_fst_of_isMinOn_svrRegularizedRisk`.
- `PaperLib.Optimization.svrGramMatrix`,
  `PaperLib.Optimization.posSemidef_svrGramMatrix_of_inner_eq`,
  `PaperLib.Optimization.svrNetDual`, `PaperLib.Optimization.svrKernelPredictor`,
  `PaperLib.Optimization.IsSVRDualFeasible`, `PaperLib.Optimization.svrDualFeasibleSet`,
  `PaperLib.Optimization.isCompact_svrDualFeasibleSet`, `PaperLib.Optimization.svrDualObj`,
  `PaperLib.Optimization.svrDualMinObj`, `PaperLib.Optimization.svrDualHessian`,
  `PaperLib.Optimization.svrDualLinearVec`, `PaperLib.Optimization.svrDualMinObj_eq_qpObj`,
  `PaperLib.Optimization.posSemidef_svrDualHessian_iff`,
  `PaperLib.Optimization.convexOn_svrDualMinObj_of_posSemidef`,
  `PaperLib.Optimization.exists_isMaxOn_svrDualObj`.
- `PaperLib.Optimization.svrDualWeight`, `PaperLib.Optimization.norm_svrDualWeight_sq`,
  `PaperLib.Optimization.svrLinearPredictor_svrDualWeight`,
  `PaperLib.Optimization.svrPrimalSlackObj_sub_svrDualObj_eq`,
  `PaperLib.Optimization.svrDualObj_le_svrPrimalSlackObj`,
  `PaperLib.Optimization.svrDualObj_le_svrRegularizedRisk`, `PaperLib.Optimization.IsSVRKKT`,
  `PaperLib.Optimization.svrPrimalSlackObj_eq_svrDualObj_iff_isSVRKKT`,
  `PaperLib.Optimization.IsSVRKKT.isMinOn_svrPrimalSlackObj`,
  `PaperLib.Optimization.IsSVRKKT.isMaxOn_svrDualObj`,
  `PaperLib.Optimization.IsSVRKKT.isMinOn_svrRegularizedRisk`,
  `PaperLib.Optimization.IsSVRKKT.alphaPos_mul_alphaNeg_eq_zero`,
  `PaperLib.Optimization.IsSVRKKT.bias_eq_of_alphaPos_mem_Ioo`.
- `PaperLib.Optimization.exists_svr_kkt_witness_fin2`,
  `PaperLib.Optimization.exists_svr_nonunique_bias_witness_fin2`,
  `PaperLib.Optimization.svr_negative_parameter_sharpness_fin2`.

## References

* Gabriele Iommazzo, Claudia D'Ambrosio, Antonio Frangioni, Leo Liberti, *A learning-based
  mathematical programming formulation for the automatic configuration of optimization solvers*,
  arXiv:2401.04237 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix Set
open scoped Topology BigOperators InnerProductSpace Matrix
open Optimization (qpObj qpObj_def convexOn_qpObj_of_posSemidef continuous_qpObj)

namespace PaperLib.Optimization

/-! ### Vapnik's $\varepsilon$-Insensitive Loss and Two-Sided Tube Slacks -/

section EpsInsensitiveLoss

/-- Vapnik's $\varepsilon$-insensitive loss $\ell_\varepsilon(u) = \max(0, |u| - \varepsilon)$. -/
noncomputable def epsInsensitiveLoss (ε u : ℝ) : ℝ := max 0 (|u| - ε)

lemma epsInsensitiveLoss_def (ε u : ℝ) : epsInsensitiveLoss ε u = max 0 (|u| - ε) := by rfl

@[simp, grind =] lemma epsInsensitiveLoss_zero_left (u : ℝ) : epsInsensitiveLoss 0 u = |u| := by
  simp [epsInsensitiveLoss_def, abs_nonneg]

@[simp, grind =] lemma epsInsensitiveLoss_zero_right {ε : ℝ} (hε : 0 ≤ ε) :
    epsInsensitiveLoss ε 0 = 0 := by
  rw [epsInsensitiveLoss_def, abs_zero, zero_sub, max_eq_left (neg_nonpos.mpr hε)]

@[simp, grind =] lemma epsInsensitiveLoss_neg (ε u : ℝ) :
    epsInsensitiveLoss ε (-u) = epsInsensitiveLoss ε u := by
  simp [epsInsensitiveLoss_def]

/-- When $\varepsilon \le 0$, `epsInsensitiveLoss ε u` simplifies to $|u| - \varepsilon$. -/
theorem epsInsensitiveLoss_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (u : ℝ) :
    epsInsensitiveLoss ε u = |u| - ε := by
  rw [epsInsensitiveLoss_def, max_eq_right]; linarith [abs_nonneg u]

/-- Vapnik's $\varepsilon$-insensitive loss is nonnegative everywhere. -/
theorem epsInsensitiveLoss_nonneg (ε u : ℝ) : 0 ≤ epsInsensitiveLoss ε u :=
  le_max_left 0 (|u| - ε)

/-- Vapnik's $\varepsilon$-insensitive loss vanishes if and only if $|u| \le \varepsilon$. -/
theorem epsInsensitiveLoss_eq_zero_iff {ε u : ℝ} : epsInsensitiveLoss ε u = 0 ↔ |u| ≤ ε := by
  rw [epsInsensitiveLoss_def]
  exact ⟨fun h ↦ sub_nonpos.mp ((le_max_right 0 (|u| - ε)).trans h.le),
    fun h ↦ max_eq_left (sub_nonpos.mpr h)⟩

/-- Strict positivity of `epsInsensitiveLoss ε u` outside the $\varepsilon$-tube. -/
theorem epsInsensitiveLoss_pos_of_lt {ε u : ℝ} (h : ε < |u|) : 0 < epsInsensitiveLoss ε u :=
  (sub_pos.mpr h).trans_le (le_max_right 0 (|u| - ε))

/-- When $\varepsilon < 0$, `epsInsensitiveLoss ε u` is strictly positive for all $u$. -/
theorem epsInsensitiveLoss_pos_of_neg {ε : ℝ} (hε : ε < 0) (u : ℝ) :
    0 < epsInsensitiveLoss ε u :=
  epsInsensitiveLoss_pos_of_lt (hε.trans_le (abs_nonneg u))

/-- At a fixed residual $u$, `epsInsensitiveLoss ε u` is antitone in $\varepsilon$. -/
theorem antitone_epsInsensitiveLoss_left (u : ℝ) : Antitone fun ε ↦ epsInsensitiveLoss ε u :=
  fun _ _ hε ↦ max_le_max_left 0 (sub_le_sub_left hε |u|)

/-- Monotone comparison of `epsInsensitiveLoss` in the tube half-width $\varepsilon$. -/
theorem epsInsensitiveLoss_le_of_le {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (u : ℝ) :
    epsInsensitiveLoss ε₂ u ≤ epsInsensitiveLoss ε₁ u :=
  antitone_epsInsensitiveLoss_left u hε

/-- Additive perturbation bound $\ell_\varepsilon(u + v) \le \ell_\varepsilon(u) + |v|$. -/
theorem epsInsensitiveLoss_add_le (ε u v : ℝ) :
    epsInsensitiveLoss ε (u + v) ≤ epsInsensitiveLoss ε u + |v| := by
  rw [epsInsensitiveLoss_def]
  refine max_le (add_nonneg (epsInsensitiveLoss_nonneg ε u) (abs_nonneg v)) ?_
  calc |u + v| - ε
      ≤ (|u| + |v|) - ε := sub_le_sub_right (abs_add_le u v) ε
    _ = (|u| - ε) + |v| := by ring
    _ ≤ epsInsensitiveLoss ε u + |v| := add_le_add (le_max_right 0 (|u| - ε)) le_rfl

/-- Nonexpansiveness $|\ell_\varepsilon(u) - \ell_\varepsilon(v)| \le |u - v|$. -/
theorem abs_epsInsensitiveLoss_sub_le (ε u v : ℝ) :
    |epsInsensitiveLoss ε u - epsInsensitiveLoss ε v| ≤ |u - v| := by
  rw [abs_sub_le_iff]
  have h₁ := epsInsensitiveLoss_add_le ε v (u - v); rw [add_sub_cancel] at h₁
  have h₂ := epsInsensitiveLoss_add_le ε u (v - u); rw [add_sub_cancel, abs_sub_comm] at h₂
  exact ⟨by linarith, by linarith⟩

/-- For every $\varepsilon \in \mathbb{R}$, `epsInsensitiveLoss ε` is $1$-Lipschitz. -/
theorem lipschitzWith_epsInsensitiveLoss (ε : ℝ) : LipschitzWith 1 (epsInsensitiveLoss ε) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq] using abs_epsInsensitiveLoss_sub_le ε u v

/-- For every $\varepsilon \in \mathbb{R}$, `epsInsensitiveLoss ε` is continuous on $\mathbb{R}$. -/
theorem continuous_epsInsensitiveLoss (ε : ℝ) : Continuous (epsInsensitiveLoss ε) :=
  (lipschitzWith_epsInsensitiveLoss ε).continuous

/-- For every $\varepsilon \in \mathbb{R}$, `epsInsensitiveLoss ε` is convex on `Set.univ`. -/
theorem convexOn_epsInsensitiveLoss (ε : ℝ) : ConvexOn ℝ Set.univ (epsInsensitiveLoss ε) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [epsInsensitiveLoss_def]
  refine max_le (add_nonneg (mul_nonneg ha (epsInsensitiveLoss_nonneg ε u))
    (mul_nonneg hb (epsInsensitiveLoss_nonneg ε v))) ?_
  have htri : |a * u + b * v| ≤ a * |u| + b * |v| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  calc |a * u + b * v| - ε
      ≤ (a * |u| + b * |v|) - (a + b) * ε := by rw [hab, one_mul]; linarith
    _ = a * (|u| - ε) + b * (|v| - ε) := by ring
    _ ≤ a * epsInsensitiveLoss ε u + b * epsInsensitiveLoss ε v :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 (|u| - ε)) ha)
          (mul_le_mul_of_nonneg_left (le_max_right 0 (|v| - ε)) hb)

/-- Two-sided $\varepsilon$-tube slack feasibility predicate: $\xi^+ \ge 0$, $\xi^- \ge 0$,
$y - \hat{y} \le \varepsilon + \xi^+$, and $\hat{y} - y \le \varepsilon + \xi^-$. -/
def IsEpsTubeSlack (ε y pred ξPos ξNeg : ℝ) : Prop :=
  0 ≤ ξPos ∧ 0 ≤ ξNeg ∧ y - pred ≤ ε + ξPos ∧ pred - y ≤ ε + ξNeg

lemma isEpsTubeSlack_def (ε y pred ξPos ξNeg : ℝ) :
    IsEpsTubeSlack ε y pred ξPos ξNeg =
      (0 ≤ ξPos ∧ 0 ≤ ξNeg ∧ y - pred ≤ ε + ξPos ∧ pred - y ≤ ε + ξNeg) := by rfl

@[grind =] lemma isEpsTubeSlack_iff {ε y pred ξPos ξNeg : ℝ} :
    IsEpsTubeSlack ε y pred ξPos ξNeg ↔
      0 ≤ ξPos ∧ 0 ≤ ξNeg ∧ y - pred ≤ ε + ξPos ∧ pred - y ≤ ε + ξNeg := Iff.rfl

/-- Upper slack nonnegativity from `IsEpsTubeSlack`. -/
theorem IsEpsTubeSlack.xiPos_nonneg {ε y pred ξPos ξNeg : ℝ}
    (h : IsEpsTubeSlack ε y pred ξPos ξNeg) : 0 ≤ ξPos := h.1

/-- Lower slack nonnegativity from `IsEpsTubeSlack`. -/
theorem IsEpsTubeSlack.xiNeg_nonneg {ε y pred ξPos ξNeg : ℝ}
    (h : IsEpsTubeSlack ε y pred ξPos ξNeg) : 0 ≤ ξNeg := h.2.1

/-- Upper tube inequality $y - \hat{y} \le \varepsilon + \xi^+$ from `IsEpsTubeSlack`. -/
theorem IsEpsTubeSlack.sub_le_add_xiPos {ε y pred ξPos ξNeg : ℝ}
    (h : IsEpsTubeSlack ε y pred ξPos ξNeg) : y - pred ≤ ε + ξPos := h.2.2.1

/-- Lower tube inequality $\hat{y} - y \le \varepsilon + \xi^-$ from `IsEpsTubeSlack`. -/
theorem IsEpsTubeSlack.sub_le_add_xiNeg {ε y pred ξPos ξNeg : ℝ}
    (h : IsEpsTubeSlack ε y pred ξPos ξNeg) : pred - y ≤ ε + ξNeg := h.2.2.2

/-- Every feasible $\varepsilon$-tube slack pair upper-bounds the $\varepsilon$-insensitive loss:
$\ell_\varepsilon(y - \hat{y}) \le \xi^+ + \xi^-$. -/
theorem epsInsensitiveLoss_sub_le_add_of_isEpsTubeSlack {ε y pred ξPos ξNeg : ℝ}
    (h : IsEpsTubeSlack ε y pred ξPos ξNeg) :
    epsInsensitiveLoss ε (y - pred) ≤ ξPos + ξNeg := by
  rw [epsInsensitiveLoss_def]
  refine max_le (add_nonneg h.xiPos_nonneg h.xiNeg_nonneg) ?_
  have habs : |y - pred| ≤ ε + ξPos + ξNeg :=
    abs_le.mpr ⟨by linarith [h.sub_le_add_xiNeg, h.xiPos_nonneg],
      by linarith [h.sub_le_add_xiPos, h.xiNeg_nonneg]⟩
  linarith

/-- Minimal upper tube slack $\xi^+_\varepsilon(y, \hat{y}) = \max(0, y - \hat{y} - \varepsilon)$.
-/
noncomputable def posTubeSlack (ε y pred : ℝ) : ℝ := max 0 (y - pred - ε)

lemma posTubeSlack_def (ε y pred : ℝ) : posTubeSlack ε y pred = max 0 (y - pred - ε) := by rfl

/-- Minimal lower tube slack $\xi^-_\varepsilon(y, \hat{y}) = \max(0, \hat{y} - y - \varepsilon)$.
-/
noncomputable def negTubeSlack (ε y pred : ℝ) : ℝ := max 0 (pred - y - ε)

lemma negTubeSlack_def (ε y pred : ℝ) : negTubeSlack ε y pred = max 0 (pred - y - ε) := by rfl

/-- Nonnegativity of `posTubeSlack`. -/
theorem posTubeSlack_nonneg (ε y pred : ℝ) : 0 ≤ posTubeSlack ε y pred :=
  le_max_left 0 (y - pred - ε)

/-- Nonnegativity of `negTubeSlack`. -/
theorem negTubeSlack_nonneg (ε y pred : ℝ) : 0 ≤ negTubeSlack ε y pred :=
  le_max_left 0 (pred - y - ε)

@[simp, grind =] lemma negTubeSlack_eq_posTubeSlack_swap (ε y pred : ℝ) :
    negTubeSlack ε y pred = posTubeSlack ε pred y := by rfl

/-- The minimal slacks `(posTubeSlack ε y pred, negTubeSlack ε y pred)` always satisfy
`IsEpsTubeSlack`. -/
theorem isEpsTubeSlack_posTubeSlack_negTubeSlack (ε y pred : ℝ) :
    IsEpsTubeSlack ε y pred (posTubeSlack ε y pred) (negTubeSlack ε y pred) :=
  ⟨posTubeSlack_nonneg ε y pred, negTubeSlack_nonneg ε y pred,
    by rw [posTubeSlack_def]; linarith [le_max_right 0 (y - pred - ε)],
    by rw [negTubeSlack_def]; linarith [le_max_right 0 (pred - y - ε)]⟩

/-- For $\varepsilon \ge 0$, the sum of the minimal upper and lower tube slacks equals
$\ell_\varepsilon(y - \hat{y})$. -/
theorem posTubeSlack_add_negTubeSlack {ε : ℝ} (hε : 0 ≤ ε) (y pred : ℝ) :
    posTubeSlack ε y pred + negTubeSlack ε y pred = epsInsensitiveLoss ε (y - pred) := by
  rw [posTubeSlack_def, negTubeSlack_def, epsInsensitiveLoss_def]
  rcases le_or_gt 0 (y - pred) with hd | hd
  · rw [abs_of_nonneg hd, max_eq_left (by linarith : pred - y - ε ≤ 0), add_zero]
  · rw [abs_of_neg hd, max_eq_left (by linarith : y - pred - ε ≤ 0), zero_add, neg_sub]

/-- Complementarity of the minimal tube slacks: for $\varepsilon \ge 0$, at most one of
`posTubeSlack ε y pred` and `negTubeSlack ε y pred` is nonzero. -/
theorem posTubeSlack_mul_negTubeSlack {ε : ℝ} (hε : 0 ≤ ε) (y pred : ℝ) :
    posTubeSlack ε y pred * negTubeSlack ε y pred = 0 := by
  rw [posTubeSlack_def, negTubeSlack_def]
  rcases le_or_gt 0 (y - pred) with hd | hd
  · rw [max_eq_left (by linarith : pred - y - ε ≤ 0), mul_zero]
  · rw [max_eq_left (by linarith : y - pred - ε ≤ 0), zero_mul]

/-- Epigraph variational characterization: for $\varepsilon \ge 0$,
`epsInsensitiveLoss ε (y - pred)` is the least value of `ξPos + ξNeg` over feasible tube slacks. -/
theorem isLeast_add_of_isEpsTubeSlack {ε : ℝ} (hε : 0 ≤ ε) (y pred : ℝ) :
    IsLeast ((fun p : ℝ × ℝ ↦ p.1 + p.2) '' {p | IsEpsTubeSlack ε y pred p.1 p.2})
      (epsInsensitiveLoss ε (y - pred)) := by
  refine ⟨⟨(posTubeSlack ε y pred, negTubeSlack ε y pred),
    isEpsTubeSlack_posTubeSlack_negTubeSlack ε y pred,
    posTubeSlack_add_negTubeSlack hε y pred⟩, ?_⟩
  rintro _ ⟨⟨ξPos, ξNeg⟩, hfeas, rfl⟩
  exact epsInsensitiveLoss_sub_le_add_of_isEpsTubeSlack hfeas

end EpsInsensitiveLoss

/-! ### Primal $\varepsilon$-SVR in a Real Inner Product Feature Space -/

section PrimalSVR

variable {X ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Affine feature-space predictor $f_{w,b}(z) = \langle w, \Phi(z) \rangle + b$. -/
def svrLinearPredictor (Φ : X → H) (w : H) (b : ℝ) (z : X) : ℝ := ⟪w, Φ z⟫_ℝ + b

lemma svrLinearPredictor_def (Φ : X → H) (w : H) (b : ℝ) :
    svrLinearPredictor Φ w b = fun z ↦ ⟪w, Φ z⟫_ℝ + b := by rfl

@[simp, grind =] lemma svrLinearPredictor_apply (Φ : X → H) (w : H) (b : ℝ) (z : X) :
    svrLinearPredictor Φ w b z = ⟪w, Φ z⟫_ℝ + b := by rfl

/-- Primal slack feasibility for $\varepsilon$-SVR across all sample indices $i \in \iota$. -/
def IsSVRPrimalFeasible (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ε : ℝ) (w : H) (b : ℝ)
    (ξPos ξNeg : ι → ℝ) : Prop :=
  ∀ i : ι, IsEpsTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i)) (ξPos i) (ξNeg i)

lemma isSVRPrimalFeasible_def (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ε : ℝ) (w : H) (b : ℝ)
    (ξPos ξNeg : ι → ℝ) :
    IsSVRPrimalFeasible Φ x y ε w b ξPos ξNeg =
      (∀ i : ι, IsEpsTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i)) (ξPos i) (ξNeg i)) := by rfl

@[grind =] lemma isSVRPrimalFeasible_iff {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ε : ℝ}
    {w : H} {b : ℝ} {ξPos ξNeg : ι → ℝ} :
    IsSVRPrimalFeasible Φ x y ε w b ξPos ξNeg ↔
      ∀ i : ι, IsEpsTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i)) (ξPos i) (ξNeg i) := Iff.rfl

/-- The primal feasible set in $H \times \mathbb{R} \times \mathbb{R}^\iota \times \mathbb{R}^\iota$
for the slack-constrained $\varepsilon$-SVR program. -/
def svrPrimalFeasibleSet (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ε : ℝ) :
    Set (H × ℝ × (ι → ℝ) × (ι → ℝ)) :=
  {p | IsSVRPrimalFeasible Φ x y ε p.1 p.2.1 p.2.2.1 p.2.2.2}

lemma svrPrimalFeasibleSet_def (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ε : ℝ) :
    svrPrimalFeasibleSet Φ x y ε =
      {p | IsSVRPrimalFeasible Φ x y ε p.1 p.2.1 p.2.2.1 p.2.2.2} := by rfl

@[simp, grind =] lemma mem_svrPrimalFeasibleSet_iff {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ε : ℝ}
    {p : H × ℝ × (ι → ℝ) × (ι → ℝ)} :
    p ∈ svrPrimalFeasibleSet Φ x y ε ↔
      IsSVRPrimalFeasible Φ x y ε p.1 p.2.1 p.2.2.1 p.2.2.2 := Iff.rfl

/-- Exact affine-combination curvature identity for $\frac{1}{2}\|w\|^2$ in a real inner product
space: $\frac{1}{2}\|a w_1 + \beta w_2\|^2 = a \frac{1}{2}\|w_1\|^2 + \beta \frac{1}{2}\|w_2\|^2 -
\frac{1}{2} a \beta \|w_1 - w_2\|^2$ whenever $a + \beta = 1$. -/
theorem half_norm_combo_sq_eq (w₁ w₂ : H) {a β : ℝ} (hab : a + β = 1) :
    (1 / 2 : ℝ) * ‖a • w₁ + β • w₂‖ ^ 2 =
      a * ((1 / 2 : ℝ) * ‖w₁‖ ^ 2) + β * ((1 / 2 : ℝ) * ‖w₂‖ ^ 2) -
        (1 / 2 : ℝ) * a * β * ‖w₁ - w₂‖ ^ 2 := by
  have hβ : β = 1 - a := by linarith
  subst hβ
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [RCLike.conj_to_real, mul_pow, sq_abs]
  ring

/-- Strict convexity of $w \mapsto \frac{1}{2}\|w\|^2$ on any real inner product space `H`. -/
theorem strictConvexOn_half_norm_sq :
    StrictConvexOn ℝ (Set.univ : Set H) fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ hne a β ha hβ hab ↦ ?_⟩
  dsimp only
  rw [half_norm_combo_sq_eq w₁ w₂ hab]
  have hpos : 0 < ‖w₁ - w₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hterm : 0 < (1 / 2 : ℝ) * a * β * ‖w₁ - w₂‖ ^ 2 := by positivity
  simp only [smul_eq_mul]; linarith

/-- Convexity of the primal slack feasible set `svrPrimalFeasibleSet Φ x y ε`. -/
theorem convex_svrPrimalFeasibleSet (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ε : ℝ) :
    Convex ℝ (svrPrimalFeasibleSet Φ x y ε) := by
  intro p hp q hq a β ha hβ hab i
  have hpi := hp i; have hqi := hq i
  have hpred : svrLinearPredictor Φ (a • p.1 + β • q.1) (a * p.2.1 + β * q.2.1) (x i) =
      a * svrLinearPredictor Φ p.1 p.2.1 (x i) + β * svrLinearPredictor Φ q.1 q.2.1 (x i) := by
    simp only [svrLinearPredictor_apply, inner_add_left, real_inner_smul_left]; ring
  refine ⟨add_nonneg (mul_nonneg ha hpi.xiPos_nonneg) (mul_nonneg hβ hqi.xiPos_nonneg),
    add_nonneg (mul_nonneg ha hpi.xiNeg_nonneg) (mul_nonneg hβ hqi.xiNeg_nonneg), ?_, ?_⟩
  · change y i - svrLinearPredictor Φ (a • p.1 + β • q.1) (a * p.2.1 + β * q.2.1) (x i) ≤
      ε + (a * p.2.2.1 i + β * q.2.2.1 i)
    rw [hpred]
    calc y i - (a * svrLinearPredictor Φ p.1 p.2.1 (x i) +
            β * svrLinearPredictor Φ q.1 q.2.1 (x i))
        = a * (y i - svrLinearPredictor Φ p.1 p.2.1 (x i)) +
            β * (y i - svrLinearPredictor Φ q.1 q.2.1 (x i)) := by linear_combination -y i * hab
      _ ≤ a * (ε + p.2.2.1 i) + β * (ε + q.2.2.1 i) :=
          add_le_add (mul_le_mul_of_nonneg_left hpi.sub_le_add_xiPos ha)
            (mul_le_mul_of_nonneg_left hqi.sub_le_add_xiPos hβ)
      _ = ε + (a * p.2.2.1 i + β * q.2.2.1 i) := by linear_combination ε * hab
  · change svrLinearPredictor Φ (a • p.1 + β • q.1) (a * p.2.1 + β * q.2.1) (x i) - y i ≤
      ε + (a * p.2.2.2 i + β * q.2.2.2 i)
    rw [hpred]
    calc (a * svrLinearPredictor Φ p.1 p.2.1 (x i) +
            β * svrLinearPredictor Φ q.1 q.2.1 (x i)) - y i
        = a * (svrLinearPredictor Φ p.1 p.2.1 (x i) - y i) +
            β * (svrLinearPredictor Φ q.1 q.2.1 (x i) - y i) := by linear_combination y i * hab
      _ ≤ a * (ε + p.2.2.2 i) + β * (ε + q.2.2.2 i) :=
          add_le_add (mul_le_mul_of_nonneg_left hpi.sub_le_add_xiNeg ha)
            (mul_le_mul_of_nonneg_left hqi.sub_le_add_xiNeg hβ)
      _ = ε + (a * p.2.2.2 i + β * q.2.2.2 i) := by linear_combination ε * hab

/-- Closedness of the primal slack feasible set `svrPrimalFeasibleSet Φ x y ε`. -/
theorem isClosed_svrPrimalFeasibleSet (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ε : ℝ) :
    IsClosed (svrPrimalFeasibleSet Φ x y ε) := by
  rw [svrPrimalFeasibleSet_def]
  simp only [IsSVRPrimalFeasible, IsEpsTubeSlack, svrLinearPredictor_apply,
    ofPred_forall, ofPred_and]
  refine isClosed_iInter fun i ↦ ?_
  have hpred : Continuous fun p : H × ℝ × (ι → ℝ) × (ι → ℝ) ↦ ⟪p.1, Φ (x i)⟫_ℝ + p.2.1 :=
    (continuous_inner.comp (continuous_fst.prodMk continuous_const)).add
      (continuous_fst.comp continuous_snd)
  have hxiPos : Continuous fun p : H × ℝ × (ι → ℝ) × (ι → ℝ) ↦ p.2.2.1 i :=
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hxiNeg : Continuous fun p : H × ℝ × (ι → ℝ) × (ι → ℝ) ↦ p.2.2.2 i :=
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact (isClosed_le continuous_const hxiPos).inter
    ((isClosed_le continuous_const hxiNeg).inter
      ((isClosed_le (continuous_const.sub hpred) (continuous_const.add hxiPos)).inter
        (isClosed_le (hpred.sub continuous_const) (continuous_const.add hxiNeg))))

/-- Samplewise minimal slacks `(posTubeSlack ..., negTubeSlack ...)` are always primal feasible. -/
theorem isSVRPrimalFeasible_posTubeSlack_negTubeSlack (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (ε : ℝ) (w : H) (b : ℝ) :
    IsSVRPrimalFeasible Φ x y ε w b
      (fun i ↦ posTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i)))
      (fun i ↦ negTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i))) :=
  fun i ↦ isEpsTubeSlack_posTubeSlack_negTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i))

end PrimalSVR

section PrimalSlackObj

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]

/-- Primal slack objective
$P_C(w, \xi^+, \xi^-) = \frac{1}{2}\|w\|^2 + C \sum_i (\xi_i^+ + \xi_i^-)$. -/
noncomputable def svrPrimalSlackObj (C : ℝ) (w : H) (ξPos ξNeg : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, (ξPos i + ξNeg i)

lemma svrPrimalSlackObj_def (C : ℝ) (w : H) (ξPos ξNeg : ι → ℝ) :
    svrPrimalSlackObj C w ξPos ξNeg = (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, (ξPos i + ξNeg i) := by
  rfl

@[simp, grind =] lemma svrPrimalSlackObj_zero (C : ℝ) :
    svrPrimalSlackObj C (0 : H) (0 : ι → ℝ) (0 : ι → ℝ) = 0 := by
  simp [svrPrimalSlackObj_def]

end PrimalSlackObj

section FiniteSamplePrimal

variable {X ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unconstrained $\varepsilon$-SVR regularized empirical risk
$\mathcal{R}_{C,\varepsilon}(w, b) = \frac{1}{2}\|w\|^2 +
C \sum_i \ell_\varepsilon(y_i - f_{w,b}(x_i))$. -/
noncomputable def svrRegularizedRisk (Φ : X → H) (x : ι → X) (y : ι → ℝ) (C ε : ℝ)
    (wb : H × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖wb.1‖ ^ 2 +
    C * ∑ i : ι, epsInsensitiveLoss ε (y i - svrLinearPredictor Φ wb.1 wb.2 (x i))

lemma svrRegularizedRisk_def (Φ : X → H) (x : ι → X) (y : ι → ℝ) (C ε : ℝ) (wb : H × ℝ) :
    svrRegularizedRisk Φ x y C ε wb = (1 / 2 : ℝ) * ‖wb.1‖ ^ 2 +
      C * ∑ i : ι, epsInsensitiveLoss ε (y i - svrLinearPredictor Φ wb.1 wb.2 (x i)) := by rfl

lemma svrRegularizedRisk_pair (Φ : X → H) (x : ι → X) (y : ι → ℝ) (C ε : ℝ) (w : H) (b : ℝ) :
    svrRegularizedRisk Φ x y C ε (w, b) = (1 / 2 : ℝ) * ‖w‖ ^ 2 +
      C * ∑ i : ι, epsInsensitiveLoss ε (y i - svrLinearPredictor Φ w b (x i)) := by rfl

@[simp, grind =] lemma svrRegularizedRisk_zero_reg (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ε : ℝ)
    (wb : H × ℝ) : svrRegularizedRisk Φ x y 0 ε wb = (1 / 2 : ℝ) * ‖wb.1‖ ^ 2 := by
  simp [svrRegularizedRisk_def]

private lemma empLoss_combo_le (Φ : X → H) (x : ι → X) (y : ι → ℝ) (ε : ℝ) (wb₁ wb₂ : H × ℝ)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hab : a + β = 1) :
    (∑ i : ι, epsInsensitiveLoss ε
        (y i - svrLinearPredictor Φ (a • wb₁.1 + β • wb₂.1) (a * wb₁.2 + β * wb₂.2) (x i))) ≤
      a * (∑ i : ι, epsInsensitiveLoss ε (y i - svrLinearPredictor Φ wb₁.1 wb₁.2 (x i))) +
        β * (∑ i : ι, epsInsensitiveLoss ε (y i - svrLinearPredictor Φ wb₂.1 wb₂.2 (x i))) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hres : y i - svrLinearPredictor Φ (a • wb₁.1 + β • wb₂.1) (a * wb₁.2 + β * wb₂.2) (x i) =
      a • (y i - svrLinearPredictor Φ wb₁.1 wb₁.2 (x i)) +
        β • (y i - svrLinearPredictor Φ wb₂.1 wb₂.2 (x i)) := by
    simp only [svrLinearPredictor_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
    linear_combination -y i * hab
  rw [hres]
  simpa [smul_eq_mul] using
    (convexOn_epsInsensitiveLoss ε).2 (Set.mem_univ _) (Set.mem_univ _) ha hβ hab

/-- Joint convexity of `svrRegularizedRisk Φ x y C ε` on `Set.univ : Set (H × ℝ)` when $C \ge 0$. -/
theorem convexOn_svrRegularizedRisk {C : ℝ} (hC : 0 ≤ C) (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (ε : ℝ) : ConvexOn ℝ Set.univ (svrRegularizedRisk Φ x y C ε) := by
  refine ⟨convex_univ, fun wb₁ _ wb₂ _ a β ha hβ hab ↦ ?_⟩
  change svrRegularizedRisk Φ x y C ε (a • wb₁.1 + β • wb₂.1, a * wb₁.2 + β * wb₂.2) ≤
    a * svrRegularizedRisk Φ x y C ε wb₁ + β * svrRegularizedRisk Φ x y C ε wb₂
  rw [svrRegularizedRisk_pair, svrRegularizedRisk_def, svrRegularizedRisk_def,
    half_norm_combo_sq_eq wb₁.1 wb₂.1 hab]
  have hloss := mul_le_mul_of_nonneg_left (empLoss_combo_le Φ x y ε wb₁ wb₂ ha hβ hab) hC
  have hnn : 0 ≤ (1 / 2 : ℝ) * a * β * ‖wb₁.1 - wb₂.1‖ ^ 2 := by positivity
  linarith

/-- Convexity of $(w, b, \xi^+, \xi^-) \mapsto \mathrm{svrPrimalSlackObj}\; C\; w\; \xi^+\; \xi^-$
on $H \times \mathbb{R} \times (\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})$. -/
theorem convexOn_svrPrimalSlackObj (C : ℝ) :
    ConvexOn ℝ Set.univ
      (fun p : H × ℝ × (ι → ℝ) × (ι → ℝ) ↦ svrPrimalSlackObj C p.1 p.2.2.1 p.2.2.2) := by
  refine ⟨convex_univ, fun p _ q _ a β ha hβ hab ↦ ?_⟩
  simp only [svrPrimalSlackObj_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [half_norm_combo_sq_eq p.1 q.1 hab]
  have hlin : ∑ i : ι, (a * p.2.2.1 i + β * q.2.2.1 i + (a * p.2.2.2 i + β * q.2.2.2 i)) =
      a * (∑ i : ι, (p.2.2.1 i + p.2.2.2 i)) + β * (∑ i : ι, (q.2.2.1 i + q.2.2.2 i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin]
  have hnn : 0 ≤ (1 / 2 : ℝ) * a * β * ‖p.1 - q.1‖ ^ 2 := by positivity
  linarith

/-- For $C \ge 0$, every primal-feasible slack tuple upper-bounds `svrRegularizedRisk`. -/
theorem svrRegularizedRisk_le_svrPrimalSlackObj {C : ℝ} (hC : 0 ≤ C) {Φ : X → H} {x : ι → X}
    {y : ι → ℝ} {ε : ℝ} {w : H} {b : ℝ} {ξPos ξNeg : ι → ℝ}
    (hfeas : IsSVRPrimalFeasible Φ x y ε w b ξPos ξNeg) :
    svrRegularizedRisk Φ x y C ε (w, b) ≤ svrPrimalSlackObj C w ξPos ξNeg := by
  rw [svrRegularizedRisk_pair, svrPrimalSlackObj_def]
  gcongr with i
  exact epsInsensitiveLoss_sub_le_add_of_isEpsTubeSlack (hfeas i)

/-- For $\varepsilon \ge 0$, evaluating `svrPrimalSlackObj` at the samplewise minimal tube slacks
recovers `svrRegularizedRisk` identically. -/
theorem svrPrimalSlackObj_posTubeSlack_negTubeSlack {ε : ℝ} (hε : 0 ≤ ε) (Φ : X → H)
    (x : ι → X) (y : ι → ℝ) (C : ℝ) (w : H) (b : ℝ) :
    svrPrimalSlackObj C w
      (fun i ↦ posTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i)))
      (fun i ↦ negTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i))) =
      svrRegularizedRisk Φ x y C ε (w, b) := by
  rw [svrPrimalSlackObj_def, svrRegularizedRisk_pair]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦
    posTubeSlack_add_negTubeSlack hε (y i) (svrLinearPredictor Φ w b (x i))

/-- Exact primal equivalence ($C \ge 0$, $\varepsilon \ge 0$): `(w, b)` globally minimizes
`svrRegularizedRisk` on `H × ℝ` if and only if `(w, b)` equipped with its minimal tube slacks
globally minimizes `svrPrimalSlackObj` over `svrPrimalFeasibleSet`. -/
theorem isMinOn_svrRegularizedRisk_iff_svrPrimalSlackObj {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) (w : H) (b : ℝ) :
    IsMinOn (svrRegularizedRisk Φ x y C ε) Set.univ (w, b) ↔
      IsMinOn (fun p : H × ℝ × (ι → ℝ) × (ι → ℝ) ↦ svrPrimalSlackObj C p.1 p.2.2.1 p.2.2.2)
        (svrPrimalFeasibleSet Φ x y ε)
        (w, b, fun i ↦ posTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i)),
          fun i ↦ negTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i))) := by
  constructor
  · intro hmin p hp
    change svrPrimalSlackObj C w _ _ ≤ svrPrimalSlackObj C p.1 p.2.2.1 p.2.2.2
    rw [svrPrimalSlackObj_posTubeSlack_negTubeSlack hε]
    exact (hmin (Set.mem_univ (p.1, p.2.1))).trans (svrRegularizedRisk_le_svrPrimalSlackObj hC hp)
  · intro hmin wb _
    change svrRegularizedRisk Φ x y C ε (w, b) ≤ svrRegularizedRisk Φ x y C ε wb
    rw [← svrPrimalSlackObj_posTubeSlack_negTubeSlack hε Φ x y C w b,
      ← svrPrimalSlackObj_posTubeSlack_negTubeSlack hε Φ x y C wb.1 wb.2]
    exact @hmin (wb.1, wb.2,
      fun i ↦ posTubeSlack ε (y i) (svrLinearPredictor Φ wb.1 wb.2 (x i)),
      fun i ↦ negTubeSlack ε (y i) (svrLinearPredictor Φ wb.1 wb.2 (x i)))
      (isSVRPrimalFeasible_posTubeSlack_negTubeSlack Φ x y ε wb.1 wb.2)

/-- Uniqueness of the optimal feature weight vector $w^* \in H$: when $C \ge 0$, any two global
minimizers of `svrRegularizedRisk Φ x y C ε` on `H × ℝ` share the same feature weight. -/
theorem eq_fst_of_isMinOn_svrRegularizedRisk {C : ℝ} (hC : 0 ≤ C) {Φ : X → H} {x : ι → X}
    {y : ι → ℝ} {ε : ℝ} {wb₁ wb₂ : H × ℝ}
    (h₁ : IsMinOn (svrRegularizedRisk Φ x y C ε) Set.univ wb₁)
    (h₂ : IsMinOn (svrRegularizedRisk Φ x y C ε) Set.univ wb₂) : wb₁.1 = wb₂.1 := by
  by_contra hne
  have heq : svrRegularizedRisk Φ x y C ε wb₁ = svrRegularizedRisk Φ x y C ε wb₂ :=
    le_antisymm (h₁ (Set.mem_univ wb₂)) (h₂ (Set.mem_univ wb₁))
  have hm_le : svrRegularizedRisk Φ x y C ε wb₁ ≤
      svrRegularizedRisk Φ x y C ε
        ((1 / 2 : ℝ) • wb₁.1 + (1 / 2 : ℝ) • wb₂.1,
          (1 / 2 : ℝ) * wb₁.2 + (1 / 2 : ℝ) * wb₂.2) :=
    h₁ (Set.mem_univ _)
  have hloss := mul_le_mul_of_nonneg_left
    (empLoss_combo_le Φ x y ε wb₁ wb₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) hC
  have hnorm := half_norm_combo_sq_eq wb₁.1 wb₂.1
    (a := (1 / 2 : ℝ)) (β := (1 / 2 : ℝ)) (by norm_num)
  have hpos : 0 < ‖wb₁.1 - wb₂.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [svrRegularizedRisk_pair] at hm_le
  rw [svrRegularizedRisk_def, svrRegularizedRisk_def] at heq
  rw [svrRegularizedRisk_def] at hm_le
  linarith

end FiniteSamplePrimal

/-! ### Kernel Gram Dual Quadratic Program, Convexity, and Global Attainment -/

section KernelDualQP

variable {X ι H : Type*}

/-- Sample Gram matrix $G_{ij} = K(x_i, x_j)$ associated with a scalar kernel `K` and sample `x`. -/
def svrGramMatrix (K : X → X → ℝ) (x : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ K (x i) (x j)

lemma svrGramMatrix_def (K : X → X → ℝ) (x : ι → X) :
    svrGramMatrix K x = Matrix.of fun i j ↦ K (x i) (x j) := by rfl

@[simp, grind =] lemma svrGramMatrix_apply (K : X → X → ℝ) (x : ι → X) (i j : ι) :
    svrGramMatrix K x i j = K (x i) (x j) := by rfl

/-- Pulling back a positive semidefinite kernel `K` along `x : ι → X` yields a positive
semidefinite sample Gram matrix. -/
theorem posSemidef_svrGramMatrix_of_posSemidef {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : ι → X) : (svrGramMatrix K x).PosSemidef := by
  have heq : svrGramMatrix K x = (Matrix.of K).submatrix x x := by ext i j; rfl
  rw [heq]; exact hK.submatrix x

/-- Whenever `K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ` for a feature map `Φ : X → H` into a real pre-inner-product
space, `svrGramMatrix K x` is positive semidefinite. -/
theorem posSemidef_svrGramMatrix_of_inner_eq [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : X → X → ℝ} {Φ : X → H} (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) (x : ι → X) :
    (svrGramMatrix K x).PosSemidef :=
  TauCeti.posSemidef_of_inner_eq (Φ₀ := Φ ∘ x) fun i j ↦ (hK (x i) (x j)).symm

/-- Net dual multiplier vector $\beta = \alpha^+ - \alpha^-$. -/
def svrNetDual (αPos αNeg : ι → ℝ) : ι → ℝ := αPos - αNeg

lemma svrNetDual_def (αPos αNeg : ι → ℝ) : svrNetDual αPos αNeg = αPos - αNeg := by rfl

@[simp, grind =] lemma svrNetDual_apply (αPos αNeg : ι → ℝ) (i : ι) :
    svrNetDual αPos αNeg i = αPos i - αNeg i := by rfl

/-- Stacked $2 \times 2$ block Hessian $\begin{pmatrix} G & -G \\ -G & G \end{pmatrix}$ of the
minimization form of the $\varepsilon$-SVR dual quadratic program. -/
def svrDualHessian (K : X → X → ℝ) (x : ι → X) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (svrGramMatrix K x) (-svrGramMatrix K x)
    (-svrGramMatrix K x) (svrGramMatrix K x)

lemma svrDualHessian_def (K : X → X → ℝ) (x : ι → X) :
    svrDualHessian K x = Matrix.fromBlocks (svrGramMatrix K x) (-svrGramMatrix K x)
      (-svrGramMatrix K x) (svrGramMatrix K x) := by rfl

/-- Stacked linear cost vector $(\varepsilon - y, \varepsilon + y)$ of the minimization form of the
$\varepsilon$-SVR dual quadratic program. -/
def svrDualLinearVec (y : ι → ℝ) (ε : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ ε - y i) (fun i ↦ ε + y i)

lemma svrDualLinearVec_def (y : ι → ℝ) (ε : ℝ) :
    svrDualLinearVec y ε = Sum.elim (fun i ↦ ε - y i) (fun i ↦ ε + y i) := by rfl

@[simp, grind =] lemma svrDualLinearVec_inl (y : ι → ℝ) (ε : ℝ) (i : ι) :
    svrDualLinearVec y ε (Sum.inl i) = ε - y i := by rfl

@[simp, grind =] lemma svrDualLinearVec_inr (y : ι → ℝ) (ε : ℝ) (i : ι) :
    svrDualLinearVec y ε (Sum.inr i) = ε + y i := by rfl

/-- Over any index type `ι`, the block Hessian `svrDualHessian K x` is positive semidefinite if and
only if the sample Gram matrix `svrGramMatrix K x` is positive semidefinite. -/
theorem posSemidef_svrDualHessian_iff {K : X → X → ℝ} {x : ι → X} :
    (svrDualHessian K x).PosSemidef ↔ (svrGramMatrix K x).PosSemidef := by
  constructor
  · intro hH; simpa [svrDualHessian_def] using hH.toBlocks₁₁
  · intro hG
    let σ : ι ⊕ ι → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    let π : ι ⊕ ι → ι := Sum.elim id id
    have hrank : (Matrix.vecMulVec (star σ) σ).PosSemidef :=
      Matrix.posSemidef_vecMulVec_star_self σ
    have hpull : ((svrGramMatrix K x).submatrix π π).PosSemidef := hG.submatrix π
    have heq : svrDualHessian K x =
        Matrix.vecMulVec (star σ) σ ⊙ ((svrGramMatrix K x).submatrix π π) := by
      ext a b
      cases a <;> cases b <;>
        simp [svrDualHessian_def, σ, π, Matrix.hadamard_apply, Matrix.vecMulVec_apply]
    rw [heq]; exact hrank.hadamard hpull

/-- Positive semidefiniteness of `svrGramMatrix K x` implies positive semidefiniteness of
`svrDualHessian K x`. -/
theorem posSemidef_svrDualHessian {K : X → X → ℝ} {x : ι → X}
    (hG : (svrGramMatrix K x).PosSemidef) : (svrDualHessian K x).PosSemidef :=
  posSemidef_svrDualHessian_iff.mpr hG

section FiniteSampleDual

variable [Fintype ι]

/-- Kernel expansion predictor $g(z) = \sum_{i \in \iota} \alpha_i K(x_i, z) + b$. -/
def svrKernelPredictor (K : X → X → ℝ) (x : ι → X) (α : ι → ℝ) (b : ℝ) (z : X) : ℝ :=
  (∑ i : ι, α i * K (x i) z) + b

lemma svrKernelPredictor_def (K : X → X → ℝ) (x : ι → X) (α : ι → ℝ) (b : ℝ) :
    svrKernelPredictor K x α b = fun z ↦ (∑ i : ι, α i * K (x i) z) + b := by rfl

@[simp, grind =] lemma svrKernelPredictor_apply (K : X → X → ℝ) (x : ι → X) (α : ι → ℝ) (b : ℝ)
    (z : X) : svrKernelPredictor K x α b z = (∑ i : ι, α i * K (x i) z) + b := by rfl

/-- Dual box and zero-sum feasibility predicate for $\varepsilon$-SVR:
$0 \le \alpha_i^+ \le C$, $0 \le \alpha_i^- \le C$, and $\sum_i (\alpha_i^+ - \alpha_i^-) = 0$. -/
def IsSVRDualFeasible (C : ℝ) (αPos αNeg : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ αPos i ∧ αPos i ≤ C) ∧
    (∀ i : ι, 0 ≤ αNeg i ∧ αNeg i ≤ C) ∧ ∑ i : ι, (αPos i - αNeg i) = 0

lemma isSVRDualFeasible_def (C : ℝ) (αPos αNeg : ι → ℝ) :
    IsSVRDualFeasible C αPos αNeg =
      ((∀ i : ι, 0 ≤ αPos i ∧ αPos i ≤ C) ∧
        (∀ i : ι, 0 ≤ αNeg i ∧ αNeg i ≤ C) ∧ ∑ i : ι, (αPos i - αNeg i) = 0) := by rfl

@[grind =] lemma isSVRDualFeasible_iff {C : ℝ} {αPos αNeg : ι → ℝ} :
    IsSVRDualFeasible C αPos αNeg ↔
      (∀ i : ι, 0 ≤ αPos i ∧ αPos i ≤ C) ∧
        (∀ i : ι, 0 ≤ αNeg i ∧ αNeg i ≤ C) ∧ ∑ i : ι, (αPos i - αNeg i) = 0 := Iff.rfl

/-- Lower bound $0 \le \alpha_i^+$ from `IsSVRDualFeasible`. -/
theorem IsSVRDualFeasible.alphaPos_nonneg {C : ℝ} {αPos αNeg : ι → ℝ}
    (h : IsSVRDualFeasible C αPos αNeg) (i : ι) : 0 ≤ αPos i := (h.1 i).1

/-- Upper box bound $\alpha_i^+ \le C$ from `IsSVRDualFeasible`. -/
theorem IsSVRDualFeasible.alphaPos_le {C : ℝ} {αPos αNeg : ι → ℝ}
    (h : IsSVRDualFeasible C αPos αNeg) (i : ι) : αPos i ≤ C := (h.1 i).2

/-- Lower bound $0 \le \alpha_i^-$ from `IsSVRDualFeasible`. -/
theorem IsSVRDualFeasible.alphaNeg_nonneg {C : ℝ} {αPos αNeg : ι → ℝ}
    (h : IsSVRDualFeasible C αPos αNeg) (i : ι) : 0 ≤ αNeg i := (h.2.1 i).1

/-- Upper box bound $\alpha_i^- \le C$ from `IsSVRDualFeasible`. -/
theorem IsSVRDualFeasible.alphaNeg_le {C : ℝ} {αPos αNeg : ι → ℝ}
    (h : IsSVRDualFeasible C αPos αNeg) (i : ι) : αNeg i ≤ C := (h.2.1 i).2

/-- Zero-sum balance $\sum_i (\alpha_i^+ - \alpha_i^-) = 0$ from `IsSVRDualFeasible`. -/
theorem IsSVRDualFeasible.sum_sub_eq_zero {C : ℝ} {αPos αNeg : ι → ℝ}
    (h : IsSVRDualFeasible C αPos αNeg) : ∑ i : ι, (αPos i - αNeg i) = 0 := h.2.2

/-- The dual feasible box-hyperplane polytope in
$(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})$. -/
def svrDualFeasibleSet (C : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | IsSVRDualFeasible C p.1 p.2}

lemma svrDualFeasibleSet_def (C : ℝ) :
    svrDualFeasibleSet (ι := ι) C = {p | IsSVRDualFeasible C p.1 p.2} := by rfl

@[simp, grind =] lemma mem_svrDualFeasibleSet_iff {C : ℝ} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ svrDualFeasibleSet C ↔ IsSVRDualFeasible C p.1 p.2 := Iff.rfl

/-- For $C \ge 0$, the origin $(0, 0)$ belongs to `svrDualFeasibleSet C`. -/
theorem zero_mem_svrDualFeasibleSet {C : ℝ} (hC : 0 ≤ C) :
    (0, 0) ∈ svrDualFeasibleSet (ι := ι) C :=
  ⟨fun _ ↦ ⟨le_rfl, hC⟩, fun _ ↦ ⟨le_rfl, hC⟩, by simp⟩

/-- Sharpness of $C \ge 0$: when `ι` is nonempty and $C < 0$, `svrDualFeasibleSet C` is empty. -/
theorem svrDualFeasibleSet_eq_empty_of_neg [Nonempty ι] {C : ℝ} (hC : C < 0) :
    svrDualFeasibleSet (ι := ι) C = ∅ := by
  ext ⟨αPos, αNeg⟩
  simp only [mem_svrDualFeasibleSet_iff, mem_empty_iff_false, iff_false]
  intro h; obtain ⟨i₀⟩ := ‹Nonempty ι›
  linarith [h.alphaPos_nonneg i₀, h.alphaPos_le i₀]

/-- Convexity of the dual feasible set `svrDualFeasibleSet C`. -/
theorem convex_svrDualFeasibleSet (C : ℝ) : Convex ℝ (svrDualFeasibleSet (ι := ι) C) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hp.alphaPos_nonneg i))
      (mul_nonneg hb (hq.alphaPos_nonneg i)), ?_⟩,
    fun i ↦ ⟨add_nonneg (mul_nonneg ha (hp.alphaNeg_nonneg i))
      (mul_nonneg hb (hq.alphaNeg_nonneg i)), ?_⟩, ?_⟩
  · calc a * p.1 i + b * q.1 i ≤ a * C + b * C :=
          add_le_add (mul_le_mul_of_nonneg_left (hp.alphaPos_le i) ha)
            (mul_le_mul_of_nonneg_left (hq.alphaPos_le i) hb)
      _ = C := by linear_combination C * hab
  · calc a * p.2 i + b * q.2 i ≤ a * C + b * C :=
          add_le_add (mul_le_mul_of_nonneg_left (hp.alphaNeg_le i) ha)
            (mul_le_mul_of_nonneg_left (hq.alphaNeg_le i) hb)
      _ = C := by linear_combination C * hab
  · change ∑ i : ι, ((a * p.1 i + b * q.1 i) - (a * p.2 i + b * q.2 i)) = 0
    have hsum : ∑ i : ι, ((a * p.1 i + b * q.1 i) - (a * p.2 i + b * q.2 i)) =
        a * (∑ i : ι, (p.1 i - p.2 i)) + b * (∑ i : ι, (q.1 i - q.2 i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hp.sum_sub_eq_zero, hq.sum_sub_eq_zero, mul_zero, mul_zero, add_zero]

/-- Closedness of the dual feasible set `svrDualFeasibleSet C`. -/
theorem isClosed_svrDualFeasibleSet (C : ℝ) : IsClosed (svrDualFeasibleSet (ι := ι) C) := by
  rw [svrDualFeasibleSet_def]
  simp only [IsSVRDualFeasible, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun i ↦ ?_).inter ((isClosed_iInter fun i ↦ ?_).inter ?_)
  · have hc : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 i :=
      (continuous_apply i).comp continuous_fst
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  · have hc : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 i :=
      (continuous_apply i).comp continuous_snd
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_snd)) continuous_const

/-- Compactness of the dual feasible set `svrDualFeasibleSet C`. -/
theorem isCompact_svrDualFeasibleSet (C : ℝ) : IsCompact (svrDualFeasibleSet (ι := ι) C) := by
  let B : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc 0 C
  have hB : IsCompact (B ×ˢ B) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  exact hB.of_isClosed_subset (isClosed_svrDualFeasibleSet C) fun p hp ↦
    ⟨fun i _ ↦ hp.1 i, fun i _ ↦ hp.2.1 i⟩

/-- Dual maximization objective of $\varepsilon$-SVR:
$D(\alpha^+, \alpha^-) = -\frac{1}{2}(\alpha^+ - \alpha^-)^\top G (\alpha^+ - \alpha^-) -
\varepsilon \sum_i (\alpha_i^+ + \alpha_i^-) + \sum_i y_i (\alpha_i^+ - \alpha_i^-)$. -/
noncomputable def svrDualObj (K : X → X → ℝ) (x : ι → X) (y : ι → ℝ) (ε : ℝ)
    (αPos αNeg : ι → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (svrNetDual αPos αNeg ⬝ᵥ (svrGramMatrix K x *ᵥ svrNetDual αPos αNeg)) -
    ε * (∑ i : ι, (αPos i + αNeg i)) + ∑ i : ι, y i * (αPos i - αNeg i)

lemma svrDualObj_def (K : X → X → ℝ) (x : ι → X) (y : ι → ℝ) (ε : ℝ) (αPos αNeg : ι → ℝ) :
    svrDualObj K x y ε αPos αNeg =
      -(1 / 2 : ℝ) * (svrNetDual αPos αNeg ⬝ᵥ (svrGramMatrix K x *ᵥ svrNetDual αPos αNeg)) -
        ε * (∑ i : ι, (αPos i + αNeg i)) + ∑ i : ι, y i * (αPos i - αNeg i) := by rfl

@[simp, grind =] lemma svrDualObj_zero (K : X → X → ℝ) (x : ι → X) (y : ι → ℝ) (ε : ℝ) :
    svrDualObj K x y ε 0 0 = 0 := by
  simp [svrDualObj_def, svrNetDual_def]

/-- Stacked minimization objective $Q(u) = -D(u \circ \mathrm{inl}, u \circ \mathrm{inr})$ on
$\iota \oplus \iota \to \mathbb{R}$. -/
noncomputable def svrDualMinObj (K : X → X → ℝ) (x : ι → X) (y : ι → ℝ) (ε : ℝ)
    (u : ι ⊕ ι → ℝ) : ℝ :=
  -svrDualObj K x y ε (u ∘ Sum.inl) (u ∘ Sum.inr)

lemma svrDualMinObj_def (K : X → X → ℝ) (x : ι → X) (y : ι → ℝ) (ε : ℝ) :
    svrDualMinObj K x y ε = fun u ↦ -svrDualObj K x y ε (u ∘ Sum.inl) (u ∘ Sum.inr) := by rfl

@[simp, grind =] lemma svrDualMinObj_apply (K : X → X → ℝ) (x : ι → X) (y : ι → ℝ) (ε : ℝ)
    (u : ι ⊕ ι → ℝ) :
    svrDualMinObj K x y ε u = -svrDualObj K x y ε (u ∘ Sum.inl) (u ∘ Sum.inr) := by rfl

/-- Exact canonical QP representation: `svrDualMinObj` coincides with `Optimization.qpObj` for
block Hessian `svrDualHessian K x` and linear cost `svrDualLinearVec y ε`. -/
theorem svrDualMinObj_eq_qpObj (K : X → X → ℝ) (x : ι → X) (y : ι → ℝ) (ε : ℝ)
    (u : ι ⊕ ι → ℝ) :
    svrDualMinObj K x y ε u = qpObj (svrDualHessian K x) (svrDualLinearVec y ε) u := by
  have hlin : svrDualLinearVec y ε ⬝ᵥ u =
      ε * (∑ i : ι, (u (Sum.inl i) + u (Sum.inr i))) -
        ∑ i : ι, y i * (u (Sum.inl i) - u (Sum.inr i)) := by
    simp only [dotProduct, Fintype.sum_sum_type, svrDualLinearVec_inl, svrDualLinearVec_inr,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad : u ⬝ᵥ (svrDualHessian K x *ᵥ u) =
      svrNetDual (u ∘ Sum.inl) (u ∘ Sum.inr) ⬝ᵥ
        (svrGramMatrix K x *ᵥ svrNetDual (u ∘ Sum.inl) (u ∘ Sum.inr)) := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, svrDualHessian_def,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, svrNetDual_apply, Function.comp_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [svrDualMinObj_apply, svrDualObj_def, qpObj_def, hlin, hquad]
  simp only [Function.comp_apply]; ring

/-- When `svrGramMatrix K x` is positive semidefinite, `svrDualMinObj K x y ε` is convex on
`Set.univ`. -/
theorem convexOn_svrDualMinObj_of_posSemidef {K : X → X → ℝ} {x : ι → X}
    (hG : (svrGramMatrix K x).PosSemidef) (y : ι → ℝ) (ε : ℝ) :
    ConvexOn ℝ Set.univ (svrDualMinObj K x y ε) := by
  rw [show svrDualMinObj K x y ε = qpObj (svrDualHessian K x) (svrDualLinearVec y ε) from
    funext (svrDualMinObj_eq_qpObj K x y ε)]
  exact convexOn_qpObj_of_posSemidef (posSemidef_svrDualHessian hG) (svrDualLinearVec y ε)

/-- When `svrGramMatrix K x` is positive semidefinite, `svrDualObj K x y ε` is jointly concave on
`(ι → ℝ) × (ι → ℝ)`. -/
theorem concaveOn_svrDualObj_of_posSemidef {K : X → X → ℝ} {x : ι → X}
    (hG : (svrGramMatrix K x).PosSemidef) (y : ι → ℝ) (ε : ℝ) :
    ConcaveOn ℝ Set.univ (fun p : (ι → ℝ) × (ι → ℝ) ↦ svrDualObj K x y ε p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  let u : ι ⊕ ι → ℝ := Sum.elim p.1 p.2
  let v : ι ⊕ ι → ℝ := Sum.elim q.1 q.2
  have huv : a • u + b • v = Sum.elim (a • p.1 + b • q.1) (a • p.2 + b • q.2) := by
    ext s; cases s <;> rfl
  have h := (convexOn_svrDualMinObj_of_posSemidef hG y ε).2 (Set.mem_univ u) (Set.mem_univ v)
    ha hb hab
  rw [huv] at h
  simp only [svrDualMinObj_apply, u, v, Sum.elim_comp_inl, Sum.elim_comp_inr, smul_eq_mul,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at h ⊢
  linarith

/-- Continuity of `svrDualObj K x y ε` on `(ι → ℝ) × (ι → ℝ)`. -/
theorem continuous_svrDualObj (K : X → X → ℝ) (x : ι → X) (y : ι → ℝ) (ε : ℝ) :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ svrDualObj K x y ε p.1 p.2 := by
  let L : (ι → ℝ) × (ι → ℝ) → (ι ⊕ ι → ℝ) := fun p ↦ Sum.elim p.1 p.2
  have hL : Continuous L := continuous_pi fun s ↦ by
    cases s with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  have heq : (fun p : (ι → ℝ) × (ι → ℝ) ↦ svrDualObj K x y ε p.1 p.2) =
      fun p ↦ -qpObj (svrDualHessian K x) (svrDualLinearVec y ε) (L p) := by
    ext p
    rw [← svrDualMinObj_eq_qpObj, svrDualMinObj_apply]
    simp only [L, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_neg]
  rw [heq]
  exact ((continuous_qpObj (svrDualHessian K x) (svrDualLinearVec y ε)).comp hL).neg

/-- Global attainment of the $\varepsilon$-SVR dual problem: for $C \ge 0$, `svrDualObj` attains a
global maximum on the nonempty compact polytope `svrDualFeasibleSet C`. -/
theorem exists_isMaxOn_svrDualObj {C : ℝ} (hC : 0 ≤ C) (K : X → X → ℝ) (x : ι → X) (y : ι → ℝ)
    (ε : ℝ) :
    ∃ p ∈ svrDualFeasibleSet (ι := ι) C,
      IsMaxOn (fun q : (ι → ℝ) × (ι → ℝ) ↦ svrDualObj K x y ε q.1 q.2)
        (svrDualFeasibleSet C) p :=
  (isCompact_svrDualFeasibleSet C).exists_isMaxOn ⟨(0, 0), zero_mem_svrDualFeasibleSet hC⟩
    (continuous_svrDualObj K x y ε).continuousOn

end FiniteSampleDual

end KernelDualQP

/-! ### Representer Formula, Exact Primal-Dual Gap Identity, Weak Duality, and KKT Optimality -/

section GapAndKKT

variable {X ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Dual representer weight vector $w(\alpha) = \sum_{i \in \iota} \alpha_i \Phi(x_i) \in H$. -/
def svrDualWeight (Φ : X → H) (x : ι → X) (α : ι → ℝ) : H := ∑ i : ι, α i • Φ (x i)

lemma svrDualWeight_def (Φ : X → H) (x : ι → X) (α : ι → ℝ) :
    svrDualWeight Φ x α = ∑ i : ι, α i • Φ (x i) := by rfl

@[simp, grind =] lemma svrDualWeight_zero (Φ : X → H) (x : ι → X) :
    svrDualWeight Φ x 0 = 0 := by simp [svrDualWeight_def]

/-- Inner product of `svrDualWeight Φ x α` against `Φ z` expressed in terms of `K`. -/
theorem inner_svrDualWeight_left {K : X → X → ℝ} {Φ : X → H}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) (x : ι → X) (α : ι → ℝ) (z : X) :
    ⟪svrDualWeight Φ x α, Φ z⟫_ℝ = ∑ i : ι, α i * K (x i) z := by
  rw [svrDualWeight_def, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, ← hK (x i) z]

/-- Squared norm of `svrDualWeight Φ x α` equals the Gram quadratic form
$\alpha^\top G(K, x) \alpha$. -/
theorem norm_svrDualWeight_sq {K : X → X → ℝ} {Φ : X → H}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) (x : ι → X) (α : ι → ℝ) :
    ‖svrDualWeight Φ x α‖ ^ 2 = α ⬝ᵥ (svrGramMatrix K x *ᵥ α) := by
  rw [← real_inner_self_eq_norm_sq, svrDualWeight_def, sum_inner]
  simp only [dotProduct, mulVec, svrGramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_sum]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, ← hK (x i) (x j), mul_comm]

/-- Pointwise representer evaluation: `svrLinearPredictor` at `svrDualWeight Φ x α` coincides with
`svrKernelPredictor K x α`. -/
theorem svrLinearPredictor_svrDualWeight {K : X → X → ℝ} {Φ : X → H}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) (x : ι → X) (α : ι → ℝ) (b : ℝ) (z : X) :
    svrLinearPredictor Φ (svrDualWeight Φ x α) b z = svrKernelPredictor K x α b z := by
  rw [svrLinearPredictor_apply, svrKernelPredictor_apply, inner_svrDualWeight_left hK]

/-- Function-level representer evaluation: `svrLinearPredictor Φ (svrDualWeight Φ x α) b` equals
`svrKernelPredictor K x α b`. -/
theorem svrLinearPredictor_svrDualWeight_eq {K : X → X → ℝ} {Φ : X → H}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) (x : ι → X) (α : ι → ℝ) (b : ℝ) :
    svrLinearPredictor Φ (svrDualWeight Φ x α) b = svrKernelPredictor K x α b :=
  funext (svrLinearPredictor_svrDualWeight hK x α b)

/-- **Exact algebraic primal-dual gap identity** for $\varepsilon$-SVR: along the zero-sum
hyperplane $\sum_i (\alpha_i^+ - \alpha_i^-) = 0$, the primal-dual difference decomposes into half
the squared feature-weight discrepancy plus the four complementary-slackness sums. -/
theorem svrPrimalSlackObj_sub_svrDualObj_eq {K : X → X → ℝ} {Φ : X → H}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) (x : ι → X) (y : ι → ℝ) (C ε : ℝ)
    (w : H) (b : ℝ) (ξPos ξNeg αPos αNeg : ι → ℝ)
    (hsum : ∑ i : ι, (αPos i - αNeg i) = 0) :
    svrPrimalSlackObj C w ξPos ξNeg - svrDualObj K x y ε αPos αNeg =
      (1 / 2 : ℝ) * ‖w - svrDualWeight Φ x (svrNetDual αPos αNeg)‖ ^ 2 +
        (∑ i : ι, αPos i * (ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i)))) +
        (∑ i : ι, αNeg i * (ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i))) +
        (∑ i : ι, (C - αPos i) * ξPos i) +
        (∑ i : ι, (C - αNeg i) * ξNeg i) := by
  have hnorm : ‖w - svrDualWeight Φ x (svrNetDual αPos αNeg)‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * (∑ i : ι, (αPos i - αNeg i) * svrLinearPredictor Φ w b (x i)) +
        svrNetDual αPos αNeg ⬝ᵥ (svrGramMatrix K x *ᵥ svrNetDual αPos αNeg) := by
    rw [norm_sub_sq_real, norm_svrDualWeight_sq hK]
    have hinner : ⟪w, svrDualWeight Φ x (svrNetDual αPos αNeg)⟫_ℝ =
        ∑ i : ι, (αPos i - αNeg i) * svrLinearPredictor Φ w b (x i) := by
      calc ⟪w, svrDualWeight Φ x (svrNetDual αPos αNeg)⟫_ℝ
          = (∑ i : ι, (αPos i - αNeg i) * ⟪w, Φ (x i)⟫_ℝ) +
              (∑ i : ι, (αPos i - αNeg i)) * b := by
            rw [hsum, zero_mul, add_zero, svrDualWeight_def, inner_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, svrNetDual_apply]
        _ = ∑ i : ι, (αPos i - αNeg i) * svrLinearPredictor Φ w b (x i) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [svrLinearPredictor_apply]; ring
    rw [hinner]
  have hterms :
      (∑ i : ι, αPos i * (ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i)))) +
        (∑ i : ι, αNeg i * (ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i))) +
        (∑ i : ι, (C - αPos i) * ξPos i) +
        (∑ i : ι, (C - αNeg i) * ξNeg i) =
      ε * (∑ i : ι, (αPos i + αNeg i)) + C * (∑ i : ι, (ξPos i + ξNeg i)) -
        (∑ i : ι, y i * (αPos i - αNeg i)) +
        ∑ i : ι, (αPos i - αNeg i) * svrLinearPredictor Φ w b (x i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [svrPrimalSlackObj_def, svrDualObj_def, hnorm]; linarith

/-- **Unconditional weak duality** for the slack-constrained $\varepsilon$-SVR program. -/
theorem svrDualObj_le_svrPrimalSlackObj {K : X → X → ℝ} {Φ : X → H}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) {x : ι → X} {y : ι → ℝ} {C ε : ℝ}
    {w : H} {b : ℝ} {ξPos ξNeg αPos αNeg : ι → ℝ}
    (hp : IsSVRPrimalFeasible Φ x y ε w b ξPos ξNeg)
    (hd : IsSVRDualFeasible C αPos αNeg) :
    svrDualObj K x y ε αPos αNeg ≤ svrPrimalSlackObj C w ξPos ξNeg := by
  have hgap := svrPrimalSlackObj_sub_svrDualObj_eq hK x y C ε w b ξPos ξNeg αPos αNeg
    hd.sum_sub_eq_zero
  have h₀ : 0 ≤ (1 / 2 : ℝ) * ‖w - svrDualWeight Φ x (svrNetDual αPos αNeg)‖ ^ 2 := by positivity
  have h₁ : 0 ≤ ∑ i : ι, αPos i * (ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i))) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd.alphaPos_nonneg i)
      (sub_nonneg.mpr (hp i).sub_le_add_xiPos)
  have h₂ : 0 ≤ ∑ i : ι, αNeg i * (ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd.alphaNeg_nonneg i)
      (sub_nonneg.mpr (hp i).sub_le_add_xiNeg)
  have h₃ : 0 ≤ ∑ i : ι, (C - αPos i) * ξPos i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hd.alphaPos_le i)) (hp i).xiPos_nonneg
  have h₄ : 0 ≤ ∑ i : ι, (C - αNeg i) * ξNeg i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hd.alphaNeg_le i)) (hp i).xiNeg_nonneg
  linarith

/-- **Weak duality for the unconstrained regularized risk**: when $\varepsilon \ge 0$, every
dual-feasible pair lower-bounds `svrRegularizedRisk Φ x y C ε (w, b)`. -/
theorem svrDualObj_le_svrRegularizedRisk {K : X → X → ℝ} {Φ : X → H}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) {ε : ℝ} (hε : 0 ≤ ε) {x : ι → X} {y : ι → ℝ}
    {C : ℝ} {αPos αNeg : ι → ℝ} (hd : IsSVRDualFeasible C αPos αNeg) (w : H) (b : ℝ) :
    svrDualObj K x y ε αPos αNeg ≤ svrRegularizedRisk Φ x y C ε (w, b) := by
  rw [← svrPrimalSlackObj_posTubeSlack_negTubeSlack hε]
  exact svrDualObj_le_svrPrimalSlackObj hK
    (isSVRPrimalFeasible_posTubeSlack_negTubeSlack Φ x y ε w b) hd

/-- Primal-dual Karush–Kuhn–Tucker optimality conditions for $\varepsilon$-SVR, bundling primal
feasibility, dual feasibility, representer weight stationarity, and the four complementary
slackness conditions. -/
def IsSVRKKT (Φ : X → H) (x : ι → X) (y : ι → ℝ) (C ε : ℝ) (w : H) (b : ℝ)
    (ξPos ξNeg αPos αNeg : ι → ℝ) : Prop :=
  IsSVRPrimalFeasible Φ x y ε w b ξPos ξNeg ∧
    IsSVRDualFeasible C αPos αNeg ∧
    w = svrDualWeight Φ x (svrNetDual αPos αNeg) ∧
    (∀ i : ι, αPos i * (ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i))) = 0) ∧
    (∀ i : ι, αNeg i * (ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i)) = 0) ∧
    (∀ i : ι, (C - αPos i) * ξPos i = 0) ∧
    (∀ i : ι, (C - αNeg i) * ξNeg i = 0)

lemma isSVRKKT_def (Φ : X → H) (x : ι → X) (y : ι → ℝ) (C ε : ℝ) (w : H) (b : ℝ)
    (ξPos ξNeg αPos αNeg : ι → ℝ) :
    IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg =
      (IsSVRPrimalFeasible Φ x y ε w b ξPos ξNeg ∧
        IsSVRDualFeasible C αPos αNeg ∧
        w = svrDualWeight Φ x (svrNetDual αPos αNeg) ∧
        (∀ i : ι, αPos i * (ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i))) = 0) ∧
        (∀ i : ι, αNeg i * (ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i)) = 0) ∧
        (∀ i : ι, (C - αPos i) * ξPos i = 0) ∧
        (∀ i : ι, (C - αNeg i) * ξNeg i = 0)) := by rfl

section KKTAPI

variable {Φ : X → H} {x : ι → X} {y : ι → ℝ} {C ε : ℝ} {w : H} {b : ℝ}
  {ξPos ξNeg αPos αNeg : ι → ℝ}

@[grind =] lemma isSVRKKT_iff :
    IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg ↔
      IsSVRPrimalFeasible Φ x y ε w b ξPos ξNeg ∧
        IsSVRDualFeasible C αPos αNeg ∧
        w = svrDualWeight Φ x (svrNetDual αPos αNeg) ∧
        (∀ i : ι, αPos i * (ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i))) = 0) ∧
        (∀ i : ι, αNeg i * (ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i)) = 0) ∧
        (∀ i : ι, (C - αPos i) * ξPos i = 0) ∧
        (∀ i : ι, (C - αNeg i) * ξNeg i = 0) := Iff.rfl

/-- Primal feasibility projection from `IsSVRKKT`. -/
theorem IsSVRKKT.primalFeasible (h : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) :
    IsSVRPrimalFeasible Φ x y ε w b ξPos ξNeg := h.1

/-- Dual feasibility projection from `IsSVRKKT`. -/
theorem IsSVRKKT.dualFeasible (h : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) :
    IsSVRDualFeasible C αPos αNeg := h.2.1

/-- Representer weight identity from `IsSVRKKT`. -/
theorem IsSVRKKT.weight_eq (h : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) :
    w = svrDualWeight Φ x (svrNetDual αPos αNeg) := h.2.2.1

/-- Upper tube complementary slackness from `IsSVRKKT`. -/
theorem IsSVRKKT.comp_pos_tube (h : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) (i : ι) :
    αPos i * (ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i))) = 0 := h.2.2.2.1 i

/-- Lower tube complementary slackness from `IsSVRKKT`. -/
theorem IsSVRKKT.comp_neg_tube (h : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) (i : ι) :
    αNeg i * (ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i)) = 0 := h.2.2.2.2.1 i

/-- Upper box complementary slackness from `IsSVRKKT`. -/
theorem IsSVRKKT.comp_pos_box (h : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) (i : ι) :
    (C - αPos i) * ξPos i = 0 := h.2.2.2.2.2.1 i

/-- Lower box complementary slackness from `IsSVRKKT`. -/
theorem IsSVRKKT.comp_neg_box (h : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) (i : ι) :
    (C - αNeg i) * ξNeg i = 0 := h.2.2.2.2.2.2 i

/-- Under primal and dual feasibility, zero primal-dual gap holds if and only if `IsSVRKKT`
holds. -/
theorem svrPrimalSlackObj_eq_svrDualObj_iff_isSVRKKT {K : X → X → ℝ}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ)
    (hp : IsSVRPrimalFeasible Φ x y ε w b ξPos ξNeg)
    (hd : IsSVRDualFeasible C αPos αNeg) :
    svrPrimalSlackObj C w ξPos ξNeg = svrDualObj K x y ε αPos αNeg ↔
      IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg := by
  have hgap := svrPrimalSlackObj_sub_svrDualObj_eq hK x y C ε w b ξPos ξNeg αPos αNeg
    hd.sum_sub_eq_zero
  have h₁_nn : ∀ i ∈ Finset.univ,
      0 ≤ αPos i * (ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i))) := fun i _ ↦
    mul_nonneg (hd.alphaPos_nonneg i) (sub_nonneg.mpr (hp i).sub_le_add_xiPos)
  have h₂_nn : ∀ i ∈ Finset.univ,
      0 ≤ αNeg i * (ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i)) := fun i _ ↦
    mul_nonneg (hd.alphaNeg_nonneg i) (sub_nonneg.mpr (hp i).sub_le_add_xiNeg)
  have h₃_nn : ∀ i ∈ Finset.univ, 0 ≤ (C - αPos i) * ξPos i := fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hd.alphaPos_le i)) (hp i).xiPos_nonneg
  have h₄_nn : ∀ i ∈ Finset.univ, 0 ≤ (C - αNeg i) * ξNeg i := fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hd.alphaNeg_le i)) (hp i).xiNeg_nonneg
  constructor
  · intro heq
    have hdiff : svrPrimalSlackObj C w ξPos ξNeg - svrDualObj K x y ε αPos αNeg = 0 :=
      sub_eq_zero.mpr heq
    rw [hdiff] at hgap
    have h₀_nn : 0 ≤ (1 / 2 : ℝ) * ‖w - svrDualWeight Φ x (svrNetDual αPos αNeg)‖ ^ 2 := by
      positivity
    have hs₁ := Finset.sum_nonneg h₁_nn; have hs₂ := Finset.sum_nonneg h₂_nn
    have hs₃ := Finset.sum_nonneg h₃_nn; have hs₄ := Finset.sum_nonneg h₄_nn
    have hw_zero : ‖w - svrDualWeight Φ x (svrNetDual αPos αNeg)‖ ^ 2 = 0 := by linarith
    refine ⟨hp, hd, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_zero)),
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg h₁_nn).mp (by linarith) i (Finset.mem_univ i),
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg h₂_nn).mp (by linarith) i (Finset.mem_univ i),
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg h₃_nn).mp (by linarith) i (Finset.mem_univ i),
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg h₄_nn).mp (by linarith) i (Finset.mem_univ i)⟩
  · intro hkkt
    rw [Finset.sum_eq_zero fun i _ ↦ hkkt.comp_pos_tube i,
      Finset.sum_eq_zero fun i _ ↦ hkkt.comp_neg_tube i,
      Finset.sum_eq_zero fun i _ ↦ hkkt.comp_pos_box i,
      Finset.sum_eq_zero fun i _ ↦ hkkt.comp_neg_box i,
      hkkt.weight_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hgap
    rw [hkkt.weight_eq]
    linarith

/-- Zero duality gap at any `IsSVRKKT` tuple. -/
theorem IsSVRKKT.svrPrimalSlackObj_eq_svrDualObj {K : X → X → ℝ}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ)
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) :
    svrPrimalSlackObj C w ξPos ξNeg = svrDualObj K x y ε αPos αNeg :=
  (svrPrimalSlackObj_eq_svrDualObj_iff_isSVRKKT hK hkkt.primalFeasible hkkt.dualFeasible).mpr hkkt

/-- Kernel trick at a KKT tuple: `svrLinearPredictor Φ w b` equals
`svrKernelPredictor K x (svrNetDual αPos αNeg) b`. -/
theorem IsSVRKKT.svrLinearPredictor_eq_svrKernelPredictor {K : X → X → ℝ}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ)
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) :
    svrLinearPredictor Φ w b = svrKernelPredictor K x (svrNetDual αPos αNeg) b := by
  rw [hkkt.weight_eq, svrLinearPredictor_svrDualWeight_eq hK]

/-- Every `IsSVRKKT` tuple globally minimizes `svrPrimalSlackObj` over `svrPrimalFeasibleSet`. -/
theorem IsSVRKKT.isMinOn_svrPrimalSlackObj {K : X → X → ℝ}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ)
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) :
    IsMinOn (fun p : H × ℝ × (ι → ℝ) × (ι → ℝ) ↦ svrPrimalSlackObj C p.1 p.2.2.1 p.2.2.2)
      (svrPrimalFeasibleSet Φ x y ε) (w, b, ξPos, ξNeg) := by
  intro p hp
  change svrPrimalSlackObj C w ξPos ξNeg ≤ svrPrimalSlackObj C p.1 p.2.2.1 p.2.2.2
  rw [hkkt.svrPrimalSlackObj_eq_svrDualObj hK]
  exact svrDualObj_le_svrPrimalSlackObj hK hp hkkt.dualFeasible

/-- Every `IsSVRKKT` tuple globally maximizes `svrDualObj` over `svrDualFeasibleSet C`. -/
theorem IsSVRKKT.isMaxOn_svrDualObj {K : X → X → ℝ}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ)
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) :
    IsMaxOn (fun q : (ι → ℝ) × (ι → ℝ) ↦ svrDualObj K x y ε q.1 q.2)
      (svrDualFeasibleSet C) (αPos, αNeg) := by
  intro q hq
  change svrDualObj K x y ε q.1 q.2 ≤ svrDualObj K x y ε αPos αNeg
  rw [← hkkt.svrPrimalSlackObj_eq_svrDualObj hK]
  exact svrDualObj_le_svrPrimalSlackObj hK hkkt.primalFeasible hq

/-- For $C \ge 0$ and $\varepsilon \ge 0$, at any `IsSVRKKT` tuple, `svrRegularizedRisk` equals
`svrDualObj`. -/
theorem IsSVRKKT.svrRegularizedRisk_eq_svrDualObj {K : X → X → ℝ}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) :
    svrRegularizedRisk Φ x y C ε (w, b) = svrDualObj K x y ε αPos αNeg := by
  refine le_antisymm ?_ (svrDualObj_le_svrRegularizedRisk hK hε hkkt.dualFeasible w b)
  rw [← hkkt.svrPrimalSlackObj_eq_svrDualObj hK]
  exact svrRegularizedRisk_le_svrPrimalSlackObj hC hkkt.primalFeasible

/-- For $C \ge 0$ and $\varepsilon \ge 0$, every `IsSVRKKT` tuple globally minimizes
`svrRegularizedRisk Φ x y C ε` over `Set.univ : Set (H × ℝ)`. -/
theorem IsSVRKKT.isMinOn_svrRegularizedRisk {K : X → X → ℝ}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) :
    IsMinOn (svrRegularizedRisk Φ x y C ε) Set.univ (w, b) := by
  intro wb _
  change svrRegularizedRisk Φ x y C ε (w, b) ≤ svrRegularizedRisk Φ x y C ε wb
  rw [hkkt.svrRegularizedRisk_eq_svrDualObj hK hC hε]
  exact svrDualObj_le_svrRegularizedRisk hK hε hkkt.dualFeasible wb.1 wb.2

/-- Multiplier disjointness: when $\varepsilon > 0$, at most one of `αPos i` and `αNeg i` can be
nonzero at any `IsSVRKKT` tuple. -/
theorem IsSVRKKT.alphaPos_mul_alphaNeg_eq_zero
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) (hε : 0 < ε) (i : ι) :
    αPos i * αNeg i = 0 := by
  by_contra hmul
  rcases mul_ne_zero_iff.mp hmul with ⟨hpos, hneg⟩
  have h₁ : ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i)) = 0 :=
    (mul_eq_zero.mp (hkkt.comp_pos_tube i)).resolve_left hpos
  have h₂ : ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i) = 0 :=
    (mul_eq_zero.mp (hkkt.comp_neg_tube i)).resolve_left hneg
  linarith [(hkkt.primalFeasible i).xiPos_nonneg, (hkkt.primalFeasible i).xiNeg_nonneg]

/-- When $C > 0$, the KKT upper slack `ξPos i` coincides with `posTubeSlack`. -/
theorem IsSVRKKT.xiPos_eq_posTubeSlack
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) (hC : 0 < C) (i : ι) :
    ξPos i = posTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i)) := by
  rw [posTubeSlack_def]
  by_cases hxi : ξPos i = 0
  · rw [hxi, eq_comm, max_eq_left_iff]; linarith [(hkkt.primalFeasible i).sub_le_add_xiPos]
  · have hα : C - αPos i = 0 := (mul_eq_zero.mp (hkkt.comp_pos_box i)).resolve_right hxi
    have htube : ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i)) = 0 :=
      (mul_eq_zero.mp (hkkt.comp_pos_tube i)).resolve_left (by linarith)
    rw [show y i - svrLinearPredictor Φ w b (x i) - ε = ξPos i by linarith,
      max_eq_right (hkkt.primalFeasible i).xiPos_nonneg]

/-- When $C > 0$, the KKT lower slack `ξNeg i` coincides with `negTubeSlack`. -/
theorem IsSVRKKT.xiNeg_eq_negTubeSlack
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) (hC : 0 < C) (i : ι) :
    ξNeg i = negTubeSlack ε (y i) (svrLinearPredictor Φ w b (x i)) := by
  rw [negTubeSlack_def]
  by_cases hxi : ξNeg i = 0
  · rw [hxi, eq_comm, max_eq_left_iff]; linarith [(hkkt.primalFeasible i).sub_le_add_xiNeg]
  · have hα : C - αNeg i = 0 := (mul_eq_zero.mp (hkkt.comp_neg_box i)).resolve_right hxi
    have htube : ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i) = 0 :=
      (mul_eq_zero.mp (hkkt.comp_neg_tube i)).resolve_left (by linarith)
    rw [show svrLinearPredictor Φ w b (x i) - y i - ε = ξNeg i by linarith,
      max_eq_right (hkkt.primalFeasible i).xiNeg_nonneg]

/-- When $C > 0$ and $\varepsilon \ge 0$, the KKT slacks satisfy `ξPos i * ξNeg i = 0`. -/
theorem IsSVRKKT.xiPos_mul_xiNeg_eq_zero
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) (hC : 0 < C) (hε : 0 ≤ ε) (i : ι) :
    ξPos i * ξNeg i = 0 := by
  rw [hkkt.xiPos_eq_posTubeSlack hC i, hkkt.xiNeg_eq_negTubeSlack hC i]
  exact posTubeSlack_mul_negTubeSlack hε (y i) (svrLinearPredictor Φ w b (x i))

/-- Exact kernel intercept recovery at an unbounded upper margin support vector
($0 < \alpha_i^+ < C$). -/
theorem IsSVRKKT.bias_eq_of_alphaPos_mem_Ioo {K : X → X → ℝ}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ)
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) {i : ι}
    (hα : αPos i ∈ Set.Ioo 0 C) :
    ξPos i = 0 ∧ b = y i - ε - ∑ j : ι, svrNetDual αPos αNeg j * K (x j) (x i) := by
  have hxi : ξPos i = 0 :=
    (mul_eq_zero.mp (hkkt.comp_pos_box i)).resolve_left (sub_ne_zero.mpr hα.2.ne')
  have htube : ε + ξPos i - (y i - svrLinearPredictor Φ w b (x i)) = 0 :=
    (mul_eq_zero.mp (hkkt.comp_pos_tube i)).resolve_left hα.1.ne'
  rw [hxi, hkkt.weight_eq, svrLinearPredictor_svrDualWeight hK, svrKernelPredictor_apply] at htube
  exact ⟨hxi, by linarith⟩

/-- Exact kernel intercept recovery at an unbounded lower margin support vector
($0 < \alpha_i^- < C$). -/
theorem IsSVRKKT.bias_eq_of_alphaNeg_mem_Ioo {K : X → X → ℝ}
    (hK : ∀ z₁ z₂, K z₁ z₂ = ⟪Φ z₁, Φ z₂⟫_ℝ)
    (hkkt : IsSVRKKT Φ x y C ε w b ξPos ξNeg αPos αNeg) {i : ι}
    (hα : αNeg i ∈ Set.Ioo 0 C) :
    ξNeg i = 0 ∧ b = y i + ε - ∑ j : ι, svrNetDual αPos αNeg j * K (x j) (x i) := by
  have hxi : ξNeg i = 0 :=
    (mul_eq_zero.mp (hkkt.comp_neg_box i)).resolve_left (sub_ne_zero.mpr hα.2.ne')
  have htube : ε + ξNeg i - (svrLinearPredictor Φ w b (x i) - y i) = 0 :=
    (mul_eq_zero.mp (hkkt.comp_neg_tube i)).resolve_left hα.1.ne'
  rw [hxi, hkkt.weight_eq, svrLinearPredictor_svrDualWeight hK, svrKernelPredictor_apply] at htube
  exact ⟨hxi, by linarith⟩

end KKTAPI

end GapAndKKT

/-! ### Concrete `Fin 2` Witnesses and Sharpness Counterexamples -/

section Witnesses

private abbrev SVR1D := EuclideanSpace ℝ (Fin 1)

private def vec1D (t : ℝ) : SVR1D := WithLp.toLp 2 fun _ : Fin 1 ↦ t

private lemma inner_vec1D (s t : ℝ) : ⟪vec1D s, vec1D t⟫_ℝ = s * t := by
  simp [vec1D, PiLp.inner_apply, mul_comm]

private lemma norm_sq_vec1D (t : ℝ) : ‖vec1D t‖ ^ 2 = t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec1D, sq]

private lemma vec1D_smul (r t : ℝ) : r • vec1D t = vec1D (r * t) := by ext; rfl

private lemma vec1D_add (s t : ℝ) : vec1D s + vec1D t = vec1D (s + t) := by ext; rfl

/-- Non-degenerate two-sample soft-margin $\varepsilon$-SVR KKT witness on
`EuclideanSpace ℝ (Fin 1)` (`x = (-1, 1)`, `y = (-3, 3)`, `C = 1 / 2`, `ε = 1`) with nonzero
optimal feature weight `w`, nonzero net dual multipliers `αPos - αNeg`, nonzero upper and lower
slacks, and verified zero duality gap (`3 / 2`). -/
theorem exists_svr_kkt_witness_fin2 :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (y ξPos ξNeg αPos αNeg : Fin 2 → ℝ)
      (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ),
      w ≠ 0 ∧ svrNetDual αPos αNeg ≠ 0 ∧ ξPos ≠ 0 ∧ ξNeg ≠ 0 ∧
      IsSVRKKT id x y (1 / 2) 1 w b ξPos ξNeg αPos αNeg ∧
      svrPrimalSlackObj (1 / 2) w ξPos ξNeg = 3 / 2 ∧
      svrRegularizedRisk id x y (1 / 2) 1 (w, b) = 3 / 2 ∧
      svrDualObj (fun z₁ z₂ ↦ ⟪z₁, z₂⟫_ℝ) x y 1 αPos αNeg = 3 / 2 := by
  let x : Fin 2 → SVR1D := fun i ↦ if i = 0 then vec1D (-1) else vec1D 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -3 else 3
  let ξPos : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let ξNeg : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let αPos : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
  let αNeg : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
  let w : SVR1D := vec1D 1
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congrArg WithLp.ofLp h0) 0; simp [w, vec1D] at h
  have hnet_ne : svrNetDual αPos αNeg ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 0; simp [αPos, αNeg] at h
  have hxiP_ne : ξPos ≠ 0 := fun h0 ↦ by have h := congr_fun h0 1; simp [ξPos] at h
  have hxiN_ne : ξNeg ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [ξNeg] at h
  have hkkt : IsSVRKKT id x y (1 / 2) 1 w 0 ξPos ξNeg αPos αNeg := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        simp only [IsEpsTubeSlack, x, y, ξPos, ξNeg, w, svrLinearPredictor_apply, id_eq,
          Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero, inner_vec1D] <;> norm_num
    · refine ⟨fun i ↦ by fin_cases i <;> simp only [αPos, Fin.isValue, Fin.zero_eta, ↓reduceIte,
          Fin.mk_one, one_ne_zero] <;> norm_num,
        fun i ↦ by fin_cases i <;> simp only [αNeg, Fin.isValue, Fin.zero_eta, ↓reduceIte,
          Fin.mk_one, one_ne_zero] <;> norm_num, ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, αPos, αNeg, ↓reduceIte, one_ne_zero]; norm_num
    · rw [svrDualWeight_def, Fin.sum_univ_two]
      simp only [Fin.isValue, svrNetDual_apply, αPos, αNeg, x, id_eq, ↓reduceIte, one_ne_zero,
        vec1D_smul, vec1D_add, w]
      congr 1; norm_num
    · intro i
      fin_cases i <;>
        simp only [αPos, ξPos, y, x, w, svrLinearPredictor_apply, id_eq, Fin.isValue, Fin.zero_eta,
          ↓reduceIte, Fin.mk_one, one_ne_zero, inner_vec1D] <;> norm_num
    · intro i
      fin_cases i <;>
        simp only [αNeg, ξNeg, y, x, w, svrLinearPredictor_apply, id_eq, Fin.isValue, Fin.zero_eta,
          ↓reduceIte, Fin.mk_one, one_ne_zero, inner_vec1D] <;> norm_num
    · intro i
      fin_cases i <;>
        simp only [αPos, ξPos, Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero] <;>
        norm_num
    · intro i
      fin_cases i <;>
        simp only [αNeg, ξNeg, Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero] <;>
        norm_num
  have hprim : svrPrimalSlackObj (1 / 2) w ξPos ξNeg = 3 / 2 := by
    rw [svrPrimalSlackObj_def, norm_sq_vec1D]
    simp only [Fin.sum_univ_two, Fin.isValue, ξPos, ξNeg, ↓reduceIte, one_ne_zero]; norm_num
  have hdual : svrDualObj (fun z₁ z₂ : SVR1D ↦ ⟪z₁, z₂⟫_ℝ) x y 1 αPos αNeg = 3 / 2 := by
    rw [← hkkt.svrPrimalSlackObj_eq_svrDualObj (K := fun z₁ z₂ : SVR1D ↦ ⟪z₁, z₂⟫_ℝ)
      (fun _ _ ↦ rfl), hprim]
  have hrisk : svrRegularizedRisk id x y (1 / 2) 1 (w, 0) = 3 / 2 :=
    (hkkt.svrRegularizedRisk_eq_svrDualObj (K := fun z₁ z₂ : SVR1D ↦ ⟪z₁, z₂⟫_ℝ)
      (fun _ _ ↦ rfl) (by norm_num) zero_le_one).trans hdual
  exact ⟨x, y, ξPos, ξNeg, αPos, αNeg, w, 0, hw_ne, hnet_ne, hxiP_ne, hxiN_ne,
    hkkt, hprim, hrisk, hdual⟩

/-- Non-uniqueness of the intercept `b` inside a positive $\varepsilon$-tube: on `Fin 2` with
`0 < C`, `0 < ε`, and nonzero targets `y`, distinct intercepts `b₁ ≠ b₂` simultaneously satisfy
`IsSVRKKT` and globally minimize `svrRegularizedRisk`. -/
theorem exists_svr_nonunique_bias_witness_fin2 :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (y : Fin 2 → ℝ) (C ε b₁ b₂ : ℝ),
      0 < C ∧ 0 < ε ∧ y ≠ 0 ∧ b₁ ≠ b₂ ∧
      IsSVRKKT id x y C ε 0 b₁ 0 0 0 0 ∧
      IsSVRKKT id x y C ε 0 b₂ 0 0 0 0 ∧
      IsMinOn (svrRegularizedRisk id x y C ε) Set.univ (0, b₁) ∧
      IsMinOn (svrRegularizedRisk id x y C ε) Set.univ (0, b₂) := by
  let x : Fin 2 → SVR1D := fun i ↦ if i = 0 then vec1D (-1) else vec1D 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 / 4 else 1 / 4
  have hy_ne : y ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [y] at h
  have hkkt_of_b : ∀ b : ℝ, -1 / 2 ≤ b → b ≤ 1 / 2 →
      IsSVRKKT id x y 1 1 (0 : SVR1D) b 0 0 0 0 := fun b hb₁ hb₂ ↦ by
    refine ⟨fun i ↦ ?_, ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩,
      by simp [svrNetDual_def], fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
    fin_cases i <;>
      simp only [IsEpsTubeSlack, y, svrLinearPredictor_apply, inner_zero_left, zero_add,
        Pi.zero_apply, Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero]
    · exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩
    · exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩
  have hkkt₁ := hkkt_of_b (-1 / 2) le_rfl (by norm_num)
  have hkkt₂ := hkkt_of_b (1 / 2) (by norm_num) le_rfl
  exact ⟨x, y, 1, 1, -1 / 2, 1 / 2, one_pos, one_pos, hy_ne, by norm_num, hkkt₁, hkkt₂,
    hkkt₁.isMinOn_svrRegularizedRisk (K := fun z₁ z₂ ↦ ⟪z₁, z₂⟫_ℝ)
      (fun _ _ ↦ rfl) zero_le_one zero_le_one,
    hkkt₂.isMinOn_svrRegularizedRisk (K := fun z₁ z₂ ↦ ⟪z₁, z₂⟫_ℝ)
      (fun _ _ ↦ rfl) zero_le_one zero_le_one⟩

/-- Sharpness of the parameter bounds $C \ge 0$ and $\varepsilon \ge 0$ on `Fin 2`: when $C < 0$,
`svrDualFeasibleSet C` is empty, and when $\varepsilon < 0$, `posTubeSlack + negTubeSlack` strictly
exceeds `epsInsensitiveLoss`. -/
theorem svr_negative_parameter_sharpness_fin2 :
    svrDualFeasibleSet (ι := Fin 2) (-1) = ∅ ∧
      posTubeSlack (-1) 0 0 + negTubeSlack (-1) 0 0 ≠ epsInsensitiveLoss (-1) 0 := by
  refine ⟨svrDualFeasibleSet_eq_empty_of_neg (by norm_num), ?_⟩
  rw [posTubeSlack_def, negTubeSlack_def, epsInsensitiveLoss_def]
  norm_num

end Witnesses

end PaperLib.Optimization
