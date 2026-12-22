module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Tactic.Positivity

/-!
# Bilinear Contraction and the Cannone--Auscher--Tchamitchian Fixed-Point Theorem

This module develops the Banach-space fixed-point theory for quadratic operator equations
$x = x_0 + B(x, x)$ associated to a continuous bilinear map
$B : X \toL[\mathbb{K}] X \toL[\mathbb{K}] X$ over an arbitrary nontrivially normed scalar field
$\mathbb{K}$ (covering both real and complex Banach spaces uniformly).

## Main declarations

- `ContinuousLinearMap.opNorm_le_of_bilinear_bound`,
  `ContinuousLinearMap.norm_apply_apply_le_of_opNorm_le`,
  `ContinuousLinearMap.opNorm_le_iff_bilinear_bound`: equivalence between iterated operator-norm
  bounds $\|B\| \le \eta$ and joint multiplicative bounds $\|B(x, y)\| \le \eta \|x\| \|y\|$.
- `ContinuousLinearMap.bilinearFixedPointMap`,
  `ContinuousLinearMap.bilinearFixedPointMap_def`,
  `ContinuousLinearMap.bilinearFixedPointMap_apply`,
  `ContinuousLinearMap.bilinearFixedPointMap_zero_right`,
  `ContinuousLinearMap.bilinearFixedPointMap_zero_left`,
  `ContinuousLinearMap.isFixedPt_bilinearFixedPointMap_iff`: the quadratic fixed-point operator
  $T_{x_0, B}(x) = x_0 + B(x, x)$ and its evaluation API.
- `ContinuousLinearMap.apply_diag_sub_apply_diag`,
  `ContinuousLinearMap.bilinearFixedPointMap_sub_bilinearFixedPointMap`,
  `ContinuousLinearMap.bilinearFixedPointMap_sub_apply`,
  `ContinuousLinearMap.norm_apply_diag_sub_le_of_bound`,
  `ContinuousLinearMap.norm_apply_diag_sub_le`,
  `ContinuousLinearMap.norm_bilinearFixedPointMap_sub_apply_le`,
  `ContinuousLinearMap.mapsTo_bilinearFixedPointMap_closedBall_of_le`,
  `ContinuousLinearMap.mapsTo_bilinearFixedPointMap_closedBall`,
  `ContinuousLinearMap.norm_bilinearFixedPointMap_sub_le_four_mul`,
  `ContinuousLinearMap.lipschitzOnWith_bilinearFixedPointMap_closedBall`,
  `ContinuousLinearMap.contractingWith_bilinearFixedPointMap_closedBall`: bilinear difference
  identities, local quadratic Lipschitz estimates, closed-ball self-mapping, and strict contraction
  on $\overline{B}(0, 2\|x_0\|)$.
- `ContinuousLinearMap.eq_of_bilinearFixedPoint_norm_lt`,
  `ContinuousLinearMap.existsUnique_bilinearFixedPoint`,
  `ContinuousLinearMap.existsUnique_bilinearFixedPoint_of_bound`,
  `ContinuousLinearMap.bilinearFixedPoint`,
  `ContinuousLinearMap.bilinearFixedPoint_def`,
  `ContinuousLinearMap.bilinearFixedPoint_spec`,
  `ContinuousLinearMap.bilinearFixedPoint_eq`,
  `ContinuousLinearMap.isFixedPt_bilinearFixedPoint`,
  `ContinuousLinearMap.norm_bilinearFixedPoint_lt`,
  `ContinuousLinearMap.norm_bilinearFixedPoint_le`,
  `ContinuousLinearMap.bilinearFixedPoint_mem_closedBall`,
  `ContinuousLinearMap.eq_bilinearFixedPoint_of_norm_lt`,
  `ContinuousLinearMap.bilinearFixedPoint_congr_bound`,
  `ContinuousLinearMap.bilinearFixedPoint_zero`,
  `ContinuousLinearMap.existsUnique_quadratic_fixedPoint_normedRing`: the
  Cannone--Auscher--Tchamitchian bilinear fixed-point theorem, canonical witness, a priori norm
  bounds, bound-independence coherence, and complete normed-algebra specialization.
- `ContinuousLinearMap.norm_bilinearFixedPoint_sub_self_le`,
  `ContinuousLinearMap.iterate_bilinearFixedPointMap_zero_mem_closedBall`,
  `ContinuousLinearMap.norm_iterate_bilinearFixedPointMap_zero_le`,
  `ContinuousLinearMap.norm_iterate_bilinearFixedPointMap_zero_sub_le_two_mul`,
  `ContinuousLinearMap.tendsto_iterate_bilinearFixedPointMap_zero`,
  `ContinuousLinearMap.norm_iterate_bilinearFixedPointMap_zero_sub_le`,
  `ContinuousLinearMap.norm_bilinearFixedPoint_sub_le`,
  `ContinuousLinearMap.norm_bilinearFixedPoint_sub_bilinearFixedPoint_le`: quadratic perturbation
  estimate $\|x - x_0\| \le 4\eta\|x_0\|^2$, geometric Picard convergence from $0$, and locally
  Lipschitz dependence on $x_0$ and $B$.
- `ContinuousLinearMap.map_eq_bilinearFixedPoint_of_intertwine`,
  `ContinuousLinearMap.map_bilinearFixedPoint_eq_self`,
  `ContinuousLinearMap.map_bilinearFixedPoint_eq_self_of_opNorm_le_one`,
  `ContinuousLinearMap.map_bilinearFixedPoint_eq_bilinearFixedPoint`,
  `ContinuousLinearMap.map_bilinearFixedPoint_eq_of_norm_le`,
  `ContinuousLinearMap.bilinearFixedPoint_mem_of_isClosed_of_mem_self`,
  `ContinuousLinearMap.bilinearFixedPoint_mem_of_isClosed`,
  `ContinuousLinearMap.bilinearFixedPoint_mem_of_isClosed_univ`: additive intertwining uniqueness,
  contractive symmetry preservation, Banach-space persistence of regularity, and closed-subset
  invariance.
- `ContinuousLinearMap.bilinearFixedPoint_mul_real_three_sixteenths`,
  `ContinuousLinearMap.mul_real_three_sixteenths_large_root`,
  `ContinuousLinearMap.mul_real_quarter_fixedPt_iff`,
  `ContinuousLinearMap.not_exists_mul_real_quarter_norm_lt`,
  `ContinuousLinearMap.not_exists_fixedPt_mul_real_of_quarter_lt`,
  `ContinuousLinearMap.exists_ne_zero_fixedPt_mul_real_zero`,
  `ContinuousLinearMap.exists_two_fixedPts_mul_real_lt_half_add`: concrete scalar realization on
  $\mathbb{R}$ and sharpness witnesses for the smallness constant $4$, strict subcriticality, and
  uniqueness radius $(2\eta)^{-1}$.

## References

* David M. Ambrose, Milton C. Lopes Filho, Helena J. Nussenzveig Lopes, *Improved regularity and
  analyticity of Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the
  torus*, arXiv:2402.01038 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ContinuousLinearMap

section BilinearOpNorm

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
variable [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Pointwise bilinear bound $\|B(x, y)\| \le \eta \|x\| \|y\|$ with $\eta \ge 0$ implies the
iterated operator-norm bound $\|B\| \le \eta$. -/
theorem opNorm_le_of_bilinear_bound (B : E →L[𝕜] F →L[𝕜] G) {η : ℝ} (hη : 0 ≤ η)
    (hB : ∀ x y, ‖B x y‖ ≤ η * ‖x‖ * ‖y‖) : ‖B‖ ≤ η :=
  B.opNorm_le_bound₂ hη hB

/-- An iterated operator-norm bound $\|B\| \le \eta$ implies the joint multiplicative bilinear
estimate $\|B(x, y)\| \le \eta \|x\| \|y\|$ for all $x$ and $y$. -/
theorem norm_apply_apply_le_of_opNorm_le (B : E →L[𝕜] F →L[𝕜] G) {η : ℝ} (hB : ‖B‖ ≤ η)
    (x : E) (y : F) : ‖B x y‖ ≤ η * ‖x‖ * ‖y‖ :=
  B.le_of_opNorm₂_le_of_le hB le_rfl le_rfl

/-- For $\eta \ge 0$, the iterated operator norm of a continuous bilinear map satisfies
$\|B\| \le \eta$ if and only if $\|B(x, y)\| \le \eta \|x\| \|y\|$ for all $x$ and $y$. -/
theorem opNorm_le_iff_bilinear_bound (B : E →L[𝕜] F →L[𝕜] G) {η : ℝ} (hη : 0 ≤ η) :
    ‖B‖ ≤ η ↔ ∀ x y, ‖B x y‖ ≤ η * ‖x‖ * ‖y‖ :=
  ⟨B.norm_apply_apply_le_of_opNorm_le, B.opNorm_le_of_bilinear_bound hη⟩

end BilinearOpNorm

section QuadraticMap

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The quadratic fixed-point operator $T_{x_0, B}(x) = x_0 + B(x, x)$ associated to a continuous
bilinear map $B : X \toL[\mathbb{K}] X \toL[\mathbb{K}] X$ and base datum $x_0 \in X$. -/
def bilinearFixedPointMap (B : X →L[𝕜] X →L[𝕜] X) (x₀ x : X) : X :=
  x₀ + B x x

/-- Function-level unfolding formula for `bilinearFixedPointMap`. -/
theorem bilinearFixedPointMap_def (B : X →L[𝕜] X →L[𝕜] X) (x₀ : X) :
    bilinearFixedPointMap B x₀ = fun x ↦ x₀ + B x x :=
  rfl

/-- Pointwise evaluation of `bilinearFixedPointMap`. -/
@[simp, grind =]
theorem bilinearFixedPointMap_apply (B : X →L[𝕜] X →L[𝕜] X) (x₀ x : X) :
    bilinearFixedPointMap B x₀ x = x₀ + B x x :=
  rfl

/-- Evaluating `bilinearFixedPointMap B x₀` at $0$ returns the base datum $x_0$. -/
theorem bilinearFixedPointMap_zero_right (B : X →L[𝕜] X →L[𝕜] X) (x₀ : X) :
    bilinearFixedPointMap B x₀ 0 = x₀ := by
  simp

/-- At zero datum $x_0 = 0$, `bilinearFixedPointMap B 0` reduces to the pure quadratic map
$x \mapsto B(x, x)$. -/
theorem bilinearFixedPointMap_zero_left (B : X →L[𝕜] X →L[𝕜] X) (x : X) :
    bilinearFixedPointMap B 0 x = B x x := by
  simp

/-- A vector $x \in X$ is a fixed point of `bilinearFixedPointMap B x₀` if and only if
$x = x_0 + B(x, x)$. -/
theorem isFixedPt_bilinearFixedPointMap_iff (B : X →L[𝕜] X →L[𝕜] X) (x₀ x : X) :
    Function.IsFixedPt (bilinearFixedPointMap B x₀) x ↔ x = x₀ + B x x := by
  simp [Function.IsFixedPt, eq_comm]

/-- Noncommutative bilinear diagonal difference identity
$B(x, x) - B(y, y) = B(x - y, x) + B(y, x - y)$. -/
theorem apply_diag_sub_apply_diag (B : X →L[𝕜] X →L[𝕜] X) (x y : X) :
    B x x - B y y = B (x - y) x + B y (x - y) := by
  rw [map_sub, sub_apply, map_sub, sub_add_sub_cancel]

/-- Two-datum difference decomposition for `bilinearFixedPointMap`:
$T_{x_0, B}(x) - T_{y_0, B}(y) = (x_0 - y_0) + (B(x - y, x) + B(y, x - y))$. -/
theorem bilinearFixedPointMap_sub_bilinearFixedPointMap (B : X →L[𝕜] X →L[𝕜] X)
    (x₀ y₀ x y : X) :
    bilinearFixedPointMap B x₀ x - bilinearFixedPointMap B y₀ y =
      (x₀ - y₀) + (B (x - y) x + B y (x - y)) := by
  rw [bilinearFixedPointMap_apply, bilinearFixedPointMap_apply, ← B.apply_diag_sub_apply_diag]
  abel

/-- Same-datum difference identity for `bilinearFixedPointMap`:
$T_{x_0, B}(x) - T_{x_0, B}(y) = B(x - y, x) + B(y, x - y)$. -/
theorem bilinearFixedPointMap_sub_apply (B : X →L[𝕜] X →L[𝕜] X) (x₀ x y : X) :
    bilinearFixedPointMap B x₀ x - bilinearFixedPointMap B x₀ y =
      B (x - y) x + B y (x - y) := by
  rw [bilinearFixedPointMap_apply, bilinearFixedPointMap_apply, add_sub_add_left_eq_sub,
    B.apply_diag_sub_apply_diag]

/-- Quadratic Lipschitz bound $\|B(x, x) - B(y, y)\| \le \eta (\|x\| + \|y\|) \|x - y\|$ from a
pointwise bilinear norm estimate. -/
theorem norm_apply_diag_sub_le_of_bound (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hB : ∀ u v, ‖B u v‖ ≤ η * ‖u‖ * ‖v‖) (x y : X) :
    ‖B x x - B y y‖ ≤ η * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  rw [B.apply_diag_sub_apply_diag x y]
  calc
    ‖B (x - y) x + B y (x - y)‖ ≤ ‖B (x - y) x‖ + ‖B y (x - y)‖ := norm_add_le _ _
    _ ≤ η * ‖x - y‖ * ‖x‖ + η * ‖y‖ * ‖x - y‖ := add_le_add (hB (x - y) x) (hB y (x - y))
    _ = η * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring

/-- Quadratic Lipschitz bound $\|B(x, x) - B(y, y)\| \le \eta (\|x\| + \|y\|) \|x - y\|$ from an
operator-norm bound $\|B\| \le \eta$. -/
theorem norm_apply_diag_sub_le (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hB : ‖B‖ ≤ η) (x y : X) :
    ‖B x x - B y y‖ ≤ η * (‖x‖ + ‖y‖) * ‖x - y‖ :=
  B.norm_apply_diag_sub_le_of_bound (B.norm_apply_apply_le_of_opNorm_le hB) x y

/-- Local Lipschitz estimate for `bilinearFixedPointMap`:
$\|T_{x_0, B}(x) - T_{x_0, B}(y)\| \le \eta (\|x\| + \|y\|) \|x - y\|$. -/
theorem norm_bilinearFixedPointMap_sub_apply_le (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hB : ‖B‖ ≤ η) (x₀ x y : X) :
    ‖bilinearFixedPointMap B x₀ x - bilinearFixedPointMap B x₀ y‖ ≤
      η * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  simpa [bilinearFixedPointMap_apply, add_sub_add_left_eq_sub] using
    B.norm_apply_diag_sub_le hB x y

/-- General closed-ball invariance for `bilinearFixedPointMap`: if $\|B\| \le \eta$ and
$\|x_0\| + \eta R^2 \le R$, then $T_{x_0, B}$ maps $\overline{B}(0, R)$ into itself. -/
theorem mapsTo_bilinearFixedPointMap_closedBall_of_le (B : X →L[𝕜] X →L[𝕜] X) {η R : ℝ}
    (hB : ‖B‖ ≤ η) (x₀ : X) (hR : ‖x₀‖ + η * R ^ 2 ≤ R) :
    Set.MapsTo (bilinearFixedPointMap B x₀) (Metric.closedBall 0 R) (Metric.closedBall 0 R) :=
  fun x hx ↦ by
    have hη_nonneg : 0 ≤ η := (norm_nonneg B).trans hB
    have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hsq : ‖x‖ * ‖x‖ ≤ R ^ 2 := by
      rw [sq]
      exact mul_self_le_mul_self (norm_nonneg x) hx_norm
    rw [Metric.mem_closedBall, dist_zero_right, bilinearFixedPointMap_apply]
    calc
      ‖x₀ + B x x‖ ≤ ‖x₀‖ + ‖B x x‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + η * ‖x‖ * ‖x‖ :=
        add_le_add le_rfl (B.norm_apply_apply_le_of_opNorm_le hB x x)
      _ = ‖x₀‖ + η * (‖x‖ * ‖x‖) := by ring
      _ ≤ ‖x₀‖ + η * R ^ 2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hη_nonneg)
      _ ≤ R := hR

/-- Closed-ball invariance at radius $2\|x_0\|$: when $\|B\| \le \eta$ and $4\eta\|x_0\| \le 1$,
`bilinearFixedPointMap B x₀` maps $\overline{B}(0, 2\|x_0\|)$ into itself. -/
theorem mapsTo_bilinearFixedPointMap_closedBall (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ ≤ 1) :
    Set.MapsTo (bilinearFixedPointMap B x₀)
      (Metric.closedBall 0 (2 * ‖x₀‖)) (Metric.closedBall 0 (2 * ‖x₀‖)) := by
  apply B.mapsTo_bilinearFixedPointMap_closedBall_of_le hB x₀
  nlinarith [norm_nonneg x₀]

/-- On the closed ball $\overline{B}(0, 2\|x_0\|)$, `bilinearFixedPointMap B x₀` satisfies the
uniform Lipschitz bound $\|T_{x_0, B}(x) - T_{x_0, B}(y)\| \le (4\eta\|x_0\|)\|x - y\|$. -/
theorem norm_bilinearFixedPointMap_sub_le_four_mul (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hB : ‖B‖ ≤ η) (x₀ : X) {x y : X}
    (hx : x ∈ Metric.closedBall 0 (2 * ‖x₀‖))
    (hy : y ∈ Metric.closedBall 0 (2 * ‖x₀‖)) :
    ‖bilinearFixedPointMap B x₀ x - bilinearFixedPointMap B x₀ y‖ ≤
      (4 * η * ‖x₀‖) * ‖x - y‖ := by
  have hη_nonneg : 0 ≤ η := (norm_nonneg B).trans hB
  have hx_norm : ‖x‖ ≤ 2 * ‖x₀‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_norm : ‖y‖ ≤ 2 * ‖x₀‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  calc
    ‖bilinearFixedPointMap B x₀ x - bilinearFixedPointMap B x₀ y‖
        ≤ η * (‖x‖ + ‖y‖) * ‖x - y‖ := B.norm_bilinearFixedPointMap_sub_apply_le hB x₀ x y
    _ ≤ η * (2 * ‖x₀‖ + 2 * ‖x₀‖) * ‖x - y‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (add_le_add hx_norm hy_norm) hη_nonneg
    _ = (4 * η * ‖x₀‖) * ‖x - y‖ := by ring

/-- `bilinearFixedPointMap B x₀` is `LipschitzOnWith` constant $4\eta\|x_0\|$ on
$\overline{B}(0, 2\|x_0\|)$ whenever $\|B\| \le \eta$. -/
theorem lipschitzOnWith_bilinearFixedPointMap_closedBall (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hB : ‖B‖ ≤ η) (x₀ : X) :
    LipschitzOnWith (Real.toNNReal (4 * η * ‖x₀‖))
      (bilinearFixedPointMap B x₀) (Metric.closedBall 0 (2 * ‖x₀‖)) := by
  have hη_nonneg : 0 ≤ η := (norm_nonneg B).trans hB
  have hK_nonneg : 0 ≤ 4 * η * ‖x₀‖ := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hK_nonneg, dist_eq_norm, dist_eq_norm]
  exact B.norm_bilinearFixedPointMap_sub_le_four_mul hB x₀ hx hy

/-- When $\|B\| \le \eta$ and $4\eta\|x_0\| < 1$, the restriction of `bilinearFixedPointMap B x₀`
to $\overline{B}(0, 2\|x_0\|)$ is a strict contraction with constant $4\eta\|x_0\| < 1$. -/
theorem contractingWith_bilinearFixedPointMap_closedBall (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    ContractingWith (Real.toNNReal (4 * η * ‖x₀‖))
      ((B.mapsTo_bilinearFixedPointMap_closedBall hB x₀ hx₀.le).restrict
        (bilinearFixedPointMap B x₀) _ _) := by
  have hη_nonneg : 0 ≤ η := (norm_nonneg B).trans hB
  have hK_nonneg : 0 ≤ 4 * η * ‖x₀‖ := by positivity
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · rw [← NNReal.coe_lt_one, Real.coe_toNNReal _ hK_nonneg]
    exact hx₀
  · change dist (bilinearFixedPointMap B x₀ x.val) (bilinearFixedPointMap B x₀ y.val) ≤
      (Real.toNNReal (4 * η * ‖x₀‖) : ℝ) * dist x.val y.val
    rw [Real.coe_toNNReal _ hK_nonneg, dist_eq_norm, dist_eq_norm]
    exact B.norm_bilinearFixedPointMap_sub_le_four_mul hB x₀ x.property y.property

/-- Uniqueness of solutions to $z = x_0 + B(z, z)$ inside the open ball $B(0, (2\eta)^{-1})$ on
any normed space (without requiring completeness): any two solutions of norm strictly less than
$\frac{1}{2\eta}$ coincide. -/
theorem eq_of_bilinearFixedPoint_norm_lt (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) {x₀ x y : X} (hx : x = x₀ + B x x) (hy : y = x₀ + B y y)
    (hx_norm : ‖x‖ < 1 / (2 * η)) (hy_norm : ‖y‖ < 1 / (2 * η)) :
    x = y := by
  have hsub : x - y = B x x - B y y := by
    calc
      x - y = (x₀ + B x x) - (x₀ + B y y) := congrArg₂ Sub.sub hx hy
      _ = B x x - B y y := add_sub_add_left_eq_sub _ _ _
  have hbound : ‖x - y‖ ≤ η * (‖x‖ + ‖y‖) * ‖x - y‖ :=
    calc
      ‖x - y‖ = ‖B x x - B y y‖ := congrArg norm hsub
      _ ≤ η * (‖x‖ + ‖y‖) * ‖x - y‖ := B.norm_apply_diag_sub_le hB x y
  have hsum : η * (‖x‖ + ‖y‖) < 1 := by
    have hlt : ‖x‖ + ‖y‖ < 1 / η := by
      calc
        ‖x‖ + ‖y‖ < 1 / (2 * η) + 1 / (2 * η) := add_lt_add hx_norm hy_norm
        _ = 1 / η := by field_simp; ring
    calc
      η * (‖x‖ + ‖y‖) < η * (1 / η) := mul_lt_mul_of_pos_left hlt hη
      _ = 1 := mul_one_div_cancel hη.ne'
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hstrict : η * (‖x‖ + ‖y‖) * ‖x - y‖ < 1 * ‖x - y‖ :=
    mul_lt_mul_of_pos_right hsum hpos
  linarith

/-- Every Picard iterate starting from $0$ remains inside $\overline{B}(0, 2\|x_0\|)$ whenever
$4\eta\|x_0\| \le 1$. -/
theorem iterate_bilinearFixedPointMap_zero_mem_closedBall (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ ≤ 1) (n : ℕ) :
    (bilinearFixedPointMap B x₀)^[n] 0 ∈ Metric.closedBall (0 : X) (2 * ‖x₀‖) := by
  induction n with
  | zero => exact Metric.mem_closedBall_self (by positivity)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact B.mapsTo_bilinearFixedPointMap_closedBall hB x₀ hx₀ ih

/-- Uniform norm bound $\|(T_{x_0, B})^n(0)\| \le 2\|x_0\|$ for all Picard iterates from $0$ when
$4\eta\|x_0\| \le 1$. -/
theorem norm_iterate_bilinearFixedPointMap_zero_le (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ ≤ 1) (n : ℕ) :
    ‖(bilinearFixedPointMap B x₀)^[n] 0‖ ≤ 2 * ‖x₀‖ := by
  simpa [Metric.mem_closedBall, dist_zero_right] using
    B.iterate_bilinearFixedPointMap_zero_mem_closedBall hB x₀ hx₀ n

end QuadraticMap

section CannoneFixedPoint

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- Existence and closed-ball localization helper producing a fixed point in
$\overline{B}(0, 2\|x_0\|)$ together with Picard convergence from $0$. -/
private lemma exists_fixedPoint_closedBall_aux (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    ∃ x ∈ Metric.closedBall (0 : X) (2 * ‖x₀‖),
      x = x₀ + B x x ∧
      Filter.Tendsto (fun n ↦ (bilinearFixedPointMap B x₀)^[n] 0) Filter.atTop (nhds x) := by
  have hMaps := B.mapsTo_bilinearFixedPointMap_closedBall hB x₀ hx₀.le
  have hContr := B.contractingWith_bilinearFixedPointMap_closedBall hB x₀ hx₀
  have h0_mem : (0 : X) ∈ Metric.closedBall (0 : X) (2 * ‖x₀‖) :=
    Metric.mem_closedBall_self (by positivity)
  rcases hContr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMaps h0_mem
      (edist_ne_top _ _) with ⟨x, hxMem, hxFix, hTendsto, _⟩
  exact ⟨x, hxMem, (B.isFixedPt_bilinearFixedPointMap_iff x₀ x).mp hxFix, hTendsto⟩

/-- **Cannone--Auscher--Tchamitchian Bilinear Fixed-Point Theorem**: in a Banach space $X$ over a
nontrivially normed field $\mathbb{K}$, if $B : X \toL[\mathbb{K}] X \toL[\mathbb{K}] X$ satisfies
$\|B\| \le \eta$ with $\eta > 0$ and $4\eta\|x_0\| < 1$, then there exists a unique $x \in X$
satisfying $x = x_0 + B(x, x)$ and $\|x\| < \frac{1}{2\eta}$. -/
theorem existsUnique_bilinearFixedPoint (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    ∃! x : X, x = x₀ + B x x ∧ ‖x‖ < 1 / (2 * η) := by
  rcases exists_fixedPoint_closedBall_aux B hB x₀ hx₀ with ⟨x, hxMem, hxEq, _⟩
  have hx_le : ‖x‖ ≤ 2 * ‖x₀‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxMem
  have h2x₀_lt : 2 * ‖x₀‖ < 1 / (2 * η) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hx_lt : ‖x‖ < 1 / (2 * η) := hx_le.trans_lt h2x₀_lt
  exact ⟨x, ⟨hxEq, hx_lt⟩, fun y ⟨hyEq, hy_lt⟩ ↦
    B.eq_of_bilinearFixedPoint_norm_lt hη hB hyEq hxEq hy_lt hx_lt⟩

/-- Pointwise-bound formulation of the Cannone--Auscher--Tchamitchian bilinear fixed-point theorem,
assuming $\|B(x, y)\| \le \eta \|x\| \|y\|$ directly in place of $\|B\| \le \eta$. -/
theorem existsUnique_bilinearFixedPoint_of_bound (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ∀ x y, ‖B x y‖ ≤ η * ‖x‖ * ‖y‖) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    ∃! x : X, x = x₀ + B x x ∧ ‖x‖ < 1 / (2 * η) :=
  B.existsUnique_bilinearFixedPoint hη (B.opNorm_le_of_bilinear_bound hη.le hB) x₀ hx₀

/-- The canonical small fixed point solving $x = x_0 + B(x, x)$ with $\|x\| < \frac{1}{2\eta}$
in a Banach space when $\|B\| \le \eta$ ($\eta > 0$) and $4\eta\|x_0\| < 1$. -/
noncomputable def bilinearFixedPoint (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) : X :=
  (B.existsUnique_bilinearFixedPoint hη hB x₀ hx₀).choose

/-- Unfolding formula for `bilinearFixedPoint`. -/
theorem bilinearFixedPoint_def (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    B.bilinearFixedPoint hη hB x₀ hx₀ =
      (B.existsUnique_bilinearFixedPoint hη hB x₀ hx₀).choose :=
  rfl

/-- Combined defining specification of `bilinearFixedPoint`: fixed-point identity and open-ball
bound $\|x\| < \frac{1}{2\eta}$. -/
theorem bilinearFixedPoint_spec (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    B.bilinearFixedPoint hη hB x₀ hx₀ =
        x₀ + B (B.bilinearFixedPoint hη hB x₀ hx₀) (B.bilinearFixedPoint hη hB x₀ hx₀) ∧
      ‖B.bilinearFixedPoint hη hB x₀ hx₀‖ < 1 / (2 * η) :=
  (B.existsUnique_bilinearFixedPoint hη hB x₀ hx₀).choose_spec.1

/-- `bilinearFixedPoint B hη hB x₀ hx₀` satisfies the quadratic equation $x = x_0 + B(x, x)$. -/
theorem bilinearFixedPoint_eq (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    B.bilinearFixedPoint hη hB x₀ hx₀ =
      x₀ + B (B.bilinearFixedPoint hη hB x₀ hx₀) (B.bilinearFixedPoint hη hB x₀ hx₀) :=
  (B.bilinearFixedPoint_spec hη hB x₀ hx₀).1

/-- `bilinearFixedPoint B hη hB x₀ hx₀` is a fixed point of `bilinearFixedPointMap B x₀`. -/
theorem isFixedPt_bilinearFixedPoint (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    Function.IsFixedPt (bilinearFixedPointMap B x₀) (B.bilinearFixedPoint hη hB x₀ hx₀) :=
  (B.isFixedPt_bilinearFixedPointMap_iff x₀ _).mpr (B.bilinearFixedPoint_eq hη hB x₀ hx₀)

/-- `bilinearFixedPoint B hη hB x₀ hx₀` lies strictly inside the uniqueness ball
$B(0, \frac{1}{2\eta})$. -/
theorem norm_bilinearFixedPoint_lt (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    ‖B.bilinearFixedPoint hη hB x₀ hx₀‖ < 1 / (2 * η) :=
  (B.bilinearFixedPoint_spec hη hB x₀ hx₀).2

/-- Uniqueness characterization: any $y \in X$ solving $y = x_0 + B(y, y)$ with
$\|y\| < \frac{1}{2\eta}$ equals `bilinearFixedPoint B hη hB x₀ hx₀`. -/
theorem eq_bilinearFixedPoint_of_norm_lt (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) {x₀ y : X} (hx₀ : 4 * η * ‖x₀‖ < 1)
    (hy : y = x₀ + B y y) (hnorm : ‖y‖ < 1 / (2 * η)) :
    y = B.bilinearFixedPoint hη hB x₀ hx₀ :=
  (B.existsUnique_bilinearFixedPoint hη hB x₀ hx₀).choose_spec.2 y ⟨hy, hnorm⟩

/-- `bilinearFixedPoint B hη hB x₀ hx₀` belongs to the invariant closed ball
$\overline{B}(0, 2\|x_0\|)$. -/
theorem bilinearFixedPoint_mem_closedBall (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    B.bilinearFixedPoint hη hB x₀ hx₀ ∈ Metric.closedBall (0 : X) (2 * ‖x₀‖) := by
  rcases exists_fixedPoint_closedBall_aux B hB x₀ hx₀ with ⟨z, hzMem, hzEq, _⟩
  have hz_le : ‖z‖ ≤ 2 * ‖x₀‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hzMem
  have h2x₀_lt : 2 * ‖x₀‖ < 1 / (2 * η) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hz_eq := B.eq_bilinearFixedPoint_of_norm_lt hη hB hx₀ hzEq (hz_le.trans_lt h2x₀_lt)
  exact hz_eq ▸ hzMem

/-- A priori linear-scaling norm estimate $\|x\| \le 2\|x_0\|$ for
`bilinearFixedPoint B hη hB x₀ hx₀`. -/
theorem norm_bilinearFixedPoint_le (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    ‖B.bilinearFixedPoint hη hB x₀ hx₀‖ ≤ 2 * ‖x₀‖ := by
  simpa [Metric.mem_closedBall, dist_zero_right] using
    B.bilinearFixedPoint_mem_closedBall hη hB x₀ hx₀

/-- Coherence of `bilinearFixedPoint` with respect to the upper bound parameter $\eta$: any two
admissible operator-norm bounds $\eta_1, \eta_2 > 0$ satisfying $4\eta_i\|x_0\| < 1$ select the
exact same fixed point in $X$. -/
theorem bilinearFixedPoint_congr_bound (B : X →L[𝕜] X →L[𝕜] X) {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hB₁ : ‖B‖ ≤ η₁) (hη₂ : 0 < η₂) (hB₂ : ‖B‖ ≤ η₂)
    (x₀ : X) (hx₀₁ : 4 * η₁ * ‖x₀‖ < 1) (hx₀₂ : 4 * η₂ * ‖x₀‖ < 1) :
    B.bilinearFixedPoint hη₁ hB₁ x₀ hx₀₁ = B.bilinearFixedPoint hη₂ hB₂ x₀ hx₀₂ := by
  refine B.eq_bilinearFixedPoint_of_norm_lt hη₂ hB₂ hx₀₂
    (B.bilinearFixedPoint_eq hη₁ hB₁ x₀ hx₀₁) ?_
  have hle := B.norm_bilinearFixedPoint_le hη₁ hB₁ x₀ hx₀₁
  have h2x₀_lt : 2 * ‖x₀‖ < 1 / (2 * η₂) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact hle.trans_lt h2x₀_lt

/-- At zero datum $x_0 = 0$, the canonical small fixed point is $0$. -/
@[simp, grind =]
theorem bilinearFixedPoint_zero (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (h0 : 4 * η * ‖(0 : X)‖ < 1) :
    B.bilinearFixedPoint hη hB 0 h0 = 0 := by
  symm
  refine B.eq_bilinearFixedPoint_of_norm_lt hη hB h0 ?_ ?_
  · simp
  · simpa using div_pos one_pos (by positivity : (0 : ℝ) < 2 * η)

/-- Quadratic perturbation bound $\|x - x_0\| \le 4\eta\|x_0\|^2$ measuring the deviation of
`bilinearFixedPoint` from the linear datum $x_0$. -/
theorem norm_bilinearFixedPoint_sub_self_le (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    ‖B.bilinearFixedPoint hη hB x₀ hx₀ - x₀‖ ≤ 4 * η * ‖x₀‖ ^ 2 := by
  set x := B.bilinearFixedPoint hη hB x₀ hx₀
  have hx_sub : x - x₀ = B x x := sub_eq_of_eq_add' (B.bilinearFixedPoint_eq hη hB x₀ hx₀)
  have hx_le : ‖x‖ ≤ 2 * ‖x₀‖ := B.norm_bilinearFixedPoint_le hη hB x₀ hx₀
  have hmul : ‖x‖ * ‖x‖ ≤ (2 * ‖x₀‖) * (2 * ‖x₀‖) :=
    mul_self_le_mul_self (norm_nonneg x) hx_le
  rw [hx_sub]
  calc
    ‖B x x‖ ≤ η * ‖x‖ * ‖x‖ := B.norm_apply_apply_le_of_opNorm_le hB x x
    _ = η * (‖x‖ * ‖x‖) := by ring
    _ ≤ η * ((2 * ‖x₀‖) * (2 * ‖x₀‖)) := mul_le_mul_of_nonneg_left hmul hη.le
    _ = 4 * η * ‖x₀‖ ^ 2 := by ring

/-- Uniform geometric error bound $\|(T_{x_0, B})^n(0) - x\| \le 2\|x_0\| (4\eta\|x_0\|)^n$ for
Picard iteration starting from $0$. -/
theorem norm_iterate_bilinearFixedPointMap_zero_sub_le_two_mul (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hη : 0 < η) (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) (n : ℕ) :
    ‖(bilinearFixedPointMap B x₀)^[n] 0 - B.bilinearFixedPoint hη hB x₀ hx₀‖ ≤
      2 * ‖x₀‖ * (4 * η * ‖x₀‖) ^ n := by
  set x := B.bilinearFixedPoint hη hB x₀ hx₀
  have hx_fix : bilinearFixedPointMap B x₀ x = x := B.isFixedPt_bilinearFixedPoint hη hB x₀ hx₀
  induction n with
  | zero =>
    simpa [norm_neg] using B.norm_bilinearFixedPoint_le hη hB x₀ hx₀
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hx_fix]
    have hk_mem := B.iterate_bilinearFixedPointMap_zero_mem_closedBall hB x₀ hx₀.le k
    have hx_mem := B.bilinearFixedPoint_mem_closedBall hη hB x₀ hx₀
    have hK_nonneg : 0 ≤ 4 * η * ‖x₀‖ := by positivity
    calc
      ‖bilinearFixedPointMap B x₀ ((bilinearFixedPointMap B x₀)^[k] 0) -
            bilinearFixedPointMap B x₀ x‖
          ≤ (4 * η * ‖x₀‖) * ‖(bilinearFixedPointMap B x₀)^[k] 0 - x‖ :=
        B.norm_bilinearFixedPointMap_sub_le_four_mul hB x₀ hk_mem hx_mem
      _ ≤ (4 * η * ‖x₀‖) * (2 * ‖x₀‖ * (4 * η * ‖x₀‖) ^ k) :=
        mul_le_mul_of_nonneg_left ih hK_nonneg
      _ = 2 * ‖x₀‖ * (4 * η * ‖x₀‖) ^ (k + 1) := by ring

/-- Picard iteration $x^{(n+1)} = x_0 + B(x^{(n)}, x^{(n)})$ initialized at $x^{(0)} = 0$ converges
to `bilinearFixedPoint B hη hB x₀ hx₀`. -/
theorem tendsto_iterate_bilinearFixedPointMap_zero (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hη : 0 < η) (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    Filter.Tendsto (fun n ↦ (bilinearFixedPointMap B x₀)^[n] 0) Filter.atTop
      (nhds (B.bilinearFixedPoint hη hB x₀ hx₀)) := by
  rcases exists_fixedPoint_closedBall_aux B hB x₀ hx₀ with ⟨z, hzMem, hzEq, hTendsto⟩
  have hz_le : ‖z‖ ≤ 2 * ‖x₀‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hzMem
  have h2x₀_lt : 2 * ‖x₀‖ < 1 / (2 * η) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hz_eq := B.eq_bilinearFixedPoint_of_norm_lt hη hB hx₀ hzEq (hz_le.trans_lt h2x₀_lt)
  exact hz_eq ▸ hTendsto

/-- Standard Banach-contraction geometric rate estimate for Picard iteration from $0$:
$\|(T_{x_0, B})^n(0) - x\| \le \frac{(4\eta\|x_0\|)^n}{1 - 4\eta\|x_0\|} \|x_0\|$. -/
theorem norm_iterate_bilinearFixedPointMap_zero_sub_le (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hη : 0 < η) (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) (n : ℕ) :
    ‖(bilinearFixedPointMap B x₀)^[n] 0 - B.bilinearFixedPoint hη hB x₀ hx₀‖ ≤
      (4 * η * ‖x₀‖) ^ n / (1 - 4 * η * ‖x₀‖) * ‖x₀‖ := by
  set T := bilinearFixedPointMap B x₀
  set q := 4 * η * ‖x₀‖
  have hq_nonneg : 0 ≤ q := by positivity
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hx₀
  have hMaps := B.mapsTo_bilinearFixedPointMap_closedBall hB x₀ hx₀.le
  let S : Set X := Metric.closedBall 0 (2 * ‖x₀‖)
  have hS_complete : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have h0_mem : (0 : X) ∈ S := Metric.mem_closedBall_self (by positivity)
  let z₀ : S := ⟨0, h0_mem⟩
  have hS_nonempty : Nonempty S := ⟨z₀⟩
  have hContr : ContractingWith (Real.toNNReal q) (hMaps.restrict T S S) :=
    B.contractingWith_bilinearFixedPointMap_closedBall hB x₀ hx₀
  let zFix : S := hContr.fixedPoint (hMaps.restrict T S S)
  have hzFix_eq : zFix.val = B.bilinearFixedPoint hη hB x₀ hx₀ := by
    have hFixSub : hMaps.restrict T S S zFix = zFix := hContr.fixedPoint_isFixedPt
    have hTz : T zFix.val = zFix.val := congrArg Subtype.val hFixSub
    have hz_eq_quad : zFix.val = x₀ + B zFix.val zFix.val :=
      (B.isFixedPt_bilinearFixedPointMap_iff x₀ zFix.val).mp hTz
    have hz_le : ‖zFix.val‖ ≤ 2 * ‖x₀‖ := by
      rw [← dist_zero_right, ← Metric.mem_closedBall]
      exact zFix.property
    have h2x₀_lt : 2 * ‖x₀‖ < 1 / (2 * η) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact B.eq_bilinearFixedPoint_of_norm_lt hη hB hx₀ hz_eq_quad (hz_le.trans_lt h2x₀_lt)
  have hapriori := hContr.apriori_dist_iterate_fixedPoint_le z₀ n
  have hiter_val : ((hMaps.restrict T S S)^[n] z₀).val = T^[n] 0 := by
    simp [z₀, Set.MapsTo.iterate_restrict]
  have hdist_lhs : dist ((hMaps.restrict T S S)^[n] z₀) zFix =
      ‖T^[n] 0 - B.bilinearFixedPoint hη hB x₀ hx₀‖ := by
    rw [Subtype.dist_eq, hiter_val, hzFix_eq, dist_eq_norm]
  have hdist_z0 : dist z₀ (hMaps.restrict T S S z₀) = ‖x₀‖ := by
    rw [Subtype.dist_eq, dist_zero_left]
    change ‖bilinearFixedPointMap B x₀ 0‖ = ‖x₀‖
    rw [B.bilinearFixedPointMap_zero_right x₀]
  rw [hdist_lhs, hdist_z0, Real.coe_toNNReal q hq_nonneg] at hapriori
  calc
    ‖T^[n] 0 - B.bilinearFixedPoint hη hB x₀ hx₀‖ ≤ ‖x₀‖ * q ^ n / (1 - q) := hapriori
    _ = q ^ n / (1 - q) * ‖x₀‖ := by ring

/-- Locally Lipschitz dependence of `bilinearFixedPoint` on the datum $x_0$: whenever
$4\eta\|x_0\| \le \theta < 1$ and $4\eta\|y_0\| \le \theta < 1$, the corresponding canonical fixed
points satisfy $\|x - y\| \le (1 - \theta)^{-1}\|x_0 - y_0\|$. -/
theorem norm_bilinearFixedPoint_sub_le (B : X →L[𝕜] X →L[𝕜] X) {η θ : ℝ}
    (hη : 0 < η) (hB : ‖B‖ ≤ η) (x₀ y₀ : X)
    (hθx : 4 * η * ‖x₀‖ ≤ θ) (hθy : 4 * η * ‖y₀‖ ≤ θ) (hθ : θ < 1) :
    ‖B.bilinearFixedPoint hη hB x₀ (hθx.trans_lt hθ) -
        B.bilinearFixedPoint hη hB y₀ (hθy.trans_lt hθ)‖ ≤
      (1 - θ)⁻¹ * ‖x₀ - y₀‖ := by
  set x := B.bilinearFixedPoint hη hB x₀ (hθx.trans_lt hθ)
  set y := B.bilinearFixedPoint hη hB y₀ (hθy.trans_lt hθ)
  have hx_eq : x = x₀ + B x x := B.bilinearFixedPoint_eq hη hB x₀ (hθx.trans_lt hθ)
  have hy_eq : y = y₀ + B y y := B.bilinearFixedPoint_eq hη hB y₀ (hθy.trans_lt hθ)
  have hx_le : ‖x‖ ≤ 2 * ‖x₀‖ := B.norm_bilinearFixedPoint_le hη hB x₀ (hθx.trans_lt hθ)
  have hy_le : ‖y‖ ≤ 2 * ‖y₀‖ := B.norm_bilinearFixedPoint_le hη hB y₀ (hθy.trans_lt hθ)
  have hdiff : x - y = (x₀ - y₀) + (B x x - B y y) := by
    calc
      x - y = (x₀ + B x x) - (y₀ + B y y) := congrArg₂ Sub.sub hx_eq hy_eq
      _ = (x₀ - y₀) + (B x x - B y y) := by abel
  have hcoeff : η * (‖x‖ + ‖y‖) ≤ θ := by nlinarith
  have hstep : ‖x - y‖ ≤ ‖x₀ - y₀‖ + θ * ‖x - y‖ := by
    calc
      ‖x - y‖ = ‖(x₀ - y₀) + (B x x - B y y)‖ := congrArg norm hdiff
      _ ≤ ‖x₀ - y₀‖ + ‖B x x - B y y‖ := norm_add_le _ _
      _ ≤ ‖x₀ - y₀‖ + η * (‖x‖ + ‖y‖) * ‖x - y‖ :=
        add_le_add le_rfl (B.norm_apply_diag_sub_le hB x y)
      _ ≤ ‖x₀ - y₀‖ + θ * ‖x - y‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hmul : (1 - θ) * ‖x - y‖ ≤ ‖x₀ - y₀‖ := by linarith
  calc
    ‖x - y‖ = (1 - θ)⁻¹ * ((1 - θ) * ‖x - y‖) := by
      rw [inv_mul_cancel_left₀ h1θ.ne']
    _ ≤ (1 - θ)⁻¹ * ‖x₀ - y₀‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1θ.le)

/-- Joint stability of `bilinearFixedPoint` under simultaneous perturbations of the datum
$(x_0, y_0)$ and the bilinear operator $(B_1, B_2)$. -/
theorem norm_bilinearFixedPoint_sub_bilinearFixedPoint_le
    (B₁ B₂ : X →L[𝕜] X →L[𝕜] X) {η θ : ℝ} (hη : 0 < η)
    (hB₁ : ‖B₁‖ ≤ η) (hB₂ : ‖B₂‖ ≤ η) (x₀ y₀ : X)
    (hθx : 4 * η * ‖x₀‖ ≤ θ) (hθy : 4 * η * ‖y₀‖ ≤ θ) (hθ : θ < 1) :
    ‖B₁.bilinearFixedPoint hη hB₁ x₀ (hθx.trans_lt hθ) -
        B₂.bilinearFixedPoint hη hB₂ y₀ (hθy.trans_lt hθ)‖ ≤
      (1 - θ)⁻¹ * (‖x₀ - y₀‖ + 4 * ‖B₁ - B₂‖ * ‖y₀‖ ^ 2) := by
  set x₁ := B₁.bilinearFixedPoint hη hB₁ x₀ (hθx.trans_lt hθ)
  set x₂ := B₂.bilinearFixedPoint hη hB₂ y₀ (hθy.trans_lt hθ)
  have hx₁_eq : x₁ = x₀ + B₁ x₁ x₁ := B₁.bilinearFixedPoint_eq hη hB₁ x₀ (hθx.trans_lt hθ)
  have hx₂_eq : x₂ = y₀ + B₂ x₂ x₂ := B₂.bilinearFixedPoint_eq hη hB₂ y₀ (hθy.trans_lt hθ)
  have hx₁_le : ‖x₁‖ ≤ 2 * ‖x₀‖ := B₁.norm_bilinearFixedPoint_le hη hB₁ x₀ (hθx.trans_lt hθ)
  have hx₂_le : ‖x₂‖ ≤ 2 * ‖y₀‖ := B₂.norm_bilinearFixedPoint_le hη hB₂ y₀ (hθy.trans_lt hθ)
  have hdiff : x₁ - x₂ = (x₀ - y₀) + (B₁ x₁ x₁ - B₁ x₂ x₂) + (B₁ - B₂) x₂ x₂ := by
    calc
      x₁ - x₂ = (x₀ + B₁ x₁ x₁) - (y₀ + B₂ x₂ x₂) := congrArg₂ Sub.sub hx₁_eq hx₂_eq
      _ = (x₀ - y₀) + (B₁ x₁ x₁ - B₁ x₂ x₂) + (B₁ x₂ x₂ - B₂ x₂ x₂) := by abel
      _ = (x₀ - y₀) + (B₁ x₁ x₁ - B₁ x₂ x₂) + (B₁ - B₂) x₂ x₂ := rfl
  have hcoeff : η * (‖x₁‖ + ‖x₂‖) ≤ θ := by nlinarith
  have hBdiff : ‖(B₁ - B₂) x₂ x₂‖ ≤ 4 * ‖B₁ - B₂‖ * ‖y₀‖ ^ 2 := by
    have hsq : ‖x₂‖ * ‖x₂‖ ≤ (2 * ‖y₀‖) * (2 * ‖y₀‖) :=
      mul_self_le_mul_self (norm_nonneg x₂) hx₂_le
    calc
      ‖(B₁ - B₂) x₂ x₂‖ ≤ ‖B₁ - B₂‖ * ‖x₂‖ * ‖x₂‖ := (B₁ - B₂).le_opNorm₂ x₂ x₂
      _ = ‖B₁ - B₂‖ * (‖x₂‖ * ‖x₂‖) := by ring
      _ ≤ ‖B₁ - B₂‖ * ((2 * ‖y₀‖) * (2 * ‖y₀‖)) :=
        mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      _ = 4 * ‖B₁ - B₂‖ * ‖y₀‖ ^ 2 := by ring
  have hstep : ‖x₁ - x₂‖ ≤ ‖x₀ - y₀‖ + θ * ‖x₁ - x₂‖ + 4 * ‖B₁ - B₂‖ * ‖y₀‖ ^ 2 := by
    calc
      ‖x₁ - x₂‖ = ‖(x₀ - y₀) + (B₁ x₁ x₁ - B₁ x₂ x₂) + (B₁ - B₂) x₂ x₂‖ :=
        congrArg norm hdiff
      _ ≤ ‖(x₀ - y₀) + (B₁ x₁ x₁ - B₁ x₂ x₂)‖ + ‖(B₁ - B₂) x₂ x₂‖ := norm_add_le _ _
      _ ≤ (‖x₀ - y₀‖ + ‖B₁ x₁ x₁ - B₁ x₂ x₂‖) + ‖(B₁ - B₂) x₂ x₂‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖x₀ - y₀‖ + η * (‖x₁‖ + ‖x₂‖) * ‖x₁ - x₂‖) + 4 * ‖B₁ - B₂‖ * ‖y₀‖ ^ 2 :=
        add_le_add (add_le_add le_rfl (B₁.norm_apply_diag_sub_le hB₁ x₁ x₂)) hBdiff
      _ ≤ (‖x₀ - y₀‖ + θ * ‖x₁ - x₂‖) + 4 * ‖B₁ - B₂‖ * ‖y₀‖ ^ 2 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))) le_rfl
      _ = ‖x₀ - y₀‖ + θ * ‖x₁ - x₂‖ + 4 * ‖B₁ - B₂‖ * ‖y₀‖ ^ 2 := by ring
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hmul : (1 - θ) * ‖x₁ - x₂‖ ≤ ‖x₀ - y₀‖ + 4 * ‖B₁ - B₂‖ * ‖y₀‖ ^ 2 := by linarith
  calc
    ‖x₁ - x₂‖ = (1 - θ)⁻¹ * ((1 - θ) * ‖x₁ - x₂‖) := by
      rw [inv_mul_cancel_left₀ h1θ.ne']
    _ ≤ (1 - θ)⁻¹ * (‖x₀ - y₀‖ + 4 * ‖B₁ - B₂‖ * ‖y₀‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1θ.le)

end CannoneFixedPoint

section NormedAlgebra

/-- In any complete non-unital normed $\mathbb{K}$-algebra $A$, if $4\|a_0\| < 1$, there exists a
unique $a \in A$ solving $a = a_0 + a * a$ with $\|a\| < \frac{1}{2}$. -/
theorem existsUnique_quadratic_fixedPoint_normedRing (𝕜 : Type*) {A : Type*}
    [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    (a₀ : A) (ha₀ : 4 * ‖a₀‖ < 1) :
    ∃! a : A, a = a₀ + a * a ∧ ‖a‖ < 1 / 2 := by
  have ha₀' : 4 * (1 : ℝ) * ‖a₀‖ < 1 := by linarith
  simpa [mul_apply'] using
    (ContinuousLinearMap.mul 𝕜 A).existsUnique_bilinearFixedPoint zero_lt_one
      (opNorm_mul_le 𝕜 A) a₀ ha₀'

end NormedAlgebra

section IntertwiningAndInvariance

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Intertwining Uniqueness Principle**: if $S : Y \to+ X$ is an additive homomorphism from an
additive monoid $Y$ intertwining $(y_0, B')$ with $(x_0, B)$ ($S(y_0) = x_0$ and
$S(B'(u, v)) = B(S(u), S(v))$), and $y \in Y$ solves $y = y_0 + B'(y, y)$ with
$\|S(y)\| < \frac{1}{2\eta}$, then $S(y)$ equals `bilinearFixedPoint B hη hB x₀ hx₀`. -/
theorem map_eq_bilinearFixedPoint_of_intertwine {Y : Type*} [AddMonoid Y]
    (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η) (hB : ‖B‖ ≤ η)
    {x₀ : X} (hx₀ : 4 * η * ‖x₀‖ < 1) {B' : Y → Y → Y} {y₀ y : Y} (S : Y →+ X)
    (hy₀ : S y₀ = x₀) (hSB : ∀ u v, S (B' u v) = B (S u) (S v))
    (hy : y = y₀ + B' y y) (hSy : ‖S y‖ < 1 / (2 * η)) :
    S y = B.bilinearFixedPoint hη hB x₀ hx₀ := by
  refine B.eq_bilinearFixedPoint_of_norm_lt hη hB hx₀ ?_ hSy
  calc
    S y = S (y₀ + B' y y) := congrArg S hy
    _ = S y₀ + S (B' y y) := map_add S y₀ (B' y y)
    _ = x₀ + B (S y) (S y) := by rw [hy₀, hSB]

/-- **Contractive Additive Symmetry Preservation**: any additive map $S : X \to+ X$ satisfying
$\|S(z)\| \le \|z\|$ for all $z \in X$, fixing $x_0$, and commuting with $B$ fixes
`bilinearFixedPoint B hη hB x₀ hx₀`. -/
theorem map_bilinearFixedPoint_eq_self (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η)
    (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) (S : X →+ X)
    (hS : ∀ z, ‖S z‖ ≤ ‖z‖) (hx₀S : S x₀ = x₀)
    (hSB : ∀ u v, S (B u v) = B (S u) (S v)) :
    S (B.bilinearFixedPoint hη hB x₀ hx₀) = B.bilinearFixedPoint hη hB x₀ hx₀ :=
  B.map_eq_bilinearFixedPoint_of_intertwine hη hB hx₀ S hx₀S hSB
    (B.bilinearFixedPoint_eq hη hB x₀ hx₀)
    ((hS _).trans_lt (B.norm_bilinearFixedPoint_lt hη hB x₀ hx₀))

/-- Continuous-linear symmetry preservation: any bounded linear operator $S : X \toL[\mathbb{K}] X$
with $\|S\| \le 1$ fixing $x_0$ and commuting with $B$ fixes `bilinearFixedPoint B hη hB x₀ hx₀`. -/
theorem map_bilinearFixedPoint_eq_self_of_opNorm_le_one (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hη : 0 < η) (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) (S : X →L[𝕜] X)
    (hS : ‖S‖ ≤ 1) (hx₀S : S x₀ = x₀)
    (hSB : ∀ u v, S (B u v) = B (S u) (S v)) :
    S (B.bilinearFixedPoint hη hB x₀ hx₀) = B.bilinearFixedPoint hη hB x₀ hx₀ :=
  B.map_bilinearFixedPoint_eq_self hη hB x₀ hx₀ S.toAddMonoidHom
    (fun z ↦ (S.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hS))
    hx₀S hSB

/-- Persistence of regularity across Banach spaces: if $S : Y \to+ X$ intertwines $(y_0, B')$ on a
Banach space $Y$ with $(x_0, B)$ on $X$ and sends `bilinearFixedPoint B' hη' hB' y₀ hy₀` into the
open ball $B(0, \frac{1}{2\eta})$, then it maps the canonical fixed point in $Y$ to that in $X$. -/
theorem map_bilinearFixedPoint_eq_bilinearFixedPoint
    {𝕜' Y : Type*} [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup Y] [NormedSpace 𝕜' Y] [CompleteSpace Y]
    (B : X →L[𝕜] X →L[𝕜] X) (B' : Y →L[𝕜'] Y →L[𝕜'] Y)
    {η η' : ℝ} (hη : 0 < η) (hB : ‖B‖ ≤ η) (hη' : 0 < η') (hB' : ‖B'‖ ≤ η')
    {x₀ : X} {y₀ : Y} (hx₀ : 4 * η * ‖x₀‖ < 1) (hy₀ : 4 * η' * ‖y₀‖ < 1)
    (S : Y →+ X) (hy₀S : S y₀ = x₀)
    (hSB : ∀ u v, S (B' u v) = B (S u) (S v))
    (hSy : ‖S (B'.bilinearFixedPoint hη' hB' y₀ hy₀)‖ < 1 / (2 * η)) :
    S (B'.bilinearFixedPoint hη' hB' y₀ hy₀) = B.bilinearFixedPoint hη hB x₀ hx₀ :=
  B.map_eq_bilinearFixedPoint_of_intertwine hη hB hx₀ S hy₀S hSB
    (B'.bilinearFixedPoint_eq hη' hB' y₀ hy₀) hSy

/-- Quantitative persistence of regularity across Banach spaces under an operator bound
$\|S(z)\|_X \le C \|z\|_Y$ ($C \ge 0$) and smallness $4 C \eta \|y_0\|_Y < 1$. -/
theorem map_bilinearFixedPoint_eq_of_norm_le
    {𝕜' Y : Type*} [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup Y] [NormedSpace 𝕜' Y] [CompleteSpace Y]
    (B : X →L[𝕜] X →L[𝕜] X) (B' : Y →L[𝕜'] Y →L[𝕜'] Y)
    {η η' C : ℝ} (hη : 0 < η) (hB : ‖B‖ ≤ η) (hη' : 0 < η') (hB' : ‖B'‖ ≤ η')
    {x₀ : X} {y₀ : Y} (hx₀ : 4 * η * ‖x₀‖ < 1) (hy₀ : 4 * η' * ‖y₀‖ < 1)
    (S : Y →+ X) (hC : 0 ≤ C) (hS : ∀ z, ‖S z‖ ≤ C * ‖z‖) (hCy₀ : 4 * C * η * ‖y₀‖ < 1)
    (hy₀S : S y₀ = x₀) (hSB : ∀ u v, S (B' u v) = B (S u) (S v)) :
    S (B'.bilinearFixedPoint hη' hB' y₀ hy₀) = B.bilinearFixedPoint hη hB x₀ hx₀ := by
  refine B.map_bilinearFixedPoint_eq_bilinearFixedPoint B' hη hB hη' hB' hx₀ hy₀ S hy₀S hSB ?_
  have hy_le : ‖B'.bilinearFixedPoint hη' hB' y₀ hy₀‖ ≤ 2 * ‖y₀‖ :=
    B'.norm_bilinearFixedPoint_le hη' hB' y₀ hy₀
  have h2Cy₀_lt : 2 * C * ‖y₀‖ < 1 / (2 * η) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  calc
    ‖S (B'.bilinearFixedPoint hη' hB' y₀ hy₀)‖
        ≤ C * ‖B'.bilinearFixedPoint hη' hB' y₀ hy₀‖ := hS _
    _ ≤ C * (2 * ‖y₀‖) := mul_le_mul_of_nonneg_left hy_le hC
    _ = 2 * C * ‖y₀‖ := by ring
    _ < 1 / (2 * η) := h2Cy₀_lt

/-- Closed-subset invariance anchored at $x_0$: if $P \subseteq X$ is closed, $x_0 \in P$, and
$z \in P \cap \overline{B}(0, 2\|x_0\|) \implies x_0 + B(z, z) \in P$, then
`bilinearFixedPoint B hη hB x₀ hx₀ ∈ P`. -/
theorem bilinearFixedPoint_mem_of_isClosed_of_mem_self (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hη : 0 < η) (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1)
    {P : Set X} (hP : IsClosed P) (hx₀P : x₀ ∈ P)
    (hInv : ∀ z ∈ P, z ∈ Metric.closedBall 0 (2 * ‖x₀‖) → x₀ + B z z ∈ P) :
    B.bilinearFixedPoint hη hB x₀ hx₀ ∈ P := by
  have hIterP : ∀ n : ℕ, (bilinearFixedPointMap B x₀)^[n + 1] 0 ∈ P := fun n ↦ by
    induction n with
    | zero => simpa using hx₀P
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hInv _ ih (B.iterate_bilinearFixedPointMap_zero_mem_closedBall hB x₀ hx₀.le (k + 1))
  have hTendsto : Filter.Tendsto (fun n ↦ (bilinearFixedPointMap B x₀)^[n + 1] 0) Filter.atTop
      (nhds (B.bilinearFixedPoint hη hB x₀ hx₀)) :=
    (B.tendsto_iterate_bilinearFixedPointMap_zero hη hB x₀ hx₀).comp
      (Filter.tendsto_add_atTop_nat 1)
  exact hP.mem_of_tendsto hTendsto (Filter.Eventually.of_forall hIterP)

/-- Closed-subset invariance anchored at $0$: if $P \subseteq X$ is closed, $0 \in P$, and
$z \in P \cap \overline{B}(0, 2\|x_0\|) \implies x_0 + B(z, z) \in P$, then
`bilinearFixedPoint B hη hB x₀ hx₀ ∈ P`. -/
theorem bilinearFixedPoint_mem_of_isClosed (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hη : 0 < η) (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1)
    {P : Set X} (hP : IsClosed P) (h0 : (0 : X) ∈ P)
    (hInv : ∀ z ∈ P, z ∈ Metric.closedBall 0 (2 * ‖x₀‖) → x₀ + B z z ∈ P) :
    B.bilinearFixedPoint hη hB x₀ hx₀ ∈ P := by
  have hx₀P : x₀ ∈ P := by
    have h0Ball : (0 : X) ∈ Metric.closedBall (0 : X) (2 * ‖x₀‖) :=
      Metric.mem_closedBall_self (by positivity)
    simpa using hInv 0 h0 h0Ball
  exact B.bilinearFixedPoint_mem_of_isClosed_of_mem_self hη hB x₀ hx₀ hP hx₀P hInv

/-- Global closed-subset invariance: if $P \subseteq X$ is closed, $0 \in P$, and
$z \in P \implies x_0 + B(z, z) \in P$, then `bilinearFixedPoint B hη hB x₀ hx₀ ∈ P`. -/
theorem bilinearFixedPoint_mem_of_isClosed_univ (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ}
    (hη : 0 < η) (hB : ‖B‖ ≤ η) (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1)
    {P : Set X} (hP : IsClosed P) (h0 : (0 : X) ∈ P)
    (hInv : ∀ z ∈ P, x₀ + B z z ∈ P) :
    B.bilinearFixedPoint hη hB x₀ hx₀ ∈ P :=
  B.bilinearFixedPoint_mem_of_isClosed hη hB x₀ hx₀ hP h0 fun z hz _ ↦ hInv z hz

end IntertwiningAndInvariance

section RealSharpness

/-- Concrete scalar realization on $\mathbb{R}$: for $B(x, y) = x y$ (`ContinuousLinearMap.mul ℝ ℝ`)
with $\eta = 1$ and $x_0 = \frac{3}{16}$, the canonical small fixed point equals $\frac{1}{4}$. -/
theorem bilinearFixedPoint_mul_real_three_sixteenths :
    (ContinuousLinearMap.mul ℝ ℝ).bilinearFixedPoint zero_lt_one (opNorm_mul_le ℝ ℝ)
      (3 / 16 : ℝ) (by norm_num) = (1 / 4 : ℝ) := by
  symm
  refine (ContinuousLinearMap.mul ℝ ℝ).eq_bilinearFixedPoint_of_norm_lt zero_lt_one
    (opNorm_mul_le ℝ ℝ) (by norm_num) ?_ ?_
  · norm_num [mul_apply']
  · norm_num

/-- Global-uniqueness failure outside $B(0, \frac{1}{2\eta})$ in the subcritical regime
$4\eta|x_0| = \frac{3}{4} < 1$: $x_+ = \frac{3}{4}$ also solves $x = \frac{3}{16} + x^2$ on
$\mathbb{R}$, lies outside $B(0, \frac{1}{2})$, and differs from the canonical fixed point
$\frac{1}{4}$. -/
theorem mul_real_three_sixteenths_large_root :
    (3 / 4 : ℝ) = 3 / 16 + ContinuousLinearMap.mul ℝ ℝ (3 / 4) (3 / 4) ∧
      1 / (2 * (1 : ℝ)) < ‖(3 / 4 : ℝ)‖ ∧
      (3 / 4 : ℝ) ≠
        (ContinuousLinearMap.mul ℝ ℝ).bilinearFixedPoint zero_lt_one (opNorm_mul_le ℝ ℝ)
          (3 / 16 : ℝ) (by norm_num) := by
  rw [bilinearFixedPoint_mul_real_three_sixteenths]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [mul_apply']

/-- Critical boundary characterization at $x_0 = \frac{1}{4}$ ($4\eta|x_0| = 1$): $x = \frac{1}{2}$
is the sole real solution of $x = \frac{1}{4} + x^2$. -/
theorem mul_real_quarter_fixedPt_iff (x : ℝ) :
    x = 1 / 4 + ContinuousLinearMap.mul ℝ ℝ x x ↔ x = 1 / 2 := by
  simp only [mul_apply']
  constructor
  · intro hx
    have hsq : (x - 1 / 2) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl
    norm_num

/-- Strictness sharpness at the critical threshold $4\eta|x_0| = 1$ ($x_0 = \frac{1}{4}$,
$\eta = 1$): no real solution of $x = \frac{1}{4} + x^2$ satisfies the strict open-ball bound
$\|x\| < \frac{1}{2}$. -/
theorem not_exists_mul_real_quarter_norm_lt :
    ¬ ∃ x : ℝ, x = 1 / 4 + ContinuousLinearMap.mul ℝ ℝ x x ∧ ‖x‖ < 1 / (2 * (1 : ℝ)) := by
  rintro ⟨x, hx, hnorm⟩
  rw [mul_real_quarter_fixedPt_iff] at hx
  subst hx
  norm_num at hnorm

/-- Supercritical threshold sharpness: for every $x_0 > \frac{1}{4}$ ($4\eta|x_0| > 1$ with
$\eta = 1$), no real solution to $x = x_0 + x^2$ exists. -/
theorem not_exists_fixedPt_mul_real_of_quarter_lt {x₀ : ℝ} (hx₀ : 1 / 4 < x₀) :
    ¬ ∃ x : ℝ, x = x₀ + ContinuousLinearMap.mul ℝ ℝ x x := by
  rintro ⟨x, hx⟩
  simp only [mul_apply'] at hx
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- Uniqueness-ball necessity at $x_0 = 0$: $x = 1$ is a nonzero fixed point of
$x \mapsto 0 + x^2$ distinct from the canonical small fixed point $0$. -/
theorem exists_ne_zero_fixedPt_mul_real_zero :
    (1 : ℝ) = 0 + ContinuousLinearMap.mul ℝ ℝ 1 1 ∧
      (1 : ℝ) ≠
        (ContinuousLinearMap.mul ℝ ℝ).bilinearFixedPoint zero_lt_one (opNorm_mul_le ℝ ℝ)
          0 (by norm_num) := by
  rw [bilinearFixedPoint_zero]
  refine ⟨?_, ?_⟩ <;> norm_num [mul_apply']

/-- Sharpness of the open uniqueness radius $\frac{1}{2\eta}$: for every $\delta > 0$, there exist
a subcritical datum $x_0 \in \mathbb{R}$ with $4|x_0| < 1$ and two distinct solutions
$x_1 \ne x_2$ of $x = x_0 + x^2$ both having norm strictly less than $\frac{1}{2} + \delta$. -/
theorem exists_two_fixedPts_mul_real_lt_half_add {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ x₁ x₂ : ℝ,
      4 * (1 : ℝ) * ‖x₀‖ < 1 ∧
      x₁ ≠ x₂ ∧
      x₁ = x₀ + ContinuousLinearMap.mul ℝ ℝ x₁ x₁ ∧
      x₂ = x₀ + ContinuousLinearMap.mul ℝ ℝ x₂ x₂ ∧
      ‖x₁‖ < 1 / 2 + δ ∧
      ‖x₂‖ < 1 / 2 + δ := by
  set ε : ℝ := min (δ / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨1 / 4 - ε ^ 2, 1 / 2 - ε, 1 / 2 + ε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx₀_nonneg : 0 ≤ 1 / 4 - ε ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg hx₀_nonneg]
    nlinarith [sq_pos_of_pos hε_pos]
  · linarith
  · simp only [mul_apply']
    ring
  · simp only [mul_apply']
    ring
  · have hx₁_nonneg : 0 ≤ 1 / 2 - ε := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hx₁_nonneg]
    linarith
  · have hx₂_nonneg : 0 ≤ 1 / 2 + ε := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hx₂_nonneg]
    linarith

end RealSharpness

end ContinuousLinearMap
