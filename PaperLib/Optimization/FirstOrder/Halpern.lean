module

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint

/-!
# Halpern, Reflected Halpern, and Restarted Halpern Iterations

Weighted $M$-metric theory of Halpern, reflected Halpern, and restarted reflected Halpern
fixed-point iterations on real inner product and Hilbert spaces (`IsMetricOperator`):
$M$-nonexpansive, $M$-firmly nonexpansive, and reflection operators (`reflectOp`), Lieder's exact
$O(1/(k + 1))$ fixed-point residual rate (`halpernLyapunov`), restarted reflected Halpern global
linear convergence under global metric sharpness, and `[Nontrivial H]` witnesses.

## Main declarations

- **Weighted operators & reflection (`Optimization`)**: `IsMetricNonexpansive`,
  `IsMetricFirmlyNonexpansive`, `reflectOp`, `sub_reflectOp`, `fixedPoints_reflectOp`,
  `isMetricNonexpansive_id_iff`, `isMetricFirmlyNonexpansive_id_iff`, `metricNorm_reflectOp_sub_sq`,
  `isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectOp`,
  `isMetricFirmlyNonexpansive_iff_add_sq_le`, `IsMetricFirmlyNonexpansive.isMetricNonexpansive`,
  `IsMetricNonexpansive.continuous`, `IsMetricNonexpansive.isClosed_fixedPoints`,
  `IsMetricFirmlyNonexpansive.isClosed_fixedPoints`,
  `isMetricFirmlyNonexpansive_precondResolvent`, `fixedPoints_precondResolvent`.
- **Halpern, reflected Halpern & Lieder's rate (`Optimization`)**: `halpernStep`, `halpernIter`,
  `reflectedHalpernIter`, `halpernIter_smul`, `reflectedHalpernIter_smul`,
  `metricNorm_halpernIter_sub_le`, `metricNorm_reflectedHalpernIter_sub_le`, `inner_le_reflectOp`,
  `inner_le_halpernIter`, `inner_le_reflectedHalpernIter`, `halpernLyapunov`,
  `halpernLyapunov_succ_le`, `halpernLyapunov_nonpos`,
  `metricNorm_halpernIter_sub_apply_le_of_mem_fixedPoints`, `metricNorm_halpernIter_sub_apply_le`,
  `metricNorm_reflectedHalpernIter_sub_apply_le_of_mem_fixedPoints`,
  `metricNorm_reflectedHalpernIter_sub_apply_le`.
- **Restarted reflected Halpern & witnesses (`Optimization`)**: `restartedReflectedHalpernAnchor`,
  `restartedReflectedHalpernIter`, `inner_le_restartedReflectedHalpernIter`,
  `div_metricNorm_le_restartedReflectedHalpernIter`,
  `metricNorm_restartedReflectedHalpernAnchor_sub_le`,
  `metricNorm_restartedReflectedHalpernIter_sub_le`,
  `metricInfDist_restartedReflectedHalpernAnchor_le`,
  `metricInfDist_restartedReflectedHalpernAnchor_ceil_le`,
  `exists_tendsto_restartedReflectedHalpern`, `exists_tendsto_restartedReflectedHalpern_ceil`,
  `exists_isMetricFirmlyNonexpansive_sharp_witness`,
  `exists_isMetricNonexpansive_not_firmly_lieder_sharp`.

## References

* Kay Barshad, Yair Censor, *Strong convergence, perturbation resilience and superiorization of
  Generalized Modular String-Averaging with infinitely many input operators*, arXiv:2603.14270
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Weighted Nonexpansive, Firmly Nonexpansive, and Reflection Operators -/

section ReflectionAlgebra
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The reflection operator $R_T(x) := 2 T(x) - x$ associated with $T : H \to H$. -/
def reflectOp (T : H → H) (x : H) : H := (2 : ℝ) • T x - x

theorem reflectOp_def (T : H → H) (x : H) : reflectOp T x = (2 : ℝ) • T x - x := rfl

@[simp, grind =] theorem reflectOp_apply (T : H → H) (x : H) :
    reflectOp T x = (2 : ℝ) • T x - x := rfl

/-- Residual doubling identity $x - R_T(x) = 2(x - T(x))$. -/
theorem sub_reflectOp (T : H → H) (x : H) : x - reflectOp T x = (2 : ℝ) • (x - T x) := by
  rw [reflectOp_apply, two_smul, two_smul]; abel

/-- Difference identity $R_T(x) - R_T(y) = 2(T(x) - T(y)) - (x - y)$. -/
theorem reflectOp_sub_reflectOp (T : H → H) (x y : H) :
    reflectOp T x - reflectOp T y = (2 : ℝ) • (T x - T y) - (x - y) := by
  rw [reflectOp_apply, reflectOp_apply, smul_sub]; abel

@[simp] theorem isFixedPt_reflectOp_iff {T : H → H} {x : H} :
    Function.IsFixedPt (reflectOp T) x ↔ Function.IsFixedPt T x := by
  rw [Function.IsFixedPt, Function.IsFixedPt, reflectOp_apply, sub_eq_iff_eq_add,
    ← two_smul ℝ x, smul_right_inj (by norm_num : (2 : ℝ) ≠ 0)]

/-- The reflection operator $R_T = 2 T - \mathrm{id}$ has the exact same fixed-point set as $T$. -/
@[simp] theorem fixedPoints_reflectOp (T : H → H) :
    Function.fixedPoints (reflectOp T) = Function.fixedPoints T := by
  ext x; exact isFixedPt_reflectOp_iff

/-- Scalar homogeneity transfers from $T$ to its reflection operator $R_T$. -/
theorem reflectOp_smul {T : H → H} {c : ℝ} (hT : ∀ x : H, T (c • x) = c • T x) (x : H) :
    reflectOp T (c • x) = c • reflectOp T x := by
  rw [reflectOp_apply, reflectOp_apply, hT x, smul_sub, smul_comm (2 : ℝ) c (T x)]

end ReflectionAlgebra

section MetricOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $S : H \to H$ is *$M$-nonexpansive* if
$\|S(x) - S(y)\|_M \le \|x - y\|_M$ for all $x, y \in H$. -/
def IsMetricNonexpansive (M : H →L[ℝ] H) (S : H → H) : Prop :=
  ∀ x y : H, metricNorm M (S x - S y) ≤ metricNorm M (x - y)

theorem isMetricNonexpansive_def (M : H →L[ℝ] H) (S : H → H) :
    IsMetricNonexpansive M S = (∀ x y : H, metricNorm M (S x - S y) ≤ metricNorm M (x - y)) := rfl

@[simp, grind =] theorem isMetricNonexpansive_iff {M : H →L[ℝ] H} {S : H → H} :
    IsMetricNonexpansive M S ↔ ∀ x y : H, metricNorm M (S x - S y) ≤ metricNorm M (x - y) :=
  Iff.rfl

/-- An operator $T : H \to H$ is *$M$-firmly nonexpansive* if
$\|T(x) - T(y)\|_M^2 \le \langle T(x) - T(y), M(x - y) \rangle$ for all $x, y \in H$. -/
def IsMetricFirmlyNonexpansive (M : H →L[ℝ] H) (T : H → H) : Prop :=
  ∀ x y : H, metricNorm M (T x - T y) ^ 2 ≤ ⟪T x - T y, M (x - y)⟫_ℝ

theorem isMetricFirmlyNonexpansive_def (M : H →L[ℝ] H) (T : H → H) :
    IsMetricFirmlyNonexpansive M T =
      (∀ x y : H, metricNorm M (T x - T y) ^ 2 ≤ ⟪T x - T y, M (x - y)⟫_ℝ) := rfl

@[simp, grind =] theorem isMetricFirmlyNonexpansive_iff {M : H →L[ℝ] H} {T : H → H} :
    IsMetricFirmlyNonexpansive M T ↔
      ∀ x y : H, metricNorm M (T x - T y) ^ 2 ≤ ⟪T x - T y, M (x - y)⟫_ℝ := Iff.rfl

/-- At $M = \mathrm{id}_H$, `metricNorm` coincides with the Hilbert norm. -/
@[simp, nolint simpNF]
theorem metricNorm_id (x : H) : metricNorm (ContinuousLinearMap.id ℝ H) x = ‖x‖ := by
  rw [metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]

/-- Weighted infimal distance to a singleton $\{y\}$ equals $\|x - y\|_M$. -/
@[simp] theorem metricInfDist_singleton (M : H →L[ℝ] H) (x y : H) :
    metricInfDist M x {y} = metricNorm M (x - y) := by
  rw [metricInfDist_def, image_singleton, image_singleton, csInf_singleton]

/-- At $M = \mathrm{id}_H$, $M$-nonexpansiveness coincides with $1$-Lipschitz continuity. -/
theorem isMetricNonexpansive_id_iff {S : H → H} :
    IsMetricNonexpansive (ContinuousLinearMap.id ℝ H) S ↔ LipschitzWith 1 S := by
  rw [isMetricNonexpansive_iff, lipschitzWith_iff_dist_le_mul]; simp [dist_eq_norm]

/-- At $M = \mathrm{id}_H$, $M$-firm nonexpansiveness coincides with `IsFirmlyNonexpansive`. -/
theorem isMetricFirmlyNonexpansive_id_iff {T : H → H} :
    IsMetricFirmlyNonexpansive (ContinuousLinearMap.id ℝ H) T ↔ IsFirmlyNonexpansive T := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff, isMetricFirmlyNonexpansive_iff]
  simp

/-- The identity map is $M$-nonexpansive for every continuous linear operator $M$. -/
theorem isMetricNonexpansive_fun_id (M : H →L[ℝ] H) : IsMetricNonexpansive M id := fun _ _ ↦ le_rfl

/-- Composition of $M$-nonexpansive maps is $M$-nonexpansive. -/
theorem IsMetricNonexpansive.comp {M : H →L[ℝ] H} {S₁ S₂ : H → H}
    (h₁ : IsMetricNonexpansive M S₁) (h₂ : IsMetricNonexpansive M S₂) :
    IsMetricNonexpansive M (S₁ ∘ S₂) := fun x y ↦ (h₁ (S₂ x) (S₂ y)).trans (h₂ x y)

/-- Weighted norm doubling identity $\|x - R_T(x)\|_M = 2\|x - T(x)\|_M$. -/
theorem metricNorm_sub_reflectOp (M : H →L[ℝ] H) (T : H → H) (x : H) :
    metricNorm M (x - reflectOp T x) = 2 * metricNorm M (x - T x) := by
  rw [sub_reflectOp, metricNorm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]

section WithMetricOperator
variable {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Exact squared $M$-norm expansion of $R_T(x) - R_T(y)$. -/
theorem metricNorm_reflectOp_sub_sq (hM : IsMetricOperator M lMin lMax) (T : H → H) (x y : H) :
    metricNorm M (reflectOp T x - reflectOp T y) ^ 2 =
      4 * metricNorm M (T x - T y) ^ 2 - 4 * ⟪T x - T y, M (x - y)⟫_ℝ +
        metricNorm M (x - y) ^ 2 := by
  rw [reflectOp_sub_reflectOp, metricNorm_sub_sq hM, metricNorm_smul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), real_inner_smul_left]; ring

/-- Exact reflection characterization: under a metric operator $M$, $T$ is $M$-firmly nonexpansive
if and only if its reflection $R_T = 2 T - \mathrm{id}$ is $M$-nonexpansive. -/
theorem isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectOp
    (hM : IsMetricOperator M lMin lMax) {T : H → H} :
    IsMetricFirmlyNonexpansive M T ↔ IsMetricNonexpansive M (reflectOp T) := by
  rw [isMetricFirmlyNonexpansive_iff, isMetricNonexpansive_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hsq : metricNorm M (reflectOp T x - reflectOp T y) ≤ metricNorm M (x - y) ↔
      metricNorm M (reflectOp T x - reflectOp T y) ^ 2 ≤ metricNorm M (x - y) ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (metricNorm_nonneg M _) h 2, fun h ↦ by
      have habs := sq_le_sq.mp h
      rwa [abs_of_nonneg (metricNorm_nonneg M _), abs_of_nonneg (metricNorm_nonneg M _)] at habs⟩
  rw [hsq, metricNorm_reflectOp_sub_sq hM]; constructor <;> intro h <;> linarith

/-- Quadratic-sum characterization of $M$-firm nonexpansiveness:
$\|T(x) - T(y)\|_M^2 + \|(x - T(x)) - (y - T(y))\|_M^2 \le \|x - y\|_M^2$. -/
theorem isMetricFirmlyNonexpansive_iff_add_sq_le
    (hM : IsMetricOperator M lMin lMax) {T : H → H} :
    IsMetricFirmlyNonexpansive M T ↔ ∀ x y : H,
      metricNorm M (T x - T y) ^ 2 + metricNorm M ((x - T x) - (y - T y)) ^ 2 ≤
        metricNorm M (x - y) ^ 2 := by
  rw [isMetricFirmlyNonexpansive_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hpol : metricNorm M ((x - T x) - (y - T y)) ^ 2 =
      metricNorm M (x - y) ^ 2 - 2 * ⟪T x - T y, M (x - y)⟫_ℝ + metricNorm M (T x - T y) ^ 2 := by
    rw [show (x - T x) - (y - T y) = (x - y) - (T x - T y) by abel,
      metricNorm_sub_sq hM, hM.inner_comm (T x - T y) (x - y)]
  rw [hpol]; constructor <;> intro h <;> linarith

/-- Every $M$-firmly nonexpansive operator is $M$-nonexpansive. -/
theorem IsMetricFirmlyNonexpansive.isMetricNonexpansive
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T) :
    IsMetricNonexpansive M T := fun x y ↦ by
  rcases (metricNorm_nonneg M (T x - T y)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact metricNorm_nonneg M (x - y)
  · have hcs : metricNorm M (T x - T y) ^ 2 ≤ metricNorm M (T x - T y) * metricNorm M (x - y) :=
      (hT x y).trans ((le_abs_self _).trans (abs_inner_metric_le hM (T x - T y) (x - y)))
    exact le_of_mul_le_mul_left (by nlinarith) hpos

/-- Ambient Lipschitz bound $\|S(x) - S(y)\| \le (\sqrt{l_{\max}} / \sqrt{l_{\min}})\|x - y\|$
for any $M$-nonexpansive operator $S$. -/
theorem IsMetricNonexpansive.norm_sub_le
    (hM : IsMetricOperator M lMin lMax) {S : H → H} (hS : IsMetricNonexpansive M S) (x y : H) :
    ‖S x - S y‖ ≤ (Real.sqrt lMax / Real.sqrt lMin) * ‖x - y‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (Real.sqrt_pos.mpr hM.pos_lower)]
  exact (sqrt_lower_mul_norm_le_metricNorm hM (S x - S y)).trans
    ((hS x y).trans (metricNorm_le_sqrt_upper_mul_norm hM (x - y)))

/-- Every $M$-nonexpansive operator is continuous in the ambient norm topology. -/
theorem IsMetricNonexpansive.continuous
    (hM : IsMetricOperator M lMin lMax) {S : H → H} (hS : IsMetricNonexpansive M S) :
    Continuous S := by
  rw [Metric.continuous_iff]
  intro y ε hε
  set C : ℝ := Real.sqrt lMax / Real.sqrt lMin + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  calc ‖S x - S y‖ ≤ (Real.sqrt lMax / Real.sqrt lMin) * ‖x - y‖ := hS.norm_sub_le hM x y
    _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- The fixed-point set of any $M$-nonexpansive operator is norm-closed (without completeness). -/
theorem IsMetricNonexpansive.isClosed_fixedPoints
    (hM : IsMetricOperator M lMin lMax) {S : H → H} (hS : IsMetricNonexpansive M S) :
    IsClosed (Function.fixedPoints S) := isClosed_eq (hS.continuous hM) continuous_id

/-- Every $M$-firmly nonexpansive operator is continuous in the ambient norm topology. -/
theorem IsMetricFirmlyNonexpansive.continuous
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T) :
    Continuous T := (hT.isMetricNonexpansive hM).continuous hM

/-- The fixed-point set of any $M$-firmly nonexpansive operator is norm-closed. -/
theorem IsMetricFirmlyNonexpansive.isClosed_fixedPoints
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T) :
    IsClosed (Function.fixedPoints T) := (hT.isMetricNonexpansive hM).isClosed_fixedPoints hM

end WithMetricOperator

section PrecondResolventBridge
variable [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ} {A : H → Set H} {σ : ℝ}

/-- On a complete real Hilbert space, the preconditioned resolvent $(M + \sigma A)^{-1} M$ of a
maximally monotone operator $A$ with $\sigma > 0$ is $M$-firmly nonexpansive. -/
theorem isMetricFirmlyNonexpansive_precondResolvent
    (hM : IsMetricOperator M lMin lMax) (hA : IsMaximalMonotone A) (hσ : 0 < σ) :
    IsMetricFirmlyNonexpansive M (precondResolvent M A σ) :=
  (isMetricFirmlyNonexpansive_iff_add_sq_le hM).mpr (hA.precondResolvent_firm_nonexpansive hM hσ)

/-- The fixed-point set of `precondResolvent M A σ` ($\sigma > 0$) equals `zeroSet A`. -/
theorem fixedPoints_precondResolvent
    (hM : IsMetricOperator M lMin lMax) (hA : IsMaximalMonotone A) (hσ : 0 < σ) :
    Function.fixedPoints (precondResolvent M A σ) = zeroSet A := by
  ext z; exact hA.precondResolvent_eq_self_iff hM hσ

end PrecondResolventBridge
end MetricOperators

/-! ### Halpern and Reflected Halpern Iterations & Lieder's Exact $O(1/(k + 1))$ Rate -/

section HalpernDefs
variable {H : Type*}

section ModuleDefs
variable [AddCommMonoid H] [Module ℝ H]

/-- Single step $\frac{k + 1}{k + 2} S(z) + \frac{1}{k + 2} z_0$ of Halpern's iteration. -/
noncomputable def halpernStep (S : H → H) (z₀ : H) (k : ℕ) (z : H) : H :=
  (((k : ℝ) + 1) / ((k : ℝ) + 2)) • S z + (1 / ((k : ℝ) + 2)) • z₀

theorem halpernStep_def (S : H → H) (z₀ : H) (k : ℕ) (z : H) :
    halpernStep S z₀ k z = (((k : ℝ) + 1) / ((k : ℝ) + 2)) • S z + (1 / ((k : ℝ) + 2)) • z₀ := rfl

@[simp, grind =] theorem halpernStep_apply (S : H → H) (z₀ : H) (k : ℕ) (z : H) :
    halpernStep S z₀ k z = (((k : ℝ) + 1) / ((k : ℝ) + 2)) • S z + (1 / ((k : ℝ) + 2)) • z₀ := rfl

/-- Halpern's anchored fixed-point sequence: $z_0$ at $0$ and
$z_{k + 1} = \frac{k + 1}{k + 2} S(z_k) + \frac{1}{k + 2} z_0$. -/
noncomputable def halpernIter (S : H → H) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => halpernStep S z₀ k (halpernIter S z₀ k)

theorem halpernIter_def (S : H → H) (z₀ : H) :
    ∀ k : ℕ, halpernIter S z₀ k =
      match k with | 0 => z₀ | m + 1 => halpernStep S z₀ m (halpernIter S z₀ m)
  | 0 => rfl | _ + 1 => rfl

@[simp, grind =] theorem halpernIter_zero (S : H → H) (z₀ : H) : halpernIter S z₀ 0 = z₀ := rfl

@[simp, grind =] theorem halpernIter_succ (S : H → H) (z₀ : H) (k : ℕ) :
    halpernIter S z₀ (k + 1) = halpernStep S z₀ k (halpernIter S z₀ k) := rfl

/-- Scalar homogeneity of a single Halpern step when $S$ commutes with $c \cdot$. -/
theorem halpernStep_smul {S : H → H} {c : ℝ} (hS : ∀ x : H, S (c • x) = c • S x)
    (z₀ : H) (k : ℕ) (z : H) :
    halpernStep S (c • z₀) k (c • z) = c • halpernStep S z₀ k z := by
  rw [halpernStep_apply, halpernStep_apply, hS z, smul_add,
    smul_comm (((k : ℝ) + 1) / ((k : ℝ) + 2)) c (S z), smul_comm (1 / ((k : ℝ) + 2)) c z₀]

/-- Scalar homogeneity of `halpernIter`: if $S(c x) = c S(x)$ for all $x$, then scaling the anchor
$z_0$ by $c$ scales every iterate by $c$. -/
theorem halpernIter_smul {S : H → H} {c : ℝ} (hS : ∀ x : H, S (c • x) = c • S x)
    (z₀ : H) (k : ℕ) : halpernIter S (c • z₀) k = c • halpernIter S z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [halpernIter_succ, halpernIter_succ, ih, halpernStep_smul hS]

end ModuleDefs

section ReflectedDefs
variable [AddCommGroup H] [Module ℝ H]

/-- The reflected Halpern sequence generated by $T$ from $z_0$, defined as Halpern's iteration
applied to $R_T(x) = 2 T(x) - x$. -/
noncomputable def reflectedHalpernIter (T : H → H) (z₀ : H) (k : ℕ) : H :=
  halpernIter (reflectOp T) z₀ k

theorem reflectedHalpernIter_def (T : H → H) (z₀ : H) (k : ℕ) :
    reflectedHalpernIter T z₀ k = halpernIter (reflectOp T) z₀ k := rfl

@[simp, grind =] theorem reflectedHalpernIter_zero (T : H → H) (z₀ : H) :
    reflectedHalpernIter T z₀ 0 = z₀ := rfl

@[simp, grind =] theorem reflectedHalpernIter_succ (T : H → H) (z₀ : H) (k : ℕ) :
    reflectedHalpernIter T z₀ (k + 1) =
      (((k : ℝ) + 1) / ((k : ℝ) + 2)) •
        ((2 : ℝ) • T (reflectedHalpernIter T z₀ k) - reflectedHalpernIter T z₀ k) +
        (1 / ((k : ℝ) + 2)) • z₀ := rfl

/-- Scalar homogeneity of `reflectedHalpernIter` when $T(c x) = c T(x)$ for all $x$. -/
theorem reflectedHalpernIter_smul {T : H → H} {c : ℝ} (hT : ∀ x : H, T (c • x) = c • T x)
    (z₀ : H) (k : ℕ) : reflectedHalpernIter T (c • z₀) k = c • reflectedHalpernIter T z₀ k :=
  halpernIter_smul (reflectOp_smul hT) z₀ k

end ReflectedDefs
end HalpernDefs

section HalpernTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma halpern_weights_add (k : ℕ) :
    ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 2) = 1 := by
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hk2]; ring

/-- If $w \in H$ satisfies $\langle x, M w \rangle \le \langle T(x), M w \rangle$ for all $x \in H$,
then the same lower bound holds for $R_T(x) = 2 T(x) - x$. -/
theorem inner_le_reflectOp {M : H →L[ℝ] H} {T : H → H} {w : H}
    (hT : ∀ x : H, ⟪x, M w⟫_ℝ ≤ ⟪T x, M w⟫_ℝ) (x : H) :
    ⟪x, M w⟫_ℝ ≤ ⟪reflectOp T x, M w⟫_ℝ := by
  rw [reflectOp_apply, inner_sub_left, real_inner_smul_left]; linarith [hT x]

/-- Inner-product lower-bound preservation for `halpernIter`: if
$\langle x, M w \rangle \le \langle S(x), M w \rangle$ for all $x \in H$, then
$\langle z_0, M w \rangle \le \langle z_k, M w \rangle$ for all $k \in \mathbb{N}$. -/
theorem inner_le_halpernIter {M : H →L[ℝ] H} {S : H → H} {w : H}
    (hS : ∀ x : H, ⟪x, M w⟫_ℝ ≤ ⟪S x, M w⟫_ℝ) (z₀ : H) (k : ℕ) :
    ⟪z₀, M w⟫_ℝ ≤ ⟪halpernIter S z₀ k, M w⟫_ℝ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [halpernIter_succ, halpernStep_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    have hmul := mul_le_mul_of_nonneg_left (ih.trans (hS (halpernIter S z₀ k)))
      (by positivity : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2))
    have hsum : (((k : ℝ) + 1) / ((k : ℝ) + 2)) * ⟪z₀, M w⟫_ℝ +
        (1 / ((k : ℝ) + 2)) * ⟪z₀, M w⟫_ℝ = ⟪z₀, M w⟫_ℝ := by
      rw [← add_mul, halpern_weights_add k, one_mul]
    linarith

/-- Inner-product lower-bound preservation for `reflectedHalpernIter`. -/
theorem inner_le_reflectedHalpernIter {M : H →L[ℝ] H} {T : H → H} {w : H}
    (hT : ∀ x : H, ⟪x, M w⟫_ℝ ≤ ⟪T x, M w⟫_ℝ) (z₀ : H) (k : ℕ) :
    ⟪z₀, M w⟫_ℝ ≤ ⟪reflectedHalpernIter T z₀ k, M w⟫_ℝ :=
  inner_le_halpernIter (inner_le_reflectOp hT) z₀ k

/-- Lieder's Lyapunov sequence for Halpern's iteration:
$L_k := k(k + 1)\|z_k - S(z_k)\|_M^2 + 2(k + 1)\langle z_k - z_0, M(z_k - S(z_k)) \rangle$. -/
noncomputable def halpernLyapunov (M : H →L[ℝ] H) (S : H → H) (z₀ : H) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + 1) * metricNorm M (halpernIter S z₀ k - S (halpernIter S z₀ k)) ^ 2 +
    2 * ((k : ℝ) + 1) *
      ⟪halpernIter S z₀ k - z₀, M (halpernIter S z₀ k - S (halpernIter S z₀ k))⟫_ℝ

theorem halpernLyapunov_def (M : H →L[ℝ] H) (S : H → H) (z₀ : H) (k : ℕ) :
    halpernLyapunov M S z₀ k =
      (k : ℝ) * ((k : ℝ) + 1) * metricNorm M (halpernIter S z₀ k - S (halpernIter S z₀ k)) ^ 2 +
        2 * ((k : ℝ) + 1) *
          ⟪halpernIter S z₀ k - z₀, M (halpernIter S z₀ k - S (halpernIter S z₀ k))⟫_ℝ := rfl

@[simp, grind =] theorem halpernLyapunov_zero (M : H →L[ℝ] H) (S : H → H) (z₀ : H) :
    halpernLyapunov M S z₀ 0 = 0 := by simp [halpernLyapunov_def]

section WithMetricOperator
variable {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Anchor-ball fixed-point bound for `halpernIter`: for every $z^\star \in \mathrm{Fix}(S)$ and
$k \in \mathbb{N}$, $\|z_k - z^\star\|_M \le \|z_0 - z^\star\|_M$. -/
theorem metricNorm_halpernIter_sub_le (hM : IsMetricOperator M lMin lMax) {S : H → H}
    (hS : IsMetricNonexpansive M S) (z₀ : H) {zStar : H} (hzStar : zStar ∈ Function.fixedPoints S)
    (k : ℕ) : metricNorm M (halpernIter S z₀ k - zStar) ≤ metricNorm M (z₀ - zStar) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    set α : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2); set β : ℝ := 1 / ((k : ℝ) + 2)
    have hα : 0 ≤ α := by positivity
    have hβ : 0 ≤ β := by positivity
    have hαβ : α + β = 1 := halpern_weights_add k
    have hsplit : halpernIter S z₀ (k + 1) - zStar =
        α • (S (halpernIter S z₀ k) - S zStar) + β • (z₀ - zStar) := by
      rw [halpernIter_succ, halpernStep_apply, Function.mem_fixedPoints_iff.mp hzStar,
        smul_sub, smul_sub]
      conv_lhs => rw [show zStar = α • zStar + β • zStar by rw [← add_smul, hαβ, one_smul]]
      abel
    calc metricNorm M (halpernIter S z₀ (k + 1) - zStar)
        ≤ metricNorm M (α • (S (halpernIter S z₀ k) - S zStar)) +
            metricNorm M (β • (z₀ - zStar)) := hsplit ▸ metricNorm_add_le hM _ _
      _ = α * metricNorm M (S (halpernIter S z₀ k) - S zStar) + β * metricNorm M (z₀ - zStar) := by
          rw [metricNorm_smul, metricNorm_smul, abs_of_nonneg hα, abs_of_nonneg hβ]
      _ ≤ α * metricNorm M (halpernIter S z₀ k - zStar) + β * metricNorm M (z₀ - zStar) := by
          gcongr; exact hS _ _
      _ ≤ α * metricNorm M (z₀ - zStar) + β * metricNorm M (z₀ - zStar) := by gcongr
      _ = metricNorm M (z₀ - zStar) := by rw [← add_mul, hαβ, one_mul]

/-- Anchor-ball fixed-point bound for `reflectedHalpernIter` on an $M$-firmly nonexpansive
operator $T$. -/
theorem metricNorm_reflectedHalpernIter_sub_le (hM : IsMetricOperator M lMin lMax) {T : H → H}
    (hT : IsMetricFirmlyNonexpansive M T) (z₀ : H) {zStar : H}
    (hzStar : zStar ∈ Function.fixedPoints T) (k : ℕ) :
    metricNorm M (reflectedHalpernIter T z₀ k - zStar) ≤ metricNorm M (z₀ - zStar) :=
  metricNorm_halpernIter_sub_le hM
    ((isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectOp hM).mp hT) z₀
    (by rwa [fixedPoints_reflectOp]) k

private lemma halpern_succ_sub_anchor (S : H → H) (z₀ : H) (k : ℕ) :
    ((k : ℝ) + 2) • (halpernIter S z₀ (k + 1) - z₀) =
      ((k : ℝ) + 1) •
        (halpernIter S z₀ k - z₀ - (halpernIter S z₀ k - S (halpernIter S z₀ k))) := by
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  rw [halpernIter_succ, halpernStep_apply, smul_sub, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ hk2, mul_one_div_cancel hk2, one_smul,
    show halpernIter S z₀ k - z₀ - (halpernIter S z₀ k - S (halpernIter S z₀ k)) =
      S (halpernIter S z₀ k) - z₀ by abel,
    smul_sub, show ((k : ℝ) + 2) • z₀ = ((k : ℝ) + 1) • z₀ + z₀ by
      rw [show (k : ℝ) + 2 = ((k : ℝ) + 1) + 1 by ring, add_smul, one_smul]]
  abel

private lemma halpern_apply_eq_succ_add (S : H → H) (z₀ : H) (k : ℕ) :
    S (halpernIter S z₀ k) =
      halpernIter S z₀ (k + 1) + (1 / ((k : ℝ) + 1)) • (halpernIter S z₀ (k + 1) - z₀) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h1 := congrArg (fun v : H ↦ (1 / ((k : ℝ) + 1)) • v) (halpern_succ_sub_anchor S z₀ k)
  simp only [smul_smul] at h1
  rw [one_div_mul_cancel hk1, one_smul,
    show (1 / ((k : ℝ) + 1)) * ((k : ℝ) + 2) = 1 + 1 / ((k : ℝ) + 1) by field_simp [hk1]; ring,
    add_smul, one_smul, show halpernIter S z₀ k - z₀ -
      (halpernIter S z₀ k - S (halpernIter S z₀ k)) = S (halpernIter S z₀ k) - z₀ by abel] at h1
  calc S (halpernIter S z₀ k) = (S (halpernIter S z₀ k) - z₀) + z₀ := by abel
    _ = halpernIter S z₀ (k + 1) + (1 / ((k : ℝ) + 1)) • (halpernIter S z₀ (k + 1) - z₀) := by
        rw [← h1]; abel

/-- Lieder's Lyapunov monotonicity: for any $M$-nonexpansive operator $S$,
$L_{k + 1} \le L_k$ for all $k \in \mathbb{N}$. -/
theorem halpernLyapunov_succ_le (hM : IsMetricOperator M lMin lMax) {S : H → H}
    (hS : IsMetricNonexpansive M S) (z₀ : H) (k : ℕ) :
    halpernLyapunov M S z₀ (k + 1) ≤ halpernLyapunov M S z₀ k := by
  set z := halpernIter S z₀; set d : ℕ → H := fun j ↦ z j - S (z j)
  set u : H := (1 / ((k : ℝ) + 1)) • (z (k + 1) - z₀)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hstep_z : z (k + 1) - z k = -(d k + u) := by
    have ha := halpern_apply_eq_succ_add S z₀ k; dsimp only [z, d, u] at ha ⊢
    calc z (k + 1) - z k = (S (z k) - u) - z k := by rw [ha]; abel
      _ = -((z k - S (z k)) + u) := by abel
  have hstep_S : S (z (k + 1)) - S (z k) = -(d (k + 1) + u) := by
    have ha := halpern_apply_eq_succ_add S z₀ k; dsimp only [z, d, u] at ha ⊢; rw [ha]; abel
  have hne_sq : metricNorm M (d (k + 1) + u) ^ 2 ≤ metricNorm M (d k + u) ^ 2 := by
    have h := pow_le_pow_left₀ (metricNorm_nonneg M _) (hS (z (k + 1)) (z k)) 2
    rwa [hstep_S, hstep_z, metricNorm_neg, metricNorm_neg] at h
  rw [metricNorm_add_sq hM, metricNorm_add_sq hM] at hne_sq
  have hcore : metricNorm M (d (k + 1)) ^ 2 + 2 * ⟪d (k + 1), M u⟫_ℝ ≤
      metricNorm M (d k) ^ 2 + 2 * ⟪d k, M u⟫_ℝ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcore (mul_pos hk1 hk2).le
  have hlhs : (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
      (metricNorm M (d (k + 1)) ^ 2 + 2 * ⟪d (k + 1), M u⟫_ℝ) =
      halpernLyapunov M S z₀ (k + 1) := by
    dsimp only [halpernLyapunov, z, d, u]
    rw [map_smul, real_inner_smul_right, hM.inner_comm (z (k + 1) - z₀), Nat.cast_add, Nat.cast_one]
    field_simp [hk1.ne']; ring
  have hu_k2 : ((k : ℝ) + 2) • u = z k - z₀ - d k := by
    dsimp only [u, z, d]
    rw [smul_comm ((k : ℝ) + 2) (1 / ((k : ℝ) + 1)), halpern_succ_sub_anchor, smul_smul,
      one_div_mul_cancel hk1.ne', one_smul]
  have hrhs : (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
      (metricNorm M (d k) ^ 2 + 2 * ⟪d k, M u⟫_ℝ) = halpernLyapunov M S z₀ k := by
    have hin : ((k : ℝ) + 2) * ⟪d k, M u⟫_ℝ = ⟪z k - z₀, M (d k)⟫_ℝ - metricNorm M (d k) ^ 2 := by
      rw [← real_inner_smul_right, ← map_smul, hu_k2, map_sub, inner_sub_right,
        ← metricNorm_sq hM (d k), hM.inner_comm (z k - z₀) (d k)]
    have hsplit : (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        (metricNorm M (d k) ^ 2 + 2 * ⟪d k, M u⟫_ℝ) =
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * metricNorm M (d k) ^ 2 +
          2 * ((k : ℝ) + 1) * (((k : ℝ) + 2) * ⟪d k, M u⟫_ℝ) := by ring
    rw [hsplit, hin]; dsimp only [halpernLyapunov, z, d]; ring
  linarith

/-- Lieder's Lyapunov sequence is antitone on $\mathbb{N}$. -/
theorem antitone_halpernLyapunov (hM : IsMetricOperator M lMin lMax) {S : H → H}
    (hS : IsMetricNonexpansive M S) (z₀ : H) : Antitone (halpernLyapunov M S z₀) :=
  antitone_nat_of_succ_le (halpernLyapunov_succ_le hM hS z₀)

/-- Nonpositivity of Lieder's Lyapunov sequence: $L_k \le 0$ for all $k \in \mathbb{N}$. -/
theorem halpernLyapunov_nonpos (hM : IsMetricOperator M lMin lMax) {S : H → H}
    (hS : IsMetricNonexpansive M S) (z₀ : H) (k : ℕ) : halpernLyapunov M S z₀ k ≤ 0 :=
  (antitone_halpernLyapunov hM hS z₀ (Nat.zero_le k)).trans_eq (halpernLyapunov_zero M S z₀)

/-- Lieder's exact pointwise fixed-point residual bound: for every $z^\star \in \mathrm{Fix}(S)$
and every $k \in \mathbb{N}$, $\|z_k - S(z_k)\|_M \le 2\|z_0 - z^\star\|_M / (k + 1)$. -/
theorem metricNorm_halpernIter_sub_apply_le_of_mem_fixedPoints
    (hM : IsMetricOperator M lMin lMax) {S : H → H} (hS : IsMetricNonexpansive M S)
    (z₀ : H) {zStar : H} (hzStar : zStar ∈ Function.fixedPoints S) (k : ℕ) :
    metricNorm M (halpernIter S z₀ k - S (halpernIter S z₀ k)) ≤
      2 * metricNorm M (z₀ - zStar) / ((k : ℝ) + 1) := by
  set z_k := halpernIter S z₀ k; set d_k := z_k - S z_k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfix_sq : metricNorm M d_k ^ 2 - 2 * ⟪z_k - zStar, M d_k⟫_ℝ ≤ 0 := by
    have h1 := pow_le_pow_left₀ (metricNorm_nonneg M _) (hS z_k zStar) 2
    rw [Function.mem_fixedPoints_iff.mp hzStar,
      show S z_k - zStar = (z_k - zStar) - d_k by dsimp only [d_k]; abel,
      metricNorm_sub_sq hM] at h1; linarith
  have hLyap := halpernLyapunov_nonpos hM hS z₀ k; rw [halpernLyapunov_def] at hLyap
  change (k : ℝ) * ((k : ℝ) + 1) * metricNorm M d_k ^ 2 +
    2 * ((k : ℝ) + 1) * ⟪z_k - z₀, M d_k⟫_ℝ ≤ 0 at hLyap
  have hcomb : ((k : ℝ) + 1) ^ 2 * metricNorm M d_k ^ 2 ≤
      2 * ((k : ℝ) + 1) * ⟪z₀ - zStar, M d_k⟫_ℝ := by
    have hmul := mul_nonpos_of_nonneg_of_nonpos hk1.le hfix_sq
    have hin : ⟪z_k - z₀, M d_k⟫_ℝ - ⟪z_k - zStar, M d_k⟫_ℝ = -⟪z₀ - zStar, M d_k⟫_ℝ := by
      rw [← inner_sub_left, show (z_k - z₀) - (z_k - zStar) = -(z₀ - zStar) by abel, inner_neg_left]
    nlinarith
  have hdiv : ((k : ℝ) + 1) * metricNorm M d_k ^ 2 ≤
      2 * metricNorm M (z₀ - zStar) * metricNorm M d_k := by
    have h1 : ((k : ℝ) + 1) * metricNorm M d_k ^ 2 ≤ 2 * ⟪z₀ - zStar, M d_k⟫_ℝ :=
      le_of_mul_le_mul_left (by linarith) hk1
    linarith [(le_abs_self _).trans (abs_inner_metric_le hM (z₀ - zStar) d_k)]
  rw [le_div_iff₀ hk1]
  rcases (metricNorm_nonneg M d_k).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact mul_nonneg (by positivity) (metricNorm_nonneg M _)
  · exact le_of_mul_le_mul_right (by linarith) hpos

/-- Lieder's exact infimal-distance fixed-point residual bound: when $\mathrm{Fix}(S)$ is nonempty,
$\|z_k - S(z_k)\|_M \le 2\,\mathrm{dist}_M(z_0, \mathrm{Fix}(S)) / (k + 1)$ for all $k$. -/
theorem metricNorm_halpernIter_sub_apply_le
    (hM : IsMetricOperator M lMin lMax) {S : H → H} (hS : IsMetricNonexpansive M S)
    (hFix : (Function.fixedPoints S).Nonempty) (z₀ : H) (k : ℕ) :
    metricNorm M (halpernIter S z₀ k - S (halpernIter S z₀ k)) ≤
      2 * metricInfDist M z₀ (Function.fixedPoints S) / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hinf : (((k : ℝ) + 1) / 2) *
      metricNorm M (halpernIter S z₀ k - S (halpernIter S z₀ k)) ≤
      metricInfDist M z₀ (Function.fixedPoints S) :=
    le_metricInfDist M hFix fun zStar hzStar ↦ by
      linarith [(le_div_iff₀ hk1).mp
        (metricNorm_halpernIter_sub_apply_le_of_mem_fixedPoints hM hS z₀ hzStar k)]
  rw [le_div_iff₀ hk1]; linarith

/-- Pointwise reflected Halpern residual bound: for an $M$-firmly nonexpansive operator $T$ and
$z^\star \in \mathrm{Fix}(T)$, $\|y_k - T(y_k)\|_M \le \|z_0 - z^\star\|_M / (k + 1)$. -/
theorem metricNorm_reflectedHalpernIter_sub_apply_le_of_mem_fixedPoints
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (z₀ : H) {zStar : H} (hzStar : zStar ∈ Function.fixedPoints T) (k : ℕ) :
    metricNorm M (reflectedHalpernIter T z₀ k - T (reflectedHalpernIter T z₀ k)) ≤
      metricNorm M (z₀ - zStar) / ((k : ℝ) + 1) := by
  have hR := metricNorm_halpernIter_sub_apply_le_of_mem_fixedPoints hM
    ((isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectOp hM).mp hT) z₀
    (by rwa [fixedPoints_reflectOp]) k
  rw [← reflectedHalpernIter_def, metricNorm_sub_reflectOp, mul_div_assoc] at hR; linarith

/-- Infimal-distance reflected Halpern residual bound: for an $M$-firmly nonexpansive operator $T$
with $\mathrm{Fix}(T) \neq \emptyset$,
$\|y_k - T(y_k)\|_M \le \mathrm{dist}_M(z_0, \mathrm{Fix}(T)) / (k + 1)$. -/
theorem metricNorm_reflectedHalpernIter_sub_apply_le
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty) (z₀ : H) (k : ℕ) :
    metricNorm M (reflectedHalpernIter T z₀ k - T (reflectedHalpernIter T z₀ k)) ≤
      metricInfDist M z₀ (Function.fixedPoints T) / ((k : ℝ) + 1) := by
  have hFixR : (Function.fixedPoints (reflectOp T)).Nonempty := by rwa [fixedPoints_reflectOp]
  have hR := metricNorm_halpernIter_sub_apply_le hM
    ((isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectOp hM).mp hT) hFixR z₀ k
  rw [← reflectedHalpernIter_def, metricNorm_sub_reflectOp, fixedPoints_reflectOp,
    mul_div_assoc] at hR; linarith

end WithMetricOperator
end HalpernTheory

/-! ### Restarted Reflected Halpern Iteration & Linear Convergence Under Global Metric Sharpness -/

section RestartedDefs
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Outer anchor sequence $(z_{n, 0})_{n \ge 0}$ of the restarted reflected Halpern method with
restart schedule $t : \mathbb{N} \to \mathbb{N}$: $z_{0, 0} = z_0$ and
$z_{n + 1, 0} = T(z_{n, t_n})$. -/
noncomputable def restartedReflectedHalpernAnchor (T : H → H) (t : ℕ → ℕ) (z₀ : H) : ℕ → H
  | 0 => z₀
  | n + 1 => T (reflectedHalpernIter T (restartedReflectedHalpernAnchor T t z₀ n) (t n))

theorem restartedReflectedHalpernAnchor_def (T : H → H) (t : ℕ → ℕ) (z₀ : H) :
    ∀ n : ℕ, restartedReflectedHalpernAnchor T t z₀ n =
      match n with
      | 0 => z₀
      | m + 1 => T (reflectedHalpernIter T (restartedReflectedHalpernAnchor T t z₀ m) (t m))
  | 0 => rfl | _ + 1 => rfl

@[simp, grind =] theorem restartedReflectedHalpernAnchor_zero (T : H → H) (t : ℕ → ℕ) (z₀ : H) :
    restartedReflectedHalpernAnchor T t z₀ 0 = z₀ := rfl

@[simp, grind =] theorem restartedReflectedHalpernAnchor_succ
    (T : H → H) (t : ℕ → ℕ) (z₀ : H) (n : ℕ) :
    restartedReflectedHalpernAnchor T t z₀ (n + 1) =
      T (reflectedHalpernIter T (restartedReflectedHalpernAnchor T t z₀ n) (t n)) := rfl

/-- Double-indexed iterate $z_{n, s}$ at outer epoch $n$ and inner step $s$ of the restarted
reflected Halpern iteration. -/
noncomputable def restartedReflectedHalpernIter (T : H → H) (t : ℕ → ℕ) (z₀ : H) (n s : ℕ) : H :=
  reflectedHalpernIter T (restartedReflectedHalpernAnchor T t z₀ n) s

theorem restartedReflectedHalpernIter_def (T : H → H) (t : ℕ → ℕ) (z₀ : H) (n s : ℕ) :
    restartedReflectedHalpernIter T t z₀ n s =
      reflectedHalpernIter T (restartedReflectedHalpernAnchor T t z₀ n) s := rfl

@[simp, grind =] theorem restartedReflectedHalpernIter_zero_right
    (T : H → H) (t : ℕ → ℕ) (z₀ : H) (n : ℕ) :
    restartedReflectedHalpernIter T t z₀ n 0 = restartedReflectedHalpernAnchor T t z₀ n := rfl

@[simp, grind =] theorem restartedReflectedHalpernIter_zero_left
    (T : H → H) (t : ℕ → ℕ) (z₀ : H) (s : ℕ) :
    restartedReflectedHalpernIter T t z₀ 0 s = reflectedHalpernIter T z₀ s := rfl

/-- Scalar homogeneity of `restartedReflectedHalpernAnchor` when $T(c x) = c T(x)$ for all $x$. -/
theorem restartedReflectedHalpernAnchor_smul {T : H → H} {c : ℝ}
    (hT : ∀ x : H, T (c • x) = c • T x) (t : ℕ → ℕ) (z₀ : H) (n : ℕ) :
    restartedReflectedHalpernAnchor T t (c • z₀) n =
      c • restartedReflectedHalpernAnchor T t z₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [restartedReflectedHalpernAnchor_succ, restartedReflectedHalpernAnchor_succ, ih,
      reflectedHalpernIter_smul hT, hT]

/-- Scalar homogeneity of `restartedReflectedHalpernIter` when $T(c x) = c T(x)$ for all $x$. -/
theorem restartedReflectedHalpernIter_smul {T : H → H} {c : ℝ}
    (hT : ∀ x : H, T (c • x) = c • T x) (t : ℕ → ℕ) (z₀ : H) (n s : ℕ) :
    restartedReflectedHalpernIter T t (c • z₀) n s =
      c • restartedReflectedHalpernIter T t z₀ n s := by
  rw [restartedReflectedHalpernIter_def, restartedReflectedHalpernIter_def,
    restartedReflectedHalpernAnchor_smul hT, reflectedHalpernIter_smul hT]

end RestartedDefs

section RestartedTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner-product monotonicity across outer anchors for any restart schedule
$t : \mathbb{N} \to \mathbb{N}$. -/
theorem inner_le_restartedReflectedHalpernAnchor {M : H →L[ℝ] H} {T : H → H} {w : H}
    (hT : ∀ x : H, ⟪x, M w⟫_ℝ ≤ ⟪T x, M w⟫_ℝ) (t : ℕ → ℕ) (z₀ : H) (n : ℕ) :
    ⟪z₀, M w⟫_ℝ ≤ ⟪restartedReflectedHalpernAnchor T t z₀ n, M w⟫_ℝ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [restartedReflectedHalpernAnchor_succ]
    exact ih.trans ((inner_le_reflectedHalpernIter hT _ (t n)).trans (hT _))

/-- Inner-product monotonicity across all epochs $n$ and inner steps $s$ of the restarted reflected
Halpern iteration, for any restart schedule $t : \mathbb{N} \to \mathbb{N}$. -/
theorem inner_le_restartedReflectedHalpernIter {M : H →L[ℝ] H} {T : H → H} {w : H}
    (hT : ∀ x : H, ⟪x, M w⟫_ℝ ≤ ⟪T x, M w⟫_ℝ) (t : ℕ → ℕ) (z₀ : H) (n s : ℕ) :
    ⟪z₀, M w⟫_ℝ ≤ ⟪restartedReflectedHalpernIter T t z₀ n s, M w⟫_ℝ :=
  (inner_le_restartedReflectedHalpernAnchor hT t z₀ n).trans
    (inner_le_reflectedHalpernIter hT (restartedReflectedHalpernAnchor T t z₀ n) s)

section WithMetricOperator
variable {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Weighted-norm lower bound across restarts via Cauchy–Schwarz: if $\|w\|_M > 0$ and
$\langle x, M w \rangle \le \langle T(x), M w \rangle$ for all $x \in H$, then
$\langle z_0, M w \rangle / \|w\|_M \le \|z_{n, s}\|_M$ for all $n, s \in \mathbb{N}$. -/
theorem div_metricNorm_le_restartedReflectedHalpernIter (hM : IsMetricOperator M lMin lMax)
    {T : H → H} {w : H} (hw : 0 < metricNorm M w)
    (hT : ∀ x : H, ⟪x, M w⟫_ℝ ≤ ⟪T x, M w⟫_ℝ) (t : ℕ → ℕ) (z₀ : H) (n s : ℕ) :
    ⟪z₀, M w⟫_ℝ / metricNorm M w ≤ metricNorm M (restartedReflectedHalpernIter T t z₀ n s) := by
  rw [div_le_iff₀ hw]
  exact (inner_le_restartedReflectedHalpernIter hT t z₀ n s).trans
    ((le_abs_self _).trans (abs_inner_metric_le hM _ w))

/-- Inner-step fixed-point Fejér bound across restarts: for any $z^\star \in \mathrm{Fix}(T)$,
$\|z_{n, s} - z^\star\|_M \le \|z_{n, 0} - z^\star\|_M$. -/
theorem metricNorm_restartedReflectedHalpernIter_sub_le (hM : IsMetricOperator M lMin lMax)
    {T : H → H} (hT : IsMetricFirmlyNonexpansive M T) (t : ℕ → ℕ) (z₀ : H)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints T) (n s : ℕ) :
    metricNorm M (restartedReflectedHalpernIter T t z₀ n s - zStar) ≤
      metricNorm M (restartedReflectedHalpernAnchor T t z₀ n - zStar) :=
  metricNorm_reflectedHalpernIter_sub_le hM hT (restartedReflectedHalpernAnchor T t z₀ n) hzStar s

/-- Outer-epoch fixed-point Fejér antitonicity: for any $z^\star \in \mathrm{Fix}(T)$,
$n \mapsto \|z_{n, 0} - z^\star\|_M$ is antitone. -/
theorem antitone_metricNorm_restartedReflectedHalpernAnchor_sub
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (t : ℕ → ℕ) (z₀ : H) {zStar : H} (hzStar : zStar ∈ Function.fixedPoints T) :
    Antitone (fun n ↦ metricNorm M (restartedReflectedHalpernAnchor T t z₀ n - zStar)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [restartedReflectedHalpernAnchor_succ]
    have h1 := (hT.isMetricNonexpansive hM)
      (reflectedHalpernIter T (restartedReflectedHalpernAnchor T t z₀ n) (t n)) zStar
    rw [Function.mem_fixedPoints_iff.mp hzStar] at h1
    exact h1.trans (metricNorm_reflectedHalpernIter_sub_le hM hT _ hzStar (t n))

/-- Outer-epoch fixed-point Fejér bound across restarts: for all $m \ge n$,
$\|z_{m, 0} - z^\star\|_M \le \|z_{n, 0} - z^\star\|_M$. -/
theorem metricNorm_restartedReflectedHalpernAnchor_sub_le
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (t : ℕ → ℕ) (z₀ : H) {zStar : H} (hzStar : zStar ∈ Function.fixedPoints T)
    {n m : ℕ} (hnm : n ≤ m) :
    metricNorm M (restartedReflectedHalpernAnchor T t z₀ m - zStar) ≤
      metricNorm M (restartedReflectedHalpernAnchor T t z₀ n - zStar) :=
  antitone_metricNorm_restartedReflectedHalpernAnchor_sub hM hT t z₀ hzStar hnm

/-- One-epoch $\mathrm{e}^{-1}$ contraction of $\mathrm{dist}_M(z_{n, 0}, \mathrm{Fix}(T))$ under
global metric sharpness and $\mathrm{e} / \gamma \le t_n + 1$. -/
theorem metricInfDist_restartedReflectedHalpernAnchor_succ_le
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (hSharp : ∀ z : H, γ * metricInfDist M z (Function.fixedPoints T) ≤ metricNorm M (z - T z))
    {t : ℕ → ℕ} (ht : ∀ n : ℕ, Real.exp 1 / γ ≤ (t n : ℝ) + 1) (z₀ : H) (n : ℕ) :
    metricInfDist M (restartedReflectedHalpernAnchor T t z₀ (n + 1)) (Function.fixedPoints T) ≤
      Real.exp (-1) *
        metricInfDist M (restartedReflectedHalpernAnchor T t z₀ n) (Function.fixedPoints T) := by
  set a_n := restartedReflectedHalpernAnchor T t z₀ n
  set y_n := reflectedHalpernIter T a_n (t n)
  have hdist_T : metricInfDist M (T y_n) (Function.fixedPoints T) ≤
      metricInfDist M y_n (Function.fixedPoints T) :=
    le_metricInfDist M hFix fun zStar hzStar ↦ by
      have h := (hT.isMetricNonexpansive hM) y_n zStar
      rw [Function.mem_fixedPoints_iff.mp hzStar] at h
      exact (metricInfDist_le_metricNorm M hzStar).trans h
  have hchain : γ * metricInfDist M (T y_n) (Function.fixedPoints T) ≤
      metricInfDist M a_n (Function.fixedPoints T) / ((t n : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_left hdist_T hγ.le).trans
      ((hSharp y_n).trans (metricNorm_reflectedHalpernIter_sub_apply_le hM hT hFix a_n (t n)))
  have htn_pos : (0 : ℝ) < (t n : ℝ) + 1 := by positivity
  have hγtn : Real.exp 1 ≤ γ * ((t n : ℝ) + 1) := (div_le_iff₀' hγ).mp (ht n)
  rw [restartedReflectedHalpernAnchor_succ, Real.exp_neg, inv_mul_eq_div]
  refine (?_ : metricInfDist M (T y_n) (Function.fixedPoints T) ≤
      metricInfDist M a_n (Function.fixedPoints T) / (γ * ((t n : ℝ) + 1))).trans
    (div_le_div_of_nonneg_left (metricInfDist_nonneg M a_n _) (Real.exp_pos 1) hγtn)
  rw [le_div_iff₀ (mul_pos hγ htn_pos)]
  linarith [(le_div_iff₀ htn_pos).mp hchain]

/-- Outer distance linear convergence rate (without requiring completeness of $H$):
$\mathrm{dist}_M(z_{n, 0}, \mathrm{Fix}(T)) \le
\mathrm{e}^{-n}\,\mathrm{dist}_M(z_0, \mathrm{Fix}(T))$. -/
theorem metricInfDist_restartedReflectedHalpernAnchor_le
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (hSharp : ∀ z : H, γ * metricInfDist M z (Function.fixedPoints T) ≤ metricNorm M (z - T z))
    {t : ℕ → ℕ} (ht : ∀ n : ℕ, Real.exp 1 / γ ≤ (t n : ℝ) + 1) (z₀ : H) (n : ℕ) :
    metricInfDist M (restartedReflectedHalpernAnchor T t z₀ n) (Function.fixedPoints T) ≤
      Real.exp (-(n : ℝ)) * metricInfDist M z₀ (Function.fixedPoints T) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc metricInfDist M (restartedReflectedHalpernAnchor T t z₀ (n + 1)) (Function.fixedPoints T)
        ≤ Real.exp (-1) *
            metricInfDist M (restartedReflectedHalpernAnchor T t z₀ n) (Function.fixedPoints T) :=
          metricInfDist_restartedReflectedHalpernAnchor_succ_le hM hT hFix hγ hSharp ht z₀ n
      _ ≤ Real.exp (-1) * (Real.exp (-(n : ℝ)) * metricInfDist M z₀ (Function.fixedPoints T)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = Real.exp (-((n + 1 : ℕ) : ℝ)) * metricInfDist M z₀ (Function.fixedPoints T) := by
          rw [← mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one]; ring_nf

/-- Outer distance linear convergence rate for the constant schedule
$t_n \equiv \lceil \mathrm{e} / \gamma \rceil$. -/
theorem metricInfDist_restartedReflectedHalpernAnchor_ceil_le
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (hSharp : ∀ z : H, γ * metricInfDist M z (Function.fixedPoints T) ≤ metricNorm M (z - T z))
    (z₀ : H) (n : ℕ) :
    metricInfDist M
        (restartedReflectedHalpernAnchor T (fun _ ↦ Nat.ceil (Real.exp 1 / γ)) z₀ n)
        (Function.fixedPoints T) ≤
      Real.exp (-(n : ℝ)) * metricInfDist M z₀ (Function.fixedPoints T) :=
  metricInfDist_restartedReflectedHalpernAnchor_le hM hT hFix hγ hSharp
    (fun _ ↦ (Nat.le_ceil _).trans (by linarith)) z₀ n

/-- Pairwise Cauchy bound across epochs: for all $m \ge n$ and $s \in \mathbb{N}$,
$\|z_{n, s} - z_{m, 0}\|_M \le 2\mathrm{e}^{-n}\,\mathrm{dist}_M(z_0, \mathrm{Fix}(T))$. -/
theorem metricNorm_restartedReflectedHalpernIter_sub_anchor_le
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (hSharp : ∀ z : H, γ * metricInfDist M z (Function.fixedPoints T) ≤ metricNorm M (z - T z))
    {t : ℕ → ℕ} (ht : ∀ n : ℕ, Real.exp 1 / γ ≤ (t n : ℝ) + 1) (z₀ : H)
    {n m : ℕ} (hnm : n ≤ m) (s : ℕ) :
    metricNorm M
        (restartedReflectedHalpernIter T t z₀ n s - restartedReflectedHalpernAnchor T t z₀ m) ≤
      2 * Real.exp (-(n : ℝ)) * metricInfDist M z₀ (Function.fixedPoints T) := by
  set a := restartedReflectedHalpernAnchor T t z₀; set F := Function.fixedPoints T
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hlt : metricInfDist M (a n) F < metricInfDist M (a n) F + δ / 2 := by linarith
  rw [metricInfDist_def] at hlt
  obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hw_lt⟩ :=
    exists_lt_of_csInf_lt ((hFix.image _).image _) hlt
  rw [← metricInfDist_def] at hw_lt
  have htri : metricNorm M (restartedReflectedHalpernIter T t z₀ n s - a m) ≤
      metricNorm M (restartedReflectedHalpernIter T t z₀ n s - w) + metricNorm M (a m - w) := by
    have h := metricNorm_add_le hM (restartedReflectedHalpernIter T t z₀ n s - w) (w - a m)
    rwa [sub_add_sub_cancel, ← neg_sub (a m) w, metricNorm_neg] at h
  linarith [metricNorm_restartedReflectedHalpernIter_sub_le hM hT t z₀ hw n s,
    metricNorm_restartedReflectedHalpernAnchor_sub_le hM hT t z₀ hw hnm,
    metricInfDist_restartedReflectedHalpernAnchor_le hM hT hFix hγ hSharp ht z₀ n]

end WithMetricOperator

section CompleteLinearConvergence
variable [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ}

private lemma tendsto_exp_neg_nat : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

/-- Global linear convergence of the restarted reflected Halpern iteration to a fixed point with
exact constant $2$: under global $\gamma$-metric sharpness and $t_n + 1 \ge \mathrm{e} / \gamma$,
$z_{n, 0} \to z_\infty \in \mathrm{Fix}(T)$ and
$\|z_{n, s} - z_\infty\|_M \le 2\mathrm{e}^{-n}\,\mathrm{dist}_M(z_0, \mathrm{Fix}(T))$ for all
$n, s \in \mathbb{N}$. -/
theorem exists_tendsto_restartedReflectedHalpern
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (hSharp : ∀ z : H, γ * metricInfDist M z (Function.fixedPoints T) ≤ metricNorm M (z - T z))
    {t : ℕ → ℕ} (ht : ∀ n : ℕ, Real.exp 1 / γ ≤ (t n : ℝ) + 1) (z₀ : H) :
    ∃ zInf ∈ Function.fixedPoints T,
      Tendsto (restartedReflectedHalpernAnchor T t z₀) atTop (𝓝 zInf) ∧
        ∀ n s : ℕ,
          metricNorm M (restartedReflectedHalpernIter T t z₀ n s - zInf) ≤
            2 * Real.exp (-(n : ℝ)) * metricInfDist M z₀ (Function.fixedPoints T) := by
  set a := restartedReflectedHalpernAnchor T t z₀
  set F := Function.fixedPoints T; set D₀ := metricInfDist M z₀ F
  have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  have hpair_norm : ∀ {n m : ℕ}, n ≤ m →
      ‖a n - a m‖ ≤ (2 * D₀ / Real.sqrt lMin) * Real.exp (-(n : ℝ)) := fun hnm ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀' hsp]
    have hM_le := metricNorm_restartedReflectedHalpernIter_sub_anchor_le
      hM hT hFix hγ hSharp ht z₀ hnm 0
    rw [restartedReflectedHalpernIter_zero_right] at hM_le
    exact (sqrt_lower_mul_norm_le_metricNorm hM _).trans (by linarith)
  have hcauchy : CauchySeq a := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    have hzero : Tendsto (fun N : ℕ ↦ (4 * D₀ / Real.sqrt lMin) * Real.exp (-(N : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_nat.const_mul (4 * D₀ / Real.sqrt lMin)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hzero).2 ε hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have htri : dist (a m) (a k) ≤ ‖a N - a m‖ + ‖a N - a k‖ := by
      rw [dist_eq_norm, norm_sub_rev (a N) (a m)]
      simpa [sub_add_sub_cancel] using norm_add_le (a m - a N) (a N - a k)
    have hsum : (2 * D₀ / Real.sqrt lMin) * Real.exp (-(N : ℝ)) +
        (2 * D₀ / Real.sqrt lMin) * Real.exp (-(N : ℝ)) =
        (4 * D₀ / Real.sqrt lMin) * Real.exp (-(N : ℝ)) := by ring
    linarith [hpair_norm hm, hpair_norm hk, hN N le_rfl]
  obtain ⟨zInf, hzInf_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hbound : ∀ n s : ℕ, metricNorm M (restartedReflectedHalpernIter T t z₀ n s - zInf) ≤
      2 * Real.exp (-(n : ℝ)) * D₀ := fun n s ↦
    le_of_tendsto ((((continuous_metricNorm M).comp (continuous_const.sub continuous_id)).tendsto
      zInf).comp hzInf_lim) (eventually_atTop.mpr ⟨n, fun m hm ↦
        metricNorm_restartedReflectedHalpernIter_sub_anchor_le hM hT hFix hγ hSharp ht z₀ hm s⟩)
  have hzInf_mem : zInf ∈ F := by
    have hres_le : ∀ n : ℕ, metricNorm M (zInf - T zInf) ≤ 6 * D₀ * Real.exp (-(n : ℝ)) :=
      fun n ↦ by
        have hle_inf : (1 / 2 : ℝ) * metricNorm M (zInf - T zInf) ≤ metricInfDist M zInf F :=
          le_metricInfDist M hFix fun w hw ↦ by
            have htri : metricNorm M (zInf - T zInf) ≤
                metricNorm M (zInf - w) + metricNorm M (T w - T zInf) := by
              rw [Function.mem_fixedPoints_iff.mp hw]
              simpa [sub_add_sub_cancel] using metricNorm_add_le hM (zInf - w) (w - T zInf)
            linarith [(hT.isMetricNonexpansive hM) w zInf,
              show metricNorm M (w - zInf) = metricNorm M (zInf - w) by
                rw [← neg_sub, metricNorm_neg]]
        have htri_inf : metricInfDist M zInf F ≤
            metricNorm M (a n - zInf) + metricInfDist M (a n) F := by
          have h := metricInfDist_triangle hM hFix zInf (a n)
          rwa [← neg_sub (a n) zInf, metricNorm_neg] at h
        have ha_bound := hbound n 0; rw [restartedReflectedHalpernIter_zero_right] at ha_bound
        linarith [metricInfDist_restartedReflectedHalpernAnchor_le hM hT hFix hγ hSharp ht z₀ n]
    have hres_zero : metricNorm M (zInf - T zInf) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using tendsto_exp_neg_nat.const_mul (6 * D₀)) (Eventually.of_forall hres_le)
    exact (sub_eq_zero.mp
      ((metricNorm_eq_zero_iff hM).mp (le_antisymm hres_zero (metricNorm_nonneg M _)))).symm
  exact ⟨zInf, hzInf_mem, hzInf_lim, hbound⟩

/-- Global linear convergence of the restarted reflected Halpern iteration for the constant
restart schedule $t_n \equiv \lceil \mathrm{e} / \gamma \rceil$. -/
theorem exists_tendsto_restartedReflectedHalpern_ceil
    (hM : IsMetricOperator M lMin lMax) {T : H → H} (hT : IsMetricFirmlyNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (hSharp : ∀ z : H, γ * metricInfDist M z (Function.fixedPoints T) ≤ metricNorm M (z - T z))
    (z₀ : H) :
    ∃ zInf ∈ Function.fixedPoints T,
      Tendsto (restartedReflectedHalpernAnchor T (fun _ ↦ Nat.ceil (Real.exp 1 / γ)) z₀)
          atTop (𝓝 zInf) ∧
        ∀ n s : ℕ,
          metricNorm M
              (restartedReflectedHalpernIter T (fun _ ↦ Nat.ceil (Real.exp 1 / γ)) z₀ n s - zInf) ≤
            2 * Real.exp (-(n : ℝ)) * metricInfDist M z₀ (Function.fixedPoints T) :=
  exists_tendsto_restartedReflectedHalpern hM hT hFix hγ hSharp
    (fun _ ↦ (Nat.le_ceil _).trans (by linarith)) z₀

end CompleteLinearConvergence
end RestartedTheory

/-! ### Domain-Authentic `[Nontrivial H]` Positive & Sharpness Witnesses -/

section Witnesses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- The contraction $T(x) = \frac{1}{2} x$ is $M$-firmly nonexpansive for every metric operator $M$.
-/
theorem isMetricFirmlyNonexpansive_half_smul_id (hM : IsMetricOperator M lMin lMax) :
    IsMetricFirmlyNonexpansive M (fun x : H ↦ (1 / 2 : ℝ) • x) := fun x y ↦ by
  rw [← smul_sub, metricNorm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow,
    metricNorm_sq hM, real_inner_smul_left]
  linarith [hM.inner_nonneg (x - y)]

/-- The antipodal map $S(x) = -x$ is $M$-nonexpansive for every continuous linear operator $M$. -/
theorem isMetricNonexpansive_neg_id (M : H →L[ℝ] H) :
    IsMetricNonexpansive M (fun x : H ↦ -x) := fun x y ↦ by
  rw [show -x - -y = -(x - y) by abel, metricNorm_neg]

/-- Positive non-vacuity witness on `[Nontrivial H]`: $T(x) = \frac{1}{2} x$ is a nonzero
$M$-firmly nonexpansive operator with nonempty fixed-point set $\{0\}$, global $\frac{1}{2}$-metric
sharpness, and an initial point $z_0$ at strictly positive $M$-distance to $\mathrm{Fix}(T)$. -/
theorem exists_isMetricFirmlyNonexpansive_sharp_witness [Nontrivial H]
    (hM : IsMetricOperator M lMin lMax) :
    ∃ (T : H → H) (z₀ : H), T ≠ 0 ∧ IsMetricFirmlyNonexpansive M T ∧
      (Function.fixedPoints T).Nonempty ∧
      (∀ z : H, (1 / 2 : ℝ) * metricInfDist M z (Function.fixedPoints T) ≤ metricNorm M (z - T z)) ∧
      0 < metricInfDist M z₀ (Function.fixedPoints T) := by
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : H); let T : H → H := fun x ↦ (1 / 2 : ℝ) • x
  have hhalf : ∀ v : H, v - (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • v := fun v ↦
    sub_eq_of_eq_add (by rw [← add_smul]; norm_num)
  have hFix_eq : Function.fixedPoints T = {0} := by
    ext x; simp only [T, Function.mem_fixedPoints_iff, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h0 ↦ by simp [h0]⟩
    have hsub : (1 / 2 : ℝ) • x = 0 := by rw [← hhalf x, hx, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  refine ⟨T, z₀, ?_, isMetricFirmlyNonexpansive_half_smul_id hM, ⟨0, by simp [hFix_eq]⟩, ?_, ?_⟩
  · intro hT0
    have h0 : (1 / 2 : ℝ) • z₀ = 0 := congrFun hT0 z₀
    exact hz₀ ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  · intro z
    rw [hFix_eq, metricInfDist_singleton, sub_zero, hhalf z, metricNorm_smul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  · rw [hFix_eq, metricInfDist_singleton, sub_zero]
    exact lt_of_le_of_ne (metricNorm_nonneg M z₀)
      (Ne.symm (mt (metricNorm_eq_zero_iff hM).mp hz₀))

/-- Sharpness witness on `[Nontrivial H]`: the antipodal map $S(x) = -x$ is $M$-nonexpansive with
nonempty fixed-point set, fails to be $M$-firmly nonexpansive, and achieves Lieder's factor `2`
with exact equality $\|z_0 - S(z_0)\|_M = 2\,\mathrm{dist}_M(z_0, \mathrm{Fix}(S)) / (0 + 1) > 0$
at $k = 0$. -/
theorem exists_isMetricNonexpansive_not_firmly_lieder_sharp [Nontrivial H]
    (hM : IsMetricOperator M lMin lMax) :
    ∃ (S : H → H) (z₀ : H), IsMetricNonexpansive M S ∧ ¬ IsMetricFirmlyNonexpansive M S ∧
      (Function.fixedPoints S).Nonempty ∧ 0 < metricInfDist M z₀ (Function.fixedPoints S) ∧
      metricNorm M (halpernIter S z₀ 0 - S (halpernIter S z₀ 0)) =
        2 * metricInfDist M z₀ (Function.fixedPoints S) / ((0 : ℝ) + 1) := by
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : H); let S : H → H := fun x ↦ -x
  have hFix_eq : Function.fixedPoints S = {0} := by
    ext x; simp only [S, Function.mem_fixedPoints_iff, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h0 ↦ by simp [h0]⟩
    have h2 : (2 : ℝ) • x = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact hx
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hz₀_pos : 0 < metricNorm M z₀ :=
    lt_of_le_of_ne (metricNorm_nonneg M z₀) (Ne.symm (mt (metricNorm_eq_zero_iff hM).mp hz₀))
  refine ⟨S, z₀, isMetricNonexpansive_neg_id M, ?_, ⟨0, by simp [hFix_eq]⟩, ?_, ?_⟩
  · intro hFirm; have htest := hFirm z₀ 0
    simp only [S, neg_zero, sub_zero, metricNorm_neg, inner_neg_left,
      ← metricNorm_sq hM z₀] at htest
    nlinarith [sq_pos_of_pos hz₀_pos]
  · rwa [hFix_eq, metricInfDist_singleton, sub_zero]
  · rw [halpernIter_zero, hFix_eq, metricInfDist_singleton, sub_zero,
      show z₀ - S z₀ = (2 : ℝ) • z₀ by dsimp only [S]; rw [sub_neg_eq_add, two_smul],
      metricNorm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]; ring

end Witnesses
end Optimization
