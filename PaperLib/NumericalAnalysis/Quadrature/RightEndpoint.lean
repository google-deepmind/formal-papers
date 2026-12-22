module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Composite Right-Endpoint Rectangular Quadrature

Reusable Layer 3 numerical integration infrastructure for the composite right-endpoint
rectangular quadrature rule on arbitrary compact real intervals $[a, b]$ ($a \le b$ or $a < b$),
with canonical specializations to $[0, T]$:

1. **Uniform grids and right-endpoint nodes**: step size `Quadrature.rightEndpointStep`, right
   panel endpoints `Quadrature.rightEndpointNode`, and $[0, T]$ grid specializations
   `Quadrature.uniformTimeStep`, `Quadrature.uniformGridPoint`, and `Quadrature.snapshotTime`,
   with positivity, monotonicity, and interval membership APIs.
2. **Composite sums and residuals**: `Quadrature.compositeRightEndpointSum`,
   `Quadrature.rightEndpointQuadrature`, `Quadrature.compositeRightEndpointResidual`, and
   `Quadrature.rightEndpointQuadratureResidual`, with linearity, constant exactness, congruence,
   monotonicity, uniform perturbation stability, and integral decomposition lemmas.
3. **Peano kernel representation and weighted mean-value residual**: single-panel and composite
   first-order Peano identities and the exact interior-point residual representation
   `Quadrature.exists_compositeRightEndpointResidual_eq` (and its $[0, T]$ specialization
   `Quadrature.exists_rightEndpointQuadratureResidual_eq`) showing that the residual equals
   $-\frac{(b - a) h}{2} f'(\eta)$ for some $\eta \in (a, b)$.
4. **$C^1$ and Lipschitz error bounds**: single-panel and composite $O(J^{-1})$ error bounds
   with exact factor $1/2$ under `HasDerivAt`, `ContDiffOn ℝ 1`, pointwise Lipschitz, and
   `LipschitzOnWith` hypotheses, handling degenerate intervals $a = b$ and $T = 0$ cleanly.
5. **Sharpness witnesses**: exact identity evaluation for $f(t) = t$ showing that the constant
   $1/2$ is sharp for every $a \le b$ and $J \ge 1$, with strictly negative residual for $a < b$.

## Main declarations

- `Quadrature.rightEndpointStep`, `Quadrature.rightEndpointNode`,
  `Quadrature.uniformTimeStep`, `Quadrature.uniformGridPoint`, `Quadrature.snapshotTime`.
- `Quadrature.compositeRightEndpointSum`, `Quadrature.rightEndpointQuadrature`,
  `Quadrature.compositeRightEndpointResidual`, `Quadrature.rightEndpointQuadratureResidual`,
  `Quadrature.integral_eq_compositeRightEndpointSum_add_residual`,
  `Quadrature.integral_eq_rightEndpointQuadrature_add_residual`.
- `Quadrature.single_panel_rightEndpoint_peano`,
  `Quadrature.compositeRightEndpointResidual_eq_neg_sum_integral`,
  `Quadrature.exists_compositeRightEndpointResidual_eq`,
  `Quadrature.exists_rightEndpointQuadratureResidual_eq`.
- `Quadrature.abs_compositeRightEndpointResidual_le_of_hasDerivAt`,
  `Quadrature.abs_rightEndpointQuadratureResidual_le_of_hasDerivAt`,
  `Quadrature.abs_compositeRightEndpointResidual_le_of_contDiffOn_one`,
  `Quadrature.abs_rightEndpointQuadratureResidual_le_of_contDiffOn_one`,
  `Quadrature.abs_compositeRightEndpointResidual_le_of_lipschitzOnWith`,
  `Quadrature.abs_rightEndpointQuadratureResidual_le_of_lipschitzOnWith`.
- `Quadrature.compositeRightEndpointResidual_id`,
  `Quadrature.rightEndpointQuadratureResidual_id`,
  `Quadrature.compositeRightEndpointResidual_id_neg`,
  `Quadrature.abs_compositeRightEndpointResidual_id`.
-/

@[expose] public section

noncomputable section

namespace Quadrature

open scoped BigOperators
open MeasureTheory Set

/-! ### Uniform Partition, Step Sizes, and Right-Endpoint Nodes -/

/-- The uniform panel width $(b - a) / J$ for a $J$-panel partition of $[a, b]$, vanishing at
$J = 0$. -/
def rightEndpointStep (a b : ℝ) (J : ℕ) : ℝ := (b - a) / (J : ℝ)

theorem rightEndpointStep_def (a b : ℝ) (J : ℕ) :
    rightEndpointStep a b J = (b - a) / (J : ℝ) := rfl

@[simp, grind =] theorem rightEndpointStep_zero_steps (a b : ℝ) :
    rightEndpointStep a b 0 = 0 := by simp [rightEndpointStep_def]

@[simp, grind =] theorem rightEndpointStep_self (a : ℝ) (J : ℕ) :
    rightEndpointStep a a J = 0 := by simp [rightEndpointStep_def]

@[simp, grind =] theorem rightEndpointStep_one (a b : ℝ) :
    rightEndpointStep a b 1 = b - a := by simp [rightEndpointStep_def]

theorem rightEndpointStep_nonneg {a b : ℝ} {J : ℕ} (hab : a ≤ b) : 0 ≤ rightEndpointStep a b J :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg J)

theorem rightEndpointStep_pos {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 0 < J) :
    0 < rightEndpointStep a b J :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hJ)

theorem natCast_mul_rightEndpointStep {a b : ℝ} {J : ℕ} (hJ : 0 < J) :
    (J : ℝ) * rightEndpointStep a b J = b - a := by
  rw [rightEndpointStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hJ.ne')]

/-- The $j$-th right-endpoint quadrature node $a + (j + 1)(b - a)/J$ for $j \in \mathrm{Fin}\,J$
on $[a, b]$. -/
def rightEndpointNode (a b : ℝ) (J : ℕ) (j : Fin J) : ℝ :=
  a + ((j.val + 1 : ℕ) : ℝ) * rightEndpointStep a b J

theorem rightEndpointNode_def (a b : ℝ) (J : ℕ) (j : Fin J) :
    rightEndpointNode a b J j = a + ((j.val + 1 : ℕ) : ℝ) * rightEndpointStep a b J := rfl

/-- For $a < b$, every right-endpoint node lies in $(a, b]$. -/
theorem rightEndpointNode_mem_Ioc {a b : ℝ} {J : ℕ} (hab : a < b) (j : Fin J) :
    rightEndpointNode a b J j ∈ Ioc a b := by
  have hJ : 0 < J := Nat.zero_lt_of_lt j.isLt
  have hh : 0 < rightEndpointStep a b J := rightEndpointStep_pos hab hJ
  have hj_pos : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
  have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast j.isLt
  rw [rightEndpointNode_def]
  have hmul := mul_le_mul_of_nonneg_right hj_le hh.le
  rw [natCast_mul_rightEndpointStep hJ] at hmul
  exact ⟨by nlinarith, by linarith⟩

/-- For $a \le b$, every right-endpoint node lies in $[a, b]$. -/
theorem rightEndpointNode_mem_Icc {a b : ℝ} {J : ℕ} (hab : a ≤ b) (j : Fin J) :
    rightEndpointNode a b J j ∈ Icc a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [rightEndpointNode_def]
  · exact Ioc_subset_Icc_self (rightEndpointNode_mem_Ioc hlt j)

theorem rightEndpointNode_mono {a b : ℝ} {J : ℕ} (hab : a ≤ b) :
    Monotone (rightEndpointNode a b J) := fun i j hij ↦ by
  rw [rightEndpointNode_def, rightEndpointNode_def]
  have hle : ((i.val + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hij 1
  gcongr; exact rightEndpointStep_nonneg hab

theorem rightEndpointNode_strictMono {a b : ℝ} {J : ℕ} (hab : a < b) :
    StrictMono (rightEndpointNode a b J) := fun i j hij ↦ by
  rw [rightEndpointNode_def, rightEndpointNode_def]
  have hlt : ((i.val + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right hij 1
  linarith [mul_lt_mul_of_pos_right hlt (rightEndpointStep_pos hab (Nat.zero_lt_of_lt j.isLt))]

theorem rightEndpointNode_last {a b : ℝ} {J : ℕ} (hJ : 0 < J) :
    rightEndpointNode a b J ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩ = b := by
  rw [rightEndpointNode_def, Nat.sub_add_cancel hJ, natCast_mul_rightEndpointStep hJ]; ring

/-! ### Specializations to $[0, T]$ -/

/-- The uniform time step $T / J$ for a $J$-panel partition of $[0, T]$, vanishing at $J = 0$. -/
def uniformTimeStep (T : ℝ) (J : ℕ) : ℝ := T / (J : ℝ)

theorem uniformTimeStep_def (T : ℝ) (J : ℕ) : uniformTimeStep T J = T / (J : ℝ) := rfl

@[simp, grind =] theorem rightEndpointStep_zero_left (T : ℝ) (J : ℕ) :
    rightEndpointStep 0 T J = uniformTimeStep T J := by
  simp [rightEndpointStep_def, uniformTimeStep_def]

@[simp, grind =] theorem uniformTimeStep_zero_steps (T : ℝ) : uniformTimeStep T 0 = 0 := by
  simp [uniformTimeStep_def]

@[simp, grind =] theorem uniformTimeStep_zero (J : ℕ) : uniformTimeStep 0 J = 0 := by
  simp [uniformTimeStep_def]

@[simp, grind =] theorem uniformTimeStep_one (T : ℝ) : uniformTimeStep T 1 = T := by
  simp [uniformTimeStep_def]

theorem uniformTimeStep_nonneg {T : ℝ} {J : ℕ} (hT : 0 ≤ T) : 0 ≤ uniformTimeStep T J :=
  div_nonneg hT (Nat.cast_nonneg J)

theorem uniformTimeStep_pos {T : ℝ} {J : ℕ} (hT : 0 < T) (hJ : 0 < J) : 0 < uniformTimeStep T J :=
  div_pos hT (Nat.cast_pos.mpr hJ)

theorem natCast_mul_uniformTimeStep {T : ℝ} {J : ℕ} (hJ : 0 < J) :
    (J : ℝ) * uniformTimeStep T J = T := by
  simpa using natCast_mul_rightEndpointStep (a := 0) (b := T) hJ

/-- The $k$-th uniform grid point $k \cdot (T / J)$ on $[0, T]$. -/
def uniformGridPoint (T : ℝ) (J : ℕ) (k : ℕ) : ℝ := (k : ℝ) * uniformTimeStep T J

theorem uniformGridPoint_def (T : ℝ) (J : ℕ) (k : ℕ) :
    uniformGridPoint T J k = (k : ℝ) * uniformTimeStep T J := rfl

@[simp, grind =] theorem uniformGridPoint_zero (T : ℝ) (J : ℕ) : uniformGridPoint T J 0 = 0 := by
  simp [uniformGridPoint_def]

theorem uniformGridPoint_self {T : ℝ} {J : ℕ} (hJ : 0 < J) : uniformGridPoint T J J = T :=
  natCast_mul_uniformTimeStep hJ

theorem uniformGridPoint_succ (T : ℝ) (J k : ℕ) :
    uniformGridPoint T J (k + 1) = uniformGridPoint T J k + uniformTimeStep T J := by
  simp only [uniformGridPoint_def, Nat.cast_add, Nat.cast_one]; ring

theorem uniformGridPoint_mono {T : ℝ} {J : ℕ} (hT : 0 ≤ T) : Monotone (uniformGridPoint T J) :=
  fun _ _ hmn ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (uniformTimeStep_nonneg hT)

theorem uniformGridPoint_strictMono {T : ℝ} {J : ℕ} (hT : 0 < T) (hJ : 0 < J) :
    StrictMono (uniformGridPoint T J) :=
  fun _ _ hmn ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) (uniformTimeStep_pos hT hJ)

theorem uniformGridPoint_mem_Icc {T : ℝ} {J k : ℕ} (hT : 0 ≤ T) (hJ : 0 < J) (hk : k ≤ J) :
    uniformGridPoint T J k ∈ Icc 0 T :=
  ⟨mul_nonneg (Nat.cast_nonneg k) (uniformTimeStep_nonneg hT),
    (uniformGridPoint_mono hT hk).trans_eq (uniformGridPoint_self hJ)⟩

/-- The $j$-th right-endpoint snapshot time $(j + 1) T / J$ on $[0, T]$ for $j \in \mathrm{Fin}\,J$.
-/
def snapshotTime (T : ℝ) (J : ℕ) (j : Fin J) : ℝ := rightEndpointNode 0 T J j

theorem snapshotTime_def (T : ℝ) (J : ℕ) (j : Fin J) :
    snapshotTime T J j = rightEndpointNode 0 T J j := rfl

@[simp, grind =] theorem snapshotTime_eq (T : ℝ) (J : ℕ) (j : Fin J) :
    snapshotTime T J j = ((j.val + 1 : ℕ) : ℝ) * uniformTimeStep T J := by
  simp [snapshotTime_def, rightEndpointNode_def]

theorem snapshotTime_eq_uniformGridPoint (T : ℝ) (J : ℕ) (j : Fin J) :
    snapshotTime T J j = uniformGridPoint T J (j.val + 1) := by
  rw [snapshotTime_eq, uniformGridPoint_def]

theorem snapshotTime_mem_Ioc {T : ℝ} {J : ℕ} (hT : 0 < T) (j : Fin J) :
    snapshotTime T J j ∈ Ioc 0 T := rightEndpointNode_mem_Ioc hT j

theorem snapshotTime_mem_Icc {T : ℝ} {J : ℕ} (hT : 0 ≤ T) (j : Fin J) :
    snapshotTime T J j ∈ Icc 0 T := rightEndpointNode_mem_Icc hT j

theorem snapshotTime_mono {T : ℝ} {J : ℕ} (hT : 0 ≤ T) : Monotone (snapshotTime T J) :=
  rightEndpointNode_mono hT

theorem snapshotTime_strictMono {T : ℝ} {J : ℕ} (hT : 0 < T) : StrictMono (snapshotTime T J) :=
  rightEndpointNode_strictMono hT

/-! ### Composite Right-Endpoint Quadrature Sums and Residuals -/

/-- The $J$-panel composite right-endpoint rectangular quadrature sum of $f$ over $[a, b]$:
$\frac{b - a}{J} \sum_{j = 0}^{J - 1} f(a + (j + 1)(b - a)/J)$, vanishing at $J = 0$. -/
def compositeRightEndpointSum (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) : ℝ :=
  rightEndpointStep a b J * ∑ j : Fin J, f (rightEndpointNode a b J j)

theorem compositeRightEndpointSum_def (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    compositeRightEndpointSum a b J f =
      rightEndpointStep a b J * ∑ j : Fin J, f (rightEndpointNode a b J j) := rfl

@[simp, grind =] theorem compositeRightEndpointSum_zero_steps (a b : ℝ) (f : ℝ → ℝ) :
    compositeRightEndpointSum a b 0 f = 0 := by simp [compositeRightEndpointSum_def]

@[simp, grind =] theorem compositeRightEndpointSum_self (a : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    compositeRightEndpointSum a a J f = 0 := by simp [compositeRightEndpointSum_def]

@[simp, grind =] theorem compositeRightEndpointSum_one (a b : ℝ) (f : ℝ → ℝ) :
    compositeRightEndpointSum a b 1 f = (b - a) * f b := by
  simp [compositeRightEndpointSum_def, rightEndpointNode_def]

@[simp, grind =] theorem compositeRightEndpointSum_zero (a b : ℝ) (J : ℕ) :
    compositeRightEndpointSum a b J (fun _ ↦ 0) = 0 := by simp [compositeRightEndpointSum_def]

@[simp] theorem compositeRightEndpointSum_neg (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    compositeRightEndpointSum a b J (fun t ↦ -f t) = -compositeRightEndpointSum a b J f := by
  simp [compositeRightEndpointSum_def]

/-- The $J$-panel composite right-endpoint sum integrates constants exactly for $J > 0$. -/
theorem compositeRightEndpointSum_const (a b : ℝ) {J : ℕ} (hJ : 0 < J) (c : ℝ) :
    compositeRightEndpointSum a b J (fun _ ↦ c) = (b - a) * c := by
  rw [compositeRightEndpointSum_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_comm (rightEndpointStep a b J),
    natCast_mul_rightEndpointStep hJ]

theorem compositeRightEndpointSum_add (a b : ℝ) (J : ℕ) (f g : ℝ → ℝ) :
    compositeRightEndpointSum a b J (fun t ↦ f t + g t) =
      compositeRightEndpointSum a b J f + compositeRightEndpointSum a b J g := by
  simp only [compositeRightEndpointSum_def, Finset.sum_add_distrib, mul_add]

theorem compositeRightEndpointSum_sub (a b : ℝ) (J : ℕ) (f g : ℝ → ℝ) :
    compositeRightEndpointSum a b J (fun t ↦ f t - g t) =
      compositeRightEndpointSum a b J f - compositeRightEndpointSum a b J g := by
  simp only [compositeRightEndpointSum_def, Finset.sum_sub_distrib, mul_sub]

theorem compositeRightEndpointSum_smul (a b : ℝ) (J : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    compositeRightEndpointSum a b J (fun t ↦ c * f t) =
      c * compositeRightEndpointSum a b J f := by
  rw [compositeRightEndpointSum_def, compositeRightEndpointSum_def, ← Finset.mul_sum]; ring

/-- Two functions agreeing on $[a, b]$ ($a \le b$) have equal composite right-endpoint sums. -/
theorem compositeRightEndpointSum_congr {a b : ℝ} {J : ℕ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hfg : ∀ t ∈ Icc a b, f t = g t) :
    compositeRightEndpointSum a b J f = compositeRightEndpointSum a b J g := by
  rw [compositeRightEndpointSum_def, compositeRightEndpointSum_def]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ hfg _ (rightEndpointNode_mem_Icc hab j))

/-- Monotonicity of the composite right-endpoint sum for $a \le b$. -/
theorem compositeRightEndpointSum_mono {a b : ℝ} {J : ℕ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hfg : ∀ t ∈ Icc a b, f t ≤ g t) :
    compositeRightEndpointSum a b J f ≤ compositeRightEndpointSum a b J g :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ hfg _ (rightEndpointNode_mem_Icc hab j))
    (rightEndpointStep_nonneg hab)

/-- Uniform magnitude bound for the composite right-endpoint sum on $[a, b]$ ($a \le b$). -/
theorem abs_compositeRightEndpointSum_le {a b M : ℝ} {J : ℕ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, |f t| ≤ M) :
    |compositeRightEndpointSum a b J f| ≤ M * (b - a) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf a (left_mem_Icc.mpr hab))
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simpa using mul_nonneg hM (sub_nonneg.mpr hab)
  · have hh : 0 ≤ rightEndpointStep a b J := rightEndpointStep_nonneg hab
    rw [compositeRightEndpointSum_def, abs_mul, abs_of_nonneg hh]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hf _ (rightEndpointNode_mem_Icc hab j))) hh).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_comm (rightEndpointStep a b J), natCast_mul_rightEndpointStep hJ, mul_comm]

/-- Uniform perturbation stability of the composite right-endpoint sum on $[a, b]$ ($a \le b$). -/
theorem abs_compositeRightEndpointSum_sub_le {a b ε : ℝ} {J : ℕ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hfg : ∀ t ∈ Icc a b, |f t - g t| ≤ ε) :
    |compositeRightEndpointSum a b J f - compositeRightEndpointSum a b J g| ≤ ε * (b - a) := by
  rw [← compositeRightEndpointSum_sub]; exact abs_compositeRightEndpointSum_le hab hfg

/-- The $J$-panel composite right-endpoint quadrature sum of $f$ over $[0, T]$. -/
def rightEndpointQuadrature (T : ℝ) (J : ℕ) (f : ℝ → ℝ) : ℝ := compositeRightEndpointSum 0 T J f

theorem rightEndpointQuadrature_def (T : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    rightEndpointQuadrature T J f = compositeRightEndpointSum 0 T J f := rfl

theorem rightEndpointQuadrature_eq_sum (T : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    rightEndpointQuadrature T J f = uniformTimeStep T J * ∑ j : Fin J, f (snapshotTime T J j) := by
  rw [rightEndpointQuadrature_def, compositeRightEndpointSum_def, rightEndpointStep_zero_left]; rfl

@[simp, grind =] theorem rightEndpointQuadrature_zero_steps (T : ℝ) (f : ℝ → ℝ) :
    rightEndpointQuadrature T 0 f = 0 := by simp [rightEndpointQuadrature_def]

@[simp, grind =] theorem rightEndpointQuadrature_zero_endpoint (J : ℕ) (f : ℝ → ℝ) :
    rightEndpointQuadrature 0 J f = 0 := by simp [rightEndpointQuadrature_def]

@[simp, grind =] theorem rightEndpointQuadrature_one (T : ℝ) (f : ℝ → ℝ) :
    rightEndpointQuadrature T 1 f = T * f T := by simp [rightEndpointQuadrature_def]

@[simp, grind =] theorem rightEndpointQuadrature_zero (T : ℝ) (J : ℕ) :
    rightEndpointQuadrature T J (fun _ ↦ 0) = 0 := by simp [rightEndpointQuadrature_def]

@[simp] theorem rightEndpointQuadrature_neg (T : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    rightEndpointQuadrature T J (fun t ↦ -f t) = -rightEndpointQuadrature T J f := by
  simp [rightEndpointQuadrature_def]

theorem rightEndpointQuadrature_const (T : ℝ) {J : ℕ} (hJ : 0 < J) (c : ℝ) :
    rightEndpointQuadrature T J (fun _ ↦ c) = T * c := by
  simpa [rightEndpointQuadrature_def] using compositeRightEndpointSum_const 0 T hJ c

theorem rightEndpointQuadrature_add (T : ℝ) (J : ℕ) (f g : ℝ → ℝ) :
    rightEndpointQuadrature T J (fun t ↦ f t + g t) =
      rightEndpointQuadrature T J f + rightEndpointQuadrature T J g :=
  compositeRightEndpointSum_add 0 T J f g

theorem rightEndpointQuadrature_sub (T : ℝ) (J : ℕ) (f g : ℝ → ℝ) :
    rightEndpointQuadrature T J (fun t ↦ f t - g t) =
      rightEndpointQuadrature T J f - rightEndpointQuadrature T J g :=
  compositeRightEndpointSum_sub 0 T J f g

theorem rightEndpointQuadrature_smul (T : ℝ) (J : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    rightEndpointQuadrature T J (fun t ↦ c * f t) = c * rightEndpointQuadrature T J f :=
  compositeRightEndpointSum_smul 0 T J c f

theorem rightEndpointQuadrature_congr {T : ℝ} {J : ℕ} {f g : ℝ → ℝ} (hT : 0 ≤ T)
    (hfg : ∀ t ∈ Icc 0 T, f t = g t) :
    rightEndpointQuadrature T J f = rightEndpointQuadrature T J g :=
  compositeRightEndpointSum_congr hT hfg

theorem rightEndpointQuadrature_mono {T : ℝ} {J : ℕ} {f g : ℝ → ℝ} (hT : 0 ≤ T)
    (hfg : ∀ t ∈ Icc 0 T, f t ≤ g t) :
    rightEndpointQuadrature T J f ≤ rightEndpointQuadrature T J g :=
  compositeRightEndpointSum_mono hT hfg

/-- The quadrature residual $\int_{[a, b]} f(t)\,dt - Q_J^R(f; a, b)$ of the $J$-panel composite
right-endpoint rule on $[a, b]$. -/
def compositeRightEndpointResidual (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in Icc a b, f t) - compositeRightEndpointSum a b J f

theorem compositeRightEndpointResidual_def (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    compositeRightEndpointResidual a b J f =
      (∫ t in Icc a b, f t) - compositeRightEndpointSum a b J f := rfl

/-- The quadrature residual $\int_{[0, T]} f(t)\,dt - Q_J^R(f; 0, T)$ on $[0, T]$. -/
def rightEndpointQuadratureResidual (T : ℝ) (J : ℕ) (f : ℝ → ℝ) : ℝ :=
  compositeRightEndpointResidual 0 T J f

theorem rightEndpointQuadratureResidual_def (T : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    rightEndpointQuadratureResidual T J f = compositeRightEndpointResidual 0 T J f := rfl

theorem rightEndpointQuadratureResidual_eq (T : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    rightEndpointQuadratureResidual T J f =
      (∫ t in Icc 0 T, f t) - rightEndpointQuadrature T J f := rfl

/-- Decomposition of $\int_{[a, b]} f(t)\,dt$ into the composite right-endpoint sum plus its
residual. -/
theorem integral_eq_compositeRightEndpointSum_add_residual (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    (∫ t in Icc a b, f t) =
      compositeRightEndpointSum a b J f + compositeRightEndpointResidual a b J f := by
  rw [compositeRightEndpointResidual_def]; ring

/-- Decomposition of $\int_{[0, T]} f(t)\,dt$ into right-endpoint quadrature plus its residual. -/
theorem integral_eq_rightEndpointQuadrature_add_residual (T : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    (∫ t in Icc 0 T, f t) =
      rightEndpointQuadrature T J f + rightEndpointQuadratureResidual T J f :=
  integral_eq_compositeRightEndpointSum_add_residual 0 T J f

theorem compositeRightEndpointResidual_eq_intervalIntegral_sub {a b : ℝ} (hab : a ≤ b)
    (J : ℕ) (f : ℝ → ℝ) :
    compositeRightEndpointResidual a b J f =
      (∫ t in a..b, f t) - compositeRightEndpointSum a b J f := by
  rw [compositeRightEndpointResidual_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

theorem rightEndpointQuadratureResidual_eq_intervalIntegral_sub {T : ℝ} (hT : 0 ≤ T)
    (J : ℕ) (f : ℝ → ℝ) :
    rightEndpointQuadratureResidual T J f =
      (∫ t in (0 : ℝ)..T, f t) - rightEndpointQuadrature T J f :=
  compositeRightEndpointResidual_eq_intervalIntegral_sub hT J f

@[simp, grind =] theorem compositeRightEndpointResidual_self (a : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    compositeRightEndpointResidual a a J f = 0 := by
  rw [compositeRightEndpointResidual_eq_intervalIntegral_sub le_rfl]; simp

@[simp, grind =] theorem compositeRightEndpointResidual_zero (a b : ℝ) (J : ℕ) :
    compositeRightEndpointResidual a b J (fun _ ↦ 0) = 0 := by
  simp [compositeRightEndpointResidual_def]

@[simp] theorem compositeRightEndpointResidual_neg (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    compositeRightEndpointResidual a b J (fun t ↦ -f t) =
      -compositeRightEndpointResidual a b J f := by
  rw [compositeRightEndpointResidual_def, compositeRightEndpointResidual_def,
    MeasureTheory.integral_neg, compositeRightEndpointSum_neg]; ring

/-- The composite right-endpoint residual vanishes on constants whenever $a \le b$ and $J > 0$. -/
theorem compositeRightEndpointResidual_const {a b : ℝ} (hab : a ≤ b) {J : ℕ} (hJ : 0 < J)
    (c : ℝ) : compositeRightEndpointResidual a b J (fun _ ↦ c) = 0 := by
  rw [compositeRightEndpointResidual_eq_intervalIntegral_sub hab, intervalIntegral.integral_const,
    smul_eq_mul, compositeRightEndpointSum_const a b hJ c, sub_self]

theorem compositeRightEndpointResidual_add {a b : ℝ} {J : ℕ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a b) volume) (hg : IntegrableOn g (Icc a b) volume) :
    compositeRightEndpointResidual a b J (fun t ↦ f t + g t) =
      compositeRightEndpointResidual a b J f + compositeRightEndpointResidual a b J g := by
  rw [compositeRightEndpointResidual_def, compositeRightEndpointResidual_def,
    compositeRightEndpointResidual_def, MeasureTheory.integral_add hf hg,
    compositeRightEndpointSum_add]; ring

theorem compositeRightEndpointResidual_sub {a b : ℝ} {J : ℕ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a b) volume) (hg : IntegrableOn g (Icc a b) volume) :
    compositeRightEndpointResidual a b J (fun t ↦ f t - g t) =
      compositeRightEndpointResidual a b J f - compositeRightEndpointResidual a b J g := by
  rw [compositeRightEndpointResidual_def, compositeRightEndpointResidual_def,
    compositeRightEndpointResidual_def, MeasureTheory.integral_sub hf hg,
    compositeRightEndpointSum_sub]; ring

theorem compositeRightEndpointResidual_smul (a b : ℝ) (J : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    compositeRightEndpointResidual a b J (fun t ↦ c * f t) =
      c * compositeRightEndpointResidual a b J f := by
  rw [compositeRightEndpointResidual_def, compositeRightEndpointResidual_def,
    MeasureTheory.integral_const_mul, compositeRightEndpointSum_smul]; ring

@[simp, grind =] theorem rightEndpointQuadratureResidual_zero_endpoint (J : ℕ) (f : ℝ → ℝ) :
    rightEndpointQuadratureResidual 0 J f = 0 := compositeRightEndpointResidual_self 0 J f

@[simp, grind =] theorem rightEndpointQuadratureResidual_zero (T : ℝ) (J : ℕ) :
    rightEndpointQuadratureResidual T J (fun _ ↦ 0) = 0 :=
  compositeRightEndpointResidual_zero 0 T J

@[simp] theorem rightEndpointQuadratureResidual_neg (T : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    rightEndpointQuadratureResidual T J (fun t ↦ -f t) =
      -rightEndpointQuadratureResidual T J f := compositeRightEndpointResidual_neg 0 T J f

/-- The $[0, T]$ right-endpoint residual vanishes on constants whenever $T \ge 0$ and $J > 0$. -/
theorem rightEndpointQuadratureResidual_const {T : ℝ} (hT : 0 ≤ T) {J : ℕ} (hJ : 0 < J)
    (c : ℝ) : rightEndpointQuadratureResidual T J (fun _ ↦ c) = 0 :=
  compositeRightEndpointResidual_const hT hJ c

theorem rightEndpointQuadratureResidual_add {T : ℝ} {J : ℕ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 T) volume) (hg : IntegrableOn g (Icc 0 T) volume) :
    rightEndpointQuadratureResidual T J (fun t ↦ f t + g t) =
      rightEndpointQuadratureResidual T J f + rightEndpointQuadratureResidual T J g :=
  compositeRightEndpointResidual_add hf hg

theorem rightEndpointQuadratureResidual_sub {T : ℝ} {J : ℕ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 T) volume) (hg : IntegrableOn g (Icc 0 T) volume) :
    rightEndpointQuadratureResidual T J (fun t ↦ f t - g t) =
      rightEndpointQuadratureResidual T J f - rightEndpointQuadratureResidual T J g :=
  compositeRightEndpointResidual_sub hf hg

theorem rightEndpointQuadratureResidual_smul (T : ℝ) (J : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    rightEndpointQuadratureResidual T J (fun t ↦ c * f t) =
      c * rightEndpointQuadratureResidual T J f :=
  compositeRightEndpointResidual_smul 0 T J c f

/-! ### Panel Decomposition Helpers -/

private lemma rightPanel_bounds {a b : ℝ} {J : ℕ} (hab : a ≤ b) (j : Fin J) :
    a ≤ a + (j.val : ℝ) * rightEndpointStep a b J ∧
      a + (j.val : ℝ) * rightEndpointStep a b J ≤ rightEndpointNode a b J j ∧
      rightEndpointNode a b J j ≤ b := by
  have hh := rightEndpointStep_nonneg (J := J) hab
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j.val], ?_, (rightEndpointNode_mem_Icc hab j).2⟩
  rw [rightEndpointNode_def]; push_cast; nlinarith

private lemma rightPanel_Icc_subset {a b : ℝ} {J : ℕ} (hab : a ≤ b) (j : Fin J) :
    Icc (a + (j.val : ℝ) * rightEndpointStep a b J) (rightEndpointNode a b J j) ⊆ Icc a b :=
  let ⟨h1, _, h3⟩ := rightPanel_bounds hab j; Icc_subset_Icc h1 h3

private lemma rightPanel_Ioo_subset {a b : ℝ} {J : ℕ} (hab : a ≤ b) (j : Fin J) :
    Ioo (a + (j.val : ℝ) * rightEndpointStep a b J) (rightEndpointNode a b J j) ⊆ Ioo a b :=
  let ⟨h1, _, h3⟩ := rightPanel_bounds hab j; Ioo_subset_Ioo h1 h3

private lemma rightPanel_width (a b : ℝ) (J : ℕ) (j : Fin J) :
    rightEndpointNode a b J j - (a + (j.val : ℝ) * rightEndpointStep a b J) =
      rightEndpointStep a b J := by rw [rightEndpointNode_def]; push_cast; ring

private lemma compositeRightEndpointResidual_eq_sum_panel {a b : ℝ} {J : ℕ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b)) :
    compositeRightEndpointResidual a b J f =
      ∑ j : Fin J,
        ((∫ t in (a + (j.val : ℝ) * rightEndpointStep a b J)..(rightEndpointNode a b J j), f t) -
          rightEndpointStep a b J * f (rightEndpointNode a b J j)) := by
  let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * rightEndpointStep a b J
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := J)
    fun k hk ↦ (hcont.mono (by
      have hle : x k ≤ x (k + 1) := (rightPanel_bounds hab ⟨k, hk⟩).2.1
      rw [uIcc_of_le hle]
      exact rightPanel_Icc_subset hab ⟨k, hk⟩)).intervalIntegrable
  rw [show x 0 = a by simp [x],
    show x J = b by simp only [x, natCast_mul_rightEndpointStep hJ]; ring] at hsum
  rw [compositeRightEndpointResidual_eq_intervalIntegral_sub hab, ← hsum,
    compositeRightEndpointSum_def, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [x, rightEndpointNode_def]

private lemma abs_compositeRightEndpointResidual_le_of_panel {a b C : ℝ} {J : ℕ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b))
    (hpanel : ∀ j : Fin J,
      |(∫ t in (a + (j.val : ℝ) * rightEndpointStep a b J)..(rightEndpointNode a b J j), f t) -
        (rightEndpointNode a b J j - (a + (j.val : ℝ) * rightEndpointStep a b J)) *
          f (rightEndpointNode a b J j)| ≤ C * rightEndpointStep a b J ^ 2 / 2) :
    |compositeRightEndpointResidual a b J f| ≤ C * ((b - a) * rightEndpointStep a b J / 2) := by
  rw [compositeRightEndpointResidual_eq_sum_panel hab hJ hcont]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ C * rightEndpointStep a b J ^ 2 / 2) fun j _ ↦ ?_)).trans_eq
    ?_
  · have hp := hpanel j; rwa [rightPanel_width] at hp
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← natCast_mul_rightEndpointStep (a := a) (b := b) hJ]; ring

private lemma integral_sub_left_panel {u v : ℝ} : ∫ t in u..v, (t - u) = (v - u) ^ 2 / 2 := by
  have h := intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s) u (a := u) (b := v)
  rw [sub_self, integral_id] at h; linarith

private lemma sum_panel_weight_eq {a b : ℝ} {J : ℕ} (hJ : 0 < J) :
    ∑ j : Fin J,
      ∫ t in (a + (j.val : ℝ) * rightEndpointStep a b J)..(rightEndpointNode a b J j),
        (t - (a + (j.val : ℝ) * rightEndpointStep a b J)) =
      (b - a) * rightEndpointStep a b J / 2 := by
  simp_rw [integral_sub_left_panel, rightPanel_width]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← natCast_mul_rightEndpointStep (a := a) (b := b) hJ]; ring

/-! ### Peano Kernel Representation and Weighted Mean-Value Residual -/

/-- **Single-panel first-order Peano identity**: for $u \le v$ and $f$ differentiable on $[u, v]$
with continuous derivative $f'$,
$\int_u^v f(t)\,dt - (v - u) f(v) = -\int_u^v (t - u) f'(t)\,dt$. -/
theorem single_panel_rightEndpoint_peano {u v : ℝ} {f f' : ℝ → ℝ} (huv : u ≤ v)
    (hderiv : ∀ t ∈ Icc u v, HasDerivAt f (f' t) t) (hcont' : ContinuousOn f' (Icc u v)) :
    (∫ t in u..v, f t) - (v - u) * f v = -∫ t in u..v, (t - u) * f' t := by
  have hint_f : IntervalIntegrable f volume u v := (show ContinuousOn f (uIcc u v) by
    rw [uIcc_of_le huv]; exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  ).intervalIntegrable
  have hint_ker : IntervalIntegrable (fun t ↦ (t - u) * f' t) volume u v :=
    (show ContinuousOn (fun t ↦ (t - u) * f' t) (uIcc u v) by
      rw [uIcc_of_le huv]; exact ((continuous_id.sub continuous_const).continuousOn).mul hcont'
    ).intervalIntegrable
  have hF : ∀ t ∈ uIcc u v,
      HasDerivAt (fun s ↦ (s - u) * f s) (f t + (t - u) * f' t) t := fun t ht ↦ by
    rw [uIcc_of_le huv] at ht
    convert ((hasDerivAt_id' t).sub_const u).mul (hderiv t ht) using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint_f.add hint_ker)
  rw [intervalIntegral.integral_add hint_f hint_ker, sub_self, zero_mul, sub_zero] at hftc
  linarith

/-- **Composite first-order Peano identity**: for $a \le b$, $J > 0$, and $f$ differentiable on
$[a, b]$ with continuous derivative $f'$, the composite right-endpoint residual equals the
negated sum of $(t - u_j)$-weighted derivative integrals over the $J$ panels. -/
theorem compositeRightEndpointResidual_eq_neg_sum_integral {a b : ℝ} {J : ℕ} {f f' : ℝ → ℝ}
    (hab : a ≤ b) (hJ : 0 < J)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hcont' : ContinuousOn f' (Icc a b)) :
    compositeRightEndpointResidual a b J f =
      -∑ j : Fin J,
        ∫ t in (a + (j.val : ℝ) * rightEndpointStep a b J)..(rightEndpointNode a b J j),
          (t - (a + (j.val : ℝ) * rightEndpointStep a b J)) * f' t := by
  rw [compositeRightEndpointResidual_eq_sum_panel hab hJ
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub := rightPanel_Icc_subset hab j
  have hp := single_panel_rightEndpoint_peano (rightPanel_bounds hab j).2.1
    (fun t ht ↦ hderiv t (hsub ht)) (hcont'.mono hsub)
  rwa [rightPanel_width] at hp

private lemma integral_mul_sub_left_pos {u v : ℝ} {w : ℝ → ℝ} (huv : u < v)
    (hw_cont : ContinuousOn w (Icc u v)) (hw_nonneg : ∀ t ∈ Icc u v, 0 ≤ w t)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc u v) (hw_pos : 0 < w x₀) :
    0 < ∫ t in u..v, (t - u) * w t := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousOn_iff.mp hw_cont x₀ hx₀ (w x₀ / 2) (half_pos hw_pos)
  set d : ℝ := min (δ / 2) ((v - u) / 4)
  have hd_pos : 0 < d := lt_min (half_pos hδ_pos) (by linarith)
  have hd_lt_δ : d < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hd_le_q : d ≤ (v - u) / 4 := min_le_right _ _
  have hc_exists : ∃ c ∈ Ioo u v, |c - x₀| < δ := by
    by_cases hmid : x₀ ≤ (u + v) / 2
    · exact ⟨x₀ + d, ⟨by linarith [hx₀.1], by linarith⟩, by simpa [abs_of_pos hd_pos] using hd_lt_δ⟩
    · refine ⟨x₀ - d, ⟨by linarith, by linarith [hx₀.2]⟩, ?_⟩
      rw [show x₀ - d - x₀ = -d by ring, abs_neg, abs_of_pos hd_pos]; exact hd_lt_δ
  obtain ⟨c, hc_mem, hc_dist⟩ := hc_exists
  have hwc_pos : 0 < w c := by
    have hdist : |w c - w x₀| < w x₀ / 2 := by
      simpa [Real.dist_eq] using
        hδ c (Ioo_subset_Icc_self hc_mem) (by simpa [Real.dist_eq] using hc_dist)
    linarith [(abs_lt.mp hdist).1]
  refine intervalIntegral.integral_pos huv
    (((continuous_id.sub continuous_const).continuousOn).mul hw_cont)
    (fun t ht ↦ mul_nonneg (sub_nonneg.mpr (le_of_lt ht.1)) (hw_nonneg t (Ioc_subset_Icc_self ht)))
    ⟨c, Ioo_subset_Icc_self hc_mem, mul_pos (sub_pos.mpr hc_mem.1) hwc_pos⟩

private lemma exists_panel_mem {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 0 < J)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ j : Fin J,
      x ∈ Icc (a + (j.val : ℝ) * rightEndpointStep a b J) (rightEndpointNode a b J j) := by
  have hh : 0 < rightEndpointStep a b J := rightEndpointStep_pos hab hJ
  by_cases hxb : x = b
  · refine ⟨⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩, ?_⟩
    rw [hxb, rightEndpointNode_last hJ]
    exact ⟨(rightPanel_bounds hab.le ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩).2.1.trans
      (by rw [rightEndpointNode_last hJ]), le_rfl⟩
  · set q : ℝ := (x - a) / rightEndpointStep a b J
    have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) hh.le
    have hq_lt : q < (J : ℝ) := by
      rw [div_lt_iff₀ hh, natCast_mul_rightEndpointStep hJ]
      linarith [lt_of_le_of_ne hx.2 hxb]
    have hk_lt : ⌊q⌋₊ < J := by
      rw [← Nat.cast_lt (α := ℝ)]; exact lt_of_le_of_lt (Nat.floor_le hq_nonneg) hq_lt
    refine ⟨⟨⌊q⌋₊, hk_lt⟩, ?_, ?_⟩
    · have hle := mul_le_mul_of_nonneg_right (Nat.floor_le hq_nonneg) hh.le
      rw [div_mul_cancel₀ _ hh.ne'] at hle; linarith
    · rw [rightEndpointNode_def]
      have hle := mul_le_mul_of_nonneg_right
        (show q ≤ ((⌊q⌋₊ + 1 : ℕ) : ℝ) by exact_mod_cast (Nat.lt_floor_add_one q).le) hh.le
      rw [div_mul_cancel₀ _ hh.ne'] at hle; linarith

private lemma sum_panel_weighted_pos {a b : ℝ} {J : ℕ} {w : ℝ → ℝ} (hab : a < b) (hJ : 0 < J)
    (hw_cont : ContinuousOn w (Icc a b)) (hw_nonneg : ∀ t ∈ Icc a b, 0 ≤ w t)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hw_pos : 0 < w x₀) :
    0 < ∑ j : Fin J,
      ∫ t in (a + (j.val : ℝ) * rightEndpointStep a b J)..(rightEndpointNode a b J j),
        (t - (a + (j.val : ℝ) * rightEndpointStep a b J)) * w t := by
  obtain ⟨j₀, hj₀⟩ := exists_panel_mem hab hJ hx₀
  refine Finset.sum_pos' (fun j _ ↦ intervalIntegral.integral_nonneg
    (rightPanel_bounds hab.le j).2.1 fun t ht ↦
      mul_nonneg (sub_nonneg.mpr ht.1) (hw_nonneg t (rightPanel_Icc_subset hab.le j ht)))
    ⟨j₀, Finset.mem_univ j₀, integral_mul_sub_left_pos
      (by linarith [rightPanel_width a b J j₀, rightEndpointStep_pos hab hJ])
      (hw_cont.mono (rightPanel_Icc_subset hab.le j₀))
      (fun t ht ↦ hw_nonneg t (rightPanel_Icc_subset hab.le j₀ ht)) hj₀ hw_pos⟩

/-- **Weighted mean-value residual representation on $[a, b]$**: for $a < b$, $J > 0$, and $f$
differentiable on $[a, b]$ with continuous derivative $f'$, there exists an interior point
$\eta \in (a, b)$ such that
$\int_{[a, b]} f(t)\,dt - Q_J^R(f; a, b) = -\frac{(b - a) h}{2} f'(\eta)$,
where $h = (b - a)/J$. -/
theorem exists_compositeRightEndpointResidual_eq {a b : ℝ} {J : ℕ} {f f' : ℝ → ℝ}
    (hab : a < b) (hJ : 0 < J)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hcont' : ContinuousOn f' (Icc a b)) :
    ∃ η ∈ Ioo a b,
      compositeRightEndpointResidual a b J f =
        -((b - a) * rightEndpointStep a b J / 2) * f' η := by
  set h : ℝ := rightEndpointStep a b J
  set W : ℝ := (b - a) * h / 2
  set I : ℝ := ∑ j : Fin J,
    ∫ t in (a + (j.val : ℝ) * h)..(rightEndpointNode a b J j), (t - (a + (j.val : ℝ) * h)) * f' t
  have hW_pos : 0 < W := mul_pos (sub_pos.mpr hab) (rightEndpointStep_pos hab hJ) |> half_pos
  have hres : compositeRightEndpointResidual a b J f = -I :=
    compositeRightEndpointResidual_eq_neg_sum_integral hab.le hJ hderiv hcont'
  have hW_sum : W = ∑ j : Fin J,
      ∫ t in (a + (j.val : ℝ) * h)..(rightEndpointNode a b J j), (t - (a + (j.val : ℝ) * h)) :=
    (sum_panel_weight_eq hJ).symm
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hcont'
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont'
  rcases eq_or_lt_of_le (hxmin hxmax_mem) with hconst | hlt
  · have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hval : ∀ t ∈ Icc a b, f' t = f' ((a + b) / 2) := fun t ht ↦
      le_antisymm ((hxmax ht).trans (hconst.symm.trans_le (hxmin hmid)))
        ((hxmax hmid).trans (hconst.symm.trans_le (hxmin ht)))
    have hI_eq : I = W * f' ((a + b) / 2) := by
      rw [hW_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (rightPanel_bounds hab.le j).2.1] at ht
      rw [hval t (rightPanel_Icc_subset hab.le j ht)]
    rw [hres, hI_eq]; ring
  · set A : ℝ := I / W
    have hI_sub_mul : ∀ c : ℝ,
        I - W * c = ∑ j : Fin J,
          ∫ t in (a + (j.val : ℝ) * h)..(rightEndpointNode a b J j),
            (t - (a + (j.val : ℝ) * h)) * (f' t - c) := fun c ↦ by
      rw [hW_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hint1 : IntervalIntegrable (fun t ↦ (t - (a + (j.val : ℝ) * h)) * f' t) volume
          (a + (j.val : ℝ) * h) (rightEndpointNode a b J j) :=
        (show ContinuousOn (fun t ↦ (t - (a + (j.val : ℝ) * h)) * f' t)
            (uIcc (a + (j.val : ℝ) * h) (rightEndpointNode a b J j)) by
          rw [uIcc_of_le (rightPanel_bounds hab.le j).2.1]
          exact ((continuous_id.sub continuous_const).continuousOn).mul
            (hcont'.mono (rightPanel_Icc_subset hab.le j))).intervalIntegrable
      have hint2 : IntervalIntegrable (fun t ↦ (t - (a + (j.val : ℝ) * h)) * c) volume
          (a + (j.val : ℝ) * h) (rightEndpointNode a b J j) :=
        ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hmin_lt_A : f' xmin < A := by
      rw [lt_div_iff₀ hW_pos]
      have hpos : 0 < I - W * f' xmin := by
        rw [hI_sub_mul (f' xmin)]
        exact sum_panel_weighted_pos (w := fun t ↦ f' t - f' xmin) hab hJ
          (hcont'.sub continuousOn_const) (fun t ht ↦ sub_nonneg.mpr (hxmin ht)) hxmax_mem
          (sub_pos.mpr hlt)
      linarith
    have hA_lt_max : A < f' xmax := by
      rw [div_lt_iff₀ hW_pos]
      have hpos : 0 < W * f' xmax - I := by
        have hneg : W * f' xmax - I = ∑ j : Fin J,
            ∫ t in (a + (j.val : ℝ) * h)..(rightEndpointNode a b J j),
              (t - (a + (j.val : ℝ) * h)) * (f' xmax - f' t) := by
          rw [show W * f' xmax - I = -(I - W * f' xmax) by ring, hI_sub_mul (f' xmax),
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun t _ ↦ by ring
        rw [hneg]
        exact sum_panel_weighted_pos (w := fun t ↦ f' xmax - f' t) hab hJ
          (continuousOn_const.sub hcont') (fun t ht ↦ sub_nonneg.mpr (hxmax ht)) hxmin_mem
          (sub_pos.mpr hlt)
      linarith
    have hη_exists : ∃ η ∈ Ioo a b, f' η = A := by
      rcases lt_trichotomy xmin xmax with hord | heq | hord
      · obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Ioo hord.le
          (hcont'.mono (Icc_subset_Icc hxmin_mem.1 hxmax_mem.2)) ⟨hmin_lt_A, hA_lt_max⟩
        exact ⟨η, Ioo_subset_Ioo hxmin_mem.1 hxmax_mem.2 hη_mem, hη_eq⟩
      · exact absurd (heq ▸ hlt) (lt_irrefl _)
      · obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Ioo' hord.le
          (hcont'.mono (Icc_subset_Icc hxmax_mem.1 hxmin_mem.2)) ⟨hmin_lt_A, hA_lt_max⟩
        exact ⟨η, Ioo_subset_Ioo hxmax_mem.1 hxmin_mem.2 hη_mem, hη_eq⟩
    obtain ⟨η, hη_mem, hη_eq⟩ := hη_exists
    exact ⟨η, hη_mem, by rw [hres, hη_eq, neg_mul, mul_div_cancel₀ _ hW_pos.ne']⟩

/-- **Weighted mean-value residual representation on $[0, T]$**: for $T > 0$, $J > 0$, and $f$
differentiable on $[0, T]$ with continuous derivative $f'$, there exists $\eta \in (0, T)$ such
that
$\int_{[0, T]} f(t)\,dt - Q_J^R(f; 0, T) = -\frac{T \Delta t}{2} f'(\eta)$,
where $\Delta t = T / J$. -/
theorem exists_rightEndpointQuadratureResidual_eq {T : ℝ} {J : ℕ} {f f' : ℝ → ℝ}
    (hT : 0 < T) (hJ : 0 < J)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hcont' : ContinuousOn f' (Icc 0 T)) :
    ∃ η ∈ Ioo 0 T,
      rightEndpointQuadratureResidual T J f = -(T * uniformTimeStep T J / 2) * f' η := by
  simpa [rightEndpointQuadratureResidual_def] using
    exists_compositeRightEndpointResidual_eq hT hJ hderiv hcont'

/-! ### $C^1$ and Lipschitz Error Bounds -/

/-- Single-panel Lipschitz right-endpoint error bound on $[u, v]$ ($u \le v$):
$|\int_u^v f(t)\,dt - (v - u) f(v)| \le L (v - u)^2 / 2$. -/
theorem abs_single_panel_rightEndpoint_le_of_lip {u v L : ℝ} {f : ℝ → ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Icc u v)) (hlip : ∀ t ∈ Icc u v, |f t - f v| ≤ L * (v - t)) :
    |(∫ t in u..v, f t) - (v - u) * f v| ≤ L * (v - u) ^ 2 / 2 := by
  have hint_f : IntervalIntegrable f volume u v := by
    rw [← uIcc_of_le huv] at hcont; exact hcont.intervalIntegrable
  rw [show (∫ t in u..v, f t) - (v - u) * f v = ∫ t in u..v, (f t - f v) by
    rw [intervalIntegral.integral_sub hint_f intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]]
  have hlin : ∫ t in u..v, (v - t) = (v - u) ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s) v (a := u) (b := v)
    rw [sub_self, integral_id] at h; linarith
  exact ((intervalIntegral.abs_integral_le_integral_abs huv).trans
    (intervalIntegral.integral_mono_on huv (hint_f.sub intervalIntegrable_const).abs
      ((by fun_prop : Continuous (fun t : ℝ ↦ L * (v - t))).intervalIntegrable u v) hlip)).trans_eq
    (by rw [intervalIntegral.integral_const_mul, hlin]; ring)

/-- Single-panel $C^1$ right-endpoint error bound on $[u, v]$ ($u \le v$) via `HasDerivAt`:
$|\int_u^v f(t)\,dt - (v - u) f(v)| \le M (v - u)^2 / 2$. -/
theorem abs_single_panel_rightEndpoint_le_of_hasDerivAt {u v M : ℝ} {f f' : ℝ → ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Icc u v))
    (hderiv : ∀ t ∈ Ioo u v, HasDerivAt f (f' t) t) (hbound : ∀ η ∈ Ioo u v, |f' η| ≤ M) :
    |(∫ t in u..v, f t) - (v - u) * f v| ≤ M * (v - u) ^ 2 / 2 := by
  refine abs_single_panel_rightEndpoint_le_of_lip huv hcont fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.2 with rfl | htv
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' htv
      (hcont.mono (Icc_subset_Icc_left ht.1)) (fun s hs ↦ hderiv s (Ioo_subset_Ioo_left ht.1 hs))
    have hdiff : f t - f v = -(f' c * (v - t)) := by
      linarith [show f v - f t = f' c * (v - t) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr htv.ne')]]
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr htv)]
    exact mul_le_mul_of_nonneg_right (hbound c (Ioo_subset_Ioo_left ht.1 hc)) (sub_nonneg.mpr ht.2)

/-- Composite pointwise-Lipschitz right-endpoint error bound on $[a, b]$ ($a \le b$, $J > 0$). -/
theorem abs_compositeRightEndpointResidual_le_of_lip {a b L : ℝ} {J : ℕ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b))
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    |compositeRightEndpointResidual a b J f| ≤
      L * ((b - a) * rightEndpointStep a b J / 2) :=
  abs_compositeRightEndpointResidual_le_of_panel hab hJ hcont fun j ↦ by
    have hle := (rightPanel_bounds hab j).2.1
    have hsub := rightPanel_Icc_subset hab j
    exact (abs_single_panel_rightEndpoint_le_of_lip hle (hcont.mono hsub) fun t ht ↦ by
      have h1 := hlip t (hsub ht) (rightEndpointNode a b J j) (hsub ⟨hle, le_rfl⟩)
      rw [abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1; exact h1).trans_eq
      (by rw [rightPanel_width])

/-- **Composite $C^1$ right-endpoint error bound on $[a, b]$** ($a \le b$, $J > 0$) via
`HasDerivAt`:
$|\int_{[a, b]} f(t)\,dt - Q_J^R(f; a, b)| \le M \cdot \frac{(b - a) h}{2}$.
Continuity of $f'$ is not required, and $a = b$ is handled without requiring $M \ge 0$. -/
theorem abs_compositeRightEndpointResidual_le_of_hasDerivAt {a b M : ℝ} {J : ℕ} {f f' : ℝ → ℝ}
    (hab : a ≤ b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hbound : ∀ η ∈ Ioo a b, |f' η| ≤ M) :
    |compositeRightEndpointResidual a b J f| ≤ M * ((b - a) * rightEndpointStep a b J / 2) := by
  by_cases hEq : a = b
  · subst hEq; simp
  · exact abs_compositeRightEndpointResidual_le_of_panel hab hJ hcont fun j ↦
      (abs_single_panel_rightEndpoint_le_of_hasDerivAt (rightPanel_bounds hab j).2.1
        (hcont.mono (rightPanel_Icc_subset hab j))
        (fun t ht ↦ hderiv t (rightPanel_Ioo_subset hab j ht))
        (fun η hη ↦ hbound η (rightPanel_Ioo_subset hab j hη))).trans_eq
        (by rw [rightPanel_width])

/-- **Composite $C^1$ right-endpoint error bound on $[a, b]$** ($a \le b$, $J > 0$) via
`ContDiffOn ℝ 1`. -/
theorem abs_compositeRightEndpointResidual_le_of_contDiffOn_one {a b M : ℝ} {J : ℕ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hJ : 0 < J) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hbound : ∀ η ∈ Ioo a b, |deriv f η| ≤ M) :
    |compositeRightEndpointResidual a b J f| ≤ M * ((b - a) * rightEndpointStep a b J / 2) :=
  abs_compositeRightEndpointResidual_le_of_hasDerivAt hab hJ hf.continuousOn
    (fun _ hx ↦ ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero).hasDerivAt)
    hbound

/-- **Composite $C^1$ right-endpoint error bound on $[0, T]$** ($0 \le T$, $J > 0$) via
`HasDerivAt`:
$|\int_{[0, T]} f(t)\,dt - Q_J^R(f; 0, T)| \le M \cdot \frac{T \Delta t}{2}$. -/
theorem abs_rightEndpointQuadratureResidual_le_of_hasDerivAt {T M : ℝ} {J : ℕ} {f f' : ℝ → ℝ}
    (hT : 0 ≤ T) (hJ : 0 < J) (hcont : ContinuousOn f (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t) (hbound : ∀ η ∈ Ioo 0 T, |f' η| ≤ M) :
    |rightEndpointQuadratureResidual T J f| ≤ M * (T * uniformTimeStep T J / 2) := by
  simpa [rightEndpointQuadratureResidual_def] using
    abs_compositeRightEndpointResidual_le_of_hasDerivAt hT hJ hcont hderiv hbound

/-- **Composite $C^1$ right-endpoint error bound on $[0, T]$** ($0 \le T$, $J > 0$) via
`ContDiffOn ℝ 1`. -/
theorem abs_rightEndpointQuadratureResidual_le_of_contDiffOn_one {T M : ℝ} {J : ℕ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hJ : 0 < J) (hf : ContDiffOn ℝ 1 f (Icc 0 T))
    (hbound : ∀ η ∈ Ioo 0 T, |deriv f η| ≤ M) :
    |rightEndpointQuadratureResidual T J f| ≤ M * (T * uniformTimeStep T J / 2) := by
  simpa [rightEndpointQuadratureResidual_def] using
    abs_compositeRightEndpointResidual_le_of_contDiffOn_one hT hJ hf hbound

/-- **Lipschitz right-endpoint error bound on $[a, b]$** ($a \le b$, $J > 0$): if $f$ is
$K$-Lipschitz on $[a, b]$, then
$|\int_{[a, b]} f(t)\,dt - Q_J^R(f; a, b)| \le K \cdot \frac{(b - a) h}{2}$. -/
theorem abs_compositeRightEndpointResidual_le_of_lipschitzOnWith {a b : ℝ} {J : ℕ} {K : NNReal}
    {f : ℝ → ℝ} (hab : a ≤ b) (hJ : 0 < J) (hlip : LipschitzOnWith K f (Icc a b)) :
    |compositeRightEndpointResidual a b J f| ≤
      (K : ℝ) * ((b - a) * rightEndpointStep a b J / 2) :=
  abs_compositeRightEndpointResidual_le_of_lip hab hJ hlip.continuousOn fun x hx y hy ↦ by
    simpa [Real.dist_eq] using hlip.dist_le_mul x hx y hy

/-- **Lipschitz right-endpoint error bound on $[0, T]$** ($0 \le T$, $J > 0$): if $f$ is
$K$-Lipschitz on $[0, T]$, then
$|\int_{[0, T]} f(t)\,dt - Q_J^R(f; 0, T)| \le K \cdot \frac{T \Delta t}{2}$. -/
theorem abs_rightEndpointQuadratureResidual_le_of_lipschitzOnWith {T : ℝ} {J : ℕ} {K : NNReal}
    {f : ℝ → ℝ} (hT : 0 ≤ T) (hJ : 0 < J) (hlip : LipschitzOnWith K f (Icc 0 T)) :
    |rightEndpointQuadratureResidual T J f| ≤ (K : ℝ) * (T * uniformTimeStep T J / 2) := by
  simpa [rightEndpointQuadratureResidual_def] using
    abs_compositeRightEndpointResidual_le_of_lipschitzOnWith hT hJ hlip

/-! ### Exactness and Sharpness Witnesses -/

/-- **Linear sharpness witness on $[a, b]$**: for $a \le b$ and $J > 0$, the identity function
$f(t) = t$ (with $f' \equiv 1$) has exact residual $-\frac{(b - a) h}{2}$, saturating the
constant $1/2$. -/
theorem compositeRightEndpointResidual_id {a b : ℝ} {J : ℕ} (hab : a ≤ b) (hJ : 0 < J) :
    compositeRightEndpointResidual a b J id = -((b - a) * rightEndpointStep a b J / 2) := by
  rw [compositeRightEndpointResidual_eq_neg_sum_integral (f' := fun _ ↦ 1) hab hJ
    (fun t _ ↦ hasDerivAt_id t) continuousOn_const]
  simp_rw [mul_one]
  rw [sum_panel_weight_eq hJ]

/-- **Linear sharpness witness on $[0, T]$**: for $0 \le T$ and $J > 0$,
$\int_{[0, T]} t\,dt - Q_J^R(\mathrm{id}; 0, T) = -\frac{T \Delta t}{2}$. -/
theorem rightEndpointQuadratureResidual_id {T : ℝ} {J : ℕ} (hT : 0 ≤ T) (hJ : 0 < J) :
    rightEndpointQuadratureResidual T J id = -(T * uniformTimeStep T J / 2) := by
  simpa [rightEndpointQuadratureResidual_def] using compositeRightEndpointResidual_id hT hJ

/-- For $a < b$ and $J > 0$, the right-endpoint residual on $f(t) = t$ is strictly negative. -/
theorem compositeRightEndpointResidual_id_neg {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 0 < J) :
    compositeRightEndpointResidual a b J id < 0 := by
  rw [compositeRightEndpointResidual_id hab.le hJ]
  linarith [mul_pos (sub_pos.mpr hab) (rightEndpointStep_pos hab hJ)]

/-- For $T > 0$ and $J > 0$, the $[0, T]$ right-endpoint residual on $f(t) = t$ is strictly
negative. -/
theorem rightEndpointQuadratureResidual_id_neg {T : ℝ} {J : ℕ} (hT : 0 < T) (hJ : 0 < J) :
    rightEndpointQuadratureResidual T J id < 0 :=
  compositeRightEndpointResidual_id_neg hT hJ

/-- Exact saturation of the $1/2$ error constant on $[a, b]$ ($a \le b$, $J > 0$) by $f(t) = t$. -/
theorem abs_compositeRightEndpointResidual_id {a b : ℝ} {J : ℕ} (hab : a ≤ b) (hJ : 0 < J) :
    |compositeRightEndpointResidual a b J id| = (b - a) * rightEndpointStep a b J / 2 := by
  rw [compositeRightEndpointResidual_id hab hJ, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (rightEndpointStep_nonneg hab))
      (by norm_num))]

/-- Exact saturation of the $1/2$ error constant on $[0, T]$ ($0 \le T$, $J > 0$) by $f(t) = t$. -/
theorem abs_rightEndpointQuadratureResidual_id {T : ℝ} {J : ℕ} (hT : 0 ≤ T) (hJ : 0 < J) :
    |rightEndpointQuadratureResidual T J id| = T * uniformTimeStep T J / 2 := by
  simpa [rightEndpointQuadratureResidual_def] using abs_compositeRightEndpointResidual_id hT hJ

end Quadrature

end
