module

public import PaperLib.Topology.ConstrainedRoughPaths.ChenGroup
public import Mathlib.Probability.Process.Kolmogorov
public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Directional
public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Uniform

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Dyadic Itô and Stratonovich Step-Two Lifts, Kolmogorov Brownian Scaling, and Drift Shifts

This module introduces the discrete dyadic left-point Itô and midpoint/trapezoidal Stratonovich
step-two matrix approximants, the antisymmetric dyadic Lévy area approximant, and the
Itô–Stratonovich drift-area shift on step-two rough paths, and establishes the exact even-moment
Gaussian scaling and Kolmogorov $(2m, m)$-regularity of pre-Brownian motion alongside the pathwise
Stratonovich geometric shuffle identity, quadratic-covariation defect, and Chen shift invariance.

## Main declarations

* `RoughPath.matrixOuterProd`, `RoughPath.matrixTransposeLinearMap`, `RoughPath.nnrealDyadicNode`,
  `RoughPath.dyadicItoStepTwo`, `RoughPath.dyadicStratStepTwo`, `RoughPath.dyadicLevyArea`,
  `RoughPath.driftAreaShift`.
* `ProbabilityTheory.IsPreBrownianReal.integral_abs_sub_pow_two_mul`,
  `ProbabilityTheory.IsPreBrownianReal.isKolmogorovProcess_two_mul`,
  `ProbabilityTheory.exists_kolmogorov_exponent_gt_of_lt_one_half`,
  `ProbabilityTheory.IsPreBrownianReal.div_le_one_half_of_integral_abs_sub_rpow_le`,
  `ProbabilityTheory.IsPreBrownianReal.not_one_half_lt_div_of_integral_abs_sub_rpow_le`.
* `RoughPath.dyadicStratStepTwo_add_swap`, `RoughPath.isGeometricStepTwo_dyadicStratStepTwo`,
  `RoughPath.dyadicStratStepTwo_diag`, `RoughPath.dyadicStratStepTwo_sub_dyadicItoStepTwo`,
  `RoughPath.dyadicStratStepTwo_sub_dyadicItoStepTwo_diag_eq_quadraticSum`,
  `RoughPath.dyadicLevyArea_eq_sub_dyadicItoStepTwo`,
  `RoughPath.isAntisymmetricStepTwo_dyadicLevyArea`,
  `RoughPath.isChenMultiplicative_driftAreaShift_iff`,
  `RoughPath.isGeometricStepTwo_driftAreaShift_neg_iff`.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal Nat Topology
namespace RoughPath

/-- Coordinate-free outer-product $\mathbb{R}$-bilinear map $(u, v) \mapsto u v^{\mathsf{T}}$. -/
def matrixOuterProd (ι : Type*) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ Matrix.of fun i j ↦ u i * v j)
    (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp [mul_assoc])
    (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp [mul_left_comm])

/-- Definitional expansion of `RoughPath.matrixOuterProd`. -/
theorem matrixOuterProd_def (ι : Type*) (u v : ι → ℝ) :
    matrixOuterProd ι u v = Matrix.of fun i j ↦ u i * v j := rfl

/-- Entrywise evaluation of `RoughPath.matrixOuterProd`. -/
@[simp, grind =] theorem matrixOuterProd_apply (ι : Type*) (u v : ι → ℝ) (i j : ι) :
    matrixOuterProd ι u v i j = u i * v j := rfl

/-- Matrix transposition $M \mapsto M^{\mathsf{T}}$ as an $\mathbb{R}$-linear endomorphism. -/
def matrixTransposeLinearMap (ι : Type*) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap

/-- Definitional expansion of `RoughPath.matrixTransposeLinearMap`. -/
theorem matrixTransposeLinearMap_def (ι : Type*) :
    matrixTransposeLinearMap ι = (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap := rfl

/-- Entrywise evaluation of `RoughPath.matrixTransposeLinearMap`. -/
@[simp, grind =] theorem matrixTransposeLinearMap_apply (ι : Type*) (M : Matrix ι ι ℝ) (i j : ι) :
    matrixTransposeLinearMap ι M i j = M j i := rfl

/-- Transpose compatibility $\sigma(B(u, v)) = B(v, u)$ for `RoughPath.matrixOuterProd`. -/
theorem matrixTransposeLinearMap_matrixOuterProd (ι : Type*) (u v : ι → ℝ) :
    matrixTransposeLinearMap ι (matrixOuterProd ι u v) = matrixOuterProd ι v u := by
  ext; simp [mul_comm]

/-- Level-$n$ dyadic grid node $t^{(n)}_k = s + k \cdot 2^{-n}(t - s)$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def nnrealDyadicNode (n : ℕ) (s t : ℝ≥0) (k : Fin (2 ^ n + 1)) : ℝ≥0 :=
  s + (k : ℝ≥0) * ((t - s) / (2 : ℝ≥0) ^ n)

/-- Definitional expansion of `RoughPath.nnrealDyadicNode`. -/
theorem nnrealDyadicNode_def (n : ℕ) (s t : ℝ≥0) (k : Fin (2 ^ n + 1)) :
    nnrealDyadicNode n s t k = s + (k : ℝ≥0) * ((t - s) / (2 : ℝ≥0) ^ n) := rfl

/-- Initial node evaluation of `RoughPath.nnrealDyadicNode`. -/
@[simp, grind =] theorem nnrealDyadicNode_zero (n : ℕ) (s t : ℝ≥0) :
    nnrealDyadicNode n s t 0 = s := by simp [nnrealDyadicNode]

/-- For $s \le t$ in $\mathbb{R}_{\ge 0}$, the last node of `RoughPath.nnrealDyadicNode` is $t$. -/
@[simp, grind =] theorem nnrealDyadicNode_last (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    nnrealDyadicNode n s t (Fin.last (2 ^ n)) = t := by
  rw [nnrealDyadicNode_def, Fin.val_last, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (pow_ne_zero n two_ne_zero), add_tsub_cancel_of_le hst]

/-- `RoughPath.nnrealDyadicNode n s t` is monotone in $k$. -/
theorem monotone_nnrealDyadicNode (n : ℕ) (s t : ℝ≥0) : Monotone (nnrealDyadicNode n s t) :=
  fun _ _ hk ↦ add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) zero_le) s

/-- Every dyadic node of `RoughPath.nnrealDyadicNode n s t` is at least $s$. -/
theorem le_nnrealDyadicNode (n : ℕ) (s t : ℝ≥0) (k : Fin (2 ^ n + 1)) :
    s ≤ nnrealDyadicNode n s t k := by
  simpa only [nnrealDyadicNode_zero] using monotone_nnrealDyadicNode n s t (Fin.zero_le k)

/-- Coercion of `RoughPath.nnrealDyadicNode` to $\mathbb{R}$ when $s \le t$. -/
theorem coe_nnrealDyadicNode (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (k : Fin (2 ^ n + 1)) :
    (nnrealDyadicNode n s t k : ℝ) = (s : ℝ) + (k : ℝ) * (((t : ℝ) - (s : ℝ)) / (2 : ℝ) ^ n) := by
  rw [nnrealDyadicNode_def]; push_cast [NNReal.coe_sub hst]; rfl

/-- Step length $(t^{(n)}_{k+1} - t^{(n)}_k) = 2^{-n}(t - s)$ in $\mathbb{R}$ when $s \le t$. -/
theorem coe_nnrealDyadicNode_succ_sub (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (k : Fin (2 ^ n)) :
    (nnrealDyadicNode n s t k.succ : ℝ) - (nnrealDyadicNode n s t k.castSucc : ℝ) =
      ((t : ℝ) - (s : ℝ)) / (2 : ℝ) ^ n := by
  rw [coe_nnrealDyadicNode n hst k.succ, coe_nnrealDyadicNode n hst k.castSucc,
    Fin.val_succ, Fin.val_castSucc]; push_cast; ring

/-- Offset $(t^{(n)}_k - s) = k \cdot 2^{-n}(t - s)$ in $\mathbb{R}$ when $s \le t$. -/
theorem coe_nnrealDyadicNode_castSucc_sub (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (k : Fin (2 ^ n)) :
    (nnrealDyadicNode n s t k.castSucc : ℝ) - (s : ℝ) =
      ((k : ℕ) : ℝ) * (((t : ℝ) - (s : ℝ)) / (2 : ℝ) ^ n) := by
  rw [coe_nnrealDyadicNode n hst k.castSucc, Fin.val_castSucc]; ring

/-- Level-$m$ dyadic node embedded into a finer level-$n$ dyadic grid ($m \le n$). -/
theorem nnrealDyadicNode_scale {m n : ℕ} (hmn : m ≤ n) (s t : ℝ≥0) (a : Fin (2 ^ m + 1)) :
    nnrealDyadicNode m s t a = nnrealDyadicNode n s t ⟨a.val * 2 ^ (n - m), by
      have ha := a.isLt; have hp : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hmn]
      have hd : 0 < 2 ^ (n - m) := Nat.two_pow_pos (n - m); nlinarith⟩ := by
  rw [nnrealDyadicNode_def, nnrealDyadicNode_def]; congr 1
  have hp : (2 : ℝ≥0) ^ n = (2 : ℝ≥0) ^ m * (2 : ℝ≥0) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [hp, ← div_div]; push_cast; field_simp

/-- Even-indexed node $2k$ at level $n + 1$ coincides with node $k$ at level $n$. -/
theorem nnrealDyadicNode_succ_even (n : ℕ) (s t : ℝ≥0) (k : Fin (2 ^ n)) :
    nnrealDyadicNode (n + 1) s t ⟨2 * k.val, by have := k.isLt; rw [pow_succ]; omega⟩ =
      nnrealDyadicNode n s t k.castSucc := by
  rw [nnrealDyadicNode_scale (Nat.le_succ n) s t k.castSucc]; congr 1; ext; simp [mul_comm]

/-- Even-indexed node $2k + 2$ at level $n + 1$ coincides with node $k + 1$ at level $n$. -/
theorem nnrealDyadicNode_succ_even_add_two (n : ℕ) (s t : ℝ≥0) (k : Fin (2 ^ n)) :
    nnrealDyadicNode (n + 1) s t ⟨2 * k.val + 2, by have := k.isLt; rw [pow_succ]; omega⟩ =
      nnrealDyadicNode n s t k.succ := by
  rw [nnrealDyadicNode_scale (Nat.le_succ n) s t k.succ]; congr 1; ext; simp; omega

/-- For $p < q$, every level-$q$ dyadic subinterval lies entirely left or right of any level-$p$
midpoint. -/
theorem nnrealDyadicNode_midpoint_separation {p q : ℕ} (hpq : p < q) (s t : ℝ≥0)
    (k : Fin (2 ^ p)) (r : Fin (2 ^ q)) :
    (nnrealDyadicNode (q + 1) s t ⟨2 * r.val + 2, by have := r.isLt; rw [pow_succ]; omega⟩ ≤
      nnrealDyadicNode (p + 1) s t ⟨2 * k.val + 1, by have := k.isLt; rw [pow_succ]; omega⟩) ∨
    (nnrealDyadicNode (p + 1) s t ⟨2 * k.val + 1, by have := k.isLt; rw [pow_succ]; omega⟩ ≤
      nnrealDyadicNode (q + 1) s t ⟨2 * r.val, by have := r.isLt; rw [pow_succ]; omega⟩) := by
  let d : ℕ := 2 ^ (q - (p + 1)); let a : ℕ := r.val / d
  have h1 : d * a + r.val % d = r.val := Nat.div_add_mod r.val d
  have h2 : r.val % d < d := Nat.mod_lt r.val (Nat.two_pow_pos (q - (p + 1)))
  have hd2 : 2 ^ (q + 1 - (p + 1)) = 2 * d := by
    rw [show q + 1 - (p + 1) = (q - (p + 1)) + 1 by omega, pow_succ]; ring
  rw [nnrealDyadicNode_scale (Nat.le_succ_of_le hpq) s t
    ⟨2 * k.val + 1, by have := k.isLt; rw [pow_succ]; omega⟩]
  exact (le_or_gt a (2 * k.val)).imp
    (fun hle ↦ monotone_nnrealDyadicNode (q + 1) s t (Fin.mk_le_mk.mpr (by
      have hm : d * a + d ≤ d * (2 * k.val + 1) := by
        simpa only [Nat.mul_add_one] using Nat.mul_le_mul_left d (Nat.add_le_add_right hle 1)
      dsimp only; rw [hd2, Nat.mul_comm _ (2 * d), Nat.mul_assoc]; omega)))
    (fun hgt ↦ monotone_nnrealDyadicNode (q + 1) s t (Fin.mk_le_mk.mpr (by
      have hm := Nat.mul_le_mul_left d (show 2 * k.val + 1 ≤ a from hgt)
      dsimp only; rw [hd2, Nat.mul_comm _ (2 * d), Nat.mul_assoc]; omega)))

/-- Level-$n$ left-point discrete Itô step-two matrix approximant of $X$ over $[s, t]$. -/
noncomputable def dyadicItoStepTwo {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) : Matrix ι ι ℝ := fun i j ↦ ∑ k : Fin (2 ^ n),
  (X (nnrealDyadicNode n s t k.castSucc) ω i - X s ω i) *
    (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j)

/-- Definitional expansion of `RoughPath.dyadicItoStepTwo`. -/
theorem dyadicItoStepTwo_def {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ) (s t : ℝ≥0) (ω : Ω) :
    dyadicItoStepTwo n X s t ω = fun i j ↦ ∑ k : Fin (2 ^ n),
      (X (nnrealDyadicNode n s t k.castSucc) ω i - X s ω i) *
        (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j) := rfl

/-- Entrywise evaluation of `RoughPath.dyadicItoStepTwo`. -/
@[simp, grind =] theorem dyadicItoStepTwo_apply {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) (i j : ι) : dyadicItoStepTwo n X s t ω i j = ∑ k : Fin (2 ^ n),
      (X (nnrealDyadicNode n s t k.castSucc) ω i - X s ω i) *
        (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j) := rfl

/-- Level-$n$ trapezoidal/piecewise-linear Stratonovich step-two matrix approximant of $X$. -/
noncomputable def dyadicStratStepTwo {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) : Matrix ι ι ℝ := fun i j ↦ ∑ k : Fin (2 ^ n),
  (X (nnrealDyadicNode n s t k.castSucc) ω i - X s ω i + (1 / 2 : ℝ) *
      (X (nnrealDyadicNode n s t k.succ) ω i - X (nnrealDyadicNode n s t k.castSucc) ω i)) *
    (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j)

/-- Definitional expansion of `RoughPath.dyadicStratStepTwo`. -/
theorem dyadicStratStepTwo_def {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ) (s t : ℝ≥0) (ω : Ω) :
    dyadicStratStepTwo n X s t ω = fun i j ↦ ∑ k : Fin (2 ^ n),
      (X (nnrealDyadicNode n s t k.castSucc) ω i - X s ω i + (1 / 2 : ℝ) *
          (X (nnrealDyadicNode n s t k.succ) ω i - X (nnrealDyadicNode n s t k.castSucc) ω i)) *
        (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j) := rfl

/-- Entrywise evaluation of `RoughPath.dyadicStratStepTwo`. -/
@[simp, grind =] theorem dyadicStratStepTwo_apply {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) (i j : ι) : dyadicStratStepTwo n X s t ω i j = ∑ k : Fin (2 ^ n),
      (X (nnrealDyadicNode n s t k.castSucc) ω i - X s ω i + (1 / 2 : ℝ) *
          (X (nnrealDyadicNode n s t k.succ) ω i - X (nnrealDyadicNode n s t k.castSucc) ω i)) *
        (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j) := rfl

/-- Level-$n$ antisymmetric Lévy area matrix approximant of $X$ over $[s, t]$. -/
noncomputable def dyadicLevyArea {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) : Matrix ι ι ℝ :=
  fun i j ↦ (1 / 2 : ℝ) * (dyadicStratStepTwo n X s t ω i j - dyadicStratStepTwo n X s t ω j i)

/-- Definitional expansion of `RoughPath.dyadicLevyArea`. -/
theorem dyadicLevyArea_def {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ) (s t : ℝ≥0) (ω : Ω) :
    dyadicLevyArea n X s t ω = fun i j ↦
      (1 / 2 : ℝ) * (dyadicStratStepTwo n X s t ω i j - dyadicStratStepTwo n X s t ω j i) := rfl

/-- Entrywise evaluation of `RoughPath.dyadicLevyArea`. -/
@[simp, grind =] theorem dyadicLevyArea_apply {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) (i j : ι) : dyadicLevyArea n X s t ω i j =
      (1 / 2 : ℝ) * (dyadicStratStepTwo n X s t ω i j - dyadicStratStepTwo n X s t ω j i) := rfl

/-- Itô–Stratonovich drift-area shift $\mathcal{T}_S(Z)(s, t)$. -/
noncomputable def driftAreaShift {T ι : Type*} (τ : T → ℝ) (S : Matrix ι ι ℝ)
    (Z : T × T → (ι → ℝ) × Matrix ι ι ℝ) (st : T × T) : (ι → ℝ) × Matrix ι ι ℝ :=
  ((Z st).1, (Z st).2 + ((1 / 2 : ℝ) * (τ st.2 - τ st.1)) • S)

/-- Definitional expansion of `RoughPath.driftAreaShift`. -/
theorem driftAreaShift_def {T ι : Type*} (τ : T → ℝ) (S : Matrix ι ι ℝ)
    (Z : T × T → (ι → ℝ) × Matrix ι ι ℝ) (st : T × T) :
    driftAreaShift τ S Z st = ((Z st).1, (Z st).2 + ((1 / 2 : ℝ) * (τ st.2 - τ st.1)) • S) := rfl

/-- Evaluation of `RoughPath.driftAreaShift` on a pair $(s, t)$. -/
@[simp, grind =] theorem driftAreaShift_apply {T ι : Type*} (τ : T → ℝ) (S : Matrix ι ι ℝ)
    (Z : T × T → (ι → ℝ) × Matrix ι ι ℝ) (s t : T) : driftAreaShift τ S Z (s, t) =
      ((Z (s, t)).1, (Z (s, t)).2 + ((1 / 2 : ℝ) * (τ t - τ s)) • S) := rfl

/-- First-level component of `RoughPath.driftAreaShift`. -/
@[simp, grind =] theorem fst_driftAreaShift {T ι : Type*} (τ : T → ℝ) (S : Matrix ι ι ℝ)
    (Z : T × T → (ι → ℝ) × Matrix ι ι ℝ) (st : T × T) :
    (driftAreaShift τ S Z st).1 = (Z st).1 := rfl

/-- Second-level component of `RoughPath.driftAreaShift`. -/
@[simp, grind =] theorem snd_driftAreaShift {T ι : Type*} (τ : T → ℝ) (S : Matrix ι ι ℝ)
    (Z : T × T → (ι → ℝ) × Matrix ι ι ℝ) (st : T × T) :
    (driftAreaShift τ S Z st).2 = (Z st).2 + ((1 / 2 : ℝ) * (τ st.2 - τ st.1)) • S := rfl

end RoughPath
end

public section
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal Nat Topology
namespace ProbabilityTheory
section KolmogorovMoments
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Exact even-moment Gaussian scaling of pre-Brownian increments** for $m \ge 1$. -/
theorem IsPreBrownianReal.integral_abs_sub_pow_two_mul (hW : IsPreBrownianReal W P) {m : ℕ}
    (hm : 1 ≤ m) (s t : ℝ≥0) :
    ∫ ω, |W t ω - W s ω| ^ (2 * m) ∂P = ((2 * m - 1)‼ : ℝ) * |(t : ℝ) - (s : ℝ)| ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have heq : (fun ω ↦ |W t ω - W s ω| ^ (2 * (k + 1))) =
      (fun x : ℝ ↦ (x - 0) ^ (2 * (k + 1))) ∘ (W t - W s) := by ext; simp [pow_mul, sq_abs]
  have hd : ((nnDist t.val s.val : ℝ≥0) : ℝ) = |(t : ℝ) - (s : ℝ)| := Real.dist_eq t s
  rw [heq, (hW.hasLaw_sub t s).integral_comp (by fun_prop),
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal, hd, mul_comm]

/-- **Kolmogorov $(2m, m)$-criterion for pre-Brownian motion** with constant $(2m - 1)!!$. -/
theorem IsPreBrownianReal.isKolmogorovProcess_two_mul (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) {m : ℕ} (hm : 1 ≤ m) :
    IsKolmogorovProcess W P (2 * (m : ℝ)) (m : ℝ) ((2 * m - 1)‼ : ℝ≥0) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  refine IsKolmogorovProcess.mk_of_secondCountableTopology hmeas (fun s t ↦ ?_)
    (mul_pos two_pos hm_pos) hm_pos
  have hint : Integrable (fun ω ↦ |W t ω - W s ω| ^ (2 * m)) P := by
    simpa [Real.norm_eq_abs] using ((hW.hasLaw_sub t s).memLp
      (memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top (2 * m)))).integrable_norm_pow (by omega)
  have hint_eq : ∫⁻ ω, edist (W s ω) (W t ω) ^ (2 * (m : ℝ)) ∂P =
      ENNReal.ofReal (∫ ω, |W t ω - W s ω| ^ (2 * m) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun _ ↦ ?_
    rw [edist_dist, Real.dist_eq, abs_sub_comm,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]; norm_cast
  have hdist : ((nnDist s t : ℝ≥0) : ℝ) = |(t : ℝ) - (s : ℝ)| := by
    change dist (s : ℝ) (t : ℝ) = |(t : ℝ) - (s : ℝ)|; rw [Real.dist_eq, abs_sub_comm]
  rw [hint_eq, hW.integral_abs_sub_pow_two_mul hm s t, ENNReal.ofReal_mul (by positivity),
    eDist_nnDist, ← hdist, ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    ENNReal.rpow_natCast, ← NNReal.coe_natCast, ENNReal.ofReal_coe_nnreal]

/-- **Sub-$1/2$ Kolmogorov–Chentsov exponent attainability** for $\alpha < 1/2$. -/
theorem exists_kolmogorov_exponent_gt_of_lt_one_half {α : ℝ} (hα : α < 1 / 2) :
    ∃ m : ℕ, 2 ≤ m ∧ α < ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
  have hden : 0 < 1 - 2 * α := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - 2 * α)); refine ⟨max 2 k, le_max_left 2 k, ?_⟩
  have hm2 : (2 : ℝ) ≤ (max 2 k : ℕ) := by exact_mod_cast le_max_left 2 k
  have hmul := (div_lt_iff₀ hden).mp (lt_of_lt_of_le hk (Nat.cast_le.mpr (le_max_right 2 k)))
  rw [lt_div_iff₀ (by linarith)]; nlinarith

/-- **Super-$1/2$ Kolmogorov moment impossibility obstruction** on $[0, 1]$ for $p > 0$. -/
theorem IsPreBrownianReal.div_le_one_half_of_integral_abs_sub_rpow_le
    (hW : IsPreBrownianReal W P) {p q C : ℝ} (hp : 0 < p) (hbound : ∀ s t : ℝ≥0, s ≤ 1 → t ≤ 1 →
      ∫ ω, |W t ω - W s ω| ^ p ∂P ≤ C * |(t : ℝ) - (s : ℝ)| ^ q) : q / p ≤ 1 / 2 := by
  by_contra hlt; push Not at hlt
  have hdiff : 0 < q - p / 2 := by linarith [(lt_div_iff₀ hp).mp hlt]
  have hint : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top (μ := 0) (v := 1)
        ).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  let K : ℝ := ∫ x : ℝ, |x| ^ p ∂gaussianReal 0 1
  have hsub : Real.toEReal ⁻¹' Ioo ((1 : ℝ) : EReal) ((2 : ℝ) : EReal) ⊆ Ioc (1 : ℝ) 2 :=
    fun _ hx ↦ ⟨EReal.coe_lt_coe_iff.mp hx.1, (EReal.coe_lt_coe_iff.mp hx.2).le⟩
  have hK : 0 < K := (TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
    (EReal.coe_lt_coe_iff.mpr one_lt_two) hsub).trans_le <| by
      rw [show (gaussianReal 0 1).real (Ioc (1 : ℝ) 2) =
        ∫ _ in Ioc (1 : ℝ) 2, (1 : ℝ) ∂gaussianReal 0 1 by simp]
      exact (setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Ioc
        fun x hx ↦ Real.one_le_rpow (hx.1.le.trans (le_abs_self x)) hp.le).trans
        (setIntegral_le_integral hint (.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg x) p))
  have hscale (t : ℝ≥0) (ht0 : 0 < t) (ht1 : t ≤ 1) : K ≤ C * (t : ℝ) ^ (q - p / 2) := by
    have hlaw : HasLaw (W t - W 0) (gaussianReal 0 t) P := by
      simpa using hW.hasLaw_sub_of_le (zero_le (a := t))
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ √(t : ℝ) * x) = gaussianReal 0 t := by
      rw [gaussianReal_map_const_mul]; simp [Real.sq_sqrt (NNReal.coe_nonneg t)]
    have hpull : (fun x : ℝ ↦ |√(t : ℝ) * x| ^ p) = fun x ↦ (t : ℝ) ^ (p / 2) * |x| ^ p := by
      ext x; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (NNReal.coe_nonneg t)]; ring_nf
    have hint_t : ∫ ω, |W t ω - W 0 ω| ^ p ∂P = (t : ℝ) ^ (p / 2) * K := by
      change ∫ ω, ((fun y : ℝ ↦ |y| ^ p) ∘ (W t - W 0)) ω ∂P = _
      rw [hlaw.integral_comp (by fun_prop), ← hmap, integral_map (by fun_prop) (by fun_prop),
        hpull, integral_const_mul]
    have hb := hbound 0 t (zero_le (a := (1 : ℝ≥0))) ht1
    rw [hint_t, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t), mul_comm] at hb
    have htr : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht0
    have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos htr (p / 2))).mpr hb
    rwa [mul_div_assoc, ← Real.rpow_sub htr] at hdiv
  have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have htend : Tendsto (fun n : ℕ ↦ C * (((1 / 2 : ℝ) ^ (n + 1)) ^ (q - p / 2))) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) ^ (q - p / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hdiff.ne'] using
        (Real.continuousAt_rpow_const 0 (q - p / 2) (Or.inr hdiff.le)).tendsto.comp h0
    simpa only [mul_zero] using hrpow.const_mul C
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 K hK).exists
  have hle := hscale ((1 / 2 : ℝ≥0) ^ (n + 1)) (pow_pos (by norm_num) (n + 1))
    (pow_le_one₀ (by norm_num) (by norm_num))
  push_cast at hle; linarith

/-- Negated form of `IsPreBrownianReal.div_le_one_half_of_integral_abs_sub_rpow_le`. -/
theorem IsPreBrownianReal.not_one_half_lt_div_of_integral_abs_sub_rpow_le
    (hW : IsPreBrownianReal W P) {p q C : ℝ} (hp : 0 < p) (hbound : ∀ s t : ℝ≥0, s ≤ 1 → t ≤ 1 →
      ∫ ω, |W t ω - W s ω| ^ p ∂P ≤ C * |(t : ℝ) - (s : ℝ)| ^ q) : ¬ (1 / 2 < q / p) :=
  not_lt.mpr (hW.div_le_one_half_of_integral_abs_sub_rpow_le hp hbound)

end KolmogorovMoments
end ProbabilityTheory

namespace RoughPath

/-- **Pathwise Stratonovich shuffle identity (entrywise)** for $s \le t$. -/
theorem dyadicStratStepTwo_add_swap {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) (i j : ι) :
    dyadicStratStepTwo n X s t ω i j + dyadicStratStepTwo n X s t ω j i =
      (X t ω i - X s ω i) * (X t ω j - X s ω j) := by
  rw [dyadicStratStepTwo_apply, dyadicStratStepTwo_apply, ← Finset.sum_add_distrib]
  let Y (k : Fin (2 ^ n + 1)) :=
    (X (nnrealDyadicNode n s t k) ω i - X s ω i) * (X (nnrealDyadicNode n s t k) ω j - X s ω j)
  rw [show ∑ k : Fin (2 ^ n), _ = ∑ k : Fin (2 ^ n), (Y k.succ - Y k.castSucc) from
    Finset.sum_congr rfl fun _ _ ↦ by simp only [Y]; ring, Fin.sum_univ_succ_sub_castSucc Y]
  simp [Y, nnrealDyadicNode_last n hst]

/-- **Pathwise Stratonovich geometric locus membership** for $s \le t$. -/
theorem isGeometricStepTwo_dyadicStratStepTwo {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    IsGeometricStepTwo (matrixOuterProd ι) (matrixTransposeLinearMap ι)
      (fun i ↦ X t ω i - X s ω i, dyadicStratStepTwo n X s t ω) := by
  rw [isGeometricStepTwo_iff]; ext i j; exact dyadicStratStepTwo_add_swap n X hst ω i j

/-- **Exact diagonal formula for Stratonovich approximants** when $s \le t$. -/
theorem dyadicStratStepTwo_diag {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) (i : ι) :
    dyadicStratStepTwo n X s t ω i i = (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 := by
  linarith [dyadicStratStepTwo_add_swap n X hst ω i i, sq (X t ω i - X s ω i)]

/-- **Stratonovich–Itô covariation defect**: half the dyadic quadratic-covariation sum. -/
theorem dyadicStratStepTwo_sub_dyadicItoStepTwo {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) (i j : ι) :
    dyadicStratStepTwo n X s t ω i j - dyadicItoStepTwo n X s t ω i j = (1 / 2 : ℝ) *
      ∑ k : Fin (2 ^ n),
        (X (nnrealDyadicNode n s t k.succ) ω i - X (nnrealDyadicNode n s t k.castSucc) ω i) *
          (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j) := by
  rw [dyadicStratStepTwo_apply, dyadicItoStepTwo_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Diagonal bridge to `TauCeti.Probability.quadraticSum`**. -/
theorem dyadicStratStepTwo_sub_dyadicItoStepTwo_diag_eq_quadraticSum {Ω ι : Type*} (n : ℕ)
    (X : ℝ≥0 → Ω → ι → ℝ) (s t : ℝ≥0) (ω : Ω) (i : ι) :
    dyadicStratStepTwo n X s t ω i i - dyadicItoStepTwo n X s t ω i i = (1 / 2 : ℝ) *
      TauCeti.Probability.quadraticSum (fun u ω' ↦ X u ω' i) (nnrealDyadicNode n s t) ω := by
  rw [dyadicStratStepTwo_sub_dyadicItoStepTwo, congrFun
    (TauCeti.Probability.quadraticSum_def (fun u ω' ↦ X u ω' i) (nnrealDyadicNode n s t)) ω]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Agreement of Stratonovich and Itô antisymmetric Lévy areas**. -/
theorem dyadicLevyArea_eq_sub_dyadicItoStepTwo {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) (i j : ι) : dyadicLevyArea n X s t ω i j =
      (1 / 2 : ℝ) * (dyadicItoStepTwo n X s t ω i j - dyadicItoStepTwo n X s t ω j i) := by
  have h1 := dyadicStratStepTwo_sub_dyadicItoStepTwo n X s t ω i j
  have h2 := dyadicStratStepTwo_sub_dyadicItoStepTwo n X s t ω j i
  have hs : (∑ k : Fin (2 ^ n),
        (X (nnrealDyadicNode n s t k.succ) ω i - X (nnrealDyadicNode n s t k.castSucc) ω i) *
          (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j)) =
      ∑ k : Fin (2 ^ n),
        (X (nnrealDyadicNode n s t k.succ) ω j - X (nnrealDyadicNode n s t k.castSucc) ω j) *
          (X (nnrealDyadicNode n s t k.succ) ω i - X (nnrealDyadicNode n s t k.castSucc) ω i) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [dyadicLevyArea_apply]; linarith

/-- Every `RoughPath.dyadicLevyArea` matrix satisfies `RoughPath.IsAntisymmetricStepTwo`. -/
theorem isAntisymmetricStepTwo_dyadicLevyArea {Ω ι : Type*} (n : ℕ) (X : ℝ≥0 → Ω → ι → ℝ)
    (s t : ℝ≥0) (ω : Ω) :
    IsAntisymmetricStepTwo (matrixTransposeLinearMap ι) (dyadicLevyArea n X s t ω) := by
  rw [isAntisymmetricStepTwo_iff]; ext i j
  simp only [Matrix.add_apply, matrixTransposeLinearMap_apply, dyadicLevyArea_apply,
    Matrix.zero_apply]; ring

/-- **Unconditional Chen-multiplicativity invariance of `RoughPath.driftAreaShift`**. -/
theorem isChenMultiplicative_driftAreaShift_iff {T ι : Type*} (τ : T → ℝ) (S : Matrix ι ι ℝ)
    (Z : T × T → (ι → ℝ) × Matrix ι ι ℝ) :
    IsChenMultiplicative (matrixOuterProd ι) (driftAreaShift τ S Z) ↔
      IsChenMultiplicative (matrixOuterProd ι) Z := by
  simp only [isChenMultiplicative_iff]; refine ⟨fun h s u t ↦ ?_, fun h s u t ↦ ?_⟩ <;>
    { have h' := h s u t; ext i j
      · exact congrFun (congrArg Prod.fst h') i
      · have hsnd := congrFun (congrFun (congrArg Prod.snd h') i) j
        simp only [driftAreaShift_apply, snd_chenMul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, matrixOuterProd_apply] at hsnd ⊢; linarith }

/-- **Geometric rigidity of symmetric drift-area shifts** when $\tau(s) \ne \tau(t)$. -/
theorem isGeometricStepTwo_driftAreaShift_neg_iff {T ι : Type*} {τ : T → ℝ} {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) {Z : T × T → (ι → ℝ) × Matrix ι ι ℝ} {s t : T}
    (hZ : IsGeometricStepTwo (matrixOuterProd ι) (matrixTransposeLinearMap ι) (Z (s, t)))
    (hτ : τ s ≠ τ t) : IsGeometricStepTwo (matrixOuterProd ι) (matrixTransposeLinearMap ι)
      (driftAreaShift τ (-S) Z (s, t)) ↔ S = 0 := by
  rw [isGeometricStepTwo_iff] at hZ ⊢
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by simpa [driftAreaShift] using hZ⟩; ext i j
  have hij := congrFun (congrFun h i) j; have hZij := congrFun (congrFun hZ i) j
  have hSij : S j i = S i j := congrFun (congrFun hS i) j
  simp only [driftAreaShift_apply, Matrix.add_apply, matrixTransposeLinearMap_apply,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, mul_neg] at hij
  simp only [Matrix.add_apply, matrixTransposeLinearMap_apply] at hZij; rw [hSij] at hij
  exact (mul_eq_zero.mp (show (τ t - τ s) * S i j = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hτ.symm)

end RoughPath
end
