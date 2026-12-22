/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Vector-Valued Unilateral Shifts and Closed-Range Compactness Lemmas

This module provides two reusable operator-theoretic components:

1. **Vector-valued unilateral shifts** on the square-summable sequence space
   $\ell^2(\mathbb{N}; E)$ (`lp (fun _ : ℕ ↦ E) 2`): the isometric right shift
   `InnerProductSpace.lpRightShift` and contractive left shift `InnerProductSpace.lpLeftShift`,
   their coordinate formulas, powers, kernels, ranges, operator norms, and Hilbert-space adjoint
   duality.
2. **Closed-range and compact-operator structural lemmas** built directly on
   `TauCeti.Analysis.Fredholm.ClosedRange` and `TauCeti.Analysis.Fredholm.Adjoint`: automatic
   closedness of the range when supplemented by a finite-dimensional subspace, and
   finite-dimensionality of any closed range of a compact operator.

## Main declarations

* `InnerProductSpace.lpRightShift`: the isometric unilateral right shift on
  `lp (fun _ : ℕ ↦ E) 2`.
* `InnerProductSpace.lpRightShift_def`, `InnerProductSpace.lpRightShift_apply_zero`,
  `InnerProductSpace.lpRightShift_apply_succ`, `InnerProductSpace.norm_lpRightShift_apply`,
  `InnerProductSpace.opNorm_lpRightShift_le`, `InnerProductSpace.opNorm_lpRightShift_of_nontrivial`,
  `InnerProductSpace.injective_lpRightShift`, `InnerProductSpace.lpRightShift_single`,
  `InnerProductSpace.lpRightShift_pow_apply_add`, `InnerProductSpace.lpRightShift_pow_apply_of_lt`,
  `InnerProductSpace.not_surjective_lpRightShift`, `InnerProductSpace.mem_range_lpRightShift_iff`,
  `InnerProductSpace.isClosed_range_lpRightShift`.
* `InnerProductSpace.lpLeftShift`: the contractive unilateral left shift on
  `lp (fun _ : ℕ ↦ E) 2`.
* `InnerProductSpace.lpLeftShift_def`, `InnerProductSpace.lpLeftShift_apply`,
  `InnerProductSpace.norm_lpLeftShift_apply_le`, `InnerProductSpace.opNorm_lpLeftShift_le`,
  `InnerProductSpace.opNorm_lpLeftShift_of_nontrivial`, `InnerProductSpace.surjective_lpLeftShift`,
  `InnerProductSpace.lpLeftShift_single_zero`, `InnerProductSpace.lpLeftShift_single_succ`,
  `InnerProductSpace.lpLeftShift_comp_lpRightShift`, `InnerProductSpace.lpLeftShift_lpRightShift`,
  `InnerProductSpace.lpRightShift_lpLeftShift_apply_zero`,
  `InnerProductSpace.lpRightShift_lpLeftShift_apply_succ`,
  `InnerProductSpace.not_injective_lpLeftShift`, `InnerProductSpace.mem_ker_lpLeftShift_iff`.
* `InnerProductSpace.inner_lpRightShift_left`, `InnerProductSpace.adjoint_lpRightShift`,
  `InnerProductSpace.adjoint_lpLeftShift`.
* `ContinuousLinearMap.isClosed_range_of_sup_eq_top_of_finiteDimensional`,
  `ContinuousLinearMap.isClosed_range_of_range_sup_eq_top`: closedness of the range of a bounded
  Banach-space operator whose range plus a finite-dimensional subspace spans the codomain.
* `ContinuousLinearMap.finiteDimensional_range_of_isCompact_of_isClosed_range`,
  `ContinuousLinearMap.isClosed_range_iff_finiteDimensional_of_isCompact`: a compact operator with
  closed range has finite-dimensional range.
-/

public section

open scoped ENNReal InnerProductSpace

namespace InnerProductSpace

/-! ### Vector-valued unilateral shifts on `lp (fun _ : ℕ ↦ E) 2` -/

section NormedShift

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private def lpRightShiftFun (c : ℕ → E) : ℕ → E
  | 0 => 0
  | n + 1 => c n

private lemma hasSum_lpRightShiftFun (c : lp (fun _ : ℕ ↦ E) 2) :
    HasSum (fun n : ℕ ↦ ‖lpRightShiftFun c n‖ ^ (2 : ℝ≥0∞).toReal)
      (‖c‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hc := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c
  refine (Nat.succ_injective.hasSum_iff ?_).1 ?_
  · rintro (_ | n) hn
    · simp [lpRightShiftFun]
    · exact (hn ⟨n, rfl⟩).elim
  · convert hc using 1
    ext n
    rfl

private noncomputable def lpRightShiftVec (c : lp (fun _ : ℕ ↦ E) 2) : lp (fun _ : ℕ ↦ E) 2 :=
  ⟨lpRightShiftFun c, memℓp_gen ⟨_, hasSum_lpRightShiftFun c⟩⟩

variable (𝕜 E) in
private noncomputable def lpRightShiftLinearIsometry :
    lp (fun _ : ℕ ↦ E) 2 →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ E) 2 where
  toFun := lpRightShiftVec
  map_add' c d := lp.ext <| funext fun n ↦ by
    rw [FunLike.coe_add, Pi.add_apply]
    cases n <;> simp [lpRightShiftVec, lpRightShiftFun]
  map_smul' a c := lp.ext <| funext fun n ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply]
    cases n <;> simp [lpRightShiftVec, lpRightShiftFun]
  norm_map' c :=
    (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
      (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)).mp
        ((lp.hasSum_norm (by norm_num) (lpRightShiftVec c)).unique (hasSum_lpRightShiftFun c))

variable (𝕜 E) in
/-- The isometric vector-valued unilateral right shift on `lp (fun _ : ℕ ↦ E) 2`, mapping a
sequence `c` to `(0, c 0, c 1, ...)`. -/
noncomputable def lpRightShift :
    lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ E) 2 :=
  (lpRightShiftLinearIsometry 𝕜 E).toContinuousLinearMap

/-- Defining coordinate formula of `InnerProductSpace.lpRightShift`. -/
theorem lpRightShift_def (c : lp (fun _ : ℕ ↦ E) 2) :
    (lpRightShift 𝕜 E c : ℕ → E) = fun n ↦ match n with | 0 => 0 | n + 1 => c n := by
  ext n
  cases n <;> rfl

/-- The zeroth coordinate of `lpRightShift 𝕜 E c` vanishes. -/
@[simp, grind =]
theorem lpRightShift_apply_zero (c : lp (fun _ : ℕ ↦ E) 2) :
    lpRightShift 𝕜 E c 0 = 0 := by
  rw [lpRightShift_def]

/-- The `(n + 1)`-st coordinate of `lpRightShift 𝕜 E c` equals `c n`. -/
@[simp, grind =]
theorem lpRightShift_apply_succ (c : lp (fun _ : ℕ ↦ E) 2) (n : ℕ) :
    lpRightShift 𝕜 E c (n + 1) = c n := by
  rw [lpRightShift_def]

/-- `InnerProductSpace.lpRightShift` preserves the $\ell^2$ norm. -/
@[simp, grind =]
theorem norm_lpRightShift_apply (c : lp (fun _ : ℕ ↦ E) 2) :
    ‖lpRightShift 𝕜 E c‖ = ‖c‖ :=
  (lpRightShiftLinearIsometry 𝕜 E).norm_map c

/-- `InnerProductSpace.lpRightShift` is injective. -/
theorem injective_lpRightShift : Function.Injective (lpRightShift 𝕜 E) :=
  (lpRightShiftLinearIsometry 𝕜 E).injective

/-- The kernel of `InnerProductSpace.lpRightShift` is trivial. -/
@[simp]
theorem ker_lpRightShift : LinearMap.ker (lpRightShift 𝕜 E).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr injective_lpRightShift

/-- `InnerProductSpace.lpRightShift` maps the `n`-th elementary sequence `lp.single 2 n x` to
`lp.single 2 (n + 1) x`. -/
@[simp, grind =]
theorem lpRightShift_single (n : ℕ) (x : E) :
    lpRightShift 𝕜 E (lp.single 2 n x) = lp.single 2 (n + 1) x :=
  lp.ext <| funext fun m ↦ by cases m <;> simp [lp.single_apply, Pi.single_apply]

/-- Applying the `k`-th power of `InnerProductSpace.lpRightShift` shifts coordinates right by `k`.
-/
@[simp, grind =]
theorem lpRightShift_pow_apply_add (k : ℕ) (c : lp (fun _ : ℕ ↦ E) 2) (n : ℕ) :
    ((lpRightShift 𝕜 E ^ k) c : ℕ → E) (n + k) = c n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ← Nat.add_assoc, lpRightShift_apply_succ]
    exact ih

/-- Every coordinate strictly below `k` vanishes after applying the `k`-th power of
`InnerProductSpace.lpRightShift`. -/
theorem lpRightShift_pow_apply_of_lt {k n : ℕ} (c : lp (fun _ : ℕ ↦ E) 2) (h : n < k) :
    ((lpRightShift 𝕜 E ^ k) c : ℕ → E) n = 0 := by
  induction k generalizing n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_apply_eq_comp, lpRightShift_apply_zero]
    | succ m =>
      rw [pow_succ', mul_apply_eq_comp, lpRightShift_apply_succ]
      exact ih (Nat.lt_of_succ_lt_succ h)

/-- Every power of `InnerProductSpace.lpRightShift` is isometric. -/
@[simp]
theorem norm_lpRightShift_pow_apply (k : ℕ) (c : lp (fun _ : ℕ ↦ E) 2) :
    ‖(lpRightShift 𝕜 E ^ k) c‖ = ‖c‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, norm_lpRightShift_apply, ih]

/-- The `k`-th power of `InnerProductSpace.lpRightShift` sends `lp.single 2 n x` to
`lp.single 2 (n + k) x`. -/
@[simp]
theorem lpRightShift_pow_single (k n : ℕ) (x : E) :
    (lpRightShift 𝕜 E ^ k) (lp.single 2 n x) = lp.single 2 (n + k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, lpRightShift_single, Nat.add_assoc]

/-- When `E` is nontrivial, `InnerProductSpace.lpRightShift` is not surjective. -/
theorem not_surjective_lpRightShift [Nontrivial E] :
    ¬ Function.Surjective (lpRightShift 𝕜 E) := by
  intro hsurj
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨c, hc⟩ := hsurj (lp.single 2 0 x)
  have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ E) 2 ↦ f 0) hc
  simp only [lpRightShift_apply_zero, lp.single_apply_self] at h0
  exact hx h0.symm

private def lpLeftShiftFun (c : ℕ → E) (n : ℕ) : E :=
  c (n + 1)

private lemma summable_lpLeftShiftFun (c : lp (fun _ : ℕ ↦ E) 2) :
    Summable (fun n : ℕ ↦ ‖lpLeftShiftFun c n‖ ^ (2 : ℝ≥0∞).toReal) :=
  ((lp.memℓp c).summable (by norm_num)).comp_injective Nat.succ_injective

private noncomputable def lpLeftShiftVec (c : lp (fun _ : ℕ ↦ E) 2) : lp (fun _ : ℕ ↦ E) 2 :=
  ⟨lpLeftShiftFun c, memℓp_gen (summable_lpLeftShiftFun c)⟩

private lemma norm_lpLeftShiftVec_sq_add (c : lp (fun _ : ℕ ↦ E) 2) :
    ‖c 0‖ ^ 2 + ‖lpLeftShiftVec c‖ ^ 2 = ‖c‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum := ((lp.memℓp c).summable hp).tsum_eq_zero_add
  have hL := lp.norm_rpow_eq_tsum hp (lpLeftShiftVec c)
  have hC := lp.norm_rpow_eq_tsum hp c
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simp only [htwo, Real.rpow_natCast] at hsum hL hC
  rw [hC, hL]
  exact hsum.symm

private lemma norm_lpLeftShiftVec_le (c : lp (fun _ : ℕ ↦ E) 2) :
    ‖lpLeftShiftVec c‖ ≤ ‖c‖ := by
  have hsq : ‖lpLeftShiftVec c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    have h0 : 0 ≤ ‖c 0‖ ^ 2 := sq_nonneg _
    linarith [norm_lpLeftShiftVec_sq_add c]
  nlinarith [norm_nonneg (lpLeftShiftVec c), norm_nonneg c]

variable (𝕜 E) in
private noncomputable def lpLeftShiftLinearMap :
    lp (fun _ : ℕ ↦ E) 2 →ₗ[𝕜] lp (fun _ : ℕ ↦ E) 2 where
  toFun := lpLeftShiftVec
  map_add' _ _ := lp.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := lp.ext <| funext fun _ ↦ rfl

variable (𝕜 E) in
/-- The contractive vector-valued unilateral left shift on `lp (fun _ : ℕ ↦ E) 2`, mapping a
sequence `c` to `(c 1, c 2, ...)`. -/
noncomputable def lpLeftShift :
    lp (fun _ : ℕ ↦ E) 2 →L[𝕜] lp (fun _ : ℕ ↦ E) 2 :=
  (lpLeftShiftLinearMap 𝕜 E).mkContinuous 1 fun c ↦ by
    simpa [lpLeftShiftLinearMap] using norm_lpLeftShiftVec_le c

/-- Defining coordinate formula of `InnerProductSpace.lpLeftShift`. -/
theorem lpLeftShift_def (c : lp (fun _ : ℕ ↦ E) 2) :
    (lpLeftShift 𝕜 E c : ℕ → E) = fun n ↦ c (n + 1) := by
  exact rfl

/-- The `n`-th coordinate of `lpLeftShift 𝕜 E c` equals `c (n + 1)`. -/
@[simp, grind =]
theorem lpLeftShift_apply (c : lp (fun _ : ℕ ↦ E) 2) (n : ℕ) :
    lpLeftShift 𝕜 E c n = c (n + 1) := by
  rw [lpLeftShift_def]

/-- Pythagorean decomposition of the squared $\ell^2$ norm into the zeroth coordinate and the left
shift. -/
theorem norm_sq_eq_norm_zero_sq_add_norm_lpLeftShift_sq (c : lp (fun _ : ℕ ↦ E) 2) :
    ‖c‖ ^ 2 = ‖c 0‖ ^ 2 + ‖lpLeftShift 𝕜 E c‖ ^ 2 :=
  (norm_lpLeftShiftVec_sq_add c).symm

/-- `InnerProductSpace.lpLeftShift` is a contraction on `lp (fun _ : ℕ ↦ E) 2`. -/
theorem norm_lpLeftShift_apply_le (c : lp (fun _ : ℕ ↦ E) 2) :
    ‖lpLeftShift 𝕜 E c‖ ≤ ‖c‖ :=
  norm_lpLeftShiftVec_le c

/-- `InnerProductSpace.lpLeftShift` annihilates `lp.single 2 0 x`. -/
@[simp, grind =]
theorem lpLeftShift_single_zero (x : E) :
    lpLeftShift 𝕜 E (lp.single 2 0 x) = 0 :=
  lp.ext <| funext fun n ↦ by simp [lp.single_apply]

/-- `InnerProductSpace.lpLeftShift` maps `lp.single 2 (n + 1) x` to `lp.single 2 n x`. -/
@[simp, grind =]
theorem lpLeftShift_single_succ (n : ℕ) (x : E) :
    lpLeftShift 𝕜 E (lp.single 2 (n + 1) x) = lp.single 2 n x :=
  lp.ext <| funext fun m ↦ by simp [lp.single_apply, Pi.single_apply]

/-- Applying `lpLeftShift` after `lpRightShift` recovers the original sequence. -/
@[simp, grind =]
theorem lpLeftShift_lpRightShift (c : lp (fun _ : ℕ ↦ E) 2) :
    lpLeftShift 𝕜 E (lpRightShift 𝕜 E c) = c :=
  lp.ext <| funext fun _ ↦ by rw [lpLeftShift_apply, lpRightShift_apply_succ]

/-- `InnerProductSpace.lpLeftShift` is a left inverse to `InnerProductSpace.lpRightShift`. -/
@[simp]
theorem lpLeftShift_comp_lpRightShift :
    (lpLeftShift 𝕜 E).comp (lpRightShift 𝕜 E) =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ E) 2) := by
  ext c n
  simp

/-- `InnerProductSpace.lpLeftShift` is surjective. -/
theorem surjective_lpLeftShift : Function.Surjective (lpLeftShift 𝕜 E) :=
  fun c ↦ ⟨lpRightShift 𝕜 E c, lpLeftShift_lpRightShift c⟩

/-- The range of `InnerProductSpace.lpLeftShift` is the entire space. -/
@[simp]
theorem range_lpLeftShift : LinearMap.range (lpLeftShift 𝕜 E).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr surjective_lpLeftShift

/-- Applying `lpRightShift` after `lpLeftShift` zeroes out the zeroth coordinate. -/
theorem lpRightShift_lpLeftShift_apply_zero (c : lp (fun _ : ℕ ↦ E) 2) :
    lpRightShift 𝕜 E (lpLeftShift 𝕜 E c) 0 = 0 :=
  lpRightShift_apply_zero _

/-- Applying `lpRightShift` after `lpLeftShift` preserves all positive-index coordinates. -/
theorem lpRightShift_lpLeftShift_apply_succ (c : lp (fun _ : ℕ ↦ E) 2) (n : ℕ) :
    lpRightShift 𝕜 E (lpLeftShift 𝕜 E c) (n + 1) = c (n + 1) := by
  rw [lpRightShift_apply_succ, lpLeftShift_apply]

/-- Every sequence splits as the zeroth-coordinate spike plus the right shift of its left shift. -/
theorem lpRightShift_lpLeftShift_add_single_zero (c : lp (fun _ : ℕ ↦ E) 2) :
    lpRightShift 𝕜 E (lpLeftShift 𝕜 E c) + lp.single 2 0 (c 0) = c :=
  lp.ext <| funext fun n ↦ by cases n <;> simp [lp.single_apply]

/-- Applying the `k`-th power of `InnerProductSpace.lpLeftShift` shifts coordinates left by `k`. -/
@[simp, grind =]
theorem lpLeftShift_pow_apply (k : ℕ) (c : lp (fun _ : ℕ ↦ E) 2) (n : ℕ) :
    ((lpLeftShift 𝕜 E ^ k) c : ℕ → E) n = c (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lpLeftShift_apply, ih, Nat.add_right_comm,
      Nat.add_assoc]

/-- The `k`-th power of `lpLeftShift` is a left inverse to the `k`-th power of `lpRightShift`. -/
@[simp]
theorem lpLeftShift_pow_comp_lpRightShift_pow (k : ℕ) :
    (lpLeftShift 𝕜 E ^ k).comp (lpRightShift 𝕜 E ^ k) =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ E) 2) := by
  ext c n
  simp

/-- When `E` is nontrivial, `InnerProductSpace.lpLeftShift` is not injective. -/
theorem not_injective_lpLeftShift [Nontrivial E] :
    ¬ Function.Injective (lpLeftShift 𝕜 E) := by
  intro hinj
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have heq : lpLeftShift 𝕜 E (lp.single 2 0 x) = lpLeftShift 𝕜 E 0 := by simp
  have hsingle := congrArg (fun f : lp (fun _ : ℕ ↦ E) 2 ↦ f 0) (hinj heq)
  simp only [lp.single_apply_self, FunLike.coe_zero, Pi.zero_apply] at hsingle
  exact hx hsingle

/-- A sequence lies in the kernel of `InnerProductSpace.lpLeftShift` if and only if all of its
positive-index coordinates vanish. -/
theorem mem_ker_lpLeftShift_iff (c : lp (fun _ : ℕ ↦ E) 2) :
    c ∈ LinearMap.ker (lpLeftShift 𝕜 E).toLinearMap ↔ ∀ n : ℕ, c (n + 1) = 0 := by
  constructor
  · intro hc n
    have h0 : lpLeftShift 𝕜 E c = 0 := hc
    simpa [lpLeftShift_apply] using congrArg (fun f : lp (fun _ : ℕ ↦ E) 2 ↦ f n) h0
  · intro hc
    change lpLeftShift 𝕜 E c = 0
    exact lp.ext <| funext fun n ↦ by simpa [lpLeftShift_apply] using hc n

/-- A sequence lies in the kernel of `InnerProductSpace.lpLeftShift` if and only if it is supported
at index `0`. -/
theorem mem_ker_lpLeftShift_iff_eq_single (c : lp (fun _ : ℕ ↦ E) 2) :
    c ∈ LinearMap.ker (lpLeftShift 𝕜 E).toLinearMap ↔ c = lp.single 2 0 (c 0) := by
  rw [mem_ker_lpLeftShift_iff]
  constructor
  · intro hc
    exact lp.ext <| funext fun n ↦ by cases n <;> simp [hc, lp.single_apply]
  · intro hc n
    rw [hc]
    simp [lp.single_apply]

/-- A sequence lies in the range of `InnerProductSpace.lpRightShift` if and only if its zeroth
coordinate vanishes. -/
theorem mem_range_lpRightShift_iff (c : lp (fun _ : ℕ ↦ E) 2) :
    c ∈ LinearMap.range (lpRightShift 𝕜 E).toLinearMap ↔ c 0 = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    exact lpRightShift_apply_zero d
  · intro hc0
    refine ⟨lpLeftShift 𝕜 E c, lp.ext <| funext fun n ↦ ?_⟩
    cases n with
    | zero => exact (lpRightShift_apply_zero _).trans hc0.symm
    | succ m => exact lpRightShift_lpLeftShift_apply_succ c m

/-- The range of `InnerProductSpace.lpRightShift` is closed. -/
theorem isClosed_range_lpRightShift : IsClosed (Set.range (lpRightShift 𝕜 E)) := by
  have hset : Set.range (lpRightShift 𝕜 E) = {c : lp (fun _ : ℕ ↦ E) 2 | c 0 = 0} := by
    ext c
    simpa using mem_range_lpRightShift_iff (𝕜 := 𝕜) c
  rw [hset]
  exact isClosed_eq (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ E) (p := 2) 0).continuous
    continuous_const

end NormedShift

section OpNormShift

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The operator norm of `InnerProductSpace.lpRightShift` is at most `1`. -/
theorem opNorm_lpRightShift_le : ‖lpRightShift 𝕜 E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by simp

/-- When `E` is nontrivial, the operator norm of `InnerProductSpace.lpRightShift` equals `1`. -/
@[simp]
theorem opNorm_lpRightShift_of_nontrivial [Nontrivial E] : ‖lpRightShift 𝕜 E‖ = 1 := by
  refine le_antisymm opNorm_lpRightShift_le ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let c : lp (fun _ : ℕ ↦ E) 2 := lp.single 2 0 x
  have hpos : 0 < ‖c‖ := by
    have hnorm : ‖c‖ = ‖x‖ :=
      lp.norm_single (E := fun _ : ℕ ↦ E) (by norm_num : (0 : ℝ≥0∞) < 2) 0 x
    rw [hnorm]
    exact norm_pos_iff.mpr hx
  have hle : ‖c‖ ≤ ‖lpRightShift 𝕜 E‖ * ‖c‖ := by
    have h := (lpRightShift 𝕜 E).le_opNorm c
    rwa [norm_lpRightShift_apply] at h
  nlinarith

/-- The operator norm of `InnerProductSpace.lpLeftShift` is at most `1`. -/
theorem opNorm_lpLeftShift_le : ‖lpLeftShift 𝕜 E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    simpa using norm_lpLeftShift_apply_le (𝕜 := 𝕜) c

/-- When `E` is nontrivial, the operator norm of `InnerProductSpace.lpLeftShift` equals `1`. -/
@[simp]
theorem opNorm_lpLeftShift_of_nontrivial [Nontrivial E] : ‖lpLeftShift 𝕜 E‖ = 1 := by
  refine le_antisymm opNorm_lpLeftShift_le ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let c : lp (fun _ : ℕ ↦ E) 2 := lp.single 2 1 x
  have hc_norm : ‖c‖ = ‖x‖ :=
    lp.norm_single (E := fun _ : ℕ ↦ E) (by norm_num : (0 : ℝ≥0∞) < 2) 1 x
  have hpos : 0 < ‖c‖ := by
    rw [hc_norm]
    exact norm_pos_iff.mpr hx
  have hnorm : ‖lpLeftShift 𝕜 E c‖ = ‖c‖ := by
    have hshift : lpLeftShift 𝕜 E c = lp.single 2 0 x := lpLeftShift_single_succ 0 x
    rw [hshift, lp.norm_single (E := fun _ : ℕ ↦ E) (by norm_num : (0 : ℝ≥0∞) < 2) 0 x, hc_norm]
  have hle : ‖c‖ ≤ ‖lpLeftShift 𝕜 E‖ * ‖c‖ := by
    have h := (lpLeftShift 𝕜 E).le_opNorm c
    rwa [hnorm] at h
  nlinarith

end OpNormShift

section AdjointShift

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Inner-product duality between `lpRightShift` and `lpLeftShift` on `lp (fun _ : ℕ ↦ E) 2`. -/
theorem inner_lpRightShift_left (x y : lp (fun _ : ℕ ↦ E) 2) :
    ⟪lpRightShift 𝕜 E x, y⟫_𝕜 = ⟪x, lpLeftShift 𝕜 E y⟫_𝕜 := by
  rw [lp.inner_eq_tsum (G := fun _ : ℕ ↦ E), lp.inner_eq_tsum (G := fun _ : ℕ ↦ E)]
  rw [(lp.summable_inner (𝕜 := 𝕜) (G := fun _ : ℕ ↦ E) (lpRightShift 𝕜 E x) y).tsum_eq_zero_add]
  simp

/-- Symmetric inner-product duality between `lpLeftShift` and `lpRightShift` on
`lp (fun _ : ℕ ↦ E) 2`. -/
theorem inner_lpLeftShift_left (x y : lp (fun _ : ℕ ↦ E) 2) :
    ⟪lpLeftShift 𝕜 E x, y⟫_𝕜 = ⟪x, lpRightShift 𝕜 E y⟫_𝕜 := by
  rw [← inner_conj_symm, ← inner_lpRightShift_left, inner_conj_symm]

/-- `InnerProductSpace.lpRightShift` preserves the $\ell^2$ inner product. -/
@[simp]
theorem inner_lpRightShift_lpRightShift (x y : lp (fun _ : ℕ ↦ E) 2) :
    ⟪lpRightShift 𝕜 E x, lpRightShift 𝕜 E y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [inner_lpRightShift_left, lpLeftShift_lpRightShift]

variable [CompleteSpace E]

/-- The Hilbert-space adjoint of `InnerProductSpace.lpRightShift` is
`InnerProductSpace.lpLeftShift`. -/
@[simp]
theorem adjoint_lpRightShift :
    (lpRightShift 𝕜 E).adjoint = lpLeftShift 𝕜 E := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  exact inner_lpLeftShift_left

/-- The Hilbert-space adjoint of `InnerProductSpace.lpLeftShift` is
`InnerProductSpace.lpRightShift`. -/
@[simp]
theorem adjoint_lpLeftShift :
    (lpLeftShift 𝕜 E).adjoint = lpRightShift 𝕜 E := by
  have h : (lpRightShift 𝕜 E).adjoint = lpLeftShift 𝕜 E := adjoint_lpRightShift
  rw [← h, ContinuousLinearMap.adjoint_adjoint]

end AdjointShift

end InnerProductSpace

/-! ### Closed-range and compact-operator structural lemmas -/

namespace ContinuousLinearMap

section ClosedRangeFiniteCodim

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- If a bounded linear operator `T : E →L[𝕜] F` between Banach spaces has range supplemented to
`⊤` by a finite-dimensional submodule `S`, then `T` has closed range. -/
theorem isClosed_range_of_sup_eq_top_of_finiteDimensional (T : E →L[𝕜] F)
    (S : Submodule 𝕜 F) [FiniteDimensional 𝕜 S]
    (hsup : S ⊔ LinearMap.range T.toLinearMap = ⊤) :
    IsClosed (Set.range T) := by
  let R := LinearMap.range T.toLinearMap
  have hsurj : Function.Surjective (R.mkQ.comp S.subtype) := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective R q
    have hy : y ∈ S ⊔ R := by
      rw [hsup]
      trivial
    obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨⟨s, hs⟩, ?_⟩
    change Submodule.Quotient.mk s = Submodule.Quotient.mk (s + r)
    rw [Submodule.Quotient.eq]
    simpa [sub_add_cancel_left] using R.neg_mem hr
  have : FiniteDimensional 𝕜 (F ⧸ R) := Module.Finite.of_surjective _ hsurj
  simpa [R, LinearMap.coe_range] using ContinuousLinearMap.isClosed_range_of_finite_coker T

/-- If `U : K →L[𝕜] F` has finite-dimensional domain and `range U ⊔ range T = ⊤` for a bounded
linear operator `T : E →L[𝕜] F` between Banach spaces, then `T` has closed range. -/
theorem isClosed_range_of_range_sup_eq_top {K : Type*}
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] [FiniteDimensional 𝕜 K]
    (T : E →L[𝕜] F) (U : K →L[𝕜] F)
    (hsup : LinearMap.range U.toLinearMap ⊔ LinearMap.range T.toLinearMap = ⊤) :
    IsClosed (Set.range T) := by
  have : FiniteDimensional 𝕜 (LinearMap.range U.toLinearMap) :=
    Module.Finite.of_surjective U.toLinearMap.rangeRestrict fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  exact isClosed_range_of_sup_eq_top_of_finiteDimensional T (LinearMap.range U.toLinearMap) hsup

end ClosedRangeFiniteCodim

section CompactClosedRange

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A compact bounded linear operator from a Hilbert space to a Banach space whose range is closed
has finite-dimensional range. -/
theorem finiteDimensional_range_of_isCompact_of_isClosed_range (T : E →L[𝕜] F)
    (hcomp : IsCompactOperator T) (hclosed : IsClosed (Set.range T)) :
    FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) := by
  have hclosed' : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F) := by
    simpa [LinearMap.coe_range] using hclosed
  let e := T.orthogonalKerEquivRange hclosed'
  let g : LinearMap.range T.toLinearMap →L[𝕜] E :=
    (LinearMap.ker T.toLinearMap)ᗮ.subtypeL.comp e.symm.toContinuousLinearMap
  have hTg : IsCompactOperator (T ∘ g) := hcomp.comp_clm g
  have hmem : ∀ y : LinearMap.range T.toLinearMap, (T ∘ g) y ∈ LinearMap.range T.toLinearMap :=
    fun y ↦ ⟨g y, rfl⟩
  have hcod :
      IsCompactOperator (Set.codRestrict (T ∘ g) (LinearMap.range T.toLinearMap) hmem) :=
    hTg.codRestrict hmem hclosed'
  have hid : Set.codRestrict (T ∘ g) (LinearMap.range T.toLinearMap) hmem = id := by
    ext y
    exact T.orthogonalKerEquivRange_symm_apply hclosed' y
  rw [hid] at hcod
  exact FiniteDimensional.of_isCompactOperator_id hcod

/-- A compact bounded linear operator from a Hilbert space to a Banach space has closed range if
and only if its range is finite-dimensional. -/
theorem isClosed_range_iff_finiteDimensional_of_isCompact (T : E →L[𝕜] F)
    (hcomp : IsCompactOperator T) :
    IsClosed (Set.range T) ↔ FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) := by
  refine ⟨finiteDimensional_range_of_isCompact_of_isClosed_range T hcomp, fun hfd ↦ ?_⟩
  have := hfd
  simpa [LinearMap.coe_range] using
    Submodule.isClosed_of_finiteDimensional (LinearMap.range T.toLinearMap)

end CompactClosedRange

end ContinuousLinearMap
