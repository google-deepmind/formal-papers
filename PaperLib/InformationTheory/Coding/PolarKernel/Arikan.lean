module

public import PaperLib.InformationTheory.Coding.PolarCode.Transform
public import PaperLib.InformationTheory.Coding.PolarKernel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Arıkan Polarization Kernel, Recursive LLRs, and Ellipsoidal Path Weights

Algebra and log-likelihood calculus of Arıkan's $2^t \times 2^t$ polarizing matrix
`InformationTheory.polarTransformMatrix t` ($F_t = F_1^{\otimes t}$ over $\mathbb{Z}/2\mathbb{Z}$):
1. **Even/odd right-Kronecker row-vector decomposition** (`evenHalf`, `oddHalf`,
   `polarTransformMatrix_one_eq_arikanKernel`, `polarTransformMatrix_succ_two_mul`,
   `vecMul_polarTransformMatrix_succ_even`, `vecMul_polarTransformMatrix_succ_odd`).
2. **Min-sum $Q$, check-node $P$, and path penalty $\tau$** (`arikanMinSumQ`, `arikanCheckNodeP`,
   `scPathPenalty`): non-positivity, minimum/half-difference forms, and butterfly identity.
3. **Recursive Arıkan LLRs and max-log equivalence** (`arikanLLR`, `polarApproxPrefixWeight`):
   exact equality with the log-ratio of max-product prefix weights (`arikanLLR_eq_log_ratio`).
4. **Path scores and ellipsoidal weight** (`arikanPathScore`, `ellipsoidalWeight`): equality
   between the ellipsoidal weight of $v F_t$ and the full successive-cancellation path score of
   $v$ (`ellipsoidalWeight_vecMul_polarTransformMatrix`) and its half-difference form.

## Main declarations

* `InformationTheory.evenHalf`, `evenHalf_def`, `evenHalf_apply`, `oddHalf`, `oddHalf_def`,
  `oddHalf_apply`, `polarTransformMatrix_one_eq_arikanKernel`,
  `polarTransformMatrix_succ_two_mul`, `vecMul_polarTransformMatrix_succ_even`,
  `vecMul_polarTransformMatrix_succ_odd`.
* `InformationTheory.arikanMinSumQ`, `arikanMinSumQ_def`, `arikanMinSumQ_comm`,
  `arikanMinSumQ_zero_left`, `arikanMinSumQ_zero_right`, `arikanMinSumQ_eq_max_sub`,
  `arikanCheckNodeP`, `arikanCheckNodeP_def`, `arikanCheckNodeP_zero`, `arikanCheckNodeP_one`,
  `scPathPenalty`, `scPathPenalty_def`, `scPathPenalty_nonpos`, `scPathPenalty_eq_min`,
  `scPathPenalty_eq_half`, `exists_scPathPenalty_eq_zero`,
  `scPathPenalty_arikanMinSumQ_add_arikanCheckNodeP`.
* `InformationTheory.arikanLLR`, `arikanLLR_def`, `arikanLLR_zero`, `arikanLLR_succ_even`,
  `arikanLLR_succ_odd`, `arikanLLR_eq_log_ratio`.
* `InformationTheory.arikanPathScore`, `arikanPathScore_def`, `arikanPathScore_zero`,
  `arikanPathScore_succ`, `ellipsoidalWeight`, `ellipsoidalWeight_def`, `ellipsoidalWeight_zero`,
  `ellipsoidalWeight_vecMul_polarTransformMatrix`, `ellipsoidalWeight_eq_half_sub`.

## References

* Grigorii Trofimiuk, Peter Trifonov, *Window Processing of Binary Polarization Kernels*,
  arXiv:2010.07884 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Finset Matrix
open scoped BigOperators Kronecker

namespace InformationTheory

/-! ### 1. Even/Odd Halves and Right-Kronecker Decomposition of `polarTransformMatrix` -/

section ArikanMatrix

/-- Extract the even-indexed entries `k ↦ v (2 * k)` of a vector of length `2 ^ (t + 1)`. -/
def evenHalf {α : Type*} {t : ℕ} (v : Fin (2 ^ (t + 1)) → α) : Fin (2 ^ t) → α :=
  fun k ↦ v ⟨2 * k.val, by have hk := k.isLt; omega⟩

/-- Definitional unfolding of `InformationTheory.evenHalf`. -/
theorem evenHalf_def {α : Type*} {t : ℕ} (v : Fin (2 ^ (t + 1)) → α) :
    evenHalf v = fun k ↦ v ⟨2 * k.val, by have hk := k.isLt; omega⟩ := (rfl)

/-- Pointwise evaluation of `InformationTheory.evenHalf`. -/
@[simp, grind =]
theorem evenHalf_apply {α : Type*} {t : ℕ} (v : Fin (2 ^ (t + 1)) → α) (k : Fin (2 ^ t)) :
    evenHalf v k = v ⟨2 * k.val, by have hk := k.isLt; omega⟩ := (rfl)

/-- Extract the odd-indexed entries `k ↦ v (2 * k + 1)` of a vector of length `2 ^ (t + 1)`. -/
def oddHalf {α : Type*} {t : ℕ} (v : Fin (2 ^ (t + 1)) → α) : Fin (2 ^ t) → α :=
  fun k ↦ v ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩

/-- Definitional unfolding of `InformationTheory.oddHalf`. -/
theorem oddHalf_def {α : Type*} {t : ℕ} (v : Fin (2 ^ (t + 1)) → α) :
    oddHalf v = fun k ↦ v ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩ := (rfl)

/-- Pointwise evaluation of `InformationTheory.oddHalf`. -/
@[simp, grind =]
theorem oddHalf_apply {α : Type*} {t : ℕ} (v : Fin (2 ^ (t + 1)) → α) (k : Fin (2 ^ t)) :
    oddHalf v k = v ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩ := (rfl)

/-- For `t = 1`, `polarTransformMatrix 1` coincides with `arikanKernel`. -/
theorem polarTransformMatrix_one_eq_arikanKernel : polarTransformMatrix 1 = arikanKernel := by
  ext i j
  have hi : finProdTwoEquiv 0 (⟨0, Nat.one_pos⟩, i) = i :=
    Fin.ext (by rw [finProdTwoEquiv_apply]; change 2 * 0 + i.val = i.val; omega)
  have hj : finProdTwoEquiv 0 (⟨0, Nat.one_pos⟩, j) = j :=
    Fin.ext (by rw [finProdTwoEquiv_apply]; change 2 * 0 + j.val = j.val; omega)
  have h := congrFun (congrFun (polarTransformMatrix_succ_submatrix_finProdTwoEquiv 0)
    (⟨0, Nat.one_pos⟩, i)) (⟨0, Nat.one_pos⟩, j)
  rw [Matrix.submatrix_apply, hi, hj, Matrix.kroneckerMap_apply,
    polarTransformMatrix_zero] at h
  simpa using h

/-- Right-Kronecker entry factorization of `polarTransformMatrix (t + 1)` into
`polarTransformMatrix t` and `arikanKernel` along even/odd index pairs `(2 * i + a, 2 * j + b)`. -/
theorem polarTransformMatrix_succ_two_mul (t : ℕ) (i j : Fin (2 ^ t)) (a b : Fin 2) :
    polarTransformMatrix (t + 1)
        ⟨2 * i.val + a.val, by have hi := i.isLt; have ha := a.isLt; rw [pow_succ']; omega⟩
        ⟨2 * j.val + b.val, by have hj := j.isLt; have hb := b.isLt; rw [pow_succ']; omega⟩ =
      polarTransformMatrix t i j * arikanKernel a b := by
  have h1 : (⟨2 * i.val + a.val, by
      have hi := i.isLt; have ha := a.isLt; rw [pow_succ']; omega⟩ : Fin (2 ^ (t + 1))) =
      finProdTwoEquiv t (i, a) := Fin.ext (by simp)
  have h2 : (⟨2 * j.val + b.val, by
      have hj := j.isLt; have hb := b.isLt; rw [pow_succ']; omega⟩ : Fin (2 ^ (t + 1))) =
      finProdTwoEquiv t (j, b) := Fin.ext (by simp)
  rw [h1, h2]
  simpa [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] using
    congrFun (congrFun (polarTransformMatrix_succ_submatrix_finProdTwoEquiv t) (i, a)) (j, b)

private lemma polarTransformMatrix_succ_ee (t : ℕ) (i j : Fin (2 ^ t)) :
    polarTransformMatrix (t + 1)
        ⟨2 * i.val, by have := i.isLt; omega⟩ ⟨2 * j.val, by have := j.isLt; omega⟩ =
      polarTransformMatrix t i j := by
  simpa [arikanKernel_apply] using polarTransformMatrix_succ_two_mul t i j 0 0

private lemma polarTransformMatrix_succ_oe (t : ℕ) (i j : Fin (2 ^ t)) :
    polarTransformMatrix (t + 1)
        ⟨2 * i.val + 1, by have := i.isLt; omega⟩ ⟨2 * j.val, by have := j.isLt; omega⟩ =
      polarTransformMatrix t i j := by
  simpa [arikanKernel_apply] using polarTransformMatrix_succ_two_mul t i j 1 0

private lemma polarTransformMatrix_succ_eo (t : ℕ) (i j : Fin (2 ^ t)) :
    polarTransformMatrix (t + 1)
        ⟨2 * i.val, by have := i.isLt; omega⟩ ⟨2 * j.val + 1, by have := j.isLt; omega⟩ = 0 := by
  simpa [arikanKernel_apply] using polarTransformMatrix_succ_two_mul t i j 0 1

private lemma polarTransformMatrix_succ_oo (t : ℕ) (i j : Fin (2 ^ t)) :
    polarTransformMatrix (t + 1)
        ⟨2 * i.val + 1, by have := i.isLt; omega⟩ ⟨2 * j.val + 1, by have := j.isLt; omega⟩ =
      polarTransformMatrix t i j := by
  simpa [arikanKernel_apply] using polarTransformMatrix_succ_two_mul t i j 1 1

private lemma finProdTwoEquiv_zero (t : ℕ) (i : Fin (2 ^ t)) :
    finProdTwoEquiv t (i, 0) = ⟨2 * i.val, by have := i.isLt; omega⟩ :=
  Fin.ext (by simp)

private lemma finProdTwoEquiv_one (t : ℕ) (i : Fin (2 ^ t)) :
    finProdTwoEquiv t (i, 1) = ⟨2 * i.val + 1, by have := i.isLt; omega⟩ :=
  Fin.ext (by simp)

/-- Even-column decomposition `(v ᵥ* G_{2^{t+1}})_{2k} = ((evenHalf v + oddHalf v) ᵥ* G_{2^t})_k`.
-/
theorem vecMul_polarTransformMatrix_succ_even (t : ℕ) (v : Fin (2 ^ (t + 1)) → ZMod 2)
    (k : Fin (2 ^ t)) :
    (v ᵥ* polarTransformMatrix (t + 1)) ⟨2 * k.val, by have hk := k.isLt; omega⟩ =
      ((evenHalf v + oddHalf v) ᵥ* polarTransformMatrix t) k := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Equiv.sum_comp (finProdTwoEquiv t)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, finProdTwoEquiv_zero, finProdTwoEquiv_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, evenHalf_apply, oddHalf_apply, polarTransformMatrix_succ_ee,
    polarTransformMatrix_succ_oe, add_mul]

/-- Odd-column decomposition `(v ᵥ* G_{2^{t+1}})_{2k+1} = (oddHalf v ᵥ* G_{2^t})_k`. -/
theorem vecMul_polarTransformMatrix_succ_odd (t : ℕ) (v : Fin (2 ^ (t + 1)) → ZMod 2)
    (k : Fin (2 ^ t)) :
    (v ᵥ* polarTransformMatrix (t + 1)) ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩ =
      (oddHalf v ᵥ* polarTransformMatrix t) k := by
  simp only [Matrix.vecMul, dotProduct]
  rw [← Equiv.sum_comp (finProdTwoEquiv t)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, finProdTwoEquiv_zero, finProdTwoEquiv_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [oddHalf_apply, polarTransformMatrix_succ_eo, polarTransformMatrix_succ_oo,
    mul_zero, zero_add]

end ArikanMatrix

/-! ### 2. Min-Sum Q, Check-Node P, and Path Penalty τ -/

section MinSumAndPenalty

/-- The min-sum operator $Q(a, b) = \mathrm{sign}(a)\,\mathrm{sign}(b)\,\min(|a|, |b|)$. -/
def arikanMinSumQ (a b : ℝ) : ℝ := Real.sign a * Real.sign b * min |a| |b|

/-- Definitional unfolding of `InformationTheory.arikanMinSumQ`. -/
theorem arikanMinSumQ_def (a b : ℝ) :
    arikanMinSumQ a b = Real.sign a * Real.sign b * min |a| |b| := (rfl)

/-- Symmetry of the min-sum operator `arikanMinSumQ`. -/
theorem arikanMinSumQ_comm (a b : ℝ) : arikanMinSumQ a b = arikanMinSumQ b a := by
  simp only [arikanMinSumQ, mul_comm (Real.sign a), min_comm]

/-- Left-zero evaluation of `arikanMinSumQ`. -/
@[simp] theorem arikanMinSumQ_zero_left (b : ℝ) : arikanMinSumQ 0 b = 0 := by simp [arikanMinSumQ]

/-- Right-zero evaluation of `arikanMinSumQ`. -/
@[simp] theorem arikanMinSumQ_zero_right (a : ℝ) : arikanMinSumQ a 0 = 0 := by simp [arikanMinSumQ]

private lemma arikanMinSumQ_neg_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    arikanMinSumQ a b = max (a + b) 0 - max a b := by
  have hmax : max a b = b := max_eq_right (by linarith)
  rw [arikanMinSumQ, Real.sign_of_neg ha, Real.sign_of_pos hb, abs_of_neg ha, abs_of_pos hb, hmax]
  rcases le_total (-a) b with h | h <;>
    [rw [max_eq_left (by linarith), min_eq_left h];
     rw [max_eq_right (by linarith), min_eq_right h]] <;> ring

/-- Exact max-difference representation $Q(a, b) = \max(a + b, 0) - \max(a, b)$. -/
theorem arikanMinSumQ_eq_max_sub (a b : ℝ) : arikanMinSumQ a b = max (a + b) 0 - max a b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hmax : max (a + b) 0 = 0 := max_eq_right (by linarith)
    rw [arikanMinSumQ, Real.sign_of_neg ha, Real.sign_of_neg hb, abs_of_neg ha, abs_of_neg hb, hmax]
    rcases le_total a b with h | h <;>
      [rw [min_eq_right (neg_le_neg h), max_eq_right h];
       rw [min_eq_left (neg_le_neg h), max_eq_left h]] <;> ring
  · simp
  · exact arikanMinSumQ_neg_pos ha hb
  · simp [le_of_lt hb]
  · simp
  · simp [le_of_lt hb]
  · rw [arikanMinSumQ_comm, arikanMinSumQ_neg_pos hb ha, add_comm a b, max_comm a b]
  · simp
  · have hmax : max (a + b) 0 = a + b := max_eq_left (by linarith)
    rw [arikanMinSumQ, Real.sign_of_pos ha, Real.sign_of_pos hb, abs_of_pos ha, abs_of_pos hb, hmax]
    rcases le_total a b with h | h <;>
      [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h]] <;> ring

/-- The variable-node / bit-update operator $P(a, b, v) = (-1)^v a + b$. -/
def arikanCheckNodeP (a b : ℝ) (v : ZMod 2) : ℝ := (if v = 0 then 1 else -1) * a + b

/-- Definitional unfolding of `InformationTheory.arikanCheckNodeP`. -/
theorem arikanCheckNodeP_def (a b : ℝ) (v : ZMod 2) :
    arikanCheckNodeP a b v = (if v = 0 then 1 else -1) * a + b := (rfl)

private lemma zmod_two_ite_zero : (if (0 : ZMod 2) = 0 then (1 : ℝ) else -1) = 1 := rfl

private lemma zmod_two_ite_one : (if (1 : ZMod 2) = 0 then (1 : ℝ) else -1) = -1 := by simp

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Evaluation of `arikanCheckNodeP` at $v = 0$. -/
@[simp, grind =] theorem arikanCheckNodeP_zero (a b : ℝ) : arikanCheckNodeP a b 0 = a + b := by
  simp [arikanCheckNodeP]

/-- Evaluation of `arikanCheckNodeP` at $v = 1$. -/
@[simp, grind =] theorem arikanCheckNodeP_one (a b : ℝ) : arikanCheckNodeP a b 1 = -a + b := by
  rw [arikanCheckNodeP, zmod_two_ite_one, neg_one_mul]

/-- The successive-cancellation path penalty $\tau(S, v)$, $0$ if $\mathrm{sign}(S) = (-1)^v$
and $-|S|$ otherwise. -/
def scPathPenalty (S : ℝ) (v : ZMod 2) : ℝ :=
  if Real.sign S = (if v = 0 then 1 else -1) then 0 else -|S|

/-- Definitional unfolding of `InformationTheory.scPathPenalty`. -/
theorem scPathPenalty_def (S : ℝ) (v : ZMod 2) :
    scPathPenalty S v = if Real.sign S = (if v = 0 then 1 else -1) then 0 else -|S| := (rfl)

/-- The successive-cancellation path penalty `scPathPenalty S v` is always non-positive. -/
theorem scPathPenalty_nonpos (S : ℝ) (v : ZMod 2) : scPathPenalty S v ≤ 0 := by
  by_cases h : Real.sign S = (if v = 0 then 1 else -1) <;> simp [scPathPenalty, h]

/-- Minimum representation $\tau(S, v) = \min((-1)^v S, 0)$. -/
theorem scPathPenalty_eq_min (S : ℝ) (v : ZMod 2) :
    scPathPenalty S v = min ((if v = 0 then 1 else -1) * S) 0 := by
  rw [scPathPenalty]
  rcases zmod_two_eq_zero_or_one v with rfl | rfl
  · rw [zmod_two_ite_zero, one_mul]
    rcases lt_trichotomy S 0 with hS | rfl | hS <;> split_ifs with h
    · rw [Real.sign_of_neg hS] at h; norm_num at h
    · rw [abs_of_neg hS, min_eq_left (le_of_lt hS)]; ring
    · simp at h
    · simp
    · exact (min_eq_right (le_of_lt hS)).symm
    · exact absurd (Real.sign_of_pos hS) h
  · rw [zmod_two_ite_one, neg_one_mul]
    rcases lt_trichotomy S 0 with hS | rfl | hS <;> split_ifs with h
    · exact (min_eq_right (by linarith)).symm
    · exact absurd (Real.sign_of_neg hS) h
    · simp at h
    · simp
    · rw [Real.sign_of_pos hS] at h; norm_num at h
    · rw [abs_of_pos hS, min_eq_left (by linarith)]

/-- Half-difference representation $\tau(S, v) = \bigl((-1)^v S - |S|\bigr) / 2$. -/
theorem scPathPenalty_eq_half (S : ℝ) (v : ZMod 2) :
    scPathPenalty S v = ((if v = 0 then 1 else -1) * S - |S|) / 2 := by
  rw [scPathPenalty_eq_min]
  rcases zmod_two_eq_zero_or_one v with rfl | rfl <;>
    rcases le_total S 0 with hS | hS <;> simp [hS, abs_of_nonpos, abs_of_nonneg]; ring

/-- Every LLR value $S \in \mathbb{R}$ admits a bit $v$ with zero path penalty. -/
theorem exists_scPathPenalty_eq_zero (S : ℝ) : ∃ v : ZMod 2, scPathPenalty S v = 0 := by
  rcases le_total 0 S with hS | hS
  · exact ⟨0, by rw [scPathPenalty_eq_min, zmod_two_ite_zero, one_mul, min_eq_right hS]⟩
  · refine ⟨1, ?_⟩
    rw [scPathPenalty_eq_min, zmod_two_ite_one, neg_one_mul, min_eq_right (by linarith)]

private lemma min_zero_eq_sub_max (z : ℝ) : min z 0 = z - max z 0 := by
  rcases le_total z 0 with h | h <;> simp [h]

private lemma min_arikanMinSumQ_add_min_add_neg_nonneg {x y : ℝ} (hx : x ≤ 0) (hy : 0 ≤ y) :
    min (arikanMinSumQ x y) 0 + min (x + y) 0 = min x 0 + min y 0 := by
  have hmin : 0 ≤ min |x| |y| := le_min (abs_nonneg x) (abs_nonneg y)
  have hq : arikanMinSumQ x y ≤ 0 := by
    obtain rfl | hx' := eq_or_lt_of_le hx; · simp
    obtain rfl | hy' := eq_or_lt_of_le hy; · simp
    rw [arikanMinSumQ, Real.sign_of_neg hx', Real.sign_of_pos hy']
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hmin
  have hmax : max x y = y := max_eq_right (by linarith)
  rw [min_eq_left hq, arikanMinSumQ_eq_max_sub, min_zero_eq_sub_max (x + y),
    hmax, min_eq_left hx, min_eq_right hy]; ring

private lemma min_arikanMinSumQ_add_min_add (x y : ℝ) :
    min (arikanMinSumQ x y) 0 + min (x + y) 0 = min x 0 + min y 0 := by
  have hmin : 0 ≤ min |x| |y| := le_min (abs_nonneg x) (abs_nonneg y)
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · have hq : 0 ≤ arikanMinSumQ x y := by
      obtain rfl | hx' := eq_or_lt_of_le hx; · simp
      obtain rfl | hy' := eq_or_lt_of_le hy; · simp
      rw [arikanMinSumQ, Real.sign_of_neg hx', Real.sign_of_neg hy']
      exact mul_nonneg (by norm_num) hmin
    rw [min_eq_right hq, min_eq_left (by linarith), min_eq_left hx, min_eq_left hy]; ring
  · exact min_arikanMinSumQ_add_min_add_neg_nonneg hx hy
  · rw [arikanMinSumQ_comm, add_comm x y, min_arikanMinSumQ_add_min_add_neg_nonneg hy hx,
      add_comm (min y 0)]
  · have hq : 0 ≤ arikanMinSumQ x y := by
      obtain rfl | hx' := eq_or_lt_of_le hx; · simp
      obtain rfl | hy' := eq_or_lt_of_le hy; · simp
      rw [arikanMinSumQ, Real.sign_of_pos hx', Real.sign_of_pos hy']
      exact mul_nonneg (by norm_num) hmin
    rw [min_eq_right hq, min_eq_right (by linarith), min_eq_right hx, min_eq_right hy]

private lemma arikanMinSumQ_neg_left (a b : ℝ) : arikanMinSumQ (-a) b = -arikanMinSumQ a b := by
  simp only [arikanMinSumQ, Real.sign_neg, abs_neg]; ring

private lemma arikanMinSumQ_neg_right (a b : ℝ) : arikanMinSumQ a (-b) = -arikanMinSumQ a b := by
  simp only [arikanMinSumQ, Real.sign_neg, abs_neg]; ring

/-- Fundamental two-bit Arıkan butterfly penalty identity:
$\tau(Q(a, b), v_0) + \tau(P(a, b, v_0), v_1) = \tau(a, v_0 + v_1) + \tau(b, v_1)$. -/
theorem scPathPenalty_arikanMinSumQ_add_arikanCheckNodeP (a b : ℝ) (v₀ v₁ : ZMod 2) :
    scPathPenalty (arikanMinSumQ a b) v₀ + scPathPenalty (arikanCheckNodeP a b v₀) v₁ =
      scPathPenalty a (v₀ + v₁) + scPathPenalty b v₁ := by
  rw [scPathPenalty_eq_min, scPathPenalty_eq_min, scPathPenalty_eq_min, scPathPenalty_eq_min]
  rcases zmod_two_eq_zero_or_one v₀ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one v₁ with rfl | rfl
  · rw [show (0 : ZMod 2) + 0 = 0 from rfl, arikanCheckNodeP_zero, zmod_two_ite_zero]
    simp only [one_mul]; exact min_arikanMinSumQ_add_min_add a b
  · rw [show (0 : ZMod 2) + 1 = 1 from rfl, arikanCheckNodeP_zero, zmod_two_ite_zero,
      zmod_two_ite_one, one_mul, neg_one_mul, show -(a + b) = -a + -b by ring,
      show arikanMinSumQ a b = arikanMinSumQ (-a) (-b) by
        rw [arikanMinSumQ_neg_left, arikanMinSumQ_neg_right, neg_neg]]
    simpa using min_arikanMinSumQ_add_min_add (-a) (-b)
  · rw [show (1 : ZMod 2) + 0 = 1 from rfl, arikanCheckNodeP_one, zmod_two_ite_one,
      zmod_two_ite_zero, neg_one_mul, one_mul, ← arikanMinSumQ_neg_left]
    simpa using min_arikanMinSumQ_add_min_add (-a) b
  · rw [show (1 : ZMod 2) + 1 = 0 from rfl, arikanCheckNodeP_one, zmod_two_ite_one,
      zmod_two_ite_zero, neg_one_mul, neg_one_mul, one_mul, ← arikanMinSumQ_neg_right,
      show -(-a + b) = a + -b by ring]
    simpa using min_arikanMinSumQ_add_min_add a (-b)

end MinSumAndPenalty

/-! ### 3. Recursive Arıkan LLRs and Exact Max-Log Likelihood Equivalence -/

section RecursiveLLR

private abbrev prefixXor {i : ℕ} (v : Fin i → ZMod 2) (k : Fin (i / 2)) : ZMod 2 :=
  v ⟨2 * k.val, by omega⟩ + v ⟨2 * k.val + 1, by omega⟩

private abbrev prefixOdd {i : ℕ} (v : Fin i → ZMod 2) (k : Fin (i / 2)) : ZMod 2 :=
  v ⟨2 * k.val + 1, by omega⟩

/-- Recursive min-sum / check-node LLR `arikanLLR t i v y` at stage `t` and phase `i`. -/
def arikanLLR : (t : ℕ) → (i : ℕ) → (Fin i → ZMod 2) → (Fin (2 ^ t) → ℝ) → ℝ
  | 0, _, _, y => y ⟨0, Nat.one_pos⟩
  | t + 1, i, v, y =>
    let a := arikanLLR t (i / 2)
      (fun k ↦ v ⟨2 * k.val, by omega⟩ + v ⟨2 * k.val + 1, by omega⟩) (evenHalf y)
    let b := arikanLLR t (i / 2) (fun k ↦ v ⟨2 * k.val + 1, by omega⟩) (oddHalf y)
    if _ : i % 2 = 0 then arikanMinSumQ a b else arikanCheckNodeP a b (v ⟨i - 1, by omega⟩)

/-- Definitional unfolding of `InformationTheory.arikanLLR`. -/
theorem arikanLLR_def (t i : ℕ) (v : Fin i → ZMod 2) (y : Fin (2 ^ t) → ℝ) :
    arikanLLR t i v y = match t with
      | 0 => y ⟨0, Nat.one_pos⟩
      | s + 1 =>
        let a := arikanLLR s (i / 2)
          (fun k ↦ v ⟨2 * k.val, by omega⟩ + v ⟨2 * k.val + 1, by omega⟩) (evenHalf y)
        let b := arikanLLR s (i / 2) (fun k ↦ v ⟨2 * k.val + 1, by omega⟩) (oddHalf y)
        if _ : i % 2 = 0 then arikanMinSumQ a b
        else arikanCheckNodeP a b (v ⟨i - 1, by omega⟩) := by cases t <;> rfl

/-- Base-case evaluation of `arikanLLR` at `t = 0`. -/
@[simp, grind =] theorem arikanLLR_zero (i : ℕ) (v : Fin i → ZMod 2) (y : Fin (2 ^ 0) → ℝ) :
    arikanLLR 0 i v y = y ⟨0, Nat.one_pos⟩ := (rfl)

private lemma arikanLLR_cast {t i j : ℕ} (hij : i = j) (v : Fin j → ZMod 2) (y : Fin (2 ^ t) → ℝ) :
    arikanLLR t i (fun k ↦ v ⟨k.val, hij ▸ k.isLt⟩) y = arikanLLR t j v y := by subst hij; rfl

private lemma arikanLLR_succ_of_even (t i : ℕ) (hi2 : i % 2 = 0)
    (v : Fin i → ZMod 2) (y : Fin (2 ^ (t + 1)) → ℝ) :
    arikanLLR (t + 1) i v y = arikanMinSumQ
      (arikanLLR t (i / 2) (fun k ↦ v ⟨2 * k.val, by omega⟩ + v ⟨2 * k.val +
          1, by omega⟩) (evenHalf y))
      (arikanLLR t (i / 2) (fun k ↦ v ⟨2 * k.val + 1, by omega⟩) (oddHalf y)) := by
  rw [arikanLLR]; split_ifs; rfl

private lemma arikanLLR_succ_of_odd (t i : ℕ) (hi2 : ¬ i % 2 = 0)
    (v : Fin i → ZMod 2) (y : Fin (2 ^ (t + 1)) → ℝ) :
    arikanLLR (t + 1) i v y = arikanCheckNodeP
      (arikanLLR t (i / 2) (fun k ↦ v ⟨2 * k.val, by omega⟩ + v ⟨2 * k.val +
          1, by omega⟩) (evenHalf y))
      (arikanLLR t (i / 2) (fun k ↦ v ⟨2 * k.val + 1, by omega⟩) (oddHalf y))
      (v ⟨i - 1, by omega⟩) := by rw [arikanLLR]; split_ifs; rfl

/-- Even-phase recurrence for `arikanLLR (t + 1) (2 * m)`. -/
theorem arikanLLR_succ_even (t m : ℕ) (v : Fin (2 * m) → ZMod 2) (y : Fin (2 ^ (t + 1)) → ℝ) :
    arikanLLR (t + 1) (2 * m) v y = arikanMinSumQ
      (arikanLLR t m (fun k ↦ v ⟨2 * k.val, by omega⟩ + v ⟨2 * k.val + 1, by omega⟩) (evenHalf y))
      (arikanLLR t m (fun k ↦ v ⟨2 * k.val + 1, by omega⟩) (oddHalf y)) := by
  rw [arikanLLR_succ_of_even t (2 * m) (by omega)]
  have hdiv : (2 * m) / 2 = m := by omega
  rw [arikanLLR_cast hdiv (fun k ↦ v ⟨2 * k.val, by omega⟩ + v ⟨2 * k.val +
      1, by omega⟩) (evenHalf y),
    arikanLLR_cast hdiv (fun k ↦ v ⟨2 * k.val + 1, by omega⟩) (oddHalf y)]

/-- Odd-phase recurrence for `arikanLLR (t + 1) (2 * m + 1)`. -/
theorem arikanLLR_succ_odd (t m : ℕ) (v : Fin (2 * m + 1) → ZMod 2) (y : Fin (2 ^ (t + 1)) → ℝ) :
    arikanLLR (t + 1) (2 * m + 1) v y = arikanCheckNodeP
      (arikanLLR t m (fun k ↦ v ⟨2 * k.val, by omega⟩ + v ⟨2 * k.val + 1, by omega⟩) (evenHalf y))
      (arikanLLR t m (fun k ↦ v ⟨2 * k.val + 1, by omega⟩) (oddHalf y)) (v ⟨2 * m, by omega⟩) := by
  rw [arikanLLR_succ_of_odd t (2 * m + 1) (by omega)]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [arikanLLR_cast hdiv (fun k ↦ v ⟨2 * k.val, by omega⟩ + v ⟨2 * k.val +
      1, by omega⟩) (evenHalf y),
    arikanLLR_cast hdiv (fun k ↦ v ⟨2 * k.val + 1, by omega⟩) (oddHalf y)]
  exact congrArg (arikanCheckNodeP _ _)
    (congrArg v (Fin.ext (show (2 * m + 1) - 1 = 2 * m by omega)))

private abbrev ExtPrefix (n k : ℕ) (u : Fin k → ZMod 2) : Type :=
  {w : Fin n → ZMod 2 // ∀ j : Fin k, (hj : j.val < n) → w ⟨j.val, hj⟩ = u j}

private def defaultExtPrefix (n k : ℕ) (u : Fin k → ZMod 2) : ExtPrefix n k u :=
  ⟨fun m ↦ if hm : m.val < k then u ⟨m.val, hm⟩ else 0, fun j _ ↦ by simp⟩

private local instance instNonemptyExtPrefix (n k : ℕ) (u : Fin k → ZMod 2) :
    Nonempty (ExtPrefix n k u) := ⟨defaultExtPrefix n k u⟩

private local instance instNonemptySigma {α : Type*} {P : α → Type*} [Nonempty α]
    [∀ a, Nonempty (P a)] : Nonempty (Σ a, P a) :=
  ⟨⟨Classical.arbitrary α, Classical.arbitrary (P (Classical.arbitrary α))⟩⟩

private lemma polarApproxPrefixWeight_eq_ciSup {Y : Type*} {n i : ℕ} (W : ZMod 2 → Y → ℝ)
    (G : Matrix (Fin n) (Fin n) (ZMod 2)) (u : Fin (i + 1) → ZMod 2) (yOut : Fin n → Y) :
    polarApproxPrefixWeight W G i u yOut =
      ⨆ w : ExtPrefix n (i + 1) u, ∏ j : Fin n, W ((w.val ᵥ* G) j) (yOut j) := by
  rw [polarApproxPrefixWeight_eq_sSup, ← sSup_range]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_polarPrefixFinset_iff, Set.mem_range,
    Subtype.exists, channelBlockLikelihood_apply]
  tauto

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private def splitHalfEquiv (t : ℕ) :
    (Fin (2 ^ (t + 1)) → ZMod 2) ≃ (Fin (2 ^ t) → ZMod 2) × (Fin (2 ^ t) → ZMod 2) where
  toFun w := (evenHalf w + oddHalf w, oddHalf w)
  invFun pq m := if _ : m.val % 2 = 0 then
    pq.1 ⟨m.val / 2, by have h := m.isLt; omega⟩ + pq.2 ⟨m.val / 2, by have h := m.isLt; omega⟩
    else pq.2 ⟨m.val / 2, by have h := m.isLt; omega⟩
  left_inv w := by
    ext m; have hm_lt := m.isLt; by_cases hm : m.val % 2 = 0
    · simp only [hm, ↓reduceDIte, Pi.add_apply, evenHalf_apply, oddHalf_apply]
      rw [add_assoc, zmod_two_add_self, add_zero]
      exact congrArg w (Fin.ext (show 2 * (m.val / 2) = m.val by omega))
    · simp only [hm, ↓reduceDIte, oddHalf_apply]
      exact congrArg w (Fin.ext (show 2 * (m.val / 2) + 1 = m.val by omega))
  right_inv pq := by
    rcases pq with ⟨p, q⟩; ext k
    · have h0 : (2 * k.val) % 2 = 0 := by omega
      have h1 : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
      simp only [Pi.add_apply, evenHalf_apply, oddHalf_apply, h0, ↓reduceDIte, h1,
        Nat.mul_div_right _ (by decide : 0 < 2), show (2 * k.val + 1) / 2 = k.val by omega,
        add_assoc, zmod_two_add_self, add_zero]
    · have h1 : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
      simp only [oddHalf_apply, h1, ↓reduceDIte, show (2 * k.val + 1) / 2 = k.val by omega]

private lemma splitHalfEquiv_symm_of_even (t : ℕ) (p q : Fin (2 ^ t) → ZMod 2)
    (m : Fin (2 ^ (t + 1))) (hm : m.val % 2 = 0) :
    (splitHalfEquiv t).symm (p, q) m = p ⟨m.val / 2, by omega⟩ + q ⟨m.val / 2, by omega⟩ := by
  simp [splitHalfEquiv, hm]

private lemma splitHalfEquiv_symm_of_odd (t : ℕ) (p q : Fin (2 ^ t) → ZMod 2)
    (m : Fin (2 ^ (t + 1))) (hm : ¬ m.val % 2 = 0) :
    (splitHalfEquiv t).symm (p, q) m = q ⟨m.val / 2, by omega⟩ := by simp [splitHalfEquiv, hm]

private lemma prod_channel_succ_symm {Y : Type*} (W : ZMod 2 → Y → ℝ) (t : ℕ)
    (p q : Fin (2 ^ t) → ZMod 2) (yOut : Fin (2 ^ (t + 1)) → Y) :
    (∏ j : Fin (2 ^ (t + 1)),
      W (((splitHalfEquiv t).symm (p, q) ᵥ* polarTransformMatrix (t + 1)) j) (yOut j)) =
      (∏ k : Fin (2 ^ t), W ((p ᵥ* polarTransformMatrix t) k) (evenHalf yOut k)) *
      (∏ k : Fin (2 ^ t), W ((q ᵥ* polarTransformMatrix t) k) (oddHalf yOut k)) := by
  let w := (splitHalfEquiv t).symm (p, q)
  have hpq := (splitHalfEquiv t).right_inv (p, q)
  have hp_eq : evenHalf w + oddHalf w = p := congrArg Prod.fst hpq
  have hq_eq : oddHalf w = q := congrArg Prod.snd hpq
  rw [← Equiv.prod_comp (finProdTwoEquiv t), Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, Finset.prod_mul_distrib]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ ↦ ?_
  · have h0 : finProdTwoEquiv t (k, 0) = ⟨2 * k.val, by have := k.isLt; omega⟩ :=
      Fin.ext (by simp)
    rw [h0, vecMul_polarTransformMatrix_succ_even, hp_eq, evenHalf_apply]
  · have h1 : finProdTwoEquiv t (k, 1) = ⟨2 * k.val + 1, by have := k.isLt; omega⟩ :=
      Fin.ext (by simp)
    rw [h1, vecMul_polarTransformMatrix_succ_odd, hq_eq, oddHalf_apply]

private lemma prod_channel_nonneg {Y : Type*} (W : ZMod 2 → Y → ℝ) (t : ℕ) (y : Fin (2 ^ t) → Y)
    (hy : ∀ k, 0 ≤ W 0 (y k) ∧ 0 ≤ W 1 (y k)) (p : Fin (2 ^ t) → ZMod 2) :
    0 ≤ ∏ k : Fin (2 ^ t), W ((p ᵥ* polarTransformMatrix t) k) (y k) := by
  refine Finset.prod_nonneg fun k _ ↦ ?_
  rcases zmod_two_eq_zero_or_one ((p ᵥ* polarTransformMatrix t) k) with h | h <;>
    simp [h, (hy k).1, (hy k).2]

private lemma ciSup_equiv {α β : Type*} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (e : α ≃ β) (f : β → ℝ) : (⨆ b, f b) = ⨆ a, f (e a) := by
  refine le_antisymm (ciSup_le fun b ↦ ?_)
    (ciSup_le fun a ↦ le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) (e a))
  have h := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun a ↦ f (e a))) (e.symm b)
  simpa only [Equiv.apply_symm_apply] using h

private lemma ciSup_prod_mul {α β : Type*} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (f : α → ℝ) (g : β → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) :
    (⨆ p : α × β, f p.1 * g p.2) = (⨆ a, f a) * (⨆ b, g b) := by
  refine le_antisymm
    (ciSup_le fun ⟨a, b⟩ ↦ mul_le_mul (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) a)
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range g)) b) (hg b)
      (le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range f)) a (hf a))) ?_
  obtain ⟨a₀, ha₀⟩ := exists_eq_ciSup_of_finite (f := f)
  obtain ⟨b₀, hb₀⟩ := exists_eq_ciSup_of_finite (f := g)
  rw [← ha₀, ← hb₀]
  exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun p : α × β ↦ f p.1 * g p.2)) (a₀, b₀)

private lemma ciSup_extPrefix_prod_mul {Y : Type*} (W : ZMod 2 → Y → ℝ) (t k : ℕ)
    (u₁ u₂ : Fin (k + 1) → ZMod 2) (yOut : Fin (2 ^ (t + 1)) → Y)
    (hy : ∀ j, 0 ≤ W 0 (yOut j) ∧ 0 ≤ W 1 (yOut j)) :
    (⨆ pq : ExtPrefix (2 ^ t) (k + 1) u₁ × ExtPrefix (2 ^ t) (k + 1) u₂,
      (∏ j : Fin (2 ^ t), W ((pq.1.val ᵥ* polarTransformMatrix t) j) (evenHalf yOut j)) *
      (∏ j : Fin (2 ^ t), W ((pq.2.val ᵥ* polarTransformMatrix t) j) (oddHalf yOut j))) =
      polarApproxPrefixWeight W (polarTransformMatrix t) k u₁ (evenHalf yOut) *
      polarApproxPrefixWeight W (polarTransformMatrix t) k u₂ (oddHalf yOut) := by
  rw [polarApproxPrefixWeight_eq_ciSup, polarApproxPrefixWeight_eq_ciSup]
  exact ciSup_prod_mul
    (fun p : ExtPrefix (2 ^ t) (k + 1) u₁ ↦
      ∏ j, W ((p.val ᵥ* polarTransformMatrix t) j) (evenHalf yOut j))
    (fun q : ExtPrefix (2 ^ t) (k + 1) u₂ ↦
      ∏ j, W ((q.val ᵥ* polarTransformMatrix t) j) (oddHalf yOut j))
    (fun p ↦ prod_channel_nonneg W t (evenHalf yOut) (fun _ ↦ hy _) p.val)
    (fun q ↦ prod_channel_nonneg W t (oddHalf yOut) (fun _ ↦ hy _) q.val)

private lemma ciSup_sigma_zmod_two {P : ZMod 2 → Type*} [∀ x, Finite (P x)]
    [∀ x, Nonempty (P x)] (h : (x : ZMod 2) → P x → ℝ) :
    (⨆ s : Σ x : ZMod 2, P x, h s.1 s.2) = max (⨆ y : P 0, h 0 y) (⨆ y : P 1, h 1 y) := by
  refine le_antisymm (ciSup_le fun ⟨x, y⟩ ↦ ?_) (max_le
    (ciSup_le fun y ↦ le_ciSup (f := fun s : Σ x : ZMod 2, P x ↦ h s.1 s.2)
      (Set.Finite.bddAbove (Set.finite_range _)) ⟨0, y⟩)
    (ciSup_le fun y ↦ le_ciSup (f := fun s : Σ x : ZMod 2, P x ↦ h s.1 s.2)
      (Set.Finite.bddAbove (Set.finite_range _)) ⟨1, y⟩))
  rcases zmod_two_eq_zero_or_one x with rfl | rfl
  · exact le_max_of_le_left (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) y)
  · exact le_max_of_le_right (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) y)

private lemma fin_snoc_of_lt {α : Type*} {n : ℕ} (f : Fin n → α) (x : α)
    {k : Fin (n + 1)} (hk : k.val < n) : @Fin.snoc n (fun _ ↦ α) f x k = f ⟨k.val, hk⟩ := by
  rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
  · simp
  · rw [Fin.val_last] at hk; omega

private lemma fin_snoc_of_eq {α : Type*} {n : ℕ} (f : Fin n → α) (x : α)
    {k : Fin (n + 1)} (hk : k.val = n) : @Fin.snoc n (fun _ ↦ α) f x k = x := by
  rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
  · have hj := j.isLt; rw [Fin.val_castSucc] at hk; omega
  · simp [@Fin.snoc_last n (fun _ ↦ α)]

private lemma extPrefix_xor_lt {t i : ℕ} (hi : i < 2 ^ (t + 1)) (v : Fin i → ZMod 2) (b : ZMod 2)
    (w : ExtPrefix (2 ^ (t + 1)) (i + 1) (Fin.snoc v b)) (k : Fin (i / 2)) (hk : k.val < 2 ^ t) :
    (evenHalf w.val + oddHalf w.val) ⟨k.val, hk⟩ = prefixXor v k := by
  have h2k : 2 * k.val < i := by omega
  have h2k1 : 2 * k.val + 1 < i := by omega
  have hw0 := w.property ⟨2 * k.val, Nat.lt_succ_of_lt h2k⟩ (by omega)
  have hw1 := w.property ⟨2 * k.val + 1, Nat.lt_succ_of_lt h2k1⟩ (by omega)
  rw [fin_snoc_of_lt v b h2k] at hw0; rw [fin_snoc_of_lt v b h2k1] at hw1
  simp only [Pi.add_apply, evenHalf_apply, oddHalf_apply, hw0, hw1]

private lemma extPrefix_odd_lt {t i : ℕ} (hi : i < 2 ^ (t + 1)) (v : Fin i → ZMod 2) (b : ZMod 2)
    (w : ExtPrefix (2 ^ (t + 1)) (i + 1) (Fin.snoc v b)) (k : Fin (i / 2)) (hk : k.val < 2 ^ t) :
    oddHalf w.val ⟨k.val, hk⟩ = prefixOdd v k := by
  have h2k1 : 2 * k.val + 1 < i := by omega
  have hw1 := w.property ⟨2 * k.val + 1, Nat.lt_succ_of_lt h2k1⟩ (by omega)
  rw [fin_snoc_of_lt v b h2k1] at hw1; exact hw1

private lemma splitHalfEquiv_symm_prefix (t i : ℕ) (hi : i < 2 ^ (t + 1)) (v : Fin i → ZMod 2)
    (p q : Fin (2 ^ t) → ZMod 2) (hp : ∀ k : Fin (i / 2), p ⟨k.val, by omega⟩ = prefixXor v k)
    (hq : ∀ k : Fin (i / 2), q ⟨k.val, by omega⟩ = prefixOdd v k) (m : ℕ) (hm : m < 2 * (i / 2)) :
    (splitHalfEquiv t).symm (p, q) ⟨m, by omega⟩ = v ⟨m, by omega⟩ := by
  let k : Fin (i / 2) := ⟨m / 2, by omega⟩
  have hk_val : k.val = m / 2 := rfl
  by_cases hm2 : m % 2 = 0
  · rw [splitHalfEquiv_symm_of_even t p q ⟨m, by omega⟩ hm2]; dsimp only
    rw [hp k, hq k, add_assoc, zmod_two_add_self, add_zero]
    exact congrArg v (Fin.ext (show 2 * k.val = m by omega))
  · rw [splitHalfEquiv_symm_of_odd t p q ⟨m, by omega⟩ hm2]; dsimp only
    rw [hq k]; exact congrArg v (Fin.ext (show 2 * k.val + 1 = m by omega))

private lemma extPrefix_last {t k : ℕ} {u : Fin k → ZMod 2} (x : ZMod 2) (p : Fin (2 ^ t) → ZMod 2)
    (hp : ∀ m : Fin (k + 1), (hm : m.val < 2 ^ t) →
        p ⟨m.val, hm⟩ = @Fin.snoc k (fun _ ↦ ZMod 2) u x m)
    (hk : k < 2 ^ t) : p ⟨k, hk⟩ = x := by
  have h := hp (Fin.last k) hk; rwa [fin_snoc_of_eq u x (Fin.val_last k)] at h

private lemma extPrefix_last_of_div {t k : ℕ} {u : Fin k → ZMod 2} (x : ZMod 2)
    (p : Fin (2 ^ t) → ZMod 2)
    (hp : ∀ m : Fin (k + 1), (hm : m.val < 2 ^ t) →
        p ⟨m.val, hm⟩ = @Fin.snoc k (fun _ ↦ ZMod 2) u x m)
    (j : ℕ) (hj : j / 2 < 2 ^ t) (hjk : j / 2 = k) : p ⟨j / 2, hj⟩ = x := by
  have hk : k < 2 ^ t := hjk ▸ hj
  rw [show (⟨j / 2, hj⟩ : Fin (2 ^ t)) = ⟨k, hk⟩ from Fin.ext hjk, extPrefix_last x p hp hk]

private lemma extPrefix_val_last {t i : ℕ} (hi : i < 2 ^ (t + 1)) (v : Fin i → ZMod 2) (b : ZMod 2)
    (w : ExtPrefix (2 ^ (t + 1)) (i + 1) (Fin.snoc v b))
    {m : ℕ} (hm : m < 2 ^ (t + 1)) (hmi : m = i) : w.val ⟨m, hm⟩ = b := by
  have h := w.property ⟨i, Nat.lt_succ_self i⟩ hi; rw [fin_snoc_of_eq v b rfl] at h
  rwa [show (⟨m, hm⟩ : Fin (2 ^ (t + 1))) = ⟨i, hi⟩ from Fin.ext hmi]

private def extPrefixEvenEquiv (t i : ℕ) (hi : i < 2 ^ (t + 1)) (hi2 : i % 2 = 0)
    (v : Fin i → ZMod 2) (b : ZMod 2) :
    ExtPrefix (2 ^ (t + 1)) (i + 1) (Fin.snoc v b) ≃ Σ x : ZMod 2,
      ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixXor v) x) ×
      ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixOdd v) (x + b)) where
  toFun w :=
    let p := evenHalf w.val + oddHalf w.val
    let q := oddHalf w.val
    let hi_half : i / 2 < 2 ^ t := by omega
    let x := p ⟨i / 2, hi_half⟩
    ⟨x, ⟨⟨p, fun k hk ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.isLt) with hlt | heq
        · rw [fin_snoc_of_lt _ x hlt]; exact extPrefix_xor_lt hi v b w ⟨k.val, hlt⟩ hk
        · rw [fin_snoc_of_eq _ x heq]; exact congrArg p (Fin.ext heq)⟩,
      ⟨q, fun k hk ↦ by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.isLt) with hlt | heq
        · rw [fin_snoc_of_lt _ (x + b) hlt]; exact extPrefix_odd_lt hi v b w ⟨k.val, hlt⟩ hk
        · rw [fin_snoc_of_eq _ (x + b) heq]
          have hq_eq : q ⟨i / 2, hi_half⟩ = q ⟨k.val, hk⟩ := congrArg q (Fin.ext heq.symm)
          simp only [x, p, Pi.add_apply, evenHalf_apply]
          rw [extPrefix_val_last hi v b w (by omega) (by omega), ← hq_eq, add_comm b (q _),
            add_assoc, zmod_two_add_self, add_zero]⟩⟩⟩
  invFun | ⟨x, ⟨p, hp⟩, ⟨q, hq⟩⟩ => ⟨(splitHalfEquiv t).symm (p, q), fun j hj ↦ by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hlt | heq
    · rw [fin_snoc_of_lt v b hlt]
      refine splitHalfEquiv_symm_prefix t i hi v p q ?_ ?_ j.val (by omega)
      · intro k; have h := hp k.castSucc (by omega); rwa [fin_snoc_of_lt _ x k.isLt] at h
      · intro k; have h := hq k.castSucc (by omega); rwa [fin_snoc_of_lt _ (x + b) k.isLt] at h
    · rw [fin_snoc_of_eq v b heq]
      have hjm : (⟨j.val, hj⟩ : Fin (2 ^ (t + 1))).val % 2 = 0 := show j.val % 2 = 0 by omega
      rw [splitHalfEquiv_symm_of_even t p q ⟨j.val, hj⟩ hjm]; dsimp only
      rw [extPrefix_last_of_div x p hp j.val (by omega) (by omega),
        extPrefix_last_of_div (x + b) q hq j.val (by omega) (by omega),
        ← add_assoc, zmod_two_add_self x, zero_add]⟩
  left_inv w := Subtype.ext ((splitHalfEquiv t).left_inv w.val)
  right_inv
    | ⟨x, ⟨p, hp⟩, ⟨q, hq⟩⟩ => by
      have hpq := (splitHalfEquiv t).right_inv (p, q)
      have hp_eq : evenHalf ((splitHalfEquiv t).symm (p, q)) +
          oddHalf ((splitHalfEquiv t).symm (p, q)) = p := congrArg Prod.fst hpq
      have hq_eq : oddHalf ((splitHalfEquiv t).symm (p, q)) = q := congrArg Prod.snd hpq
      have hx_eq : (evenHalf ((splitHalfEquiv t).symm (p, q)) +
          oddHalf ((splitHalfEquiv t).symm (p, q))) ⟨i / 2, by omega⟩ = x := by
        rw [hp_eq]; exact extPrefix_last x p hp (by omega)
      rcases hx_eq with rfl
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hp_eq) (Subtype.ext hq_eq)))

private def extPrefixOddEquiv (t i : ℕ) (hi : i < 2 ^ (t + 1)) (hi2 : ¬ (i % 2 = 0))
    (v : Fin i → ZMod 2) (b : ZMod 2) :
    ExtPrefix (2 ^ (t + 1)) (i + 1) (Fin.snoc v b) ≃
      ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixXor v) (v ⟨i - 1, by omega⟩ + b)) ×
      ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixOdd v) b) where
  toFun w :=
    let p := evenHalf w.val + oddHalf w.val
    let q := oddHalf w.val
    ⟨⟨p, fun k hk ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.isLt) with hlt | heq
      · rw [fin_snoc_of_lt _ (v ⟨i - 1, by omega⟩ + b) hlt]
        exact extPrefix_xor_lt hi v b w ⟨k.val, hlt⟩ hk
      · rw [fin_snoc_of_eq _ (v ⟨i - 1, by omega⟩ + b) heq]
        simp only [p, Pi.add_apply, evenHalf_apply, oddHalf_apply]
        have hi1 : i - 1 < i := by omega
        have hw1 : w.val ⟨2 * k.val, by omega⟩ = v ⟨i - 1, hi1⟩ := by
          have h := w.property ⟨i -
              1, Nat.lt_succ_of_lt hi1⟩ (by omega); rw [fin_snoc_of_lt v b hi1] at h
          rwa [show (⟨2 * k.val, by omega⟩ : Fin (2 ^ (t + 1))) = ⟨i - 1, by omega⟩ from
            Fin.ext (show 2 * k.val = i - 1 by omega)]
        rw [hw1, extPrefix_val_last hi v b w (by omega) (by omega)]⟩,
    ⟨q, fun k hk ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.isLt) with hlt | heq
      · rw [fin_snoc_of_lt _ b hlt]; exact extPrefix_odd_lt hi v b w ⟨k.val, hlt⟩ hk
      · rw [fin_snoc_of_eq _ b heq]; simp only [q, oddHalf_apply]
        exact extPrefix_val_last hi v b w (by omega) (by omega)⟩⟩
  invFun | ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ => ⟨(splitHalfEquiv t).symm (p, q), fun j hj ↦ by
    rcases lt_trichotomy j.val (i - 1) with hjlt | hjeq1 | hjgt
    · rw [fin_snoc_of_lt v b (by omega)]
      refine splitHalfEquiv_symm_prefix t i hi v p q ?_ ?_ j.val (by omega)
      · intro k; have h := hp k.castSucc (by omega); rwa [fin_snoc_of_lt _ _ k.isLt] at h
      · intro k; have h := hq k.castSucc (by omega); rwa [fin_snoc_of_lt _ _ k.isLt] at h
    · rw [fin_snoc_of_lt v b (by omega)]
      have hjm : (⟨j.val, hj⟩ : Fin (2 ^ (t + 1))).val % 2 = 0 := show j.val % 2 = 0 by omega
      rw [splitHalfEquiv_symm_of_even t p q ⟨j.val, hj⟩ hjm]; dsimp only
      rw [extPrefix_last_of_div (v ⟨i - 1, by omega⟩ + b) p hp j.val (by omega) (by omega),
        extPrefix_last_of_div b q hq j.val (by omega) (by omega),
        add_assoc, zmod_two_add_self, add_zero]
      exact congrArg v (Fin.ext (show i - 1 = j.val by omega))
    · rw [fin_snoc_of_eq v b (by omega)]
      have hjm : ¬ ((⟨j.val, hj⟩ : Fin (2 ^ (t + 1))).val % 2 = 0) :=
          show ¬ (j.val % 2 = 0) by omega
      rw [splitHalfEquiv_symm_of_odd t p q ⟨j.val, hj⟩ hjm]; dsimp only
      exact extPrefix_last_of_div b q hq j.val (by omega) (by omega)⟩
  left_inv w := Subtype.ext ((splitHalfEquiv t).left_inv w.val)
  right_inv
    | ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ => by
      have hpq := (splitHalfEquiv t).right_inv (p, q)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))

private lemma ciSup_eq_of_forall_eq {α : Type*} [Nonempty α] (f : α → ℝ) (a₀ : α)
    (h : ∀ a, f a = f a₀) : (⨆ a, f a) = f a₀ :=
  le_antisymm (ciSup_le fun a ↦ le_of_eq (h a))
    (le_ciSup ⟨f a₀, by rintro _ ⟨a, rfl⟩; exact le_of_eq (h a)⟩ a₀)

private lemma polarApproxPrefixWeight_polarTransformMatrix_zero {Y : Type*} (W : ZMod 2 → Y → ℝ)
    (v : Fin 0 → ZMod 2) (b : ZMod 2) (yOut : Fin (2 ^ 0) → Y) :
    polarApproxPrefixWeight W (polarTransformMatrix 0) 0 (Fin.snoc v b) yOut =
      W b (yOut ⟨0, Nat.one_pos⟩) := by
  let w₀ : ExtPrefix (2 ^ 0) 1 (Fin.snoc v b) := ⟨fun _ ↦ b, fun j _ ↦ by
    have hj0 : j = 0 := Fin.ext (by omega); subst hj0; exact fin_snoc_of_eq v b (Fin.val_last 0)⟩
  rw [polarApproxPrefixWeight_eq_ciSup, ciSup_eq_of_forall_eq _ w₀ (fun w ↦ by
    have hw : w = w₀ := by
      ext m; have hm0 : m = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega); subst hm0
      exact extPrefix_last b w.val w.property Nat.one_pos
    rw [hw])]
  have hfin : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, Nat.one_pos⟩} := by
    ext j; simp [Fin.ext_iff]
  rw [hfin, Finset.prod_singleton]; congr 1
  simp only [Matrix.vecMul, dotProduct, hfin, Finset.sum_singleton,
    polarTransformMatrix_zero, Matrix.one_apply_eq, mul_one]
  rfl

private lemma polarApproxPrefixWeight_polarTransformMatrix_succ_even {Y : Type*}
    (W : ZMod 2 → Y → ℝ) (t i : ℕ) (hi : i < 2 ^ (t + 1)) (hi2 : i % 2 = 0)
    (v : Fin i → ZMod 2) (b : ZMod 2) (yOut : Fin (2 ^ (t + 1)) → Y)
    (hy : ∀ k, 0 ≤ W 0 (yOut k) ∧ 0 ≤ W 1 (yOut k)) :
    polarApproxPrefixWeight W (polarTransformMatrix (t + 1)) i (Fin.snoc v b) yOut =
      max
        (polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
          (Fin.snoc (prefixXor v) 0) (evenHalf yOut) *
         polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
          (Fin.snoc (prefixOdd v) (0 + b)) (oddHalf yOut))
        (polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
          (Fin.snoc (prefixXor v) 1) (evenHalf yOut) *
         polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
          (Fin.snoc (prefixOdd v) (1 + b)) (oddHalf yOut)) := by
  rw [polarApproxPrefixWeight_eq_ciSup, ciSup_equiv (extPrefixEvenEquiv t i hi hi2 v b).symm]
  have hterm : ∀ s : Σ x : ZMod 2, ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixXor v) x) ×
      ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixOdd v) (x + b)),
      (∏ j : Fin (2 ^ (t + 1)),
        W ((((extPrefixEvenEquiv t i hi hi2 v b).symm s).val ᵥ*
          polarTransformMatrix (t + 1)) j) (yOut j)) =
      (∏ k : Fin (2 ^ t), W ((s.2.1.val ᵥ* polarTransformMatrix t) k) (evenHalf yOut k)) *
      (∏ k : Fin (2 ^ t), W ((s.2.2.val ᵥ* polarTransformMatrix t) k) (oddHalf yOut k)) :=
    fun ⟨_, ⟨p, _⟩, ⟨q, _⟩⟩ ↦ prod_channel_succ_symm W t p q yOut
  simp_rw [hterm, ciSup_sigma_zmod_two (h := fun (x : ZMod 2)
    (pq : ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixXor v) x) ×
      ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixOdd v) (x + b))) ↦
    (∏ k : Fin (2 ^ t), W ((pq.1.val ᵥ* polarTransformMatrix t) k) (evenHalf yOut k)) *
    (∏ k : Fin (2 ^ t), W ((pq.2.val ᵥ* polarTransformMatrix t) k) (oddHalf yOut k))),
    ciSup_extPrefix_prod_mul W t (i / 2) _ _ yOut hy]

private lemma polarApproxPrefixWeight_polarTransformMatrix_succ_odd {Y : Type*}
    (W : ZMod 2 → Y → ℝ) (t i : ℕ) (hi : i < 2 ^ (t + 1)) (hi2 : ¬ (i % 2 = 0))
    (v : Fin i → ZMod 2) (b : ZMod 2) (yOut : Fin (2 ^ (t + 1)) → Y)
    (hy : ∀ k, 0 ≤ W 0 (yOut k) ∧ 0 ≤ W 1 (yOut k)) :
    polarApproxPrefixWeight W (polarTransformMatrix (t + 1)) i (Fin.snoc v b) yOut =
      polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
        (Fin.snoc (prefixXor v) (v ⟨i - 1, by omega⟩ + b)) (evenHalf yOut) *
      polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
        (Fin.snoc (prefixOdd v) b) (oddHalf yOut) := by
  rw [polarApproxPrefixWeight_eq_ciSup, ciSup_equiv (extPrefixOddEquiv t i hi hi2 v b).symm]
  have hterm : ∀ pq :
      ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixXor v) (v ⟨i - 1, by omega⟩ + b)) ×
      ExtPrefix (2 ^ t) (i / 2 + 1) (Fin.snoc (prefixOdd v) b),
      (∏ j : Fin (2 ^ (t + 1)),
        W ((((extPrefixOddEquiv t i hi hi2 v b).symm pq).val ᵥ*
          polarTransformMatrix (t + 1)) j) (yOut j)) =
      (∏ k : Fin (2 ^ t), W ((pq.1.val ᵥ* polarTransformMatrix t) k) (evenHalf yOut k)) *
      (∏ k : Fin (2 ^ t), W ((pq.2.val ᵥ* polarTransformMatrix t) k) (oddHalf yOut k)) :=
    fun ⟨⟨p, _⟩, ⟨q, _⟩⟩ ↦ prod_channel_succ_symm W t p q yOut
  simp_rw [hterm]; exact ciSup_extPrefix_prod_mul W t (i / 2) _ _ yOut hy

private lemma log_max_eq_max_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h <;>
    [rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)];
     rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]]

private lemma log_mul_div_mul {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log (a * b / (c * d)) = Real.log (a / c) + Real.log (b / d) := by
  rw [Real.log_div (ne_of_gt (mul_pos ha hb)) (ne_of_gt (mul_pos hc hd)),
    Real.log_mul (ne_of_gt ha) (ne_of_gt hb), Real.log_mul (ne_of_gt hc) (ne_of_gt hd),
    Real.log_div (ne_of_gt ha) (ne_of_gt hc), Real.log_div (ne_of_gt hb) (ne_of_gt hd)]; ring

/-- Exact max-log equivalence for Arıkan's recursive LLR: `arikanLLR t i v y` equals
`log (polarApproxPrefixWeight W (polarTransformMatrix t) i (Fin.snoc v 0) yOut / ... 1 yOut)`. -/
theorem arikanLLR_eq_log_ratio {Y : Type*} (W : ZMod 2 → Y → ℝ) (t i : ℕ)
    (hi : i < 2 ^ t) (v : Fin i → ZMod 2) (yOut : Fin (2 ^ t) → Y)
    (hy : ∀ k, 0 < W 0 (yOut k) ∧ 0 < W 1 (yOut k)) :
    arikanLLR t i v (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) =
      Real.log (polarApproxPrefixWeight W (polarTransformMatrix t) i (Fin.snoc v 0) yOut /
        polarApproxPrefixWeight W (polarTransformMatrix t) i (Fin.snoc v 1) yOut) := by
  induction t generalizing i with
  | zero =>
    obtain rfl : i = 0 := by simpa using hi
    rw [arikanLLR_zero, polarApproxPrefixWeight_polarTransformMatrix_zero,
      polarApproxPrefixWeight_polarTransformMatrix_zero]
  | succ t ih =>
    have hi_half : i / 2 < 2 ^ t := by omega
    have hy_nonneg : ∀ k, 0 ≤ W 0 (yOut k) ∧ 0 ≤ W 1 (yOut k) :=
      fun k ↦ ⟨le_of_lt (hy k).1, le_of_lt (hy k).2⟩
    let A₀ :=
      polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
        (Fin.snoc (prefixXor v) 0) (evenHalf yOut)
    let A₁ :=
      polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
        (Fin.snoc (prefixXor v) 1) (evenHalf yOut)
    let B₀ :=
      polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
        (Fin.snoc (prefixOdd v) 0) (oddHalf yOut)
    let B₁ :=
      polarApproxPrefixWeight W (polarTransformMatrix t) (i / 2)
        (Fin.snoc (prefixOdd v) 1) (oddHalf yOut)
    have hA₀ : 0 < A₀ := polarApproxPrefixWeight_pos _ _ _ _ _ fun _ ↦ hy _
    have hA₁ : 0 < A₁ := polarApproxPrefixWeight_pos _ _ _ _ _ fun _ ↦ hy _
    have hB₀ : 0 < B₀ := polarApproxPrefixWeight_pos _ _ _ _ _ fun _ ↦ hy _
    have hB₁ : 0 < B₁ := polarApproxPrefixWeight_pos _ _ _ _ _ fun _ ↦ hy _
    have iha : arikanLLR t (i / 2) (prefixXor v)
        (evenHalf fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) = Real.log (A₀ / A₁) :=
      ih _ hi_half _ _ fun _ ↦ hy _
    have ihb : arikanLLR t (i / 2) (prefixOdd v)
        (oddHalf fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) = Real.log (B₀ / B₁) :=
      ih _ hi_half _ _ fun _ ↦ hy _
    by_cases hi2 : i % 2 = 0
    · rw [arikanLLR_succ_of_even t i hi2, iha, ihb,
        polarApproxPrefixWeight_polarTransformMatrix_succ_even W t i hi hi2 v 0 yOut hy_nonneg,
        polarApproxPrefixWeight_polarTransformMatrix_succ_even W t i hi hi2 v 1 yOut hy_nonneg,
        show (0 : ZMod 2) + 0 = 0 from rfl, show (1 : ZMod 2) + 0 = 1 from rfl,
        show (0 : ZMod 2) + 1 = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from rfl,
        Real.log_div (ne_of_gt (lt_max_of_lt_left (mul_pos hA₀ hB₀)))
          (ne_of_gt (lt_max_of_lt_left (mul_pos hA₀ hB₁))),
        log_max_eq_max_log (mul_pos hA₀ hB₀) (mul_pos hA₁ hB₁),
        log_max_eq_max_log (mul_pos hA₀ hB₁) (mul_pos hA₁ hB₀),
        Real.log_mul (ne_of_gt hA₀) (ne_of_gt hB₀), Real.log_mul (ne_of_gt hA₁) (ne_of_gt hB₁),
        Real.log_mul (ne_of_gt hA₀) (ne_of_gt hB₁), Real.log_mul (ne_of_gt hA₁) (ne_of_gt hB₀),
        arikanMinSumQ_eq_max_sub, Real.log_div (ne_of_gt hA₀) (ne_of_gt hA₁),
        Real.log_div (ne_of_gt hB₀) (ne_of_gt hB₁)]
      have hmax1 : max (Real.log A₀ + Real.log B₀) (Real.log A₁ + Real.log B₁) =
          max ((Real.log A₀ - Real.log A₁) + (Real.log B₀ - Real.log B₁)) 0 +
            (Real.log A₁ + Real.log B₁) := by rw [← max_add_add_right]; congr 1 <;> ring
      have hmax2 : max (Real.log A₀ + Real.log B₁) (Real.log A₁ + Real.log B₀) =
          max (Real.log A₀ - Real.log A₁) (Real.log B₀ - Real.log B₁) +
            (Real.log A₁ + Real.log B₁) := by rw [← max_add_add_right]; congr 1 <;> ring
      rw [hmax1, hmax2]; ring
    · rw [arikanLLR_succ_of_odd t i hi2, iha, ihb,
        polarApproxPrefixWeight_polarTransformMatrix_succ_odd W t i hi hi2 v 0 yOut hy_nonneg,
        polarApproxPrefixWeight_polarTransformMatrix_succ_odd W t i hi hi2 v 1 yOut hy_nonneg]
      rcases zmod_two_eq_zero_or_one (v ⟨i - 1, by omega⟩) with hu | hu <;> rw [hu]
      · rw [show (0 : ZMod 2) + 0 = 0 from rfl, show (0 : ZMod 2) + 1 = 1 from rfl,
          arikanCheckNodeP_zero, log_mul_div_mul hA₀ hB₀ hA₁ hB₁]
      · rw [show (1 : ZMod 2) + 0 = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from rfl,
          arikanCheckNodeP_one, log_mul_div_mul hA₁ hB₀ hA₀ hB₁, ← Real.log_inv (A₀ / A₁), inv_div]

end RecursiveLLR

/-! ### 4. Path Scores, Ellipsoidal Weight, and Walsh–Hadamard Identity -/

section PathScoreAndEllipsoidalWeight

/-- Successive-cancellation path score $\sum_{k=0}^{i} \tau(S_t^{(k)}(v_0^{k-1}, y), v_k)$. -/
def arikanPathScore (t i : ℕ) (v : Fin (i + 1) → ZMod 2) (y : Fin (2 ^ t) → ℝ) : ℝ :=
  ∑ k : Fin (i + 1),
    scPathPenalty (arikanLLR t k.val (fun j ↦ v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) y) (v k)

/-- Definitional unfolding of `InformationTheory.arikanPathScore`. -/
theorem arikanPathScore_def (t i : ℕ) (v : Fin (i + 1) → ZMod 2) (y : Fin (2 ^ t) → ℝ) :
    arikanPathScore t i v y = ∑ k : Fin (i + 1),
      scPathPenalty (arikanLLR t k.val (fun j ↦ v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) y) (v k) :=
  (rfl)

/-- Base-case evaluation of `arikanPathScore` at phase `i = 0`. -/
@[simp, grind =]
theorem arikanPathScore_zero (t : ℕ) (v : Fin 1 → ZMod 2) (y : Fin (2 ^ t) → ℝ) :
    arikanPathScore t 0 v y = scPathPenalty (arikanLLR t 0 Fin.elim0 y) (v 0) := by
  have hfin : (Finset.univ : Finset (Fin 1)) = {0} := by ext j; simp [Fin.ext_iff]
  rw [arikanPathScore, hfin, Finset.sum_singleton]; congr 2; ext j; exact Fin.elim0 j

/-- One-step recurrence for `arikanPathScore` at phase `i + 1`. -/
theorem arikanPathScore_succ (t i : ℕ) (v : Fin (i + 2) → ZMod 2) (y : Fin (2 ^ t) → ℝ) :
    arikanPathScore t (i + 1) v y = arikanPathScore t i (fun k ↦ v k.castSucc) y +
      scPathPenalty (arikanLLR t (i + 1) (fun j ↦ v j.castSucc) y) (v (Fin.last (i + 1))) := by
  rw [arikanPathScore, Fin.sum_univ_castSucc, arikanPathScore]; rfl

/-- Ellipsoidal weight (correlation discrepancy) $E(c, s) = \sum_{i=0}^{n-1} \tau(s_i, c_i)$. -/
def ellipsoidalWeight {n : ℕ} (c : Fin n → ZMod 2) (s : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, scPathPenalty (s i) (c i)

/-- Definitional unfolding of `InformationTheory.ellipsoidalWeight`. -/
theorem ellipsoidalWeight_def {n : ℕ} (c : Fin n → ZMod 2) (s : Fin n → ℝ) :
    ellipsoidalWeight c s = ∑ i : Fin n, scPathPenalty (s i) (c i) := (rfl)

/-- Empty-vector evaluation of `ellipsoidalWeight`. -/
@[simp, grind =] theorem ellipsoidalWeight_zero (c : Fin 0 → ZMod 2) (s : Fin 0 → ℝ) :
    ellipsoidalWeight c s = 0 := by simp [ellipsoidalWeight]

private def arikanPathTerm (t m : ℕ) (v : Fin m → ZMod 2) (y : Fin (2 ^ t) → ℝ) (k : Fin m) : ℝ :=
  scPathPenalty (arikanLLR t k.val (fun j ↦ v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) y) (v k)

private lemma arikanPathTerm_cast {t m₁ m₂ : ℕ} (hm : m₁ = m₂) (k : Fin m₂)
    (v : Fin m₂ → ZMod 2) (y : Fin (2 ^ t) → ℝ) :
    arikanPathTerm t m₁ (v ∘ Fin.cast hm) y ((finCongr hm).symm k) =
      arikanPathTerm t m₂ v y k := by subst hm; rfl

private lemma arikanPathScore_succ_pow (t : ℕ) (v : Fin (2 ^ (t + 1)) → ZMod 2)
    (s : Fin (2 ^ (t + 1)) → ℝ) : arikanPathScore (t + 1) (2 ^ (t + 1) - 1)
      (v ∘ Fin.cast (Nat.sub_add_cancel Nat.one_le_two_pow)) s =
    arikanPathScore t (2 ^ t - 1) ((evenHalf v + oddHalf v) ∘
      Fin.cast (Nat.sub_add_cancel Nat.one_le_two_pow)) (evenHalf s) +
    arikanPathScore t (2 ^ t - 1)
      (oddHalf v ∘ Fin.cast (Nat.sub_add_cancel Nat.one_le_two_pow)) (oddHalf s) := by
  have hpow : (2 ^ (t + 1) - 1) + 1 = 2 ^ (t + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have hpowt : (2 ^ t - 1) + 1 = 2 ^ t := Nat.sub_add_cancel Nat.one_le_two_pow
  change (∑ k : Fin ((2 ^ (t + 1) - 1) + 1), arikanPathTerm (t + 1) _ _ s k) =
    (∑ k : Fin ((2 ^ t - 1) + 1), arikanPathTerm t _ _ (evenHalf s) k) +
    (∑ k : Fin ((2 ^ t - 1) + 1), arikanPathTerm t _ _ (oddHalf s) k)
  rw [← Equiv.sum_comp (finCongr hpow).symm, ← Equiv.sum_comp (finCongr hpowt).symm,
    ← Equiv.sum_comp (finCongr hpowt).symm, ← Finset.sum_add_distrib,
    ← Equiv.sum_comp (finProdTwoEquiv t)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h2m_lt : 2 * m.val < 2 ^ (t + 1) := by have := m.isLt; omega
  have h2m1_lt : 2 * m.val + 1 < 2 ^ (t + 1) := by have := m.isLt; omega
  have h0 : finProdTwoEquiv t (m, 0) = ⟨2 * m.val, h2m_lt⟩ := Fin.ext (by simp)
  have h1 : finProdTwoEquiv t (m, 1) = ⟨2 * m.val + 1, h2m1_lt⟩ := Fin.ext (by simp)
  rw [h0, h1, arikanPathTerm_cast hpow ⟨2 * m.val, h2m_lt⟩ v s,
    arikanPathTerm_cast hpow ⟨2 * m.val + 1, h2m1_lt⟩ v s,
    arikanPathTerm_cast hpowt m (evenHalf v + oddHalf v) (evenHalf s),
    arikanPathTerm_cast hpowt m (oddHalf v) (oddHalf s)]
  simp only [arikanPathTerm]
  change scPathPenalty (arikanLLR (t + 1) (2 * m.val) _ s) (evenHalf v m) +
      scPathPenalty (arikanLLR (t + 1) (2 * m.val + 1) _ s) (oddHalf v m) =
    scPathPenalty (arikanLLR t m.val _ (evenHalf s)) ((evenHalf v + oddHalf v) m) +
      scPathPenalty (arikanLLR t m.val _ (oddHalf s)) (oddHalf v m)
  rw [arikanLLR_succ_even, arikanLLR_succ_odd]
  exact scPathPenalty_arikanMinSumQ_add_arikanCheckNodeP _ _ (evenHalf v m) (oddHalf v m)

/-- Exact identity between the ellipsoidal weight of $v F_t$ and the full SC path score of $v$. -/
theorem ellipsoidalWeight_vecMul_polarTransformMatrix (t : ℕ) (v : Fin (2 ^ t) → ZMod 2)
    (s : Fin (2 ^ t) → ℝ) : ellipsoidalWeight (v ᵥ* polarTransformMatrix t) s =
      arikanPathScore t (2 ^ t - 1) (v ∘ Fin.cast (Nat.sub_add_cancel Nat.one_le_two_pow)) s := by
  induction t with
  | zero =>
    have hfin : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, Nat.one_pos⟩} := by
      ext j; simp [Fin.ext_iff]
    have hfin1 : (Finset.univ : Finset (Fin ((2 ^ 0 - 1) + 1))) = {⟨0, Nat.one_pos⟩} := by
      ext j; simp [Fin.ext_iff]
    rw [ellipsoidalWeight, hfin, Finset.sum_singleton, arikanPathScore, hfin1, Finset.sum_singleton]
    have hvm : (v ᵥ* polarTransformMatrix 0) ⟨0, Nat.one_pos⟩ = v ⟨0, Nat.one_pos⟩ := by
      simp only [Matrix.vecMul, dotProduct, hfin, Finset.sum_singleton,
        polarTransformMatrix_zero, Matrix.one_apply_eq, mul_one]
    rw [hvm]; rfl
  | succ t ih =>
    rw [arikanPathScore_succ_pow, ← ih (evenHalf v + oddHalf v) (evenHalf s),
      ← ih (oddHalf v) (oddHalf s), ellipsoidalWeight, ellipsoidalWeight, ellipsoidalWeight,
      ← Equiv.sum_comp (finProdTwoEquiv t), ← Finset.sum_add_distrib]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h0 : finProdTwoEquiv t (k, 0) = ⟨2 * k.val, by have := k.isLt; omega⟩ :=
      Fin.ext (by simp)
    have h1 : finProdTwoEquiv t (k, 1) = ⟨2 * k.val + 1, by have := k.isLt; omega⟩ :=
      Fin.ext (by simp)
    rw [h0, h1, vecMul_polarTransformMatrix_succ_even, vecMul_polarTransformMatrix_succ_odd,
      evenHalf_apply, oddHalf_apply]

/-- Walsh–Hadamard form $E(c, s) = \frac{1}{2}\bigl(\sum_i (-1)^{c_i} s_i - \sum_i |s_i|\bigr)$. -/
theorem ellipsoidalWeight_eq_half_sub (n : ℕ) (c : Fin n → ZMod 2) (s : Fin n → ℝ) :
    ellipsoidalWeight c s =
      ((∑ i : Fin n, (if c i = 0 then (1 : ℝ) else -1) * s i) - ∑ i : Fin n, |s i|) / 2 := by
  have hdiv : ∀ x y : ℝ, (x - y) / 2 = x * (1 / 2) - y * (1 / 2) := fun x y ↦ by ring
  simp_rw [ellipsoidalWeight, scPathPenalty_eq_half, hdiv, Finset.sum_sub_distrib, ← Finset.sum_mul]

end PathScoreAndEllipsoidalWeight

/-! ### 5. Concrete Non-Vacuity and Benchmark Witnesses -/

section Witnesses

/-- Concrete $t = 2$ non-vacuity witness for `ellipsoidalWeight_vecMul_polarTransformMatrix`. -/
theorem ellipsoidalWeight_vecMul_polarTransformMatrix_two_witness :
    let v : Fin (2 ^ 2) → ZMod 2 := fun k ↦ if k.val = 1 then 0 else 1
    let s : Fin (2 ^ 2) → ℝ := fun k ↦ (k.val : ℝ) - 1.5
    ellipsoidalWeight (v ᵥ* polarTransformMatrix 2) s =
      arikanPathScore 2 (2 ^ 2 - 1)
        (v ∘ Fin.cast (Nat.sub_add_cancel Nat.one_le_two_pow)) s :=
  ellipsoidalWeight_vecMul_polarTransformMatrix 2 _ _

/-- Concrete binary symmetric channel witness for `arikanLLR_eq_log_ratio` at $t = 1$, $i = 0$. -/
theorem arikanLLR_eq_log_ratio_bsc_witness :
    let W : ZMod 2 → ZMod 2 → ℝ := fun x y ↦ if x = y then 4 / 5 else 1 / 5
    let yOut : Fin (2 ^ 1) → ZMod 2 := fun k ↦ if k.val = 0 then 0 else 1
    arikanLLR 1 0 Fin.elim0 (fun k ↦ Real.log (W 0 (yOut k) / W 1 (yOut k))) =
      Real.log (polarApproxPrefixWeight W (polarTransformMatrix 1) 0 (Fin.snoc Fin.elim0 0) yOut /
        polarApproxPrefixWeight W (polarTransformMatrix 1) 0 (Fin.snoc Fin.elim0 1) yOut) := by
  intro W yOut; refine arikanLLR_eq_log_ratio W 1 0 (by decide) Fin.elim0 yOut fun k ↦ ?_
  fin_cases k <;> simp [W, yOut]

end Witnesses

end InformationTheory

end
