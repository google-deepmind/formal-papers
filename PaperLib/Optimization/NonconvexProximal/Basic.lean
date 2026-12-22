module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonconvex $\ell_q$ and Group $\ell_{2,p}$ Proximal Operators

This module develops closed-form global optimality theory for the nonconvex $\ell_q$ ($0 \le q < 1$)
scalar proximal operator and its separable matrix element-wise $\ell_q$ and row-wise $\ell_{2,p}$
extensions:

1. **Scalar $\ell_q$ penalty and threshold constants** (`Optimization.nonconvexLqPenalty`,
   `Optimization.nonconvexLqJumpValue`, `Optimization.nonconvexLqThreshold`,
   `Optimization.nonconvexLqStationaryRoot`): the $\ell_0$-consistent penalty
   `x ↦ if x = 0 then 0 else |x| ^ q`, jump magnitude $c(\lambda, q) = (2\lambda(1-q))^{1/(2-q)}$,
   threshold $\kappa(\lambda, q) = (2-q)\lambda^{1/(2-q)}(2(1-q))^{(1-q)/(q-2)}$, and the unique
   upper stationary root $\varpi_q(a) > c(\lambda, q)$ solving $x - a + \lambda q x^{q-1} = 0$ for
   $a > \kappa(\lambda, q)$.
2. **Closed-form scalar $\ell_q$ proximal characterization** (`Optimization.nonconvexLqProxObj`,
   `Optimization.nonconvexLqProxSet`, `Optimization.mem_nonconvexLqProxSet_iff`,
   `Optimization.nonconvexLqProxSet_nonempty`): complete three-regime characterization of global
   minimizers of $x \mapsto \lambda \|x\|_q^q + \frac{1}{2}(x - a)^2$ across
   $|a| < \kappa(\lambda, q)$, $|a| = \kappa(\lambda, q)$, and $|a| > \kappa(\lambda, q)$.
3. **Matrix element-wise $\ell_q$ and vector/row-wise $\ell_{2,p}$ extensions**:
   `Matrix.nonconvexEntryLqPenalty`, `Matrix.nonconvexRowL2pPenalty`,
   `Optimization.nonconvexVecL2pProxObj`, `Optimization.mem_nonconvexVecL2pProxSet_iff`,
   `Matrix.isMinOn_nonconvexEntryLqProxObj_of_mem`, and
   `Matrix.isMinOn_nonconvexRowL2pProxObj_of_mem`.
4. **Base cases and sharpness witnesses**: exact $q = 0$ hard-thresholding and $q = 1/2$
   half-thresholding specializations, together with sharpness witnesses showing failure of the
   proximal characterization when $\lambda < 0$ or $q \ge 1$.

## Main declarations

- `Optimization.nonconvexLqPenalty`, `Optimization.nonconvexLqJumpValue`,
  `Optimization.nonconvexLqThreshold`, `Optimization.nonconvexLqStationaryRoot`,
  `Optimization.existsUnique_nonconvexLqRoot`.
- `Optimization.nonconvexLqProxObj`, `Optimization.nonconvexLqProxSet`,
  `Optimization.mem_nonconvexLqProxSet_iff`, `Optimization.nonconvexLqProxSet_nonempty`.
- `Optimization.nonconvexVecL2pProxObj`, `Optimization.nonconvexVecL2pProxSet`,
  `Optimization.mem_nonconvexVecL2pProxSet_iff`.
- `Matrix.nonconvexEntryLqPenalty`, `Matrix.nonconvexRowL2pPenalty`,
  `Matrix.nonconvexEntryLqPenalty_zero`, `Matrix.nonconvexEntryLqPenalty_one`,
  `Matrix.nonconvexRowL2pPenalty_zero`, `Matrix.nonconvexRowL2pPenalty_one`,
  `Matrix.isMinOn_nonconvexEntryLqProxObj_of_mem`,
  `Matrix.isMinOn_nonconvexRowL2pProxObj_of_mem`.
- `Optimization.mem_nonconvexLqProxSet_zero_iff`,
  `Optimization.mem_nonconvexLqProxSet_half_iff`,
  `Optimization.exists_nonconvexLqProxSet_empty_of_neg_lam`,
  `Optimization.exists_nonconvexLqProx_ne_zero_of_ge_one`.

## References

* Chenyi Huang, Xianchao Xiu, *Federated Structured Sparse PCA for Anomaly Detection in IoT
  Networks*, arXiv:2503.23981 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. Scalar $\ell_q$ penalty, jump value, threshold, and stationary root -/

section ScalarDefs

/-- Nonconvex $\ell_q$ scalar sparsity penalty: `0` at `x = 0`, and `|x| ^ q` for `x ≠ 0`
(agreeing with `|x| ^ q` for `q > 0` and with the $\ell_0$ indicator for `q = 0`). -/
noncomputable def nonconvexLqPenalty (q x : ℝ) : ℝ :=
  if x = 0 then 0 else |x| ^ q

theorem nonconvexLqPenalty_def (q x : ℝ) :
    nonconvexLqPenalty q x = if x = 0 then 0 else |x| ^ q := rfl

@[simp, grind =]
theorem nonconvexLqPenalty_zero_right (q : ℝ) : nonconvexLqPenalty q 0 = 0 := by
  simp [nonconvexLqPenalty_def]

@[simp, grind =]
theorem nonconvexLqPenalty_neg (q x : ℝ) :
    nonconvexLqPenalty q (-x) = nonconvexLqPenalty q x := by
  simp [nonconvexLqPenalty_def]

@[simp, grind =]
theorem nonconvexLqPenalty_abs (q x : ℝ) :
    nonconvexLqPenalty q |x| = nonconvexLqPenalty q x := by
  simp [nonconvexLqPenalty_def]

/-- Evaluation of `nonconvexLqPenalty` at a nonzero scalar. -/
theorem nonconvexLqPenalty_of_ne_zero (q : ℝ) {x : ℝ} (hx : x ≠ 0) :
    nonconvexLqPenalty q x = |x| ^ q := by
  simp [nonconvexLqPenalty_def, hx]

/-- At `q = 0`, `nonconvexLqPenalty 0 x` is the $\ell_0$ indicator `if x = 0 then 0 else 1`. -/
theorem nonconvexLqPenalty_zero_left (x : ℝ) :
    nonconvexLqPenalty 0 x = if x = 0 then 0 else 1 := by
  simp [nonconvexLqPenalty_def]

/-- For strictly positive `q`, `nonconvexLqPenalty q x` coincides with `|x| ^ q` everywhere. -/
theorem nonconvexLqPenalty_eq_rpow_of_pos {q : ℝ} (hq : 0 < q) (x : ℝ) :
    nonconvexLqPenalty q x = |x| ^ q := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hq.ne']
  · exact nonconvexLqPenalty_of_ne_zero q hx

/-- `nonconvexLqPenalty q x` is always nonnegative. -/
theorem nonconvexLqPenalty_nonneg (q x : ℝ) : 0 ≤ nonconvexLqPenalty q x := by
  rw [nonconvexLqPenalty_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- For nonzero `x`, `nonconvexLqPenalty q x` is strictly positive. -/
theorem nonconvexLqPenalty_pos_of_ne_zero (q : ℝ) {x : ℝ} (hx : x ≠ 0) :
    0 < nonconvexLqPenalty q x := by
  rw [nonconvexLqPenalty_of_ne_zero q hx]
  exact Real.rpow_pos_of_pos (abs_pos.mpr hx) q

/-- For `0 ≤ q`, `nonconvexLqPenalty q` is monotone in `|x|`. -/
theorem nonconvexLqPenalty_mono_abs {q : ℝ} (hq : 0 ≤ q) {x y : ℝ} (hxy : |x| ≤ |y|) :
    nonconvexLqPenalty q x ≤ nonconvexLqPenalty q y := by
  by_cases hx : x = 0
  · rw [hx, nonconvexLqPenalty_zero_right]
    exact nonconvexLqPenalty_nonneg q y
  · have hy : y ≠ 0 := fun hy0 ↦ hx (abs_nonpos_iff.mp (hxy.trans (by simp [hy0])))
    rw [nonconvexLqPenalty_of_ne_zero q hx, nonconvexLqPenalty_of_ne_zero q hy]
    exact Real.rpow_le_rpow (abs_nonneg x) hxy hq

/-- Jump magnitude $c(\lambda, q) = (2 \lambda (1 - q))^{1 / (2 - q)}$ at the $\ell_q$ proximal
threshold. -/
noncomputable def nonconvexLqJumpValue (lam q : ℝ) : ℝ :=
  (2 * lam * (1 - q)) ^ (1 / (2 - q))

theorem nonconvexLqJumpValue_def (lam q : ℝ) :
    nonconvexLqJumpValue lam q = (2 * lam * (1 - q)) ^ (1 / (2 - q)) := rfl

@[simp, grind =]
theorem nonconvexLqJumpValue_zero_left (q : ℝ) (hq : q ≠ 2) :
    nonconvexLqJumpValue 0 q = 0 := by
  rw [nonconvexLqJumpValue_def, mul_zero, zero_mul]
  exact Real.zero_rpow (one_div_ne_zero (sub_ne_zero.mpr hq.symm))

/-- Threshold magnitude $\kappa(\lambda, q) = (2 - q) \lambda^{1 / (2 - q)}
(2 (1 - q))^{(1 - q) / (q - 2)}$ separating the zero and active branches of the $\ell_q$
proximal operator. -/
noncomputable def nonconvexLqThreshold (lam q : ℝ) : ℝ :=
  (2 - q) * lam ^ (1 / (2 - q)) * (2 * (1 - q)) ^ ((1 - q) / (q - 2))

theorem nonconvexLqThreshold_def (lam q : ℝ) :
    nonconvexLqThreshold lam q =
      (2 - q) * lam ^ (1 / (2 - q)) * (2 * (1 - q)) ^ ((1 - q) / (q - 2)) := rfl

@[simp, grind =]
theorem nonconvexLqThreshold_zero_left (q : ℝ) (hq : q ≠ 2) :
    nonconvexLqThreshold 0 q = 0 := by
  rw [nonconvexLqThreshold_def, Real.zero_rpow (one_div_ne_zero (sub_ne_zero.mpr hq.symm)),
    mul_zero, zero_mul]

/-- Positivity of `nonconvexLqJumpValue` for `0 < lam` and `q < 1`. -/
theorem nonconvexLqJumpValue_pos {lam q : ℝ} (hlam : 0 < lam) (hq1 : q < 1) :
    0 < nonconvexLqJumpValue lam q := by
  rw [nonconvexLqJumpValue_def]
  exact Real.rpow_pos_of_pos (by nlinarith) _

/-- Positivity of `nonconvexLqThreshold` for `0 < lam` and `q < 1`. -/
theorem nonconvexLqThreshold_pos {lam q : ℝ} (hlam : 0 < lam) (hq1 : q < 1) :
    0 < nonconvexLqThreshold lam q := by
  rw [nonconvexLqThreshold_def]
  have h2q : 0 < 2 - q := by linarith
  have h1q : 0 < 2 * (1 - q) := by linarith
  positivity

/-- Power identity $c(\lambda, q)^{2 - q} = 2 \lambda (1 - q)$ for `0 < lam` and `q < 1`. -/
theorem nonconvexLqJumpValue_rpow_two_sub {lam q : ℝ} (hlam : 0 < lam) (hq1 : q < 1) :
    nonconvexLqJumpValue lam q ^ (2 - q) = 2 * lam * (1 - q) := by
  rw [nonconvexLqJumpValue_def, ← Real.rpow_mul (by nlinarith),
    one_div_mul_cancel (by linarith : 2 - q ≠ 0), Real.rpow_one]

/-- Stationarity relation $\kappa(\lambda, q) = c(\lambda, q) + \lambda q c(\lambda, q)^{q - 1}$
for `0 < lam` and `q < 1`. -/
theorem nonconvexLqThreshold_eq_jump_add {lam q : ℝ} (hlam : 0 < lam) (hq1 : q < 1) :
    nonconvexLqThreshold lam q =
      nonconvexLqJumpValue lam q + lam * q * nonconvexLqJumpValue lam q ^ (q - 1) := by
  set c := nonconvexLqJumpValue lam q
  have hc_def : c = nonconvexLqJumpValue lam q := rfl
  have h2q_ne : (2 : ℝ) - q ≠ 0 := by linarith
  have h1q_pos : 0 < 2 * (1 - q) := by linarith
  have hcq : c ^ (q - 1) = (2 * lam * (1 - q)) ^ ((q - 1) / (2 - q)) := by
    rw [hc_def, nonconvexLqJumpValue_def, ← Real.rpow_mul (by nlinarith), one_div_mul_eq_div]
  have hstep1 : c ^ (q - 1) = c * (2 * lam * (1 - q))⁻¹ := by
    rw [hcq, hc_def, nonconvexLqJumpValue_def, ← Real.rpow_neg_one (2 * lam * (1 - q)),
      ← Real.rpow_add (by nlinarith)]
    congr 1
    field_simp [h2q_ne]
    ring
  have hterm : lam * q * c ^ (q - 1) = c * (q / (2 * (1 - q))) := by
    rw [hstep1]
    have h1q_ne : (1 : ℝ) - q ≠ 0 := by linarith
    field_simp [hlam.ne', h1q_ne]
  have hsum : c + lam * q * c ^ (q - 1) = c * ((2 - q) / (2 * (1 - q))) := by
    rw [hterm]
    have h1q_ne : (1 : ℝ) - q ≠ 0 := by linarith
    field_simp [h1q_ne]
    ring
  rw [hsum, hc_def, nonconvexLqJumpValue_def,
    show 2 * lam * (1 - q) = lam * (2 * (1 - q)) by ring,
    Real.mul_rpow hlam.le (by linarith), nonconvexLqThreshold_def]
  have hexp : (1 : ℝ) / (2 - q) + (-1 : ℝ) = (1 - q) / (q - 2) := by
    field_simp [h2q_ne, (by linarith : q - 2 ≠ 0)]
    ring
  calc
    (2 - q) * lam ^ (1 / (2 - q)) * (2 * (1 - q)) ^ ((1 - q) / (q - 2))
      = (2 - q) * lam ^ (1 / (2 - q)) *
          ((2 * (1 - q)) ^ (1 / (2 - q)) * (2 * (1 - q)) ^ (-1 : ℝ)) := by
          rw [← Real.rpow_add h1q_pos, hexp]
    _ = lam ^ (1 / (2 - q)) * (2 * (1 - q)) ^ (1 / (2 - q)) * ((2 - q) / (2 * (1 - q))) := by
          rw [Real.rpow_neg_one]
          ring

/-- At `q = 0`, `nonconvexLqJumpValue lam 0 = Real.sqrt (2 * lam)`. -/
theorem nonconvexLqJumpValue_zero_right (lam : ℝ) :
    nonconvexLqJumpValue lam 0 = Real.sqrt (2 * lam) := by
  rw [nonconvexLqJumpValue_def, sub_zero, mul_one, sub_zero, Real.sqrt_eq_rpow]

/-- At `q = 0`, `nonconvexLqThreshold lam 0 = Real.sqrt (2 * lam)`. -/
theorem nonconvexLqThreshold_zero_right (lam : ℝ) :
    nonconvexLqThreshold lam 0 = Real.sqrt (2 * lam) := by
  rw [nonconvexLqThreshold_def, sub_zero, sub_zero, mul_one]
  have hexp : (1 : ℝ) / (0 - 2) = -(1 / 2 : ℝ) := by norm_num
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr h2_pos).ne'
  rw [hexp, Real.rpow_neg h2_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul zero_le_two]
  field_simp [h2_ne]
  rw [Real.sq_sqrt h2_pos.le]
  ring

/-- At `q = 1 / 2`, `nonconvexLqJumpValue lam (1 / 2) = lam ^ (2 / 3)`. -/
theorem nonconvexLqJumpValue_half (lam : ℝ) :
    nonconvexLqJumpValue lam (1 / 2) = lam ^ (2 / 3 : ℝ) := by
  rw [nonconvexLqJumpValue_def]
  have h1 : 2 * lam * (1 - (1 / 2 : ℝ)) = lam := by ring
  have h2 : (1 : ℝ) / (2 - (1 / 2 : ℝ)) = 2 / 3 := by norm_num
  rw [h1, h2]

/-- At `q = 1 / 2`, `nonconvexLqThreshold lam (1 / 2) = (3 / 2) * lam ^ (2 / 3)`. -/
theorem nonconvexLqThreshold_half (lam : ℝ) :
    nonconvexLqThreshold lam (1 / 2) = (3 / 2) * lam ^ (2 / 3 : ℝ) := by
  rw [nonconvexLqThreshold_def]
  have h1 : 2 * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
  have h2 : (1 : ℝ) / (2 - (1 / 2 : ℝ)) = 2 / 3 := by norm_num
  have h3 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [h1, Real.one_rpow, mul_one, h2, h3]

end ScalarDefs

/-! ### 2. Stationary equation analysis and unique upper root $\varpi_q(a)$ -/

section StationaryRoot

private noncomputable def statMap (lam q x : ℝ) : ℝ :=
  x + lam * q * x ^ (q - 1)

private lemma statMap_jump {lam q : ℝ} (hlam : 0 < lam) (hq1 : q < 1) :
    statMap lam q (nonconvexLqJumpValue lam q) = nonconvexLqThreshold lam q :=
  (nonconvexLqThreshold_eq_jump_add hlam hq1).symm

private lemma continuousOn_statMap (lam q : ℝ) :
    ContinuousOn (statMap lam q) (Set.Ioi 0) := by
  unfold statMap
  refine continuousOn_id.add (continuousOn_const.mul ?_)
  exact ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hx ↦ Or.inl (ne_of_gt hx)

private lemma hasDerivAt_statMap {lam q x : ℝ} (hx : 0 < x) :
    HasDerivAt (statMap lam q) (1 - lam * q * (1 - q) * x ^ (q - 2)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y + lam * q * y ^ (q - 1))
      (1 + lam * q * ((q - 1) * x ^ (q - 1 - 1))) x :=
    (hasDerivAt_id x).add
      ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx.ne')).const_mul (lam * q))
  refine hd.congr_deriv ?_
  rw [show q - 1 - 1 = q - 2 by ring]
  ring

private lemma strictMonoOn_statMap {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (statMap lam q) (Set.Ici ((lam * q * (1 - q)) ^ (1 / (2 - q)))) := by
  set xStar : ℝ := (lam * q * (1 - q)) ^ (1 / (2 - q))
  have hxStar_def : xStar = (lam * q * (1 - q)) ^ (1 / (2 - q)) := rfl
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h2q : 0 < 2 - q := by linarith
  have hxStar_pos : 0 < xStar := Real.rpow_pos_of_pos (by positivity) _
  have hxStar_pow : xStar ^ (2 - q) = lam * q * (1 - q) := by
    rw [hxStar_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel h2q.ne', Real.rpow_one]
  refine strictMonoOn_of_deriv_pos (convex_Ici xStar) ?_ ?_
  · exact (continuousOn_statMap lam q).mono fun x hx ↦ lt_of_lt_of_le hxStar_pos hx
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hxStar_pos.trans hx
    rw [(hasDerivAt_statMap hx_pos).deriv]
    have hpow_lt : lam * q * (1 - q) < x ^ (2 - q) := by
      rw [← hxStar_pow]
      exact Real.rpow_lt_rpow hxStar_pos.le hx h2q
    have hmul_lt : lam * q * (1 - q) * x ^ (q - 2) < 1 := by
      calc
        lam * q * (1 - q) * x ^ (q - 2)
          < x ^ (2 - q) * x ^ (q - 2) :=
            mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos hx_pos _)
        _ = x ^ ((2 - q) + (q - 2)) := (Real.rpow_add hx_pos _ _).symm
        _ = 1 := by rw [show (2 - q) + (q - 2) = 0 by ring, Real.rpow_zero]
    linarith

private lemma strictAntiOn_statMap {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (statMap lam q) (Set.Ioc 0 ((lam * q * (1 - q)) ^ (1 / (2 - q)))) := by
  set xStar : ℝ := (lam * q * (1 - q)) ^ (1 / (2 - q))
  have hxStar_def : xStar = (lam * q * (1 - q)) ^ (1 / (2 - q)) := rfl
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h2q : 0 < 2 - q := by linarith
  have hxStar_pos : 0 < xStar := Real.rpow_pos_of_pos (by positivity) _
  have hxStar_pow : xStar ^ (2 - q) = lam * q * (1 - q) := by
    rw [hxStar_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel h2q.ne', Real.rpow_one]
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 xStar) ?_ ?_
  · exact (continuousOn_statMap lam q).mono fun _ hx ↦ hx.1
  · intro x hx
    rw [interior_Ioc] at hx
    have hx_pos : 0 < x := hx.1
    rw [(hasDerivAt_statMap hx_pos).deriv]
    have hpow_lt : x ^ (2 - q) < lam * q * (1 - q) := by
      rw [← hxStar_pow]
      exact Real.rpow_lt_rpow hx_pos.le hx.2 h2q
    have hmul_gt : 1 < lam * q * (1 - q) * x ^ (q - 2) := by
      calc
        1 = x ^ ((2 - q) + (q - 2)) := by
            rw [show (2 - q) + (q - 2) = 0 by ring, Real.rpow_zero]
        _ = x ^ (2 - q) * x ^ (q - 2) := Real.rpow_add hx_pos _ _
        _ < lam * q * (1 - q) * x ^ (q - 2) :=
            mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos hx_pos _)
    linarith

private lemma jump_gt_critical {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 < q) (hq1 : q < 1) :
    (lam * q * (1 - q)) ^ (1 / (2 - q)) < nonconvexLqJumpValue lam q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h2q : 0 < 2 - q := by linarith
  rw [nonconvexLqJumpValue_def]
  refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
  have hlt : lam * q < 2 * lam := by nlinarith
  exact mul_lt_mul_of_pos_right hlt h1q

/-- Existence and uniqueness of the upper stationary root $x > c(\lambda, q)$ solving
$x - a + \lambda q x^{q - 1} = 0$ for `0 < lam`, `0 ≤ q < 1`, and `a > κ(λ, q)`. -/
theorem existsUnique_nonconvexLqRoot {lam q a : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : nonconvexLqThreshold lam q < a) :
    ∃! x : ℝ, nonconvexLqJumpValue lam q < x ∧ x - a + lam * q * x ^ (q - 1) = 0 := by
  set c := nonconvexLqJumpValue lam q
  have hc_def : c = nonconvexLqJumpValue lam q := rfl
  have hc_pos : 0 < c := nonconvexLqJumpValue_pos hlam hq1
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine ⟨a, ⟨?_, by ring⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
    · rw [nonconvexLqThreshold_zero_right lam] at ha
      rw [hc_def, nonconvexLqJumpValue_zero_right]
      exact ha
    · linarith
  · set xStar : ℝ := (lam * q * (1 - q)) ^ (1 / (2 - q))
    have hxStar_lt : xStar < c := jump_gt_critical hlam hq_pos hq1
    have hmono : StrictMonoOn (statMap lam q) (Set.Ici xStar) :=
      strictMonoOn_statMap hlam hq_pos hq1
    set M : ℝ := max c a + 1
    have hc_lt_M : c < M := lt_of_le_of_lt (le_max_left c a) (lt_add_one _)
    have ha_lt_M : a < M := lt_of_le_of_lt (le_max_right c a) (lt_add_one _)
    have hM_pos : 0 < M := hc_pos.trans hc_lt_M
    have hFc : statMap lam q c < a := by
      rw [hc_def, statMap_jump hlam hq1]
      exact ha
    have hFM : a < statMap lam q M := by
      have hterm_pos : 0 < lam * q * M ^ (q - 1) := by positivity
      unfold statMap
      linarith
    have hcont : ContinuousOn (statMap lam q) (Set.Icc c M) :=
      (continuousOn_statMap lam q).mono fun x hx ↦ hc_pos.trans_le hx.1
    obtain ⟨x, hxIcc, hxEq⟩ := intermediate_value_Icc hc_lt_M.le hcont ⟨hFc.le, hFM.le⟩
    have hx_gt : c < x := by
      rcases eq_or_lt_of_le hxIcc.1 with hcx | hlt
      · rw [← hcx, hc_def, statMap_jump hlam hq1] at hxEq
        exact absurd hxEq ha.ne
      · exact hlt
    refine ⟨x, ⟨hx_gt, by unfold statMap at hxEq; linarith⟩, fun y ⟨hy_gt, hy_eq⟩ ↦ ?_⟩
    have hy_stat : statMap lam q y = a := by unfold statMap; linarith
    exact hmono.injOn (hxStar_lt.trans hy_gt).le (hxStar_lt.trans hx_gt).le
      (hy_stat.trans hxEq.symm)

/-- Unique upper stationary root $\varpi_q(a) > c(\lambda, q)$ solving
$x - a + \lambda q x^{q - 1} = 0$ when `0 < lam`, `0 ≤ q < 1`, and `a > κ(λ, q)` (totalized to `0`
outside this domain). -/
noncomputable def nonconvexLqStationaryRoot (lam q a : ℝ) : ℝ :=
  if h : 0 < lam ∧ 0 ≤ q ∧ q < 1 ∧ nonconvexLqThreshold lam q < a then
    Classical.choose (existsUnique_nonconvexLqRoot h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

/-- Lower bound $c(\lambda, q) < \varpi_q(a)$ in the active regime. -/
theorem nonconvexLqJumpValue_lt_stationaryRoot {lam q a : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (ha : nonconvexLqThreshold lam q < a) :
    nonconvexLqJumpValue lam q < nonconvexLqStationaryRoot lam q a := by
  rw [nonconvexLqStationaryRoot]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_nonconvexLqRoot hlam hq0 hq1 ha)).1.1
  · exact absurd ⟨hlam, hq0, hq1, ha⟩ h

/-- Positivity $0 < \varpi_q(a)$ in the active regime. -/
theorem nonconvexLqStationaryRoot_pos {lam q a : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : nonconvexLqThreshold lam q < a) :
    0 < nonconvexLqStationaryRoot lam q a :=
  (nonconvexLqJumpValue_pos hlam hq1).trans
    (nonconvexLqJumpValue_lt_stationaryRoot hlam hq0 hq1 ha)

/-- Stationarity equation $\varpi_q(a) - a + \lambda q \varpi_q(a)^{q - 1} = 0$ in the active
regime. -/
theorem nonconvexLqStationaryRoot_eq {lam q a : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : nonconvexLqThreshold lam q < a) :
    nonconvexLqStationaryRoot lam q a - a +
      lam * q * nonconvexLqStationaryRoot lam q a ^ (q - 1) = 0 := by
  rw [nonconvexLqStationaryRoot]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_nonconvexLqRoot hlam hq0 hq1 ha)).1.2
  · exact absurd ⟨hlam, hq0, hq1, ha⟩ h

/-- Uniqueness characterization of `nonconvexLqStationaryRoot`. -/
theorem eq_nonconvexLqStationaryRoot_of_gt_of_eq {lam q a x : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (ha : nonconvexLqThreshold lam q < a) (hgt : nonconvexLqJumpValue lam q < x)
    (heq : x - a + lam * q * x ^ (q - 1) = 0) :
    x = nonconvexLqStationaryRoot lam q a := by
  rw [nonconvexLqStationaryRoot]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_nonconvexLqRoot hlam hq0 hq1 ha)).2 x ⟨hgt, heq⟩
  · exact absurd ⟨hlam, hq0, hq1, ha⟩ h

/-- At `q = 0`, `nonconvexLqStationaryRoot lam 0 a = a` whenever `Real.sqrt (2 * lam) < a`. -/
theorem nonconvexLqStationaryRoot_zero {lam a : ℝ} (hlam : 0 < lam)
    (ha : Real.sqrt (2 * lam) < a) :
    nonconvexLqStationaryRoot lam 0 a = a := by
  have ha' : nonconvexLqThreshold lam 0 < a := by
    rwa [nonconvexLqThreshold_zero_right lam]
  refine (eq_nonconvexLqStationaryRoot_of_gt_of_eq hlam le_rfl zero_lt_one ha' ?_ (by ring)).symm
  rwa [nonconvexLqJumpValue_zero_right]

end StationaryRoot

/-! ### 3. Closed-form scalar $\ell_q$ proximal characterization -/

section ScalarProx

/-- Scalar $\ell_q$ proximal objective $x \mapsto \lambda \|x\|_q^q + \frac{1}{2}(x - a)^2$. -/
noncomputable def nonconvexLqProxObj (lam q a x : ℝ) : ℝ :=
  lam * nonconvexLqPenalty q x + (1 / 2 : ℝ) * (x - a) ^ 2

theorem nonconvexLqProxObj_def (lam q a x : ℝ) :
    nonconvexLqProxObj lam q a x =
      lam * nonconvexLqPenalty q x + (1 / 2 : ℝ) * (x - a) ^ 2 := rfl

@[simp, grind =]
theorem nonconvexLqProxObj_zero (lam q a : ℝ) :
    nonconvexLqProxObj lam q a 0 = (1 / 2 : ℝ) * a ^ 2 := by
  simp [nonconvexLqProxObj_def]

@[simp, grind =]
theorem nonconvexLqProxObj_neg_neg (lam q a x : ℝ) :
    nonconvexLqProxObj lam q (-a) (-x) = nonconvexLqProxObj lam q a x := by
  rw [nonconvexLqProxObj_def, nonconvexLqProxObj_def, nonconvexLqPenalty_neg]
  ring

/-- Set of global minimizers of `nonconvexLqProxObj lam q a` on `ℝ`. -/
def nonconvexLqProxSet (lam q a : ℝ) : Set ℝ :=
  {x : ℝ | IsMinOn (nonconvexLqProxObj lam q a) Set.univ x}

theorem mem_nonconvexLqProxSet_iff_isMinOn (lam q a x : ℝ) :
    x ∈ nonconvexLqProxSet lam q a ↔ IsMinOn (nonconvexLqProxObj lam q a) Set.univ x := Iff.rfl

private lemma mem_nonconvexLqProxSet_neg_iff (lam q a x : ℝ) :
    -x ∈ nonconvexLqProxSet lam q (-a) ↔ x ∈ nonconvexLqProxSet lam q a := by
  simp only [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have := h (-y)
    simpa using this
  · rw [nonconvexLqProxObj_neg_neg]
    have hy' := nonconvexLqProxObj_neg_neg lam q a (-y)
    simp only [neg_neg] at hy'
    rw [hy']
    exact h (-y)

private lemma nonneg_of_mem_nonconvexLqProxSet_nonneg {lam q a x : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) (hx : x ∈ nonconvexLqProxSet lam q a) : 0 ≤ x := by
  by_contra hlt
  push Not at hlt
  rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hx
  have hle : nonconvexLqProxObj lam q a x ≤ nonconvexLqProxObj lam q a (-x) := hx (-x)
  rw [nonconvexLqProxObj_def, nonconvexLqProxObj_def, nonconvexLqPenalty_neg] at hle
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have h0 : nonconvexLqProxObj lam q 0 x ≤ nonconvexLqProxObj lam q 0 0 := hx 0
    rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def] at h0
    have hpen : 0 ≤ nonconvexLqPenalty q x := nonconvexLqPenalty_nonneg q x
    nlinarith
  · nlinarith

private lemma stationary_obj_sub_zero {lam q a x : ℝ} (hlam : 0 < lam) (hq1 : q < 1)
    (hx : 0 < x) (heq : x - a + lam * q * x ^ (q - 1) = 0) :
    nonconvexLqProxObj lam q a x - nonconvexLqProxObj lam q a 0 =
      (1 / 2 : ℝ) * x ^ q * (nonconvexLqJumpValue lam q ^ (2 - q) - x ^ (2 - q)) := by
  have ha_eq : a = x + lam * q * x ^ (q - 1) := by linarith
  rw [nonconvexLqProxObj_def, nonconvexLqProxObj_zero,
    nonconvexLqPenalty_of_ne_zero q hx.ne', abs_of_pos hx, ha_eq,
    nonconvexLqJumpValue_rpow_two_sub hlam hq1]
  have h1 : x ^ q * x ^ (2 - q) = x ^ 2 := by
    rw [← Real.rpow_add hx, show q + (2 - q) = (2 : ℝ) by ring, Real.rpow_two]
  have h2 : x ^ (q - 1) * x = x ^ q := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  calc
    lam * x ^ q + (1 / 2 : ℝ) * (x - (x + lam * q * x ^ (q - 1))) ^ 2 -
        (1 / 2 : ℝ) * (x + lam * q * x ^ (q - 1)) ^ 2
      = lam * x ^ q - (1 / 2 : ℝ) * x ^ 2 - lam * q * (x ^ (q - 1) * x) := by ring
    _ = lam * x ^ q - (1 / 2 : ℝ) * x ^ 2 - lam * q * x ^ q := by rw [h2]
    _ = lam * (1 - q) * x ^ q - (1 / 2 : ℝ) * (x ^ q * x ^ (2 - q)) := by rw [h1]; ring
    _ = (1 / 2 : ℝ) * x ^ q * (2 * lam * (1 - q) - x ^ (2 - q)) := by ring

private lemma exists_mem_nonconvexLqProxSet_nonneg {lam q a : ℝ} (hlam : 0 ≤ lam) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (ha : 0 ≤ a) : (nonconvexLqProxSet lam q a).Nonempty := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · by_cases hlt : a ^ 2 / 2 ≤ lam
    · refine ⟨0, ?_⟩
      rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff]
      intro x
      rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def, nonconvexLqPenalty_zero_left]
      split_ifs
      · nlinarith
      · have hsq : 0 ≤ (x - a) ^ 2 := sq_nonneg _
        linarith
    · push Not at hlt
      have ha_ne : a ≠ 0 := by
        intro h0
        rw [h0] at hlt
        norm_num at hlt
        linarith
      refine ⟨a, ?_⟩
      rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff]
      intro x
      rw [nonconvexLqProxObj_def, nonconvexLqProxObj_def, sub_self, sq, mul_zero, mul_zero,
        add_zero, nonconvexLqPenalty_zero_left, nonconvexLqPenalty_zero_left]
      simp only [ha_ne, ↓reduceIte]
      split_ifs with hx0
      · subst hx0
        linarith
      · nlinarith [sq_nonneg (x - a)]
  · have hcont : ContinuousOn (nonconvexLqProxObj lam q a) (Set.Icc 0 (2 * a + 1)) := by
      have heq : EqOn (nonconvexLqProxObj lam q a)
          (fun x ↦ lam * x ^ q + (1 / 2 : ℝ) * (x - a) ^ 2) (Set.Icc 0 (2 * a + 1)) := by
        intro x hx
        rw [nonconvexLqProxObj_def, nonconvexLqPenalty_eq_rpow_of_pos hq_pos, abs_of_nonneg hx.1]
      refine ContinuousOn.congr ?_ heq
      exact (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq_pos.le)).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
    have hne : (Set.Icc (0 : ℝ) (2 * a + 1)).Nonempty := ⟨0, le_rfl, by linarith⟩
    obtain ⟨x0, _, hx0_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
    refine ⟨x0, ?_⟩
    rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff]
    intro x
    have hpen0 : 0 ≤ lam * nonconvexLqPenalty q x0 :=
      mul_nonneg hlam (nonconvexLqPenalty_nonneg q x0)
    rcases lt_or_ge x 0 with hx_neg | hx_nonneg
    · have h0_le : nonconvexLqProxObj lam q a x0 ≤ nonconvexLqProxObj lam q a 0 :=
        hx0_min ⟨le_rfl, by linarith⟩
      rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def] at h0_le
      simp only [nonconvexLqProxObj_def]
      have hpen : 0 ≤ lam * nonconvexLqPenalty q x :=
        mul_nonneg hlam (nonconvexLqPenalty_nonneg q x)
      have hsq : a ^ 2 ≤ (x - a) ^ 2 := by nlinarith
      linarith
    · rcases le_or_gt x (2 * a + 1) with hx_le | hx_gt
      · exact hx0_min ⟨hx_nonneg, hx_le⟩
      · have h0_le : nonconvexLqProxObj lam q a x0 ≤ nonconvexLqProxObj lam q a 0 :=
          hx0_min ⟨le_rfl, by linarith⟩
        rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def] at h0_le
        simp only [nonconvexLqProxObj_def]
        have hpen : 0 ≤ lam * nonconvexLqPenalty q x :=
          mul_nonneg hlam (nonconvexLqPenalty_nonneg q x)
        have hsq : a ^ 2 ≤ (x - a) ^ 2 := by nlinarith
        linarith

/-- Nonemptiness of the scalar $\ell_q$ proximal set for `0 ≤ lam` and `0 ≤ q < 1`. -/
theorem nonconvexLqProxSet_nonempty {lam q : ℝ} (hlam : 0 ≤ lam) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (a : ℝ) : (nonconvexLqProxSet lam q a).Nonempty := by
  rcases le_total 0 a with ha | ha
  · exact exists_mem_nonconvexLqProxSet_nonneg hlam hq0 hq1 ha
  · obtain ⟨x, hx⟩ := exists_mem_nonconvexLqProxSet_nonneg hlam hq0 hq1 (neg_nonneg.mpr ha)
    exact ⟨-x, by simpa using (mem_nonconvexLqProxSet_neg_iff lam q (-a) x).mpr hx⟩

private lemma pos_minimizer_gt_critical_and_stat {lam q a x : ℝ} (hlam : 0 < lam) (hq0 : 0 < q)
    (hq1 : q < 1) (hx_min : x ∈ nonconvexLqProxSet lam q a) (hx_pos : 0 < x) :
    (lam * q * (1 - q)) ^ (1 / (2 - q)) < x ∧ statMap lam q x = a := by
  have hderiv_obj : HasDerivAt (nonconvexLqProxObj lam q a) (statMap lam q x - a) x := by
    have hlocal : EqOn (nonconvexLqProxObj lam q a)
        (fun y ↦ lam * y ^ q + (1 / 2 : ℝ) * (y - a) ^ 2) (Set.Ioi 0) := by
      intro y hy
      rw [nonconvexLqProxObj_def, nonconvexLqPenalty_of_ne_zero q hy.ne', abs_of_pos hy]
    have hd : HasDerivAt (fun y ↦ lam * y ^ q + (1 / 2 : ℝ) * (y - a) ^ 2)
        (lam * (q * x ^ (q - 1)) + (1 / 2 : ℝ) * (2 * (x - a) ^ 1 * 1)) x := by
      refine ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hx_pos.ne')).const_mul lam).add ?_
      exact (((hasDerivAt_id x).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
    refine (hd.congr_of_eventuallyEq (hlocal.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos))).congr_deriv
      ?_
    unfold statMap
    ring
  have hderiv_zero : statMap lam q x - a = 0 :=
    (((mem_nonconvexLqProxSet_iff_isMinOn lam q a x).mp hx_min).isLocalMin
      Filter.univ_mem).hasDerivAt_eq_zero hderiv_obj
  have hstat_eq : statMap lam q x = a := sub_eq_zero.mp hderiv_zero
  refine ⟨?_, hstat_eq⟩
  set xStar : ℝ := (lam * q * (1 - q)) ^ (1 / (2 - q))
  by_contra hle
  push Not at hle
  have hanti := strictAntiOn_statMap hlam hq0 hq1
  have hpos_deriv : ∀ y ∈ interior (Set.Icc 0 x),
      0 < deriv (nonconvexLqProxObj lam q a) y := by
    intro y hy
    rw [interior_Icc] at hy
    have hy_pos : 0 < y := hy.1
    have hy_lt : y < x := hy.2
    have hdy : HasDerivAt (nonconvexLqProxObj lam q a) (statMap lam q y - a) y := by
      have hlocal : EqOn (nonconvexLqProxObj lam q a)
          (fun z ↦ lam * z ^ q + (1 / 2 : ℝ) * (z - a) ^ 2) (Set.Ioi 0) := by
        intro z hz
        rw [nonconvexLqProxObj_def, nonconvexLqPenalty_of_ne_zero q hz.ne', abs_of_pos hz]
      have hd := (((Real.hasDerivAt_rpow_const (p := q) (Or.inl hy_pos.ne')).const_mul lam).add
        ((((hasDerivAt_id y).sub_const a).pow 2).const_mul (1 / 2 : ℝ)))
      refine (hd.congr_of_eventuallyEq
        (hlocal.eventuallyEq_of_mem (Ioi_mem_nhds hy_pos))).congr_deriv ?_
      unfold statMap
      simp only [id_eq]
      ring
    rw [hdy.deriv, ← hstat_eq]
    exact sub_pos.mpr (hanti ⟨hy_pos, hy_lt.le.trans hle⟩ ⟨hx_pos, hle⟩ hy_lt)
  have hcont_icc : ContinuousOn (nonconvexLqProxObj lam q a) (Set.Icc 0 x) := by
    have heq : EqOn (nonconvexLqProxObj lam q a)
        (fun z ↦ lam * z ^ q + (1 / 2 : ℝ) * (z - a) ^ 2) (Set.Icc 0 x) := by
      intro z hz
      rw [nonconvexLqProxObj_def, nonconvexLqPenalty_eq_rpow_of_pos hq0, abs_of_nonneg hz.1]
    exact ContinuousOn.congr
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le)).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))) heq
  have h0_lt : nonconvexLqProxObj lam q a 0 < nonconvexLqProxObj lam q a x :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont_icc hpos_deriv
      ⟨le_rfl, hx_pos.le⟩ ⟨hx_pos.le, le_rfl⟩ hx_pos
  rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hx_min
  exact not_le_of_gt h0_lt (hx_min 0)

private lemma mem_nonconvexLqProxSet_nonneg_iff {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q)
    (hq1 : q < 1) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    x ∈ nonconvexLqProxSet lam q a ↔
      if a < nonconvexLqThreshold lam q then x = 0
      else if a = nonconvexLqThreshold lam q then
        x = 0 ∨ x = nonconvexLqJumpValue lam q
      else x = nonconvexLqStationaryRoot lam q a := by
  set c := nonconvexLqJumpValue lam q
  have hc_def : c = nonconvexLqJumpValue lam q := rfl
  set kap := nonconvexLqThreshold lam q
  have hkap_def : kap = nonconvexLqThreshold lam q := rfl
  have hc_pos : 0 < c := nonconvexLqJumpValue_pos hlam hq1
  have hkap_pos : 0 < kap := nonconvexLqThreshold_pos hlam hq1
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hkap0 : 0 < nonconvexLqThreshold lam q := hkap_pos
    split_ifs
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_contra hx0
      rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hx
      have h0 : nonconvexLqProxObj lam q 0 x ≤ nonconvexLqProxObj lam q 0 0 := hx 0
      rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def] at h0
      have hpen : 0 < lam * nonconvexLqPenalty q x :=
        mul_pos hlam (nonconvexLqPenalty_pos_of_ne_zero q hx0)
      nlinarith
    · rintro rfl
      rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff]
      intro y
      rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def]
      have hpen : 0 ≤ lam * nonconvexLqPenalty q y :=
        mul_nonneg hlam.le (nonconvexLqPenalty_nonneg q y)
      nlinarith
  · rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · rw [hc_def, hkap_def, nonconvexLqThreshold_zero_right lam,
        nonconvexLqJumpValue_zero_right]
      have hsq_kap : Real.sqrt (2 * lam) ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
      have ha_ne : a ≠ 0 := ha_pos.ne'
      split_ifs with hlt heq
      · have ha2 : a ^ 2 / 2 < lam := by
          have : a ^ 2 < Real.sqrt (2 * lam) ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * lam)]) hlt
          linarith
        refine ⟨fun hx ↦ ?_, ?_⟩
        · have hx_nonneg := nonneg_of_mem_nonconvexLqProxSet_nonneg hlam ha hx
          rcases eq_or_lt_of_le hx_nonneg with rfl | hx_pos
          · rfl
          · exfalso
            rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hx
            have h0 := hx 0
            rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def, nonconvexLqPenalty_zero_left] at h0
            simp only [hx_pos.ne', ↓reduceIte] at h0
            nlinarith [sq_nonneg (x - a)]
        · rintro rfl
          rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff]
          intro y
          rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def, nonconvexLqPenalty_zero_left]
          split_ifs
          · nlinarith
          · nlinarith [sq_nonneg (y - a)]
      · have ha2 : a ^ 2 / 2 = lam := by rw [heq, hsq_kap]; ring
        refine ⟨fun hx ↦ ?_, fun hmem ↦ ?_⟩
        · have hx_nonneg := nonneg_of_mem_nonconvexLqProxSet_nonneg hlam ha hx
          rcases eq_or_lt_of_le hx_nonneg with rfl | hx_pos
          · exact Or.inl rfl
          · right
            rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hx
            have ha_min := hx a
            rw [nonconvexLqProxObj_def, nonconvexLqProxObj_def, nonconvexLqPenalty_zero_left,
              nonconvexLqPenalty_zero_left, sub_self] at ha_min
            simp only [hx_pos.ne', ha_ne, ↓reduceIte] at ha_min
            have hsq : (x - a) ^ 2 ≤ 0 := by linarith
            rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))), heq]
        · rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff]
          intro y
          rcases hmem with hx_eq | hx_eq
          · rw [hx_eq, nonconvexLqProxObj_zero, nonconvexLqProxObj_def,
              nonconvexLqPenalty_zero_left]
            split_ifs
            · nlinarith
            · nlinarith [sq_nonneg (y - a)]
          · rw [hx_eq, ← heq, nonconvexLqProxObj_def, nonconvexLqProxObj_def,
              nonconvexLqPenalty_zero_left, nonconvexLqPenalty_zero_left, sub_self]
            simp only [ha_ne, ↓reduceIte]
            split_ifs
            · nlinarith
            · nlinarith [sq_nonneg (y - a)]
      · have hgt : Real.sqrt (2 * lam) < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have ha2 : lam < a ^ 2 / 2 := by
          have : Real.sqrt (2 * lam) ^ 2 < a ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * lam)]) hgt
          linarith
        rw [nonconvexLqStationaryRoot_zero hlam hgt]
        refine ⟨fun hx ↦ ?_, ?_⟩
        · have hx_nonneg := nonneg_of_mem_nonconvexLqProxSet_nonneg hlam ha hx
          rcases eq_or_lt_of_le hx_nonneg with rfl | hx_pos
          · exfalso
            rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hx
            have ha_min := hx a
            rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def, nonconvexLqPenalty_zero_left,
              sub_self] at ha_min
            simp only [ha_ne, ↓reduceIte] at ha_min
            linarith
          · rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hx
            have ha_min := hx a
            rw [nonconvexLqProxObj_def, nonconvexLqProxObj_def, nonconvexLqPenalty_zero_left,
              nonconvexLqPenalty_zero_left, sub_self] at ha_min
            simp only [hx_pos.ne', ha_ne, ↓reduceIte] at ha_min
            have hsq : (x - a) ^ 2 ≤ 0 := by linarith
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
        · intro hx_eq
          rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff]
          intro y
          rw [hx_eq, nonconvexLqProxObj_def, nonconvexLqProxObj_def, nonconvexLqPenalty_zero_left,
            nonconvexLqPenalty_zero_left, sub_self]
          simp only [ha_ne, ↓reduceIte]
          split_ifs
          · nlinarith
          · nlinarith [sq_nonneg (y - a)]
    · have h1q : 0 < 1 - q := sub_pos.mpr hq1
      have h2q : 0 < 2 - q := by linarith
      set xStar : ℝ := (lam * q * (1 - q)) ^ (1 / (2 - q))
      have hxStar_pos : 0 < xStar := Real.rpow_pos_of_pos (by positivity) _
      have hxStar_lt : xStar < c := jump_gt_critical hlam hq_pos hq1
      have hmono := strictMonoOn_statMap hlam hq_pos hq1
      have hne_prox : (nonconvexLqProxSet lam q a).Nonempty :=
        exists_mem_nonconvexLqProxSet_nonneg hlam.le hq0 hq1 ha
      have h_only_nonzero : ∀ y ∈ nonconvexLqProxSet lam q a, y ≠ 0 →
          xStar < y ∧ statMap lam q y = a := by
        intro y hy hy0
        have hy_pos : 0 < y :=
          lt_of_le_of_ne (nonneg_of_mem_nonconvexLqProxSet_nonneg hlam ha hy) (Ne.symm hy0)
        exact pos_minimizer_gt_critical_and_stat hlam hq_pos hq1 hy hy_pos
      split_ifs with hlt heq
      · refine ⟨fun hx ↦ ?_, ?_⟩
        · by_contra hx0
          obtain ⟨hx_gt, hx_stat⟩ := h_only_nonzero x hx hx0
          have hx_pos : 0 < x := hxStar_pos.trans hx_gt
          have hx_lt_c : x < c := by
            by_contra hle
            push Not at hle
            have hstat_ge := hmono.monotoneOn hxStar_lt.le hx_gt.le hle
            rw [hc_def, statMap_jump hlam hq1, ← hkap_def, hx_stat] at hstat_ge
            exact not_lt_of_ge hstat_ge hlt
          have hpow_lt : x ^ (2 - q) < c ^ (2 - q) :=
            Real.rpow_lt_rpow hx_pos.le hx_lt_c h2q
          have hsub := stationary_obj_sub_zero (a := a) hlam hq1
            hx_pos (by unfold statMap at hx_stat; linarith)
          have hpos_diff : 0 < nonconvexLqProxObj lam q a x - nonconvexLqProxObj lam q a 0 := by
            rw [hsub, ← hc_def]
            exact mul_pos (by positivity) (sub_pos.mpr hpow_lt)
          rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hx
          exact not_le_of_gt (sub_pos.mp hpos_diff) (hx 0)
        · rintro rfl
          obtain ⟨y, hy⟩ := hne_prox
          have hy0 : y = 0 := by
            by_contra hy_ne
            obtain ⟨hy_gt, hy_stat⟩ := h_only_nonzero y hy hy_ne
            have hy_pos : 0 < y := hxStar_pos.trans hy_gt
            have hy_lt_c : y < c := by
              by_contra hle
              push Not at hle
              have hstat_ge := hmono.monotoneOn hxStar_lt.le hy_gt.le hle
              rw [hc_def, statMap_jump hlam hq1, ← hkap_def, hy_stat] at hstat_ge
              exact not_lt_of_ge hstat_ge hlt
            have hpow_lt : y ^ (2 - q) < c ^ (2 - q) :=
              Real.rpow_lt_rpow hy_pos.le hy_lt_c h2q
            have hsub := stationary_obj_sub_zero (a := a) hlam hq1
              hy_pos (by unfold statMap at hy_stat; linarith)
            have hpos_diff : 0 < nonconvexLqProxObj lam q a y - nonconvexLqProxObj lam q a 0 := by
              rw [hsub, ← hc_def]
              exact mul_pos (by positivity) (sub_pos.mpr hpow_lt)
            rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hy
            exact not_le_of_gt (sub_pos.mp hpos_diff) (hy 0)
          rwa [← hy0]
      · have h_sub_c : nonconvexLqProxObj lam q a c = nonconvexLqProxObj lam q a 0 := by
          have hstat_c : c - a + lam * q * c ^ (q - 1) = 0 := by
            have := statMap_jump hlam hq1
            unfold statMap at this
            rw [← hc_def, ← hkap_def] at this
            linarith
          have hsub := stationary_obj_sub_zero (a := a) hlam hq1 hc_pos hstat_c
          rw [← hc_def, sub_self, mul_zero] at hsub
          exact sub_eq_zero.mp hsub
        have h_all_mem : ∀ y ∈ nonconvexLqProxSet lam q a, y = 0 ∨ y = c := by
          intro y hy
          by_cases hy0 : y = 0
          · exact Or.inl hy0
          · right
            obtain ⟨hy_gt, hy_stat⟩ := h_only_nonzero y hy hy0
            refine hmono.injOn hy_gt.le hxStar_lt.le ?_
            rw [hy_stat, hc_def, statMap_jump hlam hq1, ← hkap_def, heq]
        refine ⟨h_all_mem x, fun hmem ↦ ?_⟩
        obtain ⟨y, hy⟩ := hne_prox
        rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hy ⊢
        have h0_mem : ∀ z, nonconvexLqProxObj lam q a 0 ≤ nonconvexLqProxObj lam q a z := by
          rcases h_all_mem y ((mem_nonconvexLqProxSet_iff_isMinOn lam q a y).mpr
            (isMinOn_univ_iff.mpr hy)) with rfl | rfl
          · exact hy
          · intro z
            rw [← h_sub_c]
            exact hy z
        rcases hmem with rfl | rfl
        · exact h0_mem
        · intro z
          rw [h_sub_c]
          exact h0_mem z
      · have hgt : kap < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        set x2 := nonconvexLqStationaryRoot lam q a
        have hx2_gt_c : c < x2 := nonconvexLqJumpValue_lt_stationaryRoot hlam hq0 hq1 hgt
        have hx2_pos : 0 < x2 := hc_pos.trans hx2_gt_c
        have hx2_stat : statMap lam q x2 = a := by
          have := nonconvexLqStationaryRoot_eq hlam hq0 hq1 hgt
          unfold statMap
          linarith
        have hx2_lt_0 : nonconvexLqProxObj lam q a x2 < nonconvexLqProxObj lam q a 0 := by
          have hpow_lt : c ^ (2 - q) < x2 ^ (2 - q) :=
            Real.rpow_lt_rpow hc_pos.le hx2_gt_c h2q
          have hsub := stationary_obj_sub_zero (a := a) hlam hq1 hx2_pos
            (nonconvexLqStationaryRoot_eq hlam hq0 hq1 hgt)
          have hneg : nonconvexLqProxObj lam q a x2 - nonconvexLqProxObj lam q a 0 < 0 := by
            rw [hsub, ← hc_def]
            exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hpow_lt)
          linarith
        have h_all_x2 : ∀ y ∈ nonconvexLqProxSet lam q a, y = x2 := by
          intro y hy
          have hy0 : y ≠ 0 := fun hy_eq ↦ by
            rw [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff] at hy
            have hle := hy x2
            rw [hy_eq] at hle
            exact not_lt_of_ge hle hx2_lt_0
          obtain ⟨hy_gt, hy_stat⟩ := h_only_nonzero y hy hy0
          exact hmono.injOn hy_gt.le (hxStar_lt.trans hx2_gt_c).le (hy_stat.trans hx2_stat.symm)
        refine ⟨h_all_x2 x, ?_⟩
        rintro rfl
        obtain ⟨y, hy⟩ := hne_prox
        rwa [← h_all_x2 y hy]

/-- **Closed-form global minimizer characterization for the nonconvex $\ell_q$ ($0 \le q < 1$)
proximal operator**: for `0 < lam`, `0 ≤ q < 1`, and any `a, x : ℝ`, `x` minimizes
`y ↦ lam * nonconvexLqPenalty q y + (1 / 2) * (y - a) ^ 2` over `ℝ` if and only if:
- `x = 0` when `|a| < nonconvexLqThreshold lam q`,
- `x = 0 ∨ x = Real.sign a * nonconvexLqJumpValue lam q`
  when `|a| = nonconvexLqThreshold lam q`,
- `x = Real.sign a * nonconvexLqStationaryRoot lam q |a|`
  when `nonconvexLqThreshold lam q < |a|`. -/
theorem mem_nonconvexLqProxSet_iff {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (a x : ℝ) :
    x ∈ nonconvexLqProxSet lam q a ↔
      if |a| < nonconvexLqThreshold lam q then x = 0
      else if |a| = nonconvexLqThreshold lam q then
        x = 0 ∨ x = Real.sign a * nonconvexLqJumpValue lam q
      else x = Real.sign a * nonconvexLqStationaryRoot lam q |a| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, mem_nonconvexLqProxSet_nonneg_iff hlam hq0 hq1 ha]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hkap : 0 < nonconvexLqThreshold lam q := nonconvexLqThreshold_pos hlam hq1
      simp [hkap]
    · rw [Real.sign_of_pos ha_pos, one_mul, one_mul]
  · have hneg := mem_nonconvexLqProxSet_nonneg_iff hlam hq0 hq1 (neg_nonneg.mpr ha) (-x)
    rw [← mem_nonconvexLqProxSet_neg_iff lam q a x, abs_of_nonpos ha]
    rcases eq_or_lt_of_le ha with rfl | ha_neg
    · have hkap : 0 < nonconvexLqThreshold lam q := nonconvexLqThreshold_pos hlam hq1
      simpa [hkap] using hneg
    · rw [Real.sign_of_neg ha_neg, neg_one_mul, neg_one_mul]
      simp only [neg_eq_iff_eq_neg (a := x), neg_zero] at hneg
      exact hneg

end ScalarProx

/-! ### 4. Vector $\ell_2^p$ proximal operator on real inner product spaces -/

section VectorProx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Vector $\ell_2^p$ proximal objective
`v ↦ rho * nonconvexLqPenalty p ‖v‖ + (1 / 2) * ‖v - b‖ ^ 2` on a real inner product space `H`. -/
noncomputable def nonconvexVecL2pProxObj (rho p : ℝ) (b v : H) : ℝ :=
  rho * nonconvexLqPenalty p ‖v‖ + (1 / 2 : ℝ) * ‖v - b‖ ^ 2

omit [InnerProductSpace ℝ H] in
theorem nonconvexVecL2pProxObj_def (rho p : ℝ) (b v : H) :
    nonconvexVecL2pProxObj rho p b v =
      rho * nonconvexLqPenalty p ‖v‖ + (1 / 2 : ℝ) * ‖v - b‖ ^ 2 := rfl

omit [InnerProductSpace ℝ H] in
@[simp, grind =]
theorem nonconvexVecL2pProxObj_zero (rho p : ℝ) (b : H) :
    nonconvexVecL2pProxObj rho p b 0 = (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  simp [nonconvexVecL2pProxObj_def]

/-- Set of global minimizers of `nonconvexVecL2pProxObj rho p b` on `H`. -/
def nonconvexVecL2pProxSet (rho p : ℝ) (b : H) : Set H :=
  {v : H | IsMinOn (nonconvexVecL2pProxObj rho p b) Set.univ v}

omit [InnerProductSpace ℝ H] in
theorem mem_nonconvexVecL2pProxSet_iff_isMinOn (rho p : ℝ) (b v : H) :
    v ∈ nonconvexVecL2pProxSet rho p b ↔ IsMinOn (nonconvexVecL2pProxObj rho p b) Set.univ v :=
  Iff.rfl

private lemma radial_norm_sub_sq {b v : H} (hb : b ≠ 0) :
    ‖v - (‖v‖ / ‖b‖) • b‖ ^ 2 =
      2 * (‖v‖ * ‖b‖ - ⟪v, b⟫_ℝ) * (‖v‖ / ‖b‖) := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hb_ne : ‖b‖ ≠ 0 := hb_pos.ne'
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg v) hb_pos.le),
    div_mul_cancel₀ ‖v‖ hb_ne, inner_smul_right]
  field_simp [hb_ne]
  ring

private lemma obj_radial_le {rho p : ℝ} (b v : H) :
    nonconvexLqProxObj rho p ‖b‖ ‖v‖ ≤ nonconvexVecL2pProxObj rho p b v := by
  rw [nonconvexLqProxObj_def, nonconvexVecL2pProxObj_def, norm_sub_sq_real, sub_sq]
  have hinner : ⟪v, b⟫_ℝ ≤ ‖v‖ * ‖b‖ := real_inner_le_norm v b
  linarith

private lemma obj_radial_eq {rho p : ℝ} {b : H} (hb : b ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    nonconvexVecL2pProxObj rho p b ((r / ‖b‖) • b) = nonconvexLqProxObj rho p ‖b‖ r := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hnorm : ‖(r / ‖b‖) • b‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hb_pos.le), div_mul_cancel₀ r hb_pos.ne']
  rw [nonconvexVecL2pProxObj_def, nonconvexLqProxObj_def, hnorm]
  congr 1
  rw [norm_sub_sq_real, sub_sq, hnorm, inner_smul_left]
  simp only [conj_trivial]
  rw [real_inner_self_eq_norm_sq]
  field_simp [hb_pos.ne']

/-- **Radial reduction for the vector $\ell_2^p$ proximal operator**: for `0 < rho`, `0 ≤ p < 1`,
and any `b, v : H`, `v` minimizes `nonconvexVecL2pProxObj rho p b` over `H` if and only if
`‖v‖ ∈ nonconvexLqProxSet rho p ‖b‖` and `(b = 0 → v = 0) ∧ (b ≠ 0 → v = (‖v‖ / ‖b‖) • b)`. -/
theorem mem_nonconvexVecL2pProxSet_iff {rho p : ℝ} (hrho : 0 < rho) (_hp0 : 0 ≤ p) (_hp1 : p < 1)
    (b v : H) :
    v ∈ nonconvexVecL2pProxSet rho p b ↔
      ‖v‖ ∈ nonconvexLqProxSet rho p ‖b‖ ∧
        ((b = 0 → v = 0) ∧ (b ≠ 0 → v = (‖v‖ / ‖b‖) • b)) := by
  rw [mem_nonconvexVecL2pProxSet_iff_isMinOn, mem_nonconvexLqProxSet_iff_isMinOn,
    isMinOn_univ_iff, isMinOn_univ_iff]
  by_cases hb : b = 0
  · subst hb
    simp only [norm_zero, true_implies, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    constructor
    · intro hv
      have hv0 : nonconvexVecL2pProxObj rho p 0 v ≤ nonconvexVecL2pProxObj rho p 0 (0 : H) :=
        hv (0 : H)
      rw [nonconvexVecL2pProxObj_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
        nonconvexVecL2pProxObj_def, sub_zero] at hv0
      have hv_eq : v = 0 := by
        by_contra hne
        have hpen : 0 < rho * nonconvexLqPenalty p ‖v‖ :=
          mul_pos hrho (nonconvexLqPenalty_pos_of_ne_zero p (norm_ne_zero_iff.mpr hne))
        nlinarith [sq_nonneg ‖v‖]
      subst hv_eq
      refine ⟨fun y ↦ ?_, rfl⟩
      rw [norm_zero, nonconvexLqProxObj_zero, nonconvexLqProxObj_def, sub_zero]
      have hpen : 0 ≤ rho * nonconvexLqPenalty p y :=
        mul_nonneg hrho.le (nonconvexLqPenalty_nonneg p y)
      nlinarith [sq_nonneg y]
    · rintro ⟨_, rfl⟩ w
      rw [nonconvexVecL2pProxObj_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
        nonconvexVecL2pProxObj_def, sub_zero]
      have hpen : 0 ≤ rho * nonconvexLqPenalty p ‖w‖ :=
        mul_nonneg hrho.le (nonconvexLqPenalty_nonneg p ‖w‖)
      nlinarith [sq_nonneg ‖w‖]
  · simp only [hb, false_implies, true_and, ne_eq, not_false_eq_true, true_implies]
    constructor
    · intro hv
      have hr_min : ∀ r : ℝ, nonconvexLqProxObj rho p ‖b‖ ‖v‖ ≤ nonconvexLqProxObj rho p ‖b‖ r := by
        intro r
        rcases le_total 0 r with hr | hr
        · rw [← obj_radial_eq hb hr]
          exact obj_radial_le b v |>.trans (hv _)
        · have h0_le : nonconvexLqProxObj rho p ‖b‖ 0 ≤ nonconvexLqProxObj rho p ‖b‖ r := by
            rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def]
            have hpen : 0 ≤ rho * nonconvexLqPenalty p r :=
              mul_nonneg hrho.le (nonconvexLqPenalty_nonneg p r)
            nlinarith [norm_nonneg b]
          rw [← obj_radial_eq hb le_rfl] at h0_le
          exact (obj_radial_le b v |>.trans (hv _)).trans h0_le
      refine ⟨hr_min, ?_⟩
      have hrad_le : nonconvexVecL2pProxObj rho p b ((‖v‖ / ‖b‖) • b) ≤
          nonconvexVecL2pProxObj rho p b v := by
        rw [obj_radial_eq hb (norm_nonneg v)]
        exact obj_radial_le b v
      have heq_obj : nonconvexVecL2pProxObj rho p b ((‖v‖ / ‖b‖) • b) =
          nonconvexVecL2pProxObj rho p b v :=
        le_antisymm hrad_le (hv _)
      rw [obj_radial_eq hb (norm_nonneg v), nonconvexLqProxObj_def, nonconvexVecL2pProxObj_def,
        norm_sub_sq_real, sub_sq] at heq_obj
      have hinner_eq : ⟪v, b⟫_ℝ = ‖v‖ * ‖b‖ := by linarith
      have hnorm_diff : ‖v - (‖v‖ / ‖b‖) • b‖ ^ 2 = 0 := by
        rw [radial_norm_sub_sq hb, hinner_eq, sub_self, mul_zero, zero_mul]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))
    · rintro ⟨hr_min, hv_eq⟩ w
      rw [hv_eq, obj_radial_eq hb (norm_nonneg v)]
      exact (hr_min ‖w‖).trans (obj_radial_le b w)

/-- Explicit radial characterization of `nonconvexVecL2pProxSet` without `Decidable` diamonds:
if `r ∈ nonconvexLqProxSet rho p ‖b‖` with `0 < rho` and `0 ≤ p < 1`, and `v` equals `0` when
`b = 0` and `(r / ‖b‖) • b` when `b ≠ 0`, then `v ∈ nonconvexVecL2pProxSet rho p b`. -/
theorem eq_smul_mem_nonconvexVecL2pProxSet {rho p : ℝ} (hrho : 0 < rho) (hp0 : 0 ≤ p)
    (hp1 : p < 1) {b v : H} {r : ℝ} (hr : r ∈ nonconvexLqProxSet rho p ‖b‖)
    (hb0 : b = 0 → v = 0) (hb1 : b ≠ 0 → v = (r / ‖b‖) • b) :
    v ∈ nonconvexVecL2pProxSet rho p b := by
  have hr_nonneg : 0 ≤ r := nonneg_of_mem_nonconvexLqProxSet_nonneg hrho (norm_nonneg b) hr
  rw [mem_nonconvexVecL2pProxSet_iff hrho hp0 hp1]
  by_cases hb : b = 0
  · subst hb
    have hv0 : v = 0 := hb0 rfl
    subst hv0
    simp only [norm_zero] at hr ⊢
    have hr0 : r = 0 := by
      have hiff := (mem_nonconvexLqProxSet_iff hrho hp0 hp1 0 r).mp hr
      simpa [nonconvexLqThreshold_pos hrho hp1] using hiff
    subst hr0
    exact ⟨hr, fun _ ↦ trivial, fun h ↦ absurd rfl h⟩
  · have hv_eq : v = (r / ‖b‖) • b := hb1 hb
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hnorm : ‖v‖ = r := by
      rw [hv_eq, norm_smul, Real.norm_of_nonneg (div_nonneg hr_nonneg hb_pos.le),
        div_mul_cancel₀ r hb_pos.ne']
    rw [hnorm]
    exact ⟨hr, fun h ↦ absurd h hb, fun _ ↦ hv_eq⟩

/-- Explicit witness construction for `nonconvexVecL2pProxSet`: if
`r ∈ nonconvexLqProxSet rho p ‖b‖` with `0 < rho` and `0 ≤ p < 1`, then
`(if b = 0 then 0 else (r / ‖b‖) • b)` belongs to `nonconvexVecL2pProxSet rho p b`. -/
theorem radial_smul_mem_nonconvexVecL2pProxSet {rho p : ℝ} (hrho : 0 < rho) (hp0 : 0 ≤ p)
    (hp1 : p < 1) (b : H) {r : ℝ} (hr : r ∈ nonconvexLqProxSet rho p ‖b‖)
    [Decidable (b = 0)] :
    (if b = 0 then (0 : H) else (r / ‖b‖) • b) ∈ nonconvexVecL2pProxSet rho p b :=
  eq_smul_mem_nonconvexVecL2pProxSet hrho hp0 hp1 hr
    (fun hb ↦ by simp [hb]) (fun hb ↦ by simp [hb])

end VectorProx

end Optimization

/-! ### 5. Separable matrix element-wise $\ell_q$ and row-wise $\ell_{2,p}$ penalties -/

namespace Matrix

open Optimization

section MatrixSparsityPenalties

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Element-wise nonconvex $\ell_q$ matrix sparsity penalty
$\|A\|_q^q = \sum_{i, j} \phi_q(A_{ij})$. -/
noncomputable def nonconvexEntryLqPenalty (q : ℝ) (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, nonconvexLqPenalty q (A i j)

theorem nonconvexEntryLqPenalty_def (q : ℝ) (A : Matrix m n ℝ) :
    A.nonconvexEntryLqPenalty q = ∑ i : m, ∑ j : n, nonconvexLqPenalty q (A i j) := rfl

@[simp, grind =]
theorem nonconvexEntryLqPenalty_zero_mat (q : ℝ) :
    (0 : Matrix m n ℝ).nonconvexEntryLqPenalty q = 0 := by
  simp [nonconvexEntryLqPenalty_def]

@[simp, grind =]
theorem nonconvexEntryLqPenalty_neg (q : ℝ) (A : Matrix m n ℝ) :
    (-A).nonconvexEntryLqPenalty q = A.nonconvexEntryLqPenalty q := by
  simp [nonconvexEntryLqPenalty_def]

/-- `nonconvexEntryLqPenalty` is always nonnegative. -/
theorem nonconvexEntryLqPenalty_nonneg (q : ℝ) (A : Matrix m n ℝ) :
    0 ≤ A.nonconvexEntryLqPenalty q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ nonconvexLqPenalty_nonneg q _

/-- At `q = 0`, `nonconvexEntryLqPenalty 0 A` equals the entrywise $\ell_0$ support count
`(A.entryZeroNorm : ℝ)`. -/
theorem nonconvexEntryLqPenalty_zero (A : Matrix m n ℝ) :
    A.nonconvexEntryLqPenalty 0 = (A.entryZeroNorm : ℝ) := by
  classical
  rw [nonconvexEntryLqPenalty_def, entryZeroNorm_eq_card_filter, ← Fintype.sum_prod_type']
  simp only [nonconvexLqPenalty_zero_left, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : A p.1 p.2 = 0 <;> simp [hp]

/-- At `q = 1`, `nonconvexEntryLqPenalty 1 A` equals `A.entryL1Norm`. -/
theorem nonconvexEntryLqPenalty_one (A : Matrix m n ℝ) :
    A.nonconvexEntryLqPenalty 1 = A.entryL1Norm := by
  rw [nonconvexEntryLqPenalty_def, entryL1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nonconvexLqPenalty_eq_rpow_of_pos zero_lt_one, Real.rpow_one]

/-- Row-wise nonconvex $\ell_{2,p}$ matrix sparsity penalty
$\|A\|_{2,p}^p = \sum_{i} \phi_p(\|A_{i\cdot}\|_2)$. -/
noncomputable def nonconvexRowL2pPenalty (p : ℝ) (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, nonconvexLqPenalty p (A.rowL2Norm i)

theorem nonconvexRowL2pPenalty_def (p : ℝ) (A : Matrix m n ℝ) :
    A.nonconvexRowL2pPenalty p = ∑ i : m, nonconvexLqPenalty p (A.rowL2Norm i) := rfl

@[simp, grind =]
theorem nonconvexRowL2pPenalty_zero_mat (p : ℝ) :
    (0 : Matrix m n ℝ).nonconvexRowL2pPenalty p = 0 := by
  simp [nonconvexRowL2pPenalty_def]

@[simp, grind =]
theorem nonconvexRowL2pPenalty_neg (p : ℝ) (A : Matrix m n ℝ) :
    (-A).nonconvexRowL2pPenalty p = A.nonconvexRowL2pPenalty p := by
  simp [nonconvexRowL2pPenalty_def]

/-- `nonconvexRowL2pPenalty` is always nonnegative. -/
theorem nonconvexRowL2pPenalty_nonneg (p : ℝ) (A : Matrix m n ℝ) :
    0 ≤ A.nonconvexRowL2pPenalty p :=
  Finset.sum_nonneg fun _ _ ↦ nonconvexLqPenalty_nonneg p _

/-- At `p = 0`, `nonconvexRowL2pPenalty 0 A` equals `(A.nonzeroRowFinset.card : ℝ)`. -/
theorem nonconvexRowL2pPenalty_zero (A : Matrix m n ℝ) :
    A.nonconvexRowL2pPenalty 0 = (A.nonzeroRowFinset.card : ℝ) := by
  classical
  rw [nonconvexRowL2pPenalty_def]
  have hfilter : A.nonzeroRowFinset = Finset.univ.filter (fun i : m ↦ A.rowL2Norm i ≠ 0) := by
    ext i
    simp [rowL2Norm_eq_zero_iff, funext_iff]
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nonconvexLqPenalty_zero_left]
  by_cases hi : A.rowL2Norm i = 0 <;> simp [hi]

/-- At `p = 1`, `nonconvexRowL2pPenalty 1 A` equals `A.rowL2L1Norm`. -/
theorem nonconvexRowL2pPenalty_one (A : Matrix m n ℝ) :
    A.nonconvexRowL2pPenalty 1 = A.rowL2L1Norm := by
  rw [nonconvexRowL2pPenalty_def, rowL2L1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nonconvexLqPenalty_eq_rpow_of_pos zero_lt_one, Real.rpow_one,
    abs_of_nonneg (A.rowL2Norm_nonneg i)]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

open scoped Matrix.Norms.Frobenius in
/-- Element-wise separable decomposition of the matrix $\ell_q$ proximal objective. -/
theorem nonconvexEntryLqProxObj_eq_sum {eta q : ℝ} (A U : Matrix m n ℝ) :
    eta * U.nonconvexEntryLqPenalty q + (1 / 2 : ℝ) * ‖U - A‖ ^ 2 =
      ∑ i : m, ∑ j : n, nonconvexLqProxObj eta q (A i j) (U i j) := by
  rw [nonconvexEntryLqPenalty_def, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [nonconvexLqProxObj_def]

open scoped Matrix.Norms.Frobenius in
/-- **Element-wise global optimality for the matrix $\ell_q$ proximal problem**: if every entry
`U i j` belongs to `nonconvexLqProxSet eta q (A i j)`, then `U` globally minimizes
`W ↦ eta * W.nonconvexEntryLqPenalty q + (1 / 2) * ‖W - A‖ ^ 2`. -/
theorem isMinOn_nonconvexEntryLqProxObj_of_mem {eta q : ℝ} (A U : Matrix m n ℝ)
    (hU : ∀ i j, U i j ∈ nonconvexLqProxSet eta q (A i j)) :
    IsMinOn (fun W : Matrix m n ℝ ↦ eta * W.nonconvexEntryLqPenalty q + (1 / 2 : ℝ) * ‖W - A‖ ^ 2)
      Set.univ U := by
  rw [isMinOn_univ_iff]
  intro W
  rw [nonconvexEntryLqProxObj_eq_sum, nonconvexEntryLqProxObj_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact (mem_nonconvexLqProxSet_iff_isMinOn eta q (A i j) (U i j)).mp (hU i j) trivial

open scoped Matrix.Norms.Frobenius in
/-- Row-wise separable decomposition of the matrix $\ell_{2,p}$ proximal objective. -/
theorem nonconvexRowL2pProxObj_eq_sum {rho p : ℝ} (B V : Matrix m n ℝ) :
    rho * V.nonconvexRowL2pPenalty p + (1 / 2 : ℝ) * ‖V - B‖ ^ 2 =
      ∑ i : m, nonconvexVecL2pProxObj rho p (WithLp.toLp 2 (B i)) (WithLp.toLp 2 (V i)) := by
  rw [nonconvexRowL2pPenalty_def, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nonconvexVecL2pProxObj_def, ← V.rowL2Norm_eq_norm_toLp i, EuclideanSpace.real_norm_sq_eq]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.sub_apply]

open scoped Matrix.Norms.Frobenius in
/-- **Row-wise global optimality for the matrix $\ell_{2,p}$ proximal problem (general form)**:
if for each row `i`, `r i ∈ nonconvexLqProxSet rho p (B.rowL2Norm i)` with `0 < rho` and
`0 ≤ p < 1`, and `V` satisfies `B.rowL2Norm i = 0 → V i = 0` and
`B.rowL2Norm i ≠ 0 → V i = (r i / B.rowL2Norm i) • B i`, then `V` globally minimizes
`W ↦ rho * W.nonconvexRowL2pPenalty p + (1 / 2) * ‖W - B‖ ^ 2`. -/
theorem isMinOn_nonconvexRowL2pProxObj_of_eq {rho p : ℝ} (hrho : 0 < rho) (hp0 : 0 ≤ p)
    (hp1 : p < 1) (B : Matrix m n ℝ) {V : Matrix m n ℝ} (r : m → ℝ)
    (hr : ∀ i, r i ∈ nonconvexLqProxSet rho p (B.rowL2Norm i))
    (hV0 : ∀ i, B.rowL2Norm i = 0 → V i = 0)
    (hV1 : ∀ i, B.rowL2Norm i ≠ 0 → V i = (r i / B.rowL2Norm i) • B i) :
    IsMinOn
      (fun W : Matrix m n ℝ ↦ rho * W.nonconvexRowL2pPenalty p + (1 / 2 : ℝ) * ‖W - B‖ ^ 2)
      Set.univ V := by
  rw [isMinOn_univ_iff]
  intro W
  rw [nonconvexRowL2pProxObj_eq_sum, nonconvexRowL2pProxObj_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hri : r i ∈ nonconvexLqProxSet rho p ‖WithLp.toLp 2 (B i)‖ := by
    simpa [B.rowL2Norm_eq_norm_toLp i] using hr i
  have hvec : WithLp.toLp 2 (V i) ∈
      nonconvexVecL2pProxSet rho p (WithLp.toLp 2 (B i)) := by
    refine eq_smul_mem_nonconvexVecL2pProxSet hrho hp0 hp1 hri (fun hLp ↦ ?_) (fun hLp ↦ ?_)
    · have hnorm0 : B.rowL2Norm i = 0 := by
        rw [B.rowL2Norm_eq_norm_toLp i, hLp, norm_zero]
      ext j
      simp [hV0 i hnorm0]
    · have hnorm_ne : B.rowL2Norm i ≠ 0 := by
        rw [B.rowL2Norm_eq_norm_toLp i]
        exact norm_ne_zero_iff.mpr hLp
      ext j
      simp [hV1 i hnorm_ne, ← B.rowL2Norm_eq_norm_toLp i]
  exact (mem_nonconvexVecL2pProxSet_iff_isMinOn rho p
    (WithLp.toLp 2 (B i)) (WithLp.toLp 2 (V i))).mp hvec trivial

open scoped Matrix.Norms.Frobenius in
/-- **Row-wise global optimality for the matrix $\ell_{2,p}$ proximal problem**: if for each
row `i`, `r i ∈ nonconvexLqProxSet rho p (B.rowL2Norm i)` with `0 < rho` and `0 ≤ p < 1`, then the
matrix with rows `if B i = 0 then 0 else (r i / B.rowL2Norm i) • B i` globally minimizes
`W ↦ rho * W.nonconvexRowL2pPenalty p + (1 / 2) * ‖W - B‖ ^ 2`. -/
theorem isMinOn_nonconvexRowL2pProxObj_of_mem {rho p : ℝ} (hrho : 0 < rho) (hp0 : 0 ≤ p)
    (hp1 : p < 1) (B : Matrix m n ℝ) (r : m → ℝ)
    (hr : ∀ i, r i ∈ nonconvexLqProxSet rho p (B.rowL2Norm i))
    [∀ i, Decidable (B i = 0)] :
    IsMinOn
      (fun W : Matrix m n ℝ ↦ rho * W.nonconvexRowL2pPenalty p + (1 / 2 : ℝ) * ‖W - B‖ ^ 2)
      Set.univ
      (Matrix.of fun i ↦ if B i = 0 then 0 else (r i / B.rowL2Norm i) • B i) := by
  refine isMinOn_nonconvexRowL2pProxObj_of_eq hrho hp0 hp1 B r hr (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hBi : B i = 0 := (B.rowL2Norm_eq_zero_iff i).mp hi
    ext j
    simp [hBi]
  · have hBi : B i ≠ 0 := fun h ↦ hi ((B.rowL2Norm_eq_zero_iff i).mpr h)
    ext j
    simp [hBi]

end MatrixSparsityPenalties

end Matrix

/-! ### 6. Base-case specializations ($q = 0$, $q = 1/2$) and sharpness witnesses -/

namespace Optimization

section Witnesses

/-- **Hard-thresholding specialization ($q = 0$)**: for `0 < lam`, `x` minimizes the $\ell_0$
proximal objective `y ↦ lam * (if y = 0 then 0 else 1) + (1 / 2) * (y - a) ^ 2` iff
`x = 0` for `|a| < √(2λ)`, `x ∈ {0, a}` for `|a| = √(2λ)`, and `x = a` for `|a| > √(2λ)`. -/
theorem mem_nonconvexLqProxSet_zero_iff {lam : ℝ} (hlam : 0 < lam) (a x : ℝ) :
    x ∈ nonconvexLqProxSet lam 0 a ↔
      if |a| < Real.sqrt (2 * lam) then x = 0
      else if |a| = Real.sqrt (2 * lam) then x = 0 ∨ x = a
      else x = a := by
  rw [mem_nonconvexLqProxSet_iff hlam le_rfl zero_lt_one, nonconvexLqThreshold_zero_right lam,
    nonconvexLqJumpValue_zero_right]
  split_ifs with hlt heq
  · rfl
  · have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at heq
      exact (Real.sqrt_pos.mpr (by linarith)).ne heq
    have hsign : Real.sign a * Real.sqrt (2 * lam) = a := by
      rw [← heq]
      rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · rw [Real.sign_of_neg ha_neg, abs_of_neg ha_neg]; ring
      · exact absurd rfl ha0
      · rw [Real.sign_of_pos ha_pos, abs_of_pos ha_pos]; ring
    rw [hsign]
  · have hgt : Real.sqrt (2 * lam) < |a| := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
    rw [nonconvexLqStationaryRoot_zero hlam hgt]
    have ha0 : a ≠ 0 := abs_pos.mp ((Real.sqrt_nonneg (2 * lam)).trans_lt hgt)
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · rw [Real.sign_of_neg ha_neg, abs_of_neg ha_neg]
      simp [neg_neg]
    · exact absurd rfl ha0
    · rw [Real.sign_of_pos ha_pos, abs_of_pos ha_pos, one_mul]

/-- **Half-thresholding specialization ($q = 1 / 2$)**: at `lam = 1`, `q = 1 / 2`, the threshold
is `3 / 2`, the jump magnitude is `1`, and `1 ∈ nonconvexLqProxSet 1 (1 / 2) (3 / 2)`. -/
theorem mem_nonconvexLqProxSet_half_iff (a x : ℝ) :
    x ∈ nonconvexLqProxSet 1 (1 / 2) a ↔
      if |a| < 3 / 2 then x = 0
      else if |a| = 3 / 2 then x = 0 ∨ x = Real.sign a
      else x = Real.sign a * nonconvexLqStationaryRoot 1 (1 / 2) |a| := by
  have h := mem_nonconvexLqProxSet_iff zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) a x
  rw [nonconvexLqThreshold_half, nonconvexLqJumpValue_half, Real.one_rpow, mul_one, mul_one] at h
  exact h

/-- **Sharpness witness for `0 < lam`**: when `lam = -1 < 0` and `q = 0`,
`nonconvexLqProxSet (-1) 0 0` is empty because `(0, 1]` approaches infimum `-1` without attaining
it. -/
theorem exists_nonconvexLqProxSet_empty_of_neg_lam :
    nonconvexLqProxSet (-1) 0 0 = ∅ := by
  ext x
  simp only [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff, Set.mem_empty_iff_false,
    iff_false, not_forall, not_le]
  by_cases hx : x = 0
  · subst hx
    refine ⟨1, ?_⟩
    rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def, nonconvexLqPenalty_zero_left]
    norm_num
  · refine ⟨x / 2, ?_⟩
    have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
    rw [nonconvexLqProxObj_def, nonconvexLqProxObj_def, nonconvexLqPenalty_zero_left,
      nonconvexLqPenalty_zero_left]
    simp only [hx, ↓reduceIte, hx2]
    have hx_sq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    linarith

/-- **Sharpness witness for `q < 1`**: when `q = 1`, `lam = 1`, and `a = 1`, `|a| = 1 < 3 / 2`, yet
the unique minimizer of `nonconvexLqProxObj 1 1 1` is `0` while at `a = 2 > 1` the unique minimizer
is soft-thresholding `2 - 1 = 1` (so the `q < 1` root equation `x - 2 + 1 = 0` has no jump). -/
theorem exists_nonconvexLqProx_ne_zero_of_ge_one :
    (1 : ℝ) ∈ nonconvexLqProxSet 1 1 2 ∧ (0 : ℝ) ∉ nonconvexLqProxSet 1 1 2 := by
  simp only [mem_nonconvexLqProxSet_iff_isMinOn, isMinOn_univ_iff]
  refine ⟨fun y ↦ ?_, fun h0 ↦ ?_⟩
  · rw [nonconvexLqProxObj_def, nonconvexLqProxObj_def,
      nonconvexLqPenalty_eq_rpow_of_pos zero_lt_one,
      nonconvexLqPenalty_eq_rpow_of_pos zero_lt_one, Real.rpow_one, Real.rpow_one]
    linarith [le_abs_self y, sq_nonneg (y - 1)]
  · have hlt := h0 1
    rw [nonconvexLqProxObj_zero, nonconvexLqProxObj_def,
      nonconvexLqPenalty_eq_rpow_of_pos zero_lt_one, Real.rpow_one] at hlt
    norm_num at hlt

end Witnesses

end Optimization

