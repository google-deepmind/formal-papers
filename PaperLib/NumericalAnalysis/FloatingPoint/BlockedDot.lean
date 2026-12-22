module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higham Error Factors, Pairwise Summation, and Blocked Inner Products

This module extends `PaperLib.NumericalAnalysis.FloatingPoint` with:

1. **Higham's error accumulation factor (`FloatingPoint.gamma`)**:
   $\gamma_n(u) = \frac{n u}{1 - n u}$, monotonicity, additivity, Higham's binomial bound
   $(1 + u)^n - 1 \le \gamma_n(u)$ for $0 \le u$ and $n u < 1$, sequential inner-product
   $\gamma_n(u)$ bounds, and a domain-sharpness witness.
2. **Divide-and-conquer binary-tree summation and inner products (`FloatingPoint.treeSum`,
   `FloatingPoint.treeDot`)**: exact zero-perturbation evaluation, logarithmic-depth error bound
   with $\lceil \log_2 n \rceil$ additions, and the $\gamma_{\lceil \log_2 n \rceil + 1}(u)$
   (and $\gamma_{k + 1}(u)$ for $n = 2^k$) pairwise inner-product rounding bound.
3. **Block-partitioned floating-point inner products (`FloatingPoint.blockedDot`)**: $M$-block
   inner products of block size $B$ with $\gamma_{B + M - 1}(u)$ error bound and strict
   improvement over sequential length-$M B$ inner products.
4. **IEEE-754 binary16 and binary32 parameters**: precision, unit roundoff, machine epsilon,
   and decimal enclosures for half-precision (`binary16`) and single-precision (`binary32`)
   floating-point formats.

## Main declarations

- `FloatingPoint.gamma`, `FloatingPoint.gamma_def`, `FloatingPoint.gamma_zero`,
  `FloatingPoint.gamma_one`, `FloatingPoint.gamma_zero_right`, `FloatingPoint.gamma_nonneg`,
  `FloatingPoint.le_gamma_self`, `FloatingPoint.gamma_mono_left`,
  `FloatingPoint.gamma_mono_right`, `FloatingPoint.one_add_mul_gamma_add_le`,
  `FloatingPoint.one_add_pow_sub_one_le_gamma`, `FloatingPoint.gamma_add_gamma_mul_le`,
  `FloatingPoint.abs_dot_sub_flDot_le_gamma`, `FloatingPoint.abs_dot_sub_flDot_le_gamma_norm`,
  `FloatingPoint.exists_not_one_add_pow_sub_one_le_gamma_of_gt`.
- `FloatingPoint.treeSum`, `FloatingPoint.treeSum_zero`, `FloatingPoint.treeSum_one`,
  `FloatingPoint.treeSum_zero_pert`, `FloatingPoint.abs_sum_sub_treeSum_le_mul`,
  `FloatingPoint.treeDot`, `FloatingPoint.treeDot_def`, `FloatingPoint.treeDot_zero`,
  `FloatingPoint.treeDot_zero_pert`, `FloatingPoint.abs_dot_sub_treeDot_le_gamma`,
  `FloatingPoint.abs_dot_sub_treeDot_pow_two_le_gamma`.
- `FloatingPoint.blockedDot`, `FloatingPoint.blockedDot_def`,
  `FloatingPoint.blockedDot_zero_pert`, `FloatingPoint.abs_dot_sub_blockedDot_le_gamma`,
  `FloatingPoint.gamma_blocked_le`.
- `FloatingPoint.binary16Precision`, `FloatingPoint.binary16UnitRoundoff`,
  `FloatingPoint.binary16MachineEps`, `FloatingPoint.binary32Precision`,
  `FloatingPoint.binary32UnitRoundoff`, `FloatingPoint.binary32MachineEps`,
  `FloatingPoint.abs_binary16MachineEps_sub_le`,
  `FloatingPoint.abs_binary32MachineEps_sub_le`.

## References

* Yizhou Chen, Xiaoyun Gong, Xiang Ji, *Iterative Methods at Lower Precision*, arXiv:2210.03844
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FloatingPoint

/-! ### Higham's γ_n error accumulation factor -/

section GammaFactor

/-- Higham's error accumulation factor `γ_n(u) = (n * u) / (1 - n * u)`. -/
@[expose] noncomputable def gamma (n : ℕ) (u : ℝ) : ℝ := gammaConst n u

/-- Definitional expansion of `FloatingPoint.gamma`. -/
theorem gamma_def (n : ℕ) (u : ℝ) : gamma n u = (n : ℝ) * u / (1 - (n : ℝ) * u) := rfl

/-- `gamma 0 u = 0` for all `u`. -/
@[simp, grind =] theorem gamma_zero (u : ℝ) : gamma 0 u = 0 := gammaConst_zero u

/-- `gamma 1 u = u / (1 - u)` for all `u`. -/
@[simp, grind =] theorem gamma_one (u : ℝ) : gamma 1 u = u / (1 - u) := by
  simp [gamma_def]

/-- `gamma n 0 = 0` for all `n`. -/
@[simp, grind =] theorem gamma_zero_right (n : ℕ) : gamma n 0 = 0 := gammaConst_zero_right n

/-- Nonnegativity of `gamma n u` when `0 ≤ u` and `n * u < 1`. -/
theorem gamma_nonneg {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    0 ≤ gamma n u := gammaConst_nonneg n hu hnu

/-- Linear lower bound `n * u ≤ gamma n u` when `0 ≤ u` and `n * u < 1`. -/
theorem le_gamma_self {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    (n : ℝ) * u ≤ gamma n u := mul_le_gammaConst n hu hnu

/-- Monotonicity of `gamma n u` in `n` when `0 ≤ u` and `n * u < 1`. -/
theorem gamma_mono_left {m n : ℕ} (hmn : m ≤ n) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    gamma m u ≤ gamma n u := gammaConst_mono_left hmn hu hnu

/-- Monotonicity of `gamma n u` in `u` when `u ≤ v` and `n * v < 1`. -/
theorem gamma_mono_right (n : ℕ) {u v : ℝ} (huv : u ≤ v) (hnv : (n : ℝ) * v < 1) :
    gamma n u ≤ gamma n v := by
  have hle : (n : ℝ) * u ≤ (n : ℝ) * v :=
    mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg n)
  have hnu : (n : ℝ) * u < 1 := lt_of_le_of_lt hle hnv
  rw [gamma_def, gamma_def, div_le_div_iff₀ (sub_pos.mpr hnu) (sub_pos.mpr hnv)]
  linear_combination hle

/-- Inductive step inequality `(1 + u) * gamma n u + u ≤ gamma (n + 1) u` for
`0 ≤ u` and `(n + 1) * u < 1`. -/
theorem one_add_mul_gamma_add_le {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hnu : ((n + 1 : ℕ) : ℝ) * u < 1) :
    (1 + u) * gamma n u + u ≤ gamma (n + 1) u := by
  change (1 + u) * gammaConst n u + u ≤ gammaConst (n + 1) u
  linarith [gammaConst_add_u_le_succ hu hnu]

/-- **Higham's Lemma 3.1**: `(1 + u) ^ n - 1 ≤ gamma n u` whenever `0 ≤ u` and `n * u < 1`. -/
theorem one_add_pow_sub_one_le_gamma {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    (1 + u) ^ n - 1 ≤ gamma n u := one_add_pow_sub_one_le_gammaConst n hu hnu

/-- Composition inequality `gamma m u + gamma n u + gamma m u * gamma n u ≤ gamma (m + n) u`
for `0 ≤ u` and `(m + n) * u < 1`. -/
theorem gamma_add_gamma_mul_le {m n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hmnu : ((m + n : ℕ) : ℝ) * u < 1) :
    gamma m u + gamma n u + gamma m u * gamma n u ≤ gamma (m + n) u :=
  gammaConst_add_mul_le hu hmnu

/-- Higham's `γ_n` componentwise error bound for sequential floating-point inner products. -/
theorem abs_dot_sub_flDot_le_gamma {n : ℕ} (x y δ η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i * y i - flDot x y δ η| ≤ gamma n u * ∑ i : Fin n, |x i| * |y i| :=
  abs_dot_sub_flDot_le_gammaConst x y δ η hu hnu hδ hη

/-- Higham's `γ_n` Euclidean-norm error bound for sequential floating-point inner products on
`EuclideanSpace ℝ (Fin n)`. -/
theorem abs_dot_sub_flDot_le_gamma_norm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (δ η : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x.ofLp i * y.ofLp i - flDot x.ofLp y.ofLp δ η| ≤
      gamma n u * ‖x‖ * ‖y‖ :=
  abs_dot_sub_flDot_le_gammaConst_norm x y δ η hu hnu hδ hη

/-- Sharpness witness for `one_add_pow_sub_one_le_gamma`: when `1 < n * u` (`n = 1`, `u = 2`),
`(1 + u)^n - 1 = 2` while `gamma 1 2 = -2`. -/
theorem exists_not_one_add_pow_sub_one_le_gamma_of_gt :
    ∃ (n : ℕ) (u : ℝ), 0 < u ∧ 1 < (n : ℝ) * u ∧ ¬ ((1 + u) ^ n - 1 ≤ gamma n u) :=
  exists_not_one_add_pow_sub_one_le_gammaConst_of_gt_one

end GammaFactor

/-! ### Binary-tree pairwise summation and inner products -/

section PairwiseTree

/-- Divide-and-conquer binary-tree floating-point summation of `x : Fin n → ℝ` with addition
rounding perturbations `η : Fin n → ℝ`. -/
@[expose] noncomputable def treeSum : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | 1, x, _ => x 0
  | m + 2, x, η =>
    (treeSum (fun i : Fin ((m + 2) / 2) ↦ x ⟨i.val, by omega⟩)
        (fun i : Fin ((m + 2) / 2) ↦ η ⟨i.val, by omega⟩) +
      treeSum (fun j : Fin (m + 2 - (m + 2) / 2) ↦ x ⟨(m + 2) / 2 + j.val, by omega⟩)
        (fun j : Fin (m + 2 - (m + 2) / 2) ↦ η ⟨(m + 2) / 2 + j.val, by omega⟩)) *
      (1 + η ⟨(m + 2) / 2, by omega⟩)
termination_by n _ _ => n
decreasing_by all_goals omega

/-- Binary-tree floating-point sum of an empty tuple is `0`. -/
@[simp, grind =] theorem treeSum_zero (x η : Fin 0 → ℝ) : treeSum x η = 0 := by
  simp [treeSum]

/-- Binary-tree floating-point sum of a singleton tuple is `x 0`. -/
@[simp, grind =] theorem treeSum_one (x η : Fin 1 → ℝ) : treeSum x η = x 0 := by
  simp [treeSum]

private def splitFinEquiv (n k : ℕ) (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n where
  toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨k + j.val, by omega⟩)
  invFun p := if h : p.val < k then Sum.inl ⟨p.val, h⟩ else Sum.inr ⟨p.val - k, by omega⟩
  left_inv p := by
    rcases p with i | j
    · simp [i.isLt]
    · have hnot : ¬ (k + j.val < k) := by omega
      simp [hnot]
  right_inv p := by
    by_cases h : p.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      ext
      dsimp only
      omega

private lemma sum_splitFin {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ p : Fin n, f p =
      (∑ i : Fin k, f ⟨i.val, by omega⟩) + ∑ j : Fin (n - k), f ⟨k + j.val, by omega⟩ := by
  rw [← Fintype.sum_equiv (splitFinEquiv n k hk)
    (fun s ↦ f (splitFinEquiv n k hk s)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
  rfl

/-- With zero rounding perturbations, `treeSum x 0` equals the exact sum `∑ i, x i`. -/
@[simp, grind =] theorem treeSum_zero_pert : ∀ {n : ℕ} (x : Fin n → ℝ),
    treeSum x 0 = ∑ i : Fin n, x i
  | 0, _ => by simp
  | 1, x => by simp
  | m + 2, x => by
    have hk : (m + 2) / 2 ≤ m + 2 := by omega
    let xL : Fin ((m + 2) / 2) → ℝ := fun i ↦ x ⟨i.val, by omega⟩
    let xR : Fin (m + 2 - (m + 2) / 2) → ℝ := fun j ↦ x ⟨(m + 2) / 2 + j.val, by omega⟩
    have hL : (fun i : Fin ((m + 2) / 2) ↦ (0 : Fin (m + 2) → ℝ) ⟨i.val, by omega⟩) = 0 := rfl
    have hR : (fun j : Fin (m + 2 - (m + 2) / 2) ↦
        (0 : Fin (m + 2) → ℝ) ⟨(m + 2) / 2 + j.val, by omega⟩) = 0 := rfl
    rw [treeSum, hL, hR, treeSum_zero_pert xL, treeSum_zero_pert xR]
    simp only [Pi.zero_apply, add_zero, mul_one]
    exact (sum_splitFin hk x).symm

/-- Logarithmic-depth forward error bound for binary-tree summation:
`|∑ i, x i - treeSum x η| ≤ ((1 + u) ^ (Nat.clog 2 n) - 1) * ∑ i, |x i|`. -/
theorem abs_sum_sub_treeSum_le_mul {n : ℕ} (x η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i - treeSum x η| ≤ ((1 + u) ^ (Nat.clog 2 n) - 1) * ∑ i : Fin n, |x i| := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · let n : ℕ := m + 2
      let k : ℕ := n / 2
      have hk_le : k ≤ n := Nat.div_le_self n 2
      let idxL : Fin k → Fin (m + 2) := fun i ↦ ⟨i.val, by omega⟩
      let idxR : Fin (n - k) → Fin (m + 2) := fun j ↦ ⟨k + j.val, by omega⟩
      let idxM : Fin (m + 2) := ⟨k, by omega⟩
      let xL : Fin k → ℝ := fun i ↦ x (idxL i)
      let xR : Fin (n - k) → ℝ := fun j ↦ x (idxR j)
      let ηL : Fin k → ℝ := fun i ↦ η (idxL i)
      let ηR : Fin (n - k) → ℝ := fun j ↦ η (idxR j)
      let e : ℝ := η idxM
      have he : |e| ≤ u := hη idxM
      have ihL := ih k (by omega) xL ηL (fun i ↦ hη (idxL i))
      have ihR := ih (n - k) (by omega) xR ηR (fun j ↦ hη (idxR j))
      have hn_gt : 1 < n := by omega
      have hd_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn_gt
      let d : ℕ := Nat.clog 2 n
      have hn_le_pow : n ≤ 2 ^ d := (Nat.clog_le_iff_le_pow (by norm_num)).mp le_rfl
      have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
      have hpow_split : 2 ^ d = 2 * 2 ^ (d - 1) := by
        conv_lhs => rw [hd1, pow_succ']
      have hk_pow : k ≤ 2 ^ (d - 1) := by omega
      have hr_pow : n - k ≤ 2 ^ (d - 1) := by omega
      have hclogL : Nat.clog 2 k ≤ d - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hk_pow
      have hclogR : Nat.clog 2 (n - k) ≤ d - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hr_pow
      have h1u : 1 ≤ 1 + u := by linarith
      have hpowL : (1 + u) ^ Nat.clog 2 k - 1 ≤ (1 + u) ^ (d - 1) - 1 :=
        sub_le_sub_right (pow_le_pow_right₀ h1u hclogL) 1
      have hpowR : (1 + u) ^ Nat.clog 2 (n - k) - 1 ≤ (1 + u) ^ (d - 1) - 1 :=
        sub_le_sub_right (pow_le_pow_right₀ h1u hclogR) 1
      let SL : ℝ := ∑ i : Fin k, xL i
      let SR : ℝ := ∑ j : Fin (n - k), xR j
      let AL : ℝ := ∑ i : Fin k, |xL i|
      let AR : ℝ := ∑ j : Fin (n - k), |xR j|
      have hAL_nn : 0 ≤ AL := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hAR_nn : 0 ≤ AR := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have ihL' : |SL - treeSum xL ηL| ≤ ((1 + u) ^ (d - 1) - 1) * AL :=
        ihL.trans (mul_le_mul_of_nonneg_right hpowL hAL_nn)
      have ihR' : |SR - treeSum xR ηR| ≤ ((1 + u) ^ (d - 1) - 1) * AR :=
        ihR.trans (mul_le_mul_of_nonneg_right hpowR hAR_nn)
      have hSL_le : |SL| ≤ AL := Finset.abs_sum_le_sum_abs _ _
      have hSR_le : |SR| ≤ AR := Finset.abs_sum_le_sum_abs _ _
      have hsum_x : ∑ i : Fin (m + 2), x i = SL + SR := sum_splitFin hk_le x
      have hsum_abs : ∑ i : Fin (m + 2), |x i| = AL + AR :=
        sum_splitFin hk_le (fun i ↦ |x i|)
      have h1e : |1 + e| ≤ 1 + u := by
        calc |1 + e| ≤ |1| + |e| := abs_add_le 1 e
          _ = 1 + |e| := by simp
          _ ≤ 1 + u := by linarith
      have hid : (SL + SR) - (treeSum xL ηL + treeSum xR ηR) * (1 + e) =
          ((SL - treeSum xL ηL) + (SR - treeSum xR ηR)) * (1 + e) - (SL + SR) * e := by ring
      have hstep : |(SL + SR) - (treeSum xL ηL + treeSum xR ηR) * (1 + e)| ≤
          (|SL - treeSum xL ηL| + |SR - treeSum xR ηR|) * |1 + e| + (|SL| + |SR|) * |e| := by
        rw [hid]
        calc |((SL - treeSum xL ηL) + (SR - treeSum xR ηR)) * (1 + e) - (SL + SR) * e|
            ≤ |((SL - treeSum xL ηL) + (SR - treeSum xR ηR)) * (1 + e)| + |(SL + SR) * e| :=
                abs_sub _ _
          _ = |(SL - treeSum xL ηL) + (SR - treeSum xR ηR)| * |1 + e| + |SL + SR| * |e| := by
                rw [abs_mul, abs_mul]
          _ ≤ (|SL - treeSum xL ηL| + |SR - treeSum xR ηR|) * |1 + e| + (|SL| + |SR|) * |e| := by
                gcongr
                · exact abs_add_le _ _
                · exact abs_add_le _ _
      have hpow_nn : 0 ≤ (1 + u) ^ (d - 1) - 1 := sub_nonneg.mpr (one_le_pow₀ h1u)
      have hterm1 : (|SL - treeSum xL ηL| + |SR - treeSum xR ηR|) * |1 + e| ≤
          ((1 + u) ^ (d - 1) - 1) * (AL + AR) * (1 + u) := by
        have hadd : |SL - treeSum xL ηL| + |SR - treeSum xR ηR| ≤
            ((1 + u) ^ (d - 1) - 1) * (AL + AR) := by linarith
        exact mul_le_mul hadd h1e (abs_nonneg _) (mul_nonneg hpow_nn (add_nonneg hAL_nn hAR_nn))
      have hterm2 : (|SL| + |SR|) * |e| ≤ (AL + AR) * u :=
        mul_le_mul (add_le_add hSL_le hSR_le) he (abs_nonneg e) (add_nonneg hAL_nn hAR_nn)
      have halg : ((1 + u) ^ (d - 1) - 1) * (AL + AR) * (1 + u) + (AL + AR) * u =
          ((1 + u) ^ d - 1) * (AL + AR) := by
        conv_rhs => rw [hd1, pow_succ']
        ring
      have htree_eq : treeSum x η = (treeSum xL ηL + treeSum xR ηR) * (1 + e) := by
        rw [treeSum]
      rw [hsum_x, hsum_abs, htree_eq]
      linarith

/-- Binary-tree pairwise floating-point inner product of `x, y : Fin n → ℝ`. -/
@[expose] noncomputable def treeDot {n : ℕ} (x y δ η : Fin n → ℝ) : ℝ :=
  treeSum (fun i ↦ x i * y i * (1 + δ i)) η

/-- Definitional expansion of `FloatingPoint.treeDot`. -/
theorem treeDot_def {n : ℕ} (x y δ η : Fin n → ℝ) :
    treeDot x y δ η = treeSum (fun i ↦ x i * y i * (1 + δ i)) η := rfl

/-- Binary-tree inner product of empty vectors is `0`. -/
@[simp, grind =] theorem treeDot_zero (x y δ η : Fin 0 → ℝ) : treeDot x y δ η = 0 := by
  simp [treeDot_def]

/-- With zero rounding perturbations, `treeDot x y 0 0` equals the exact inner product. -/
@[simp, grind =] theorem treeDot_zero_pert {n : ℕ} (x y : Fin n → ℝ) :
    treeDot x y 0 0 = ∑ i : Fin n, x i * y i := by
  rw [treeDot_def, treeSum_zero_pert]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Pairwise binary-tree inner product rounding error bound:
`|∑ i, x i * y i - treeDot x y δ η| ≤ gamma (Nat.clog 2 n + 1) u * ∑ i, |x i| * |y i|`. -/
theorem abs_dot_sub_treeDot_le_gamma {n : ℕ} (x y δ η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : ((Nat.clog 2 n + 1 : ℕ) : ℝ) * u < 1)
    (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i * y i - treeDot x y δ η| ≤
      gamma (Nat.clog 2 n + 1) u * ∑ i : Fin n, |x i| * |y i| := by
  rw [treeDot_def]
  set p : Fin n → ℝ := fun i ↦ x i * y i * (1 + δ i)
  have hsplit : ∑ i : Fin n, x i * y i - treeSum p η =
      (∑ i : Fin n, (x i * y i - p i)) + (∑ i : Fin n, p i - treeSum p η) := by
    rw [Finset.sum_sub_distrib]; ring
  have h1 : |∑ i : Fin n, (x i * y i - p i)| ≤ u * ∑ i : Fin n, |x i| * |y i| := by
    calc |∑ i : Fin n, (x i * y i - p i)|
        ≤ ∑ i : Fin n, |x i * y i - p i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, u * (|x i| * |y i|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hdiff : x i * y i - p i = -(x i * y i * δ i) := by simp [p]; ring
          rw [hdiff, abs_neg, abs_mul, abs_mul, mul_comm (|x i| * |y i|)]
          exact mul_le_mul_of_nonneg_right (hδ i) (by positivity)
      _ = u * ∑ i : Fin n, |x i| * |y i| := by rw [← Finset.mul_sum]
  have h2 := abs_sum_sub_treeSum_le_mul p η hu hη
  have hsum_p : ∑ i : Fin n, |p i| ≤ (1 + u) * ∑ i : Fin n, |x i| * |y i| := by
    calc ∑ i : Fin n, |p i|
        ≤ ∑ i : Fin n, (1 + u) * (|x i| * |y i|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1δ : |1 + δ i| ≤ 1 + u := by
            calc |1 + δ i| ≤ |1| + |δ i| := abs_add_le 1 (δ i)
              _ = 1 + |δ i| := by simp
              _ ≤ 1 + u := by linarith [hδ i]
          simp only [p, abs_mul]
          rw [mul_comm (|x i| * |y i|)]
          exact mul_le_mul_of_nonneg_right h1δ (by positivity)
      _ = (1 + u) * ∑ i : Fin n, |x i| * |y i| := by rw [← Finset.mul_sum]
  have hpow_nn : 0 ≤ (1 + u) ^ Nat.clog 2 n - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have h2' : |∑ i : Fin n, p i - treeSum p η| ≤
      ((1 + u) ^ Nat.clog 2 n - 1) * ((1 + u) * ∑ i : Fin n, |x i| * |y i|) :=
    h2.trans (mul_le_mul_of_nonneg_left hsum_p hpow_nn)
  have htri : |∑ i : Fin n, x i * y i - treeSum p η| ≤
      |∑ i : Fin n, (x i * y i - p i)| + |∑ i : Fin n, p i - treeSum p η| := by
    rw [hsplit]; exact abs_add_le _ _
  have hcomb : u * (∑ i : Fin n, |x i| * |y i|) +
      ((1 + u) ^ Nat.clog 2 n - 1) * ((1 + u) * ∑ i : Fin n, |x i| * |y i|) =
      ((1 + u) ^ (Nat.clog 2 n + 1) - 1) * ∑ i : Fin n, |x i| * |y i| := by
    rw [pow_succ]; ring
  have hgam := one_add_pow_sub_one_le_gamma hu hnu
  have hS_nn : 0 ≤ ∑ i : Fin n, |x i| * |y i| := Finset.sum_nonneg fun _ _ ↦ by positivity
  calc |∑ i : Fin n, x i * y i - treeSum p η|
      ≤ ((1 + u) ^ (Nat.clog 2 n + 1) - 1) * ∑ i : Fin n, |x i| * |y i| := by linarith
    _ ≤ gamma (Nat.clog 2 n + 1) u * ∑ i : Fin n, |x i| * |y i| :=
        mul_le_mul_of_nonneg_right hgam hS_nn

/-- Exact power-of-two specialization (`n = 2 ^ k`) of `abs_dot_sub_treeDot_le_gamma`:
`|∑ i, x i * y i - treeDot x y δ η| ≤ gamma (k + 1) u * ∑ i, |x i| * |y i|`. -/
theorem abs_dot_sub_treeDot_pow_two_le_gamma {k : ℕ} (x y δ η : Fin (2 ^ k) → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hku : ((k + 1 : ℕ) : ℝ) * u < 1)
    (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin (2 ^ k), x i * y i - treeDot x y δ η| ≤
      gamma (k + 1) u * ∑ i : Fin (2 ^ k), |x i| * |y i| := by
  have hclog : Nat.clog 2 (2 ^ k) = k := Nat.clog_pow 2 k (by norm_num)
  have h := abs_dot_sub_treeDot_le_gamma x y δ η hu (by simpa only [hclog] using hku) hδ hη
  simpa only [hclog] using h

end PairwiseTree

/-! ### Block-partitioned floating-point inner products -/

section BlockedInnerProduct

private def blockFinEquiv (M B : ℕ) (hB : 0 < B) : Fin M × Fin B ≃ Fin (M * B) where
  toFun p := ⟨p.1.val * B + p.2.val, by
    have h1 : p.1.val + 1 ≤ M := p.1.isLt
    have h2 : p.2.val < B := p.2.isLt
    nlinarith⟩
  invFun q :=
    (⟨q.val / B, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.isLt (mul_comm M B))⟩,
     ⟨q.val % B, Nat.mod_lt q.val hB⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [mul_comm p.1.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · simp [Nat.mod_eq_of_lt p.2.isLt]
  right_inv q := by
    ext
    exact Nat.div_add_mod' q.val B

private lemma sum_blockFin {M B : ℕ} (hB : 0 < B) (f : Fin (M * B) → ℝ) :
    ∑ q : Fin (M * B), f q =
      ∑ j : Fin M, ∑ i : Fin B, f ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩ := by
  rw [← Fintype.sum_equiv (blockFinEquiv M B hB)
    (fun p ↦ f (blockFinEquiv M B hB p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

/-- Block-partitioned floating-point inner product over `M` blocks of size `B`: each block
computes a sequential `flDot` of length `B` and the `M` block results are accumulated via
`flSum`. -/
@[expose] noncomputable def blockedDot (M B : ℕ) (x y δ : Fin (M * B) → ℝ)
    (ηB : Fin M → Fin B → ℝ) (ηM : Fin M → ℝ) : ℝ :=
  flSum
    (fun j : Fin M ↦
      flDot
        (fun i : Fin B ↦ x ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩)
        (fun i : Fin B ↦ y ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩)
        (fun i : Fin B ↦ δ ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩)
        (ηB j))
    ηM

/-- Definitional expansion of `FloatingPoint.blockedDot`. -/
theorem blockedDot_def (M B : ℕ) (x y δ : Fin (M * B) → ℝ)
    (ηB : Fin M → Fin B → ℝ) (ηM : Fin M → ℝ) :
    blockedDot M B x y δ ηB ηM =
      flSum
        (fun j : Fin M ↦
          flDot
            (fun i : Fin B ↦ x ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩)
            (fun i : Fin B ↦ y ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩)
            (fun i : Fin B ↦ δ ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩)
            (ηB j))
        ηM := rfl

/-- With zero rounding perturbations, `blockedDot M B x y 0 0 0` equals the exact inner product. -/
@[simp, grind =] theorem blockedDot_zero_pert (M B : ℕ) (x y : Fin (M * B) → ℝ) :
    blockedDot M B x y 0 0 0 = ∑ i : Fin (M * B), x i * y i := by
  cases B with
  | zero => simp [blockedDot_def]
  | succ B' =>
    rw [blockedDot_def]
    have hzero : (fun j : Fin M ↦ flDot
        (fun i : Fin (B' + 1) ↦ x ⟨j.val * (B' + 1) + i.val, by nlinarith [j.isLt, i.isLt]⟩)
        (fun i : Fin (B' + 1) ↦ y ⟨j.val * (B' + 1) + i.val, by nlinarith [j.isLt, i.isLt]⟩)
        (fun i : Fin (B' + 1) ↦ (0 : Fin (M * (B' + 1)) → ℝ)
          ⟨j.val * (B' + 1) + i.val, by nlinarith [j.isLt, i.isLt]⟩)
        ((0 : Fin M → Fin (B' + 1) → ℝ) j)) =
        fun j : Fin M ↦ ∑ i : Fin (B' + 1),
          x ⟨j.val * (B' + 1) + i.val, by nlinarith [j.isLt, i.isLt]⟩ *
          y ⟨j.val * (B' + 1) + i.val, by nlinarith [j.isLt, i.isLt]⟩ := by
      ext j
      exact flDot_zero_pert _ _
    rw [hzero, flSum_zero_pert]
    exact (sum_blockFin (Nat.succ_pos B') (fun q ↦ x q * y q)).symm

/-- Error bound for block-partitioned inner products (`1 ≤ M`, `1 ≤ B`):
`|∑ i, x i * y i - blockedDot M B x y δ ηB ηM| ≤ gamma (B + M - 1) u * ∑ i, |x i| * |y i|`. -/
theorem abs_dot_sub_blockedDot_le_gamma {M B : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B)
    (x y δ : Fin (M * B) → ℝ) (ηB : Fin M → Fin B → ℝ) (ηM : Fin M → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : ((B + M - 1 : ℕ) : ℝ) * u < 1)
    (hδ : ∀ i, |δ i| ≤ u) (hηB : ∀ j i, |ηB j i| ≤ u) (hηM : ∀ j, |ηM j| ≤ u) :
    |∑ i : Fin (M * B), x i * y i - blockedDot M B x y δ ηB ηM| ≤
      gamma (B + M - 1) u * ∑ i : Fin (M * B), |x i| * |y i| := by
  rw [blockedDot_def]
  set sExact : Fin M → ℝ := fun j ↦ ∑ i : Fin B,
    x ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩ *
    y ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩
  set sAbs : Fin M → ℝ := fun j ↦ ∑ i : Fin B,
    |x ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩| *
    |y ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩|
  set sHat : Fin M → ℝ := fun j ↦ flDot
    (fun i : Fin B ↦ x ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩)
    (fun i : Fin B ↦ y ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩)
    (fun i : Fin B ↦ δ ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩)
    (ηB j)
  have hsum_exact : ∑ q : Fin (M * B), x q * y q = ∑ j : Fin M, sExact j :=
    sum_blockFin hB (fun q ↦ x q * y q)
  have hsum_abs : ∑ q : Fin (M * B), |x q| * |y q| = ∑ j : Fin M, sAbs j :=
    sum_blockFin hB (fun q ↦ |x q| * |y q|)
  have hblock : ∀ j : Fin M, |sExact j - sHat j| ≤ ((1 + u) ^ B - 1) * sAbs j := fun j ↦
    abs_dot_sub_flDot_le_mul _ _ _ _ hu
      (fun i ↦ hδ ⟨j.val * B + i.val, by nlinarith [j.isLt, i.isLt]⟩) (hηB j)
  have h1 : |∑ j : Fin M, (sExact j - sHat j)| ≤
      ((1 + u) ^ B - 1) * ∑ j : Fin M, sAbs j := by
    calc |∑ j : Fin M, (sExact j - sHat j)|
        ≤ ∑ j : Fin M, |sExact j - sHat j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, ((1 + u) ^ B - 1) * sAbs j :=
          Finset.sum_le_sum fun j _ ↦ hblock j
      _ = ((1 + u) ^ B - 1) * ∑ j : Fin M, sAbs j := by rw [← Finset.mul_sum]
  have h2 := abs_sum_sub_flSum_le_mul sHat ηM hu hηM
  have hsum_hat : ∑ j : Fin M, |sHat j| ≤ (1 + u) ^ B * ∑ j : Fin M, sAbs j := by
    calc ∑ j : Fin M, |sHat j|
        ≤ ∑ j : Fin M, (1 + u) ^ B * sAbs j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have htri : |sHat j| - |sExact j| ≤ |sExact j - sHat j| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          have hs_le : |sExact j| ≤ sAbs j := by
            calc |sExact j|
                ≤ ∑ i : Fin B, |x ⟨j.val * B + i.val, _⟩ * y ⟨j.val * B + i.val, _⟩| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = sAbs j := by
                  refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
          have hpow_ge : 1 ≤ (1 + u) ^ B := one_le_pow₀ (by linarith)
          linarith [hblock j]
      _ = (1 + u) ^ B * ∑ j : Fin M, sAbs j := by rw [← Finset.mul_sum]
  have hpowM_nn : 0 ≤ (1 + u) ^ (M - 1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have h2' : |∑ j : Fin M, sHat j - flSum sHat ηM| ≤
      ((1 + u) ^ (M - 1) - 1) * ((1 + u) ^ B * ∑ j : Fin M, sAbs j) :=
    h2.trans (mul_le_mul_of_nonneg_left hsum_hat hpowM_nn)
  have hsplit : ∑ j : Fin M, sExact j - flSum sHat ηM =
      (∑ j : Fin M, (sExact j - sHat j)) + (∑ j : Fin M, sHat j - flSum sHat ηM) := by
    rw [Finset.sum_sub_distrib]; ring
  have htri : |∑ j : Fin M, sExact j - flSum sHat ηM| ≤
      |∑ j : Fin M, (sExact j - sHat j)| + |∑ j : Fin M, sHat j - flSum sHat ηM| := by
    rw [hsplit]; exact abs_add_le _ _
  have hexp : M - 1 + B = B + M - 1 := by omega
  have hcomb : ((1 + u) ^ B - 1) * (∑ j : Fin M, sAbs j) +
      ((1 + u) ^ (M - 1) - 1) * ((1 + u) ^ B * ∑ j : Fin M, sAbs j) =
      ((1 + u) ^ (B + M - 1) - 1) * ∑ j : Fin M, sAbs j := by
    rw [← hexp, pow_add]
    ring
  have hgam := one_add_pow_sub_one_le_gamma hu hnu
  have hS_nn : 0 ≤ ∑ j : Fin M, sAbs j := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hsum_exact, hsum_abs]
  calc |∑ j : Fin M, sExact j - flSum sHat ηM|
      ≤ ((1 + u) ^ (B + M - 1) - 1) * ∑ j : Fin M, sAbs j := by linarith
    _ ≤ gamma (B + M - 1) u * ∑ j : Fin M, sAbs j :=
        mul_le_mul_of_nonneg_right hgam hS_nn

/-- Blocking never worsens the Higham error factor: for `1 ≤ M` and `1 ≤ B` with `M * B * u < 1`,
`gamma (B + M - 1) u ≤ gamma (M * B) u`. -/
theorem gamma_blocked_le {M B : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B) {u : ℝ}
    (hu : 0 ≤ u) (hmbu : ((M * B : ℕ) : ℝ) * u < 1) :
    gamma (B + M - 1) u ≤ gamma (M * B) u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  have hle : b + 1 + (m + 1) - 1 ≤ (m + 1) * (b + 1) := by
    have hmul : (m + 1) * (b + 1) = m * b + m + b + 1 := by ring
    omega
  exact gamma_mono_left hle hu hmbu

end BlockedInnerProduct

/-! ### IEEE-754 binary16 (half) and binary32 (single) parameters -/

section IEEEHalfSingle

/-- IEEE-754 binary16 (half-precision) significand precision (`p = 11`: 10 explicit + 1
implicit). -/
@[expose] def binary16Precision : ℕ := 11

/-- IEEE-754 binary16 unit roundoff `u = 2 ^ (-11)`. -/
@[expose] noncomputable def binary16UnitRoundoff : ℝ := unitRoundoff binary16Precision

/-- IEEE-754 binary16 machine epsilon `ε_mach = 2 ^ (-10)`. -/
@[expose] noncomputable def binary16MachineEps : ℝ := machineEps binary16Precision

/-- IEEE-754 binary32 (single-precision) significand precision (`p = 24`: 23 explicit + 1
implicit). -/
@[expose] def binary32Precision : ℕ := 24

/-- IEEE-754 binary32 unit roundoff `u = 2 ^ (-24)`. -/
@[expose] noncomputable def binary32UnitRoundoff : ℝ := unitRoundoff binary32Precision

/-- IEEE-754 binary32 machine epsilon `ε_mach = 2 ^ (-23)`. -/
@[expose] noncomputable def binary32MachineEps : ℝ := machineEps binary32Precision

/-- Exact rational value `binary16MachineEps = 1 / 1024`. -/
theorem binary16MachineEps_eq : binary16MachineEps = 1 / 1024 := by
  rw [binary16MachineEps, machineEps_def, binary16Precision]
  norm_num

/-- Exact rational value `binary16UnitRoundoff = 1 / 2048`. -/
theorem binary16UnitRoundoff_eq : binary16UnitRoundoff = 1 / 2048 := by
  rw [binary16UnitRoundoff, unitRoundoff_def, binary16Precision]
  norm_num

/-- Exact rational value `binary32MachineEps = 1 / 8388608`. -/
theorem binary32MachineEps_eq : binary32MachineEps = 1 / 8388608 := by
  rw [binary32MachineEps, machineEps_def, binary32Precision]
  norm_num

/-- Exact rational value `binary32UnitRoundoff = 1 / 16777216`. -/
theorem binary32UnitRoundoff_eq : binary32UnitRoundoff = 1 / 16777216 := by
  rw [binary32UnitRoundoff, unitRoundoff_def, binary32Precision]
  norm_num

/-- Decimal enclosure for IEEE-754 binary16 machine epsilon (`≈ 9.77 × 10⁻⁴`). -/
theorem abs_binary16MachineEps_sub_le :
    |binary16MachineEps - 9.77e-4| ≤ 1e-6 := by
  rw [binary16MachineEps_eq]
  norm_num

/-- Decimal enclosure for IEEE-754 binary32 machine epsilon (`≈ 1.19 × 10⁻⁷`). -/
theorem abs_binary32MachineEps_sub_le :
    |binary32MachineEps - 1.19e-7| ≤ 1e-9 := by
  rw [binary32MachineEps_eq]
  norm_num

end IEEEHalfSingle

end FloatingPoint
