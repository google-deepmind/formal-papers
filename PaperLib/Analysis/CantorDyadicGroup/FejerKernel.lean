module

public import PaperLib.Analysis.CantorDyadicGroup.Walsh

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rademacher Functions, Dirichlet Kernels, and Fejér Kernels on the Cantor Dyadic Group

This file develops the Rademacher system, the Paley–Walsh Dirichlet kernels, and the
Walsh–Fejér kernels on the Cantor dyadic group `CantorDyadicGroup` (`∏_{n ∈ ℕ} (ℤ / 2ℤ)`),
establishing Fine's nonnegativity theorem for dyadic-order Fejér kernels and Yano's uniform `L¹`
bound.

## Main declarations

* `CantorDyadicGroup.rademacher`: the `k`-th Rademacher function `walsh (2 ^ k)`, with
  character, sign, coset-constancy, continuity, measurability, and integrability properties.
* `CantorDyadicGroup.dirichletKernel`: the `n`-th Paley–Walsh Dirichlet kernel
  `∑ k ∈ Finset.range n, walsh k`, with Paley's localization formula `dirichletKernel_two_pow`,
  dyadic splitting `dirichletKernel_two_pow_add`, Haar integral `integral_dirichletKernel`, and
  uniform bound `abs_dirichletKernel_le`.
* `CantorDyadicGroup.fejerKernel`: the `n`-th Walsh–Fejér kernel
  `(n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, dirichletKernel k`, with Fine's nonnegativity theorem
  `fejerKernel_two_pow_nonneg`, `integral_abs_fejerKernel_two_pow`, and Yano's uniform bound
  `integral_abs_fejerKernel_le_two`.

## References

* István Blahota, *Approximation by a special de la Vall\'ee Poussin type matrix transform mean
  of Walsh-Fourier series*, arXiv:2304.06003 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace CantorDyadicGroup

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

/-! ### 1. Rademacher Functions -/

/-- The `k`-th Rademacher function `r_k(x) = walsh (2 ^ k) x = (-1) ^ (x k).val` on
`CantorDyadicGroup`. -/
def rademacher (k : ℕ) (x : CantorDyadicGroup) : ℝ :=
  walsh (2 ^ k) x

theorem rademacher_def (k : ℕ) (x : CantorDyadicGroup) :
    rademacher k x = walsh (2 ^ k) x := rfl

@[grind =]
theorem rademacher_eq_neg_one_pow (k : ℕ) (x : CantorDyadicGroup) :
    rademacher k x = (-1 : ℝ) ^ (x k).val :=
  walsh_two_pow k x

@[simp, grind =]
theorem rademacher_zero_apply (k : ℕ) : rademacher k 0 = 1 := by
  simp [rademacher_eq_neg_one_pow]

/-- Every Rademacher function `rademacher k` is a multiplicative character on
`CantorDyadicGroup`. -/
theorem rademacher_add (k : ℕ) (x y : CantorDyadicGroup) :
    rademacher k (x + y) = rademacher k x * rademacher k y :=
  walsh_add (2 ^ k) x y

@[simp, grind =]
theorem rademacher_mul_self (k : ℕ) (x : CantorDyadicGroup) :
    rademacher k x * rademacher k x = 1 :=
  walsh_mul_self (2 ^ k) x

@[simp, grind =]
theorem rademacher_sq (k : ℕ) (x : CantorDyadicGroup) :
    rademacher k x ^ 2 = 1 :=
  walsh_sq (2 ^ k) x

/-- Every value `rademacher k x` equals either `1` or `-1`. -/
theorem rademacher_eq_one_or_neg_one (k : ℕ) (x : CantorDyadicGroup) :
    rademacher k x = 1 ∨ rademacher k x = -1 :=
  walsh_eq_one_or_neg_one (2 ^ k) x

@[simp, grind =]
theorem abs_rademacher (k : ℕ) (x : CantorDyadicGroup) :
    |rademacher k x| = 1 :=
  abs_walsh (2 ^ k) x

/-- For `k < n`, the `k`-th Rademacher function is constant on cosets of `dyadicSubgroup n`. -/
theorem isCosetConst_rademacher {k n : ℕ} (hkn : k < n) :
    IsCosetConst n (rademacher k) :=
  isCosetConst_walsh (Nat.pow_lt_pow_right (by decide) hkn)

/-- Every Rademacher function `rademacher k` is continuous. -/
@[fun_prop]
theorem continuous_rademacher (k : ℕ) : Continuous (rademacher k) :=
  continuous_walsh (2 ^ k)

/-- Every Rademacher function `rademacher k` is Borel measurable. -/
@[fun_prop]
theorem measurable_rademacher (k : ℕ) : Measurable (rademacher k) :=
  measurable_walsh (2 ^ k)

/-- Every Rademacher function `rademacher k` is integrable with respect to any finite Borel
measure `μ` on `CantorDyadicGroup`. -/
theorem integrable_rademacher (k : ℕ) {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] :
    Integrable (rademacher k) μ :=
  integrable_walsh (2 ^ k)

/-- Every Rademacher function has zero Haar expectation. -/
theorem integral_rademacher (k : ℕ) : ∫ x, rademacher k x ∂haar = 0 := by
  have hne : (2 : ℕ) ^ k ≠ 0 := by positivity
  simp_rw [rademacher_def]
  rw [integral_walsh, ite_eq_right_iff]
  exact fun h ↦ absurd h hne

/-! ### 2. Paley–Walsh Dirichlet Kernels -/

/-- The `n`-th Paley–Walsh Dirichlet kernel `D_n(x) = ∑_{k < n} walsh k x` on
`CantorDyadicGroup`. -/
def dirichletKernel (n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  ∑ k ∈ Finset.range n, walsh k x

theorem dirichletKernel_def (n : ℕ) (x : CantorDyadicGroup) :
    dirichletKernel n x = ∑ k ∈ Finset.range n, walsh k x := rfl

@[simp]
theorem dirichletKernel_zero (x : CantorDyadicGroup) : dirichletKernel 0 x = 0 := by
  simp [dirichletKernel_def]

@[simp]
theorem dirichletKernel_one (x : CantorDyadicGroup) : dirichletKernel 1 x = 1 := by
  simp [dirichletKernel_def]

/-- Successor recurrence for the Paley–Walsh Dirichlet kernel. -/
theorem dirichletKernel_succ (n : ℕ) (x : CantorDyadicGroup) :
    dirichletKernel (n + 1) x = dirichletKernel n x + walsh n x := by
  simp [dirichletKernel_def, Finset.sum_range_succ]

/-- Paley's localization formula: `dirichletKernel (2 ^ n) x` equals `2 ^ n` on
`dyadicSubgroup n` and `0` elsewhere. -/
theorem dirichletKernel_two_pow (n : ℕ) (x : CantorDyadicGroup) :
    dirichletKernel (2 ^ n) x = if x ∈ dyadicSubgroup n then (2 : ℝ) ^ n else 0 :=
  sum_range_two_pow_walsh n x

private theorem walsh_two_pow_add_eq_rademacher_mul {n k : ℕ} (hk : k < 2 ^ n)
    (x : CantorDyadicGroup) :
    walsh (2 ^ n + k) x = rademacher n x * walsh k x := by
  have hlt : 2 ^ n + k < 2 ^ (n + 1) := by
    have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega
  rw [walsh_eq_neg_one_pow_sum_of_lt_two_pow hlt x,
    walsh_eq_neg_one_pow_sum_of_lt_two_pow hk x, Finset.sum_range_succ]
  have hlow : ∑ i ∈ Finset.range n, (((2 ^ n + k) / 2 ^ i) % 2) * (x i).val =
      ∑ i ∈ Finset.range n, ((k / 2 ^ i) % 2) * (x i).val := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hpow : 2 ^ n = (2 * 2 ^ (n - 1 - i)) * 2 ^ i := by
      rw [mul_assoc, ← pow_add, ← pow_succ']
      congr 1
      omega
    rw [add_comm (2 ^ n) k, hpow, Nat.add_mul_div_right _ _ (by positivity)]
    congr 1
    omega
  have htop : ((2 ^ n + k) / 2 ^ n) % 2 = 1 := by
    have hdiv : (2 ^ n + k) / 2 ^ n = 1 := by
      have h1 : 2 ^ n + k = k + 1 * 2 ^ n := by ring
      rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hk, zero_add]
    rw [hdiv]
  rw [hlow, htop, one_mul, pow_add, mul_comm, rademacher_eq_neg_one_pow]

/-- Dyadic splitting identity: for `j < 2 ^ n`,
`dirichletKernel (2 ^ n + j) x = dirichletKernel (2 ^ n) x + rademacher n x * dirichletKernel j x`.
-/
theorem dirichletKernel_two_pow_add {n j : ℕ} (hj : j < 2 ^ n) (x : CantorDyadicGroup) :
    dirichletKernel (2 ^ n + j) x =
      dirichletKernel (2 ^ n) x + rademacher n x * dirichletKernel j x := by
  simp only [dirichletKernel_def, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact walsh_two_pow_add_eq_rademacher_mul ((Finset.mem_range.mp hk).trans hj) x

/-- The Haar expectation of `dirichletKernel n` is `0` for `n = 0` and `1` for `n ≠ 0`. -/
theorem integral_dirichletKernel (n : ℕ) :
    ∫ x, dirichletKernel n x ∂haar = if n = 0 then 0 else 1 := by
  simp only [dirichletKernel_def]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_walsh _]
  simp_rw [integral_walsh]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp [hn0, Finset.sum_ite_eq', Nat.pos_of_ne_zero hn0]

/-- Pointwise bound `|dirichletKernel n x| ≤ n`. -/
theorem abs_dirichletKernel_le (n : ℕ) (x : CantorDyadicGroup) :
    |dirichletKernel n x| ≤ n := by
  calc
    |dirichletKernel n x| ≤ ∑ k ∈ Finset.range n, |walsh k x| := Finset.abs_sum_le_sum_abs _ _
    _ = n := by simp

/-- For `n ≤ 2 ^ m`, `dirichletKernel n` is constant on cosets of `dyadicSubgroup m`. -/
theorem isCosetConst_dirichletKernel {n m : ℕ} (hnm : n ≤ 2 ^ m) :
    IsCosetConst m (dirichletKernel n) :=
  IsCosetConst.finset_sum (Finset.range n) fun _ hk ↦
    isCosetConst_walsh ((Finset.mem_range.mp hk).trans_le hnm)

/-- Every Paley–Walsh Dirichlet kernel `dirichletKernel n` is continuous. -/
@[fun_prop]
theorem continuous_dirichletKernel (n : ℕ) : Continuous (dirichletKernel n) :=
  (isCosetConst_dirichletKernel (Nat.lt_pow_succ_log_self (by decide) n).le).continuous

/-- Every Paley–Walsh Dirichlet kernel `dirichletKernel n` is Borel measurable. -/
@[fun_prop]
theorem measurable_dirichletKernel (n : ℕ) : Measurable (dirichletKernel n) :=
  (continuous_dirichletKernel n).measurable

/-- Every Paley–Walsh Dirichlet kernel `dirichletKernel n` is integrable with respect to any
finite Borel measure `μ` on `CantorDyadicGroup`. -/
theorem integrable_dirichletKernel (n : ℕ) {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] :
    Integrable (dirichletKernel n) μ :=
  integrable_finsetSum (Finset.range n) fun _ _ ↦ integrable_walsh _

/-! ### 3. Walsh–Fejér Kernels, Fine Nonnegativity, and Yano's Lemma
-/

private def fejerSum (n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, dirichletKernel k x

private theorem fejerSum_zero (x : CantorDyadicGroup) : fejerSum 0 x = 0 := by
  simp [fejerSum]

private theorem fejerSum_one (x : CantorDyadicGroup) : fejerSum 1 x = 1 := by
  simp [fejerSum]

private theorem fejerSum_succ (n : ℕ) (x : CantorDyadicGroup) :
    fejerSum (n + 1) x = fejerSum n x + dirichletKernel (n + 1) x := by
  simp only [fejerSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- The `n`-th Walsh–Fejér kernel `K_n(x) = n⁻¹ ∑_{k=1}^n D_k(x)` on `CantorDyadicGroup`
(with `K_0 ≡ 0`). -/
noncomputable def fejerKernel (n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, dirichletKernel k x

theorem fejerKernel_def (n : ℕ) (x : CantorDyadicGroup) :
    fejerKernel n x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, dirichletKernel k x := rfl

private theorem fejerKernel_eq_inv_mul_fejerSum (n : ℕ) (x : CantorDyadicGroup) :
    fejerKernel n x = (n : ℝ)⁻¹ * fejerSum n x := rfl

@[simp]
theorem fejerKernel_zero (x : CantorDyadicGroup) : fejerKernel 0 x = 0 := by
  simp [fejerKernel_def]

@[simp]
theorem fejerKernel_one (x : CantorDyadicGroup) : fejerKernel 1 x = 1 := by
  simp [fejerKernel_def]

/-- Expression of `fejerKernel n x` as a `Finset.range n` average of shifted Dirichlet kernels. -/
theorem fejerKernel_eq_sum_range (n : ℕ) (x : CantorDyadicGroup) :
    fejerKernel n x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel (k + 1) x := by
  rw [fejerKernel_def]
  congr 1
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_range_succ, ih]

/-- The Haar expectation of `fejerKernel n` is `0` for `n = 0` and `1` for `n ≠ 0`. -/
theorem integral_fejerKernel (n : ℕ) :
    ∫ x, fejerKernel n x ∂haar = if n = 0 then 0 else 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp only [fejerKernel_def, hn0, ↓reduceIte]
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ integrable_dirichletKernel _]
    have hsum : ∑ k ∈ Finset.Icc 1 n, ∫ x, dirichletKernel k x ∂haar = (n : ℝ) := by
      have hterm : ∀ k ∈ Finset.Icc 1 n, ∫ x, dirichletKernel k x ∂haar = 1 := by
        intro k hk
        have hk0 : k ≠ 0 := by
          have := (Finset.mem_Icc.mp hk).1
          omega
        simp [integral_dirichletKernel, hk0]
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0)]

/-- For `n ≤ 2 ^ m`, `fejerKernel n` is constant on cosets of `dyadicSubgroup m`. -/
theorem isCosetConst_fejerKernel {n m : ℕ} (hnm : n ≤ 2 ^ m) :
    IsCosetConst m (fejerKernel n) := by
  have hsum : IsCosetConst m (fun x ↦ ∑ k ∈ Finset.Icc 1 n, dirichletKernel k x) :=
    IsCosetConst.finset_sum (Finset.Icc 1 n) fun k hk ↦
      isCosetConst_dirichletKernel ((Finset.mem_Icc.mp hk).2.trans hnm)
  exact hsum.smul ((n : ℝ)⁻¹)

/-- Every Walsh–Fejér kernel `fejerKernel n` is continuous. -/
@[fun_prop]
theorem continuous_fejerKernel (n : ℕ) : Continuous (fejerKernel n) :=
  (isCosetConst_fejerKernel (Nat.lt_pow_succ_log_self (by decide) n).le).continuous

/-- Every Walsh–Fejér kernel `fejerKernel n` is Borel measurable. -/
@[fun_prop]
theorem measurable_fejerKernel (n : ℕ) : Measurable (fejerKernel n) :=
  (continuous_fejerKernel n).measurable

/-- Every Walsh–Fejér kernel `fejerKernel n` is integrable with respect to any finite Borel
measure `μ` on `CantorDyadicGroup`. -/
theorem integrable_fejerKernel (n : ℕ) {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] :
    Integrable (fejerKernel n) μ :=
  (isCosetConst_fejerKernel (Nat.lt_pow_succ_log_self (by decide) n).le).integrable

private theorem fejerSum_two_pow_add {m j : ℕ} (hj : j < 2 ^ m) (x : CantorDyadicGroup) :
    fejerSum (2 ^ m + j) x =
      fejerSum (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x +
        rademacher m x * fejerSum j x := by
  induction j with
  | zero => simp [fejerSum_zero]
  | succ i ih =>
    have hi : i < 2 ^ m := Nat.lt_of_succ_lt hj
    have hsucc : 2 ^ m + (i + 1) = (2 ^ m + i) + 1 := by ring
    rw [hsucc, fejerSum_succ, ih hi, fejerSum_succ i, ← hsucc, dirichletKernel_two_pow_add hj]
    push_cast
    ring

private theorem dirichletKernel_two_pow_succ (m : ℕ) (x : CantorDyadicGroup) :
    dirichletKernel (2 ^ (m + 1)) x = (1 + rademacher m x) * dirichletKernel (2 ^ m) x := by
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  rw [dirichletKernel_two_pow, dirichletKernel_two_pow]
  by_cases hxm : x ∈ dyadicSubgroup m
  · simp only [hxm, ↓reduceIte]
    rcases zmod2_cases (x m) with hx0 | hx1
    · have hmem : x ∈ dyadicSubgroup (m + 1) := by
        rw [mem_dyadicSubgroup_iff] at hxm ⊢
        intro i hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · exact hx0
        · exact hxm i hlt
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      simp [rademacher_eq_neg_one_pow, hmem, hx0, hv0, pow_add]
      ring
    · have hnot : x ∉ dyadicSubgroup (m + 1) := fun h ↦ by
        have h0 := mem_dyadicSubgroup_iff.mp h m (Nat.lt_succ_self m)
        exact (by decide : (1 : ZMod 2) ≠ 0) (hx1 ▸ h0)
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      simp [rademacher_eq_neg_one_pow, hnot, hx1, hv1]
  · have hnot : x ∉ dyadicSubgroup (m + 1) := fun h ↦
      hxm (dyadicSubgroup_antitone (Nat.le_succ m) h)
    simp [hxm, hnot]

private theorem fejerSum_two_pow_succ (m : ℕ) (x : CantorDyadicGroup) :
    fejerSum (2 ^ (m + 1)) x =
      (1 + rademacher m x) * fejerSum (2 ^ m) x + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) x := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsplit : 2 ^ (m + 1) = (2 ^ m + (2 ^ m - 1)) + 1 := by
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  have hprev : fejerSum (2 ^ m) x = fejerSum (2 ^ m - 1) x + dirichletKernel (2 ^ m) x := by
    conv_lhs => rw [show 2 ^ m = (2 ^ m - 1) + 1 by omega, fejerSum_succ,
      show (2 ^ m - 1) + 1 = 2 ^ m by omega]
  rw [hsplit, fejerSum_succ, fejerSum_two_pow_add (by omega), ← hsplit,
    dirichletKernel_two_pow_succ]
  have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast]
  linear_combination -(rademacher m x * hprev)

private theorem fejerSum_two_pow_nonneg (m : ℕ) (x : CantorDyadicGroup) :
    0 ≤ fejerSum (2 ^ m) x := by
  induction m with
  | zero => simp [fejerSum_one]
  | succ m ih =>
    rw [fejerSum_two_pow_succ]
    have hr : 0 ≤ 1 + rademacher m x := by
      rcases rademacher_eq_one_or_neg_one m x with h | h <;> linarith
    have hd : 0 ≤ dirichletKernel (2 ^ m) x := by
      rw [dirichletKernel_two_pow]
      split_ifs <;> positivity
    exact add_nonneg (mul_nonneg hr ih) (mul_nonneg (by positivity) hd)

/-- Fine's theorem (1949): every dyadic-order Walsh–Fejér kernel `fejerKernel (2 ^ m)` is
pointwise nonnegative on `CantorDyadicGroup`. -/
theorem fejerKernel_two_pow_nonneg (m : ℕ) (x : CantorDyadicGroup) :
    0 ≤ fejerKernel (2 ^ m) x :=
  mul_nonneg (by positivity) (fejerSum_two_pow_nonneg m x)

/-- Every dyadic-order Walsh–Fejér kernel `fejerKernel (2 ^ m)` has unit `L¹(haar)` norm. -/
theorem integral_abs_fejerKernel_two_pow (m : ℕ) :
    ∫ x, |fejerKernel (2 ^ m) x| ∂haar = 1 := by
  have habs : (fun x ↦ |fejerKernel (2 ^ m) x|) = fejerKernel (2 ^ m) :=
    funext fun x ↦ abs_of_nonneg (fejerKernel_two_pow_nonneg m x)
  have hne : (2 : ℕ) ^ m ≠ 0 := by positivity
  rw [habs, integral_fejerKernel, ite_eq_right_iff]
  exact fun h ↦ absurd h hne

private theorem integral_fejerSum_two_pow (m : ℕ) :
    ∫ x, fejerSum (2 ^ m) x ∂haar = (2 : ℝ) ^ m := by
  have h1 := integral_fejerKernel (2 ^ m)
  have hne : (2 : ℕ) ^ m ≠ 0 := by positivity
  simp only [fejerKernel_eq_inv_mul_fejerSum, hne, ↓reduceIte, integral_const_mul,
    Nat.cast_pow, Nat.cast_ofNat] at h1
  have hpos : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  calc
    ∫ x, fejerSum (2 ^ m) x ∂haar
      = (2 : ℝ) ^ m * (((2 : ℝ) ^ m)⁻¹ * ∫ x, fejerSum (2 ^ m) x ∂haar) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
    _ = (2 : ℝ) ^ m := by rw [h1, mul_one]

private theorem integrable_fejerSum (n : ℕ) : Integrable (fejerSum n) haar :=
  integrable_finsetSum _ fun _ _ ↦ integrable_dirichletKernel _

private theorem integral_abs_fejerSum_le_two_mul (n : ℕ) :
    ∫ x, |fejerSum n x| ∂haar ≤ 2 * (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [fejerSum_zero]
    · let m := Nat.log 2 n
      have hm_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
      have hm_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) n
      let j := n - 2 ^ m
      have hj_lt : j < 2 ^ m := by
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      have hn_eq : n = 2 ^ m + j := (Nat.add_sub_of_le hm_le).symm
      rw [hn_eq]
      have hpoint : ∀ x, |fejerSum (2 ^ m + j) x| ≤
          fejerSum (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x + |fejerSum j x| := by
        intro x
        rw [fejerSum_two_pow_add hj_lt]
        have hf_nn := fejerSum_two_pow_nonneg m x
        have hd_nn : 0 ≤ (j : ℝ) * dirichletKernel (2 ^ m) x := by
          rw [dirichletKernel_two_pow]
          split_ifs <;> positivity
        calc
          |fejerSum (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x +
              rademacher m x * fejerSum j x|
            ≤ |fejerSum (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x| +
                |rademacher m x * fejerSum j x| := abs_add_le _ _
          _ = fejerSum (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x + |fejerSum j x| := by
              rw [abs_of_nonneg (add_nonneg hf_nn hd_nn), abs_mul, abs_rademacher, one_mul]
      have hint_le : ∫ x, |fejerSum (2 ^ m + j) x| ∂haar ≤
          ∫ x, (fejerSum (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x +
            |fejerSum j x|) ∂haar :=
        integral_mono (integrable_fejerSum _).abs
          (((integrable_fejerSum _).add ((integrable_dirichletKernel _).const_mul _)).add
            (integrable_fejerSum _).abs) hpoint
      rw [integral_add
        (f := fun x ↦ fejerSum (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x)
        (g := fun x ↦ |fejerSum j x|)
        ((integrable_fejerSum _).add ((integrable_dirichletKernel _).const_mul _))
        (integrable_fejerSum _).abs,
        integral_add (f := fejerSum (2 ^ m))
          (g := fun x ↦ (j : ℝ) * dirichletKernel (2 ^ m) x)
          (integrable_fejerSum _) ((integrable_dirichletKernel _).const_mul _),
        integral_const_mul, integral_fejerSum_two_pow, integral_dirichletKernel] at hint_le
      have hne : (2 : ℕ) ^ m ≠ 0 := by positivity
      simp only [hne, ↓reduceIte, mul_one] at hint_le
      have hj_lt_n : j < n := by omega
      have ih_j := ih j hj_lt_n
      have hj_real : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj_lt.le
      push_cast
      linarith

/-- Yano's Lemma (1951): the `L¹(haar)` norms of the Walsh–Fejér kernels are uniformly bounded
by `2`. -/
theorem integral_abs_fejerKernel_le_two (n : ℕ) :
    ∫ x, |fejerKernel n x| ∂haar ≤ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have habs : (fun x ↦ |fejerKernel n x|) = fun x ↦ (n : ℝ)⁻¹ * |fejerSum n x| :=
      funext fun x ↦ by
        rw [fejerKernel_eq_inv_mul_fejerSum, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    rw [habs, integral_const_mul]
    calc
      (n : ℝ)⁻¹ * ∫ x, |fejerSum n x| ∂haar ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (integral_abs_fejerSum_le_two_mul n) (inv_nonneg.mpr hpos.le)
      _ = 2 := by field_simp


end CantorDyadicGroup
