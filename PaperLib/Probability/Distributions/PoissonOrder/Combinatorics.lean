module

public import PaperLib.Probability.Distributions.PoissonOrder.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Poisson Distributions of Order $k$: Kostadinova–Minkova Formula and Closed Forms

Develops the Kostadinova–Minkova alternating binomial formula and block specializations for the
scaled probability mass polynomials `poissonOrderPoly k n` and singleton masses
`(poissonOrderMeasure k r).real {n}` of the Poisson distribution of order $k$, together with
the closed-form single sum for order $k = 2$.

## Main declarations

- **Kostadinova–Minkova formula and block specializations**:
  `ProbabilityTheory.poissonOrderPoly_eq_kostadinovaMinkova`,
  `ProbabilityTheory.poissonOrderMeasure_real_singleton_eq_kostadinovaMinkova`,
  `ProbabilityTheory.poissonOrderPoly_eq_kostadinovaMinkova_block`,
  `ProbabilityTheory.poissonOrderPoly_eq_sum_of_le`,
  `ProbabilityTheory.poissonOrderMeasure_real_singleton_eq_sum_of_le`,
  `ProbabilityTheory.poissonOrderPoly_eq_sum_block_two`.
- **Order-two closed form**:
  `ProbabilityTheory.poissonOrderPoly_two_eq_sum`,
  `ProbabilityTheory.poissonOrderMeasure_two_real_singleton_eq_sum`.

## References

* S. R. Mane, *Convexity and monotonicity of the probability mass function of the Poisson
  distribution of order $k$*, arXiv:2310.05671 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Nat NNReal

namespace ProbabilityTheory

/-! ### Private formal power-series helpers -/

private noncomputable def poissonOrderSeries (k : ℕ) (r : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (poissonOrderPoly k n).eval r

private lemma coeff_poissonOrderSeries (k : ℕ) (r : ℝ) (n : ℕ) :
    PowerSeries.coeff n (poissonOrderSeries k r) = (poissonOrderPoly k n).eval r :=
  PowerSeries.coeff_mk n _

private lemma constantCoeff_poissonOrderSeries (k : ℕ) (r : ℝ) :
    PowerSeries.constantCoeff (poissonOrderSeries k r) = 1 := by
  rw [poissonOrderSeries, PowerSeries.constantCoeff_mk, poissonOrderPoly_zero, Polynomial.eval_one]

private lemma derivative_subst_exp {v : PowerSeries ℝ}
    (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.derivative ((PowerSeries.exp ℝ).subst v) =
      (PowerSeries.exp ℝ).subst v * PowerSeries.derivative v := by
  rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hv),
    PowerSeries.derivative_exp]

private lemma constantCoeff_subst_exp {v : PowerSeries ℝ}
    (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst v) = 1 := by
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hv,
    PowerSeries.constantCoeff_exp, map_one]

private lemma mul_subst_exp_neg_eq_one {g u : PowerSeries ℝ}
    (hu : PowerSeries.constantCoeff u = 0)
    (hd : PowerSeries.derivative g = g * PowerSeries.derivative u)
    (hc : PowerSeries.constantCoeff g = 1) :
    g * (PowerSeries.exp ℝ).subst (-u) = 1 := by
  have hneg : PowerSeries.constantCoeff (-u) = 0 := by simp [hu]
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, hd, derivative_subst_exp hneg, Derivation.map_neg, smul_eq_mul,
      smul_eq_mul, PowerSeries.derivative_one]
    ring
  · simp [hc, constantCoeff_subst_exp hneg]

private lemma eq_subst_exp_of_derivative_eq {f u : PowerSeries ℝ}
    (hu : PowerSeries.constantCoeff u = 0)
    (hd : PowerSeries.derivative f = f * PowerSeries.derivative u)
    (hc : PowerSeries.constantCoeff f = 1) :
    f = (PowerSeries.exp ℝ).subst u := by
  have hf_inv := mul_subst_exp_neg_eq_one hu hd hc
  have he_inv := mul_subst_exp_neg_eq_one hu (derivative_subst_exp hu) (constantCoeff_subst_exp hu)
  calc
    f = f * ((PowerSeries.exp ℝ).subst (-u) * (PowerSeries.exp ℝ).subst u) := by
      rw [mul_comm ((PowerSeries.exp ℝ).subst (-u)), he_inv, mul_one]
    _ = (f * (PowerSeries.exp ℝ).subst (-u)) * (PowerSeries.exp ℝ).subst u := by ring
    _ = (PowerSeries.exp ℝ).subst u := by rw [hf_inv, one_mul]

private lemma subst_exp_add {u v : PowerSeries ℝ}
    (hu : PowerSeries.constantCoeff u = 0) (hv : PowerSeries.constantCoeff v = 0) :
    (PowerSeries.exp ℝ).subst (u + v) =
      (PowerSeries.exp ℝ).subst u * (PowerSeries.exp ℝ).subst v := by
  refine (eq_subst_exp_of_derivative_eq (by simp [hu, hv]) ?_ ?_).symm
  · rw [Derivation.leibniz, derivative_subst_exp hu, derivative_subst_exp hv, Derivation.map_add,
      smul_eq_mul, smul_eq_mul]
    ring
  · simp [constantCoeff_subst_exp hu, constantCoeff_subst_exp hv]

private lemma constantCoeff_C_mul_sum_Icc (k : ℕ) (r : ℝ) :
    PowerSeries.constantCoeff
      (PowerSeries.C r * ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j) = 0 := by
  simp only [map_mul, map_sum, map_pow, PowerSeries.constantCoeff_X]
  have hzero : ∑ j ∈ Finset.Icc 1 k, (0 : ℝ) ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  rw [hzero, mul_zero]

private lemma derivative_C_mul_sum_Icc (k : ℕ) (r : ℝ) :
    PowerSeries.derivative
        (PowerSeries.C r * ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j) =
      PowerSeries.C r * ∑ j ∈ Finset.Icc 1 k, (j : PowerSeries ℝ) * PowerSeries.X ^ (j - 1) := by
  rw [← PowerSeries.smul_eq_C_mul, PowerSeries.derivative.map_smul, PowerSeries.smul_eq_C_mul,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]

private lemma poissonOrderSeries_eq_subst_exp (k : ℕ) (r : ℝ) :
    poissonOrderSeries k r =
      (PowerSeries.exp ℝ).subst (PowerSeries.C r * ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j) := by
  refine eq_subst_exp_of_derivative_eq (constantCoeff_C_mul_sum_Icc k r) ?_
    (constantCoeff_poissonOrderSeries k r)
  ext n
  rw [PowerSeries.coeff_derivative, coeff_poissonOrderSeries, mul_comm,
    mul_comm (poissonOrderSeries k r), derivative_C_mul_sum_Icc, mul_assoc, PowerSeries.coeff_C_mul,
    Finset.sum_mul, map_sum]
  have hrec := congrArg (Polynomial.eval r) (mul_poissonOrderPoly_succ k n)
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X,
    Polynomial.eval_finsetSum] at hrec
  rw [← Nat.cast_succ, hrec]
  congr 1
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
      PowerSeries.coeff n ((j : PowerSeries ℝ) * PowerSeries.X ^ (j - 1) *
          poissonOrderSeries k r) =
        if j ≤ n + 1 then (j : ℝ) * (poissonOrderPoly k (n + 1 - j)).eval r else 0 := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [mul_assoc, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hle : j - 1 ≤ n
    · have hjle : j ≤ n + 1 := by omega
      have hsub : n - (j - 1) = n + 1 - j := by omega
      rw [ite_eq_left hle, ite_eq_left hjle, coeff_poissonOrderSeries, hsub]
    · have hjgt : ¬ j ≤ n + 1 := by omega
      rw [ite_eq_right hle, ite_eq_right hjgt, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma one_sub_X_mul_sum_Icc {k : ℕ} (hk : 1 ≤ k) :
    (1 - PowerSeries.X : PowerSeries ℝ) * ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j =
      PowerSeries.X - PowerSeries.X ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [Finset.Icc_self]
    ring
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    ring

private lemma invOneSubPow_one_val_pow (d : ℕ) :
    (PowerSeries.invOneSubPow ℝ 1).val ^ d = (PowerSeries.invOneSubPow ℝ d).val := by
  induction d with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ d ih =>
    rw [pow_succ, ih, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]

private lemma coeff_invOneSubPow_val {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invOneSubPow ℝ d).val =
      ((d - 1 + m).choose (d - 1) : ℝ) := by
  rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ d hd, PowerSeries.coeff_mk]

private lemma coeff_subst_exp_eq_sum {v : PowerSeries ℝ}
    (hv : PowerSeries.constantCoeff v = 0) {m n : ℕ} (hmn : m ≤ n) :
    PowerSeries.coeff m ((PowerSeries.exp ℝ).subst v) =
      PowerSeries.coeff m
        (∑ j ∈ Finset.range (n + 1), PowerSeries.C ((j ! : ℝ)⁻¹) * v ^ j) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hv)]
  have hsupp :
      Function.support (fun j : ℕ ↦
          PowerSeries.coeff j (PowerSeries.exp ℝ) • PowerSeries.coeff m (v ^ j)) ⊆
        Finset.range (n + 1) := by
    intro j hj
    rw [Function.mem_support] at hj
    by_contra hmem
    have hjm : m < j := by
      rw [Finset.mem_coe, Finset.mem_range] at hmem
      omega
    have hdvd : PowerSeries.X ^ j ∣ v ^ j := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hv) j
    have hcoeff : PowerSeries.coeff m (v ^ j) = 0 := PowerSeries.X_pow_dvd_iff.mp hdvd m hjm
    exact hj (by simp [hcoeff])
  rw [finsum_eq_sum_of_support_subset _ hsupp, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_exp, PowerSeries.coeff_C_mul, smul_eq_mul]
  simp only [one_div, map_inv₀, map_natCast]

private lemma coeff_mul_subst_exp {u₁ u₂ : PowerSeries ℝ}
    (hu₁ : PowerSeries.constantCoeff u₁ = 0)
    (hu₂ : PowerSeries.constantCoeff u₂ = 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℝ).subst u₁ * (PowerSeries.exp ℝ).subst u₂) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (i ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹ * PowerSeries.coeff n (u₂ ^ i * u₁ ^ j) := by
  let S₁ : PowerSeries ℝ :=
    ∑ j ∈ Finset.range (n + 1), PowerSeries.C ((j ! : ℝ)⁻¹) * u₁ ^ j
  let S₂ : PowerSeries ℝ :=
    ∑ i ∈ Finset.range (n + 1), PowerSeries.C ((i ! : ℝ)⁻¹) * u₂ ^ i
  have hmul :
      PowerSeries.coeff n ((PowerSeries.exp ℝ).subst u₁ * (PowerSeries.exp ℝ).subst u₂) =
        PowerSeries.coeff n (S₁ * S₂) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rw [coeff_subst_exp_eq_sum hu₁ (by omega : p.1 ≤ n),
      coeff_subst_exp_eq_sum hu₂ (by omega : p.2 ≤ n)]
  rw [hmul, mul_comm S₁ S₂]
  dsimp only [S₁, S₂]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hrew :
      PowerSeries.C ((i ! : ℝ)⁻¹) * u₂ ^ i * (PowerSeries.C ((j ! : ℝ)⁻¹) * u₁ ^ j) =
        PowerSeries.C ((i ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹) * (u₂ ^ i * u₁ ^ j) := by
    rw [map_mul]
    ring
  rw [hrew, PowerSeries.coeff_C_mul]

private lemma coeff_neg_X_pow_mul_invOneSubPow (k : ℕ) (r : ℝ) (n i j : ℕ) :
    PowerSeries.coeff n
        ((-(PowerSeries.C r * PowerSeries.X ^ (k + 1) * (PowerSeries.invOneSubPow ℝ 1).val)) ^ i *
          (PowerSeries.C r * PowerSeries.X * (PowerSeries.invOneSubPow ℝ 1).val) ^ j) =
      (-1 : ℝ) ^ i * r ^ i * r ^ j *
        PowerSeries.coeff n
          (PowerSeries.X ^ (i * (k + 1) + j) * (PowerSeries.invOneSubPow ℝ (j + i)).val) := by
  let q : PowerSeries ℝ := (PowerSeries.invOneSubPow ℝ 1).val
  have hneg :
      (-(PowerSeries.C r * PowerSeries.X ^ (k + 1) * q)) ^ i =
        PowerSeries.C ((-1 : ℝ) ^ i * r ^ i) * PowerSeries.X ^ (i * (k + 1)) * q ^ i := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (k + 1) i]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  have hpos :
      (PowerSeries.C r * PowerSeries.X * q) ^ j =
        PowerSeries.C (r ^ j) * PowerSeries.X ^ j * q ^ j := by
    rw [mul_pow, mul_pow, ← map_pow]
  have hprod :
      (-(PowerSeries.C r * PowerSeries.X ^ (k + 1) * q)) ^ i *
          (PowerSeries.C r * PowerSeries.X * q) ^ j =
        PowerSeries.C ((-1 : ℝ) ^ i * r ^ i * r ^ j) *
          (PowerSeries.X ^ (i * (k + 1) + j) * (PowerSeries.invOneSubPow ℝ (j + i)).val) := by
    rw [hneg, hpos, ← invOneSubPow_one_val_pow (j + i), pow_add, pow_add]
    simp only [map_mul]
    ring
  rw [hprod, PowerSeries.coeff_C_mul]

private lemma eval_poissonOrderPoly_eq_kostadinovaMinkova {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : 1 ≤ n) (r : ℝ) :
    (poissonOrderPoly k n).eval r =
      (∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) -
        ∑ i ∈ Finset.Icc 1 (n / (k + 1)),
          (-1 : ℝ) ^ (i - 1) / (i ! : ℝ) * r ^ i *
            ∑ j ∈ Finset.range (n - i * (k + 1) + 1),
              ((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ) * r ^ j := by
  let q : PowerSeries ℝ := (PowerSeries.invOneSubPow ℝ 1).val
  let u₁ : PowerSeries ℝ := PowerSeries.C r * PowerSeries.X * q
  let u₂ : PowerSeries ℝ := -(PowerSeries.C r * PowerSeries.X ^ (k + 1) * q)
  have hu₁ : PowerSeries.constantCoeff u₁ = 0 := by simp [u₁]
  have hu₂ : PowerSeries.constantCoeff u₂ = 0 := by simp [u₂]
  have hq_inv : q * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow ℝ 1).val_inv
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
    exact h
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j =
        (PowerSeries.X - PowerSeries.X ^ (k + 1)) * q := by
    calc
      ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j
          = q * ((1 - PowerSeries.X) * ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j) := by
        rw [← mul_assoc, hq_inv, one_mul]
      _ = q * (PowerSeries.X - PowerSeries.X ^ (k + 1)) := by rw [one_sub_X_mul_sum_Icc hk]
      _ = (PowerSeries.X - PowerSeries.X ^ (k + 1)) * q := mul_comm _ _
  have hu_eq : PowerSeries.C r * ∑ j ∈ Finset.Icc 1 k, PowerSeries.X ^ j = u₁ + u₂ := by
    rw [hsum_eq]
    dsimp only [u₁, u₂]
    ring
  have hseries :
      (poissonOrderPoly k n).eval r =
        PowerSeries.coeff n ((PowerSeries.exp ℝ).subst u₁ * (PowerSeries.exp ℝ).subst u₂) := by
    rw [← coeff_poissonOrderSeries, poissonOrderSeries_eq_subst_exp, hu_eq, subst_exp_add hu₁ hu₂]
  rw [hseries, coeff_mul_subst_exp hu₁ hu₂ n]
  have hi0 :
      ∑ j ∈ Finset.range (n + 1),
          (0 ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹ * PowerSeries.coeff n (u₂ ^ 0 * u₁ ^ j) =
        ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    have h0 :
        (0 ! : ℝ)⁻¹ * (0 ! : ℝ)⁻¹ * PowerSeries.coeff n (u₂ ^ 0 * u₁ ^ 0) = 0 := by
      simp [Nat.ne_of_gt hn]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := rfl
    rw [h0, zero_add, hIco]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hcoeff := coeff_neg_X_pow_mul_invOneSubPow k r n 0 j
    dsimp only [u₁, u₂, q] at hcoeff ⊢
    rw [hcoeff]
    simp only [pow_zero, zero_mul, zero_add, add_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one, inv_one, PowerSeries.coeff_X_pow_mul', ite_eq_left hjn,
      coeff_invOneSubPow_val hj1]
    have htop : j - 1 + (n - j) = n - 1 := by omega
    rw [htop]
    ring
  have hsplit_i :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (i ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹ * PowerSeries.coeff n (u₂ ^ i * u₁ ^ j) =
        (∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ) * r ^ j) +
          ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1),
            (i ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹ * PowerSeries.coeff n (u₂ ^ i * u₁ ^ j) := by
    nth_rw 1 [Finset.range_eq_Ico]
    rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), hi0]
    rfl
  rw [hsplit_i, sub_eq_add_neg]
  congr 1
  have hsub_i : Finset.Icc 1 (n / (k + 1)) ⊆ Finset.Icc 1 n := by
    intro i hi
    have hi_mem := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hi_mem.1, hi_mem.2.trans (Nat.div_le_self n (k + 1))⟩
  have hzero_i :
      ∀ i ∈ Finset.Icc 1 n, i ∉ Finset.Icc 1 (n / (k + 1)) →
        ∑ j ∈ Finset.range (n + 1),
            (i ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹ * PowerSeries.coeff n (u₂ ^ i * u₁ ^ j) = 0 := by
    intro i hi hni
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hgt : n / (k + 1) < i := by
      rw [Finset.mem_Icc] at hni
      omega
    have hmul_gt : n < i * (k + 1) := by
      have h1 : n < (k + 1) * (n / (k + 1) + 1) := Nat.lt_mul_div_succ n (Nat.succ_pos k)
      rw [mul_comm (k + 1)] at h1
      have h2 : n / (k + 1) + 1 ≤ i := hgt
      exact h1.trans_le (Nat.mul_le_mul_right (k + 1) h2)
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcoeff := coeff_neg_X_pow_mul_invOneSubPow k r n i j
    dsimp only [u₁, u₂, q] at hcoeff ⊢
    rw [hcoeff, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ i * (k + 1) + j ≤ n)]
    simp
  rw [← Finset.sum_subset hsub_i hzero_i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi_div : i ≤ n / (k + 1) := (Finset.mem_Icc.mp hi).2
  have hi_mul : i * (k + 1) ≤ n :=
    (Nat.mul_le_mul_right (k + 1) hi_div).trans (Nat.div_mul_le_self n (k + 1))
  have hsub_j : Finset.range (n - i * (k + 1) + 1) ⊆ Finset.range (n + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  have hzero_j :
      ∀ j ∈ Finset.range (n + 1), j ∉ Finset.range (n - i * (k + 1) + 1) →
        (i ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹ * PowerSeries.coeff n (u₂ ^ i * u₁ ^ j) = 0 := by
    intro j _ hnj
    rw [Finset.mem_range] at hnj
    have hcoeff := coeff_neg_X_pow_mul_invOneSubPow k r n i j
    dsimp only [u₁, u₂, q] at hcoeff ⊢
    rw [hcoeff, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ i * (k + 1) + j ≤ n)]
    simp
  rw [← Finset.sum_subset hsub_j hzero_j, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : i * (k + 1) + j ≤ n := by
    rw [Finset.mem_range] at hj
    omega
  have hcoeff := coeff_neg_X_pow_mul_invOneSubPow k r n i j
  dsimp only [u₁, u₂, q] at hcoeff ⊢
  rw [hcoeff, PowerSeries.coeff_X_pow_mul', ite_eq_left hj_le, coeff_invOneSubPow_val (by omega)]
  have htop : j + i - 1 + (n - (i * (k + 1) + j)) = n - i * (k + 1) + i - 1 := by omega
  have hneg_pow : (-1 : ℝ) ^ i = -((-1 : ℝ) ^ (i - 1)) := by
    calc
      (-1 : ℝ) ^ i = (-1 : ℝ) ^ ((i - 1) + 1) := by rw [Nat.sub_add_cancel hi1]
      _ = -((-1 : ℝ) ^ (i - 1)) := by rw [pow_succ]; ring
  rw [htop, hneg_pow]
  ring

private lemma coeff_subst_C_mul_X (r : ℝ) (a : ℕ) :
    PowerSeries.coeff a ((PowerSeries.exp ℝ).subst (PowerSeries.C r * PowerSeries.X)) =
      r ^ a / (a ! : ℝ) := by
  have hv : PowerSeries.constantCoeff (PowerSeries.C r * PowerSeries.X) = 0 := by simp
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hv),
    finsum_eq_single _ a]
  · rw [PowerSeries.coeff_exp, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_self, mul_one, smul_eq_mul, one_div, map_inv₀, map_natCast,
      div_eq_mul_inv, mul_comm]
  · intro j hj
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right hj.symm, mul_zero, smul_zero]

private lemma coeff_subst_C_mul_X_sq (r : ℝ) (b : ℕ) :
    PowerSeries.coeff b ((PowerSeries.exp ℝ).subst (PowerSeries.C r * PowerSeries.X ^ 2)) =
      if 2 ∣ b then r ^ (b / 2) / ((b / 2)! : ℝ) else 0 := by
  have hv : PowerSeries.constantCoeff (PowerSeries.C r * PowerSeries.X ^ 2) = 0 := by simp
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hv)]
  split_ifs with hb
  · rw [finsum_eq_single _ (b / 2)]
    · have hexp : 2 * (b / 2) = b := Nat.mul_div_cancel' hb
      rw [PowerSeries.coeff_exp, mul_pow, ← map_pow, ← pow_mul, hexp, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_self, mul_one, smul_eq_mul, one_div, map_inv₀, map_natCast,
        div_eq_mul_inv, mul_comm]
    · intro j hj
      rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega : b ≠ 2 * j), mul_zero, smul_zero]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro j
    rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right (fun h ↦ hb ⟨j, h⟩), mul_zero, smul_zero]

private lemma eval_poissonOrderPoly_two (n : ℕ) (r : ℝ) :
    (poissonOrderPoly 2 n).eval r =
      ∑ j ∈ Finset.range (n / 2 + 1),
        r ^ (n - j) / (((n - 2 * j)! * j ! : ℕ) : ℝ) := by
  let v₁ : PowerSeries ℝ := PowerSeries.C r * PowerSeries.X
  let v₂ : PowerSeries ℝ := PowerSeries.C r * PowerSeries.X ^ 2
  have hv₁ : PowerSeries.constantCoeff v₁ = 0 := by simp [v₁]
  have hv₂ : PowerSeries.constantCoeff v₂ = 0 := by simp [v₂]
  have hu_eq :
      PowerSeries.C r * ∑ j ∈ Finset.Icc 1 2, PowerSeries.X ^ j = v₁ + v₂ := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hIcc, Finset.sum_pair (by decide), pow_one]
    dsimp only [v₁, v₂]
    ring
  rw [← coeff_poissonOrderSeries 2 r n, poissonOrderSeries_eq_subst_exp, hu_eq,
    subst_exp_add hv₁ hv₂, mul_comm ((PowerSeries.exp ℝ).subst v₁), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a ((PowerSeries.exp ℝ).subst v₂) *
        PowerSeries.coeff b ((PowerSeries.exp ℝ).subst v₁))]
  have hterm (b : ℕ) :
      PowerSeries.coeff b ((PowerSeries.exp ℝ).subst v₂) *
          PowerSeries.coeff (n - b) ((PowerSeries.exp ℝ).subst v₁) =
        if 2 ∣ b then
          r ^ (b / 2) / ((b / 2)! : ℝ) * (r ^ (n - b) / ((n - b)! : ℝ))
        else 0 := by
    rw [coeff_subst_C_mul_X_sq, coeff_subst_C_mul_X]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ ↦ 2 * j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun b hb ↦ ?_) (fun j hj ↦ ?_)
  · rw [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨j, rfl⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨b / 2, Finset.mem_range.mpr (by omega), ?_⟩
    exact Nat.mul_div_cancel' hb.2
  · rw [Finset.mem_range] at hj
    have hdiv : (2 * j) / 2 = j := by omega
    have hpow : j + (n - 2 * j) = n - j := by omega
    rw [hdiv, Nat.cast_mul, ← mul_div_mul_comm, ← pow_add, hpow, mul_comm ((j ! : ℝ))]

/-! ### Kostadinova–Minkova formula and block specializations -/

/-- **Kostadinova–Minkova formula** for the scaled PMF polynomials `poissonOrderPoly k n`
(`1 ≤ k`, `1 ≤ n`): expresses `poissonOrderPoly k n` as an alternating sum over blocks of length
`k + 1`. -/
theorem poissonOrderPoly_eq_kostadinovaMinkova {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    poissonOrderPoly k n =
      (∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ)) * Polynomial.X ^ j) -
      ∑ i ∈ Finset.Icc 1 (n / (k + 1)),
        Polynomial.C ((-1 : ℝ) ^ (i - 1) / (i ! : ℝ)) * Polynomial.X ^ i *
          ∑ j ∈ Finset.range (n - i * (k + 1) + 1),
            Polynomial.C (((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ)) *
              Polynomial.X ^ j := by
  refine Polynomial.funext fun r ↦ ?_
  rw [eval_poissonOrderPoly_eq_kostadinovaMinkova hk hn r]
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- **Kostadinova–Minkova PMF formula** for `(poissonOrderMeasure k r).real {n}` (`1 ≤ k`,
`1 ≤ n`). -/
theorem poissonOrderMeasure_real_singleton_eq_kostadinovaMinkova {k : ℕ} (hk : 1 ≤ k)
    (r : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    (poissonOrderMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * r) *
        ((∑ j ∈ Finset.Icc 1 n,
            ((n - 1).choose (j - 1) : ℝ) * ((r : ℝ) ^ j / (j ! : ℝ))) -
          ∑ i ∈ Finset.Icc 1 (n / (k + 1)),
            (-1 : ℝ) ^ (i - 1) * ((r : ℝ) ^ i / (i ! : ℝ)) *
              ∑ j ∈ Finset.range (n - i * (k + 1) + 1),
                ((n - i * (k + 1) + i - 1).choose (j + i - 1) : ℝ) *
                  ((r : ℝ) ^ j / (j ! : ℝ))) := by
  rw [poissonOrderMeasure_real_singleton_eq_exp_neg_mul_eval,
    poissonOrderPoly_eq_kostadinovaMinkova hk hn]
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Block specialization of the Kostadinova–Minkova formula for `n = l * (k + 1) + m` with
`1 ≤ k`, `1 ≤ l`, and `m ≤ k`. -/
theorem poissonOrderPoly_eq_kostadinovaMinkova_block {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hm : m ≤ k) :
    poissonOrderPoly k (l * (k + 1) + m) =
      (∑ j ∈ Finset.Icc 1 (l * (k + 1) + m),
        Polynomial.C (((l * (k + 1) + m - 1).choose (j - 1) : ℝ) / (j ! : ℝ)) *
          Polynomial.X ^ j) -
      ∑ i ∈ Finset.Icc 1 l,
        Polynomial.C ((-1 : ℝ) ^ (i - 1) / (i ! : ℝ)) * Polynomial.X ^ i *
          ∑ j ∈ Finset.range ((l - i) * (k + 1) + m + 1),
            Polynomial.C
              ((((l - i) * (k + 1) + m + i - 1).choose (j + i - 1) : ℝ) / (j ! : ℝ)) *
              Polynomial.X ^ j := by
  have hn : 1 ≤ l * (k + 1) + m := by
    have hmul : 1 ≤ l * (k + 1) := Nat.mul_pos hl (Nat.succ_pos k)
    omega
  have hdiv : (l * (k + 1) + m) / (k + 1) = l := by
    rw [add_comm (l * (k + 1)) m, Nat.add_mul_div_right _ _ (Nat.succ_pos k),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hm), zero_add]
  rw [poissonOrderPoly_eq_kostadinovaMinkova hk hn, hdiv]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : i ≤ l := (Finset.mem_Icc.mp hi).2
  have hsub : l * (k + 1) + m - i * (k + 1) = (l - i) * (k + 1) + m := by
    rw [Nat.sub_mul]
    have hmul_le : i * (k + 1) ≤ l * (k + 1) := Nat.mul_le_mul_right (k + 1) hil
    omega
  simp_rw [hsub]

/-- First-block specialization (`1 ≤ n ≤ k`) of `poissonOrderPoly k n`: the alternating correction
sum vanishes, leaving a single binomial sum. -/
theorem poissonOrderPoly_eq_sum_of_le {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    poissonOrderPoly k n =
      ∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ)) * Polynomial.X ^ j := by
  have hdiv : n / (k + 1) = 0 := Nat.div_eq_of_lt (Nat.lt_succ_of_le hnk)
  rw [poissonOrderPoly_eq_kostadinovaMinkova hk hn1, hdiv]
  simp

/-- First-block specialization (`1 ≤ n ≤ k`) of the singleton mass
`(poissonOrderMeasure k r).real {n}`. -/
theorem poissonOrderMeasure_real_singleton_eq_sum_of_le {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0)
    {n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    (poissonOrderMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * r) *
        ∑ j ∈ Finset.Icc 1 n, ((n - 1).choose (j - 1) : ℝ) * ((r : ℝ) ^ j / (j ! : ℝ)) := by
  rw [poissonOrderMeasure_real_singleton_eq_exp_neg_mul_eval,
    poissonOrderPoly_eq_sum_of_le hk hn1 hnk]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Second-block specialization (`k + 1 ≤ n ≤ 2 * k + 1`) of `poissonOrderPoly k n`: only the
`i = 1` correction term survives. -/
theorem poissonOrderPoly_eq_sum_block_two {k n : ℕ} (hk : 1 ≤ k) (hn1 : k + 1 ≤ n)
    (hn2 : n ≤ 2 * k + 1) :
    poissonOrderPoly k n =
      (∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ)) * Polynomial.X ^ j) -
      Polynomial.X * ∑ j ∈ Finset.range (n - k),
        Polynomial.C (((n - k - 1).choose j : ℝ) / (j ! : ℝ)) * Polynomial.X ^ j := by
  have hn_pos : 1 ≤ n := by omega
  have hdiv : n / (k + 1) = 1 := by
    have hlt : n < (k + 1) * 2 := by omega
    exact le_antisymm (Nat.div_lt_of_lt_mul hlt |> Nat.lt_succ_iff.mp)
      ((Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by simpa using hn1))
  rw [poissonOrderPoly_eq_kostadinovaMinkova hk hn_pos, hdiv, Finset.Icc_self,
    Finset.sum_singleton]
  have hsub : n - (k + 1) + 1 = n - k := by omega
  simp [hsub]

/-! ### Order-two closed form -/

/-- Closed-form single-sum expansion of `poissonOrderPoly 2 n` for all `n : ℕ`. -/
theorem poissonOrderPoly_two_eq_sum (n : ℕ) :
    poissonOrderPoly 2 n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((((n - 2 * j)! * j ! : ℕ) : ℝ)⁻¹) * Polynomial.X ^ (n - j) := by
  refine Polynomial.funext fun r ↦ ?_
  rw [eval_poissonOrderPoly_two]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Closed-form singleton mass of `poissonOrderMeasure 2 r` for all `n : ℕ`. -/
theorem poissonOrderMeasure_two_real_singleton_eq_sum (r : ℝ≥0) (n : ℕ) :
    (poissonOrderMeasure 2 r).real {n} =
      Real.exp (-2 * (r : ℝ)) *
        ∑ j ∈ Finset.range (n / 2 + 1),
          (r : ℝ) ^ (n - j) / (((n - 2 * j)! * j ! : ℕ) : ℝ) := by
  rw [poissonOrderMeasure_real_singleton_eq_exp_neg_mul_eval, poissonOrderPoly_two_eq_sum]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat]
  rw [show (-(2 : ℝ) * (r : ℝ)) = -2 * (r : ℝ) by ring]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end ProbabilityTheory
