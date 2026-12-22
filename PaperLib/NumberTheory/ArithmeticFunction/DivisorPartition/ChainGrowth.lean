module

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ChainMainTerm
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Growth of Unrestricted Divisor-Chain Partitions

Unconditional quadratic-logarithmic asymptotics for the unrestricted divisor-chain partition
count `Nat.divisorChainCount` ($f(n)$), together with the unconditional obstruction ruling out any
nonzero linear $(\log n - \log\log n)$ drift modulo a $1$-periodic oscillation, proved under
standard Lean axioms:
- **Exact summatory recurrence**: `Nat.divisorChainCount_eq_one_add_sum` proves
  $f(n) = 1 + \sum_{d=2}^n \sum_{j=0}^{\lfloor n/d \rfloor - 1} f(j)$ for $n \ge 1$.
- **$O((\log\log n)^2)$ error bound and quadratic leading order**:
  `Nat.exists_abs_log_divisorChainCount_sub_le`, `Nat.isBigO_log_divisorChainCount_sub`, and
  `Nat.tendsto_log_divisorChainCount_div_sq` prove
  $|\log f(n) - M(n)| \le C (\log\log n)^2$ for $n \ge 3$ and
  $\log f(n) \sim (\log n)^2 / (2 \log 2)$.
- **Linear-drift obstruction**: `Nat.not_exists_periodic_shifted_divisorChainMainTerm` proves that
  no $c_1 \neq 0$ and $1$-periodic $V : \mathbb{R} \to \mathbb{R}$ can satisfy
  $\log f(n) = M(n) + c_1 (\log n - \log\log n) + V((\log n - \log\log n)/\log 2) + o(1)$.

## Main declarations

- `Nat.divisorChainCount_eq_one_add_sum`.
- `Nat.exists_abs_log_divisorChainCount_sub_le`, `Nat.isBigO_log_divisorChainCount_sub`,
  `Nat.tendsto_log_divisorChainCount_div_sq`.
- `Nat.not_exists_periodic_shifted_divisorChainMainTerm`.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

open PaperLib.NumberTheory.DivisorPartition

/-! ### 1. Exact summatory recurrence for `divisorChainCount` -/

private lemma succ_div_eq_of_dvd {n d : ℕ} (hd : 2 ≤ d) (hdvd : d ∣ n + 1) :
    (n + 1) / d = n / d + 1 := by
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; omega
  have hn_eq : n = d * (q - 1) + (d - 1) := by
    zify [hq_pos, show 1 ≤ d by omega]; linarith [show (n : ℤ) + 1 = d * q by exact_mod_cast hq]
  rw [hq, Nat.mul_div_right _ (by omega), hn_eq, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega), add_zero, Nat.sub_add_cancel hq_pos]

private lemma succ_div_eq_of_not_dvd {n d : ℕ} (hd : 2 ≤ d) (hndvd : ¬ d ∣ n + 1) :
    (n + 1) / d = n / d := by
  have hdiv := Nat.div_add_mod n d; have hlt := Nat.mod_lt n (by omega : 0 < d)
  have hmod_lt : n % d + 1 < d := by
    by_contra hge; exact hndvd ⟨n / d + 1, by rw [Nat.mul_add, mul_one]; omega⟩
  rw [show n + 1 = d * (n / d) + (n % d + 1) by omega, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hmod_lt, add_zero]

/-- **Exact summatory identity for `f(n)`**: for `1 ≤ n`,
`divisorChainCount n = 1 + ∑ d ∈ Finset.Icc 2 n, ∑ j ∈ Finset.range (n / d), divisorChainCount j`.
-/
theorem divisorChainCount_eq_one_add_sum (n : ℕ) (hn : 1 ≤ n) :
    divisorChainCount n =
      1 + ∑ d ∈ Finset.Icc 2 n, ∑ j ∈ Finset.range (n / d), divisorChainCount j := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hrec := divisorChainCount_eq_sum_divisors (by omega : 1 ≤ n + 1)
    rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.2 (by omega)), Nat.div_one,
      Nat.add_sub_cancel, ih] at hrec
    have htop : (∑ d ∈ Finset.Icc 2 (n + 1), ∑ j ∈ Finset.range ((n + 1) / d),
        divisorChainCount j) = (∑ d ∈ Finset.Icc 2 n,
          ∑ j ∈ Finset.range ((n + 1) / d), divisorChainCount j) + divisorChainCount 0 := by
      rw [Finset.sum_Icc_succ_top (by omega), Nat.div_self (by omega), Finset.sum_range_one]
    have hsplit : ∀ d ∈ Finset.Icc 2 n,
        ∑ j ∈ Finset.range ((n + 1) / d), divisorChainCount j =
          (∑ j ∈ Finset.range (n / d), divisorChainCount j) +
            if d ∣ n + 1 then divisorChainCount ((n + 1) / d - 1) else 0 := fun d hd ↦ by
      split_ifs with hdvd
      · rw [succ_div_eq_of_dvd (Finset.mem_Icc.1 hd).1 hdvd, Finset.sum_range_succ,
          Nat.add_sub_cancel]
      · rw [succ_div_eq_of_not_dvd (Finset.mem_Icc.1 hd).1 hdvd, add_zero]
    have hfilt_eq : (n + 1).divisors.erase 1 = (Finset.Icc 2 (n + 1)).filter (· ∣ n + 1) := by
      ext d; simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨⟨by have := Nat.pos_of_dvd_of_pos h2 (by omega); omega,
        Nat.le_of_dvd (by omega) h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨by omega, h2, by omega⟩⟩
    have hfilt_split : ∑ d ∈ (Finset.Icc 2 (n + 1)).filter (· ∣ n + 1),
        divisorChainCount ((n + 1) / d - 1) = (∑ d ∈ Finset.Icc 2 n,
          if d ∣ n + 1 then divisorChainCount ((n + 1) / d - 1) else 0) + divisorChainCount 0 := by
      rw [Finset.sum_filter, Finset.sum_Icc_succ_top (by omega)]; simp
    rw [hrec, htop, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hfilt_eq, hfilt_split]
    ring

/-! ### 2. Error-scale, geometric-series, and harmonic-tail helpers -/

private noncomputable def mainTermErr (x : ℝ) : ℝ := (Real.log (Real.log x)) ^ 2

private lemma log_log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) :
    Real.exp 1 < x ∧ 1 < Real.log x ∧ 0 < Real.log (Real.log x) ∧ 0 < mainTermErr x := by
  have hexp : Real.exp 1 < x := Real.exp_one_lt_three.trans_le hx
  have hlog : 1 < Real.log x := (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) hexp
  exact ⟨hexp, hlog, Real.log_pos hlog, sq_pos_of_pos (Real.log_pos hlog)⟩

private lemma mainTermErr_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    mainTermErr x ≤ mainTermErr y := by
  rcases log_log_pos_of_three_le hx with ⟨_, hLx, hLLx, _⟩
  exact pow_le_pow_left₀ hLLx.le
    (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hxy)) 2

private lemma mainTermErr_sub_half_ge {x : ℝ} (hx : 6 ≤ x) :
    Real.log 2 * (Real.log (Real.log x) / Real.log x) ≤ mainTermErr x - mainTermErr (x / 2) := by
  rcases log_log_pos_of_three_le (by linarith : 3 ≤ x) with ⟨_, hLx, hllx, _⟩
  rcases log_log_pos_of_three_le (by linarith : 3 ≤ x / 2) with ⟨_, hLx2, _, _⟩
  have hratio : 1 - Real.log 2 / Real.log x = Real.log (x / 2) / Real.log x := by
    rw [Real.log_div (by linarith) two_ne_zero]; field_simp [(by linarith : Real.log x ≠ 0)]
  have hdiff_ll : Real.log 2 / Real.log x ≤
      Real.log (Real.log x) - Real.log (Real.log (x / 2)) := by
    have hlog := Real.log_le_log (hratio ▸ _root_.div_pos (by linarith) (by linarith))
      (by linarith [Real.add_one_le_exp (-(Real.log 2 / Real.log x))] :
        1 - Real.log 2 / Real.log x ≤ Real.exp (-(Real.log 2 / Real.log x)))
    rw [Real.log_exp, hratio, Real.log_div (by linarith) (by linarith)] at hlog; linarith
  have hprod := mul_le_mul hdiff_ll
    (by linarith : Real.log (Real.log x) ≤ Real.log (Real.log x) + Real.log (Real.log (x / 2)))
    hllx.le ((_root_.div_nonneg (Real.log_pos one_lt_two).le (by linarith)).trans hdiff_ll)
  unfold mainTermErr
  calc Real.log 2 * (Real.log (Real.log x) / Real.log x)
      = (Real.log 2 / Real.log x) * Real.log (Real.log x) := by ring
    _ ≤ (Real.log (Real.log x) - Real.log (Real.log (x / 2))) *
          (Real.log (Real.log x) + Real.log (Real.log (x / 2))) := hprod
    _ = (Real.log (Real.log x)) ^ 2 - (Real.log (Real.log (x / 2))) ^ 2 := by ring

private lemma log_one_sub_ge_neg_two_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    -(2 * δ) ≤ Real.log (1 - δ) := by
  have hpos : 0 < 1 - δ := by linarith
  have hexp : (1 - δ)⁻¹ ≤ Real.exp (2 * δ) :=
    (by rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith : (1 - δ)⁻¹ ≤ 1 + 2 * δ).trans
      (by linarith [Real.add_one_le_exp (2 * δ)])
  have hlog := Real.log_le_log (inv_pos.2 hpos) hexp
  rw [Real.log_inv, Real.log_exp] at hlog; linarith

private lemma log_inv_one_sub_exp_neg_bounds {α : ℝ} (hα : 0 < α) :
    Real.log (1 / α) ≤ Real.log (1 / (1 - Real.exp (-α))) ∧
      Real.log (1 / (1 - Real.exp (-α))) ≤ Real.log (1 / α) + α := by
  have hpos : 0 < 1 - Real.exp (-α) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hα))
  have hexp_id : Real.exp α * Real.exp (-α) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : α * Real.exp (-α) ≤ 1 - Real.exp (-α) := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp α) (Real.exp_pos (-α)).le; linarith
  have hinv : 1 / (1 - Real.exp (-α)) ≤ (1 / α) * Real.exp α := (div_le_iff₀ hpos).2
    ((by field_simp [hα.ne']; linarith :
      (1 : ℝ) = (1 / α) * Real.exp α * (α * Real.exp (-α))).trans_le
      (mul_le_mul_of_nonneg_left hprod (by positivity)))
  exact ⟨Real.log_le_log (one_div_pos.2 hα)
    (one_div_le_one_div_of_le hpos (by linarith [Real.add_one_le_exp (-α)])),
    (Real.log_le_log (one_div_pos.2 hpos) hinv).trans_eq
      (by rw [Real.log_mul (one_div_pos.2 hα).ne' (Real.exp_pos α).ne', Real.log_exp])⟩

private lemma geom_sum_eq_div {r : ℝ} (hr1 : r ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k = (1 - r ^ N) / (1 - r) := by
  rw [geom_sum_eq hr1, ← neg_div_neg_eq, neg_sub, neg_sub]

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq_div hr1.ne]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (sub_pos.2 hr1).le

private lemma sum_succ_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hshift : r * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k =
      (∑ k ∈ Finset.range N, (k : ℝ) * r ^ k) + (N : ℝ) * r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast; ring
  have hdiff : (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k) -
      ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k = ∑ k ∈ Finset.range N, r ^ k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul : (1 - r) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) := by
    nlinarith [geom_sum_le_inv_one_sub hr0 hr1 N, mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 N)]
  rw [le_div_iff₀' (sq_pos_of_pos h1r), sq, mul_assoc]; rwa [le_div_iff₀' h1r] at hmul

private lemma sum_sq_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * r ^ k ≤ 2 / (1 - r) ^ 3 := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hle_prod : ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * r ^ k ≤
      ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((k : ℝ) + 2) * r ^ k :=
    Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hr0 _)
  have hshift : r * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((k : ℝ) + 2) * r ^ k =
      (∑ k ∈ Finset.range N, (k : ℝ) * ((k : ℝ) + 1) * r ^ k) +
        (N : ℝ) * ((N : ℝ) + 1) * r ^ N := by
    clear hle_prod
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast; ring
  have hdiff : (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((k : ℝ) + 2) * r ^ k) -
      ∑ k ∈ Finset.range N, (k : ℝ) * ((k : ℝ) + 1) * r ^ k =
        2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul : (1 - r) * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ((k : ℝ) + 2) * r ^ k ≤
      2 / (1 - r) ^ 2 := by
    have hnonneg : 0 ≤ (N : ℝ) * ((N : ℝ) + 1) * r ^ N := by positivity
    have h1 := mul_le_mul_of_nonneg_left (sum_succ_mul_pow_le hr0 hr1 N) zero_le_two
    linarith [show 2 * (1 / (1 - r) ^ 2) = 2 / (1 - r) ^ 2 by ring]
  refine hle_prod.trans ?_
  rw [le_div_iff₀' (pow_pos h1r 3), show (1 - r) ^ 3 = (1 - r) ^ 2 * (1 - r) by ring, mul_assoc]
  rwa [le_div_iff₀' (sq_pos_of_pos h1r)] at hmul

private lemma harmonic_tail_le_log {n : ℕ} (hn : 3 ≤ n) :
    ∑ d ∈ Finset.Icc 3 n, (d : ℝ)⁻¹ ≤ Real.log (n : ℝ) := by
  have hterm : ∀ d ∈ Finset.Icc 3 n, (d : ℝ)⁻¹ ≤ Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ) :=
    fun d hd ↦ by
      have hd3 : 3 ≤ d := (Finset.mem_Icc.1 hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hlog := Real.log_le_log
        (sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < d))))
        (by linarith [Real.add_one_le_exp (-(d : ℝ)⁻¹)] : 1 - (d : ℝ)⁻¹ ≤ Real.exp (-(d : ℝ)⁻¹))
      rw [Real.log_exp, show 1 - (d : ℝ)⁻¹ = ((d - 1 : ℕ) : ℝ) / (d : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; field_simp [hd_pos.ne'],
        Real.log_div hd1_pos.ne' hd_pos.ne'] at hlog
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_; clear hterm
  have htel : ∑ d ∈ Finset.Icc 3 n, (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)) =
      Real.log (n : ℝ) - Real.log (2 : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp
  linarith [htel, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

private lemma tendsto_log_log_div_log :
    Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) Filter.atTop (𝓝 0) := by
  refine (((_root_.isLittleO_log_rpow_atTop (r := 1) one_pos).comp_tendsto
    Real.tendsto_log_atTop).tendsto_div_nhds_zero).congr' (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def]; rw [Real.rpow_one]

private lemma tendsto_nat_log_log_div_log :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (𝓝 0) := tendsto_log_log_div_log.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_pow_div_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x ^ s) Filter.atTop (𝓝 0) := by
  refine (_root_.isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero.congr'
    (Filter.Eventually.of_forall fun x ↦ congrArg (· / x ^ s) (Real.rpow_natCast (Real.log x) k))

/-! ### 3. Induction thresholds and strong-induction step bounds -/

private def ChainStepHyp (J₀ : ℕ) (C₀' S₀ : ℝ) (n : ℕ) : Prop :=
  let m := n / 2 - 1; let K := ⌊3 * (m : ℝ) * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)⌋₊
  let α := divisorChainMainTermDeriv (m : ℝ)
  let B := 8 * Real.log (m : ℝ) / ((m : ℝ) ^ 2 * Real.log 2)
  let qn := Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
  9 ≤ n ∧ 4 * J₀ + 4 ≤ n ∧ 3 * J₀ ≤ n ∧ (J₀ : ℝ) ≤ (m : ℝ) / 2 ∧ (K : ℝ) ≤ (m : ℝ) / 2 ∧
  |divisorChainMainTerm (m : ℝ) + Real.log (1 / α) - divisorChainMainTerm (n : ℝ)| ≤ C₀' * qn ∧
  C₀' * qn ≤ Real.log 2 ∧ α ≤ qn ∧ qn ≤ 1 / 4 ∧
  S₀ ≤ (1 / 8 : ℝ) * qn * Real.exp (divisorChainMainTerm (n : ℝ)) ∧
  (1 + (n : ℝ) * Real.log (n : ℝ)) *
    Real.exp (divisorChainMainTerm ((n : ℝ) / 3) - divisorChainMainTerm (n : ℝ)) ≤
    (1 / 8 : ℝ) * qn ∧
  Real.exp (-(((K : ℝ) + 1) * α)) ≤ ((Real.log (m : ℝ)) ^ 3)⁻¹ ∧
  ((Real.log (m : ℝ)) ^ 3)⁻¹ ≤ qn ∧ 2 * B / (1 - Real.exp (-α)) ^ 2 ≤ qn

private lemma eventually_induction_thresholds (J₀ : ℕ) (C₀' S₀ : ℝ) (hC₀'_pos : 0 < C₀')
    (hC₀'_ev : ∀ᶠ n : ℕ in Filter.atTop,
      |divisorChainMainTerm ((n / 2 - 1 : ℕ) : ℝ) +
          Real.log (1 / divisorChainMainTermDeriv ((n / 2 - 1 : ℕ) : ℝ)) -
          divisorChainMainTerm (n : ℝ)| ≤
        C₀' * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
    (hJ₀_spec : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → (100 : ℝ) ≤ x ∧
      (0 < divisorChainMainTermDeriv x ∧ Real.log x ≤ x * divisorChainMainTermDeriv x ∧
        x * divisorChainMainTermDeriv x ≤ (2 / Real.log 2) * Real.log x) ∧
      (divisorChainMainTermDeriv2 x < 0 ∧
        -divisorChainMainTermDeriv2 x ≤ 2 * Real.log x / (x ^ 2 * Real.log 2)) ∧
      (7 / 5 : ℝ) * Real.log x ≤ divisorChainMainTerm x - divisorChainMainTerm (x / 3)) :
    ∀ᶠ n : ℕ in Filter.atTop, ChainStepHyp J₀ C₀' S₀ n := by
  have hc_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ); let Λ : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ))
  let q : ℕ → ℝ := fun n ↦ Λ n / L n
  have hL_nat : Filter.Tendsto L Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hΛ_nat : Filter.Tendsto Λ Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hL_nat
  have hL_div_n : Filter.Tendsto (fun n : ℕ ↦ (L n) ^ 2 / (n : ℝ)) Filter.atTop (𝓝 0) := by
    refine ((tendsto_log_pow_div_rpow 2 one_pos).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _; rw [Function.comp_apply, Real.rpow_one]
  have hS₀_ev : ∀ᶠ n : ℕ in Filter.atTop,
      S₀ ≤ (1 / 8 : ℝ) * q n * Real.exp (divisorChainMainTerm (n : ℝ)) := by
    have hLn2_lim : Filter.Tendsto (fun n : ℕ ↦ L n / (n : ℝ) ^ 2) Filter.atTop (𝓝 0) :=
      ((tendsto_log_pow_div_rpow 1 zero_lt_two).comp tendsto_natCast_atTop_atTop).congr'
        (Filter.Eventually.of_forall fun n ↦ by simp [L])
    filter_upwards [
      (tendsto_divisorChainMainTerm_div_log.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
      hΛ_nat.eventually_ge_atTop 1, hL_nat.eventually_gt_atTop 0,
      hLn2_lim (Iic_mem_nhds (_root_.div_pos one_pos
        (mul_pos (by norm_num : (0 : ℝ) < 8) (lt_max_of_lt_right zero_lt_one))))]
      with n hMn hΛn hLn hLn2
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (by
      by_contra hle; push Not at hle
      linarith [Real.log_nonpos (by positivity) (hle.trans zero_le_one)])
    have hexp_ge : (n : ℝ) ^ 2 ≤ Real.exp (divisorChainMainTerm (n : ℝ)) := by
      have hMn' : 2 * L n ≤ divisorChainMainTerm (n : ℝ) := (le_div_iff₀ hLn).1 hMn
      have hn_pos : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_right (by simpa [sq] using hn2_pos)
        (Nat.cast_nonneg n)
      exact (by rw [Real.exp_natCast_mul, Real.exp_log hn_pos] :
        (n : ℝ) ^ 2 = Real.exp (((2 : ℕ) : ℝ) * L n)).trans_le
        (Real.exp_le_exp.2 (by norm_num; linarith))
    have hS_bd : max S₀ 1 ≤ (1 / 8 : ℝ) * (1 / L n) * (n : ℝ) ^ 2 := by
      have hdiv : L n * (8 * max S₀ 1) ≤ (n : ℝ) ^ 2 := by
        have := (div_le_div_iff₀ hn2_pos
          (mul_pos (by norm_num : (0 : ℝ) < 8) (lt_max_of_lt_right zero_lt_one))).1 hLn2
        linarith
      calc max S₀ 1 ≤ (n : ℝ) ^ 2 / (8 * L n) := by
            rw [le_div_iff₀ (by positivity)]; linarith
        _ = (1 / 8 : ℝ) * (1 / L n) * (n : ℝ) ^ 2 := by ring
    dsimp only [q]
    exact (le_max_left S₀ 1).trans (hS_bd.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hΛn hLn.le)
        (by norm_num)) hexp_ge (by positivity)
      (mul_nonneg (by norm_num) (_root_.div_nonneg (by linarith) hLn.le))))
  have hm_real_atTop : Filter.Tendsto (fun n : ℕ ↦ ((n / 2 - 1 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop.comp
    (Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨2 * (b + 1), fun n hn ↦ by omega⟩)
  have htail3_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (1 + (n : ℝ) * Real.log (n : ℝ)) *
        Real.exp (divisorChainMainTerm ((n : ℝ) / 3) - divisorChainMainTerm (n : ℝ)) ≤
        (1 / 8 : ℝ) * q n := by
    filter_upwards [Filter.eventually_ge_atTop 1, hΛ_nat.eventually_ge_atTop 0,
      tendsto_natCast_atTop_atTop.eventually
        ((isLittleO_divisorChainMainTerm_div_tail (by norm_num : (2 : ℝ) < 3)).bound
          (by norm_num : (0 : ℝ) < 1 / 8))] with n hn1 hΛn0 hbd
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have h1_nonneg : 0 ≤ (1 + (n : ℝ) * Real.log (n : ℝ)) *
        Real.exp (divisorChainMainTerm ((n : ℝ) / 3) - divisorChainMainTerm (n : ℝ)) := by
      positivity
    have hq_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) :=
      _root_.div_nonneg hΛn0 hlog0
    rw [Real.norm_of_nonneg h1_nonneg, Real.norm_of_nonneg hq_nonneg] at hbd
    exact hbd
  have hquad_ev : ∀ᶠ x : ℝ in Filter.atTop,
      (16 * Real.log x / (x ^ 2 * Real.log 2)) /
        (1 - Real.exp (-divisorChainMainTermDeriv x)) ^ 2 ≤
        Real.log (Real.log x) / (2 * Real.log x) := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ),
      isLittleO_divisorChainMainTermDeriv_quad_rem.bound
        (by positivity : (0 : ℝ) < Real.log 2 / 32)] with x hx3 hbd
    have hLx : 1 < Real.log x := (log_log_pos_of_three_le hx3).2.1
    have hLLx : 0 < Real.log (Real.log x) := (log_log_pos_of_three_le hx3).2.2.1
    have hx0 : 0 ≤ x := by linarith
    have h1_nonneg : 0 ≤ (Real.log x / x ^ 2) /
        (1 - Real.exp (-divisorChainMainTermDeriv x)) ^ 2 := by positivity
    have h2_nonneg : 0 ≤ Real.log (Real.log x) / Real.log x := by positivity
    rw [Real.norm_of_nonneg h1_nonneg, Real.norm_of_nonneg h2_nonneg] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 16 / Real.log 2)
    calc (16 * Real.log x / (x ^ 2 * Real.log 2)) /
          (1 - Real.exp (-divisorChainMainTermDeriv x)) ^ 2
        = (16 / Real.log 2) *
            ((Real.log x / x ^ 2) / (1 - Real.exp (-divisorChainMainTermDeriv x)) ^ 2) := by
          ring
      _ ≤ (16 / Real.log 2) * (Real.log 2 / 32 * (Real.log (Real.log x) / Real.log x)) := hmul
      _ = Real.log (Real.log x) / (2 * Real.log x) := by field_simp [hc_pos.ne']; ring
  filter_upwards [Filter.eventually_ge_atTop (max 9 (4 * J₀ + 4)), hC₀'_ev,
    tendsto_nat_log_log_div_log (Iic_mem_nhds
      (lt_min (_root_.div_pos hc_pos hC₀'_pos) (by norm_num : (0 : ℝ) < 1 / 4))),
    hm_real_atTop.eventually_ge_atTop (2 * (J₀ : ℝ)),
    (tendsto_log_log_div_log.comp hm_real_atTop) (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
    hL_nat.eventually_ge_atTop (max 4 (2 * Real.log 4)), hΛ_nat.eventually_ge_atTop 1,
    hL_div_n (Iic_mem_nhds (_root_.div_pos hc_pos (by norm_num : (0 : ℝ) < 8))), hS₀_ev,
    htail3_ev, hm_real_atTop.eventually hquad_ev]
    with n hn hC₀' hq_small hm_ge hLLm hLn_ge hΛn_ge hL2_bd hS₀ htail3 hquad_m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let m := n / 2 - 1
  have hm_ge_n4 : (n : ℝ) / 4 ≤ (m : ℝ) := by
    linarith [show (n : ℝ) ≤ 4 * (m : ℝ) by exact_mod_cast (by omega : n ≤ 4 * (n / 2 - 1))]
  have hm_ge_J₀ : (J₀ : ℝ) ≤ (m : ℝ) := by linarith
  have hm_spec := (hJ₀_spec hm_ge_J₀).2.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [(hJ₀_spec hm_ge_J₀).1]
  have hLn4 : 4 ≤ L n := le_trans (le_max_left _ _) hLn_ge
  have hLn_log4 : 2 * Real.log 4 ≤ L n := le_trans (le_max_right _ _) hLn_ge
  have hLm_ge_half : L n / 2 ≤ Real.log (m : ℝ) :=
    (by linarith : L n / 2 ≤ L n - Real.log 4).trans <| by
      rw [← Real.log_div hn_pos.ne' (by norm_num)]
      exact Real.log_le_log (_root_.div_pos hn_pos (by norm_num)) hm_ge_n4
  have hLm_le_Ln : Real.log (m : ℝ) ≤ L n :=
    Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ n))
  have hLm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hC₀_le : C₀' * q n ≤ Real.log 2 :=
    (le_div_iff₀' hC₀'_pos).1 (hq_small.trans (min_le_left _ _))
  have hα_le_q : divisorChainMainTermDeriv (m : ℝ) ≤ q n := by
    have hL2_le : (L n) ^ 2 ≤ (Real.log 2 / 8) * (n : ℝ) := (div_le_iff₀ hn_pos).1 hL2_bd
    have hα_bd := ((le_div_iff₀' hm_pos).2 hm_spec.2.2).trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hLm_le_Ln (by positivity))
      (_root_.div_pos hn_pos (by norm_num)) hm_ge_n4)
    have h8_le : (2 / Real.log 2) * L n / ((n : ℝ) / 4) ≤ 1 / L n := by
      rw [show (2 / Real.log 2) * L n / ((n : ℝ) / 4) = (8 / Real.log 2) * L n / (n : ℝ) by ring,
        div_le_div_iff₀ hn_pos (by linarith)]
      have hL2_mul : (8 / Real.log 2) * L n ^ 2 ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hL2_le (by positivity)).trans_eq (by field_simp [hc_pos.ne'])
      nlinarith
    exact hα_bd.trans (h8_le.trans (div_le_div_of_nonneg_right hΛn_ge (by linarith)))
  have hK_le : ((⌊3 * (m : ℝ) * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)⌋₊ : ℕ) : ℝ) ≤
      (m : ℝ) / 2 := by
    have harg0 : 0 ≤ 3 * (m : ℝ) * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) := by
      have := (log_log_pos_of_three_le (by linarith [(hJ₀_spec hm_ge_J₀).1] : 3 ≤ (m : ℝ))).2.2.1
      positivity
    refine (Nat.floor_le harg0).trans ?_
    rw [show 3 * (m : ℝ) * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) =
      3 * (m : ℝ) * (Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_left hLLm (by linarith)).trans_eq (by ring)
  have hα_ge : Real.log (m : ℝ) / (m : ℝ) ≤ divisorChainMainTermDeriv (m : ℝ) :=
    (div_le_iff₀ hm_pos).2 (by rw [mul_comm]; exact hm_spec.2.1)
  have hK_alpha : Real.exp (-((((⌊3 * (m : ℝ) * Real.log (Real.log (m : ℝ)) /
      Real.log (m : ℝ)⌋₊ : ℕ) : ℝ) + 1) * divisorChainMainTermDeriv (m : ℝ))) ≤
      ((Real.log (m : ℝ)) ^ 3)⁻¹ := by
    have hK1_gt :=
      Nat.lt_floor_add_one (3 * (m : ℝ) * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ))
    have hprod_ge : 3 * Real.log (Real.log (m : ℝ)) ≤
        (((⌊3 * (m : ℝ) * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)⌋₊ : ℕ) : ℝ) + 1) *
          divisorChainMainTermDeriv (m : ℝ) :=
      (by field_simp [hm_pos.ne', hLm_pos.ne'] : 3 * Real.log (Real.log (m : ℝ)) =
        (3 * (m : ℝ) * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)) *
          (Real.log (m : ℝ) / (m : ℝ))).trans_le
        (mul_le_mul hK1_gt.le hα_ge (_root_.div_nonneg hLm_pos.le hm_pos.le) (by positivity))
    exact (Real.exp_le_exp.2 (by norm_num; linarith :
      -((((⌊_⌋₊ : ℕ) : ℝ) + 1) * divisorChainMainTermDeriv (m : ℝ)) ≤
        -(((3 : ℕ) : ℝ) * Real.log (Real.log (m : ℝ))))).trans_eq
      (by rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hLm_pos 3)])
  have hLm3_le_q : ((Real.log (m : ℝ)) ^ 3)⁻¹ ≤ q n := by
    have h1 := (inv_anti₀ (pow_pos (by linarith) 3)
      (pow_le_pow_left₀ (by linarith) hLm_ge_half 3)).trans_eq
      (by ring : ((L n / 2) ^ 3)⁻¹ = 8 / (L n) ^ 3)
    have h2 : 8 / (L n) ^ 3 ≤ 1 / L n := by
      have hsq : 8 ≤ L n ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (pow_pos (by linarith) 3) (by linarith)]; nlinarith
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right hΛn_ge (by linarith)))
  have hB_le_q : 2 * (8 * Real.log (m : ℝ) / ((m : ℝ) ^ 2 * Real.log 2)) /
      (1 - Real.exp (-divisorChainMainTermDeriv (m : ℝ))) ^ 2 ≤ q n := by
    have hLLm_pos :=
      (log_log_pos_of_three_le (by linarith [(hJ₀_spec hm_ge_J₀).1] : 3 ≤ (m : ℝ))).2.2.1
    rw [show 2 * (8 * Real.log (m : ℝ) / ((m : ℝ) ^ 2 * Real.log 2)) =
      16 * Real.log (m : ℝ) / ((m : ℝ) ^ 2 * Real.log 2) by ring]
    exact hquad_m.trans (div_le_div₀ (by linarith) (Real.log_le_log hLm_pos hLm_le_Ln)
      (by linarith) (by linarith))
  exact ⟨by omega, by omega, by omega, by linarith, hK_le, hC₀', hC₀_le, hα_le_q,
    hq_small.trans (min_le_right _ _), hS₀, htail3, hK_alpha, hLm3_le_q, hB_le_q⟩

private lemma chainGrowth_upper_step {n J₀ : ℕ} {C₀' S₀ C₁ C : ℝ}
    (hJ₀ : 100 ≤ J₀) (hS₀_eq : S₀ = ∑ j ∈ Finset.range J₀, (divisorChainCount j : ℝ))
    (hC_pos : 0 < C)
    (hderiv_pos : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ 0 < divisorChainMainTermDeriv x)
    (hderiv2_neg : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ divisorChainMainTermDeriv2 x < 0)
    (hthr : ChainStepHyp J₀ C₀' S₀ n) (hC₁_bd : C₀' + 4 ≤ C₁)
    (hErr_diff : C₁ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
      C * (mainTermErr (n : ℝ) - mainTermErr ((n : ℝ) / 2)))
    (hih_half : ∀ {j : ℕ}, J₀ ≤ j → j ≤ n / 2 →
      (divisorChainCount j : ℝ) ≤
        Real.exp (divisorChainMainTerm (j : ℝ) + C * mainTermErr ((n : ℝ) / 2))) :
    Real.log (divisorChainCount n : ℝ) ≤
      divisorChainMainTerm (n : ℝ) + C * mainTermErr (n : ℝ) := by
  rcases hthr with
    ⟨hn9, hn4J, hn3J, hm2_ge, _, hC₀'_n, _, hα_le_q, _, hS₀_le, htail3_le, _, _, _⟩
  let m : ℕ := n / 2 - 1
  let α : ℝ := divisorChainMainTermDeriv (m : ℝ)
  let r : ℝ := Real.exp (-α)
  let qn : ℝ := Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
  have hα_pos : 0 < α := (hderiv_pos (by linarith : (J₀ : ℝ) ≤ (m : ℝ))).2
  have hr_pos : 0 < r := Real.exp_pos (-α)
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hα_pos)
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt_one
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith [(log_log_pos_of_three_le hn3).2.1]
  have hΛ_pos : 0 < Real.log (Real.log (n : ℝ)) := (log_log_pos_of_three_le hn3).2.2.1
  have hq_nonneg : 0 ≤ qn := _root_.div_nonneg hΛ_pos.le hL_pos.le
  have hf_pos : (0 : ℝ) < (divisorChainCount n : ℝ) := by exact_mod_cast divisorChainCount_pos n
  have hfn_eq : (divisorChainCount n : ℝ) =
      S₀ + (∑ j ∈ Finset.Icc J₀ m, (divisorChainCount j : ℝ)) +
      (1 + ∑ d ∈ Finset.Icc 3 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ)) := by
    have hIcc_split : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco_eq : Finset.Ico J₀ (m + 1) = Finset.Icc J₀ m := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hrange_split : ∑ j ∈ Finset.range (n / 2), (divisorChainCount j : ℝ) =
        S₀ + ∑ j ∈ Finset.Icc J₀ m, (divisorChainCount j : ℝ) := by
      rw [hS₀_eq, show n / 2 = m + 1 by dsimp only [m]; omega,
        ← Finset.sum_range_add_sum_Ico _ (by omega : J₀ ≤ m + 1), hIco_eq]
    have hcast : (divisorChainCount n : ℝ) =
        1 + ∑ d ∈ Finset.Icc 2 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ) := by
      exact_mod_cast divisorChainCount_eq_one_add_sum n (by omega)
    rw [hcast, hIcc_split, Finset.sum_insert (by simp), hrange_split]; ring
  have hpiece2 : ∑ j ∈ Finset.Icc J₀ m, (divisorChainCount j : ℝ) ≤
      Real.exp (C * mainTermErr ((n : ℝ) / 2)) *
        (Real.exp (divisorChainMainTerm (m : ℝ)) / (1 - r)) := by
    have hterm : ∀ j ∈ Finset.Icc J₀ m, (divisorChainCount j : ℝ) ≤
        Real.exp (C * mainTermErr ((n : ℝ) / 2)) *
          Real.exp (divisorChainMainTerm (m : ℝ)) * r ^ (m - j) := by
      intro j hj; rcases Finset.mem_Icc.1 hj with ⟨hjJ, hjm⟩
      have hconc := divisorChainMainTerm_concave_on_ge hderiv2_neg
        (by exact_mod_cast hjJ : (J₀ : ℝ) ≤ (j : ℝ)) (by exact_mod_cast hjm : (j : ℝ) ≤ (m : ℝ))
      have hexp_conc : Real.exp (divisorChainMainTerm (j : ℝ)) ≤
          Real.exp (divisorChainMainTerm (m : ℝ)) * r ^ (m - j) := by
        calc Real.exp (divisorChainMainTerm (j : ℝ))
            ≤ Real.exp (divisorChainMainTerm (m : ℝ) - ((m : ℝ) - (j : ℝ)) * α) :=
              Real.exp_le_exp.2 hconc
          _ = Real.exp (divisorChainMainTerm (m : ℝ)) *
                Real.exp (((m - j : ℕ) : ℝ) * (-α)) := by
              rw [Nat.cast_sub hjm, sub_eq_add_neg, Real.exp_add]; congr 1; ring_nf
          _ = Real.exp (divisorChainMainTerm (m : ℝ)) * r ^ (m - j) := by
              rw [← Real.exp_natCast_mul]
      calc (divisorChainCount j : ℝ)
          ≤ Real.exp (divisorChainMainTerm (j : ℝ) + C * mainTermErr ((n : ℝ) / 2)) :=
            hih_half hjJ (by dsimp only [m] at hjm; omega)
        _ = Real.exp (C * mainTermErr ((n : ℝ) / 2)) *
              Real.exp (divisorChainMainTerm (j : ℝ)) := by
            rw [Real.exp_add, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp_conc (Real.exp_pos _).le
        _ = _ := by ring
    have hsum_r : ∑ j ∈ Finset.Icc J₀ m, r ^ (m - j) ≤ 1 / (1 - r) := by
      have hinj : Set.InjOn (m - ·) (Finset.Icc J₀ m) := by
        intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab; omega
      have hsub : (Finset.Icc J₀ m).image (m - ·) ⊆ Finset.range (m + 1) := by
        intro k hk; rcases Finset.mem_image.1 hk with ⟨j, hj, rfl⟩
        exact Finset.mem_range.2 (by have := (Finset.mem_Icc.1 hj).2; omega)
      calc ∑ j ∈ Finset.Icc J₀ m, r ^ (m - j)
          = ∑ k ∈ (Finset.Icc J₀ m).image (m - ·), r ^ k := (Finset.sum_image hinj).symm
        _ ≤ ∑ k ∈ Finset.range (m + 1), r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr_pos.le _
        _ ≤ 1 / (1 - r) := geom_sum_le_inv_one_sub hr_pos.le hr_lt_one (m + 1)
    calc ∑ j ∈ Finset.Icc J₀ m, (divisorChainCount j : ℝ)
        ≤ Real.exp (C * mainTermErr ((n : ℝ) / 2)) *
            Real.exp (divisorChainMainTerm (m : ℝ)) * ∑ j ∈ Finset.Icc J₀ m, r ^ (m - j) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = _ := by ring
  have hpiece3 :
      1 + ∑ d ∈ Finset.Icc 3 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ) ≤
        (1 / 8 : ℝ) * qn * Real.exp (divisorChainMainTerm (n : ℝ)) *
          Real.exp (C * mainTermErr ((n : ℝ) / 2)) := by
    have hn3_J : J₀ ≤ n / 3 := by omega
    have hf3_pos : (1 : ℝ) ≤ (divisorChainCount (n / 3) : ℝ) := by
      exact_mod_cast divisorChainCount_pos (n / 3)
    have hsum_d :
        ∑ d ∈ Finset.Icc 3 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ) ≤
          ((n : ℝ) * Real.log (n : ℝ)) * (divisorChainCount (n / 3) : ℝ) := by
      have hterm_d : ∀ d ∈ Finset.Icc 3 n,
          ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ) ≤
            ((n : ℝ) * (d : ℝ)⁻¹) * (divisorChainCount (n / 3) : ℝ) := by
        intro d hd; have hd3 : 3 ≤ d := (Finset.mem_Icc.1 hd).1
        have hnd_le : n / d ≤ n / 3 := Nat.div_le_div_left hd3 (by omega)
        have hle_nd : ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ) ≤
            ((n / d : ℕ) : ℝ) * (divisorChainCount (n / 3) : ℝ) := by
          calc ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ)
              ≤ ∑ _j ∈ Finset.range (n / d), (divisorChainCount (n / 3) : ℝ) :=
                Finset.sum_le_sum fun j hj ↦ by
                  have hj_lt : j < n / d := Finset.mem_range.1 hj
                  exact_mod_cast divisorChainCount_monotone (by omega : j ≤ n / 3)
            _ = _ := by simp
        exact hle_nd.trans (mul_le_mul_of_nonneg_right
          (by rw [← div_eq_mul_inv]; exact Nat.cast_div_le) (Nat.cast_nonneg _))
      calc ∑ d ∈ Finset.Icc 3 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ)
          ≤ ∑ d ∈ Finset.Icc 3 n, ((n : ℝ) * (d : ℝ)⁻¹) * (divisorChainCount (n / 3) : ℝ) :=
            Finset.sum_le_sum hterm_d
        _ = (n : ℝ) * (∑ d ∈ Finset.Icc 3 n, (d : ℝ)⁻¹) * (divisorChainCount (n / 3) : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (harmonic_tail_le_log (by omega)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hf3_bound : (divisorChainCount (n / 3) : ℝ) ≤
        Real.exp (divisorChainMainTerm ((n : ℝ) / 3)) *
          Real.exp (C * mainTermErr ((n : ℝ) / 2)) := by
      have hM3_mono := divisorChainMainTerm_mono_on_ge hderiv_pos
        (by exact_mod_cast hn3_J : (J₀ : ℝ) ≤ ((n / 3 : ℕ) : ℝ))
        (Nat.cast_div_le : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3)
      calc (divisorChainCount (n / 3) : ℝ)
          ≤ Real.exp (divisorChainMainTerm ((n / 3 : ℕ) : ℝ) + C * mainTermErr ((n : ℝ) / 2)) :=
            hih_half hn3_J (Nat.div_le_div_left (by omega) (by omega))
        _ = Real.exp (divisorChainMainTerm ((n / 3 : ℕ) : ℝ)) *
              Real.exp (C * mainTermErr ((n : ℝ) / 2)) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hM3_mono) (Real.exp_pos _).le
    calc 1 + ∑ d ∈ Finset.Icc 3 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ)
        ≤ (1 + (n : ℝ) * Real.log (n : ℝ)) * (divisorChainCount (n / 3) : ℝ) := by nlinarith
      _ ≤ (1 + (n : ℝ) * Real.log (n : ℝ)) *
            (Real.exp (divisorChainMainTerm ((n : ℝ) / 3)) *
              Real.exp (C * mainTermErr ((n : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hf3_bound (by positivity)
      _ = ((1 + (n : ℝ) * Real.log (n : ℝ)) *
            Real.exp (divisorChainMainTerm ((n : ℝ) / 3) - divisorChainMainTerm (n : ℝ))) *
            Real.exp (divisorChainMainTerm (n : ℝ)) *
            Real.exp (C * mainTermErr ((n : ℝ) / 2)) := by
          rw [Real.exp_sub]; field_simp [(Real.exp_pos (divisorChainMainTerm (n : ℝ))).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right htail3_le (Real.exp_pos _).le) (Real.exp_pos _).le
  have hMn_le_m : Real.exp (divisorChainMainTerm (n : ℝ)) ≤
      2 * (Real.exp (divisorChainMainTerm (m : ℝ)) / (1 - r)) := by
    have hexp := Real.exp_le_exp.2 (by linarith [(abs_le.1 hC₀'_n).1,
      (log_inv_one_sub_exp_neg_bounds hα_pos).1] :
      divisorChainMainTerm (n : ℝ) - Real.log 2 ≤
        divisorChainMainTerm (m : ℝ) + Real.log (1 / (1 - r)))
    rw [Real.exp_sub, Real.exp_add, Real.exp_log two_pos,
      Real.exp_log (one_div_pos.2 h1r_pos)] at hexp
    linarith [show Real.exp (divisorChainMainTerm (m : ℝ)) * (1 / (1 - r)) =
      Real.exp (divisorChainMainTerm (m : ℝ)) / (1 - r) by ring]
  have hpiece1 : S₀ ≤ (1 / 8 : ℝ) * qn * Real.exp (divisorChainMainTerm (n : ℝ)) *
        Real.exp (C * mainTermErr ((n : ℝ) / 2)) := by
    have hn2_ge3 : (3 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
      linarith
    have hexp_ge_one := Real.one_le_exp
      (mul_nonneg hC_pos.le (log_log_pos_of_three_le hn2_ge3).2.2.2.le)
    exact (mul_one _).symm.trans_le (mul_le_mul hS₀_le hexp_ge_one zero_le_one (by positivity))
  have hfn_le : (divisorChainCount n : ℝ) ≤
      (1 + (1 / 2 : ℝ) * qn) * Real.exp (C * mainTermErr ((n : ℝ) / 2)) *
        (Real.exp (divisorChainMainTerm (m : ℝ)) / (1 - r)) := by
    have h13 :
        S₀ + (1 + ∑ d ∈ Finset.Icc 3 n,
            ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ)) ≤
          ((1 / 2 : ℝ) * qn) * Real.exp (C * mainTermErr ((n : ℝ) / 2)) *
            (Real.exp (divisorChainMainTerm (m : ℝ)) / (1 - r)) := by
      calc _ ≤ (1 / 4 : ℝ) * qn * Real.exp (C * mainTermErr ((n : ℝ) / 2)) *
              Real.exp (divisorChainMainTerm (n : ℝ)) := by linarith
        _ ≤ (1 / 4 : ℝ) * qn * Real.exp (C * mainTermErr ((n : ℝ) / 2)) *
              (2 * (Real.exp (divisorChainMainTerm (m : ℝ)) / (1 - r))) :=
            mul_le_mul_of_nonneg_left hMn_le_m (by positivity)
        _ = _ := by ring
    rw [hfn_eq]; linarith
  have hlog_step := Real.log_le_log hf_pos hfn_le
  rw [Real.log_mul (mul_pos (by linarith) (Real.exp_pos _)).ne'
      (_root_.div_pos (Real.exp_pos _) h1r_pos).ne',
    Real.log_mul (by linarith : 0 < 1 + (1 / 2 : ℝ) * qn).ne' (Real.exp_pos _).ne',
    Real.log_div (Real.exp_pos _).ne' h1r_pos.ne', Real.log_exp, Real.log_exp] at hlog_step
  have hlog_1q : Real.log (1 + (1 / 2 : ℝ) * qn) ≤ (1 / 2 : ℝ) * qn := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (1 / 2 : ℝ) * qn)]
  have hlog_1r : -Real.log (1 - r) ≤ Real.log (1 / α) + α := by
    have := (log_inv_one_sub_exp_neg_bounds hα_pos).2; rwa [one_div, Real.log_inv] at this
  have hC₀_hi := (abs_le.1 hC₀'_n).2
  have hC₁_le : C₀' * qn + (1 / 2 : ℝ) * qn + qn ≤ C₁ * qn := by nlinarith
  linarith

private lemma sum_sub_range_le_divisorChainCount {m K n : ℕ} (hKm : K ≤ m) (hm2 : m + 1 ≤ n / 2)
    (hn2 : 2 ≤ n) :
    ∑ k ∈ Finset.range (K + 1), (divisorChainCount (m - k) : ℝ) ≤ (divisorChainCount n : ℝ) := by
  have hinj : Set.InjOn (m - ·) (Finset.range (K + 1)) := by
    intro a ha b hb hab
    have ha_m : a ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)).trans hKm
    have hb_m : b ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)).trans hKm
    dsimp only at hab; omega
  have himg : (Finset.range (K + 1)).image (m - ·) ⊆ Finset.range (n / 2) := by
    intro j hj; rcases Finset.mem_image.1 hj with ⟨k, hk, rfl⟩
    exact Finset.mem_range.2 (by omega)
  have hsingle : ∑ j ∈ Finset.range (n / 2), (divisorChainCount j : ℝ) ≤
      ∑ d ∈ Finset.Icc 2 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ) :=
    Finset.single_le_sum (f := fun d ↦ ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ))
      (fun d _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (Finset.mem_Icc.2 ⟨le_rfl, hn2⟩)
  have hcast_nat : (divisorChainCount n : ℝ) =
      1 + ∑ d ∈ Finset.Icc 2 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ) := by
    exact_mod_cast divisorChainCount_eq_one_add_sum n (by omega)
  calc ∑ k ∈ Finset.range (K + 1), (divisorChainCount (m - k) : ℝ)
      = ∑ j ∈ (Finset.range (K + 1)).image (m - ·), (divisorChainCount j : ℝ) :=
        (Finset.sum_image (f := fun j ↦ (divisorChainCount j : ℝ)) hinj).symm
    _ ≤ ∑ j ∈ Finset.range (n / 2), (divisorChainCount j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ Nat.cast_nonneg _
    _ ≤ ∑ d ∈ Finset.Icc 2 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ) := hsingle
    _ ≤ 1 + ∑ d ∈ Finset.Icc 2 n, ∑ j ∈ Finset.range (n / d), (divisorChainCount j : ℝ) :=
        le_add_of_nonneg_of_le zero_le_one le_rfl
    _ = (divisorChainCount n : ℝ) := hcast_nat.symm

private lemma chainGrowth_lower_step {n J₀ : ℕ} {C₀' S₀ C₁ C : ℝ}
    (hJ₀ : 100 ≤ J₀)
    (hderiv_pos : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ 0 < divisorChainMainTermDeriv x)
    (hderiv2_bd : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x →
      1 < x ∧ divisorChainMainTermDeriv2 x < 0 ∧
        -divisorChainMainTermDeriv2 x ≤ 2 * Real.log x / (x ^ 2 * Real.log 2))
    (hthr : ChainStepHyp J₀ C₀' S₀ n) (hC₁_bd : C₀' + 4 ≤ C₁)
    (hErr_diff : C₁ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
      C * (mainTermErr (n : ℝ) - mainTermErr ((n : ℝ) / 2)))
    (hih_half : ∀ {j : ℕ}, J₀ ≤ j → j ≤ n / 2 →
      Real.exp (divisorChainMainTerm (j : ℝ) - C * mainTermErr ((n : ℝ) / 2)) ≤
        (divisorChainCount j : ℝ)) :
    divisorChainMainTerm (n : ℝ) - C * mainTermErr (n : ℝ) ≤
      Real.log (divisorChainCount n : ℝ) := by
  rcases hthr with
    ⟨hn9, _, _, hm2_ge, hK_le, hC₀'_n, _, _, hq_quarter, _, _, hK_alpha, hLm3_le_q, hB_le_q⟩
  let m : ℕ := n / 2 - 1
  let K : ℕ := ⌊3 * (m : ℝ) * Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)⌋₊
  let α : ℝ := divisorChainMainTermDeriv (m : ℝ)
  let B : ℝ := 8 * Real.log (m : ℝ) / ((m : ℝ) ^ 2 * Real.log 2)
  let r : ℝ := Real.exp (-α); let qn : ℝ := Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
  have hα_pos : 0 < α := (hderiv_pos
    (by linarith only [hm2_ge, show (0 : ℝ) ≤ (J₀ : ℝ) by positivity] : (J₀ : ℝ) ≤ (m : ℝ))).2
  have hr_pos : 0 < r := Real.exp_pos (-α)
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hα_pos)
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt_one
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith [(log_log_pos_of_three_le hn3).2.1]
  have hΛ_pos : 0 < Real.log (Real.log (n : ℝ)) := (log_log_pos_of_three_le hn3).2.2.1
  have hq_nonneg : 0 ≤ qn := _root_.div_nonneg hΛ_pos.le hL_pos.le
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hK_le_m : K ≤ m :=
    Nat.cast_le.1 (hK_le.trans (by linarith only [hm0] : (m : ℝ) / 2 ≤ (m : ℝ)))
  have hsum_sub : ∑ k ∈ Finset.range (K + 1), (divisorChainCount (m - k) : ℝ) ≤
      (divisorChainCount n : ℝ) :=
    sum_sub_range_le_divisorChainCount hK_le_m (by dsimp only [m]; omega) (by omega)
  have hterm_lo : ∀ k ∈ Finset.range (K + 1),
      Real.exp (-C * mainTermErr ((n : ℝ) / 2)) * Real.exp (divisorChainMainTerm (m : ℝ)) *
        (r ^ k - B * (k : ℝ) ^ 2 * r ^ k) ≤ (divisorChainCount (m - k) : ℝ) := by
    intro k hk
    have hkm : (k : ℝ) ≤ (m : ℝ) / 2 :=
      (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk) : (k : ℝ) ≤ K).trans hK_le
    have hk_m_nat : k ≤ m :=
      Nat.cast_le.1 (hkm.trans (by linarith only [hm0] : (m : ℝ) / 2 ≤ (m : ℝ)))
    have hmk_J : J₀ ≤ m - k := by
      have : (J₀ : ℝ) ≤ ((m - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk_m_nat]; linarith only [hm2_ge, hkm]
      exact_mod_cast this
    have hM_lo := divisorChainMainTerm_sub_quad_ge (C := 2 / Real.log 2) (by positivity)
      (fun hx ↦ ⟨(hderiv2_bd hx).1, (hderiv2_bd hx).2.2.trans_eq (by ring)⟩)
      hm2_ge (Nat.cast_nonneg k) hkm
    rw [← Nat.cast_sub hk_m_nat,
      show 4 * (2 / Real.log 2) * Real.log (m : ℝ) / (m : ℝ) ^ 2 =
        8 * Real.log (m : ℝ) / ((m : ℝ) ^ 2 * Real.log 2) by ring] at hM_lo
    have hexp_mk : Real.exp (divisorChainMainTerm (m : ℝ)) * (r ^ k - B * (k : ℝ) ^ 2 * r ^ k) ≤
        Real.exp (divisorChainMainTerm ((m - k : ℕ) : ℝ)) := by
      have hrk : r ^ k = Real.exp (-((k : ℝ) * α)) := by
        dsimp only [r]; rw [← Real.exp_natCast_mul]; ring_nf
      have h1B : 1 - B * (k : ℝ) ^ 2 ≤ Real.exp (-(B * (k : ℝ) ^ 2)) := by
        linarith only [Real.add_one_le_exp (-(B * (k : ℝ) ^ 2))]
      calc Real.exp (divisorChainMainTerm (m : ℝ)) * (r ^ k - B * (k : ℝ) ^ 2 * r ^ k)
          = Real.exp (divisorChainMainTerm (m : ℝ)) * r ^ k * (1 - B * (k : ℝ) ^ 2) := by ring
        _ ≤ Real.exp (divisorChainMainTerm (m : ℝ)) * Real.exp (-((k : ℝ) * α)) *
              Real.exp (-(B * (k : ℝ) ^ 2)) := by
            rw [← hrk]; exact mul_le_mul_of_nonneg_left h1B (by positivity)
        _ = Real.exp (divisorChainMainTerm (m : ℝ) - (k : ℝ) * α - B * (k : ℝ) ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 hM_lo
    calc Real.exp (-C * mainTermErr ((n : ℝ) / 2)) * Real.exp (divisorChainMainTerm (m : ℝ)) *
          (r ^ k - B * (k : ℝ) ^ 2 * r ^ k)
        = Real.exp (-C * mainTermErr ((n : ℝ) / 2)) *
            (Real.exp (divisorChainMainTerm (m : ℝ)) *
              (r ^ k - B * (k : ℝ) ^ 2 * r ^ k)) := by ring
      _ ≤ Real.exp (-C * mainTermErr ((n : ℝ) / 2)) *
            Real.exp (divisorChainMainTerm ((m - k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_mk (Real.exp_pos _).le
      _ = Real.exp (divisorChainMainTerm ((m - k : ℕ) : ℝ) -
            C * mainTermErr ((n : ℝ) / 2)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (divisorChainCount (m - k) : ℝ) := hih_half hmk_J (by dsimp only [m]; omega)
  let δ : ℝ := ((Real.log (m : ℝ)) ^ 3)⁻¹ + 2 * B / (1 - r) ^ 2
  have hδ_le_2q : δ ≤ 2 * qn := by dsimp only [δ]; linarith only [hLm3_le_q, hB_le_q]
  have hδ_half : δ ≤ 1 / 2 := by linarith only [hδ_le_2q, hq_quarter]
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by
    have : (100 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
    linarith only [this, hm2_ge]
  have hδ_nonneg : 0 ≤ δ := by
    have := (log_log_pos_of_three_le hm3).2.1
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    dsimp only [δ]; positivity
  have hgeom_sum :
      (1 - δ) / (1 - r) ≤ ∑ k ∈ Finset.range (K + 1), (r ^ k - B * (k : ℝ) ^ 2 * r ^ k) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq_div hr_lt_one.ne (K + 1)]
    simp_rw [mul_assoc B]; rw [← Finset.mul_sum]
    have hrK1 : r ^ (K + 1) ≤ ((Real.log (m : ℝ)) ^ 3)⁻¹ := by
      have : r ^ (K + 1) = Real.exp (-(((K : ℝ) + 1) * α)) := by
        dsimp only [r]; rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      rwa [this]
    have hB_mul : B * ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * r ^ k ≤
        (2 * B / (1 - r) ^ 2) / (1 - r) := by
      have hB0 : 0 ≤ B := by dsimp only [B]; positivity
      calc B * ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * r ^ k
          ≤ B * (2 / (1 - r) ^ 3) :=
            mul_le_mul_of_nonneg_left (sum_sq_mul_pow_le hr_pos.le hr_lt_one (K + 1)) hB0
        _ = (2 * B / (1 - r) ^ 2) / (1 - r) := by field_simp [h1r_pos.ne']
    calc (1 - δ) / (1 - r)
        = (1 - ((Real.log (m : ℝ)) ^ 3)⁻¹) / (1 - r) - (2 * B / (1 - r) ^ 2) / (1 - r) := by
          dsimp only [δ]; ring
      _ ≤ (1 - r ^ (K + 1)) / (1 - r) -
            B * ∑ k ∈ Finset.range (K + 1), (k : ℝ) ^ 2 * r ^ k :=
          sub_le_sub (div_le_div_of_nonneg_right (by linarith only [hrK1]) h1r_pos.le) hB_mul
  have h1δ_pos : 0 < 1 - δ := by linarith only [hδ_half]
  have hfrac_ge : (1 - δ) / α ≤ (1 - δ) / (1 - r) :=
    div_le_div_of_nonneg_left h1δ_pos.le h1r_pos
      (by dsimp only [r]; linarith only [Real.add_one_le_exp (-α)])
  have hfn_ge : Real.exp (-C * mainTermErr ((n : ℝ) / 2)) *
      Real.exp (divisorChainMainTerm (m : ℝ)) * ((1 - δ) / α) ≤ (divisorChainCount n : ℝ) := by
    calc Real.exp (-C * mainTermErr ((n : ℝ) / 2)) *
          Real.exp (divisorChainMainTerm (m : ℝ)) * ((1 - δ) / α)
        ≤ Real.exp (-C * mainTermErr ((n : ℝ) / 2)) * Real.exp (divisorChainMainTerm (m : ℝ)) *
            ∑ k ∈ Finset.range (K + 1), (r ^ k - B * (k : ℝ) ^ 2 * r ^ k) :=
          mul_le_mul_of_nonneg_left (hfrac_ge.trans hgeom_sum) (by positivity)
      _ = ∑ k ∈ Finset.range (K + 1), Real.exp (-C * mainTermErr ((n : ℝ) / 2)) *
            Real.exp (divisorChainMainTerm (m : ℝ)) * (r ^ k - B * (k : ℝ) ^ 2 * r ^ k) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (K + 1), (divisorChainCount (m - k) : ℝ) :=
          Finset.sum_le_sum hterm_lo
      _ ≤ (divisorChainCount n : ℝ) := hsum_sub
  have hlog_step := Real.log_le_log (by positivity) hfn_ge
  rw [Real.log_mul (by positivity) (_root_.div_pos h1δ_pos hα_pos).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_div h1δ_pos.ne' hα_pos.ne', Real.log_exp, Real.log_exp] at hlog_step
  have hlog_1δ : -(4 * qn) ≤ Real.log (1 - δ) := by
    linarith only [log_one_sub_ge_neg_two_mul hδ_nonneg hδ_half, hδ_le_2q]
  have hC₀_lo := (abs_le.1 hC₀'_n).1
  have hlog_α : Real.log α = -Real.log (1 / α) := by rw [one_div, Real.log_inv, neg_neg]
  have hC₁_le : C₀' * qn + 4 * qn ≤ C₁ * qn := by
    have := mul_le_mul_of_nonneg_right hC₁_bd hq_nonneg; linarith only [this]
  linarith only [hlog_step, hlog_1δ, hC₀_lo, hlog_α, hC₁_le, hErr_diff]

/-! ### 4. Main asymptotic theorems and linear-drift obstruction -/

/-- **Main asymptotic bound (`O((log log n)^2)`)**: there exists `C > 0` such that for every
`n ≥ 3`,
`|Real.log (divisorChainCount n : ℝ) - divisorChainMainTerm (n : ℝ)| ≤`
`C * (Real.log (Real.log (n : ℝ))) ^ 2`. -/
theorem exists_abs_log_divisorChainCount_sub_le :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n →
      |Real.log (divisorChainCount n : ℝ) - divisorChainMainTerm (n : ℝ)| ≤
        C * (Real.log (Real.log (n : ℝ))) ^ 2 := by
  have hc_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_log zero_lt_two Real.exp_one_gt_two).trans_eq (Real.log_exp 1)
  have hlt_ratio : (7 / 5 : ℝ) < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hc_pos]
    have hpow : Real.log ((2 : ℝ) ^ 7) < Real.log ((3 : ℝ) ^ 5) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  have hEv_all : ∀ᶠ x : ℝ in Filter.atTop,
      (100 : ℝ) ≤ x ∧
      (0 < divisorChainMainTermDeriv x ∧ Real.log x ≤ x * divisorChainMainTermDeriv x ∧
        x * divisorChainMainTermDeriv x ≤ (2 / Real.log 2) * Real.log x) ∧
      (divisorChainMainTermDeriv2 x < 0 ∧
        -divisorChainMainTermDeriv2 x ≤ 2 * Real.log x / (x ^ 2 * Real.log 2)) ∧
      (7 / 5 : ℝ) * Real.log x ≤ divisorChainMainTerm x - divisorChainMainTerm (x / 3) := by
    filter_upwards [Filter.eventually_ge_atTop (100 : ℝ),
      eventually_divisorChainMainTermDeriv_pos,
      eventually_le_mul_divisorChainMainTermDeriv ((one_lt_div hc_pos).2 hc_lt1),
      eventually_mul_divisorChainMainTermDeriv_le (div_lt_div_of_pos_right one_lt_two hc_pos),
      eventually_divisorChainMainTermDeriv2_neg,
      eventually_neg_divisorChainMainTermDeriv2_le (div_lt_div_of_pos_right one_lt_two hc_pos),
      eventually_mul_le_divisorChainMainTerm_sub (by norm_num : (0 : ℝ) < 3) hlt_ratio] with
      x hx100 hdp hdl hdu hd2n hd2b hsub
    refine ⟨hx100, ⟨hdp, ?_, hdu⟩, ⟨hd2n, hd2b.trans_eq (by ring)⟩, hsub⟩
    rwa [one_mul] at hdl
  rcases Filter.eventually_atTop.1 hEv_all with ⟨B₀, hB₀⟩
  let J₀ : ℕ := max 100 ⌈B₀⌉₊
  have hJ₀ : 100 ≤ J₀ := le_max_left 100 ⌈B₀⌉₊
  have hJ₀_spec : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → (100 : ℝ) ≤ x ∧
      (0 < divisorChainMainTermDeriv x ∧ Real.log x ≤ x * divisorChainMainTermDeriv x ∧
        x * divisorChainMainTermDeriv x ≤ (2 / Real.log 2) * Real.log x) ∧
      (divisorChainMainTermDeriv2 x < 0 ∧
        -divisorChainMainTermDeriv2 x ≤ 2 * Real.log x / (x ^ 2 * Real.log 2)) ∧
      (7 / 5 : ℝ) * Real.log x ≤ divisorChainMainTerm x - divisorChainMainTerm (x / 3) :=
    fun hx ↦ hB₀ _ ((Nat.le_ceil B₀).trans ((Nat.cast_le.2 (le_max_right 100 ⌈B₀⌉₊)).trans hx))
  rcases eventually_divisorChainMainTerm_half_step with ⟨C₀', hC₀'_pos, hC₀'_ev⟩
  let S₀ : ℝ := ∑ j ∈ Finset.range J₀, (divisorChainCount j : ℝ)
  rcases Filter.eventually_atTop.1
    (eventually_induction_thresholds J₀ C₀' S₀ hC₀'_pos hC₀'_ev hJ₀_spec) with ⟨N₀, hN₀⟩
  have hderiv_pos : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ 0 < divisorChainMainTermDeriv x :=
    fun hx ↦ ⟨by linarith [(hJ₀_spec hx).1], (hJ₀_spec hx).2.1.1⟩
  have hderiv2_bd : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x →
      1 < x ∧ divisorChainMainTermDeriv2 x < 0 ∧
        -divisorChainMainTermDeriv2 x ≤ 2 * Real.log x / (x ^ 2 * Real.log 2) :=
    fun hx ↦ ⟨by linarith [(hJ₀_spec hx).1], (hJ₀_spec hx).2.2.1⟩
  have hderiv2_neg : ∀ {x : ℝ}, (J₀ : ℝ) ≤ x → 1 < x ∧ divisorChainMainTermDeriv2 x < 0 :=
    fun hx ↦ ⟨(hderiv2_bd hx).1, (hderiv2_bd hx).2.1⟩
  let C₁ : ℝ := C₀' + 4
  have hN₀_gt3 : 3 < N₀ := by have := (hN₀ N₀ le_rfl).1; omega
  let ratio : ℕ → ℝ := fun k ↦
    |Real.log (divisorChainCount k : ℝ) - divisorChainMainTerm (k : ℝ)| / mainTermErr (k : ℝ)
  let C : ℝ := max (C₁ / Real.log 2)
    ((Finset.Ico 3 N₀).sup' ⟨3, Finset.mem_Ico.2 ⟨le_rfl, hN₀_gt3⟩⟩ ratio)
  have hC_pos : 0 < C := lt_of_lt_of_le (_root_.div_pos (by linarith) hc_pos) (le_max_left _ _)
  have hC_ge_C₁ : C₁ / Real.log 2 ≤ C := le_max_left _ _
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn_lt : n < N₀
    · exact (div_le_iff₀
        (log_log_pos_of_three_le (by exact_mod_cast hn : (3 : ℝ) ≤ (n : ℝ))).2.2.2).1
        ((Finset.le_sup' ratio (Finset.mem_Ico.2 ⟨hn, hn_lt⟩)).trans (le_max_right _ _))
    · have hthr := hN₀ n (Nat.le_of_not_lt hn_lt)
      have hn6 : 6 ≤ n := by have := hthr.1; omega
      have hL_pos : 0 < Real.log (n : ℝ) := by
        linarith [(log_log_pos_of_three_le (by exact_mod_cast hn : (3 : ℝ) ≤ (n : ℝ))).2.1]
      have hΛ_pos : 0 < Real.log (Real.log (n : ℝ)) :=
        (log_log_pos_of_three_le (by exact_mod_cast hn : (3 : ℝ) ≤ (n : ℝ))).2.2.1
      have hErr_diff : C₁ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
          C * (mainTermErr (n : ℝ) - mainTermErr ((n : ℝ) / 2)) := by
        calc C₁ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
            = (C₁ / Real.log 2) *
                (Real.log 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) := by
              field_simp [hc_pos.ne']
          _ ≤ C * (Real.log 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hC_ge_C₁
                (mul_nonneg hc_pos.le (_root_.div_nonneg hΛ_pos.le hL_pos.le))
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (mainTermErr_sub_half_ge (by exact_mod_cast hn6)) hC_pos.le
      have hih_half : ∀ {j : ℕ}, J₀ ≤ j → j ≤ n / 2 →
          (divisorChainCount j : ℝ) ≤
            Real.exp (divisorChainMainTerm (j : ℝ) + C * mainTermErr ((n : ℝ) / 2)) ∧
          Real.exp (divisorChainMainTerm (j : ℝ) - C * mainTermErr ((n : ℝ) / 2)) ≤
            (divisorChainCount j : ℝ) := by
        intro j hj_J hj_n2
        have hj3 : 3 ≤ j := by omega
        have hf_pos : (0 : ℝ) < (divisorChainCount j : ℝ) := by
          exact_mod_cast divisorChainCount_pos j
        have habs := abs_le.1 (ih j (by omega) hj3)
        change -(C * mainTermErr (j : ℝ)) ≤ _ ∧ _ ≤ C * mainTermErr (j : ℝ) at habs
        have hj_le_half : (j : ℝ) ≤ (n : ℝ) / 2 := by
          have : (j : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : j * 2 ≤ n)
          linarith
        have hErr_le := mul_le_mul_of_nonneg_left
          (mainTermErr_mono (by exact_mod_cast hj3 : (3 : ℝ) ≤ (j : ℝ)) hj_le_half) hC_pos.le
        constructor
        · calc (divisorChainCount j : ℝ) = Real.exp (Real.log (divisorChainCount j : ℝ)) :=
              (Real.exp_log hf_pos).symm
            _ ≤ Real.exp (divisorChainMainTerm (j : ℝ) + C * mainTermErr ((n : ℝ) / 2)) :=
              Real.exp_le_exp.2 (by linarith)
        · calc Real.exp (divisorChainMainTerm (j : ℝ) - C * mainTermErr ((n : ℝ) / 2))
              ≤ Real.exp (Real.log (divisorChainCount j : ℝ)) := Real.exp_le_exp.2 (by linarith)
            _ = (divisorChainCount j : ℝ) := Real.exp_log hf_pos
      have hup := chainGrowth_upper_step hJ₀ rfl hC_pos hderiv_pos hderiv2_neg
        hthr le_rfl hErr_diff (fun hj hjn ↦ (hih_half hj hjn).1)
      have hlo := chainGrowth_lower_step hJ₀ hderiv_pos hderiv2_bd
        hthr le_rfl hErr_diff (fun hj hjn ↦ (hih_half hj hjn).2)
      unfold mainTermErr at hup hlo
      exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Big-O formulation of `Nat.exists_abs_log_divisorChainCount_sub_le`. -/
theorem isBigO_log_divisorChainCount_sub :
    (fun n : ℕ ↦ Real.log (divisorChainCount n : ℝ) - divisorChainMainTerm (n : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ 2 := by
  rcases exists_abs_log_divisorChainCount_sub_le with ⟨C, _, hC⟩
  refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs]; nth_rw 2 [abs_of_nonneg (sq_nonneg _)]; exact hC n hn

/-- **Quadratic leading order**: `Real.log (divisorChainCount n : ℝ) ~ (Real.log n)^2 / (2 log 2)`
as `n → ∞`. -/
theorem tendsto_log_divisorChainCount_div_sq :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (divisorChainCount n : ℝ) / ((Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2)))
      Filter.atTop (𝓝 1) := by
  have hc_pos : 0 < Real.log 2 := Real.log_pos one_lt_two; have hc0 : Real.log 2 ≠ 0 := hc_pos.ne'
  rcases exists_abs_log_divisorChainCount_sub_le with ⟨C, _, hC⟩
  have herr_lim : Filter.Tendsto
      (fun n : ℕ ↦ (Real.log (divisorChainCount n : ℝ) - divisorChainMainTerm (n : ℝ)) /
        ((Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2))) Filter.atTop (𝓝 0) := by
    have hbd : Filter.Tendsto (fun n : ℕ ↦ (2 * C * Real.log 2) *
        (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ^ 2) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_nat_log_log_div_log.pow 2).const_mul (2 * C * Real.log 2)
    refine tendsto_zero_iff_norm_tendsto_zero.2 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hLn_pos : 0 < Real.log (n : ℝ) := by
      linarith [(log_log_pos_of_three_le (by exact_mod_cast hn : (3 : ℝ) ≤ (n : ℝ))).2.1]
    have hD_pos : 0 < (Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
    calc |Real.log (divisorChainCount n : ℝ) - divisorChainMainTerm (n : ℝ)| /
          ((Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2))
        ≤ (C * (Real.log (Real.log (n : ℝ))) ^ 2) /
            ((Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2)) :=
          div_le_div_of_nonneg_right (hC n hn) hD_pos.le
      _ = (2 * C * Real.log 2) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ^ 2 := by
          field_simp [hLn_pos.ne', hc0]
  have hsum := herr_lim.add (tendsto_divisorChainMainTerm_div_sq.comp tendsto_natCast_atTop_atTop)
  rw [zero_add] at hsum
  exact hsum.congr' (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Function.comp_def]; ring)

private lemma tendsto_rem_pow_two_mul_div (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun b : ℕ ↦ (Real.log (divisorChainCount (2 ^ (k * b)) : ℝ) -
        divisorChainMainTerm ((2 ^ (k * b) : ℕ) : ℝ)) / (b : ℝ))
      Filter.atTop (𝓝 0) := by
  rcases exists_abs_log_divisorChainCount_sub_le with ⟨C, hC_pos, hC⟩
  have hc1 : Real.log 2 < 1 :=
    (Real.log_lt_log zero_lt_two Real.exp_one_gt_two).trans_eq (Real.log_exp 1)
  have hbd : Filter.Tendsto (fun b : ℕ ↦ (4 * C) * ((Real.log (b : ℝ)) ^ 2 / (b : ℝ)))
      Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun b : ℕ ↦ (Real.log (b : ℝ)) ^ 2 / (b : ℝ))
        Filter.atTop (𝓝 0) := by
      refine ((tendsto_log_pow_div_rpow 2 one_pos).comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with b _; simp [Real.rpow_one]
    simpa using h0.const_mul (4 * C)
  refine tendsto_zero_iff_norm_tendsto_zero.2 <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 2 k)] with b hb
  have hb2 : 2 ≤ b := (le_max_left 2 k).trans hb
  have hkb : k ≤ b := (le_max_right 2 k).trans hb
  have hpow_ge : 3 ≤ 2 ^ (k * b) := by
    have : 4 ≤ 2 ^ (k * b) :=
      (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  obtain ⟨_, hLpow_gt1, hLLpow_pos, _⟩ :=
    log_log_pos_of_three_le (by exact_mod_cast hpow_ge : (3 : ℝ) ≤ ((2 ^ (k * b) : ℕ) : ℝ))
  have hlog_le : Real.log ((2 ^ (k * b) : ℕ) : ℝ) ≤ (b : ℝ) ^ 2 := by
    have hkb_le : (k : ℝ) * Real.log 2 ≤ (b : ℝ) := by
      have hk_le : (k : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 hkb
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    calc Real.log ((2 ^ (k * b) : ℕ) : ℝ) = (b : ℝ) * ((k : ℝ) * Real.log 2) := by
          push_cast; rw [Real.log_pow]; push_cast; ring
      _ ≤ (b : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left hkb_le hb_pos.le
      _ = (b : ℝ) ^ 2 := (sq _).symm
  have hll_sq : (Real.log (Real.log ((2 ^ (k * b) : ℕ) : ℝ))) ^ 2 ≤ 4 * (Real.log (b : ℝ)) ^ 2 := by
    have hll_le : Real.log (Real.log ((2 ^ (k * b) : ℕ) : ℝ)) ≤ 2 * Real.log (b : ℝ) :=
      (Real.log_le_log (by linarith) hlog_le).trans_eq (by rw [Real.log_pow]; norm_num)
    exact (pow_le_pow_left₀ hLLpow_pos.le hll_le 2).trans_eq (by ring)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hb_pos]
  calc |Real.log (divisorChainCount (2 ^ (k * b)) : ℝ) -
          divisorChainMainTerm ((2 ^ (k * b) : ℕ) : ℝ)| / (b : ℝ)
      ≤ C * (Real.log (Real.log ((2 ^ (k * b) : ℕ) : ℝ))) ^ 2 / (b : ℝ) :=
        div_le_div_of_nonneg_right (hC (2 ^ (k * b)) hpow_ge) hb_pos.le
    _ ≤ C * (4 * (Real.log (b : ℝ)) ^ 2) / (b : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hll_sq hC_pos.le) hb_pos.le
    _ = (4 * C) * ((Real.log (b : ℝ)) ^ 2 / (b : ℝ)) := by ring

/-- **Linear-drift obstruction**: for any `c₁ ≠ 0` and any `1`-periodic function `V : ℝ → ℝ`,
`Real.log (divisorChainCount n : ℝ)` cannot satisfy
`M(n) + c₁ * (log n - log log n) + V((log n - log log n) / log 2) + o(1)`. -/
theorem not_exists_periodic_shifted_divisorChainMainTerm
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (V : ℝ → ℝ) (hV : Function.Periodic V 1) :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (divisorChainCount n : ℝ) -
          (divisorChainMainTerm (n : ℝ) +
            c₁ * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) +
            V ((Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2)))
      Filter.atTop (𝓝 0) := by
  intro hlim
  let t : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2
  let E : ℕ → ℝ := fun n ↦ Real.log (divisorChainCount n : ℝ) - (divisorChainMainTerm (n : ℝ) +
    c₁ * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) + V (t n))
  have hc_pos : 0 < Real.log 2 := Real.log_pos one_lt_two; have hc0 : Real.log 2 ≠ 0 := hc_pos.ne'
  have ht_nb : Filter.Tendsto (fun b : ℕ ↦ 2 ^ b) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun N ↦
      ⟨N, fun b hb ↦ le_trans hb (Nat.lt_pow_self (by decide)).le⟩
  have ht_mb : Filter.Tendsto (fun b : ℕ ↦ 2 ^ (2 * b)) Filter.atTop Filter.atTop :=
    ht_nb.comp (Filter.tendsto_atTop_atTop.2 fun M ↦ ⟨M, fun b hb ↦ by omega⟩)
  have hE_diff : Filter.Tendsto (fun b : ℕ ↦ (E (2 ^ (2 * b)) - E (2 ^ b)) / (b : ℝ))
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun b : ℕ ↦ E (2 ^ (2 * b)) - E (2 ^ b)) Filter.atTop (𝓝 0) := by
      have ht := (hlim.comp ht_mb).sub (hlim.comp ht_nb); rwa [sub_zero] at ht
    simpa using h1.div_atTop tendsto_natCast_atTop_atTop
  have hE_eq : ∀ b : ℕ, 2 ≤ b →
      E (2 ^ (2 * b)) - E (2 ^ b) =
        (Real.log (divisorChainCount (2 ^ (2 * b)) : ℝ) -
          divisorChainMainTerm ((2 ^ (2 * b) : ℕ) : ℝ)) -
        (Real.log (divisorChainCount (2 ^ b) : ℝ) -
          divisorChainMainTerm ((2 ^ b : ℕ) : ℝ)) - c₁ * (((b : ℝ) - 1) * Real.log 2) := by
    intro b hb; have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hlog_nb : Real.log ((2 ^ b : ℕ) : ℝ) = (b : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    have hlog_mb : Real.log ((2 ^ (2 * b) : ℕ) : ℝ) = (2 * (b : ℝ)) * Real.log 2 := by
      push_cast; rw [Real.log_pow]; push_cast; ring
    have hll_nb :
        Real.log (Real.log ((2 ^ b : ℕ) : ℝ)) = Real.log (b : ℝ) + Real.log (Real.log 2) := by
      rw [hlog_nb, Real.log_mul hb_pos.ne' hc0]
    have hll_mb : Real.log (Real.log ((2 ^ (2 * b) : ℕ) : ℝ)) =
        Real.log 2 + Real.log (b : ℝ) + Real.log (Real.log 2) := by
      rw [hlog_mb, mul_assoc, Real.log_mul two_ne_zero (mul_pos hb_pos hc_pos).ne',
        Real.log_mul hb_pos.ne' hc0]; ring
    have ht_shift : t (2 ^ (2 * b)) = t (2 ^ b) + ((b - 1 : ℕ) : ℝ) * 1 := by
      dsimp only [t]
      rw [hll_mb, hll_nb, hlog_mb, hlog_nb, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      field_simp [hc0]; ring
    have hV_cancel : V (t (2 ^ (2 * b))) = V (t (2 ^ b)) :=
      ht_shift ▸ hV.nat_mul (b - 1) (t (2 ^ b))
    have hlin_diff :
        (Real.log ((2 ^ (2 * b) : ℕ) : ℝ) - Real.log (Real.log ((2 ^ (2 * b) : ℕ) : ℝ))) -
        (Real.log ((2 ^ b : ℕ) : ℝ) - Real.log (Real.log ((2 ^ b : ℕ) : ℝ))) =
          ((b : ℝ) - 1) * Real.log 2 := by rw [hll_mb, hll_nb, hlog_mb, hlog_nb]; ring
    dsimp only [E]; rw [hV_cancel]; linear_combination -c₁ * hlin_diff
  have hrem_nb : Filter.Tendsto (fun b : ℕ ↦ (Real.log (divisorChainCount (2 ^ b) : ℝ) -
      divisorChainMainTerm ((2 ^ b : ℕ) : ℝ)) / (b : ℝ)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_rem_pow_two_mul_div 1 le_rfl
  have hrem_mb := tendsto_rem_pow_two_mul_div 2 (by omega)
  have hlin_lim : Filter.Tendsto (fun b : ℕ ↦ c₁ * (((b : ℝ) - 1) * Real.log 2) / (b : ℝ))
      Filter.atTop (𝓝 (c₁ * Real.log 2)) := by
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have h1 :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul c₁).mul_const (Real.log 2)
    rw [sub_zero, mul_one] at h1
    refine h1.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with b hb
    field_simp [(by positivity : (b : ℝ) ≠ 0)]
  have hcalc_lim : Filter.Tendsto (fun b : ℕ ↦ (E (2 ^ (2 * b)) - E (2 ^ b)) / (b : ℝ))
      Filter.atTop (𝓝 (-(c₁ * Real.log 2))) := by
    have h0 := (hrem_mb.sub hrem_nb).sub hlin_lim; rw [sub_self, zero_sub] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with b hb; rw [hE_eq b hb]; ring
  exact mul_ne_zero hc₁ hc0 (neg_eq_zero.1 (tendsto_nhds_unique hcalc_lim hE_diff))

end Nat
