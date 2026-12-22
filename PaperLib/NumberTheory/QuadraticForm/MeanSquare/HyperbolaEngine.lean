module

public import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Hyperbola Mean-Square Engine, Square-Möbius Corrections, and Chebyshev Identity

Self-contained analytic and algebraic engine under standard Lean axioms for Dirichlet convolution
mean-square asymptotics of complex arithmetic functions:

1. **Discrete Abel summation and hyperbola mean-square asymptotics**: given a nonnegative majorant
   `a₁` with `S_{a₁}(x) = α x + O(√x)` and complex functions `f, g` dominated by `a₁`, proves
   `S_{f * g}(x) = α^2 x log x + O(x)` for two linear inputs, `S_{f * g}(x) = O(x)` when one factor
   is `O(√x)`, and convolution stability under rapidly convergent corrections.
2. **Square-Möbius and finite ramified corrections**: multiplicativity, prime-power values,
   Dirichlet series at `s = 1`, `O(x⁻¹/²)` tail bounds, and weighted absolute sum bounds for
   `sqMob S`, `ramFin R ε`, and `sqMob (C ∪ R) * ramFin R ε`.
3. **Local Rankin–Selberg Chebyshev identity**: decomposition of `U_k(α) U_k(β)` as a difference
   of convolutions of `U_j(α β⁻¹)` and `U_m(α β)`.

## Main declarations

* `ModularForm.isBigO_summatory_mul_sub_of_linear_linear`,
  `ModularForm.isBigO_summatory_mul_of_sqrt_left`,
  `ModularForm.isBigO_summatory_mul_of_sqrt_right`,
  `ModularForm.isBigO_summatory_mul_corr_sub`,
  `ModularForm.isBigO_summatory_mul_corr_of_isBigO`
* `ModularForm.sqMob`, `ModularForm.isMultiplicative_sqMob`, `ModularForm.sqMob_prime_pow`,
  `ModularForm.norm_sqMob_le_one`, `ModularForm.hasSum_sqMob_div`,
  `ModularForm.isBigO_sum_sqMob_div_sub`, `ModularForm.exists_bound_sum_norm_sqMob_div`,
  `ModularForm.exists_bound_sum_norm_sqMob_mul_log_div`
* `ModularForm.ramFin`, `ModularForm.isMultiplicative_ramFin`, `ModularForm.ramFin_prime_pow`,
  `ModularForm.ramFin_eq_zero_of_gt_prod`, `ModularForm.sum_ramFin_div_eq_prod`,
  `ModularForm.exists_bound_sum_norm_sqMob_mul_ramFin_div`,
  `ModularForm.exists_bound_sum_norm_sqMob_mul_ramFin_mul_log_div`,
  `ModularForm.isBigO_sum_sqMob_mul_ramFin_div_sub`,
  `ModularForm.isBigO_sum_sqMob_mul_ramFin_one_div_sub`
* `ModularForm.chebyshevRankinSum`, `ModularForm.chebyshevRankinSum_mul_eq`

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

public section

open Asymptotics Filter Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius Topology Real

namespace ModularForm

/-! ### Part 1: Discrete Abel Summation and Hyperbola Mean-Square Lemmas -/

private theorem sum_Icc_mul_eq_abel {R : Type*} [CommRing R] (a w : ℕ → R) (N : ℕ) :
    (∑ k ∈ Icc 1 N, a k * w k) = (∑ k ∈ Icc 1 N, a k) * w N +
      ∑ k ∈ Ico 1 N, (∑ j ∈ Icc 1 k, a j) * (w k - w (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases N with _ | N
    · simp
    · rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1 + 1), ih,
        sum_Icc_succ_top (by omega : 1 ≤ N + 1 + 1),
        sum_Ico_succ_top (by omega : 1 ≤ N + 1)]
      ring

private theorem sum_Icc_one_div_sqrt_le (N : ℕ) :
    (∑ k ∈ Icc 1 N, (1 : ℝ) / Real.sqrt k) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos N)]
    set a := Real.sqrt N; set b := Real.sqrt (N + 1 : ℕ)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
    have ha2 : a ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (N : ℝ) + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    linarith [show 1 / b ≤ 2 * (b - a) by rw [div_le_iff₀ hb]; nlinarith]

private theorem sum_Icc_one_div_mul_sqrt_le (N : ℕ) :
    (∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt k)) ≤ 3 := by
  have haux : ∀ n : ℕ, (∑ k ∈ Icc 1 (n + 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt k)) ≤
      3 - 2 / Real.sqrt (n + 1 : ℕ) := fun n ↦ by
    induction n with
    | zero => simp; norm_num
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega)]
      set a := Real.sqrt (n + 1 : ℕ); set b := Real.sqrt (n + 2 : ℕ)
      have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
      have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (n + 1))
      have ha2 : a ^ 2 = (n : ℝ) + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hb2 : b ^ 2 = (n : ℝ) + 2 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) * b = b ^ 3 := by rw [pow_succ, hb2]; push_cast; ring
      have hstep : 1 / (((n + 1 + 1 : ℕ) : ℝ) * b) ≤ 2 / a - 2 / b := by
        rw [hcast, div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (b - a) * (b + a) = 1 := by nlinarith
        have h2 : a * b * (a + b) ≤ 2 * b ^ 3 := by nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab)
        have h4 : (b - a) * (a * b * (a + b)) = a * b := by linear_combination a * b * h1
        linarith
      linarith
  rcases N with _ | n
  · simp
  · linarith [haux n, show (0 : ℝ) ≤ 2 / Real.sqrt (n + 1 : ℕ) by positivity]

private theorem sum_Icc_one_div_sq_le (N : ℕ) :
    (∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 := by
  have haux : ∀ n : ℕ, (∑ k ∈ Icc 1 (n + 1), (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 - 1 / (n + 1 : ℝ) := by
    intro n; induction n with
    | zero => simp; norm_num
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hstep : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [show ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring,
        show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
      linarith
  rcases N with _ | n
  · simp
  · linarith [haux n, show (0 : ℝ) ≤ 1 / (n + 1 : ℝ) by positivity]

private theorem exists_global_bound_of_isBigO {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {b : ℝ → ℝ} (hf : f =O[atTop] b) (hb1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ b x)
    (hbd : ∀ X : ℝ, 1 ≤ X → ∃ M : ℝ, ∀ x : ℝ, 1 ≤ x → x ≤ X → ‖f x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C * b x := by
  obtain ⟨C₀, hC₀⟩ := hf.bound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hC₀
  obtain ⟨M, hM⟩ := hbd (max 1 X₀) (le_max_left _ _)
  refine ⟨max 0 (max C₀ M), le_max_left _ _, fun x hx ↦ ?_⟩
  have hbx : 1 ≤ b x := hb1 x hx
  rcases le_or_gt (max 1 X₀) x with hXx | hxX
  · have h1 := hX₀ x ((le_max_right _ _).trans hXx)
    rw [Real.norm_of_nonneg (by linarith)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by linarith))
  · exact (hM x hx hxX.le).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
      (by simpa using mul_le_mul_of_nonneg_left hbx (le_max_left 0 (max C₀ M))))

private theorem exists_global_bound_summatory_sub_linear {f : ArithmeticFunction ℂ} {β : ℂ}
    (hf : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory f x - β * x) =O[atTop] Real.sqrt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖PaperLib.ArithmeticFunction.summatory f x - β * x‖ ≤ C * Real.sqrt x :=
  exists_global_bound_of_isBigO hf (fun _ hx ↦ by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx)
    fun X _ ↦ ⟨(∑ k ∈ Icc 1 ⌊X⌋₊, ‖f k‖) + ‖β‖ * X, fun x hx1 hxX ↦
      (norm_sub_le _ _).trans (add_le_add
        (by rw [PaperLib.ArithmeticFunction.summatory_apply]
            exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg
              (Icc_subset_Icc_right (Nat.floor_mono hxX)) fun _ _ _ ↦ norm_nonneg _))
        (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left hxX (norm_nonneg _)))⟩

private theorem exists_global_bound_majorant {a₁ : ArithmeticFunction ℝ} {α : ℝ}
    (ha₁_nonneg : ∀ n, 0 ≤ a₁ n)
    (ha₁ : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory a₁ x - α * x) =O[atTop] Real.sqrt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → PaperLib.ArithmeticFunction.summatory a₁ x ≤ C * x := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_global_bound_of_isBigO ha₁
    (fun _ hx ↦ by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx)
    fun X _ ↦ ⟨PaperLib.ArithmeticFunction.summatory a₁ X + |α| * X, fun x hx1 hxX ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (PaperLib.ArithmeticFunction.summatory_nonneg ha₁_nonneg x), abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
      exact add_le_add (PaperLib.ArithmeticFunction.summatory_mono_of_nonneg ha₁_nonneg hxX)
        (mul_le_mul_of_nonneg_left hxX (abs_nonneg _))⟩
  refine ⟨C₀ + |α|, by positivity, fun x hx ↦ ?_⟩
  have h1 := hC₀ x hx; rw [Real.norm_eq_abs] at h1
  have hsq : Real.sqrt x ≤ x := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith [(le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hsq hC₀_nn)),
    mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith : (0 : ℝ) ≤ x)]

private theorem sum_Icc_majorant_div_sqrt_le {a₁ : ArithmeticFunction ℝ} {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ x : ℝ, 1 ≤ x → PaperLib.ArithmeticFunction.summatory a₁ x ≤ C * x) (N : ℕ) :
    (∑ k ∈ Icc 1 N, a₁ k / Real.sqrt k) ≤ 2 * C * Real.sqrt N := by
  rcases N with _ | N
  · simp
  · have hA : ∀ k : ℕ, 1 ≤ k → (∑ j ∈ Icc 1 k, a₁ j) ≤ C * (k : ℝ) := fun k hk ↦ by
      rw [← PaperLib.ArithmeticFunction.summatory_natCast]; exact hC k (by exact_mod_cast hk)
    rw [show (∑ k ∈ Icc 1 (N + 1), a₁ k / Real.sqrt k) =
        ∑ k ∈ Icc 1 (N + 1), a₁ k * ((1 : ℝ) / Real.sqrt k) from sum_congr rfl fun _ _ ↦ by ring,
      sum_Icc_mul_eq_abel]
    have hmain : (∑ k ∈ Icc 1 (N + 1), a₁ k) * (1 / Real.sqrt (N + 1 : ℕ)) ≤
        C * Real.sqrt (N + 1 : ℕ) := by
      have hpos : (0 : ℝ) < Real.sqrt (N + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      exact (mul_le_mul_of_nonneg_right (hA (N + 1) (Nat.succ_pos N)) (by positivity)).trans_eq
        (by field_simp; rw [Real.sq_sqrt (by positivity)])
    have htail : (∑ k ∈ Ico 1 (N + 1),
        (∑ j ∈ Icc 1 k, a₁ j) * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1 : ℕ))) ≤
        C * Real.sqrt (N + 1 : ℕ) := by
      calc (∑ k ∈ Ico 1 (N + 1),
              (∑ j ∈ Icc 1 k, a₁ j) * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1 : ℕ)))
          ≤ ∑ k ∈ Ico 1 (N + 1), (C / 2) * (1 / Real.sqrt k) := sum_le_sum fun k hk ↦ by
            have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
            set a := Real.sqrt k; set b := Real.sqrt (k + 1 : ℕ)
            have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
            have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
            have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
            have ha2 : a ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
            have hb2 : b ^ 2 = (k : ℝ) + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
            have hd_le : 1 / a - 1 / b ≤ 1 / (2 * (k : ℝ) * a) := by
              rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one,
                div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : (b - a) * (b + a) = 1 := by nlinarith
              have h2 : 2 * (k : ℝ) * a ≤ a * b * (a + b) := by nlinarith
              have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab)
              have h4 : (b - a) * (a * b * (a + b)) = a * b := by linear_combination a * b * h1
              linarith
            exact ((mul_le_mul_of_nonneg_right (hA k hk1)
              (sub_nonneg.mpr (one_div_le_one_div_of_le ha hab))).trans
              (mul_le_mul_of_nonneg_left hd_le (by positivity))).trans_eq
              (by field_simp [show (k : ℝ) ≠ 0 by positivity])
        _ = (C / 2) * ∑ k ∈ Ico 1 (N + 1), (1 : ℝ) / Real.sqrt k := by rw [mul_sum]
        _ ≤ C * Real.sqrt (N + 1 : ℕ) := by
            have h1 := (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
              (fun _ _ _ ↦ by positivity)).trans (sum_Icc_one_div_sqrt_le (N + 1))
            linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C / 2)]
    linarith

private theorem norm_sum_Icc_div_sub_log_le {f : ArithmeticFunction ℂ} {β : ℂ} {C : ℝ}
    (hC_nn : 0 ≤ C)
    (hC : ∀ x : ℝ, 1 ≤ x → ‖PaperLib.ArithmeticFunction.summatory f x - β * x‖ ≤ C * Real.sqrt x)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(∑ k ∈ Icc 1 N, f k / (k : ℂ)) - β * (Real.log N : ℂ)‖ ≤
      ‖β‖ * (|Real.eulerMascheroniConstant| + 1) + 4 * C := by
  let r : ℕ → ℂ := fun k ↦ f k - β
  have hsplit : (∑ k ∈ Icc 1 N, f k / (k : ℂ)) - β * (Real.log N : ℂ) =
      β * (((∑ k ∈ Icc 1 N, (1 : ℝ) / k) - Real.log N : ℝ) : ℂ) +
        ∑ k ∈ Icc 1 N, r k * ((1 : ℂ) / k) := by
    have h1 : (∑ k ∈ Icc 1 N, f k / (k : ℂ)) =
        β * (∑ k ∈ Icc 1 N, (1 : ℂ) / k) + ∑ k ∈ Icc 1 N, r k * ((1 : ℂ) / k) := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by dsimp [r]; ring
    rw [h1]; push_cast; ring
  rw [hsplit]
  have hharm : ‖β * (((∑ k ∈ Icc 1 N, (1 : ℝ) / k) - Real.log N : ℝ) : ℂ)‖ ≤
      ‖β‖ * (|Real.eulerMascheroniConstant| + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (norm_nonneg _)
    have hlo := PaperLib.Real.sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_nonneg hN
    have hhi := PaperLib.Real.sum_Icc_one_div_sub_log_sub_eulerMascheroniConstant_le hN
    have hN1 : (1 : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
    constructor <;> linarith [neg_abs_le Real.eulerMascheroniConstant,
      le_abs_self Real.eulerMascheroniConstant]
  have hR : ∀ k : ℕ, 1 ≤ k → ‖∑ j ∈ Icc 1 k, r j‖ ≤ C * Real.sqrt k := fun k hk ↦ by
    have heq : (∑ j ∈ Icc 1 k, r j) = PaperLib.ArithmeticFunction.summatory f k - β * (k : ℂ) := by
      rw [PaperLib.ArithmeticFunction.summatory_natCast, sum_sub_distrib, sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    rw [heq]; exact hC k (by exact_mod_cast hk)
  have hrem : ‖∑ k ∈ Icc 1 N, r k * ((1 : ℂ) / k)‖ ≤ 4 * C := by
    rw [sum_Icc_mul_eq_abel]
    have h1 : ‖(∑ k ∈ Icc 1 N, r k) * ((1 : ℂ) / N)‖ ≤ C := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hsq : Real.sqrt N ≤ (N : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      exact (mul_le_mul_of_nonneg_right ((hR N hN).trans (mul_le_mul_of_nonneg_left hsq hC_nn))
        (by positivity)).trans_eq (by field_simp [show (N : ℝ) ≠ 0 by linarith])
    have h2 : ‖∑ k ∈ Ico 1 N, (∑ j ∈ Icc 1 k, r j) * ((1 : ℂ) / k - (1 : ℂ) / (k + 1 : ℕ))‖ ≤
        3 * C := by
      have hterm : ∀ k ∈ Ico 1 N,
          ‖(∑ j ∈ Icc 1 k, r j) * ((1 : ℂ) / k - (1 : ℂ) / (k + 1 : ℕ))‖ ≤
            C * (1 / ((k : ℝ) * Real.sqrt k)) := fun k hk ↦ by
        have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
        have hkpos : (0 : ℝ) < k := by positivity
        have hdiff : ‖(1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ =
            1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
          have heq : (1 : ℂ) / (k : ℂ) - (1 : ℂ) / ((k + 1 : ℕ) : ℂ) =
              (((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ) := by
            push_cast; field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast (by omega : k ≠ 0),
              show ((k : ℂ) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k]; ring
          rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [norm_mul, hdiff]
        exact ((mul_le_mul_of_nonneg_right (hR k hk1) (by positivity)).trans
          (mul_le_mul_of_nonneg_left
            (show 1 / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) * (k : ℝ)) from
              one_div_le_one_div_of_le (by positivity) (by nlinarith))
            (by positivity))).trans_eq
          (by field_simp [(Real.sqrt_pos.mpr hkpos).ne']; rw [Real.sq_sqrt hkpos.le])
      refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
      rw [← mul_sum]
      have hle := (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
        (fun _ _ _ ↦ by positivity)).trans (sum_Icc_one_div_mul_sqrt_le N)
      linarith [mul_le_mul_of_nonneg_left hle hC_nn]
    exact (norm_add_le _ _).trans (by linarith)
  exact (norm_add_le _ _).trans (add_le_add hharm hrem)

private theorem norm_sum_Icc_mul_err_le {a₁ : ArithmeticFunction ℝ} {u : ArithmeticFunction ℂ}
    {E : ℝ → ℂ} {C₁ Cv x : ℝ} (ha₁_nonneg : ∀ n, 0 ≤ a₁ n) (hu_le : ∀ n, ‖u n‖ ≤ a₁ n)
    (hC₁_nn : 0 ≤ C₁) (hC₁ : ∀ y : ℝ, 1 ≤ y → PaperLib.ArithmeticFunction.summatory a₁ y ≤ C₁ * y)
    (hCv_nn : 0 ≤ Cv) (hE : ∀ y : ℝ, 1 ≤ y → ‖E y‖ ≤ Cv * Real.sqrt y) (hx1 : 1 ≤ x) :
    ‖∑ k ∈ Icc 1 ⌊Real.sqrt x⌋₊, u k * E (x / k)‖ ≤ 2 * Cv * C₁ * x := by
  have hx0 : 0 ≤ x := by linarith
  set N := ⌊Real.sqrt x⌋₊
  have hN_le : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsqN_le : Real.sqrt N ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (hN_le.trans (by rw [Real.sqrt_le_left hx0]; nlinarith))
  have hterm : ∀ k ∈ Icc 1 N, ‖u k * E (x / k)‖ ≤ (Cv * Real.sqrt x) * (a₁ k / Real.sqrt k) :=
    fun k hk ↦ by
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hxk1 : 1 ≤ x / k := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (k : ℝ) ≤ Real.sqrt x := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hN_le
        have h2 : Real.sqrt x ≤ x := by rw [Real.sqrt_le_left hx0]; nlinarith
        linarith
      have hEk := hE (x / k) hxk1; rw [Real.sqrt_div hx0] at hEk
      rw [norm_mul]
      exact (mul_le_mul (hu_le k) hEk (norm_nonneg _) (ha₁_nonneg k)).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((sum_Icc_majorant_div_sqrt_le hC₁_nn hC₁ N).trans
    (mul_le_mul_of_nonneg_left hsqN_le (by positivity))) (by positivity)).trans_eq
    (by rw [show (Cv * Real.sqrt x) * (2 * C₁ * Real.sqrt x) =
      2 * Cv * C₁ * (Real.sqrt x * Real.sqrt x) by ring, Real.mul_self_sqrt hx0])

private theorem norm_corner_le {a₁ : ArithmeticFunction ℝ} {f g : ArithmeticFunction ℂ}
    {C₁ x : ℝ} (hf_le : ∀ n, ‖f n‖ ≤ a₁ n) (hg_le : ∀ n, ‖g n‖ ≤ a₁ n)
    (hC₁ : ∀ y : ℝ, 1 ≤ y → PaperLib.ArithmeticFunction.summatory a₁ y ≤ C₁ * y) (hx1 : 1 ≤ x) :
    ‖PaperLib.ArithmeticFunction.summatory f (Real.sqrt x) *
      PaperLib.ArithmeticFunction.summatory g (Real.sqrt x)‖ ≤ C₁ ^ 2 * x := by
  have hx0 : 0 ≤ x := by linarith
  have hdom : ∀ u : ArithmeticFunction ℂ, (∀ n, ‖u n‖ ≤ a₁ n) →
      ‖PaperLib.ArithmeticFunction.summatory u (Real.sqrt x)‖ ≤ C₁ * Real.sqrt x := fun u hu ↦ by
    rw [PaperLib.ArithmeticFunction.summatory_apply]
    exact ((norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ hu k)).trans
      (by rw [← PaperLib.ArithmeticFunction.summatory_apply]
          exact hC₁ _ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1))
  rw [norm_mul]
  exact (mul_le_mul (hdom f hf_le) (hdom g hg_le) (norm_nonneg _)
    ((norm_nonneg _).trans (hdom f hf_le))).trans_eq
    (by rw [show (C₁ * Real.sqrt x) * (C₁ * Real.sqrt x) =
      C₁ ^ 2 * (Real.sqrt x * Real.sqrt x) by ring, Real.mul_self_sqrt hx0])

/-- If `a₁` is a nonnegative majorant with `summatory a₁ x = α x + O(√x)`, and `f, g` are complex
arithmetic functions dominated by `a₁` both satisfying `summatory f x = α x + O(√x)` and
`summatory g x = α x + O(√x)`, then `summatory (f * g) x = α^2 x log x + O(x)`. -/
theorem isBigO_summatory_mul_sub_of_linear_linear
    {a₁ : ArithmeticFunction ℝ} {f g : ArithmeticFunction ℂ} {α : ℝ}
    (ha₁_nonneg : ∀ n, 0 ≤ a₁ n)
    (ha₁ : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory a₁ x - α * x) =O[atTop] Real.sqrt)
    (hf_le : ∀ n, ‖f n‖ ≤ a₁ n) (hg_le : ∀ n, ‖g n‖ ≤ a₁ n)
    (hf : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory f x - (α : ℂ) * x) =O[atTop] Real.sqrt)
    (hg : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory g x - (α : ℂ) * x) =O[atTop]
      Real.sqrt) :
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory (f * g) x -
      ((α : ℂ) ^ 2) * (x : ℂ) * (Real.log x : ℂ)) =O[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_global_bound_majorant ha₁_nonneg ha₁
  obtain ⟨Cf, hCf_nn, hCf⟩ := exists_global_bound_summatory_sub_linear hf
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_global_bound_summatory_sub_linear hg
  rw [isBigO_iff]
  refine ⟨|α| * (|α| * (|Real.eulerMascheroniConstant| + 1 + Real.log 2) + 4 * Cf) +
    |α| * (|α| * (|Real.eulerMascheroniConstant| + 1 + Real.log 2) + 4 * Cg) +
    2 * Cg * C₁ + 2 * Cf * C₁ + C₁ ^ 2, eventually_atTop.mpr ⟨4, fun x hx4 ↦ ?_⟩⟩
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hsq2 : 2 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0]; norm_num; linarith
  set N := ⌊Real.sqrt x⌋₊
  have hN1 : 1 ≤ N := by have : 2 ≤ N := Nat.le_floor hsq2; omega
  have hlog_diff : |Real.log N - Real.log x / 2| ≤ Real.log 2 := by
    have hlo : Real.log (Real.sqrt x) - Real.log 2 ≤ Real.log N := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith [Nat.lt_floor_add_one (Real.sqrt x)])
    have hhi : Real.log N ≤ Real.log (Real.sqrt x) :=
      Real.log_le_log (by positivity) (Nat.floor_le (Real.sqrt_nonneg x))
    rw [Real.log_sqrt hx0] at hlo hhi
    rw [abs_le]; constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hbranch : ∀ (u v : ArithmeticFunction ℂ) (Cu Cv : ℝ),
      (∀ n, ‖u n‖ ≤ a₁ n) → 0 ≤ Cu → 0 ≤ Cv →
      (∀ y : ℝ, 1 ≤ y →
        ‖PaperLib.ArithmeticFunction.summatory u y - (α : ℂ) * y‖ ≤ Cu * Real.sqrt y) →
      (∀ y : ℝ, 1 ≤ y →
        ‖PaperLib.ArithmeticFunction.summatory v y - (α : ℂ) * y‖ ≤ Cv * Real.sqrt y) →
      ‖(∑ k ∈ Icc 1 N, u k * PaperLib.ArithmeticFunction.summatory v (x / k)) -
        ((α : ℂ) ^ 2) * (x : ℂ) * ((Real.log x / 2 : ℝ) : ℂ)‖ ≤
        (|α| * (|α| * (|Real.eulerMascheroniConstant| + 1 + Real.log 2) + 4 * Cu) +
          2 * Cv * C₁) * x := fun u v Cu Cv hu_le hCu_nn hCv_nn hCu hCv ↦ by
    have hsplit : (∑ k ∈ Icc 1 N, u k * PaperLib.ArithmeticFunction.summatory v (x / k)) -
        ((α : ℂ) ^ 2) * (x : ℂ) * ((Real.log x / 2 : ℝ) : ℂ) =
        (α : ℂ) * (x : ℂ) * (((∑ k ∈ Icc 1 N, u k / (k : ℂ)) - (α : ℂ) * (Real.log N : ℂ)) +
          (α : ℂ) * ((Real.log N - Real.log x / 2 : ℝ) : ℂ)) +
        ∑ k ∈ Icc 1 N,
          u k * (PaperLib.ArithmeticFunction.summatory v (x / k) - (α : ℂ) * (x / k : ℝ)) := by
      have hrew : (∑ k ∈ Icc 1 N, u k * PaperLib.ArithmeticFunction.summatory v (x / k)) =
          (α : ℂ) * (x : ℂ) * (∑ k ∈ Icc 1 N, u k / (k : ℂ)) +
          ∑ k ∈ Icc 1 N,
            u k * (PaperLib.ArithmeticFunction.summatory v (x / k) - (α : ℂ) * (x / k : ℝ)) := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by push_cast; ring
      rw [hrew]; push_cast; ring
    rw [hsplit]
    have hp1 : ‖(α : ℂ) * (x : ℂ) * (((∑ k ∈ Icc 1 N, u k / (k : ℂ)) - (α : ℂ) * (Real.log N : ℂ)) +
        (α : ℂ) * ((Real.log N - Real.log x / 2 : ℝ) : ℂ))‖ ≤
        |α| * (|α| * (|Real.eulerMascheroniConstant| + 1 + Real.log 2) + 4 * Cu) * x := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hx0]
      have h1 := norm_sum_Icc_div_sub_log_le hCu_nn hCu hN1
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 : ‖(α : ℂ) * ((Real.log N - Real.log x / 2 : ℝ) : ℂ)‖ ≤ |α| * Real.log 2 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hlog_diff (abs_nonneg _)
      linarith [mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
        (by positivity : 0 ≤ |α| * x)]
    exact (norm_add_le _ _).trans (by
      linarith [norm_sum_Icc_mul_err_le ha₁_nonneg hu_le hC₁_nn hC₁ hCv_nn hCv hx1])
  have h1 := hbranch f g Cf Cg hf_le hCf_nn hCg_nn hCf hCg
  have h2 := hbranch g f Cg Cf hg_le hCg_nn hCf_nn hCg hCf
  have hcor := norm_corner_le hf_le hg_le hC₁ hx1
  rw [PaperLib.ArithmeticFunction.summatory_mul_eq_sqrt_hyperbola f g hx0, Real.norm_of_nonneg hx0]
  rw [show (∑ a ∈ Icc 1 N, f a * PaperLib.ArithmeticFunction.summatory g (x / a)) +
        (∑ b ∈ Icc 1 N, g b * PaperLib.ArithmeticFunction.summatory f (x / b)) -
        PaperLib.ArithmeticFunction.summatory f (Real.sqrt x) *
          PaperLib.ArithmeticFunction.summatory g (Real.sqrt x) -
        ((α : ℂ) ^ 2) * (x : ℂ) * (Real.log x : ℂ) =
      ((∑ a ∈ Icc 1 N, f a * PaperLib.ArithmeticFunction.summatory g (x / a)) -
          ((α : ℂ) ^ 2) * (x : ℂ) * ((Real.log x / 2 : ℝ) : ℂ)) +
      ((∑ b ∈ Icc 1 N, g b * PaperLib.ArithmeticFunction.summatory f (x / b)) -
          ((α : ℂ) ^ 2) * (x : ℂ) * ((Real.log x / 2 : ℝ) : ℂ)) -
      PaperLib.ArithmeticFunction.summatory f (Real.sqrt x) *
        PaperLib.ArithmeticFunction.summatory g (Real.sqrt x) by push_cast; ring]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add h1 h2) hcor).trans_eq (by ring)))

/-- If `a₁` is a nonnegative majorant with `summatory a₁ x = α x + O(√x)`, and `f, g` are complex
arithmetic functions dominated by `a₁` with `summatory f x = O(√x)` and
`summatory g x = β x + O(√x)`, then `summatory (f * g) x = O(x)`. -/
theorem isBigO_summatory_mul_of_sqrt_left
    {a₁ : ArithmeticFunction ℝ} {f g : ArithmeticFunction ℂ} {α : ℝ} {β : ℂ}
    (ha₁_nonneg : ∀ n, 0 ≤ a₁ n)
    (ha₁ : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory a₁ x - α * x) =O[atTop] Real.sqrt)
    (hf_le : ∀ n, ‖f n‖ ≤ a₁ n) (hg_le : ∀ n, ‖g n‖ ≤ a₁ n)
    (hf : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory f x) =O[atTop] Real.sqrt)
    (hg : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory g x - β * x) =O[atTop] Real.sqrt) :
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory (f * g) x) =O[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_global_bound_majorant ha₁_nonneg ha₁
  obtain ⟨Cf, hCf_nn, hCf⟩ := exists_global_bound_summatory_sub_linear (β := 0) (by simpa using hf)
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_global_bound_summatory_sub_linear hg
  rw [isBigO_iff]
  refine ⟨4 * ‖β‖ * Cf + 2 * Cg * C₁ + 2 * Cf * C₁ + C₁ ^ 2,
    eventually_atTop.mpr ⟨1, fun x hx1 ↦ ?_⟩⟩
  have hx0 : 0 ≤ x := by linarith
  set N := ⌊Real.sqrt x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using Real.sqrt_le_sqrt hx1)
  have hS1 : ‖∑ k ∈ Icc 1 N, f k * PaperLib.ArithmeticFunction.summatory g (x / k)‖ ≤
      (4 * ‖β‖ * Cf + 2 * Cg * C₁) * x := by
    have hsplit : (∑ k ∈ Icc 1 N, f k * PaperLib.ArithmeticFunction.summatory g (x / k)) =
        β * (x : ℂ) * (∑ k ∈ Icc 1 N, f k / (k : ℂ)) +
        ∑ k ∈ Icc 1 N,
          f k * (PaperLib.ArithmeticFunction.summatory g (x / k) - β * (x / k : ℝ)) := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by push_cast; ring
    rw [hsplit]
    have h1 : ‖β * (x : ℂ) * (∑ k ∈ Icc 1 N, f k / (k : ℂ))‖ ≤ 4 * ‖β‖ * Cf * x := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
      linarith [mul_le_mul_of_nonneg_left
        (show ‖∑ k ∈ Icc 1 N, f k / (k : ℂ)‖ ≤ 4 * Cf by
          simpa using norm_sum_Icc_div_sub_log_le hCf_nn hCf hN1)
        (by positivity : 0 ≤ ‖β‖ * x)]
    exact (norm_add_le _ _).trans (by
      linarith [norm_sum_Icc_mul_err_le ha₁_nonneg hf_le hC₁_nn hC₁ hCg_nn hCg hx1])
  have hS2 : ‖∑ k ∈ Icc 1 N, g k * PaperLib.ArithmeticFunction.summatory f (x / k)‖ ≤
      2 * Cf * C₁ * x :=
    norm_sum_Icc_mul_err_le ha₁_nonneg hg_le hC₁_nn hC₁ hCf_nn
      (fun y hy ↦ by simpa using hCf y hy) hx1
  have hcor := norm_corner_le hf_le hg_le hC₁ hx1
  rw [PaperLib.ArithmeticFunction.summatory_mul_eq_sqrt_hyperbola f g hx0, Real.norm_of_nonneg hx0]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hS1 hS2) hcor).trans_eq (by ring)))

/-- Symmetric counterpart of `isBigO_summatory_mul_of_sqrt_left` when the right factor is
`O(√x)`. -/
theorem isBigO_summatory_mul_of_sqrt_right
    {a₁ : ArithmeticFunction ℝ} {f g : ArithmeticFunction ℂ} {α : ℝ} {β : ℂ}
    (ha₁_nonneg : ∀ n, 0 ≤ a₁ n)
    (ha₁ : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory a₁ x - α * x) =O[atTop] Real.sqrt)
    (hf_le : ∀ n, ‖f n‖ ≤ a₁ n) (hg_le : ∀ n, ‖g n‖ ≤ a₁ n)
    (hf : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory f x - β * x) =O[atTop] Real.sqrt)
    (hg : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory g x) =O[atTop] Real.sqrt) :
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory (f * g) x) =O[atTop] (fun x : ℝ ↦ x) := by
  rw [mul_comm]
  exact isBigO_summatory_mul_of_sqrt_left ha₁_nonneg ha₁ hg_le hf_le hg hf

private theorem exists_global_bound_summatory_sub_xlogx {F : ArithmeticFunction ℂ} {C₀ : ℂ}
    (hF : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory F x -
      C₀ * (x : ℂ) * (Real.log x : ℂ)) =O[atTop] (fun x : ℝ ↦ x)) :
    ∃ CF : ℝ, 0 ≤ CF ∧ ∀ y : ℝ, 1 ≤ y →
      ‖PaperLib.ArithmeticFunction.summatory F y - C₀ * (y : ℂ) * (Real.log y : ℂ)‖ ≤ CF * y :=
  exists_global_bound_of_isBigO hF (fun _ hy ↦ hy) fun X _ ↦
    ⟨(∑ k ∈ Icc 1 ⌊X⌋₊, ‖F k‖) + ‖C₀‖ * X * Real.log X, fun y hy1 hyX ↦
      (norm_sub_le _ _).trans (add_le_add
        (by rw [PaperLib.ArithmeticFunction.summatory_apply]
            exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg
              (Icc_subset_Icc_right (Nat.floor_mono hyX)) fun _ _ _ ↦ norm_nonneg _))
        (by rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.log_nonneg hy1)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hyX (norm_nonneg _))
              (Real.log_le_log (by linarith) hyX) (Real.log_nonneg hy1) (by positivity)))⟩

private theorem norm_sum_Icc_corr_err_le {E : ℝ → ℂ} {h : ArithmeticFunction ℂ} {CF C₁ x : ℝ}
    (hCF_nn : 0 ≤ CF) (hE : ∀ y : ℝ, 1 ≤ y → ‖E y‖ ≤ CF * y)
    (hC₁ : ∑ d ∈ Icc 1 ⌊x⌋₊, ‖h d‖ / (d : ℝ) ≤ C₁) (hx1 : 1 ≤ x) :
    ‖∑ d ∈ Icc 1 ⌊x⌋₊, E (x / d) * h d‖ ≤ CF * max 0 C₁ * x := by
  have hx0 : 0 ≤ x := by linarith
  have hterm : ∀ d ∈ Icc 1 ⌊x⌋₊, ‖E (x / d) * h d‖ ≤ (CF * x) * (‖h d‖ / (d : ℝ)) := fun d hd ↦ by
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdx : (d : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hx0)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (hE (x / d) (by rw [le_div_iff₀ (by positivity)]; linarith)) (norm_nonneg _)).trans_eq
      (by ring)
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hC₁.trans (le_max_right 0 C₁)) (by positivity)).trans_eq
    (by ring)

/-- Convolution stability of `C₀ x log x + O(x)` asymptotics under a rapidly convergent correction
function `h`. -/
theorem isBigO_summatory_mul_corr_sub
    {F h : ArithmeticFunction ℂ} {C₀ H : ℂ}
    (hF : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory F x -
      C₀ * (x : ℂ) * (Real.log x : ℂ)) =O[atTop] (fun x : ℝ ↦ x))
    (hh₁ : ∃ C₁ : ℝ, ∀ x : ℝ, 0 ≤ x → ∑ d ∈ Icc 1 ⌊x⌋₊, ‖h d‖ / (d : ℝ) ≤ C₁)
    (hh₂ : ∃ C₂ : ℝ, ∀ x : ℝ, 0 ≤ x →
      ∑ d ∈ Icc 1 ⌊x⌋₊, ‖h d‖ * Real.log (d : ℝ) / (d : ℝ) ≤ C₂)
    (hh_tail : (fun x : ℝ ↦ (∑ d ∈ Icc 1 ⌊x⌋₊, h d / (d : ℂ)) - H)
      =O[atTop] (fun x : ℝ ↦ 1 / Real.sqrt x)) :
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory (F * h) x -
      C₀ * H * (x : ℂ) * (Real.log x : ℂ)) =O[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨CF, hCF_nn, hCF⟩ := exists_global_bound_summatory_sub_xlogx hF
  obtain ⟨C₁, hC₁⟩ := hh₁; obtain ⟨C₂, hC₂⟩ := hh₂
  obtain ⟨Ct, hCt⟩ := hh_tail.bound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hCt
  rw [isBigO_iff]
  refine ⟨2 * ‖C₀‖ * max 0 Ct + ‖C₀‖ * max 0 C₂ + CF * max 0 C₁,
    eventually_atTop.mpr ⟨max 1 X₀, fun x hx ↦ ?_⟩⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  rw [PaperLib.ArithmeticFunction.summatory_mul_eq_sum_summatory_mul, Real.norm_of_nonneg hx0]
  have hdecomp :
      (∑ d ∈ Icc 1 ⌊x⌋₊, PaperLib.ArithmeticFunction.summatory F (x / d) * h d) -
        C₀ * H * (x : ℂ) * (Real.log x : ℂ) =
      C₀ * (x : ℂ) * (Real.log x : ℂ) * ((∑ d ∈ Icc 1 ⌊x⌋₊, h d / (d : ℂ)) - H) -
      C₀ * (x : ℂ) * (∑ d ∈ Icc 1 ⌊x⌋₊, h d * (Real.log (d : ℝ) : ℂ) / (d : ℂ)) +
      ∑ d ∈ Icc 1 ⌊x⌋₊, (PaperLib.ArithmeticFunction.summatory F (x / d) -
        C₀ * ((x / d : ℝ) : ℂ) * (Real.log (x / d) : ℂ)) * h d := by
    have h1 : (∑ d ∈ Icc 1 ⌊x⌋₊, C₀ * ((x / d : ℝ) : ℂ) * (Real.log (x / d) : ℂ) * h d) =
        C₀ * (x : ℂ) * (Real.log x : ℂ) * (∑ d ∈ Icc 1 ⌊x⌋₊, h d / (d : ℂ)) -
          C₀ * (x : ℂ) * (∑ d ∈ Icc 1 ⌊x⌋₊, h d * (Real.log (d : ℝ) : ℂ) / (d : ℂ)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun d hd ↦ ?_
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      rw [Real.log_div (by linarith) hdpos.ne']; push_cast; ring
    have h2 : (∑ d ∈ Icc 1 ⌊x⌋₊, PaperLib.ArithmeticFunction.summatory F (x / d) * h d) =
        (∑ d ∈ Icc 1 ⌊x⌋₊, C₀ * ((x / d : ℝ) : ℂ) * (Real.log (x / d) : ℂ) * h d) +
        ∑ d ∈ Icc 1 ⌊x⌋₊, (PaperLib.ArithmeticFunction.summatory F (x / d) -
          C₀ * ((x / d : ℝ) : ℂ) * (Real.log (x / d) : ℂ)) * h d := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [h2, h1]; ring
  rw [hdecomp]
  have ht1 : ‖C₀ * (x : ℂ) * (Real.log x : ℂ) *
      ((∑ d ∈ Icc 1 ⌊x⌋₊, h d / (d : ℂ)) - H)‖ ≤ 2 * ‖C₀‖ * max 0 Ct * x := by
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x))
      rw [Real.log_sqrt hx0] at h1; linarith
    have ht := hX₀ x ((le_max_right _ _).trans hx)
    rw [Real.norm_of_nonneg (by positivity)] at ht
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hx0, Real.norm_of_nonneg (Real.log_nonneg hx1)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by positivity))
      (ht.trans (mul_le_mul_of_nonneg_right (le_max_right 0 Ct) (by positivity)))
      (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < x)).ne'])
  have ht2 : ‖C₀ * (x : ℂ) *
      (∑ d ∈ Icc 1 ⌊x⌋₊, h d * (Real.log (d : ℝ) : ℂ) / (d : ℂ))‖ ≤ ‖C₀‖ * max 0 C₂ * x := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
    have hsum : ‖∑ d ∈ Icc 1 ⌊x⌋₊, h d * (Real.log (d : ℝ) : ℂ) / (d : ℂ)‖ ≤ max 0 C₂ := by
      refine (norm_sum_le _ _).trans ?_
      rw [show (∑ d ∈ Icc 1 ⌊x⌋₊, ‖h d * (Real.log (d : ℝ) : ℂ) / (d : ℂ)‖) =
          ∑ d ∈ Icc 1 ⌊x⌋₊, ‖h d‖ * Real.log (d : ℝ) / (d : ℝ) from sum_congr rfl fun d hd ↦ by
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
            rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
              Real.norm_of_nonneg (Real.log_nonneg hd1)]]
      exact (hC₂ x hx0).trans (le_max_right 0 C₂)
    linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ‖C₀‖ * x)]
  have ht3 := norm_sum_Icc_corr_err_le hCF_nn hCF (hC₁ x hx0) hx1
  exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
    ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)))

/-- Convolution stability of `O(x)` summatory bounds under a correction function `h` with
uniformly bounded `∑_{d ≤ x} ‖h d‖ / d`. -/
theorem isBigO_summatory_mul_corr_of_isBigO
    {F h : ArithmeticFunction ℂ}
    (hF : (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory F x) =O[atTop] (fun x : ℝ ↦ x))
    (hh₁ : ∃ C₁ : ℝ, ∀ x : ℝ, 0 ≤ x → ∑ d ∈ Icc 1 ⌊x⌋₊, ‖h d‖ / (d : ℝ) ≤ C₁) :
    (fun x : ℝ ↦ PaperLib.ArithmeticFunction.summatory (F * h) x) =O[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨CF, hCF_nn, hCF⟩ := exists_global_bound_summatory_sub_xlogx (C₀ := 0) (by simpa using hF)
  obtain ⟨C₁, hC₁⟩ := hh₁
  rw [isBigO_iff]
  refine ⟨CF * max 0 C₁, eventually_atTop.mpr ⟨1, fun x hx1 ↦ ?_⟩⟩
  rw [PaperLib.ArithmeticFunction.summatory_mul_eq_sum_summatory_mul,
    Real.norm_of_nonneg (by linarith)]
  exact norm_sum_Icc_corr_err_le hCF_nn (fun y hy ↦ by simpa using hCF y hy)
    (hC₁ x (by linarith)) hx1

/-! ### Part 2: Square-Möbius and Finite Ramified Correction Functions -/

/-- The square-supported Möbius arithmetic function omitting a finite set of primes `S`:
supported on positive squares `m ^ 2` with no prime factor in `S`, where its value is `μ m`. -/
noncomputable def sqMob (S : Finset ℕ) : ArithmeticFunction ℂ where
  toFun n :=
    if n ≠ 0 ∧ Nat.sqrt n ^ 2 = n ∧ ∀ p ∈ S, ¬ p ∣ Nat.sqrt n then (μ (Nat.sqrt n) : ℂ) else 0
  map_zero' := by simp

/-- Function-level unfolding of `sqMob`. -/
theorem sqMob_def (S : Finset ℕ) :
    ⇑(sqMob S) = fun n ↦
      if n ≠ 0 ∧ Nat.sqrt n ^ 2 = n ∧ ∀ p ∈ S, ¬ p ∣ Nat.sqrt n then
        (μ (Nat.sqrt n) : ℂ)
      else 0 := by rfl

/-- Pointwise evaluation of `sqMob`. -/
@[simp]
theorem sqMob_apply (S : Finset ℕ) (n : ℕ) :
    sqMob S n =
      if n ≠ 0 ∧ Nat.sqrt n ^ 2 = n ∧ ∀ p ∈ S, ¬ p ∣ Nat.sqrt n then
        (μ (Nat.sqrt n) : ℂ)
      else 0 := by rfl

/-- Evaluation of `sqMob` on a nonzero square `m ^ 2`. -/
theorem sqMob_sq (S : Finset ℕ) {m : ℕ} (hm : m ≠ 0) :
    sqMob S (m ^ 2) = if ∀ p ∈ S, ¬ p ∣ m then (μ m : ℂ) else 0 := by
  simp [sqMob_apply, Nat.sqrt_eq' m, hm]

private theorem eq_sq_gcd_of_coprime_mul_eq_sq {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Nat.Coprime a b) (h : c ^ 2 = a * b) : a = (a.gcd c) ^ 2 := by
  have hc : c ≠ 0 := fun h0 ↦ mul_ne_zero ha hb (by rw [← h, h0]; norm_num)
  refine Nat.eq_of_factorization_eq ha (pow_ne_zero 2 (Nat.gcd_ne_zero_left ha)) fun p ↦ ?_
  have hf : 2 * c.factorization p = a.factorization p + b.factorization p := by
    simpa [Nat.factorization_pow, Nat.factorization_mul ha hb] using
      congrArg (fun n ↦ n.factorization p) h
  have hdisj : a.factorization p = 0 ∨ b.factorization p = 0 := by
    by_contra h'; push Not at h'
    exact disjoint_left.mp hab.disjoint_primeFactors
      (Finsupp.mem_support_iff.mpr h'.1) (Finsupp.mem_support_iff.mpr h'.2)
  simp only [Nat.factorization_pow, Nat.factorization_gcd ha hc, smul_apply, smul_eq_mul,
    Finsupp.inf_apply]
  omega

/-- When every element of `S` is prime, `sqMob S` is multiplicative. -/
theorem isMultiplicative_sqMob {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (sqMob S).IsMultiplicative := by
  refine ⟨by simp [sqMob_apply, show 1 ∉ S from fun h1 ↦ (hS 1 h1).ne_one rfl], ?_⟩
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  by_cases hsq : Nat.sqrt (a * b) ^ 2 = a * b
  · have hua := eq_sq_gcd_of_coprime_mul_eq_sq ha hb hab hsq
    have hvb := eq_sq_gcd_of_coprime_mul_eq_sq hb ha hab.symm (by rw [mul_comm]; exact hsq)
    have hsa : Nat.sqrt a ^ 2 = a := by
      rw [show Nat.sqrt a = a.gcd (Nat.sqrt (a * b)) from by
        conv_lhs => rw [hua]; exact Nat.sqrt_eq' _, ← hua]
    have hsb : Nat.sqrt b ^ 2 = b := by
      rw [show Nat.sqrt b = b.gcd (Nat.sqrt (a * b)) from by
        conv_lhs => rw [hvb]; exact Nat.sqrt_eq' _, ← hvb]
    have hsab : Nat.sqrt (a * b) = Nat.sqrt a * Nat.sqrt b := by
      rw [show a * b = (Nat.sqrt a * Nat.sqrt b) ^ 2 by rw [mul_pow, hsa, hsb], Nat.sqrt_eq']
    have hcop_rt : Nat.Coprime (Nat.sqrt a) (Nat.sqrt b) :=
      (hab.coprime_dvd_left ⟨Nat.sqrt a, by rw [← pow_two, hsa]⟩).coprime_dvd_right
        ⟨Nat.sqrt b, by rw [← pow_two, hsb]⟩
    have hcopS : (∀ p ∈ S, ¬ p ∣ Nat.sqrt (a * b)) ↔
        (∀ p ∈ S, ¬ p ∣ Nat.sqrt a) ∧ (∀ p ∈ S, ¬ p ∣ Nat.sqrt b) := by
      rw [hsab]
      exact ⟨fun h ↦ ⟨fun p hp hd ↦ h p hp (dvd_mul_of_dvd_left hd _),
          fun p hp hd ↦ h p hp (dvd_mul_of_dvd_right hd _)⟩,
        fun ⟨h1, h2⟩ p hp hd ↦ ((hS p hp).dvd_mul.mp hd).elim (h1 p hp) (h2 p hp)⟩
    rw [sqMob_apply, sqMob_apply, sqMob_apply]
    by_cases hA : ∀ p ∈ S, ¬ p ∣ Nat.sqrt a <;> by_cases hB : ∀ p ∈ S, ¬ p ∣ Nat.sqrt b
    · rw [ite_eq_left ⟨mul_ne_zero ha hb, hsq, hcopS.mpr ⟨hA, hB⟩⟩, ite_eq_left ⟨ha, hsa, hA⟩,
        ite_eq_left ⟨hb, hsb, hB⟩, hsab]
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rt
    · rw [ite_eq_right (fun h ↦ hB (hcopS.mp h.2.2).2), ite_eq_left ⟨ha, hsa, hA⟩,
        ite_eq_right (fun h ↦ hB h.2.2), mul_zero]
    · rw [ite_eq_right (fun h ↦ hA (hcopS.mp h.2.2).1), ite_eq_right (fun h ↦ hA h.2.2), zero_mul]
    · rw [ite_eq_right (fun h ↦ hA (hcopS.mp h.2.2).1), ite_eq_right (fun h ↦ hA h.2.2), zero_mul]
  · have hnab : ¬ (Nat.sqrt a ^ 2 = a ∧ Nat.sqrt b ^ 2 = b) := fun ⟨hsa, hsb⟩ ↦
      hsq (by rw [show a * b = (Nat.sqrt a * Nat.sqrt b) ^ 2 by rw [mul_pow, hsa, hsb],
        Nat.sqrt_eq'])
    rw [sqMob_apply, sqMob_apply, sqMob_apply]
    by_cases hsa : Nat.sqrt a ^ 2 = a <;> by_cases hsb : Nat.sqrt b ^ 2 = b
    · exact (hnab ⟨hsa, hsb⟩).elim
    · simp [hsq, hsb]
    · simp [hsq, hsa]
    · simp [hsq, hsa]

/-- Prime-power evaluation of `sqMob S` when every element of `S` is prime. -/
theorem sqMob_prime_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) :
    sqMob S (p ^ e) = if p ∈ S then 0 else if e = 2 then -1 else 0 := by
  by_cases hpS : p ∈ S
  · rw [sqMob_apply]; split_ifs with h1
    · exact absurd (hp.dvd_of_dvd_pow (by rw [h1.2.1]; exact dvd_pow_self p (by omega)))
        (h1.2.2 p hpS)
    · simp
  · by_cases he2 : e = 2
    · subst he2
      have hndvd : ∀ q ∈ S, ¬ q ∣ p := fun q hq hqp ↦
        hpS (((Nat.prime_dvd_prime_iff_eq (hS q hq) hp).mp hqp) ▸ hq)
      rw [sqMob_sq S hp.ne_zero, ite_eq_left_iff.mpr fun h ↦ (h hndvd).elim,
        ArithmeticFunction.moebius_apply_prime hp]
      simp [hpS]
    · rw [sqMob_apply]; split_ifs with hcond
      · have heven : Even e := by
          have hv := congrArg (fun n ↦ n.factorization p) hcond.2.1
          simp only [Nat.factorization_pow, smul_apply, smul_eq_mul,
            hp.factorization_self, mul_one] at hv
          exact ⟨(Nat.sqrt (p ^ e)).factorization p, by omega⟩
        obtain ⟨k, hk⟩ := heven
        have hrt : Nat.sqrt (p ^ e) = p ^ k := by
          rw [show p ^ e = (p ^ k) ^ 2 by rw [← pow_mul, hk]; ring_nf, Nat.sqrt_eq']
        have hnsq : ¬ Squarefree (p ^ k) := fun hsf ↦
          hp.ne_one (Nat.isUnit_iff.mp (hsf p (by rw [← pow_two]; exact pow_dvd_pow p (by omega))))
        rw [hrt, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
      · rfl

private theorem abs_moebius_le_one (m : ℕ) : |(μ m : ℝ)| ≤ 1 := by
  by_cases h : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; push_cast; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- Uniform norm bound `‖sqMob S n‖ ≤ 1`. -/
theorem norm_sqMob_le_one (S : Finset ℕ) (n : ℕ) : ‖sqMob S n‖ ≤ 1 := by
  rw [sqMob_apply]; split_ifs
  · simpa [Complex.norm_intCast] using abs_moebius_le_one (Nat.sqrt n)
  · simp

private noncomputable def sqMobR (S : Finset ℕ) (m : ℕ) : ℝ :=
  if ∀ p ∈ S, ¬ p ∣ m then (μ m : ℝ) / (m : ℝ) ^ 2 else 0

private theorem abs_sqMobR_le (S : Finset ℕ) (m : ℕ) : |sqMobR S m| ≤ 1 / (m : ℝ) ^ 2 := by
  dsimp [sqMobR]; split_ifs
  · rw [abs_div, abs_of_nonneg (sq_nonneg (m : ℝ))]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one m) (sq_nonneg _)
  · rw [abs_zero]; positivity

private theorem summable_sqMobR (S : Finset ℕ) : Summable (sqMobR S) :=
  Summable.of_norm_bounded (by simpa only [one_div] using
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)) fun m ↦ by
      simpa [Real.norm_eq_abs] using abs_sqMobR_le S m

private theorem hasSum_sqMobR {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    HasSum (sqMobR S) ((6 / Real.pi ^ 2 : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)⁻¹) := by
  induction S using Finset.induction with
  | empty =>
    simp only [prod_empty, mul_one]
    exact PaperLib.ArithmeticFunction.hasSum_moebius_div_sq.congr_fun fun _ ↦ by simp [sqMobR]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    have hsplit : ∀ m : ℕ, sqMobR S m =
        sqMobR (insert p S) m + (if p ∣ m then sqMobR S m else 0) := fun m ↦ by
      dsimp [sqMobR]; by_cases hpm : p ∣ m
      · simp [hpm]
      · simp [hpm]
    have hmul : ∀ k : ℕ, sqMobR S (p * k) = -(1 / (p : ℝ) ^ 2) * sqMobR (insert p S) k := fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0; · simp [sqMobR]
      by_cases hpk : p ∣ k
      · obtain ⟨t, rfl⟩ := hpk
        have hnsq : ¬ Squarefree (p * (p * t)) := fun hsf ↦
          hp.ne_one (Nat.isUnit_iff.mp (hsf p ⟨t, by ring⟩))
        dsimp [sqMobR]
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      · have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpk
        have hcond : (∀ q ∈ S, ¬ q ∣ p * k) ↔ (∀ q ∈ insert p S, ¬ q ∣ k) := by
          refine ⟨fun h q hq hqk ↦ ?_, fun h q hqS hqpk ↦ ?_⟩
          · rcases mem_insert.mp hq with rfl | hqS
            · exact hpk hqk
            · exact h q hqS (dvd_mul_of_dvd_right hqk p)
          · rcases (hS' q hqS).dvd_mul.mp hqpk with hqp | hqk
            · exact hpS (((Nat.prime_dvd_prime_iff_eq (hS' q hqS) hp).mp hqp) ▸ hqS)
            · exact h q (mem_insert_of_mem hqS) hqk
        dsimp [sqMobR]; simp only [hcond]; split_ifs
        · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
        · ring
    have hsum_ins := (summable_sqMobR (insert p S)).hasSum
    set T := ∑' m, sqMobR (insert p S) m
    have hdiv_sum : HasSum (fun m : ℕ ↦ if p ∣ m then sqMobR S m else 0)
        (-(1 / (p : ℝ) ^ 2) * T) := by
      refine ((mul_right_injective₀ hp.ne_zero).hasSum_iff fun m hm ↦ ?_).mp
        ((hsum_ins.mul_left _).congr_fun fun k ↦ by simp [hmul])
      simp [show ¬ p ∣ m from fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩]
    have heq_val := (show HasSum (sqMobR S) (T + -(1 / (p : ℝ) ^ 2) * T) by
      simpa only [← hsplit] using hsum_ins.add hdiv_sum).unique (ih hS')
    have hfac_ne : (1 : ℝ) - 1 / (p : ℝ) ^ 2 ≠ 0 := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      linarith
    have hT : T = (6 / Real.pi ^ 2 : ℝ) * ∏ q ∈ insert p S, (1 - 1 / (q : ℝ) ^ 2)⁻¹ := by
      rw [prod_insert hpS]
      have h1 : (1 - 1 / (p : ℝ) ^ 2) * T =
          (6 / Real.pi ^ 2 : ℝ) * ∏ q ∈ S, (1 - 1 / (q : ℝ) ^ 2)⁻¹ := by linarith
      calc T = (1 - 1 / (p : ℝ) ^ 2)⁻¹ * ((1 - 1 / (p : ℝ) ^ 2) * T) := by field_simp
        _ = (6 / Real.pi ^ 2 : ℝ) * ((1 - 1 / (p : ℝ) ^ 2)⁻¹ *
            ∏ q ∈ S, (1 - 1 / (q : ℝ) ^ 2)⁻¹) := by rw [h1]; ring
    exact hT ▸ hsum_ins

/-- Exact evaluation of `∑' n, sqMob S n / n` at `s = 1` when every element of `S` is prime. -/
theorem hasSum_sqMob_div {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    HasSum (fun n : ℕ ↦ sqMob S n / (n : ℂ))
      (((6 / Real.pi ^ 2 : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hR := Complex.ofRealCLM.hasSum (hasSum_sqMobR hS)
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := fun _ _ hab ↦ by
    simpa [Nat.sqrt_eq'] using congrArg Nat.sqrt hab
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp (hR.congr_fun fun m ↦ ?_)
  · simp [sqMob_apply, show Nat.sqrt n ^ 2 ≠ n from fun hsq ↦ hn ⟨Nat.sqrt n, hsq⟩]
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp [sqMobR]
    · simp only [Function.comp_apply, sqMob_sq S hm0, sqMobR, Complex.ofRealCLM_apply]
      split_ifs <;> simp

private theorem sum_Icc_sq_filter_eq {M : Type*} [AddCommMonoid M] (F : ℕ → M) (x : ℝ) :
    (∑ d ∈ (Icc 1 ⌊x⌋₊).filter (fun d ↦ Nat.sqrt d ^ 2 = d), F d) =
      ∑ m ∈ Icc 1 ⌊Real.sqrt x⌋₊, F (m ^ 2) := by
  refine sum_nbij' (fun d ↦ Nat.sqrt d) (fun m ↦ m ^ 2) ?_ ?_ (fun _ h ↦ (mem_filter.mp h).2)
    (fun m _ ↦ Nat.sqrt_eq' m) (fun _ h ↦ by rw [(mem_filter.mp h).2])
  · intro d hd
    rcases mem_filter.mp hd with ⟨hdI, hsq⟩; rcases mem_Icc.mp hdI with ⟨hd1, hdx⟩
    have hx0 : 0 ≤ x := by
      by_contra h; push Not at h; rw [Nat.floor_of_nonpos h.le] at hdx; omega
    have hrt1 : 1 ≤ Nat.sqrt d := by
      by_contra h; have : Nat.sqrt d = 0 := by omega
      rw [this] at hsq; omega
    refine mem_Icc.mpr ⟨hrt1, Nat.le_floor ?_⟩
    rw [Real.le_sqrt (by positivity) hx0, show (Nat.sqrt d : ℝ) ^ 2 = (d : ℝ) by exact_mod_cast hsq]
    exact (Nat.cast_le.mpr hdx).trans (Nat.floor_le hx0)
  · intro m hm
    rcases mem_Icc.mp hm with ⟨hm1, hmx⟩
    have hx0 : 0 ≤ x := by
      by_contra h; push Not at h
      rw [Real.sqrt_eq_zero_of_nonpos h.le, Nat.floor_zero] at hmx; omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, Nat.le_floor ?_⟩, by rw [Nat.sqrt_eq']⟩
    have hle := (Nat.cast_le.mpr hmx).trans (Nat.floor_le (Real.sqrt_nonneg x))
    have hsq := sq_le_sq' (by linarith) hle; rw [Real.sq_sqrt hx0] at hsq; exact_mod_cast hsq

/-- Asymptotic tail bound `O(1 / √x)` for the partial sums of `sqMob S n / n`. -/
theorem isBigO_sum_sqMob_div_sub {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, sqMob S n / (n : ℂ)) -
      (((6 / Real.pi ^ 2 : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ))
    =O[atTop] (fun x : ℝ ↦ 1 / Real.sqrt x) := by
  have hsum := hasSum_sqMobR hS
  rw [isBigO_iff]
  refine ⟨2, eventually_atTop.mpr ⟨1, fun x hx1 ↦ ?_⟩⟩
  set M := ⌊Real.sqrt x⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.sqrt_le_sqrt hx1)
  have hsq_eq : (∑ n ∈ Icc 1 ⌊x⌋₊, sqMob S n / (n : ℂ)) = ∑ m ∈ Icc 1 M, (sqMobR S m : ℂ) := by
    rw [← sum_filter_of_ne (p := fun n ↦ Nat.sqrt n ^ 2 = n) (fun n _ hne ↦ by
      by_contra hnsq; exact hne (by simp [sqMob_apply, hnsq])), sum_Icc_sq_filter_eq]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
    simp only [sqMob_sq S hm0, sqMobR]; split_ifs <;> simp
  rw [hsq_eq, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)]
  have hpart : (∑ m ∈ Icc 1 M, sqMobR S m) = ∑ m ∈ range (M + 1), sqMobR S m := by
    induction M with
    | zero => simp [sqMobR]
    | succ m ih => rw [sum_Icc_succ_top (Nat.succ_pos m), sum_range_succ, ih]
  rw [hpart]
  set L := (6 / Real.pi ^ 2 : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)⁻¹
  have htail : HasSum (fun k : ℕ ↦ sqMobR S (k + (M + 1)))
      (L - ∑ m ∈ range (M + 1), sqMobR S m) :=
    (hasSum_nat_add_iff (M + 1)).mpr (by rwa [sub_add_cancel])
  have htele : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + M : ℝ) * (k + M + 1))) (1 / (M : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    have hpt : ∀ K : ℕ, (∑ k ∈ range K, (1 : ℝ) / ((k + M : ℝ) * (k + M + 1))) =
        1 / (M : ℝ) - 1 / (K + M : ℝ) := fun K ↦ by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ, ih]; push_cast
        field_simp [show (K + M : ℝ) ≠ 0 by positivity, show (K + M + 1 : ℝ) ≠ 0 by positivity]
        ring
    simp_rw [hpt]
    have hlim : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (K + M : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / (M : ℝ))).sub hlim
  have hle_tail : |L - ∑ m ∈ range (M + 1), sqMobR S m| ≤ 1 / (M : ℝ) := by
    rw [← htail.tsum_eq, ← htele.tsum_eq]
    refine (norm_tsum_le_tsum_norm htail.summable.norm).trans
      (Summable.tsum_le_tsum (fun k ↦ ?_) htail.summable.norm htele.summable)
    rw [Real.norm_eq_abs]
    refine (abs_sqMobR_le S (k + (M + 1))).trans ?_
    rw [show ((k + (M + 1) : ℕ) : ℝ) = (k + M + 1 : ℝ) by push_cast; ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [abs_sub_comm]
  refine hle_tail.trans ?_
  have hlt : Real.sqrt x < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
  have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by linarith))]; linarith

/-- Uniform bound on `∑_{d ≤ x} ‖sqMob S d‖ / d`. -/
theorem exists_bound_sum_norm_sqMob_div (S : Finset ℕ) :
    ∃ C₁ : ℝ, ∀ x : ℝ, 0 ≤ x → ∑ d ∈ Icc 1 ⌊x⌋₊, ‖sqMob S d‖ / (d : ℝ) ≤ C₁ := by
  refine ⟨2, fun x _ ↦ ?_⟩
  rw [← sum_filter_of_ne (p := fun d ↦ Nat.sqrt d ^ 2 = d) (fun d _ hne ↦ by
    by_contra hnsq; exact hne (by simp [sqMob_apply, hnsq])), sum_Icc_sq_filter_eq]
  refine (sum_le_sum fun m _ ↦ ?_).trans (sum_Icc_one_div_sq_le _)
  push_cast; exact div_le_div_of_nonneg_right (norm_sqMob_le_one S (m ^ 2)) (by positivity)

/-- Uniform bound on `∑_{d ≤ x} ‖sqMob S d‖ * log d / d`. -/
theorem exists_bound_sum_norm_sqMob_mul_log_div (S : Finset ℕ) :
    ∃ C₂ : ℝ, ∀ x : ℝ, 0 ≤ x →
      ∑ d ∈ Icc 1 ⌊x⌋₊, ‖sqMob S d‖ * Real.log (d : ℝ) / (d : ℝ) ≤ C₂ := by
  refine ⟨12, fun x _ ↦ ?_⟩
  rw [← sum_filter_of_ne (p := fun d ↦ Nat.sqrt d ^ 2 = d) (fun d _ hne ↦ by
    by_contra hnsq; exact hne (by simp [sqMob_apply, hnsq])), sum_Icc_sq_filter_eq]
  have hterm : ∀ m ∈ Icc 1 ⌊Real.sqrt x⌋₊,
      ‖sqMob S (m ^ 2)‖ * Real.log ((m ^ 2 : ℕ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) ≤
        4 * ((1 : ℝ) / ((m : ℝ) * Real.sqrt m)) := fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    have hmpos : (0 : ℝ) < m := by linarith
    have hlog : Real.log ((m : ℝ) ^ 2) ≤ 4 * Real.sqrt m := by
      rw [Real.log_pow]
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hmpos)
      rw [Real.log_sqrt hmpos.le] at h2; push_cast; linarith
    push_cast
    exact (div_le_div_of_nonneg_right (mul_le_mul (norm_sqMob_le_one S _) hlog
      (Real.log_nonneg (by nlinarith)) zero_le_one) (by positivity)).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr hmpos).ne']; rw [Real.sq_sqrt hmpos.le])
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]; linarith [sum_Icc_one_div_mul_sqrt_le ⌊Real.sqrt x⌋₊]

/-- The finite-support ramified correction arithmetic function: supported on squarefree `n ≥ 1`
whose prime factors lie in `R`, with value `∏ p ∈ n.primeFactors, (-ε p)`. -/
noncomputable def ramFin (R : Finset ℕ) (ε : ℕ → ℂ) : ArithmeticFunction ℂ where
  toFun n := if Squarefree n ∧ n.primeFactors ⊆ R then ∏ p ∈ n.primeFactors, (-ε p) else 0
  map_zero' := by simp

/-- Function-level unfolding of `ramFin`. -/
theorem ramFin_def (R : Finset ℕ) (ε : ℕ → ℂ) :
    ⇑(ramFin R ε) = fun n ↦
      if Squarefree n ∧ n.primeFactors ⊆ R then ∏ p ∈ n.primeFactors, (-ε p) else 0 := by rfl

/-- Pointwise evaluation of `ramFin`. -/
@[simp]
theorem ramFin_apply (R : Finset ℕ) (ε : ℕ → ℂ) (n : ℕ) :
    ramFin R ε n =
      if Squarefree n ∧ n.primeFactors ⊆ R then ∏ p ∈ n.primeFactors, (-ε p) else 0 := by rfl

/-- `ramFin R ε` is multiplicative for every finite set `R` and weight `ε`. -/
theorem isMultiplicative_ramFin (R : Finset ℕ) (ε : ℕ → ℂ) :
    (ramFin R ε).IsMultiplicative := by
  refine ⟨by simp [ramFin_apply], ?_⟩
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have hiff : (Squarefree (a * b) ∧ (a * b).primeFactors ⊆ R) ↔
      (Squarefree a ∧ a.primeFactors ⊆ R) ∧ (Squarefree b ∧ b.primeFactors ⊆ R) := by
    rw [Nat.squarefree_mul hab, Nat.primeFactors_mul ha hb, union_subset_iff]; tauto
  simp only [ramFin_apply, hiff]
  by_cases h1 : Squarefree a ∧ a.primeFactors ⊆ R <;>
    by_cases h2 : Squarefree b ∧ b.primeFactors ⊆ R <;>
    simp [h1, h2, Nat.primeFactors_mul ha hb, prod_union hab.disjoint_primeFactors]

/-- Prime-power evaluation of `ramFin R ε`. -/
theorem ramFin_prime_pow (R : Finset ℕ) (ε : ℕ → ℂ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ramFin R ε (p ^ e) = if p ∈ R ∧ e = 1 then -ε p else 0 := by
  rw [ramFin_apply]; by_cases he1 : e = 1
  · subst he1
    simp only [pow_one, hp.squarefree, hp.primeFactors, singleton_subset_iff, true_and, and_true,
      prod_singleton]
  · have hnsq : ¬ Squarefree (p ^ e) := fun hsf ↦
      hp.ne_one (Nat.isUnit_iff.mp (hsf p (by rw [← pow_two]; exact pow_dvd_pow p (by omega))))
    simp [he1, hnsq]

/-- `ramFin R ε` vanishes beyond `∏ p ∈ R, p` when every element of `R` is prime. -/
theorem ramFin_eq_zero_of_gt_prod {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) (ε : ℕ → ℂ)
    {n : ℕ} (hn : ∏ p ∈ R, p < n) : ramFin R ε n = 0 := by
  have hnd : ¬ (Squarefree n ∧ n.primeFactors ⊆ R) := fun ⟨hsf, hsub⟩ ↦ by
    have hprod := Nat.prod_primeFactors_of_squarefree hsf
    have hle := prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦ (hR p hp).one_le
    omega
  simp [ramFin_apply, hnd]

private theorem squarefree_and_primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction with
  | empty => simp
  | @insert q U hqU ih =>
    have hq : q.Prime := hT q (mem_insert_self q U)
    have hU : ∀ p ∈ U, p.Prime := fun p hp ↦ hT p (mem_insert_of_mem hp)
    obtain ⟨hsfU, hpfU⟩ := ih hU
    rw [prod_insert hqU]
    have hcop : Nat.Coprime q (∏ p ∈ U, p) := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes hq (hU p hp)).mpr fun heq ↦ hqU (heq ▸ hp)
    have hU0 : (∏ p ∈ U, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp ↦ (hU p hp).ne_zero
    exact ⟨(Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, hsfU⟩, by
      rw [Nat.primeFactors_mul hq.ne_zero hU0, hq.primeFactors, hpfU, singleton_union]⟩

/-- Exact finite-sum evaluation of `∑_{d ≤ N} ramFin R ε d / d` once `N ≥ ∏ p ∈ R, p`. -/
theorem sum_ramFin_div_eq_prod {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) (ε : ℕ → ℂ)
    {N : ℕ} (hN : ∏ p ∈ R, p ≤ N) :
    (∑ d ∈ Icc 1 N, ramFin R ε d / (d : ℂ)) = ∏ p ∈ R, (1 - ε p / (p : ℂ)) := by
  rw [show (∏ p ∈ R, (1 - ε p / (p : ℂ))) = ∑ T ∈ R.powerset, ∏ p ∈ T, (-ε p / (p : ℂ)) by
    rw [show (∏ p ∈ R, (1 - ε p / (p : ℂ))) = ∏ p ∈ R, (1 + (-ε p / (p : ℂ))) from
      prod_congr rfl fun _ _ ↦ by ring, prod_one_add],
    ← sum_filter_of_ne (p := fun d ↦ Squarefree d ∧ d.primeFactors ⊆ R)
      (fun d _ hne ↦ by by_contra hc; exact hne (by simp [ramFin_apply, hc]))]
  refine sum_nbij' (fun d ↦ d.primeFactors) (fun T ↦ ∏ p ∈ T, p)
    (fun _ hd ↦ mem_powerset.mpr (mem_filter.mp hd).2.2) ?_
    (fun _ hd ↦ Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.1)
    (fun _ hT ↦ (squarefree_and_primeFactors_prod_primes fun p hp ↦
      hR p (mem_powerset.mp hT hp)).2) ?_
  · intro T hT
    have hTR : T ⊆ R := mem_powerset.mp hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp ↦ hR p (hTR hp)
    obtain ⟨hsfT, hpfT⟩ := squarefree_and_primeFactors_prod_primes hTp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨one_le_prod fun p hp ↦ (hTp p hp).one_le,
      (prod_le_prod_of_subset_of_one_le hTR fun p hp _ ↦ (hR p hp).one_le).trans hN⟩,
      hsfT, by rw [hpfT]; exact hTR⟩
  · intro d hd
    rcases mem_filter.mp hd with ⟨_, hsf, hsub⟩
    simp only [ramFin_apply, hsf, hsub, and_self, ↓reduceIte]
    rw [show (d : ℂ) = ∏ p ∈ d.primeFactors, (p : ℂ) by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf], ← prod_div_distrib]

private theorem sum_Icc_norm_mul_div_le (f g : ArithmeticFunction ℂ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, ‖(f * g) d‖ / (d : ℝ)) ≤
      (∑ a ∈ Icc 1 ⌊x⌋₊, ‖f a‖ / (a : ℝ)) * (∑ b ∈ Icc 1 ⌊x⌋₊, ‖g b‖ / (b : ℝ)) := by
  let fa : ArithmeticFunction ℝ := ⟨fun a ↦ ‖f a‖ / (a : ℝ), by simp⟩
  let ga : ArithmeticFunction ℝ := ⟨fun b ↦ ‖g b‖ / (b : ℝ), by simp⟩
  have hle : ∀ d ∈ Icc 1 ⌊x⌋₊, ‖(f * g) d‖ / (d : ℝ) ≤ (fa * ga) d := fun d hd ↦ by
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) hdpos.le).trans_eq ?_
    rw [sum_div]
    exact sum_congr rfl fun ab hab ↦ by
      have hp : (ab.1 : ℝ) * (ab.2 : ℝ) = (d : ℝ) := by
        exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hab).1
      rw [norm_mul, ← hp]; dsimp [fa, ga]; ring
  calc (∑ d ∈ Icc 1 ⌊x⌋₊, ‖(f * g) d‖ / (d : ℝ))
      ≤ ∑ a ∈ Icc 1 ⌊x⌋₊, fa a * PaperLib.ArithmeticFunction.summatory ga (x / a) := by
        rw [← PaperLib.ArithmeticFunction.summatory_mul_eq_sum_mul_summatory,
          PaperLib.ArithmeticFunction.summatory_apply]
        exact sum_le_sum hle
    _ ≤ (∑ a ∈ Icc 1 ⌊x⌋₊, ‖f a‖ / (a : ℝ)) * (∑ b ∈ Icc 1 ⌊x⌋₊, ‖g b‖ / (b : ℝ)) := by
        rw [show (∑ a ∈ Icc 1 ⌊x⌋₊, ‖f a‖ / (a : ℝ)) * (∑ b ∈ Icc 1 ⌊x⌋₊, ‖g b‖ / (b : ℝ)) =
          ∑ a ∈ Icc 1 ⌊x⌋₊, fa a * PaperLib.ArithmeticFunction.summatory ga x by
            rw [← sum_mul, PaperLib.ArithmeticFunction.summatory_apply]; rfl]
        exact sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
          (PaperLib.ArithmeticFunction.summatory_mono_of_nonneg (fun _ ↦ by dsimp [ga]; positivity)
            (div_le_self hx (by exact_mod_cast (mem_Icc.mp ha).1))) (by dsimp [fa]; positivity)

private theorem sum_Icc_norm_mul_log_div_le (f g : ArithmeticFunction ℂ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, ‖(f * g) d‖ * Real.log (d : ℝ) / (d : ℝ)) ≤
      (∑ a ∈ Icc 1 ⌊x⌋₊, ‖f a‖ * Real.log (a : ℝ) / (a : ℝ)) *
        (∑ b ∈ Icc 1 ⌊x⌋₊, ‖g b‖ / (b : ℝ)) +
      (∑ a ∈ Icc 1 ⌊x⌋₊, ‖f a‖ / (a : ℝ)) *
        (∑ b ∈ Icc 1 ⌊x⌋₊, ‖g b‖ * Real.log (b : ℝ) / (b : ℝ)) := by
  let fa : ArithmeticFunction ℝ := ⟨fun a ↦ ‖f a‖ / (a : ℝ), by simp⟩
  let ga : ArithmeticFunction ℝ := ⟨fun b ↦ ‖g b‖ / (b : ℝ), by simp⟩
  let fla : ArithmeticFunction ℝ := ⟨fun a ↦ ‖f a‖ * Real.log (a : ℝ) / (a : ℝ), by simp⟩
  let gla : ArithmeticFunction ℝ := ⟨fun b ↦ ‖g b‖ * Real.log (b : ℝ) / (b : ℝ), by simp⟩
  have hgla_nn : ∀ b, 0 ≤ gla b := fun b ↦ by
    dsimp [gla]; rcases b with _ | b
    · simp
    · exact div_nonneg (mul_nonneg (norm_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos b))) (by positivity)
  have hle : ∀ d ∈ Icc 1 ⌊x⌋₊,
      ‖(f * g) d‖ * Real.log (d : ℝ) / (d : ℝ) ≤ (fla * ga) d + (fa * gla) d := fun d hd ↦ by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
      ← sum_add_distrib]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.log_nonneg hd1))
      (by linarith)).trans_eq ?_
    rw [sum_mul, sum_div]
    exact sum_congr rfl fun ab hab ↦ by
      have hm := Nat.mem_divisorsAntidiagonal.mp hab
      have ha0 : (ab.1 : ℝ) ≠ 0 := by
        exact_mod_cast (show ab.1 ≠ 0 from fun h ↦ hm.2 (by rw [← hm.1, h, zero_mul]))
      have hb0 : (ab.2 : ℝ) ≠ 0 := by
        exact_mod_cast (show ab.2 ≠ 0 from fun h ↦ hm.2 (by rw [← hm.1, h, mul_zero]))
      have hp : (ab.1 : ℝ) * (ab.2 : ℝ) = (d : ℝ) := by exact_mod_cast hm.1
      rw [norm_mul, ← hp, Real.log_mul ha0 hb0]; dsimp [fa, ga, fla, gla]; ring
  calc (∑ d ∈ Icc 1 ⌊x⌋₊, ‖(f * g) d‖ * Real.log (d : ℝ) / (d : ℝ))
      ≤ (∑ a ∈ Icc 1 ⌊x⌋₊, fla a * PaperLib.ArithmeticFunction.summatory ga (x / a)) +
        (∑ a ∈ Icc 1 ⌊x⌋₊, fa a * PaperLib.ArithmeticFunction.summatory gla (x / a)) := by
        rw [← PaperLib.ArithmeticFunction.summatory_mul_eq_sum_mul_summatory,
          ← PaperLib.ArithmeticFunction.summatory_mul_eq_sum_mul_summatory,
          PaperLib.ArithmeticFunction.summatory_apply, PaperLib.ArithmeticFunction.summatory_apply,
          ← sum_add_distrib]
        exact sum_le_sum hle
    _ ≤ _ := by
        rw [show (∑ a ∈ Icc 1 ⌊x⌋₊, ‖f a‖ * Real.log (a : ℝ) / (a : ℝ)) *
              (∑ b ∈ Icc 1 ⌊x⌋₊, ‖g b‖ / (b : ℝ)) =
            ∑ a ∈ Icc 1 ⌊x⌋₊, fla a * PaperLib.ArithmeticFunction.summatory ga x by
              rw [← sum_mul, PaperLib.ArithmeticFunction.summatory_apply]; rfl,
          show (∑ a ∈ Icc 1 ⌊x⌋₊, ‖f a‖ / (a : ℝ)) *
              (∑ b ∈ Icc 1 ⌊x⌋₊, ‖g b‖ * Real.log (b : ℝ) / (b : ℝ)) =
            ∑ a ∈ Icc 1 ⌊x⌋₊, fa a * PaperLib.ArithmeticFunction.summatory gla x by
              rw [← sum_mul, PaperLib.ArithmeticFunction.summatory_apply]; rfl]
        exact add_le_add
          (sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
            (PaperLib.ArithmeticFunction.summatory_mono_of_nonneg
              (fun _ ↦ by dsimp [ga]; positivity)
              (div_le_self hx (by exact_mod_cast (mem_Icc.mp ha).1)))
            (by dsimp [fla]; exact div_nonneg (mul_nonneg (norm_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp ha).1))) (by positivity)))
          (sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
            (PaperLib.ArithmeticFunction.summatory_mono_of_nonneg hgla_nn
              (div_le_self hx (by exact_mod_cast (mem_Icc.mp ha).1))) (by dsimp [fa]; positivity))

private theorem sum_Icc_ramFin_le (R : Finset ℕ) (ε : ℕ → ℂ) {F : ℕ → ℝ}
    (hF_nn : ∀ b, 1 ≤ b → 0 ≤ F b) (hF_zero : ∀ b, ramFin R ε b = 0 → F b = 0) (N : ℕ) :
    (∑ b ∈ Icc 1 N, F b) ≤ ∑ b ∈ Icc 1 (∏ p ∈ R.filter Nat.Prime, p), F b := by
  set P := ∏ p ∈ R.filter Nat.Prime, p
  have hsupp : ∀ b, ramFin R ε b ≠ 0 → b ≤ P := fun b hb ↦ by
    have hc : Squarefree b ∧ b.primeFactors ⊆ R := by
      by_contra h; exact hb (by simp [ramFin_apply, h])
    have hsub : b.primeFactors ⊆ R.filter Nat.Prime := fun p hp ↦
      mem_filter.mpr ⟨hc.2 hp, Nat.prime_of_mem_primeFactors hp⟩
    rw [← Nat.prod_primeFactors_of_squarefree hc.1]
    exact prod_le_prod_of_subset_of_one_le hsub fun _ hp _ ↦ (mem_filter.mp hp).2.one_le
  rw [← sum_filter_of_ne (p := fun b ↦ b ≤ P) (fun b _ hne ↦ by
    by_contra hgt; push Not at hgt
    exact hne (hF_zero b (by by_contra hnz; exact absurd (hsupp b hnz) (not_le.mpr hgt))))]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hb ↦
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩)
    (fun b hb _ ↦ hF_nn b (mem_Icc.mp hb).1)

/-- Uniform bound on `∑_{d ≤ x} ‖(sqMob (C ∪ R) * ramFin R ε) d‖ / d`. -/
theorem exists_bound_sum_norm_sqMob_mul_ramFin_div (C R : Finset ℕ) (ε : ℕ → ℂ) :
    ∃ C₁ : ℝ, ∀ x : ℝ, 0 ≤ x →
      ∑ d ∈ Icc 1 ⌊x⌋₊, ‖(sqMob (C ∪ R) * ramFin R ε) d‖ / (d : ℝ) ≤ C₁ := by
  obtain ⟨Cs, hCs⟩ := exists_bound_sum_norm_sqMob_div (C ∪ R)
  exact ⟨max 0 Cs * ∑ b ∈ Icc 1 (∏ p ∈ R.filter Nat.Prime, p), ‖ramFin R ε b‖ / (b : ℝ),
    fun x hx ↦ (sum_Icc_norm_mul_div_le _ _ hx).trans
      (mul_le_mul ((hCs x hx).trans (le_max_right 0 Cs))
        (sum_Icc_ramFin_le R ε (fun _ _ ↦ by positivity) (fun _ h0 ↦ by simp [h0]) ⌊x⌋₊)
        (sum_nonneg fun _ _ ↦ by positivity) (le_max_left _ _))⟩

/-- Uniform bound on `∑_{d ≤ x} ‖(sqMob (C ∪ R) * ramFin R ε) d‖ * log d / d`. -/
theorem exists_bound_sum_norm_sqMob_mul_ramFin_mul_log_div (C R : Finset ℕ) (ε : ℕ → ℂ) :
    ∃ C₂ : ℝ, ∀ x : ℝ, 0 ≤ x →
      ∑ d ∈ Icc 1 ⌊x⌋₊, ‖(sqMob (C ∪ R) * ramFin R ε) d‖ * Real.log (d : ℝ) / (d : ℝ) ≤ C₂ := by
  obtain ⟨Cs1, hCs1⟩ := exists_bound_sum_norm_sqMob_div (C ∪ R)
  obtain ⟨Cs2, hCs2⟩ := exists_bound_sum_norm_sqMob_mul_log_div (C ∪ R)
  set P := ∏ p ∈ R.filter Nat.Prime, p
  refine ⟨max 0 Cs2 * (∑ b ∈ Icc 1 P, ‖ramFin R ε b‖ / (b : ℝ)) +
      max 0 Cs1 * (∑ b ∈ Icc 1 P, ‖ramFin R ε b‖ * Real.log (b : ℝ) / (b : ℝ)),
    fun x hx ↦ (sum_Icc_norm_mul_log_div_le _ _ hx).trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul ((hCs2 x hx).trans (le_max_right 0 Cs2))
      (sum_Icc_ramFin_le R ε (fun _ _ ↦ by positivity) (fun _ h0 ↦ by simp [h0]) ⌊x⌋₊)
      (sum_nonneg fun _ _ ↦ by positivity) (le_max_left _ _)
  · exact mul_le_mul ((hCs1 x hx).trans (le_max_right 0 Cs1))
      (sum_Icc_ramFin_le R ε (fun b hb ↦ div_nonneg (mul_nonneg (norm_nonneg _)
        (Real.log_nonneg (by exact_mod_cast hb))) (by positivity))
        (fun _ h0 ↦ by simp [h0]) ⌊x⌋₊)
      (sum_nonneg fun b hb ↦ div_nonneg (mul_nonneg (norm_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hb).1))) (by positivity))
      (le_max_left _ _)

/-- General `O(1 / √x)` asymptotic for the partial sums of `(sqMob (C ∪ R) * ramFin R ε) d / d`. -/
theorem isBigO_sum_sqMob_mul_ramFin_div_sub {C R : Finset ℕ}
    (hP : ∀ p ∈ C ∪ R, p.Prime) (ε : ℕ → ℂ) :
    (fun x : ℝ ↦ (∑ d ∈ Icc 1 ⌊x⌋₊, (sqMob (C ∪ R) * ramFin R ε) d / (d : ℂ)) -
      (((6 / Real.pi ^ 2 : ℝ) * ∏ p ∈ C ∪ R, (1 - 1 / (p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
        ∏ p ∈ R, (1 - ε p / (p : ℂ)))
    =O[atTop] (fun x : ℝ ↦ 1 / Real.sqrt x) := by
  have hR : ∀ p ∈ R, p.Prime := fun p hp ↦ hP p (mem_union_right C hp)
  set P := ∏ p ∈ R, p
  set L₁ : ℂ := (((6 / Real.pi ^ 2 : ℝ) * ∏ p ∈ C ∪ R, (1 - 1 / (p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)
  obtain ⟨Ct, hCt⟩ := (isBigO_sum_sqMob_div_sub hP).bound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hCt
  rw [isBigO_iff]
  refine ⟨max 0 Ct * ∑ b ∈ Icc 1 P, ‖ramFin R ε b‖ / Real.sqrt b,
    eventually_atTop.mpr ⟨max (P : ℝ) (P * max 1 X₀), fun x hx ↦ ?_⟩⟩
  have hPx : (P : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg P) hPx
  let fdiv : ArithmeticFunction ℂ := ⟨fun a ↦ sqMob (C ∪ R) a / (a : ℂ), by simp⟩
  let gdiv : ArithmeticFunction ℂ := ⟨fun b ↦ ramFin R ε b / (b : ℂ), by simp⟩
  have hconv : (∑ d ∈ Icc 1 ⌊x⌋₊, (sqMob (C ∪ R) * ramFin R ε) d / (d : ℂ)) =
      ∑ b ∈ Icc 1 P, (ramFin R ε b / (b : ℂ)) *
        (∑ a ∈ Icc 1 ⌊x / b⌋₊, sqMob (C ∪ R) a / (a : ℂ)) := by
    have h1 : (∑ d ∈ Icc 1 ⌊x⌋₊, (sqMob (C ∪ R) * ramFin R ε) d / (d : ℂ)) =
        PaperLib.ArithmeticFunction.summatory (fdiv * gdiv) x := by
      rw [PaperLib.ArithmeticFunction.summatory_apply]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
      exact sum_congr rfl fun ab hab ↦ by
        have hp : (ab.1 : ℂ) * (ab.2 : ℂ) = (d : ℂ) := by
          exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hab).1
        rw [← hp]; dsimp [fdiv, gdiv]; ring
    rw [h1, PaperLib.ArithmeticFunction.summatory_mul_eq_sum_summatory_mul]
    rw [(sum_subset (Icc_subset_Icc_right (Nat.le_floor hPx)) fun b hb hnot ↦ by
      have hgt : P < b := by
        have := (mem_Icc.mp hb).1; by_contra hle; exact hnot (mem_Icc.mpr ⟨this, by omega⟩)
      change PaperLib.ArithmeticFunction.summatory fdiv (x / b) * (ramFin R ε b / (b : ℂ)) = 0
      rw [ramFin_eq_zero_of_gt_prod hR ε hgt, zero_div, mul_zero]).symm]
    exact sum_congr rfl fun _ _ ↦ by
      rw [PaperLib.ArithmeticFunction.summatory_apply]; dsimp [fdiv, gdiv]; ring
  rw [hconv, ← sum_ramFin_div_eq_prod hR ε le_rfl, mul_sum, ← sum_sub_distrib,
    Real.norm_of_nonneg (by positivity)]
  have hterm : ∀ b ∈ Icc 1 P,
      ‖(ramFin R ε b / (b : ℂ)) * (∑ a ∈ Icc 1 ⌊x / b⌋₊, sqMob (C ∪ R) a / (a : ℂ)) -
        L₁ * (ramFin R ε b / (b : ℂ))‖ ≤
        (max 0 Ct * (1 / Real.sqrt x)) * (‖ramFin R ε b‖ / Real.sqrt b) := fun b hb ↦ by
    have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
    have hbP : (b : ℝ) ≤ P := by exact_mod_cast (mem_Icc.mp hb).2
    have hxb : X₀ ≤ x / b := by
      have h1 : (b : ℝ) * max 1 X₀ ≤ x :=
        (mul_le_mul_of_nonneg_right hbP (by positivity)).trans ((le_max_right _ _).trans hx)
      exact (le_max_right 1 X₀).trans ((le_div_iff₀ (by positivity)).mpr (by linarith))
    have ht := hX₀ (x / b) hxb
    rw [Real.norm_of_nonneg (by positivity), Real.sqrt_div hx0] at ht
    rw [show (ramFin R ε b / (b : ℂ)) * (∑ a ∈ Icc 1 ⌊x / b⌋₊, sqMob (C ∪ R) a / (a : ℂ)) -
        L₁ * (ramFin R ε b / (b : ℂ)) =
        (ramFin R ε b / (b : ℂ)) * ((∑ a ∈ Icc 1 ⌊x / b⌋₊, sqMob (C ∪ R) a / (a : ℂ)) - L₁)
        by ring, norm_mul, norm_div, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right
      (le_max_right 0 Ct) (by positivity))) (by positivity)).trans_eq
      (by field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < b)).ne']
          rw [Real.sq_sqrt (by positivity)]; ring)
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
  rw [← mul_sum]; ring

/-- Specialized `O(1 / √x)` asymptotic for `(sqMob (C ∪ R) * ramFin R (fun _ ↦ 1)) d / d`,
simplifying the local Euler factors at `R` from `(1 - p⁻²)⁻¹ (1 - p⁻¹)` to `(1 + p⁻¹)⁻¹`. -/
theorem isBigO_sum_sqMob_mul_ramFin_one_div_sub {C R : Finset ℕ}
    (hCR : Disjoint C R) (hP : ∀ p ∈ C ∪ R, p.Prime) :
    (fun x : ℝ ↦ (∑ d ∈ Icc 1 ⌊x⌋₊, (sqMob (C ∪ R) * ramFin R (fun _ ↦ 1)) d / (d : ℂ)) -
      (((6 / Real.pi ^ 2 : ℝ) * (∏ p ∈ C, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
        (∏ p ∈ R, (1 + 1 / (p : ℝ))⁻¹) : ℝ) : ℂ))
    =O[atTop] (fun x : ℝ ↦ 1 / Real.sqrt x) := by
  have h := isBigO_sum_sqMob_mul_ramFin_div_sub hP (fun _ ↦ 1)
  have hR : ∀ p ∈ R, p.Prime := fun p hp ↦ hP p (mem_union_right C hp)
  have hconst :
      (((6 / Real.pi ^ 2 : ℝ) * ∏ p ∈ C ∪ R, (1 - 1 / (p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
        (∏ p ∈ R, (1 - (1 : ℂ) / (p : ℂ))) =
      (((6 / Real.pi ^ 2 : ℝ) * (∏ p ∈ C, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
        (∏ p ∈ R, (1 + 1 / (p : ℝ))⁻¹) : ℝ) : ℂ) := by
    rw [show (∏ p ∈ R, (1 - (1 : ℂ) / (p : ℂ))) = ((∏ p ∈ R, (1 - 1 / (p : ℝ)) : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_mul]
    congr 1; rw [prod_union hCR, ← mul_assoc, mul_assoc ((6 / Real.pi ^ 2) * _)]
    congr 1; rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hR p hp).two_le
    have hne1 : (1 : ℝ) - 1 / (p : ℝ) ≠ 0 := by
      have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    rw [show (1 : ℝ) - 1 / (p : ℝ) ^ 2 = (1 - 1 / (p : ℝ)) * (1 + 1 / (p : ℝ)) by ring,
      mul_inv, mul_comm ((1 - 1 / (p : ℝ))⁻¹), mul_assoc, inv_mul_cancel₀ hne1, mul_one]
  simpa only [hconst] using h

/-! ### Part 3: Local Rankin–Selberg Chebyshev Prime-Power Identity -/

/-- The degree-`k` Chebyshev symmetric Laurent sum `U_k(α) = ∑_{j=0}^k α^j (α⁻¹)^{k-j}`. -/
noncomputable def chebyshevRankinSum (α : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ range (k + 1), α ^ j * (α⁻¹) ^ (k - j)

/-- Function-level unfolding of `chebyshevRankinSum`. -/
theorem chebyshevRankinSum_def (α : ℂ) :
    chebyshevRankinSum α = fun k ↦ ∑ j ∈ range (k + 1), α ^ j * (α⁻¹) ^ (k - j) := by rfl

/-- Pointwise evaluation of `chebyshevRankinSum`. -/
@[simp]
theorem chebyshevRankinSum_apply (α : ℂ) (k : ℕ) :
    chebyshevRankinSum α k = ∑ j ∈ range (k + 1), α ^ j * (α⁻¹) ^ (k - j) := by rfl

private theorem chebyshevRankinSum_sub_prev {γ : ℂ} (hγ : γ ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    chebyshevRankinSum γ m - chebyshevRankinSum γ (m - 2) = γ ^ m + (γ⁻¹) ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [chebyshevRankinSum_apply, chebyshevRankinSum_apply, Nat.add_sub_cancel,
    sum_range_succ, sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, pow_zero,
    mul_one]
  have hmid : (∑ j ∈ range (r + 1), γ ^ (j + 1) * (γ⁻¹) ^ (r + 2 - (j + 1))) =
      ∑ j ∈ range (r + 1), γ ^ j * (γ⁻¹) ^ (r - j) :=
    sum_congr rfl fun j hj ↦ by
      have hjle : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show r + 2 - (j + 1) = (r - j) + 1 by omega, pow_succ, pow_succ,
        show γ ^ j * γ * ((γ⁻¹) ^ (r - j) * γ⁻¹) =
          γ ^ j * (γ⁻¹) ^ (r - j) * (γ * γ⁻¹) by ring, mul_inv_cancel₀ hγ, mul_one]
  rw [hmid]; ring

/-- Local Rankin–Selberg prime-power identity for Chebyshev symmetric sums:
for nonzero `α, β : ℂ` and every `k : ℕ`, `U_k(α) U_k(β)` equals the convolution of
`U_j(α β⁻¹)` and `U_{k-j}(α β)` minus the shifted convolution at `k - 2`. -/
theorem chebyshevRankinSum_mul_eq {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (k : ℕ) :
    chebyshevRankinSum α k * chebyshevRankinSum β k =
      (∑ j ∈ range (k + 1),
        chebyshevRankinSum (α * β⁻¹) j * chebyshevRankinSum (α * β) (k - j)) -
      (if 2 ≤ k then
        ∑ j ∈ range (k - 1),
          chebyshevRankinSum (α * β⁻¹) j * chebyshevRankinSum (α * β) (k - 2 - j)
      else 0) := by
  have hγ : α * β ≠ 0 := mul_ne_zero hα hβ
  have hrhs :
      (∑ j ∈ range (k + 1),
        chebyshevRankinSum (α * β⁻¹) j * chebyshevRankinSum (α * β) (k - j)) -
      (if 2 ≤ k then
        ∑ j ∈ range (k - 1),
          chebyshevRankinSum (α * β⁻¹) j * chebyshevRankinSum (α * β) (k - 2 - j)
      else 0) =
      (∑ j ∈ range (k + 1), chebyshevRankinSum (α * β⁻¹) j * (α * β) ^ (k - j)) +
      (∑ j ∈ range k, chebyshevRankinSum (α * β⁻¹) j * ((α * β)⁻¹) ^ (k - j)) := by
    rcases k with _ | _ | k
    · simp [chebyshevRankinSum_apply]
    · simp only [Nat.not_ofNat_le_one, ↓reduceIte, sub_zero, chebyshevRankinSum_apply,
        sum_range_succ, sum_range_zero, zero_add]; ring
    · simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
        show ∀ j, k + 2 - 2 - j = k - j from fun _ ↦ by omega]
      have hsub : (∑ j ∈ range (k + 1),
            chebyshevRankinSum (α * β⁻¹) j * chebyshevRankinSum (α * β) (k + 2 - j)) -
          (∑ j ∈ range (k + 1),
            chebyshevRankinSum (α * β⁻¹) j * chebyshevRankinSum (α * β) (k - j)) =
          (∑ j ∈ range (k + 1), chebyshevRankinSum (α * β⁻¹) j * (α * β) ^ (k + 2 - j)) +
          (∑ j ∈ range (k + 1), chebyshevRankinSum (α * β⁻¹) j * ((α * β)⁻¹) ^ (k + 2 - j)) := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j hj ↦ by
          have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
          rw [← mul_sub, show k - j = (k + 2 - j) - 2 by omega,
            chebyshevRankinSum_sub_prev hγ (by omega), mul_add]
      rw [sum_range_succ (n := k + 2), sum_range_succ (n := k + 1),
        show ∀ a b c d : ℂ, a + b + c - d = (a - d) + b + c from fun _ _ _ _ ↦ by ring, hsub,
        sum_range_succ (n := k + 2), sum_range_succ (n := k + 1), sum_range_succ (n := k + 1)]
      simp only [show k + 2 - (k + 2) = 0 by omega, show k + 2 - (k + 1) = 1 by omega,
        chebyshevRankinSum_apply, sum_range_succ, sum_range_zero, zero_add]
      ring
  rw [hrhs]
  let T : ℕ × ℕ → ℂ := fun p ↦ (α ^ p.1 * (α⁻¹) ^ (k - p.1)) * (β ^ p.2 * (β⁻¹) ^ (k - p.2))
  rw [show chebyshevRankinSum α k * chebyshevRankinSum β k =
      ∑ p ∈ (range (k + 1) ×ˢ range (k + 1)), T p from by
        rw [chebyshevRankinSum_apply, chebyshevRankinSum_apply, sum_mul_sum, sum_product],
    ← sum_filter_add_sum_filter_not (range (k + 1) ×ˢ range (k + 1))
      (fun p : ℕ × ℕ ↦ k ≤ p.1 + p.2)]
  congr 1
  · rw [show (∑ j ∈ range (k + 1), chebyshevRankinSum (α * β⁻¹) j * (α * β) ^ (k - j)) =
        ∑ q ∈ (range (k + 1)).sigma (fun j ↦ range (j + 1)),
          ((α * β⁻¹) ^ q.2 * ((α * β⁻¹)⁻¹) ^ (q.1 - q.2)) * (α * β) ^ (k - q.1) from by
        rw [sum_sigma]; exact sum_congr rfl fun _ _ ↦ by rw [chebyshevRankinSum_apply, sum_mul]]
    refine sum_nbij' (fun p ↦ ⟨2 * k - p.1 - p.2, k - p.2⟩) (fun q ↦ (q.2 + (k - q.1), k - q.2))
      (fun p hp ↦ by
        simp only [mem_filter, mem_product, mem_range, mem_sigma] at hp ⊢; omega)
      (fun q hq ↦ by
        simp only [mem_filter, mem_product, mem_range, mem_sigma] at hq ⊢; omega)
      (fun p hp ↦ by
        simp only [mem_filter, mem_product, mem_range] at hp; ext <;> dsimp only <;> omega)
      (fun q hq ↦ by
        simp only [mem_sigma, mem_range] at hq
        exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))) ?_
    intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    dsimp only [T]; rw [mul_inv, inv_inv, mul_pow, mul_pow, mul_pow]
    set j := 2 * k - p.1 - p.2; set r := k - p.2
    have he1 : r + (k - j) = p.1 := by omega
    have he2 : j - r = k - p.1 := by omega
    have he3 : (j - r) + (k - j) = p.2 := by omega
    calc (α ^ p.1 * (α⁻¹) ^ (k - p.1)) * (β ^ p.2 * (β⁻¹) ^ (k - p.2))
        = (α ^ (r + (k - j)) * (α⁻¹) ^ (j - r)) * (β ^ ((j - r) + (k - j)) * (β⁻¹) ^ r) := by
          rw [he1, he3, he2]
      _ = _ := by rw [pow_add, pow_add]; ring
  · rw [show (∑ j ∈ range k, chebyshevRankinSum (α * β⁻¹) j * ((α * β)⁻¹) ^ (k - j)) =
        ∑ q ∈ (range k).sigma (fun j ↦ range (j + 1)),
          ((α * β⁻¹) ^ q.2 * ((α * β⁻¹)⁻¹) ^ (q.1 - q.2)) * ((α * β)⁻¹) ^ (k - q.1) from by
        rw [sum_sigma]; exact sum_congr rfl fun _ _ ↦ by rw [chebyshevRankinSum_apply, sum_mul]]
    refine sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ (q.2, q.1 - q.2))
      (fun p hp ↦ by
        simp only [mem_filter, mem_product, mem_range, mem_sigma] at hp ⊢; omega)
      (fun q hq ↦ by
        simp only [mem_filter, mem_product, mem_range, mem_sigma] at hq ⊢; omega)
      (fun _ _ ↦ Prod.ext rfl (by dsimp only; omega))
      (fun q hq ↦ by
        simp only [mem_sigma, mem_range] at hq
        exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)) ?_
    intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    dsimp only [T]; rw [mul_inv, mul_inv, inv_inv, mul_pow, mul_pow, mul_pow]
    set j := p.1 + p.2
    have he1 : j - p.1 = p.2 := by omega
    have he2 : (j - p.1) + (k - j) = k - p.1 := by omega
    have he3 : p.1 + (k - j) = k - p.2 := by omega
    calc (α ^ p.1 * (α⁻¹) ^ (k - p.1)) * (β ^ p.2 * (β⁻¹) ^ (k - p.2))
        = (α ^ p.1 * (α⁻¹) ^ ((j - p.1) + (k - j))) *
          (β ^ (j - p.1) * (β⁻¹) ^ (p.1 + (k - j))) := by rw [he2, he1, he3]
      _ = _ := by rw [pow_add, pow_add]; ring

end ModularForm
