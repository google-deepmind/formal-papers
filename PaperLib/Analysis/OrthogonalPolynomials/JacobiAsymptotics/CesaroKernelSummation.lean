module

public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.SoninBounds
import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.LiouvilleEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cesàro Monotonicity, Iterated Abel Summation, and Kernel Weight Bounds

This module develops the summation-by-parts and coefficient-estimate machinery for one-dimensional
Jacobi Cesàro kernels $K_n^{(\alpha,\beta;\gamma)}(1, x)$, under standard Lean axioms.

## Main definitions

- `PaperLib.Polynomial.jacobiTerm` and `PaperLib.Polynomial.jacobiShiftTerm`: normalized Jacobi
  reproducing-kernel summand and parameter-shifted summand.
- `PaperLib.Polynomial.cesaroWeight` and `PaperLib.Polynomial.cesaroShiftWeight`: iterated forward
  differences of Cesàro weights for $r$-fold Abel summation.

## Main results

- `PaperLib.Polynomial.jacobiCesaroKernel_eq_sum_lower`: expresses the $(C, \gamma_2)$ Jacobi
  Cesàro kernel in terms of lower-order $(C, \gamma_1)$ kernels for $\gamma_1 > -1$ (a convex
  combination when $\gamma_2 > \gamma_1$).
- `PaperLib.Polynomial.integral_abs_jacobiCesaroKernel_weighted_le_of_lower`: monotonicity of the
  uniform weighted-$L^1$ bound in the Cesàro order $\gamma$.
- `PaperLib.Polynomial.sum_Ico_cesaroWeight_mul_jacobiTerm` and
  `PaperLib.Polynomial.sum_range_cesaroWeight_mul_jacobiTerm`: exact $r$-fold Abel summation
  identities shifting the Jacobi parameter $\alpha$ to $\alpha + r$.
- `PaperLib.Polynomial.exists_pos_abs_cesaroWeight_le` and
  `PaperLib.Polynomial.exists_pos_abs_cesaroShiftWeight_le`: uniform bounds on the iterated
  forward differences of Cesàro weights.
- `PaperLib.Polynomial.exists_pos_rpow_mul_sum_Ico_window_le`: dyadic power-sum bounds used in the
  four-region endpoint pointwise kernel estimates.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., AMS Colloquium Publications, Vol. 23, 1975.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer
  Monographs in Mathematics, 2013.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Nat

namespace PaperLib.Polynomial

/-! ### Section 1: Utilities, Chu–Vandermonde, and Cesàro Convexity -/

/-- Two-sided comparability `c₁ * b ≤ a ≤ c₂ * b` implies `a ^ s ≤ max (c₁ ^ s) (c₂ ^ s) * b ^ s`
for any real exponent `s`. -/
theorem rpow_le_const_mul_rpow {a b c₁ c₂ s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc₁ : 0 < c₁) (h1 : c₁ * b ≤ a) (h2 : a ≤ c₂ * b) :
    a ^ s ≤ max (c₁ ^ s) (c₂ ^ s) * b ^ s := by
  have hc₂ : 0 < c₂ := by nlinarith
  rcases le_total 0 s with hs | hs
  · calc a ^ s ≤ (c₂ * b) ^ s := Real.rpow_le_rpow ha.le h2 hs
      _ = c₂ ^ s * b ^ s := Real.mul_rpow hc₂.le hb.le
      _ ≤ max (c₁ ^ s) (c₂ ^ s) * b ^ s :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · calc a ^ s ≤ (c₁ * b) ^ s := Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hb) h1 hs
      _ = c₁ ^ s * b ^ s := Real.mul_rpow hc₁.le hb.le
      _ ≤ max (c₁ ^ s) (c₂ ^ s) * b ^ s :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private lemma exists_pos_bound_nat_of_ge {f g : ℕ → ℝ} (hg : ∀ n, 0 < g n)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, f n ≤ C₀ * g n) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, f n ≤ C * g n := by
  induction N₀ generalizing C₀ with
  | zero => exact ⟨C₀, hC₀, fun n ↦ hN₀ n (Nat.zero_le n)⟩
  | succ k ih =>
    let C₁ := max C₀ (f k / g k)
    refine ih (C₀ := C₁) (lt_of_lt_of_le hC₀ (le_max_left _ _)) fun m hm ↦ ?_
    rcases eq_or_lt_of_le hm with hEq | hlt
    · rw [← hEq]
      calc f k = (f k / g k) * g k := (div_mul_cancel₀ _ (hg k).ne').symm
        _ ≤ C₁ * g k := mul_le_mul_of_nonneg_right (le_max_right _ _) (hg k).le
    · exact (hN₀ m hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg m).le)

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf_s : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b :=
      (IntervalIntegrable.sum s hf_s).congr fun x _ ↦ by simp
    simp_rw [sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (mem_insert_self i s)) hsum_int, ih hf_s]

private lemma sum_range_pascal (n : ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ k ∈ range (n + 1), (n.choose k : ℝ) * G (k + 1) (n - k)) +
      (∑ k ∈ range (n + 1), (n.choose k : ℝ) * G k (n + 1 - k)) =
    ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ) * G k (n + 1 - k) := by
  rw [sum_range_succ' (fun k ↦ ((n + 1).choose k : ℝ) * G k (n + 1 - k)),
    sum_range_succ' (fun k ↦ (n.choose k : ℝ) * G k (n + 1 - k))]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub]
  rw [← add_assoc]
  congr 1
  rw [sum_range_succ (fun k ↦ (n.choose k : ℝ) * G (k + 1) (n - k)),
    sum_range_succ (fun k ↦ ((n + 1).choose (k + 1) : ℝ) * G (k + 1) (n - k))]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
  rw [add_right_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have hch : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ n k
  rw [hch]; ring

private lemma ascPochhammer_eval_add_eq_sum_real (x y : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
        (ascPochhammer ℝ k).eval x * (ascPochhammer ℝ (n - k)).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, sum_mul]
    have hsplit : ∀ k ∈ range (n + 1),
        (n.choose k : ℝ) * (ascPochhammer ℝ k).eval x * (ascPochhammer ℝ (n - k)).eval y *
          (x + y + (n : ℝ)) =
        (n.choose k : ℝ) * ((ascPochhammer ℝ (k + 1)).eval x * (ascPochhammer ℝ (n - k)).eval y) +
        (n.choose k : ℝ) *
          ((ascPochhammer ℝ k).eval x * (ascPochhammer ℝ (n + 1 - k)).eval y) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        show (n : ℝ) = (k : ℝ) + ((n - k : ℕ) : ℝ) by exact_mod_cast (Nat.add_sub_of_le hkn).symm]
      ring
    rw [sum_congr rfl hsplit, sum_add_distrib,
      sum_range_pascal n (fun a b ↦ (ascPochhammer ℝ a).eval x * (ascPochhammer ℝ b).eval y)]
    exact sum_congr rfl fun k _ ↦ by ring

/-- Expresses the generalized binomial coefficient `Ring.choose (s + k) k` in terms of the
ascending Pochhammer symbol and factorial. -/
theorem ringChoose_add_eq_pochhammer (s : ℝ) (k : ℕ) :
    Ring.choose (s + (k : ℝ)) k = (ascPochhammer ℝ k).eval (s + 1) / (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsm := Ring.choose_add_smul_choose (r := s + (k : ℝ)) (n := k) (k := 1)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at hsm
    have h1 : Ring.choose (s + ((k + 1 : ℕ) : ℝ)) (k + 1) =
        Ring.choose (s + (k : ℝ)) k * (s + (k : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) := by
      rw [show s + ((k + 1 : ℕ) : ℝ) = s + (k : ℝ) + 1 by push_cast; ring]
      apply eq_div_of_mul_eq (by positivity)
      calc Ring.choose (s + (k : ℝ) + 1) (k + 1) * ((k + 1 : ℕ) : ℝ)
          = ((k + 1 : ℕ) : ℝ) * Ring.choose (s + (k : ℝ) + 1) (k + 1) := mul_comm _ _
        _ = (s + (k : ℝ) + 1) * Ring.choose (s + (k : ℝ)) k := by exact_mod_cast hsm
        _ = Ring.choose (s + (k : ℝ)) k * (s + (k : ℝ) + 1) := mul_comm _ _
    rw [h1, ih, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), (by positivity : (k : ℝ) + 1 ≠ 0)]
    ring

/-- For `s > -1` and every `k : ℕ`, the generalized binomial coefficient
`Ring.choose (s + k) k` is strictly positive. -/
theorem ringChoose_add_pos {s : ℝ} (hs : -1 < s) (k : ℕ) :
    0 < Ring.choose (s + (k : ℝ)) k := by
  rw [ringChoose_add_eq_pochhammer]
  refine div_pos ?_ (Nat.cast_pos.mpr (Nat.factorial_pos k))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Chu–Vandermonde convolution identity for generalized binomial coefficients
`Ring.choose (s + k) k`. -/
theorem sum_ringChoose_add_mul_ringChoose_add (a b : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1),
        Ring.choose (b + ((n - j : ℕ) : ℝ)) (n - j) * Ring.choose (a + (j : ℝ)) j =
      Ring.choose (a + b + 1 + (n : ℝ)) n := by
  rw [ringChoose_add_eq_pochhammer, show a + b + 1 + 1 = (a + 1) + (b + 1) by ring,
    ascPochhammer_eval_add_eq_sum_real, sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ringChoose_add_eq_pochhammer, ringChoose_add_eq_pochhammer]
  have hfac : (n.choose j : ℝ) * (j ! : ℝ) * ((n - j) ! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  linear_combination -(ascPochhammer ℝ j).eval (a + 1) *
    (ascPochhammer ℝ (n - j)).eval (b + 1) * hfac

/-- **Cesàro convexity / monotonicity identity**: for `-1 < γ₁`, the Jacobi Cesàro kernel of order
`γ₂` expands in terms of lower-order `γ₁` kernels (yielding a convex combination when `γ₁ < γ₂`). -/
theorem jacobiCesaroKernel_eq_sum_lower {α β γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (n : ℕ) (s t : ℝ) :
    jacobiCesaroKernel α β γ₂ n s t =
      (Ring.choose (γ₂ + (n : ℝ)) n)⁻¹ *
        ∑ m ∈ range (n + 1),
          Ring.choose (γ₂ - γ₁ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
            Ring.choose (γ₁ + (m : ℝ)) m * jacobiCesaroKernel α β γ₁ m s t := by
  rw [jacobiCesaroKernel_def]; congr 1
  let P : ℕ → ℝ := fun k ↦
    (jacobiPoly ℝ α β k).eval s * (jacobiPoly ℝ α β k).eval t / normalizedJacobiNormSq α β k
  have hstep : ∀ m ∈ range (n + 1),
      Ring.choose (γ₂ - γ₁ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
          Ring.choose (γ₁ + (m : ℝ)) m * jacobiCesaroKernel α β γ₁ m s t =
        ∑ k ∈ range (m + 1),
          Ring.choose (γ₂ - γ₁ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
            Ring.choose (γ₁ + ((m - k : ℕ) : ℝ)) (m - k) * P k := by
    intro m _
    rw [jacobiCesaroKernel_def, mul_assoc, ← mul_assoc (Ring.choose (γ₁ + (m : ℝ)) m),
      mul_inv_cancel₀ (ringChoose_add_pos hγ₁ m).ne', one_mul, mul_sum]
    exact sum_congr rfl fun k _ ↦ by simp only [P]; ring
  rw [sum_congr rfl hstep]
  have hswap : ∑ m ∈ range (n + 1), ∑ k ∈ range (m + 1),
        Ring.choose (γ₂ - γ₁ - 1 + ((n - m : ℕ) : ℝ)) (n - m) *
          Ring.choose (γ₁ + ((m - k : ℕ) : ℝ)) (m - k) * P k =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
        Ring.choose (γ₂ - γ₁ - 1 + ((n - k - j : ℕ) : ℝ)) (n - k - j) *
          Ring.choose (γ₁ + (j : ℝ)) j * P k := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_sigma, Finset.mem_range] at hp ⊢; omega
    · intro q hq; simp only [mem_sigma, Finset.mem_range] at hq ⊢; omega
    · rintro ⟨m, k⟩ hp; simp only [mem_sigma, Finset.mem_range] at hp; dsimp only; congr 1; omega
    · rintro ⟨k, j⟩ hq; simp only [mem_sigma, Finset.mem_range] at hq; dsimp only; congr 1; omega
    · intro p hp; simp only [mem_sigma, Finset.mem_range] at hp
      have hsub : n - p.1 = n - p.2 - (p.1 - p.2) := by omega
      simp only [hsub]
  rw [hswap]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_mul, sum_ringChoose_add_mul_ringChoose_add,
    show γ₁ + (γ₂ - γ₁ - 1) + 1 + ((n - k : ℕ) : ℝ) = γ₂ + ((n - k : ℕ) : ℝ) by ring]

/-- Monotonicity of weighted `L¹` bounds in the Cesàro order `γ`: if the weighted `L¹` norm
at order `γ₁ > -1` is bounded by `C * n` for all `n ≥ 1`, then the same holds for every
`γ₂ > γ₁`. -/
theorem integral_abs_jacobiCesaroKernel_weighted_le_of_lower
    {α β γ₁ γ₂ C : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) (hγ₁ : -1 < γ₁) (hγ : γ₁ < γ₂)
    (hC : 0 < C)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1,
        |jacobiCesaroKernel α β γ₁ n 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β ≤ C) :
    ∃ C' > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1,
        |jacobiCesaroKernel α β γ₂ n 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β ≤ C' := by
  have hα' : -1 < α - 1 / 2 := by linarith
  have hα1 : -1 < α := by linarith
  have hβ1 : -1 < β := by linarith
  have hγ₂ : -1 < γ₂ := by linarith
  have hγdiff : -1 < γ₂ - γ₁ - 1 := by linarith
  let I₀ : ℝ := ∫ u in (-1 : ℝ)..1, (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β
  refine ⟨max C I₀, lt_of_lt_of_le hC (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let wt : ℕ → ℝ := fun m ↦ (Ring.choose (γ₂ + (n : ℝ)) n)⁻¹ *
    (Ring.choose (γ₂ - γ₁ - 1 + ((n - m : ℕ) : ℝ)) (n - m) * Ring.choose (γ₁ + (m : ℝ)) m)
  have hwt_nn : ∀ m, 0 ≤ wt m := fun m ↦ mul_nonneg (inv_nonneg.mpr (ringChoose_add_pos hγ₂ n).le)
    (mul_nonneg (ringChoose_add_pos hγdiff (n - m)).le (ringChoose_add_pos hγ₁ m).le)
  have hwt_sum : ∑ m ∈ range (n + 1), wt m = 1 := by
    simp only [wt, ← mul_sum, sum_ringChoose_add_mul_ringChoose_add]
    rw [show γ₁ + (γ₂ - γ₁ - 1) + 1 + (n : ℝ) = γ₂ + (n : ℝ) by ring,
      inv_mul_cancel₀ (ringChoose_add_pos hγ₂ n).ne']
  have hint : ∀ (δ : ℝ) (m : ℕ), IntervalIntegrable (fun u ↦
      |jacobiCesaroKernel α β δ m 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β) volume (-1) 1 := by
    intro δ m
    have hfun : (fun u ↦ jacobiCesaroKernel α β δ m 1 u) = fun u ↦
        (Ring.choose (δ + (m : ℝ)) m)⁻¹ * ∑ k ∈ range (m + 1),
          Ring.choose (δ + ((m - k : ℕ) : ℝ)) (m - k) *
            ((jacobiPoly ℝ α β k).eval 1 * (jacobiPoly ℝ α β k).eval u /
              normalizedJacobiNormSq α β k) :=
      _root_.funext fun u ↦ jacobiCesaroKernel_def α β δ m 1 u
    have hcont : Continuous (fun u ↦ |jacobiCesaroKernel α β δ m 1 u|) := by
      refine Continuous.abs ?_; change Continuous (fun u ↦ _); rw [hfun]; fun_prop
    exact (intervalIntegrable_jacobiWeight_mul hα' hβ1 hcont.continuousOn).congr fun _ _ ↦ by ring
  have hpt : ∀ u ∈ Icc (-1 : ℝ) 1,
      |jacobiCesaroKernel α β γ₂ n 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β ≤
        ∑ m ∈ range (n + 1), wt m *
          (|jacobiCesaroKernel α β γ₁ m 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β) := by
    intro u hu
    have hw_nn : 0 ≤ (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _) (Real.rpow_nonneg (by linarith [hu.1]) _)
    have htri : |jacobiCesaroKernel α β γ₂ n 1 u| ≤
        ∑ m ∈ range (n + 1), wt m * |jacobiCesaroKernel α β γ₁ m 1 u| := by
      rw [jacobiCesaroKernel_eq_sum_lower hγ₁ n 1 u, mul_sum,
        show ∑ i ∈ range (n + 1), (Ring.choose (γ₂ + (n : ℝ)) n)⁻¹ *
            (Ring.choose (γ₂ - γ₁ - 1 + ((n - i : ℕ) : ℝ)) (n - i) *
              Ring.choose (γ₁ + (i : ℝ)) i * jacobiCesaroKernel α β γ₁ i 1 u) =
          ∑ m ∈ range (n + 1), wt m * jacobiCesaroKernel α β γ₁ m 1 u from
          sum_congr rfl fun _ _ ↦ by simp only [wt]; ring]
      exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun m _ ↦ by
        rw [abs_mul, abs_of_nonneg (hwt_nn m)])
    calc _ = |jacobiCesaroKernel α β γ₂ n 1 u| * ((1 - u) ^ (α - 1 / 2) * (1 + u) ^ β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htri hw_nn
      _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  have hint_le : ∫ u in (-1 : ℝ)..1,
        |jacobiCesaroKernel α β γ₂ n 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β ≤
      ∑ m ∈ range (n + 1), wt m * ∫ u in (-1 : ℝ)..1,
        |jacobiCesaroKernel α β γ₁ m 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β := by
    have hsum_i : IntervalIntegrable (fun u ↦ ∑ m ∈ range (n + 1), wt m *
          (|jacobiCesaroKernel α β γ₁ m 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β))
        volume (-1) 1 :=
      (IntervalIntegrable.sum (range (n + 1)) fun m _ ↦
        (hint γ₁ m).const_mul (wt m)).congr fun _ _ ↦ by simp
    have h1 := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) (hint γ₂ n) hsum_i hpt
    rw [intervalIntegral_sum (range (n + 1)) fun m _ ↦ (hint γ₁ m).const_mul (wt m)] at h1
    exact h1.trans_eq (sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _)
  have hterm : ∀ m ∈ range (n + 1),
      ∫ u in (-1 : ℝ)..1, |jacobiCesaroKernel α β γ₁ m 1 u| * (1 - u) ^ (α - 1 / 2) * (1 + u) ^ β ≤
        max C I₀ * (n : ℝ) := fun m hm ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [jacobiCesaroKernel_zero hα1 hβ1, abs_one, one_mul]
      calc I₀ = I₀ * 1 := (mul_one I₀).symm
        _ ≤ _ := mul_le_mul (le_max_right _ _) hn1 zero_le_one (le_trans hC.le (le_max_left _ _))
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hb' := mul_le_mul_of_nonneg_left (hbound m hm1) hm_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_comm] at hb'
      exact hb'.trans
        (mul_le_mul (le_max_left _ _) hmn hm_pos.le (le_trans hC.le (le_max_left _ _)))
  calc _ ≤ (n : ℝ)⁻¹ * ∑ m ∈ range (n + 1), wt m * (max C I₀ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (sum_le_sum fun m hm ↦
          mul_le_mul_of_nonneg_left (hterm m hm) (hwt_nn m))) (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * ((∑ m ∈ range (n + 1), wt m) * (max C I₀ * (n : ℝ))) := by rw [← sum_mul]
    _ = max C I₀ := by rw [hwt_sum, one_mul, mul_comm (max C I₀), ← mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', one_mul]

/-! ### Section 2: Exact Abel Summation Recurrence and Weight Bounds -/

/-- Normalized degree-`m` Jacobi reproducing-kernel summand
`P_m^{(α, β)}(1) * P_m^{(α, β)}(x) / h_m^{(α, β)}`. -/
def jacobiTerm (α β : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (jacobiPoly ℝ α β m).eval 1 * (jacobiPoly ℝ α β m).eval x / normalizedJacobiNormSq α β m

/-- Definitional unfolding of `jacobiTerm`. -/
theorem jacobiTerm_def (α β : ℝ) (m : ℕ) (x : ℝ) :
    jacobiTerm α β m x =
      (jacobiPoly ℝ α β m).eval 1 * (jacobiPoly ℝ α β m).eval x /
        normalizedJacobiNormSq α β m := by
  rw [jacobiTerm]

/-- Parameter-shifted Jacobi kernel summand arising after `r` steps of Abel summation,
with Jacobi parameter `α` shifted to `α + r`. -/
def jacobiShiftTerm (α β : ℝ) (r m : ℕ) (x : ℝ) : ℝ :=
  ((ascPochhammer ℝ m).eval (α + β + 1 + (r : ℝ)) / (ascPochhammer ℝ m).eval (β + 1)) *
    (jacobiPoly ℝ (α + (r : ℝ)) β m).eval x

/-- Definitional unfolding of `jacobiShiftTerm`. -/
theorem jacobiShiftTerm_def (α β : ℝ) (r m : ℕ) (x : ℝ) :
    jacobiShiftTerm α β r m x =
      ((ascPochhammer ℝ m).eval (α + β + 1 + (r : ℝ)) / (ascPochhammer ℝ m).eval (β + 1)) *
        (jacobiPoly ℝ (α + (r : ℝ)) β m).eval x := by
  rw [jacobiShiftTerm]

/-- Positivity of the ascending Pochhammer symbol `(a)_m` for `a > 0`. -/
theorem ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 < (ascPochhammer ℝ m).eval a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma jacobiTerm_eq_pochhammer {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (m : ℕ) (x : ℝ) :
    jacobiTerm α β m x =
      ((ascPochhammer ℝ m).eval (α + β + 2) * (2 * (m : ℝ) + α + β + 1) /
        ((ascPochhammer ℝ m).eval (β + 1) * ((m : ℝ) + α + β + 1))) *
        (jacobiPoly ℝ α β m).eval x := by
  have hnorm := normalizedJacobiNormSq_eq_pochhammer (α := α) (β := β) (by linarith) (by linarith)
    m (Or.inr (by linarith))
  simp only [jacobiTerm, eval_one_jacobiPoly, ringChoose_add_eq_pochhammer, hnorm]
  have hPa : (ascPochhammer ℝ m).eval (α + 1) ≠ 0 :=
    (ascPochhammer_eval_pos (a := α + 1) (by linarith) m).ne'
  have hPb : (ascPochhammer ℝ m).eval (β + 1) ≠ 0 :=
    (ascPochhammer_eval_pos (a := β + 1) (by linarith) m).ne'
  have hPab : (ascPochhammer ℝ m).eval (α + β + 2) ≠ 0 :=
    (ascPochhammer_eval_pos (a := α + β + 2) (by linarith) m).ne'
  field_simp [hPa, hPb, hPab, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : α + β + (m : ℝ) + 1 ≠ 0),
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : α + β + 2 * (m : ℝ) + 1 ≠ 0),
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) + α + β + 1 ≠ 0)]
  ring

private lemma jacobiTerm_eq_sub {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (m : ℕ) (x : ℝ) :
    jacobiTerm α β m x =
      jacobiShiftTerm α β 1 m x - if m = 0 then 0 else jacobiShiftTerm α β 1 (m - 1) x := by
  rw [jacobiTerm_eq_pochhammer hα hβ m x]
  rcases m with _ | k
  · simp [jacobiShiftTerm, jacobiPoly_zero, div_self (by linarith : α + β + 1 ≠ 0)]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, jacobiShiftTerm, Nat.cast_one]
    have hshift := congrArg (eval x) (jacobiPoly_param_shift_alpha_cleared ℝ (α + 1) β k)
    simp only [eval_mul, eval_sub, eval_C, add_sub_cancel_right] at hshift
    have hPb : (ascPochhammer ℝ k).eval (β + 1) ≠ 0 :=
      (ascPochhammer_eval_pos (a := β + 1) (by linarith) k).ne'
    have hβk : β + 1 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hαβk : ((k + 1 : ℕ) : ℝ) + α + β + 1 ≠ 0 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show α + β + 1 + 1 = α + β + 2 by ring,
      ascPochhammer_succ_eval (S := ℝ) (n := k) (k := α + β + 2),
      ascPochhammer_succ_eval (S := ℝ) (n := k) (k := β + 1),
      show 2 * ((k + 1 : ℕ) : ℝ) + α + β + 1 = 2 * ((k : ℝ) + 1) + (α + 1) + β by push_cast; ring,
      show α + β + 2 + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + α + β + 1 by push_cast; ring]
    field_simp [hPb, hβk, hαβk]
    rw [show ((k : ℝ) + 1) + (α + 1) + β = ((k + 1 : ℕ) : ℝ) + α + β + 1 by push_cast; ring,
      show (k : ℝ) + 1 + β = β + 1 + (k : ℝ) by ring] at hshift
    linear_combination (ascPochhammer ℝ k).eval (α + β + 2) * hshift

private lemma jacobiShiftTerm_eq_mul_sub {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (r m : ℕ) (x : ℝ) :
    jacobiShiftTerm α β r m x =
      ((α + β + 1 + (r : ℝ)) / (2 * (m : ℝ) + α + β + 1 + (r : ℝ))) *
        (jacobiShiftTerm α β (r + 1) m x -
          if m = 0 then 0 else jacobiShiftTerm α β (r + 1) (m - 1) x) := by
  have hA : 0 < α + β + 1 + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  rcases m with _ | k
  · simp [jacobiShiftTerm, jacobiPoly_zero, hA.ne']
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, jacobiShiftTerm]
    have hshift := congrArg (eval x)
      (jacobiPoly_param_shift_alpha_cleared ℝ (α + (r : ℝ) + 1) β k)
    simp only [eval_mul, eval_sub, eval_C, add_sub_cancel_right] at hshift
    rw [show α + ((r + 1 : ℕ) : ℝ) = α + (r : ℝ) + 1 by push_cast; ring,
      show α + β + 1 + ((r + 1 : ℕ) : ℝ) = (α + β + 1 + (r : ℝ)) + 1 by push_cast; ring]
    set A : ℝ := α + β + 1 + (r : ℝ)
    have hPsucc : A * (ascPochhammer ℝ (k + 1)).eval (A + 1) =
        (ascPochhammer ℝ (k + 1)).eval A * (A + ((k + 1 : ℕ) : ℝ)) :=
      ascPochhammer_eval_succ (k + 1) A
    have hPleft : (ascPochhammer ℝ (k + 1)).eval A = A * (ascPochhammer ℝ k).eval (A + 1) := by
      rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
    have hPb : (ascPochhammer ℝ k).eval (β + 1) ≠ 0 :=
      (ascPochhammer_eval_pos (a := β + 1) (by linarith) k).ne'
    rw [show 2 * ((k + 1 : ℕ) : ℝ) + α + β + 1 + (r : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) + A by
        simp only [A]; ring,
      ascPochhammer_succ_eval (S := ℝ) k (β + 1)]
    field_simp [hPb, (by linarith [Nat.cast_nonneg (α := ℝ) k] : β + 1 + (k : ℝ) ≠ 0),
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k] : 2 * ((k + 1 : ℕ) : ℝ) + A ≠ 0)]
    rw [show 2 * ((k : ℝ) + 1) + (α + (r : ℝ) + 1) + β = 2 * ((k + 1 : ℕ) : ℝ) + A by
        simp only [A]; push_cast; ring,
      show (k : ℝ) + 1 + (α + (r : ℝ) + 1) + β = A + ((k + 1 : ℕ) : ℝ) by
        simp only [A]; push_cast; ring,
      show (k : ℝ) + 1 + β = β + 1 + (k : ℝ) by ring] at hshift
    have hGoal : (ascPochhammer ℝ (k + 1)).eval A *
          (eval x (jacobiPoly ℝ (α + (r : ℝ)) β (k + 1)) * (2 * ((k + 1 : ℕ) : ℝ) + A)) =
        A * ((ascPochhammer ℝ (k + 1)).eval (A + 1) *
            eval x (jacobiPoly ℝ (α + (r : ℝ) + 1) β (k + 1)) -
          (ascPochhammer ℝ k).eval (A + 1) * (β + 1 + (k : ℝ)) *
            eval x (jacobiPoly ℝ (α + (r : ℝ) + 1) β k)) := by
      rw [mul_sub, ← mul_assoc A, hPsucc]
      linear_combination (ascPochhammer ℝ (k + 1)).eval A * hshift -
        (β + 1 + (k : ℝ)) * eval x (jacobiPoly ℝ (α + (r : ℝ) + 1) β k) * hPleft
    linear_combination hGoal

private lemma sum_Ico_mul_sub_prev (f g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ m ∈ Ico A B, f m * (g m - if m = 0 then 0 else g (m - 1)) =
      ∑ m ∈ Ico A B, (f m - f (m + 1)) * g m +
        (if B = 0 then 0 else f B * g (B - 1)) -
        (if A = 0 then 0 else f A * g (A - 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [sum_Ico_succ_top hAB, sum_Ico_succ_top hAB, ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hB : B = 0
    · subst hB; simp; ring
    · simp only [hB, ↓reduceIte]; ring

private def fwdDiff (f : ℕ → ℝ) (m : ℕ) : ℝ := f m - f (m + 1)

private def cesaroWeight0 (γ : ℝ) (n m : ℕ) : ℝ :=
  if m ≤ n then Ring.choose (γ + ((n - m : ℕ) : ℝ)) (n - m) else 0

private def shiftFactor (α β : ℝ) (r m : ℕ) : ℝ :=
  (α + β + 1 + (r : ℝ)) / (2 * (m : ℝ) + α + β + 1 + (r : ℝ))

/-- Iterated Abel-summation weights `W_{n,r}(m)` associated with the order-`γ` Cesàro
coefficients and Jacobi parameters `(α, β)`. -/
def cesaroWeight (α β γ : ℝ) (n : ℕ) : ℕ → ℕ → ℝ
  | 0, m => cesaroWeight0 γ n m
  | 1, m => fwdDiff (cesaroWeight0 γ n) m
  | r + 2, m => fwdDiff (fun k ↦ cesaroWeight α β γ n (r + 1) k * shiftFactor α β (r + 1) k) m

/-- For `m ≤ n`, the zeroth-order Cesàro weight equals `Ring.choose (γ + (n - m)) (n - m)`. -/
@[simp]
theorem cesaroWeight_zero_of_le (α β γ : ℝ) {n m : ℕ} (hmn : m ≤ n) :
    cesaroWeight α β γ n 0 m = Ring.choose (γ + ((n - m : ℕ) : ℝ)) (n - m) := by
  simp [cesaroWeight, cesaroWeight0, hmn]

/-- Shifted Abel-summation weight `W_{n,r}(m) * (α + β + 1 + r) / (2m + α + β + 1 + r)`
appearing in the boundary terms of `r`-fold summation by parts. -/
def cesaroShiftWeight (α β γ : ℝ) (n r m : ℕ) : ℝ :=
  cesaroWeight α β γ n r m * shiftFactor α β r m

/-- Definitional unfolding of `cesaroShiftWeight`. -/
theorem cesaroShiftWeight_def (α β γ : ℝ) (n r m : ℕ) :
    cesaroShiftWeight α β γ n r m =
      cesaroWeight α β γ n r m *
        ((α + β + 1 + (r : ℝ)) / (2 * (m : ℝ) + α + β + 1 + (r : ℝ))) := by
  rw [cesaroShiftWeight, shiftFactor]

private lemma cesaroWeight_eq_zero_of_gt (α β γ : ℝ) (n r m : ℕ) (hm : n < m) :
    cesaroWeight α β γ n r m = 0 := by
  induction r generalizing m with
  | zero => simp [cesaroWeight, cesaroWeight0, Nat.not_le.mpr hm]
  | succ r ih =>
    cases r with
    | zero =>
      simp only [cesaroWeight, fwdDiff, cesaroWeight0]
      split_ifs <;> first | omega | ring
    | succ r =>
      simp only [cesaroWeight, fwdDiff]; rw [ih m hm, ih (m + 1) (by omega)]; ring

/-- Exact `r`-fold Abel summation identity on an interval `[A, B)` shifting the Jacobi
parameter `α` to `α + r` with explicit boundary terms at `A` and `B`. -/
theorem sum_Ico_cesaroWeight_mul_jacobiTerm {α β γ : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (n : ℕ) {A B : ℕ} (hAB : A ≤ B) (r : ℕ) (hr : 1 ≤ r) (x : ℝ) :
    ∑ m ∈ Ico A B, cesaroWeight α β γ n 0 m * jacobiTerm α β m x =
      ∑ m ∈ Ico A B, cesaroWeight α β γ n r m * jacobiShiftTerm α β r m x +
        (if B = 0 then 0 else
          cesaroWeight α β γ n 0 B * jacobiShiftTerm α β 1 (B - 1) x +
            ∑ s ∈ Ico 1 r, cesaroShiftWeight α β γ n s B * jacobiShiftTerm α β (s + 1) (B - 1) x) -
        (if A = 0 then 0 else
          cesaroWeight α β γ n 0 A * jacobiShiftTerm α β 1 (A - 1) x +
            ∑ s ∈ Ico 1 r,
              cesaroShiftWeight α β γ n s A * jacobiShiftTerm α β (s + 1) (A - 1) x) := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp only [Ico_self, sum_empty, add_zero]
    rw [sum_congr rfl fun m _ ↦ by rw [jacobiTerm_eq_sub hα hβ m x], sum_Ico_mul_sub_prev _ _ hAB]
    rfl
  | succ r hr ih =>
    rw [ih]
    have hstep : ∑ m ∈ Ico A B, cesaroWeight α β γ n r m * jacobiShiftTerm α β r m x =
        ∑ m ∈ Ico A B, cesaroShiftWeight α β γ n r m *
          (jacobiShiftTerm α β (r + 1) m x -
            if m = 0 then 0 else jacobiShiftTerm α β (r + 1) (m - 1) x) :=
      sum_congr rfl fun m _ ↦ by
        rw [jacobiShiftTerm_eq_mul_sub hα hβ r m x]; simp only [cesaroShiftWeight,
          shiftFactor]; ring
    rw [hstep, sum_Ico_mul_sub_prev _ _ hAB]
    have hW : ∀ m, cesaroShiftWeight α β γ n r m - cesaroShiftWeight α β γ n r (m + 1) =
        cesaroWeight α β γ n (r + 1) m := fun m ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0); rfl
    simp_rw [hW]
    rw [sum_Ico_succ_top hr, sum_Ico_succ_top hr]
    split_ifs <;> ring

/-- Exact `r`-fold Abel summation identity over `range (n + 1)` (with vanishing boundary
terms) shifting the Jacobi parameter `α` to `α + r`. -/
theorem sum_range_cesaroWeight_mul_jacobiTerm {α β γ : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (n r : ℕ) (hr : 1 ≤ r) (x : ℝ) :
    ∑ m ∈ range (n + 1), cesaroWeight α β γ n 0 m * jacobiTerm α β m x =
      ∑ m ∈ range (n + 1), cesaroWeight α β γ n r m * jacobiShiftTerm α β r m x := by
  rw [← Nat.Ico_zero_eq_range,
    sum_Ico_cesaroWeight_mul_jacobiTerm hα hβ n (Nat.zero_le _) r hr x]
  have hB0 : cesaroWeight α β γ n 0 (n + 1) = 0 :=
    cesaroWeight_eq_zero_of_gt α β γ n 0 (n + 1) (Nat.lt_succ_self n)
  have hBs : ∑ s ∈ Finset.Ico 1 r,
      cesaroShiftWeight α β γ n s (n + 1) * jacobiShiftTerm α β (s + 1) n x = 0 :=
    sum_eq_zero fun s _ ↦ by
      simp [cesaroShiftWeight, cesaroWeight_eq_zero_of_gt α β γ n s (n + 1) (Nat.lt_succ_self n)]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hB0, zero_mul, hBs,
    add_zero, sub_zero]

private lemma iterate_fwdDiff_cesaroWeight0 (γ : ℝ) (n k m : ℕ) :
    fwdDiff^[k] (cesaroWeight0 γ n) m =
      if m ≤ n then Ring.choose (γ - (k : ℝ) + ((n - m : ℕ) : ℝ)) (n - m) else 0 := by
  induction k generalizing m with
  | zero => simp [cesaroWeight0]
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih m, ih (m + 1)]
    by_cases hm : m ≤ n
    · by_cases hmn : m = n
      · subst hmn; simp [show ¬(m + 1 ≤ m) by omega]
      · have hm1 : m + 1 ≤ n := by omega
        simp only [hm, hm1, ↓reduceIte]
        rw [show n - m = (n - (m + 1)) + 1 by omega]
        have hch := Ring.choose_succ_succ (γ - (k : ℝ) + ((n - (m + 1) : ℕ) : ℝ)) (n - (m + 1))
        rw [show γ - (k : ℝ) + ((n - (m + 1) : ℕ) : ℝ) + 1 =
            γ - (k : ℝ) + (((n - (m + 1) + 1 : ℕ) : ℝ)) by push_cast; ring] at hch
        rw [← show γ - (k : ℝ) + ((n - (m + 1) : ℕ) : ℝ) =
            γ - ((k + 1 : ℕ) : ℝ) + (((n - (m + 1) + 1 : ℕ) : ℝ)) by push_cast; ring]
        linarith
    · simp [hm, show ¬(m + 1 ≤ n) by omega]

private lemma iterate_fwdDiff_mul (f g : ℕ → ℝ) (j m : ℕ) :
    fwdDiff^[j] (fun k ↦ f k * g k) m =
      ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        (fwdDiff^[i] f (m + (j - i))) * (fwdDiff^[j - i] g m) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih m, ih (m + 1), ← sum_sub_distrib]
    have hsplit : ∀ i ∈ range (j + 1),
        (j.choose i : ℝ) * fwdDiff^[i] f (m + (j - i)) * fwdDiff^[j - i] g m -
          (j.choose i : ℝ) * fwdDiff^[i] f (m + 1 + (j - i)) * fwdDiff^[j - i] g (m + 1) =
        (j.choose i : ℝ) * (fwdDiff^[i + 1] f (m + (j - i)) * fwdDiff^[j - i] g m) +
          (j.choose i : ℝ) * (fwdDiff^[i] f (m + (j + 1 - i)) * fwdDiff^[j + 1 - i] g m) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : j + 1 - i = (j - i) + 1 := by omega
      have hidx : m + 1 + (j - i) = m + (j + 1 - i) := by omega
      have hidx2 : m + (j - i) + 1 = m + (j + 1 - i) := by omega
      rw [hsub, Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
        ← hsub, hidx, hidx2]; ring
    rw [sum_congr rfl hsplit, sum_add_distrib,
      sum_range_pascal j (fun a b ↦ fwdDiff^[a] f (m + b) * fwdDiff^[b] g m)]
    exact sum_congr rfl fun i _ ↦ by ring

private lemma iterate_fwdDiff_inv_linear {A : ℝ} (hA : 0 < A) (k m : ℕ) :
    fwdDiff^[k] (fun j : ℕ ↦ A / (2 * (j : ℝ) + A)) m =
      (2 : ℝ) ^ k * (k ! : ℝ) * A / ∏ j ∈ range (k + 1), (2 * ((m + j : ℕ) : ℝ) + A) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih m, ih (m + 1)]
    set P0 : ℝ := ∏ j ∈ range (k + 1), (2 * ((m + j : ℕ) : ℝ) + A)
    set P1 : ℝ := ∏ j ∈ range (k + 1), (2 * ((m + 1 + j : ℕ) : ℝ) + A)
    set P2 : ℝ := ∏ j ∈ range (k + 2), (2 * ((m + j : ℕ) : ℝ) + A)
    have hP0 : 0 < P0 := prod_pos fun j _ ↦ by positivity
    have hP1 : 0 < P1 := prod_pos fun j _ ↦ by positivity
    have hP2 : 0 < P2 := prod_pos fun j _ ↦ by positivity
    have h1 : P2 = P0 * (2 * ((m + (k + 1) : ℕ) : ℝ) + A) := prod_range_succ _ (k + 1)
    have h2 : P2 = (2 * (m : ℝ) + A) * P1 := by
      simp only [P2, P1]; rw [prod_range_succ']
      simp only [add_zero, mul_comm (∏ _ ∈ _, _)]
      congr 1; exact prod_congr rfl fun j _ ↦ by rw [show m + (j + 1) = m + 1 + j by omega]
    have hprod_eq : P0 * (2 * ((m + (k + 1) : ℕ) : ℝ) + A) = (2 * (m : ℝ) + A) * P1 := by
      rw [← h1, ← h2]
    rw [div_sub_div _ _ hP0.ne' hP1.ne', div_eq_div_iff (mul_ne_zero hP0.ne' hP1.ne') hP2.ne',
      h1, Nat.factorial_succ, pow_succ]
    have hcast : ((m + (k + 1) : ℕ) : ℝ) = (m : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hprod_eq ⊢; push_cast
    linear_combination (2 : ℝ) ^ k * (k ! : ℝ) * A * P0 * hprod_eq.symm

private lemma exists_pos_abs_iterate_fwdDiff_shiftFactor_le {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) (r k : ℕ) :
    ∃ C > (0 : ℝ), ∀ m : ℕ,
      |fwdDiff^[k] (shiftFactor α β r) m| ≤ C * ((m : ℝ) + 1) ^ (-((k + 1 : ℕ) : ℝ)) := by
  have hA : 0 < α + β + 1 + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  set A : ℝ := α + β + 1 + (r : ℝ)
  let c₀ : ℝ := min 2 A
  have hc₀ : 0 < c₀ := lt_min two_pos hA
  refine ⟨(2 : ℝ) ^ k * (k ! : ℝ) * A / c₀ ^ (k + 1), by positivity, fun m ↦ ?_⟩
  have heq : shiftFactor α β r = fun j : ℕ ↦ A / (2 * (j : ℝ) + A) := by
    funext j; dsimp only [shiftFactor, A]; ring
  rw [heq, iterate_fwdDiff_inv_linear hA k m]
  have hprod_ge : c₀ ^ (k + 1) * ((m : ℝ) + 1) ^ (k + 1) ≤
      ∏ j ∈ range (k + 1), (2 * ((m + j : ℕ) : ℝ) + A) := by
    rw [← mul_pow]
    calc (c₀ * ((m : ℝ) + 1)) ^ (k + 1)
        = ∏ _j ∈ range (k + 1), (c₀ * ((m : ℝ) + 1)) := by simp
      _ ≤ ∏ j ∈ range (k + 1), (2 * ((m + j : ℕ) : ℝ) + A) := by
          gcongr with j _
          have hm1 : c₀ * (m : ℝ) ≤ 2 * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m)
          have hA1 : c₀ ≤ A := min_le_right _ _
          have hj0 : (0 : ℝ) ≤ 2 * (j : ℝ) := by positivity
          push_cast; linarith
  have hpos_num : 0 < (2 : ℝ) ^ k * (k ! : ℝ) * A := by positivity
  have hpos_den : 0 < ∏ j ∈ range (k + 1), (2 * ((m + j : ℕ) : ℝ) + A) :=
    prod_pos fun j _ ↦ by positivity
  rw [abs_of_pos (div_pos hpos_num hpos_den),
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), Real.rpow_natCast]
  calc (2 : ℝ) ^ k * (k ! : ℝ) * A / ∏ j ∈ range (k + 1), (2 * ((m + j : ℕ) : ℝ) + A)
      ≤ (2 : ℝ) ^ k * (k ! : ℝ) * A / (c₀ ^ (k + 1) * ((m : ℝ) + 1) ^ (k + 1)) :=
        div_le_div_of_nonneg_left hpos_num.le (by positivity) hprod_ge
    _ = (2 : ℝ) ^ k * (k ! : ℝ) * A / c₀ ^ (k + 1) * (((m : ℝ) + 1) ^ (k + 1))⁻¹ := by
        field_simp [hc₀.ne', (by positivity : ((m : ℝ) + 1) ≠ 0)]

/-- Uniform polynomial upper bound `|Ring.choose (s + d) d| ≤ C * (d + 1)^s` for every
real `s` and all `d : ℕ`. -/
theorem exists_pos_abs_ringChoose_add_nat_le (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ d : ℕ, |Ring.choose (s + (d : ℝ)) d| ≤ C * ((d : ℝ) + 1) ^ s := by
  by_cases hneg : ∃ p : ℕ, s + 1 = -(p : ℝ)
  · obtain ⟨p, hp⟩ := hneg
    refine exists_pos_bound_nat_of_ge (fun d ↦ Real.rpow_pos_of_pos (by positivity) s)
      zero_lt_one (N₀ := p + 1) fun d hd ↦ ?_
    rw [ringChoose_add_eq_pochhammer, hp, ascPochhammer_eval_neg_natCast_of_lt (by omega),
      zero_div, abs_zero]; positivity
  · push Not at hneg
    have hGne : Real.Gamma (s + 1) ≠ 0 := Real.Gamma_ne_zero fun p ↦ hneg p
    have hpoch_g : ∀ d : ℕ,
        (ascPochhammer ℝ d).eval (s + 1) * Real.Gamma (s + 1) = Real.Gamma ((d : ℝ) + (s + 1)) := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        rw [ascPochhammer_succ_eval, mul_right_comm, ih,
          show ((d + 1 : ℕ) : ℝ) + (s + 1) = ((d : ℝ) + (s + 1)) + 1 by push_cast; ring,
          Real.Gamma_add_one (by intro h; exact hneg d (by linarith))]; ring
    obtain ⟨_, C₀, _, hC₀, hEv⟩ := Real.isTheta_Gamma_add_div_Gamma_add (s + 1) 1
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hEv
    let K : ℝ := max ((1 / 2 : ℝ) ^ s) ((1 : ℝ) ^ s)
    have hK : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_one s) (le_max_right _ _)
    refine exists_pos_bound_nat_of_ge (fun d ↦ Real.rpow_pos_of_pos (by positivity) s)
      (mul_pos (mul_pos (inv_pos.mpr (abs_pos.mpr hGne)) hC₀) hK) (N₀ := max N₁ 1) fun d hd ↦ ?_
    have hd1 : 1 ≤ d := le_trans (le_max_right N₁ 1) hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hth := hN₁ d (le_trans (le_max_left N₁ 1) hd)
    rw [show (s + 1) - 1 = s by ring] at hth
    have hchoose_g : Ring.choose (s + (d : ℝ)) d =
        (Real.Gamma (s + 1))⁻¹ * (Real.Gamma ((d : ℝ) + (s + 1)) / Real.Gamma ((d : ℝ) + 1)) := by
      rw [ringChoose_add_eq_pochhammer, ← Real.Gamma_nat_eq_factorial, ← hpoch_g d]
      field_simp [hGne, (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1)).ne']
    have hd_rpow : (d : ℝ) ^ s ≤ K * ((d : ℝ) + 1) ^ s :=
      rpow_le_const_mul_rpow hd_pos (by positivity) (by norm_num)
        (by have : (1 : ℝ) ≤ d := (by exact_mod_cast hd1); linarith) (by linarith)
    rw [hchoose_g, abs_mul, abs_inv, abs_of_nonneg (le_trans (by positivity) hth.1)]
    calc |Real.Gamma (s + 1)|⁻¹ * (Real.Gamma ((d : ℝ) + (s + 1)) / Real.Gamma ((d : ℝ) + 1))
        ≤ |Real.Gamma (s + 1)|⁻¹ * (C₀ * (K * ((d : ℝ) + 1) ^ s)) :=
          mul_le_mul_of_nonneg_left (hth.2.trans (mul_le_mul_of_nonneg_left hd_rpow hC₀.le))
            (by positivity)
      _ = |Real.Gamma (s + 1)|⁻¹ * C₀ * K * ((d : ℝ) + 1) ^ s := by ring

private lemma exists_pos_abs_iterate_fwdDiff_cesaroWeight_le {α β γ : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) (r : ℕ) (hr : 1 ≤ r) :
    ∀ j : ℕ, ∃ C > (0 : ℝ), ∀ n m : ℕ,
      (n < m → fwdDiff^[j] (cesaroWeight α β γ n r) m = 0) ∧
      (m ≤ n → |fwdDiff^[j] (cesaroWeight α β γ n r) m| ≤
        C * ∑ k ∈ range (r + j),
          ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((m : ℝ) + 1) ^ (-((2 * (r - 1) + j - k : ℕ) : ℝ))) := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro j
    obtain ⟨C, hC, hchoose⟩ := exists_pos_abs_ringChoose_add_nat_le (γ - ((j + 1 : ℕ) : ℝ))
    refine ⟨C, hC, fun n m ↦ ?_⟩
    rw [show fwdDiff^[j] (cesaroWeight α β γ n 1) m = fwdDiff^[j + 1] (cesaroWeight0 γ n) m from
        by change fwdDiff^[j] (fwdDiff (cesaroWeight0 γ n)) m =
          _; rw [← Function.iterate_succ_apply],
      iterate_fwdDiff_cesaroWeight0]
    refine ⟨fun hm ↦ by simp [Nat.not_le.mpr hm], fun hm ↦ ?_⟩
    simp only [hm, ↓reduceIte]
    have hle := single_le_sum (f := fun k : ℕ ↦ ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
      ((m : ℝ) + 1) ^ (-((2 * (1 - 1) + j - k : ℕ) : ℝ))) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega : j < 1 + j))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hC.le)
    rw [show 2 * (1 - 1) + j - j = 0 by omega, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
      ← show γ - ((j + 1 : ℕ) : ℝ) = γ - 1 - (j : ℝ) by push_cast; ring]
    exact hchoose (n - m)
  | succ r hr ih =>
    intro j
    have hleib : ∀ n m, fwdDiff^[j] (cesaroWeight α β γ n (r + 1)) m =
        ∑ i ∈ range (j + 2), ((j + 1).choose i : ℝ) *
          fwdDiff^[i] (cesaroWeight α β γ n r) (m + (j + 1 - i)) *
          fwdDiff^[j + 1 - i] (shiftFactor α β r) m := fun n m ↦ by
      have hW : cesaroWeight α β γ n (r + 1) =
          fwdDiff (fun p ↦ cesaroWeight α β γ n r p * shiftFactor α β r p) := by
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0); rfl
      rw [hW, ← Function.iterate_succ_apply, iterate_fwdDiff_mul]
    have hstep_i : ∀ i ∈ range (j + 2), ∃ Cᵢ > (0 : ℝ), ∀ n m : ℕ, m ≤ n →
        |((j + 1).choose i : ℝ) * fwdDiff^[i] (cesaroWeight α β γ n r) (m + (j + 1 - i)) *
            fwdDiff^[j + 1 - i] (shiftFactor α β r) m| ≤
          Cᵢ * ∑ k ∈ range (r + 1 + j),
            ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
              ((m : ℝ) + 1) ^ (-((2 * r + j - k : ℕ) : ℝ)) := by
      intro i hi
      have hij : i ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      obtain ⟨Cw, hCw, hw⟩ := ih i
      obtain ⟨Cs, hCs, hs⟩ := exists_pos_abs_iterate_fwdDiff_shiftFactor_le hα hβ r (j + 1 - i)
      let c : ℕ := j + 1 - i
      let K : ℝ := 1 + ∑ k ∈ range (r + i),
        max (((((c : ℝ) + 1)⁻¹) ^ (γ - 1 - (k : ℝ)))) ((1 : ℝ) ^ (γ - 1 - (k : ℝ)))
      have hK_ge : ∀ k ∈ range (r + i),
          max (((((c : ℝ) + 1)⁻¹) ^ (γ - 1 - (k : ℝ)))) ((1 : ℝ) ^ (γ - 1 - (k : ℝ))) ≤ K :=
        fun k hk ↦ le_add_of_nonneg_of_le zero_le_one (single_le_sum
          (f := fun t : ℕ ↦ max ((((c : ℝ) +
            1)⁻¹) ^ (γ - 1 - (t : ℝ))) ((1 : ℝ) ^ (γ - 1 - (t : ℝ))))
          (fun _ _ ↦ by positivity) hk)
      have hK_pos : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
        (sum_nonneg fun _ _ ↦ by positivity)
      refine ⟨(((j + 1).choose i : ℝ) + 1) * Cw * Cs * K, by positivity, fun n m hmn ↦ ?_⟩
      by_cases hgt : n < m + c
      · rw [(hw n (m + c)).1 hgt, mul_zero, zero_mul, abs_zero]; positivity
      · push Not at hgt
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hch_le : ((j + 1).choose i : ℝ) ≤ ((j + 1).choose i : ℝ) + 1 := by linarith
        have h1 := (hw n (m + c)).2 hgt; have h2 := hs m
        have hsum_eq :
            (((j + 1).choose i : ℝ) + 1) *
                (Cw * ∑ k ∈ range (r + i),
                  ((n - (m + c) : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
                    (((m + c : ℕ) : ℝ) + 1) ^ (-((2 * (r - 1) + i - k : ℕ) : ℝ))) *
                (Cs * ((m : ℝ) + 1) ^ (-((c + 1 : ℕ) : ℝ))) =
              (((j + 1).choose i : ℝ) + 1) * Cw * Cs *
                ∑ k ∈ range (r + i),
                  ((n - (m + c) : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
                    ((((m + c : ℕ) : ℝ) + 1) ^ (-((2 * (r - 1) + i - k : ℕ) : ℝ)) *
                      ((m : ℝ) + 1) ^ (-((c + 1 : ℕ) : ℝ))) := by
          rw [mul_sum, mul_sum, sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        calc ((j + 1).choose i : ℝ) * |fwdDiff^[i] (cesaroWeight α β γ n r) (m + c)| *
              |fwdDiff^[c] (shiftFactor α β r) m|
            ≤ _ := by gcongr
          _ = _ := hsum_eq
          _ ≤ (((j + 1).choose i : ℝ) + 1) * Cw * Cs *
                ∑ k ∈ range (r + i), K * (((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
                  ((m : ℝ) + 1) ^ (-((2 * r + j - k : ℕ) : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk ↦ ?_) (by positivity)
              have hkr : k < r + i := Finset.mem_range.mp hk
              have hm_pow : (((m + c : ℕ) : ℝ) + 1) ^ (-((2 * (r - 1) + i - k : ℕ) : ℝ)) *
                    ((m : ℝ) + 1) ^ (-((c + 1 : ℕ) : ℝ)) ≤
                  ((m : ℝ) + 1) ^ (-((2 * r + j - k : ℕ) : ℝ)) := by
                have hle : (((m + c : ℕ) : ℝ) + 1) ^ (-((2 * (r - 1) + i - k : ℕ) : ℝ)) ≤
                    ((m : ℝ) + 1) ^ (-((2 * (r - 1) + i - k : ℕ) : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith)
                    (neg_nonpos.mpr (Nat.cast_nonneg _))
                refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
                rw [← Real.rpow_add (by positivity), ← neg_add]
                exact congrArg (((m : ℝ) + 1) ^ ·) (congrArg Neg.neg (by
                  exact_mod_cast (by omega : (2 * (r - 1) + i - k) + (c + 1) = 2 * r + j - k)))
              have hd_cmp : ((n - (m + c) : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) ≤
                  K * ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) := by
                have hadd : ((n - m : ℕ) + 1 : ℝ) = ((n - (m + c) : ℕ) + 1 : ℝ) + (c : ℝ) := by
                  exact_mod_cast (by omega : (n - m) + 1 = (n - (m + c)) + 1 + c)
                have hlow : ((c : ℝ) + 1)⁻¹ * ((n - m : ℕ) + 1 : ℝ) ≤
                    ((n - (m + c) : ℕ) + 1 : ℝ) := by
                  rw [inv_mul_le_iff₀ (by positivity), hadd]
                  have : (c : ℝ) ≤ (c : ℝ) * ((n - (m + c) : ℕ) + 1 : ℝ) :=
                    le_mul_of_one_le_right (Nat.cast_nonneg c)
                      (by linarith [Nat.cast_nonneg (α := ℝ) (n - (m + c))])
                  linarith
                exact (rpow_le_const_mul_rpow (by positivity) (by positivity) (by positivity)
                  hlow (by linarith [Nat.cast_nonneg (α := ℝ) c])).trans
                  (mul_le_mul_of_nonneg_right (hK_ge k hk) (by positivity))
              calc _ ≤ (K * ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ))) *
                      ((m : ℝ) + 1) ^ (-((2 * r + j - k : ℕ) : ℝ)) :=
                    mul_le_mul hd_cmp hm_pow (by positivity) (by positivity)
                _ = _ := by ring
          _ ≤ (((j + 1).choose i : ℝ) + 1) * Cw * Cs * K *
                ∑ k ∈ range (r + 1 + j), ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
                  ((m : ℝ) + 1) ^ (-((2 * r + j - k : ℕ) : ℝ)) := by
              rw [← mul_sum, ← mul_assoc ((((j + 1).choose i : ℝ) + 1) * Cw * Cs) K]
              exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
                (f := fun k : ℕ ↦ ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
                  ((m : ℝ) + 1) ^ (-((2 * r + j - k : ℕ) : ℝ)))
                (range_mono (by omega : r + i ≤ r + 1 + j)) (fun _ _ _ ↦ by positivity))
                (by positivity)
    choose Cfun hCfun using hstep_i
    refine ⟨∑ i ∈ (range (j + 2)).attach, Cfun i.val i.property,
      sum_pos (fun i _ ↦ (hCfun i.val i.property).1) ⟨⟨0, Finset.mem_range.mpr
          (by omega)⟩, mem_attach _ _⟩,
      fun n m ↦ ⟨fun hgt ↦ ?_, fun hmn ↦ ?_⟩⟩
    · rw [hleib]; exact sum_eq_zero fun i _ ↦ by
        obtain ⟨_, _, hw⟩ := ih i; rw [(hw n (m + (j + 1 - i))).1 (by omega), mul_zero, zero_mul]
    · rw [hleib, ← sum_attach (range (j + 2))]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]; refine sum_le_sum fun i _ ↦ ?_
      rw [show 2 * (r + 1 - 1) = 2 * r by omega]; exact (hCfun i.val i.property).2 n m hmn

/-- Uniform upper bound on the `r`-fold Abel-summation weight `|cesaroWeight α β γ n r m|`
for `m ≤ n` and `r ≥ 1`. -/
theorem exists_pos_abs_cesaroWeight_le {α β γ : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ C > (0 : ℝ), ∀ n m : ℕ, m ≤ n →
      |cesaroWeight α β γ n r m| ≤
        C * ∑ k ∈ range r,
          ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((m : ℝ) + 1) ^ (-((2 * (r - 1) - k : ℕ) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_pos_abs_iterate_fwdDiff_cesaroWeight_le (γ := γ) hα hβ r hr 0
  exact ⟨C, hC, fun n m hmn ↦ by simpa using (h n m).2 hmn⟩

/-- Uniform upper bound on the shifted Abel-summation weight `|cesaroShiftWeight α β γ n r m|`
for `m ≤ n` and `r ≥ 1`. -/
theorem exists_pos_abs_cesaroShiftWeight_le {α β γ : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ C > (0 : ℝ), ∀ n m : ℕ, m ≤ n →
      |cesaroShiftWeight α β γ n r m| ≤
        C * ∑ k ∈ range r,
          ((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
            ((m : ℝ) + 1) ^ (-((2 * r - 1 - k : ℕ) : ℝ)) := by
  obtain ⟨C₁, hC₁, hW⟩ := exists_pos_abs_cesaroWeight_le (γ := γ) hα hβ r hr
  obtain ⟨C₂, hC₂, hS⟩ := exists_pos_abs_iterate_fwdDiff_shiftFactor_le hα hβ r 0
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun n m hmn ↦ ?_⟩
  rw [cesaroShiftWeight, abs_mul]
  have hS' : |shiftFactor α β r m| ≤ C₂ * ((m : ℝ) + 1) ^ (-(1 : ℝ)) := by simpa using hS m
  refine (mul_le_mul (hW n m hmn) hS' (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkr : k < r := Finset.mem_range.mp hk
  have hexp : -((2 * (r - 1) - k : ℕ) : ℝ) + -(1 : ℝ) = -((2 * r - 1 - k : ℕ) : ℝ) := by
    rw [← neg_add]; exact congrArg Neg.neg (by
      exact_mod_cast (by omega : (2 * (r - 1) - k) + 1 = 2 * r - 1 - k))
  calc C₁ * (((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
          ((m : ℝ) + 1) ^ (-((2 * (r - 1) - k : ℕ) : ℝ))) *
        (C₂ * ((m : ℝ) + 1) ^ (-(1 : ℝ)))
      = C₁ * C₂ * (((n - m : ℕ) + 1 : ℝ) ^ (γ - 1 - (k : ℝ)) *
          (((m : ℝ) + 1) ^ (-((2 * (r - 1) - k : ℕ) : ℝ)) * ((m : ℝ) + 1) ^ (-(1 : ℝ)))) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity), hexp]

/-! ### Section 3: Uniform Bounds on `jacobiTerm` and `jacobiShiftTerm` -/

private lemma exists_pos_abs_pochhammer_ratio_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C > (0 : ℝ), ∀ m : ℕ,
      |(ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval b| ≤ C * ((m : ℝ) + 1) ^ (a - b) := by
  have hpoch : ∀ (x : ℝ), 0 < x → ∀ m : ℕ,
      (ascPochhammer ℝ m).eval x = Real.Gamma ((m : ℝ) + x) / Real.Gamma x := fun x hx m ↦ by
    induction m with
    | zero => simp [div_self (Real.Gamma_pos_of_pos hx).ne']
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ih, show ((m + 1 : ℕ) : ℝ) + x = ((m : ℝ) + x) + 1 by
        push_cast; ring, Real.Gamma_add_one (by positivity : (m : ℝ) + x ≠ 0)]; ring
  obtain ⟨_, C₀, _, hC₀, hEv⟩ := Real.isTheta_Gamma_add_div_Gamma_add a b
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hEv
  let cG : ℝ := Real.Gamma b / Real.Gamma a
  have hcG : 0 < cG := div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos ha)
  let K : ℝ := max ((1 / 2 : ℝ) ^ (a - b)) ((1 : ℝ) ^ (a - b))
  have hK : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_one (a - b)) (le_max_right _ _)
  refine exists_pos_bound_nat_of_ge (fun m ↦ Real.rpow_pos_of_pos (by positivity) (a - b))
    (mul_pos (mul_pos hcG hC₀) hK) (N₀ := max N₁ 1) fun m hm ↦ ?_
  have hm1 : 1 ≤ m := le_trans (le_max_right N₁ 1) hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hrat : (ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval b =
      cG * (Real.Gamma ((m : ℝ) + a) / Real.Gamma ((m : ℝ) + b)) := by
    rw [hpoch a ha m, hpoch b hb m]; simp only [cG]
    field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + b)).ne']
  rw [abs_of_pos (div_pos (ascPochhammer_eval_pos ha m) (ascPochhammer_eval_pos hb m)), hrat]
  have hm_rpow : (m : ℝ) ^ (a - b) ≤ K * ((m : ℝ) + 1) ^ (a - b) :=
    rpow_le_const_mul_rpow hm_pos (by positivity) (by norm_num)
      (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]) (by linarith)
  calc _ ≤ cG * (C₀ * (K * ((m : ℝ) + 1) ^ (a - b))) := mul_le_mul_of_nonneg_left
        ((hN₁ m (le_trans (le_max_left N₁ 1) hm)).2.trans
          (mul_le_mul_of_nonneg_left hm_rpow hC₀.le))
        hcG.le
    _ = _ := by ring

private lemma exists_pos_abs_jacobiPoly_cos_angle_le {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 < β) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, ∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2),
      |(jacobiPoly ℝ α β m).eval (Real.cos θ)| ≤
        C * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * θ ^ (-(α + 1 / 2)) := by
  obtain ⟨c, C₀, hc, hC₀, hbound⟩ := abs_eval_jacobiPoly_cos_le_of_ge_neg_half hα hβ
  let K : ℝ := max ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) ((1 : ℝ) ^ (-(1 / 2 : ℝ)))
  let C₁ : ℝ := C₀ * max 1 (c ^ (α + 1 / 2)) * K
  let C : ℝ := max C₁ ((Real.pi / 2) ^ (α + 1 / 2))
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun m θ hθ ↦ ?_⟩
  have hθ_pos : 0 < θ := hθ.1
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [jacobiPoly_zero, eval_one, abs_one, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
    have hpow : 1 ≤ (Real.pi / 2) ^ (α + 1 / 2) * θ ^ (-(α + 1 / 2)) :=
      calc (1 : ℝ) = (Real.pi / 2) ^ (α + 1 / 2) * (Real.pi / 2) ^ (-(α + 1 / 2)) := by
            rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hθ.1 hθ.2 (by linarith)) (by positivity)
    exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hm_rpow : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ K * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
      rpow_le_const_mul_rpow hm_pos (by positivity) (by norm_num)
        (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]) (by linarith)
    have hb := hbound m hm1 θ ⟨hθ.1.le, hθ.2⟩
    have hstep : |(jacobiPoly ℝ α β m).eval (Real.cos θ)| ≤
        C₀ * max 1 (c ^ (α + 1 / 2)) * θ ^ (-(α + 1 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rcases le_or_gt θ (c / (m : ℝ)) with hle | hgt
      · have hθ_pow := Real.rpow_le_rpow_of_nonpos hθ.1 hle (by linarith : -(α + 1 / 2) ≤ 0)
        have hpow_eq : (m : ℝ) ^ α =
            c ^ (α + 1 / 2) * (c / (m : ℝ)) ^ (-(α + 1 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow hc.le hm_pos.le, show c ^ (α + 1 / 2) * (c ^ (-(α + 1 / 2)) /
            (m : ℝ) ^ (-(α + 1 / 2))) * (m : ℝ) ^ (-(1 / 2 : ℝ)) = (c ^ (α + 1 / 2) *
              c ^ (-(α + 1 / 2))) * ((m : ℝ) ^ (-(1 / 2 : ℝ)) / (m : ℝ) ^ (-(α + 1 / 2))) by ring,
            ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, one_mul, ← Real.rpow_sub hm_pos]
          congr 1; ring
        calc _ ≤ C₀ * (m : ℝ) ^ α := hb.1 hle
          _ = C₀ * c ^ (α + 1 / 2) * (c / (m : ℝ)) ^ (-(α + 1 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [hpow_eq]; ring
          _ ≤ _ := by gcongr; exact le_max_right _ _
      · calc _ ≤ C₀ * θ ^ (-(α + 1 / 2)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := hb.2 hgt
          _ ≤ _ := by have : C₀ ≤ C₀ * max 1 (c ^ (α + 1 / 2)) :=
                        le_mul_of_one_le_right hC₀.le (le_max_left _ _)
                      gcongr
    calc _ ≤ C₀ * max 1 (c ^ (α + 1 / 2)) * θ ^ (-(α + 1 / 2)) *
            (K * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
          hstep.trans (mul_le_mul_of_nonneg_left hm_rpow (by positivity))
      _ = C₁ * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * θ ^ (-(α + 1 / 2)) := by simp only [C₁]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

private lemma exists_pos_abs_jacobiPoly_le_all {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 < β) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ Icc (0 : ℝ) 1,
      |(jacobiPoly ℝ α β m).eval x| ≤ C * ((m : ℝ) + 1) ^ α := by
  obtain ⟨C₀, hC₀, hbound⟩ := abs_eval_jacobiPoly_le_of_ge_neg_half hα hβ
  let K : ℝ := max ((1 / 2 : ℝ) ^ α) ((1 : ℝ) ^ α)
  refine ⟨max 1 (C₀ * K), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m x hx ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [jacobiPoly_zero]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_rpow : (m : ℝ) ^ α ≤ K * ((m : ℝ) + 1) ^ α :=
      rpow_le_const_mul_rpow (Nat.cast_pos.mpr hm1) (by positivity) (by norm_num)
        (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]) (by linarith)
    calc _ ≤ C₀ * (K * ((m : ℝ) + 1) ^ α) :=
          (hbound m hm1 x hx).trans (mul_le_mul_of_nonneg_left hm_rpow hC₀.le)
      _ = (C₀ * K) * ((m : ℝ) + 1) ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform upper bound `|jacobiTerm α β m (cos θ)| ≤ C * (m + 1)^(2α + 1)` on
`θ ∈ [0, π / 2]` for `α, β > -1 / 2`. -/
theorem exists_pos_abs_jacobiTerm_le {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      |jacobiTerm α β m (Real.cos θ)| ≤ C * ((m : ℝ) + 1) ^ (2 * α + 1) := by
  obtain ⟨Cp, hCp, hp⟩ := exists_pos_abs_pochhammer_ratio_le (a := α + β + 2) (b := β + 1)
    (by linarith) (by linarith)
  obtain ⟨Cj, hCj, hj⟩ := exists_pos_abs_jacobiPoly_le_all (α := α) (β := β) (by linarith)
    (by linarith)
  refine ⟨2 * Cp * Cj, by positivity, fun m θ hθ ↦ ?_⟩
  rw [jacobiTerm_eq_pochhammer hα hβ m (Real.cos θ), mul_div_mul_comm, abs_mul, abs_mul]
  have hcos : Real.cos θ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩, Real.cos_le_one θ⟩
  have hrat2 : |(2 * (m : ℝ) + α + β + 1) / ((m : ℝ) + α + β + 1)| ≤ 2 := by
    have hden : 0 < (m : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [abs_of_pos (div_pos (by linarith) hden), div_le_iff₀ hden]; linarith
  calc _ ≤ (Cp * ((m : ℝ) + 1) ^ (α + β + 2 - (β + 1))) * 2 * (Cj * ((m : ℝ) + 1) ^ α) := by
        gcongr; exacts [hp m, hj m (Real.cos θ) hcos]
    _ = 2 * Cp * Cj * (((m : ℝ) + 1) ^ (α + β + 2 - (β + 1)) * ((m : ℝ) + 1) ^ α) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 2; ring

/-- Angular upper bound `|jacobiTerm α β m (cos θ)| ≤ C * (m + 1)^(α + 1/2) * θ^{-(α + 1/2)}`
on `θ ∈ (0, π / 2]` for `α, β > -1 / 2`. -/
theorem exists_pos_abs_jacobiTerm_angle_le {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, ∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2),
      |jacobiTerm α β m (Real.cos θ)| ≤
        C * ((m : ℝ) + 1) ^ (α + 1 / 2) * θ ^ (-(α + 1 / 2)) := by
  obtain ⟨Cp, hCp, hp⟩ := exists_pos_abs_pochhammer_ratio_le (a := α + β + 2) (b := β + 1)
    (by linarith) (by linarith)
  obtain ⟨Cj, hCj, hj⟩ := exists_pos_abs_jacobiPoly_cos_angle_le (α := α) (β := β) (by linarith)
    (by linarith)
  refine ⟨2 * Cp * Cj, by positivity, fun m θ hθ ↦ ?_⟩
  rw [jacobiTerm_eq_pochhammer hα hβ m (Real.cos θ), mul_div_mul_comm, abs_mul, abs_mul]
  have hrat2 : |(2 * (m : ℝ) + α + β + 1) / ((m : ℝ) + α + β + 1)| ≤ 2 := by
    have hden : 0 < (m : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [abs_of_pos (div_pos (by linarith) hden), div_le_iff₀ hden]; linarith
  calc _ ≤ (Cp * ((m : ℝ) + 1) ^ (α + β + 2 - (β + 1))) * 2 *
          (Cj * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * θ ^ (-(α + 1 / 2))) := by
        gcongr; exacts [hp m, hj m θ hθ]
    _ = 2 * Cp * Cj * (((m : ℝ) + 1) ^ (α + β + 2 - (β + 1)) * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
          θ ^ (-(α + 1 / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 3; ring

/-- Angular upper bound on `|jacobiShiftTerm α β r m (cos θ)|` on `θ ∈ (0, π / 2]` for
`α, β > -1 / 2`. -/
theorem exists_pos_abs_jacobiShiftTerm_angle_le {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) (r : ℕ) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, ∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2),
      |jacobiShiftTerm α β r m (Real.cos θ)| ≤
        C * ((m : ℝ) + 1) ^ (α + (r : ℝ) - 1 / 2) * θ ^ (-(α + (r : ℝ) + 1 / 2)) := by
  obtain ⟨Cp, hCp, hp⟩ := exists_pos_abs_pochhammer_ratio_le (a := α + β + 1 + (r : ℝ))
    (b := β + 1) (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith)
  obtain ⟨Cj, hCj, hj⟩ := exists_pos_abs_jacobiPoly_cos_angle_le (α := α + (r : ℝ)) (β := β)
    (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith)
  refine ⟨Cp * Cj, mul_pos hCp hCj, fun m θ hθ ↦ ?_⟩
  rw [jacobiShiftTerm, abs_mul]
  calc _ ≤ (Cp * ((m : ℝ) + 1) ^ (α + β + 1 + (r : ℝ) - (β + 1))) *
          (Cj * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * θ ^ (-(α + (r : ℝ) + 1 / 2))) :=
        mul_le_mul (hp m) (hj m θ hθ) (abs_nonneg _) (by positivity)
    _ = Cp * Cj * (((m : ℝ) + 1) ^ (α + β + 1 + (r : ℝ) - (β + 1)) *
          ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) * θ ^ (-(α + (r : ℝ) + 1 / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 3; ring

/-- Angular upper bound on `|jacobiShiftTerm α β r m (-cos t)|` on `t ∈ (0, π / 2]` for
`α, β > -1 / 2`. -/
theorem exists_pos_abs_jacobiShiftTerm_neg_cos_angle_le {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) (r : ℕ) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, ∀ t ∈ Ioc (0 : ℝ) (Real.pi / 2),
      |jacobiShiftTerm α β r m (-Real.cos t)| ≤
        C * ((m : ℝ) + 1) ^ (α + (r : ℝ) - 1 / 2) * t ^ (-(β + 1 / 2)) := by
  obtain ⟨Cp, hCp, hp⟩ := exists_pos_abs_pochhammer_ratio_le (a := α + β + 1 + (r : ℝ))
    (b := β + 1) (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith)
  obtain ⟨Cj, hCj, hj⟩ := exists_pos_abs_jacobiPoly_cos_angle_le (α := β) (β := α + (r : ℝ))
    (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  refine ⟨Cp * Cj, mul_pos hCp hCj, fun m t ht ↦ ?_⟩
  rw [jacobiShiftTerm, jacobiPoly_eval_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  calc _ ≤ (Cp * ((m : ℝ) + 1) ^ (α + β + 1 + (r : ℝ) - (β + 1))) *
          (Cj * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * t ^ (-(β + 1 / 2))) :=
        mul_le_mul (hp m) (hj m t ht) (abs_nonneg _) (by positivity)
    _ = Cp * Cj * (((m : ℝ) + 1) ^ (α + β + 1 + (r : ℝ) - (β + 1)) *
          ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) * t ^ (-(β + 1 / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 3; ring

/-- Uniform upper bound on `|jacobiShiftTerm α β r m (-cos t)|` on `t ∈ [0, π / 2]` for
`α, β > -1 / 2`. -/
theorem exists_pos_abs_jacobiShiftTerm_neg_cos_le {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) (r : ℕ) :
    ∃ C > (0 : ℝ), ∀ m : ℕ, ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2),
      |jacobiShiftTerm α β r m (-Real.cos t)| ≤ C * ((m : ℝ) + 1) ^ (α + (r : ℝ) + β) := by
  obtain ⟨Cp, hCp, hp⟩ := exists_pos_abs_pochhammer_ratio_le (a := α + β + 1 + (r : ℝ))
    (b := β + 1) (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith)
  obtain ⟨Cj, hCj, hj⟩ := exists_pos_abs_jacobiPoly_le_all (α := β) (β := α + (r : ℝ))
    (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  refine ⟨Cp * Cj, mul_pos hCp hCj, fun m t ht ↦ ?_⟩
  have hcos : Real.cos t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩, Real.cos_le_one t⟩
  rw [jacobiShiftTerm, jacobiPoly_eval_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  calc _ ≤ (Cp * ((m : ℝ) + 1) ^ (α + β + 1 + (r : ℝ) - (β + 1))) * (Cj * ((m : ℝ) + 1) ^ β) :=
        mul_le_mul (hp m) (hj m (Real.cos t) hcos) (abs_nonneg _) (by positivity)
    _ = Cp * Cj * (((m : ℝ) + 1) ^ (α + β + 1 + (r : ℝ) - (β + 1)) * ((m : ℝ) + 1) ^ β) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 2; ring


/-! ### Section 4: Power-Sum Bounds and Four-Region Pointwise Estimates -/

/-- Factor-of-two comparability `b ≤ 2 * a` and `a ≤ 2 * b` implies
`a ^ s ≤ max ((1 / 2) ^ s) (2 ^ s) * b ^ s` for any real exponent `s`. -/
theorem rpow_le_half_two (s : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : b ≤ 2 * a) (h2 : a ≤ 2 * b) :
    a ^ s ≤ max ((1 / 2 : ℝ) ^ s) ((2 : ℝ) ^ s) * b ^ s :=
  rpow_le_const_mul_rpow ha hb (by norm_num) (by linarith) h2

private lemma rpow_le_inv_six (s : ℝ) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (h1 : θ⁻¹ ≤ a) (h2 : a ≤ 6 * θ⁻¹) :
    a ^ s ≤ max ((1 : ℝ) ^ s) ((6 : ℝ) ^ s) * θ ^ (-s) := by
  simpa [Real.inv_rpow hθ.le, Real.rpow_neg hθ.le] using
    rpow_le_const_mul_rpow ha (inv_pos.mpr hθ) zero_lt_one (by linarith) h2

private lemma rpow_mul_rpow_le_of_one_le_mul {n θ a b u w : ℝ} (hn : 0 < n) (hθ : 0 < θ)
    (h1 : 1 ≤ n * θ) (hu : u ≤ a) (heq : w - b = u - a) :
    n ^ u * θ ^ w ≤ n ^ a * θ ^ b := by
  have hle : (n * θ) ^ (u - a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  calc n ^ u * θ ^ w = (n ^ a * θ ^ b) * (n * θ) ^ (u - a) := by
        rw [Real.mul_rpow hn.le hθ.le, show n ^ a * θ ^ b * (n ^ (u - a) * θ ^ (u - a)) =
          (n ^ a * n ^ (u - a)) * (θ ^ b * θ ^ (u - a)) by ring,
          ← Real.rpow_add hn, ← Real.rpow_add hθ, add_sub_cancel, ← heq, add_sub_cancel]
    _ ≤ (n ^ a * θ ^ b) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = n ^ a * θ ^ b := mul_one _

/-- Monomial comparability bound for boundary terms where `x ≍ n` and `y, z ≍ θ⁻¹`. -/
theorem exists_pos_rpow_quad_lo (u p q t w a b : ℝ) (hu : u + p ≤ a)
    (heq : w - q - t - b = u + p - a) :
    ∃ K > (0 : ℝ), ∀ n θ x y z : ℝ, 0 < n → 0 < θ → 1 ≤ n * θ →
      0 < x → n ≤ 2 * x → x ≤ 2 * n → 0 < y → θ⁻¹ ≤ y → y ≤ 6 * θ⁻¹ →
      0 < z → θ⁻¹ ≤ z → z ≤ 6 * θ⁻¹ →
      n ^ u * (x ^ p * y ^ q * z ^ t * θ ^ w) ≤ K * (n ^ a * θ ^ b) := by
  let K1 := max ((1 / 2 : ℝ) ^ p) ((2 : ℝ) ^ p)
  let K2 := max ((1 : ℝ) ^ q) ((6 : ℝ) ^ q)
  let K3 := max ((1 : ℝ) ^ t) ((6 : ℝ) ^ t)
  have hK1 : 0 < K1 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hK2 : 0 < K2 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hK3 : 0 < K3 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K1 * K2 * K3, by positivity, fun n θ x y z hn hθ h1 hx hx1 hx2 hy hy1 hy2 hz hz1 hz2 ↦ ?_⟩
  calc _ ≤ n ^ u * ((K1 * n ^ p) * (K2 * θ ^ (-q)) * (K3 * θ ^ (-t)) * θ ^ w) := by
        gcongr
        · exact rpow_le_half_two p hx hn hx1 hx2
        · exact rpow_le_inv_six q hy hθ hy1 hy2
        · exact rpow_le_inv_six t hz hθ hz1 hz2
    _ = K1 * K2 * K3 * (n ^ (u + p) * θ ^ (w - q - t)) := by
        rw [show n ^ u * ((K1 * n ^ p) * (K2 * θ ^ (-q)) * (K3 * θ ^ (-t)) * θ ^ w) =
          K1 * K2 * K3 * ((n ^ u * n ^ p) * (θ ^ w * θ ^ (-q) * θ ^ (-t))) by ring,
          ← Real.rpow_add hn, ← Real.rpow_add hθ, ← Real.rpow_add hθ]
        congr 3
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_of_one_le_mul hn hθ h1 hu heq)
        (by positivity)

/-- Monomial comparability bound for boundary terms where `x ≍ θ⁻¹` and `y, z ≍ n`. -/
theorem exists_pos_rpow_quad_hi (u p q t w a b : ℝ) (hu : u + q + t ≤ a)
    (heq : w - p - b = u + q + t - a) :
    ∃ K > (0 : ℝ), ∀ n θ x y z : ℝ, 0 < n → 0 < θ → 1 ≤ n * θ →
      0 < x → θ⁻¹ ≤ x → x ≤ 6 * θ⁻¹ → 0 < y → n ≤ 2 * y → y ≤ 2 * n →
      0 < z → n ≤ 2 * z → z ≤ 2 * n →
      n ^ u * (x ^ p * y ^ q * z ^ t * θ ^ w) ≤ K * (n ^ a * θ ^ b) := by
  let K1 := max ((1 : ℝ) ^ p) ((6 : ℝ) ^ p)
  let K2 := max ((1 / 2 : ℝ) ^ q) ((2 : ℝ) ^ q)
  let K3 := max ((1 / 2 : ℝ) ^ t) ((2 : ℝ) ^ t)
  have hK1 : 0 < K1 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hK2 : 0 < K2 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hK3 : 0 < K3 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K1 * K2 * K3, by positivity, fun n θ x y z hn hθ h1 hx hx1 hx2 hy hy1 hy2 hz hz1 hz2 ↦ ?_⟩
  calc _ ≤ n ^ u * ((K1 * θ ^ (-p)) * (K2 * n ^ q) * (K3 * n ^ t) * θ ^ w) := by
        gcongr
        · exact rpow_le_inv_six p hx hθ hx1 hx2
        · exact rpow_le_half_two q hy hn hy1 hy2
        · exact rpow_le_half_two t hz hn hz1 hz2
    _ = K1 * K2 * K3 * (n ^ (u + q + t) * θ ^ (w - p)) := by
        rw [show n ^ u * ((K1 * θ ^ (-p)) * (K2 * n ^ q) * (K3 * n ^ t) * θ ^ w) =
          K1 * K2 * K3 * ((n ^ u * n ^ q * n ^ t) * (θ ^ w * θ ^ (-p))) by ring,
          ← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hθ]
        congr 3
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_of_one_le_mul hn hθ h1 hu heq)
        (by positivity)

private lemma sum_Ico_rpow_le_integral {p : ℝ} (hp : p ≤ 0) {A H : ℕ}
    (hA : 1 ≤ A) (hAH : A ≤ H) :
    ∑ m ∈ Finset.Ico A H, ((m : ℝ) + 1) ^ p ≤ ∫ t in (A : ℝ)..(H : ℝ), t ^ p := by
  have hcont : ∀ m : ℕ, 1 ≤ m →
      ContinuousOn (fun t : ℝ ↦ t ^ p) (uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := fun m hm t ht ↦ by
    rw [uIcc_of_le (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))] at ht
    exact (Real.continuousAt_rpow_const t p
      (Or.inl (lt_of_lt_of_le (Nat.cast_pos.mpr hm) ht.1).ne')).continuousWithinAt
  have hstep : ∀ m ∈ Finset.Ico A H,
      ((m : ℝ) + 1) ^ p ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), t ^ p := fun m hm ↦ by
    have hm1 : 1 ≤ m := le_trans hA (Finset.mem_Ico.mp hm).1
    have h1 := intervalIntegral.integral_mono_on (by push_cast; linarith)
      (intervalIntegrable_const (μ := volume)) (hcont m hm1).intervalIntegrable fun t ht ↦
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (Nat.cast_pos.mpr hm1) ht.1)
          (by push_cast at ht; exact ht.2) hp
    simpa [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one] using h1
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := (volume : Measure ℝ))
    (f := fun t : ℝ ↦ t ^ p) (a := fun m : ℕ ↦ (m : ℝ)) hAH
    (fun m hm ↦ (hcont m (le_trans hA hm.1)).intervalIntegrable)
  exact (sum_le_sum hstep).trans_eq hsum

private lemma sum_Ico_rpow_le_of_lt_neg_one {p : ℝ} (hp : p < -1) {A H : ℕ}
    (hA : 1 ≤ A) (hAH : A ≤ H) :
    ∑ m ∈ Finset.Ico A H, ((m : ℝ) + 1) ^ p ≤ (-(p + 1))⁻¹ * (A : ℝ) ^ (p + 1) := by
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hint : ∫ t in (A : ℝ)..(H : ℝ), t ^ p = ((H : ℝ) ^ (p + 1) - (A : ℝ) ^ (p + 1)) / (p + 1) :=
    integral_rpow (Or.inr ⟨by linarith, by
      rw [uIcc_of_le (by exact_mod_cast hAH : (A : ℝ) ≤ H)]; intro h0; linarith [h0.1]⟩)
  calc _ ≤ ((H : ℝ) ^ (p + 1) - (A : ℝ) ^ (p + 1)) / (p + 1) :=
        (sum_Ico_rpow_le_integral (by linarith) hA hAH).trans_eq hint
    _ = ((A : ℝ) ^ (p + 1) - (H : ℝ) ^ (p + 1)) / (-(p + 1)) := by rw [← neg_div_neg_eq, neg_sub]
    _ ≤ (A : ℝ) ^ (p + 1) / (-(p + 1)) := div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg (Nat.cast_nonneg H) (p + 1)]) (by linarith)
    _ = (-(p + 1))⁻¹ * (A : ℝ) ^ (p + 1) := by ring

/-- Upper bound `∑_{m=A}^{H-1} (m + 1)^p ≤ (1 + (p + 1)⁻¹) * (H + 1)^(p + 1)` for `p > -1`. -/
theorem sum_Ico_rpow_le_of_gt_neg_one {p : ℝ} (hp : -1 < p) {A H : ℕ} (hAH : A ≤ H) :
    ∑ m ∈ Finset.Ico A H, ((m : ℝ) + 1) ^ p ≤ (1 + (p + 1)⁻¹) * ((H : ℝ) + 1) ^ (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  have hinv_pos : 0 < (p + 1)⁻¹ := inv_pos.mpr hp1
  rcases le_or_gt 0 p with hp0 | hp0
  · calc _ ≤ ∑ _m ∈ Finset.Ico A H, ((H : ℝ) + 1) ^ p := sum_le_sum fun m hm ↦
          Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Ico.mp hm).2.le) hp0
      _ = ((H - A : ℕ) : ℝ) * ((H : ℝ) + 1) ^ p := by simp [Nat.card_Ico]
      _ ≤ ((H : ℝ) + 1) * ((H : ℝ) + 1) ^ p := by
          gcongr; exact (Nat.cast_le.mpr (Nat.sub_le H A)).trans (by linarith)
      _ = ((H : ℝ) + 1) ^ (p + 1) := by rw [Real.rpow_add_one (by positivity), mul_comm]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  · have hpos : ∀ A' : ℕ, 1 ≤ A' → A' ≤ H →
        ∑ m ∈ Finset.Ico A' H, ((m : ℝ) + 1) ^ p ≤ (p + 1)⁻¹ * ((H : ℝ) + 1) ^ (p + 1) :=
      fun A' hA' hA'H ↦ calc _ ≤ ((H : ℝ) ^ (p + 1) - (A' : ℝ) ^ (p + 1)) / (p + 1) :=
            (sum_Ico_rpow_le_integral hp0.le hA' hA'H).trans_eq (integral_rpow (Or.inl hp))
        _ ≤ ((H : ℝ) + 1) ^ (p + 1) / (p + 1) := div_le_div_of_nonneg_right
            (by linarith [Real.rpow_nonneg (Nat.cast_nonneg A') (p + 1),
              Real.rpow_le_rpow (Nat.cast_nonneg H) (by linarith : (H : ℝ) ≤ (H : ℝ) + 1) hp1.le])
            hp1.le
        _ = (p + 1)⁻¹ * ((H : ℝ) + 1) ^ (p + 1) := by ring
    rcases eq_or_ne A 0 with rfl | hA0
    · rcases eq_or_ne H 0 with rfl | hH0
      · simp only [Finset.Ico_self, sum_empty]; positivity
      · have h1H : 1 ≤ H := Nat.pos_of_ne_zero hH0
        rw [← sum_Ico_consecutive _ (Nat.zero_le 1) h1H,
          show ∑ m ∈ Finset.Ico (0 : ℕ) 1, ((m : ℝ) + 1) ^ p = 1 by simp]
        have h1 : (1 : ℝ) ≤ ((H : ℝ) + 1) ^ (p + 1) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) H]) hp1.le
        linarith [hpos 1 le_rfl h1H]
    · exact (hpos A (Nat.pos_of_ne_zero hA0) hAH).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma sum_Ico_rpow_neg_one_le {A H : ℕ} (hA : 1 ≤ A) (hAH : A ≤ H) :
    ∑ m ∈ Finset.Ico A H, ((m : ℝ) + 1) ^ (-(1 : ℝ)) ≤
      3 * ((H : ℝ) + 1) ^ (1 / 2 : ℝ) * (A : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hpt : ∀ m ∈ Finset.Ico A H,
      ((m : ℝ) + 1) ^ (-(1 : ℝ)) ≤ ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (A : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro m hm
    have hAm : (A : ℝ) ≤ (m : ℝ) + 1 := by
      linarith [show (A : ℝ) ≤ m by exact_mod_cast (Finset.mem_Ico.mp hm).1]
    calc _ = ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hA_pos hAm (by norm_num)) (by positivity)
  have hsum := sum_Ico_rpow_le_of_gt_neg_one (p := -(1 / 2 : ℝ)) (by norm_num) hAH
  norm_num at hsum
  calc _ ≤ (∑ m ∈ Finset.Ico A H, ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) * (A : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [sum_mul]; exact sum_le_sum hpt
    _ ≤ (3 * ((H : ℝ) + 1) ^ (1 / 2 : ℝ)) * (A : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

/-- Three-case (`p < -1`, `p = -1`, `p > -1`) window power-sum bound for
`n^u * θ^w * ∑_{d=A'}^{H'-1} (d + 1)^p` in the regime `1 ≤ n * θ`, `θ⁻¹ ≤ A' ≤ H' ≤ 2n`. -/
theorem exists_pos_rpow_mul_sum_Ico_window_le (p u w a b a' b' : ℝ)
    (h_lt : p < -1 → u ≤ a ∧ (w - (p + 1)) - b = u - a)
    (h_eq : p = -1 → u + 1 / 2 ≤ a ∧ (w + 1 / 2) - b = (u + 1 / 2) - a)
    (h_gt : -1 < p → u + (p + 1) ≤ a' ∧ w - b' = (u + (p + 1)) - a') :
    ∃ C > (0 : ℝ), ∀ n A' H' : ℕ, 1 ≤ n → 1 ≤ A' → A' ≤ H' → H' ≤ 2 * n →
      ∀ θ : ℝ, 0 < θ → 1 ≤ (n : ℝ) * θ → θ⁻¹ ≤ (A' : ℝ) →
      (n : ℝ) ^ u * θ ^ w * ∑ d ∈ Finset.Ico A' H', ((d : ℝ) + 1) ^ p ≤
        C * ((n : ℝ) ^ a * θ ^ b + (n : ℝ) ^ a' * θ ^ b') := by
  rcases lt_trichotomy p (-1) with hp | hp | hp
  · have hC : 0 < (-(p + 1))⁻¹ := inv_pos.mpr (by linarith)
    refine ⟨(-(p + 1))⁻¹, hC, fun n A' H' hn hA' hAH _ θ hθ h1 hAlo ↦ ?_⟩
    have hA_pow : (A' : ℝ) ^ (p + 1) ≤ θ ^ (-(p + 1)) := by
      calc (A' : ℝ) ^ (p + 1) ≤ (θ⁻¹) ^ (p + 1) :=
            Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hθ) hAlo (by linarith)
        _ = θ ^ (-(p + 1)) := by rw [Real.inv_rpow hθ.le, Real.rpow_neg hθ.le]
    have hsum := (sum_Ico_rpow_le_of_lt_neg_one hp hA' hAH).trans
      (mul_le_mul_of_nonneg_left hA_pow hC.le)
    calc _ ≤ (n : ℝ) ^ u * θ ^ w * ((-(p + 1))⁻¹ * θ ^ (-(p + 1))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (-(p + 1))⁻¹ * ((n : ℝ) ^ u * θ ^ (w - (p + 1))) := by
          rw [show (n : ℝ) ^ u * θ ^ w * ((-(p + 1))⁻¹ * θ ^ (-(p + 1))) =
            (-(p + 1))⁻¹ * ((n : ℝ) ^ u * (θ ^ w * θ ^ (-(p + 1)))) by ring,
            ← Real.rpow_add hθ, ← sub_eq_add_neg]
      _ ≤ (-(p + 1))⁻¹ * ((n : ℝ) ^ a * θ ^ b) := mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_le_of_one_le_mul (Nat.cast_pos.mpr hn) hθ h1 (h_lt hp).1 (h_lt hp).2) hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC.le
  · refine ⟨3 * (3 : ℝ) ^ (1 / 2 : ℝ), by positivity, fun n A' H' hn hA' hAH hHn θ hθ h1 hAlo ↦ ?_⟩
    have hH_le : ((H' : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : H' + 1 ≤ 3 * n))
        (by norm_num)
    have hA_le : (A' : ℝ) ^ (-(1 / 2 : ℝ)) ≤ θ ^ (1 / 2 : ℝ) := by
      simpa [Real.inv_rpow hθ.le, Real.rpow_neg hθ.le] using
        Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hθ) hAlo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hsum : ∑ d ∈ Finset.Ico A' H', ((d : ℝ) + 1) ^ p ≤
        3 * (3 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * θ ^ (1 / 2 : ℝ) := by
      rw [hp]
      calc _ ≤ 3 * ((H' : ℝ) + 1) ^ (1 / 2 : ℝ) * (A' : ℝ) ^ (-(1 / 2 : ℝ)) :=
            sum_Ico_rpow_neg_one_le hA' hAH
        _ ≤ 3 * ((3 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) * θ ^ (1 / 2 : ℝ) := by gcongr
        _ = _ := by ring
    calc _ ≤ (n : ℝ) ^ u * θ ^ w * (3 * (3 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) *
            θ ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 3 * (3 : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (u + 1 / 2) * θ ^ (w + 1 / 2)) := by
          rw [show (n : ℝ) ^ u * θ ^ w * (3 * (3 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) *
            θ ^ (1 / 2 : ℝ)) = 3 * (3 : ℝ) ^ (1 / 2 : ℝ) *
              (((n : ℝ) ^ u * (n : ℝ) ^ (1 / 2 : ℝ)) * (θ ^ w * θ ^ (1 / 2 : ℝ))) by ring,
            ← Real.rpow_add (Nat.cast_pos.mpr hn), ← Real.rpow_add hθ]
      _ ≤ 3 * (3 : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ a * θ ^ b) := mul_le_mul_of_nonneg_left
          (rpow_mul_rpow_le_of_one_le_mul (Nat.cast_pos.mpr hn) hθ h1 (h_eq hp).1 (h_eq hp).2)
          (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hC : 0 < (1 + (p + 1)⁻¹) * (3 : ℝ) ^ (p + 1) := by
      have : 0 < (p + 1)⁻¹ := inv_pos.mpr (by linarith); positivity
    refine ⟨(1 + (p + 1)⁻¹) * (3 : ℝ) ^ (p + 1), hC, fun n A' H' hn _ hAH hHn θ hθ h1 _ ↦ ?_⟩
    have hH_le : ((H' : ℝ) + 1) ^ (p + 1) ≤ (3 : ℝ) ^ (p + 1) * (n : ℝ) ^ (p + 1) := by
      rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : H' + 1 ≤ 3 * n))
        (by linarith)
    have hsum := (sum_Ico_rpow_le_of_gt_neg_one hp hAH).trans
      (mul_le_mul_of_nonneg_left hH_le (by linarith [inv_pos.mpr (by linarith : 0 < p + 1)]))
    calc _ ≤ (n : ℝ) ^ u * θ ^ w * ((1 + (p + 1)⁻¹) * ((3 : ℝ) ^ (p + 1) * (n : ℝ) ^ (p + 1))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 + (p + 1)⁻¹) * (3 : ℝ) ^ (p + 1) * ((n : ℝ) ^ (u + (p + 1)) * θ ^ w) := by
          rw [show (n : ℝ) ^ u * θ ^ w * ((1 + (p + 1)⁻¹) * ((3 : ℝ) ^ (p + 1) *
            (n : ℝ) ^ (p + 1))) = (1 + (p + 1)⁻¹) * (3 : ℝ) ^ (p + 1) *
              (((n : ℝ) ^ u * (n : ℝ) ^ (p + 1)) * θ ^ w) by ring,
            ← Real.rpow_add (Nat.cast_pos.mpr hn)]
      _ ≤ (1 + (p + 1)⁻¹) * (3 : ℝ) ^ (p + 1) * ((n : ℝ) ^ a' * θ ^ b') :=
          mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_of_one_le_mul (Nat.cast_pos.mpr hn) hθ h1
            (h_gt hp).1 (h_gt hp).2) hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC.le


end PaperLib.Polynomial
end
end
