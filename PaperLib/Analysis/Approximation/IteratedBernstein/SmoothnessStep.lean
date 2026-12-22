module

public import PaperLib.Analysis.Approximation.IteratedBernstein.InteriorStep

import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Boundary Smoothness Step and Iterated Remainder Decay

Near-boundary Taylor jet analysis at $x_0 = 2(k + 2) / m$, full one-step weighted Sobolev
smoothness decay $(I - B_m) \colon W_{k + 2}([0, 1]) \to W_k([0, 1])$ ($k \ge 1$), multi-step
smoothness decay for $\mathcal{E}_{m, q} = (I - B_m)^q$, and the uniform $m^{-r / 2}$ convergence
bound on $W_r([0, 1])$ for $1 \le r \le 2\ell$:
- Unit-interval iterated remainder wrapper `iteratedBernsteinRemainder m ℓ f`.
- Near-boundary weighted $k$-th derivative estimate on $(0, 2(k + 2) / m]$ for $m > 8(k + 2)$,
  reflection to $(0, 1)$, and bounded-degree control for $1 \le m \le 8(k + 2)$.
- One-step smoothness decay `bernsteinRemainder_inDitzianTotikSobolev_step`, $q$-step decay
  `iterate_bernsteinRemainder_inDitzianTotikSobolev`, and final uniform convergence rate
  `intervalSupNorm_iteratedBernsteinRemainder_le`.

## Main declarations
- `Approximation.iteratedBernsteinRemainder`, `Approximation.iteratedBernsteinRemainder_zero`,
  `Approximation.iteratedBernsteinRemainder_one`, `Approximation.iteratedBernsteinRemainder_add`.
- `Approximation.bernsteinRemainder_inDitzianTotikSobolev_step`,
  `Approximation.iterate_bernsteinRemainder_inDitzianTotikSobolev`,
  `Approximation.intervalSupNorm_iteratedBernsteinRemainder_le`.

## References

* Luisa Fermo, Domenico Mezzanotte, Donatella Occorsio, *A product integration rule on
  equispaced nodes for highly oscillating integrals*, arXiv:2207.08881 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Set
open scoped Topology

namespace Approximation

/-! ### Iterated Unit-Interval Bernstein Remainder -/

/-- The $\ell$-fold unit-interval Bernstein remainder
$\mathcal{E}_{m, \ell} f(x) = ((I - B_m)^\ell f)(x)$. -/
noncomputable def iteratedBernsteinRemainder (m ℓ : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((bernsteinRemainder m)^[ℓ] f) x

/-- Definitional unfolding of `Approximation.iteratedBernsteinRemainder`. -/
lemma iteratedBernsteinRemainder_def (m ℓ : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinRemainder m ℓ f x = ((bernsteinRemainder m)^[ℓ] f) x := rfl

/-- Zeroth iterate normal form $\mathcal{E}_{m, 0} f(x) = f(x)$. -/
@[simp]
theorem iteratedBernsteinRemainder_zero (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinRemainder m 0 f x = f x := by
  simp [iteratedBernsteinRemainder_def]

/-- First iterate normal form $\mathcal{E}_{m, 1} f(x) = (I - B_m) f(x)$. -/
@[simp]
theorem iteratedBernsteinRemainder_one (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinRemainder m 1 f x = bernsteinRemainder m f x := by
  simp [iteratedBernsteinRemainder_def]

/-- Semigroup law $\mathcal{E}_{m, p + q} f(x) = \mathcal{E}_{m, p}(\mathcal{E}_{m, q} f)(x)$. -/
theorem iteratedBernsteinRemainder_add (m p q : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedBernsteinRemainder m (p + q) f x =
      iteratedBernsteinRemainder m p (iteratedBernsteinRemainder m q f) x := by
  rw [iteratedBernsteinRemainder_def, Function.iterate_add_apply]
  rfl

/-! ### Step-Weight Monotonicity and Algebraic Helpers -/

private lemma ditzianTotikWeight_mono_on_left {x y : ℝ} (_hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy_half : y ≤ 1 / 2) :
    ditzianTotikWeight 0 1 x ≤ ditzianTotikWeight 0 1 y := by
  rw [ditzianTotikWeight_def, ditzianTotikWeight_def, sub_zero, sub_zero]
  refine Real.sqrt_le_sqrt ?_
  have hdiff : y * (1 - y) - x * (1 - x) = (y - x) * (1 - (x + y)) := by ring
  have hnn : 0 ≤ (y - x) * (1 - (x + y)) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
  linarith

private lemma add_sq_le_two_mul_add_two_mul (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma iteratedDeriv_comp_one_sub (k : ℕ) (g : ℝ → ℝ) (u : ℝ) :
    iteratedDeriv k (fun t ↦ g (1 - t)) u = (-1 : ℝ) ^ k * iteratedDeriv k g (1 - u) := by
  have hfun : (fun t : ℝ ↦ g (1 - t)) = fun t : ℝ ↦ (fun y ↦ g (1 + y)) ((-1 : ℝ) * t) := by
    ext t
    congr 1
    ring
  rw [hfun]
  have hm := congrFun (TauCeti.iteratedDeriv_comp_mul_left k (-1 : ℝ) (fun y ↦ g (1 + y))) u
  simp only [smul_eq_mul] at hm
  rw [hm, iteratedDeriv_comp_const_add]
  congr 2
  ring

/-! ### Near-Boundary Sub-Lemmas on $(0, 2(k + 2) / m]$ -/

private lemma boundary_cutoff_ioc {k m : ℕ} (hm : 8 * (k + 2) < m) :
    (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hm_pos]
  have h8 : 8 * ((k + 2 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
  linarith

private lemma contDiffOn_and_continuousOn_of_sobolev_add_two {k : ℕ} {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 (k + 2) f) :
    ContDiffOn ℝ k f (Set.Ioo 0 1) ∧ ContinuousOn f (Set.Icc 0 1) := by
  rw [inDitzianTotikSobolev_def] at hf
  exact ⟨(hf.2.2.1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Ioo 0 1)).of_le
    (Nat.cast_le.mpr (Nat.le_succ k)), hf.2.1⟩

private lemma boundary_rem_deriv_le {k m : ℕ} (hm : 8 * (k + 2) < m) {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 (k + 2) f) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ))) :
    ditzianTotikWeight 0 1 x ^ k *
        |iteratedDeriv k (jetTaylorRemainder (k + 1) f (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ))) x| ≤
      (8 * ((k + 2 : ℕ) : ℝ)) / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let x₀ : ℝ := 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_quarter : x₀ < 1 / 4 := by
    dsimp only [x₀]
    rw [div_lt_iff₀ hm_pos]
    have h8 : 8 * ((k + 2 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hx₀_oo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀_pos, lt_trans hx₀_quarter (by norm_num)⟩
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_lt hx.2 hx₀_oo.2⟩
  have hwx_pos : 0 < ditzianTotikWeight 0 1 x := ditzianTotikWeight_pos_of_mem_Ioo hx_oo
  have hwx₀_pos : 0 < ditzianTotikWeight 0 1 x₀ := ditzianTotikWeight_pos_of_mem_Ioo hx₀_oo
  have hwx_le_x₀ : ditzianTotikWeight 0 1 x ≤ ditzianTotikWeight 0 1 x₀ :=
    ditzianTotikWeight_mono_on_left hx.1.le hx.2 (le_trans hx₀_quarter.le (by norm_num))
  have hpt := abs_iteratedDeriv_jetTaylorRemainder_le hf hx₀_oo hx_oo
  have hsq_div : (x - x₀) ^ 2 / (x₀ * (1 - x₀)) ≤ 2 * x₀ := by
    have h1x₀ : (1 / 2 : ℝ) ≤ 1 - x₀ := by linarith
    have hden_ge : x₀ / 2 ≤ x₀ * (1 - x₀) := by
      calc x₀ / 2 = x₀ * (1 / 2) := by ring
        _ ≤ x₀ * (1 - x₀) := mul_le_mul_of_nonneg_left h1x₀ hx₀_pos.le
    have hnum_le : (x - x₀) ^ 2 ≤ x₀ ^ 2 := by
      have habs : |x - x₀| ≤ x₀ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (x - x₀) ^ 2 / (x₀ * (1 - x₀))
        ≤ x₀ ^ 2 / (x₀ / 2) :=
          (div_le_div_of_nonneg_right hnum_le (mul_pos hx₀_pos (by linarith)).le).trans
            (div_le_div_of_nonneg_left (sq_nonneg x₀) (by positivity) hden_ge)
      _ = 2 * x₀ := by
          field_simp [hx₀_pos.ne']
  have hwt_sum : ditzianTotikWeight 0 1 x ^ k *
        (1 / ditzianTotikWeight 0 1 x₀ ^ k + 1 / ditzianTotikWeight 0 1 x ^ k) ≤ 2 := by
    rw [mul_add, mul_one_div_cancel (pow_pos hwx_pos k).ne', mul_one_div]
    have h1 : ditzianTotikWeight 0 1 x ^ k / ditzianTotikWeight 0 1 x₀ ^ k ≤ 1 :=
      (div_le_one (pow_pos hwx₀_pos k)).mpr (pow_le_pow_left₀ hwx_pos.le hwx_le_x₀ k)
    linarith
  have hsemi_le : ditzianTotikSeminorm 0 1 (k + 2) f ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [intervalSupNorm_nonneg 0 1 f]
  have hsemi_nn : 0 ≤ ditzianTotikSeminorm 0 1 (k + 2) f :=
    ditzianTotikSeminorm_nonneg 0 1 (k + 2) f
  have hm_pt := mul_le_mul_of_nonneg_left hpt (pow_nonneg hwx_pos.le k)
  have heq : ditzianTotikWeight 0 1 x ^ k *
        (ditzianTotikSeminorm 0 1 (k + 2) f * ((x - x₀) ^ 2 / (x₀ * (1 - x₀))) *
          (1 / ditzianTotikWeight 0 1 x₀ ^ k + 1 / ditzianTotikWeight 0 1 x ^ k)) =
      ditzianTotikSeminorm 0 1 (k + 2) f * ((x - x₀) ^ 2 / (x₀ * (1 - x₀))) *
        (ditzianTotikWeight 0 1 x ^ k *
          (1 / ditzianTotikWeight 0 1 x₀ ^ k + 1 / ditzianTotikWeight 0 1 x ^ k)) := by ring
  rw [heq] at hm_pt
  calc ditzianTotikWeight 0 1 x ^ k *
          |iteratedDeriv k (jetTaylorRemainder (k + 1) f x₀) x|
      ≤ ditzianTotikSeminorm 0 1 (k + 2) f * (2 * x₀) * 2 :=
        hm_pt.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hsq_div hsemi_nn) hwt_sum
          (mul_nonneg (pow_nonneg hwx_pos.le k) (by positivity))
          (mul_nonneg hsemi_nn (by positivity)))
    _ = (8 * ((k + 2 : ℕ) : ℝ)) / (m : ℝ) * ditzianTotikSeminorm 0 1 (k + 2) f := by
        dsimp only [x₀]
        ring
    _ ≤ (8 * ((k + 2 : ℕ) : ℝ)) / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
        mul_le_mul_of_nonneg_left hsemi_le (by positivity)

private lemma boundary_node_zero_le {k m : ℕ} (hk : 1 ≤ k) (hm : 8 * (k + 2) < m) {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 (k + 2) f) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ))) :
    ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k *
            ((fwdDiff (1 / (m : ℝ)))^[k]
              (jetTaylorRemainder (k + 1) f (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)))) 0 *
          (bernsteinPolynomial ℝ (m - k) 0).eval x| ≤
      ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * (2 * ((k + 2 : ℕ) : ℝ)) ^ (k + 1)) / (m : ℝ) *
        ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  let N : ℕ := m - k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let x₀ : ℝ := 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)
  have hx₀_ioc : x₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) := boundary_cutoff_ioc hm
  have hx₀_pos : 0 < x₀ := hx₀_ioc.1
  have hx₀_half : x₀ ≤ 1 / 2 := hx₀_ioc.2
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, le_trans hx.2 (le_trans hx₀_half (by norm_num))⟩
  rw [show (bernsteinPolynomial ℝ (m - k) 0).eval x = (1 - x) ^ N by
    simp [bernsteinPolynomial, N], abs_mul,
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx_cc.2) N), abs_mul,
    abs_of_pos (pow_pos hm_pos k), ← mul_assoc]
  have h1x_le1 : (1 - x) ^ N ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hx_cc.2) (by linarith [hx_cc.1])
  have hwx_rpow : ditzianTotikWeight 0 1 x ^ k ≤ x₀ ^ ((k : ℝ) / 2) := by
    have hw : ditzianTotikWeight 0 1 x ≤ Real.sqrt x₀ := by
      have hw1 := ditzianTotikWeight_mono_on_left hx.1.le hx.2 hx₀_half
      refine hw1.trans ?_
      rw [ditzianTotikWeight_def, sub_zero]
      exact Real.sqrt_le_sqrt (by nlinarith [hx₀_pos, hx₀_half])
    calc ditzianTotikWeight 0 1 x ^ k ≤ (Real.sqrt x₀) ^ k :=
          pow_le_pow_left₀ (ditzianTotikWeight_nonneg 0 1 x) hw k
      _ = x₀ ^ ((k : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx₀_pos.le]
          congr 1
          ring
  let R : ℝ → ℝ := jetTaylorRemainder (k + 1) f x₀
  have hfwd_R0 : |((fwdDiff (1 / (m : ℝ)))^[k] R) 0| ≤
      (2 : ℝ) ^ k * ((4 : ℝ) ^ (k + 1) * ditzianTotikSeminorm 0 1 (k + 2) f *
        x₀ ^ ((k : ℝ) / 2 + 1)) := by
    rw [fwdDiff_iter_eq_sum_shift]
    calc |∑ i ∈ Finset.range (k + 1),
            ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • R (0 + i • (1 / (m : ℝ)))|
        ≤ ∑ i ∈ Finset.range (k + 1),
            |((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • R (0 + i • (1 / (m : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ((4 : ℝ) ^ (k + 1) * ditzianTotikSeminorm 0 1 (k + 2) f *
              x₀ ^ ((k : ℝ) / 2 + 1)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : (i : ℝ) ≤ k :=
            Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          have hmem : (0 : ℝ) + i • (1 / (m : ℝ)) ∈ Set.Icc 0 x₀ := by
            rw [zero_add, nsmul_eq_mul, mul_one_div]
            refine ⟨by positivity, ?_⟩
            dsimp only [x₀]
            refine div_le_div_of_nonneg_right ?_ hm_pos.le
            push_cast
            linarith
          rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            Int.cast_natCast, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (abs_jetTaylorRemainder_le_on_Icc hk hf hx₀_ioc hmem) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ k * ((4 : ℝ) ^ (k + 1) * ditzianTotikSeminorm 0 1 (k + 2) f *
            x₀ ^ ((k : ℝ) / 2 + 1)) := by
          rw [← Finset.sum_mul]
          have hch : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [hch]
  have hx₀_pow_eq : x₀ ^ ((k : ℝ) / 2) * x₀ ^ ((k : ℝ) / 2 + 1) = x₀ ^ (k + 1) := by
    rw [← Real.rpow_add hx₀_pos, show (k : ℝ) / 2 + ((k : ℝ) / 2 + 1) = ((k + 1 : ℕ) : ℝ) by
      push_cast
      ring, Real.rpow_natCast]
  have hsemi_le : ditzianTotikSeminorm 0 1 (k + 2) f ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [intervalSupNorm_nonneg 0 1 f]
  calc ditzianTotikWeight 0 1 x ^ k * ((m : ℝ) ^ k * |((fwdDiff (1 / (m : ℝ)))^[k] R) 0|) *
          (1 - x) ^ N
      ≤ x₀ ^ ((k : ℝ) / 2) *
          ((m : ℝ) ^ k * ((2 : ℝ) ^ k * ((4 : ℝ) ^ (k + 1) *
            ditzianTotikSobolevNorm 0 1 (k + 2) f * x₀ ^ ((k : ℝ) / 2 + 1)))) * 1 := by
        refine mul_le_mul ?_ h1x_le1 (pow_nonneg (sub_nonneg.mpr hx_cc.2) N)
          (mul_nonneg (Real.rpow_nonneg hx₀_pos.le _)
            (mul_nonneg (pow_nonneg hm_pos.le k)
              (mul_nonneg (by positivity)
                (mul_nonneg
                  (mul_nonneg (by positivity) (ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f))
                  (Real.rpow_nonneg hx₀_pos.le _)))))
        exact mul_le_mul hwx_rpow
          (mul_le_mul_of_nonneg_left
            (hfwd_R0.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsemi_le (by positivity))
                (Real.rpow_nonneg hx₀_pos.le _)) (by positivity)))
            (pow_nonneg hm_pos.le k))
          (by positivity) (Real.rpow_nonneg hx₀_pos.le _)
    _ = (2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * ditzianTotikSobolevNorm 0 1 (k + 2) f *
          ((m : ℝ) ^ k * (x₀ ^ ((k : ℝ) / 2) * x₀ ^ ((k : ℝ) / 2 + 1))) := by ring
    _ = ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * (2 * ((k + 2 : ℕ) : ℝ)) ^ (k + 1)) / (m : ℝ) *
          ditzianTotikSobolevNorm 0 1 (k + 2) f := by
        rw [hx₀_pow_eq]
        dsimp only [x₀]
        rw [div_pow, pow_succ (m : ℝ) k]
        have hm_pow_ne : (m : ℝ) ^ k ≠ 0 := pow_ne_zero k hm_pos.ne'
        field_simp [hm_pos.ne', hm_pow_ne]

private lemma boundary_near_node_le {k m j : ℕ} (hm : 8 * (k + 2) < m) (hj1 : 1 ≤ j)
    (hj_near : 2 * (j + k) ≤ m) {f : ℝ → ℝ} (hf : InDitzianTotikSobolev 0 1 (k + 2) f)
    (hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1)) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ))) :
    ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k *
            ((fwdDiff (1 / (m : ℝ)))^[k]
              (jetTaylorRemainder (k + 1) f (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ))))
            ((j : ℝ) / (m : ℝ))| ≤
      ditzianTotikSobolevNorm 0 1 (k + 2) f / (m : ℝ) *
        (4 * ((k + 2 : ℕ) : ℝ) * (1 + (4 * ((k + 2 : ℕ) : ℝ)) ^ k) +
          2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (j : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let x₀ : ℝ := 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)
  obtain ⟨hx₀_pos, hx₀_half⟩ := boundary_cutoff_ioc hm
  have hx₀_oo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀_pos, lt_of_le_of_lt hx₀_half (by norm_num)⟩
  have hwx_nn : 0 ≤ ditzianTotikWeight 0 1 x := ditzianTotikWeight_nonneg 0 1 x
  have hwx₀_pos : 0 < ditzianTotikWeight 0 1 x₀ := ditzianTotikWeight_pos_of_mem_Ioo hx₀_oo
  have hwx_le_x₀ : ditzianTotikWeight 0 1 x ≤ ditzianTotikWeight 0 1 x₀ :=
    ditzianTotikWeight_mono_on_left hx.1.le hx.2 hx₀_half
  have hsemi_le : ditzianTotikSeminorm 0 1 (k + 2) f ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [intervalSupNorm_nonneg 0 1 f]
  have hsemi_nn : 0 ≤ ditzianTotikSeminorm 0 1 (k + 2) f :=
    ditzianTotikSeminorm_nonneg 0 1 (k + 2) f
  have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f
  let R : ℝ → ℝ := jetTaylorRemainder (k + 1) f x₀
  have ha0 : (0 : ℝ) < (j : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr hj1) hm_pos
  have hak_half : (j : ℝ) / (m : ℝ) + (k : ℝ) * (1 / (m : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, ← add_div, div_le_iff₀ hm_pos]
    have hjk : 2 * ((j : ℝ) + (k : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hj_near
    linarith
  have hak1 : (j : ℝ) / (m : ℝ) + (k : ℝ) * (1 / (m : ℝ)) < 1 :=
    lt_of_le_of_lt hak_half (by norm_num)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_fwdDiff_iter_eq_iteratedDeriv k (one_div_pos.mpr hm_pos)
    ha0 hak1 (contDiffOn_jetTaylorRemainder (k + 1) hf_cd x₀)
  have hmk_cancel : (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ)) =
      iteratedDeriv k R ξ := by
    rw [hξ_eq, one_div_pow]
    field_simp [(pow_pos hm_pos k).ne']
    rfl
  rw [hmk_cancel]
  have hξ_pos : 0 < ξ := lt_of_lt_of_le ha0 hξ_mem.1
  have hξ_half : ξ ≤ 1 / 2 := hξ_mem.2.trans hak_half
  have hξ_oo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ_pos, lt_of_le_of_lt hξ_half (by norm_num)⟩
  have hpt := abs_iteratedDeriv_jetTaylorRemainder_le hf hx₀_oo hξ_oo
  have hm_pt := mul_le_mul_of_nonneg_left hpt (pow_nonneg hwx_nn k)
  have heq : ditzianTotikWeight 0 1 x ^ k *
        (ditzianTotikSeminorm 0 1 (k + 2) f * ((ξ - x₀) ^ 2 / (x₀ * (1 - x₀))) *
          (1 / ditzianTotikWeight 0 1 x₀ ^ k + 1 / ditzianTotikWeight 0 1 ξ ^ k)) =
      ditzianTotikSeminorm 0 1 (k + 2) f * ((ξ - x₀) ^ 2 / (x₀ * (1 - x₀))) *
        (ditzianTotikWeight 0 1 x ^ k / ditzianTotikWeight 0 1 x₀ ^ k +
          ditzianTotikWeight 0 1 x ^ k / ditzianTotikWeight 0 1 ξ ^ k) := by ring
  rw [heq] at hm_pt
  have hrat_x₀ : ditzianTotikWeight 0 1 x ^ k / ditzianTotikWeight 0 1 x₀ ^ k ≤ 1 :=
    (div_le_one (pow_pos hwx₀_pos k)).mpr (pow_le_pow_left₀ hwx_nn hwx_le_x₀ k)
  have hwt_pair_nn : 0 ≤ ditzianTotikWeight 0 1 x ^ k / ditzianTotikWeight 0 1 x₀ ^ k +
      ditzianTotikWeight 0 1 x ^ k / ditzianTotikWeight 0 1 ξ ^ k :=
    add_nonneg (div_nonneg (pow_nonneg hwx_nn k) (pow_nonneg hwx₀_pos.le k))
      (div_nonneg (pow_nonneg hwx_nn k) (pow_nonneg (ditzianTotikWeight_nonneg 0 1 ξ) k))
  have hx₀_den_pos : 0 < x₀ * (1 - x₀) := mul_pos hx₀_pos (sub_pos.mpr hx₀_oo.2)
  have hsq_quot_nn : 0 ≤ (ξ - x₀) ^ 2 / (x₀ * (1 - x₀)) :=
    div_nonneg (sq_nonneg _) hx₀_den_pos.le
  have hx₀_den_ge : 1 / (m : ℝ) ≤ x₀ * (1 - x₀) := by
    have h1x₀ : (1 / 2 : ℝ) ≤ 1 - x₀ := by linarith
    have hx₀_ge2 : 2 / (m : ℝ) ≤ x₀ := by
      dsimp only [x₀]
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      have hk2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      linarith
    calc 1 / (m : ℝ) = (2 / (m : ℝ)) * (1 / 2) := by ring
      _ ≤ x₀ * (1 - x₀) := mul_le_mul hx₀_ge2 h1x₀ (by norm_num) hx₀_pos.le
  rcases le_or_gt ξ x₀ with hξ_le | hξ_gt
  · have hsq_div : (ξ - x₀) ^ 2 / (x₀ * (1 - x₀)) ≤ 4 * ((k + 2 : ℕ) : ℝ) / (m : ℝ) := by
      have h1x₀ : (1 / 2 : ℝ) ≤ 1 - x₀ := by linarith
      have hden_ge : x₀ / 2 ≤ x₀ * (1 - x₀) := by
        calc x₀ / 2 = x₀ * (1 / 2) := by ring
          _ ≤ x₀ * (1 - x₀) := mul_le_mul_of_nonneg_left h1x₀ hx₀_pos.le
      have hnum_le : (ξ - x₀) ^ 2 ≤ x₀ ^ 2 := by
        have habs : |ξ - x₀| ≤ x₀ := abs_le.mpr ⟨by linarith [hξ_pos], by linarith⟩
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc (ξ - x₀) ^ 2 / (x₀ * (1 - x₀))
          ≤ x₀ ^ 2 / (x₀ / 2) :=
            (div_le_div_of_nonneg_right hnum_le (mul_pos hx₀_pos (by linarith)).le).trans
              (div_le_div_of_nonneg_left (sq_nonneg x₀) (by positivity) hden_ge)
        _ = 4 * ((k + 2 : ℕ) : ℝ) / (m : ℝ) := by
            dsimp only [x₀]
            field_simp [hx₀_pos.ne', hm_pos.ne']
            ring
    have hrat_ξ : ditzianTotikWeight 0 1 x ^ k / ditzianTotikWeight 0 1 ξ ^ k ≤
        (4 * ((k + 2 : ℕ) : ℝ)) ^ k := by
      have hwξ_ge : Real.sqrt (1 / (2 * (m : ℝ))) ≤ ditzianTotikWeight 0 1 ξ := by
        rw [ditzianTotikWeight_def, sub_zero]
        refine Real.sqrt_le_sqrt ?_
        have h1m : 1 / (m : ℝ) ≤ ξ :=
          (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hj1) hm_pos.le).trans hξ_mem.1
        have h1ξ : (1 / 2 : ℝ) ≤ 1 - ξ := by linarith
        calc 1 / (2 * (m : ℝ)) = (1 / (m : ℝ)) * (1 / 2) := by ring
          _ ≤ ξ * (1 - ξ) := mul_le_mul h1m h1ξ (by norm_num) hξ_pos.le
      have hwx_le : ditzianTotikWeight 0 1 x ≤ Real.sqrt x₀ := by
        refine hwx_le_x₀.trans ?_
        rw [ditzianTotikWeight_def, sub_zero]
        exact Real.sqrt_le_sqrt (by nlinarith [hx₀_pos, hx₀_half])
      have hbase : ditzianTotikWeight 0 1 x / ditzianTotikWeight 0 1 ξ ≤
          4 * ((k + 2 : ℕ) : ℝ) := by
        calc ditzianTotikWeight 0 1 x / ditzianTotikWeight 0 1 ξ
            ≤ Real.sqrt x₀ / Real.sqrt (1 / (2 * (m : ℝ))) :=
              (div_le_div_of_nonneg_right hwx_le (ditzianTotikWeight_pos_of_mem_Ioo hξ_oo).le).trans
                (div_le_div_of_nonneg_left (Real.sqrt_nonneg x₀)
                  (Real.sqrt_pos.mpr (by positivity)) hwξ_ge)
          _ = Real.sqrt (4 * ((k + 2 : ℕ) : ℝ)) := by
              rw [← Real.sqrt_div hx₀_pos.le]
              congr 1
              field_simp [hm_pos.ne']
              ring
          _ ≤ 4 * ((k + 2 : ℕ) : ℝ) := by
              refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
              have hk2 : (1 : ℝ) ≤ 4 * ((k + 2 : ℕ) : ℝ) := by
                have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
                linarith
              nlinarith
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg hwx_nn (ditzianTotikWeight_nonneg 0 1 ξ)) hbase k
    have hcase1 : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k R ξ| ≤
        ditzianTotikSobolevNorm 0 1 (k + 2) f / (m : ℝ) *
          (4 * ((k + 2 : ℕ) : ℝ) * (1 + (4 * ((k + 2 : ℕ) : ℝ)) ^ k)) := by
      calc ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k R ξ|
          ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f * (4 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)) *
              (1 + (4 * ((k + 2 : ℕ) : ℝ)) ^ k) :=
            hm_pt.trans (mul_le_mul (mul_le_mul hsemi_le hsq_div hsq_quot_nn hnorm_nn)
              (add_le_add hrat_x₀ hrat_ξ) hwt_pair_nn (mul_nonneg hnorm_nn (by positivity)))
        _ = ditzianTotikSobolevNorm 0 1 (k + 2) f / (m : ℝ) *
              (4 * ((k + 2 : ℕ) : ℝ) * (1 + (4 * ((k + 2 : ℕ) : ℝ)) ^ k)) := by ring
    exact hcase1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (div_nonneg hnorm_nn hm_pos.le))
  · have hwx_le_ξ : ditzianTotikWeight 0 1 x ≤ ditzianTotikWeight 0 1 ξ :=
      hwx_le_x₀.trans (ditzianTotikWeight_mono_on_left hx₀_pos.le hξ_gt.le hξ_half)
    have hrat_ξ : ditzianTotikWeight 0 1 x ^ k / ditzianTotikWeight 0 1 ξ ^ k ≤ 1 :=
      (div_le_one (pow_pos (ditzianTotikWeight_pos_of_mem_Ioo hξ_oo) k)).mpr
        (pow_le_pow_left₀ hwx_nn hwx_le_ξ k)
    have hξ_le_kj : ξ ≤ ((k + 1 : ℕ) : ℝ) * (j : ℝ) / (m : ℝ) := by
      refine hξ_mem.2.trans ?_
      rw [mul_one_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq_div : (ξ - x₀) ^ 2 / (x₀ * (1 - x₀)) ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * (j : ℝ) ^ 2 / (m : ℝ) := by
      have hnum : (ξ - x₀) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * (j : ℝ) / (m : ℝ)) ^ 2 := by
        have h1 : 0 ≤ ξ - x₀ := by linarith
        have h2 : ξ - x₀ ≤ ((k + 1 : ℕ) : ℝ) * (j : ℝ) / (m : ℝ) := by linarith
        exact pow_le_pow_left₀ h1 h2 2
      calc (ξ - x₀) ^ 2 / (x₀ * (1 - x₀))
          ≤ (((k + 1 : ℕ) : ℝ) * (j : ℝ) / (m : ℝ)) ^ 2 / (1 / (m : ℝ)) :=
            (div_le_div_of_nonneg_right hnum (mul_pos hx₀_pos (by linarith)).le).trans
              (div_le_div_of_nonneg_left (sq_nonneg _) (one_div_pos.mpr hm_pos) hx₀_den_ge)
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * (j : ℝ) ^ 2 / (m : ℝ) := by
            rw [div_pow, mul_pow, pow_two (m : ℝ)]
            field_simp [hm_pos.ne']
    have hcase2 : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k R ξ| ≤
        ditzianTotikSobolevNorm 0 1 (k + 2) f / (m : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (j : ℝ) ^ 2) := by
      calc ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k R ξ|
          ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f *
              (((k + 1 : ℕ) : ℝ) ^ 2 * (j : ℝ) ^ 2 / (m : ℝ)) * (1 + 1) :=
            hm_pt.trans (mul_le_mul (mul_le_mul hsemi_le hsq_div hsq_quot_nn hnorm_nn)
              (add_le_add hrat_x₀ hrat_ξ) hwt_pair_nn (mul_nonneg hnorm_nn (by positivity)))
        _ = ditzianTotikSobolevNorm 0 1 (k + 2) f / (m : ℝ) *
              (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (j : ℝ) ^ 2) := by ring
    exact hcase2.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (div_nonneg hnorm_nn hm_pos.le))

private lemma sum_sq_index_mul_bernsteinPolynomial_le {k m : ℕ} (hm : 8 * (k + 2) < m) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ))) :
    ∑ j ∈ Finset.range (m - k + 1), (j : ℝ) ^ 2 * (bernsteinPolynomial ℝ (m - k) j).eval x ≤
      4 * ((k + 2 : ℕ) : ℝ) + 8 * ((k + 2 : ℕ) : ℝ) ^ 2 := by
  let N : ℕ := m - k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_le_m : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m k)
  let x₀ : ℝ := 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)
  have hx₀_half : x₀ ≤ 1 / 2 := (boundary_cutoff_ioc hm).2
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, le_trans hx.2 (le_trans hx₀_half (by norm_num))⟩
  have hpt : ∀ j : ℕ, (j : ℝ) ^ 2 ≤
      2 * (N : ℝ) ^ 2 * ((j : ℝ) / (N : ℝ) - x) ^ 2 + 2 * (N : ℝ) ^ 2 * x ^ 2 := fun j ↦ by
    have hj_eq : (j : ℝ) = (N : ℝ) * ((j : ℝ) / (N : ℝ) - x) + (N : ℝ) * x := by
      field_simp [hN_pos.ne']
      ring
    have h1 := add_sq_le_two_mul_add_two_mul ((N : ℝ) * ((j : ℝ) / (N : ℝ) - x)) ((N : ℝ) * x)
    rw [← hj_eq, mul_pow, mul_pow] at h1
    exact h1.trans_eq (by ring)
  have hsum_le : ∑ j ∈ Finset.range (N + 1), (j : ℝ) ^ 2 * (bernsteinPolynomial ℝ N j).eval x ≤
      2 * (N : ℝ) ^ 2 * bernsteinCentralMoment N 2 x +
        2 * (N : ℝ) ^ 2 * x ^ 2 * bernsteinCentralMoment N 0 x := by
    calc ∑ j ∈ Finset.range (N + 1), (j : ℝ) ^ 2 * (bernsteinPolynomial ℝ N j).eval x
        ≤ ∑ j ∈ Finset.range (N + 1),
            (2 * (N : ℝ) ^ 2 * ((j : ℝ) / (N : ℝ) - x) ^ 2 + 2 * (N : ℝ) ^ 2 * x ^ 2) *
              (bernsteinPolynomial ℝ N j).eval x :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hpt j)
            (Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)
      _ = 2 * (N : ℝ) ^ 2 * bernsteinCentralMoment N 2 x +
            2 * (N : ℝ) ^ 2 * x ^ 2 * bernsteinCentralMoment N 0 x := by
          rw [bernsteinCentralMoment_def, bernsteinCentralMoment_def]
          simp only [pow_zero, one_mul]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  rw [bernsteinCentralMoment_two hN1 x, bernsteinCentralMoment_zero N x, mul_one] at hsum_le
  have ht1 : 2 * (N : ℝ) ^ 2 * (x * (1 - x) / (N : ℝ)) ≤ 4 * ((k + 2 : ℕ) : ℝ) := by
    have heq : 2 * (N : ℝ) ^ 2 * (x * (1 - x) / (N : ℝ)) = 2 * (N : ℝ) * (x * (1 - x)) := by
      rw [pow_two (N : ℝ)]
      field_simp [hN_pos.ne']
    rw [heq]
    have hx1x : x * (1 - x) ≤ x₀ :=
      (mul_le_of_le_one_right hx_cc.1 (by linarith [hx_cc.1])).trans hx.2
    calc 2 * (N : ℝ) * (x * (1 - x))
        ≤ 2 * (m : ℝ) * x₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN_le_m zero_le_two) hx1x
            (mul_nonneg hx_cc.1 (sub_nonneg.mpr hx_cc.2)) (by positivity)
      _ = 4 * ((k + 2 : ℕ) : ℝ) := by
          dsimp only [x₀]
          field_simp [hm_pos.ne']
          ring
  have ht2 : 2 * (N : ℝ) ^ 2 * x ^ 2 ≤ 8 * ((k + 2 : ℕ) : ℝ) ^ 2 := by
    have hNx : (N : ℝ) * x ≤ 2 * ((k + 2 : ℕ) : ℝ) := by
      calc (N : ℝ) * x ≤ (m : ℝ) * x₀ :=
            mul_le_mul hN_le_m hx.2 hx_cc.1 hm_pos.le
        _ = 2 * ((k + 2 : ℕ) : ℝ) := by
            dsimp only [x₀]
            field_simp [hm_pos.ne']
    calc 2 * (N : ℝ) ^ 2 * x ^ 2 = 2 * ((N : ℝ) * x) ^ 2 := by ring
      _ ≤ 2 * (2 * ((k + 2 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg N) hx_cc.1)
            hNx 2) zero_le_two
      _ = 8 * ((k + 2 : ℕ) : ℝ) ^ 2 := by ring
  exact hsum_le.trans (add_le_add ht1 ht2)

private lemma boundary_tail_sum_le {k m : ℕ} (hm : 8 * (k + 2) < m) {C₀ C₁ : ℝ}
    (hC₀_pos : 0 < C₀) (hC₁_pos : 0 < C₁)
    (hmono_k : ∀ {f : ℝ → ℝ}, InDitzianTotikSobolev 0 1 (k + 2) f →
      InDitzianTotikSobolev 0 1 k f ∧
        ditzianTotikSobolevNorm 0 1 k f ≤ C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) f)
    (hsucc_k : ∀ {f : ℝ → ℝ}, InDitzianTotikSobolev 0 1 (k + 2) f → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x| ≤
        C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f)
    {f : ℝ → ℝ} (hf : InDitzianTotikSobolev 0 1 (k + 2) f)
    (hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1)) (hf_cont : ContinuousOn f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ))) :
    let γ : ℝ := ((fwdDiff 1)^[k] (fun s : ℝ ↦ s ^ (k + 1))) 0 / ((k + 1).factorial : ℝ)
    let S_tail : Finset ℕ :=
      (Finset.Icc 1 (m - k)).filter (fun j : ℕ ↦ m < 2 * (j + k))
    ditzianTotikWeight 0 1 x ^ k *
        ∑ j ∈ S_tail,
          |(m : ℝ) ^ k *
              ((fwdDiff (1 / (m : ℝ)))^[k]
                (jetTaylorRemainder (k + 1) f (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ))))
              ((j : ℝ) / (m : ℝ))| *
            (bernsteinPolynomial ℝ (m - k) j).eval x ≤
      (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) *
          (2 * ((k + 1).factorial : ℝ) / ((5 / 8 : ℝ) * (1 / 8 : ℝ) ^ 2) ^ (k + 1) *
            (2 : ℝ) ^ (k + 1))) /
        (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  intro γ S_tail
  let N : ℕ := m - k
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hm_le_2N : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show m ≤ 2 * N by omega)
  let x₀ : ℝ := 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_half : x₀ ≤ 1 / 2 := by
    dsimp only [x₀]
    rw [div_le_iff₀ hm_pos]
    have h8 : 8 * ((k + 2 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hx₀_oo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀_pos, lt_of_le_of_lt hx₀_half (by norm_num)⟩
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, le_trans hx.2 (le_trans hx₀_half (by norm_num))⟩
  have hwx_nn : 0 ≤ ditzianTotikWeight 0 1 x := ditzianTotikWeight_nonneg 0 1 x
  have hwx_le1 : ditzianTotikWeight 0 1 x ^ k ≤ 1 :=
    pow_le_one₀ hwx_nn (by linarith [ditzianTotikWeight_le_half_length hx_cc])
  have hwx_le_x₀ : ditzianTotikWeight 0 1 x ^ k ≤ ditzianTotikWeight 0 1 x₀ ^ k :=
    pow_le_pow_left₀ hwx_nn (ditzianTotikWeight_mono_on_left hx.1.le hx.2 hx₀_half) k
  have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f
  have hsup_le : intervalSupNorm 0 1 f ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [ditzianTotikSeminorm_nonneg 0 1 (k + 2) f]
  have hfk_x₀ : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k f x₀| ≤
      C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    obtain ⟨hfk_in, hfk_norm⟩ := hmono_k hf
    have hs_le : ditzianTotikSeminorm 0 1 k f ≤ ditzianTotikSobolevNorm 0 1 k f := by
      rw [ditzianTotikSobolevNorm_def]
      linarith [intervalSupNorm_nonneg 0 1 f]
    exact (mul_le_mul_of_nonneg_right hwx_le_x₀ (abs_nonneg _)).trans
      (((pow_weight_mul_abs_iteratedDeriv_le_seminorm hfk_in hf_cd hx₀_oo).trans hs_le).trans
        hfk_norm)
  have hfk1_x₀ : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x₀| ≤
      C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    (mul_le_mul_of_nonneg_right hwx_le_x₀ (abs_nonneg _)).trans (hsucc_k hf x₀ hx₀_oo)
  let R : ℝ → ℝ := jetTaylorRemainder (k + 1) f x₀
  have hcoef_bd : ∀ j ∈ S_tail,
      ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ))| ≤
      ((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) * (m : ℝ) ^ k *
        ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    intro j hj
    have hj_icc := (Finset.mem_filter.mp hj).1
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj_icc).2
    have hR_sub : R = fun t ↦ f t - jetTaylorPoly (k + 1) f x₀ t :=
      funext (jetTaylorRemainder_def (k + 1) f x₀)
    have hP_fwd := fwdDiff_iter_jetTaylorPoly hm1 k f x₀ ((j : ℝ) / (m : ℝ))
    have hfwd_R : (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ)) =
        (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ)) -
          (iteratedDeriv k f x₀ +
            iteratedDeriv (k + 1) f x₀ * (((j : ℝ) / (m : ℝ) - x₀) + γ / (m : ℝ))) := by
      rw [hR_sub, fwdDiff_iter_sub_apply, mul_sub, hP_fwd]
    have hfwd_fj : |((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ))| ≤
        (2 : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
      have hj_le_m : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hjN.trans (Nat.sub_le m k))
      have h1 := abs_fwdDiff_iter_le_two_pow_mul_sup (one_div_nonneg.mpr hm_pos.le) k
        ⟨div_nonneg (Nat.cast_nonneg j) hm_pos.le, (div_le_one hm_pos).mpr hj_le_m⟩ (by
          rw [mul_one_div, ← add_div, div_le_one hm_pos]
          exact_mod_cast (show j + k ≤ m by omega))
        fun t ht ↦ abs_le_intervalSupNorm hf_cont ht
      exact h1.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
    have hshift_abs : |((j : ℝ) / (m : ℝ) - x₀) + γ / (m : ℝ)| ≤ 1 + |γ| := by
      have hj_le_m : (j : ℝ) / (m : ℝ) ≤ 1 :=
        (div_le_one hm_pos).mpr (Nat.cast_le.mpr (hjN.trans (Nat.sub_le m k)))
      have h1 : |(j : ℝ) / (m : ℝ) - x₀| ≤ 1 :=
        abs_le.mpr ⟨by linarith [div_nonneg (Nat.cast_nonneg j) hm_pos.le, hx₀_oo.2],
          by linarith [hx₀_pos]⟩
      have h2 : |γ / (m : ℝ)| ≤ |γ| := by
        rw [abs_div, abs_of_pos hm_pos]
        exact div_le_self (abs_nonneg γ) (Nat.one_le_cast.mpr hm1)
      linarith [abs_add_le ((j : ℝ) / (m : ℝ) - x₀) (γ / (m : ℝ))]
    have hm_pow1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.mpr hm1)
    rw [hfwd_R]
    have htri := (abs_sub ((m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ)))
      (iteratedDeriv k f x₀ +
        iteratedDeriv (k + 1) f x₀ * (((j : ℝ) / (m : ℝ) - x₀) + γ / (m : ℝ)))).trans
      (add_le_add le_rfl (abs_add_le _ _))
    rw [abs_mul, abs_of_pos (pow_pos hm_pos k), abs_mul] at htri
    have hpart1 : ditzianTotikWeight 0 1 x ^ k *
          ((m : ℝ) ^ k * |((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ))|) ≤
        (2 : ℝ) ^ k * (m : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
      (mul_le_mul hwx_le1 (mul_le_mul_of_nonneg_left hfwd_fj (pow_nonneg hm_pos.le k))
        (by positivity) zero_le_one).trans_eq (by ring)
    have hpart2 : ditzianTotikWeight 0 1 x ^ k *
          (|iteratedDeriv k f x₀| +
            |iteratedDeriv (k + 1) f x₀| * |((j : ℝ) / (m : ℝ) - x₀) + γ / (m : ℝ)|) ≤
        (C₀ + (1 + |γ|) * C₁) * (m : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
      have hp : ditzianTotikWeight 0 1 x ^ k *
            (|iteratedDeriv k f x₀| +
              |iteratedDeriv (k + 1) f x₀| * |((j : ℝ) / (m : ℝ) - x₀) + γ / (m : ℝ)|) ≤
          (C₀ + (1 + |γ|) * C₁) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
        rw [mul_add, ← mul_assoc]
        have hm2 := mul_le_mul hfk1_x₀ hshift_abs (abs_nonneg _)
          (mul_nonneg hC₁_pos.le hnorm_nn)
        linarith [show (C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f) * (1 + |γ|) =
          (1 + |γ|) * C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f by ring]
      refine hp.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hm_pow1
        (mul_nonneg (add_nonneg hC₀_pos.le
          (mul_nonneg (add_nonneg zero_le_one (abs_nonneg γ)) hC₁_pos.le)) hnorm_nn)
      linarith [show (C₀ + (1 + |γ|) * C₁) * ditzianTotikSobolevNorm 0 1 (k + 2) f * 1 =
          (C₀ + (1 + |γ|) * C₁) * ditzianTotikSobolevNorm 0 1 (k + 2) f by ring,
        show (C₀ + (1 + |γ|) * C₁) * ditzianTotikSobolevNorm 0 1 (k + 2) f * (m : ℝ) ^ k =
          (C₀ + (1 + |γ|) * C₁) * (m : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f by ring]
    have hcomb := mul_le_mul_of_nonneg_left htri (pow_nonneg hwx_nn k)
    rw [mul_add (ditzianTotikWeight 0 1 x ^ k)] at hcomb
    exact (hcomb.trans (add_le_add hpart1 hpart2)).trans_eq (by ring)
  have hS_sub : S_tail ⊆ Finset.range (N + 1) := by
    intro j hj
    have hjN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hjN)
  have htail_cond : ∀ j ∈ S_tail, (1 / 8 : ℝ) * (N : ℝ) ≤ |(j : ℝ) - (N : ℝ) * x| := by
    intro j hj
    have hj_gt : m < 2 * (j + k) := (Finset.mem_filter.mp hj).2
    have hj_real : (m : ℝ) < 2 * ((j : ℝ) + (k : ℝ)) := by exact_mod_cast hj_gt
    have h8 : 8 * (((k : ℝ) + 2)) < (m : ℝ) := by exact_mod_cast hm
    have hN_le_m : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m k)
    have hNx_le : (N : ℝ) * x ≤ 2 * ((k : ℝ) + 2) := by
      calc (N : ℝ) * x ≤ (m : ℝ) * x₀ := mul_le_mul hN_le_m hx.2 hx_cc.1 hm_pos.le
        _ = 2 * ((k : ℝ) + 2) := by
            dsimp only [x₀]
            push_cast
            field_simp [hm_pos.ne']
    have hdiff_ge : (1 / 8 : ℝ) * (N : ℝ) ≤ (j : ℝ) - (N : ℝ) * x := by linarith
    exact hdiff_ge.trans (le_abs_self _)
  have htail_sum := sum_bernsteinPolynomial_tail_le_pow_inv hN1 hS_sub (by norm_num) (by norm_num)
    (k + 1) hx_cc htail_cond
  have hmk_N_pow : (m : ℝ) ^ k / (N : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) / (m : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hN_pos (k + 1)) hm_pos]
    calc (m : ℝ) ^ k * (m : ℝ) = (m : ℝ) ^ (k + 1) := (pow_succ (m : ℝ) k).symm
      _ ≤ (2 * (N : ℝ)) ^ (k + 1) := pow_le_pow_left₀ hm_pos.le hm_le_2N (k + 1)
      _ = (2 : ℝ) ^ (k + 1) * (N : ℝ) ^ (k + 1) := mul_pow 2 (N : ℝ) (k + 1)
  rw [Finset.mul_sum]
  calc ∑ j ∈ S_tail,
          ditzianTotikWeight 0 1 x ^ k *
            (|(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ))| *
              (bernsteinPolynomial ℝ N j).eval x)
      ≤ ∑ j ∈ S_tail,
          (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) * (m : ℝ) ^ k *
            ditzianTotikSobolevNorm 0 1 (k + 2) f) *
            (bernsteinPolynomial ℝ N j).eval x := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hcoef_bd j hj)
          (Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)
    _ = (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) * (m : ℝ) ^ k *
          ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          ∑ j ∈ S_tail, (bernsteinPolynomial ℝ N j).eval x := (Finset.mul_sum _ _ _).symm
    _ ≤ (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) * (m : ℝ) ^ k *
          ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          (2 * ((k + 1).factorial : ℝ) / ((5 / 8 : ℝ) * (1 / 8 : ℝ) ^ 2) ^ (k + 1) /
            (N : ℝ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left htail_sum
          (mul_nonneg (mul_nonneg (add_nonneg (add_nonneg (by positivity) hC₀_pos.le)
            (mul_nonneg (by positivity) hC₁_pos.le)) (pow_nonneg hm_pos.le k)) hnorm_nn)
    _ = (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) *
          (2 * ((k + 1).factorial : ℝ) / ((5 / 8 : ℝ) * (1 / 8 : ℝ) ^ 2) ^ (k + 1)) *
          ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          ((m : ℝ) ^ k / (N : ℝ) ^ (k + 1)) := by ring
    _ ≤ (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) *
          (2 * ((k + 1).factorial : ℝ) / ((5 / 8 : ℝ) * (1 / 8 : ℝ) ^ 2) ^ (k + 1)) *
          ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          ((2 : ℝ) ^ (k + 1) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hmk_N_pow
          (mul_nonneg (mul_nonneg (add_nonneg (add_nonneg (by positivity) hC₀_pos.le)
            (mul_nonneg (by positivity) hC₁_pos.le)) (by positivity)) hnorm_nn)
    _ = (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) *
          (2 * ((k + 1).factorial : ℝ) / ((5 / 8 : ℝ) * (1 / 8 : ℝ) ^ 2) ^ (k + 1) *
            (2 : ℝ) ^ (k + 1))) /
          (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by ring

private lemma boundary_left_deriv_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 8 * (k + 2) < m → ∀ {f : ℝ → ℝ},
      InDitzianTotikSobolev 0 1 (k + 2) f →
      ∀ {x : ℝ}, x ∈ Set.Ioc (0 : ℝ) (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)) →
        ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k (bernsteinRemainder m f) x| ≤
          C / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  obtain ⟨C_jet, hC_jet_pos, hjet_bd⟩ :=
    pow_weight_mul_abs_iteratedDeriv_bernsteinRemainder_jetTaylorPoly_le k hk
  obtain ⟨C₀, hC₀_pos, hmono_k⟩ := inDitzianTotikSobolev_mono hk (by omega : k ≤ k + 2)
  obtain ⟨C₁, hC₁_pos, hsucc_k⟩ := pow_weight_mul_abs_iteratedDeriv_succ_le k hk
  let γ : ℝ := ((fwdDiff 1)^[k] (fun s : ℝ ↦ s ^ (k + 1))) 0 / ((k + 1).factorial : ℝ)
  let C_rk : ℝ := 8 * ((k + 2 : ℕ) : ℝ)
  let C_j0 : ℝ := (2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * (2 * ((k + 2 : ℕ) : ℝ)) ^ (k + 1)
  let C_near : ℝ := 4 * ((k + 2 : ℕ) : ℝ) * (1 + (4 * ((k + 2 : ℕ) : ℝ)) ^ k) +
    2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (4 * ((k + 2 : ℕ) : ℝ) + 8 * ((k + 2 : ℕ) : ℝ) ^ 2)
  let C_tail : ℝ := ((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) *
    (2 * ((k + 1).factorial : ℝ) / ((5 / 8 : ℝ) * (1 / 8 : ℝ) ^ 2) ^ (k + 1) *
      (2 : ℝ) ^ (k + 1))
  let C : ℝ := C_jet + C_rk + C_j0 + C_near + C_tail
  have hC_pos : 0 < C := by
    dsimp only [C, C_rk, C_j0, C_near, C_tail]
    positivity
  refine ⟨C, hC_pos, fun {m} hm {f} hf {x} hx ↦ ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let N : ℕ := m - k
  let x₀ : ℝ := 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_half : x₀ ≤ 1 / 2 := by
    dsimp only [x₀]
    rw [div_le_iff₀ hm_pos]
    have h8 : 8 * ((k + 2 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hx₀_oo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀_pos, lt_of_le_of_lt hx₀_half (by norm_num)⟩
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_lt hx.2 hx₀_oo.2⟩
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_oo
  have hwx_nn : 0 ≤ ditzianTotikWeight 0 1 x := ditzianTotikWeight_nonneg 0 1 x
  have hwx_le_x₀ : ditzianTotikWeight 0 1 x ≤ ditzianTotikWeight 0 1 x₀ :=
    ditzianTotikWeight_mono_on_left hx.1.le hx.2 hx₀_half
  have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f
  obtain ⟨hf_cd, hf_cont⟩ := contDiffOn_and_continuousOn_of_sobolev_add_two hf
  let P : ℝ → ℝ := jetTaylorPoly (k + 1) f x₀
  let R : ℝ → ℝ := jetTaylorRemainder (k + 1) f x₀
  have hrem_split : iteratedDeriv k (bernsteinRemainder m f) x =
      iteratedDeriv k (bernsteinRemainder m P) x +
        (iteratedDeriv k R x -
          iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m R) x) := by
    have hf_eq : bernsteinRemainder m f =
        fun t ↦ bernsteinRemainder m P t + bernsteinRemainder m R t := by
      ext t
      have hfg : f = fun u ↦ P u + R u := by
        ext u
        dsimp only [P, R]
        rw [jetTaylorRemainder_def]
        ring
      conv_lhs => rw [hfg]
      exact bernsteinRemainder_add m P R t
    have hremP_cd : ContDiff ℝ k (bernsteinRemainder m P) := by
      have heq : bernsteinRemainder m P =
          fun t ↦ P t - Polynomial.intervalBernsteinApprox 0 1 m P t :=
        funext (bernsteinRemainder_def m P)
      rw [heq]
      exact (contDiff_jetTaylorPoly (k + 1) f x₀).sub (contDiff_intervalBernsteinApprox_unit m P)
    have hremR_cd : ContDiffOn ℝ k (bernsteinRemainder m R) (Set.Ioo 0 1) := by
      have heq : bernsteinRemainder m R =
          fun t ↦ R t - Polynomial.intervalBernsteinApprox 0 1 m R t :=
        funext (bernsteinRemainder_def m R)
      rw [heq]
      exact (contDiffOn_jetTaylorRemainder (k + 1) hf_cd x₀).sub
        (contDiff_intervalBernsteinApprox_unit m R).contDiffOn
    have hadd_der : iteratedDeriv k (bernsteinRemainder m f) x =
        iteratedDeriv k (bernsteinRemainder m P) x +
          iteratedDeriv k (bernsteinRemainder m R) x := by
      rw [hf_eq, ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx_oo,
        ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx_oo,
        ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx_oo]
      exact iteratedDerivWithin_add (hf := hremP_cd.contDiffWithinAt)
        (hg := hremR_cd.contDiffWithinAt hx_oo) hx_oo isOpen_Ioo.uniqueDiffOn
    have hremR_der : iteratedDeriv k (bernsteinRemainder m R) x =
        iteratedDeriv k R x -
          iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m R) x := by
      have heq : bernsteinRemainder m R =
          fun t ↦ R t - Polynomial.intervalBernsteinApprox 0 1 m R t :=
        funext (bernsteinRemainder_def m R)
      rw [heq, iteratedDeriv_sub_on_Ioo (contDiffOn_jetTaylorRemainder (k + 1) hf_cd x₀)
        (contDiff_intervalBernsteinApprox_unit m R) hx_oo]
    rw [hadd_der, hremR_der]
  have hP_part : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k (bernsteinRemainder m P) x| ≤
      C_jet / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    hjet_bd (by omega) hf hx₀_oo hx_cc hwx_le_x₀
  have hRk_part : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k R x| ≤
      C_rk / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    boundary_rem_deriv_le hm hf hx
  let S_near : Finset ℕ := (Finset.Icc 1 N).filter (fun j : ℕ ↦ 2 * (j + k) ≤ m)
  let S_tail : Finset ℕ := (Finset.Icc 1 N).filter (fun j : ℕ ↦ m < 2 * (j + k))
  have hnear_part : ditzianTotikWeight 0 1 x ^ k *
        ∑ j ∈ S_near,
          |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ))| *
            (bernsteinPolynomial ℝ N j).eval x ≤
      C_near / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    rw [Finset.mul_sum]
    have hS_sub : S_near ⊆ Finset.range (N + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2)
    have hsum1 : ∑ j ∈ S_near, (bernsteinPolynomial ℝ N j).eval x ≤ 1 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ ↦
        Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2).trans_eq ?_
      rw [← bernsteinCentralMoment_zero N x, bernsteinCentralMoment_def]
      simp
    have hsum_j2 : ∑ j ∈ S_near, (j : ℝ) ^ 2 * (bernsteinPolynomial ℝ N j).eval x ≤
        4 * ((k + 2 : ℕ) : ℝ) + 8 * ((k + 2 : ℕ) : ℝ) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ ↦
        mul_nonneg (sq_nonneg _) (Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)).trans
        (sum_sq_index_mul_bernsteinPolynomial_le hm hx)
    have hstep_sum := Finset.sum_le_sum fun j (hj : j ∈ S_near) ↦
      mul_le_mul_of_nonneg_right
        (boundary_near_node_le hm (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          (Finset.mem_filter.mp hj).2 hf hf_cd hx)
        (Polynomial.bernsteinPolynomial_eval_nonneg (n := N) (k := j) hx_cc.1 hx_cc.2)
    have hrew_lhs : ∑ j ∈ S_near,
          ditzianTotikWeight 0 1 x ^ k *
            (|(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ))| *
              (bernsteinPolynomial ℝ N j).eval x) =
        ∑ j ∈ S_near,
          (ditzianTotikWeight 0 1 x ^ k *
            |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ))|) *
            (bernsteinPolynomial ℝ N j).eval x :=
      Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
    have hrew_rhs : ∑ j ∈ S_near,
          (ditzianTotikSobolevNorm 0 1 (k + 2) f / (m : ℝ) *
            (4 * ((k + 2 : ℕ) : ℝ) * (1 + (4 * ((k + 2 : ℕ) : ℝ)) ^ k) +
              2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (j : ℝ) ^ 2)) *
            (bernsteinPolynomial ℝ N j).eval x =
        (ditzianTotikSobolevNorm 0 1 (k + 2) f / (m : ℝ)) *
          ((4 * ((k + 2 : ℕ) : ℝ) * (1 + (4 * ((k + 2 : ℕ) : ℝ)) ^ k)) *
              (∑ j ∈ S_near, (bernsteinPolynomial ℝ N j).eval x) +
            (2 * ((k + 1 : ℕ) : ℝ) ^ 2) *
              ∑ j ∈ S_near, (j : ℝ) ^ 2 * (bernsteinPolynomial ℝ N j).eval x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrew_lhs]
    refine (hstep_sum.trans_eq hrew_rhs).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_right (by positivity) hsum1)
        (mul_le_mul_of_nonneg_left hsum_j2 (by positivity)))
      (div_nonneg hnorm_nn hm_pos.le)).trans_eq ?_
    dsimp only [C_near]
    ring
  have htail_part : ditzianTotikWeight 0 1 x ^ k *
        ∑ j ∈ S_tail,
          |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ))| *
            (bernsteinPolynomial ℝ N j).eval x ≤
      C_tail / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    boundary_tail_sum_le hm hC₀_pos hC₁_pos hmono_k hsucc_k hf hf_cd hf_cont hx
  have hj0_part : ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) 0 *
          (bernsteinPolynomial ℝ N 0).eval x| ≤
      C_j0 / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    boundary_node_zero_le hk hm hf hx
  have hBR_bd : ditzianTotikWeight 0 1 x ^ k *
        |iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m R) x| ≤
      (C_j0 + C_near + C_tail) / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    have hBR_eq : iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m R) x =
        fallingFactorialRatio m k *
          ∑ j ∈ Finset.range (N + 1),
            (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ)) *
              (bernsteinPolynomial ℝ N j).eval x := by
      rw [iteratedDeriv_intervalBernsteinApprox_unit_of_le (by omega), fallingFactorialRatio_def]
      change (Nat.descFactorial m k : ℝ) *
          ∑ j ∈ Finset.range (N + 1),
            ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ)) *
              (bernsteinPolynomial ℝ N j).eval x = _
      have hmul : ∑ j ∈ Finset.range (N + 1),
            (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ)) *
              (bernsteinPolynomial ℝ N j).eval x =
          (m : ℝ) ^ k * ∑ j ∈ Finset.range (N + 1),
            ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ)) *
              (bernsteinPolynomial ℝ N j).eval x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hmul]
      field_simp [(pow_pos hm_pos k).ne']
    rw [hBR_eq, abs_mul, abs_of_nonneg (fallingFactorialRatio_nonneg m k)]
    let sumR : ℝ := ∑ j ∈ Finset.range (N + 1),
      (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ)) *
        (bernsteinPolynomial ℝ N j).eval x
    have hρ_le := mul_le_of_le_one_left (abs_nonneg sumR) (fallingFactorialRatio_le_one hm1 k)
    let term : ℕ → ℝ := fun j ↦
      |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ)) *
        (bernsteinPolynomial ℝ N j).eval x|
    have habs_sum : |∑ j ∈ Finset.range (N + 1),
          (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ)) *
            (bernsteinPolynomial ℝ N j).eval x| ≤
        ∑ j ∈ Finset.range (N + 1), term j := Finset.abs_sum_le_sum_abs _ _
    have hrange_split : ∑ j ∈ Finset.range (N + 1), term j =
        term 0 + (∑ j ∈ S_near, term j + ∑ j ∈ S_tail, term j) := by
      rw [Finset.sum_range_succ', add_comm _ (term 0)]
      congr 1
      have himg : ∑ i ∈ Finset.range N, term (i + 1) = ∑ j ∈ Finset.Icc 1 N, term j := by
        rw [← Finset.sum_image (f := term) (fun _ _ _ _ hab ↦ Nat.add_right_cancel hab)]
        congr 1
        ext j
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨i, hi, rfl⟩
          omega
        · intro ⟨hj1, hjN⟩
          exact ⟨j - 1, by omega, by omega⟩
      rw [himg]
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
        (fun j : ℕ ↦ 2 * (j + k) ≤ m) term
      have hnot : (Finset.Icc 1 N).filter (fun j : ℕ ↦ ¬ 2 * (j + k) ≤ m) = S_tail := by
        ext j
        simp only [S_tail, Finset.mem_filter, not_le]
      rw [hnot] at hpart
      exact hpart.symm
    have hterm_eq : ∀ j : ℕ, term j =
        |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] R) ((j : ℝ) / (m : ℝ))| *
          (bernsteinPolynomial ℝ N j).eval x := fun j ↦ by
      dsimp only [term]
      rw [abs_mul, abs_of_nonneg (Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)]
    have hj0_term : ditzianTotikWeight 0 1 x ^ k * term 0 ≤
        C_j0 / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
      dsimp only [term]
      simpa using hj0_part
    have hnear_term : ditzianTotikWeight 0 1 x ^ k * ∑ j ∈ S_near, term j ≤
        C_near / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
      rw [Finset.sum_congr rfl fun j _ ↦ hterm_eq j]
      exact hnear_part
    have htail_term : ditzianTotikWeight 0 1 x ^ k * ∑ j ∈ S_tail, term j ≤
        C_tail / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
      rw [Finset.sum_congr rfl fun j _ ↦ hterm_eq j]
      exact htail_part
    have hstep := mul_le_mul_of_nonneg_left (hρ_le.trans habs_sum) (pow_nonneg hwx_nn k)
    rw [hrange_split, mul_add, mul_add] at hstep
    exact (hstep.trans (add_le_add hj0_term (add_le_add hnear_term htail_term))).trans_eq
      (by ring)
  rw [hrem_split]
  have htri_top := mul_le_mul_of_nonneg_left
    ((abs_add_le (iteratedDeriv k (bernsteinRemainder m P) x)
      (iteratedDeriv k R x -
        iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m R) x)).trans
      (add_le_add le_rfl (abs_sub _ _)))
    (pow_nonneg hwx_nn k)
  rw [mul_add, mul_add] at htri_top
  exact (htri_top.trans (add_le_add hP_part (add_le_add hRk_part hBR_bd))).trans_eq (by
    dsimp only [C]
    ring)

/-! ### Global Weighted $k$-th Derivative Step and One-Step Sobolev Decay -/

private lemma pow_weight_mul_abs_iteratedDeriv_bernsteinRemainder_small_deg_le (k : ℕ)
    (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → m ≤ 8 * (k + 2) → ∀ {f : ℝ → ℝ},
      InDitzianTotikSobolev 0 1 (k + 2) f → ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
        ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k (bernsteinRemainder m f) x| ≤
          C / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  obtain ⟨C₀, hC₀_pos, hmono_k⟩ := inDitzianTotikSobolev_mono hk (by omega : k ≤ k + 2)
  let C : ℝ := 8 * ((k + 2 : ℕ) : ℝ) * (C₀ + (16 * ((k + 2 : ℕ) : ℝ)) ^ k)
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, fun {m} hm1 hm_le {f} hf {x} hx ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hwx_nn : 0 ≤ ditzianTotikWeight 0 1 x := ditzianTotikWeight_nonneg 0 1 x
  have hwx_le1 : ditzianTotikWeight 0 1 x ^ k ≤ 1 :=
    pow_le_one₀ hwx_nn (by linarith [ditzianTotikWeight_le_half_length hx_cc])
  have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f
  have hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1) := by
    have hf' := hf
    rw [inDitzianTotikSobolev_def] at hf'
    exact (hf'.2.2.1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Ioo 0 1)).of_le
      (Nat.cast_le.mpr (Nat.le_succ k))
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hf' := hf
    rw [inDitzianTotikSobolev_def] at hf'
    exact hf'.2.1
  have hder_eq : iteratedDeriv k (bernsteinRemainder m f) x =
      iteratedDeriv k f x - iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m f) x := by
    have heq : bernsteinRemainder m f =
        fun t ↦ f t - Polynomial.intervalBernsteinApprox 0 1 m f t :=
      funext (bernsteinRemainder_def m f)
    rw [heq, iteratedDeriv_sub_on_Ioo hf_cd (contDiff_intervalBernsteinApprox_unit m f) hx]
  have hfk_bd : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k f x| ≤
      C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    obtain ⟨hfk_in, hfk_norm⟩ := hmono_k hf
    have hs_le : ditzianTotikSeminorm 0 1 k f ≤ ditzianTotikSobolevNorm 0 1 k f := by
      rw [ditzianTotikSobolevNorm_def]
      linarith [intervalSupNorm_nonneg 0 1 f]
    exact ((pow_weight_mul_abs_iteratedDeriv_le_seminorm hfk_in hf_cd hx).trans hs_le).trans
      hfk_norm
  have hBf_bd : ditzianTotikWeight 0 1 x ^ k *
        |iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m f) x| ≤
      (16 * ((k + 2 : ℕ) : ℝ)) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    rcases lt_or_ge m k with hlt | hge
    · rw [iteratedDeriv_intervalBernsteinApprox_unit_of_gt hlt, abs_zero, mul_zero]
      positivity
    · have hsup_le : intervalSupNorm 0 1 f ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f := by
        rw [ditzianTotikSobolevNorm_def]
        linarith [ditzianTotikSeminorm_nonneg 0 1 (k + 2) f]
      have hdesc : (Nat.descFactorial m k : ℝ) ≤ (8 * ((k + 2 : ℕ) : ℝ)) ^ k := by
        have h1 : (Nat.descFactorial m k : ℝ) ≤ (m : ℝ) ^ k := by
          have hr := fallingFactorialRatio_le_one hm1 k
          rwa [fallingFactorialRatio_def, div_le_one (pow_pos hm_pos k)] at hr
        have hm8 : (m : ℝ) ≤ 8 * ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hm_le
        exact h1.trans (pow_le_pow_left₀ hm_pos.le hm8 k)
      have hsum_bd : |∑ j ∈ Finset.range (m - k + 1),
            ((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ)) *
              (bernsteinPolynomial ℝ (m - k) j).eval x| ≤
          (2 : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
        calc |∑ j ∈ Finset.range (m - k + 1),
                ((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ)) *
                  (bernsteinPolynomial ℝ (m - k) j).eval x|
            ≤ ∑ j ∈ Finset.range (m - k + 1),
                |((fwdDiff (1 / (m : ℝ)))^[k] f) ((j : ℝ) / (m : ℝ)) *
                  (bernsteinPolynomial ℝ (m - k) j).eval x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (m - k + 1),
                ((2 : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f) *
                  (bernsteinPolynomial ℝ (m - k) j).eval x := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjN : j ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hj_le_m : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hjN.trans (Nat.sub_le m k))
              rw [abs_mul,
                abs_of_nonneg (Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)]
              refine mul_le_mul_of_nonneg_right ?_
                (Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)
              exact (abs_fwdDiff_iter_le_two_pow_mul_sup (by positivity) k
                ⟨by positivity, (div_le_one hm_pos).mpr hj_le_m⟩ (by
                  rw [mul_one_div, ← add_div, div_le_one hm_pos]
                  exact_mod_cast (show j + k ≤ m by omega))
                fun t ht ↦ abs_le_intervalSupNorm hf_cont ht).trans
                (mul_le_mul_of_nonneg_left hsup_le (by positivity))
          _ = ((2 : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f) *
                ∑ j ∈ Finset.range (m - k + 1),
                  (bernsteinPolynomial ℝ (m - k) j).eval x := (Finset.mul_sum _ _ _).symm
          _ = (2 : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
              have hone : ∑ j ∈ Finset.range (m - k + 1),
                  (bernsteinPolynomial ℝ (m - k) j).eval x = 1 := by
                rw [← bernsteinCentralMoment_zero (m - k) x, bernsteinCentralMoment_def]
                simp
              rw [hone, mul_one]
      have habs_Bf : |iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m f) x| ≤
          (16 * ((k + 2 : ℕ) : ℝ)) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
        rw [iteratedDeriv_intervalBernsteinApprox_unit_of_le hge, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        refine (mul_le_mul hdesc hsum_bd (abs_nonneg _) (by positivity)).trans_eq ?_
        have h16 : (8 * ((k + 2 : ℕ) : ℝ)) ^ k * (2 : ℝ) ^ k =
            (16 * ((k + 2 : ℕ) : ℝ)) ^ k := by
          rw [← mul_pow]
          congr 1
          ring
        rw [← mul_assoc, h16]
      exact (mul_le_of_le_one_left (abs_nonneg _) hwx_le1).trans habs_Bf
  have h1_le_ratio : 1 ≤ 8 * ((k + 2 : ℕ) : ℝ) / (m : ℝ) :=
    (one_le_div hm_pos).mpr (by exact_mod_cast hm_le)
  rw [hder_eq]
  have hstep := mul_le_mul_of_nonneg_left
    (abs_sub (iteratedDeriv k f x)
      (iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m f) x))
    (pow_nonneg hwx_nn k)
  rw [mul_add] at hstep
  have hcomb : ditzianTotikWeight 0 1 x ^ k *
        |iteratedDeriv k f x -
          iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m f) x| ≤
      (C₀ + (16 * ((k + 2 : ℕ) : ℝ)) ^ k) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    (hstep.trans (add_le_add hfk_bd hBf_bd)).trans_eq (by ring)
  calc ditzianTotikWeight 0 1 x ^ k *
          |iteratedDeriv k f x -
            iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m f) x|
      ≤ 1 * ((C₀ + (16 * ((k + 2 : ℕ) : ℝ)) ^ k) * ditzianTotikSobolevNorm 0 1 (k + 2) f) := by
        rw [one_mul]
        exact hcomb
    _ ≤ (8 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)) *
          ((C₀ + (16 * ((k + 2 : ℕ) : ℝ)) ^ k) * ditzianTotikSobolevNorm 0 1 (k + 2) f) :=
        mul_le_mul_of_nonneg_right h1_le_ratio
          (mul_nonneg (add_nonneg hC₀_pos.le (by positivity)) hnorm_nn)
    _ = C / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
        dsimp only [C]
        ring

/-- One-step weighted Sobolev smoothness decay ($k \ge 1$): there exists $C_k > 0$ depending only
on $k$ such that for every $m \ge 1$ and every $f \in W_{k + 2}([0, 1])$, $(I - B_m) f$ belongs to
$W_k([0, 1])$ and satisfies $\|(I - B_m) f\|_{W_k([0, 1])} \le \frac{C_k}{m}
\|f\|_{W_{k + 2}([0, 1])}$. -/
theorem bernsteinRemainder_inDitzianTotikSobolev_step (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {f : ℝ → ℝ},
      InDitzianTotikSobolev 0 1 (k + 2) f →
        InDitzianTotikSobolev 0 1 k (bernsteinRemainder m f) ∧
          ditzianTotikSobolevNorm 0 1 k (bernsteinRemainder m f) ≤
            C / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  obtain ⟨C_bdry, hC_bdry_pos, hbdry⟩ := boundary_left_deriv_le k hk
  obtain ⟨C_int, hC_int_pos, hint⟩ :=
    pow_weight_mul_abs_iteratedDeriv_bernsteinRemainder_interior_le k hk
  obtain ⟨C_sm, hC_sm_pos, hsm⟩ :=
    pow_weight_mul_abs_iteratedDeriv_bernsteinRemainder_small_deg_le k hk
  obtain ⟨C₂, hC₂_pos, hmono₂⟩ := inDitzianTotikSobolev_mono (by norm_num : 1 ≤ 2)
    (by omega : 2 ≤ k + 2)
  let C_der : ℝ := C_bdry + C_int + C_sm
  let C : ℝ := C₂ + C_der
  have hC_der_pos : 0 < C_der := by
    dsimp only [C_der]
    positivity
  have hC_pos : 0 < C := add_pos hC₂_pos hC_der_pos
  refine ⟨C, hC_pos, fun {m} hm {f} hf ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f
  have hhalf_pt : ∀ {g : ℝ → ℝ}, InDitzianTotikSobolev 0 1 (k + 2) g →
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, y ≤ 1 / 2 →
        ditzianTotikWeight 0 1 y ^ k * |iteratedDeriv k (bernsteinRemainder m g) y| ≤
          C_der / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) g := by
    intro g hg y hy hy_half
    have hgnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) g :=
      ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) g
    rcases le_or_gt m (8 * (k + 2)) with hm_le | hm_gt
    · refine (hsm hm hm_le hg hy).trans ?_
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hm_pos.le) hgnorm_nn
      dsimp only [C_der]
      linarith
    · rcases le_or_gt y (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)) with hy_le | hy_gt
      · refine (hbdry hm_gt hg ⟨hy.1, hy_le⟩).trans ?_
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hm_pos.le) hgnorm_nn
        dsimp only [C_der]
        linarith
      · refine (hint hm_gt hg ⟨hy_gt.le, hy_half⟩).trans ?_
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hm_pos.le) hgnorm_nn
        dsimp only [C_der]
        linarith
  have hpt_all : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k (bernsteinRemainder m f) x| ≤
        C_der / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    intro x hx
    rcases le_or_gt x (1 / 2) with hx_half | hx_gt
    · exact hhalf_pt hf x hx hx_half
    · have h1x_oo : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1x_half : 1 - x ≤ 1 / 2 := by linarith
      have hsym := hhalf_pt hf.unit_one_sub (1 - x) h1x_oo h1x_half
      have hrem_rev : bernsteinRemainder m (fun t ↦ f (1 - t)) =
          fun t ↦ bernsteinRemainder m f (1 - t) :=
        funext (bernsteinRemainder_unit_one_sub hm f)
      rw [hrem_rev, iteratedDeriv_comp_one_sub, sub_sub_cancel,
        ditzianTotikWeight_unit_one_sub x, ditzianTotikSobolevNorm_unit_one_sub,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hsym
      exact hsym
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hf' := hf
    rw [inDitzianTotikSobolev_def] at hf'
    exact hf'.2.1
  have hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1) := by
    have hf' := hf
    rw [inDitzianTotikSobolev_def] at hf'
    exact (hf'.2.2.1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Ioo 0 1)).of_le
      (Nat.cast_le.mpr (Nat.le_succ k))
  have hrem_cd : ContDiffOn ℝ k (bernsteinRemainder m f) (Set.Ioo 0 1) := by
    have heq : bernsteinRemainder m f =
        fun t ↦ f t - Polynomial.intervalBernsteinApprox 0 1 m f t :=
      funext (bernsteinRemainder_def m f)
    rw [heq]
    exact hf_cd.sub (contDiff_intervalBernsteinApprox_unit m f).contDiffOn
  obtain ⟨hrem_in, hrem_semi⟩ := inDitzianTotikSobolev_of_pointwise_bound hk
    (mul_nonneg (div_nonneg hC_der_pos.le hm_pos.le) hnorm_nn)
    (continuousOn_bernsteinRemainder m hf_cont) hrem_cd hpt_all
  obtain ⟨hf2_in, hf2_norm⟩ := hmono₂ hf
  have hsup_bd : intervalSupNorm 0 1 (bernsteinRemainder m f) ≤
      C₂ / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    calc intervalSupNorm 0 1 (bernsteinRemainder m f)
        ≤ 1 / (Real.sqrt m) ^ 2 * ditzianTotikSobolevNorm 0 1 2 f :=
          intervalSupNorm_bernsteinRemainder_le_of_sobolev_two hm hf2_in
      _ = 1 / (m : ℝ) * ditzianTotikSobolevNorm 0 1 2 f := by
          rw [Real.sq_sqrt hm_pos.le]
      _ ≤ 1 / (m : ℝ) * (C₂ * ditzianTotikSobolevNorm 0 1 (k + 2) f) :=
          mul_le_mul_of_nonneg_left hf2_norm (by positivity)
      _ = C₂ / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by ring
  refine ⟨hrem_in, ?_⟩
  rw [ditzianTotikSobolevNorm_def]
  exact (add_le_add hsup_bd hrem_semi).trans_eq (by
    dsimp only [C]
    ring)

/-! ### Multi-Step Smoothness Decay and Final Gonska--Zhou Rate on $[0, 1]$ -/

/-- Multi-step weighted Sobolev smoothness decay ($s \ge 1, q \in \mathbb{N}$): there exists
$C_{s, q} > 0$ such that for all $m \ge 1$ and $f \in W_{s + 2q}([0, 1])$,
$\mathcal{E}_{m, q} f \in W_s([0, 1])$ and
$\|\mathcal{E}_{m, q} f\|_{W_s([0, 1])} \le \frac{C_{s, q}}{m^q} \|f\|_{W_{s + 2q}([0, 1])}$. -/
theorem iterate_bernsteinRemainder_inDitzianTotikSobolev (s q : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {f : ℝ → ℝ},
      InDitzianTotikSobolev 0 1 (s + 2 * q) f →
        InDitzianTotikSobolev 0 1 s (iteratedBernsteinRemainder m q f) ∧
          ditzianTotikSobolevNorm 0 1 s (iteratedBernsteinRemainder m q f) ≤
            C / (m : ℝ) ^ q * ditzianTotikSobolevNorm 0 1 (s + 2 * q) f := by
  induction q with
  | zero =>
      refine ⟨1, zero_lt_one, fun {m} _ {f} hf ↦ ?_⟩
      have heq : iteratedBernsteinRemainder m 0 f = f :=
        funext (iteratedBernsteinRemainder_zero m f)
      rw [heq]
      exact ⟨hf, by simp⟩
  | succ q ih =>
      obtain ⟨C_q, hC_q_pos, hq⟩ := ih
      obtain ⟨C_step, hC_step_pos, hstep⟩ :=
        bernsteinRemainder_inDitzianTotikSobolev_step (s + 2 * q) (by omega)
      refine ⟨C_q * C_step, mul_pos hC_q_pos hC_step_pos, fun {m} hm {f} hf ↦ ?_⟩
      have hf' : InDitzianTotikSobolev 0 1 ((s + 2 * q) + 2) f := by
        have hidx : s + 2 * (q + 1) = (s + 2 * q) + 2 := by omega
        rwa [← hidx]
      obtain ⟨hg_in, hg_norm⟩ := hstep hm hf'
      obtain ⟨hfin_in, hfin_norm⟩ := hq hm hg_in
      have hiter_eq : iteratedBernsteinRemainder m (q + 1) f =
          iteratedBernsteinRemainder m q (bernsteinRemainder m f) := by
        ext x
        rw [iteratedBernsteinRemainder_def, iteratedBernsteinRemainder_def,
          Function.iterate_succ_apply]
      rw [hiter_eq]
      refine ⟨hfin_in, ?_⟩
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      calc ditzianTotikSobolevNorm 0 1 s (iteratedBernsteinRemainder m q (bernsteinRemainder m f))
          ≤ C_q / (m : ℝ) ^ q * ditzianTotikSobolevNorm 0 1 (s + 2 * q) (bernsteinRemainder m f) :=
            hfin_norm
        _ ≤ C_q / (m : ℝ) ^ q *
              (C_step / (m : ℝ) * ditzianTotikSobolevNorm 0 1 ((s + 2 * q) + 2) f) :=
            mul_le_mul_of_nonneg_left hg_norm (by positivity)
        _ = (C_q * C_step) / (m : ℝ) ^ (q + 1) *
              ditzianTotikSobolevNorm 0 1 (s + 2 * (q + 1)) f := by
            have hidx : (s + 2 * q) + 2 = s + 2 * (q + 1) := by omega
            rw [hidx, pow_succ (m : ℝ) q]
            field_simp [hm_pos.ne', (pow_pos hm_pos q).ne']

/-- Uniform convergence rate of the $\ell$-fold Bernstein remainder on $W_r([0, 1])$ for
$\ell \ge 1$ and $1 \le r \le 2\ell$: there exists $C > 0$ depending only on $\ell$ and $r$ such
that $\|\mathcal{E}_{m, \ell} f\|_{C([0, 1])} \le \frac{C}{(\sqrt{m})^r} \|f\|_{W_r([0, 1])}$ for
all $m \ge 1$ and $f \in W_r([0, 1])$. -/
theorem intervalSupNorm_iteratedBernsteinRemainder_le (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (hrℓ : r ≤ 2 * ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {f : ℝ → ℝ}, InDitzianTotikSobolev 0 1 r f →
      intervalSupNorm 0 1 (iteratedBernsteinRemainder m ℓ f) ≤
        C / (Real.sqrt m) ^ r * ditzianTotikSobolevNorm 0 1 r f := by
  obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓ)
  clear hℓ
  let q : ℕ := (r - 1) / 2
  let r₀ : ℕ := r - 2 * q
  have hr₀_ge : 1 ≤ r₀ := by omega
  have hr₀_cases : r₀ = 1 ∨ r₀ = 2 := by omega
  have hr_eq : r = r₀ + 2 * q := by omega
  have hq_lt : q + 1 ≤ ℓ' + 1 := by omega
  let p : ℕ := ℓ' + 1 - (q + 1)
  have hℓ_eq : ℓ' + 1 = p + (1 + q) := by omega
  obtain ⟨C_q, hC_q_pos, hq_step⟩ := iterate_bernsteinRemainder_inDitzianTotikSobolev r₀ q hr₀_ge
  let C : ℝ := (2 : ℝ) ^ p * (4 * C_q)
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, fun {m} hm {f} hf ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hf' : InDitzianTotikSobolev 0 1 (r₀ + 2 * q) f := by rwa [← hr_eq]
  obtain ⟨hg_in, hg_norm⟩ := hq_step hm hf'
  let g : ℝ → ℝ := iteratedBernsteinRemainder m q f
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hg' := hg_in
    rw [inDitzianTotikSobolev_def] at hg'
    exact hg'.2.1
  have hiter_decomp : iteratedBernsteinRemainder m (ℓ' + 1) f =
      ((bernsteinRemainder m)^[p] (bernsteinRemainder m g)) := by
    ext x
    have h1q : iteratedBernsteinRemainder m (1 + q) f = bernsteinRemainder m g := by
      ext y
      rw [iteratedBernsteinRemainder_add m 1 q f y, iteratedBernsteinRemainder_one]
    rw [hℓ_eq, iteratedBernsteinRemainder_add m p (1 + q) f x, h1q,
      iteratedBernsteinRemainder_def]
  have hbase_bd : intervalSupNorm 0 1 (bernsteinRemainder m g) ≤
      4 / (Real.sqrt m) ^ r₀ * ditzianTotikSobolevNorm 0 1 r₀ g := by
    rcases hr₀_cases with hr1 | hr2
    · rw [hr1] at hg_in ⊢
      simpa [pow_one] using intervalSupNorm_bernsteinRemainder_le_of_sobolev_one hm hg_in
    · rw [hr2] at hg_in ⊢
      have h2 := intervalSupNorm_bernsteinRemainder_le_of_sobolev_two hm hg_in
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (ditzianTotikSobolevNorm_nonneg 0 1 2 g))
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hpow_sqrt : (Real.sqrt m) ^ r₀ * (m : ℝ) ^ q = (Real.sqrt m) ^ r := by
    rw [hr_eq, pow_add, pow_mul, Real.sq_sqrt hm_pos.le]
  rw [hiter_decomp]
  calc intervalSupNorm 0 1 ((bernsteinRemainder m)^[p] (bernsteinRemainder m g))
      ≤ (2 : ℝ) ^ p * intervalSupNorm 0 1 (bernsteinRemainder m g) :=
        intervalSupNorm_iterate_bernsteinRemainder_le m p
          (continuousOn_bernsteinRemainder m hg_cont)
    _ ≤ (2 : ℝ) ^ p * (4 / (Real.sqrt m) ^ r₀ * ditzianTotikSobolevNorm 0 1 r₀ g) :=
        mul_le_mul_of_nonneg_left hbase_bd (by positivity)
    _ ≤ (2 : ℝ) ^ p * (4 / (Real.sqrt m) ^ r₀ *
          (C_q / (m : ℝ) ^ q * ditzianTotikSobolevNorm 0 1 (r₀ + 2 * q) f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_norm (by positivity))
          (by positivity)
    _ = C / (Real.sqrt m) ^ r * ditzianTotikSobolevNorm 0 1 r f := by
        rw [← hpow_sqrt, ← hr_eq]
        dsimp only [C]
        field_simp [(pow_pos hsqrt_pos r₀).ne', (pow_pos hm_pos q).ne']

end Approximation
