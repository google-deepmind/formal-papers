module

public import PaperLib.Analysis.Approximation.IteratedBernstein.JetTaylor

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Taylor Jet Remainders and the Interior Smoothness Step

Taylor jet remainder wrapper $\mathcal{R}_n(f, z)(t) = f(t) - \mathcal{J}_n(f, z)(t)$ and the
interior weighted $k$-th derivative step for the single-step Bernstein remainder $(I - B_m) f$ on
$W_{k + 2}([0, 1])$ ($k \ge 1$):
- Taylor jet remainder `jetTaylorRemainder n f z`, its center-point vanishing and $C^r$ smoothness
  on $(0, 1)$, and its pointwise $k$-th derivative and left-interval bounds.
- Interior weighted $k$-th derivative estimate: for $k \ge 1$, $m > 8(k + 2)$,
  $f \in W_{k + 2}([0, 1])$, and $x \in [2(k + 2) / m, 1 / 2]$,
  $\varphi_{0, 1}(x)^k |((I - B_m) f)^{(k)}(x)| \le \frac{C_k}{m} \|f\|_{W_{k + 2}([0, 1])}$.

## Main declarations
- `Approximation.jetTaylorRemainder`, `Approximation.jetTaylorRemainder_zero`,
  `Approximation.jetTaylorRemainder_eval_self`, `Approximation.contDiffOn_jetTaylorRemainder`,
  `Approximation.abs_iteratedDeriv_jetTaylorRemainder_le`,
  `Approximation.abs_jetTaylorRemainder_le_on_Icc`.
- `Approximation.pow_weight_mul_abs_iteratedDeriv_bernsteinRemainder_interior_le`.

## References

* Luisa Fermo, Domenico Mezzanotte, Donatella Occorsio, *A product integration rule on
  equispaced nodes for highly oscillating integrals*, arXiv:2207.08881 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Set
open scoped Topology

namespace Approximation

/-! ### Taylor Jet Remainder Wrapper -/

/-- Order-$n$ Taylor jet remainder of $f$ centered at $z$:
$\mathcal{R}_n(f, z)(t) = f(t) - \mathcal{J}_n(f, z)(t)$. -/
noncomputable def jetTaylorRemainder (n : ℕ) (f : ℝ → ℝ) (z t : ℝ) : ℝ :=
  f t - jetTaylorPoly n f z t

/-- Definitional unfolding of `Approximation.jetTaylorRemainder`. -/
lemma jetTaylorRemainder_def (n : ℕ) (f : ℝ → ℝ) (z t : ℝ) :
    jetTaylorRemainder n f z t = f t - jetTaylorPoly n f z t := rfl

/-- Zeroth-order jet remainder reduces to $f(t) - f(z)$. -/
@[simp]
theorem jetTaylorRemainder_zero (f : ℝ → ℝ) (z t : ℝ) :
    jetTaylorRemainder 0 f z t = f t - f z := by
  simp [jetTaylorRemainder_def]

/-- Center-point vanishing $\mathcal{R}_n(f, z)(z) = 0$. -/
@[simp]
theorem jetTaylorRemainder_eval_self (n : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    jetTaylorRemainder n f z z = 0 := by
  simp [jetTaylorRemainder_def]

/-- Interior $C^r$ smoothness of `jetTaylorRemainder n f z` on $(0, 1)$. -/
theorem contDiffOn_jetTaylorRemainder {r : WithTop ℕ∞} (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Ioo 0 1)) (z : ℝ) :
    ContDiffOn ℝ r (jetTaylorRemainder n f z) (Set.Ioo 0 1) := by
  have heq : jetTaylorRemainder n f z = fun t ↦ f t - jetTaylorPoly n f z t :=
    funext (jetTaylorRemainder_def n f z)
  rw [heq]
  exact hf.sub (contDiff_jetTaylorPoly n f z).contDiffOn

/-- Pointwise $k$-th derivative bound on $(0, 1)$ for `jetTaylorRemainder (k + 1) f z` when
$f \in W_{k + 2}([0, 1])$. -/
theorem abs_iteratedDeriv_jetTaylorRemainder_le {k : ℕ} {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 (k + 2) f) {z y : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |iteratedDeriv k (jetTaylorRemainder (k + 1) f z) y| ≤
      ditzianTotikSeminorm 0 1 (k + 2) f * ((y - z) ^ 2 / (z * (1 - z))) *
        (1 / ditzianTotikWeight 0 1 z ^ k + 1 / ditzianTotikWeight 0 1 y ^ k) :=
  abs_iteratedDeriv_sub_jetTaylorPoly_le hf hz hy

/-- Left-interval bound on $[0, z]$ ($0 < z \le 1 / 2$) for `jetTaylorRemainder (k + 1) f z`. -/
theorem abs_jetTaylorRemainder_le_on_Icc {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 (k + 2) f) {z y : ℝ}
    (hz : z ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hy : y ∈ Set.Icc (0 : ℝ) z) :
    |jetTaylorRemainder (k + 1) f z y| ≤
      (4 : ℝ) ^ (k + 1) * ditzianTotikSeminorm 0 1 (k + 2) f * z ^ ((k : ℝ) / 2 + 1) :=
  abs_sub_jetTaylorPoly_le_on_Icc hk hf hz hy

/-! ### Exponential-Decay Helpers -/

private lemma rpow_half_nat_le_one_add_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    a ^ ((k : ℝ) / 2) ≤ 1 + a ^ k := by
  by_cases ha1 : a ≤ 1
  · have h1 : a ^ ((k : ℝ) / 2) ≤ 1 := Real.rpow_le_one ha ha1 (by positivity)
    linarith [pow_nonneg ha k]
  · push Not at ha1
    have hle : (k : ℝ) / 2 ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : a ^ ((k : ℝ) / 2) ≤ a ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1.le hle
    rw [Real.rpow_natCast] at h2
    linarith

private lemma mul_rpow_one_sub_pow_le {N k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((N : ℝ) * x) ^ ((k : ℝ) / 2) * (1 - x) ^ N ≤ 1 + (k.factorial : ℝ) := by
  let u : ℝ := (N : ℝ) * x
  have hu_nn : 0 ≤ u := mul_nonneg (Nat.cast_nonneg N) hx0
  have h1x_exp : (1 - x) ^ N ≤ Real.exp (-u) := by
    have hbase : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    calc (1 - x) ^ N ≤ (Real.exp (-x)) ^ N := pow_le_pow_left₀ (sub_nonneg.mpr hx1) hbase N
      _ = Real.exp (-u) := by
          rw [← Real.exp_natCast_mul]
          dsimp only [u]
          congr 1
          ring
  have huk_exp : u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) := by
    have hp := Real.pow_div_factorial_le_exp (x := u) hu_nn k
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos, mul_comm]
    exact (div_le_iff₀ hfac_pos).mp hp
  have he_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc u ^ ((k : ℝ) / 2) * (1 - x) ^ N
      ≤ (1 + u ^ k) * Real.exp (-u) :=
        mul_le_mul (rpow_half_nat_le_one_add_pow hu_nn k) h1x_exp
          (pow_nonneg (sub_nonneg.mpr hx1) N) (by positivity)
    _ = Real.exp (-u) + u ^ k * Real.exp (-u) := by ring
    _ ≤ 1 + (k.factorial : ℝ) := add_le_add he_le1 huk_exp

private lemma x_mul_rpow_one_sub_pow_le {N k : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    x * ((N : ℝ) * x) ^ ((k : ℝ) / 2) * (1 - x) ^ N ≤
      (1 + ((k + 1).factorial : ℝ)) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let u : ℝ := (N : ℝ) * x
  have hu_nn : 0 ≤ u := mul_nonneg (Nat.cast_nonneg N) hx0
  have h1x_exp : (1 - x) ^ N ≤ Real.exp (-u) := by
    have hbase : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    calc (1 - x) ^ N ≤ (Real.exp (-x)) ^ N := pow_le_pow_left₀ (sub_nonneg.mpr hx1) hbase N
      _ = Real.exp (-u) := by
          rw [← Real.exp_natCast_mul]
          dsimp only [u]
          congr 1
          ring
  have hu1_exp : u * Real.exp (-u) ≤ 1 := by
    have hp := Real.pow_div_factorial_le_exp (x := u) hu_nn 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hp
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
    exact hp
  have huk1_exp : u ^ (k + 1) * Real.exp (-u) ≤ ((k + 1).factorial : ℝ) := by
    have hp := Real.pow_div_factorial_le_exp (x := u) hu_nn (k + 1)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u), mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))).mp hp
  rw [le_div_iff₀ hN_pos]
  calc (x * u ^ ((k : ℝ) / 2) * (1 - x) ^ N) * (N : ℝ)
      = u * u ^ ((k : ℝ) / 2) * (1 - x) ^ N := by
        dsimp only [u]
        ring
    _ ≤ (u * (1 + u ^ k)) * Real.exp (-u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (rpow_half_nat_le_one_add_pow hu_nn k) hu_nn)
          h1x_exp (pow_nonneg (sub_nonneg.mpr hx1) N) (by positivity)
    _ = u * Real.exp (-u) + u ^ (k + 1) * Real.exp (-u) := by
        rw [pow_succ']
        ring
    _ ≤ 1 + ((k + 1).factorial : ℝ) := add_le_add hu1_exp huk1_exp

private lemma pow_mul_half_pow_le_inv {k m : ℕ} (hm : 8 * (k + 2) < m) :
    (m : ℝ) ^ k * (1 / 2 : ℝ) ^ (m - k) ≤ (4 ^ (k + 1) * (k + 1).factorial : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let N : ℕ := m - k
  have hN_ge : m ≤ 2 * N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hhalf_exp : (1 / 2 : ℝ) ^ N ≤ Real.exp (-(N : ℝ) / 2) := by
    have he_half : Real.exp (2⁻¹ : ℝ) ≤ 2 := by
      have hsq : (Real.exp (2⁻¹ : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      have he1 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      nlinarith [Real.exp_nonneg (2⁻¹ : ℝ)]
    have hbase : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) he_half
    calc (1 / 2 : ℝ) ^ N ≤ (Real.exp (-(1 / 2 : ℝ))) ^ N :=
          pow_le_pow_left₀ (by positivity) hbase N
      _ = Real.exp (-(N : ℝ) / 2) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
  have hexp_inv : Real.exp (-(N : ℝ) / 2) ≤
      ((k + 1).factorial : ℝ) / ((N : ℝ) / 2) ^ (k + 1) := by
    have hp := Real.pow_div_factorial_le_exp (x := (N : ℝ) / 2) (by positivity) (k + 1)
    rw [show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (pow_pos (by positivity) (k + 1))), inv_div]
    exact hp
  have hm_le_2N : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hN_ge
  have h24 : (2 : ℝ) ^ k * (2 : ℝ) ^ (k + 1) = 2 * (4 : ℝ) ^ k := by
    rw [pow_succ', ← mul_assoc, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc, ← mul_pow]
    norm_num
  calc (m : ℝ) ^ k * (1 / 2 : ℝ) ^ N
      ≤ (2 * (N : ℝ)) ^ k * (((k + 1).factorial : ℝ) / ((N : ℝ) / 2) ^ (k + 1)) :=
        mul_le_mul (pow_le_pow_left₀ hm_pos.le hm_le_2N k) (hhalf_exp.trans hexp_inv)
          (by positivity) (by positivity)
    _ = (4 ^ (k + 1) * (k + 1).factorial : ℝ) / (2 * (N : ℝ)) := by
        rw [mul_pow, div_pow, div_div_eq_mul_div, pow_succ (N : ℝ) k]
        have hN_pow_ne : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k hN_pos.ne'
        field_simp [hN_pos.ne', hN_pow_ne]
        rw [h24, pow_succ (4 : ℝ) k]
        ring
    _ ≤ (4 ^ (k + 1) * (k + 1).factorial : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hm_pos hm_le_2N

/-! ### Sub-Lemmas for the Interior Smoothness Step -/

private lemma sub_sq_le_two_mul_add_two_mul (a b : ℝ) :
    (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma interior_node_term_le {k m j : ℕ} (hm : 8 * (k + 2) < m) (hj1 : 1 ≤ j)
    (hjN : j + 1 ≤ m - k) {f : ℝ → ℝ} (hf : InDitzianTotikSobolev 0 1 (k + 2) f)
    (hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1)) {x : ℝ} (hx_oo : x ∈ Set.Ioo (0 : ℝ) 1) :
    ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k *
            ((fwdDiff (1 / (m : ℝ)))^[k] (jetTaylorRemainder (k + 1) f x)) ((j : ℝ) / (m : ℝ)) *
          (bernsteinPolynomial ℝ (m - k) j).eval x| ≤
      ditzianTotikSeminorm 0 1 (k + 2) f *
        (((16 * ((j : ℝ) / ((m - k : ℕ) : ℝ) - x) ^ 2 +
            (8 + 24 * (k : ℝ) ^ 2) / (m : ℝ) ^ 2) / (x * (1 - x))) *
            (bernsteinPolynomial ℝ (m - k) j).eval x +
          (2 * (k + 1) : ℝ) ^ (2 * k) *
            (((8 * (((j + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 +
                8 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) / (x * (1 - x))) *
                (bernsteinPolynomial ℝ (m + k) (j + k)).eval x)) := by
  let N : ℕ := m - k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_oo
  have hwx_nn : 0 ≤ ditzianTotikWeight 0 1 x := ditzianTotikWeight_nonneg 0 1 x
  have hsemi_nn : 0 ≤ ditzianTotikSeminorm 0 1 (k + 2) f :=
    ditzianTotikSeminorm_nonneg 0 1 (k + 2) f
  let g : ℝ → ℝ := jetTaylorRemainder (k + 1) f x
  have ha0 : (0 : ℝ) < (j : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr hj1) hm_pos
  have hak1 : (j : ℝ) / (m : ℝ) + (k : ℝ) * (1 / (m : ℝ)) < 1 := by
    rw [mul_one_div, ← add_div, div_lt_one hm_pos]
    exact_mod_cast (show j + k < m by omega)
  have hg_cd : ContDiffOn ℝ k g (Set.Ioo 0 1) := contDiffOn_jetTaylorRemainder (k + 1) hf_cd x
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_fwdDiff_iter_eq_iteratedDeriv k (one_div_pos.mpr hm_pos) ha0 hak1 hg_cd
  have hmk_cancel : (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) ((j : ℝ) / (m : ℝ)) =
      iteratedDeriv k g ξ := by
    rw [hξ_eq, one_div_pow]
    field_simp [(pow_pos hm_pos k).ne']
  have hξ_oo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha0 hξ_mem.1, lt_of_le_of_lt hξ_mem.2 hak1⟩
  have hpt_ξ := abs_iteratedDeriv_jetTaylorRemainder_le hf hx_oo hξ_oo
  let δ_m : ℝ := (k : ℝ) ^ 2 / (m : ℝ) ^ 2
  have hδ_nn : 0 ≤ δ_m := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hξ_sq : (ξ - x) ^ 2 ≤ 2 * ((j : ℝ) / (m : ℝ) - x) ^ 2 + 2 * δ_m := by
    have hd1 : 0 ≤ ξ - (j : ℝ) / (m : ℝ) := sub_nonneg.mpr hξ_mem.1
    have hd2 : ξ - (j : ℝ) / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) := by
      linarith [hξ_mem.2, show (k : ℝ) * (1 / (m : ℝ)) = (k : ℝ) / (m : ℝ) by ring]
    have hsq1 : (ξ - (j : ℝ) / (m : ℝ)) ^ 2 ≤ δ_m := by
      dsimp only [δ_m]
      rw [← div_pow]
      exact pow_le_pow_left₀ hd1 hd2 2
    have h1 := sub_sq_le_two_mul_add_two_mul (ξ - (j : ℝ) / (m : ℝ)) (-((j : ℝ) / (m : ℝ) - x))
    rw [sub_neg_eq_add, sub_add_sub_cancel, neg_sq] at h1
    linarith
  have hj_to_N : ((j : ℝ) / (m : ℝ) - x) ^ 2 ≤ 2 * ((j : ℝ) / (N : ℝ) - x) ^ 2 + 2 * δ_m := by
    have hdiff : (j : ℝ) / (m : ℝ) - x =
        ((N : ℝ) / (m : ℝ)) * ((j : ℝ) / (N : ℝ) - x) - ((k : ℝ) * x) / (m : ℝ) := by
      have hN_eq : (N : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega : k ≤ m)
      field_simp [hm_pos.ne', hN_pos.ne']
      rw [hN_eq]
      ring
    have hNm : 0 ≤ (N : ℝ) / (m : ℝ) ∧ (N : ℝ) / (m : ℝ) ≤ 1 :=
      ⟨by positivity, (div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.sub_le m k))⟩
    have hsq_Nm : (((N : ℝ) / (m : ℝ)) * ((j : ℝ) / (N : ℝ) - x)) ^ 2 ≤
        ((j : ℝ) / (N : ℝ) - x) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hNm.1 hNm.2)
    have hsq_kx : (((k : ℝ) * x) / (m : ℝ)) ^ 2 ≤ δ_m := by
      dsimp only [δ_m]
      rw [div_pow, mul_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hx_cc.1 hx_cc.2)
    have h1 := sub_sq_le_two_mul_add_two_mul
      (((N : ℝ) / (m : ℝ)) * ((j : ℝ) / (N : ℝ) - x)) (((k : ℝ) * x) / (m : ℝ))
    rw [hdiff]
    linarith
  have hj_to_mk : ((j : ℝ) / (m : ℝ) - x) ^ 2 ≤
      4 * (((j + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 + 2 * δ_m := by
    have hmk_pos : (0 : ℝ) < (m + k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hdiff : (j : ℝ) / (m : ℝ) - x =
        (((m + k : ℕ) : ℝ) / (m : ℝ)) * (((j + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) -
          ((k : ℝ) * (1 - x)) / (m : ℝ) := by
      push_cast
      field_simp [hm_pos.ne', hmk_pos.ne']
      ring
    have hsq2 : (((k : ℝ) * (1 - x)) / (m : ℝ)) ^ 2 ≤ δ_m := by
      dsimp only [δ_m]
      rw [div_pow, mul_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (sub_nonneg.mpr hx_cc.2) (by linarith [hx_cc.1]))
    have hmk_le32 : ((m + k : ℕ) : ℝ) / (m : ℝ) ≤ 5 / 4 := by
      rw [div_le_iff₀ hm_pos]
      have hm4k : 4 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 * k ≤ m by omega)
      push_cast
      linarith
    have hsq1' : ((((m + k : ℕ) : ℝ) / (m : ℝ)) *
        (((j + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x)) ^ 2 ≤
        2 * (((j + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 := by
      rw [mul_pow]
      have h2 : (((m + k : ℕ) : ℝ) / (m : ℝ)) ^ 2 ≤ 2 :=
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg (m + k)) hm_pos.le) hmk_le32 2).trans
          (by norm_num)
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h1 := sub_sq_le_two_mul_add_two_mul
      ((((m + k : ℕ) : ℝ) / (m : ℝ)) * (((j + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x))
      (((k : ℝ) * (1 - x)) / (m : ℝ))
    rw [hdiff]
    linarith
  have hξ_quad_ge : ((j : ℝ) * ((N - j : ℕ) : ℝ)) / (m : ℝ) ^ 2 ≤ ξ * (1 - ξ) := by
    have h1ξ : ((N - j : ℕ) : ℝ) / (m : ℝ) ≤ 1 - ξ := by
      have h2 : ξ ≤ ((j + k : ℕ) : ℝ) / (m : ℝ) := by
        have heq : (j : ℝ) / (m : ℝ) + (k : ℝ) * (1 / (m : ℝ)) =
            ((j + k : ℕ) : ℝ) / (m : ℝ) := by
          push_cast
          ring
        linarith [hξ_mem.2]
      have hsub : 1 - ((j + k : ℕ) : ℝ) / (m : ℝ) = ((N - j : ℕ) : ℝ) / (m : ℝ) := by
        have hN_sub : N - j = m - (j + k) := by omega
        rw [hN_sub, Nat.cast_sub (by omega : j + k ≤ m)]
        field_simp [hm_pos.ne']
      linarith
    calc ((j : ℝ) * ((N - j : ℕ) : ℝ)) / (m : ℝ) ^ 2
        = ((j : ℝ) / (m : ℝ)) * (((N - j : ℕ) : ℝ) / (m : ℝ)) := by ring
      _ ≤ ξ * (1 - ξ) := mul_le_mul hξ_mem.1 h1ξ (by positivity) hξ_oo.1.le
  have hwt_ratio : (ditzianTotikWeight 0 1 x / ditzianTotikWeight 0 1 ξ) ^ k ≤
      1 + ((m : ℝ) ^ 2 * (x * (1 - x)) / ((j : ℝ) * ((N - j : ℕ) : ℝ))) ^ k := by
    let a_rat : ℝ := (m : ℝ) ^ 2 * (x * (1 - x)) / ((j : ℝ) * ((N - j : ℕ) : ℝ))
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_nn : 0 ≤ a_rat := by
      dsimp only [a_rat]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hx_cc.1 (sub_nonneg.mpr hx_cc.2)))
        (mul_pos hj_pos hNj_pos).le
    have hbase : ditzianTotikWeight 0 1 x / ditzianTotikWeight 0 1 ξ ≤ Real.sqrt a_rat := by
      rw [ditzianTotikWeight_def, ditzianTotikWeight_def, sub_zero, sub_zero,
        ← Real.sqrt_div (mul_nonneg hx_cc.1 (sub_nonneg.mpr hx_cc.2))]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [a_rat]
      have h1 := div_le_div_of_nonneg_left (mul_nonneg hx_cc.1 (sub_nonneg.mpr hx_cc.2))
        (div_pos (mul_pos hj_pos hNj_pos) (pow_pos hm_pos 2)) hξ_quad_ge
      rwa [div_div_eq_mul_div, mul_comm (x * (1 - x))] at h1
    have hpow_sr : (Real.sqrt a_rat) ^ k = a_rat ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha_nn]
      congr 1
      ring
    calc (ditzianTotikWeight 0 1 x / ditzianTotikWeight 0 1 ξ) ^ k
        ≤ (Real.sqrt a_rat) ^ k :=
          pow_le_pow_left₀ (div_nonneg hwx_nn (ditzianTotikWeight_nonneg 0 1 ξ)) hbase k
      _ = a_rat ^ ((k : ℝ) / 2) := hpow_sr
      _ ≤ 1 + a_rat ^ k := rpow_half_nat_le_one_add_pow ha_nn k
  have hwx_ne : ditzianTotikWeight 0 1 x ^ k ≠ 0 :=
    pow_ne_zero k (ditzianTotikWeight_pos_of_mem_Ioo hx_oo).ne'
  have hprod_wt : ditzianTotikWeight 0 1 x ^ k *
        (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 ξ ^ k) =
      1 + (ditzianTotikWeight 0 1 x / ditzianTotikWeight 0 1 ξ) ^ k := by
    rw [mul_add, mul_one_div_cancel hwx_ne, div_pow, mul_one_div]
  have hstep1 : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k g ξ| ≤
      ditzianTotikSeminorm 0 1 (k + 2) f * ((ξ - x) ^ 2 / (x * (1 - x))) *
        (2 + ((m : ℝ) ^ 2 * (x * (1 - x)) / ((j : ℝ) * ((N - j : ℕ) : ℝ))) ^ k) := by
    have hm_wt := mul_le_mul_of_nonneg_left hpt_ξ (pow_nonneg hwx_nn k)
    have heq1 : ditzianTotikWeight 0 1 x ^ k *
          (ditzianTotikSeminorm 0 1 (k + 2) f * ((ξ - x) ^ 2 / (x * (1 - x))) *
            (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 ξ ^ k)) =
        ditzianTotikSeminorm 0 1 (k + 2) f * ((ξ - x) ^ 2 / (x * (1 - x))) *
          (ditzianTotikWeight 0 1 x ^ k *
            (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 ξ ^ k)) := by ring
    rw [heq1, hprod_wt] at hm_wt
    exact hm_wt.trans (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg hsemi_nn (div_nonneg (sq_nonneg _)
        (mul_nonneg hx_cc.1 (sub_nonneg.mpr hx_cc.2)))))
  have hξ_N_bd : 2 * (ξ - x) ^ 2 ≤
      16 * ((j : ℝ) / (N : ℝ) - x) ^ 2 + (8 + 24 * (k : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
    have h12 : 12 * δ_m ≤ (8 + 24 * (k : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
      dsimp only [δ_m]
      have hnum : 12 * (k : ℝ) ^ 2 ≤ 8 + 24 * (k : ℝ) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
      have hrew : 12 * ((k : ℝ) ^ 2 / (m : ℝ) ^ 2) = (12 * (k : ℝ) ^ 2) / (m : ℝ) ^ 2 := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    linarith [sq_nonneg ((j : ℝ) / (N : ℝ) - x)]
  have hξ_mk_bd : (ξ - x) ^ 2 ≤
      8 * (((j + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 + 8 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
    have h8 : 6 * δ_m ≤ 8 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      dsimp only [δ_m]
      have hnum : 6 * (k : ℝ) ^ 2 ≤ 8 * (k : ℝ) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
      have hrew : 6 * ((k : ℝ) ^ 2 / (m : ℝ) ^ 2) = (6 * (k : ℝ) ^ 2) / (m : ℝ) ^ 2 := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    linarith
  have hx_den_pos : 0 < x * (1 - x) := mul_pos hx_oo.1 (sub_pos.mpr hx_oo.2)
  have habsorb := pow_mul_bernsteinPolynomial_le_absorb (m := m) (k := k) (j := j)
    (by omega) hj1 hjN hx_cc
  have hb_nn : 0 ≤ (bernsteinPolynomial ℝ N j).eval x :=
    Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2
  rw [hmk_cancel, abs_mul, abs_of_nonneg hb_nn]
  calc ditzianTotikWeight 0 1 x ^ k * (|iteratedDeriv k g ξ| *
          (bernsteinPolynomial ℝ N j).eval x)
      = (ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k g ξ|) *
          (bernsteinPolynomial ℝ N j).eval x := by ring
    _ ≤ ditzianTotikSeminorm 0 1 (k + 2) f *
          (((2 * (ξ - x) ^ 2) / (x * (1 - x))) * (bernsteinPolynomial ℝ N j).eval x +
            ((ξ - x) ^ 2 / (x * (1 - x))) *
              (((m : ℝ) ^ 2 * (x * (1 - x)) / ((j : ℝ) * ((N - j : ℕ) : ℝ))) ^ k *
                (bernsteinPolynomial ℝ N j).eval x)) := by
        refine (mul_le_mul_of_nonneg_right hstep1 hb_nn).trans_eq ?_
        ring
    _ ≤ ditzianTotikSeminorm 0 1 (k + 2) f *
          (((16 * ((j : ℝ) / (N : ℝ) - x) ^ 2 +
              (8 + 24 * (k : ℝ) ^ 2) / (m : ℝ) ^ 2) / (x * (1 - x))) *
              (bernsteinPolynomial ℝ N j).eval x +
            (2 * (k + 1) : ℝ) ^ (2 * k) *
              (((8 * (((j + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 +
                  8 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) / (x * (1 - x))) *
                  (bernsteinPolynomial ℝ (m + k) (j + k)).eval x)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hsemi_nn
        · exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hξ_N_bd hx_den_pos.le) hb_nn
        · have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
          have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          refine (mul_le_mul (div_le_div_of_nonneg_right hξ_mk_bd hx_den_pos.le) habsorb
            (mul_nonneg (pow_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hx_den_pos.le)
              (mul_pos hj_pos hNj_pos).le) k) hb_nn)
            (by positivity)).trans_eq ?_
          ring

private lemma interior_nodes_sum_le {k m : ℕ} (hk : 1 ≤ k) (hm : 8 * (k + 2) < m) {f : ℝ → ℝ}
    (hf : InDitzianTotikSobolev 0 1 (k + 2) f) (hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)) (1 / 2)) :
    ditzianTotikWeight 0 1 x ^ k *
        |∑ i ∈ Finset.range (m - k - 1),
          (m : ℝ) ^ k *
              ((fwdDiff (1 / (m : ℝ)))^[k] (jetTaylorRemainder (k + 1) f x))
                (((i + 1 : ℕ) : ℝ) / (m : ℝ)) *
            (bernsteinPolynomial ℝ (m - k) (i + 1)).eval x| ≤
      ((24 + 24 * (k : ℝ) ^ 2) + (2 * (k + 1) : ℝ) ^ (2 * k) * (16 + 8 * (k : ℝ) ^ 2)) /
        (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  let N : ℕ := m - k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm_le_2N : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show m ≤ 2 * N by omega)
  have hx0_pos : 0 < 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hx0_pos hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_oo
  have hx_den_pos : 0 < x * (1 - x) := mul_pos hx_oo.1 (sub_pos.mpr hx_oo.2)
  have hwx_nn : 0 ≤ ditzianTotikWeight 0 1 x := ditzianTotikWeight_nonneg 0 1 x
  have hsemi_nn : 0 ≤ ditzianTotikSeminorm 0 1 (k + 2) f :=
    ditzianTotikSeminorm_nonneg 0 1 (k + 2) f
  have hsemi_le : ditzianTotikSeminorm 0 1 (k + 2) f ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [intervalSupNorm_nonneg 0 1 f]
  have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f
  have hx1x_ge : (1 : ℝ) / (m : ℝ) ≤ x * (1 - x) := by
    have h1x : (1 / 2 : ℝ) ≤ 1 - x := by linarith [hx.2]
    have hx_ge : (2 : ℝ) / (m : ℝ) ≤ x := by
      have hk2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      have h2 : (2 : ℝ) / (m : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hm_pos.le
      exact h2.trans hx.1
    calc (1 : ℝ) / (m : ℝ) = (2 / (m : ℝ)) * (1 / 2) := by ring
      _ ≤ x * (1 - x) := mul_le_mul hx_ge h1x (by norm_num) hx_cc.1
  have hm2x_inv : 1 / ((m : ℝ) ^ 2 * (x * (1 - x))) ≤ 1 / (m : ℝ) := by
    rw [one_div_le_one_div (mul_pos (pow_pos hm_pos 2) hx_den_pos) hm_pos]
    have hmul := mul_le_mul_of_nonneg_left hx1x_ge (pow_nonneg hm_pos.le 2)
    have hlhs : (m : ℝ) ^ 2 * (1 / (m : ℝ)) = (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  have hsum_N_sq : ∑ i ∈ Finset.range (N - 1),
        (((i + 1 : ℕ) : ℝ) / (N : ℝ) - x) ^ 2 * (bernsteinPolynomial ℝ N (i + 1)).eval x ≤
      x * (1 - x) / (N : ℝ) := by
    rw [← bernsteinCentralMoment_two (by omega : 1 ≤ N) x, bernsteinCentralMoment_def,
      ← Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) / (N : ℝ) - x) ^ 2 *
        (bernsteinPolynomial ℝ N j).eval x) (fun _ _ _ _ hab ↦ Nat.add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
      mul_nonneg (sq_nonneg _) (Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (show i + 1 < N + 1 by omega)
  have hsum_N_1 : ∑ i ∈ Finset.range (N - 1), (bernsteinPolynomial ℝ N (i + 1)).eval x ≤ 1 := by
    rw [← bernsteinCentralMoment_zero N x, bernsteinCentralMoment_def]
    simp only [pow_zero, one_mul]
    rw [← Finset.sum_image (f := fun j : ℕ ↦ (bernsteinPolynomial ℝ N j).eval x)
      (fun _ _ _ _ hab ↦ Nat.add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
      Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (show i + 1 < N + 1 by omega)
  have hsum_mk_sq : ∑ i ∈ Finset.range (N - 1),
        (((i + 1 + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 *
          (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x ≤
      x * (1 - x) / ((m + k : ℕ) : ℝ) := by
    rw [← bernsteinCentralMoment_two (by omega : 1 ≤ m + k) x, bernsteinCentralMoment_def,
      ← Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 *
        (bernsteinPolynomial ℝ (m + k) j).eval x)
        (fun _ _ _ _ hab ↦ Nat.add_right_cancel (Nat.add_right_cancel hab))]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
      mul_nonneg (sq_nonneg _) (Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (show i + 1 + k < m + k + 1 by omega)
  have hsum_mk_1 : ∑ i ∈ Finset.range (N - 1),
        (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x ≤ 1 := by
    rw [← bernsteinCentralMoment_zero (m + k) x, bernsteinCentralMoment_def]
    simp only [pow_zero, one_mul]
    rw [← Finset.sum_image (f := fun j : ℕ ↦ (bernsteinPolynomial ℝ (m + k) j).eval x)
      (fun _ _ _ _ hab ↦ Nat.add_right_cancel (Nat.add_right_cancel hab))]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
      Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (show i + 1 + k < m + k + 1 by omega)
  have h1N_le : 1 / (N : ℝ) ≤ 2 / (m : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hm_pos]
    linarith
  have h1mk_le : 1 / ((m + k : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr (Nat.le_add_right m k))
  have hmk_pos : (0 : ℝ) < (m + k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hpartA : ∑ i ∈ Finset.range (N - 1),
        ((16 * (((i + 1 : ℕ) : ℝ) / (N : ℝ) - x) ^ 2 +
          (8 + 24 * (k : ℝ) ^ 2) / (m : ℝ) ^ 2) / (x * (1 - x))) *
          (bernsteinPolynomial ℝ N (i + 1)).eval x ≤
      (40 + 24 * (k : ℝ) ^ 2) / (m : ℝ) := by
    have hexp : ∀ i : ℕ,
        ((16 * (((i + 1 : ℕ) : ℝ) / (N : ℝ) - x) ^ 2 +
          (8 + 24 * (k : ℝ) ^ 2) / (m : ℝ) ^ 2) / (x * (1 - x))) *
          (bernsteinPolynomial ℝ N (i + 1)).eval x =
        (16 / (x * (1 - x))) * ((((i + 1 : ℕ) : ℝ) / (N : ℝ) - x) ^ 2 *
            (bernsteinPolynomial ℝ N (i + 1)).eval x) +
          ((8 + 24 * (k : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 * (x * (1 - x))))) *
            (bernsteinPolynomial ℝ N (i + 1)).eval x := fun i ↦ by
      field_simp [hm_pos.ne', hx_den_pos.ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have ht1 : (16 / (x * (1 - x))) * ∑ i ∈ Finset.range (N - 1),
          (((i + 1 : ℕ) : ℝ) / (N : ℝ) - x) ^ 2 * (bernsteinPolynomial ℝ N (i + 1)).eval x ≤
        32 / (m : ℝ) := by
      calc (16 / (x * (1 - x))) * ∑ i ∈ Finset.range (N - 1),
            (((i + 1 : ℕ) : ℝ) / (N : ℝ) - x) ^ 2 * (bernsteinPolynomial ℝ N (i + 1)).eval x
          ≤ (16 / (x * (1 - x))) * (x * (1 - x) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_N_sq (by positivity)
        _ = 16 * (1 / (N : ℝ)) := by
            field_simp [hx_den_pos.ne', hN_pos.ne']
            exact div_self hx_den_pos.ne'
        _ ≤ 16 * (2 / (m : ℝ)) := mul_le_mul_of_nonneg_left h1N_le (by norm_num)
        _ = 32 / (m : ℝ) := by ring
    have ht2 : ((8 + 24 * (k : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 * (x * (1 - x))))) *
          ∑ i ∈ Finset.range (N - 1), (bernsteinPolynomial ℝ N (i + 1)).eval x ≤
        (8 + 24 * (k : ℝ) ^ 2) / (m : ℝ) := by
      calc ((8 + 24 * (k : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 * (x * (1 - x))))) *
            ∑ i ∈ Finset.range (N - 1), (bernsteinPolynomial ℝ N (i + 1)).eval x
          ≤ ((8 + 24 * (k : ℝ) ^ 2) * (1 / (m : ℝ))) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm2x_inv (by positivity)) hsum_N_1
              (Finset.sum_nonneg fun i _ ↦
                Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)
              (by positivity)
        _ = (8 + 24 * (k : ℝ) ^ 2) / (m : ℝ) := by ring
    linarith [show 32 / (m : ℝ) + (8 + 24 * (k : ℝ) ^ 2) / (m : ℝ) =
      (40 + 24 * (k : ℝ) ^ 2) / (m : ℝ) by ring]
  have hpartB : ∑ i ∈ Finset.range (N - 1),
        ((8 * (((i + 1 + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 +
          8 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) / (x * (1 - x))) *
          (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x ≤
      (8 + 8 * (k : ℝ) ^ 2) / (m : ℝ) := by
    have hexp : ∀ i : ℕ,
        ((8 * (((i + 1 + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 +
          8 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) / (x * (1 - x))) *
          (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x =
        (8 / (x * (1 - x))) * ((((i + 1 + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 *
            (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x) +
          ((8 * (k : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 * (x * (1 - x))))) *
            (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x := fun i ↦ by
      field_simp [hm_pos.ne', hx_den_pos.ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have ht1 : (8 / (x * (1 - x))) * ∑ i ∈ Finset.range (N - 1),
          (((i + 1 + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 *
            (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x ≤
        8 / (m : ℝ) := by
      calc (8 / (x * (1 - x))) * ∑ i ∈ Finset.range (N - 1),
            (((i + 1 + k : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - x) ^ 2 *
              (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x
          ≤ (8 / (x * (1 - x))) * (x * (1 - x) / ((m + k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_mk_sq (by positivity)
        _ = 8 * (1 / ((m + k : ℕ) : ℝ)) := by
            field_simp [hx_den_pos.ne', hmk_pos.ne']
            exact div_self hx_den_pos.ne'
        _ ≤ 8 * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left h1mk_le (by norm_num)
        _ = 8 / (m : ℝ) := by ring
    have ht2 : ((8 * (k : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 * (x * (1 - x))))) *
          ∑ i ∈ Finset.range (N - 1),
            (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x ≤
        (8 * (k : ℝ) ^ 2) / (m : ℝ) := by
      calc ((8 * (k : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 * (x * (1 - x))))) *
            ∑ i ∈ Finset.range (N - 1),
              (bernsteinPolynomial ℝ (m + k) (i + 1 + k)).eval x
          ≤ ((8 * (k : ℝ) ^ 2) * (1 / (m : ℝ))) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm2x_inv (by positivity)) hsum_mk_1
              (Finset.sum_nonneg fun i _ ↦
                Polynomial.bernsteinPolynomial_eval_nonneg hx_cc.1 hx_cc.2)
              (by positivity)
        _ = (8 * (k : ℝ) ^ 2) / (m : ℝ) := by ring
    linarith [show 8 / (m : ℝ) + (8 * (k : ℝ) ^ 2) / (m : ℝ) =
      (8 + 8 * (k : ℝ) ^ 2) / (m : ℝ) by ring]
  calc ditzianTotikWeight 0 1 x ^ k *
          |∑ i ∈ Finset.range (N - 1),
            (m : ℝ) ^ k *
                ((fwdDiff (1 / (m : ℝ)))^[k] (jetTaylorRemainder (k + 1) f x))
                  (((i + 1 : ℕ) : ℝ) / (m : ℝ)) *
              (bernsteinPolynomial ℝ N (i + 1)).eval x|
      ≤ ∑ i ∈ Finset.range (N - 1),
          ditzianTotikWeight 0 1 x ^ k *
            |(m : ℝ) ^ k *
                ((fwdDiff (1 / (m : ℝ)))^[k] (jetTaylorRemainder (k + 1) f x))
                  (((i + 1 : ℕ) : ℝ) / (m : ℝ)) *
              (bernsteinPolynomial ℝ N (i + 1)).eval x| := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hwx_nn k)
    _ ≤ ditzianTotikSeminorm 0 1 (k + 2) f *
          ((40 + 24 * (k : ℝ) ^ 2) / (m : ℝ) +
            (2 * (k + 1) : ℝ) ^ (2 * k) * ((8 + 8 * (k : ℝ) ^ 2) / (m : ℝ))) := by
        have hsum_step := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (N - 1)) ↦
          interior_node_term_le hm (Nat.succ_pos i)
            (by
              have hi' := Finset.mem_range.mp hi
              omega) hf hf_cd hx_oo
        refine hsum_step.trans ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (add_le_add hpartA ?_) hsemi_nn
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hpartB (by positivity)
    _ ≤ ((24 + 24 * (k : ℝ) ^ 2) + (2 * (k + 1) : ℝ) ^ (2 * k) * (16 + 8 * (k : ℝ) ^ 2)) /
          (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
        have hnum : (40 + 24 * (k : ℝ) ^ 2) +
              (2 * (k + 1) : ℝ) ^ (2 * k) * (8 + 8 * (k : ℝ) ^ 2) ≤
            (24 + 24 * (k : ℝ) ^ 2) +
              (2 * (k + 1) : ℝ) ^ (2 * k) * (16 + 8 * (k : ℝ) ^ 2) := by
          have h2 : (2 : ℝ) ≤ (2 * (k + 1) : ℝ) ^ (2 * k) := by
            calc (2 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
              _ = (2 * ((k : ℝ) + 1)) ^ 1 := (pow_one _).symm
              _ ≤ (2 * ((k : ℝ) + 1)) ^ (2 * k) :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega)
          nlinarith [sq_nonneg (k : ℝ)]
        have hdiv : (40 + 24 * (k : ℝ) ^ 2) / (m : ℝ) +
              (2 * (k + 1) : ℝ) ^ (2 * k) * ((8 + 8 * (k : ℝ) ^ 2) / (m : ℝ)) ≤
            ((24 + 24 * (k : ℝ) ^ 2) +
              (2 * (k + 1) : ℝ) ^ (2 * k) * (16 + 8 * (k : ℝ) ^ 2)) / (m : ℝ) := by
          rw [← mul_div_assoc, ← add_div]
          exact div_le_div_of_nonneg_right hnum hm_pos.le
        exact (mul_le_mul hsemi_le hdiv (by positivity) hnorm_nn).trans_eq (mul_comm _ _)

private lemma interior_right_endpoint_le {k m : ℕ} (hm : 8 * (k + 2) < m) {C₀ C₁ : ℝ}
    (hC₀_pos : 0 < C₀) (hC₁_pos : 0 < C₁)
    (hmono_k : ∀ {f : ℝ → ℝ}, InDitzianTotikSobolev 0 1 (k + 2) f →
      InDitzianTotikSobolev 0 1 k f ∧
        ditzianTotikSobolevNorm 0 1 k f ≤ C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) f)
    (hsucc_k : ∀ {f : ℝ → ℝ}, InDitzianTotikSobolev 0 1 (k + 2) f → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x| ≤
        C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f)
    {f : ℝ → ℝ} (hf : InDitzianTotikSobolev 0 1 (k + 2) f)
    (hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1)) (hf_cont : ContinuousOn f (Set.Icc 0 1))
    {x : ℝ} (hx_oo : x ∈ Set.Ioo (0 : ℝ) 1) (hx_half : x ≤ 1 / 2) :
    let γ : ℝ := ((fwdDiff 1)^[k] (fun s : ℝ ↦ s ^ (k + 1))) 0 / ((k + 1).factorial : ℝ)
    ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k *
            ((fwdDiff (1 / (m : ℝ)))^[k] (jetTaylorRemainder (k + 1) f x))
              (((m - k : ℕ) : ℝ) / (m : ℝ)) *
          (bernsteinPolynomial ℝ (m - k) (m - k)).eval x| ≤
      (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) * ((4 ^ (k + 1) * (k + 1).factorial : ℝ))) /
        (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  intro γ
  let N : ℕ := m - k
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_oo
  have hwx_nn : 0 ≤ ditzianTotikWeight 0 1 x := ditzianTotikWeight_nonneg 0 1 x
  have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f
  have hsup_le : intervalSupNorm 0 1 f ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [ditzianTotikSeminorm_nonneg 0 1 (k + 2) f]
  rw [show (bernsteinPolynomial ℝ (m - k) (m - k)).eval x = x ^ N by
    simp [bernsteinPolynomial, N]]
  have hbN : x ^ N ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ hx_cc.1 hx_half N
  have hbN_nn : 0 ≤ x ^ N := pow_nonneg hx_cc.1 N
  have hp_exp := pow_mul_half_pow_le_inv hm
  have hhalf_inv : (1 / 2 : ℝ) ^ N ≤ (4 ^ (k + 1) * (k + 1).factorial : ℝ) / (m : ℝ) := by
    have hm_pow1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.mpr hm1)
    exact (le_mul_of_one_le_left (by positivity) hm_pow1).trans hp_exp
  have hfwd_gN : (m : ℝ) ^ k *
        ((fwdDiff (1 / (m : ℝ)))^[k] (jetTaylorRemainder (k + 1) f x)) ((N : ℝ) / (m : ℝ)) =
      (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] f) ((N : ℝ) / (m : ℝ)) -
        (iteratedDeriv k f x +
          iteratedDeriv (k + 1) f x * (((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ))) := by
    have hg_sub : jetTaylorRemainder (k + 1) f x = fun t ↦ f t - jetTaylorPoly (k + 1) f x t :=
      funext (jetTaylorRemainder_def (k + 1) f x)
    have hQ_fwd := fwdDiff_iter_jetTaylorPoly hm1 k f x ((N : ℝ) / (m : ℝ))
    dsimp only [γ] at hQ_fwd ⊢
    rw [hg_sub, fwdDiff_iter_sub_apply, mul_sub, hQ_fwd]
  have hfwd_fN : |((fwdDiff (1 / (m : ℝ)))^[k] f) ((N : ℝ) / (m : ℝ))| ≤
      (2 : ℝ) ^ k * intervalSupNorm 0 1 f := by
    refine abs_fwdDiff_iter_le_two_pow_mul_sup (by positivity) k
      ⟨by positivity, (div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.sub_le m k))⟩ ?_
      fun t ht ↦ abs_le_intervalSupNorm hf_cont ht
    rw [mul_one_div, ← add_div, div_le_one hm_pos]
    exact_mod_cast (show N + k ≤ m by omega)
  have hwt_le1 : ditzianTotikWeight 0 1 x ^ k ≤ 1 :=
    pow_le_one₀ hwx_nn (by linarith [ditzianTotikWeight_le_half_length hx_cc])
  have hfk_x : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k f x| ≤
      C₀ * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    obtain ⟨hfk_in, hfk_norm⟩ := hmono_k hf
    have hs_le : ditzianTotikSeminorm 0 1 k f ≤ ditzianTotikSobolevNorm 0 1 k f := by
      rw [ditzianTotikSobolevNorm_def]
      linarith [intervalSupNorm_nonneg 0 1 f]
    exact ((pow_weight_mul_abs_iteratedDeriv_le_seminorm hfk_in hf_cd hx_oo).trans hs_le).trans
      hfk_norm
  have hfk1_x : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x| ≤
      C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f := hsucc_k hf x hx_oo
  have hNx_abs : |((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)| ≤ 1 + |γ| := by
    have h1 : |(N : ℝ) / (m : ℝ) - x| ≤ 1 := by
      have hNm : (N : ℝ) / (m : ℝ) ≤ 1 :=
        (div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.sub_le m k))
      exact abs_le.mpr ⟨by linarith [hx_cc.2, div_nonneg (Nat.cast_nonneg N) hm_pos.le],
        by linarith [hx_cc.1]⟩
    have h2 : |γ / (m : ℝ)| ≤ |γ| := by
      rw [abs_div, abs_of_pos hm_pos]
      exact div_le_self (abs_nonneg γ) (Nat.one_le_cast.mpr hm1)
    linarith [abs_add_le ((N : ℝ) / (m : ℝ) - x) (γ / (m : ℝ))]
  rw [abs_mul, abs_of_nonneg hbN_nn, ← mul_assoc, hfwd_gN]
  let bN : ℝ := x ^ N
  change ditzianTotikWeight 0 1 x ^ k * _ * bN ≤ _
  have hbN' : bN ≤ (1 / 2 : ℝ) ^ N := hbN
  have hbN_nn' : 0 ≤ bN := hbN_nn
  clear hbN hbN_nn
  have htri : ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] f) ((N : ℝ) / (m : ℝ)) -
          (iteratedDeriv k f x +
            iteratedDeriv (k + 1) f x * (((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)))| * bN ≤
      ((2 : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          ((m : ℝ) ^ k * (1 / 2 : ℝ) ^ N) +
        ((C₀ + (1 + |γ|) * C₁) * ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          (1 / 2 : ℝ) ^ N := by
    have habs_s := abs_sub ((m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] f) ((N : ℝ) / (m : ℝ)))
      (iteratedDeriv k f x +
        iteratedDeriv (k + 1) f x * (((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)))
    have habs_2 := abs_add_le (iteratedDeriv k f x)
      (iteratedDeriv (k + 1) f x * (((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)))
    rw [abs_mul, abs_of_pos (pow_pos hm_pos k)] at habs_s
    rw [abs_mul] at habs_2
    have habs_all : |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] f) ((N : ℝ) / (m : ℝ)) -
          (iteratedDeriv k f x +
            iteratedDeriv (k + 1) f x * (((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)))| ≤
        (m : ℝ) ^ k * |((fwdDiff (1 / (m : ℝ)))^[k] f) ((N : ℝ) / (m : ℝ))| +
          (|iteratedDeriv k f x| +
            |iteratedDeriv (k + 1) f x| * |((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)|) := by
      linarith
    have ht1 : ditzianTotikWeight 0 1 x ^ k *
          ((m : ℝ) ^ k * |((fwdDiff (1 / (m : ℝ)))^[k] f) ((N : ℝ) / (m : ℝ))|) * bN ≤
        ((2 : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          ((m : ℝ) ^ k * (1 / 2 : ℝ) ^ N) := by
      have hf1 : |((fwdDiff (1 / (m : ℝ)))^[k] f) ((N : ℝ) / (m : ℝ))| ≤
          (2 : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
        hfwd_fN.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
      have hm_a := mul_le_mul hwt_le1 (mul_le_mul_of_nonneg_left hf1 (pow_nonneg hm_pos.le k))
        (by positivity) zero_le_one
      exact (mul_le_mul hm_a hbN' hbN_nn'
        (mul_nonneg zero_le_one (mul_nonneg (pow_nonneg hm_pos.le k)
          (mul_nonneg (by positivity) hnorm_nn)))).trans_eq (by ring)
    have ht2 : ditzianTotikWeight 0 1 x ^ k *
          (|iteratedDeriv k f x| +
            |iteratedDeriv (k + 1) f x| * |((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)|) * bN ≤
        ((C₀ + (1 + |γ|) * C₁) * ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          (1 / 2 : ℝ) ^ N := by
      have hcomb : ditzianTotikWeight 0 1 x ^ k *
            (|iteratedDeriv k f x| +
              |iteratedDeriv (k + 1) f x| * |((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)|) ≤
          (C₀ + (1 + |γ|) * C₁) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
        have hp2 : (ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x|) *
              |((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)| ≤
            (C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f) * (1 + |γ|) :=
          mul_le_mul hfk1_x hNx_abs (abs_nonneg _) (mul_nonneg hC₁_pos.le hnorm_nn)
        linarith [show ditzianTotikWeight 0 1 x ^ k *
            (|iteratedDeriv k f x| +
              |iteratedDeriv (k + 1) f x| * |((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)|) =
          ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k f x| +
            (ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x|) *
              |((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)| by ring]
      exact mul_le_mul hcomb hbN' hbN_nn'
        (mul_nonneg (add_nonneg hC₀_pos.le (mul_nonneg (by positivity) hC₁_pos.le)) hnorm_nn)
    have hstep_comb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs_all (pow_nonneg hwx_nn k)) hbN_nn'
    linarith
  calc ditzianTotikWeight 0 1 x ^ k *
          |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] f) ((N : ℝ) / (m : ℝ)) -
            (iteratedDeriv k f x +
              iteratedDeriv (k + 1) f x * (((N : ℝ) / (m : ℝ) - x) + γ / (m : ℝ)))| * bN
      ≤ ((2 : ℝ) ^ k * ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          ((4 ^ (k + 1) * (k + 1).factorial : ℝ) / (m : ℝ)) +
        ((C₀ + (1 + |γ|) * C₁) * ditzianTotikSobolevNorm 0 1 (k + 2) f) *
          ((4 ^ (k + 1) * (k + 1).factorial : ℝ) / (m : ℝ)) :=
        htri.trans (add_le_add
          (mul_le_mul_of_nonneg_left hp_exp (mul_nonneg (by positivity) hnorm_nn))
          (mul_le_mul_of_nonneg_left hhalf_inv
            (mul_nonneg (add_nonneg hC₀_pos.le (mul_nonneg (by positivity) hC₁_pos.le)) hnorm_nn)))
    _ = (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) * ((4 ^ (k + 1) * (k + 1).factorial : ℝ))) /
          (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by ring

private lemma interior_left_endpoint_le {k m : ℕ} (hk : 1 ≤ k) (hm : 8 * (k + 2) < m) {C₁ : ℝ}
    (hC₁_pos : 0 < C₁)
    (hsucc_k : ∀ {f : ℝ → ℝ}, InDitzianTotikSobolev 0 1 (k + 2) f → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x| ≤
        C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f)
    {f : ℝ → ℝ} (hf : InDitzianTotikSobolev 0 1 (k + 2) f)
    (hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)) (1 / 2)) :
    let γ : ℝ := ((fwdDiff 1)^[k] (fun s : ℝ ↦ s ^ (k + 1))) 0 / ((k + 1).factorial : ℝ)
    ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] (jetTaylorRemainder (k + 1) f x)) 0 *
          (bernsteinPolynomial ℝ (m - k) 0).eval x| ≤
      (8 + 4 * (4 : ℝ) ^ k * (1 + ((k + 1).factorial : ℝ)) +
          (|γ - (k : ℝ)| * C₁ * (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2 + |γ - (k : ℝ)| * C₁) +
          (2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * ((k : ℝ) ^ ((k : ℝ) / 2 + 1)) * (2 : ℝ) ^ k *
            (1 + (k.factorial : ℝ))) /
        (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  intro γ
  let N : ℕ := m - k
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm_le_2N : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show m ≤ 2 * N by omega)
  have hx0_pos : 0 < 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hx0_pos hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_oo
  have hwx_nn : 0 ≤ ditzianTotikWeight 0 1 x := ditzianTotikWeight_nonneg 0 1 x
  rw [abs_mul, show (bernsteinPolynomial ℝ (m - k) 0).eval x = (1 - x) ^ N by
    simp [bernsteinPolynomial, N], abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx_cc.2) N),
    ← mul_assoc]
  have hsemi_le : ditzianTotikSeminorm 0 1 (k + 2) f ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    rw [ditzianTotikSobolevNorm_def]
    linarith [intervalSupNorm_nonneg 0 1 f]
  have hnorm_nn : 0 ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    ditzianTotikSobolevNorm_nonneg 0 1 (k + 2) f
  let x₁ : ℝ := (k : ℝ) / (m : ℝ)
  have hx₁_pos : 0 < x₁ := div_pos hk_pos hm_pos
  have hx₁_lt_x : x₁ < x := by
    have hlt : (k : ℝ) / (m : ℝ) < 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ) := by
      refine div_lt_div_of_pos_right ?_ hm_pos
      push_cast
      linarith
    exact lt_of_lt_of_le hlt hx.1
  have hx₁_oo : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₁_pos, lt_trans hx₁_lt_x hx_oo.2⟩
  have hx₁_ioc : x₁ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hx₁_pos, hx₁_lt_x.le.trans hx.2⟩
  have hwx1_nn : 0 ≤ ditzianTotikWeight 0 1 x₁ := ditzianTotikWeight_nonneg 0 1 x₁
  let Q : ℝ → ℝ := jetTaylorPoly (k + 1) f x
  let g : ℝ → ℝ := jetTaylorRemainder (k + 1) f x
  let P₁ : ℝ → ℝ := jetTaylorPoly (k + 1) f x₁
  let h₁ : ℝ → ℝ := jetTaylorRemainder (k + 1) f x₁
  have hfwd_g0 : (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) 0 =
      (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] h₁) 0 +
        (iteratedDeriv k f x₁ - iteratedDeriv k f x -
          iteratedDeriv (k + 1) f x * (x₁ - x)) +
        iteratedDeriv (k + 1) f x₁ * ((γ - (k : ℝ)) / (m : ℝ)) -
        iteratedDeriv (k + 1) f x * ((γ - (k : ℝ)) / (m : ℝ)) := by
    have hg_decomp : g = fun t ↦ h₁ t + (P₁ t - Q t) := by
      ext t
      dsimp only [g, h₁, P₁, Q, jetTaylorRemainder]
      ring
    have hP1_fwd := fwdDiff_iter_jetTaylorPoly hm1 k f x₁ 0
    have hQ_fwd := fwdDiff_iter_jetTaylorPoly hm1 k f x 0
    dsimp only [P₁, Q, γ] at hP1_fwd hQ_fwd ⊢
    rw [hg_decomp, fwdDiff_iter_add_apply, fwdDiff_iter_sub_apply, mul_add, mul_sub,
      hP1_fwd, hQ_fwd]
    dsimp only [x₁]
    field_simp [hm_pos.ne']
    ring
  have hwt_x_pow : ditzianTotikWeight 0 1 x ^ k ≤ x ^ ((k : ℝ) / 2) := by
    have hw : ditzianTotikWeight 0 1 x ≤ Real.sqrt x := by
      rw [ditzianTotikWeight_def, sub_zero]
      exact Real.sqrt_le_sqrt (by nlinarith [hx_cc.1, hx_cc.2])
    calc ditzianTotikWeight 0 1 x ^ k ≤ (Real.sqrt x) ^ k :=
          pow_le_pow_left₀ hwx_nn hw k
      _ = x ^ ((k : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_cc.1]
          congr 1
          ring
  have hwt_x1_inv : 1 / ditzianTotikWeight 0 1 x₁ ^ k ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 2) := by
    have hw1 : Real.sqrt (1 / (2 * (m : ℝ))) ≤ ditzianTotikWeight 0 1 x₁ := by
      rw [ditzianTotikWeight_def, sub_zero]
      refine Real.sqrt_le_sqrt ?_
      have h1x1 : (1 / 2 : ℝ) ≤ 1 - x₁ := by linarith [hx₁_ioc.2]
      have hx1_ge : 1 / (m : ℝ) ≤ x₁ :=
        div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hk) hm_pos.le
      have hmul := mul_le_mul hx1_ge h1x1 (by norm_num) (le_of_lt hx₁_pos)
      linarith [show (1 / (m : ℝ)) * (1 / 2 : ℝ) = 1 / (2 * (m : ℝ)) by ring]
    have hp : 1 / ditzianTotikWeight 0 1 x₁ ^ k ≤ 1 / (Real.sqrt (1 / (2 * (m : ℝ)))) ^ k :=
      one_div_le_one_div_of_le (pow_pos (Real.sqrt_pos.mpr (by positivity)) k)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hw1 k)
    refine hp.trans_eq ?_
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_pow, one_pow, one_div_one_div,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hmx_to_Nx : (2 * (m : ℝ) * x) ^ ((k : ℝ) / 2) ≤
      (4 : ℝ) ^ k * ((N : ℝ) * x) ^ ((k : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hx_cc.1, Real.mul_rpow (Nat.cast_nonneg N) hx_cc.1,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_cc.1 _)
    have hle : 2 * (m : ℝ) ≤ 4 * (N : ℝ) := by linarith
    calc (2 * (m : ℝ)) ^ ((k : ℝ) / 2)
        ≤ (4 * (N : ℝ)) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = (4 : ℝ) ^ ((k : ℝ) / 2) * (N : ℝ) ^ ((k : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)
      _ ≤ (4 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          rw [← Real.rpow_natCast (4 : ℝ) k]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hL1 : ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] h₁) 0| * (1 - x) ^ N ≤
      ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * ((k : ℝ) ^ ((k : ℝ) / 2 + 1)) * (2 : ℝ) ^ k *
        (1 + (k.factorial : ℝ))) / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    have hh1_fwd : |((fwdDiff (1 / (m : ℝ)))^[k] h₁) 0| ≤
        (2 : ℝ) ^ k * ((4 : ℝ) ^ (k + 1) * ditzianTotikSeminorm 0 1 (k + 2) f *
          x₁ ^ ((k : ℝ) / 2 + 1)) := by
      rw [fwdDiff_iter_eq_sum_shift]
      calc |∑ i ∈ Finset.range (k + 1),
              ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • h₁ (0 + i • (1 / (m : ℝ)))|
          ≤ ∑ i ∈ Finset.range (k + 1),
              |((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) • h₁ (0 + i • (1 / (m : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ((4 : ℝ) ^ (k + 1) * ditzianTotikSeminorm 0 1 (k + 2) f *
                x₁ ^ ((k : ℝ) / 2 + 1)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : (i : ℝ) ≤ k :=
              Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
            have hmem : (0 : ℝ) + i • (1 / (m : ℝ)) ∈ Set.Icc 0 x₁ := by
              rw [zero_add, nsmul_eq_mul, mul_one_div]
              exact ⟨by positivity, div_le_div_of_nonneg_right hik hm_pos.le⟩
            rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
              Int.cast_natCast, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
              one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (abs_jetTaylorRemainder_le_on_Icc hk hf hx₁_ioc hmem)
              (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ k * ((4 : ℝ) ^ (k + 1) * ditzianTotikSeminorm 0 1 (k + 2) f *
              x₁ ^ ((k : ℝ) / 2 + 1)) := by
            rw [← Finset.sum_mul]
            have hch : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [hch]
    have hx1_pow : (m : ℝ) ^ k * x₁ ^ ((k : ℝ) / 2 + 1) =
        (k : ℝ) ^ ((k : ℝ) / 2 + 1) * (m : ℝ) ^ ((k : ℝ) / 2) / (m : ℝ) := by
      dsimp only [x₁]
      rw [Real.div_rpow (Nat.cast_nonneg k) hm_pos.le, ← Real.rpow_natCast (m : ℝ) k]
      have hm_eq : (m : ℝ) ^ (k : ℝ) / (m : ℝ) ^ ((k : ℝ) / 2 + 1) =
          (m : ℝ) ^ ((k : ℝ) / 2) / (m : ℝ) := by
        rw [div_eq_div_iff (Real.rpow_pos_of_pos hm_pos _).ne' hm_pos.ne',
          ← Real.rpow_add_one hm_pos.ne', ← Real.rpow_add hm_pos]
        congr 1
        ring
      calc (m : ℝ) ^ (k : ℝ) * ((k : ℝ) ^ ((k : ℝ) / 2 + 1) / (m : ℝ) ^ ((k : ℝ) / 2 + 1))
          = (k : ℝ) ^ ((k : ℝ) / 2 + 1) *
              ((m : ℝ) ^ (k : ℝ) / (m : ℝ) ^ ((k : ℝ) / 2 + 1)) := by ring
        _ = (k : ℝ) ^ ((k : ℝ) / 2 + 1) * (m : ℝ) ^ ((k : ℝ) / 2) / (m : ℝ) := by
            rw [hm_eq]
            ring
    have hmx_N : x ^ ((k : ℝ) / 2) * (m : ℝ) ^ ((k : ℝ) / 2) * (1 - x) ^ N ≤
        (2 : ℝ) ^ k * (1 + (k.factorial : ℝ)) := by
      have hm_rpow : (m : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) / 2) := by
        calc (m : ℝ) ^ ((k : ℝ) / 2)
            ≤ (2 * (N : ℝ)) ^ ((k : ℝ) / 2) :=
              Real.rpow_le_rpow hm_pos.le hm_le_2N (by positivity)
          _ = (2 : ℝ) ^ ((k : ℝ) / 2) * (N : ℝ) ^ ((k : ℝ) / 2) :=
              Real.mul_rpow zero_le_two (Nat.cast_nonneg N)
          _ ≤ (2 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
              rw [← Real.rpow_natCast (2 : ℝ) k]
              exact Real.rpow_le_rpow_of_exponent_le one_le_two
                (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hcomb : x ^ ((k : ℝ) / 2) * (N : ℝ) ^ ((k : ℝ) / 2) =
          ((N : ℝ) * x) ^ ((k : ℝ) / 2) := by
        rw [mul_comm, Real.mul_rpow (Nat.cast_nonneg N) hx_cc.1]
      calc x ^ ((k : ℝ) / 2) * (m : ℝ) ^ ((k : ℝ) / 2) * (1 - x) ^ N
          ≤ x ^ ((k : ℝ) / 2) * ((2 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) / 2)) * (1 - x) ^ N :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_rpow (Real.rpow_nonneg hx_cc.1 _))
              (pow_nonneg (sub_nonneg.mpr hx_cc.2) N)
        _ = (2 : ℝ) ^ k * (((N : ℝ) * x) ^ ((k : ℝ) / 2) * (1 - x) ^ N) := by
            rw [← hcomb]
            ring
        _ ≤ (2 : ℝ) ^ k * (1 + (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_rpow_one_sub_pow_le hx_cc.1 hx_cc.2) (by positivity)
    rw [abs_mul, abs_of_pos (pow_pos hm_pos k)]
    have hlead_nn : 0 ≤ ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * (k : ℝ) ^ ((k : ℝ) / 2 + 1)) /
        (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
      mul_nonneg (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hk_pos.le _))
        hm_pos.le) hnorm_nn
    calc ditzianTotikWeight 0 1 x ^ k * ((m : ℝ) ^ k * |((fwdDiff (1 / (m : ℝ)))^[k] h₁) 0|) *
            (1 - x) ^ N
        ≤ x ^ ((k : ℝ) / 2) *
            ((m : ℝ) ^ k * ((2 : ℝ) ^ k * ((4 : ℝ) ^ (k + 1) *
              ditzianTotikSobolevNorm 0 1 (k + 2) f * x₁ ^ ((k : ℝ) / 2 + 1)))) *
            (1 - x) ^ N := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr hx_cc.2) N)
          exact mul_le_mul hwt_x_pow
            (mul_le_mul_of_nonneg_left
              (hh1_fwd.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsemi_le (by positivity))
                  (Real.rpow_nonneg hx₁_pos.le _)) (by positivity)))
              (pow_nonneg hm_pos.le k))
            (by positivity) (Real.rpow_nonneg hx_cc.1 _)
      _ = ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * (k : ℝ) ^ ((k : ℝ) / 2 + 1)) / (m : ℝ) *
            ditzianTotikSobolevNorm 0 1 (k + 2) f *
            (x ^ ((k : ℝ) / 2) * (m : ℝ) ^ ((k : ℝ) / 2) * (1 - x) ^ N) := by
          have heq : (m : ℝ) ^ k * ((2 : ℝ) ^ k * ((4 : ℝ) ^ (k + 1) *
              ditzianTotikSobolevNorm 0 1 (k + 2) f * x₁ ^ ((k : ℝ) / 2 + 1))) =
            (2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * ditzianTotikSobolevNorm 0 1 (k + 2) f *
              ((m : ℝ) ^ k * x₁ ^ ((k : ℝ) / 2 + 1)) := by ring
          rw [heq, hx1_pow]
          ring
      _ ≤ ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * (k : ℝ) ^ ((k : ℝ) / 2 + 1)) / (m : ℝ) *
            ditzianTotikSobolevNorm 0 1 (k + 2) f *
            ((2 : ℝ) ^ k * (1 + (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hmx_N hlead_nn
      _ = ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * ((k : ℝ) ^ ((k : ℝ) / 2 + 1)) * (2 : ℝ) ^ k *
            (1 + (k.factorial : ℝ))) / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by ring
  have hL2 : ditzianTotikWeight 0 1 x ^ k *
        |iteratedDeriv k f x₁ - iteratedDeriv k f x - iteratedDeriv (k + 1) f x * (x₁ - x)| *
        (1 - x) ^ N ≤
      (8 + 4 * (4 : ℝ) ^ k * (1 + ((k + 1).factorial : ℝ))) / (m : ℝ) *
        ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    have hpt_x1 := abs_iteratedDeriv_jetTaylorRemainder_le hf hx_oo hx₁_oo
    have hg_x1 : iteratedDeriv k g x₁ =
        iteratedDeriv k f x₁ - iteratedDeriv k f x - iteratedDeriv (k + 1) f x * (x₁ - x) := by
      dsimp only [g]
      have hg_fn : jetTaylorRemainder (k + 1) f x =
          fun t ↦ f t - jetTaylorPoly (k + 1) f x t :=
        funext (jetTaylorRemainder_def (k + 1) f x)
      rw [hg_fn, iteratedDeriv_sub_on_Ioo hf_cd (contDiff_jetTaylorPoly (k + 1) f x) hx₁_oo,
        iteratedDeriv_jetTaylorPoly_succ]
      ring
    rw [← hg_x1]
    have hquad2 : (x₁ - x) ^ 2 / (x * (1 - x)) ≤ 2 * x := by
      rw [div_le_iff₀ (mul_pos hx_oo.1 (sub_pos.mpr hx_oo.2))]
      have h1 : (x₁ - x) ^ 2 ≤ x ^ 2 := by nlinarith [hx₁_pos, hx₁_lt_x]
      have h2 : x ^ 2 ≤ 2 * x * (x * (1 - x)) := by
        have h3 : (1 : ℝ) ≤ 2 * (1 - x) := by linarith [hx.2]
        calc x ^ 2 = x ^ 2 * 1 := (mul_one _).symm
          _ ≤ x ^ 2 * (2 * (1 - x)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg x)
          _ = 2 * x * (x * (1 - x)) := by ring
      exact h1.trans h2
    have hwx_ne : ditzianTotikWeight 0 1 x ^ k ≠ 0 :=
      pow_ne_zero k (ditzianTotikWeight_pos_of_mem_Ioo hx_oo).ne'
    have hwt_prod : ditzianTotikWeight 0 1 x ^ k *
          (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 x₁ ^ k) ≤
        1 + (4 : ℝ) ^ k * ((N : ℝ) * x) ^ ((k : ℝ) / 2) := by
      rw [mul_add, mul_one_div_cancel hwx_ne]
      have hpart : ditzianTotikWeight 0 1 x ^ k * (1 / ditzianTotikWeight 0 1 x₁ ^ k) ≤
          (4 : ℝ) ^ k * ((N : ℝ) * x) ^ ((k : ℝ) / 2) := by
        calc ditzianTotikWeight 0 1 x ^ k * (1 / ditzianTotikWeight 0 1 x₁ ^ k)
            ≤ x ^ ((k : ℝ) / 2) * (2 * (m : ℝ)) ^ ((k : ℝ) / 2) :=
              mul_le_mul hwt_x_pow hwt_x1_inv
                (div_nonneg zero_le_one (pow_nonneg hwx1_nn k))
                (Real.rpow_nonneg hx_cc.1 _)
          _ = (2 * (m : ℝ) * x) ^ ((k : ℝ) / 2) := by
              rw [mul_comm (x ^ _), ← Real.mul_rpow (by positivity) hx_cc.1]
          _ ≤ (4 : ℝ) ^ k * ((N : ℝ) * x) ^ ((k : ℝ) / 2) := hmx_to_Nx
      linarith
    have hx1x_N : x * (1 - x) ^ N ≤ 4 / (m : ℝ) := by
      have hp := x_mul_rpow_one_sub_pow_le (k := 0) (by omega : 1 ≤ N) hx_cc.1 hx_cc.2
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, Nat.zero_add,
        Nat.factorial_one, Nat.cast_one] at hp
      have h24 : (1 + (1 : ℝ)) / (N : ℝ) ≤ 4 / (m : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hm_pos]
        linarith
      exact hp.trans h24
    have hx_rpow_N := x_mul_rpow_one_sub_pow_le (k := k) (by omega : 1 ≤ N) hx_cc.1 hx_cc.2
    calc ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k g x₁| * (1 - x) ^ N
        ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f * (2 * x) *
            (1 + (4 : ℝ) ^ k * ((N : ℝ) * x) ^ ((k : ℝ) / 2)) * (1 - x) ^ N := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr hx_cc.2) N)
          have hm_a := mul_le_mul_of_nonneg_left hpt_x1 (pow_nonneg hwx_nn k)
          have heq : ditzianTotikWeight 0 1 x ^ k *
                (ditzianTotikSeminorm 0 1 (k + 2) f * ((x₁ - x) ^ 2 / (x * (1 - x))) *
                  (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 x₁ ^ k)) =
              (ditzianTotikSeminorm 0 1 (k + 2) f * ((x₁ - x) ^ 2 / (x * (1 - x)))) *
                (ditzianTotikWeight 0 1 x ^ k *
                  (1 / ditzianTotikWeight 0 1 x ^ k + 1 / ditzianTotikWeight 0 1 x₁ ^ k)) := by
            ring
          rw [heq] at hm_a
          exact hm_a.trans (mul_le_mul
            (mul_le_mul hsemi_le hquad2
              (div_nonneg (sq_nonneg _) (mul_nonneg hx_cc.1 (sub_nonneg.mpr hx_cc.2))) hnorm_nn)
            hwt_prod
            (mul_nonneg (pow_nonneg hwx_nn k)
              (add_nonneg (div_nonneg zero_le_one (pow_nonneg hwx_nn k))
                (div_nonneg zero_le_one (pow_nonneg hwx1_nn k))))
            (mul_nonneg hnorm_nn (mul_nonneg zero_le_two hx_cc.1)))
      _ = ditzianTotikSobolevNorm 0 1 (k + 2) f *
            (2 * (x * (1 - x) ^ N) +
              2 * (4 : ℝ) ^ k * (x * ((N : ℝ) * x) ^ ((k : ℝ) / 2) * (1 - x) ^ N)) := by ring
      _ ≤ ditzianTotikSobolevNorm 0 1 (k + 2) f *
            (2 * (4 / (m : ℝ)) +
              2 * (4 : ℝ) ^ k *
                ((1 + ((k + 1).factorial : ℝ)) / (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hx1x_N zero_le_two)
            (mul_le_mul_of_nonneg_left hx_rpow_N (by positivity))) hnorm_nn
      _ ≤ (8 + 4 * (4 : ℝ) ^ k * (1 + ((k + 1).factorial : ℝ))) / (m : ℝ) *
            ditzianTotikSobolevNorm 0 1 (k + 2) f := by
          have hdivN : (1 + ((k + 1).factorial : ℝ)) / (N : ℝ) ≤
              2 * (1 + ((k + 1).factorial : ℝ)) / (m : ℝ) := by
            rw [div_le_div_iff₀ hN_pos hm_pos]
            nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1).factorial]
          have hm2 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdivN (by positivity : (0 : ℝ) ≤ 2 * (4 : ℝ) ^ k))
            hnorm_nn
          linarith [show ditzianTotikSobolevNorm 0 1 (k + 2) f *
              (2 * (4 / (m : ℝ)) +
                2 * (4 : ℝ) ^ k * (2 * (1 + ((k + 1).factorial : ℝ)) / (m : ℝ))) =
            (8 + 4 * (4 : ℝ) ^ k * (1 + ((k + 1).factorial : ℝ))) / (m : ℝ) *
              ditzianTotikSobolevNorm 0 1 (k + 2) f by ring]
  have hL34 : ditzianTotikWeight 0 1 x ^ k *
        (|iteratedDeriv (k + 1) f x₁ * ((γ - (k : ℝ)) / (m : ℝ))| +
          |iteratedDeriv (k + 1) f x * ((γ - (k : ℝ)) / (m : ℝ))|) * (1 - x) ^ N ≤
      (|γ - (k : ℝ)| * C₁ * (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2 + |γ - (k : ℝ)| * C₁) /
        (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    have hfk1_x1 : |iteratedDeriv (k + 1) f x₁| ≤
        C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f * (2 * (m : ℝ)) ^ ((k : ℝ) / 2) := by
      have hb := hsucc_k hf x₁ hx₁_oo
      have hwx1_pos : 0 < ditzianTotikWeight 0 1 x₁ ^ k :=
        pow_pos (ditzianTotikWeight_pos_of_mem_Ioo hx₁_oo) k
      have hd : |iteratedDeriv (k + 1) f x₁| ≤
          C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f * (1 / ditzianTotikWeight 0 1 x₁ ^ k) := by
        rw [mul_one_div, le_div_iff₀ hwx1_pos, mul_comm]
        exact hb
      exact hd.trans (mul_le_mul_of_nonneg_left hwt_x1_inv (mul_nonneg hC₁_pos.le hnorm_nn))
    have hfk1_x : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x| ≤
        C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f := hsucc_k hf x hx_oo
    have h1x_le1 : (1 - x) ^ N ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hx_cc.2) (by linarith [hx_cc.1])
    have hNx_bd : ditzianTotikWeight 0 1 x ^ k * (2 * (m : ℝ)) ^ ((k : ℝ) / 2) *
          (1 - x) ^ N ≤
        (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2 := by
      have h1 : ditzianTotikWeight 0 1 x ^ k * (2 * (m : ℝ)) ^ ((k : ℝ) / 2) ≤
          (4 : ℝ) ^ k * ((N : ℝ) * x) ^ ((k : ℝ) / 2) := by
        calc ditzianTotikWeight 0 1 x ^ k * (2 * (m : ℝ)) ^ ((k : ℝ) / 2)
            ≤ x ^ ((k : ℝ) / 2) * (2 * (m : ℝ)) ^ ((k : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hwt_x_pow (by positivity)
          _ = (2 * (m : ℝ) * x) ^ ((k : ℝ) / 2) := by
              rw [mul_comm, ← Real.mul_rpow (by positivity) hx_cc.1]
          _ ≤ (4 : ℝ) ^ k * ((N : ℝ) * x) ^ ((k : ℝ) / 2) := hmx_to_Nx
      calc ditzianTotikWeight 0 1 x ^ k * (2 * (m : ℝ)) ^ ((k : ℝ) / 2) * (1 - x) ^ N
          ≤ (4 : ℝ) ^ k * (((N : ℝ) * x) ^ ((k : ℝ) / 2) * (1 - x) ^ N) := by
            have hm_a := mul_le_mul_of_nonneg_right h1 (pow_nonneg (sub_nonneg.mpr hx_cc.2) N)
            linarith
        _ ≤ (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_rpow_one_sub_pow_le hx_cc.1 hx_cc.2) (by positivity)
        _ ≤ (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2 := by
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) k,
              Nat.cast_nonneg (α := ℝ) k.factorial]
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hm_pos]
    have hp1 : ditzianTotikWeight 0 1 x ^ k *
          (|iteratedDeriv (k + 1) f x₁| * (|γ - (k : ℝ)| / (m : ℝ))) * (1 - x) ^ N ≤
        (|γ - (k : ℝ)| * C₁ * (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2) / (m : ℝ) *
          ditzianTotikSobolevNorm 0 1 (k + 2) f := by
      have hm_a := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hfk1_x1
            (div_nonneg (abs_nonneg (γ - (k : ℝ))) hm_pos.le))
          (pow_nonneg hwx_nn k))
        (pow_nonneg (sub_nonneg.mpr hx_cc.2) N)
      have heq : ditzianTotikWeight 0 1 x ^ k *
            (C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f * (2 * (m : ℝ)) ^ ((k : ℝ) / 2) *
              (|γ - (k : ℝ)| / (m : ℝ))) * (1 - x) ^ N =
          (|γ - (k : ℝ)| * C₁ / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f) *
            (ditzianTotikWeight 0 1 x ^ k * (2 * (m : ℝ)) ^ ((k : ℝ) / 2) * (1 - x) ^ N) := by
        ring
      rw [heq] at hm_a
      have hcoef_nn : 0 ≤ |γ - (k : ℝ)| * C₁ / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
        mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) hC₁_pos.le) hm_pos.le) hnorm_nn
      exact (hm_a.trans (mul_le_mul_of_nonneg_left hNx_bd hcoef_nn)).trans_eq (by ring)
    have hp2 : ditzianTotikWeight 0 1 x ^ k *
          (|iteratedDeriv (k + 1) f x| * (|γ - (k : ℝ)| / (m : ℝ))) * (1 - x) ^ N ≤
        (|γ - (k : ℝ)| * C₁) / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
      have hm_a : (ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x|) *
            (|γ - (k : ℝ)| / (m : ℝ)) * (1 - x) ^ N ≤
          (C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f) * (|γ - (k : ℝ)| / (m : ℝ)) * 1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hfk1_x (div_nonneg (abs_nonneg _) hm_pos.le))
          h1x_le1 (pow_nonneg (sub_nonneg.mpr hx_cc.2) N)
          (mul_nonneg (mul_nonneg hC₁_pos.le hnorm_nn) (div_nonneg (abs_nonneg _) hm_pos.le))
      linarith [show ditzianTotikWeight 0 1 x ^ k *
          (|iteratedDeriv (k + 1) f x| * (|γ - (k : ℝ)| / (m : ℝ))) * (1 - x) ^ N =
        (ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv (k + 1) f x|) *
          (|γ - (k : ℝ)| / (m : ℝ)) * (1 - x) ^ N by ring,
        show (C₁ * ditzianTotikSobolevNorm 0 1 (k + 2) f) * (|γ - (k : ℝ)| / (m : ℝ)) * 1 =
          (|γ - (k : ℝ)| * C₁) / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f by ring]
    linarith [show ditzianTotikWeight 0 1 x ^ k *
          (|iteratedDeriv (k + 1) f x₁| * (|γ - (k : ℝ)| / (m : ℝ)) +
            |iteratedDeriv (k + 1) f x| * (|γ - (k : ℝ)| / (m : ℝ))) * (1 - x) ^ N =
        ditzianTotikWeight 0 1 x ^ k *
            (|iteratedDeriv (k + 1) f x₁| * (|γ - (k : ℝ)| / (m : ℝ))) * (1 - x) ^ N +
          ditzianTotikWeight 0 1 x ^ k *
            (|iteratedDeriv (k + 1) f x| * (|γ - (k : ℝ)| / (m : ℝ))) * (1 - x) ^ N by ring,
      show ((|γ - (k : ℝ)| * C₁ * (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2) / (m : ℝ) +
          (|γ - (k : ℝ)| * C₁) / (m : ℝ)) * ditzianTotikSobolevNorm 0 1 (k + 2) f =
        (|γ - (k : ℝ)| * C₁ * (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2 + |γ - (k : ℝ)| * C₁) /
          (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f by ring]
  rw [hfwd_g0]
  have htri4 : |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] h₁) 0 +
        (iteratedDeriv k f x₁ - iteratedDeriv k f x - iteratedDeriv (k + 1) f x * (x₁ - x)) +
        iteratedDeriv (k + 1) f x₁ * ((γ - (k : ℝ)) / (m : ℝ)) -
        iteratedDeriv (k + 1) f x * ((γ - (k : ℝ)) / (m : ℝ))| ≤
      |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] h₁) 0| +
        |iteratedDeriv k f x₁ - iteratedDeriv k f x - iteratedDeriv (k + 1) f x * (x₁ - x)| +
        (|iteratedDeriv (k + 1) f x₁ * ((γ - (k : ℝ)) / (m : ℝ))| +
          |iteratedDeriv (k + 1) f x * ((γ - (k : ℝ)) / (m : ℝ))|) := by
    have t1 := abs_sub
      ((m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] h₁) 0 +
        (iteratedDeriv k f x₁ - iteratedDeriv k f x - iteratedDeriv (k + 1) f x * (x₁ - x)) +
        iteratedDeriv (k + 1) f x₁ * ((γ - (k : ℝ)) / (m : ℝ)))
      (iteratedDeriv (k + 1) f x * ((γ - (k : ℝ)) / (m : ℝ)))
    have t2 := abs_add_le
      ((m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] h₁) 0 +
        (iteratedDeriv k f x₁ - iteratedDeriv k f x - iteratedDeriv (k + 1) f x * (x₁ - x)))
      (iteratedDeriv (k + 1) f x₁ * ((γ - (k : ℝ)) / (m : ℝ)))
    have t3 := abs_add_le
      ((m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] h₁) 0)
      (iteratedDeriv k f x₁ - iteratedDeriv k f x - iteratedDeriv (k + 1) f x * (x₁ - x))
    linarith
  have hm_tri := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htri4 (pow_nonneg hwx_nn k))
    (pow_nonneg (sub_nonneg.mpr hx_cc.2) N)
  linarith [show (8 + 4 * (4 : ℝ) ^ k * (1 + ((k + 1).factorial : ℝ)) +
        (|γ - (k : ℝ)| * C₁ * (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2 + |γ - (k : ℝ)| * C₁) +
        (2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * ((k : ℝ) ^ ((k : ℝ) / 2 + 1)) * (2 : ℝ) ^ k *
          (1 + (k.factorial : ℝ))) /
      (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f =
    (8 + 4 * (4 : ℝ) ^ k * (1 + ((k + 1).factorial : ℝ))) / (m : ℝ) *
        ditzianTotikSobolevNorm 0 1 (k + 2) f +
      (|γ - (k : ℝ)| * C₁ * (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2 + |γ - (k : ℝ)| * C₁) /
        (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f +
      ((2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * ((k : ℝ) ^ ((k : ℝ) / 2 + 1)) * (2 : ℝ) ^ k *
        (1 + (k.factorial : ℝ))) / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f by ring]

/-! ### Main Interior Weighted $k$-th Derivative Theorem -/

/-- Interior weighted $k$-th derivative step ($k \ge 1$): there exists $C_k > 0$ such that for all
$m > 8(k + 2)$, $f \in W_{k + 2}([0, 1])$, and $x \in [2(k + 2) / m, 1 / 2]$,
$\varphi_{0, 1}(x)^k |((I - B_m) f)^{(k)}(x)| \le \frac{C_k}{m} \|f\|_{W_{k + 2}([0, 1])}$. -/
theorem pow_weight_mul_abs_iteratedDeriv_bernsteinRemainder_interior_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 8 * (k + 2) < m → ∀ {f : ℝ → ℝ},
      InDitzianTotikSobolev 0 1 (k + 2) f →
      ∀ {x : ℝ}, x ∈ Set.Icc (2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ)) (1 / 2) →
        ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k (bernsteinRemainder m f) x| ≤
          C / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
  obtain ⟨C_jet, hC_jet_pos, hjet_bd⟩ :=
    pow_weight_mul_abs_iteratedDeriv_bernsteinRemainder_jetTaylorPoly_le k hk
  obtain ⟨C₀, hC₀_pos, hmono_k⟩ := inDitzianTotikSobolev_mono hk (by omega : k ≤ k + 2)
  obtain ⟨C₁, hC₁_pos, hsucc_k⟩ := pow_weight_mul_abs_iteratedDeriv_succ_le k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let γ : ℝ := ((fwdDiff 1)^[k] (fun s : ℝ ↦ s ^ (k + 1))) 0 / ((k + 1).factorial : ℝ)
  let C_int : ℝ := (24 + 24 * (k : ℝ) ^ 2) +
    (2 * (k + 1) : ℝ) ^ (2 * k) * (16 + 8 * (k : ℝ) ^ 2)
  let C_right : ℝ := (((2 : ℝ) ^ k + C₀ + (1 + |γ|) * C₁) * ((4 ^ (k + 1) * (k + 1).factorial : ℝ)))
  let C_left : ℝ := 8 + 4 * (4 : ℝ) ^ k * (1 + ((k + 1).factorial : ℝ)) +
    (|γ - (k : ℝ)| * C₁ * (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * 2 + |γ - (k : ℝ)| * C₁) +
    (2 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) * ((k : ℝ) ^ ((k : ℝ) / 2 + 1)) * (2 : ℝ) ^ k *
      (1 + (k.factorial : ℝ))
  let C : ℝ := C_jet + C_int + C_right + C_left
  have hC_pos : 0 < C := by
    dsimp only [C, C_int, C_right, C_left]
    positivity
  refine ⟨C, hC_pos, fun {m} hm {f} hf {x} hx ↦ ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hx0_pos : 0 < 2 * ((k + 2 : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hx0_pos hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  have hx_cc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_oo
  have hwx_nn : 0 ≤ ditzianTotikWeight 0 1 x := ditzianTotikWeight_nonneg 0 1 x
  let Q : ℝ → ℝ := jetTaylorPoly (k + 1) f x
  let g : ℝ → ℝ := jetTaylorRemainder (k + 1) f x
  have hf_cd : ContDiffOn ℝ k f (Set.Ioo 0 1) := by
    have hf' := hf
    rw [inDitzianTotikSobolev_def] at hf'
    exact (hf'.2.2.1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Ioo 0 1)).of_le
      (Nat.cast_le.mpr (Nat.le_succ k))
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hf' := hf
    rw [inDitzianTotikSobolev_def] at hf'
    exact hf'.2.1
  have hrem_split : iteratedDeriv k (bernsteinRemainder m f) x =
      iteratedDeriv k (bernsteinRemainder m Q) x -
        iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m g) x := by
    have hf_eq : bernsteinRemainder m f =
        fun t ↦ bernsteinRemainder m Q t + bernsteinRemainder m g t := by
      ext t
      have hfg : f = fun u ↦ Q u + g u := by
        ext u
        dsimp only [Q, g, jetTaylorRemainder]
        ring
      conv_lhs => rw [hfg]
      exact bernsteinRemainder_add m Q g t
    have hremQ_cd : ContDiff ℝ k (bernsteinRemainder m Q) := by
      have heq : bernsteinRemainder m Q =
          fun t ↦ Q t - Polynomial.intervalBernsteinApprox 0 1 m Q t :=
        funext (bernsteinRemainder_def m Q)
      rw [heq]
      exact (contDiff_jetTaylorPoly (k + 1) f x).sub (contDiff_intervalBernsteinApprox_unit m Q)
    have hremg_cd : ContDiffOn ℝ k (bernsteinRemainder m g) (Set.Ioo 0 1) := by
      have heq : bernsteinRemainder m g =
          fun t ↦ g t - Polynomial.intervalBernsteinApprox 0 1 m g t :=
        funext (bernsteinRemainder_def m g)
      rw [heq]
      exact (contDiffOn_jetTaylorRemainder (k + 1) hf_cd x).sub
        (contDiff_intervalBernsteinApprox_unit m g).contDiffOn
    have hadd_der : iteratedDeriv k (bernsteinRemainder m f) x =
        iteratedDeriv k (bernsteinRemainder m Q) x +
          iteratedDeriv k (bernsteinRemainder m g) x := by
      rw [hf_eq, ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx_oo,
        ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx_oo,
        ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx_oo]
      exact iteratedDerivWithin_add (hf := hremQ_cd.contDiffWithinAt)
        (hg := hremg_cd.contDiffWithinAt hx_oo) hx_oo isOpen_Ioo.uniqueDiffOn
    have hg_der_x : iteratedDeriv k g x = 0 := by
      dsimp only [g]
      have hg_fn : jetTaylorRemainder (k + 1) f x = fun t ↦ f t - jetTaylorPoly (k + 1) f x t :=
        funext (jetTaylorRemainder_def (k + 1) f x)
      rw [hg_fn, iteratedDeriv_sub_on_Ioo hf_cd (contDiff_jetTaylorPoly (k + 1) f x) hx_oo,
        iteratedDeriv_jetTaylorPoly_eval_self (Nat.le_succ k), sub_self]
    have hremg_der : iteratedDeriv k (bernsteinRemainder m g) x =
        -iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m g) x := by
      have heq : bernsteinRemainder m g =
          fun t ↦ g t - Polynomial.intervalBernsteinApprox 0 1 m g t :=
        funext (bernsteinRemainder_def m g)
      rw [heq, iteratedDeriv_sub_on_Ioo (contDiffOn_jetTaylorRemainder (k + 1) hf_cd x)
        (contDiff_intervalBernsteinApprox_unit m g) hx_oo, hg_der_x, zero_sub]
    rw [hadd_der, hremg_der]
    ring
  rw [hrem_split]
  have hQ_part : ditzianTotikWeight 0 1 x ^ k * |iteratedDeriv k (bernsteinRemainder m Q) x| ≤
      C_jet / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    hjet_bd (by omega) hf hx_oo hx_cc le_rfl
  let N : ℕ := m - k
  have hBg_exp : iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m g) x =
      fallingFactorialRatio m k *
        ((m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) 0 *
            (bernsteinPolynomial ℝ N 0).eval x +
          (∑ i ∈ Finset.range (N - 1),
            (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) (((i + 1 : ℕ) : ℝ) / (m : ℝ)) *
              (bernsteinPolynomial ℝ N (i + 1)).eval x) +
          (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) ((N : ℝ) / (m : ℝ)) *
            (bernsteinPolynomial ℝ N N).eval x) := by
    rw [iteratedDeriv_intervalBernsteinApprox_unit_of_le (by omega), fallingFactorialRatio_def]
    have hsplit : N + 1 = (N - 1 + 1) + 1 := by omega
    change (Nat.descFactorial m k : ℝ) *
        ∑ j ∈ Finset.range (N + 1),
          ((fwdDiff (1 / (m : ℝ)))^[k] g) ((j : ℝ) / (m : ℝ)) *
            (bernsteinPolynomial ℝ N j).eval x = _
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ']
    have hN1 : N - 1 + 1 = N := by omega
    rw [hN1, Nat.cast_zero, zero_div]
    have hmul_sum : ∑ i ∈ Finset.range (N - 1),
          (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) (((i + 1 : ℕ) : ℝ) / (m : ℝ)) *
            (bernsteinPolynomial ℝ N (i + 1)).eval x =
        (m : ℝ) ^ k * ∑ i ∈ Finset.range (N - 1),
          ((fwdDiff (1 / (m : ℝ)))^[k] g) (((i + 1 : ℕ) : ℝ) / (m : ℝ)) *
            (bernsteinPolynomial ℝ N (i + 1)).eval x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hmul_sum]
    field_simp [(pow_pos hm_pos k).ne']
    ring
  have hint_part : ditzianTotikWeight 0 1 x ^ k *
        |∑ i ∈ Finset.range (N - 1),
          (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) (((i + 1 : ℕ) : ℝ) / (m : ℝ)) *
            (bernsteinPolynomial ℝ N (i + 1)).eval x| ≤
      C_int / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    interior_nodes_sum_le hk hm hf hf_cd hx
  have hright_part : ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) ((N : ℝ) / (m : ℝ)) *
          (bernsteinPolynomial ℝ N N).eval x| ≤
      C_right / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    interior_right_endpoint_le hm hC₀_pos hC₁_pos hmono_k hsucc_k hf hf_cd hf_cont hx_oo hx.2
  have hleft_part : ditzianTotikWeight 0 1 x ^ k *
        |(m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) 0 *
          (bernsteinPolynomial ℝ N 0).eval x| ≤
      C_left / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f :=
    interior_left_endpoint_le hk hm hC₁_pos hsucc_k hf hf_cd hx
  have hρ_nn : 0 ≤ fallingFactorialRatio m k := fallingFactorialRatio_nonneg m k
  have hρ_le1 : fallingFactorialRatio m k ≤ 1 := fallingFactorialRatio_le_one hm1 k
  have hBg_bd : ditzianTotikWeight 0 1 x ^ k *
        |iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m g) x| ≤
      (C_left + C_int + C_right) / (m : ℝ) * ditzianTotikSobolevNorm 0 1 (k + 2) f := by
    have htri3 : ∀ u v w : ℝ, |u + v + w| ≤ |u| + |v| + |w| := fun u v w ↦
      (abs_add_le (u + v) w).trans (add_le_add (abs_add_le u v) le_rfl)
    rw [hBg_exp, abs_mul, abs_of_nonneg hρ_nn]
    let u0 := (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) 0 *
      (bernsteinPolynomial ℝ N 0).eval x
    let v0 := ∑ i ∈ Finset.range (N - 1),
      (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) (((i + 1 : ℕ) : ℝ) / (m : ℝ)) *
        (bernsteinPolynomial ℝ N (i + 1)).eval x
    let w0 := (m : ℝ) ^ k * ((fwdDiff (1 / (m : ℝ)))^[k] g) ((N : ℝ) / (m : ℝ)) *
      (bernsteinPolynomial ℝ N N).eval x
    have hstep1 := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg (u0 + v0 + w0)) hρ_le1).trans (htri3 u0 v0 w0))
      (pow_nonneg hwx_nn k)
    rw [mul_add, mul_add] at hstep1
    exact (hstep1.trans (add_le_add (add_le_add hleft_part hint_part) hright_part)).trans_eq
      (by ring)
  have hstep2 := mul_le_mul_of_nonneg_left
    (abs_sub (iteratedDeriv k (bernsteinRemainder m Q) x)
      (iteratedDeriv k (Polynomial.intervalBernsteinApprox 0 1 m g) x))
    (pow_nonneg hwx_nn k)
  rw [mul_add] at hstep2
  exact (hstep2.trans (add_le_add hQ_part hBg_bd)).trans_eq (by
    dsimp only [C]
    ring)

end Approximation
