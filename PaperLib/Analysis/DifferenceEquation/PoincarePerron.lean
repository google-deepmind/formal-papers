module

public import PaperLib.Analysis.DifferenceEquation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Pincherle, Poincaré–Perron, Levinson–Elaydi, Coffman, and Kreuser–Perron Theorems

Asymptotic, continued-fraction, and subdominant-solution theory for second-order linear difference
equations `x (n + 2) = p n * x (n + 1) + q n * x n`:
continuants and Pincherle's theorem (`cfNum`, `cfDen`, `pincherle_tendsto_cf`,
`isMinimalSol_of_tendsto_cf`), the second-order Poincaré–Perron theorem
(`exists_poincare_perron_tail`, `exists_poincare_perron_minimal`), Levinson–Elaydi `ℓ¹` and `ℓ²`
product asymptotics (`exists_asymptotic_pow_of_summable`, `exists_asymptotic_prod_of_summable_sq`),
Coffman's double-root theorem (`exists_coffman_tail`, `exists_coffman_minimal`), and Kreuser–Perron
power growth (`exists_kreuser_perron_gt`, `exists_kreuser_perron_eq`).

## References

* Davide Batic, Marek Nowakowski, *The mathematical foundations of the asymptotic iteration
  method*, arXiv:2303.03262 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric
open scoped Topology

namespace DifferenceEquation

/-! ### 1. Continuants and Pincherle's theorem -/

section Continuants

/-- Numerator continuant sequence `A` (`A 0 = 1`, `A 1 = 0`). -/
@[expose] def cfNum {R : Type*} [Semiring R] (p q : ℕ → R) : ℕ → R
  | 0 => 1 | 1 => 0 | n + 2 => p n * cfNum p q (n + 1) + q n * cfNum p q n

/-- Base evaluation of `DifferenceEquation.cfNum` at `0`. -/
@[simp, grind =] theorem cfNum_zero {R : Type*} [Semiring R] (p q : ℕ → R) : cfNum p q 0 = 1 := rfl

/-- Base evaluation of `DifferenceEquation.cfNum` at `1`. -/
@[simp, grind =] theorem cfNum_one {R : Type*} [Semiring R] (p q : ℕ → R) : cfNum p q 1 = 0 := rfl

/-- Step recurrence for `DifferenceEquation.cfNum` at `n + 2`. -/
@[simp, grind =] theorem cfNum_succ_succ {R : Type*} [Semiring R] (p q : ℕ → R) (n : ℕ) :
    cfNum p q (n + 2) = p n * cfNum p q (n + 1) + q n * cfNum p q n := rfl

/-- Denominator continuant sequence `B` (`B 0 = 0`, `B 1 = 1`). -/
@[expose] def cfDen {R : Type*} [Semiring R] (p q : ℕ → R) : ℕ → R
  | 0 => 0 | 1 => 1 | n + 2 => p n * cfDen p q (n + 1) + q n * cfDen p q n

/-- Base evaluation of `DifferenceEquation.cfDen` at `0`. -/
@[simp, grind =] theorem cfDen_zero {R : Type*} [Semiring R] (p q : ℕ → R) : cfDen p q 0 = 0 := rfl

/-- Base evaluation of `DifferenceEquation.cfDen` at `1`. -/
@[simp, grind =] theorem cfDen_one {R : Type*} [Semiring R] (p q : ℕ → R) : cfDen p q 1 = 1 := rfl

/-- Step recurrence for `DifferenceEquation.cfDen` at `n + 2`. -/
@[simp, grind =] theorem cfDen_succ_succ {R : Type*} [Semiring R] (p q : ℕ → R) (n : ℕ) :
    cfDen p q (n + 2) = p n * cfDen p q (n + 1) + q n * cfDen p q n := rfl

/-- `cfNum p q` solves `x (n + 2) = p n * x (n + 1) + q n * x n`. -/
theorem isOrderTwoSol_cfNum {R : Type*} [Semiring R] (p q : ℕ → R) :
    IsOrderTwoSol p q (cfNum p q) := fun n ↦ cfNum_succ_succ p q n

/-- `cfDen p q` solves `x (n + 2) = p n * x (n + 1) + q n * x n`. -/
theorem isOrderTwoSol_cfDen {R : Type*} [Semiring R] (p q : ℕ → R) :
    IsOrderTwoSol p q (cfDen p q) := fun n ↦ cfDen_succ_succ p q n

/-- Determinant identity `W(cfNum p q, cfDen p q)(n) = ∏ j < n, (-q j)`. -/
theorem casoratian_cfNum_cfDen {R : Type*} [CommRing R] (p q : ℕ → R) (n : ℕ) :
    casoratian (cfNum p q) (cfDen p q) n = ∏ j ∈ Finset.range n, (-q j) := by
  rw [casoratian_eq_prod_of_isOrderTwoSol (isOrderTwoSol_cfNum p q) (isOrderTwoSol_cfDen p q) n,
    casoratian_def]; simp

/-- Expansion of any global solution in the continuant basis `(cfNum p q, cfDen p q)`. -/
theorem eq_cfNum_add_cfDen_of_isOrderTwoSol {R : Type*} [CommSemiring R] {p q x : ℕ → R}
    (hx : IsOrderTwoSol p q x) (n : ℕ) : x n = x 0 * cfNum p q n + x 1 * cfDen p q n :=
  congrFun (eq_of_isOrderTwoSol hx (((isOrderTwoSol_cfNum p q).const_mul (x 0)).add
    ((isOrderTwoSol_cfDen p q).const_mul (x 1))) (by simp) (by simp)) n

/-- **Pincherle's theorem (forward direction)**: if `ψ` is minimal with `ψ 0 ≠ 0`, then
`cfDen p q n` is eventually nonzero and `cfNum p q (n + 2) / cfDen p q (n + 2) → -(ψ 1 / ψ 0)`. -/
theorem pincherle_tendsto_cf {K : Type*} [NormedField K] {p q ψ : ℕ → K}
    (hψ : IsMinimalSol p q ψ) (hψ0 : ψ 0 ≠ 0) :
    (∀ᶠ n in atTop, cfDen p q n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ cfNum p q (n + 2) / cfDen p q (n + 2)) atTop (𝓝 (-(ψ 1 / ψ 0))) := by
  have hnp : ∀ c : K, ∃ n, cfDen p q n ≠ c * ψ n := by
    intro c; by_contra hc; push Not at hc
    have hc0 : c = 0 := ((mul_eq_zero.mp (by simpa using (hc 0).symm)).resolve_right hψ0)
    have h1 := hc 1; simp [hc0] at h1
  obtain ⟨hden, hlim⟩ := hψ.2.2 (cfDen p q) (isOrderTwoSol_cfDen p q) hnp
  refine ⟨hden, ?_⟩
  have hev : (fun n ↦ (ψ n / cfDen p q n - ψ 1) / ψ 0) =ᶠ[atTop]
      fun n ↦ cfNum p q n / cfDen p q n := by
    filter_upwards [hden] with n hdn
    rw [eq_cfNum_add_cfDen_of_isOrderTwoSol hψ.isOrderTwoSol n]; field_simp [hdn, hψ0]; ring
  have ht0 : Tendsto (fun n ↦ (ψ n / cfDen p q n - ψ 1) / ψ 0) atTop (𝓝 (-(ψ 1 / ψ 0))) := by
    simpa only [zero_sub, neg_div] using (hlim.sub_const (ψ 1)).div_const (ψ 0)
  exact (ht0.congr' hev).comp (tendsto_add_atTop_nat 2)

/-- **Pincherle's theorem (converse)**: if `cfDen p q n` is eventually nonzero and
`cfNum p q (n + 2) / cfDen p q (n + 2) → L`, then `cfNum p q - L * cfDen p q` is minimal. -/
theorem isMinimalSol_of_tendsto_cf {K : Type*} [NormedField K] {p q : ℕ → K} {L : K}
    (hden : ∀ᶠ n in atTop, cfDen p q n ≠ 0)
    (htend : Tendsto (fun n : ℕ ↦ cfNum p q (n + 2) / cfDen p q (n + 2)) atTop (𝓝 L)) :
    IsMinimalSol p q (fun n ↦ cfNum p q n - L * cfDen p q n) := by
  let ψ : ℕ → K := fun n ↦ cfNum p q n - L * cfDen p q n
  have hdiv : Tendsto (fun n ↦ ψ n / cfDen p q n) atTop (𝓝 0) := by
    have hev : (fun n ↦ cfNum p q n / cfDen p q n - L) =ᶠ[atTop] fun n ↦ ψ n / cfDen p q n := by
      filter_upwards [hden] with n hdn; simp only [ψ, sub_div, mul_div_assoc, div_self hdn, mul_one]
    simpa only [sub_self] using (((tendsto_add_atTop_iff_nat 2).mp htend).sub_const L).congr' hev
  exact isMinimalSol_of_tendsto_div_zero ((isOrderTwoSol_cfNum p q).sub
    ((isOrderTwoSol_cfDen p q).const_mul L)) (isOrderTwoSol_cfDen p q)
    ⟨0, by dsimp [ψ]; simp⟩ hden hdiv

end Continuants

/-! ### 2. Forward envelope helpers and the second-order Poincaré–Perron theorem -/

section ForwardEnvelopes

private lemma tendsto_zero_of_succ_le_add_mul {e C : ℕ → ℝ} {N : ℕ} {θ M : ℝ}
    (he₀ : ∀ n, N ≤ n → 0 ≤ e n) (hstep : ∀ n, N ≤ n → e (n + 1) ≤ C n + θ * e n)
    (hbound : ∀ n, N ≤ n → e n ≤ M) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hC : Tendsto C atTop (𝓝 0)) : Tendsto e atTop (𝓝 0) := by
  have hM : 0 ≤ M := le_trans (he₀ N le_rfl) (hbound N le_rfl)
  have hiter : ∀ k m : ℕ, N ≤ m →
      e (m + k) ≤ (∑ j ∈ Finset.range k, θ ^ j * C (m + k - 1 - j)) + θ ^ k * e m := by
    intro k; induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      have hcomb : C (m + k) + θ * ((∑ j ∈ Finset.range k, θ ^ j * C (m + k - 1 - j)) +
          θ ^ k * e m) = (∑ j ∈ Finset.range (k + 1),
          θ ^ j * C (m + (k + 1) - 1 - j)) + θ ^ (k + 1) * e m := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        have hsum_eq : ∑ j ∈ Finset.range k, θ ^ (j + 1) * C (m + (k + 1) - 1 - (j + 1)) =
            ∑ j ∈ Finset.range k, θ * (θ ^ j * C (m + k - 1 - j)) := Finset.sum_congr rfl fun j _ ↦
          by rw [pow_succ', show m + (k + 1) - 1 - (j + 1) = m + k - 1 - j by omega, mul_assoc]
        rw [hsum_eq, pow_zero, one_mul, show m + (k + 1) - 1 - 0 = m + k by omega, pow_succ']; ring
      calc e (m + (k + 1)) = e ((m + k) + 1) := by rw [Nat.add_assoc]
        _ ≤ C (m + k) + θ * e (m + k) := hstep (m + k) (le_trans hm (Nat.le_add_right m k))
        _ ≤ _ := by rw [← hcomb]; exact add_le_add_right (mul_le_mul_of_nonneg_left (ih m hm) hθ₀) _
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := ((by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).mul_const M :
    Tendsto (fun k ↦ θ ^ k * M) atTop (𝓝 0)).eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hC.eventually (gt_mem_nhds (by positivity :
    0 < (1 - θ) * (ε / 2))))
  refine ⟨max N L + k, fun n hn ↦ ?_⟩
  let m := n - k; have hm_eq : m + k = n := Nat.sub_add_cancel (le_trans (Nat.le_add_left k _) hn)
  have hmN : N ≤ m := le_trans (le_max_left N L) (by omega)
  have hmL : L ≤ m := le_trans (le_max_right N L) (by omega)
  have hsum_le : ∑ j ∈ Finset.range k, θ ^ j * C (m + k - 1 - j) ≤
      ((1 - θ) * (ε / 2)) * ∑ j ∈ Finset.range k, θ ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have := Finset.mem_range.mp hj; rw [mul_comm ((1 - θ) * (ε / 2))]
    exact mul_le_mul_of_nonneg_left (hL _ (by omega : L ≤ m + k - 1 - j)).le (pow_nonneg hθ₀ j)
  have hgeom : (1 - θ) * ∑ j ∈ Finset.range k, θ ^ j = 1 - θ ^ k := by
    simpa only [mul_comm (1 - θ)] using geom_sum_mul_neg θ k
  have hle1 : e n ≤ (1 - θ ^ k) * (ε / 2) + θ ^ k * M := by
    rw [← hm_eq]; refine (hiter k m hmN).trans (add_le_add ?_
      (mul_le_mul_of_nonneg_left (hbound m hmN) (pow_nonneg hθ₀ k)))
    calc _ ≤ ((1 - θ) * ∑ j ∈ Finset.range k, θ ^ j) * (ε / 2) := by linarith
      _ = (1 - θ ^ k) * (ε / 2) := by rw [hgeom]
  have := pow_nonneg hθ₀ k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he₀ n (le_trans hmN (by omega)))]; nlinarith

private lemma summable_of_succ_le_add_mul {e C : ℕ → ℝ} {N : ℕ} {θ : ℝ}
    (he₀ : ∀ n, N ≤ n → 0 ≤ e n) (hstep : ∀ n, N ≤ n → e (n + 1) ≤ C n + θ * e n)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hC₀ : ∀ n, N ≤ n → 0 ≤ C n) (hC : Summable C) :
    Summable e := by
  have hCshift : Summable fun k ↦ C (N + k) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff N).mpr hC
  have hsum_tail : Summable fun k ↦ e (N + k) := by
    refine summable_of_sum_range_le (c := e N + ((∑' k, C (N + k)) + θ * e N) / (1 - θ))
      (fun k ↦ he₀ (N + k) (Nat.le_add_right N k)) fun M ↦ ?_
    cases M with
    | zero =>
      simp only [Finset.sum_range_zero]; exact add_nonneg (he₀ N le_rfl) (div_nonneg (add_nonneg
        (tsum_nonneg fun k ↦ hC₀ (N + k) (Nat.le_add_right N k))
        (mul_nonneg hθ₀ (he₀ N le_rfl))) (sub_pos.mpr hθ₁).le)
    | succ M =>
      have hsum_le : ∑ k ∈ Finset.range M, e (N + (k + 1)) ≤
          ∑ k ∈ Finset.range M, C (N + k) + θ * ∑ k ∈ Finset.range M, e (N + k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun k _ ↦ by
          simpa only [Nat.add_assoc] using hstep (N + k) (Nat.le_add_right N k)
      have hshift : ∑ k ∈ Finset.range (M + 1), e (N + k) =
          e N + ∑ k ∈ Finset.range M, e (N + (k + 1)) := by
        rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
      have hsplit : ∑ k ∈ Finset.range M, e (N + k) ≤
          e N + ∑ k ∈ Finset.range M, e (N + (k + 1)) := by
        rw [← hshift, Finset.sum_range_succ]; linarith [he₀ (N + M) (Nat.le_add_right N M)]
      have hCS := hCshift.sum_le_tsum (Finset.range M) fun k _ ↦ hC₀ (N + k) (Nat.le_add_right N k)
      have hcomb : (1 - θ) * ∑ k ∈ Finset.range M, e (N + (k + 1)) ≤
          (∑' k, C (N + k)) + θ * e N := by have := mul_le_mul_of_nonneg_left hsplit hθ₀; linarith
      have hdiv := (le_div_iff₀ (sub_pos.mpr hθ₁)).mpr
        (by simpa only [mul_comm (1 - θ)] using hcomb)
      rw [hshift]; linarith
  exact (summable_nat_add_iff N).mp (by simpa only [Nat.add_comm] using hsum_tail)

private lemma summable_sq_of_succ_le_add_mul {e C : ℕ → ℝ} {N : ℕ} {θ : ℝ}
    (he₀ : ∀ n, N ≤ n → 0 ≤ e n) (hstep : ∀ n, N ≤ n → e (n + 1) ≤ C n + θ * e n)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hC : Summable fun n ↦ (C n) ^ 2) :
    Summable fun n ↦ (e n) ^ 2 := by
  refine summable_of_succ_le_add_mul (N := N) (e := fun n ↦ (e n) ^ 2)
    (C := fun n ↦ (C n) ^ 2 / (1 - θ)) (fun _ _ ↦ sq_nonneg _) (fun n hn ↦ ?_) hθ₀ hθ₁
    (fun _ _ ↦ div_nonneg (sq_nonneg _) (sub_pos.mpr hθ₁).le) (hC.div_const (1 - θ))
  have he1 := he₀ (n + 1) (Nat.le_succ_of_le hn); have hpos := sub_pos.mpr hθ₁
  have h1 : (e (n + 1)) ^ 2 ≤ (C n + θ * e n) ^ 2 := by have := hstep n hn; nlinarith
  have hmul : (C n + θ * e n) ^ 2 * (1 - θ) ≤
      ((C n) ^ 2 / (1 - θ) + θ * (e n) ^ 2) * (1 - θ) :=
    (le_add_of_nonneg_right (mul_nonneg hθ₀ (sq_nonneg (C n - (1 - θ) * e n)))).trans_eq
      (by field_simp [hpos.ne']; ring)
  exact h1.trans (le_of_mul_le_mul_right hmul hpos)

private lemma bdd_norm_sub_of_tendsto {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {c : E}
    (hf : Tendsto f atTop (𝓝 c)) : ∃ M : ℝ, ∀ n : ℕ, ‖f n - c‖ ≤ M := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp hf).eventually (gt_mem_nhds zero_lt_one))
  refine ⟨1 + ∑ k ∈ Finset.range K, ‖f k - c‖, fun n ↦ ?_⟩
  by_cases hn : K ≤ n
  · linarith [hK n hn, Finset.sum_nonneg fun k (_ : k ∈ Finset.range K) ↦ norm_nonneg (f k - c)]
  · linarith [Finset.single_le_sum (fun k _ ↦ norm_nonneg (f k - c))
      (Finset.mem_range.mpr (lt_of_not_ge hn))]

end ForwardEnvelopes

section PoincarePerron

private lemma poincare_perron_core {K : Type*} [NormedField K] [CompleteSpace K]
    {α β : ℕ → K} {a b r₁ r₂ : K}
    (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b))
    (hsum : r₁ + r₂ = a) (hprod : -(r₁ * r₂) = b) (hr : ‖r₁‖ < ‖r₂‖) :
    ∃ (N : ℕ) (ρ τ ψ₀ u₀ : ℕ → K) (θ C₁ C₂ : ℝ),
      0 ≤ θ ∧ θ < 1 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      IsOrderTwoSolFrom α β N ψ₀ ∧ IsOrderTwoSolFrom α β N u₀ ∧ ψ₀ N = 1 ∧ u₀ N = 1 ∧
      (∀ n, N ≤ n → ψ₀ (n + 1) = ρ n * ψ₀ n) ∧ (∀ n, N ≤ n → u₀ (n + 1) = (τ n)⁻¹ * u₀ n) ∧
      (∀ n, N ≤ n → α n - ρ (n + 1) ≠ 0 ∧ ρ n = -β n / (α n - ρ (n + 1))) ∧
      (∀ n, N ≤ n → τ n ≠ 0 ∧ α n + β n * τ n ≠ 0 ∧ τ (n + 1) = (α n + β n * τ n)⁻¹) ∧
      Tendsto ρ atTop (𝓝 r₁) ∧ Tendsto τ atTop (𝓝 r₂⁻¹) ∧
      Tendsto (fun n ↦ ψ₀ n / u₀ n) atTop (𝓝 0) ∧
      (∀ n, N ≤ n →
        ‖ρ n - r₁‖ ≤ C₁ * (‖β n - b‖ + ‖r₁‖ * ‖α n - a‖) + θ * ‖ρ (n + 1) - r₁‖) ∧
      (∀ n, N ≤ n →
        ‖τ (n + 1) - r₂⁻¹‖ ≤ C₂ * (‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖) + θ * ‖τ n - r₂⁻¹‖) ∧
      ((r₁ ≠ 0 ∨ ∀ n, N ≤ n → β n ≠ 0) → ∀ n, N ≤ n → ψ₀ n ≠ 0) ∧
      (∀ n, N ≤ n → u₀ n ≠ 0) := by
  classical
  have hr₂_pos : 0 < ‖r₂‖ := lt_of_le_of_lt (norm_nonneg r₁) hr
  have hr₂_ne : r₂ ≠ 0 := norm_pos_iff.mp hr₂_pos
  have har₁ : a - r₁ = r₂ := by rw [← hsum]; ring
  have hb_norm : ‖b‖ = ‖r₁‖ * ‖r₂‖ := by rw [← hprod, norm_neg, norm_mul]
  let q := ‖r₁‖ / ‖r₂‖; let θ := (1 + q) / 2
  have hqθ : q < θ := by dsimp [θ, q]; linarith [(div_lt_one hr₂_pos).mpr hr]
  have hθ₀ : 0 ≤ θ := by dsimp [θ, q]; positivity
  have hθ₁ : θ < 1 := by dsimp [θ, q]; linarith [(div_lt_one hr₂_pos).mpr hr]
  let R₁ := (2 * ‖r₁‖ + ‖r₂‖) / 3; let R₂ := (‖r₁‖ + 2 * ‖r₂‖) / 3
  have hR₁_lt : R₁ < R₂ := by dsimp [R₁, R₂]; linarith
  have hr₁_lt_R₁ : ‖r₁‖ < R₁ := by dsimp [R₁]; linarith
  have hR₂_lt_r₂ : R₂ < ‖r₂‖ := by dsimp [R₂]; linarith
  have hR₂_pos : 0 < R₂ := lt_trans (lt_of_le_of_lt (norm_nonneg r₁) hr₁_lt_R₁) hR₁_lt
  let M_den : ℝ → ℝ := fun d ↦ ‖r₂‖ - d * (1 + ‖r₂⁻¹‖ + ‖b‖ + d)
  have hca₁ : ContinuousAt (fun d : ℝ ↦ ‖r₂‖ - 2 * d) 0 :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have hM_den_cont : ContinuousAt M_den 0 :=
    continuousAt_const.sub (continuousAt_id.mul (continuousAt_const.add continuousAt_id))
  have hM0_ne : M_den 0 * ‖r₂‖ ≠ 0 := by
    dsimp [M_den]; rw [zero_mul, sub_zero]; exact mul_ne_zero hr₂_pos.ne' hr₂_pos.ne'
  have hev₁ : ∀ᶠ d : ℝ in 𝓝 0, d < R₁ - ‖r₁‖ ∧ 0 < ‖r₂‖ - 2 * d ∧ ‖r₁‖ / (‖r₂‖ - 2 * d) < θ ∧
      (‖b‖ + d) / (‖r₂‖ - 2 * d) ^ 2 < θ ∧ (r₁ ≠ 0 → d < ‖r₁‖) ∧
      d < R₂⁻¹ - ‖r₂‖⁻¹ ∧ d < ‖r₂⁻¹‖ / 2 ∧ 0 < M_den d ∧ (‖b‖ + d) / (M_den d * ‖r₂‖) < θ := by
    have hca₂ : ContinuousAt (fun d : ℝ ↦ ‖r₁‖ / (‖r₂‖ - 2 * d)) 0 :=
      continuousAt_const.div hca₁ (by simp [hr₂_pos.ne'])
    have hca₃ : ContinuousAt (fun d : ℝ ↦ (‖b‖ + d) / (‖r₂‖ - 2 * d) ^ 2) 0 :=
      (continuousAt_const.add continuousAt_id).div (hca₁.pow 2) (by simp [hr₂_pos.ne'])
    have hca₄ : ContinuousAt (fun d : ℝ ↦ (‖b‖ + d) / (M_den d * ‖r₂‖)) 0 :=
      (continuousAt_const.add continuousAt_id).div (hM_den_cont.mul continuousAt_const) hM0_ne
    have h2_0 : (0 : ℝ) < ‖r₂‖ - 2 * 0 := by simpa only [mul_zero, sub_zero] using hr₂_pos
    have h8_0 : 0 < M_den 0 := by simpa only [M_den, zero_mul, sub_zero] using hr₂_pos
    filter_upwards [continuousAt_id.tendsto.eventually (gt_mem_nhds (by linarith : (0 : ℝ) <
        R₁ - ‖r₁‖)), hca₁.tendsto.eventually (lt_mem_nhds h2_0),
      hca₂.tendsto.eventually (gt_mem_nhds (by simpa [q] using hqθ)),
      hca₃.tendsto.eventually (gt_mem_nhds (by
        simpa [hb_norm, sq, div_mul_eq_div_div, mul_div_cancel_right₀ _ hr₂_pos.ne'] using hqθ)),
      (if hr₁0 : r₁ = 0 then Eventually.of_forall fun _ h ↦ (h hr₁0).elim else
        (continuousAt_id.tendsto.eventually (gt_mem_nhds (norm_pos_iff.mpr hr₁0))).mono
          fun _ hd _ ↦ hd : ∀ᶠ d in 𝓝 (0 : ℝ), r₁ ≠ 0 → d < ‖r₁‖),
      continuousAt_id.tendsto.eventually (gt_mem_nhds (sub_pos.mpr
        (inv_strictAnti₀ hR₂_pos hR₂_lt_r₂))),
      continuousAt_id.tendsto.eventually (gt_mem_nhds (half_pos (norm_pos_iff.mpr
        (inv_ne_zero hr₂_ne)))), hM_den_cont.tendsto.eventually (lt_mem_nhds h8_0),
      hca₄.tendsto.eventually (gt_mem_nhds (by
        simpa [M_den, hb_norm, mul_div_mul_right _ _ hr₂_pos.ne'] using hqθ))]
      with d d1 d2 d3 d4 d5 d6 d7 d8 d9; exact ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.eventually_nhds_iff.mp hev₁
  let δ := ε₁ / 2; have hδ_pos : 0 < δ := half_pos hε₁_pos
  obtain ⟨hδ_R₁, hden₁_pos, hδ_q₁, hδ_q₂, hδ_r₁, hδ_R₂, hδ_inv, hden₂_pos, hδ_q⟩ := hε₁
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; dsimp [δ]; linarith)
  let d₁ := ‖r₂‖ - 2 * δ; let d₂ := M_den δ * ‖r₂‖
  have hd₂_pos : 0 < d₂ := mul_pos hden₂_pos hr₂_pos
  have hα_err := tendsto_iff_norm_sub_tendsto_zero.mp hα
  have hβ_err := tendsto_iff_norm_sub_tendsto_zero.mp hβ
  have hevN : ∀ᶠ n in atTop, ‖α n - a‖ ≤ δ ∧ ‖β n - b‖ ≤ δ ∧
      (‖β n - b‖ + ‖r₁‖ * ‖α n - a‖) / d₁ ≤ (1 - θ) * δ ∧
      (‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖) / d₂ ≤ (1 - θ) * δ := by
    have hs1 : Tendsto (fun n ↦ (‖β n - b‖ + ‖r₁‖ * ‖α n - a‖) / d₁) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero, zero_div] using
        ((hβ_err.add (hα_err.const_mul ‖r₁‖)).div_const d₁)
    have hs2 : Tendsto (fun n ↦ (‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖) / d₂) atTop (𝓝 0) := by
      simpa only [add_zero, zero_mul, zero_div] using
        ((hα_err.add (hβ_err.mul_const ‖r₂⁻¹‖)).div_const d₂)
    filter_upwards [hα_err.eventually (gt_mem_nhds hδ_pos), hβ_err.eventually (gt_mem_nhds hδ_pos),
      hs1.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hθ₁) hδ_pos)),
      hs2.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hθ₁) hδ_pos))] with n h1 h2 h3 h4
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevN
  let f : ℕ → K → K := fun n y ↦ -β n / (α n - y)
  have hden₁_ge : ∀ n, N ≤ n → ∀ y : K, ‖y - r₁‖ ≤ δ → d₁ ≤ ‖α n - y‖ := fun n hn y hy ↦ by
    have h1 := norm_add_le (a - y) (y - r₁); rw [sub_add_sub_cancel] at h1
    have h2 : ‖a - y‖ ≤ ‖α n - y‖ + ‖α n - a‖ := by
      simpa only [sub_sub_sub_cancel_left] using norm_sub_le (α n - y) (α n - a)
    rw [har₁] at h1; have := (hN n hn).1; dsimp [d₁]; linarith
  have hf_bound : ∀ n, N ≤ n → ∀ y : K, ‖y - r₁‖ ≤ δ →
      ‖f n y - r₁‖ ≤ d₁⁻¹ * (‖β n - b‖ + ‖r₁‖ * ‖α n - a‖) + θ * ‖y - r₁‖ := fun n hn y hy ↦ by
    have hne : α n - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hden₁_pos (hden₁_ge n hn y hy))
    have hdiff : f n y - r₁ = (-(β n - b) - r₁ * (α n - a) + r₁ * (y - r₁)) / (α n - y) := by
      dsimp only [f]; rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
      calc _ = -(β n - b) - r₁ * (α n - a) + r₁ * (y - r₁) - (b + r₁ * (a - r₁)) := by ring
        _ = _ := by rw [har₁, ← hprod]; ring
    have hnum : ‖-(β n - b) - r₁ * (α n - a) + r₁ * (y - r₁)‖ ≤
        (‖β n - b‖ + ‖r₁‖ * ‖α n - a‖) + ‖r₁‖ * ‖y - r₁‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans_eq (by rw [norm_neg, norm_mul])) (by rw [norm_mul]))
    calc _ = ‖-(β n - b) - r₁ * (α n - a) + r₁ * (y - r₁)‖ / ‖α n - y‖ := by rw [hdiff, norm_div]
      _ ≤ ((‖β n - b‖ + ‖r₁‖ * ‖α n - a‖) + ‖r₁‖ * ‖y - r₁‖) / d₁ :=
          div_le_div₀ (by positivity) hnum hden₁_pos (hden₁_ge n hn y hy)
      _ = d₁⁻¹ * (‖β n - b‖ + ‖r₁‖ * ‖α n - a‖) + (‖r₁‖ / d₁) * ‖y - r₁‖ := by ring
      _ ≤ _ := by gcongr
  have hmap₁ : ∀ n, N ≤ n → ∀ y : K, ‖y - r₁‖ ≤ δ → ‖f n y - r₁‖ ≤ δ := fun n hn y hy ↦ by
    have h1 := hf_bound n hn y hy; have := mul_le_mul_of_nonneg_left hy hθ₀
    have h2 : d₁⁻¹ * (‖β n - b‖ + ‖r₁‖ * ‖α n - a‖) ≤ (1 - θ) * δ := by
      simpa [div_eq_inv_mul] using (hN n hn).2.2.1
    linarith
  have hlip₁ : ∀ n, N ≤ n → ∀ y₁ y₂ : K, ‖y₁ - r₁‖ ≤ δ → ‖y₂ - r₁‖ ≤ δ →
      ∀ c : ℝ, 0 ≤ c → ‖y₁ - y₂‖ ≤ c * δ → ‖f n y₁ - f n y₂‖ ≤ (θ * c) * δ := by
    intro n hn y₁ y₂ hy₁ hy₂ c hc hyy
    have hge1 := hden₁_ge n hn y₁ hy₁; have hge2 := hden₁_ge n hn y₂ hy₂
    have hne1 : α n - y₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hden₁_pos hge1)
    have hne2 : α n - y₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hden₁_pos hge2)
    have hsub : f n y₁ - f n y₂ = -β n * (y₁ - y₂) / ((α n - y₁) * (α n - y₂)) := by
      dsimp only [f]; field_simp [hne1, hne2]; ring
    have hβb : ‖β n‖ ≤ ‖b‖ + δ := by
      have := norm_add_le b (β n - b); rw [add_sub_cancel] at this; linarith [(hN n hn).2.1]
    have hden_prod : d₁ ^ 2 ≤ ‖α n - y₁‖ * ‖α n - y₂‖ := by
      rw [sq]; exact mul_le_mul hge1 hge2 hden₁_pos.le (norm_nonneg _)
    calc _ = ‖β n‖ * ‖y₁ - y₂‖ / (‖α n - y₁‖ * ‖α n - y₂‖) := by
          rw [hsub, norm_div, norm_mul, norm_neg, norm_mul]
      _ ≤ (‖b‖ + δ) * (c * δ) / d₁ ^ 2 := by gcongr
      _ = ((‖b‖ + δ) / d₁ ^ 2) * (c * δ) := by ring
      _ ≤ _ := by rw [mul_assoc]; gcongr
  obtain ⟨ρ, hρ⟩ := exists_tail_backward_fixedPoint (E := K) (f := f) (u₀ := fun _ ↦ r₁)
    (M := fun _ ↦ δ) (N := N) (θ := θ) (fun _ _ ↦ hδ_pos.le) hθ₀ hθ₁ hmap₁ hlip₁
  have hρ_step : ∀ n, N ≤ n →
      ‖ρ n - r₁‖ ≤ d₁⁻¹ * (‖β n - b‖ + ‖r₁‖ * ‖α n - a‖) + θ * ‖ρ (n + 1) - r₁‖ :=
    fun n hn ↦ by rw [(hρ n hn).2]; exact hf_bound n hn _ (hρ (n + 1) (Nat.le_succ_of_le hn)).1
  have hρ_tend : Tendsto ρ atTop (𝓝 r₁) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_of_le_add_mul (fun _ _ ↦ norm_nonneg _) hρ_step (fun n hn ↦ (hρ n hn).1)
      hθ₀ hθ₁ (by simpa using ((hβ_err.add (hα_err.const_mul ‖r₁‖)).const_mul d₁⁻¹)))
  let τ : ℕ → K := Nat.rec r₂⁻¹ (fun n t ↦ if N ≤ n then (α n + β n * t)⁻¹ else r₂⁻¹)
  have hτ_succ_ge : ∀ n, N ≤ n → τ (n + 1) = (α n + β n * τ n)⁻¹ := fun n hn ↦ by
    change (if N ≤ n then (α n + β n * τ n)⁻¹ else r₂⁻¹) = _; simp [hn]
  have hτ_N : τ N = r₂⁻¹ := by
    cases N with | zero => rfl | succ k => change (if k + 1 ≤ k then _ else r₂⁻¹) = r₂⁻¹; simp
  have hτ_step : ∀ n, N ≤ n → ∀ t : K, ‖t - r₂⁻¹‖ ≤ δ → α n + β n * t ≠ 0 ∧
      ‖(α n + β n * t)⁻¹ - r₂⁻¹‖ ≤ d₂⁻¹ * (‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖) + θ * ‖t - r₂⁻¹‖ := by
    intro n hn t ht; have hαn := (hN n hn).1; have hβn := (hN n hn).2.1
    have hβ_norm : ‖β n‖ ≤ ‖b‖ + δ := by
      have := norm_add_le b (β n - b); rw [add_sub_cancel] at this; linarith
    have hid₀ : (α n + β n * t) - r₂ = (α n - a) + (β n - b) * r₂⁻¹ + β n * (t - r₂⁻¹) := by
      calc _ = (α n - a) + (β n - b) * r₂⁻¹ + β n * (t - r₂⁻¹) + (a + b * r₂⁻¹ - r₂) := by ring
        _ = _ := by rw [← hsum, ← hprod]; field_simp [hr₂_ne]; ring
    have hdiff_le : ‖(α n + β n * t) - r₂‖ ≤ δ * (1 + ‖r₂⁻¹‖ + ‖b‖ + δ) := by
      have htri : ‖(α n + β n * t) - r₂‖ ≤ ‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖ + ‖β n‖ * ‖t - r₂⁻¹‖ := by
        rw [hid₀]; exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq
          (by rw [norm_mul])) (by rw [norm_mul]))
      nlinarith [mul_le_mul_of_nonneg_right hβ_norm (norm_nonneg (t - r₂⁻¹)),
        mul_le_mul_of_nonneg_left ht (add_nonneg (norm_nonneg b) hδ_pos.le)]
    have hden_ge : M_den δ ≤ ‖α n + β n * t‖ := by
      have := norm_sub_le (α n + β n * t) ((α n + β n * t) - r₂)
      rw [sub_sub_cancel] at this; dsimp [M_den]; linarith
    have hne : α n + β n * t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hden₂_pos hden_ge)
    refine ⟨hne, ?_⟩
    have hid : (α n + β n * t)⁻¹ - r₂⁻¹ =
        (-(α n - a) - (β n - b) * r₂⁻¹ - β n * (t - r₂⁻¹)) / ((α n + β n * t) * r₂) := by
      rw [eq_div_iff (mul_ne_zero hne hr₂_ne)]
      calc _ = r₂ - (α n + β n * t) := by field_simp [hne, hr₂_ne]
        _ = -((α n + β n * t) - r₂) := by ring
        _ = _ := by rw [hid₀]; ring
    have hnum : ‖-(α n - a) - (β n - b) * r₂⁻¹ - β n * (t - r₂⁻¹)‖ ≤
        (‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖) + (‖b‖ + δ) * ‖t - r₂⁻¹‖ := by
      have htri : ‖-(α n - a) - (β n - b) * r₂⁻¹ - β n * (t - r₂⁻¹)‖ ≤
          ‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖ + ‖β n‖ * ‖t - r₂⁻¹‖ :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans_eq (by rw [norm_neg, norm_mul])) (by rw [norm_mul]))
      exact htri.trans (by gcongr)
    have hden_prod : d₂ ≤ ‖α n + β n * t‖ * ‖r₂‖ := mul_le_mul_of_nonneg_right hden_ge hr₂_pos.le
    calc _ = ‖-(α n - a) - (β n - b) * r₂⁻¹ - β n * (t - r₂⁻¹)‖ / (‖α n + β n * t‖ * ‖r₂‖) := by
          rw [hid, norm_div, norm_mul]
      _ ≤ ((‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖) + (‖b‖ + δ) * ‖t - r₂⁻¹‖) / d₂ :=
          div_le_div₀ (by positivity) hnum hd₂_pos hden_prod
      _ = d₂⁻¹ * (‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖) + ((‖b‖ + δ) / d₂) * ‖t - r₂⁻¹‖ := by ring
      _ ≤ _ := by gcongr
  have hτ_box : ∀ n, N ≤ n → ‖τ n - r₂⁻¹‖ ≤ δ := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; induction m with
    | zero => simp [hτ_N, hδ_pos.le]
    | succ m ih =>
      have hNm := Nat.le_add_right N m; rw [Nat.add_succ, hτ_succ_ge (N + m) hNm]
      have hst := (hτ_step (N + m) hNm (τ (N + m)) (ih hNm)).2
      have h1 : d₂⁻¹ * (‖α (N + m) - a‖ + ‖β (N + m) - b‖ * ‖r₂⁻¹‖) ≤ (1 - θ) * δ := by
        simpa [div_eq_inv_mul] using (hN (N + m) hNm).2.2.2
      have := mul_le_mul_of_nonneg_left (ih hNm) hθ₀; linarith
  have hτ_props : ∀ n, N ≤ n →
      τ n ≠ 0 ∧ α n + β n * τ n ≠ 0 ∧ τ (n + 1) = (α n + β n * τ n)⁻¹ := fun n hn ↦ by
    have h := norm_sub_norm_le r₂⁻¹ (τ n); rw [norm_sub_rev] at h
    exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by linarith : (0 : ℝ) < ‖r₂⁻¹‖ - δ)
      (by linarith [hτ_box n hn])), (hτ_step n hn (τ n) (hτ_box n hn)).1, hτ_succ_ge n hn⟩
  have hτ_err_step : ∀ n, N ≤ n →
      ‖τ (n + 1) - r₂⁻¹‖ ≤ d₂⁻¹ * (‖α n - a‖ + ‖β n - b‖ * ‖r₂⁻¹‖) + θ * ‖τ n - r₂⁻¹‖ :=
    fun n hn ↦ by rw [hτ_succ_ge n hn]; exact (hτ_step n hn (τ n) (hτ_box n hn)).2
  have hτ_tend : Tendsto τ atTop (𝓝 r₂⁻¹) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_of_succ_le_add_mul (fun _ _ ↦ norm_nonneg _) hτ_err_step hτ_box hθ₀ hθ₁
      (by simpa using ((hα_err.add (hβ_err.mul_const ‖r₂⁻¹‖)).const_mul d₂⁻¹)))
  let ψ₀ : ℕ → K := Nat.rec 1 (fun n y ↦ if N ≤ n then ρ n * y else 1)
  let u₀ : ℕ → K := Nat.rec 1 (fun n y ↦ if N ≤ n then (τ n)⁻¹ * y else 1)
  have hψ₀_N : ψ₀ N = 1 := by cases N with | zero => rfl | succ k => simp [ψ₀]
  have hu₀_N : u₀ N = 1 := by cases N with | zero => rfl | succ k => simp [u₀]
  have hψ₀_succ : ∀ n, N ≤ n → ψ₀ (n + 1) = ρ n * ψ₀ n := fun n hn ↦ by simp [ψ₀, hn]
  have hu₀_succ : ∀ n, N ≤ n → u₀ (n + 1) = (τ n)⁻¹ * u₀ n := fun n hn ↦ by simp [u₀, hn]
  have hρ_eq : ∀ n, N ≤ n → α n - ρ (n + 1) ≠ 0 ∧ ρ n = -β n / (α n - ρ (n + 1)) := fun n hn ↦
    ⟨norm_pos_iff.mp (lt_of_lt_of_le hden₁_pos
      (hden₁_ge n hn (ρ (n + 1)) (hρ (n + 1) (by omega)).1)), (hρ n hn).2⟩
  have hψ₀_sol : IsOrderTwoSolFrom α β N ψ₀ := fun n hn ↦ by
    obtain ⟨hne, hrec⟩ := hρ_eq n hn
    have hmul : ρ (n + 1) * ρ n = α n * ρ n + β n := by rw [hrec]; field_simp [hne]; ring
    rw [hψ₀_succ (n + 1) (Nat.le_succ_of_le hn), hψ₀_succ n hn, ← mul_assoc, hmul, add_mul,
      mul_assoc]
  have hu₀_sol : IsOrderTwoSolFrom α β N u₀ := fun n hn ↦ by
    obtain ⟨hτn, _, hτn1⟩ := hτ_props n hn
    rw [hu₀_succ (n + 1) (Nat.le_succ_of_le hn), hτn1, inv_inv, hu₀_succ n hn, add_mul, mul_assoc,
      mul_inv_cancel_left₀ hτn]
  have hu₀_nz : ∀ n, N ≤ n → u₀ n ≠ 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; induction m with
    | zero => simp [hu₀_N]
    | succ m ih =>
      rw [Nat.add_succ, hu₀_succ _ (Nat.le_add_right N m)]
      exact mul_ne_zero (inv_ne_zero (hτ_props (N + m) (Nat.le_add_right N m)).1)
        (ih (Nat.le_add_right N m))
  have hψ₀_nz : (r₁ ≠ 0 ∨ ∀ n, N ≤ n → β n ≠ 0) → ∀ n, N ≤ n → ψ₀ n ≠ 0 := fun hcond n hn ↦ by
    have hρ_nz : ∀ k, N ≤ k → ρ k ≠ 0 := fun k hk ↦ by
      rcases hcond with hr₁ | hβk
      · have h := norm_sub_norm_le r₁ (ρ k); rw [norm_sub_rev] at h
        exact norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr (hδ_r₁ hr₁)) (by linarith [(hρ k hk).1]))
      · obtain ⟨hne, hrec⟩ := hρ_eq k hk; rw [hrec]
        exact div_ne_zero (neg_ne_zero.mpr (hβk k hk)) hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; induction m with
    | zero => simp [hψ₀_N]
    | succ m ih =>
      rw [Nat.add_succ, hψ₀_succ _ (Nat.le_add_right N m)]
      exact mul_ne_zero (hρ_nz (N + m) (Nat.le_add_right N m)) (ih (Nat.le_add_right N m))
  have hdiv_tend : Tendsto (fun n ↦ ψ₀ n / u₀ n) atTop (𝓝 0) := by
    let γ := R₁ / R₂
    have hstep_norm : ∀ m : ℕ, ‖ψ₀ (N + m) / u₀ (N + m)‖ ≤ γ ^ m := fun m ↦ by
      induction m with
      | zero => simp [hψ₀_N, hu₀_N]
      | succ m ih =>
        have hNm := Nat.le_add_right N m; rw [Nat.add_succ, hψ₀_succ _ hNm, hu₀_succ _ hNm]
        have hρ_le : ‖ρ (N + m)‖ ≤ R₁ := by
          have := norm_add_le r₁ (ρ (N + m) - r₁); rw [add_sub_cancel] at this
          linarith [(hρ (N + m) hNm).1]
        have hτ_le : ‖τ (N + m)‖ ≤ R₂⁻¹ := by
          have := norm_add_le r₂⁻¹ (τ (N + m) - r₂⁻¹); rw [add_sub_cancel, norm_inv] at this
          linarith [hτ_box (N + m) hNm]
        calc _ = ‖ρ (N + m)‖ * ‖τ (N + m)‖ * ‖ψ₀ (N + m) / u₀ (N + m)‖ := by
              rw [norm_div, norm_mul, norm_mul, norm_inv, div_eq_mul_inv, mul_inv, inv_inv,
                norm_div, div_eq_mul_inv]; ring
          _ ≤ R₁ * R₂⁻¹ * γ ^ m := by gcongr
          _ = γ ^ (m + 1) := by rw [pow_succ', ← div_eq_mul_inv]
    rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat N]
    simpa only [sub_zero] using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (lt_of_le_of_lt (norm_nonneg r₁)
        hr₁_lt_R₁).le hR₂_pos.le) ((div_lt_one hR₂_pos).mpr hR₁_lt))
      (fun _ ↦ norm_nonneg _) (fun m ↦ by simpa only [Nat.add_comm] using hstep_norm m)
  exact ⟨N, ρ, τ, ψ₀, u₀, θ, d₁⁻¹, d₂⁻¹, hθ₀, hθ₁, inv_pos.mpr hden₁_pos, inv_pos.mpr hd₂_pos,
    hψ₀_sol, hu₀_sol, hψ₀_N, hu₀_N, hψ₀_succ, hu₀_succ, hρ_eq, hτ_props, hρ_tend, hτ_tend,
    hdiv_tend, hρ_step, hτ_err_step, hψ₀_nz, hu₀_nz⟩

/-- **Second-order Poincaré–Perron theorem (tail basis)**: for
`x (n + 2) = α n * x (n + 1) + β n * x n` with `α n → a`, `β n → b`, and roots `r₁ + r₂ = a`,
`-(r₁ * r₂) = b` satisfying `‖r₁‖ < ‖r₂‖` (including `r₁ = 0`), there exists a tail basis `(ψ₀, u₀)`
with `ψ₀ (n + 1) = ρ n * ψ₀ n` (`ρ n → r₁`), `u₀ (n + 1) / u₀ n → r₂`, and `ψ₀ n / u₀ n → 0`. -/
theorem exists_poincare_perron_tail {K : Type*} [NormedField K] [CompleteSpace K]
    {α β : ℕ → K} {a b r₁ r₂ : K}
    (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b))
    (hsum : r₁ + r₂ = a) (hprod : -(r₁ * r₂) = b) (hr : ‖r₁‖ < ‖r₂‖) :
    ∃ (N : ℕ) (ψ₀ u₀ : ℕ → K),
      IsOrderTwoSolFrom α β N ψ₀ ∧ IsOrderTwoSolFrom α β N u₀ ∧ ψ₀ N ≠ 0 ∧
      (∃ ρ : ℕ → K, Tendsto ρ atTop (𝓝 r₁) ∧ (∀ n : ℕ, N ≤ n → ψ₀ (n + 1) = ρ n * ψ₀ n) ∧
        (∀ n : ℕ, N ≤ n → α n - ρ (n + 1) ≠ 0 ∧ ρ n = -β n / (α n - ρ (n + 1))) ∧
        ((r₁ ≠ 0 ∨ ∀ n : ℕ, N ≤ n → β n ≠ 0) → ∀ n : ℕ, N ≤ n → ψ₀ n ≠ 0)) ∧
      (∀ n : ℕ, N ≤ n → u₀ n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ u₀ (n + 1) / u₀ n) atTop (𝓝 r₂) ∧
      Tendsto (fun n : ℕ ↦ ψ₀ n / u₀ n) atTop (𝓝 0) ∧
      ((∀ k < N, β k ≠ 0) → IsMinimalSol α β (extendFromTail α β N ψ₀)) := by
  obtain ⟨N, ρ, τ, ψ₀, u₀, _, _, _, _, _, _, _, hψ₀_sol, hu₀_sol, hψ₀_N, _, hψ₀_succ, hu₀_succ,
    hρ_eq, _, hρ_tend, hτ_tend, hdiv_tend, _, _, hψ₀_nz, hu₀_nz⟩ :=
    poincare_perron_core hα hβ hsum hprod hr
  have hr₂_ne : r₂ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg r₁) hr)
  have hu₀_ratio : Tendsto (fun n : ℕ ↦ u₀ (n + 1) / u₀ n) atTop (𝓝 r₂) := by
    have hτ_inv : Tendsto (fun n ↦ (τ n)⁻¹) atTop (𝓝 r₂) := by
      simpa only [inv_inv] using hτ_tend.inv₀ (inv_ne_zero hr₂_ne)
    refine hτ_inv.congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
    rw [hu₀_succ n hn, mul_div_cancel_right₀ _ (hu₀_nz n hn)]
  refine ⟨N, ψ₀, u₀, hψ₀_sol, hu₀_sol, by simp [hψ₀_N],
    ⟨ρ, hρ_tend, hψ₀_succ, hρ_eq, hψ₀_nz⟩, hu₀_nz, hu₀_ratio, hdiv_tend, fun hβk ↦
      isMinimalSol_extendFromTail hβk hψ₀_sol hu₀_sol ⟨N, le_rfl, by simp [hψ₀_N]⟩
        (eventually_atTop.mpr ⟨N, hu₀_nz⟩) hdiv_tend⟩

/-- **Second-order Poincaré–Perron theorem (global minimal solution)**: when `‖r₁‖ < ‖r₂‖` and
`∀ n, β n ≠ 0`, backward tail extension produces a global minimal solution `ψ` with
`ψ (n + 1) / ψ n → r₁` (even when `r₁ = 0`). -/
theorem exists_poincare_perron_minimal {K : Type*} [NormedField K] [CompleteSpace K]
    {α β : ℕ → K} {a b r₁ r₂ : K}
    (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b))
    (hsum : r₁ + r₂ = a) (hprod : -(r₁ * r₂) = b) (hr : ‖r₁‖ < ‖r₂‖)
    (hβ_nz : ∀ n : ℕ, β n ≠ 0) :
    ∃ ψ : ℕ → K, IsMinimalSol α β ψ ∧ (∀ᶠ n in atTop, ψ n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ (n + 1) / ψ n) atTop (𝓝 r₁) := by
  obtain ⟨N, ψ₀, _, _, _, _, ⟨ρ, hρ_tend, hψ₀_succ, _, hψ₀_nz⟩, _, _, _, hmin⟩ :=
    exists_poincare_perron_tail hα hβ hsum hprod hr
  let ψ := extendFromTail α β N ψ₀
  have hψ_nz : ∀ n, N ≤ n → ψ n ≠ 0 := fun n hn ↦ by
    dsimp only [ψ]; rw [extendFromTail_eq_of_le α β N ψ₀ hn]
    exact hψ₀_nz (Or.inr fun k _ ↦ hβ_nz k) n hn
  have hψ_ratio : Tendsto (fun n ↦ ψ (n + 1) / ψ n) atTop (𝓝 r₁) := by
    refine hρ_tend.congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
    dsimp only [ψ]; rw [extendFromTail_eq_of_le α β N ψ₀ (Nat.le_succ_of_le hn),
      extendFromTail_eq_of_le α β N ψ₀ hn, hψ₀_succ n hn, mul_div_cancel_right₀ _
        (by simpa [ψ, extendFromTail_eq_of_le α β N ψ₀ hn] using hψ_nz n hn)]
  exact ⟨ψ, hmin fun k _ ↦ hβ_nz k, eventually_atTop.mpr ⟨N, hψ_nz⟩, hψ_ratio⟩

end PoincarePerron

/-! ### 3. `ℓ¹` and `ℓ²` Levinson–Elaydi asymptotic product formulas -/

section LevinsonElaydi

private lemma summable_inv_sub_of_norm_mul_pow {K : Type*} [NormedField K]
    {τ : ℕ → K} {r : K} {N : ℕ} (p : ℕ) (hr : r ≠ 0)
    (hτ_tend : Tendsto τ atTop (𝓝 r⁻¹)) (hτ_nz : ∀ n, N ≤ n → τ n ≠ 0)
    (hτ_sum : Summable fun n ↦ ‖τ n - r⁻¹‖ ^ p) :
    Summable fun n ↦ ‖(τ n)⁻¹ - r‖ ^ p := by
  have hev : ∀ᶠ n in atTop, ‖‖(τ n)⁻¹ - r‖ ^ p‖ ≤ (2 * ‖r‖ ^ 2) ^ p * ‖τ n - r⁻¹‖ ^ p := by
    filter_upwards [eventually_ge_atTop N, hτ_tend.norm.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr (inv_ne_zero hr))))] with n hn hlo
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    have hid : (τ n)⁻¹ - r = -(r * (τ n - r⁻¹)) / τ n := by field_simp [hτ_nz n hn, hr]; ring
    have hnorm : ‖(τ n)⁻¹ - r‖ ≤ (2 * ‖r‖ ^ 2) * ‖τ n - r⁻¹‖ := by
      rw [hid, norm_div, norm_neg, norm_mul]
      refine (div_le_div_of_nonneg_left (by positivity)
        (half_pos (norm_pos_iff.mpr (inv_ne_zero hr))) hlo.le).trans_eq ?_
      rw [norm_inv, sq]; field_simp [(norm_pos_iff.mpr hr).ne']
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm p
  exact Summable.of_norm_bounded_eventually_nat (hτ_sum.mul_left ((2 * ‖r‖ ^ 2) ^ p)) hev

/-- **Levinson–Elaydi `ℓ¹` asymptotic theorem**: when `‖r₁‖ < ‖r₂‖`, `r₁ ≠ 0`, and
`∑ ‖α n - a‖ < ∞`, `∑ ‖β n - b‖ < ∞`, the Poincaré–Perron basis satisfies
`ψ₀ n / r₁ ^ n → c₁ ≠ 0` and `u₀ n / r₂ ^ n → c₂ ≠ 0`. -/
theorem exists_asymptotic_pow_of_summable {K : Type*} [NormedField K] [CompleteSpace K]
    {α β : ℕ → K} {a b r₁ r₂ : K}
    (hsum : r₁ + r₂ = a) (hprod : -(r₁ * r₂) = b) (hr : ‖r₁‖ < ‖r₂‖) (hr₁ : r₁ ≠ 0)
    (hα : Summable fun n : ℕ ↦ ‖α n - a‖) (hβ : Summable fun n : ℕ ↦ ‖β n - b‖) :
    ∃ (N : ℕ) (ψ₀ u₀ : ℕ → K) (c₁ c₂ : K), c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      IsOrderTwoSolFrom α β N ψ₀ ∧ IsOrderTwoSolFrom α β N u₀ ∧
      (∀ n : ℕ, N ≤ n → ψ₀ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u₀ n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ₀ n / r₁ ^ n) atTop (𝓝 c₁) ∧
      Tendsto (fun n : ℕ ↦ u₀ n / r₂ ^ n) atTop (𝓝 c₂) ∧
      Tendsto (fun n : ℕ ↦ ψ₀ n / u₀ n) atTop (𝓝 0) ∧
      ((∀ k < N, β k ≠ 0) → IsMinimalSol α β (extendFromTail α β N ψ₀)) := by
  obtain ⟨N, ρ, τ, ψ₀, u₀, θ, C₁, C₂, hθ₀, hθ₁, _, _, hψ₀_sol, hu₀_sol, hψ₀_N, hu₀_N,
    hψ₀_succ, hu₀_succ, _, hτ_props, hρ_tend, hτ_tend, hdiv_tend, hρ_step, hτ_step,
    hψ₀_nz_imp, hu₀_nz⟩ := poincare_perron_core
      (tendsto_iff_norm_sub_tendsto_zero.mpr hα.tendsto_atTop_zero)
      (tendsto_iff_norm_sub_tendsto_zero.mpr hβ.tendsto_atTop_zero) hsum hprod hr
  have hr₂_ne : r₂ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg r₁) hr)
  have hψ₀_nz := hψ₀_nz_imp (Or.inl hr₁)
  have hρ_sum : Summable fun n ↦ ‖ρ n - r₁‖ := by
    obtain ⟨M, hM⟩ := bdd_norm_sub_of_tendsto hρ_tend
    exact summable_of_le_add_mul (fun _ _ ↦ norm_nonneg _) hρ_step (fun n _ ↦ hM n) hθ₀ hθ₁
      (fun _ _ ↦ by positivity) ((hβ.add (hα.mul_left ‖r₁‖)).mul_left C₁)
  have hτ_sum : Summable fun n ↦ ‖τ n - r₂⁻¹‖ :=
    summable_of_succ_le_add_mul (fun _ _ ↦ norm_nonneg _) hτ_step hθ₀ hθ₁
      (fun _ _ ↦ by positivity) ((hα.add (hβ.mul_right ‖r₂⁻¹‖)).mul_left C₂)
  let e₁ : ℕ → K := fun n ↦ (ρ n - r₁) / r₁; let e₂ : ℕ → K := fun n ↦ ((τ n)⁻¹ - r₂) / r₂
  have he₁_nz : ∀ k, N ≤ k → 1 + e₁ k ≠ 0 := fun k hk ↦ by
    have hρk := left_ne_zero_of_mul (by rw [← hψ₀_succ k hk]; exact hψ₀_nz (k + 1) (by omega))
    rw [show 1 + e₁ k = ρ k / r₁ by dsimp [e₁]; field_simp [hr₁]; ring]; exact div_ne_zero hρk hr₁
  obtain ⟨L₁, hL₁_tend, hL₁_nz⟩ := tendsto_div_prod_of_ratio_summable (u := ψ₀)
    (b := fun _ ↦ r₁) (e := e₁) (fun _ _ ↦ hr₁)
    (by simpa only [e₁, norm_div] using hρ_sum.div_const ‖r₁‖) fun k hk ↦ by
      rw [hψ₀_succ k hk]; simp only [e₁]; field_simp [hr₁]; ring
  have hτ_inv_sum : Summable fun n ↦ ‖(τ n)⁻¹ - r₂‖ := by
    simpa only [pow_one] using summable_inv_sub_of_norm_mul_pow 1 hr₂_ne hτ_tend
      (fun n hn ↦ (hτ_props n hn).1) (by simpa only [pow_one] using hτ_sum)
  have he₂_nz : ∀ k, N ≤ k → 1 + e₂ k ≠ 0 := fun k hk ↦ by
    rw [show 1 + e₂ k = (τ k)⁻¹ / r₂ by dsimp [e₂]; field_simp [hr₂_ne]; ring]
    exact div_ne_zero (inv_ne_zero (hτ_props k hk).1) hr₂_ne
  obtain ⟨L₂, hL₂_tend, hL₂_nz⟩ := tendsto_div_prod_of_ratio_summable (u := u₀)
    (b := fun _ ↦ r₂) (e := e₂) (fun _ _ ↦ hr₂_ne)
    (by simpa only [e₂, norm_div] using hτ_inv_sum.div_const ‖r₂‖) fun k hk ↦ by
      rw [hu₀_succ k hk]; simp only [e₂]; field_simp [hr₂_ne]; ring
  refine ⟨N, ψ₀, u₀, L₁ / r₁ ^ N, L₂ / r₂ ^ N,
    div_ne_zero (hL₁_nz (by simp [hψ₀_N]) he₁_nz) (pow_ne_zero N hr₁),
    div_ne_zero (hL₂_nz (by simp [hu₀_N]) he₂_nz) (pow_ne_zero N hr₂_ne),
    hψ₀_sol, hu₀_sol, hψ₀_nz, hu₀_nz, ?_, ?_, hdiv_tend, fun hβk ↦
      isMinimalSol_extendFromTail hβk hψ₀_sol hu₀_sol ⟨N, le_rfl, by simp [hψ₀_N]⟩
        (eventually_atTop.mpr ⟨N, hu₀_nz⟩) hdiv_tend⟩
  · refine (hL₁_tend.div_const (r₁ ^ N)).congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
    rw [Finset.prod_const, Nat.card_Ico, div_div, ← pow_add, Nat.sub_add_cancel hn]
  · refine (hL₂_tend.div_const (r₂ ^ N)).congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
    rw [Finset.prod_const, Nat.card_Ico, div_div, ← pow_add, Nat.sub_add_cancel hn]

private lemma summable_norm_mul_of_sq {K : Type*} [NormedField K] {u v : ℕ → K}
    (hu : Summable fun n ↦ ‖u n‖ ^ 2) (hv : Summable fun n ↦ ‖v n‖ ^ 2) :
    Summable fun n ↦ ‖u n * v n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [norm_mul]; nlinarith [sq_nonneg (‖u n‖ - ‖v n‖)]) ((hu.add hv).div_const 2)

private lemma summable_norm_sub_sq {K : Type*} [NormedField K] {u v : ℕ → K}
    (hu : Summable fun n ↦ ‖u n‖ ^ 2) (hv : Summable fun n ↦ ‖v n‖ ^ 2) :
    Summable fun n ↦ ‖u n - v n‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) ((hu.add hv).mul_left 2)
  have := norm_sub_le (u n) (v n); have := norm_nonneg (u n - v n)
  nlinarith [sq_nonneg (‖u n‖ - ‖v n‖)]

private lemma summable_linear_sq {K : Type*} [NormedField K] {u v : ℕ → K} (c : K) (C : ℝ)
    (hu : Summable fun n ↦ ‖u n‖ ^ 2) (hv : Summable fun n ↦ ‖v n‖ ^ 2) :
    Summable fun n ↦ (C * (‖u n‖ + ‖c‖ * ‖v n‖)) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
    have h1 : (‖u n‖ + ‖c‖ * ‖v n‖) ^ 2 ≤ 2 * (‖u n‖ ^ 2 + (‖c‖ * ‖v n‖) ^ 2) := by
      nlinarith [sq_nonneg (‖u n‖ - ‖c‖ * ‖v n‖)]
    nlinarith [sq_nonneg C]) ((hu.add (hv.mul_left (‖c‖ ^ 2))).mul_left (2 * C ^ 2))

private lemma summable_div_linear_sq {K : Type*} [NormedField K] {u v : ℕ → K} (c d : K)
    (hu : Summable fun n ↦ ‖u n‖ ^ 2) (hv : Summable fun n ↦ ‖v n‖ ^ 2) :
    Summable fun n ↦ ‖(u n + c * v n) / d‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
    rw [norm_div, div_eq_inv_mul, mul_pow]
    have := norm_add_le (u n) (c * v n); rw [norm_mul] at this; have := norm_nonneg (u n + c * v n)
    calc _ ≤ ‖d‖⁻¹ ^ 2 * (‖u n‖ + ‖c‖ * ‖v n‖) ^ 2 := by gcongr
      _ = _ := by ring) (summable_linear_sq c (‖d‖⁻¹) hu hv)

private lemma summable_eta_of_sq {K : Type*} [NormedField K]
    (δ_seq s b μ α_err : ℕ → K) (r d sgn : K) (N : ℕ)
    (hr : r ≠ 0) (hd : d ≠ 0) (hsgn : ‖sgn‖ ≤ 1) (hb_lo : ∀ k, N ≤ k → ‖r‖ / 2 ≤ ‖b k‖)
    (hδ_sq : Summable fun k ↦ ‖δ_seq k‖ ^ 2) (hs_sq : Summable fun k ↦ ‖s k‖ ^ 2)
    (hμ_sq : Summable fun k ↦ ‖μ k‖ ^ 2) (hα : Summable fun k ↦ ‖α_err k‖ ^ 2) :
    Summable fun k ↦ ‖if N ≤ k then -δ_seq k * (s k - s (k + 1)) * (r / b k) +
      sgn * (μ k * (α_err k - μ (k + 1))) / (b k * d) else 0‖ := by
  have hδs := summable_norm_mul_of_sq hδ_sq
    (summable_norm_sub_sq hs_sq ((summable_nat_add_iff 1).mpr hs_sq))
  have hQ := summable_norm_mul_of_sq hμ_sq
    (summable_norm_sub_sq hα ((summable_nat_add_iff 1).mpr hμ_sq))
  have hev : ∀ᶠ k in atTop,
      ‖if N ≤ k then -δ_seq k * (s k - s (k + 1)) * (r / b k) +
        sgn * (μ k * (α_err k - μ (k + 1))) / (b k * d) else 0‖ ≤
        2 * ‖δ_seq k * (s k - s (k + 1))‖ +
          2 / (‖r‖ * ‖d‖) * ‖μ k * (α_err k - μ (k + 1))‖ := by
    filter_upwards [eventually_ge_atTop N] with k hk
    have hbk := hb_lo k hk; have hr_pos := norm_pos_iff.mpr hr; have hd_pos := norm_pos_iff.mpr hd
    have hr_bd : ‖r / b k‖ ≤ 2 := by
      rw [norm_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hr_pos) hbk).trans_eq
        (by field_simp [hr_pos.ne'])
    have hQ_bd : ‖sgn * (μ k * (α_err k - μ (k + 1))) / (b k * d)‖ ≤
        2 / (‖r‖ * ‖d‖) * ‖μ k * (α_err k - μ (k + 1))‖ := by
      rw [norm_div (sgn * _), norm_mul sgn, norm_mul (b k)]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hsgn (norm_nonneg _))
        (mul_pos (half_pos hr_pos) hd_pos)
        (mul_le_mul_of_nonneg_right hbk (norm_nonneg _))).trans_eq (by ring)
    simp only [hk, ↓reduceIte]
    have htri : ‖-δ_seq k * (s k - s (k + 1)) * (r / b k) +
        sgn * (μ k * (α_err k - μ (k + 1))) / (b k * d)‖ ≤
        ‖δ_seq k * (s k - s (k + 1))‖ * ‖r / b k‖ +
          ‖sgn * (μ k * (α_err k - μ (k + 1))) / (b k * d)‖ := by
      calc _ ≤ ‖-δ_seq k * (s k - s (k + 1)) * (r / b k)‖ +
            ‖sgn * (μ k * (α_err k - μ (k + 1))) / (b k * d)‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, neg_mul, norm_neg]
    exact htri.trans ((add_le_add (mul_le_mul_of_nonneg_left hr_bd (norm_nonneg _)) hQ_bd).trans_eq
      (by ring))
  exact Summable.of_norm_bounded_eventually_nat
    ((hδs.mul_left 2).add (hQ.mul_left (2 / (‖r‖ * ‖d‖))))
    (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hev)

private lemma tendsto_div_prod_of_telescoping_sq {K : Type*} [NormedField K] [CompleteSpace K]
    (u ρ' b s η : ℕ → K) (N : ℕ)
    (hrec : ∀ k, N ≤ k → u (k + 1) = ρ' k * u k) (huN : u N ≠ 0)
    (hρ'_nz : ∀ k, N ≤ k → ρ' k ≠ 0) (hb_nz : ∀ k, N ≤ k → b k ≠ 0)
    (hs_nz : ∀ k, N ≤ k → 1 + s k ≠ 0) (hs_tend : Tendsto s atTop (𝓝 0))
    (hs_sq : Summable fun k ↦ ‖s k‖ ^ 2) (hη_sum : Summable fun k ↦ ‖η k‖)
    (hratio : ∀ k, N ≤ k → ρ' k / b k = 1 + (s k - s (k + 1)) + η k) :
    ∃ L : K, L ≠ 0 ∧ Tendsto (fun n ↦ u n / ∏ k ∈ Finset.Ico N n, b k) atTop (𝓝 L) := by
  let v : ℕ → K := fun k ↦ (1 + s k) * u k
  let e : ℕ → K := fun k ↦
    if N ≤ k then (s (k + 1) * (s k - s (k + 1)) + (1 + s (k + 1)) * η k) / (1 + s k) else 0
  have hss := summable_norm_mul_of_sq ((summable_nat_add_iff 1).mpr hs_sq)
    (summable_norm_sub_sq hs_sq ((summable_nat_add_iff 1).mpr hs_sq))
  have he_sum : Summable fun k ↦ ‖e k‖ := by
    have h1s : Tendsto (fun k ↦ ‖1 + s k‖) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : K)).add hs_tend).norm
    have hM : ∀ᶠ k in atTop, ‖e k‖ ≤ 2 * ‖s (k + 1) * (s k - s (k + 1))‖ + 4 * ‖η k‖ := by
      filter_upwards [eventually_ge_atTop N,
        h1s.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
        (h1s.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))]
        with k hk hlo hhi
      simp only [e, hk, ↓reduceIte, norm_div]
      have hnum : ‖s (k + 1) * (s k - s (k + 1)) + (1 + s (k + 1)) * η k‖ ≤
          ‖s (k + 1) * (s k - s (k + 1))‖ + 2 * ‖η k‖ := by
        calc _ ≤ ‖s (k + 1) * (s k - s (k + 1))‖ + ‖(1 + s (k + 1)) * η k‖ := norm_add_le _ _
          _ = ‖s (k + 1) * (s k - s (k + 1))‖ + ‖1 + s (k + 1)‖ * ‖η k‖ := by
              rw [norm_mul ((1 : K) + _)]
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (by simpa only [Function.comp_apply] using hhi.le) (norm_nonneg _))
      exact (div_le_div₀ (by positivity) hnum (by norm_num) hlo.le).trans_eq (by ring)
    exact Summable.of_norm_bounded_eventually_nat ((hss.mul_left 2).add (hη_sum.mul_left 4))
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM)
  have he_eq : ∀ k, N ≤ k → 1 + e k = (1 + s (k + 1)) * (ρ' k / b k) / (1 + s k) := fun k hk ↦ by
    have hsk := hs_nz k hk; simp only [e, hk, ↓reduceIte, hratio k hk]; field_simp [hsk]; ring
  have hv_rec : ∀ k, N ≤ k → v (k + 1) = b k * (1 + e k) * v k := fun k hk ↦ by
    dsimp only [v]; rw [he_eq k hk, hrec k hk]; field_simp [hb_nz k hk, hs_nz k hk]
  have he_nz : ∀ k, N ≤ k → 1 + e k ≠ 0 := fun k hk ↦ by
    rw [he_eq k hk]; exact div_ne_zero (mul_ne_zero (hs_nz (k + 1) (Nat.le_succ_of_le hk))
      (div_ne_zero (hρ'_nz k hk) (hb_nz k hk))) (hs_nz k hk)
  obtain ⟨L, hL_tend, hL_nz⟩ := tendsto_div_prod_of_ratio_summable (u := v) (b := b)
    (e := e) hb_nz he_sum hv_rec
  refine ⟨L, hL_nz (mul_ne_zero (hs_nz N le_rfl) huN) he_nz, ?_⟩
  have h1s : Tendsto (fun n ↦ (1 : K) + s n) atTop (𝓝 (1 : K)) := by
    simpa using tendsto_const_nhds (x := (1 : K)).add hs_tend
  have hdiv := hL_tend.div h1s one_ne_zero; rw [div_one] at hdiv
  refine hdiv.congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
  dsimp only [v, Pi.div_apply]; field_simp [hs_nz n hn]

private lemma levinson_sq_ratio {K : Type*} [Field K] {αk βk a b r r' w w1 : K}
    (hsum : r + r' = a) (hprod : -(r * r') = b) (hr : r ≠ 0) (hd : r' - r ≠ 0)
    (hw_rel : -βk = w * (αk - w1))
    (hb_nz : r - (βk - b + r * (αk - a)) / (r' - r) ≠ 0) :
    let bk := r - (βk - b + r * (αk - a)) / (r' - r)
    let δk := -(βk - b + r * (αk - a)) / (r * (r' - r))
    let εk := w - r; let εk1 := w1 - r
    let sk := -εk / (r' - r); let sk1 := -εk1 / (r' - r)
    w / bk = 1 + (sk - sk1) + (-δk * (sk - sk1) * (r / bk) +
      (-1) * (εk * ((αk - a) - εk1)) / (bk * (r' - r))) := by
  set bk := r - (βk - b + r * (αk - a)) / (r' - r)
  have hbk_def : bk * (r' - r) = r * (r' - r) - (βk - b + r * (αk - a)) := by
    dsimp [bk]; field_simp [hd]
  have hβk : βk = -w * (αk - w1) := by linear_combination -hw_rel
  field_simp [hb_nz, hr, hd]; rw [hbk_def, ← hsum, ← hprod, hβk]; ring

private lemma levinson_sq_prod {K : Type*} [NormedField K] [CompleteSpace K]
    {α β u w : ℕ → K} {a b r r' : K} {N₀ N : ℕ}
    (hNN₀ : N₀ ≤ N) (hsum : r + r' = a) (hprod : -(r * r') = b)
    (hr : r ≠ 0) (hd : r' - r ≠ 0)
    (hα : Summable fun n ↦ ‖α n - a‖ ^ 2) (hβ : Summable fun n ↦ ‖β n - b‖ ^ 2)
    (hw_tend : Tendsto w atTop (𝓝 r)) (hw_sq : Summable fun n ↦ ‖w n - r‖ ^ 2)
    (hu_succ : ∀ n, N₀ ≤ n → u (n + 1) = w n * u n) (hu_nz : ∀ n, N₀ ≤ n → u n ≠ 0)
    (hw_rel : ∀ n, N₀ ≤ n → -β n = w n * (α n - w (n + 1)))
    (hb_lo : ∀ k, N ≤ k → ‖r‖ / 2 ≤ ‖r - (β k - b + r * (α k - a)) / (r' - r)‖)
    (hs_lo : ∀ k, N ≤ k → (1 : ℝ) / 2 ≤ ‖1 + -(w k - r) / (r' - r)‖) :
    ∃ L : K, L ≠ 0 ∧
      Tendsto (fun n ↦ u n / ∏ k ∈ Finset.Ico N n,
        (r - (β k - b + r * (α k - a)) / (r' - r))) atTop (𝓝 L) := by
  let b_seq : ℕ → K := fun k ↦ r - (β k - b + r * (α k - a)) / (r' - r)
  let ε : ℕ → K := fun k ↦ w k - r; let s : ℕ → K := fun k ↦ -ε k / (r' - r)
  let δ_seq : ℕ → K := fun k ↦ -(β k - b + r * (α k - a)) / (r * (r' - r))
  have hb_nz : ∀ k, N ≤ k → b_seq k ≠ 0 := fun k hk ↦
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hr)) (hb_lo k hk))
  have hs_nz : ∀ k, N ≤ k → 1 + s k ≠ 0 := fun k hk ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hs_lo k hk))
  let η : ℕ → K := fun k ↦ if N ≤ k then -δ_seq k * (s k - s (k + 1)) * (r / b_seq k) +
    (-1) * (ε k * ((α k - a) - ε (k + 1))) / (b_seq k * (r' - r)) else 0
  have hη_sum : Summable fun k ↦ ‖η k‖ := summable_eta_of_sq δ_seq s b_seq ε (fun k ↦ α k - a)
    r (r' - r) (-1) N hr hd (by simp) hb_lo
    (by simpa only [δ_seq, neg_div, norm_neg] using summable_div_linear_sq r (r * (r' - r)) hβ hα)
    (by simpa only [s, norm_div, norm_neg, div_pow] using hw_sq.div_const (‖r' - r‖ ^ 2))
    hw_sq hα
  exact tendsto_div_prod_of_telescoping_sq u w b_seq s η N
    (fun k hk ↦ hu_succ k (le_trans hNN₀ hk)) (hu_nz N hNN₀)
    (fun k hk ↦ left_ne_zero_of_mul
      (by rw [← hu_succ k (le_trans hNN₀ hk)]; exact hu_nz (k + 1) (by omega)))
    hb_nz hs_nz (by simpa [s, ε] using ((hw_tend.sub_const r).neg.div_const (r' - r)))
    (by simpa only [s, norm_div, norm_neg, div_pow] using hw_sq.div_const (‖r' - r‖ ^ 2))
    hη_sum fun k hk ↦ by
      have hbk := hb_nz k hk; dsimp only [b_seq, s, ε, δ_seq, η] at hbk ⊢
      simp only [hk, ↓reduceIte]
      exact levinson_sq_ratio hsum hprod hr hd (hw_rel k (le_trans hNN₀ hk)) hbk

/-- **Levinson–Elaydi `ℓ²` asymptotic theorem**: when `‖r₁‖ < ‖r₂‖`, `r₁ ≠ 0`, and
`∑ ‖α n - a‖ ^ 2 < ∞`, `∑ ‖β n - b‖ ^ 2 < ∞`, the Poincaré–Perron basis satisfies the first-order
corrected product asymptotics. -/
theorem exists_asymptotic_prod_of_summable_sq {K : Type*} [NormedField K] [CompleteSpace K]
    {α β : ℕ → K} {a b r₁ r₂ : K}
    (hsum : r₁ + r₂ = a) (hprod : -(r₁ * r₂) = b) (hr : ‖r₁‖ < ‖r₂‖) (hr₁ : r₁ ≠ 0)
    (hα : Summable fun n ↦ ‖α n - a‖ ^ 2) (hβ : Summable fun n ↦ ‖β n - b‖ ^ 2) :
    ∃ (N : ℕ) (ψ₀ u₀ : ℕ → K) (L₁ L₂ : K), L₁ ≠ 0 ∧ L₂ ≠ 0 ∧
      IsOrderTwoSolFrom α β N ψ₀ ∧ IsOrderTwoSolFrom α β N u₀ ∧
      (∀ n : ℕ, N ≤ n → ψ₀ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u₀ n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦
        ψ₀ n / ∏ k ∈ Finset.Ico N n, (r₁ - (β k - b + r₁ * (α k - a)) / (r₂ - r₁)))
        atTop (𝓝 L₁) ∧
      Tendsto (fun n : ℕ ↦
        u₀ n / ∏ k ∈ Finset.Ico N n, (r₂ + (β k - b + r₂ * (α k - a)) / (r₂ - r₁)))
        atTop (𝓝 L₂) ∧
      Tendsto (fun n : ℕ ↦ ψ₀ n / u₀ n) atTop (𝓝 0) ∧
      ((∀ k < N, β k ≠ 0) → IsMinimalSol α β (extendFromTail α β N ψ₀)) := by
  have hα_tend : Tendsto α atTop (𝓝 a) := tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hα.tendsto_atTop_zero)
  have hβ_tend : Tendsto β atTop (𝓝 b) := tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hβ.tendsto_atTop_zero)
  obtain ⟨N₀, ρ, τ, ψ₀, u₀, θ, C₁, C₂, hθ₀, hθ₁, _, _, hψ₀_sol, hu₀_sol, _, _,
    hψ₀_succ, hu₀_succ, hρ_eq, hτ_props, hρ_tend, hτ_tend, hdiv_tend, hρ_step, hτ_step,
    hψ₀_nz_imp, hu₀_nz_N₀⟩ := poincare_perron_core hα_tend hβ_tend hsum hprod hr
  have hr₂_pos : 0 < ‖r₂‖ := lt_of_le_of_lt (norm_nonneg r₁) hr
  have hr₂_ne : r₂ ≠ 0 := norm_pos_iff.mp hr₂_pos
  have hd_ne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hr; exact lt_irrefl _ hr
  have hρ_sq : Summable fun n ↦ ‖ρ n - r₁‖ ^ 2 := by
    obtain ⟨M, hM⟩ := bdd_norm_sub_of_tendsto hρ_tend
    exact summable_sq_of_le_add_mul (fun _ _ ↦ norm_nonneg _) hρ_step (fun n _ ↦ hM n) hθ₀ hθ₁
      (fun _ _ ↦ by positivity) (summable_linear_sq r₁ C₁ hβ hα)
  have hτ_sq : Summable fun n ↦ ‖τ n - r₂⁻¹‖ ^ 2 :=
    summable_sq_of_succ_le_add_mul (fun _ _ ↦ norm_nonneg _) hτ_step hθ₀ hθ₁
      (by simpa only [mul_comm ‖r₂⁻¹‖] using summable_linear_sq r₂⁻¹ C₂ hα hβ)
  let lam₂ : ℕ → K := fun k ↦ (τ k)⁻¹
  have hlam₂_tend : Tendsto lam₂ atTop (𝓝 r₂) := by
    simpa only [lam₂, inv_inv] using hτ_tend.inv₀ (inv_ne_zero hr₂_ne)
  have hlam₂_sq : Summable fun n ↦ ‖lam₂ n - r₂‖ ^ 2 :=
    summable_inv_sub_of_norm_mul_pow 2 hr₂_ne hτ_tend (fun n hn ↦ (hτ_props n hn).1) hτ_sq
  have hb₁_t : Tendsto (fun k ↦ r₁ - (β k - b + r₁ * (α k - a)) / (r₂ - r₁)) atTop (𝓝 r₁) := by
    simpa using tendsto_const_nhds.sub
      (((hβ_tend.sub_const b).add ((hα_tend.sub_const a).const_mul r₁)).div_const (r₂ - r₁))
  have hb₂_t : Tendsto (fun k ↦ r₂ + (β k - b + r₂ * (α k - a)) / (r₂ - r₁)) atTop (𝓝 r₂) := by
    simpa using tendsto_const_nhds.add
      (((hβ_tend.sub_const b).add ((hα_tend.sub_const a).const_mul r₂)).div_const (r₂ - r₁))
  have hs_t : Tendsto (fun k ↦ (1 : K) + -(ρ k - r₁) / (r₂ - r₁)) atTop (𝓝 (1 : K)) := by
    simpa using tendsto_const_nhds.add ((hρ_tend.sub_const r₁).neg.div_const (r₂ - r₁))
  have ht_t : Tendsto (fun k ↦ (1 : K) + (lam₂ k - r₂) / (r₂ - r₁)) atTop (𝓝 (1 : K)) := by
    simpa only [sub_self, zero_div, add_zero] using
      tendsto_const_nhds.add ((hlam₂_tend.sub_const r₂).div_const (r₂ - r₁))
  have hev₁ : ∀ᶠ k in atTop,
      ‖r₁‖ / 2 ≤ ‖r₁ - (β k - b + r₁ * (α k - a)) / (r₂ - r₁)‖ ∧
      ‖r₂‖ / 2 ≤ ‖r₂ + (β k - b + r₂ * (α k - a)) / (r₂ - r₁)‖ ∧
      (1 : ℝ) / 2 ≤ ‖1 + -(ρ k - r₁) / (r₂ - r₁)‖ ∧
      (1 : ℝ) / 2 ≤ ‖1 + (lam₂ k - r₂) / (r₂ - r₁)‖ := by
    have h1s_pos : (1 : ℝ) / 2 < ‖(1 : K)‖ := by norm_num
    filter_upwards [hb₁_t.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hr₁))),
      hb₂_t.norm.eventually (lt_mem_nhds (half_lt_self hr₂_pos)),
      hs_t.norm.eventually (lt_mem_nhds h1s_pos), ht_t.norm.eventually (lt_mem_nhds h1s_pos)]
      with k h1 h2 h3 h4; exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev₁
  let N := max N₀ N₁; have hNN₀ := le_max_left N₀ N₁; have hNN₁ := le_max_right N₀ N₁
  have hψ₀_nz₀ := hψ₀_nz_imp (Or.inl hr₁)
  obtain ⟨L₁, hL₁_ne, hL₁_tend⟩ := @levinson_sq_prod K _ _ α β ψ₀ ρ a b r₁ r₂ N₀ N
    hNN₀ hsum hprod hr₁ hd_ne hα hβ hρ_tend hρ_sq hψ₀_succ hψ₀_nz₀
    (fun n hn ↦ by obtain ⟨hden, hrec⟩ := hρ_eq n hn; exact (div_eq_iff hden).mp hrec.symm)
    (fun k hk ↦ (hN₁ k (le_trans hNN₁ hk)).1) (fun k hk ↦ (hN₁ k (le_trans hNN₁ hk)).2.2.1)
  have hb₂_eq : ∀ k, r₂ - (β k - b + r₂ * (α k - a)) / (r₁ - r₂) =
      r₂ + (β k - b + r₂ * (α k - a)) / (r₂ - r₁) := fun k ↦ by
    rw [show r₁ - r₂ = -(r₂ - r₁) by ring, div_neg, sub_neg_eq_add]
  obtain ⟨L₂, hL₂_ne, hL₂_tend⟩ := @levinson_sq_prod K _ _ α β u₀ lam₂ a b r₂ r₁ N₀ N
    hNN₀ (by rw [add_comm, hsum]) (by rw [mul_comm, hprod]) hr₂_ne (neg_ne_zero.mp (by
      simpa only [neg_sub] using hd_ne)) hα hβ hlam₂_tend hlam₂_sq hu₀_succ hu₀_nz_N₀
    (fun n hn ↦ by
      obtain ⟨hτn, _, hτn1⟩ := hτ_props n hn
      dsimp only [lam₂]; rw [hτn1, inv_inv]; field_simp [hτn]; ring)
    (fun k hk ↦ by simpa only [hb₂_eq] using (hN₁ k (le_trans hNN₁ hk)).2.1)
    (fun k hk ↦ by
      have h4 := (hN₁ k (le_trans hNN₁ hk)).2.2.2
      rwa [show -(lam₂ k - r₂) / (r₁ - r₂) = (lam₂ k - r₂) / (r₂ - r₁) by
        rw [show r₁ - r₂ = -(r₂ - r₁) by ring, div_neg, neg_div, neg_neg]])
  simp_rw [hb₂_eq] at hL₂_tend
  refine ⟨N, ψ₀, u₀, L₁, L₂, hL₁_ne, hL₂_ne, hψ₀_sol.mono hNN₀, hu₀_sol.mono hNN₀,
    fun n hn ↦ hψ₀_nz₀ n (le_trans hNN₀ hn), fun n hn ↦ hu₀_nz_N₀ n (le_trans hNN₀ hn),
    hL₁_tend, hL₂_tend, hdiv_tend, fun hβk ↦ isMinimalSol_extendFromTail hβk
      (hψ₀_sol.mono hNN₀) (hu₀_sol.mono hNN₀) ⟨N, le_rfl, hψ₀_nz₀ N hNN₀⟩
      (eventually_atTop.mpr ⟨N, fun n hn ↦ hu₀_nz_N₀ n (le_trans hNN₀ hn)⟩) hdiv_tend⟩

end LevinsonElaydi

/-! ### 4. Coffman's double-root theorem -/

section Coffman

private lemma norm_natCast_rc {K : Type*} [RCLike K] (n : ℕ) : ‖(n : K)‖ = (n : ℝ) := by
  rw [← RCLike.ofReal_natCast, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg n)]

private lemma tendsto_natCast_inv_zero {K : Type*} [RCLike K] :
    Tendsto (fun n : ℕ ↦ (n : K)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  simp only [Function.comp_apply, sub_zero, norm_inv, norm_natCast_rc]

private lemma tendsto_cesaro_Ico {K : Type*} [RCLike K] {s : ℕ → K} {N : ℕ} {L : K}
    (hs : Tendsto s atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ico N n, s k) / (n : K)) atTop (𝓝 L) := by
  let δ : ℕ → K := fun k ↦ s k - L
  have havg_δ : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ico N n, δ k) / (n : K)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((tendsto_iff_norm_sub_tendsto_zero.mp hs).eventually (gt_mem_nhds (half_pos hε)))
    let M := max N M₀; let S := ∑ k ∈ Finset.Ico N M, ‖δ k‖
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (S / (ε / 2))
    refine ⟨max (max M 1) K₀, fun n hn ↦ ?_⟩
    have hnM := le_trans (le_trans (le_max_left M 1) (le_max_left _ _)) hn
    have hn1 := le_trans (le_trans (le_max_right M 1) (le_max_left _ _)) hn
    have hnK := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsplit : ∑ k ∈ Finset.Ico N n, ‖δ k‖ = S + ∑ k ∈ Finset.Ico M n, ‖δ k‖ := by
      rw [← Finset.sum_Ico_consecutive (fun k ↦ ‖δ k‖) (le_max_left N M₀) hnM]
    have htail_le : ∑ k ∈ Finset.Ico M n, ‖δ k‖ ≤ ((n - M : ℕ) : ℝ) * (ε / 2) :=
      (Finset.sum_le_sum fun k hk ↦
        (hM₀ k (le_trans (le_max_right N M₀) (Finset.mem_Ico.mp hk).1)).le).trans_eq
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
    have hS_lt := (div_lt_iff₀ (half_pos hε)).mp (lt_of_lt_of_le hK₀ (Nat.cast_le.mpr hnK))
    have hnm : ((n - M : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n M
    have hle_n : ∑ k ∈ Finset.Ico N n, ‖δ k‖ < (n : ℝ) * ε := by
      rw [hsplit]; nlinarith [half_pos hε]
    rw [dist_zero_right, norm_div, norm_natCast_rc]
    exact (div_le_div_of_nonneg_right (norm_sum_le _ _) hn_pos.le).trans_lt
      ((div_lt_div_of_pos_right hle_n hn_pos).trans_eq (mul_div_cancel_left₀ ε hn_pos.ne'))
  have hmain : Tendsto (fun n : ℕ ↦ ((n - N : ℕ) : K) / (n : K) * L) atTop (𝓝 L) := by
    have hrat : Tendsto (fun n : ℕ ↦ ((n - N : ℕ) : K) / (n : K)) atTop (𝓝 (1 : K)) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : K) - (N : K) * (n : K)⁻¹) atTop (𝓝 (1 : K)) := by
        simpa only [mul_zero, sub_zero] using
          tendsto_const_nhds (x := (1 : K)).sub (tendsto_natCast_inv_zero.const_mul (N : K))
      refine hsub.congr' ?_; filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      rw [Nat.cast_sub (le_trans (le_max_left N 1) hn)]
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : K) ≠ 0)]
    simpa only [one_mul] using hrat.mul_const L
  have hadd : Tendsto (fun n : ℕ ↦
      ((n - N : ℕ) : K) / (n : K) * L + (∑ k ∈ Finset.Ico N n, δ k) / (n : K)) atTop (𝓝 L) := by
    simpa only [add_zero] using hmain.add havg_δ
  refine hadd.congr' ?_; filter_upwards [eventually_ge_atTop (max N 1)] with n _
  have hsplit : ∑ k ∈ Finset.Ico N n, s k = ((n - N : ℕ) : K) * L + ∑ k ∈ Finset.Ico N n, δ k := by
    simp_rw [show ∀ k, s k = L + δ k from fun k ↦ by dsimp [δ]; ring, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsplit, add_div, div_mul_eq_mul_div, mul_div_right_comm]

/-- **Coffman's double-root theorem (tail basis)**: over `[RCLike K]`, for
`x (n + 2) = 2 * x (n + 1) - (1 + e n) * x n` with `∑ n * ‖e n‖ < ∞`, there exists a tail basis
`(ψ₀, u₀)` on `[N, ∞)` with `ψ₀ n → 1`, `u₀ n / n → 1`, and `ψ₀ n / u₀ n → 0`. -/
theorem exists_coffman_tail {K : Type*} [RCLike K] {e : ℕ → K}
    (he : Summable fun n : ℕ ↦ (n : ℝ) * ‖e n‖) :
    ∃ (N : ℕ) (ψ₀ u₀ : ℕ → K),
      IsOrderTwoSolFrom (fun _ ↦ (2 : K)) (fun n ↦ -(1 + e n)) N ψ₀ ∧
      IsOrderTwoSolFrom (fun _ ↦ (2 : K)) (fun n ↦ -(1 + e n)) N u₀ ∧
      (∀ n : ℕ, N ≤ n → ψ₀ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u₀ n ≠ 0) ∧
      Tendsto ψ₀ atTop (𝓝 (1 : K)) ∧
      Tendsto (fun n : ℕ ↦ u₀ n / (n : K)) atTop (𝓝 (1 : K)) ∧
      Tendsto (fun n : ℕ ↦ ψ₀ n / u₀ n) atTop (𝓝 0) ∧
      ((∀ k < N, 1 + e k ≠ 0) →
        IsMinimalSol (fun _ ↦ (2 : K)) (fun n ↦ -(1 + e n))
          (extendFromTail (fun _ ↦ (2 : K)) (fun n ↦ -(1 + e n)) N ψ₀)) := by
  have htail_tend : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, ((m + k : ℕ) : ℝ) * ‖e (m + k)‖)
      atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (fun n : ℕ ↦ (n : ℝ) * ‖e n‖)
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (htail_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)))
  let N₁ := max N₀ 1; have hN₁_ge1 : 1 ≤ N₁ := le_max_right N₀ 1
  have htail_le : ∀ n, N₁ ≤ n → ∑' m : ℕ, ((n + m : ℕ) : ℝ) * ‖e (n + m)‖ ≤ 1 / 6 := by
    intro n hn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left N₀ 1) hn)
    have hsum_d : Summable fun k ↦ ((N₀ + k : ℕ) : ℝ) * ‖e (N₀ + k)‖ := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff N₀).mpr he
    have hsplit : ∑ k ∈ Finset.range d, ((N₀ + k : ℕ) : ℝ) * ‖e (N₀ + k)‖ +
        ∑' m : ℕ, ((N₀ + d + m : ℕ) : ℝ) * ‖e (N₀ + d + m)‖ =
        ∑' k : ℕ, ((N₀ + k : ℕ) : ℝ) * ‖e (N₀ + k)‖ := by
      simpa only [Nat.add_assoc, Nat.add_comm d] using hsum_d.sum_add_tsum_nat_add d
    have hpref_nn : 0 ≤ ∑ k ∈ Finset.range d, ((N₀ + k : ℕ) : ℝ) * ‖e (N₀ + k)‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    linarith [hN₀ N₀ le_rfl]
  have hterm_summable : ∀ n, 1 ≤ n →
      Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖e (n + m)‖ := fun n hn ↦
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : m + 1 ≤ n + m))
        (norm_nonneg _))
      (by simpa only [Nat.add_comm] using (summable_nat_add_iff n).mpr he)
  let M : ℕ → ℝ := fun n ↦ if N₁ ≤ n then (1 : ℝ) / 2 else 0
  let T : (ℕ → K) → (ℕ → K) := fun u n ↦
    if N₁ ≤ n then 1 - ∑' m : ℕ, ((m + 1 : ℕ) : K) * e (n + m) * u (n + m) else 1
  have hbox_sum : ∀ (n : ℕ) (w : ℕ → K) (B : ℝ), N₁ ≤ n → 0 ≤ B →
      (∀ k, N₁ ≤ k → ‖w k‖ ≤ B) →
      Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : K) * e (n + m) * w (n + m)) ∧
      ‖∑' m : ℕ, ((m + 1 : ℕ) : K) * e (n + m) * w (n + m)‖ ≤
        B * ∑' m : ℕ, ((n + m : ℕ) : ℝ) * ‖e (n + m)‖ := fun n w B hn hB hw ↦ by
    have hn1 := le_trans hN₁_ge1 hn
    have hnorm_le : ∀ m : ℕ, ‖((m + 1 : ℕ) : K) * e (n + m) * w (n + m)‖ ≤
        B * (((m + 1 : ℕ) : ℝ) * ‖e (n + m)‖) := fun m ↦ by
      calc ‖((m + 1 : ℕ) : K) * e (n + m) * w (n + m)‖
          = ((m + 1 : ℕ) : ℝ) * ‖e (n + m)‖ * ‖w (n + m)‖ := by
              rw [norm_mul, norm_mul, norm_natCast_rc]
        _ ≤ ((m + 1 : ℕ) : ℝ) * ‖e (n + m)‖ * B := by
              gcongr; exact hw (n + m) (le_trans hn (Nat.le_add_right n m))
        _ = B * (((m + 1 : ℕ) : ℝ) * ‖e (n + m)‖) := by ring
    have hsum_wn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
      ((hterm_summable n hn1).mul_left B)
    have htsum_le := (hterm_summable n hn1).tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega : m + 1 ≤ n + m)) (norm_nonneg _))
      (by simpa only [Nat.add_comm] using (summable_nat_add_iff n).mpr he)
    exact ⟨Summable.of_norm_bounded ((hterm_summable n hn1).mul_left B) hnorm_le,
      (norm_tsum_le_tsum_norm hsum_wn).trans (((hsum_wn.tsum_le_tsum hnorm_le
        ((hterm_summable n hn1).mul_left B)).trans_eq tsum_mul_left).trans
        (mul_le_mul_of_nonneg_left htsum_le hB))⟩
  have hbox_norm : ∀ (u : ℕ → K), (∀ n, ‖u n - 1‖ ≤ M n) → ∀ k, N₁ ≤ k → ‖u k‖ ≤ (3 : ℝ) / 2 :=
    fun u hu k hk ↦ by
      have hk1 := hu k; simp only [M, hk, ↓reduceIte] at hk1
      have := norm_add_le (1 : K) (u k - 1); rw [add_sub_cancel, norm_one] at this; linarith
  have hmap : ∀ u : ℕ → K, (∀ n, ‖u n - 1‖ ≤ M n) → ∀ n, ‖T u n - 1‖ ≤ M n := fun u hu n ↦ by
    by_cases hn : N₁ ≤ n
    · have := (hbox_sum n u (3 / 2) hn (by norm_num) (hbox_norm u hu)).2
      simp only [T, M, hn, ↓reduceIte, sub_sub_cancel_left, norm_neg]; linarith [htail_le n hn]
    · simp [T, M, hn]
  have hlip : ∀ u v : ℕ → K, (∀ n, ‖u n - 1‖ ≤ M n) → (∀ n, ‖v n - 1‖ ≤ M n) →
      ∀ c : ℝ, 0 ≤ c → (∀ n, ‖u n - v n‖ ≤ c * M n) →
      ∀ n, ‖T u n - T v n‖ ≤ ((1 : ℝ) / 2 * c) * M n := fun u v hu hv c hc huv n ↦ by
    by_cases hn : N₁ ≤ n
    · have huv_bd : ∀ k, N₁ ≤ k → ‖(u - v) k‖ ≤ c / 2 := fun k hk ↦ by
        have hk1 := huv k; simp only [M, hk, ↓reduceIte] at hk1; rw [Pi.sub_apply]; linarith
      have hsu := (hbox_sum n u (3 / 2) hn (by norm_num) (hbox_norm u hu)).1
      have hsv := (hbox_sum n v (3 / 2) hn (by norm_num) (hbox_norm v hv)).1
      have hsuv := (hbox_sum n (u - v) (c / 2) hn (by positivity) huv_bd).2
      have hsub_eq : ∑' m : ℕ, ((m + 1 : ℕ) : K) * e (n + m) * u (n + m) -
          ∑' m : ℕ, ((m + 1 : ℕ) : K) * e (n + m) * v (n + m) =
          ∑' m : ℕ, ((m + 1 : ℕ) : K) * e (n + m) * (u - v) (n + m) :=
        (hsu.tsum_sub hsv).symm.trans (tsum_congr fun m ↦ by simp only [Pi.sub_apply]; ring)
      simp only [T, M, hn, ↓reduceIte]
      rw [show ∀ a b : K, (1 - a) - (1 - b) = -(a - b) by intros; ring, norm_neg, hsub_eq]
      exact hsuv.trans ((mul_le_mul_of_nonneg_left (htail_le n hn) (by positivity)).trans
        (by linarith))
    · simp [T, M, hn]
  obtain ⟨ψ₀, ⟨hψ₀_box, hψ₀_fix⟩, -⟩ := exists_seq_fixedPoint_of_contraction
    (fun n ↦ by by_cases hn : N₁ ≤ n <;> simp [M, hn]) (by norm_num) (by norm_num) hmap hlip
  have hψ₀_eq : ∀ n, N₁ ≤ n →
      ψ₀ n = 1 - ∑' m : ℕ, ((m + 1 : ℕ) : K) * e (n + m) * ψ₀ (n + m) := fun n hn ↦ by
    have h := congrFun hψ₀_fix n; simp only [T, hn, ↓reduceIte] at h; exact h.symm
  have hψ₀_bd := hbox_norm ψ₀ hψ₀_box
  have hψ₀_nz₁ : ∀ k, N₁ ≤ k → ψ₀ k ≠ 0 := fun k hk ↦ by
    have hk1 := hψ₀_box k; simp only [M, hk, ↓reduceIte] at hk1
    have h := norm_sub_norm_le (1 : K) (ψ₀ k); rw [norm_one, norm_sub_rev] at h
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (by linarith))
  have hψ₀_tend : Tendsto ψ₀ atTop (𝓝 (1 : K)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using htail_tend.const_mul ((3 : ℝ) / 2))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop N₁] with n hn
    rw [hψ₀_eq n hn, sub_sub_cancel_left, norm_neg]
    simpa only [Nat.cast_add] using (hbox_sum n ψ₀ (3 / 2) hn (by norm_num) hψ₀_bd).2
  have hψ₀_diff : ∀ n, N₁ ≤ n →
      ψ₀ n - ψ₀ (n + 1) = -∑' m : ℕ, e (n + m) * ψ₀ (n + m) := fun n hn ↦ by
    have hf₁ := (hbox_sum n ψ₀ (3 / 2) hn (by norm_num) hψ₀_bd).1
    have hh : Summable fun m : ℕ ↦ (m : K) * e (n + m) * ψ₀ (n + m) :=
      Summable.of_norm_bounded ((hterm_summable n (le_trans hN₁_ge1 hn)).mul_left (3 / 2))
        fun m ↦ by
        calc ‖(m : K) * e (n + m) * ψ₀ (n + m)‖
            = (m : ℝ) * ‖e (n + m)‖ * ‖ψ₀ (n + m)‖ := by
                rw [norm_mul, norm_mul, norm_natCast_rc]
          _ ≤ ((m + 1 : ℕ) : ℝ) * ‖e (n + m)‖ * (3 / 2) := by
                gcongr
                · exact_mod_cast Nat.le_succ m
                · exact hψ₀_bd (n + m) (le_trans hn (Nat.le_add_right n m))
          _ = 3 / 2 * (((m + 1 : ℕ) : ℝ) * ‖e (n + m)‖) := by ring
    have hh_eq : ∑' m : ℕ, (m : K) * e (n + m) * ψ₀ (n + m) =
        ∑' m : ℕ, ((m + 1 : ℕ) : K) * e (n + 1 + m) * ψ₀ (n + 1 + m) := by
      rw [hh.tsum_eq_zero_add]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact tsum_congr fun m ↦ by rw [show n + (m + 1) = n + 1 + m by omega]
    have hg_eq : ∑' m : ℕ, ((m : K) * e (n + m) * ψ₀ (n + m) -
        ((m + 1 : ℕ) : K) * e (n + m) * ψ₀ (n + m)) = -∑' m : ℕ, e (n + m) * ψ₀ (n + m) := by
      rw [← tsum_neg]; exact tsum_congr fun m ↦ by push_cast; ring
    rw [hψ₀_eq n hn, hψ₀_eq (n + 1) (Nat.le_succ_of_le hn)]
    calc _ = (∑' m : ℕ, (m : K) * e (n + m) * ψ₀ (n + m)) -
          (∑' m : ℕ, ((m + 1 : ℕ) : K) * e (n + m) * ψ₀ (n + m)) := by rw [← hh_eq]; ring
      _ = _ := (hh.tsum_sub hf₁).symm.trans hg_eq
  have hψ₀_sol : IsOrderTwoSolFrom (fun _ ↦ (2 : K)) (fun n ↦ -(1 + e n)) N₁ ψ₀ := fun n hn ↦ by
    have hg : Summable fun m : ℕ ↦ e (n + m) * ψ₀ (n + m) :=
      Summable.of_norm_bounded ((hterm_summable n (le_trans hN₁_ge1 hn)).mul_left (3 / 2))
        fun m ↦ by
        calc ‖e (n + m) * ψ₀ (n + m)‖ = 1 * ‖e (n + m)‖ * ‖ψ₀ (n + m)‖ := by rw [norm_mul, one_mul]
          _ ≤ ((m + 1 : ℕ) : ℝ) * ‖e (n + m)‖ * (3 / 2) := by
                gcongr
                · exact_mod_cast Nat.succ_pos m
                · exact hψ₀_bd (n + m) (le_trans hn (Nat.le_add_right n m))
          _ = 3 / 2 * (((m + 1 : ℕ) : ℝ) * ‖e (n + m)‖) := by ring
    have hg_split := hg.tsum_eq_zero_add
    rw [tsum_congr fun m ↦ show e (n + (m + 1)) * ψ₀ (n + (m + 1)) =
      e (n + 1 + m) * ψ₀ (n + 1 + m) by rw [Nat.add_assoc, Nat.add_comm 1 m]] at hg_split
    have hcomb : (ψ₀ n - ψ₀ (n + 1)) - (ψ₀ (n + 1) - ψ₀ (n + 2)) = -(e n * ψ₀ n) := by
      rw [hψ₀_diff n hn, hψ₀_diff (n + 1) (Nat.le_succ_of_le hn), hg_split]
      simp only [add_zero]; ring
    linear_combination hcomb
  have he_norm : Summable fun n ↦ ‖e n‖ := Summable.of_norm_bounded_eventually_nat he (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hn))
  have h1e_tend : Tendsto (fun n ↦ (1 : K) + e n) atTop (𝓝 (1 : K)) := by
    have he0 : Tendsto e atTop (𝓝 (0 : K)) := tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa only [sub_zero] using he_norm.tendsto_atTop_zero)
    simpa only [add_zero] using tendsto_const_nhds (x := (1 : K)).add he0
  obtain ⟨N₂, hN₂_ge, hN₂_nz⟩ : ∃ N₂, N₁ ≤ N₂ ∧ ∀ n, N₂ ≤ n → 1 + e n ≠ 0 := by
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (h1e_tend.eventually_ne one_ne_zero)
    exact ⟨max N₁ M₂, le_max_left N₁ M₂, fun n hn ↦ hM₂ n (le_trans (le_max_right N₁ M₂) hn)⟩
  let W : ℕ → K := fun n ↦ ∏ k ∈ Finset.Ico N₂ n, (1 + e k)
  obtain ⟨L, hW_tend, hL_nz⟩ := tendsto_prod_one_add_of_summable_norm he_norm N₂
  have hL_ne : L ≠ 0 := hL_nz hN₂_nz
  let s : ℕ → K := fun k ↦ W k / (ψ₀ k * ψ₀ (k + 1))
  let u₀ : ℕ → K := fun n ↦ L⁻¹ * ψ₀ n * ∑ k ∈ Finset.Ico N₂ n, s k
  have hu₀_sol : IsOrderTwoSolFrom (fun _ ↦ (2 : K)) (fun n ↦ -(1 + e n)) N₂ u₀ := fun n hn ↦ by
    have hn1 := le_trans hN₂_ge hn; have hψ0 := hψ₀_nz₁ n hn1
    have hψ1 := hψ₀_nz₁ (n + 1) (Nat.le_succ_of_le hn1); have hψ2 := hψ₀_nz₁ (n + 2) (by omega)
    have hW1 : W (n + 1) = (1 + e n) * W n := by
      dsimp [W]; rw [Finset.prod_Ico_succ_top hn, mul_comm]
    have hcas_n : ψ₀ (n + 1) * ψ₀ n * s n = W n := by dsimp [s]; field_simp [hψ0, hψ1]
    have hcas_n1 : ψ₀ (n + 1) * ψ₀ (n + 2) * s (n + 1) = W (n + 1) := by
      dsimp [s]; field_simp [hψ1, hψ2]
    have hψ_rec := hψ₀_sol n hn1
    have hprod_eq : ψ₀ (n + 1) * (u₀ (n + 2) - (2 * u₀ (n + 1) + -(1 + e n) * u₀ n)) = 0 := by
      dsimp only [u₀]
      rw [Finset.sum_Ico_succ_top (Nat.le_succ_of_le hn), Finset.sum_Ico_succ_top hn]
      calc _ = L⁻¹ * ((ψ₀ (n + 2) - (2 * ψ₀ (n + 1) + -(1 + e n) * ψ₀ n)) * ψ₀ (n + 1) *
            ∑ k ∈ Finset.Ico N₂ n, s k + (ψ₀ (n + 1) * ψ₀ (n + 2) * s (n + 1)) +
            (ψ₀ (n + 2) - 2 * ψ₀ (n + 1)) * ψ₀ (n + 1) * s n) := by ring
        _ = L⁻¹ * (W (n + 1) - (1 + e n) * (ψ₀ (n + 1) * ψ₀ n * s n)) := by
            rw [hcas_n1, hψ_rec]; ring
        _ = 0 := by rw [hcas_n, hW1]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_eq).resolve_left hψ1)
  have hu₀_rat : Tendsto (fun n : ℕ ↦ u₀ n / (n : K)) atTop (𝓝 (1 : K)) := by
    have hs_div : Tendsto s atTop (𝓝 L) := by
      have h0 := hW_tend.div (hψ₀_tend.mul (hψ₀_tend.comp (tendsto_add_atTop_nat 1)))
        (mul_ne_zero one_ne_zero one_ne_zero)
      rw [mul_one, div_one] at h0
      exact h0.congr' (Eventually.of_forall fun _ ↦ rfl)
    have ht_ces : Tendsto (fun n : ℕ ↦ L⁻¹ * ψ₀ n * ((∑ k ∈ Finset.Ico N₂ n, s k) / (n : K)))
        atTop (𝓝 (1 : K)) := by
      simpa only [mul_one, inv_mul_cancel₀ hL_ne] using
        ((tendsto_const_nhds (x := L⁻¹)).mul hψ₀_tend).mul (tendsto_cesaro_Ico (N := N₂) hs_div)
    refine ht_ces.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n _; dsimp only [u₀]; ring
  obtain ⟨N, hNN₂, hN1, hu₀_nz⟩ : ∃ N, N₂ ≤ N ∧ 1 ≤ N ∧ ∀ n, N ≤ n → u₀ n ≠ 0 := by
    obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp (hu₀_rat.eventually_ne one_ne_zero)
    refine ⟨max (max N₂ M₃) 1, le_trans (le_max_left N₂ M₃) (le_max_left _ _), le_max_right _ _,
      fun n hn h0 ↦ hM₃ n (le_trans (le_trans (le_max_right N₂ M₃) (le_max_left _ _)) hn)
        (by rw [h0, zero_div])⟩
  have hdiv_tend : Tendsto (fun n ↦ ψ₀ n / u₀ n) atTop (𝓝 0) := by
    have ht_div : Tendsto (fun n : ℕ ↦ (ψ₀ n / (u₀ n / (n : K))) * (n : K)⁻¹)
        atTop (𝓝 (0 : K)) := by
      simpa only [Pi.div_apply, div_one, mul_zero] using
        (hψ₀_tend.div hu₀_rat one_ne_zero).mul tendsto_natCast_inv_zero
    refine ht_div.congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : K) ≠ 0), hu₀_nz n hn]
  have hNN₁ := le_trans hN₂_ge hNN₂
  have hψ₀_nz : ∀ n, N ≤ n → ψ₀ n ≠ 0 := fun n hn ↦ hψ₀_nz₁ n (le_trans hNN₁ hn)
  exact ⟨N, ψ₀, u₀, hψ₀_sol.mono hNN₁, hu₀_sol.mono hNN₂, hψ₀_nz, hu₀_nz, hψ₀_tend, hu₀_rat,
    hdiv_tend, fun hek ↦ isMinimalSol_extendFromTail
      (fun k hk ↦ neg_ne_zero.mpr (hek k hk)) (hψ₀_sol.mono hNN₁) (hu₀_sol.mono hNN₂)
      ⟨N, le_rfl, hψ₀_nz N le_rfl⟩ (eventually_atTop.mpr ⟨N, hu₀_nz⟩) hdiv_tend⟩

/-- **Coffman's double-root theorem (global minimal solution)**: over `[RCLike K]`, when
`∑ n * ‖e n‖ < ∞` and `∀ n, 1 + e n ≠ 0`, backward extension yields a global minimal solution `ψ`
of `x (n + 2) = 2 * x (n + 1) - (1 + e n) * x n` with `ψ n → 1`. -/
theorem exists_coffman_minimal {K : Type*} [RCLike K] {e : ℕ → K}
    (he : Summable fun n : ℕ ↦ (n : ℝ) * ‖e n‖) (he_nz : ∀ n : ℕ, 1 + e n ≠ 0) :
    ∃ ψ : ℕ → K, IsMinimalSol (fun _ ↦ (2 : K)) (fun n ↦ -(1 + e n)) ψ ∧
      (∀ᶠ n in atTop, ψ n ≠ 0) ∧ Tendsto ψ atTop (𝓝 (1 : K)) := by
  obtain ⟨N, ψ₀, _, _, _, hψ₀_nz, _, hψ₀_tend, _, _, hmin⟩ := exists_coffman_tail he
  let ψ := extendFromTail (fun _ ↦ (2 : K)) (fun n ↦ -(1 + e n)) N ψ₀
  refine ⟨ψ, hmin fun k _ ↦ he_nz k, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    dsimp only [ψ]; rw [extendFromTail_eq_of_le _ _ N ψ₀ hn]; exact hψ₀_nz n hn
  · refine hψ₀_tend.congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
    dsimp only [ψ]; exact (extendFromTail_eq_of_le _ _ N ψ₀ hn).symm

end Coffman

/-! ### 5. Kreuser–Perron power-growth theorem -/

section KreuserPerron

private noncomputable def kScale (K : Type*) [RCLike K] (σ : ℝ) (n : ℕ) : K :=
  if n = 0 then 1 else RCLike.ofReal ((n : ℝ) ^ σ)

private noncomputable def kFact (K : Type*) [RCLike K] (σ : ℝ) : ℕ → K :=
  Nat.rec 1 (fun n y ↦ kScale K σ n * y)

private lemma kScale_ne_zero {K : Type*} [RCLike K] (σ : ℝ) (n : ℕ) : kScale K σ n ≠ 0 := by
  cases n with | zero => simp [kScale] | succ m =>
    simp only [kScale, Nat.succ_ne_zero, ↓reduceIte]
    exact RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) σ).ne'

private lemma kFact_ne_zero {K : Type*} [RCLike K] (σ : ℝ) (n : ℕ) : kFact K σ n ≠ 0 := by
  induction n with | zero => simp [kFact] | succ m ih => exact mul_ne_zero (kScale_ne_zero σ m) ih

private lemma kFact_succ {K : Type*} [RCLike K] (σ : ℝ) (n : ℕ) :
    kFact K σ (n + 1) = kScale K σ n * kFact K σ n := rfl

private lemma rpow_ofReal_ne {K : Type*} [RCLike K] {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) :
    (RCLike.ofReal ((n : ℝ) ^ γ) : K) ≠ 0 :=
  RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) γ).ne'

private lemma tendsto_rpow_ratio_nat {K : Type*} [RCLike K] (γ : ℝ) :
    Tendsto (fun n : ℕ ↦ (RCLike.ofReal (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ γ) : K))
      atTop (𝓝 (1 : K)) := by
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    refine hsub.congr' (Eventually.of_forall fun n ↦ ?_); push_cast; field_simp; ring
  simpa only [Function.comp_def, Real.one_rpow, RCLike.ofReal_one] using
    RCLike.continuous_ofReal.continuousAt.tendsto.comp (hrat.rpow_const (Or.inl one_ne_zero))

private lemma tendsto_kreuser_alpha {K : Type*} [RCLike K] {p : ℕ → K} {a : K} {σ : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ p n / (RCLike.ofReal ((n : ℝ) ^ σ) : K)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ p n / kScale K σ (n + 1)) atTop (𝓝 a) := by
  have hprod : Tendsto (fun n ↦ (p n / (RCLike.ofReal ((n : ℝ) ^ σ) : K)) *
      (RCLike.ofReal (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ) : K)) atTop (𝓝 a) := by
    simpa only [mul_one] using hp.mul (tendsto_rpow_ratio_nat σ)
  refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hrpow := Real.div_rpow (Nat.cast_pos.mpr hn).le (Nat.cast_nonneg (n + 1 : ℕ)) σ
  simp only [kScale, Nat.succ_ne_zero, ↓reduceIte, hrpow, RCLike.ofReal_div]
  field_simp [rpow_ofReal_ne (K := K) hn σ, rpow_ofReal_ne (K := K) (Nat.succ_pos n) σ]

private lemma tendsto_kreuser_beta_scaled {K : Type*} [RCLike K] {q : ℕ → K} {b : K} {σ τ : ℝ}
    (hq : Tendsto (fun n : ℕ ↦ q n / (RCLike.ofReal ((n : ℝ) ^ τ) : K)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ (q n / (kScale K σ (n + 1) * kScale K σ n)) /
      (RCLike.ofReal ((n : ℝ) ^ (τ - 2 * σ)) : K)) atTop (𝓝 b) := by
  have hprod : Tendsto (fun n ↦ (q n / (RCLike.ofReal ((n : ℝ) ^ τ) : K)) *
      (RCLike.ofReal (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ σ) : K)) atTop (𝓝 b) := by
    simpa only [mul_one] using hq.mul (tendsto_rpow_ratio_nat σ)
  refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmulK : (RCLike.ofReal ((n : ℝ) ^ σ) : K) ^ 2 *
      (RCLike.ofReal ((n : ℝ) ^ (τ - 2 * σ)) : K) = RCLike.ofReal ((n : ℝ) ^ τ) := by
    rw [sq, mul_assoc, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← Real.rpow_add hn_pos,
      ← Real.rpow_add hn_pos]; ring_nf
  have hrpow := Real.div_rpow hn_pos.le (Nat.cast_nonneg (n + 1 : ℕ)) σ
  simp only [kScale, Nat.succ_ne_zero, ↓reduceIte, Nat.ne_of_gt hn, hrpow, RCLike.ofReal_div]
  field_simp [rpow_ofReal_ne (K := K) hn σ, rpow_ofReal_ne (K := K) (Nat.succ_pos n) σ,
    rpow_ofReal_ne (K := K) hn τ, rpow_ofReal_ne (K := K) hn (τ - 2 * σ)]
  rw [mul_assoc, hmulK]

private lemma isOrderTwoSolFrom_kreuser_rescale {K : Type*} [RCLike K]
    (p q : ℕ → K) (σ : ℝ) {N : ℕ} {y : ℕ → K}
    (hy : IsOrderTwoSolFrom (fun n ↦ p n / kScale K σ (n + 1))
      (fun n ↦ q n / (kScale K σ (n + 1) * kScale K σ n)) N y) :
    IsOrderTwoSolFrom p q N (fun n ↦ kFact K σ n * y n) := fun n hn ↦ by
  have hyn := hy n hn; dsimp only at hyn ⊢
  rw [kFact_succ σ (n + 1), kFact_succ σ n, hyn]
  field_simp [kScale_ne_zero σ n, kScale_ne_zero σ (n + 1)]

/-- **Kreuser–Perron power-growth theorem (`σ > τ / 2`)**: over `[RCLike K]`, if
`p n / n ^ σ → a ≠ 0`, `q n / n ^ τ → b ≠ 0`, and `σ > τ / 2`, then there exists a tail basis
`(ψ₀, u₀)` with `ψ₀ (n + 1) / (n ^ (τ - σ) * ψ₀ n) → -b / a`, `u₀ (n + 1) / (n ^ σ * u₀ n) → a`,
and `ψ₀ n / u₀ n → 0` (extending globally whenever `∀ k < N, q k ≠ 0`). -/
theorem exists_kreuser_perron_gt {K : Type*} [RCLike K] {p q : ℕ → K} {a b : K} {σ τ : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hστ : τ / 2 < σ)
    (hp : Tendsto (fun n : ℕ ↦ p n / (RCLike.ofReal ((n : ℝ) ^ σ) : K)) atTop (𝓝 a))
    (hq : Tendsto (fun n : ℕ ↦ q n / (RCLike.ofReal ((n : ℝ) ^ τ) : K)) atTop (𝓝 b)) :
    ∃ (N : ℕ) (ψ₀ u₀ : ℕ → K), IsOrderTwoSolFrom p q N ψ₀ ∧ IsOrderTwoSolFrom p q N u₀ ∧
      (∀ n : ℕ, N ≤ n → ψ₀ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u₀ n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ₀ (n + 1) / ((RCLike.ofReal ((n : ℝ) ^ (τ - σ)) : K) * ψ₀ n))
        atTop (𝓝 (-b / a)) ∧
      Tendsto (fun n : ℕ ↦ u₀ (n + 1) / ((RCLike.ofReal ((n : ℝ) ^ σ) : K) * u₀ n)) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ ↦ ψ₀ n / u₀ n) atTop (𝓝 0) ∧
      ((∀ k < N, q k ≠ 0) → IsMinimalSol p q (extendFromTail p q N ψ₀)) := by
  let α : ℕ → K := fun n ↦ p n / kScale K σ (n + 1)
  let β : ℕ → K := fun n ↦ q n / (kScale K σ (n + 1) * kScale K σ n)
  have hα_tend : Tendsto α atTop (𝓝 a) := tendsto_kreuser_alpha hp
  have hβ_scaled := tendsto_kreuser_beta_scaled (σ := σ) (τ := τ) hq
  have hβ_tend : Tendsto β atTop (𝓝 (0 : K)) := by
    have hneg : Tendsto (fun n : ℕ ↦ (RCLike.ofReal ((n : ℝ) ^ (τ - 2 * σ)) : K))
        atTop (𝓝 (0 : K)) := by
      simpa only [Function.comp_def, neg_neg, RCLike.ofReal_zero] using
        RCLike.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_rpow_neg_atTop (by linarith : 0 < -(τ - 2 * σ))).comp
            tendsto_natCast_atTop_atTop)
    have hprod0 : Tendsto (fun n ↦ (β n / (RCLike.ofReal ((n : ℝ) ^ (τ - 2 * σ)) : K)) *
        (RCLike.ofReal ((n : ℝ) ^ (τ - 2 * σ)) : K)) atTop (𝓝 (0 : K)) := by
      simpa only [mul_zero] using hβ_scaled.mul hneg
    refine hprod0.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_mul_cancel₀ _ (rpow_ofReal_ne (K := K) hn (τ - 2 * σ))
  obtain ⟨N_q, hN_q1, hq_nz⟩ : ∃ N_q, 1 ≤ N_q ∧ ∀ n, N_q ≤ n → q n ≠ 0 := by
    obtain ⟨M_q, hM_q⟩ := eventually_atTop.mp (hq.eventually_ne hb)
    refine ⟨max M_q 1, le_max_right M_q 1, fun n hn hqn ↦
      hM_q n (le_trans (le_max_left M_q 1) hn) (by rw [hqn, zero_div])⟩
  have hβ_nz : ∀ k, β (k + N_q) ≠ 0 := fun k ↦ div_ne_zero
    (hq_nz (k + N_q) (Nat.le_add_left N_q k))
    (mul_ne_zero (kScale_ne_zero σ _) (kScale_ne_zero σ _))
  obtain ⟨N', ψ', u', hψ'_sol, hu'_sol, _, ⟨ρ', hρ'_tend, hψ'_succ, hρ'_eq, hψ'_nz⟩, hu'_nz,
    hu'_rat, hdiv', _⟩ := exists_poincare_perron_tail (α := fun k ↦ α (k + N_q))
      (β := fun k ↦ β (k + N_q)) (hα_tend.comp (tendsto_add_atTop_nat N_q))
      (hβ_tend.comp (tendsto_add_atTop_nat N_q)) (zero_add a) (by simp)
      (by rw [norm_zero]; exact norm_pos_iff.mpr ha)
  let N := N_q + N'; let ψ₁ : ℕ → K := fun n ↦ ψ' (n - N_q); let u₁ : ℕ → K := fun n ↦ u' (n - N_q)
  let ψ₀ : ℕ → K := fun n ↦ kFact K σ n * ψ₁ n; let u₀ : ℕ → K := fun n ↦ kFact K σ n * u₁ n
  have hψ₁_sol : IsOrderTwoSolFrom α β N ψ₁ := fun n hn ↦ by
    simpa only [ψ₁, show n - N_q + 2 = n + 2 - N_q by omega, show n - N_q + 1 = n + 1 - N_q
      by omega, show n - N_q + N_q = n by omega] using hψ'_sol (n - N_q) (by omega)
  have hu₁_sol : IsOrderTwoSolFrom α β N u₁ := fun n hn ↦ by
    simpa only [u₁, show n - N_q + 2 = n + 2 - N_q by omega, show n - N_q + 1 = n + 1 - N_q
      by omega, show n - N_q + N_q = n by omega] using hu'_sol (n - N_q) (by omega)
  have hψ₀_nz : ∀ n, N ≤ n → ψ₀ n ≠ 0 := fun n hn ↦
    mul_ne_zero (kFact_ne_zero σ n) (hψ'_nz (Or.inr fun k _ ↦ hβ_nz k) (n - N_q) (by omega))
  have hu₀_nz : ∀ n, N ≤ n → u₀ n ≠ 0 := fun n hn ↦
    mul_ne_zero (kFact_ne_zero σ n) (hu'_nz (n - N_q) (by omega))
  have hsub_shift : Tendsto (fun n ↦ n - N_q) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨N_q + m, fun n hn ↦ by omega⟩
  have hψ₀_rat : Tendsto
      (fun n : ℕ ↦ ψ₀ (n + 1) / ((RCLike.ofReal ((n : ℝ) ^ (τ - σ)) : K) * ψ₀ n))
      atTop (𝓝 (-b / a)) := by
    have hsub_tend : Tendsto (fun n ↦ α n - ρ' (n + 1 - N_q)) atTop (𝓝 a) := by
      simpa only [Function.comp_def, sub_zero] using hα_tend.sub
        (hρ'_tend.comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨N_q + m, fun n hn ↦ by omega⟩))
    refine (hβ_scaled.neg.div hsub_tend ha).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := le_trans hN_q1 (le_trans (Nat.le_add_right N_q N') hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have haddK : (RCLike.ofReal ((n : ℝ) ^ σ) : K) / (RCLike.ofReal ((n : ℝ) ^ (τ - σ)) : K) =
        (RCLike.ofReal ((n : ℝ) ^ (τ - 2 * σ)) : K)⁻¹ := by
      rw [← RCLike.ofReal_div, ← RCLike.ofReal_inv, ← Real.rpow_sub hn_pos,
        ← Real.rpow_neg hn_pos.le]; ring_nf
    have hk_eq : n - N_q + 1 = n + 1 - N_q := by omega
    have hψ1_nz := hψ'_nz (Or.inr fun k _ ↦ hβ_nz k) (n - N_q) (by omega)
    have hden_nz : α n - ρ' (n + 1 - N_q) ≠ 0 := by
      simpa only [show n - N_q + N_q = n by omega, hk_eq] using (hρ'_eq (n - N_q) (by omega)).1
    have hρ_n : ρ' (n - N_q) = -β n / (α n - ρ' (n + 1 - N_q)) := by
      simpa only [show n - N_q + N_q = n by omega, hk_eq] using (hρ'_eq (n - N_q) (by omega)).2
    dsimp only [ψ₀, ψ₁]
    rw [kFact_succ σ n, show kScale K σ n = RCLike.ofReal ((n : ℝ) ^ σ) by
      simp [kScale, Nat.ne_of_gt hn1], ← hk_eq, hψ'_succ (n - N_q) (by omega)]
    have h_eq1 :
        (((RCLike.ofReal ((n : ℝ) ^ σ) : K) * kFact K σ n) * (ρ' (n - N_q) * ψ' (n - N_q))) /
        ((RCLike.ofReal ((n : ℝ) ^ (τ - σ)) : K) * (kFact K σ n * ψ' (n - N_q))) =
        ρ' (n - N_q) *
          ((RCLike.ofReal ((n : ℝ) ^ σ) : K) / (RCLike.ofReal ((n : ℝ) ^ (τ - σ)) : K)) := by
      field_simp [kFact_ne_zero σ n, hψ1_nz, rpow_ofReal_ne (K := K) hn1 (τ - σ)]
    rw [h_eq1, haddK, hρ_n]; dsimp only [Pi.div_apply, Pi.neg_apply, β]
    field_simp [rpow_ofReal_ne (K := K) hn1 (τ - 2 * σ), hden_nz]
  have hu₀_rat : Tendsto (fun n : ℕ ↦ u₀ (n + 1) / ((RCLike.ofReal ((n : ℝ) ^ σ) : K) * u₀ n))
      atTop (𝓝 a) := by
    refine (hu'_rat.comp hsub_shift).congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := le_trans hN_q1 (le_trans (Nat.le_add_right N_q N') hn)
    dsimp only [u₀, u₁, Function.comp_apply]
    rw [kFact_succ σ n, show kScale K σ n = RCLike.ofReal ((n : ℝ) ^ σ) by
      simp [kScale, Nat.ne_of_gt hn1], show n - N_q + 1 = n + 1 - N_q by omega]
    field_simp [kFact_ne_zero σ n, rpow_ofReal_ne (K := K) hn1 σ, hu'_nz (n - N_q) (by omega)]
  have hdiv : Tendsto (fun n ↦ ψ₀ n / u₀ n) atTop (𝓝 0) := by
    refine (hdiv'.comp hsub_shift).congr' ?_; filter_upwards [eventually_ge_atTop N] with n _
    dsimp only [ψ₀, u₀, ψ₁, u₁, Function.comp_apply]; field_simp [kFact_ne_zero σ n]
  exact ⟨N, ψ₀, u₀, isOrderTwoSolFrom_kreuser_rescale p q σ hψ₁_sol,
    isOrderTwoSolFrom_kreuser_rescale p q σ hu₁_sol, hψ₀_nz, hu₀_nz, hψ₀_rat, hu₀_rat, hdiv,
    fun hqk ↦ isMinimalSol_extendFromTail hqk (isOrderTwoSolFrom_kreuser_rescale p q σ hψ₁_sol)
      (isOrderTwoSolFrom_kreuser_rescale p q σ hu₁_sol)
      ⟨N, le_rfl, hψ₀_nz N le_rfl⟩ (eventually_atTop.mpr ⟨N, hu₀_nz⟩) hdiv⟩

/-- **Kreuser–Perron power-growth theorem (`σ = τ / 2`)**: over `[RCLike K]`, if
`p n / n ^ σ → a`, `q n / n ^ τ → b ≠ 0`, `σ = τ / 2`, and `r₁ + r₂ = a`, `-(r₁ * r₂) = b` with
`‖r₁‖ < ‖r₂‖`, then there exists a tail basis `(ψ₀, u₀)` with `ψ₀ (n + 1) / (n ^ σ * ψ₀ n) → r₁`,
`u₀ (n + 1) / (n ^ σ * u₀ n) → r₂`, and `ψ₀ n / u₀ n → 0`. -/
theorem exists_kreuser_perron_eq {K : Type*} [RCLike K] {p q : ℕ → K} {a b r₁ r₂ : K} {σ τ : ℝ}
    (hb : b ≠ 0) (hστ : σ = τ / 2) (hsum : r₁ + r₂ = a) (hprod : -(r₁ * r₂) = b)
    (hr : ‖r₁‖ < ‖r₂‖)
    (hp : Tendsto (fun n : ℕ ↦ p n / (RCLike.ofReal ((n : ℝ) ^ σ) : K)) atTop (𝓝 a))
    (hq : Tendsto (fun n : ℕ ↦ q n / (RCLike.ofReal ((n : ℝ) ^ τ) : K)) atTop (𝓝 b)) :
    ∃ (N : ℕ) (ψ₀ u₀ : ℕ → K), IsOrderTwoSolFrom p q N ψ₀ ∧ IsOrderTwoSolFrom p q N u₀ ∧
      (∀ n : ℕ, N ≤ n → ψ₀ n ≠ 0) ∧ (∀ n : ℕ, N ≤ n → u₀ n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ ψ₀ (n + 1) / ((RCLike.ofReal ((n : ℝ) ^ σ) : K) * ψ₀ n)) atTop (𝓝 r₁) ∧
      Tendsto (fun n : ℕ ↦ u₀ (n + 1) / ((RCLike.ofReal ((n : ℝ) ^ σ) : K) * u₀ n)) atTop (𝓝 r₂) ∧
      Tendsto (fun n : ℕ ↦ ψ₀ n / u₀ n) atTop (𝓝 0) ∧
      ((∀ k < N, q k ≠ 0) → IsMinimalSol p q (extendFromTail p q N ψ₀)) := by
  have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ by apply hb; rw [← hprod, h0, zero_mul, neg_zero]
  have hβ_tend : Tendsto (fun n ↦ q n / (kScale K σ (n + 1) * kScale K σ n)) atTop (𝓝 b) := by
    refine (tendsto_kreuser_beta_scaled (σ := σ) (τ := τ) hq).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have h0 : τ - 2 * σ = 0 := by linarith
    simp only [h0, Real.rpow_zero, RCLike.ofReal_one, div_one]
  obtain ⟨N₀, ψ₁, u₁, hψ₁_sol, hu₁_sol, _, ⟨ρ, hρ_tend, hψ₁_succ, _, hψ₁_nz⟩, hu₁_nz, hu₁_rat,
    hdiv, _⟩ := exists_poincare_perron_tail (tendsto_kreuser_alpha hp) hβ_tend hsum hprod hr
  let N := max N₀ 1; have hNN₀ := le_max_left N₀ 1; have hNN₁ := le_max_right N₀ 1
  let ψ₀ : ℕ → K := fun n ↦ kFact K σ n * ψ₁ n; let u₀ : ℕ → K := fun n ↦ kFact K σ n * u₁ n
  have hψ₀_nz : ∀ n, N ≤ n → ψ₀ n ≠ 0 := fun n hn ↦
    mul_ne_zero (kFact_ne_zero σ n) (hψ₁_nz (Or.inl hr₁_ne) n (le_trans hNN₀ hn))
  have hu₀_nz : ∀ n, N ≤ n → u₀ n ≠ 0 := fun n hn ↦
    mul_ne_zero (kFact_ne_zero σ n) (hu₁_nz n (le_trans hNN₀ hn))
  have hψ₀_rat : Tendsto (fun n : ℕ ↦ ψ₀ (n + 1) / ((RCLike.ofReal ((n : ℝ) ^ σ) : K) * ψ₀ n))
      atTop (𝓝 r₁) := by
    refine hρ_tend.congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
    dsimp only [ψ₀]; rw [kFact_succ σ n, show kScale K σ n = RCLike.ofReal ((n : ℝ) ^ σ) by
      simp [kScale, Nat.ne_of_gt (le_trans hNN₁ hn)], hψ₁_succ n (le_trans hNN₀ hn)]
    field_simp [kFact_ne_zero σ n, rpow_ofReal_ne (K := K) (le_trans hNN₁ hn) σ,
      hψ₁_nz (Or.inl hr₁_ne) n (le_trans hNN₀ hn)]
  have hu₀_rat : Tendsto (fun n : ℕ ↦ u₀ (n + 1) / ((RCLike.ofReal ((n : ℝ) ^ σ) : K) * u₀ n))
      atTop (𝓝 r₂) := by
    refine hu₁_rat.congr' ?_; filter_upwards [eventually_ge_atTop N] with n hn
    dsimp only [u₀]; rw [kFact_succ σ n, show kScale K σ n = RCLike.ofReal ((n : ℝ) ^ σ) by
      simp [kScale, Nat.ne_of_gt (le_trans hNN₁ hn)]]
    field_simp [kFact_ne_zero σ n, rpow_ofReal_ne (K := K) (le_trans hNN₁ hn) σ,
      hu₁_nz n (le_trans hNN₀ hn)]
  have hdiv' : Tendsto (fun n ↦ ψ₀ n / u₀ n) atTop (𝓝 0) := by
    refine hdiv.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [ψ₀, u₀]; field_simp [kFact_ne_zero σ n]
  exact ⟨N, ψ₀, u₀, isOrderTwoSolFrom_kreuser_rescale p q σ (hψ₁_sol.mono hNN₀),
    isOrderTwoSolFrom_kreuser_rescale p q σ (hu₁_sol.mono hNN₀), hψ₀_nz, hu₀_nz,
    hψ₀_rat, hu₀_rat, hdiv', fun hqk ↦ isMinimalSol_extendFromTail hqk
      (isOrderTwoSolFrom_kreuser_rescale p q σ (hψ₁_sol.mono hNN₀))
      (isOrderTwoSolFrom_kreuser_rescale p q σ (hu₁_sol.mono hNN₀))
      ⟨N, le_rfl, hψ₀_nz N le_rfl⟩ (eventually_atTop.mpr ⟨N, hu₀_nz⟩) hdiv'⟩

end KreuserPerron

/-! ### 6. Active and sharpness witnesses -/

/-- Active witness combining Pincherle's theorem and Poincaré–Perron on
`x (n + 2) = (5 / 2) * x (n + 1) - x n` over `ℝ`. -/
example :
    let p : ℕ → ℝ := fun _ ↦ (5 : ℝ) / 2; let q : ℕ → ℝ := fun _ ↦ (-1 : ℝ)
    (∀ᶠ n in atTop, cfDen p q n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ cfNum p q (n + 2) / cfDen p q (n + 2)) atTop (𝓝 (-(1 / 2 : ℝ))) ∧
      ∃ φ : ℕ → ℝ, IsMinimalSol p q φ ∧
        Tendsto (fun n : ℕ ↦ φ (n + 1) / φ n) atTop (𝓝 (1 / 2 : ℝ)) := by
  dsimp only; set p : ℕ → ℝ := fun _ ↦ (5 : ℝ) / 2; set q : ℕ → ℝ := fun _ ↦ (-1 : ℝ)
  set ψ : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ n; set u : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hdiv : Tendsto (fun n ↦ ψ n / u n) atTop (𝓝 0) := by
    rw [show (fun n ↦ ψ n / u n) = fun n ↦ ((1 : ℝ) / 4) ^ n from funext fun n ↦ by
      simp only [ψ, u, div_eq_mul_inv, ← inv_pow, ← mul_pow]; norm_num]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmin : IsMinimalSol p q ψ := isMinimalSol_of_tendsto_div_zero
    (fun n ↦ by simp only [ψ, p, q, pow_succ]; ring)
    (fun n ↦ by simp only [u, p, q, pow_succ]; ring) ⟨0, by norm_num [ψ]⟩
    (Eventually.of_forall fun _ ↦ by positivity) hdiv
  obtain ⟨hden, hcf⟩ := pincherle_tendsto_cf hmin (by norm_num [ψ])
  obtain ⟨φ, hφ_min, _, hφ_rat⟩ := exists_poincare_perron_minimal (α := p) (β := q)
    tendsto_const_nhds tendsto_const_nhds (by norm_num : (1 / 2 : ℝ) + 2 = 5 / 2)
    (by norm_num : -((1 / 2 : ℝ) * 2) = -1) (by norm_num) (fun _ ↦ by norm_num)
  exact ⟨hden, by simpa [ψ] using hcf, φ, hφ_min, hφ_rat⟩

/-- Sharpness witness for `DifferenceEquation.exists_poincare_perron_minimal`:
`x (n + 2) = x (n + 1) - 2 * x n` over `ℝ` has no minimal solution. -/
example : ¬ ∃ ψ : ℕ → ℝ, IsMinimalSol (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-2 : ℝ)) ψ := by
  rintro ⟨ψ, hψ⟩; let φ : ℕ → ℝ := fun n ↦ ψ (n + 1)
  have hnp : ∀ c : ℝ, ∃ n : ℕ, φ n ≠ c * ψ n := by
    intro c; by_contra hc; push Not at hc; obtain ⟨n, hn⟩ := hψ.exists_ne_zero
    have h1 := hc n; have h2 := hc (n + 1); have hrec := hψ.isOrderTwoSol n; dsimp [φ] at h1 h2
    exact hn ((mul_eq_zero.mp (show (c ^ 2 - c + 2) * ψ n = 0 by
      calc _ = c * (c * ψ n) - c * ψ n + 2 * ψ n := by ring
        _ = ψ (n + 2) - ψ (n + 1) + 2 * ψ n := by rw [← h1, ← h2]
        _ = 0 := by linarith)).resolve_left (by nlinarith [sq_nonneg (c - 1 / 2)] :
          (0 : ℝ) < c ^ 2 - c + 2).ne')
  obtain ⟨hnev, hlim⟩ := hψ.2.2 φ (fun n ↦ by simpa only [φ] using hψ.isOrderTwoSol (n + 1)) hnp
  have hnev2 : ∀ᶠ n in atTop, ψ (n + 2) ≠ 0 := by
    dsimp only [φ] at hnev; exact (tendsto_add_atTop_nat 1).eventually hnev
  have hlim2 : Tendsto (fun n ↦ ψ (n + 1) / ψ (n + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, φ] using hlim.comp (tendsto_add_atTop_nat 1)
  have hzero : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun n ↦ ψ (n + 1) / ψ (n + 2) -
        2 * (ψ n / ψ (n + 1)) * (ψ (n + 1) / ψ (n + 2))) atTop (𝓝 0) := by
      simpa using hlim2.sub ((hlim.const_mul 2).mul hlim2)
    refine hsub0.congr' ?_; filter_upwards [hnev, hnev2] with n hn1 hn2
    have hrec := hψ.isOrderTwoSol n; dsimp only [φ] at hn1; field_simp [hn1, hn2]; linarith
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

end DifferenceEquation
