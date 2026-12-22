module

public import PaperLib.Analysis.DiscreteFractional.CesaroKernel
public import PaperLib.Analysis.DiscreteFractional.RiemannLiouville

/-!
# Nabla Composition Laws, Riemann--Liouville Power Rules, and Cesàro Growth Bounds

This module extends `PaperLib.Analysis.DiscreteFractional` with polynomial growth bounds for the
Cesàro kernel, the Cesàro-convolution representation of nabla fractional sums and low-order
Riemann--Liouville fractional differences, the nabla fractional sum semigroup law, rising-factorial
power rules and kernel annihilation for the nabla Riemann--Liouville difference, and the
right- and left-inversion formulas relating `nablaFracSum` and `nablaRLDiff`.

## Main declarations

* `DiscreteFractional.cesaroKernel_linear_le`: positivity and polynomial growth bound in `k` for
  `cesaroKernel (α * k + β) n` when `0 ≤ α` and `0 < β`.
* `DiscreteFractional.nablaFracSum_eq_sum_cesaroKernel`: finite causal Cesàro-convolution expansion
  of `nablaFracSum x₀ α y ((x₀ + 1) + n)` whenever `Real.Gamma α ≠ 0`.
* `DiscreteFractional.nablaFracSum_nablaFracSum_of_Gamma_ne_zero`,
  `DiscreteFractional.nablaFracSum_nablaFracSum`,
  `DiscreteFractional.nablaFracSum_nablaFracSum_of_le`: nabla fractional sum semigroup law under
  nonvanishing Gamma conditions on `discreteRay (x₀ + 1)`, for `α, β > 0` on `discreteRay x₀`, and
  boundary vanishing for `x ≤ x₀`.
* `DiscreteFractional.nablaRLDiff_of_le`, `DiscreteFractional.nablaRLDiff_eq_sum_cesaroKernel`,
  `DiscreteFractional.nablaRLDiff_eq_raySum_risingPow`,
  `DiscreteFractional.nablaRLDiff_eq_nablaFracSum_neg`: boundary vanishing, unconditional
  Cesàro-kernel expansion for `0 ≤ α < 1`, and rising-factorial ray-sum representation for
  `0 < α < 1`.
* `DiscreteFractional.nablaRLDiff_risingPow_div_Gamma_eq_cesaroKernel`,
  `DiscreteFractional.nablaRLDiff_risingPow_div_Gamma`,
  `DiscreteFractional.nablaRLDiff_risingPow_div_Gamma_self`,
  `DiscreteFractional.nablaRLDiff_risingPow_div_Gamma_self_eq_zero`: Riemann--Liouville nabla
  power rules and kernel annihilation on `discreteRay (x₀ + 2)`.
* `DiscreteFractional.nablaFracSum_nablaRLDiff`, `DiscreteFractional.nablaRLDiff_nablaFracSum`,
  `DiscreteFractional.nablaRLDiff_nablaRLDiff`: fractional Fundamental Theorem / inversion
  identities and Riemann--Liouville difference composition for `0 ≤ α + β < 1`.
* `DiscreteFractional.nablaRLDiff_risingPow_at_one_witness`,
  `DiscreteFractional.nablaFracSum_nablaRLDiff_witness`,
  `DiscreteFractional.nablaFracSum_nablaFracSum_off_ray_ne`,
  `DiscreteFractional.nablaRLDiff_zero_ne_raySum_risingPow`: explicit evaluation and sharpness
  witnesses.

## References

* Mustafa Aydin, Nazim I. Mahmudov, *Discrete delayed perturbation of Mittag-Leffler function
  and its application to linear fractional delayed difference system*, arXiv:2401.03299 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DiscreteFractional

section CesaroKernelBounds

/-- Nonnegativity and polynomial growth bound in `k` for the Cesàro kernel at linear orders
`α * k + β` with `0 ≤ α` and `0 < β`. -/
theorem cesaroKernel_linear_le (n : ℕ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (k : ℕ) :
    0 ≤ cesaroKernel (α * k + β) n ∧
      cesaroKernel (α * k + β) n ≤
        (α + β + n) ^ n / (n.factorial : ℝ) * ((k : ℝ) + 1) ^ n := by
  have hγ : 0 < α * (k : ℝ) + β := by positivity
  refine ⟨(cesaroKernel_pos hγ n).le, ?_⟩
  rw [cesaroKernel_eq_prod_range]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hprod : ∀ m ≤ n,
      ∏ i ∈ Finset.range m, (α * (k : ℝ) + β + (i : ℝ)) ≤
        ((α + β + (n : ℝ)) * ((k : ℝ) + 1)) ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hm)
      have hfac_le : α * (k : ℝ) + β + (m : ℝ) ≤ (α + β + (n : ℝ)) * ((k : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact mul_le_mul (ih (Nat.le_of_succ_le hm)) hfac_le (by positivity) (by positivity)
  have hprod_n := hprod n le_rfl
  rw [mul_pow] at hprod_n
  rw [div_le_iff₀ hfac]
  calc
    ∏ m ∈ Finset.range n, (α * (k : ℝ) + β + (m : ℝ))
        ≤ (α + β + (n : ℝ)) ^ n * ((k : ℝ) + 1) ^ n := hprod_n
    _ = (α + β + (n : ℝ)) ^ n / (n.factorial : ℝ) * ((k : ℝ) + 1) ^ n * (n.factorial : ℝ) := by
        field_simp [hfac.ne']

end CesaroKernelBounds

section NablaSumComposition

private lemma sum_cesaroKernel_mul_sum_cesaroKernel (α β : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        cesaroKernel α (n - j) *
          ∑ k ∈ Finset.range (j + 1), cesaroKernel β (j - k) * f k =
      ∑ k ∈ Finset.range (n + 1), cesaroKernel (α + β) (n - k) * f k := by
  have hL :
      ∑ j ∈ Finset.range (n + 1),
          cesaroKernel α (n - j) *
            ∑ k ∈ Finset.range (j + 1), cesaroKernel β (j - k) * f k =
        ∑ p ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.range (j + 1)),
          (cesaroKernel α (n - p.1) * cesaroKernel β (p.1 - p.2)) * f p.2 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_sigma']
  have hR :
      ∑ k ∈ Finset.range (n + 1), cesaroKernel (α + β) (n - k) * f k =
        ∑ q ∈ (Finset.range (n + 1)).sigma (fun k ↦ Finset.range (n - k + 1)),
          (cesaroKernel α (n - q.1 - q.2) * cesaroKernel β q.2) * f q.1 := by
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), cesaroKernel (α + β) (n - k) * f k =
          ∑ k ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (n - k + 1),
              (cesaroKernel α (n - k - i) * cesaroKernel β i) * f k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sum_range_cesaroKernel_mul α β (n - k), Finset.sum_mul]
    rw [hsplit, Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp only; omega) (by simp)
  · exact Sigma.ext rfl (by simp)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : n - p.1 = n - p.2 - (p.1 - p.2) := by omega
    rw [hsub]

/-- Finite causal Cesàro-convolution expansion of `nablaFracSum` on `discreteRay (x₀ + 1)`
whenever `Real.Gamma α ≠ 0`. -/
theorem nablaFracSum_eq_sum_cesaroKernel {x₀ α : ℝ} (hα : Real.Gamma α ≠ 0) (y : ℝ → ℝ)
    (n : ℕ) :
    nablaFracSum x₀ α y ((x₀ + 1) + (n : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), cesaroKernel α (n - j) * y ((x₀ + 1) + (j : ℝ)) := by
  rw [nablaFracSum_def, raySum_add_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have harg : (x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (j : ℝ)) - 1) = ((n - j : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hjle]
    ring
  rw [harg, ← mul_assoc, mul_comm (Real.Gamma α)⁻¹, ← div_eq_mul_inv,
    Real.risingPow_natCast_sub_one_div_Gamma hα (n - j), cesaroKernel_apply]

/-- Semigroup law for `nablaFracSum` on `discreteRay (x₀ + 1)` under nonvanishing Gamma
hypotheses `Γ(α) ≠ 0`, `Γ(β) ≠ 0`, and `Γ(α + β) ≠ 0`. -/
theorem nablaFracSum_nablaFracSum_of_Gamma_ne_zero {x₀ α β : ℝ} (hα : Real.Gamma α ≠ 0)
    (hβ : Real.Gamma β ≠ 0) (hαβ : Real.Gamma (α + β) ≠ 0) (y : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaFracSum x₀ α (nablaFracSum x₀ β y) x = nablaFracSum x₀ (α + β) y x := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [hn, nablaFracSum_eq_sum_cesaroKernel hα, nablaFracSum_eq_sum_cesaroKernel hαβ]
  have hinner :
      ∑ j ∈ Finset.range (n + 1),
          cesaroKernel α (n - j) * nablaFracSum x₀ β y ((x₀ + 1) + (j : ℝ)) =
        ∑ j ∈ Finset.range (n + 1),
          cesaroKernel α (n - j) *
            ∑ k ∈ Finset.range (j + 1), cesaroKernel β (j - k) * y ((x₀ + 1) + (k : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nablaFracSum_eq_sum_cesaroKernel hβ]
  rw [hinner, sum_cesaroKernel_mul_sum_cesaroKernel]

/-- Boundary vanishing of the iterated nabla fractional sum for `x ≤ x₀` (in particular at
`x = x₀`): both sides of the semigroup law equal `0`. -/
theorem nablaFracSum_nablaFracSum_of_le (x₀ α β : ℝ) (y : ℝ → ℝ) {x : ℝ} (hx : x ≤ x₀) :
    nablaFracSum x₀ α (nablaFracSum x₀ β y) x = nablaFracSum x₀ (α + β) y x := by
  rw [nablaFracSum_of_le x₀ α _ hx, nablaFracSum_of_le x₀ (α + β) y hx]

/-- **Nabla fractional sum semigroup law** on `discreteRay x₀` for positive orders `α > 0` and
`β > 0`. At the basepoint `x = x₀` both sides equal `0`, while off `discreteRay x₀` the identity
can fail (see `DiscreteFractional.nablaFracSum_nablaFracSum_off_ray_ne`). -/
theorem nablaFracSum_nablaFracSum {x₀ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (y : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ discreteRay x₀) :
    nablaFracSum x₀ α (nablaFracSum x₀ β y) x = nablaFracSum x₀ (α + β) y x := by
  obtain ⟨m, hm⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [hm]
  cases m with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact nablaFracSum_nablaFracSum_of_le x₀ α β y le_rfl
  | succ n =>
    have hx' : x₀ + ((n + 1 : ℕ) : ℝ) ∈ discreteRay (x₀ + 1) := by
      refine ⟨n, ?_⟩
      push_cast
      ring
    exact nablaFracSum_nablaFracSum_of_Gamma_ne_zero
      (Real.Gamma_pos_of_pos hα).ne'
      (Real.Gamma_pos_of_pos hβ).ne'
      (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne' y hx'

end NablaSumComposition

section NablaRLDiffRepresentations

/-- Boundary vanishing of the low-order nabla Riemann--Liouville fractional difference for
`x ≤ x₀`. -/
theorem nablaRLDiff_of_le {x₀ α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (y : ℝ → ℝ) {x : ℝ}
    (hx : x ≤ x₀) :
    nablaRLDiff x₀ α y x = 0 := by
  rw [nablaRLDiff_eq_backwardDiff_nablaFracSum h0 h1, backwardDiff_apply,
    nablaFracSum_of_le x₀ (1 - α) y hx, nablaFracSum_of_le x₀ (1 - α) y (by linarith), sub_self]

/-- Unconditional Cesàro-kernel convolution representation of `nablaRLDiff x₀ α y` on
`discreteRay (x₀ + 1)` for `0 ≤ α < 1` (including the boundary `α = 0`). -/
theorem nablaRLDiff_eq_sum_cesaroKernel {x₀ α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (y : ℝ → ℝ)
    (n : ℕ) :
    nablaRLDiff x₀ α y ((x₀ + 1) + (n : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), cesaroKernel (-α) (n - j) * y ((x₀ + 1) + (j : ℝ)) := by
  have hΓ : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr h1)).ne'
  rw [nablaRLDiff_eq_backwardDiff_nablaFracSum h0 h1, backwardDiff_apply]
  cases n with
  | zero =>
    have h0_sub : (x₀ + 1) + ((0 : ℕ) : ℝ) - 1 = x₀ := by simp
    rw [h0_sub, nablaFracSum_self, sub_zero, nablaFracSum_eq_sum_cesaroKernel hΓ]
    simp
  | succ m =>
    have hpred : (x₀ + 1) + ((m + 1 : ℕ) : ℝ) - 1 = (x₀ + 1) + (m : ℝ) := by
      push_cast
      ring
    rw [hpred, nablaFracSum_eq_sum_cesaroKernel hΓ, nablaFracSum_eq_sum_cesaroKernel hΓ,
      Finset.sum_range_succ, Nat.sub_self, cesaroKernel_zero_right, add_sub_right_comm,
      ← Finset.sum_sub_distrib]
    have hdiff :
        ∑ j ∈ Finset.range (m + 1),
            (cesaroKernel (1 - α) (m + 1 - j) * y ((x₀ + 1) + (j : ℝ)) -
              cesaroKernel (1 - α) (m - j) * y ((x₀ + 1) + (j : ℝ))) =
          ∑ j ∈ Finset.range (m + 1),
            cesaroKernel (-α) (m + 1 - j) * y ((x₀ + 1) + (j : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      have hpas := cesaroKernel_succ_succ (-α) (m - j)
      rw [show -α + 1 = 1 - α by ring] at hpas
      have hker : cesaroKernel (1 - α) ((m - j) + 1) - cesaroKernel (1 - α) (m - j) =
          cesaroKernel (-α) ((m - j) + 1) := by linarith
      rw [hsub, ← sub_mul, hker]
    rw [hdiff, ← cesaroKernel_zero_right (-α), ← Nat.sub_self (m + 1), ← Finset.sum_range_succ]

private lemma gamma_neg_ne_zero_of_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Real.Gamma (-α) ≠ 0 := by
  intro hzero
  obtain ⟨k, hk⟩ := (Real.Gamma_eq_zero_iff (-α)).mp hzero
  have hk_eq : (k : ℝ) = α := by linarith
  have hk0 : 0 < (k : ℝ) := hk_eq.symm ▸ h0
  have hk1 : (k : ℝ) < 1 := hk_eq.symm ▸ h1
  have hk_nat : 0 < k ∧ k < 1 := ⟨by exact_mod_cast hk0, by exact_mod_cast hk1⟩
  omega

/-- Rising-factorial ray-sum representation of the nabla Riemann--Liouville fractional difference
for `0 < α < 1` on `discreteRay x₀`. -/
theorem nablaRLDiff_eq_raySum_risingPow {x₀ α : ℝ} (h0 : 0 < α) (h1 : α < 1) (y : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ discreteRay x₀) :
    nablaRLDiff x₀ α y x =
      (Real.Gamma (-α))⁻¹ *
        raySum (x₀ + 1) x (fun s ↦ Real.risingPow (x - (s - 1)) (-α - 1) * y s) := by
  obtain ⟨m, hm⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [hm]
  cases m with
  | zero =>
    rw [Nat.cast_zero, add_zero, nablaRLDiff_of_le h0.le h1 y le_rfl,
      raySum_of_lt (lt_add_one x₀), mul_zero]
  | succ n =>
    have hx' : x₀ + ((n + 1 : ℕ) : ℝ) = (x₀ + 1) + (n : ℝ) := by
      push_cast
      ring
    have hΓ : Real.Gamma (-α) ≠ 0 := gamma_neg_ne_zero_of_Ioo h0 h1
    rw [hx', nablaRLDiff_eq_sum_cesaroKernel h0.le h1, raySum_add_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have harg : (x₀ + 1) + (n : ℝ) - (((x₀ + 1) + (j : ℝ)) - 1) = ((n - j : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hjle]
      ring
    rw [harg, ← mul_assoc, mul_comm (Real.Gamma (-α))⁻¹, ← div_eq_mul_inv,
      Real.risingPow_natCast_sub_one_div_Gamma hΓ (n - j), cesaroKernel_apply]

/-- Identification of `nablaRLDiff x₀ α` with `nablaFracSum x₀ (-α)` on `discreteRay x₀` for
`0 < α < 1`. -/
theorem nablaRLDiff_eq_nablaFracSum_neg {x₀ α : ℝ} (h0 : 0 < α) (h1 : α < 1) (y : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ discreteRay x₀) :
    nablaRLDiff x₀ α y x = nablaFracSum x₀ (-α) y x :=
  nablaRLDiff_eq_raySum_risingPow h0 h1 y hx

end NablaRLDiffRepresentations

section NablaRLDiffPowerRules

/-- **Nabla Riemann--Liouville power rule** in Cesàro-kernel form: for `0 ≤ α < 1` and
`Real.Gamma β ≠ 0`, `nablaRLDiff x₀ α` sends `s ↦ (s - x₀)^{\overline{β - 1}} / Γ(β)` at
`(x₀ + 1) + n` to `cesaroKernel (β - α) n` without requiring `Γ(β - α) ≠ 0`. -/
theorem nablaRLDiff_risingPow_div_Gamma_eq_cesaroKernel {x₀ α β : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (hβ : Real.Gamma β ≠ 0) (n : ℕ) :
    nablaRLDiff x₀ α (fun s ↦ Real.risingPow (s - x₀) (β - 1) / Real.Gamma β)
        ((x₀ + 1) + (n : ℝ)) =
      cesaroKernel (β - α) n := by
  rw [nablaRLDiff_eq_sum_cesaroKernel h0 h1]
  have hsum :
      ∑ j ∈ Finset.range (n + 1),
          cesaroKernel (-α) (n - j) *
            (Real.risingPow (((x₀ + 1) + (j : ℝ)) - x₀) (β - 1) / Real.Gamma β) =
        ∑ j ∈ Finset.range (n + 1), cesaroKernel (-α) (n - j) * cesaroKernel β j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : (x₀ + 1) + (j : ℝ) - x₀ = (j : ℝ) + 1 := by ring
    rw [harg, Real.risingPow_natCast_sub_one_div_Gamma hβ j, ← cesaroKernel_apply]
  rw [hsum, sum_range_cesaroKernel_mul, neg_add_eq_sub]

/-- **Nabla Riemann--Liouville fractional difference power rule** on `discreteRay (x₀ + 1)`
for `0 ≤ α < 1`, `Γ(β) ≠ 0`, and `Γ(β - α) ≠ 0`. -/
theorem nablaRLDiff_risingPow_div_Gamma {x₀ α β : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (hβ : Real.Gamma β ≠ 0) (hβα : Real.Gamma (β - α) ≠ 0) {x : ℝ}
    (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaRLDiff x₀ α (fun s ↦ Real.risingPow (s - x₀) (β - 1) / Real.Gamma β) x =
      Real.risingPow (x - x₀) (β - α - 1) / Real.Gamma (β - α) := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [hn, nablaRLDiff_risingPow_div_Gamma_eq_cesaroKernel h0 h1 hβ n, cesaroKernel_apply,
    ← Real.risingPow_natCast_sub_one_div_Gamma hβα n,
    show (x₀ + 1) + (n : ℝ) - x₀ = (n : ℝ) + 1 by ring]

/-- **Kernel identity for `nablaRLDiff`**: for `0 ≤ α < 1` with `Γ(α) ≠ 0` (i.e. `0 < α < 1`),
`nablaRLDiff x₀ α` sends `s ↦ (s - x₀)^{\overline{α - 1}} / Γ(α)` on `discreteRay (x₀ + 1)` to
the point-mass `if x = x₀ + 1 then 1 else 0`. -/
theorem nablaRLDiff_risingPow_div_Gamma_self {x₀ α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (hα : Real.Gamma α ≠ 0) {x : ℝ} (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaRLDiff x₀ α (fun s ↦ Real.risingPow (s - x₀) (α - 1) / Real.Gamma α) x =
      if x = x₀ + 1 then 1 else 0 := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [hn, nablaRLDiff_risingPow_div_Gamma_eq_cesaroKernel h0 h1 hα n, sub_self,
    cesaroKernel_zero_left]
  have hiff : (n = 0) ↔ ((x₀ + 1) + (n : ℝ) = x₀ + 1) := by
    constructor
    · intro h
      subst h
      simp
    · intro h
      have hcast : (n : ℝ) = 0 := by linarith
      exact_mod_cast hcast
  by_cases hn0 : n = 0
  · simp [hn0]
  · have hne : (x₀ + 1) + (n : ℝ) ≠ x₀ + 1 := mt hiff.mpr hn0
    simp [hn0, hne]

/-- Annihilation of `s ↦ (s - x₀)^{\overline{α - 1}} / Γ(α)` by `nablaRLDiff x₀ α` everywhere
on `discreteRay (x₀ + 2)`. -/
theorem nablaRLDiff_risingPow_div_Gamma_self_eq_zero {x₀ α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (hα : Real.Gamma α ≠ 0) {x : ℝ} (hx : x ∈ discreteRay (x₀ + 2)) :
    nablaRLDiff x₀ α (fun s ↦ Real.risingPow (s - x₀) (α - 1) / Real.Gamma α) x = 0 := by
  have hx1 : x ∈ discreteRay (x₀ + 1) := by
    obtain ⟨m, hm⟩ := eq_add_natCast_of_mem_discreteRay hx
    refine ⟨m + 1, ?_⟩
    rw [hm]
    push_cast
    ring
  have hne : x ≠ x₀ + 1 := by
    have hle : x₀ + 2 ≤ x := le_of_mem_discreteRay hx
    linarith
  rw [nablaRLDiff_risingPow_div_Gamma_self h0 h1 hα hx1]
  simp [hne]

end NablaRLDiffPowerRules

section NablaInversionAndDiffComposition

/-- **Nabla fractional sum of a Riemann--Liouville fractional difference** (right-inversion with
initial-value boundary term): for `0 < β < 1` and `x ∈ discreteRay (x₀ + 1)`,
`nablaFracSum x₀ β (nablaRLDiff (x₀ - 1) β y) x =
  y x - (Real.risingPow (x - (x₀ - 1)) (β - 1) / Real.Gamma β) * y x₀`. -/
theorem nablaFracSum_nablaRLDiff {x₀ β : ℝ} (h0 : 0 < β) (h1 : β < 1) (y : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaFracSum x₀ β (nablaRLDiff (x₀ - 1) β y) x =
      y x - (Real.risingPow (x - (x₀ - 1)) (β - 1) / Real.Gamma β) * y x₀ := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos h0).ne'
  rw [hn, nablaFracSum_eq_sum_cesaroKernel hΓ]
  have hexpand :
      ∑ j ∈ Finset.range (n + 1),
          cesaroKernel β (n - j) * nablaRLDiff (x₀ - 1) β y ((x₀ + 1) + (j : ℝ)) =
        (∑ j ∈ Finset.range (n + 1),
            cesaroKernel β (n - j) * (cesaroKernel (-β) (j + 1) * y x₀)) +
          ∑ j ∈ Finset.range (n + 1),
            cesaroKernel β (n - j) *
              ∑ k ∈ Finset.range (j + 1),
                cesaroKernel (-β) (j - k) * y ((x₀ + 1) + (k : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt : (x₀ + 1) + (j : ℝ) = ((x₀ - 1) + 1) + ((j + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hpt, nablaRLDiff_eq_sum_cesaroKernel h0.le h1 y (j + 1), Finset.sum_range_succ',
      Nat.cast_zero, add_zero, sub_add_cancel, Nat.sub_zero, add_comm, mul_add]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkpt : x₀ + ((k + 1 : ℕ) : ℝ) = (x₀ + 1) + (k : ℝ) := by
      push_cast
      ring
    rw [hkpt, Nat.succ_sub_succ_eq_sub]
  have hbody :
      ∑ j ∈ Finset.range (n + 1),
          cesaroKernel β (n - j) *
            ∑ k ∈ Finset.range (j + 1),
              cesaroKernel (-β) (j - k) * y ((x₀ + 1) + (k : ℝ)) =
        y ((x₀ + 1) + (n : ℝ)) := by
    rw [sum_cesaroKernel_mul_sum_cesaroKernel, add_neg_cancel, Finset.sum_range_succ,
      Nat.sub_self, cesaroKernel_zero_left]
    have hzero :
        ∑ k ∈ Finset.range n, cesaroKernel 0 (n - k) * y ((x₀ + 1) + (k : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)]
    rw [hzero, zero_add]
    simp
  have hvanish0 :
      ∑ j ∈ Finset.range (n + 1),
          cesaroKernel β (n + 1 - (j + 1)) * cesaroKernel (-β) (j + 1) +
        cesaroKernel β (n + 1) = 0 := by
    have h := sum_range_cesaroKernel_neg_cancel β (n + 1)
    rw [Finset.sum_range_succ', Nat.sub_zero, cesaroKernel_zero_right, mul_one] at h
    simpa using h
  have hcoeff :
      ∑ j ∈ Finset.range (n + 1), cesaroKernel β (n - j) * cesaroKernel (-β) (j + 1) =
        -cesaroKernel β (n + 1) := by
    have hcongr :
        ∑ j ∈ Finset.range (n + 1),
            cesaroKernel β (n + 1 - (j + 1)) * cesaroKernel (-β) (j + 1) =
          ∑ j ∈ Finset.range (n + 1), cesaroKernel β (n - j) * cesaroKernel (-β) (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hcongr] at hvanish0
    linarith
  have hker_bnd :
      cesaroKernel β (n + 1) =
        Real.risingPow (((x₀ + 1) + (n : ℝ)) - (x₀ - 1)) (β - 1) / Real.Gamma β := by
    rw [cesaroKernel_apply, ← Real.risingPow_natCast_sub_one_div_Gamma hΓ (n + 1),
      show ((x₀ + 1) + (n : ℝ)) - (x₀ - 1) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  have hbnd :
      ∑ j ∈ Finset.range (n + 1),
          cesaroKernel β (n - j) * (cesaroKernel (-β) (j + 1) * y x₀) =
        -(Real.risingPow (((x₀ + 1) + (n : ℝ)) - (x₀ - 1)) (β - 1) / Real.Gamma β) * y x₀ := by
    have hfactor :
        ∑ j ∈ Finset.range (n + 1),
            cesaroKernel β (n - j) * (cesaroKernel (-β) (j + 1) * y x₀) =
          (∑ j ∈ Finset.range (n + 1),
              cesaroKernel β (n - j) * cesaroKernel (-β) (j + 1)) * y x₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfactor, hcoeff, hker_bnd, neg_mul]
  rw [hexpand, hbody, hbnd]
  ring

/-- **Left-inversion of `nablaFracSum` by `nablaRLDiff`**: for `0 < α < 1` and
`x ∈ discreteRay (x₀ + 1)`, `nablaRLDiff x₀ α (nablaFracSum x₀ α y) x = y x`. -/
theorem nablaRLDiff_nablaFracSum {x₀ α : ℝ} (h0 : 0 < α) (h1 : α < 1) (y : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ discreteRay (x₀ + 1)) :
    nablaRLDiff x₀ α (nablaFracSum x₀ α y) x = y x := by
  obtain ⟨n, hn⟩ := eq_add_natCast_of_mem_discreteRay hx
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos h0).ne'
  rw [hn, nablaRLDiff_eq_sum_cesaroKernel h0.le h1]
  have hinner :
      ∑ j ∈ Finset.range (n + 1),
          cesaroKernel (-α) (n - j) * nablaFracSum x₀ α y ((x₀ + 1) + (j : ℝ)) =
        ∑ j ∈ Finset.range (n + 1),
          cesaroKernel (-α) (n - j) *
            ∑ k ∈ Finset.range (j + 1), cesaroKernel α (j - k) * y ((x₀ + 1) + (k : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nablaFracSum_eq_sum_cesaroKernel hΓ]
  rw [hinner, sum_cesaroKernel_mul_sum_cesaroKernel, neg_add_cancel, Finset.sum_range_succ,
    Nat.sub_self, cesaroKernel_zero_left]
  have hzero :
      ∑ k ∈ Finset.range n, cesaroKernel 0 (n - k) * y ((x₀ + 1) + (k : ℝ)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)]
  rw [hzero, zero_add]
  simp

/-- Composition law for low-order nabla Riemann--Liouville fractional differences on
`discreteRay x₀` whenever `0 ≤ α`, `0 ≤ β`, and `α + β < 1`. -/
theorem nablaRLDiff_nablaRLDiff {x₀ α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β < 1)
    (y : ℝ → ℝ) {x : ℝ} (hx : x ∈ discreteRay x₀) :
    nablaRLDiff x₀ α (nablaRLDiff x₀ β y) x = nablaRLDiff x₀ (α + β) y x := by
  have hα1 : α < 1 := by linarith
  have hβ1 : β < 1 := by linarith
  have hsum0 : 0 ≤ α + β := add_nonneg hα hβ
  obtain ⟨m, hm⟩ := eq_add_natCast_of_mem_discreteRay hx
  rw [hm]
  cases m with
  | zero =>
    rw [Nat.cast_zero, add_zero, nablaRLDiff_of_le hα hα1 _ le_rfl,
      nablaRLDiff_of_le hsum0 hsum y le_rfl]
  | succ n =>
    have hx' : x₀ + ((n + 1 : ℕ) : ℝ) = (x₀ + 1) + (n : ℝ) := by
      push_cast
      ring
    rw [hx', nablaRLDiff_eq_sum_cesaroKernel hα hα1, nablaRLDiff_eq_sum_cesaroKernel hsum0 hsum]
    have hinner :
        ∑ j ∈ Finset.range (n + 1),
            cesaroKernel (-α) (n - j) * nablaRLDiff x₀ β y ((x₀ + 1) + (j : ℝ)) =
          ∑ j ∈ Finset.range (n + 1),
            cesaroKernel (-α) (n - j) *
              ∑ k ∈ Finset.range (j + 1), cesaroKernel (-β) (j - k) * y ((x₀ + 1) + (k : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [nablaRLDiff_eq_sum_cesaroKernel hβ hβ1]
    rw [hinner, sum_cesaroKernel_mul_sum_cesaroKernel, neg_add]

end NablaInversionAndDiffComposition

section Witnesses

/-- Positive and annihilation witness for `nablaRLDiff_risingPow_div_Gamma_self`:
`nablaRLDiff 0 (1 / 2) (fun s ↦ risingPow s (-1 / 2) / Γ(1 / 2))` evaluates to `1` at `x = 1`
and `0` at `x = 2`. -/
theorem nablaRLDiff_risingPow_at_one_witness :
    nablaRLDiff 0 (1 / 2) (fun s ↦ Real.risingPow s (-1 / 2) / Real.Gamma (1 / 2)) 1 = 1 ∧
      nablaRLDiff 0 (1 / 2) (fun s ↦ Real.risingPow s (-1 / 2) / Real.Gamma (1 / 2)) 2 = 0 := by
  have hΓ : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hfun : (fun s : ℝ ↦ Real.risingPow s (-1 / 2) / Real.Gamma (1 / 2)) =
      fun s ↦ Real.risingPow (s - 0) (1 / 2 - 1) / Real.Gamma (1 / 2) := by
    ext s
    norm_num
  have h1 : (1 : ℝ) ∈ discreteRay (0 + 1 : ℝ) := ⟨0, by norm_num⟩
  have h2 : (2 : ℝ) ∈ discreteRay (0 + 2 : ℝ) := ⟨0, by norm_num⟩
  rw [hfun,
    nablaRLDiff_risingPow_div_Gamma_self (by norm_num) (by norm_num) hΓ h1,
    nablaRLDiff_risingPow_div_Gamma_self_eq_zero (by norm_num) (by norm_num) hΓ h2]
  norm_num

/-- Positive witness for `nablaFracSum_nablaRLDiff` showing the nonzero initial-value boundary
correction: at `x₀ = 1`, `β = 1 / 2`, `y ≡ 1`, `nablaFracSum 1 (1 / 2) (nablaRLDiff 0 (1 / 2) 1)`
evaluates to `1 / 2` at `x = 2` and `5 / 8` at `x = 3`. -/
theorem nablaFracSum_nablaRLDiff_witness :
    nablaFracSum 1 (1 / 2) (nablaRLDiff (1 - 1) (1 / 2) (fun _ ↦ 1)) 2 = 1 / 2 ∧
      nablaFracSum 1 (1 / 2) (nablaRLDiff (1 - 1) (1 / 2) (fun _ ↦ 1)) 3 = 5 / 8 := by
  have hΓ : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hmem2 : (2 : ℝ) ∈ discreteRay (1 + 1 : ℝ) := ⟨0, by norm_num⟩
  have hmem3 : (3 : ℝ) ∈ discreteRay (1 + 1 : ℝ) := ⟨1, by norm_num⟩
  have hw2 :
      nablaFracSum 1 (1 / 2) (nablaRLDiff (1 - 1) (1 / 2) (fun _ ↦ 1)) 2 = 1 / 2 := by
    rw [nablaFracSum_nablaRLDiff (by norm_num) (by norm_num) _ hmem2,
      show (2 : ℝ) - (1 - 1) = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.risingPow_natCast_sub_one_div_Gamma hΓ 1, ← cesaroKernel_apply,
      cesaroKernel_half_witnesses.2.1]
    norm_num
  have hw3 :
      nablaFracSum 1 (1 / 2) (nablaRLDiff (1 - 1) (1 / 2) (fun _ ↦ 1)) 3 = 5 / 8 := by
    rw [nablaFracSum_nablaRLDiff (by norm_num) (by norm_num) _ hmem3,
      show (3 : ℝ) - (1 - 1) = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.risingPow_natCast_sub_one_div_Gamma hΓ 2, ← cesaroKernel_apply,
      cesaroKernel_half_witnesses.2.2.1]
    norm_num
  exact ⟨hw2, hw3⟩

/-- Off-ray sharpness witness for `nablaFracSum_nablaFracSum`: `3 / 2 ∉ discreteRay 0`, and at
`α = 1`, `β = 1`, `y ≡ 1`, `nablaFracSum 0 1 (nablaFracSum 0 1 1) (3 / 2) = 1 ≠ 3 / 2 =
nablaFracSum 0 (1 + 1) 1 (3 / 2)`. -/
theorem nablaFracSum_nablaFracSum_off_ray_ne :
    (3 / 2 : ℝ) ∉ discreteRay (0 : ℝ) ∧
      nablaFracSum 0 1 (nablaFracSum 0 1 (fun _ ↦ 1)) (3 / 2) ≠
        nablaFracSum 0 (1 + 1) (fun _ ↦ 1) (3 / 2) := by
  constructor
  · rintro ⟨n, hn⟩
    have h2 : 2 * (n : ℝ) = 3 := by linarith
    have hnat : 2 * n = 3 := by exact_mod_cast h2
    omega
  · have hlhs : nablaFracSum 0 1 (nablaFracSum 0 1 (fun _ ↦ 1)) (3 / 2) = 1 := by
      have hfl : Nat.floor ((3 / 2 : ℝ) - (0 + 1 : ℝ)) = 0 := by
        rw [Nat.floor_eq_zero]
        norm_num
      rw [nablaFracSum_one, raySum_of_le (by norm_num), hfl, Finset.sum_range_one, Nat.cast_zero,
        add_zero, nablaFracSum_one, show (0 + 1 : ℝ) = 1 by norm_num, raySum_self]
    have hrhs : nablaFracSum 0 (1 + 1) (fun _ ↦ 1) (3 / 2) = 3 / 2 := by
      have hfl : Nat.floor ((3 / 2 : ℝ) - 1) = 0 := by
        rw [Nat.floor_eq_zero]
        norm_num
      have hΓ2 : Real.Gamma (2 : ℝ) = 1 := by simp
      have hΓ32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      rw [nablaFracSum_def, zero_add, raySum_of_le (by norm_num), hfl, Finset.sum_range_one,
        Nat.cast_zero, add_zero, show (1 : ℝ) + 1 = 2 by norm_num, hΓ2, inv_one, one_mul, mul_one,
        show (3 / 2 : ℝ) - (1 - 1) = 3 / 2 by norm_num,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.risingPow_one _ hΓ32]
    rw [hlhs, hrhs]
    norm_num

/-- Sharpness witness for `0 < α` in `nablaRLDiff_eq_raySum_risingPow`: at `α = 0`,
`nablaRLDiff 0 0 (fun _ ↦ 1) 1 = 1`, whereas `(Real.Gamma (-0))⁻¹ * raySum ... = 0`. -/
theorem nablaRLDiff_zero_ne_raySum_risingPow :
    nablaRLDiff 0 0 (fun _ ↦ 1) 1 ≠
      (Real.Gamma (-(0 : ℝ)))⁻¹ *
        raySum (0 + 1) 1 (fun s ↦ Real.risingPow (1 - (s - 1)) (-(0 : ℝ) - 1) * 1) := by
  have hmem : (1 : ℝ) ∈ discreteRay (0 + 1 : ℝ) := ⟨0, by norm_num⟩
  rw [nablaRLDiff_zero 0 (fun _ ↦ 1) hmem]
  simp

end Witnesses

end DiscreteFractional
