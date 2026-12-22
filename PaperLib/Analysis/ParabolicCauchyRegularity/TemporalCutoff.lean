module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quantitative Interval Absorption Iteration and Temporal Parabolic Cutoffs

Positive-time parabolic interior smoothing relies on two domain-agnostic analytical tools on closed
time slabs `E × [s, t₁]`: a quantitative Giaquinta–Giusti–Simon geometric-subinterval
absorption-iteration lemma eliminating non-coercive higher norms across `[t₀, t₀ + τ]`, and a
purely temporal clamped cubic Hermite cutoff `χ_{s, σ}(x, t) = ψ((t - s) / σ)` in
`ParabolicC2HolderSpace α E ℝ hst₁` with identically vanishing spatial derivatives and sharp
singular-width bounds as `σ → 0⁺`.

## Main declarations

* `TauCeti.apply_add_le_max_inv_mul_add_mul_rpow_neg`,
  `TauCeti.exists_apply_add_le_mul_add_mul_rpow_neg`: quantitative interval absorption-iteration
  inequality along geometric subintervals `s_k = t₀ + θ ^ k * τ`.
* `TauCeti.hermiteRamp`, `TauCeti.hermiteRampDeriv`, `TauCeti.hasDerivAt_hermiteRamp`,
  `TauCeti.lipschitzWith_hermiteRamp`, `TauCeti.lipschitzWith_hermiteRampDeriv`: the clamped cubic
  Hermite ramp `ψ(z) = 3 z² - 2 z³` on `[0, 1]` and its piecewise quadratic derivative `ψ'`.
* `TauCeti.ParabolicC2HolderSpace.temporalHermiteCutoff`: purely temporal cutoff in
  `ParabolicC2HolderSpace α E ℝ hst₁` (`α ≤ 1`, `s < t₁`, `0 < σ`), vanishing at `t = s` and equal
  to `1` on `E × [s + σ, t₁]`, with `spatialFDerivL = 0` and `spatialSecondFDerivL = 0`.
* `TauCeti.ParabolicC2HolderSpace.norm_timeDerivL_temporalHermiteCutoff_le`,
  `TauCeti.ParabolicC2HolderSpace.nnHolderNorm_timeDerivL_temporalHermiteCutoff_le`,
  `TauCeti.ParabolicC2HolderSpace.nnHolderNorm_valueHolderL_temporalHermiteCutoff_le`: sharp
  `σ⁻¹`, `σ ^ (-(1 + α / 2))`, and `σ ^ (-α / 2)` bounds for `temporalHermiteCutoff`.
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace TauCeti

/-! ### Quantitative interval absorption-iteration lemma -/

section AbsorptionIteration

/-- **Quantitative interval absorption-iteration lemma (explicit constant).** Let `t₀ : ℝ`,
`0 < τ`, `0 ≤ δ < 1`, `0 < γ`, and `0 ≤ A`, `0 ≤ B`. If `Φ : ℝ → ℝ` is bounded above on
`Icc t₀ (t₀ + τ)` and satisfies `Φ r ≤ δ * Φ s + A + B * (r - s) ^ (-γ)` whenever
`t₀ ≤ s < r ≤ t₀ + τ`, then with `θ = (1 + δ ^ γ⁻¹) / 2`,
`Φ (t₀ + τ) ≤ max (1 - δ)⁻¹ ((1 - θ) ^ (-γ) * (1 - δ * θ ^ (-γ))⁻¹) * (A + B * τ ^ (-γ))`. -/
theorem apply_add_le_max_inv_mul_add_mul_rpow_neg {Φ : ℝ → ℝ} {t₀ τ δ γ A B : ℝ}
    (hτ : 0 < τ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hγ : 0 < γ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbdd : BddAbove (Φ '' Icc t₀ (t₀ + τ)))
    (hΦ : ∀ s r, t₀ ≤ s → s < r → r ≤ t₀ + τ → Φ r ≤ δ * Φ s + A + B * (r - s) ^ (-γ)) :
    let θ := (1 + δ ^ γ⁻¹) / 2
    Φ (t₀ + τ) ≤
      max (1 - δ)⁻¹ ((1 - θ) ^ (-γ) * (1 - δ * θ ^ (-γ))⁻¹) * (A + B * τ ^ (-γ)) := by
  intro θ
  rcases hδ₀.eq_or_lt with rfl | hδ_pos
  · have hstep := hΦ t₀ (t₀ + τ) le_rfl (by linarith) le_rfl
    rw [zero_mul, zero_add, add_sub_cancel_left] at hstep
    have h1_le : (1 : ℝ) ≤ max (1 - (0 : ℝ))⁻¹ ((1 - θ) ^ (-γ) * (1 - 0 * θ ^ (-γ))⁻¹) := by
      have h1 : (1 : ℝ) = (1 - (0 : ℝ))⁻¹ := by norm_num
      exact h1 ▸ le_max_left _ _
    exact hstep.trans (le_mul_of_one_le_left (by positivity) h1_le)
  · obtain ⟨M, hM⟩ := hbdd
    have hδγ_pos : 0 < δ ^ γ⁻¹ := Real.rpow_pos_of_pos hδ_pos _
    have hδγ_lt : δ ^ γ⁻¹ < 1 := Real.rpow_lt_one hδ_pos.le hδ₁ (inv_pos.2 hγ)
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith
    have hθ_lt : θ < 1 := by dsimp [θ]; linarith
    have hδγ_lt_θ : δ ^ γ⁻¹ < θ := by dsimp [θ]; linarith
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ_lt
    set ρ := δ * θ ^ (-γ)
    have hρ_nonneg : 0 ≤ ρ := mul_nonneg hδ_pos.le (Real.rpow_nonneg hθ_pos.le _)
    have hρ_lt : ρ < 1 := by
      have hδ_lt_θγ : δ < θ ^ γ := by
        calc δ = (δ ^ γ⁻¹) ^ γ := by
              rw [← Real.rpow_mul hδ_pos.le, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
          _ < θ ^ γ := Real.rpow_lt_rpow hδγ_pos.le hδγ_lt_θ hγ
      dsimp [ρ]
      rw [Real.rpow_neg hθ_pos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hθ_pos γ)]
      exact hδ_lt_θγ
    set s : ℕ → ℝ := fun k ↦ t₀ + θ ^ k * τ
    have hs_mem : ∀ k, s k ∈ Icc t₀ (t₀ + τ) := fun k ↦
      ⟨by dsimp [s]; linarith [mul_nonneg (pow_nonneg hθ_pos.le k) hτ.le],
       by dsimp [s]; nlinarith [pow_le_one₀ hθ_pos.le hθ_lt.le (n := k)]⟩
    have hgap : ∀ k, s k - s (k + 1) = θ ^ k * ((1 - θ) * τ) := fun k ↦ by
      simp only [s, pow_succ]; ring
    set K := (1 - θ) ^ (-γ) * τ ^ (-γ)
    have hgapγ : ∀ k, (s k - s (k + 1)) ^ (-γ) = (θ ^ (-γ)) ^ k * K := fun k ↦ by
      rw [hgap k, Real.mul_rpow (pow_nonneg hθ_pos.le k) (by positivity),
        Real.rpow_pow_comm hθ_pos.le, Real.mul_rpow h1θ.le hτ.le]
    have hiter : ∀ m : ℕ, Φ (t₀ + τ) ≤ δ ^ m * Φ (s m) +
        ∑ k ∈ Finset.range m, (A * δ ^ k + B * K * ρ ^ k) := fun m ↦ by
      induction m with
      | zero => simp [s]
      | succ m ih =>
        have hlt : s (m + 1) < s m := by rw [← sub_pos, hgap m]; positivity
        have hstep := hΦ (s (m + 1)) (s m) (hs_mem (m + 1)).1 hlt (hs_mem m).2
        rw [hgapγ m] at hstep
        calc Φ (t₀ + τ)
            ≤ δ ^ m * (δ * Φ (s (m + 1)) + A + B * ((θ ^ (-γ)) ^ m * K)) +
                ∑ k ∈ Finset.range m, (A * δ ^ k + B * K * ρ ^ k) :=
              ih.trans (add_le_add
                (mul_le_mul_of_nonneg_left hstep (pow_nonneg hδ_pos.le m)) le_rfl)
          _ = δ ^ (m + 1) * Φ (s (m + 1)) +
                ∑ k ∈ Finset.range (m + 1), (A * δ ^ k + B * K * ρ ^ k) := by
              rw [Finset.sum_range_succ, pow_succ]; simp only [ρ, mul_pow]; ring
    set L := (1 - δ)⁻¹ * A + (1 - θ) ^ (-γ) * (1 - ρ)⁻¹ * (B * τ ^ (-γ))
    have hbound : ∀ m : ℕ, Φ (t₀ + τ) ≤ δ ^ m * max M 0 + L := fun m ↦ by
      have hΦM : Φ (s m) ≤ max M 0 :=
        (hM (mem_image_of_mem Φ (hs_mem m))).trans (le_max_left _ _)
      refine (hiter m).trans (add_le_add
        (mul_le_mul_of_nonneg_left hΦM (pow_nonneg hδ_pos.le m)) ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hgδ := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hδ_pos.le hδ₁
      have hgρ := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hρ_nonneg hρ_lt
      rw [pow_zero, one_div, ← Finset.range_eq_Ico] at hgδ hgρ
      dsimp only [L, K]
      nlinarith [mul_le_mul_of_nonneg_left hgδ hA,
        mul_le_mul_of_nonneg_left hgρ (by positivity : 0 ≤ B * ((1 - θ) ^ (-γ) * τ ^ (-γ)))]
    have hlim : Tendsto (fun m : ℕ ↦ δ ^ m * max M 0 + L) atTop (𝓝 L) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ_pos.le hδ₁).mul_const
        (max M 0)).add_const L
    refine (ge_of_tendsto' hlim hbound).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Quantitative interval absorption-iteration lemma.** For `0 ≤ δ < 1` and `0 < γ`, there exists
`C > 0` depending only on `(δ, γ)` such that for every `t₀ : ℝ`, `0 < τ`, `0 ≤ A`, `0 ≤ B`, and
every bounded function `Φ : ℝ → ℝ` on `Icc t₀ (t₀ + τ)` satisfying
`Φ r ≤ δ * Φ s + A + B * (r - s) ^ (-γ)` whenever `t₀ ≤ s < r ≤ t₀ + τ`, one has
`Φ (t₀ + τ) ≤ C * (A + B * τ ^ (-γ))`. -/
theorem exists_apply_add_le_mul_add_mul_rpow_neg {δ γ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Φ : ℝ → ℝ} {t₀ τ A B : ℝ},
      0 < τ → 0 ≤ A → 0 ≤ B →
      (∃ M : ℝ, ∀ t ∈ Icc t₀ (t₀ + τ), Φ t ≤ M) →
      (∀ s r, t₀ ≤ s → s < r → r ≤ t₀ + τ → Φ r ≤ δ * Φ s + A + B * (r - s) ^ (-γ)) →
      Φ (t₀ + τ) ≤ C * (A + B * τ ^ (-γ)) := by
  let θ := (1 + δ ^ γ⁻¹) / 2
  let C := max (1 - δ)⁻¹ ((1 - θ) ^ (-γ) * (1 - δ * θ ^ (-γ))⁻¹)
  have hC_pos : 0 < C := lt_max_of_lt_left (inv_pos.2 (sub_pos.2 hδ₁))
  refine ⟨C, hC_pos, fun {Φ t₀ τ A B} hτ hA hB hM hΦ ↦ ?_⟩
  obtain ⟨M, hM_le⟩ := hM
  refine apply_add_le_max_inv_mul_add_mul_rpow_neg hτ hδ₀ hδ₁ hγ hA hB ⟨M, ?_⟩ hΦ
  rintro _ ⟨t, ht, rfl⟩
  exact hM_le t ht

end AbsorptionIteration

/-! ### Clamped cubic Hermite ramp and temporal parabolic cutoff -/

section HermiteRamp

/-- Clamped cubic Hermite ramp `ψ : ℝ → ℝ` equal to `0` on `(-∞, 0]`, `3 * z ^ 2 - 2 * z ^ 3` on
`(0, 1)`, and `1` on `[1, ∞)`. -/
def hermiteRamp (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z < 1 then 3 * z ^ 2 - 2 * z ^ 3 else 1

/-- Unfolding of `hermiteRamp z` into its piecewise cubic definition on `ℝ`. -/
theorem hermiteRamp_def (z : ℝ) :
    hermiteRamp z = if z ≤ 0 then 0 else if z < 1 then 3 * z ^ 2 - 2 * z ^ 3 else 1 := by rfl

/-- Derivative `ψ' : ℝ → ℝ` of the clamped cubic Hermite ramp, equal to `6 * z * (1 - z)` on
`(0, 1)` and `0` outside `(0, 1)`. -/
def hermiteRampDeriv (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z < 1 then 6 * z * (1 - z) else 0

/-- Unfolding of `hermiteRampDeriv z` into its piecewise quadratic definition on `ℝ`. -/
theorem hermiteRampDeriv_def (z : ℝ) :
    hermiteRampDeriv z = if z ≤ 0 then 0 else if z < 1 then 6 * z * (1 - z) else 0 := by rfl

/-- For `z ≤ 0`, `hermiteRamp z = 0`. -/
@[simp, grind =]
theorem hermiteRamp_of_nonpos {z : ℝ} (hz : z ≤ 0) : hermiteRamp z = 0 := ite_eq_left hz

/-- On `[0, 1]`, `hermiteRamp z = 3 * z ^ 2 - 2 * z ^ 3`. -/
theorem hermiteRamp_of_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) :
    hermiteRamp z = 3 * z ^ 2 - 2 * z ^ 3 := by
  simp only [hermiteRamp]
  split_ifs with h₀ h₁
  · have hz0 : z = 0 := le_antisymm h₀ hz.1; subst hz0; ring
  · rfl
  · have hz1 : z = 1 := le_antisymm hz.2 (not_lt.1 h₁); subst hz1; ring

/-- For `1 ≤ z`, `hermiteRamp z = 1`. -/
@[simp, grind =]
theorem hermiteRamp_of_one_le {z : ℝ} (hz : 1 ≤ z) : hermiteRamp z = 1 := by
  simp only [hermiteRamp, not_le.2 (zero_lt_one.trans_le hz), ↓reduceIte, not_lt.2 hz]

/-- For `z ≤ 0`, `hermiteRampDeriv z = 0`. -/
@[simp, grind =]
theorem hermiteRampDeriv_of_nonpos {z : ℝ} (hz : z ≤ 0) : hermiteRampDeriv z = 0 := ite_eq_left hz

/-- On `[0, 1]`, `hermiteRampDeriv z = 6 * z * (1 - z)`. -/
theorem hermiteRampDeriv_of_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) :
    hermiteRampDeriv z = 6 * z * (1 - z) := by
  simp only [hermiteRampDeriv]
  split_ifs with h₀ h₁
  · have hz0 : z = 0 := le_antisymm h₀ hz.1; subst hz0; ring
  · rfl
  · have hz1 : z = 1 := le_antisymm hz.2 (not_lt.1 h₁); subst hz1; ring

/-- For `1 ≤ z`, `hermiteRampDeriv z = 0`. -/
@[simp, grind =]
theorem hermiteRampDeriv_of_one_le {z : ℝ} (hz : 1 ≤ z) : hermiteRampDeriv z = 0 := by
  simp only [hermiteRampDeriv, not_le.2 (zero_lt_one.trans_le hz), ↓reduceIte, not_lt.2 hz]

/-- Every value of `hermiteRamp` lies in `[0, 1]`. -/
theorem hermiteRamp_mem_Icc (z : ℝ) : hermiteRamp z ∈ Icc 0 1 := by
  rcases le_total z 0 with hz₀ | hz₀
  · simp [hz₀]
  · rcases le_total z 1 with hz₁ | hz₁
    · rw [hermiteRamp_of_mem_Icc ⟨hz₀, hz₁⟩]
      exact ⟨by nlinarith [sq_nonneg z],
        by nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * z + 1) (sq_nonneg (z - 1))]⟩
    · simp [hz₁]

/-- Every value of `hermiteRampDeriv` lies in `[0, 3 / 2]`. -/
theorem hermiteRampDeriv_mem_Icc (z : ℝ) : hermiteRampDeriv z ∈ Icc 0 (3 / 2) := by
  rcases le_total z 0 with hz₀ | hz₀
  · rw [hermiteRampDeriv_of_nonpos hz₀]; exact ⟨le_rfl, by norm_num⟩
  · rcases le_total z 1 with hz₁ | hz₁
    · rw [hermiteRampDeriv_of_mem_Icc ⟨hz₀, hz₁⟩]
      exact ⟨by nlinarith, by nlinarith [sq_nonneg (z - 1 / 2)]⟩
    · rw [hermiteRampDeriv_of_one_le hz₁]; exact ⟨le_rfl, by norm_num⟩

/-- `hermiteRamp` is everywhere differentiable on `ℝ` with derivative `hermiteRampDeriv`. -/
theorem hasDerivAt_hermiteRamp (z : ℝ) : HasDerivAt hermiteRamp (hermiteRampDeriv z) z := by
  have h_Iic : ∀ x ≤ (0 : ℝ), HasDerivWithinAt hermiteRamp (hermiteRampDeriv x) (Iic 0) x := by
    intro x hx
    rw [hermiteRampDeriv_of_nonpos hx]
    exact (hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr_of_mem
      (fun y hy ↦ hermiteRamp_of_nonpos hy) hx
  have h_Icc : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt hermiteRamp (hermiteRampDeriv x) (Icc 0 1) x := by
    intro x hx
    rw [hermiteRampDeriv_of_mem_Icc hx]
    have hpoly : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 - 2 * y ^ 3) (6 * x * (1 - x)) x := by
      convert (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)) using 1
      ring
    exact hpoly.hasDerivWithinAt.congr_of_mem (fun y hy ↦ hermiteRamp_of_mem_Icc hy) hx
  have h_Ici : ∀ x, 1 ≤ x → HasDerivWithinAt hermiteRamp (hermiteRampDeriv x) (Ici 1) x := by
    intro x hx
    rw [hermiteRampDeriv_of_one_le hx]
    exact (hasDerivWithinAt_const x (Ici 1) (1 : ℝ)).congr_of_mem
      (fun y hy ↦ hermiteRamp_of_one_le hy) hx
  rcases lt_trichotomy z 0 with hz₀ | rfl | hz₀
  · exact (h_Iic z hz₀.le).hasDerivAt (Iic_mem_nhds hz₀)
  · refine ((h_Iic 0 le_rfl).union (h_Icc 0 ⟨le_rfl, zero_le_one⟩)).hasDerivAt ?_
    have hsub : Iic (1 : ℝ) ⊆ Iic 0 ∪ Icc 0 1 := fun y hy ↦
      (le_total y 0).imp id fun hy₀ ↦ ⟨hy₀, hy⟩
    exact Filter.mem_of_superset (Iic_mem_nhds zero_lt_one) hsub
  · rcases lt_trichotomy z 1 with hz₁ | rfl | hz₁
    · exact (h_Icc z ⟨hz₀.le, hz₁.le⟩).hasDerivAt (Icc_mem_nhds hz₀ hz₁)
    · refine ((h_Icc 1 ⟨zero_le_one, le_rfl⟩).union (h_Ici 1 le_rfl)).hasDerivAt ?_
      have hsub : Ici (0 : ℝ) ⊆ Icc 0 1 ∪ Ici 1 := fun y hy ↦
        (le_total y 1).imp (fun hy₁ ↦ ⟨hy, hy₁⟩) id
      exact Filter.mem_of_superset (Ici_mem_nhds zero_lt_one) hsub
    · exact (h_Ici z hz₁.le).hasDerivAt (Ici_mem_nhds hz₁)

/-- `hermiteRamp` is globally `(3 / 2)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_hermiteRamp : LipschitzWith (3 / 2) hermiteRamp := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hasDerivAt_hermiteRamp z).differentiableAt)
    fun z ↦ ?_
  rw [(hasDerivAt_hermiteRamp z).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg (hermiteRampDeriv_mem_Icc z).1]
  exact (hermiteRampDeriv_mem_Icc z).2

/-- `hermiteRampDeriv` is globally `6`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_hermiteRampDeriv : LipschitzWith 6 hermiteRampDeriv := by
  have heq : ∀ z : ℝ, hermiteRampDeriv z =
      6 * (projIcc 0 1 zero_le_one z : ℝ) * (1 - (projIcc 0 1 zero_le_one z : ℝ)) := fun z ↦ by
    rcases le_total z 0 with hz₀ | hz₀
    · simp [hz₀, projIcc_of_le_left zero_le_one hz₀]
    · rcases le_total z 1 with hz₁ | hz₁
      · rw [hermiteRampDeriv_of_mem_Icc ⟨hz₀, hz₁⟩, projIcc_of_mem zero_le_one ⟨hz₀, hz₁⟩]
      · simp [hz₁, projIcc_of_right_le zero_le_one hz₁]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, heq x, heq y]
  set u : ℝ := (projIcc 0 1 zero_le_one x : ℝ)
  set v : ℝ := (projIcc 0 1 zero_le_one y : ℝ)
  have hu : u ∈ Icc 0 1 := (projIcc 0 1 zero_le_one x).property
  have hv : v ∈ Icc 0 1 := (projIcc 0 1 zero_le_one y).property
  have h1uv : |1 - u - v| ≤ 1 := abs_le.2 ⟨by linarith [hu.2, hv.2], by linarith [hu.1, hv.1]⟩
  have huv_le : |u - v| ≤ dist x y := by
    rw [← Real.dist_eq]
    simpa [u, v, Subtype.dist_eq] using
      (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).dist_le_mul x y
  calc |6 * u * (1 - u) - 6 * v * (1 - v)|
      = 6 * |u - v| * |1 - u - v| := by
        rw [show 6 * u * (1 - u) - 6 * v * (1 - v) = 6 * ((u - v) * (1 - u - v)) by ring,
          abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6), mul_assoc]
    _ ≤ 6 * dist x y * 1 := by gcongr
    _ = (6 : ℝ≥0) * dist x y := by push_cast; ring

end HermiteRamp

namespace ParabolicC2HolderSpace

open ParabolicSpaceTime

section TemporalHermiteCutoff

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E]

private lemma min_one_le_rpow {x β : ℝ} (hx : 0 ≤ x) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    min x 1 ≤ x ^ β := by
  rcases le_total x 1 with hx₁ | hx₁
  · exact (min_le_left x 1).trans (Real.self_le_rpow_of_le_one hx hx₁ hβ₁)
  · exact (min_le_right x 1).trans (Real.one_le_rpow hx₁ hβ₀)

private lemma holderWith_comp_time_sub_div_slab (hα : α ≤ 1) {s t₁ σ C L : ℝ}
    (hσ : 0 < σ) (hC : 0 ≤ C) (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|) (hg_osc : ∀ x y, |g x - g y| ≤ L) :
    HolderWith (Real.toNNReal (C * L * σ ^ (-(α : ℝ) / 2))) α
      (fun p : slab (E := E) s t₁ ↦ C * g (((p : ParabolicSpaceTime E).time - s) / σ)) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun p _ q _ ↦ ?_
  set z₁ := ((p : ParabolicSpaceTime E).time - s) / σ
  set z₂ := ((q : ParabolicSpaceTime E).time - s) / σ
  set Δz := |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| / σ
  have hΔz : 0 ≤ Δz := div_nonneg (abs_nonneg _) hσ.le
  have hz_sub : |z₁ - z₂| = Δz := by
    dsimp [z₁, z₂, Δz]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hσ]
  have hosc : |g z₁ - g z₂| ≤ L * Δz ^ ((α : ℝ) / 2) := by
    have hmin : |g z₁ - g z₂| ≤ L * min Δz 1 := by
      rw [mul_min_of_nonneg _ _ hL, mul_one]
      exact le_min (hz_sub ▸ hg_lip z₁ z₂) (hg_osc z₁ z₂)
    have hα2 : (α : ℝ) / 2 ≤ 1 := by
      have hα1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα
      linarith
    exact hmin.trans (mul_le_mul_of_nonneg_left
      (min_one_le_rpow hΔz (div_nonneg α.coe_nonneg zero_le_two) hα2) hL)
  have hd_ge : σ ^ ((α : ℝ) / 2) * Δz ^ ((α : ℝ) / 2) ≤ dist p q ^ (α : ℝ) := by
    have ht_eq : |(p : ParabolicSpaceTime E).time - (q : ParabolicSpaceTime E).time| = σ * Δz := by
      dsimp [Δz]; field_simp
    have hsqrt : √σ * √Δz ≤ dist p q := by
      rw [← Real.sqrt_mul hσ.le, ← ht_eq, Subtype.dist_eq]
      exact sqrt_abs_time_sub_le_dist (p : ParabolicSpaceTime E) q
    have hpow := Real.rpow_le_rpow (by positivity) hsqrt α.coe_nonneg
    rwa [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hσ.le, ← Real.rpow_mul hΔz,
      show (1 / 2 : ℝ) * (α : ℝ) = (α : ℝ) / 2 by ring] at hpow
  have hσ_cancel : σ ^ (-(α : ℝ) / 2) * σ ^ ((α : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hσ, show -(α : ℝ) / 2 + (α : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hC, Real.coe_toNNReal _ (by positivity)]
  calc C * |g z₁ - g z₂|
      ≤ C * (L * Δz ^ ((α : ℝ) / 2)) := by gcongr
    _ = C * L * σ ^ (-(α : ℝ) / 2) * (σ ^ ((α : ℝ) / 2) * Δz ^ ((α : ℝ) / 2)) := by
        rw [show C * L * σ ^ (-(α : ℝ) / 2) * (σ ^ ((α : ℝ) / 2) * Δz ^ ((α : ℝ) / 2)) =
          C * (L * ((σ ^ (-(α : ℝ) / 2) * σ ^ ((α : ℝ) / 2)) * Δz ^ ((α : ℝ) / 2))) by ring,
          hσ_cancel, one_mul]
    _ ≤ C * L * σ ^ (-(α : ℝ) / 2) * dist p q ^ (α : ℝ) := by gcongr

private lemma holderWith_hermiteRampDeriv_slab (hα : α ≤ 1) {s t₁ σ : ℝ} (hσ : 0 < σ) :
    HolderWith (Real.toNNReal (6 * σ ^ (-(1 + (α : ℝ) / 2)))) α
      (fun p : slab (E := E) s t₁ ↦
        σ⁻¹ * hermiteRampDeriv (((p : ParabolicSpaceTime E).time - s) / σ)) := by
  have h := holderWith_comp_time_sub_div_slab (E := E) hα (s := s) (t₁ := t₁) hσ
    (inv_nonneg.2 hσ.le) (by positivity : (0 : ℝ) ≤ 6)
    (fun x y ↦ by simpa [Real.dist_eq] using lipschitzWith_hermiteRampDeriv.dist_le_mul x y)
    (fun x y ↦ by
      obtain ⟨h₁l, h₁u⟩ := hermiteRampDeriv_mem_Icc x
      obtain ⟨h₂l, h₂u⟩ := hermiteRampDeriv_mem_Icc y
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  have hexp : σ⁻¹ * 6 * σ ^ (-(α : ℝ) / 2) = 6 * σ ^ (-(1 + (α : ℝ) / 2)) := by
    rw [mul_comm σ⁻¹ 6, mul_assoc, ← Real.rpow_neg_one σ, ← Real.rpow_add hσ]
    congr 2; ring
  rwa [hexp] at h

private lemma holderWith_hermiteRamp_slab (hα : α ≤ 1) {s t₁ σ : ℝ} (hσ : 0 < σ) :
    HolderWith (Real.toNNReal (3 / 2 * σ ^ (-(α : ℝ) / 2))) α
      (fun p : slab (E := E) s t₁ ↦
        hermiteRamp (((p : ParabolicSpaceTime E).time - s) / σ)) := by
  have h := holderWith_comp_time_sub_div_slab (E := E) hα (s := s) (t₁ := t₁) hσ
    zero_le_one (by positivity : (0 : ℝ) ≤ 3 / 2)
    (fun x y ↦ by simpa [Real.dist_eq] using lipschitzWith_hermiteRamp.dist_le_mul x y)
    (fun x y ↦ by
      obtain ⟨h₁l, h₁u⟩ := hermiteRamp_mem_Icc x
      obtain ⟨h₂l, h₂u⟩ := hermiteRamp_mem_Icc y
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  simpa only [one_mul] using h

variable [NormedSpace ℝ E]

private def temporalHermiteDerivBCF {s t₁ σ : ℝ} (hσ : 0 < σ) : slab (E := E) s t₁ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : slab (E := E) s t₁ ↦
      σ⁻¹ * hermiteRampDeriv (((p : ParabolicSpaceTime E).time - s) / σ))
    ((lipschitzWith_hermiteRampDeriv.continuous.comp
      (((continuous_time.comp continuous_subtypeVal).sub continuous_const).div_const σ)
      ).const_smul σ⁻¹)
    (3 / 2 * σ⁻¹)
    (fun p ↦ by
      have hm := hermiteRampDeriv_mem_Icc (((p : ParabolicSpaceTime E).time - s) / σ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hσ), abs_of_nonneg hm.1,
        mul_comm (3 / 2 : ℝ) σ⁻¹]
      exact mul_le_mul_of_nonneg_left hm.2 (inv_nonneg.2 hσ.le))

private def temporalHermiteDerivHolder (hα : α ≤ 1) {s t₁ σ : ℝ} (hσ : 0 < σ) :
    HolderSpace α (slab (E := E) s t₁) ℝ :=
  HolderSpace.ofBoundedContinuousFunction (temporalHermiteDerivBCF hσ) (by
    change MemHolder α (fun p : slab (E := E) s t₁ ↦
      σ⁻¹ * hermiteRampDeriv (((p : ParabolicSpaceTime E).time - s) / σ))
    exact (holderWith_hermiteRampDeriv_slab hα hσ).memHolder)

/-- Purely temporal cubic Hermite cutoff `χ_{s, σ}(x, t) = hermiteRamp ((t - s) / σ)` in
`ParabolicC2HolderSpace α E ℝ hst₁` (`α ≤ 1`, `s < t₁`, `0 < σ`), vanishing at `t = s` and equal to
`1` on `E × [s + σ, t₁]`, with identically zero spatial derivatives. -/
def temporalHermiteCutoff (hα : α ≤ 1) {s t₁ σ : ℝ} (hst₁ : s < t₁) (hσ : 0 < σ) :
    ParabolicC2HolderSpace α E ℝ hst₁ :=
  mk
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := E) s t₁ ↦ hermiteRamp (((p : ParabolicSpaceTime E).time - s) / σ))
      (lipschitzWith_hermiteRamp.continuous.comp
        (((continuous_time.comp continuous_subtypeVal).sub continuous_const).div_const σ))
      1
      (fun p ↦ by
        have hm := hermiteRamp_mem_Icc (((p : ParabolicSpaceTime E).time - s) / σ)
        rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2))
    0 0
    (temporalHermiteDerivHolder hα hσ)
    (fun t x ↦ by
      simpa using hasFDerivAt_const (hermiteRamp (((t : ℝ) - s) / σ)) x)
    (fun _ x ↦ by simpa using hasFDerivAt_const (0 : E →L[ℝ] ℝ) x)
    (fun x t ↦ by
      simp only [temporalHermiteDerivHolder, HolderSpace.ofBoundedContinuousFunction_apply,
        temporalHermiteDerivBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup, time_slabMk]
      have hd : HasDerivAt (fun r : ℝ ↦ hermiteRamp ((r - s) / σ))
          (σ⁻¹ * hermiteRampDeriv (((t : ℝ) - s) / σ)) t := by
        have hinner : HasDerivAt (fun r : ℝ ↦ (r - s) / σ) σ⁻¹ t := by
          simpa [one_div] using ((hasDerivAt_id (t : ℝ)).sub_const s).div_const σ
        have hcomp := (hasDerivAt_hermiteRamp (((t : ℝ) - s) / σ)).comp (t : ℝ) hinner
        rw [mul_comm] at hcomp
        exact hcomp
      refine hd.hasDerivWithinAt.congr_of_mem (fun r hr ↦ ?_) t.property
      simp [timeExtension_def, projIcc_of_mem hst₁.le hr])

/-- Pointwise evaluation of `temporalHermiteCutoff hα hst₁ hσ` at `p : slab s t₁` equals
`hermiteRamp ((p.time - s) / σ)`. -/
@[simp, grind =]
theorem temporalHermiteCutoff_apply (hα : α ≤ 1) {s t₁ σ : ℝ} {hst₁ : s < t₁} {hσ : 0 < σ}
    (p : slab (E := E) s t₁) :
    temporalHermiteCutoff hα hst₁ hσ p =
      hermiteRamp (((p : ParabolicSpaceTime E).time - s) / σ) := by
  rw [temporalHermiteCutoff, mk_apply]; rfl

/-- The first spatial Fréchet derivative of `temporalHermiteCutoff` vanishes identically. -/
@[simp]
theorem spatialFDerivL_temporalHermiteCutoff (hα : α ≤ 1) {s t₁ σ : ℝ} (hst₁ : s < t₁)
    (hσ : 0 < σ) :
    spatialFDerivL (temporalHermiteCutoff (E := E) hα hst₁ hσ) = 0 := by
  simp [temporalHermiteCutoff]

/-- The second spatial Fréchet derivative of `temporalHermiteCutoff` vanishes identically. -/
@[simp]
theorem spatialSecondFDerivL_temporalHermiteCutoff (hα : α ≤ 1) {s t₁ σ : ℝ} (hst₁ : s < t₁)
    (hσ : 0 < σ) :
    spatialSecondFDerivL (temporalHermiteCutoff (E := E) hα hst₁ hσ) = 0 := by
  simp [temporalHermiteCutoff]

/-- Pointwise evaluation of the time derivative of `temporalHermiteCutoff hα hst₁ hσ` at
`p : slab s t₁` equals `σ⁻¹ * hermiteRampDeriv ((p.time - s) / σ)`. -/
@[simp, grind =]
theorem timeDerivL_temporalHermiteCutoff_apply (hα : α ≤ 1) {s t₁ σ : ℝ} {hst₁ : s < t₁}
    {hσ : 0 < σ} (p : slab (E := E) s t₁) :
    timeDerivL (temporalHermiteCutoff hα hst₁ hσ) p =
      σ⁻¹ * hermiteRampDeriv (((p : ParabolicSpaceTime E).time - s) / σ) := by
  rw [temporalHermiteCutoff, timeDerivL_mk, temporalHermiteDerivHolder,
    HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

/-- Every value of `temporalHermiteCutoff` lies in `[0, 1]`. -/
theorem temporalHermiteCutoff_mem_Icc (hα : α ≤ 1) {s t₁ σ : ℝ} (hst₁ : s < t₁) (hσ : 0 < σ)
    (p : slab (E := E) s t₁) :
    temporalHermiteCutoff hα hst₁ hσ p ∈ Icc 0 1 := by
  rw [temporalHermiteCutoff_apply]
  exact hermiteRamp_mem_Icc _

/-- Supremum bound `‖valueL (temporalHermiteCutoff ...)‖ ≤ 1`. -/
theorem norm_valueL_temporalHermiteCutoff_le (hα : α ≤ 1) {s t₁ σ : ℝ} (hst₁ : s < t₁)
    (hσ : 0 < σ) :
    ‖valueL (temporalHermiteCutoff (E := E) hα hst₁ hσ)‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun p ↦ ?_
  have hm := temporalHermiteCutoff_mem_Icc hα hst₁ hσ p
  rw [valueL_apply, Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact hm.2

/-- The initial spatial trace of `temporalHermiteCutoff` at `t = s` vanishes identically. -/
@[simp]
theorem spatialTrace_temporalHermiteCutoff_left (hα : α ≤ 1) {s t₁ σ : ℝ} (hst₁ : s < t₁)
    (hσ : 0 < σ) :
    spatialTraceL ⟨s, left_mem_Icc.2 hst₁.le⟩ (temporalHermiteCutoff (E := E) hα hst₁ hσ) = 0 := by
  ext x; simp [spatialTraceL_apply]

/-- On `E × [s + σ, t₁]`, `temporalHermiteCutoff` equals `1`. -/
theorem temporalHermiteCutoff_eq_one_of_add_le (hα : α ≤ 1) {s t₁ σ : ℝ} (hst₁ : s < t₁)
    (hσ : 0 < σ) {p : slab (E := E) s t₁} (hp : s + σ ≤ (p : ParabolicSpaceTime E).time) :
    temporalHermiteCutoff hα hst₁ hσ p = 1 := by
  rw [temporalHermiteCutoff_apply]
  exact hermiteRamp_of_one_le ((one_le_div hσ).2 (by linarith))

/-- Restricting `temporalHermiteCutoff` to `[r, t₁]` with `s + σ ≤ r < t₁` yields `const 1`. -/
theorem restrictL_temporalHermiteCutoff_eq_const_one (hα : α ≤ 1) {s r t₁ σ : ℝ}
    (hst₁ : s < t₁) (hrt₁ : r < t₁) (hσ : 0 < σ) (hsr : s + σ ≤ r) :
    restrictL (by linarith : s ≤ r) le_rfl hrt₁ (temporalHermiteCutoff (E := E) hα hst₁ hσ) =
      const 1 := by
  ext p
  rw [restrictL_apply, const_apply]
  exact temporalHermiteCutoff_eq_one_of_add_le hα hst₁ hσ (hsr.trans (mem_slab.1 p.property).1)

/-- Sharp supremum bound `‖∂_t χ_{s, σ}‖_∞ ≤ (3 / 2) * σ⁻¹` on `E × [s, t₁]`. -/
theorem norm_timeDerivL_temporalHermiteCutoff_le (hα : α ≤ 1) {s t₁ σ : ℝ} (hst₁ : s < t₁)
    (hσ : 0 < σ) :
    ‖(timeDerivL (temporalHermiteCutoff (E := E) hα hst₁ hσ)).toBoundedContinuousFunction‖ ≤
      3 / 2 * σ⁻¹ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  rw [HolderSpace.toBoundedContinuousFunction_apply, timeDerivL_temporalHermiteCutoff_apply,
    Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hσ)]
  have hm := hermiteRampDeriv_mem_Icc (((p : ParabolicSpaceTime E).time - s) / σ)
  rw [abs_of_nonneg hm.1, mul_comm (3 / 2 : ℝ) σ⁻¹]
  exact mul_le_mul_of_nonneg_left hm.2 (inv_nonneg.2 hσ.le)

/-- Sharp parabolic `α`-Hölder seminorm bound `[∂_t χ_{s, σ}]_{α, par} ≤ 6 * σ ^ (-(1 + α / 2))`. -/
theorem nnHolderNorm_timeDerivL_temporalHermiteCutoff_le (hα : α ≤ 1) {s t₁ σ : ℝ}
    (hst₁ : s < t₁) (hσ : 0 < σ) :
    (nnHolderNorm α (timeDerivL (temporalHermiteCutoff (E := E) hα hst₁ hσ) :
        slab (E := E) s t₁ → ℝ) : ℝ) ≤
      6 * σ ^ (-(1 + (α : ℝ) / 2)) := by
  have heq : (timeDerivL (temporalHermiteCutoff (E := E) hα hst₁ hσ) : slab (E := E) s t₁ → ℝ) =
      fun p : slab (E := E) s t₁ ↦
        σ⁻¹ * hermiteRampDeriv (((p : ParabolicSpaceTime E).time - s) / σ) :=
    funext fun p ↦ timeDerivL_temporalHermiteCutoff_apply hα p
  rw [heq]
  refine (NNReal.coe_le_coe.2
    (holderWith_hermiteRampDeriv_slab (E := E) hα hσ).nnholderNorm_le).trans_eq ?_
  exact Real.coe_toNNReal _ (by positivity)

/-- Sharp parabolic `α`-Hölder seminorm bound `[χ_{s, σ}]_{α, par} ≤ (3 / 2) * σ ^ (-α / 2)`. -/
theorem nnHolderNorm_valueHolderL_temporalHermiteCutoff_le (hα : α ≤ 1) {s t₁ σ : ℝ}
    (hst₁ : s < t₁) (hσ : 0 < σ) :
    (nnHolderNorm α (valueHolderL hα (temporalHermiteCutoff (E := E) hα hst₁ hσ) :
        slab (E := E) s t₁ → ℝ) : ℝ) ≤
      3 / 2 * σ ^ (-(α : ℝ) / 2) := by
  have heq : (valueHolderL hα (temporalHermiteCutoff (E := E) hα hst₁ hσ) :
      slab (E := E) s t₁ → ℝ) =
      fun p : slab (E := E) s t₁ ↦ hermiteRamp (((p : ParabolicSpaceTime E).time - s) / σ) :=
    funext fun p ↦ by rw [valueHolderL_apply, temporalHermiteCutoff_apply]
  rw [heq]
  refine (NNReal.coe_le_coe.2
    (holderWith_hermiteRamp_slab (E := E) hα hσ).nnholderNorm_le).trans_eq ?_
  exact Real.coe_toNNReal _ (by positivity)

/-- Non-vacuity witness on any nontrivial normed space `E`: on `E × [0, 2]`, the unit-width
temporal Hermite cutoff vanishes on the initial trace `t = 0`, restricts to `const 1` on
`E × [1, 2]`, takes distinct boundary values across distinct spatial points `x ≠ y` in `E`, and
attains peak time derivative `3 / 2` at `t = 1 / 2`. -/
theorem exists_nontrivial_temporalHermiteCutoff_witness [Nontrivial E] (hα : α ≤ 1) :
    ∃ (x y : E) (χ : ParabolicC2HolderSpace α E ℝ zero_lt_two),
      x ≠ y ∧
      spatialTraceL ⟨0, by norm_num⟩ χ = 0 ∧
      restrictL (by norm_num : (0 : ℝ) ≤ 1) le_rfl one_lt_two χ = const 1 ∧
      χ (slabMk x ⟨0, by norm_num⟩) = 0 ∧
      χ (slabMk y ⟨1, by norm_num⟩) = 1 ∧
      timeDerivL χ (slabMk x ⟨1 / 2, by norm_num⟩) = 3 / 2 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  refine ⟨x, y, temporalHermiteCutoff hα zero_lt_two zero_lt_one, hxy,
    spatialTrace_temporalHermiteCutoff_left hα zero_lt_two zero_lt_one,
    restrictL_temporalHermiteCutoff_eq_const_one hα zero_lt_two one_lt_two zero_lt_one
      (by norm_num),
    by simp, by simp, ?_⟩
  rw [timeDerivL_temporalHermiteCutoff_apply, time_slabMk,
    hermiteRampDeriv_of_mem_Icc ⟨by norm_num, by norm_num⟩]
  norm_num

end TemporalHermiteCutoff

end ParabolicC2HolderSpace
end TauCeti
