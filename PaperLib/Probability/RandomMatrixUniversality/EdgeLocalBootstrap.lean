module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeLocalZones

/-!
# Deterministic Three-Zone Grid Bootstrap for the Edge Local Law

Implements the descending grid `natGrid`, Lipschitz transfer for `G(z) - M(z)`, uniform bounds
on the block-Schur and off-block residuals (`epsR_bound_of_grid`, `epsO_bound_of_grid`), the
deterministic Zone 2 and Zone 1 grid inductions, and the Lipschitz extension from the grid to
the full edge spectral domain `{z : ℂ | 3 / 2 ≤ z.re ∧ ηmin ≤ z.im ∧ z.im ≤ 2}`.

## Main Results

* `ProbabilityTheory.grid_bootstrap_extend`: deterministic 3-zone continuity bootstrap from the
  Zone 2 and Zone 1 LDI grid events to uniform closeness, entrywise, and averaged-trace bounds
  across all `z` with `3 / 2 ≤ z.re` and `ηmin ≤ z.im ≤ 2`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Descending Grid, Asymptotic, and Shared Lipschitz Helpers -/

/-- Descending grid point `max a (b - k * h)` moving from `b` down to `a` in steps of `h`. -/
def natGrid (a b h : ℝ) (k : ℕ) : ℝ := max a (b - (k : ℝ) * h)

/-- Definitional expansion of `natGrid`. -/
theorem natGrid_def (a b h : ℝ) (k : ℕ) : natGrid a b h k = max a (b - (k : ℝ) * h) := by rfl

/-- At `k = 0`, `natGrid a b h 0 = b` whenever `a ≤ b`. -/
theorem natGrid_zero {a b h : ℝ} (hab : a ≤ b) : natGrid a b h 0 = b := by
  simp [natGrid, hab]

/-- Every point of `natGrid a b h` lies in `[a, b]` when `a ≤ b` and `0 ≤ h`. -/
theorem natGrid_mem {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (k : ℕ) :
    a ≤ natGrid a b h k ∧ natGrid a b h k ≤ b :=
  ⟨le_max_left _ _, max_le hab (by nlinarith [Nat.cast_nonneg (α := ℝ) k])⟩

/-- `natGrid a b h` is antitone in the step index when `0 ≤ h`. -/
theorem natGrid_antitone {a b h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    natGrid a b h (k + 1) ≤ natGrid a b h k := by
  dsimp only [natGrid]
  exact max_le_max_left a (by push_cast; linarith)

/-- Adjacent points of `natGrid a b h` differ by at most `h`. -/
theorem natGrid_step {a b h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    natGrid a b h k - natGrid a b h (k + 1) ≤ h := by
  dsimp only [natGrid]
  have h1 : b - (k : ℝ) * h ≤ max a (b - ((k + 1 : ℕ) : ℝ) * h) + h := by
    have h2 : b - ((k + 1 : ℕ) : ℝ) * h ≤ max a (b - ((k + 1 : ℕ) : ℝ) * h) := le_max_right _ _
    push_cast at h2 ⊢; linarith
  have h3 : a ≤ max a (b - ((k + 1 : ℕ) : ℝ) * h) + h := by
    linarith [le_max_left a (b - ((k + 1 : ℕ) : ℝ) * h)]
  linarith [max_le h3 h1]

/-- Any `x ∈ [a, b]` lies within distance `h` of a point of `natGrid a b h` of index
at most `⌈(b - a) / h⌉₊`. -/
theorem exists_natGrid_close {a b h x : ℝ} (hh : 0 < h) (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ k : ℕ, k ≤ Nat.ceil ((b - a) / h) ∧ |x - natGrid a b h k| ≤ h := by
  set k := Nat.floor ((b - x) / h)
  have hnonneg : 0 ≤ (b - x) / h := div_nonneg (by linarith) hh.le
  have hk_le : k ≤ Nat.ceil ((b - a) / h) := by
    calc k ≤ Nat.ceil ((b - x) / h) := Nat.floor_le_ceil _
      _ ≤ Nat.ceil ((b - a) / h) := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hh.le)
  have hlo : (k : ℝ) ≤ (b - x) / h := Nat.floor_le hnonneg
  have hhi : (b - x) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : x ≤ b - (k : ℝ) * h := by
    have := (le_div_iff₀ hh).mp hlo; linarith
  have h2 : b - (k : ℝ) * h < x + h := by
    have := (div_lt_iff₀ hh).mp hhi; linarith
  have hmax : natGrid a b h k = b - (k : ℝ) * h := max_eq_right (hax.trans h1)
  refine ⟨k, hk_le, ?_⟩
  rw [hmax, abs_le]; constructor <;> linarith

/-- Eventual decay `C * N ^ (-α) ≤ B` for any `α > 0` and `B > 0`. -/
theorem eventually_mul_rpow_neg_le {α C B : ℝ} (hα : 0 < α) (hB : 0 < B) :
    ∀ᶠ N : ℕ in Filter.atTop, C * (N : ℝ) ^ (-α) ≤ B := by
  have htend : Filter.Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-α)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hα
    have h2 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-α)) Filter.atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h2.const_mul C
  exact htend.eventually (ge_mem_nhds hB)

/-- Lipschitz bound on `G(z) - M(z)` at step `‖z₁ - z₂‖ ≤ 2 * N ^ (-6)` when `z₁.im, z₂.im ≥ ηmin`
with `1 / ηmin ≤ N`. -/
private lemma lip_res_sub_blockResolvent {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    {ηmin : ℝ} (hηmin_pos : 0 < ηmin) (hη_inv : 1 / ηmin ≤ (N : ℝ))
    {z₁ z₂ : ℂ} (h1 : ηmin ≤ z₁.im) (h2 : ηmin ≤ z₂.im)
    (hdist : ‖z₁ - z₂‖ ≤ 2 * (N : ℝ) ^ (-6 : ℤ)) (a b : Fin N) :
    ‖(E.res g z₁ a b - blockResolvent (E.blockTotal g) z₁ a b) -
      (E.res g z₂ a b - blockResolvent (E.blockTotal g) z₂ a b)‖ ≤ 6 * (N : ℝ) ^ (-3 : ℤ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  have hz1 : 0 < z₁.im := hηmin_pos.trans_le h1
  have hz2 : 0 < z₂.im := hηmin_pos.trans_le h2
  have hG_op : ‖E.res g z₁ - E.res g z₂‖ ≤ ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
    rw [E.res_def, E.res_def]
    exact l2_opNorm_inv_sub_smul_one_sub_le (E.isHermitian_mat g) hz1 hz2
  have hG := (Matrix.norm_apply_le_l2_opNorm (E.res g z₁ - E.res g z₂) a b).trans hG_op
  have hM := (Matrix.norm_apply_le_l2_opNorm
    (blockResolvent (E.blockTotal g) z₁ - blockResolvent (E.blockTotal g) z₂) a b).trans
    (l2_opNorm_blockResolvent_sub_le_lipschitz (E.isHermitian_blockTotal g) hz1 hz2)
  have hrew : (E.res g z₁ a b - blockResolvent (E.blockTotal g) z₁ a b) -
      (E.res g z₂ a b - blockResolvent (E.blockTotal g) z₂ a b) =
      (E.res g z₁ - E.res g z₂) a b -
        (blockResolvent (E.blockTotal g) z₁ - blockResolvent (E.blockTotal g) z₂) a b := by
    simp [Matrix.sub_apply]; ring
  rw [hrew]
  have hinv1 : 1 / z₁.im ≤ N := (one_div_le_one_div_of_le hηmin_pos h1).trans hη_inv
  have hinv2 : 1 / z₂.im ≤ N := (one_div_le_one_div_of_le hηmin_pos h2).trans hη_inv
  have hprod : 1 / (z₁.im * z₂.im) ≤ (N : ℝ) ^ 2 := by
    rw [← one_div_mul_one_div, sq]; exact mul_le_mul hinv1 hinv2 (by positivity) hNpos.le
  have hN43 : (N : ℝ) ^ (-4 : ℤ) ≤ (N : ℝ) ^ (-3 : ℤ) :=
    zpow_le_zpow_right₀ hNge1 (by norm_num)
  have hN2z : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℤ) := by norm_cast
  have hG2 : ‖z₁ - z₂‖ / (z₁.im * z₂.im) ≤ 2 * (N : ℝ) ^ (-3 : ℤ) := by
    calc ‖z₁ - z₂‖ / (z₁.im * z₂.im) = ‖z₁ - z₂‖ * (1 / (z₁.im * z₂.im)) := by ring
      _ ≤ (2 * (N : ℝ) ^ (-6 : ℤ)) * (N : ℝ) ^ 2 :=
          mul_le_mul hdist hprod (by positivity) (by positivity)
      _ = 2 * ((N : ℝ) ^ (-6 : ℤ) * (N : ℝ) ^ (2 : ℤ)) := by rw [hN2z]; ring
      _ = 2 * (N : ℝ) ^ (-4 : ℤ) := by rw [← zpow_add₀ hNpos.ne']; norm_num
      _ ≤ 2 * (N : ℝ) ^ (-3 : ℤ) := mul_le_mul_of_nonneg_left hN43 (by norm_num)
  have hM2 : (1 + 1 / z₁.im) * ‖z₁ - z₂‖ / (z₁.im * z₂.im) ≤ 4 * (N : ℝ) ^ (-3 : ℤ) := by
    have h1_im : 1 + 1 / z₁.im ≤ 2 * N := by linarith
    calc (1 + 1 / z₁.im) * ‖z₁ - z₂‖ / (z₁.im * z₂.im)
        = ((1 + 1 / z₁.im) * ‖z₁ - z₂‖) * (1 / (z₁.im * z₂.im)) := by ring
      _ ≤ ((2 * N) * (2 * (N : ℝ) ^ (-6 : ℤ))) * (N : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul h1_im hdist (norm_nonneg _) (by positivity)) hprod
            (by positivity) (by positivity)
      _ = 4 * ((N : ℝ) ^ (1 : ℤ) * (N : ℝ) ^ (-6 : ℤ) * (N : ℝ) ^ (2 : ℤ)) := by
          rw [hN2z, zpow_one]; ring
      _ = 4 * (N : ℝ) ^ (-3 : ℤ) := by
          rw [← zpow_add₀ hNpos.ne', ← zpow_add₀ hNpos.ne']; norm_num
  exact (norm_sub_le _ _).trans (by linarith only [hG, hM, hG2, hM2])

/-- Uniform upper bound on the 11-term block-Schur residual `ε_R` by `N ^ (2 * ζ) * ψ η`. -/
private lemma epsR_bound_of_grid {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 ζ : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (hN2 : 2 ≤ N) (hζ : 0 < ζ)
    {ηmin : ℝ} (hηmin_pos : 0 < ηmin) (hη_inv : 1 / ηmin ≤ (N : ℝ))
    (hC_R : (C_M + Real.sqrt C_M) + 2 + c₃ +
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 12 * c₂ + 360 * c₂ + 8 * C_v +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (3 * C_M) + C_M * Real.sqrt 3 + 2 ≤ (N : ℝ) ^ ζ)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hη_lo : ηmin ≤ z.im) (hη_hi : z.im ≤ 2) :
    let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
    (C_M + Real.sqrt C_M) / N + 2 * (N : ℝ) ^ (-stage2DiagExp ε) +
      c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * z.re) + 360 * c₂ / (N * z.im) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re +
      (N : ℝ) ^ ζ * ψ z.im + (N : ℝ) ^ ζ * ψ z.im +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * z.im)) +
      (C_M / N) * Real.sqrt ((4 / z.re) / (N * z.im)) ≤ (N : ℝ) ^ (2 * ζ) * ψ z.im := by
  intro ψ
  set η := z.im
  have hC_B := E.hC_B; have hC_M := E.hC_M; have hC_v := E.hC_v
  have hc₂ : 0 < c₂ := E.hc₁.trans_le E.hc₁₂
  have hc₃ := E.hc₃
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  have hNge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hη_pos : 0 < η := hηmin_pos.trans_le hη_lo
  have hNζ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ζ := Real.one_le_rpow hNge1 hζ.le
  have hN2ζ_eq : (N : ℝ) ^ (2 * ζ) = (N : ℝ) ^ ζ * (N : ℝ) ^ ζ := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hNη_ge1 : (1 : ℝ) ≤ N * η := by
    have h1 : 1 / η ≤ N := (div_le_div_of_nonneg_left zero_le_one hηmin_pos hη_lo).trans hη_inv
    rw [div_le_iff₀ hη_pos] at h1; linarith
  have hψ_pos : 0 < ψ η := by dsimp only [ψ]; positivity
  have h4re : 4 / z.re ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1_N : 1 / (N : ℝ) ≤ 1 / Real.sqrt (N * η) := by
    have hsq : Real.sqrt (N * η) ≤ (N : ℝ) := by
      rw [Real.sqrt_le_left hNpos.le]; nlinarith [hη_hi]
    exact one_div_le_one_div_of_le (by positivity) hsq
  have h1_Nη : 1 / (N * η) ≤ 1 / Real.sqrt (N * η) := by
    have hsq : Real.sqrt (N * η) ≤ N * η := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [hNη_ge1]
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hmin_pos : 0 < min ε 1 := lt_min E.hε zero_lt_one
  have hpow1 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤ (N : ℝ) ^ (-stage2DiagExp ε) := by
    refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
    rw [stage2DiagExp_def, stage2Delta_def]; linarith
  have hpow2 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) ≤ (N : ℝ) ^ (-stage2DiagExp ε) := by
    refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
    rw [stage2DiagExp_def, stage2Delta_def]; linarith
  have hs1 : Real.sqrt (C_M * (4 / z.re) / (N * η)) ≤ Real.sqrt (3 * C_M) * ψ η := by
    have hle : C_M * (4 / z.re) / (N * η) ≤ (3 * C_M) / (N * η) :=
      div_le_div_of_nonneg_right (by nlinarith [hC_M]) (by positivity)
    calc Real.sqrt (C_M * (4 / z.re) / (N * η))
        ≤ Real.sqrt ((3 * C_M) / (N * η)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (3 * C_M) * (1 / Real.sqrt (N * η)) := by
          rw [Real.sqrt_div (by positivity), div_eq_mul_one_div]
      _ ≤ Real.sqrt (3 * C_M) * ψ η := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
  have hs2 : (C_M / N) * Real.sqrt ((4 / z.re) / (N * η)) ≤ C_M * Real.sqrt 3 * ψ η := by
    have hle : (4 / z.re) / (N * η) ≤ 3 / (N * η) :=
      div_le_div_of_nonneg_right h4re (by positivity)
    have hN1 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; exact hNge1
    have hsq : Real.sqrt ((4 / z.re) / (N * η)) ≤ Real.sqrt 3 * ψ η := by
      calc Real.sqrt ((4 / z.re) / (N * η)) ≤ Real.sqrt (3 / (N * η)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt 3 * (1 / Real.sqrt (N * η)) := by
            rw [Real.sqrt_div (by norm_num), div_eq_mul_one_div]
        _ ≤ Real.sqrt 3 * ψ η := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
    calc (C_M / N) * Real.sqrt ((4 / z.re) / (N * η))
        = (1 / N) * (C_M * Real.sqrt ((4 / z.re) / (N * η))) := by ring
      _ ≤ 1 * (C_M * (Real.sqrt 3 * ψ η)) := mul_le_mul hN1
          (mul_le_mul_of_nonneg_left hsq hC_M.le) (by positivity) zero_le_one
      _ = C_M * Real.sqrt 3 * ψ η := by ring
  have hψ_N : 1 / (N : ℝ) ≤ ψ η := h1_N.trans (le_add_of_nonneg_right (by positivity))
  have hψ_Nη : 1 / (N * η) ≤ ψ η := h1_Nη.trans (le_add_of_nonneg_right (by positivity))
  have hψ_d : (N : ℝ) ^ (-stage2DiagExp ε) ≤ ψ η := le_add_of_nonneg_left (by positivity)
  have hNre : 1 / (N * z.re) ≤ ψ η :=
    (one_div_le_one_div_of_le hNpos (by nlinarith)).trans hψ_N
  have h1_re : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re ≤ ψ η :=
    (div_le_self (by positivity) (by linarith)).trans (hpow2.trans hψ_d)
  have ht1 : (C_M + Real.sqrt C_M) / N ≤ (C_M + Real.sqrt C_M) * ψ η := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hψ_N (by positivity)
  have ht2 : c₃ / N ≤ c₃ * ψ η := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hψ_N hc₃
  have ht3 : c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
      (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) * ψ η :=
    mul_le_mul_of_nonneg_left (hpow1.trans hψ_d) (by positivity)
  have ht4 : 12 * c₂ / (N * z.re) ≤ 12 * c₂ * ψ η := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hNre (by positivity)
  have ht5 : 360 * c₂ / (N * η) ≤ 360 * c₂ * ψ η := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hψ_Nη (by positivity)
  have ht6 : 8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re ≤ 8 * C_v * ψ η := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1_re (by positivity)
  have hs1' : 2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * η)) ≤
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (3 * C_M) * ψ η := by
    calc 2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * η))
        ≤ 2 * Real.sqrt (2 * C_v + 1) * (Real.sqrt (3 * C_M) * ψ η) :=
          mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = _ := by ring
  have hψ_le_ζ : ψ η ≤ (N : ℝ) ^ ζ * ψ η := le_mul_of_one_le_left hψ_pos.le hNζ_ge1
  have hcoeff_nn : 0 ≤ (C_M + Real.sqrt C_M) + 2 + c₃ +
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 12 * c₂ + 360 * c₂ + 8 * C_v +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (3 * C_M) + C_M * Real.sqrt 3 := by positivity
  have hpart := mul_le_mul_of_nonneg_left hψ_le_ζ hcoeff_nn
  have hsum_le :
      (C_M + Real.sqrt C_M) / N + 2 * (N : ℝ) ^ (-stage2DiagExp ε) +
      c₃ / N + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * z.re) + 360 * c₂ / (N * η) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re +
      (N : ℝ) ^ ζ * ψ η + (N : ℝ) ^ ζ * ψ η +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (C_M * (4 / z.re) / (N * η)) +
      (C_M / N) * Real.sqrt ((4 / z.re) / (N * η)) ≤
      ((C_M + Real.sqrt C_M) + 2 + c₃ +
        c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 12 * c₂ + 360 * c₂ + 8 * C_v +
        2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (3 * C_M) + C_M * Real.sqrt 3 + 2) *
        ((N : ℝ) ^ ζ * ψ η) := by
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6, hψ_d, hs1', hs2, hpart]
  calc _ ≤ _ := hsum_le
    _ ≤ (N : ℝ) ^ ζ * ((N : ℝ) ^ ζ * ψ η) := mul_le_mul_of_nonneg_right hC_R (by positivity)
    _ = (N : ℝ) ^ (2 * ζ) * ψ η := by rw [hN2ζ_eq]; ring

/-- Uniform upper bound on the off-block residual term `τ_L + √(C_M * (4/z.re) / (N² * z.im))`. -/
private lemma epsO_bound_of_grid {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 ζ : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (hζ : 0 < ζ)
    (hC_O : Real.sqrt (3 * C_M) + 1 ≤ (N : ℝ) ^ ζ)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) :
    let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
    (N : ℝ) ^ ζ * ψO z.im + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)) ≤
      (N : ℝ) ^ (2 * ζ) * ψO z.im := by
  intro ψO
  have hC_M := E.hC_M
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  have hNζ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ζ := Real.one_le_rpow hNge1 hζ.le
  have hN2ζ_eq : (N : ℝ) ^ (2 * ζ) = (N : ℝ) ^ ζ * (N : ℝ) ^ ζ := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hψO_pos : 0 < ψO z.im := by dsimp only [ψO]; positivity
  have h4re : 4 / z.re ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hs : Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)) ≤
      Real.sqrt (3 * C_M) * ψO z.im := by
    have h1 : C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im) ≤ (3 * C_M) / (N * z.im) := by
      have hNsq : N * z.im ≤ (N : ℝ) ^ 2 * z.im :=
        mul_le_mul_of_nonneg_right (by nlinarith [hNge1]) hz.le
      calc C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)
          ≤ (3 * C_M) / ((N : ℝ) ^ 2 * z.im) :=
            div_le_div_of_nonneg_right (by nlinarith [hC_M]) (by positivity)
        _ ≤ (3 * C_M) / (N * z.im) := div_le_div_of_nonneg_left (by positivity) (by positivity) hNsq
    calc Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im))
        ≤ Real.sqrt ((3 * C_M) / (N * z.im)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (3 * C_M) * (1 / Real.sqrt (N * z.im)) := by
          rw [Real.sqrt_div (by positivity), div_eq_mul_one_div]
      _ ≤ Real.sqrt (3 * C_M) * ψO z.im := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
  have hψO_ζ : ψO z.im ≤ (N : ℝ) ^ ζ * ψO z.im := le_mul_of_one_le_left hψO_pos.le hNζ_ge1
  have h1 : (N : ℝ) ^ ζ * ψO z.im + Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im)) ≤
      (Real.sqrt (3 * C_M) + 1) * ((N : ℝ) ^ ζ * ψO z.im) := by
    have hmul := mul_le_mul_of_nonneg_left hψO_ζ (Real.sqrt_nonneg (3 * C_M))
    have hexp : (Real.sqrt (3 * C_M) + 1) * ((N : ℝ) ^ ζ * ψO z.im) =
        Real.sqrt (3 * C_M) * ((N : ℝ) ^ ζ * ψO z.im) + (N : ℝ) ^ ζ * ψO z.im := by ring
    linarith only [hs, hmul, hexp]
  calc _ ≤ (Real.sqrt (3 * C_M) + 1) * ((N : ℝ) ^ ζ * ψO z.im) := h1
    _ ≤ (N : ℝ) ^ ζ * ((N : ℝ) ^ ζ * ψO z.im) := mul_le_mul_of_nonneg_right hC_O (by positivity)
    _ = (N : ℝ) ^ (2 * ζ) * ψO z.im := by rw [hN2ζ_eq]; ring

/-! ### Section 2: Zone 2 and Zone 1 Grid Bootstraps -/

/-- Zone 2 horizontal descending bootstrap from `4000 * N ^ (5 / 6)` down to `16` at fixed `η`. -/
private lemma grid_bootstrap_zone2 {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 ζ : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hN2 : 2 ≤ N) (hg_supp : g ∈ supportEvent E) (hg_row : g ∈ RowL2Bdd E)
    (hB_op : ‖E.blockTotal g‖ ≤ 1 / 8) (hH_op : ‖E.mat g‖ ≤ 4 * (N : ℝ) ^ ((5 : ℝ) / 6))
    (hc3N : c₃ / N ≤ 1 / 10) (hζ : 0 < ζ)
    (hE_top_ge : (16 : ℝ) ≤ 4000 * (N : ℝ) ^ ((5 : ℝ) / 6))
    {ηmin η : ℝ} (hηmin_pos : 0 < ηmin) (hη_lo : ηmin ≤ η) (hη_hi : η ≤ 2)
    (hη_inv : 1 / ηmin ≤ (N : ℝ))
    (hC_R : (C_M + Real.sqrt C_M) + 2 + c₃ +
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 12 * c₂ + 360 * c₂ + 8 * C_v +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (3 * C_M) + C_M * Real.sqrt 3 + 2 ≤ (N : ℝ) ^ ζ)
    (hC_O : Real.sqrt (3 * C_M) + 1 ≤ (N : ℝ) ^ ζ)
    (hsmall_2 :
      14 * ((N : ℝ) ^ (2 * ζ) * (1 / Real.sqrt (N * ηmin) + (N : ℝ) ^ (-stage2DiagExp ε))) +
      24 * ((N : ℝ) ^ (2 * ζ) * (1 / Real.sqrt (N * ηmin) + (N : ℝ) ^ (-stage2OffExp ε))) ≤
      1 / 100)
    (hstep_2 : 4000 * (N : ℝ) ^ ((5 : ℝ) / 6) * (6 * (N : ℝ) ^ (-3 : ℤ)) ≤ 1 / 200)
    (hZ2_ldi :
      ∀ j : Fin (Nat.ceil ((4000 * (N : ℝ) ^ ((5 : ℝ) / 6) - 16) / (N : ℝ) ^ (-6 : ℤ)) + 1),
      g ∈ PointGoodLdi E
        ⟨natGrid 16 (4000 * (N : ℝ) ^ ((5 : ℝ) / 6)) ((N : ℝ) ^ (-6 : ℤ)) j.val, η⟩
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * η) + (N : ℝ) ^ (-stage2OffExp ε)))
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * η) + (N : ℝ) ^ (-stage2DiagExp ε)))
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * η) + (N : ℝ) ^ (-stage2DiagExp ε)))) :
    let h := (N : ℝ) ^ (-6 : ℤ)
    let E_top := 4000 * (N : ℝ) ^ ((5 : ℝ) / 6)
    let K₂ := Nat.ceil ((E_top - 16) / h)
    let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
    let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
    ∀ j : Fin (K₂ + 1), ∀ a b : Fin N,
      let z : ℂ := ⟨natGrid 16 E_top h j.val, η⟩
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
        14 * ((N : ℝ) ^ (2 * ζ) * ψ η) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO η) := by
  intro h E_top K₂ ψ ψO
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hη_pos : 0 < η := hηmin_pos.trans_le hη_lo
  have hh_pos : 0 < h := by positivity
  have hψ_anti : ψ η ≤ ψ ηmin := add_le_add
    (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hη_lo hNpos.le))) le_rfl
  have hψO_anti : ψO η ≤ ψO ηmin := add_le_add
    (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hη_lo hNpos.le))) le_rfl
  have hstep_pt : ∀ (j : ℕ) (hj : j ≤ K₂),
      (∀ a b : Fin N,
        let z : ℂ := ⟨natGrid 16 E_top h j, η⟩
        z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50) →
      ∀ a b : Fin N,
        let z : ℂ := ⟨natGrid 16 E_top h j, η⟩
        z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
          14 * ((N : ℝ) ^ (2 * ζ) * ψ η) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO η) := by
    intro j hj hcl a b
    set z : ℂ := ⟨natGrid 16 E_top h j, η⟩
    have hre16 : 16 ≤ z.re := (natGrid_mem hE_top_ge hh_pos.le j).1
    have hstep := zone2_step_deterministic E hg_supp hg_row hB_op hc3N hre16 hη_pos hη_hi
      (by positivity) (by positivity) (hZ2_ldi ⟨j, Nat.lt_succ_of_le hj⟩) hcl a b
    have hR := epsR_bound_of_grid E hN2 hζ hηmin_pos hη_inv hC_R (z := z) (by linarith) hη_lo hη_hi
    have hO := epsO_bound_of_grid E hζ hC_O (z := z) (by linarith) hη_pos
    exact hstep.trans (by linarith only [hR, hO])
  have hind : ∀ j : ℕ, j ≤ K₂ →
      ∀ a b : Fin N,
        let z : ℂ := ⟨natGrid 16 E_top h j, η⟩
        z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
          14 * ((N : ℝ) ^ (2 * ζ) * ψ η) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO η) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine hstep_pt 0 hj fun a b ↦ ?_
      have h0 : natGrid 16 E_top h 0 = E_top := natGrid_zero hE_top_ge
      exact ((zone3_deterministic E hB_op hH_op (by simp [h0, E_top]) hη_pos).1 a b).trans
        (by norm_num)
    | succ j ih =>
      intro hj
      have hj_le : j ≤ K₂ := Nat.le_of_succ_le hj
      have hprev := ih hj_le
      refine hstep_pt (j + 1) hj fun a b ↦ ?_
      set z1 : ℂ := ⟨natGrid 16 E_top h j, η⟩
      set z2 : ℂ := ⟨natGrid 16 E_top h (j + 1), η⟩
      have hmem2 := natGrid_mem hE_top_ge hh_pos.le (j + 1)
      have hanti : z2.re ≤ z1.re := natGrid_antitone hh_pos.le j
      have hdist : ‖z2 - z1‖ ≤ 2 * h := by
        have hsub : z2 - z1 = (-(z1.re - z2.re) : ℝ) := by
          apply Complex.ext <;> simp [z1, z2]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hanti)]
        linarith [natGrid_step (a := (16 : ℝ)) (b := E_top) hh_pos.le j]
      have hlip := lip_res_sub_blockResolvent E g hηmin_pos hη_inv hη_lo hη_lo hdist a b
      have htri := norm_add_le
        ((E.res g z2 a b - blockResolvent (E.blockTotal g) z2 a b) -
          (E.res g z1 a b - blockResolvent (E.blockTotal g) z1 a b))
        (E.res g z1 a b - blockResolvent (E.blockTotal g) z1 a b)
      rw [sub_add_cancel] at htri
      have h1 : z2.re * ‖E.res g z1 a b - blockResolvent (E.blockTotal g) z1 a b‖ ≤ 1 / 100 := by
        have hmul := mul_le_mul_of_nonneg_right hanti
          (norm_nonneg (E.res g z1 a b - blockResolvent (E.blockTotal g) z1 a b))
        have hmono1 : (N : ℝ) ^ (2 * ζ) * ψ η ≤ (N : ℝ) ^ (2 * ζ) * ψ ηmin :=
          mul_le_mul_of_nonneg_left hψ_anti (by positivity)
        have hmono2 : (N : ℝ) ^ (2 * ζ) * ψO η ≤ (N : ℝ) ^ (2 * ζ) * ψO ηmin :=
          mul_le_mul_of_nonneg_left hψO_anti (by positivity)
        linarith only [hmul, hprev a b, hmono1, hmono2, hsmall_2]
      have h2 : z2.re * (6 * (N : ℝ) ^ (-3 : ℤ)) ≤ 1 / 200 :=
        (mul_le_mul_of_nonneg_right hmem2.2 (by positivity)).trans hstep_2
      have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hlip le_rfl))
        (by linarith [hmem2.1] : (0 : ℝ) ≤ z2.re)
      linarith only [hmul, h1, h2]
  exact fun j ↦ hind j.val (Nat.lt_succ_iff.mp j.isLt)

/-- Zone 1 two-dimensional bootstrap on the grid `[3/2, 16] × [ηmin, 2]`: first horizontally along
`η = 2` from `E = 16` down to `3/2`, then vertically down each column `k = 0..Kη`. -/
private lemma grid_bootstrap_zone1 {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 ζ : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hN2 : 2 ≤ N) (hg_supp : g ∈ supportEvent E) (hg_row : g ∈ RowL2Bdd E)
    (hB_op : ‖E.blockTotal g‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hc3N : c₃ / N ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * N) (hζ : 0 < ζ)
    {ηmin : ℝ} (hηmin_pos : 0 < ηmin) (hηmin_le2 : ηmin ≤ 2) (hη_inv : 1 / ηmin ≤ (N : ℝ))
    (hC_R : (C_M + Real.sqrt C_M) + 2 + c₃ +
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 12 * c₂ + 360 * c₂ + 8 * C_v +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (3 * C_M) + C_M * Real.sqrt 3 + 2 ≤ (N : ℝ) ^ ζ)
    (hC_O : Real.sqrt (3 * C_M) + 1 ≤ (N : ℝ) ^ ζ)
    (hB_bound : 19 * ((24 + 2500 * (3 * 768 / min c₁ (1 / 2)) ^ 2 +
      6 * (768 / min c₁ (1 / 2)) ^ 2) + 3 * c₃ + 56) ≤ (N : ℝ) ^ ζ)
    (hsmall_1 :
      let c₀ := min c₁ (1 / 2)
      let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
      let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
      let B (y : ℝ) : ℝ := (N : ℝ) ^ (3 * ζ) * ψ y
      (N : ℝ) ^ (2 * ζ) * ψ ηmin ≤ 1 ∧
      B ηmin ≤ 1 / 1000000 ∧
      24 * Real.sqrt (B ηmin) + (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ ηmin) +
        8 * ((N : ℝ) ^ (2 * ζ) * ψO ηmin) + 6 * (N : ℝ) ^ (-3 : ℤ) ≤
        min (c₀ / 10000) (1 / 800) ∧
      14 * ((N : ℝ) ^ (2 * ζ) * ψ 2) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO 2) ≤
        16 * min (c₀ / 10000) (1 / 800) ∧
      8 * (N : ℝ) ^ (-3 : ℤ) ≤ Real.sqrt (B 2))
    (hZ2_edge : ∀ a b : Fin N,
      let z : ℂ := ⟨16, 2⟩
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
        14 * ((N : ℝ) ^ (2 * ζ) * (1 / Real.sqrt (N * 2) + (N : ℝ) ^ (-stage2DiagExp ε))) +
        24 * ((N : ℝ) ^ (2 * ζ) * (1 / Real.sqrt (N * 2) + (N : ℝ) ^ (-stage2OffExp ε))))
    (hZ1_ldi : ∀ (j : Fin (Nat.ceil ((16 - 3 / 2) / (N : ℝ) ^ (-6 : ℤ)) + 1))
        (k : Fin (Nat.ceil ((2 - ηmin) / (N : ℝ) ^ (-6 : ℤ)) + 1)),
      let ηk := natGrid ηmin 2 ((N : ℝ) ^ (-6 : ℤ)) k.val
      g ∈ PointGoodLdi E ⟨natGrid (3 / 2) 16 ((N : ℝ) ^ (-6 : ℤ)) j.val, ηk⟩
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * ηk) + (N : ℝ) ^ (-stage2OffExp ε)))
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * ηk) + (N : ℝ) ^ (-stage2DiagExp ε)))
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * ηk) + (N : ℝ) ^ (-stage2DiagExp ε)))) :
    let c₀ := min c₁ (1 / 2)
    let h := (N : ℝ) ^ (-6 : ℤ)
    let K₁ := Nat.ceil ((16 - 3 / 2) / h)
    let Kη := Nat.ceil ((2 - ηmin) / h)
    let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
    let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
    let B (y : ℝ) : ℝ := (N : ℝ) ^ (3 * ζ) * ψ y
    ∀ (j : Fin (K₁ + 1)) (k : Fin (Kη + 1)),
      let z : ℂ := ⟨natGrid (3 / 2) 16 h j.val, natGrid ηmin 2 h k.val⟩
      let vbar := (N : ℂ)⁻¹ * ∑ i : Fin N,
        (E.res g z i i - blockResolvent (E.blockTotal g) z i i)
      ‖vbar‖ ≤ 12 * Real.sqrt (B z.im) ∧
        ∀ a b : Fin N, ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
          2 * ‖vbar‖ + (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ z.im) +
            8 * ((N : ℝ) ^ (2 * ζ) * ψO z.im) := by
  intro c₀ h K₁ Kη ψ ψO B
  have hc₃ := E.hc₃
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast E.hN
  have hNge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hh_pos : 0 < h := by positivity
  have hc₀_pos : 0 < c₀ := lt_min E.hc₁ (by norm_num)
  have hψ_anti : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → y₁ ≤ y₂ → ψ y₂ ≤ ψ y₁ := fun hy₁ hle ↦
    add_le_add (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hNpos.le))) le_rfl
  have hψO_anti : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → y₁ ≤ y₂ → ψO y₂ ≤ ψO y₁ := fun hy₁ hle ↦
    add_le_add (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hNpos.le))) le_rfl
  have hB_anti : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → y₁ ≤ y₂ → B y₂ ≤ B y₁ := fun hy₁ hle ↦
    mul_le_mul_of_nonneg_left (hψ_anti hy₁ hle) (by positivity)
  have hB_err_le : ∀ {y : ℝ}, ηmin ≤ y → y ≤ 2 →
      19 * ((24 + 2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) * ((N : ℝ) ^ (2 * ζ) * ψ y) +
        3 * c₃ / N + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)) ≤ B y := by
    intro y hy_lo hy_hi
    have hy_pos : 0 < y := hηmin_pos.trans_le hy_lo
    have hψ_pos : 0 < ψ y := by dsimp only [ψ]; positivity
    have h1_N : 1 / (N : ℝ) ≤ ψ y := by
      have hsq : Real.sqrt (N * y) ≤ (N : ℝ) := by
        rw [Real.sqrt_le_left hNpos.le]; nlinarith [hy_hi]
      exact (one_div_le_one_div_of_le (by positivity) hsq).trans
        (le_add_of_nonneg_right (by positivity))
    have hpow : (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) ≤ ψ y := by
      have h1 : (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) ≤ (N : ℝ) ^ (-stage2DiagExp ε) := by
        refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
        rw [stage2DiagExp_def, stage2Delta_def]
        have hmin : 0 < min ε 1 := lt_min E.hε zero_lt_one; linarith
      exact h1.trans (le_add_of_nonneg_left (by positivity))
    have hN2ζ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) := Real.one_le_rpow hNge1 (by positivity)
    have hψ_2ζ : ψ y ≤ (N : ℝ) ^ (2 * ζ) * ψ y := le_mul_of_one_le_left hψ_pos.le hN2ζ_ge1
    have hc3_le : 3 * c₃ / N ≤ 3 * c₃ * ((N : ℝ) ^ (2 * ζ) * ψ y) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (h1_N.trans hψ_2ζ) (by positivity)
    have h56_le : 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) ≤
        56 * ((N : ℝ) ^ (2 * ζ) * ψ y) :=
      mul_le_mul_of_nonneg_left (hpow.trans hψ_2ζ) (by norm_num)
    have h3ζ : (N : ℝ) ^ ζ * (N : ℝ) ^ (2 * ζ) = (N : ℝ) ^ (3 * ζ) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hsum :
        19 * ((24 + 2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) * ((N : ℝ) ^ (2 * ζ) * ψ y) +
          3 * c₃ / N + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)) ≤
        (19 * ((24 + 2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) + 3 * c₃ + 56)) *
          ((N : ℝ) ^ (2 * ζ) * ψ y) := by linarith only [hc3_le, h56_le]
    calc _ ≤ _ := hsum
      _ ≤ (N : ℝ) ^ ζ * ((N : ℝ) ^ (2 * ζ) * ψ y) :=
          mul_le_mul_of_nonneg_right hB_bound (by positivity)
      _ = B y := by dsimp only [B]; rw [← mul_assoc, h3ζ]
  have hZ1_step : ∀ (j : Fin (K₁ + 1)) (k : Fin (Kη + 1)),
      let z : ℂ := ⟨natGrid (3 / 2) 16 h j.val, natGrid ηmin 2 h k.val⟩
      let vbar := (N : ℂ)⁻¹ * ∑ i : Fin N,
        (E.res g z i i - blockResolvent (E.blockTotal g) z i i)
      (∀ a b : Fin N, ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
        min (c₀ / 10000) (1 / 800)) →
      ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ ≤ (1 / 100) * ‖vbar‖ ^ 2 + B z.im ∧
        ∀ a b : Fin N, ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
          2 * ‖vbar‖ + (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ z.im) +
            8 * ((N : ℝ) ^ (2 * ζ) * ψO z.im) := by
    intro j k z vbar hΛ_ap
    have hre_m := natGrid_mem (by norm_num : (3 / 2 : ℝ) ≤ 16) hh_pos.le j.val
    have him_m := natGrid_mem hηmin_le2 hh_pos.le k.val
    have hz_pos : 0 < z.im := hηmin_pos.trans_le him_m.1
    have hclose : ∀ a b : Fin N,
        z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50 := fun a b ↦ by
      have h1 := (hΛ_ap a b).trans (min_le_right _ _)
      have hmul := mul_le_mul hre_m.2 h1 (norm_nonneg _) (by norm_num)
      linarith only [hmul]
    have hR := epsR_bound_of_grid E hN2 hζ hηmin_pos hη_inv hC_R (z := z) hre_m.1 him_m.1 him_m.2
    have hO := epsO_bound_of_grid E hζ hC_O (z := z) hre_m.1 hz_pos
    have hεR_le1 := hR.trans ((mul_le_mul_of_nonneg_left
      (hψ_anti hηmin_pos him_m.1) (by positivity)).trans hsmall_1.1)
    obtain ⟨hq, hent⟩ := zone1_step_deterministic E hg_supp hg_row hB_op hc3N hN_dob
      hre_m.1 hre_m.2 hz_pos him_m.2 (by positivity) (by positivity) (hZ1_ldi j k) hclose
      (fun a b ↦ (hΛ_ap a b).trans (min_le_left _ _)) hεR_le1
    have hB_cmp := hB_err_le him_m.1 him_m.2
    have h12re : 12 / z.re ≤ 8 := by rw [div_le_iff₀ (by linarith [hre_m.1])]; linarith [hre_m.1]
    have hεO_le : (12 / z.re) * ((N : ℝ) ^ ζ * ψO z.im +
        Real.sqrt (C_M * (4 / z.re) / ((N : ℝ) ^ 2 * z.im))) ≤
        8 * ((N : ℝ) ^ (2 * ζ) * ψO z.im) :=
      mul_le_mul h12re hO (by positivity) (by norm_num)
    have hcoef_B : (0 : ℝ) ≤ 19 * (24 + 2500 * (3 * 768 / c₀) ^ 2 + 6 * (768 / c₀) ^ 2) := by
      positivity
    have hR_B := mul_le_mul_of_nonneg_left hR hcoef_B
    have hR_ent := mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ 768 / c₀ + 24 by positivity)
    refine ⟨hq.trans (by linarith only [hR_B, hB_cmp]), fun a b ↦
      (hent a b).trans (by linarith only [hR_ent, hεO_le])⟩
  have hlip_vbar : ∀ {z₁ z₂ : ℂ}, ηmin ≤ z₁.im → ηmin ≤ z₂.im → ‖z₁ - z₂‖ ≤ 2 * h →
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z₁ i i - blockResolvent (E.blockTotal g) z₁ i i)) -
        ((N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z₂ i i - blockResolvent (E.blockTotal g) z₂ i i))‖ ≤
        6 * (N : ℝ) ^ (-3 : ℤ) := by
    intro z₁ z₂ h1 h2 hdist
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
            ((E.res g z₁ i i - blockResolvent (E.blockTotal g) z₁ i i) -
              (E.res g z₂ i i - blockResolvent (E.blockTotal g) z₂ i i))‖
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (6 * (N : ℝ) ^ (-3 : ℤ)) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            lip_res_sub_blockResolvent E g hηmin_pos hη_inv h1 h2 hdist i i)) (by positivity)
      _ = 6 * (N : ℝ) ^ (-3 : ℤ) := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  have hdenom_im2 : ∀ {z : ℂ}, z.im = 2 → 2 ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
    intro z hz2
    have hz : 0 < z.im := by linarith
    have hm_im : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
      im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
    have him : (semicircleStabilityDenom 0 1 z).im =
        2 * (resolventTransform (semicircleReal 0 1) z).im + z.im := by
      rw [semicircleStabilityDenom_def]
      simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero, add_im, mul_im,
        re_ofNat, im_ofNat, zero_mul, add_zero]
    exact (by linarith only [him, hm_im, hz2] : (2 : ℝ) ≤ (semicircleStabilityDenom 0 1 z).im).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have htop_root : ∀ {z w : ℂ}, z.im = 2 → ‖w‖ ≤ 1 / 4 →
      ‖w * (w + semicircleStabilityDenom 0 1 z)‖ ≤ (1 / 100) * ‖w‖ ^ 2 + B 2 →
      ‖w‖ ≤ 2 * Real.sqrt (B 2) := by
    intro z w hz2 hw hq
    have hB2_le : B 2 ≤ 1 / 1000000 := (hB_anti hηmin_pos hηmin_le2).trans hsmall_1.2.1
    have hB2_nn : 0 ≤ B 2 := by dsimp only [B, ψ]; positivity
    have hsq : Real.sqrt (B 2) ≤ 1 / 1000 := (Real.sqrt_le_sqrt hB2_le).trans_eq (by
      rw [show (1 / 1000000 : ℝ) = (1 / 1000) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have ha : 2 ≤ ‖semicircleStabilityDenom 0 1 z‖ := hdenom_im2 hz2
    exact (quadratic_stability_step hB2_nn hq).2 (by linarith only [ha, hsq])
      (by linarith only [hw, ha])
  have htop : ∀ j : ℕ, j ≤ K₁ →
      let z : ℂ := ⟨natGrid (3 / 2) 16 h j, 2⟩
      let vbar := (N : ℂ)⁻¹ * ∑ i : Fin N,
        (E.res g z i i - blockResolvent (E.blockTotal g) z i i)
      ‖vbar‖ ≤ 2 * Real.sqrt (B 2) ∧
        ∀ a b : Fin N, ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
          2 * ‖vbar‖ + (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ 2) +
            8 * ((N : ℝ) ^ (2 * ζ) * ψO 2) := by
    have hk0 : natGrid ηmin 2 h 0 = 2 := natGrid_zero hηmin_le2
    have hB2_le : B 2 ≤ 1 / 1000000 := (hB_anti hηmin_pos hηmin_le2).trans hsmall_1.2.1
    intro j
    induction j with
    | zero =>
      intro hj
      have hj0 : natGrid (3 / 2) 16 h 0 = 16 := natGrid_zero (by norm_num)
      have hΛ0 : ∀ a b : Fin N,
          ‖E.res g ⟨16, 2⟩ a b - blockResolvent (E.blockTotal g) ⟨16, 2⟩ a b‖ ≤
            min (c₀ / 10000) (1 / 800) := fun a b ↦ by
        have h1 := (hZ2_edge a b).trans hsmall_1.2.2.2.1
        simp only at h1; linarith only [h1]
      have hstep0 := hZ1_step ⟨0, Nat.lt_succ_of_le hj⟩ ⟨0, Nat.zero_lt_succ Kη⟩
      simp only [hj0, hk0] at hstep0 ⊢
      obtain ⟨hq, hent⟩ := hstep0 hΛ0
      have hv_ap : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
          (E.res g ⟨16, 2⟩ i i - blockResolvent (E.blockTotal g) ⟨16, 2⟩ i i)‖ ≤ 1 / 4 := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
                (E.res g ⟨16, 2⟩ i i - blockResolvent (E.blockTotal g) ⟨16, 2⟩ i i)‖
            ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 / 800 : ℝ) := mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
                (hΛ0 i i).trans (min_le_right _ _))) (by positivity)
          _ = 1 / 800 := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
          _ ≤ 1 / 4 := by norm_num
      exact ⟨htop_root rfl hv_ap hq, hent⟩
    | succ j ih =>
      intro hj
      have hj_le : j ≤ K₁ := Nat.le_of_succ_le hj
      obtain ⟨hv_prev, hent_prev⟩ := ih hj_le
      set z1 : ℂ := ⟨natGrid (3 / 2) 16 h j, 2⟩
      set z2 : ℂ := ⟨natGrid (3 / 2) 16 h (j + 1), 2⟩
      have hanti : z2.re ≤ z1.re := natGrid_antitone hh_pos.le j
      have hdist : ‖z2 - z1‖ ≤ 2 * h := by
        have hsub : z2 - z1 = (-(z1.re - z2.re) : ℝ) := by
          apply Complex.ext <;> simp [z1, z2]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hanti)]
        linarith [natGrid_step (a := (3 / 2 : ℝ)) (b := (16 : ℝ)) hh_pos.le j]
      have hΛ2 : ∀ a b : Fin N,
          ‖E.res g z2 a b - blockResolvent (E.blockTotal g) z2 a b‖ ≤
            min (c₀ / 10000) (1 / 800) := fun a b ↦ by
        have hlip := lip_res_sub_blockResolvent E g hηmin_pos hη_inv hηmin_le2 hηmin_le2 hdist a b
        have htri := norm_add_le
          ((E.res g z2 a b - blockResolvent (E.blockTotal g) z2 a b) -
            (E.res g z1 a b - blockResolvent (E.blockTotal g) z1 a b))
          (E.res g z1 a b - blockResolvent (E.blockTotal g) z1 a b)
        rw [sub_add_cancel] at htri
        have hmono1 : Real.sqrt (B 2) ≤ Real.sqrt (B ηmin) :=
          Real.sqrt_le_sqrt (hB_anti hηmin_pos hηmin_le2)
        have hmono2 : (N : ℝ) ^ (2 * ζ) * ψ 2 ≤ (N : ℝ) ^ (2 * ζ) * ψ ηmin :=
          mul_le_mul_of_nonneg_left (hψ_anti hηmin_pos hηmin_le2) (by positivity)
        have hmono3 : (N : ℝ) ^ (2 * ζ) * ψO 2 ≤ (N : ℝ) ^ (2 * ζ) * ψO ηmin :=
          mul_le_mul_of_nonneg_left (hψO_anti hηmin_pos hηmin_le2) (by positivity)
        have hcpos : (0 : ℝ) ≤ 768 / c₀ + 24 := by positivity
        have hm2 := mul_le_mul_of_nonneg_left hmono2 hcpos
        have hsq_nn : 0 ≤ Real.sqrt (B 2) := Real.sqrt_nonneg _
        linarith only [htri, hlip, hent_prev a b, hv_prev, hmono1, hm2, hmono3,
          hsmall_1.2.2.1, hsq_nn]
      have hstep := hZ1_step ⟨j + 1, Nat.lt_succ_of_le hj⟩ ⟨0, Nat.zero_lt_succ Kη⟩
      simp only [hk0] at hstep
      obtain ⟨hq, hent⟩ := hstep hΛ2
      have hv_ap : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
          (E.res g z2 i i - blockResolvent (E.blockTotal g) z2 i i)‖ ≤ 1 / 4 := by
        have hjump := hlip_vbar hηmin_le2 hηmin_le2 hdist
        have htri := norm_add_le
          (((N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z2 i i - blockResolvent (E.blockTotal g) z2 i i)) -
            ((N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z1 i i - blockResolvent (E.blockTotal g) z1 i i)))
          ((N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z1 i i - blockResolvent (E.blockTotal g) z1 i i))
        rw [sub_add_cancel] at htri
        have hsq : Real.sqrt (B 2) ≤ 1 / 1000 := by
          refine (Real.sqrt_le_sqrt hB2_le).trans_eq ?_
          rw [show (1 / 1000000 : ℝ) = (1 / 1000) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hN3_nn : 0 ≤ (N : ℝ) ^ (-3 : ℤ) := by positivity
        linarith only [htri, hjump, hv_prev, hsq, hsmall_1.2.2.2.2, hN3_nn]
      exact ⟨htop_root rfl hv_ap hq, hent⟩
  intro j
  have hcol : ∀ k : ℕ, k ≤ Kη →
      let z : ℂ := ⟨natGrid (3 / 2) 16 h j.val, natGrid ηmin 2 h k⟩
      let vbar := (N : ℂ)⁻¹ * ∑ i : Fin N,
        (E.res g z i i - blockResolvent (E.blockTotal g) z i i)
      (‖vbar‖ ≤ 12 * Real.sqrt (B z.im) ∧
        (8 * Real.sqrt (B z.im) < ‖semicircleStabilityDenom 0 1 z‖ →
          ‖vbar‖ ≤ 2 * Real.sqrt (B z.im))) ∧
        ∀ a b : Fin N, ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
          2 * ‖vbar‖ + (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ z.im) +
            8 * ((N : ℝ) ^ (2 * ζ) * ψO z.im) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [natGrid_zero hηmin_le2]
      obtain ⟨h1, h2⟩ := htop j.val (Nat.lt_succ_iff.mp j.isLt)
      exact ⟨⟨h1.trans (by linarith [Real.sqrt_nonneg (B 2)]), fun _ ↦ h1⟩, h2⟩
    | succ k ih =>
      intro hk
      have hk_le : k ≤ Kη := Nat.le_of_succ_le hk
      obtain ⟨⟨hv_prev12, hv_prev2⟩, hent_prev⟩ := ih hk_le
      set z1 : ℂ := ⟨natGrid (3 / 2) 16 h j.val, natGrid ηmin 2 h k⟩
      set z2 : ℂ := ⟨natGrid (3 / 2) 16 h j.val, natGrid ηmin 2 h (k + 1)⟩
      have him1 := natGrid_mem hηmin_le2 hh_pos.le k
      have him2 := natGrid_mem hηmin_le2 hh_pos.le (k + 1)
      have hanti : z2.im ≤ z1.im := natGrid_antitone hh_pos.le k
      have hdist : ‖z2 - z1‖ ≤ 2 * h := by
        have hsub : z2 - z1 = (-(z1.im - z2.im) : ℝ) * Complex.I := by
          apply Complex.ext <;> simp [z1, z2]
        rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_neg, abs_of_nonneg (sub_nonneg.mpr hanti)]
        linarith [natGrid_step (a := ηmin) (b := (2 : ℝ)) hh_pos.le k]
      have hΛ2 : ∀ a b : Fin N,
          ‖E.res g z2 a b - blockResolvent (E.blockTotal g) z2 a b‖ ≤
            min (c₀ / 10000) (1 / 800) := fun a b ↦ by
        have hlip := lip_res_sub_blockResolvent E g hηmin_pos hη_inv him2.1 him1.1 hdist a b
        have htri := norm_add_le
          ((E.res g z2 a b - blockResolvent (E.blockTotal g) z2 a b) -
            (E.res g z1 a b - blockResolvent (E.blockTotal g) z1 a b))
          (E.res g z1 a b - blockResolvent (E.blockTotal g) z1 a b)
        rw [sub_add_cancel] at htri
        have hmono1 : Real.sqrt (B z1.im) ≤ Real.sqrt (B ηmin) :=
          Real.sqrt_le_sqrt (hB_anti hηmin_pos him1.1)
        have hmono2 : (N : ℝ) ^ (2 * ζ) * ψ z1.im ≤ (N : ℝ) ^ (2 * ζ) * ψ ηmin :=
          mul_le_mul_of_nonneg_left (hψ_anti hηmin_pos him1.1) (by positivity)
        have hmono3 : (N : ℝ) ^ (2 * ζ) * ψO z1.im ≤ (N : ℝ) ^ (2 * ζ) * ψO ηmin :=
          mul_le_mul_of_nonneg_left (hψO_anti hηmin_pos him1.1) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hmono2 (show (0 : ℝ) ≤ 768 / c₀ + 24 by positivity)
        linarith only [htri, hlip, hent_prev a b, hv_prev12, hmono1, hm2, hmono3, hsmall_1.2.2.1]
      obtain ⟨hq, hent⟩ := hZ1_step j ⟨k + 1, Nat.lt_succ_of_le hk⟩ hΛ2
      have hB_le : B z1.im ≤ B z2.im := hB_anti (hηmin_pos.trans_le him2.1) hanti
      have hB2_nn : 0 ≤ B z2.im := by dsimp only [B, ψ]; positivity
      have hsq_le : Real.sqrt (B z1.im) ≤ Real.sqrt (B z2.im) := Real.sqrt_le_sqrt hB_le
      have hsq_mono : Real.sqrt (B 2) ≤ Real.sqrt (B z2.im) :=
        Real.sqrt_le_sqrt (hB_anti (hηmin_pos.trans_le him2.1) him2.2)
      have hjump_v : ‖((N : ℂ)⁻¹ * ∑ i : Fin N,
            (E.res g z2 i i - blockResolvent (E.blockTotal g) z2 i i)) -
          ((N : ℂ)⁻¹ * ∑ i : Fin N,
            (E.res g z1 i i - blockResolvent (E.blockTotal g) z1 i i))‖ ≤
          Real.sqrt (B z2.im) := by
        have h1 := hlip_vbar him2.1 him1.1 hdist
        have hN3_nn : 0 ≤ (N : ℝ) ^ (-3 : ℤ) := by positivity
        linarith only [h1, hsmall_1.2.2.2.2, hsq_mono, hN3_nn]
      have hq_dich := quadratic_stability_step hB2_nn hq
      have hbranch2 : 8 * Real.sqrt (B z2.im) < ‖semicircleStabilityDenom 0 1 z2‖ →
          ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
            (E.res g z2 i i - blockResolvent (E.blockTotal g) z2 i i)‖ ≤
            2 * Real.sqrt (B z2.im) := by
        intro ha2
        have hmono_a : ‖semicircleStabilityDenom 0 1 z2‖ ≤ ‖semicircleStabilityDenom 0 1 z1‖ :=
          norm_scStabDenom_mono_im (hηmin_pos.trans_le him2.1) hanti
        have ha1 : 8 * Real.sqrt (B z1.im) < ‖semicircleStabilityDenom 0 1 z1‖ := by
          linarith only [ha2, hmono_a, hsq_le]
        have hw1 := hv_prev2 ha1
        have htri := norm_add_le
          (((N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z2 i i - blockResolvent (E.blockTotal g) z2 i i)) -
            ((N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z1 i i - blockResolvent (E.blockTotal g) z1 i i)))
          ((N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z1 i i - blockResolvent (E.blockTotal g) z1 i i))
        rw [sub_add_cancel] at htri
        have hw2_le : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
            (E.res g z2 i i - blockResolvent (E.blockTotal g) z2 i i)‖ ≤
            ‖semicircleStabilityDenom 0 1 z2‖ / 2 := by
          have hsq2_nn : 0 ≤ Real.sqrt (B z2.im) := Real.sqrt_nonneg _
          linarith only [htri, hjump_v, hw1, hsq_le, ha2, hsq2_nn]
        exact hq_dich.2 ha2 hw2_le
      refine ⟨⟨?_, hbranch2⟩, hent⟩
      by_cases ha : ‖semicircleStabilityDenom 0 1 z2‖ ≤ 8 * Real.sqrt (B z2.im)
      · exact hq_dich.1 ha
      · push Not at ha
        exact (hbranch2 ha).trans (by linarith [Real.sqrt_nonneg (B z2.im)])
  exact fun k ↦ ⟨(hcol k.val (Nat.lt_succ_iff.mp k.isLt)).1.1, (hcol k.val
      (Nat.lt_succ_iff.mp k.isLt)).2⟩

/-! ### Section 3: Extension from Grid to All Spectral Parameters -/

/-- Deterministic extension from the Zone 2 and Zone 1 grid bounds to all `z : ℂ` with
`3 / 2 ≤ z.re` and `ηmin ≤ z.im ≤ 2`. -/
theorem grid_bootstrap_extend {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 δ ζ : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hN2 : 2 ≤ N) (hg_supp : g ∈ supportEvent E) (hg_row : g ∈ RowL2Bdd E)
    (hB_op : ‖E.blockTotal g‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hH_op : ‖E.mat g‖ ≤ 4 * (N : ℝ) ^ ((5 : ℝ) / 6))
    (hc3N : c₃ / N ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * N) (hζ : 0 < ζ)
    (hE_top_ge : (16 : ℝ) ≤ 4000 * (N : ℝ) ^ ((5 : ℝ) / 6))
    {ηmin : ℝ} (hηmin_pos : 0 < ηmin) (hηmin_le2 : ηmin ≤ 2)
    (hη_inv : 1 / ηmin ≤ (N : ℝ)) (hh_le_η : (N : ℝ) ^ (-6 : ℤ) ≤ ηmin / 4)
    (hC_R : (C_M + Real.sqrt C_M) + 2 + c₃ +
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) + 12 * c₂ + 360 * c₂ + 8 * C_v +
      2 * Real.sqrt (2 * C_v + 1) * Real.sqrt (3 * C_M) + C_M * Real.sqrt 3 + 2 ≤ (N : ℝ) ^ ζ)
    (hC_O : Real.sqrt (3 * C_M) + 1 ≤ (N : ℝ) ^ ζ)
    (hB_bound : 19 * ((24 + 2500 * (3 * 768 / min c₁ (1 / 2)) ^ 2 +
      6 * (768 / min c₁ (1 / 2)) ^ 2) + 3 * c₃ + 56) ≤ (N : ℝ) ^ ζ)
    (hsmall_2 :
      14 * ((N : ℝ) ^ (2 * ζ) * (1 / Real.sqrt (N * ηmin) + (N : ℝ) ^ (-stage2DiagExp ε))) +
      24 * ((N : ℝ) ^ (2 * ζ) * (1 / Real.sqrt (N * ηmin) + (N : ℝ) ^ (-stage2OffExp ε))) ≤
      1 / 100)
    (hstep_2 : 4000 * (N : ℝ) ^ ((5 : ℝ) / 6) * (6 * (N : ℝ) ^ (-3 : ℤ)) ≤ 1 / 200)
    (hsmall_1 :
      let c₀ := min c₁ (1 / 2)
      let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
      let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
      let B (y : ℝ) : ℝ := (N : ℝ) ^ (3 * ζ) * ψ y
      (N : ℝ) ^ (2 * ζ) * ψ ηmin ≤ 1 ∧
      B ηmin ≤ 1 / 1000000 ∧
      24 * Real.sqrt (B ηmin) + (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ ηmin) +
        8 * ((N : ℝ) ^ (2 * ζ) * ψO ηmin) + 6 * (N : ℝ) ^ (-3 : ℤ) ≤
        min (c₀ / 10000) (1 / 800) ∧
      14 * ((N : ℝ) ^ (2 * ζ) * ψ 2) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO 2) ≤
        16 * min (c₀ / 10000) (1 / 800) ∧
      8 * (N : ℝ) ^ (-3 : ℤ) ≤ Real.sqrt (B 2))
    (hfinal_dom : ∀ η : ℝ, ηmin ≤ η → η ≤ 2 →
      let c₀ := min c₁ (1 / 2)
      let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
      let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
      let B (y : ℝ) : ℝ := (N : ℝ) ^ (3 * ζ) * ψ y
      48 * Real.sqrt (B η) + 2 * (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ η) +
        16 * ((N : ℝ) ^ (2 * ζ) * ψO η) + 6 * (N : ℝ) ^ (-3 : ℤ) +
        (N : ℝ) ^ (-(5 : ℝ) / 6) +
        ((C_B + 28) + 2 * (2 * C_B + 756)) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤
        (N : ℝ) ^ δ * ((N * η) ^ (-(1 : ℝ) / 4) +
          (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2)))
    (hZ2_ldi :
      ∀ (j : Fin (Nat.ceil ((4000 * (N : ℝ) ^ ((5 : ℝ) / 6) - 16) / (N : ℝ) ^ (-6 : ℤ)) + 1))
        (k : Fin (Nat.ceil ((2 - ηmin) / (N : ℝ) ^ (-6 : ℤ)) + 1)),
      let ηk := natGrid ηmin 2 ((N : ℝ) ^ (-6 : ℤ)) k.val
      g ∈ PointGoodLdi E
        ⟨natGrid 16 (4000 * (N : ℝ) ^ ((5 : ℝ) / 6)) ((N : ℝ) ^ (-6 : ℤ)) j.val, ηk⟩
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * ηk) + (N : ℝ) ^ (-stage2OffExp ε)))
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * ηk) + (N : ℝ) ^ (-stage2DiagExp ε)))
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * ηk) + (N : ℝ) ^ (-stage2DiagExp ε))))
    (hZ1_ldi : ∀ (j : Fin (Nat.ceil ((16 - 3 / 2) / (N : ℝ) ^ (-6 : ℤ)) + 1))
        (k : Fin (Nat.ceil ((2 - ηmin) / (N : ℝ) ^ (-6 : ℤ)) + 1)),
      let ηk := natGrid ηmin 2 ((N : ℝ) ^ (-6 : ℤ)) k.val
      g ∈ PointGoodLdi E ⟨natGrid (3 / 2) 16 ((N : ℝ) ^ (-6 : ℤ)) j.val, ηk⟩
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * ηk) + (N : ℝ) ^ (-stage2OffExp ε)))
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * ηk) + (N : ℝ) ^ (-stage2DiagExp ε)))
        ((N : ℝ) ^ ζ * (1 / Real.sqrt (N * ηk) + (N : ℝ) ^ (-stage2DiagExp ε)))) :
    ∀ z : ℂ, 3 / 2 ≤ z.re → ηmin ≤ z.im → z.im ≤ 2 →
      (∀ i j : Fin N, z.re * ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤ 1 / 50) ∧
      (∀ i j : Fin N, ‖E.res g z i j - blockResolvent (E.blockTotal g) z i j‖ ≤
        (N : ℝ) ^ δ * ((N * z.im) ^ (-(1 : ℝ) / 4) +
          (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2))) ∧
      ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ δ * ((N * z.im) ^ (-(1 : ℝ) / 4) +
          (N : ℝ) ^ (-(1 : ℝ) / 6 - stage2Delta ε / 2)) := by
  let c₀ := min c₁ (1 / 2)
  let h := (N : ℝ) ^ (-6 : ℤ)
  let E_top := 4000 * (N : ℝ) ^ ((5 : ℝ) / 6)
  let K₂ := Nat.ceil ((E_top - 16) / h)
  let K₁ := Nat.ceil ((16 - 3 / 2) / h)
  let Kη := Nat.ceil ((2 - ηmin) / h)
  let ψ (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2DiagExp ε)
  let ψO (y : ℝ) : ℝ := 1 / Real.sqrt (N * y) + (N : ℝ) ^ (-stage2OffExp ε)
  let B (y : ℝ) : ℝ := (N : ℝ) ^ (3 * ζ) * ψ y
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hh_pos : 0 < h := by positivity
  have hc₀_pos : 0 < c₀ := lt_min E.hc₁ (by norm_num)
  have hB_le8 : ‖E.blockTotal g‖ ≤ 1 / 8 := hB_op.trans (min_le_right _ _)
  have hc3_le10 : c₃ / N ≤ 1 / 10 := (hc3N.trans (min_le_right _ _)).trans (by norm_num)
  have hZ2_grid : ∀ (k : Fin (Kη + 1)) (j : Fin (K₂ + 1)) (a b : Fin N),
      let z : ℂ := ⟨natGrid 16 E_top h j.val, natGrid ηmin 2 h k.val⟩
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
        14 * ((N : ℝ) ^ (2 * ζ) * ψ z.im) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO z.im) := fun k ↦
    grid_bootstrap_zone2 E hN2 hg_supp hg_row hB_le8 hH_op hc3_le10 hζ hE_top_ge hηmin_pos
      (natGrid_mem hηmin_le2 hh_pos.le k.val).1 (natGrid_mem hηmin_le2 hh_pos.le k.val).2
      hη_inv hC_R hC_O hsmall_2 hstep_2 (fun j ↦ hZ2_ldi j k)
  have hZ2_edge : ∀ a b : Fin N,
      let z : ℂ := ⟨16, 2⟩
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
        14 * ((N : ℝ) ^ (2 * ζ) * ψ 2) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO 2) := by
    have hK2 : natGrid 16 E_top h K₂ = 16 := by
      dsimp only [natGrid]
      refine max_eq_left ?_
      have hceil := Nat.le_ceil ((E_top - 16) / h)
      have := (div_le_iff₀ hh_pos).mp hceil; linarith
    have h1 := hZ2_grid ⟨0, Nat.zero_lt_succ Kη⟩ ⟨K₂, Nat.lt_succ_self K₂⟩
    simpa only [hK2, natGrid_zero hηmin_le2] using h1
  have hZ1_grid := grid_bootstrap_zone1 E hN2 hg_supp hg_row hB_op hc3N hN_dob hζ
    hηmin_pos hηmin_le2 hη_inv hC_R hC_O hB_bound hsmall_1 hZ2_edge hZ1_ldi
  have hψ_anti : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → y₁ ≤ y₂ → ψ y₂ ≤ ψ y₁ := fun hy₁ hle ↦
    add_le_add (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hNpos.le))) le_rfl
  have hψO_anti : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → y₁ ≤ y₂ → ψO y₂ ≤ ψO y₁ := fun hy₁ hle ↦
    add_le_add (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hNpos.le))) le_rfl
  have hB_anti : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → y₁ ≤ y₂ → B y₂ ≤ B y₁ := fun hy₁ hle ↦
    mul_le_mul_of_nonneg_left (hψ_anti hy₁ hle) (by positivity)
  have htrace_of_entry : ∀ {z : ℂ} {R : ℝ}, 0 < z.im →
      (∀ a b : Fin N, ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ R) →
      ‖(N : ℂ)⁻¹ * (E.res g z).trace - resolventTransform (semicircleReal 0 1) z‖ ≤
        R + ((C_B + 28) + 2 * (2 * C_B + 756)) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
    intro z R hz hent
    have h1 : ‖(N : ℂ)⁻¹ * (E.res g z).trace -
        (N : ℂ)⁻¹ * (blockResolvent (E.blockTotal g) z).trace‖ ≤ R := by
      have hrew : (N : ℂ)⁻¹ * (E.res g z).trace -
          (N : ℂ)⁻¹ * (blockResolvent (E.blockTotal g) z).trace =
          (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent (E.blockTotal g) z i i) := by
        simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_sub_distrib, mul_sub]
      rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (E.res g z i i - blockResolvent (E.blockTotal g) z i i)‖
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, R := mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hent i i)) (by positivity)
        _ = R := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
    let _ : Nonempty (Fin N) := ⟨⟨0, E.hN⟩⟩
    have hMtr : ‖(N : ℂ)⁻¹ * (blockResolvent (E.blockTotal g) z).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤
        ((C_B + 28) + 2 * (2 * C_B + 756)) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
      have hB_le4 : ‖E.blockTotal g‖ ≤ 1 / 4 := hB_le8.trans (by norm_num)
      have h2 := norm_avg_trace_blockResolvent_sub_le (E.isHermitian_blockTotal g) hB_le4 hz
      have h3 := sum_norm_blockTotal_diag_le hg_supp
      have h4 := sum_norm_blockTotal_sq_le hg_supp
      simp only [Fintype.card_fin] at h2
      rw [div_eq_inv_mul] at h3 h4
      have h4' : 2 * (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ‖E.blockTotal g i j‖ ^ 2 ≤
          2 * ((2 * C_B + 756) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 (by norm_num)
      have hsum : (C_B + 28) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
          2 * ((2 * C_B + 756) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24)) =
          ((C_B + 28) + 2 * (2 * C_B + 756)) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by ring
      linarith only [h2, h3, h4', hsum]
    have htri := norm_add_le
      ((N : ℂ)⁻¹ * (E.res g z).trace - (N : ℂ)⁻¹ * (blockResolvent (E.blockTotal g) z).trace)
      ((N : ℂ)⁻¹ * (blockResolvent (E.blockTotal g) z).trace -
        resolventTransform (semicircleReal 0 1) z)
    rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, hMtr]
  intro z hz_re hz_im1 hz_im2
  have hz_pos : 0 < z.im := hηmin_pos.trans_le hz_im1
  have hdom := hfinal_dom z.im hz_im1 hz_im2
  have hC_B := E.hC_B
  by_cases hZ3 : E_top ≤ z.re
  · obtain ⟨h1, h2⟩ := zone3_deterministic E hB_le8 hH_op hZ3 hz_pos
    have hpos_rest : 0 ≤ 48 * Real.sqrt (B z.im) +
        2 * (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ z.im) +
        16 * ((N : ℝ) ^ (2 * ζ) * ψO z.im) + 6 * (N : ℝ) ^ (-3 : ℤ) := by positivity
    have hpos_tr : 0 ≤ ((C_B + 28) + 2 * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by positivity
    exact ⟨fun a b ↦ (h1 a b).trans (by norm_num),
      fun a b ↦ (h2 a b).trans (by linarith only [hdom, hpos_rest, hpos_tr]),
      (htrace_of_entry hz_pos h2).trans (by linarith only [hdom, hpos_rest])⟩
  · push Not at hZ3
    obtain ⟨k, hk_le, hk_dist⟩ := exists_natGrid_close hh_pos hz_im1 hz_im2
    have him_k := natGrid_mem hηmin_le2 hh_pos.le k
    have hη_ratio : z.im ≤ 2 * natGrid ηmin 2 h k := by
      have h1 : z.im - natGrid ηmin 2 h k ≤ h := (le_abs_self _).trans hk_dist
      have h2 : h ≤ ηmin / 4 := hh_le_η
      linarith only [h1, h2, him_k.1, hηmin_pos]
    have hinv_cmp : 1 / Real.sqrt (N * natGrid ηmin 2 h k) ≤ 2 * (1 / Real.sqrt (N * z.im)) := by
      have hsq : Real.sqrt (N * z.im) ≤ 2 * Real.sqrt (N * natGrid ηmin 2 h k) := by
        have h4 : (2 : ℝ) * Real.sqrt (N * natGrid ηmin 2 h k) =
            Real.sqrt (4 * (N * natGrid ηmin 2 h k)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h4]
        refine Real.sqrt_le_sqrt ?_
        have h1 := mul_le_mul_of_nonneg_left hη_ratio hNpos.le
        have h2 : 0 ≤ (N : ℝ) * natGrid ηmin 2 h k :=
          mul_nonneg hNpos.le (hηmin_pos.trans_le him_k.1).le
        linarith only [h1, h2]
      have ha : 0 < Real.sqrt (N * natGrid ηmin 2 h k) := by
        have : 0 < natGrid ηmin 2 h k := hηmin_pos.trans_le him_k.1; positivity
      have hb : 0 < Real.sqrt (N * z.im) := by positivity
      have hdiv : 1 / Real.sqrt (N * natGrid ηmin 2 h k) * Real.sqrt (N * z.im) ≤ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ ha]; linarith only [hsq]
      rw [mul_one_div]; exact (le_div_iff₀ hb).mpr hdiv
    have hψ_cmp : ψ (natGrid ηmin 2 h k) ≤ 2 * ψ z.im := by
      dsimp only [ψ]
      linarith only [hinv_cmp, Real.rpow_nonneg hNpos.le (-stage2DiagExp ε)]
    have hψO_cmp : ψO (natGrid ηmin 2 h k) ≤ 2 * ψO z.im := by
      dsimp only [ψO]
      linarith only [hinv_cmp, Real.rpow_nonneg hNpos.le (-stage2OffExp ε)]
    by_cases hZ2 : 16 ≤ z.re
    · obtain ⟨j, hj_le, hj_dist⟩ := exists_natGrid_close hh_pos hZ2 hZ3.le
      set zg : ℂ := ⟨natGrid 16 E_top h j, natGrid ηmin 2 h k⟩
      have hdist : ‖z - zg‖ ≤ 2 * h := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (z - zg)
        simp only [sub_re, sub_im, zg] at h1; linarith only [h1, hj_dist, hk_dist]
      have hgrid := hZ2_grid ⟨k, Nat.lt_succ_of_le hk_le⟩ ⟨j, Nat.lt_succ_of_le hj_le⟩
      have hzg_re : 16 ≤ zg.re := (natGrid_mem hE_top_ge hh_pos.le j).1
      have hzg_pos : 0 < zg.re := by linarith only [hzg_re]
      have hre_le : z.re ≤ zg.re + h := by
        have := (le_abs_self (z.re - zg.re)).trans hj_dist; linarith only [this]
      have hclose_z (a b : Fin N) :
          z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50 := by
        have hdiff := lip_res_sub_blockResolvent E g hηmin_pos hη_inv hz_im1 him_k.1 hdist a b
        have htri := norm_add_le
          ((E.res g z a b - blockResolvent (E.blockTotal g) z a b) -
            (E.res g zg a b - blockResolvent (E.blockTotal g) zg a b))
          (E.res g zg a b - blockResolvent (E.blockTotal g) zg a b)
        rw [sub_add_cancel] at htri
        have hzg_norm : ‖E.res g zg a b - blockResolvent (E.blockTotal g) zg a b‖ ≤
            (1 / 100) / zg.re := by
          rw [le_div_iff₀ hzg_pos, mul_comm]
          have hmono1 : (N : ℝ) ^ (2 * ζ) * ψ zg.im ≤ (N : ℝ) ^ (2 * ζ) * ψ ηmin :=
            mul_le_mul_of_nonneg_left (hψ_anti hηmin_pos him_k.1) (by positivity)
          have hmono2 : (N : ℝ) ^ (2 * ζ) * ψO zg.im ≤ (N : ℝ) ^ (2 * ζ) * ψO ηmin :=
            mul_le_mul_of_nonneg_left (hψO_anti hηmin_pos him_k.1) (by positivity)
          linarith only [hgrid a b, hmono1, hmono2, hsmall_2]
        have hz_ratio : z.re / zg.re ≤ 1 + 1 / 16 := by
          rw [div_le_iff₀ hzg_pos]
          have h1 : h ≤ 1 := by linarith only [hh_le_η, hηmin_le2]
          nlinarith only [hre_le, h1, hzg_re]
        have hpart1 : z.re * ‖E.res g zg a b - blockResolvent (E.blockTotal g) zg a b‖ ≤
            (1 + 1 / 16) * (1 / 100) := by
          calc z.re * ‖E.res g zg a b - blockResolvent (E.blockTotal g) zg a b‖
              ≤ z.re * ((1 / 100) / zg.re) := mul_le_mul_of_nonneg_left hzg_norm (by linarith)
            _ = (z.re / zg.re) * (1 / 100) := by ring
            _ ≤ (1 + 1 / 16) * (1 / 100) := by linarith only [hz_ratio]
        have hpart2 : z.re * (6 * (N : ℝ) ^ (-3 : ℤ)) ≤ 1 / 200 :=
          (mul_le_mul_of_nonneg_right hZ3.le (by positivity)).trans hstep_2
        have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hdiff le_rfl))
          (by linarith : (0 : ℝ) ≤ z.re)
        have h1 : z.re * (6 * (N : ℝ) ^ (-3 : ℤ) +
            ‖E.res g zg a b - blockResolvent (E.blockTotal g) zg a b‖) =
            z.re * (6 * (N : ℝ) ^ (-3 : ℤ)) +
            z.re * ‖E.res g zg a b - blockResolvent (E.blockTotal g) zg a b‖ := by ring
        linarith only [hmul, h1, hpart1, hpart2]
      have hent (a b : Fin N) :
          ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
            2 * ((N : ℝ) ^ (2 * ζ) * ψ z.im) + 3 * ((N : ℝ) ^ (2 * ζ) * ψO z.im) +
              6 * (N : ℝ) ^ (-3 : ℤ) := by
        have hdiff := lip_res_sub_blockResolvent E g hηmin_pos hη_inv hz_im1 him_k.1 hdist a b
        have htri := norm_add_le
          ((E.res g z a b - blockResolvent (E.blockTotal g) z a b) -
            (E.res g zg a b - blockResolvent (E.blockTotal g) zg a b))
          (E.res g zg a b - blockResolvent (E.blockTotal g) zg a b)
        rw [sub_add_cancel] at htri
        have hzg1 : 16 * ‖E.res g zg a b - blockResolvent (E.blockTotal g) zg a b‖ ≤
            14 * ((N : ℝ) ^ (2 * ζ) * ψ zg.im) + 24 * ((N : ℝ) ^ (2 * ζ) * ψO zg.im) :=
          (mul_le_mul_of_nonneg_right hzg_re (norm_nonneg _)).trans (hgrid a b)
        have hψ2 := mul_le_mul_of_nonneg_left hψ_cmp
          (show (0 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) by positivity)
        have hψO2 := mul_le_mul_of_nonneg_left hψO_cmp
          (show (0 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) by positivity)
        have hnn1 : (0 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) * ψ z.im := by positivity
        have hnn2 : (0 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) * ψO z.im := by positivity
        linarith only [htri, hdiff, hzg1, hψ2, hψO2, hnn1, hnn2]
      have hpos1 : (0 : ℝ) ≤ 48 * Real.sqrt (B z.im) := by positivity
      have hpos2 : 2 * ((N : ℝ) ^ (2 * ζ) * ψ z.im) ≤
          2 * (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ z.im) :=
        mul_le_mul_of_nonneg_right
          (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 768) hc₀_pos.le]) (by positivity)
      have hpos3 : (0 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) * ψO z.im := by positivity
      have hpos4 : (0 : ℝ) ≤ (N : ℝ) ^ (-(5 : ℝ) / 6) := by positivity
      have hpos5 : (0 : ℝ) ≤ ((C_B + 28) + 2 * (2 * C_B + 756)) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by positivity
      exact ⟨hclose_z,
        fun a b ↦ (hent a b).trans (by linarith only [hdom, hpos1, hpos2, hpos3, hpos4, hpos5]),
        (htrace_of_entry hz_pos hent).trans (by linarith only [hdom, hpos1, hpos2, hpos3, hpos4])⟩
    · push Not at hZ2
      obtain ⟨j, hj_le, hj_dist⟩ := exists_natGrid_close hh_pos hz_re hZ2.le
      set zg : ℂ := ⟨natGrid (3 / 2) 16 h j, natGrid ηmin 2 h k⟩
      have hdist : ‖z - zg‖ ≤ 2 * h := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (z - zg)
        simp only [sub_re, sub_im, zg] at h1; linarith only [h1, hj_dist, hk_dist]
      have hgrid_b := hZ1_grid ⟨j, Nat.lt_succ_of_le hj_le⟩ ⟨k, Nat.lt_succ_of_le hk_le⟩
      have hB_cmp : Real.sqrt (B zg.im) ≤ 2 * Real.sqrt (B z.im) := by
        have h1 : B zg.im ≤ 4 * B z.im := by
          have := mul_le_mul_of_nonneg_left hψ_cmp (show (0 : ℝ) ≤ (N : ℝ) ^ (3 * ζ) by positivity)
          have hnn : (0 : ℝ) ≤ (N : ℝ) ^ (3 * ζ) * ψ z.im := by positivity
          dsimp only [B]; linarith only [this, hnn]
        refine (Real.sqrt_le_sqrt h1).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hψ2 := mul_le_mul_of_nonneg_left hψ_cmp (show (0 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) by positivity)
      have hψO2 := mul_le_mul_of_nonneg_left hψO_cmp
        (show (0 : ℝ) ≤ (N : ℝ) ^ (2 * ζ) by positivity)
      have hzg_ent (a b : Fin N) :
          ‖E.res g zg a b - blockResolvent (E.blockTotal g) zg a b‖ ≤
            24 * Real.sqrt (B zg.im) + (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ zg.im) +
              8 * ((N : ℝ) ^ (2 * ζ) * ψO zg.im) := by
        linarith only [hgrid_b.1, hgrid_b.2 a b]
      have hent (a b : Fin N) :
          ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤
            48 * Real.sqrt (B z.im) + 2 * (768 / c₀ + 24) * ((N : ℝ) ^ (2 * ζ) * ψ z.im) +
              16 * ((N : ℝ) ^ (2 * ζ) * ψO z.im) + 6 * (N : ℝ) ^ (-3 : ℤ) := by
        have hdiff := lip_res_sub_blockResolvent E g hηmin_pos hη_inv hz_im1 him_k.1 hdist a b
        have htri := norm_add_le
          ((E.res g z a b - blockResolvent (E.blockTotal g) z a b) -
            (E.res g zg a b - blockResolvent (E.blockTotal g) zg a b))
          (E.res g zg a b - blockResolvent (E.blockTotal g) zg a b)
        rw [sub_add_cancel] at htri
        have hm2 := mul_le_mul_of_nonneg_left hψ2 (show (0 : ℝ) ≤ 768 / c₀ + 24 by positivity)
        linarith only [htri, hdiff, hzg_ent a b, hB_cmp, hm2, hψO2]
      have hclose_z (a b : Fin N) :
          z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50 := by
        have hdiff := lip_res_sub_blockResolvent E g hηmin_pos hη_inv hz_im1 him_k.1 hdist a b
        have htri := norm_add_le
          ((E.res g z a b - blockResolvent (E.blockTotal g) z a b) -
            (E.res g zg a b - blockResolvent (E.blockTotal g) zg a b))
          (E.res g zg a b - blockResolvent (E.blockTotal g) zg a b)
        rw [sub_add_cancel] at htri
        have hmono1 : Real.sqrt (B zg.im) ≤ Real.sqrt (B ηmin) :=
          Real.sqrt_le_sqrt (hB_anti hηmin_pos him_k.1)
        have hmono2 : (N : ℝ) ^ (2 * ζ) * ψ zg.im ≤ (N : ℝ) ^ (2 * ζ) * ψ ηmin :=
          mul_le_mul_of_nonneg_left (hψ_anti hηmin_pos him_k.1) (by positivity)
        have hmono3 : (N : ℝ) ^ (2 * ζ) * ψO zg.im ≤ (N : ℝ) ^ (2 * ζ) * ψO ηmin :=
          mul_le_mul_of_nonneg_left (hψO_anti hηmin_pos him_k.1) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hmono2 (show (0 : ℝ) ≤ 768 / c₀ + 24 by positivity)
        have h1 : ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 800 := by
          have h3 := (hsmall_1.2.2.1).trans (min_le_right _ _)
          linarith only [htri, hdiff, hzg_ent a b, hmono1, hm2, hmono3, h3]
        have hmul := mul_le_mul hZ2.le h1 (norm_nonneg _) (by norm_num)
        linarith only [hmul]
      have hpos1 : (0 : ℝ) ≤ (N : ℝ) ^ (-(5 : ℝ) / 6) := by positivity
      have hpos2 : (0 : ℝ) ≤ ((C_B + 28) + 2 * (2 * C_B + 756)) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by positivity
      exact ⟨hclose_z,
        fun a b ↦ (hent a b).trans (by linarith only [hdom, hpos1, hpos2]),
        (htrace_of_entry hz_pos hent).trans (by linarith only [hdom, hpos1])⟩

end

end ProbabilityTheory
