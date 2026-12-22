module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStrongGrid

/-!
# Strong Edge Local Law — Iterative 2D-Grid Bootstrap

This file executes the finite-step strong-local-law bootstrap on the 2D grid
`[3 / 2, 4] × [N ^ (-1 + γ), 2]` with spacing `h = N ^ (-6)`:
- `strong_grid_iter_step`: one iteration reducing the entrywise error exponent from `β`
  to `β / 2 + 5 * ζ` (and simultaneously obtaining the sharp `vbar` bounds at `σ = N ^ (β / 2) Ψ`)
  by combining `prob_strongPointLdi_at_grid_le`, `strong_schur_bounds`,
  `prob_fluctuation_averaging_gt_le`, `strong_dobrushin_step`, and `strong_vertical_bootstrap`.
- `strong_grid_iter_K`: `K`-step induction starting from `weak_edge_local_law` (`K = 0`, `β = 1/3`).
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open PaperLib.Probability.RandomMatrixUniversality
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- Bound on the 2D grid cardinality `(KE + 1) * (Kη + 1) ≤ 20 * N ^ 12`. -/
private theorem strong_grid_card_le {N : ℕ} (hN16 : 16 ≤ N) {ηmin : ℝ} (hηmin_pos : 0 < ηmin) :
    let h : ℝ := (N : ℝ) ^ (-6 : ℤ)
    ((Nat.ceil ((4 - 3 / 2 : ℝ) / h) + 1 : ℕ) : ℝ) *
      ((Nat.ceil ((2 - ηmin) / h) + 1 : ℕ) : ℝ) ≤ 20 * (N : ℝ) ^ 12 := by
  intro h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN16r : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hinv_h : 1 / h = (N : ℝ) ^ 6 := by
    dsimp only [h]; rw [one_div, _root_.zpow_neg, inv_inv]; norm_cast
  have hN6_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ 6 := by
    have h5 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ hN1
    have hpow : (N : ℝ) ^ 6 = (N : ℝ) * (N : ℝ) ^ 5 := by ring
    nlinarith only [hN16r, h5, hpow]
  have hKE : ((Nat.ceil ((4 - 3 / 2 : ℝ) / h) + 1 : ℕ) : ℝ) ≤ 5 * (N : ℝ) ^ 6 := by
    have hc : (Nat.ceil ((4 - 3 / 2 : ℝ) / h) : ℝ) ≤ (4 - 3 / 2 : ℝ) / h + 1 :=
      (Nat.ceil_lt_add_one (a := (4 - 3 / 2 : ℝ) / h) (div_nonneg (by norm_num) hh_pos.le)).le
    have h1 : (4 - 3 / 2 : ℝ) / h ≤ (5 / 2) * (N : ℝ) ^ 6 := by
      rw [div_eq_mul_inv, ← one_div, hinv_h]; linarith
    push_cast; linarith only [hc, h1, hN6_ge2]
  have hKη : ((Nat.ceil ((2 - ηmin) / h) + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ 6 := by
    by_cases h2 : 2 - ηmin ≤ 0
    · have h0 : Nat.ceil ((2 - ηmin) / h) = 0 :=
        Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg h2 hh_pos.le)
      rw [h0]; push_cast; linarith only [hN6_ge2]
    · push Not at h2
      have hc : (Nat.ceil ((2 - ηmin) / h) : ℝ) ≤ (2 - ηmin) / h + 1 :=
        (Nat.ceil_lt_add_one (a := (2 - ηmin) / h) (div_nonneg h2.le hh_pos.le)).le
      have h1 : (2 - ηmin) / h ≤ 2 * (N : ℝ) ^ 6 := by
        rw [div_eq_mul_inv, ← one_div, hinv_h]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      push_cast; linarith only [hc, h1, hN6_ge2]
  calc _ ≤ (5 * (N : ℝ) ^ 6) * (4 * (N : ℝ) ^ 6) :=
        mul_le_mul hKE hKη (by positivity) (by positivity)
    _ = 20 * (N : ℝ) ^ 12 := by ring

/-- Single-grid-point fluctuation-averaging tail bound inside `strong_grid_iter_step`. -/
private theorem strong_step_fluctAvg_pt_prob {N p : ℕ}
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ ζ β D_out D_in : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hN100 : 100 ≤ N) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hζ : 0 < ζ) (hζ_ρ : ζ ≤ min (γ / 8) (1 / 12) / 20) (hζ_δ : ζ ≤ stage2Delta ε / 20)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 3) (hp1 : 1 ≤ p) (hp_exp : D_out + 20 ≤ (p : ℝ) * ζ)
    (hD_in_eq : D_in = D_out + 80 * (p : ℝ) ^ 2 + 25 * (p : ℝ) + 20)
    (hB_le8 : ‖E.B‖ ≤ 1 / 8)
    (hN_CB : C_B + C_M ≤ (N : ℝ))
    (hN_CU : 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M ≤ (N : ℝ))
    (hN_p1 : 600 * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) ≤ (N : ℝ))
    (hN_p2 : ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ)) ≤ (N : ℝ))
    (hN_B : strongBConst c₁ c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ (3 * ζ))
    (hN_20 : 20 ≤ (N : ℝ) ^ ζ)
    (hN_R : 595 + (12288 / min c₁ (1 / 2) + 24) * strongRConst c₂ c₃ C_B C_M C_v ≤
      (N : ℝ) ^ (2 * ζ))
    (hN_O : 8 * (1 + 13 * Real.sqrt C_M) ≤ (N : ℝ) ^ ζ)
    (hN_R1 : strongRConst c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ ζ)
    (hN_ρ : 720 * (N : ℝ) ^ (-min (γ / 8) (1 / 12)) ≤ 1)
    (hN_small : ((2 * (p : ℝ)) + 1) ^ 2 * (16384 * (N : ℝ) ^ (-min (γ / 8) (1 / 12))) ≤ 1 / 300)
    (hN_b2 : 180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε) ≤ 1)
    (hCgood_le : (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
      ((1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M) ^ (2 * p)) * ((240 : ℝ) ^ (2 * p)) *
      (2 ^ (2 * p)) *
      ((1280 * (2 * (p : ℝ) + 1) * max 1 (max (2 * C_v) (4 * C_4))) ^ (8 * p + 1))) ≤
      (N : ℝ) ^ (5 : ℝ))
    {z : ℂ} (hre1 : 3 / 2 ≤ z.re) (hre2 : z.re ≤ 4)
    (him1 : (N : ℝ) ^ (-1 + γ) ≤ z.im) (him2 : z.im ≤ 2)
    {Ω' : Set (Fin N × Fin N → ℝ)} (hΩ'_m : MeasurableSet Ω')
    (hΩ'_prob : (Measure.pi E.ν).real Ω'ᶜ ≤ 2 * (N : ℝ) ^ (-D_in))
    (hΩ'_supp : ∀ g ∈ Ω', g ∈ supportEvent E)
    (hΩ'_close : ∀ g ∈ Ω', ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ 1 / 50)
    (hΩ'_Q0 : ∀ g ∈ Ω', ∀ i : Fin N, i ∉ blockVerts E.T →
      let σ : ℝ := min ((N : ℝ) ^ (-2 * min (γ / 8) (1 / 12)))
        ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
      let τ : ℝ := (N : ℝ) ^ ζ * σ
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤
        2 * (N : ℝ) ^ (-stage2DiagExp ε) + τ + τ + 2 * τ)
    (hΩ'_off : ∀ g ∈ Ω', ∀ a b : Fin N, ¬ twoStepAdj E.T a b →
      let Λ : ℝ := min ((N : ℝ) ^ (-min (γ / 8) (1 / 12))) ((N : ℝ) ^ β * edgeControl N ε z)
      let I_G : ℝ := 90 * (resolventTransform (semicircleReal 0 1) z).im + 2 * Λ +
        (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)
      let σ : ℝ := min ((N : ℝ) ^ (-2 * min (γ / 8) (1 / 12)))
        ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
      let τ : ℝ := (N : ℝ) ^ ζ * σ
      ‖E.res g z a b‖ ≤
        (12 / z.re) * (τ + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) +
        (16 / z.re ^ 2) * ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖) :
    let σ : ℝ := min ((N : ℝ) ^ (-2 * min (γ / 8) (1 / 12)))
      ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
    (Measure.pi E.ν).real {g | (N : ℝ) ^ (5 * ζ) * σ ^ 2 <
        ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
          rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖} ≤
      (N : ℝ) ^ (-(D_out + 15)) + 2 * (N : ℝ) ^ (-(D_out + 20)) := by
  intro σ
  let _ := E.hν_prob
  have hN16 : 16 ≤ N := by omega
  have hN20 : 20 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set ρ₀ : ℝ := min (γ / 8) (1 / 12)
  have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (by norm_num)
  have hz_pos : 0 < z.im := (by positivity : (0 : ℝ) < (N : ℝ) ^ (-1 + γ)).trans_le him1
  set Λ : ℝ := min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ β * edgeControl N ε z)
  set I_G : ℝ := 90 * (resolventTransform (semicircleReal 0 1) z).im + 2 * Λ +
    (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)
  set τ : ℝ := (N : ℝ) ^ ζ * σ
  set Φ : ℝ := (N : ℝ) ^ (2 * ζ) * σ
  set t : ℝ := (N : ℝ) ^ (5 * ζ) * σ ^ 2
  have hsc := strong_point_scale_bounds E hN16 hγ hγ1 rfl hβ0 hβ1 hζ hζ_ρ hζ_δ
    hN_B hN_20 hN_R hN_O hN_R1 hN_ρ hre1 hre2 him1 him2
  rcases hsc with ⟨⟨hσ_pos, hσ_diag, hσ_Nη, hσ_rtN, _⟩, _, ⟨_, hεF_bd, _, hεO_bd⟩, _⟩
  have hΦ_pos : 0 < Φ := by dsimp only [Φ]; positivity
  have hΦ_le_ρ : Φ ≤ (N : ℝ) ^ (-ρ₀) := by
    dsimp only [Φ]
    calc (N : ℝ) ^ (2 * ζ) * σ ≤ (N : ℝ) ^ (2 * ζ) * (N : ℝ) ^ (-2 * ρ₀) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = (N : ℝ) ^ (2 * ζ - 2 * ρ₀) := by rw [← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-ρ₀) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hΦ_le1 : Φ ≤ 1 := hΦ_le_ρ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
  have hNζ_ge1 : 1 ≤ (N : ℝ) ^ (2 * ζ) := Real.one_le_rpow hN1 (by linarith)
  have hN_le_Φ : 1 / ((N : ℝ) * z.im) ≤ Φ :=
    hσ_Nη.trans (le_mul_of_one_le_left hσ_pos.le hNζ_ge1)
  have hsmall : ((2 * (p : ℝ)) + 1) ^ 2 *
      (4096 * (Φ + 3 * (N : ℝ) ^ (-stage2OffExp ε))) ≤ 1 / 300 := by
    have hδ₂_pos : 0 < stage2Delta ε := by
      rw [stage2Delta_def]; have := lt_min E.hε zero_lt_one; positivity
    have hoff_le : (N : ℝ) ^ (-stage2OffExp ε) ≤ (N : ℝ) ^ (-ρ₀) :=
      Real.rpow_le_rpow_of_exponent_le hN1
        (by rw [stage2OffExp_def]; linarith [min_le_right (γ / 8) (1 / 12)])
    calc _ ≤ ((2 * (p : ℝ)) + 1) ^ 2 * (4096 * (4 * (N : ℝ) ^ (-ρ₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
            (by positivity)
      _ = ((2 * (p : ℝ)) + 1) ^ 2 * (16384 * (N : ℝ) ^ (-ρ₀)) := by ring
      _ ≤ 1 / 300 := hN_small
  have hb2 : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ := by
    have hrew : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 =
        (23040 * (N : ℝ) ^ (-stage2Delta ε)) * (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by
      rw [mul_pow, ← mul_assoc, show (2560 : ℝ) * 3 ^ 2 = 23040 by norm_num,
        ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
        mul_assoc (23040 : ℝ), ← Real.rpow_add hNpos, stage2OffExp_def]
      congr 2; push_cast; ring
    have h23040 : 23040 * (N : ℝ) ^ (-stage2Delta ε) ≤ 1 := by
      have hnn : 0 ≤ (N : ℝ) ^ (-stage2Delta ε) := by positivity
      nlinarith only [hN_b2, hnn]
    rw [hrew]
    calc _ ≤ 1 * (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) :=
          mul_le_mul_of_nonneg_right h23040 (by positivity)
      _ = (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := one_mul _
      _ ≤ Φ := hσ_diag.trans (le_mul_of_one_le_left hσ_pos.le hNζ_ge1)
  have hΩ'_B : ∀ g ∈ Ω', ‖E.blockTotal g‖ ≤ 1 / 8 := fun g hg ↦ by
    rw [blockTotal_eq_B_of_mem_support E (hΩ'_supp g hg)]; exact hB_le8
  have hΩ'_cl : ∀ g ∈ Ω', ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50 := fun g hg a b ↦ by
    rw [blockTotal_eq_B_of_mem_support E (hΩ'_supp g hg)]; exact hΩ'_close g hg a b
  have hΩ'_off' : ∀ g ∈ Ω', ∀ a b : Fin N, a ∉ blockVerts E.T → b ∉ blockVerts E.T → a ≠ b →
      ‖E.res g z a b‖ ≤ (16 / z.re ^ 2) * (Φ + ‖hermOfCoord g a b‖) := fun g hg a b ha hb hab ↦ by
    have hCa : comp E.T a = {a} := comp_eq_singleton_of_notMem_blockVerts ha
    have hCb : comp E.T b = {b} := comp_eq_singleton_of_notMem_blockVerts hb
    have hnot : ¬ twoStepAdj E.T a b := fun h ↦ by
      have hmem : b ∈ comp E.T a := by
        rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hCa, Finset.mem_singleton] at hmem; exact hab hmem.symm
    have hbd := hΩ'_off g hg a b hnot
    rw [hCa, hCb, Finset.sum_singleton, Finset.sum_singleton] at hbd
    have h16_ge1 : (1 : ℝ) ≤ 16 / z.re ^ 2 := by
      rw [one_le_div (by positivity)]; nlinarith only [hre1, hre2]
    have hO_le : (12 / z.re) * (τ + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) ≤ Φ := by
      calc _ ≤ (N : ℝ) ^ ζ * τ := hεO_bd
        _ = Φ := by dsimp only [Φ, τ]; rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
    have hbd' : ‖E.res g z a b‖ ≤
        (12 / z.re) * (τ + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) +
        (16 / z.re ^ 2) * ‖hermOfCoord g a b‖ := hbd
    nlinarith only [hbd', hO_le, h16_ge1, hΦ_pos]
  have hΩ'_Q0' : ∀ g ∈ Ω', ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ Φ := fun g hg i hi ↦ by
    have h1 := hΩ'_Q0 g hg i hi
    calc _ ≤ 6 * τ := h1.trans hεF_bd
      _ ≤ (N : ℝ) ^ ζ * τ :=
          mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [τ]; positivity)
      _ = Φ := by dsimp only [Φ, τ]; rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hfa := prob_fluctuation_averaging_gt_le E hre1 hz_pos him2 hp1 hΦ_pos le_rfl hN_le_Φ
    hΦ_le1 hsmall hb2 hΩ'_m hΩ'_B hΩ'_cl hΩ'_off' hΩ'_Q0' ht_pos
  have hΨ_eq : max Φ (1 / Real.sqrt N) = Φ :=
    max_eq_left (hσ_rtN.trans (le_mul_of_one_le_left hσ_pos.le hNζ_ge1))
  set C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
  set C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  have hgood_term :
      (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) * ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
        (C_U ^ (2 * p)) * ((60 * z.re) ^ (2 * p)) * (2 ^ (2 * p)) *
        ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))) *
        (max Φ (1 / Real.sqrt N)) ^ (4 * p) / t ^ (2 * p) ≤
      (N : ℝ) ^ (-(D_out + 15)) := by
    rw [hΨ_eq]
    have h60 : (60 * z.re) ^ (2 * p) ≤ (240 : ℝ) ^ (2 * p) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hrat : Φ ^ (4 * p) / t ^ (2 * p) = (N : ℝ) ^ (-2 * (p : ℝ) * ζ) := by
      dsimp only [Φ, t]
      have h1 : ((N : ℝ) ^ (2 * ζ) * σ) ^ (4 * p) =
          (N : ℝ) ^ (8 * (p : ℝ) * ζ) * σ ^ (4 * p) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
        congr 2; push_cast; ring
      have h2 : ((N : ℝ) ^ (5 * ζ) * σ ^ 2) ^ (2 * p) =
          (N : ℝ) ^ (10 * (p : ℝ) * ζ) * σ ^ (4 * p) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le, ← pow_mul]
        congr 2; · push_cast; ring
        · ring
      rw [h1, h2, mul_div_mul_right _ _ (pow_ne_zero _ hσ_pos.ne'), ← Real.rpow_sub hNpos]
      congr 1; ring
    have hCU_nn : 0 ≤ C_U := by
      have := E.hC_v; have := E.hC_M; dsimp only [C_U]; positivity
    have hCH_nn : 0 ≤ C_H := le_trans zero_le_one (le_max_left _ _)
    have hC_le : (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
        ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (C_U ^ (2 * p)) * ((60 * z.re) ^ (2 * p)) *
        (2 ^ (2 * p)) * ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))) ≤ (N : ℝ) ^ (5 : ℝ) := by
      refine le_trans ?_ hCgood_le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h60 (by positivity)) (by positivity)) (by positivity)
    rw [mul_div_assoc, hrat]
    calc _ ≤ (N : ℝ) ^ (5 : ℝ) * (N : ℝ) ^ (-2 * (p : ℝ) * ζ) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (N : ℝ) ^ (5 - 2 * (p : ℝ) * ζ) := by rw [← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-(D_out + 15)) :=
          Real.rpow_le_rpow_of_exponent_le hN1
            (by linarith [hp_exp, show (0 : ℝ) ≤ (p : ℝ) * ζ by positivity])
  have hbad_term :
      (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ) *
        ((max 1 z.im⁻¹) ^ (8 * p + 1) *
          (max 1 ((3 * (N : ℝ) + C_B + C_M) + ‖z‖ + (3 * (N : ℝ) + C_B + C_M) ^ 2 / z.im)) ^
            (8 * p + 2)) *
        (max (2 * ((max 1 z.im⁻¹) ^ (8 * p + 1) *
            (max 1 ((3 * (N : ℝ) + C_B + C_M) + ‖z‖ + (3 * (N : ℝ) + C_B + C_M) ^ 2 / z.im)) ^
              (8 * p + 2)))
          (max (C_U * Φ) (2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)))) ^
          (2 * p - 1))) * (Measure.pi E.ν).real Ω'ᶜ / t ^ (2 * p) ≤
      2 * (N : ℝ) ^ (-(D_out + 20)) := by
    have hz_ge_1N : 1 / (N : ℝ) ≤ z.im := by
      rw [one_div, ← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans him1
    have ht_ge : (1 / (2 * (N : ℝ))) ^ 2 ≤ t := by
      have h1 : 1 / (2 * (N : ℝ)) ≤ σ :=
        (one_div_le_one_div_of_le (by positivity) (by nlinarith only [him2, hNpos])).trans hσ_Nη
      have h2 : (1 / (2 * (N : ℝ))) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : 1 ≤ (N : ℝ) ^ (5 * ζ) := Real.one_le_rpow hN1 (by linarith)
      exact h2.trans (le_mul_of_one_le_left (sq_nonneg _) h3)
    have hbf := fluctAvg_bad_factor_le E.hC_B E.hC_M E.hC_v E.hC_4 hp1 hre1 (by linarith)
      hz_ge_1N him2 hΦ_le1 ht_ge hN20 hN_CB hN_CU hN_p1 hN_p2
    rw [mul_div_right_comm]
    calc _ ≤ (N : ℝ) ^ (80 * p ^ 2 + 25 * p) * (2 * (N : ℝ) ^ (-D_in)) :=
          mul_le_mul hbf hΩ'_prob measureReal_nonneg (by positivity)
      _ = 2 * (N : ℝ) ^ (-(D_out + 20)) := by
          have hpow_eq : ((N : ℝ) ^ (80 * p ^ 2 + 25 * p)) =
              (N : ℝ) ^ ((80 * (p : ℝ) ^ 2 + 25 * (p : ℝ))) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
          rw [mul_left_comm, hpow_eq, ← Real.rpow_add hNpos, hD_in_eq]; congr 2; ring
  exact hfa.trans (by rw [add_div]; exact add_le_add hgood_term hbad_term)

/-- Internal shorthand for the single-point output of one strong-local-law bootstrap step. -/
private def StrongStepOut {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (γ ζ β : ℝ) (g : Fin N × Fin N → ℝ)
    (z : ℂ) : Prop :=
  let Λ_out : ℝ := min ((N : ℝ) ^ (-min (γ / 8) (1 / 12)))
    ((N : ℝ) ^ (β / 2 + 5 * ζ) * edgeControl N ε z)
  let σ : ℝ := min ((N : ℝ) ^ (-2 * min (γ / 8) (1 / 12)))
    ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
  let vbar : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent E.B z i i)
  (∀ a b : Fin N, twoStepAdj E.T a b → ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ Λ_out) ∧
  (∀ a b : Fin N, ¬ twoStepAdj E.T a b →
    ‖E.res g z a b‖ ≤ Λ_out + (16 / z.re ^ 2) *
      ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖) ∧
  ‖vbar‖ ≤ 35 * (N : ℝ) ^ (3 * ζ) * σ ∧
  ‖vbar‖ ≤ 1050 * (N : ℝ) ^ (6 * ζ) * σ ^ 2 / ‖semicircleStabilityDenom 0 1 z‖

/-- Deterministic single-column vertical bootstrap inside `strong_grid_iter_step`. -/
private theorem strong_step_column_boot {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ ζ β : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) (g : Fin N × Fin N → ℝ)
    (hN100 : 100 ≤ N) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hζ : 0 < ζ) (hζ_ρ : ζ ≤ min (γ / 8) (1 / 12) / 20) (hζ_δ : ζ ≤ stage2Delta ε / 20)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 3) (hηmin_le2 : (N : ℝ) ^ (-1 + γ) ≤ 2)
    (hB_op : ‖E.B‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hc3N : c₃ / (N : ℝ) ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * (N : ℝ))
    (hN_B : strongBConst c₁ c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ (3 * ζ))
    (hN_20 : 20 ≤ (N : ℝ) ^ ζ)
    (hN_R : 595 + (12288 / min c₁ (1 / 2) + 24) * strongRConst c₂ c₃ C_B C_M C_v ≤
      (N : ℝ) ^ (2 * ζ))
    (hN_O : 8 * (1 + 13 * Real.sqrt C_M) ≤ (N : ℝ) ^ ζ)
    (hN_R1 : strongRConst c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ ζ)
    (hN_ρ : 720 * (N : ℝ) ^ (-min (γ / 8) (1 / 12)) ≤ 1)
    (hN_sq_b : 180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε) ≤ 1)
    (hg_supp : g ∈ supportEvent E)
    {E_re : ℝ} (hre1 : 3 / 2 ≤ E_re) (hre2 : E_re ≤ 4)
    (hcol_in : ∀ k' : Fin (Nat.ceil ((2 - (N : ℝ) ^ (-1 + γ)) / (N : ℝ) ^ (-6 : ℤ)) + 1),
      let z : ℂ := ⟨E_re, natGrid ((N : ℝ) ^ (-1 + γ)) 2 ((N : ℝ) ^ (-6 : ℤ)) k'.val⟩
      let Λ : ℝ := min ((N : ℝ) ^ (-min (γ / 8) (1 / 12))) ((N : ℝ) ^ β * edgeControl N ε z)
      (∀ a b : Fin N, z.re * ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ 1 / 50) ∧
      (∀ a b : Fin N, ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ min c₁ (1 / 2) / 10000) ∧
      (∀ a b : Fin N, twoStepAdj E.T a b → ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ Λ) ∧
      (∀ a b : Fin N, ¬ twoStepAdj E.T a b →
        ‖E.res g z a b‖ ≤ Λ + (16 / z.re ^ 2) *
          ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖))
    (hcol_ldi : ∀ k' : Fin (Nat.ceil ((2 - (N : ℝ) ^ (-1 + γ)) / (N : ℝ) ^ (-6 : ℤ)) + 1),
      let z : ℂ := ⟨E_re, natGrid ((N : ℝ) ^ (-1 + γ)) 2 ((N : ℝ) ^ (-6 : ℤ)) k'.val⟩
      let Λ : ℝ := min ((N : ℝ) ^ (-min (γ / 8) (1 / 12))) ((N : ℝ) ^ β * edgeControl N ε z)
      let I_G : ℝ := 90 * (resolventTransform (semicircleReal 0 1) z).im + 2 * Λ +
        (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)
      let M_off : ℝ := 3 * (Λ + 192 * (N : ℝ) ^ (-stage2OffExp ε))
      let σ : ℝ := min ((N : ℝ) ^ (-2 * min (γ / 8) (1 / 12)))
        ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
      let τ : ℝ := (N : ℝ) ^ ζ * σ
      g ∈ StrongPointLdi E z I_G (4 / z.re) M_off τ τ τ τ)
    (hcol_fl : ∀ k' : Fin (Nat.ceil ((2 - (N : ℝ) ^ (-1 + γ)) / (N : ℝ) ^ (-6 : ℤ)) + 1),
      let z : ℂ := ⟨E_re, natGrid ((N : ℝ) ^ (-1 + γ)) 2 ((N : ℝ) ^ (-6 : ℤ)) k'.val⟩
      let σ : ℝ := min ((N : ℝ) ^ (-2 * min (γ / 8) (1 / 12)))
        ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
      ‖(N : ℂ)⁻¹ * ∑ i ∈ (blockVerts E.T)ᶜ, rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤
        (N : ℝ) ^ (5 * ζ) * σ ^ 2)
    (k : Fin (Nat.ceil ((2 - (N : ℝ) ^ (-1 + γ)) / (N : ℝ) ^ (-6 : ℤ)) + 1)) :
    StrongStepOut E γ ζ β g
      ⟨E_re, natGrid ((N : ℝ) ^ (-1 + γ)) 2 ((N : ℝ) ^ (-6 : ℤ)) k.val⟩ := by
  have hN16 : 16 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN100r : (100 : ℝ) ≤ N := by exact_mod_cast hN100
  have hc₂ : 0 < c₂ := E.hc₁.trans_le E.hc₁₂
  let c₀ : ℝ := min c₁ (1 / 2)
  let ρ₀ : ℝ := min (γ / 8) (1 / 12)
  let h : ℝ := (N : ℝ) ^ (-6 : ℤ)
  let ηmin : ℝ := (N : ℝ) ^ (-1 + γ)
  let Kη : ℕ := Nat.ceil ((2 - ηmin) / h)
  have hh_nn : 0 ≤ h := by dsimp only [h]; positivity
  have hηmin_pos : 0 < ηmin := by dsimp only [ηmin]; positivity
  have hη_inv : 1 / ηmin ≤ (N : ℝ) := by
    dsimp only [ηmin]; rw [one_div, ← Real.rpow_neg hNpos.le]
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hB_le8 : ‖E.B‖ ≤ 1 / 8 := hB_op.trans (min_le_right _ _)
  let Λin (z : ℂ) : ℝ := min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ β * edgeControl N ε z)
  let IG (z : ℂ) : ℝ := 90 * (resolventTransform (semicircleReal 0 1) z).im + 2 * Λin z +
    (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)
  let Moff (z : ℂ) : ℝ := 3 * (Λin z + 192 * (N : ℝ) ^ (-stage2OffExp ε))
  let σG (z : ℂ) : ℝ := min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
  let τG (z : ℂ) : ℝ := (N : ℝ) ^ ζ * σG z
  let zK (k' : Fin (Kη + 1)) : ℂ := ⟨E_re, natGrid ηmin 2 h k'.val⟩
  have hN_sq : 180 * 432 ^ 2 * (N : ℝ) ^ (-2 * stage2OffExp ε) ≤ (N : ℝ) ^ (-stage2DiagExp ε) := by
    calc 180 * 432 ^ 2 * (N : ℝ) ^ (-2 * stage2OffExp ε)
        = (180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε)) * (N : ℝ) ^ (-stage2DiagExp ε) := by
          rw [mul_assoc (180 * 432 ^ 2), ← Real.rpow_add hNpos, stage2OffExp_def, stage2DiagExp_def]
          congr 2; ring
      _ ≤ 1 * (N : ℝ) ^ (-stage2DiagExp ε) := mul_le_mul_of_nonneg_right hN_sq_b (by positivity)
      _ = (N : ℝ) ^ (-stage2DiagExp ε) := one_mul _
  have hsh (k' : Fin (Kη + 1)) := by
    have him' := natGrid_mem hηmin_le2 hh_nn k'.val
    have hz_pos' : 0 < (zK k').im := hηmin_pos.trans_le him'.1
    have hsc' := strong_point_scale_bounds E hN16 hγ hγ1 rfl hβ0 hβ1 hζ hζ_ρ hζ_δ
      hN_B hN_20 hN_R hN_O hN_R1 hN_ρ (z := zK k') hre1 hre2 him'.1 him'.2
    have hgood' := hcol_in k'
    have hΛ_nn : 0 ≤ Λin (zK k') :=
      le_min (by positivity) (mul_nonneg (by positivity) (edgeControl_pos E.hN ε hz_pos').le)
    have hIG_nn : 0 ≤ IG (zK k') := by
      have := (im_resolventTransform_pos (μ := semicircleReal 0 1)
        (IsProbabilityMeasure.ne_zero _) hz_pos').le
      dsimp only [IG]; positivity
    have hmp := minorOffBdd_of_strong_apriori E hg_supp hB_le8 hre1 hz_pos' him'.2 hΛ_nn
      hsc'.2.1.2.2.2 hN_sq hgood'.1 hgood'.2.2.1 hgood'.2.2.2
    have hIG_eq : 90 * (resolventTransform (semicircleReal 0 1) (zK k')).im +
        2 * Λin (zK k') + (N : ℝ) ^ (-stage2DiagExp ε) = IG (zK k') := by
      dsimp only [IG]; rw [stage2DiagExp_def]; congr 2; ring
    have hdiag_im (l : Fin N) : (E.res g (zK k') l l).im ≤ IG (zK k') := by
      simpa only [hIG_eq] using hmp.1 l
    have hmin_all (i : Fin N) :
        g ∈ MinorOffBdd E (zK k') (comp E.T i) (IG (zK k')) (4 / (zK k').re) (Moff (zK k')) := by
      simpa only [hIG_eq] using hmp.2 i
    exact strong_schur_bounds E hg_supp hB_le8 hre1 hz_pos' him'.2 hgood'.1 hIG_nn
      (mul_nonneg (by positivity) hsc'.1.1.le : 0 ≤ τG (zK k')) hdiag_im hmin_all (hcol_ldi k')
  let Bcol (m' : ℕ) : ℝ := (N : ℝ) ^ (6 * ζ) * (σG ⟨E_re, natGrid ηmin 2 h m'⟩) ^ 2
  have hBcol_pos (m' : ℕ) (hm' : m' ≤ Kη) : 0 < Bcol m' := by
    have him := natGrid_mem hηmin_le2 hh_nn m'
    have hsc := strong_point_scale_bounds E hN16 hγ hγ1 rfl hβ0 hβ1 hζ hζ_ρ hζ_δ
      hN_B hN_20 hN_R hN_O hN_R1 hN_ρ (z := ⟨E_re, natGrid ηmin 2 h m'⟩) hre1 hre2 him.1 him.2
    have := hsc.1.1; dsimp only [Bcol, σG]; positivity
  have hBcol_mono (m' : ℕ) (hm' : m' < Kη) : Bcol m' ≤ Bcol (m' + 1) := by
    have h1 := natGrid_antitone (a := ηmin) (b := 2) hh_nn m'
    have h2 : 0 < natGrid ηmin 2 h (m' + 1) := hηmin_pos.trans_le (natGrid_mem hηmin_le2 hh_nn _).1
    have hΨ_mono := edgeControl_antitone_im N ε (E := E_re) h2 h1
    have hσ_mono : σG ⟨E_re, natGrid ηmin 2 h m'⟩ ≤ σG ⟨E_re, natGrid ηmin 2 h (m' + 1)⟩ :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_left hΨ_mono (by positivity))
    have hσ_nn : 0 ≤ σG ⟨E_re, natGrid ηmin 2 h m'⟩ := le_min (by positivity) (by
      have := (edgeControl_pos E.hN ε (z := ⟨E_re, natGrid ηmin 2 h m'⟩) (h2.trans_le h1)).le
      positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ_nn hσ_mono 2) (by positivity)
  have hstep_small : 6 * (N : ℝ) ^ (-3 : ℤ) ≤ (1 / 4) * Real.sqrt (Bcol 0) := by
    have him0 := natGrid_mem hηmin_le2 hh_nn 0
    have hsc0 := strong_point_scale_bounds E hN16 hγ hγ1 rfl hβ0 hβ1 hζ hζ_ρ hζ_δ
      hN_B hN_20 hN_R hN_O hN_R1 hN_ρ (z := ⟨E_re, natGrid ηmin 2 h 0⟩) hre1 hre2 him0.1 him0.2
    have hrtB : 1 / Real.sqrt N ≤ Real.sqrt (Bcol 0) := by
      dsimp only [Bcol]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hsc0.1.1.le]
      exact hsc0.1.2.2.2.1.trans (le_mul_of_one_le_left hsc0.1.1.le
        (Real.one_le_sqrt.mpr (Real.one_le_rpow hN1 (by linarith))))
    have h1 : 24 * (N : ℝ) ^ (-3 : ℤ) ≤ 1 / Real.sqrt N := by
      rw [show (N : ℝ) ^ (-3 : ℤ) = (N : ℝ) ^ (-3 : ℝ) by norm_cast,
        Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hNpos.le]
      have h24 : 24 * (N : ℝ) ^ (-(5 : ℝ) / 2) ≤ 1 := by
        rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg hNpos.le,
          mul_inv_le_iff₀ (by positivity)]
        have : (24 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        rw [one_mul]; exact this.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      calc 24 * (N : ℝ) ^ (-3 : ℝ)
          = (24 * (N : ℝ) ^ (-(5 : ℝ) / 2)) * (N : ℝ) ^ (-((1 : ℝ) / 2)) := by
            rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 1 * (N : ℝ) ^ (-((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_right h24 (by positivity)
        _ = (N : ℝ) ^ (-((1 : ℝ) / 2)) := one_mul _
    linarith only [hrtB, h1]
  have hinit : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
      (E.res g ⟨E_re, 2⟩ i i - blockResolvent E.B ⟨E_re, 2⟩ i i)‖ ≤ 1 / 20000 := by
    have hz0 : (⟨E_re, 2⟩ : ℂ) = zK ⟨0, Nat.zero_lt_succ Kη⟩ := by
      dsimp only [zK]; rw [natGrid_zero hηmin_le2]
    rw [hz0, norm_mul, norm_inv, Complex.norm_natCast]
    have hc₀_le : c₀ ≤ 1 / 2 := min_le_right _ _
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (E.res g (zK ⟨0, Nat.zero_lt_succ Kη⟩) i i -
            blockResolvent E.B (zK ⟨0, Nat.zero_lt_succ Kη⟩) i i)‖
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (c₀ / 10000) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (hcol_in ⟨0, Nat.zero_lt_succ Kη⟩).2.1 i i)) (by positivity)
      _ = c₀ / 10000 := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
      _ ≤ 1 / 20000 := by linarith
  have hdob (k' : Fin (Kη + 1)) := by
    have him' := natGrid_mem hηmin_le2 hh_nn k'.val
    have hz_pos' : 0 < (zK k').im := hηmin_pos.trans_le him'.1
    have hsc' := strong_point_scale_bounds E hN16 hγ hγ1 rfl hβ0 hβ1 hζ hζ_ρ hζ_δ
      hN_B hN_20 hN_R hN_O hN_R1 hN_ρ (z := zK k') hre1 hre2 him'.1 him'.2
    have hsh' := hsh k'
    have hIG_nn' : 0 ≤ IG (zK k') := by
      have := (im_resolventTransform_pos (μ := semicircleReal 0 1)
        (IsProbabilityMeasure.ne_zero _) hz_pos').le
      have : 0 ≤ Λin (zK k') :=
        le_min (by positivity) (mul_nonneg (by positivity) (edgeControl_pos E.hN ε hz_pos').le)
      dsimp only [IG]; positivity
    have hεdet_nn' : 0 ≤ C_M / N + c₃ / N +
        c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
        12 * c₂ / (N * (zK k').re) + 90 * c₂ * (zK k').re * IG (zK k') / (N * (zK k').im) +
        8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / (zK k').re +
        (C_M / N) * Real.sqrt (IG (zK k') / (N * (zK k').im)) := by
      have := E.hC_B; have := E.hC_M; have := E.hC_v; have := E.hc₃; positivity
    have hεF_nn' : 0 ≤ 2 * (N : ℝ) ^ (-stage2DiagExp ε) + τG (zK k') + τG (zK k') +
        2 * τG (zK k') := by have := hsc'.1.1; dsimp only [τG]; positivity
    have hεR_nn' : 0 ≤ (C_M / N + c₃ / N +
        c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
        12 * c₂ / (N * (zK k').re) + 90 * c₂ * (zK k').re * IG (zK k') / (N * (zK k').im) +
        8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / (zK k').re +
        (C_M / N) * Real.sqrt (IG (zK k') / (N * (zK k').im))) +
        Real.sqrt C_M / N +
        (2 * (N : ℝ) ^ (-stage2DiagExp ε) + τG (zK k') + τG (zK k') + 2 * τG (zK k')) :=
      add_nonneg (add_nonneg hεdet_nn' (by positivity)) hεF_nn'
    exact strong_dobrushin_step E hB_op hc3N hN_dob hre1 (by linarith) hz_pos' him'.2
      hεR_nn' hεdet_nn' hεF_nn' (hcol_in k').2.1 hsh'.1
      (fun i hi ↦ (hsh'.2.1 i hi).1) (fun i hi ↦ (hsh'.2.1 i hi).2) (hcol_fl k')
  have hquad_col (m' : ℕ) (hm' : m' ≤ Kη) :
      let z : ℂ := ⟨E_re, natGrid ηmin 2 h m'⟩
      let vbar : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent E.B z i i)
      ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ ≤ (1 / 100) * ‖vbar‖ ^ 2 + Bcol m' := by
    let k' : Fin (Kη + 1) := ⟨m', Nat.lt_succ_of_le hm'⟩
    have him' := natGrid_mem hηmin_le2 hh_nn k'.val
    have hsc' := strong_point_scale_bounds E hN16 hγ hγ1 rfl hβ0 hβ1 hζ hζ_ρ hζ_δ
      hN_B hN_20 hN_R hN_O hN_R1 hN_ρ (z := zK k') hre1 hre2 him'.1 him'.2
    exact (hdob k').1.trans (add_le_add le_rfl hsc'.2.2.2.1)
  have hboot := strong_vertical_bootstrap E g hηmin_pos hηmin_le2 hη_inv Kη hBcol_pos hBcol_mono
    hstep_small hinit hquad_col k.val (Nat.lt_succ_iff.mp k.isLt)
  have him := natGrid_mem hηmin_le2 hh_nn k.val
  have hsc := strong_point_scale_bounds E hN16 hγ hγ1 rfl hβ0 hβ1 hζ hζ_ρ hζ_δ
    hN_B hN_20 hN_R hN_O hN_R1 hN_ρ (z := zK k) hre1 hre2 him.1 him.2
  have hrtB : Real.sqrt (Bcol k.val) = (N : ℝ) ^ (3 * ζ) * σG (zK k) := by
    dsimp only [Bcol]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hsc.1.1.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hNpos.le]; congr 2; ring
  have hv1 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g (zK k) i i - blockResolvent E.B (zK k) i i)‖ ≤
      35 * (N : ℝ) ^ (3 * ζ) * σG (zK k) := by
    have := hboot.1; rw [hrtB] at this; linarith
  have hv2 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g (zK k) i i - blockResolvent E.B (zK k) i i)‖ ≤
      1050 * (N : ℝ) ^ (6 * ζ) * (σG (zK k)) ^ 2 / ‖semicircleStabilityDenom 0 1 (zK k)‖ := by
    have := hboot.2; dsimp only [Bcol] at this; simpa only [mul_assoc] using this
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_, hv1, hv2⟩
  · have h1 := (hdob k).2 a b hab
    have h2 : 17 * ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
          (E.res g (zK k) i i - blockResolvent E.B (zK k) i i)‖ ≤
        17 * (35 * Real.sqrt ((N : ℝ) ^ (6 * ζ) * (σG (zK k)) ^ 2)) :=
      mul_le_mul_of_nonneg_left hboot.1 (by norm_num)
    exact (h1.trans (add_le_add h2 le_rfl)).trans hsc.2.2.2.2.1
  · exact ((hsh k).2.2 a b hab).trans (add_le_add hsc.2.2.2.2.2 le_rfl)

/-- Fixed-`N` core of `strong_grid_iter_step`. -/
private theorem strong_step_for_fixed_N {N p m r : ℕ}
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ ζ β D_out D_in D_L : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hN100 : 100 ≤ N) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hζ : 0 < ζ) (hζ_ρ : ζ ≤ min (γ / 8) (1 / 12) / 20) (hζ_δ : ζ ≤ stage2Delta ε / 20)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 3) (hηmin_le2 : (N : ℝ) ^ (-1 + γ) ≤ 2)
    (hp1 : 1 ≤ p) (hm1 : 1 ≤ m) (hr1 : 1 ≤ r)
    (hp_exp : D_out + 20 ≤ (p : ℝ) * ζ)
    (hD_in_eq : D_in = D_out + 80 * (p : ℝ) ^ 2 + 25 * (p : ℝ) + 20)
    (hD_L_eq : D_L = D_in + 16)
    (hm_exp : D_L ≤ (m : ℝ) * ζ) (hr_exp : D_L ≤ (2 : ℝ) ^ (r - 1) * ζ)
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * (N : ℝ))
    (hc3N : c₃ / (N : ℝ) ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hB_op : ‖E.B‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hN_CB : C_B + C_M ≤ (N : ℝ))
    (hN_CU : 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M ≤ (N : ℝ))
    (hN_p1 : 600 * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) ≤ (N : ℝ))
    (hN_p2 : ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ)) ≤ (N : ℝ))
    (hN_B : strongBConst c₁ c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ (3 * ζ))
    (hN_20 : 20 ≤ (N : ℝ) ^ ζ)
    (hN_R : 595 + (12288 / min c₁ (1 / 2) + 24) * strongRConst c₂ c₃ C_B C_M C_v ≤
      (N : ℝ) ^ (2 * ζ))
    (hN_O : 8 * (1 + 13 * Real.sqrt C_M) ≤ (N : ℝ) ^ ζ)
    (hN_R1 : strongRConst c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ ζ)
    (hN_ρ : 720 * (N : ℝ) ^ (-min (γ / 8) (1 / 12)) ≤ 1)
    (hN_small : ((2 * (p : ℝ)) + 1) ^ 2 * (16384 * (N : ℝ) ^ (-min (γ / 8) (1 / 12))) ≤ 1 / 300)
    (hN_b2 : 180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε) ≤ 1)
    (hL_c : 8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v) + 1737) ≤ (N : ℝ) ^ (ζ / 2))
    (hM_c : 8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v * C_M) + 39 * Real.sqrt C_M) ≤
      (N : ℝ) ^ (ζ / 2))
    (hQ_c : quadLdiConst r * (26 * C_v + 156 * Real.sqrt (2 * C_v) + 27) ≤ (N : ℝ) ^ (ζ / 2))
    (hD_c : 8 * (m : ℝ) * (6 * Real.sqrt C_4 + 54) ≤ (N : ℝ) ^ (ζ / 2))
    (hCgood_le : (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
      ((1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M) ^ (2 * p)) * ((240 : ℝ) ^ (2 * p)) *
      (2 ^ (2 * p)) *
      ((1280 * (2 * (p : ℝ) + 1) * max 1 (max (2 * C_v) (4 * C_4))) ^ (8 * p + 1))) ≤
      (N : ℝ) ^ (5 : ℝ))
    (Ω_in : Set (Fin N × Fin N → ℝ))
    (hΩin_m : MeasurableSet Ω_in) (hΩin_supp : Ω_in ⊆ supportEvent E)
    (hΩin_prob : (Measure.pi E.ν).real Ω_inᶜ ≤ (N : ℝ) ^ (-D_in))
    (hΩin_good : ∀ g ∈ Ω_in,
      ∀ (j : Fin (Nat.ceil ((4 - 3 / 2 : ℝ) / (N : ℝ) ^ (-6 : ℤ)) + 1))
        (k : Fin (Nat.ceil ((2 - (N : ℝ) ^ (-1 + γ)) / (N : ℝ) ^ (-6 : ℤ)) + 1)),
        let z : ℂ := ⟨natGrid (3 / 2) 4 ((N : ℝ) ^ (-6 : ℤ)) j.val,
          natGrid ((N : ℝ) ^ (-1 + γ)) 2 ((N : ℝ) ^ (-6 : ℤ)) k.val⟩
        let Λ_in : ℝ := min ((N : ℝ) ^ (-min (γ / 8) (1 / 12))) ((N : ℝ) ^ β * edgeControl N ε z)
        (∀ a b : Fin N, z.re * ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ 1 / 50) ∧
        (∀ a b : Fin N, ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ min c₁ (1 / 2) / 10000) ∧
        (∀ a b : Fin N, twoStepAdj E.T a b → ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ Λ_in) ∧
        (∀ a b : Fin N, ¬ twoStepAdj E.T a b →
          ‖E.res g z a b‖ ≤ Λ_in + (16 / z.re ^ 2) *
            ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖)) :
    let h : ℝ := (N : ℝ) ^ (-6 : ℤ)
    let ηmin : ℝ := (N : ℝ) ^ (-1 + γ)
    let KE : ℕ := Nat.ceil ((4 - 3 / 2 : ℝ) / h)
    let Kη : ℕ := Nat.ceil ((2 - ηmin) / h)
    ∃ Ω_out : Set (Fin N × Fin N → ℝ),
      MeasurableSet Ω_out ∧ Ω_out ⊆ Ω_in ∧
      (Measure.pi E.ν).real Ω_outᶜ ≤ (N : ℝ) ^ (-D_out) ∧
      ∀ g ∈ Ω_out, ∀ (j : Fin (KE + 1)) (k : Fin (Kη + 1)),
        let z : ℂ := ⟨natGrid (3 / 2) 4 h j.val, natGrid ηmin 2 h k.val⟩
        (∀ a b : Fin N, z.re * ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ 1 / 50) ∧
        (∀ a b : Fin N, ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ min c₁ (1 / 2) / 10000) ∧
        StrongStepOut E γ ζ β g z := by
  intro h ηmin KE Kη
  let _ := E.hν_prob
  have hN16 : 16 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN100r : (100 : ℝ) ≤ N := by exact_mod_cast hN100
  set ρ₀ : ℝ := min (γ / 8) (1 / 12)
  have hh_nn : 0 ≤ h := by dsimp only [h]; positivity
  have hηmin_pos : 0 < ηmin := by dsimp only [ηmin]; positivity
  have hB_le8 : ‖E.B‖ ≤ 1 / 8 := hB_op.trans (min_le_right _ _)
  let zG (j : Fin (KE + 1)) (k : Fin (Kη + 1)) : ℂ :=
    ⟨natGrid (3 / 2) 4 h j.val, natGrid ηmin 2 h k.val⟩
  have hzG_re (j : Fin (KE + 1)) (k : Fin (Kη + 1)) : 3 / 2 ≤ (zG j k).re ∧ (zG j k).re ≤ 4 :=
    natGrid_mem (by norm_num) hh_nn j.val
  have hzG_im (j : Fin (KE + 1)) (k : Fin (Kη + 1)) : ηmin ≤ (zG j k).im ∧ (zG j k).im ≤ 2 :=
    natGrid_mem hηmin_le2 hh_nn k.val
  let Λin (z : ℂ) : ℝ := min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ β * edgeControl N ε z)
  let IG (z : ℂ) : ℝ := 90 * (resolventTransform (semicircleReal 0 1) z).im + 2 * Λin z +
    (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)
  let Moff (z : ℂ) : ℝ := 3 * (Λin z + 192 * (N : ℝ) ^ (-stage2OffExp ε))
  let σG (z : ℂ) : ℝ := min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
  let τG (z : ℂ) : ℝ := (N : ℝ) ^ ζ * σG z
  let tG (z : ℂ) : ℝ := (N : ℝ) ^ (5 * ζ) * (σG z) ^ 2
  let Ω_ldi : Set (Fin N × Fin N → ℝ) :=
    ⋂ (j : Fin (KE + 1)) (k : Fin (Kη + 1)),
      StrongPointLdi E (zG j k) (IG (zG j k)) (4 / (zG j k).re) (Moff (zG j k))
        (τG (zG j k)) (τG (zG j k)) (τG (zG j k)) (τG (zG j k))
  let Ω' : Set (Fin N × Fin N → ℝ) := Ω_in ∩ Ω_ldi
  have hΩ'_m : MeasurableSet Ω' := hΩin_m.inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
      measurableSet_strongPointLdi E (hηmin_pos.trans_le (hzG_im j k).1).ne' _ _ _ _ _ _ _)
  have hΩ'_prob : (Measure.pi E.ν).real Ω'ᶜ ≤ 2 * (N : ℝ) ^ (-D_in) := by
    have hcompl : Ω'ᶜ = Ω_inᶜ ∪ ⋃ p_idx : Fin (KE + 1) × Fin (Kη + 1),
        (StrongPointLdi E (zG p_idx.1 p_idx.2) (IG (zG p_idx.1 p_idx.2))
          (4 / (zG p_idx.1 p_idx.2).re) (Moff (zG p_idx.1 p_idx.2))
          (τG (zG p_idx.1 p_idx.2)) (τG (zG p_idx.1 p_idx.2))
          (τG (zG p_idx.1 p_idx.2)) (τG (zG p_idx.1 p_idx.2)))ᶜ := by
      ext g; simp only [Ω', Ω_ldi, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_iUnion, not_and, not_forall, Prod.exists]; tauto
    rw [hcompl]
    have h1 := measureReal_union_le (μ := Measure.pi E.ν) Ω_inᶜ
      (⋃ p_idx : Fin (KE + 1) × Fin (Kη + 1),
        (StrongPointLdi E (zG p_idx.1 p_idx.2) (IG (zG p_idx.1 p_idx.2))
          (4 / (zG p_idx.1 p_idx.2).re) (Moff (zG p_idx.1 p_idx.2))
          (τG (zG p_idx.1 p_idx.2)) (τG (zG p_idx.1 p_idx.2))
          (τG (zG p_idx.1 p_idx.2)) (τG (zG p_idx.1 p_idx.2)))ᶜ)
    have h2 : (Measure.pi E.ν).real (⋃ p_idx : Fin (KE + 1) × Fin (Kη + 1),
        (StrongPointLdi E (zG p_idx.1 p_idx.2) (IG (zG p_idx.1 p_idx.2))
          (4 / (zG p_idx.1 p_idx.2).re) (Moff (zG p_idx.1 p_idx.2))
          (τG (zG p_idx.1 p_idx.2)) (τG (zG p_idx.1 p_idx.2))
          (τG (zG p_idx.1 p_idx.2)) (τG (zG p_idx.1 p_idx.2)))ᶜ) ≤
        ((KE + 1 : ℕ) : ℝ) * ((Kη + 1 : ℕ) : ℝ) * (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L)) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ p_idx : Fin (KE + 1) × Fin (Kη + 1), _
          ≤ ∑ _p_idx : Fin (KE + 1) × Fin (Kη + 1), (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L)) :=
            Finset.sum_le_sum fun p_idx _ ↦
              prob_strongPointLdi_at_grid_le E hN16 hγ hγ1 rfl hβ0 hβ1 hζ hζ_ρ hζ_δ
                hN_B hN_20 hN_R hN_O hN_R1 hN_ρ hm1 hr1 hm_exp hr_exp hL_c hM_c hQ_c hD_c
                (hzG_re p_idx.1 p_idx.2).1 (hzG_re p_idx.1 p_idx.2).2
                (hzG_im p_idx.1 p_idx.2).1 (hzG_im p_idx.1 p_idx.2).2
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcard := strong_grid_card_le hN16 hηmin_pos
    have hterm : ((KE + 1 : ℕ) : ℝ) * ((Kη + 1 : ℕ) : ℝ) * (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L)) ≤
        (N : ℝ) ^ (-D_in) := by
      calc _ ≤ (20 * (N : ℝ) ^ 12) * (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (660 * (N : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ (-D_in) := by
            have h14 : (N : ℝ) ^ 12 * (N : ℝ) ^ 2 = (N : ℝ) ^ (14 : ℝ) := by norm_cast; ring
            calc (20 * (N : ℝ) ^ 12) * (33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L))
                = 660 * ((N : ℝ) ^ 12 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L)) := by ring
              _ = 660 * ((N : ℝ) ^ (14 : ℝ) * (N : ℝ) ^ (-D_L)) := by rw [h14]
              _ = 660 * (N : ℝ) ^ (-2 + (-D_in)) := by
                  rw [← Real.rpow_add hNpos, hD_L_eq]; congr 2; ring
              _ = (660 * (N : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ (-D_in) := by
                  rw [Real.rpow_add hNpos]; ring
        _ ≤ 1 * (N : ℝ) ^ (-D_in) := mul_le_mul_of_nonneg_right (by
            rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
              mul_inv_le_iff₀ (by positivity)]
            have : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 := by norm_cast
            rw [this]; nlinarith only [hN100r]) (by positivity)
        _ = (N : ℝ) ^ (-D_in) := one_mul _
    linarith only [h1, hΩin_prob, h2, hterm]
  have hN_sq : 180 * 432 ^ 2 * (N : ℝ) ^ (-2 * stage2OffExp ε) ≤ (N : ℝ) ^ (-stage2DiagExp ε) := by
    calc 180 * 432 ^ 2 * (N : ℝ) ^ (-2 * stage2OffExp ε)
        = (180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε)) * (N : ℝ) ^ (-stage2DiagExp ε) := by
          rw [mul_assoc (180 * 432 ^ 2), ← Real.rpow_add hNpos, stage2OffExp_def, stage2DiagExp_def]
          congr 2; ring
      _ ≤ 1 * (N : ℝ) ^ (-stage2DiagExp ε) := mul_le_mul_of_nonneg_right hN_b2 (by positivity)
      _ = (N : ℝ) ^ (-stage2DiagExp ε) := one_mul _
  let FlGood (j : Fin (KE + 1)) (k : Fin (Kη + 1)) : Set (Fin N × Fin N → ℝ) :=
    {g | ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' (zG j k) i i)⁻¹) g‖ ≤ tG (zG j k)}
  let Ω_out : Set (Fin N × Fin N → ℝ) := Ω' ∩ ⋂ (j : Fin (KE + 1)) (k : Fin (Kη + 1)), FlGood j k
  have hFl_m (j : Fin (KE + 1)) (k : Fin (Kη + 1)) : MeasurableSet (FlGood j k) := by
    have hz_pos : 0 < (zG j k).im := hηmin_pos.trans_le (hzG_im j k).1
    have hsum : StronglyMeasurable (fun g ↦ ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' (zG j k) i i)⁻¹) g) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ by
        have hcont : Continuous (fun g' ↦ (E.res g' (zG j k) i i)⁻¹) := by
          simpa only [minorRes_empty] using
            continuous_inv_minorRes E hz_pos (Finset.notMem_empty i)
        exact stronglyMeasurable_rowFluct E i hcont.stronglyMeasurable
    exact measurableSet_le ((stronglyMeasurable_const.fun_mul hsum).norm.measurable)
      measurable_const
  have hΩout_m : MeasurableSet Ω_out :=
    hΩ'_m.inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦ hFl_m j k)
  have hFl_prob (j : Fin (KE + 1)) (k : Fin (Kη + 1)) :
      (Measure.pi E.ν).real (FlGood j k)ᶜ ≤
        (N : ℝ) ^ (-(D_out + 15)) + 2 * (N : ℝ) ^ (-(D_out + 20)) := by
    have hre := hzG_re j k; have him := hzG_im j k
    have hz_pos : 0 < (zG j k).im := hηmin_pos.trans_le him.1
    have hcompl_eq : (FlGood j k)ᶜ = {g | tG (zG j k) <
        ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
          rowFluct E i (fun g' ↦ (E.res g' (zG j k) i i)⁻¹) g‖} := by ext g; simp [FlGood]
    rw [hcompl_eq]
    have hsh (g : Fin N × Fin N → ℝ) (hg : g ∈ Ω') := by
      have hg_supp := hΩin_supp hg.1
      have hgood := hΩin_good g hg.1 j k
      have hsc := strong_point_scale_bounds E hN16 hγ hγ1 rfl hβ0 hβ1 hζ hζ_ρ hζ_δ
        hN_B hN_20 hN_R hN_O hN_R1 hN_ρ hre.1 hre.2 him.1 him.2
      have hΛ_nn : 0 ≤ Λin (zG j k) :=
        le_min (by positivity) (mul_nonneg (by positivity) (edgeControl_pos E.hN ε hz_pos).le)
      have hIG_nn : 0 ≤ IG (zG j k) := by
        have := (im_resolventTransform_pos (μ := semicircleReal 0 1)
          (IsProbabilityMeasure.ne_zero _) hz_pos).le
        dsimp only [IG]; positivity
      have hmp := minorOffBdd_of_strong_apriori E hg_supp hB_le8 hre.1 hz_pos him.2 hΛ_nn
        hsc.2.1.2.2.2 hN_sq hgood.1 hgood.2.2.1 hgood.2.2.2
      have hIG_eq : 90 * (resolventTransform (semicircleReal 0 1) (zG j k)).im +
          2 * Λin (zG j k) + (N : ℝ) ^ (-stage2DiagExp ε) = IG (zG j k) := by
        dsimp only [IG]; rw [stage2DiagExp_def]; congr 2; ring
      have hldi : g ∈ StrongPointLdi E (zG j k) (IG (zG j k)) (4 / (zG j k).re) (Moff (zG j k))
          (τG (zG j k)) (τG (zG j k)) (τG (zG j k)) (τG (zG j k)) := by
        have := hg.2; simp only [Ω_ldi, Set.mem_iInter] at this; exact this j k
      exact strong_schur_bounds E hg_supp hB_le8 hre.1 hz_pos him.2 hgood.1 hIG_nn
        (by dsimp only [τG]; have := hsc.1.1; positivity)
        (fun l ↦ by simpa only [hIG_eq] using hmp.1 l)
        (fun i ↦ by simpa only [hIG_eq] using hmp.2 i) hldi
    exact strong_step_fluctAvg_pt_prob E hN100 hγ hγ1 hζ hζ_ρ hζ_δ hβ0 hβ1 hp1 hp_exp hD_in_eq
      hB_le8 hN_CB hN_CU hN_p1 hN_p2 hN_B hN_20 hN_R hN_O hN_R1 hN_ρ hN_small hN_b2 hCgood_le
      hre.1 hre.2 him.1 him.2 hΩ'_m hΩ'_prob (fun _ hg ↦ hΩin_supp hg.1)
      (fun g hg ↦ (hΩin_good g hg.1 j k).1) (fun g hg i hi ↦ ((hsh g hg).2.1 i hi).1)
      (fun g hg ↦ (hsh g hg).2.2)
  have hΩout_prob : (Measure.pi E.ν).real Ω_outᶜ ≤ (N : ℝ) ^ (-D_out) := by
    have hcompl : Ω_outᶜ =
        Ω'ᶜ ∪ ⋃ p_idx : Fin (KE + 1) × Fin (Kη + 1), (FlGood p_idx.1 p_idx.2)ᶜ := by
      ext g; simp only [Ω_out, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_iUnion, not_and, not_forall, Prod.exists]; tauto
    rw [hcompl]
    have h1 := measureReal_union_le (μ := Measure.pi E.ν) Ω'ᶜ
      (⋃ p_idx : Fin (KE + 1) × Fin (Kη + 1), (FlGood p_idx.1 p_idx.2)ᶜ)
    have h2 : (Measure.pi E.ν).real (⋃ p_idx : Fin (KE + 1) × Fin (Kη + 1),
          (FlGood p_idx.1 p_idx.2)ᶜ) ≤
        ((KE + 1 : ℕ) : ℝ) * ((Kη + 1 : ℕ) : ℝ) *
          ((N : ℝ) ^ (-(D_out + 15)) + 2 * (N : ℝ) ^ (-(D_out + 20))) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ p_idx : Fin (KE + 1) × Fin (Kη + 1), _
          ≤ ∑ _p_idx : Fin (KE + 1) × Fin (Kη + 1),
              ((N : ℝ) ^ (-(D_out + 15)) + 2 * (N : ℝ) ^ (-(D_out + 20))) :=
            Finset.sum_le_sum fun p_idx _ ↦ hFl_prob p_idx.1 p_idx.2
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hcard := strong_grid_card_le hN16 hηmin_pos
    have hterm1 : 2 * (N : ℝ) ^ (-D_in) ≤ (1 / 4) * (N : ℝ) ^ (-D_out) := by
      have hexp : -D_in ≤ -D_out - 20 := by
        have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        rw [hD_in_eq]; nlinarith only [hp_nn]
      calc 2 * (N : ℝ) ^ (-D_in) ≤ 2 * (N : ℝ) ^ (-D_out - 20) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hexp) (by norm_num)
        _ = (2 * (N : ℝ) ^ (-20 : ℝ)) * (N : ℝ) ^ (-D_out) := by
            rw [show -D_out - 20 = -20 + (-D_out) by ring, Real.rpow_add hNpos]; ring
        _ ≤ (1 / 4) * (N : ℝ) ^ (-D_out) := mul_le_mul_of_nonneg_right (by
            rw [show (-20 : ℝ) = -(20 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
              mul_inv_le_iff₀ (by positivity)]
            have h8 : (8 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
            have h20 := h8.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) ≤ 20))
            linarith) (by positivity)
    have hterm2 : ((KE + 1 : ℕ) : ℝ) * ((Kη + 1 : ℕ) : ℝ) *
        ((N : ℝ) ^ (-(D_out + 15)) + 2 * (N : ℝ) ^ (-(D_out + 20))) ≤
        (3 / 4) * (N : ℝ) ^ (-D_out) := by
      have hsum_le : (N : ℝ) ^ (-(D_out + 15)) + 2 * (N : ℝ) ^ (-(D_out + 20)) ≤
          3 * (N : ℝ) ^ (-(D_out + 15)) := by
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : -(D_out + 20) ≤ -(D_out + 15))
        linarith
      calc _ ≤ (20 * (N : ℝ) ^ 12) * (3 * (N : ℝ) ^ (-(D_out + 15))) :=
            mul_le_mul hcard hsum_le (by positivity) (by positivity)
        _ = (60 * (N : ℝ) ^ (-3 : ℝ)) * (N : ℝ) ^ (-D_out) := by
            have h12 : (N : ℝ) ^ 12 = (N : ℝ) ^ (12 : ℝ) := by norm_cast
            calc (20 * (N : ℝ) ^ 12) * (3 * (N : ℝ) ^ (-(D_out + 15)))
                = 60 * ((N : ℝ) ^ (12 : ℝ) * (N : ℝ) ^ (-(D_out + 15))) := by rw [h12]; ring
              _ = 60 * (N : ℝ) ^ (-3 + (-D_out)) := by rw [← Real.rpow_add hNpos]; congr 2; ring
              _ = (60 * (N : ℝ) ^ (-3 : ℝ)) * (N : ℝ) ^ (-D_out) := by
                  rw [Real.rpow_add hNpos]; ring
        _ ≤ (3 / 4) * (N : ℝ) ^ (-D_out) := mul_le_mul_of_nonneg_right (by
            rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hNpos.le,
              mul_inv_le_iff₀ (by positivity)]
            have : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 := by norm_cast
            have hN2 : (10000 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN100r]
            rw [this]; nlinarith only [hN100r, hN2]) (by positivity)
    linarith only [h1, hΩ'_prob, h2, hterm1, hterm2]
  refine ⟨Ω_out, hΩout_m, fun g hg ↦ hg.1.1, hΩout_prob, fun g hg j k ↦ ?_⟩
  have hcol := strong_step_column_boot E g hN100 hγ hγ1 hζ hζ_ρ hζ_δ hβ0 hβ1 hηmin_le2
    hB_op hc3N hN_dob hN_B hN_20 hN_R hN_O hN_R1 hN_ρ hN_b2 (hΩin_supp hg.1.1)
    (hzG_re j k).1 (hzG_re j k).2 (fun k' ↦ hΩin_good g hg.1.1 j k')
    (fun k' ↦ by have := hg.1.2; simp only [Ω_ldi, Set.mem_iInter] at this; exact this j k')
    (fun k' ↦ by have := hg.2; simp only [Set.mem_iInter, FlGood] at this; exact this j k') k
  exact ⟨(hΩin_good g hg.1.1 j k).1, (hΩin_good g hg.1.1 j k).2.1, hcol⟩

public section

/-- One strong-local-law bootstrap step on the 2D grid `[3 / 2, 4] × [N ^ (-1 + γ), 2]`,
improving the entrywise error exponent from `β` to `β / 2 + 5 * ζ` and simultaneously
producing the sharp `vbar` bounds at `σ = min (N ^ (-2 ρ₀)) (N ^ (β / 2) * edgeControl)`. -/
theorem strong_grid_iter_step
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ ζ β D_out : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hε : 0 < ε)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hζ : 0 < ζ)
    (hζ_ρ : ζ ≤ min (γ / 8) (1 / 12) / 20) (hζ_δ : ζ ≤ stage2Delta ε / 20)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 3) :
    let ρ₀ : ℝ := min (γ / 8) (1 / 12)
    let p : ℕ := Nat.ceil ((D_out + 20) / ζ) + 1
    let D_in : ℝ := D_out + 80 * (p : ℝ) ^ 2 + 25 * (p : ℝ) + 20
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
        (Ω_in : Set (Fin N × Fin N → ℝ)),
        MeasurableSet Ω_in → Ω_in ⊆ supportEvent E →
        (Measure.pi E.ν).real Ω_inᶜ ≤ (N : ℝ) ^ (-D_in) →
        let h : ℝ := (N : ℝ) ^ (-6 : ℤ)
        let ηmin : ℝ := (N : ℝ) ^ (-1 + γ)
        let KE : ℕ := Nat.ceil ((4 - 3 / 2 : ℝ) / h)
        let Kη : ℕ := Nat.ceil ((2 - ηmin) / h)
        (∀ g ∈ Ω_in, ∀ (j : Fin (KE + 1)) (k : Fin (Kη + 1)),
          let z : ℂ := ⟨natGrid (3 / 2) 4 h j.val, natGrid ηmin 2 h k.val⟩
          let Λ_in : ℝ := min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ β * edgeControl N ε z)
          (∀ a b : Fin N, z.re * ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ 1 / 50) ∧
          (∀ a b : Fin N, ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ min c₁ (1 / 2) / 10000) ∧
          (∀ a b : Fin N, twoStepAdj E.T a b →
            ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ Λ_in) ∧
          (∀ a b : Fin N, ¬ twoStepAdj E.T a b →
            ‖E.res g z a b‖ ≤ Λ_in + (16 / z.re ^ 2) *
              ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖)) →
        ∃ Ω_out : Set (Fin N × Fin N → ℝ),
          MeasurableSet Ω_out ∧ Ω_out ⊆ Ω_in ∧
          (Measure.pi E.ν).real Ω_outᶜ ≤ (N : ℝ) ^ (-D_out) ∧
          ∀ g ∈ Ω_out, ∀ (j : Fin (KE + 1)) (k : Fin (Kη + 1)),
            let z : ℂ := ⟨natGrid (3 / 2) 4 h j.val, natGrid ηmin 2 h k.val⟩
            let Λ_out : ℝ := min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β / 2 + 5 * ζ) * edgeControl N ε z)
            let σ : ℝ := min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
            let vbar : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent E.B z i i)
            (∀ a b : Fin N, z.re * ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ 1 / 50) ∧
            (∀ a b : Fin N, ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ min c₁ (1 / 2) / 10000) ∧
            (∀ a b : Fin N, twoStepAdj E.T a b →
              ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ Λ_out) ∧
            (∀ a b : Fin N, ¬ twoStepAdj E.T a b →
              ‖E.res g z a b‖ ≤ Λ_out + (16 / z.re ^ 2) *
                ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖) ∧
            ‖vbar‖ ≤ 35 * (N : ℝ) ^ (3 * ζ) * σ ∧
            ‖vbar‖ ≤ 1050 * (N : ℝ) ^ (6 * ζ) * σ ^ 2 / ‖semicircleStabilityDenom 0 1 z‖ := by
  intro ρ₀ p D_in
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set c₀ : ℝ := min c₁ (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (by norm_num)
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min hε zero_lt_one; positivity
  have hstage1_pos : 0 < stage1OffExp ε := by
    rw [stage1OffExp_def]; have := lt_min hε zero_lt_one; positivity
  have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
  have hp_exp : D_out + 20 ≤ (p : ℝ) * ζ := by
    have h1 : (D_out + 20) / ζ ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hζ).mp h1
  set D_L : ℝ := D_in + 16
  set m : ℕ := Nat.ceil (D_L / ζ) + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_exp : D_L ≤ (m : ℝ) * ζ := by
    have h1 : D_L / ζ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hζ).mp h1
  set r : ℕ := Nat.ceil (D_L / ζ) + 1
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hr_exp : D_L ≤ (2 : ℝ) ^ (r - 1) * ζ := by
    have h1 : ((r - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := r - 1)).le
    have h2 : D_L / ζ ≤ ((r - 1 : ℕ) : ℝ) := by
      have : r - 1 = Nat.ceil (D_L / ζ) := Nat.add_sub_cancel _ 1
      rw [this]; exact Nat.le_ceil _
    exact (div_le_iff₀ hζ).mp (h2.trans h1)
  set C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
  set C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  set C_good4 : ℝ := (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
    ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (C_U ^ (2 * p)) * ((240 : ℝ) ^ (2 * p)) * (2 ^ (2 * p)) *
    ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1)))
  have hEv1 : ∀ᶠ N : ℕ in Filter.atTop,
      100 ≤ N ∧ (N : ℝ) ^ (-1 + γ) ≤ 2 ∧
      4 * (c₃ + c₀) ≤ c₀ * (N : ℝ) ∧
      c₃ / (N : ℝ) ≤ min (c₀ / 10 ^ 7) (1 / 100) ∧
      C_B * (N : ℝ) ^ (-stage1OffExp ε) ≤ min (c₀ / 10 ^ 7) (1 / 8) ∧
      C_B + C_M ≤ (N : ℝ) ∧ C_U ≤ (N : ℝ) ∧
      600 * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) ≤ (N : ℝ) ∧
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ)) ≤ (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 100,
      eventually_mul_rpow_neg_le (α := 1) (C := 4 * (c₃ + c₀) / c₀) (B := 1)
        zero_lt_one zero_lt_one,
      eventually_mul_rpow_neg_le (α := 1) (C := c₃) (B := min (c₀ / 10 ^ 7) (1 / 100)) zero_lt_one
        (lt_min (by positivity) (by norm_num)),
      eventually_mul_rpow_neg_le (α := stage1OffExp ε) (C := C_B) (B := min (c₀ / 10 ^ 7) (1 / 8))
        hstage1_pos (lt_min (by positivity) (by norm_num)),
      Filter.eventually_ge_atTop (Nat.ceil (C_B + C_M)),
      Filter.eventually_ge_atTop (Nat.ceil C_U),
      Filter.eventually_ge_atTop (Nat.ceil (600 * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1))),
      Filter.eventually_ge_atTop (Nat.ceil (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ))))]
      with N hN100 h2 h3 h4 h5 h6 h7 h8
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    refine ⟨hN100, (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)).trans (by norm_num),
      ?_, ?_, h4, ?_, ?_, ?_, ?_⟩
    · rw [Real.rpow_neg_one, mul_inv_le_iff₀ hNpos, div_le_iff₀ hc₀_pos] at h2; linarith
    · simpa only [Real.rpow_neg_one, ← div_eq_mul_inv] using h3
    · exact (Nat.le_ceil _).trans (by exact_mod_cast h5)
    · exact (Nat.le_ceil _).trans (by exact_mod_cast h6)
    · exact (Nat.le_ceil _).trans (by exact_mod_cast h7)
    · exact (Nat.le_ceil _).trans (by exact_mod_cast h8)
  have hEv2 : ∀ᶠ N : ℕ in Filter.atTop,
      strongBConst c₁ c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ (3 * ζ) ∧
      20 ≤ (N : ℝ) ^ ζ ∧
      595 + (12288 / c₀ + 24) * strongRConst c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ (2 * ζ) ∧
      8 * (1 + 13 * Real.sqrt C_M) ≤ (N : ℝ) ^ ζ ∧
      strongRConst c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ ζ ∧
      720 * (N : ℝ) ^ (-ρ₀) ≤ 1 ∧
      ((2 * (p : ℝ)) + 1) ^ 2 * (16384 * (N : ℝ) ^ (-ρ₀)) ≤ 1 / 300 ∧
      180 * 432 ^ 2 * (N : ℝ) ^ (-stage2Delta ε) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_mul_rpow_neg_le (α := 3 * ζ) (C := strongBConst c₁ c₂ c₃ C_B C_M C_v) (B := 1)
        (by positivity) zero_lt_one,
      eventually_mul_rpow_neg_le (α := ζ) (C := 20) (B := 1) hζ zero_lt_one,
      eventually_mul_rpow_neg_le (α := 2 * ζ)
        (C := 595 + (12288 / c₀ + 24) * strongRConst c₂ c₃ C_B C_M C_v) (B := 1)
        (by positivity) zero_lt_one,
      eventually_mul_rpow_neg_le (α := ζ) (C := 8 * (1 + 13 * Real.sqrt C_M)) (B := 1) hζ
        zero_lt_one,
      eventually_mul_rpow_neg_le (α := ζ) (C := strongRConst c₂ c₃ C_B C_M C_v) (B := 1) hζ
        zero_lt_one,
      eventually_mul_rpow_neg_le (α := ρ₀) (C := 720) (B := 1) hρ₀_pos zero_lt_one,
      eventually_mul_rpow_neg_le (α := ρ₀) (C := ((2 * (p : ℝ)) + 1) ^ 2 * 16384) (B := 1 / 300)
        hρ₀_pos (by norm_num),
      eventually_mul_rpow_neg_le (α := stage2Delta ε) (C := 180 * 432 ^ 2) (B := 1)
        hδ₂_pos zero_lt_one]
      with N hN2 h1 h2 h3 h4 h5 h6 h7 h8
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨?_, ?_, ?_, ?_, ?_, h6, ?_, h8⟩
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h1; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h2; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h3; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h4; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h5; linarith
    · simpa only [mul_assoc] using h7
  have hEv3 : ∀ᶠ N : ℕ in Filter.atTop,
      8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v) + 1737) ≤ (N : ℝ) ^ (ζ / 2) ∧
      8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v * C_M) + 39 * Real.sqrt C_M) ≤ (N : ℝ) ^ (ζ / 2) ∧
      quadLdiConst r * (26 * C_v + 156 * Real.sqrt (2 * C_v) + 27) ≤ (N : ℝ) ^ (ζ / 2) ∧
      8 * (m : ℝ) * (6 * Real.sqrt C_4 + 54) ≤ (N : ℝ) ^ (ζ / 2) ∧
      C_good4 ≤ (N : ℝ) ^ (5 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_mul_rpow_neg_le (α := ζ / 2) (C := 8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v) + 1737))
        (B := 1) (by positivity) zero_lt_one,
      eventually_mul_rpow_neg_le (α := ζ / 2)
        (C := 8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v * C_M) + 39 * Real.sqrt C_M))
        (B := 1) (by positivity) zero_lt_one,
      eventually_mul_rpow_neg_le (α := ζ / 2)
        (C := quadLdiConst r * (26 * C_v + 156 * Real.sqrt (2 * C_v) + 27))
        (B := 1) (by positivity) zero_lt_one,
      eventually_mul_rpow_neg_le (α := ζ / 2) (C := 8 * (m : ℝ) * (6 * Real.sqrt C_4 + 54))
        (B := 1) (by positivity) zero_lt_one,
      eventually_mul_rpow_neg_le (α := 5) (C := C_good4) (B := 1) (by norm_num) zero_lt_one]
      with N hN2 h1 h2 h3 h4 h5
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h1; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h2; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h3; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h4; linarith
    · rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity)] at h5; linarith
  filter_upwards [hEv1, hEv2, hEv3] with N h1 h2 h3 E Ω_in hΩin_m hΩin_supp hΩin_prob
    h ηmin KE Kη hΩin_good
  rcases h1 with ⟨hN100, hηmin_le2, hN_dob, hc3N, hB_supp, hN_CB, hN_CU, hN_p1, hN_p2⟩
  rcases h2 with ⟨hN_B, hN_20, hN_R, hN_O, hN_R1, hN_ρ, hN_small, hN_b2⟩
  rcases h3 with ⟨hL_c, hM_c, hQ_c, hD_c, hCgood_le⟩
  exact strong_step_for_fixed_N E hN100 hγ hγ1 hζ hζ_ρ hζ_δ hβ0 hβ1 hηmin_le2 hp1 hm1 hr1
    hp_exp rfl rfl hm_exp hr_exp hN_dob hc3N (E.hB_op.trans hB_supp) hN_CB hN_CU hN_p1 hN_p2
    hN_B hN_20 hN_R hN_O hN_R1 hN_ρ hN_small hN_b2 hL_c hM_c hQ_c hD_c hCgood_le
    Ω_in hΩin_m hΩin_supp hΩin_prob hΩin_good

/-- `K`-step strong edge local law iteration on the 2D grid `[3 / 2, 4] × [N ^ (-1 + γ), 2]`,
starting from `weak_edge_local_law` (`K = 0`, `β = 1 / 3`) and applying `strong_grid_iter_step`
`K` times. For `K ≥ 1`, produces the sharp entrywise bounds at exponent `β_K` AND the sharp
quadratic `vbar` bound at exponent `β_{K - 1}`. -/
theorem strong_grid_iter_K
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ ζ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε)
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hζ : 0 < ζ)
    (hζ_ρ : ζ ≤ min (γ / 8) (1 / 12) / 20) (hζ_δ : ζ ≤ stage2Delta ε / 20)
    (hζ_30 : 10 * ζ ≤ 1 / 3) (hD : 0 < D) (K : ℕ) :
    let ρ₀ : ℝ := min (γ / 8) (1 / 12)
    let β_of : ℕ → ℝ := fun s ↦ Nat.rec (1 / 3) (fun _ b ↦ b / 2 + 5 * ζ) s
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4),
        let h : ℝ := (N : ℝ) ^ (-6 : ℤ)
        let ηmin : ℝ := (N : ℝ) ^ (-1 + γ)
        let KE : ℕ := Nat.ceil ((4 - 3 / 2 : ℝ) / h)
        let Kη : ℕ := Nat.ceil ((2 - ηmin) / h)
        ∃ Ω : Set (Fin N × Fin N → ℝ),
          MeasurableSet Ω ∧
          Ω ⊆ supportEvent E ∧
          (Measure.pi E.ν).real Ωᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ g ∈ Ω, ∀ (j : Fin (KE + 1)) (k : Fin (Kη + 1)),
            let z : ℂ := ⟨natGrid (3 / 2) 4 h j.val, natGrid ηmin 2 h k.val⟩
            let Λ : ℝ := min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β_of K) * edgeControl N ε z)
            (∀ a b : Fin N, z.re * ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ 1 / 50) ∧
            (∀ a b : Fin N, ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ min c₁ (1 / 2) / 10000) ∧
            (∀ a b : Fin N, twoStepAdj E.T a b →
              ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ Λ) ∧
            (∀ a b : Fin N, ¬ twoStepAdj E.T a b →
              ‖E.res g z a b‖ ≤ Λ + (16 / z.re ^ 2) *
                ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖) ∧
            (1 ≤ K →
              let σ : ℝ := min ((N : ℝ) ^ (-2 * ρ₀))
                ((N : ℝ) ^ (β_of (K - 1) / 2) * edgeControl N ε z)
              let vbar : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (E.res g z i i - blockResolvent E.B z i i)
              ‖vbar‖ ≤ 35 * (N : ℝ) ^ (3 * ζ) * σ ∧
              ‖vbar‖ ≤ 1050 * (N : ℝ) ^ (6 * ζ) * σ ^ 2 / ‖semicircleStabilityDenom 0 1 z‖) := by
  set ρ₀ : ℝ := min (γ / 8) (1 / 12)
  set β_of : ℕ → ℝ := fun s ↦ Nat.rec (1 / 3) (fun _ b ↦ b / 2 + 5 * ζ) s
  have hβ_bounds : ∀ s : ℕ, 0 ≤ β_of s ∧ β_of s ≤ 1 / 3 := by
    intro s; induction s with
    | zero => dsimp only [β_of]; exact ⟨by norm_num, le_rfl⟩
    | succ s ih =>
      have heq : β_of (s + 1) = β_of s / 2 + 5 * ζ := rfl
      rw [heq]; exact ⟨by linarith [ih.1], by linarith [ih.2, hζ_30]⟩
  induction K generalizing D with
  | zero =>
    have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (by norm_num)
    obtain ⟨N₀, hweak⟩ := weak_edge_local_law hc₁ hc₁₂ hc₃ hε hC_B hC_M hC_v hC_4 hγ hγ1
      (by positivity : 0 < ρ₀ / 4) hD
    set c₀ : ℝ := min c₁ (1 / 2)
    have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 2),
      eventually_mul_rpow_neg_le (α := ρ₀ / 4) (C := 2) (B := 1) (by positivity) zero_lt_one,
      eventually_mul_rpow_neg_le (α := ρ₀) (C := 1) (B := c₀ / 10000) hρ₀_pos (by positivity)]
      with N hN hbase hρ_c0 E
    let _ := E.hν_prob
    have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
    have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hηmin_le2 : (N : ℝ) ^ (-1 + γ) ≤ 2 :=
      (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)).trans (by norm_num)
    obtain ⟨Ωw, hΩw_m, hΩw_prob, hΩw_good⟩ := hweak N hN₀ E
    refine ⟨Ωw ∩ supportEvent E, hΩw_m.inter (measurableSet_supportEvent E),
      fun _ hg ↦ hg.2, ?_, fun g ⟨hgw, hgs⟩ j k ↦ ?_⟩
    · have hcompl : (Ωw ∩ supportEvent E)ᶜ = Ωwᶜ ∪ (supportEvent E)ᶜ := Set.compl_inter _ _
      rw [hcompl]
      refine (measureReal_union_le _ _).trans ?_
      rw [prob_compl_supportEvent E, add_zero]; exact hΩw_prob
    · have hh_nn : (0 : ℝ) ≤ (N : ℝ) ^ (-6 : ℤ) := by positivity
      set z0 : ℂ := ⟨natGrid (3 / 2) 4 ((N : ℝ) ^ (-6 : ℤ)) j.val,
        natGrid ((N : ℝ) ^ (-1 + γ)) 2 ((N : ℝ) ^ (-6 : ℤ)) k.val⟩
      have hre : 3 / 2 ≤ z0.re ∧ z0.re ≤ 4 :=
        natGrid_mem (a := 3 / 2) (b := 4) (h := (N : ℝ) ^ (-6 : ℤ)) (by norm_num) hh_nn j.val
      have him : (N : ℝ) ^ (-1 + γ) ≤ z0.im ∧ z0.im ≤ 2 :=
        natGrid_mem (a := (N : ℝ) ^ (-1 + γ)) (b := 2) (h := (N : ℝ) ^ (-6 : ℤ))
          hηmin_le2 hh_nn k.val
      have hwg := hΩw_good g hgw z0 hre.1 him.1 him.2
      have hbt : E.blockTotal g = E.B := blockTotal_eq_B_of_mem_support E hgs
      rw [hbt] at hwg
      have hmin : min (ρ₀ / 4) (1 / 24) = ρ₀ / 4 :=
        min_eq_left (by linarith [min_le_right (γ / 8) (1 / 12)])
      have hbase' : 2 * (N : ℝ) ^ (-min (ρ₀ / 4) (1 / 24)) ≤ 1 := by rwa [hmin]
      have hbase_le := weak_err_le_strong_base hN2 hε hγ hγ1 rfl hbase' (z := z0) him.1
      have hρ_le : (N : ℝ) ^ (-ρ₀) ≤ c₀ / 10000 := by simpa only [one_mul] using hρ_c0
      refine ⟨hwg.1,
        fun a b ↦ (hwg.2.1 a b).trans (hbase_le.trans ((min_le_left _ _).trans hρ_le)),
        fun a b _ ↦ (hwg.2.1 a b).trans hbase_le, fun a b hab ↦ ?_,
        fun h0 ↦ (Nat.not_succ_le_zero 0 h0).elim⟩
      have hM0 : blockResolvent E.B z0 a b = 0 :=
        blockResolvent_apply_eq_zero_of_not_rel (equivalence_twoStepAdj_of_goodGraph E.hT)
          E.hB_herm (fun _ _ hxy ↦ E.b_eq_zero_of_not_twoStepAdj hxy)
          (lt_of_lt_of_le (by positivity) him.1) hab
      have h1 := (hwg.2.1 a b).trans hbase_le
      rw [hM0, sub_zero] at h1
      have hnn : 0 ≤ (16 / z0.re ^ 2) *
          ∑ x ∈ comp E.T a, ∑ y ∈ comp E.T b, ‖hermOfCoord g x y‖ :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      exact h1.trans (le_add_of_nonneg_right hnn)
  | succ K ih =>
    set p : ℕ := Nat.ceil ((D + 20) / ζ) + 1
    set D_in : ℝ := D + 80 * (p : ℝ) ^ 2 + 25 * (p : ℝ) + 20
    have hD_in : 0 < D_in := by dsimp only [D_in]; positivity
    have hstep := strong_grid_iter_step (c₃ := c₃) (C_B := C_B) (C_M := C_M) (C_v := C_v)
      (C_4 := C_4) (D_out := D) hc₁ hc₁₂ hε hγ hγ1 hζ hζ_ρ hζ_δ
      (hβ_bounds K).1 (hβ_bounds K).2
    have hprev := ih hD_in
    filter_upwards [hprev, hstep] with N hprevN hstepN E
    obtain ⟨Ω_in, hΩin_m, hΩin_supp, hΩin_prob, hΩin_good⟩ := hprevN E
    obtain ⟨Ω_out, hΩout_m, hΩout_sub, hΩout_prob, hΩout_good⟩ := hstepN E Ω_in hΩin_m hΩin_supp
      hΩin_prob (fun g hg j k ↦ ⟨(hΩin_good g hg j k).1, (hΩin_good g hg j k).2.1,
        (hΩin_good g hg j k).2.2.1, (hΩin_good g hg j k).2.2.2.1⟩)
    refine ⟨Ω_out, hΩout_m, hΩout_sub.trans hΩin_supp, hΩout_prob, fun g hg j k ↦ ?_⟩
    have hg_o := hΩout_good g hg j k
    exact ⟨hg_o.1, hg_o.2.1, hg_o.2.2.1, hg_o.2.2.2.1, fun _ ↦ ⟨hg_o.2.2.2.2.1, hg_o.2.2.2.2.2⟩⟩

end

end ProbabilityTheory
