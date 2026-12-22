module

public import PaperLib.Probability.RandomMatrixUniversality.StrongLocalTransfer

import PaperLib.Probability.RandomMatrixUniversality.TraceNormBound

/-! # Strong Local Semicircle Law for Bounded Real Symmetric Wigner Matrices
Pure-proofs under standard Lean axioms of the uniform strong local semicircle law on the optimal
spectral domain `|z.re| ≤ E₀`, `N^(-1 + ε) ≤ z.im ≤ η₀`:
1. `strong_local_semicircle_law_bounded`: `K`-step self-improving vertical bootstrap yielding
   simultaneously the entrywise bound `N^ζ (√(Im m_sc / (N η)) + (N η)⁻¹ + B)`, the universal
   averaged bound `N^ζ ((N η)⁻¹ + B² / ‖sD z‖)`, and the sharp outside-spectrum averaged bound
   (`2 < |z.re|`) `N^ζ ((N (|E| - 2))⁻¹ + ((N η)² √(|E| - 2))⁻¹ + B² / √(|E| - 2))` with
   probability `≥ 1 - N^(-D)`.
2. `strong_local_semicircle_law_bounded_pure_avg`: pure `N^ζ / (N η)` averaged local law when
   `B ≤ B₀ N^(-1/2 + γ_B)` with `2 γ_B < ζ`. -/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

section StrongLocalLawHelpers

private def bootPm (d γ : ℝ) : ℕ := max 1 (Nat.ceil ((d + 10) / (2 * γ)))
private def bootM (p : ℕ) : ℕ := 20 + 20 * p * (8 * p + 5)
private def bootE2 (p : ℕ) : ℕ := 2 * (2 * p * (8 * p + 5)) + 2 * p
private def bootC1 (p : ℕ) (M₀ : ℝ) : ℝ :=
  (2 * (p : ℝ)) ^ (2 * p + 1) * (8 * (p : ℝ) + 6) ^ (4 * p ^ 2) *
    (4 * (2 * M₀ + 2) ^ (8 * p + 5)) ^ (2 * p)
private def bootC2 (p : ℕ) (E₀ ηt : ℝ) : ℝ :=
  (2 * (p : ℝ)) ^ (2 * p + 1) * (8 * (p : ℝ) + 6) ^ (4 * p ^ 2) *
    (8 * (2 + 1 + 1 + (E₀ + ηt) + 1) ^ (8 * p + 5)) ^ (2 * p)
private def bootKres (α c₂ c₃ M₀ E₀ ηt : ℝ) : ℝ :=
  2 * ((M₀ + 1) ^ 2 + (2 * M₀ + 3) * (8 * (2 + 2 * c₂ * M₀ ^ 2)) +
    4 * (2 + 2 * c₂ * M₀ ^ 2) ^ 2 + 4 * M₀ + 2 * c₂ * M₀ ^ 2 +
    (2 * M₀ + 3) * 2 + (1 + 2 * (E₀ + ηt) + 1 + c₂) ^ 2) +
    (16 / α) * (1 + 2 * c₃ * M₀ ^ 2) + 2 * ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) ^ 2 +
    2 * c₃ * M₀ ^ 2 * ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) + 4 * c₃ * M₀ ^ 2
private def bootStageProb (N : ℕ) (Cg E₀ ηt M₀ γ d dK : ℝ) (pm Mb : ℕ) : ℝ :=
  let pp := (N : ℝ) ^ (-(d + (Mb : ℝ) + 2))
  (N : ℝ) ^ (-(dK + 2)) + pp +
    Cg * (N : ℝ) ^ (8 : ℝ) *
      (16 * (N : ℝ) ^ (2 : ℝ) * Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4)) +
       (N : ℝ) ^ (7 : ℝ) * (pp + 16 * (N : ℝ) ^ (2 : ℝ) *
         Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4))) +
       bootC1 pm M₀ * (2 : ℝ) ^ (4 * pm) * (N : ℝ) ^ (-(2 * (pm : ℝ) * γ)) +
       bootC2 pm E₀ ηt * (N : ℝ) ^ (bootE2 pm : ℝ) *
         (pp + 16 * (N : ℝ) ^ (2 : ℝ) * Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4))))
private def bootD (D γ : ℝ) : ℕ → ℝ
  | 0 => D + 1
  | t + 1 => bootD D γ t + (bootM (bootPm (bootD D γ t) γ) : ℝ) + 2

private lemma bootD_pos {D γ : ℝ} (hD : 0 < D) (t : ℕ) : 0 < bootD D γ t := by
  induction t with
  | zero => dsimp only [bootD]; linarith
  | succ t ih => dsimp only [bootD]; positivity

private lemma bootD_mono {D γ : ℝ} : ∀ {s t : ℕ}, s ≤ t → bootD D γ s ≤ bootD D γ t := by
  intro s t hst; induction hst with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hnn : (0 : ℝ) ≤ (bootM (bootPm (bootD D γ m) γ) : ℝ) := Nat.cast_nonneg _
    exact ih.trans (by dsimp only [bootD]; linarith)

private lemma bootPm_spec {d γ : ℝ} (hγ : 0 < γ) :
    1 ≤ bootPm d γ ∧ d + 10 ≤ 2 * (bootPm d γ : ℝ) * γ := by
  refine ⟨le_max_left _ _, ?_⟩
  have h1 : (d + 10) / (2 * γ) ≤ (bootPm d γ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (by ring)

private def uExp (s : ℕ) : ℝ := 1 - ((2 : ℝ) ^ s)⁻¹
private lemma uExp_mem (s : ℕ) : 0 ≤ uExp s ∧ uExp s < 1 := by
  dsimp only [uExp]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  exact ⟨by linarith [inv_le_one_of_one_le₀ h1], by linarith [inv_pos.mpr h2]⟩
private lemma uExp_succ (s : ℕ) : (uExp s + 1) / 2 = uExp (s + 1) := by
  dsimp only [uExp]; rw [pow_succ, mul_inv]; ring

private def stageΦ (N : ℕ) (B : ℝ) (Eg ηg : ℕ → ℝ) (k j : ℕ) : ℝ :=
  Real.sqrt ((resolventTransform (semicircleReal 0 1) (⟨Eg k, ηg j⟩ : ℂ)).im /
    ((N : ℝ) * ηg j)) + ((N : ℝ) * ηg j)⁻¹ + B
private def stageΛ (N : ℕ) (Λm B γ : ℝ) (Eg ηg : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => Λm
  | s + 1, k, j => (N : ℝ) ^ (3 * ((s + 1 : ℕ) : ℝ) * γ) *
      (stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-uExp (s + 1)))
private def stageΨ (N : ℕ) (B γ : ℝ) (Eg ηg : ℕ → ℝ) (s k j : ℕ) : ℝ :=
  (N : ℝ) ^ ((3 * (s : ℝ) + 1) * γ) *
    (stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-uExp (s + 1)))
private def stageW (N : ℕ) (B γ : ℝ) (Eg ηg : ℕ → ℝ) (s k j : ℕ) : ℝ :=
  (N : ℝ) ^ ((3 * (s : ℝ) + 2) * γ) *
    (stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-uExp (s + 1)))
private def stageR (N : ℕ) (B γ : ℝ) (Eg ηg : ℕ → ℝ) (s k j : ℕ) : ℝ :=
  (N : ℝ) ^ (2 * γ) * (stageΨ N B γ Eg ηg s k j) ^ 2
private def stageT (N : ℕ) (B γ : ℝ) (Eg ηg : ℕ → ℝ) (s k j : ℕ) : ℝ :=
  (N : ℝ) ^ γ * (stageΨ N B γ Eg ηg s k j) ^ 2

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma mul_rpow_le_of_mul_rpow_neg_le {x C a b δ : ℝ} (hx : 0 < x)
    (h : C * x ^ (-(b - a)) ≤ δ) : C * x ^ a ≤ δ * x ^ b := by
  have h1 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le b)
  rwa [mul_assoc, ← Real.rpow_add hx, show -(b - a) + b = a by ring] at h1

private lemma eventually_rpow_neg_le {C α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (-α) ≤ δ := by
  have ht := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max C 1 / δ)
  filter_upwards [ht, eventually_ge_atTop 1] with N hN hN1
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  rw [Real.rpow_neg hNp.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hNp _)]
  exact (le_max_left C 1).trans (((div_le_iff₀ hδ).mp hN).trans_eq (mul_comm _ _))

private lemma eventually_rpow_mul_exp_neg_le {C β c γ δ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop,
      C * (N : ℝ) ^ β * Real.exp (-c * (N : ℝ) ^ γ) ≤ δ := by
  set k : ℕ := Nat.ceil ((max β 0 + 1) / γ)
  have hk : max β 0 + 1 ≤ (k : ℝ) * γ := (div_le_iff₀ hγ).mp (Nat.le_ceil _)
  filter_upwards [eventually_rpow_neg_le (C := max C 0 * (k.factorial : ℝ) / c ^ k)
    (α := 1) (δ := δ) zero_lt_one hδ, eventually_ge_atTop 1] with N hN hN1
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hfact := Real.pow_div_factorial_le_exp (c * (N : ℝ) ^ γ) (by positivity) k
  have hexp : Real.exp (-c * (N : ℝ) ^ γ) ≤
      (k.factorial : ℝ) / (c ^ k * (N : ℝ) ^ ((k : ℝ) * γ)) := by
    rw [show -c * (N : ℝ) ^ γ = -(c * (N : ℝ) ^ γ) by ring, Real.exp_neg,
      le_div_iff₀ (by positivity)]
    have hpow : (c * (N : ℝ) ^ γ) ^ k = c ^ k * (N : ℝ) ^ ((k : ℝ) * γ) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ γ) k, ← Real.rpow_mul hNp.le, mul_comm γ (k : ℝ)]
    rw [← hpow]
    have h1 := mul_le_mul_of_nonneg_right hfact (inv_nonneg.mpr (Real.exp_pos (c * (N : ℝ) ^ γ)).le)
    rw [mul_inv_cancel₀ (Real.exp_pos (c * (N : ℝ) ^ γ)).ne', div_mul_eq_mul_div, div_le_one
      (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h1
    linarith
  have hexp_le : (N : ℝ) ^ β * Real.exp (-c * (N : ℝ) ^ γ) ≤
      ((k.factorial : ℝ) / c ^ k) * (N : ℝ) ^ (-(1 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hNp.le _)).trans ?_
    rw [show (N : ℝ) ^ β * ((k.factorial : ℝ) / (c ^ k * (N : ℝ) ^ ((k : ℝ) * γ))) =
        ((k.factorial : ℝ) / c ^ k) * ((N : ℝ) ^ β * (N : ℝ) ^ (-((k : ℝ) * γ))) by
      rw [Real.rpow_neg hNp.le]; ring, ← Real.rpow_add hNp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1'
      (by linarith [le_max_left β 0])) (by positivity)
  have hC : C * ((N : ℝ) ^ β * Real.exp (-c * (N : ℝ) ^ γ)) ≤
      max C 0 * (((k.factorial : ℝ) / c ^ k) * (N : ℝ) ^ (-(1 : ℝ))) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hexp_le (le_max_right C 0))
  exact (show C * (N : ℝ) ^ β * Real.exp (-c * (N : ℝ) ^ γ) =
    C * ((N : ℝ) ^ β * Real.exp (-c * (N : ℝ) ^ γ)) by ring) ▸ hC.trans (by
      rwa [show max C 0 * ((k.factorial : ℝ) / c ^ k * (N : ℝ) ^ (-(1 : ℝ))) =
        max C 0 * (k.factorial : ℝ) / c ^ k * (N : ℝ) ^ (-(1 : ℝ)) by ring])

private lemma eventually_glob_hs_bounds {E₀ η₀ ηt ε Λm : ℝ}
    (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hηt1 : 1 ≤ ηt) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΛmp : 0 < Λm) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-1 + ε) ≤ η₀ ∧
      2 * (N : ℝ) ^ (-(4 : ℝ)) ≤ (N : ℝ) ^ (-1 + ε) / 4 ∧
      4 * (N : ℝ) ^ (-(4 : ℝ)) / ((N : ℝ) ^ (-1 + ε)) ^ 2 ≤
        min (min (Λm / 2) ((N : ℝ) ^ (-1 + ε) / 4))
          (min ((N : ℝ) ^ (-1 + ε) / (4 * Real.sqrt (E₀ + ηt))) ((N : ℝ)⁻¹ / (4 * (E₀ + ηt)))) := by
  have h5 := eventually_rpow_neg_le (C := 1) (α := 1 - ε) (δ := η₀) (by linarith) hη₀
  have h6 := eventually_rpow_neg_le (C := 8) (α := 3 + ε) (δ := 1) (by positivity) zero_lt_one
  have h7a := eventually_rpow_neg_le (C := 4) (α := 2 + 2 * ε) (δ := Λm / 2) (by positivity)
    (by positivity)
  have h7b := eventually_rpow_neg_le (C := 16 * Real.sqrt (E₀ + ηt) + 16) (α := 1 + 3 * ε)
    (δ := 1) (by positivity) zero_lt_one
  have h7c := eventually_rpow_neg_le (C := 16 * (E₀ + ηt)) (α := 1 + 2 * ε) (δ := 1)
    (by positivity) zero_lt_one
  filter_upwards [eventually_ge_atTop 1, h5, h6, h7a, h7b, h7c] with
    N hN1 hηm0 hhs1 hhs2a hhs2b hhs2c
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  refine ⟨?_, ?_, ?_⟩
  · rwa [one_mul, show -(1 - ε) = -1 + ε by ring] at hηm0
  · have heq : 8 * (N : ℝ) ^ (-(3 + ε)) = 4 * (2 * (N : ℝ) ^ (-(4 : ℝ))) /
        (N : ℝ) ^ (-1 + ε) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hNp.le,
        show 4 * (2 * (N : ℝ) ^ (-(4 : ℝ))) * (N : ℝ) ^ (-(-1 + ε)) =
          8 * ((N : ℝ) ^ (-(4 : ℝ)) * (N : ℝ) ^ (-(-1 + ε))) by ring,
        ← Real.rpow_add hNp]; congr 2; ring
    rw [heq, div_le_one (Real.rpow_pos_of_pos hNp _)] at hhs1; linarith
  · have hsq : ((N : ℝ) ^ (-1 + ε)) ^ 2 = (N : ℝ) ^ (-2 + 2 * ε) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNp.le]; congr 1; push_cast; ring
    have h4eq : 4 * (N : ℝ) ^ (-(4 : ℝ)) / ((N : ℝ) ^ (-1 + ε)) ^ 2 =
        4 * (N : ℝ) ^ (-(2 + 2 * ε)) := by
      rw [hsq, div_eq_mul_inv, ← Real.rpow_neg hNp.le, mul_assoc, ← Real.rpow_add hNp]
      congr 2; ring
    have hdiv (c a : ℝ) (hc : 0 < c) (h : 4 * c * (N : ℝ) ^ (-(2 + 2 * ε) - a) ≤ 1) :
        4 * (N : ℝ) ^ (-(2 + 2 * ε)) ≤ (N : ℝ) ^ a / c := by
      rw [le_div_iff₀ hc]
      exact (mul_rpow_le_of_mul_rpow_neg_le hNp (by
        rwa [show -(a - -(2 + 2 * ε)) = -(2 + 2 * ε) - a by ring])).trans_eq' (by ring) |>.trans_eq
        (one_mul _)
    rw [h4eq]; refine le_min (le_min hhs2a ?_) (le_min ?_ ?_)
    · exact hdiv 4 (-1 + ε) (by norm_num) (by
        rw [show -(2 + 2 * ε) - (-1 + ε) = -(1 + 3 * ε) by ring]
        exact (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (E₀ + ηt)] :
          (4 * 4 : ℝ) ≤ 16 * Real.sqrt (E₀ + ηt) + 16) (Real.rpow_nonneg hNp.le _)).trans hhs2b)
    · exact hdiv (4 * Real.sqrt (E₀ + ηt)) (-1 + ε) (by positivity) (by
        rw [show -(2 + 2 * ε) - (-1 + ε) = -(1 + 3 * ε) by ring]
        exact (mul_le_mul_of_nonneg_right (by linarith :
          4 * (4 * Real.sqrt (E₀ + ηt)) ≤ 16 * Real.sqrt (E₀ + ηt) + 16)
          (Real.rpow_nonneg hNp.le _)).trans hhs2b)
    · rw [← Real.rpow_neg_one]
      exact hdiv (4 * (E₀ + ηt)) (-1) (by positivity) (by
        rw [show 4 * (4 * (E₀ + ηt)) = 16 * (E₀ + ηt) by ring,
          show -(2 + 2 * ε) - -(1 : ℝ) = -(1 + 2 * ε) by ring]; exact hhs2c)

private lemma eventually_glob_C_bounds {ηt ζ γ : ℝ} {K : ℕ}
    (hηt1 : 1 ≤ ηt) (hζ : 0 < ζ) (hK1 : 1 ≤ K) (hγp : 0 < γ) (hγζ : 100 * (K : ℝ) * γ ≤ ζ) :
    ∀ᶠ N : ℕ in atTop,
      4 * (ηt + 2) * (N : ℝ) ^ (3 * (K : ℝ) * γ) * ((N : ℝ) * ηt) ^ (ζ / 16) ≤ (N : ℝ) ^ ζ / 2 ∧
      2880 * (48 * (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ) * ((N : ℝ) * ηt) ^ (ζ / 8)) ^ 2 * 2 ≤
        (N : ℝ) ^ ζ / 2 ∧
      2000 * (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ) * ((N : ℝ) * ηt) ^ (ζ / 8) ≤ (N : ℝ) ^ ζ / 2 := by
  have hK1' : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
  have h8 := eventually_rpow_neg_le (C := 4 * (ηt + 2) * ηt ^ (ζ / 16))
    (α := ζ - (3 * (K : ℝ) * γ + ζ / 16)) (δ := 1 / 2) (by nlinarith) (by norm_num)
  have h9 := eventually_rpow_neg_le (C := 2880 * 48 ^ 2 * 2 * ηt ^ (ζ / 4))
    (α := ζ - (2 * (6 * (K : ℝ) - 2) * γ + ζ / 4)) (δ := 1 / 2) (by nlinarith) (by norm_num)
  have h10 := eventually_rpow_neg_le (C := 2000 * ηt ^ (ζ / 8))
    (α := ζ - ((6 * (K : ℝ) - 2) * γ + ζ / 8)) (δ := 1 / 2) (by nlinarith) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, h8, h9, h10] with N hN1 hC1' hC2' hC3'
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  refine ⟨?_, ?_, ?_⟩
  · have hLHS : 4 * (ηt + 2) * (N : ℝ) ^ (3 * (K : ℝ) * γ) * ((N : ℝ) * ηt) ^ (ζ / 16) =
        4 * (ηt + 2) * ηt ^ (ζ / 16) * (N : ℝ) ^ (3 * (K : ℝ) * γ + ζ / 16) := by
      rw [Real.mul_rpow hNp.le (by linarith), Real.rpow_add hNp]; ring
    rw [hLHS]; exact (mul_rpow_le_of_mul_rpow_neg_le hNp hC1').trans_eq (by ring)
  · have hLHS : 2880 * (48 * (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ) *
        ((N : ℝ) * ηt) ^ (ζ / 8)) ^ 2 * 2 =
        2880 * 48 ^ 2 * 2 * ηt ^ (ζ / 4) *
          (N : ℝ) ^ (2 * (6 * (K : ℝ) - 2) * γ + ζ / 4) := by
      rw [Real.mul_rpow hNp.le (by linarith), mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hNp.le,
        ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hNp.le,
        ← Real.rpow_natCast (ηt ^ _) 2, ← Real.rpow_mul (by linarith),
        Real.rpow_add hNp,
        show (ζ / 8 : ℝ) * (2 : ℕ) = ζ / 4 by push_cast; ring,
        show (6 * (K : ℝ) - 2) * γ * (2 : ℕ) = 2 * (6 * (K : ℝ) - 2) * γ by push_cast; ring]
      ring
    rw [hLHS]; exact (mul_rpow_le_of_mul_rpow_neg_le hNp hC2').trans_eq (by ring)
  · have hLHS : 2000 * (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ) * ((N : ℝ) * ηt) ^ (ζ / 8) =
        2000 * ηt ^ (ζ / 8) * (N : ℝ) ^ ((6 * (K : ℝ) - 2) * γ + ζ / 8) := by
      rw [Real.mul_rpow hNp.le (by linarith), Real.rpow_add hNp]; ring
    rw [hLHS]; exact (mul_rpow_le_of_mul_rpow_neg_le hNp hC3').trans_eq (by ring)

private lemma eventually_glob_stage0_bounds
    {c₂ c₃ α B₀ M₀ Λm ε φ γ Cg dK : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (hαp : 0 < α) (hB₀ : 0 < B₀) (hM₀ : 1 ≤ M₀)
    (hΛmp : 0 < Λm) (hΛm1 : Λm ≤ 1) (hφ1 : φ < 1 / 2) (hγp : 0 < γ) (hγ1 : γ ≤ 1)
    (hγθ : 3 * γ / 2 < min (ε / 2) φ) :
    ∀ᶠ N : ℕ in atTop,
      100 * (c₂ + 1) * M₀ * ((N : ℝ) ^ (γ / 4)) ^ 2 *
        (Real.sqrt (2 / ((N : ℝ) * (N : ℝ) ^ (-1 + ε))) + B₀ * (N : ℝ) ^ (-φ) + (N : ℝ)⁻¹) ≤
        (N : ℝ) ^ (-γ) ∧
      (let Ψ₀ := (N : ℝ) ^ (-γ)
       let W₀ := (16 / α) * (Ψ₀ + 2 * c₃ / (N : ℝ))
       let R₀ := 2 * Ψ₀ + W₀ * Ψ₀ + 2 * W₀ ^ 2 + 2 * (c₃ / (N : ℝ)) * W₀ + 4 * (c₃ / (N : ℝ))
       max (5 * Real.sqrt R₀ + W₀) Ψ₀ ≤ Λm / 2) ∧
      (N : ℝ) ^ (-(dK + 2)) +
        Cg * (N : ℝ) ^ (10 : ℝ) * 16 * Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4)) ≤
        (N : ℝ) ^ (-dK) := by
  set θ : ℝ := min (ε / 2) φ
  have h11 := eventually_rpow_neg_le (C := 100 * (c₂ + 1) * M₀ * (2 + B₀ + 1))
    (α := -γ - (γ / 2 - θ)) (δ := 1) (by linarith) zero_lt_one
  have h12 := eventually_rpow_neg_le (C := 1) (α := γ) (δ := min (Λm / 2)
    ((Λm / (400 * (16 / α + 1) * (c₃ + 1))) ^ 2)) hγp (lt_min (by positivity) (by positivity))
  have h13a := eventually_rpow_neg_le (C := 1) (α := 2) (δ := 1 / 2) zero_lt_two (by norm_num)
  have h13b := eventually_rpow_mul_exp_neg_le (C := Cg * 16) (β := 10 + dK)
    (c := 1 / 40) (γ := γ / 4) (δ := 1 / 2) (by norm_num) (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, h11, h12, h13a, h13b] with N hN1 hΨ0' hΛ0' h13a' h13b'
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  refine ⟨?_, ?_, ?_⟩
  · have hNηm : (N : ℝ) * (N : ℝ) ^ (-1 + ε) = (N : ℝ) ^ ε := by
      rw [show (N : ℝ) * (N : ℝ) ^ (-1 + ε) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 + ε) by
        rw [Real.rpow_one], ← Real.rpow_add hNp]; congr 1; ring
    have hsq : Real.sqrt (2 / ((N : ℝ) * (N : ℝ) ^ (-1 + ε))) ≤ 2 * (N : ℝ) ^ (-θ) := by
      rw [hNηm, div_eq_mul_inv, Real.sqrt_mul zero_le_two, ← Real.rpow_neg hNp.le,
        Real.sqrt_eq_rpow ((N : ℝ) ^ (-ε)), ← Real.rpow_mul hNp.le]
      exact mul_le_mul (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
        (Real.rpow_le_rpow_of_exponent_le hN1' (by linarith [min_le_left (ε / 2) φ]))
        (Real.rpow_nonneg hNp.le _) zero_le_two
    have hBθ : B₀ * (N : ℝ) ^ (-φ) ≤ B₀ * (N : ℝ) ^ (-θ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1'
        (by linarith [min_le_right (ε / 2) φ])) hB₀.le
    have hIθ : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-θ) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1'
        (by linarith [min_le_right (ε / 2) φ])
    have hr2 : ((N : ℝ) ^ (γ / 4)) ^ 2 = (N : ℝ) ^ (γ / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNp.le]; congr 1; push_cast; ring
    rw [hr2]
    refine (mul_le_mul_of_nonneg_left (show Real.sqrt (2 / ((N : ℝ) * (N : ℝ) ^ (-1 + ε))) +
      B₀ * (N : ℝ) ^ (-φ) + (N : ℝ)⁻¹ ≤ (2 + B₀ + 1) * (N : ℝ) ^ (-θ) by linarith)
      (by positivity)).trans ?_
    have hLHS : 100 * (c₂ + 1) * M₀ * (N : ℝ) ^ (γ / 2) * ((2 + B₀ + 1) * (N : ℝ) ^ (-θ)) =
        100 * (c₂ + 1) * M₀ * (2 + B₀ + 1) * (N : ℝ) ^ (γ / 2 - θ) := by
      rw [sub_eq_add_neg, Real.rpow_add hNp]; ring
    rw [hLHS]; exact (mul_rpow_le_of_mul_rpow_neg_le hNp hΨ0').trans_eq (one_mul _)
  · dsimp only; set Ψ₀ := (N : ℝ) ^ (-γ); set W₀ := (16 / α) * (Ψ₀ + 2 * c₃ / (N : ℝ))
    set R₀ := 2 * Ψ₀ + W₀ * Ψ₀ + 2 * W₀ ^ 2 + 2 * (c₃ / (N : ℝ)) * W₀ + 4 * (c₃ / (N : ℝ))
    have hΨ0_le : Ψ₀ ≤ (Λm / (400 * (16 / α + 1) * (c₃ + 1))) ^ 2 := by
      simpa [Ψ₀] using hΛ0'.trans (min_le_right _ _)
    have hNinv : (N : ℝ)⁻¹ ≤ Ψ₀ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
    have hW0_le : W₀ ≤ (16 / α + 1) * (2 * c₃ + 1) * Ψ₀ := by
      dsimp only [W₀]; rw [div_eq_mul_inv (2 * c₃)]
      have h1 : 2 * c₃ * (N : ℝ)⁻¹ ≤ 2 * c₃ * Ψ₀ := mul_le_mul_of_nonneg_left hNinv (by positivity)
      have h2 : (16 / α) * (Ψ₀ + 2 * c₃ * (N : ℝ)⁻¹) ≤ (16 / α) * ((2 * c₃ + 1) * Ψ₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h2.trans ((mul_le_mul_of_nonneg_right (by linarith : 16 / α ≤ 16 / α + 1)
        (by positivity)).trans_eq (by ring))
    have hW0_sm : W₀ ≤ Λm / 4 := by
      have hsq_le : (Λm / (400 * (16 / α + 1) * (c₃ + 1))) ^ 2 ≤
          Λm / (400 * (16 / α + 1) * (c₃ + 1)) := by
        rw [sq]; refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ?_)
        have hA1 : 1 ≤ 16 / α + 1 := by linarith [show 0 < 16 / α by positivity]
        have hAC : 1 ≤ (16 / α + 1) * (c₃ + 1) := one_le_mul_of_one_le_of_one_le hA1 (by linarith)
        linarith only [hΛm1, hAC, show 400 * (16 / α + 1) * (c₃ + 1) =
          400 * ((16 / α + 1) * (c₃ + 1)) by ring]
      have h4 := mul_le_mul_of_nonneg_left (hΨ0_le.trans hsq_le)
        (by positivity : 0 ≤ (16 / α + 1) * (2 * c₃ + 1))
      have h5 : (16 / α + 1) * (2 * c₃ + 1) * (Λm / (400 * (16 / α + 1) * (c₃ + 1))) ≤
          Λm / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have hA := mul_pos (show 0 < 16 / α + 1 by positivity) hΛmp
        calc (16 / α + 1) * (2 * c₃ + 1) * Λm * 4
            = (16 / α + 1) * Λm * (4 * (2 * c₃ + 1)) := by ring
          _ ≤ (16 / α + 1) * Λm * (400 * (c₃ + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hc₃]) hA.le
          _ = Λm * (400 * (16 / α + 1) * (c₃ + 1)) := by ring
      linarith only [hW0_le, h4, h5]
    have hR0_le : R₀ ≤ (Λm / 20) ^ 2 := by
      have hW1 : W₀ ≤ 1 := hW0_sm.trans (by linarith only [hΛm1])
      have hR1 : R₀ ≤ (3 + 6 * c₃ + 2 * ((16 / α + 1) * (2 * c₃ + 1))) * Ψ₀ := by
        dsimp only [R₀]; rw [div_eq_mul_inv c₃]
        have hc3N : c₃ * (N : ℝ)⁻¹ ≤ c₃ * Ψ₀ := mul_le_mul_of_nonneg_left hNinv hc₃
        have hWW : W₀ ^ 2 ≤ W₀ := by rw [sq]; exact mul_le_of_le_one_right (by positivity) hW1
        have hWΨ : W₀ * Ψ₀ ≤ Ψ₀ := mul_le_of_le_one_left (by positivity) hW1
        have hc3W : c₃ * (N : ℝ)⁻¹ * W₀ ≤ c₃ * Ψ₀ :=
          (mul_le_of_le_one_right (by positivity) hW1).trans hc3N
        linarith only [hW0_le, hc3N, hWW, hWΨ, hc3W]
      refine hR1.trans ((mul_le_mul_of_nonneg_left hΨ0_le (by positivity)).trans ?_)
      have hnum : 3 + 6 * c₃ + 2 * ((16 / α + 1) * (2 * c₃ + 1)) ≤
          400 * ((16 / α + 1) * (c₃ + 1)) ^ 2 := by
        set A := 16 / α + 1; set C := c₃ + 1
        have hA1 : 1 ≤ A := by dsimp only [A]; linarith [show 0 < 16 / α by positivity]
        have hC1 : 1 ≤ C := by dsimp only [C]; linarith
        have hAC : 1 ≤ A * C := one_le_mul_of_one_le_of_one_le hA1 hC1
        have hAC2 : A * C ≤ (A * C) ^ 2 := le_self_pow₀ hAC (by norm_num)
        have hC_AC : C ≤ A * C := le_mul_of_one_le_left (by positivity) hA1
        have h1 : 3 + 6 * c₃ + 2 * (A * (2 * c₃ + 1)) = 3 + 6 * (C - 1) + 4 * (A * C) - 2 * A := by
          dsimp only [C]; ring
        linarith only [h1, hA1, hC1, hC_AC, hAC, hAC2]
      calc (3 + 6 * c₃ + 2 * ((16 / α + 1) * (2 * c₃ + 1))) *
            (Λm / (400 * (16 / α + 1) * (c₃ + 1))) ^ 2
          ≤ 400 * ((16 / α + 1) * (c₃ + 1)) ^ 2 *
            (Λm / (400 * (16 / α + 1) * (c₃ + 1))) ^ 2 :=
            mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
        _ = (Λm / 20) ^ 2 := by
            rw [div_pow, show (400 * (16 / α + 1) * (c₃ + 1)) ^ 2 =
                400 * ((16 / α + 1) * (c₃ + 1)) ^ 2 * 400 by ring,
              mul_div_assoc', mul_div_mul_left _ _
                (by positivity : 400 * ((16 / α + 1) * (c₃ + 1)) ^ 2 ≠ 0)]; ring
    have h5R : 5 * Real.sqrt R₀ ≤ Λm / 4 := by
      have := (Real.sqrt_le_sqrt hR0_le).trans_eq (Real.sqrt_sq (by positivity))
      linarith only [this]
    exact max_le (by linarith only [h5R, hW0_sm]) (by simpa [Ψ₀] using hΛ0'.trans (min_le_left _ _))
  · have ha : (N : ℝ) ^ (-(dK + 2)) ≤ (1 / 2) * (N : ℝ) ^ (-dK) := by
      have := mul_le_mul_of_nonneg_right h13a' (Real.rpow_nonneg hNp.le (-dK))
      rwa [one_mul, ← Real.rpow_add hNp, show -(2 : ℝ) + -dK = -(dK + 2) by ring] at this
    have hb : Cg * (N : ℝ) ^ (10 : ℝ) * 16 * Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4)) ≤
        (1 / 2) * (N : ℝ) ^ (-dK) := by
      have heq : (N : ℝ) ^ (10 : ℝ) = (N : ℝ) ^ (10 + dK) * (N : ℝ) ^ (-dK) := by
        rw [← Real.rpow_add hNp]; congr 1; ring
      rw [heq]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h13b' (by positivity))
    linarith only [ha, hb]

private lemma eventually_stage_prob_bound
    {E₀ ηt M₀ γ Cg d dK : ℝ} {pm Mb : ℕ}
    (hE₀ : 0 < E₀) (hηt1 : 1 ≤ ηt) (hM₀ : 1 ≤ M₀) (hγp : 0 < γ) (hCg_pos : 0 < Cg)
    (hdK : d ≤ dK) (hpm_exp : d + 10 ≤ 2 * (pm : ℝ) * γ)
    (hMb_ge : bootE2 pm + 8 ≤ Mb) (hMb15 : 15 ≤ Mb) :
    ∀ᶠ N : ℕ in atTop, bootStageProb N Cg E₀ ηt M₀ γ d dK pm Mb ≤ (N : ℝ) ^ (-d) := by
  set C1 := bootC1 pm M₀; set C2 := bootC2 pm E₀ ηt
  have hC1_nn : 0 ≤ C1 := by dsimp only [C1, bootC1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp only [C2, bootC2]; positivity
  have hp1 := eventually_rpow_neg_le (C := 2 + Cg * (1 + C1 * (2 : ℝ) ^ (4 * pm) + C2)) (α := 2)
    (δ := 1 / 2) zero_lt_two (by norm_num)
  have hp2 := eventually_rpow_mul_exp_neg_le (C := Cg * 16 * (1 + 1 + C2))
    (β := (Mb : ℝ) + 12 + d) (c := 1 / 40) (γ := γ / 4) (δ := 1 / 2)
    (by norm_num) (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hp1, hp2] with N hN1 hp1' hp2'
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  dsimp only [bootStageProb]; set pp := (N : ℝ) ^ (-(d + (Mb : ℝ) + 2))
  set ex := Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4))
  have hMb15' : (15 : ℝ) ≤ (Mb : ℝ) := by exact_mod_cast hMb15
  have hMb' : (8 : ℝ) + (bootE2 pm : ℝ) ≤ (Mb : ℝ) := by
    have : ((bootE2 pm + 8 : ℕ) : ℝ) ≤ (Mb : ℝ) := by exact_mod_cast hMb_ge
    push_cast at this ⊢; linarith
  have hr2 (a b c : ℝ) (h : a + b ≤ c) : (N : ℝ) ^ a * (N : ℝ) ^ b ≤ (N : ℝ) ^ c := by
    rw [← Real.rpow_add hNp]; exact Real.rpow_le_rpow_of_exponent_le hN1' h
  have hr3 (a b c e : ℝ) (h : a + b + c ≤ e) :
      (N : ℝ) ^ a * ((N : ℝ) ^ b * (N : ℝ) ^ c) ≤ (N : ℝ) ^ e := by
    rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
    exact Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
  have h1 : (N : ℝ) ^ (-(dK + 2)) ≤ (N : ℝ) ^ (-(d + 2)) :=
    Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
  have h2 : pp ≤ (N : ℝ) ^ (-(d + 2)) :=
    Real.rpow_le_rpow_of_exponent_le hN1' (by linarith [Nat.cast_nonneg (α := ℝ) Mb])
  have h3 := mul_le_mul_of_nonneg_left (hr3 8 7 (-(d + (Mb : ℝ) + 2)) (-(d + 2)) (by linarith))
    hCg_pos.le
  have h4 := mul_le_mul_of_nonneg_left (hr2 8 (-(2 * (pm : ℝ) * γ)) (-(d + 2)) (by linarith))
    (by positivity : 0 ≤ Cg * C1 * (2 : ℝ) ^ (4 * pm))
  have h5 := mul_le_mul_of_nonneg_left
    (hr3 8 (bootE2 pm : ℝ) (-(d + (Mb : ℝ) + 2)) (-(d + 2)) (by linarith))
    (by positivity : 0 ≤ Cg * C2)
  have hpoly : (2 + Cg * (1 + C1 * (2 : ℝ) ^ (4 * pm) + C2)) * (N : ℝ) ^ (-(d + 2)) ≤
      (1 / 2) * (N : ℝ) ^ (-d) := by
    have := mul_le_mul_of_nonneg_right hp1' (Real.rpow_nonneg hNp.le (-d))
    rwa [mul_assoc, ← Real.rpow_add hNp, show -(2 : ℝ) + -d = -(d + 2) by ring] at this
  have ha1 := mul_le_mul_of_nonneg_left
    (hr2 8 2 ((Mb : ℝ) + 12) (by linarith [Nat.cast_nonneg (α := ℝ) Mb]))
    (by positivity : 0 ≤ Cg * 16 * ex)
  have ha2 := mul_le_mul_of_nonneg_left (hr3 8 7 2 ((Mb : ℝ) + 12) (by linarith))
    (by positivity : 0 ≤ Cg * 16 * ex)
  have ha3 := mul_le_mul_of_nonneg_left (hr3 8 (bootE2 pm : ℝ) 2 ((Mb : ℝ) + 12) (by linarith))
    (by positivity : 0 ≤ Cg * 16 * C2 * ex)
  have hexp_all : Cg * 16 * (1 + 1 + C2) * (N : ℝ) ^ ((Mb : ℝ) + 12) * ex ≤
      (1 / 2) * (N : ℝ) ^ (-d) := by
    have heq : (N : ℝ) ^ ((Mb : ℝ) + 12) = (N : ℝ) ^ ((Mb : ℝ) + 12 + d) * (N : ℝ) ^ (-d) := by
      rw [← Real.rpow_add hNp]; congr 1; ring
    rw [heq]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hp2' (by positivity))
  have hsplit : (N : ℝ) ^ (-(dK + 2)) + pp +
      Cg * (N : ℝ) ^ (8 : ℝ) * (16 * (N : ℝ) ^ (2 : ℝ) * ex +
        (N : ℝ) ^ (7 : ℝ) * (pp + 16 * (N : ℝ) ^ (2 : ℝ) * ex) +
        C1 * (2 : ℝ) ^ (4 * pm) * (N : ℝ) ^ (-(2 * (pm : ℝ) * γ)) +
        C2 * (N : ℝ) ^ (bootE2 pm : ℝ) * (pp + 16 * (N : ℝ) ^ (2 : ℝ) * ex)) =
      ((N : ℝ) ^ (-(dK + 2)) + pp + Cg * ((N : ℝ) ^ (8 : ℝ) * ((N : ℝ) ^ (7 : ℝ) * pp)) +
        Cg * C1 * (2 : ℝ) ^ (4 * pm) * ((N : ℝ) ^ (8 : ℝ) * (N : ℝ) ^ (-(2 * (pm : ℝ) * γ))) +
        Cg * C2 * ((N : ℝ) ^ (8 : ℝ) * ((N : ℝ) ^ (bootE2 pm : ℝ) * pp))) +
      (Cg * 16 * ex * ((N : ℝ) ^ (8 : ℝ) * (N : ℝ) ^ (2 : ℝ)) +
        Cg * 16 * ex * ((N : ℝ) ^ (8 : ℝ) * ((N : ℝ) ^ (7 : ℝ) * (N : ℝ) ^ (2 : ℝ))) +
        Cg * 16 * C2 * ex *
          ((N : ℝ) ^ (8 : ℝ) * ((N : ℝ) ^ (bootE2 pm : ℝ) * (N : ℝ) ^ (2 : ℝ)))) := by ring
  linarith only [hsplit, h1, h2, h3, h4, h5, hpoly, ha1, ha2, ha3, hexp_all,
    show (2 + Cg * (1 + C1 * (2 : ℝ) ^ (4 * pm) + C2)) * (N : ℝ) ^ (-(d + 2)) =
      (N : ℝ) ^ (-(d + 2)) + (N : ℝ) ^ (-(d + 2)) + Cg * (N : ℝ) ^ (-(d + 2)) +
      Cg * C1 * (2 : ℝ) ^ (4 * pm) * (N : ℝ) ^ (-(d + 2)) +
      Cg * C2 * (N : ℝ) ^ (-(d + 2)) by ring,
    show Cg * 16 * (1 + 1 + C2) * (N : ℝ) ^ ((Mb : ℝ) + 12) * ex =
      Cg * 16 * ex * (N : ℝ) ^ ((Mb : ℝ) + 12) + Cg * 16 * ex * (N : ℝ) ^ ((Mb : ℝ) + 12) +
      Cg * 16 * C2 * ex * (N : ℝ) ^ ((Mb : ℝ) + 12) by ring]

private lemma eventually_stage_all_bounds
    {c₂ c₃ α B₀ E₀ ηt M₀ Λm ε φ γ θ D Cg : ℝ} {K : ℕ}
    (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (hαp : 0 < α) (hE₀ : 0 < E₀)
    (hηt1 : 1 ≤ ηt) (hM₀ : 1 ≤ M₀) (hΛmp : 0 < Λm) (hK1 : 1 ≤ K) (hγp : 0 < γ)
    (hγε : 100 * (K : ℝ) * γ ≤ ε) (hγφ : 100 * (K : ℝ) * γ ≤ φ) (hθ : θ = min (ε / 2) φ)
    (hCg_pos : 0 < Cg) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Finset.range K,
      let d := bootD D γ (K - (s + 1))
      let pm := bootPm d γ
      (100 * (c₂ + 1) * M₀ * 4 * (N : ℝ) ^ (γ / 2) ≤ (N : ℝ) ^ γ) ∧
      (M₀ ≤ (N : ℝ) ^ γ) ∧
      (6 ≤ (N : ℝ) ^ γ) ∧
      ((N : ℝ) ^ ((3 * (K : ℝ) + 2) * γ) * (3 + B₀) * (N : ℝ) ^ (-θ) ≤
        min (Λm / 2) (min ((16 * ((pm : ℝ) + 2) * M₀)⁻¹)
          ((4 * (1 + 32 / α + 2 * c₂ + 2 * c₃ + 64 * c₃ / α))⁻¹))) ∧
      ((2 * (pm : ℝ) + 1) * c₂ * M₀ ≤ (N : ℝ) ^ (1 / 2 : ℝ)) ∧
      ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2) ≤ (N : ℝ) ^ γ) ∧
      (bootKres α c₂ c₃ M₀ E₀ ηt ≤ (N : ℝ) ^ γ) ∧
      (bootStageProb N Cg E₀ ηt M₀ γ d (bootD D γ K) pm (bootM pm) ≤ (N : ℝ) ^ (-d)) := by
  refine Filter.eventually_all_finset (Finset.range K) |>.mpr fun s _ ↦ ?_
  set d := bootD D γ (K - (s + 1)); set pm := bootPm d γ; set Mb := bootM pm
  have hpm_sp := bootPm_spec (d := d) hγp
  have hMb_ge : bootE2 pm + 8 ≤ Mb := by dsimp only [Mb, bootM, bootE2]; nlinarith
  have hMb15 : 15 ≤ Mb := Nat.le_trans (by decide : 15 ≤ 20) (Nat.le_add_right 20 _)
  have hK1' : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
  have hθγ : 0 < θ - (3 * (K : ℝ) + 2) * γ := by
    have h1 : (3 * (K : ℝ) + 2) * γ ≤ 5 * (K : ℝ) * γ := by nlinarith
    rw [hθ, sub_pos]; exact lt_min (by linarith) (by linarith)
  have ha := eventually_rpow_neg_le (C := 100 * (c₂ + 1) * M₀ * 4) (α := γ / 2) (δ := 1)
    (by positivity) zero_lt_one
  have hb := eventually_rpow_neg_le (C := max M₀ (max 6 (max ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2))
    (bootKres α c₂ c₃ M₀ E₀ ηt)))) (α := γ) (δ := 1) hγp zero_lt_one
  have hc := eventually_rpow_neg_le (C := 3 + B₀) (α := θ - (3 * (K : ℝ) + 2) * γ)
    (δ := min (Λm / 2) (min ((16 * ((pm : ℝ) + 2) * M₀)⁻¹)
      ((4 * (1 + 32 / α + 2 * c₂ + 2 * c₃ + 64 * c₃ / α))⁻¹))) hθγ
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hd := eventually_rpow_neg_le (C := (2 * (pm : ℝ) + 1) * c₂ * M₀) (α := 1 / 2) (δ := 1)
    (by norm_num) zero_lt_one
  have hp := eventually_stage_prob_bound hE₀ hηt1 hM₀ hγp hCg_pos
    (bootD_mono (Nat.sub_le K (s + 1))) hpm_sp.2 hMb_ge hMb15
  filter_upwards [eventually_ge_atTop 1, ha, hb, hc, hd, hp] with N hN1 ha' hb' hc' hd' hp'
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hγm (C : ℝ) (hC : C ≤ max M₀ (max 6 (max ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2))
      (bootKres α c₂ c₃ M₀ E₀ ηt)))) : C ≤ (N : ℝ) ^ γ := by
    have h1 := (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hNp.le _)).trans hb'
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNp.le γ)
    rwa [one_mul, mul_assoc, ← Real.rpow_add hNp, neg_add_cancel, Real.rpow_zero, mul_one] at h2
  refine ⟨(mul_rpow_le_of_mul_rpow_neg_le hNp (by
      rwa [show -(γ - γ / 2) = -(γ / 2) by ring])).trans_eq (one_mul _),
    hγm _ (le_max_left _ _), hγm _ ((le_max_left _ _).trans (le_max_right _ _)), ?_, ?_,
    hγm _ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    hγm _ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)), hp'⟩
  · refine le_trans (le_of_eq ?_) hc'
    rw [mul_comm ((N : ℝ) ^ _), mul_assoc, ← Real.rpow_add hNp]; congr 2; ring
  · have := mul_le_mul_of_nonneg_right hd' (Real.rpow_nonneg hNp.le (1 / 2 : ℝ))
    rwa [one_mul, mul_assoc, ← Real.rpow_add hNp, neg_add_cancel, Real.rpow_zero, mul_one] at this

private lemma stage_summand_le {N pm : ℕ} {E₀ ηt M₀ B γ ηg Ψ pp : ℝ} {z : ℂ}
    (hN1 : (1 : ℝ) ≤ N) (hE₀ : 0 < E₀) (hηt1 : 1 ≤ ηt)
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hγp : 0 < γ) (hηgp : 0 < ηg)
    (hηinv : ηg⁻¹ ≤ (N : ℝ)) (hzn : ‖z‖ ≤ E₀ + ηt) (hΨpos : 0 < Ψ)
    (hΨlo : (Real.sqrt (N : ℝ))⁻¹ ≤ Ψ) (hpp : 0 ≤ pp) :
    let Dd := 2 + ηg⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / ηg
    let r := (N : ℝ) ^ (γ / 4)
    let pg := pp + 16 * (N : ℝ) ^ 2 * Real.exp (-r / 40)
    let t := (N : ℝ) ^ γ * Ψ ^ 2
    16 * (N : ℝ) ^ 2 * Real.exp (-r / 40) + ((N : ℝ) ^ (-(7 : ℝ)))⁻¹ * pg +
      (((2 * (pm : ℝ)) ^ (2 * pm + 1) * (8 * (pm : ℝ) + 6) ^ (4 * pm ^ 2) *
        (4 * (2 * M₀ + 2) ^ (8 * pm + 5)) ^ (2 * pm)) * (2 * Ψ) ^ (4 * pm) +
       ((2 * (pm : ℝ)) ^ (2 * pm + 1) * (8 * (pm : ℝ) + 6) ^ (4 * pm ^ 2) *
        (8 * Dd ^ (8 * pm + 5)) ^ (2 * pm)) * pg) / t ^ (2 * pm) ≤
      16 * (N : ℝ) ^ (2 : ℝ) * Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4)) +
      (N : ℝ) ^ (7 : ℝ) * (pp + 16 * (N : ℝ) ^ (2 : ℝ) *
        Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4))) +
      bootC1 pm M₀ * (2 : ℝ) ^ (4 * pm) * (N : ℝ) ^ (-(2 * (pm : ℝ) * γ)) +
      bootC2 pm E₀ ηt * (N : ℝ) ^ (bootE2 pm : ℝ) *
        (pp + 16 * (N : ℝ) ^ (2 : ℝ) * Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4))) := by
  dsimp only; have hNp : (0 : ℝ) < N := by linarith
  have hDd : 2 + ηg⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / ηg ≤
      (2 + 1 + 1 + (E₀ + ηt) + 1) * (N : ℝ) ^ 2 := by
    have hB2 : B ^ 2 ≤ 1 := by rw [sq]; exact (mul_le_of_le_one_left hB0 hB1).trans hB1
    have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hNp.le hN1
    have h1sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := hN1.trans hNsq
    have hdiv : (N : ℝ) * B ^ 2 / ηg ≤ (N : ℝ) ^ 2 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hB2 hNp.le |>.trans_eq (mul_one _))
        hηinv (by positivity) hNp.le).trans_eq (sq _).symm
    have hE : E₀ + ηt ≤ (E₀ + ηt) * (N : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) h1sq
    linarith only [hηinv, hB1, hzn, hNsq, h1sq, hdiv, hE]
  have htlo : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ γ * Ψ ^ 2 := by
    have h2 : (N : ℝ)⁻¹ ≤ Ψ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hΨlo 2
      rwa [inv_pow, Real.sq_sqrt hNp.le] at this
    exact h2.trans (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hN1 hγp.le))
  have hex_eq : Real.exp (-((N : ℝ) ^ (γ / 4)) / 40) =
      Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4)) := by congr 1; ring
  have hN2_eq : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_two (N : ℝ)).symm
  have hτ_eq : ((N : ℝ) ^ (-(7 : ℝ)))⁻¹ = (N : ℝ) ^ (7 : ℝ) := by
    rw [Real.rpow_neg hNp.le, inv_inv]
  rw [hex_eq, hN2_eq, hτ_eq, add_div, ← add_assoc]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · dsimp only [bootC1]
    rw [mul_div_assoc, mul_pow 2 Ψ (4 * pm), show (2 : ℝ) ^ (4 * pm) * Ψ ^ (4 * pm) /
        ((N : ℝ) ^ γ * Ψ ^ 2) ^ (2 * pm) = (2 : ℝ) ^ (4 * pm) * (N : ℝ) ^ (-(2 * (pm : ℝ) * γ)) by
      rw [mul_pow, ← pow_mul, show 2 * (2 * pm) = 4 * pm by ring,
        mul_div_mul_right _ _ (pow_pos hΨpos _).ne', ← Real.rpow_natCast ((N : ℝ) ^ γ),
        ← Real.rpow_mul hNp.le, Real.rpow_neg hNp.le, div_eq_mul_inv, mul_comm γ]
      congr 2; push_cast; ring, ← mul_assoc]
  · dsimp only [bootC2, bootE2]; rw [mul_div_assoc]
    have hDpow : (8 * (2 + ηg⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / ηg) ^ (8 * pm + 5)) ^ (2 * pm) ≤
        (8 * (2 + 1 + 1 + (E₀ + ηt) + 1) ^ (8 * pm + 5)) ^ (2 * pm) *
          (N : ℝ) ^ (2 * (2 * pm * (8 * pm + 5))) := by
      have h1 := pow_le_pow_left₀ (by positivity) hDd (8 * pm + 5)
      rw [mul_pow, ← pow_mul] at h1
      have h2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)) (2 * pm)
      refine h2.trans_eq ?_
      rw [show 8 * ((2 + 1 + 1 + (E₀ + ηt) + 1) ^ (8 * pm + 5) *
        (N : ℝ) ^ (2 * (8 * pm + 5))) = (8 * (2 + 1 + 1 + (E₀ + ηt) + 1) ^ (8 * pm + 5)) *
          (N : ℝ) ^ (2 * (8 * pm + 5)) by ring, mul_pow, ← pow_mul]
      congr 2; ring
    have htinv : (((N : ℝ) ^ γ * Ψ ^ 2) ^ (2 * pm))⁻¹ ≤ (N : ℝ) ^ (2 * pm) := by
      have h1 := inv_anti₀ (pow_pos (by positivity) (2 * pm))
        (pow_le_pow_left₀ (by positivity) htlo (2 * pm))
      rwa [inv_pow, inv_inv] at h1
    have hpg_nn : 0 ≤ pp + 16 * (N : ℝ) ^ (2 : ℝ) *
        Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4)) := by positivity
    rw [div_eq_mul_inv (pp + _), ← mul_assoc, mul_right_comm _ (pp + _)]
    refine mul_le_mul_of_nonneg_right ?_ hpg_nn
    have hC_nn : 0 ≤ (2 * (pm : ℝ)) ^ (2 * pm + 1) * (8 * (pm : ℝ) + 6) ^ (4 * pm ^ 2) := by
      positivity
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hDpow hC_nn) htinv (by positivity)
      (by positivity)
    refine hstep.trans_eq ?_
    rw [Real.rpow_natCast (N : ℝ) (2 * (2 * pm * (8 * pm + 5)) + 2 * pm), pow_add]; ring

private lemma stage_par_sqΓ_bound {s N : ℕ} {c₂ M₀ B γ Λm ηg im_z Φ_val Λs_val : ℝ}
    (hN1 : (1 : ℝ) ≤ N) (hc₂ : 0 < c₂) (hM₀ : 1 ≤ M₀) (hB0 : 0 ≤ B)
    (hγp : 0 < γ) (hγh : γ ≤ 1 / 2) (hM0γ : M₀ ≤ (N : ℝ) ^ γ) (hΛm0 : 0 ≤ Λm) (hΛm1 : Λm ≤ 1)
    (hηgp : 0 < ηg) (him0 : 0 ≤ im_z)
    (hΦ_eq : Φ_val = Real.sqrt (im_z / ((N : ℝ) * ηg)) + ((N : ℝ) * ηg)⁻¹ + B)
    (hΦ_lo : M₀⁻¹ * (Real.sqrt (N : ℝ))⁻¹ ≤ Φ_val)
    (hΛ_eq : Λs_val = match s with
      | 0 => Λm
      | s' + 1 => (N : ℝ) ^ (3 * ((s' + 1 : ℕ) : ℝ) * γ) *
          (Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s' + 1))))
    (h100 : 100 * (c₂ + 1) * M₀ * 4 * (N : ℝ) ^ (γ / 2) ≤ (N : ℝ) ^ γ) :
    100 * (c₂ + 1) * M₀ * ((N : ℝ) ^ (γ / 4)) ^ 2 *
      (Real.sqrt ((im_z + 2 * Λs_val) / ((N : ℝ) * ηg)) + B + (N : ℝ)⁻¹) ≤
      (N : ℝ) ^ ((3 * (s : ℝ) + 1) * γ) * (Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s + 1))) := by
  have hNp : (0 : ℝ) < N := by linarith
  have hΦnn : 0 ≤ Φ_val := by rw [hΦ_eq]; positivity
  have hΛnn : 0 ≤ Λs_val := by cases s <;> (dsimp only at hΛ_eq; rw [hΛ_eq]; positivity)
  have h1 : Real.sqrt ((im_z + 2 * Λs_val) / ((N : ℝ) * ηg)) ≤
      Real.sqrt (im_z / ((N : ℝ) * ηg)) + Real.sqrt (2 * Λs_val / ((N : ℝ) * ηg)) := by
    rw [add_div]; exact sqrt_add_le (by positivity) (by positivity)
  have h2 : Real.sqrt (2 * Λs_val / ((N : ℝ) * ηg)) ≤
      2 * (N : ℝ) ^ (3 * (s : ℝ) * γ) * (Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s + 1))) := by
    cases s with
    | zero =>
        dsimp only at hΛ_eq; rw [hΛ_eq]
        have hΛ1 : 2 * Λm ≤ 2 := by linarith
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h3 : Real.sqrt (2 * Λm / ((N : ℝ) * ηg)) ≤ 2 * ((N : ℝ) * ηg) ^ (-uExp 1) := by
          refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hΛ1 (by positivity))).trans ?_
          rw [div_eq_mul_inv, Real.sqrt_mul zero_le_two, Real.sqrt_inv,
            Real.sqrt_eq_rpow ((N : ℝ) * ηg), ← Real.rpow_neg (by positivity)]
          have hu1 : -uExp 1 = -(1 / 2) := by dsimp only [uExp]; norm_num
          rw [hu1]; exact mul_le_mul_of_nonneg_right hsq2 (by positivity)
        simp only [Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, mul_one]; linarith
    | succ s' =>
        dsimp only at hΛ_eq; rw [hΛ_eq]
        have hN1s : 1 ≤ (N : ℝ) ^ (3 * ((s' + 1 : ℕ) : ℝ) * γ) :=
          Real.one_le_rpow hN1 (by positivity)
        have hsqN : Real.sqrt ((N : ℝ) ^ (3 * ((s' + 1 : ℕ) : ℝ) * γ)) ≤
            (N : ℝ) ^ (3 * ((s' + 1 : ℕ) : ℝ) * γ) := by
          rw [Real.sqrt_le_left (Real.rpow_nonneg hNp.le _), sq]
          exact le_mul_of_one_le_right (Real.rpow_nonneg hNp.le _) hN1s
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        rw [show 2 * ((N : ℝ) ^ (3 * ((s' + 1 : ℕ) : ℝ) * γ) *
            (Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s' + 1)))) / ((N : ℝ) * ηg) =
            (2 * (N : ℝ) ^ (3 * ((s' + 1 : ℕ) : ℝ) * γ)) *
            (Φ_val / ((N : ℝ) * ηg) + ((N : ℝ) * ηg) ^ (-uExp (s' + 1)) / ((N : ℝ) * ηg)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
        have ha : Real.sqrt (Φ_val / ((N : ℝ) * ηg)) ≤ Φ_val := by
          have hΦg : ((N : ℝ) * ηg)⁻¹ ≤ Φ_val := by
            rw [hΦ_eq]; linarith [Real.sqrt_nonneg (im_z / ((N : ℝ) * ηg))]
          rw [div_eq_mul_inv]
          exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΦg hΦnn)).trans_eq
            (Real.sqrt_mul_self hΦnn)
        have hb : Real.sqrt (((N : ℝ) * ηg) ^ (-uExp (s' + 1)) / ((N : ℝ) * ηg)) =
            ((N : ℝ) * ηg) ^ (-uExp (s' + 2)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity),
            Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1; have := uExp_succ (s' + 1); linarith
        have hab : Real.sqrt (Φ_val / ((N : ℝ) * ηg) +
            ((N : ℝ) * ηg) ^ (-uExp (s' + 1)) / ((N : ℝ) * ηg)) ≤
            Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s' + 2)) :=
          (sqrt_add_le (by positivity) (by positivity)).trans (by rw [hb]; linarith)
        exact mul_le_mul (mul_le_mul hsq2 hsqN (Real.sqrt_nonneg _) zero_le_two) hab
          (Real.sqrt_nonneg _) (by positivity)
  have hN3s : 1 ≤ (N : ℝ) ^ (3 * (s : ℝ) * γ) := Real.one_le_rpow hN1 (by positivity)
  have h1_le : Real.sqrt (im_z / ((N : ℝ) * ηg)) + B + (N : ℝ)⁻¹ ≤ 2 * Φ_val := by
    have hM_sq : M₀ ≤ Real.sqrt (N : ℝ) :=
      hM0γ.trans ((Real.rpow_le_rpow_of_exponent_le hN1 hγh).trans_eq (Real.sqrt_eq_rpow _).symm)
    have hI_Φ : (N : ℝ)⁻¹ ≤ Φ_val := by
      have h1' : (N : ℝ)⁻¹ ≤ M₀⁻¹ * (Real.sqrt (N : ℝ))⁻¹ := by
        rw [← mul_inv]; refine inv_anti₀ (by positivity) ?_
        exact (mul_le_mul_of_nonneg_right hM_sq (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt hNp.le)
      exact h1'.trans hΦ_lo
    rw [hΦ_eq]; linarith [show 0 ≤ ((N : ℝ) * ηg)⁻¹ by positivity]
  have h2Φ : 2 * Φ_val ≤
      2 * (N : ℝ) ^ (3 * (s : ℝ) * γ) * (Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s + 1))) := by
    have hA : Φ_val ≤ Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s + 1)) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
    exact (mul_le_mul_of_nonneg_left hA zero_le_two).trans
      ((le_mul_of_one_le_right (by positivity) hN3s).trans_eq (by ring))
  have hsqΓ : Real.sqrt ((im_z + 2 * Λs_val) / ((N : ℝ) * ηg)) + B + (N : ℝ)⁻¹ ≤
      4 * (N : ℝ) ^ (3 * (s : ℝ) * γ) * (Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s + 1))) := by
    linarith only [h1, h2, h1_le, h2Φ]
  have hr2 : ((N : ℝ) ^ (γ / 4)) ^ 2 = (N : ℝ) ^ (γ / 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNp.le]; congr 1; push_cast; ring
  rw [hr2]
  refine (mul_le_mul_of_nonneg_left hsqΓ (by positivity)).trans ?_
  have heq : 100 * (c₂ + 1) * M₀ * (N : ℝ) ^ (γ / 2) *
      (4 * (N : ℝ) ^ (3 * (s : ℝ) * γ) * (Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s + 1)))) =
      (100 * (c₂ + 1) * M₀ * 4 * (N : ℝ) ^ (γ / 2)) * (N : ℝ) ^ (3 * (s : ℝ) * γ) *
        (Φ_val + ((N : ℝ) * ηg) ^ (-uExp (s + 1))) := by ring
  rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right h100 (Real.rpow_nonneg hNp.le _)).trans_eq (by
    rw [← Real.rpow_add hNp]; congr 1; ring)

private lemma stage_par_R_bound {N : ℕ} {α c₂ c₃ M₀ E₀ ηt B γ ηg Ψ : ℝ} {z : ℂ}
    (hN1 : (1 : ℝ) ≤ N) (hαp : 0 < α) (hαle : α ≤ 1 / 2) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (hM₀ : 1 ≤ M₀) (hE₀ : 0 < E₀) (hηt1 : 1 ≤ ηt) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hγp : 0 < γ) (hηgp : 0 < ηg) (hηinv : ηg⁻¹ ≤ (N : ℝ)) (hzn : ‖z‖ ≤ E₀ + ηt)
    (hΨpos : 0 < Ψ) (hΨ1 : Ψ ≤ 1) (hΨlo : (Real.sqrt (N : ℝ))⁻¹ ≤ Ψ)
    (hNinv_Ψ2 : (N : ℝ)⁻¹ ≤ M₀ ^ 2 * Ψ ^ 2) (hNinv_Ψ : (N : ℝ)⁻¹ ≤ Ψ)
    (hΨEr : Ψ ≤ (4 * (1 + 32 / α + 2 * c₂ + 2 * c₃ + 64 * c₃ / α))⁻¹)
    (hWγ : (16 / α) * (1 + 2 * c₃ * M₀ ^ 2) ≤ (N : ℝ) ^ γ)
    (hRγ : bootKres α c₂ c₃ M₀ E₀ ηt ≤ (N : ℝ) ^ γ) :
    let W := (16 / α) * (Ψ + 2 * c₃ / (N : ℝ))
    let ΔY := 2 * Ψ + 2 * (c₂ / (N : ℝ))
    let Er := Ψ + 2 * (c₂ / (N : ℝ)) + 2 * W + 2 * (c₃ / (N : ℝ))
    let DY := B + 2 * ‖z‖ + ((N : ℝ) * B ^ 2 + c₂) / ηg
    let t := (N : ℝ) ^ γ * Ψ ^ 2
    let Δa := (M₀ + 1) ^ 2 * t + (2 * M₀ + 3) * Er * (8 * ΔY) + 4 * ΔY ^ 2 + 4 * M₀ * Ψ ^ 2 +
      2 * (c₂ / (N : ℝ)) + ((2 * M₀ + 3) * Er * (2 * ηg⁻¹) + ηg⁻¹ * DY ^ 2) * (N : ℝ) ^ (-(7 : ℝ))
    Er ≤ 1 / 4 ∧ W ≤ (N : ℝ) ^ γ * Ψ ∧
      2 * Δa + W * Ψ + 2 * W ^ 2 + 2 * (c₃ / (N : ℝ)) * W + 4 * (c₃ / (N : ℝ)) ≤
        (N : ℝ) ^ (2 * γ) * Ψ ^ 2 := by
  dsimp only; have hNp : (0 : ℝ) < N := by linarith
  set W := (16 / α) * (Ψ + 2 * c₃ / (N : ℝ))
  set ΔY := 2 * Ψ + 2 * (c₂ / (N : ℝ))
  set Er := Ψ + 2 * (c₂ / (N : ℝ)) + 2 * W + 2 * (c₃ / (N : ℝ))
  set DY := B + 2 * ‖z‖ + ((N : ℝ) * B ^ 2 + c₂) / ηg
  have hΨ2_le : Ψ ^ 2 ≤ Ψ := by rw [sq]; exact mul_le_of_le_one_right hΨpos.le hΨ1
  have hNinv_MΨ : (N : ℝ)⁻¹ ≤ M₀ ^ 2 * Ψ :=
    hNinv_Ψ2.trans (mul_le_mul_of_nonneg_left hΨ2_le (sq_nonneg M₀))
  have hW_Ψ : W ≤ (16 / α) * (1 + 2 * c₃ * M₀ ^ 2) * Ψ := by
    dsimp only [W]; rw [div_eq_mul_inv (2 * c₃)]
    have hc3Ψ : 2 * c₃ * (N : ℝ)⁻¹ ≤ 2 * c₃ * M₀ ^ 2 * Ψ :=
      (mul_le_mul_of_nonneg_left hNinv_MΨ (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (by linarith only [hc3Ψ] :
      Ψ + 2 * c₃ * (N : ℝ)⁻¹ ≤ (1 + 2 * c₃ * M₀ ^ 2) * Ψ) (by positivity)).trans_eq (by ring)
  have hW_le : W ≤ (N : ℝ) ^ γ * Ψ := hW_Ψ.trans (mul_le_mul_of_nonneg_right hWγ hΨpos.le)
  have hEr_le : Er ≤ 1 / 4 := by
    set CEr : ℝ := 1 + 32 / α + 2 * c₂ + 2 * c₃ + 64 * c₃ / α
    have hCEr : 0 < CEr := by positivity
    have h1 : Er ≤ CEr * Ψ := by
      dsimp only [Er, W, CEr]; rw [div_eq_mul_inv c₂, div_eq_mul_inv (2 * c₃), div_eq_mul_inv c₃]
      have hc2' : c₂ * (N : ℝ)⁻¹ ≤ c₂ * Ψ := mul_le_mul_of_nonneg_left hNinv_Ψ hc₂.le
      have hc3' : c₃ * (N : ℝ)⁻¹ ≤ c₃ * Ψ := mul_le_mul_of_nonneg_left hNinv_Ψ hc₃
      have hc3α : (64 * c₃ / α) * (N : ℝ)⁻¹ ≤ (64 * c₃ / α) * Ψ :=
        mul_le_mul_of_nonneg_left hNinv_Ψ (by positivity)
      have h2W : 2 * ((16 / α) * (Ψ + 2 * c₃ * (N : ℝ)⁻¹)) =
          (32 / α) * Ψ + (64 * c₃ / α) * (N : ℝ)⁻¹ := by ring
      linarith only [hc2', hc3', hc3α, h2W]
    have h3 : CEr * (4 * CEr)⁻¹ = 1 / 4 := by field_simp [hCEr.ne']
    exact h1.trans ((mul_le_mul_of_nonneg_left hΨEr hCEr.le).trans_eq h3)
  have hDY_le : DY ≤ (1 + 2 * (E₀ + ηt) + 1 + c₂) * (N : ℝ) ^ 2 := by
    have hB2 : B ^ 2 ≤ 1 := by rw [sq]; exact (mul_le_of_le_one_left hB0 hB1).trans hB1
    have h1sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hN1 hN1
    have hdiv : ((N : ℝ) * B ^ 2 + c₂) / ηg ≤ (1 + c₂) * (N : ℝ) ^ 2 := by
      rw [div_eq_mul_inv]
      have hnum : (N : ℝ) * B ^ 2 + c₂ ≤ (1 + c₂) * (N : ℝ) := by
        have hNB : (N : ℝ) * B ^ 2 ≤ (N : ℝ) := mul_le_of_le_one_right hNp.le hB2
        have hc2N : c₂ ≤ c₂ * (N : ℝ) := le_mul_of_one_le_right hc₂.le hN1
        linarith only [hNB, hc2N]
      exact (mul_le_mul hnum hηinv (by positivity) (by positivity)).trans_eq (by ring)
    have hE : 2 * (E₀ + ηt) ≤ 2 * (E₀ + ηt) * (N : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by linarith only [hE₀, hηt1]) h1sq
    dsimp only [DY]; linarith only [hB1, hzn, h1sq, hdiv, hE]
  have hτ_bd : ((2 * M₀ + 3) * Er * (2 * ηg⁻¹) + ηg⁻¹ * DY ^ 2) * (N : ℝ) ^ (-(7 : ℝ)) ≤
      ((2 * M₀ + 3) * 2 + (1 + 2 * (E₀ + ηt) + 1 + c₂) ^ 2) * Ψ ^ 2 := by
    have hN57 : (N : ℝ) ^ 5 * (N : ℝ) ^ (-(7 : ℝ)) ≤ Ψ ^ 2 := by
      have h1 : (N : ℝ) ^ 5 * (N : ℝ) ^ (-(7 : ℝ)) = (N : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_add hNp]; norm_num
      have h2 : (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have h3 : (N : ℝ)⁻¹ ≤ Ψ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hΨlo 2
        rwa [inv_pow, Real.sq_sqrt hNp.le] at this
      linarith only [h1, h2, h3]
    have hEr1 : Er ≤ 1 := hEr_le.trans (by norm_num)
    have hN15 : (N : ℝ) ≤ (N : ℝ) ^ 5 := le_self_pow₀ hN1 (by norm_num)
    have h1 : (2 * M₀ + 3) * Er * (2 * ηg⁻¹) ≤ (2 * M₀ + 3) * 2 * (N : ℝ) ^ 5 := by
      calc (2 * M₀ + 3) * Er * (2 * ηg⁻¹)
          ≤ (2 * M₀ + 3) * 1 * (2 * (N : ℝ) ^ 5) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hEr1 (by positivity))
              (by linarith only [hηinv, hN15]) (by positivity) (by positivity)
        _ = (2 * M₀ + 3) * 2 * (N : ℝ) ^ 5 := by ring
    have h2 : ηg⁻¹ * DY ^ 2 ≤ (1 + 2 * (E₀ + ηt) + 1 + c₂) ^ 2 * (N : ℝ) ^ 5 := by
      have hDY2 : DY ^ 2 ≤ (1 + 2 * (E₀ + ηt) + 1 + c₂) ^ 2 * (N : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (by dsimp only [DY]; positivity) hDY_le 2
        rwa [mul_pow, ← pow_mul] at this
      exact (mul_le_mul hηinv hDY2 (sq_nonneg _) hNp.le).trans_eq (by ring)
    calc ((2 * M₀ + 3) * Er * (2 * ηg⁻¹) + ηg⁻¹ * DY ^ 2) * (N : ℝ) ^ (-(7 : ℝ))
        ≤ (((2 * M₀ + 3) * 2 + (1 + 2 * (E₀ + ηt) + 1 + c₂) ^ 2) * (N : ℝ) ^ 5) *
            (N : ℝ) ^ (-(7 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (Real.rpow_nonneg hNp.le _)
      _ = ((2 * M₀ + 3) * 2 + (1 + 2 * (E₀ + ηt) + 1 + c₂) ^ 2) *
            ((N : ℝ) ^ 5 * (N : ℝ) ^ (-(7 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN57 (by positivity)
  have hΔY : ΔY ≤ (2 + 2 * c₂ * M₀ ^ 2) * Ψ := by
    dsimp only [ΔY]; rw [div_eq_mul_inv c₂]
    have h1 : c₂ * (N : ℝ)⁻¹ ≤ c₂ * M₀ ^ 2 * Ψ :=
      (mul_le_mul_of_nonneg_left hNinv_MΨ hc₂.le).trans_eq (by ring)
    linarith only [h1]
  have hErΨ : Er ≤ (1 + 2 * c₂ * M₀ ^ 2 + 2 * ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) +
      2 * c₃ * M₀ ^ 2) * Ψ := by
    dsimp only [Er]; rw [div_eq_mul_inv c₂, div_eq_mul_inv c₃]
    have h1 : c₂ * (N : ℝ)⁻¹ ≤ c₂ * M₀ ^ 2 * Ψ :=
      (mul_le_mul_of_nonneg_left hNinv_MΨ hc₂.le).trans_eq (by ring)
    have h2 : c₃ * (N : ℝ)⁻¹ ≤ c₃ * M₀ ^ 2 * Ψ :=
      (mul_le_mul_of_nonneg_left hNinv_MΨ hc₃).trans_eq (by ring)
    linarith only [h1, h2, hW_Ψ]
  have hNγ1 : 1 ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN1 hγp.le
  have ht2 : (2 * M₀ + 3) * Er * (8 * ΔY) ≤
      (2 * M₀ + 3) * (8 * (2 + 2 * c₂ * M₀ ^ 2)) * ((N : ℝ) ^ γ * Ψ ^ 2) := by
    have hEr_Nγ : Er ≤ (N : ℝ) ^ γ * Ψ := by
      have hC_le : 1 + 2 * c₂ * M₀ ^ 2 + 2 * ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) +
          2 * c₃ * M₀ ^ 2 ≤ (N : ℝ) ^ γ := by
        have hA : 1 ≤ (16 / α) * (1 + 2 * c₃ * M₀ ^ 2) :=
          one_le_mul_of_one_le_of_one_le (by rw [le_div_iff₀ hαp]; linarith only [hαle])
            (by linarith only [show 0 ≤ 2 * c₃ * M₀ ^ 2 by positivity])
        have hA2 : (16 / α) * (1 + 2 * c₃ * M₀ ^ 2) ≤ ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) ^ 2 :=
          le_self_pow₀ hA (by norm_num)
        dsimp only [bootKres] at hRγ
        linarith only [hRγ, hM₀, hA, hA2, show 0 ≤ (M₀ + 1) ^ 2 by positivity,
          show 0 ≤ (2 * M₀ + 3) * (8 * (2 + 2 * c₂ * M₀ ^ 2)) by positivity,
          show 0 ≤ 4 * (2 + 2 * c₂ * M₀ ^ 2) ^ 2 by positivity,
          show 0 ≤ (2 * M₀ + 3) * 2 + (1 + 2 * (E₀ + ηt) + 1 + c₂) ^ 2 by positivity,
          show 0 ≤ 2 * c₃ * M₀ ^ 2 * ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) by positivity,
          show 0 ≤ c₂ * M₀ ^ 2 by positivity, show 0 ≤ c₃ * M₀ ^ 2 by positivity]
      exact hErΨ.trans (mul_le_mul_of_nonneg_right hC_le hΨpos.le)
    have hprod := mul_le_mul hEr_Nγ hΔY (by dsimp only [ΔY]; positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (2 * M₀ + 3) * 8)).trans_eq'
      (by ring) |>.trans_eq (by ring)
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hW2 : W ^ 2 ≤ ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) ^ 2 * Ψ ^ 2 :=
    (pow_le_pow_left₀ hW_nn hW_Ψ 2).trans_eq (mul_pow _ _ 2)
  have hΔY2 : ΔY ^ 2 ≤ (2 + 2 * c₂ * M₀ ^ 2) ^ 2 * Ψ ^ 2 :=
    (pow_le_pow_left₀ (by dsimp only [ΔY]; positivity) hΔY 2).trans_eq (mul_pow _ _ 2)
  have hc2N : c₂ / (N : ℝ) ≤ c₂ * M₀ ^ 2 * Ψ ^ 2 := by
    rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left hNinv_Ψ2 hc₂.le).trans_eq (by ring)
  have hc3N' : c₃ / (N : ℝ) ≤ c₃ * M₀ ^ 2 * Ψ ^ 2 := by
    rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left hNinv_Ψ2 hc₃).trans_eq (by ring)
  have hWΨ : W * Ψ ≤ (16 / α) * (1 + 2 * c₃ * M₀ ^ 2) * Ψ ^ 2 :=
    (mul_le_mul_of_nonneg_right hW_Ψ hΨpos.le).trans_eq (by ring)
  have hc3W : (c₃ / (N : ℝ)) * W ≤
      c₃ * M₀ ^ 2 * ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) * Ψ ^ 2 := by
    have h1 : (c₃ / (N : ℝ)) * W ≤ (c₃ * M₀ ^ 2 * Ψ ^ 2) *
        ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2) * Ψ) :=
      mul_le_mul hc3N' hW_Ψ hW_nn (by positivity)
    have hΨ3 : Ψ ^ 2 * Ψ ≤ Ψ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hΨ1
    exact h1.trans ((mul_le_mul_of_nonneg_left hΨ3 (by positivity :
      0 ≤ c₃ * M₀ ^ 2 * ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)))).trans_eq' (by ring))
  have hR_sum : 2 * ((M₀ + 1) ^ 2 * ((N : ℝ) ^ γ * Ψ ^ 2) + (2 * M₀ + 3) * Er * (8 * ΔY) +
      4 * ΔY ^ 2 + 4 * M₀ * Ψ ^ 2 + 2 * (c₂ / (N : ℝ)) +
      ((2 * M₀ + 3) * Er * (2 * ηg⁻¹) + ηg⁻¹ * DY ^ 2) * (N : ℝ) ^ (-(7 : ℝ))) +
      W * Ψ + 2 * W ^ 2 + 2 * (c₃ / (N : ℝ)) * W + 4 * (c₃ / (N : ℝ)) ≤
      (N : ℝ) ^ γ * ((N : ℝ) ^ γ * Ψ ^ 2) := by
    set X := (N : ℝ) ^ γ * Ψ ^ 2
    have hle1 (C : ℝ) (hC : 0 ≤ C) : C * Ψ ^ 2 ≤ C * X :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hNγ1) hC
    have hcoef := mul_le_mul_of_nonneg_right hRγ (by positivity : 0 ≤ X)
    dsimp only [bootKres] at hcoef
    linarith only [ht2, hΔY2, hc2N, hτ_bd, hWΨ, hW2, hc3W, hc3N', hcoef,
      hle1 (4 * (2 + 2 * c₂ * M₀ ^ 2) ^ 2) (by positivity), hle1 (4 * M₀) (by positivity),
      hle1 (2 * c₂ * M₀ ^ 2) (by positivity),
      hle1 ((2 * M₀ + 3) * 2 + (1 + 2 * (E₀ + ηt) + 1 + c₂) ^ 2) (by positivity),
      hle1 ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) (by positivity),
      hle1 (2 * ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2)) ^ 2) (by positivity),
      hle1 (2 * c₃ * M₀ ^ 2 * ((16 / α) * (1 + 2 * c₃ * M₀ ^ 2))) (by positivity),
      hle1 (4 * c₃ * M₀ ^ 2) (by positivity)]
  refine ⟨hEr_le, hW_le, hR_sum.trans_eq ?_⟩
  rw [← mul_assoc, ← Real.rpow_add hNp]; congr 2; ring

private lemma strongLocal_stage_step {Ω : Type*} [MeasurableSpace Ω]
    {N K ME Mη s : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ B₀ B E₀ ηm ηt hs Rop M₀ Λm γ θ D Cg : ℝ} {Eg ηg : ℕ → ℝ}
    (hNpos : 0 < N) (hsK : s < K) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hreal : IsRealSymmetricEnsemble H) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (hB₀ : 0 < B₀) (hBpos : 0 < B) (hB1 : B ≤ 1) (hbd : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    (hE₀ : 0 < E₀) (hηmp : 0 < ηm) (hNηm : 1 ≤ (N : ℝ) * ηm) (hηt1 : 1 ≤ ηt) (hhsp : 0 ≤ hs)
    (hRop : 0 ≤ Rop) (hM₀ : 1 ≤ M₀) (hγp : 0 < γ) (hγh : γ ≤ 1 / 2)
    (hNα : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (hc₃N : c₃ / (N : ℝ) ≤ 1) (hΛmp : 0 < Λm)
    (hΛl : Λm ≤ min (min c₁ (1 / 2) / 48) ((4 * M₀)⁻¹))
    (htΛ : (Rop + 1) / ηt ^ 2 ≤ Λm) (htD : (Rop + 1) / ηt ^ 2 ≤ ηt / 2)
    (hhsΛ : 2 * hs / ηm ^ 2 ≤ Λm / 2) (hhsD : 2 * hs / ηm ^ 2 ≤ ηm / 4)
    (hEg_abs : ∀ k, |Eg k| ≤ E₀) (hη0_eq : ηg 0 = ηt)
    (hηr : ∀ j ≤ Mη, ηm ≤ ηg j ∧ ηg j ≤ ηt)
    (hηd : ∀ j < Mη, ηg (j + 1) ≤ ηg j ∧ ηg j - ηg (j + 1) ≤ hs)
    (hm_lo : ∀ k ≤ ME, ∀ j ≤ Mη,
      M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) (⟨Eg k, ηg j⟩ : ℂ)‖)
    (hgrid_card : ((ME : ℝ) + 1) * ((Mη : ℝ) + 1) ≤ Cg * (N : ℝ) ^ (8 : ℝ))
    (hop_pr : P.real {ω | Rop < ‖H ω‖} ≤ (N : ℝ) ^ (-(bootD D γ K + 2)))
    (hΦ_lo : ∀ k j, j ≤ Mη → M₀⁻¹ * (Real.sqrt (N : ℝ))⁻¹ ≤ stageΦ N B Eg ηg k j)
    (hΦu_hi : ∀ s' k j, j ≤ Mη → 1 ≤ s' →
      stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-uExp s') ≤ (3 + B₀) * (N : ℝ) ^ (-θ))
    (hmax_s : ∀ k j,
      max (5 * Real.sqrt (stageR N B γ Eg ηg s k j) + stageW N B γ Eg ηg s k j)
        (stageΨ N B γ Eg ηg s k j) ≤ stageΛ N Λm B γ Eg ηg (s + 1) k j)
    (h100 : 100 * (c₂ + 1) * M₀ * 4 * (N : ℝ) ^ (γ / 2) ≤ (N : ℝ) ^ γ)
    (hM0γ : M₀ ≤ (N : ℝ) ^ γ)
    (hup : (N : ℝ) ^ ((3 * (K : ℝ) + 2) * γ) * (3 + B₀) * (N : ℝ) ^ (-θ) ≤
      min (Λm / 2) (min ((16 * ((bootPm (bootD D γ (K - (s + 1))) γ : ℝ) + 2) * M₀)⁻¹)
        ((4 * (1 + 32 / min c₁ (1 / 2) + 2 * c₂ + 2 * c₃ +
          64 * c₃ / min c₁ (1 / 2)))⁻¹)))
    (hpmN : (2 * (bootPm (bootD D γ (K - (s + 1))) γ : ℝ) + 1) * c₂ * M₀ ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hWγ : (16 / min c₁ (1 / 2)) * (1 + 2 * c₃ * M₀ ^ 2) ≤ (N : ℝ) ^ γ)
    (hRγ : bootKres (min c₁ (1 / 2)) c₂ c₃ M₀ E₀ ηt ≤ (N : ℝ) ^ γ)
    (hpr_bd : bootStageProb N Cg E₀ ηt M₀ γ (bootD D γ (K - (s + 1))) (bootD D γ K)
      (bootPm (bootD D γ (K - (s + 1))) γ) (bootM (bootPm (bootD D γ (K - (s + 1))) γ)) ≤
      (N : ℝ) ^ (-bootD D γ (K - (s + 1))))
    (hprev : P.real {ω | ∃ k ≤ ME, ∃ j ≤ Mη, ∃ a b : Fin N,
      stageΛ N Λm B γ Eg ηg s k j < ‖(H ω - (⟨Eg k, ηg j⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨Eg k, ηg j⟩ else 0)‖} ≤
      (N : ℝ) ^ (-bootD D γ (K - s))) :
    P.real {ω | ∃ k ≤ ME, ∃ j ≤ Mη, let z : ℂ := ⟨Eg k, ηg j⟩
      (∃ a b : Fin N, max (5 * Real.sqrt (stageR N B γ Eg ηg s k j) + stageW N B γ Eg ηg s k j)
        (stageΨ N B γ Eg ηg s k j) < ‖(H ω - z • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖) ∨
      5 * Real.sqrt (stageR N B γ Eg ηg s k j) <
        ‖((N : ℂ)⁻¹ * ∑ a : Fin N, (H ω - z • 1)⁻¹ a a) -
          resolventTransform (semicircleReal 0 1) z‖ ∨
      20 * stageR N B γ Eg ηg s k j / ‖semicircleStabilityDenom 0 1 z‖ <
        ‖((N : ℂ)⁻¹ * ∑ a : Fin N, (H ω - z • 1)⁻¹ a a) -
          resolventTransform (semicircleReal 0 1) z‖} ≤
      (N : ℝ) ^ (-bootD D γ (K - (s + 1))) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hNpos
  set α : ℝ := min c₁ (1 / 2)
  have hαp : 0 < α := lt_min hc₁ (by norm_num)
  have hαle : α ≤ 1 / 2 := min_le_right _ _
  have hΛm1 : Λm ≤ 1 := (hΛl.trans (min_le_left _ _)).trans (by linarith only [hαle])
  set d := bootD D γ (K - (s + 1)); set pm := bootPm d γ; set Mb := bootM pm
  set pp := (N : ℝ) ^ (-(d + (Mb : ℝ) + 2))
  have hKs : K - s = (K - (s + 1)) + 1 := by omega
  have hpp_eq : (N : ℝ) ^ (-bootD D γ (K - s)) = pp := by rw [hKs]; rfl
  rw [hpp_eq] at hprev
  have hpm1 : 1 ≤ pm := (bootPm_spec hγp).1
  have hr1 : 1 ≤ (N : ℝ) ^ (γ / 4) := Real.one_le_rpow hN1 (by positivity)
  have hΛs_le (k : ℕ) (_ : k ≤ ME) (j : ℕ) (hj : j ≤ Mη) :
      0 ≤ stageΛ N Λm B γ Eg ηg s k j ∧ stageΛ N Λm B γ Eg ηg s k j ≤ Λm := by
    cases s with
    | zero => exact ⟨hΛmp.le, le_rfl⟩
    | succ s' =>
        have hηgp : 0 < ηg j := hηmp.trans_le (hηr j hj).1
        have hnn : 0 ≤ stageΛ N Λm B γ Eg ηg (s' + 1) k j := by
          dsimp only [stageΛ, stageΦ]; positivity
        refine ⟨hnn, ?_⟩
        have h1 := mul_le_mul_of_nonneg_left (hΦu_hi (s' + 1) k j hj (Nat.succ_pos s'))
          (Real.rpow_nonneg hNp.le (3 * ((s' + 1 : ℕ) : ℝ) * γ))
        have h2 : (N : ℝ) ^ (3 * ((s' + 1 : ℕ) : ℝ) * γ) ≤ (N : ℝ) ^ ((3 * (K : ℝ) + 2) * γ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (mul_le_mul_of_nonneg_right
            (by linarith only [show ((s' + 1 : ℕ) : ℝ) ≤ (K : ℝ) by exact_mod_cast hsK.le]) hγp.le)
        have h3 : (N : ℝ) ^ (3 * ((s' + 1 : ℕ) : ℝ) * γ) * ((3 + B₀) * (N : ℝ) ^ (-θ)) ≤
            (N : ℝ) ^ ((3 * (K : ℝ) + 2) * γ) * (3 + B₀) * (N : ℝ) ^ (-θ) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (by positivity)) (Real.rpow_nonneg hNp.le _)
        exact (h1.trans h3).trans ((hup.trans (min_le_left _ _)).trans (by linarith only [hΛmp]))
  have hRm (k : ℕ) (_ : k ≤ ME) (j : ℕ) (hj : j < Mη) :
      stageR N B γ Eg ηg s k j ≤ stageR N B γ Eg ηg s k (j + 1) := by
    have hηgp : 0 < ηg j := hηmp.trans_le (hηr j hj.le).1
    have hη1 : 0 < ηg (j + 1) := hηmp.trans_le (hηr (j + 1) hj).1
    have hηle : ηg (j + 1) ≤ ηg j := (hηd j hj).1
    have hΦm : stageΦ N B Eg ηg k j ≤ stageΦ N B Eg ηg k (j + 1) := by
      dsimp only [stageΦ]
      have h1 : (resolventTransform (semicircleReal 0 1) (⟨Eg k, ηg j⟩ : ℂ)).im /
          ((N : ℝ) * ηg j) ≤
          (resolventTransform (semicircleReal 0 1) (⟨Eg k, ηg (j + 1)⟩ : ℂ)).im /
            ((N : ℝ) * ηg (j + 1)) := by
        rw [show _ / ((N : ℝ) * ηg j) = (_ / ηg j) * (N : ℝ)⁻¹ by
              rw [div_eq_mul_inv, mul_inv]; ring,
          show _ / ((N : ℝ) * ηg (j + 1)) = (_ / ηg (j + 1)) * (N : ℝ)⁻¹ by
            rw [div_eq_mul_inv, mul_inv]; ring]
        exact mul_le_mul_of_nonneg_right (strongLocal_im_msc_div_im_anti (Eg k) hη1 hηle)
          (inv_nonneg.mpr hNp.le)
      have h2 : ((N : ℝ) * ηg j)⁻¹ ≤ ((N : ℝ) * ηg (j + 1))⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hηle hNp.le)
      linarith only [Real.sqrt_le_sqrt h1, h2]
    have hum : ((N : ℝ) * ηg j) ^ (-uExp (s + 1)) ≤ ((N : ℝ) * ηg (j + 1)) ^ (-uExp (s + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_left hηle hNp.le)
        (by linarith only [(uExp_mem (s + 1)).1])
    have hΨm : stageΨ N B γ Eg ηg s k j ≤ stageΨ N B γ Eg ηg s k (j + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add hΦm hum) (Real.rpow_nonneg hNp.le _)
    have hΨnn : 0 ≤ stageΨ N B γ Eg ηg s k j := by dsimp only [stageΨ, stageΦ]; positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΨnn hΨm 2) (Real.rpow_nonneg hNp.le _)
  have hΨlo_all (k j : ℕ) (hj : j ≤ Mη) :
      (Real.sqrt (N : ℝ))⁻¹ ≤ stageΨ N B γ Eg ηg s k j := by
    have h1 : M₀ ≤ (N : ℝ) ^ ((3 * (s : ℝ) + 1) * γ) := hM0γ.trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (le_mul_of_one_le_left hγp.le
        (by linarith only [Nat.cast_nonneg (α := ℝ) s])))
    have hηgp : 0 < ηg j := hηmp.trans_le (hηr j hj).1
    exact (mul_le_mul h1 ((hΦ_lo k j hj).trans (le_add_of_nonneg_right
      (Real.rpow_nonneg (by positivity) _))) (by positivity) (by positivity)).trans_eq'
      (by rw [← mul_assoc, mul_inv_cancel₀ (by linarith only [hM₀]), one_mul])
  have hηinv_all (j : ℕ) (hj : j ≤ Mη) : (ηg j)⁻¹ ≤ (N : ℝ) := by
    have hηgp : 0 < ηg j := hηmp.trans_le (hηr j hj).1
    have hNη1 : 1 ≤ (N : ℝ) * ηg j := hNηm.trans (mul_le_mul_of_nonneg_left (hηr j hj).1 hNp.le)
    rw [inv_le_iff_one_le_mul₀ hηgp]; linarith only [hNη1]
  have hzn_all (k j : ℕ) (hj : j ≤ Mη) : ‖(⟨Eg k, ηg j⟩ : ℂ)‖ ≤ E₀ + ηt := by
    have hηgp : 0 < ηg j := hηmp.trans_le (hηr j hj).1
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp only [abs_of_pos hηgp]; linarith only [hEg_abs k, (hηr j hj).2])
  have hboot := strongLocal_grid_bootstrap_step (τp := (N : ℝ) ^ (-(7 : ℝ))) (pm := pm)
    (r := (N : ℝ) ^ (γ / 4)) (Λp := stageΛ N Λm B γ Eg ηg s) (Ψf := stageΨ N B γ Eg ηg s)
    (Wf := stageW N B γ Eg ηg s) (Rf := stageR N B γ Eg ηg s) (tf := stageT N B γ Eg ηg s)
    hNpos hW hreal hBpos hB1 hbd hM₀ hηmp hNηm hηt1 hhsp hRop hpm1
    (Real.rpow_pos_of_pos hNp _) hNα hc₃N hΛmp.le hΛl htΛ htD hhsΛ hhsD hr1 hη0_eq hηr hηd
    hm_lo hΛs_le hprev hRm (fun k _ j hj ↦ ?_)
  · refine hboot.trans ((add_le_add (add_le_add hop_pr le_rfl) ?_).trans hpr_bd)
    set U := 16 * (N : ℝ) ^ (2 : ℝ) * Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4)) +
      (N : ℝ) ^ (7 : ℝ) * (pp + 16 * (N : ℝ) ^ (2 : ℝ) *
        Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4))) +
      bootC1 pm M₀ * (2 : ℝ) ^ (4 * pm) * (N : ℝ) ^ (-(2 * (pm : ℝ) * γ)) +
      bootC2 pm E₀ ηt * (N : ℝ) ^ (bootE2 pm : ℝ) *
        (pp + 16 * (N : ℝ) ^ (2 : ℝ) * Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4)))
    refine (Finset.sum_le_sum (g := fun _ ↦ U) fun p _ ↦ ?_).trans ?_
    · have hj := Nat.lt_succ_iff.mp p.2.isLt
      exact stage_summand_le hN1 hE₀ hηt1 hBpos.le hB1 hγp (hηmp.trans_le (hηr _ hj).1)
        (hηinv_all _ hj) (hzn_all _ _ hj) ((by positivity : 0 < (Real.sqrt (N : ℝ))⁻¹).trans_le
          (hΨlo_all _ _ hj)) (hΨlo_all _ _ hj) (Real.rpow_nonneg hNp.le _)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]; push_cast
      have hUnn : 0 ≤ U := by dsimp only [U, bootC1, bootC2]; positivity
      exact mul_le_mul_of_nonneg_right hgrid_card hUnn
  · dsimp only
    have hηgp : 0 < ηg j := hηmp.trans_le (hηr j hj).1
    have hΨlo := hΨlo_all k j hj
    have hΨpos : 0 < stageΨ N B γ Eg ηg s k j :=
      (by positivity : 0 < (Real.sqrt (N : ℝ))⁻¹).trans_le hΨlo
    have hN1s : 1 ≤ (N : ℝ) ^ ((3 * (s : ℝ) + 1) * γ) := Real.one_le_rpow hN1 (by positivity)
    have hΦΨ : stageΦ N B Eg ηg k j ≤ stageΨ N B γ Eg ηg s k j :=
      (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)).trans
        (le_mul_of_one_le_left (by dsimp only [stageΦ]; positivity) hN1s)
    have hNinv_Ψ2 : (N : ℝ)⁻¹ ≤ M₀ ^ 2 * (stageΨ N B γ Eg ηg s k j) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) ((hΦ_lo k j hj).trans hΦΨ) 2
      rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt hNp.le] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M₀)
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (by linarith only [hM₀])), one_mul] at h3
    have hNinv_Ψ : (N : ℝ)⁻¹ ≤ stageΨ N B γ Eg ηg s k j :=
      (inv_anti₀ (Real.sqrt_pos.mpr hNp) (by
        rw [Real.sqrt_le_left hNp.le, sq]; exact le_mul_of_one_le_right hNp.le hN1)).trans hΨlo
    have hΨhi : stageΨ N B γ Eg ηg s k j ≤
        (N : ℝ) ^ ((3 * (K : ℝ) + 2) * γ) * (3 + B₀) * (N : ℝ) ^ (-θ) := by
      have h1 : (N : ℝ) ^ ((3 * (s : ℝ) + 1) * γ) ≤ (N : ℝ) ^ ((3 * (K : ℝ) + 2) * γ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (mul_le_mul_of_nonneg_right
          (by linarith only [show (s : ℝ) ≤ K by exact_mod_cast hsK.le]) hγp.le)
      refine (mul_le_mul h1 (hΦu_hi (s + 1) k j hj (Nat.succ_pos s))
        (by dsimp only [stageΦ]; positivity) (Real.rpow_nonneg hNp.le _)).trans_eq (by ring)
    have hΨ1 : stageΨ N B γ Eg ηg s k j ≤ 1 :=
      hΨhi.trans ((hup.trans (min_le_left _ _)).trans (by linarith only [hΛm1]))
    have hp1 := stage_par_sqΓ_bound (s := s) (Λs_val := stageΛ N Λm B γ Eg ηg s k j)
      hN1 hc₂ hM₀ hBpos.le hγp hγh hM0γ hΛmp.le hΛm1 hηgp
      (im_resolventTransform_semicircleReal_pos hηgp).le rfl (hΦ_lo k j hj)
      (by cases s <;> rfl) h100
    have hp3 : stageΨ N B γ Eg ηg s k j ≤ (16 * ((pm : ℝ) + 2) * M₀)⁻¹ :=
      hΨhi.trans ((hup.trans (min_le_right _ _)).trans (min_le_left _ _))
    have hp4 : (2 * (pm : ℝ) + 1) * (c₂ / (N : ℝ)) ≤ stageΨ N B γ Eg ηg s k j := by
      have h1 : (2 * (pm : ℝ) + 1) * (c₂ / (N : ℝ)) ≤ M₀⁻¹ * (Real.sqrt (N : ℝ))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_assoc, ← mul_inv, ← one_div (M₀ * _), le_div_iff₀ (by positivity)]
        have : (2 * (pm : ℝ) + 1) * c₂ * M₀ ≤ Real.sqrt (N : ℝ) := by rwa [Real.sqrt_eq_rpow]
        have h2 := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg (N : ℝ))
        rw [Real.mul_self_sqrt hNp.le] at h2
        rw [show (2 * (pm : ℝ) + 1) * c₂ * (N : ℝ)⁻¹ * (M₀ * Real.sqrt (N : ℝ)) =
          ((2 * (pm : ℝ) + 1) * c₂ * M₀ * Real.sqrt (N : ℝ)) * (N : ℝ)⁻¹ by ring,
          mul_inv_le_iff₀ hNp]; linarith only [h2]
      exact h1.trans ((hΦ_lo k j hj).trans hΦΨ)
    obtain ⟨hEr_le, hW_le', hR_le⟩ := stage_par_R_bound hN1 hαp hαle hc₂ hc₃ hM₀ hE₀ hηt1
      hBpos.le hB1 hγp hηgp (hηinv_all j hj) (hzn_all k j hj) hΨpos hΨ1 hΨlo hNinv_Ψ2 hNinv_Ψ
      (hΨhi.trans ((hup.trans (min_le_right _ _)).trans (min_le_right _ _))) hWγ hRγ
    have hW_eq : (N : ℝ) ^ γ * stageΨ N B γ Eg ηg s k j = stageW N B γ Eg ηg s k j := by
      dsimp only [stageΨ, stageW]; rw [← mul_assoc, ← Real.rpow_add hNp]; congr 2; ring
    have hclose : max (5 * Real.sqrt (stageR N B γ Eg ηg s k j) + stageW N B γ Eg ηg s k j)
        (stageΨ N B γ Eg ηg s k j) ≤ Λm / 2 := by
      have hΛ_half : stageΛ N Λm B γ Eg ηg (s + 1) k j ≤ Λm / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (hΦu_hi (s + 1) k j hj (Nat.succ_pos s))
          (Real.rpow_nonneg hNp.le (3 * ((s + 1 : ℕ) : ℝ) * γ))
        have h2 : (N : ℝ) ^ (3 * ((s + 1 : ℕ) : ℝ) * γ) ≤ (N : ℝ) ^ ((3 * (K : ℝ) + 2) * γ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (mul_le_mul_of_nonneg_right
            (by linarith only [show ((s + 1 : ℕ) : ℝ) ≤ (K : ℝ) by exact_mod_cast hsK]) hγp.le)
        refine (h1.trans ?_).trans (hup.trans (min_le_left _ _))
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (by positivity)) (Real.rpow_nonneg hNp.le _)
      exact (hmax_s k j).trans hΛ_half
    exact ⟨hp1, hΨlo, hp3, hp4, by dsimp only [stageT]; positivity, hEr_le, hW_eq ▸ hW_le',
      hR_le, by dsimp only [stageR]; positivity, hclose⟩

end StrongLocalLawHelpers
/-- Uniform strong local semicircle law for bounded real symmetric asymptotic Wigner matrices on
the optimal spectral domain `|z.re| ≤ E₀`, `N^(-1 + ε) ≤ z.im ≤ η₀`. Exports simultaneously:
1. Entrywise bound `N^ζ (√(Im m_sc(z) / (N η)) + (N η)⁻¹ + B)`.
2. Universal averaged bound `N^ζ ((N η)⁻¹ + B² / ‖sD z‖)`.
3. Sharp outside-spectrum (`2 < |z.re|`) averaged bound
   `N^ζ ((N (|E| - 2))⁻¹ + ((N η)² √(|E| - 2))⁻¹ + B² / √(|E| - 2))`. -/
theorem strong_local_semicircle_law_bounded
    {c₁ c₂ c₃ φ B₀ E₀ η₀ ε ζ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) (hB₀ : 0 < B₀)
    (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {H : Ω → Matrix (Fin N) (Fin N) ℂ} {B : ℝ},
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ →
        IsRealSymmetricEnsemble H →
        B ≤ B₀ * (N : ℝ) ^ (-φ) →
        (∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B) →
        P.real {ω | ∃ z : ℂ, |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-1 + ε) ≤ z.im ∧ z.im ≤ η₀ ∧
          ((∃ a b : Fin N, (N : ℝ) ^ ζ *
            (Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
              ((N : ℝ) * z.im)⁻¹ + B) <
            ‖(H ω - z • 1)⁻¹ a b -
              (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖) ∨
          (N : ℝ) ^ ζ * (((N : ℝ) * z.im)⁻¹ + B ^ 2 / ‖semicircleStabilityDenom 0 1 z‖) <
            ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i) -
              resolventTransform (semicircleReal 0 1) z‖ ∨
          (2 < |z.re| ∧ (N : ℝ) ^ ζ * ((((N : ℝ) * (|z.re| - 2))⁻¹) +
              (((N : ℝ) * z.im) ^ 2 * Real.sqrt (|z.re| - 2))⁻¹ +
              B ^ 2 / Real.sqrt (|z.re| - 2)) <
            ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i) -
              resolventTransform (semicircleReal 0 1) z‖))} ≤ (N : ℝ) ^ (-D) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set α : ℝ := min c₁ (1 / 2)
  have hαp : 0 < α := lt_min hc₁ (by norm_num)
  have hαle : α ≤ 1 / 2 := min_le_right _ _
  set Rop : ℝ := 8 * Real.sqrt c₂
  have hRop : 0 ≤ Rop := by positivity
  set ηt : ℝ := max (max η₀ 2) (48 * (Rop + 1) / α + 4 * (Rop + 1) * (E₀ + 2) + 8 * (Rop + 1))
  have hη0t : η₀ ≤ ηt := (le_max_left _ _).trans (le_max_left _ _)
  have hηt2 : 2 ≤ ηt := (le_max_right _ _).trans (le_max_left _ _)
  have hηt1 : 1 ≤ ηt := by linarith only [hηt2]
  set M₀ : ℝ := E₀ + ηt + 1
  have hM₀ : 1 ≤ M₀ := by dsimp only [M₀]; linarith only [hE₀, hηt1]
  set Λm : ℝ := min (α / 48) ((4 * M₀)⁻¹)
  have hΛmp : 0 < Λm := lt_min (by positivity) (by positivity)
  have hΛm1 : Λm ≤ 1 := (min_le_left _ _).trans (by linarith only [hαle])
  have htΛ : (Rop + 1) / ηt ^ 2 ≤ Λm := by
    have hη_big : 48 * (Rop + 1) / α + 4 * (Rop + 1) * (E₀ + 2) + 8 * (Rop + 1) ≤ ηt :=
      le_max_right _ _
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hηt1])) (by norm_num)]
      have h2 := (div_le_iff₀ hαp).mp (by
        linarith only [hη_big, show 0 ≤ 4 * (Rop + 1) * (E₀ + 2) + 8 * (Rop + 1) by positivity] :
        48 * (Rop + 1) / α ≤ ηt)
      have hηsq : ηt ≤ ηt ^ 2 := le_self_pow₀ hηt1 (by norm_num)
      exact h2.trans (mul_le_mul_of_nonneg_right hηsq hαp.le) |>.trans_eq' (by ring) |>.trans_eq
        (by ring)
    · rw [div_le_iff₀ (sq_pos_of_pos (by linarith only [hηt1])), inv_eq_one_div,
        one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hM_le : M₀ ≤ (E₀ + 2) * ηt := by dsimp only [M₀]; nlinarith only [hE₀, hηt2]
      have h1 : 4 * (Rop + 1) * (E₀ + 2) ≤ ηt := by
        linarith only [hη_big, show 0 ≤ 48 * (Rop + 1) / α by positivity,
          show 0 ≤ 8 * (Rop + 1) by positivity]
      calc (Rop + 1) * (4 * M₀) ≤ 4 * (Rop + 1) * ((E₀ + 2) * ηt) :=
            (mul_le_mul_of_nonneg_left hM_le (by positivity)).trans_eq' (by ring)
        _ = (4 * (Rop + 1) * (E₀ + 2)) * ηt := by ring
        _ ≤ ηt * ηt := mul_le_mul_of_nonneg_right h1 (by linarith only [hηt1])
        _ = ηt ^ 2 := (sq ηt).symm
  have htD : (Rop + 1) / ηt ^ 2 ≤ ηt / 2 := by
    have hη_big : 48 * (Rop + 1) / α + 4 * (Rop + 1) * (E₀ + 2) + 8 * (Rop + 1) ≤ ηt :=
      le_max_right _ _
    have h1 : 8 * (Rop + 1) ≤ ηt := by
      linarith only [hη_big, show 0 ≤ 48 * (Rop + 1) / α by positivity,
        show 0 ≤ 4 * (Rop + 1) * (E₀ + 2) by positivity]
    rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hηt1])) zero_lt_two]
    nlinarith only [h1, hηt2]
  set K : ℕ := Nat.ceil (16 / ζ) + 1
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hK1' : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
  have h2K : ((2 : ℝ) ^ K)⁻¹ ≤ ζ / 16 := by
    have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := K))
    have h16 : 16 / ζ ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (16 / ζ)))
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ hζ).mp (h16.trans hK_le); linarith only [this]
  set γ : ℝ := min (min (ε / (100 * (K : ℝ))) (φ / (100 * (K : ℝ)))) (ζ / (100 * (K : ℝ)))
  have hγp : 0 < γ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hγε : 100 * (K : ℝ) * γ ≤ ε := (mul_comm _ _).trans_le
    ((le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_left _ _)))
  have hγφ : 100 * (K : ℝ) * γ ≤ φ := (mul_comm _ _).trans_le
    ((le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _)))
  have hγζ : 100 * (K : ℝ) * γ ≤ ζ := (mul_comm _ _).trans_le
    ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
  have h100γ : 100 * γ ≤ 100 * (K : ℝ) * γ := by
    rw [mul_assoc, mul_comm (K : ℝ), ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hK1'
  have hγh : γ ≤ 1 / 2 := by linarith only [h100γ, hγε, hε1]
  set θ : ℝ := min (ε / 2) φ
  have hγθ : 3 * γ / 2 < min (ε / 2) φ :=
    lt_min (by linarith only [h100γ, hγε, hγp]) (by linarith only [h100γ, hγφ, hγp])
  obtain ⟨Nop, hNop⟩ := PaperLib.ProbabilityTheory.measureReal_l2_opNorm_gt_le hc₂
    (t := 8 * Real.sqrt c₂) (by linarith [Real.sqrt_pos.mpr hc₂]) hφ0 hB₀.le
    (show 0 < bootD D γ K + 2 by linarith only [bootD_pos hD (γ := γ) K])
  set Cg : ℝ := (2 * E₀ + 2) * (ηt + 2)
  have hCg_pos : 0 < Cg := by positivity
  have hev_base : ∀ᶠ N : ℕ in atTop,
      max Nop 2 ≤ N ∧ B₀ * (N : ℝ) ^ (-φ) ≤ 1 ∧ (c₃ + 2 * α) / (N : ℝ) ≤ α / 2 ∧
        c₃ / (N : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max Nop 2),
      eventually_rpow_neg_le (C := B₀) (α := φ) (δ := 1) hφ0 zero_lt_one,
      eventually_rpow_neg_le (C := c₃ + 2 * α) (α := 1) (δ := α / 2) zero_lt_one (by positivity),
      eventually_rpow_neg_le (C := c₃) (α := 1) (δ := 1) zero_lt_one zero_lt_one] with
      N h1 h2 h3 h4
    exact ⟨h1, h2, by rwa [Real.rpow_neg_one, ← div_eq_mul_inv] at h3,
      by rwa [Real.rpow_neg_one, ← div_eq_mul_inv] at h4⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_base.and
    ((eventually_glob_hs_bounds hE₀ hη₀ hηt1 hε0 hε1 hΛmp).and
    ((eventually_glob_C_bounds hηt1 hζ hK1 hγp hγζ).and
    ((eventually_glob_stage0_bounds (Cg := Cg) (dK := bootD D γ K) hc₂ hc₃ hαp hB₀ hM₀ hΛmp hΛm1
      hφ1 hγp (by linarith only [hγh]) hγθ).and
    (eventually_stage_all_bounds (B₀ := B₀) (D := D) hc₂ hc₃ hαp hE₀ hηt1 hM₀ hΛmp hK1 hγp hγε hγφ
      rfl hCg_pos)))))
  refine ⟨N₀, fun {N} hN {Ω} _ {P} {H} {B} hW hreal hBle hbd ↦ ?_⟩
  obtain ⟨⟨hNbig, hB1', hNα, hc₃N⟩, ⟨hηm0, hhs_η, hhs_min⟩, ⟨hC1, hC2, hC3⟩,
    ⟨hΨ0, hcl0, hst0_pr⟩, hstage⟩ := hN₀ N hN
  have hNop' : Nop ≤ N := (le_max_left _ _).trans hNbig
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hNbig
  have hNpos : 0 < N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hNpos
  obtain ⟨_, _, _, hherm, _, hind, _, _, _, hlo, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hBpos : 0 < B := by
    by_contra h0; push Not at h0
    have hne : (⟨0, hNpos⟩ : Fin N) ≠ ⟨1, hN2⟩ := by simp [Fin.ext_iff]
    have h1 : 0 < c₁ / (N : ℝ) := by positivity
    have h2 : ∫ ω, ‖H ω ⟨0, hNpos⟩ ⟨1, hN2⟩‖ ^ 2 ∂P = 0 := by
      have hz : ∀ ω, ‖H ω ⟨0, hNpos⟩ ⟨1, hN2⟩‖ ^ 2 = 0 := fun ω ↦ by
        rw [le_antisymm ((hbd ω ⟨0, hNpos⟩ ⟨1, hN2⟩).trans h0) (norm_nonneg _)]; norm_num
      simp [hz]
    linarith only [h1, h2, hlo ⟨0, hNpos⟩ ⟨1, hN2⟩ hne]
  have hB1 : B ≤ 1 := hBle.trans hB1'
  have hop_pr : P.real {ω | Rop < ‖H ω‖} ≤ (N : ℝ) ^ (-(bootD D γ K + 2)) :=
    hNop hNop' hW hreal fun ω i j ↦ (hbd ω i j).trans hBle
  set ηm : ℝ := (N : ℝ) ^ (-1 + ε)
  have hηmp : 0 < ηm := Real.rpow_pos_of_pos hNp _
  have hηmt : ηm ≤ ηt := hηm0.trans hη0t
  have hNηm_eq : (N : ℝ) * ηm = (N : ℝ) ^ ε := by
    rw [show (N : ℝ) * ηm = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 + ε) by rw [Real.rpow_one],
      ← Real.rpow_add hNp]; congr 1; ring
  have hNηm : 1 ≤ (N : ℝ) * ηm := by rw [hNηm_eq]; exact Real.one_le_rpow hN1 hε0.le
  set hs : ℝ := (N : ℝ) ^ (-(4 : ℝ))
  have hhsp : 0 < hs := Real.rpow_pos_of_pos hNp _
  set ME : ℕ := Nat.ceil (2 * E₀ / hs); set Mη : ℕ := Nat.ceil ((ηt - ηm) / hs)
  let Eg : ℕ → ℝ := fun k ↦ min E₀ (-E₀ + (k : ℝ) * hs)
  let ηg : ℕ → ℝ := fun j ↦ max ηm (ηt - (j : ℝ) * hs)
  have hEg_abs (k : ℕ) : |Eg k| ≤ E₀ := by
    rw [abs_le]; exact ⟨le_min (by linarith only [hE₀])
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hhsp.le)), min_le_left _ _⟩
  have hη0_eq : ηg 0 = ηt := by simp [ηg, max_eq_right hηmt]
  have hηr (j : ℕ) (_ : j ≤ Mη) : ηm ≤ ηg j ∧ ηg j ≤ ηt :=
    ⟨le_max_left _ _, max_le hηmt (sub_le_self ηt (mul_nonneg (Nat.cast_nonneg j) hhsp.le))⟩
  have hηd (j : ℕ) (_ : j < Mη) : ηg (j + 1) ≤ ηg j ∧ ηg j - ηg (j + 1) ≤ hs := by
    dsimp only [ηg]
    refine ⟨max_le (le_max_left _ _) ((by push_cast; linarith only [hhsp] :
      ηt - ((j + 1 : ℕ) : ℝ) * hs ≤ ηt - (j : ℝ) * hs).trans (le_max_right _ _)), ?_⟩
    exact sub_le_iff_le_add'.mpr (max_le ((le_max_left _ _).trans (by linarith only [hhsp]))
      ((by push_cast; linarith only [hhsp] :
        ηt - (j : ℝ) * hs ≤ ηt - ((j + 1 : ℕ) : ℝ) * hs + hs).trans
        (add_le_add (le_max_right _ _) le_rfl)))
  have hm_lo (k : ℕ) (_ : k ≤ ME) (j : ℕ) (hj : j ≤ Mη) :
      M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) (⟨Eg k, ηg j⟩ : ℂ)‖ :=
    (strongLocal_norm_msc_ge_and_im_div (hEg_abs k) (hηmp.trans_le (hηr j hj).1) (hηr j hj).2).1
  have hgrid_card : ((ME : ℝ) + 1) * ((Mη : ℝ) + 1) ≤ Cg * (N : ℝ) ^ (8 : ℝ) := by
    have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hhs_inv : hs⁻¹ = (N : ℝ) ^ (4 : ℝ) := by
      dsimp only [hs]; rw [Real.rpow_neg hNp.le, inv_inv]
    have hME_le : (ME : ℝ) + 1 ≤ (2 * E₀ + 2) * (N : ℝ) ^ (4 : ℝ) := by
      have h1 : (ME : ℝ) < 2 * E₀ / hs + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [div_eq_mul_inv, hhs_inv] at h1; linarith only [h1, hN4]
    have hMη_le : (Mη : ℝ) + 1 ≤ (ηt + 2) * (N : ℝ) ^ (4 : ℝ) := by
      have h1 : (Mη : ℝ) < (ηt - ηm) / hs + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith only [hηmt]) hhsp.le)
      rw [div_eq_mul_inv, hhs_inv] at h1
      linarith only [h1, mul_le_mul_of_nonneg_right (by linarith only [hηmp] : ηt - ηm ≤ ηt)
        (Real.rpow_nonneg hNp.le (4 : ℝ)), hN4]
    exact (mul_le_mul hME_le hMη_le (by positivity) (by positivity)).trans_eq (by
      dsimp only [Cg]; rw [show (2 * E₀ + 2) * (N : ℝ) ^ (4 : ℝ) * ((ηt + 2) * (N : ℝ) ^ (4 : ℝ)) =
        (2 * E₀ + 2) * (ηt + 2) * ((N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (4 : ℝ)) by ring,
        ← Real.rpow_add hNp]; norm_num)
  have h2hs : 2 * hs / ηm ^ 2 ≤ 4 * hs / ηm ^ 2 :=
    div_le_div_of_nonneg_right (by linarith only [hhsp]) (sq_nonneg ηm)
  have hhsΛ : 2 * hs / ηm ^ 2 ≤ Λm / 2 :=
    h2hs.trans ((hhs_min.trans (min_le_left _ _)).trans (min_le_left _ _))
  have hhsD : 2 * hs / ηm ^ 2 ≤ ηm / 4 :=
    h2hs.trans ((hhs_min.trans (min_le_left _ _)).trans (min_le_right _ _))
  have hstage0 : P.real {ω | ∃ k ≤ ME, ∃ j ≤ Mη, ∃ a b : Fin N,
      stageΛ N Λm B γ Eg ηg 0 k j < ‖(H ω - (⟨Eg k, ηg j⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨Eg k, ηg j⟩ else 0)‖} ≤
      (N : ℝ) ^ (-bootD D γ K) := by
    refine (strongLocal_stage0_bad_le hNpos hW hreal hBpos hB1 hbd hM₀ hηmp hNηm hηt1 hhsp.le
      hRop hNα hc₃N hΛmp.le le_rfl htΛ htD hhsΛ hhsD (Real.one_le_rpow hN1 (by positivity))
      hη0_eq hηr hηd hm_lo ((mul_le_mul_of_nonneg_left (by linarith only [hBle])
        (by positivity)).trans hΨ0) hcl0).trans ((add_le_add hop_pr (mul_le_mul_of_nonneg_right
        hgrid_card (by positivity))).trans (le_trans (le_of_eq ?_) hst0_pr))
    rw [show -((N : ℝ) ^ (γ / 4)) / 40 = -(1 / 40) * (N : ℝ) ^ (γ / 4) by ring,
      show Cg * (N : ℝ) ^ (8 : ℝ) * (16 * (N : ℝ) ^ 2 * Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4))) =
        Cg * ((N : ℝ) ^ (8 : ℝ) * (N : ℝ) ^ (2 : ℝ)) * 16 *
          Real.exp (-(1 / 40) * (N : ℝ) ^ (γ / 4)) by rw [Real.rpow_two]; ring,
      ← Real.rpow_add hNp]; norm_num
  have hΦ_lo (k j : ℕ) (hj : j ≤ Mη) :
      M₀⁻¹ * (Real.sqrt (N : ℝ))⁻¹ ≤ stageΦ N B Eg ηg k j := by
    have hηgp : 0 < ηg j := hηmp.trans_le (hηr j hj).1
    have him := (strongLocal_norm_msc_ge_and_im_div (hEg_abs k) hηgp (hηr j hj).2).2
    have h1 : M₀⁻¹ * (Real.sqrt (N : ℝ))⁻¹ ≤ Real.sqrt ((resolventTransform (semicircleReal 0 1)
        (⟨Eg k, ηg j⟩ : ℂ)).im / ((N : ℝ) * ηg j)) := by
      rw [show _ / ((N : ℝ) * ηg j) = (_ / ηg j) * (N : ℝ)⁻¹ by rw [div_eq_mul_inv, mul_inv]; ring,
        Real.sqrt_mul (div_nonneg (im_resolventTransform_semicircleReal_pos hηgp).le hηgp.le),
        Real.sqrt_inv]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_sq (by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt (by rw [inv_pow]; exact him))) (by positivity)
    dsimp only [stageΦ]; linarith only [h1, show 0 ≤ ((N : ℝ) * ηg j)⁻¹ + B by positivity]
  have hΦu_hi (s k j : ℕ) (hj : j ≤ Mη) (hs1 : 1 ≤ s) :
      stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-uExp s) ≤ (3 + B₀) * (N : ℝ) ^ (-θ) := by
    have hηgp : 0 < ηg j := hηmp.trans_le (hηr j hj).1
    have hNηg : (N : ℝ) ^ ε ≤ (N : ℝ) * ηg j :=
      hNηm_eq ▸ mul_le_mul_of_nonneg_left (hηr j hj).1 hNp.le
    have hNη1 : 1 ≤ (N : ℝ) * ηg j := hNηm.trans (mul_le_mul_of_nonneg_left (hηr j hj).1 hNp.le)
    have him1 : (resolventTransform (semicircleReal 0 1) (⟨Eg k, ηg j⟩ : ℂ)).im ≤ 1 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (tw_norm_resTrans_sc_lt_one₁ hηgp).le
    have ht1 : Real.sqrt ((resolventTransform (semicircleReal 0 1) (⟨Eg k, ηg j⟩ : ℂ)).im /
        ((N : ℝ) * ηg j)) ≤ (N : ℝ) ^ (-θ) := by
      refine (Real.sqrt_le_sqrt (div_le_div₀ zero_le_one him1 (by positivity) hNηg)).trans ?_
      rw [one_div, ← Real.rpow_neg hNp.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hNp.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [min_le_left (ε / 2) φ])
    have ht2 : ((N : ℝ) * ηg j)⁻¹ ≤ (N : ℝ) ^ (-θ) := by
      refine (inv_anti₀ (Real.rpow_pos_of_pos hNp ε) hNηg).trans ?_
      rw [← Real.rpow_neg hNp.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [min_le_left (ε / 2) φ, hε0])
    have ht3 : B ≤ B₀ * (N : ℝ) ^ (-θ) :=
      hBle.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
        (by linarith only [min_le_right (ε / 2) φ])) hB₀.le)
    have ht4 : ((N : ℝ) * ηg j) ^ (-uExp s) ≤ (N : ℝ) ^ (-θ) := by
      have hu : 1 / 2 ≤ uExp s := by
        dsimp only [uExp]
        have : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
          simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs1)
        linarith only [inv_anti₀ zero_lt_two this]
      refine (Real.rpow_le_rpow_of_exponent_le hNη1 (by linarith only [hu] :
        -uExp s ≤ -(1 / 2))).trans ?_
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNp ε) hNηg (by norm_num)).trans ?_
      rw [← Real.rpow_mul hNp.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [min_le_left (ε / 2) φ])
    dsimp only [stageΦ]; linarith only [ht1, ht2, ht3, ht4]
  have hmax_step (s : ℕ) (hsK : s < K) (k j : ℕ) :
      max (5 * Real.sqrt (stageR N B γ Eg ηg s k j) + stageW N B γ Eg ηg s k j)
        (stageΨ N B γ Eg ηg s k j) ≤ stageΛ N Λm B γ Eg ηg (s + 1) k j := by
    obtain ⟨_, _, h6γ, _, _, _, _, _⟩ := hstage s (Finset.mem_range.mpr hsK)
    have hηgp : 0 < ηg j := hηmp.trans_le (le_max_left _ _)
    have hΦu_nn : 0 ≤ stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-uExp (s + 1)) := by
      dsimp only [stageΦ]; positivity
    have h5R : 5 * Real.sqrt (stageR N B γ Eg ηg s k j) = 5 * stageW N B γ Eg ηg s k j := by
      dsimp only [stageR, stageW, stageΨ]
      rw [Real.sqrt_mul (Real.rpow_nonneg hNp.le _),
        Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hNp.le _) hΦu_nn),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hNp.le]
      congr 1; rw [← mul_assoc, ← Real.rpow_add hNp]; congr 2; ring
    have h6W : 5 * Real.sqrt (stageR N B γ Eg ηg s k j) + stageW N B γ Eg ηg s k j ≤
        stageΛ N Λm B γ Eg ηg (s + 1) k j := by
      rw [h5R]; dsimp only [stageW, stageΛ]
      rw [show 5 * ((N : ℝ) ^ ((3 * (s : ℝ) + 2) * γ) *
          (stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-uExp (s + 1)))) +
          (N : ℝ) ^ ((3 * (s : ℝ) + 2) * γ) *
            (stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-uExp (s + 1))) =
          6 * (N : ℝ) ^ ((3 * (s : ℝ) + 2) * γ) *
            (stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-uExp (s + 1))) by ring]
      refine mul_le_mul_of_nonneg_right ?_ hΦu_nn
      exact (mul_le_mul_of_nonneg_right h6γ (Real.rpow_nonneg hNp.le _)).trans_eq (by
        rw [← Real.rpow_add hNp]; congr 1; push_cast; ring)
    have hΨΛ : stageΨ N B γ Eg ηg s k j ≤ stageΛ N Λm B γ Eg ηg (s + 1) k j := by
      dsimp only [stageΨ, stageΛ]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by
        push_cast; linarith only [hγp])) hΦu_nn
    exact max_le h6W hΨΛ
  have hstep_full (s : ℕ) (hsK : s < K)
      (hprev : P.real {ω | ∃ k ≤ ME, ∃ j ≤ Mη, ∃ a b : Fin N,
        stageΛ N Λm B γ Eg ηg s k j < ‖(H ω - (⟨Eg k, ηg j⟩ : ℂ) • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) ⟨Eg k, ηg j⟩ else 0)‖} ≤
        (N : ℝ) ^ (-bootD D γ (K - s))) := by
    obtain ⟨h100, hM0γ, _, hup, hpmN, hWγ, hRγ, hpr_bd⟩ := hstage s (Finset.mem_range.mpr hsK)
    exact strongLocal_stage_step hNpos hsK hW hreal hc₁ hc₂ hc₃ hB₀ hBpos hB1 hbd hE₀ hηmp hNηm
      hηt1 hhsp.le hRop hM₀ hγp hγh hNα hc₃N hΛmp le_rfl htΛ htD hhsΛ hhsD hEg_abs hη0_eq hηr
      hηd hm_lo hgrid_card hop_pr hΦ_lo hΦu_hi (hmax_step s hsK) h100 hM0γ hup hpmN hWγ hRγ
      hpr_bd hprev
  have hind_s : ∀ s ≤ K - 1, P.real {ω | ∃ k ≤ ME, ∃ j ≤ Mη, ∃ a b : Fin N,
      stageΛ N Λm B γ Eg ηg s k j < ‖(H ω - (⟨Eg k, ηg j⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨Eg k, ηg j⟩ else 0)‖} ≤
      (N : ℝ) ^ (-bootD D γ (K - s)) := by
    intro s; induction s with
    | zero => intro _; simpa using hstage0
    | succ s ih =>
        intro hs; have hsK : s < K := by omega
        have hfull := hstep_full s hsK (ih (by omega))
        refine le_trans (measureReal_mono fun ω h ↦ ?_) hfull
        rcases h with ⟨k, hk, j, hj, a, b, hgt⟩
        exact ⟨k, hk, j, hj, Or.inl ⟨a, b, (hmax_step s hsK k j).trans_lt hgt⟩⟩
  have hfinal := hstep_full (K - 1) (by omega) (hind_s (K - 1) le_rfl)
  have hKeq : (K - 1) + 1 = K := Nat.sub_add_cancel hK1
  have hD_fin : (N : ℝ) ^ (-bootD D γ (K - ((K - 1) + 1))) ≤ (N : ℝ) ^ (-D) := by
    rw [hKeq, Nat.sub_self, bootD]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only)
  refine (measureReal_mono ?_).trans (hfinal.trans hD_fin)
  intro ω hω; by_contra hgood
  simp only [mem_ofPred_eq, not_exists, not_and, not_or, not_lt] at hgood
  have hbox := strongLocal_grid_to_box hNpos hK1 (hherm ω) hE₀ hηmp hη0t hηmt hηt1 hNηm hBpos
    hhsp hγp hζ h2K hhs_η ((hhs_min.trans (min_le_right _ _)).trans (min_le_left _ _))
    ((hhs_min.trans (min_le_left _ _)).trans (min_le_right _ _))
    ((hhs_min.trans (min_le_right _ _)).trans (min_le_right _ _))
    (Nat.le_ceil _) (Nat.le_ceil _) hC1 hC2 hC3 (Real.one_le_rpow hN1 hζ.le) (fun k hk j hj ↦ by
      obtain ⟨hg1, hg2, hg3⟩ := hgood k hk j hj
      have hΨeq : stageΨ N B γ Eg ηg (K - 1) k j = (N : ℝ) ^ ((3 * (K : ℝ) - 2) * γ) *
          (stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹))) := by
        dsimp only [stageΨ]; rw [hKeq, Nat.cast_sub hK1, Nat.cast_one, uExp]; congr 2; ring
      have hReq : stageR N B γ Eg ηg (K - 1) k j = (N : ℝ) ^ (2 * γ) *
          ((N : ℝ) ^ ((3 * (K : ℝ) - 2) * γ) *
            (stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹)))) ^ 2 := by
        dsimp only [stageR]; rw [hΨeq]
      have hΛeq : stageΛ N Λm B γ Eg ηg ((K - 1) + 1) k j =
          (N : ℝ) ^ (3 * (K : ℝ) * γ) *
            (stageΦ N B Eg ηg k j + ((N : ℝ) * ηg j) ^ (-(1 - ((2 : ℝ) ^ K)⁻¹))) := by
        dsimp only [stageΛ]; rw [hKeq, uExp]
      exact ⟨fun a b ↦ (hg1 a b).trans ((hmax_step (K - 1) (by omega) k j).trans_eq hΛeq),
        hReq ▸ hg2, hReq ▸ hg3⟩)
  obtain ⟨z, hre, hηlo, hηhi, hbad⟩ := hω
  obtain ⟨hb1, hb2, hb3⟩ := hbox z hre hηlo hηhi
  rcases hbad with ⟨a, b, h1⟩ | h2 | ⟨hre2, h3⟩
  · linarith only [h1, hb1 a b]
  · linarith only [h2, hb2]
  · linarith only [h3, hb3 hre2]
/-- Pure `(N : ℝ) ^ ζ / ((N : ℝ) * z.im)` averaged strong local semicircle law when the entry
cutoff satisfies `B ≤ B₀ * N^(-1/2 + γ_B)` with `0 ≤ γ_B < 1 / 2` and `2 * γ_B < ζ`. -/
theorem strong_local_semicircle_law_bounded_pure_avg
    {c₁ c₂ c₃ γ_B B₀ E₀ η₀ ε ζ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hγB0 : 0 ≤ γ_B) (hγB1 : γ_B < 1 / 2) (hγBζ : 2 * γ_B < ζ) (hB₀ : 0 < B₀)
    (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hε0 : 0 < ε) (hε1 : ε < 1) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {H : Ω → Matrix (Fin N) (Fin N) ℂ} {B : ℝ},
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ →
        IsRealSymmetricEnsemble H →
        B ≤ B₀ * (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B) →
        (∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B) →
        P.real {ω | ∃ z : ℂ, |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-1 + ε) ≤ z.im ∧ z.im ≤ η₀ ∧
          (N : ℝ) ^ ζ / ((N : ℝ) * z.im) <
            ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i) -
              resolventTransform (semicircleReal 0 1) z‖} ≤ (N : ℝ) ^ (-D) := by
  set φ : ℝ := (1 / 2 - γ_B) / 2
  have hφ0 : 0 < φ := by dsimp only [φ]; linarith
  have hφ1 : φ < 1 / 2 := by dsimp only [φ]; linarith
  set ζ' : ℝ := (ζ - 2 * γ_B) / 2
  have hζ' : 0 < ζ' := by dsimp only [ζ']; linarith
  obtain ⟨N₁, hN₁⟩ := strong_local_semicircle_law_bounded hc₁ hc₁₂ hc₃ hφ0 hφ1 hB₀ hE₀ hη₀ hε0 hε1
    hζ' hD
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((eventually_rpow_neg_le (C := 1 + B₀ ^ 2) (α := ζ') (δ := 1) hζ' zero_lt_one).and
      (Filter.eventually_ge_atTop 1))
  refine ⟨max N₁ N₂, fun {N} hN {Ω} _ {P} {H} {B} hW hreal hBle hbd ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have ⟨hC, hNpos⟩ := hN₂ N ((le_max_right _ _).trans hN)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hNpos
  have hBφ : B ≤ B₀ * (N : ℝ) ^ (-φ) :=
    hBle.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1'
      (by dsimp only [φ]; linarith)) hB₀.le)
  have hmain := hN₁ hN1 hW hreal hBφ hbd
  obtain ⟨_, _, _, _, _, hind, _⟩ := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  refine (measureReal_mono ?_).trans hmain
  intro ω ⟨z, hre, hηlo, hηhi, hbad⟩; refine ⟨z, hre, hηlo, hηhi, Or.inr (Or.inl ?_)⟩
  have hz : 0 < z.im := (Real.rpow_pos_of_pos hNp _).trans_le hηlo
  have hDim : z.im ≤ ‖semicircleStabilityDenom 0 1 z‖ := (by
    rw [semicircleStabilityDenom_def]; simp; linarith [im_resolventTransform_semicircleReal_pos hz]
    : z.im ≤ (semicircleStabilityDenom 0 1 z).im).trans
    ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hBnn : 0 ≤ B := (norm_nonneg (H ω ⟨0, hNpos⟩ ⟨0, hNpos⟩)).trans (hbd ω _ _)
  have hB2 : B ^ 2 / ‖semicircleStabilityDenom 0 1 z‖ ≤
      B₀ ^ 2 * (N : ℝ) ^ (2 * γ_B) * ((N : ℝ) * z.im)⁻¹ := by
    have h1 : B ^ 2 ≤ B₀ ^ 2 * (N : ℝ) ^ (-1 + 2 * γ_B) := by
      have := pow_le_pow_left₀ hBnn hBle 2
      rwa [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hNp.le,
        show (-(1 : ℝ) / 2 + γ_B) * (2 : ℕ) = -1 + 2 * γ_B by push_cast; ring] at this
    refine (div_le_div₀ (by positivity) h1 hz hDim).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, Real.rpow_add hNp, Real.rpow_neg_one]; ring
  have hle : (N : ℝ) ^ ζ' * (((N : ℝ) * z.im)⁻¹ + B ^ 2 / ‖semicircleStabilityDenom 0 1 z‖) ≤
      (N : ℝ) ^ ζ / ((N : ℝ) * z.im) := by
    have h1 : ((N : ℝ) * z.im)⁻¹ + B ^ 2 / ‖semicircleStabilityDenom 0 1 z‖ ≤
        (1 + B₀ ^ 2) * (N : ℝ) ^ (2 * γ_B) * ((N : ℝ) * z.im)⁻¹ := by
      have hNγ : 1 ≤ (N : ℝ) ^ (2 * γ_B) := Real.one_le_rpow hN1' (by positivity)
      nlinarith [show 0 ≤ ((N : ℝ) * z.im)⁻¹ by positivity]
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNp.le _)).trans ?_
    rw [div_eq_mul_inv, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hLHS : (N : ℝ) ^ ζ' * ((1 + B₀ ^ 2) * (N : ℝ) ^ (2 * γ_B)) =
        (1 + B₀ ^ 2) * (N : ℝ) ^ (ζ' + 2 * γ_B) := by rw [Real.rpow_add hNp]; ring
    rw [hLHS]; exact (mul_rpow_le_of_mul_rpow_neg_le hNp (by
      rwa [show -(ζ - (ζ' + 2 * γ_B)) = -ζ' by dsimp only [ζ']; ring])).trans_eq (one_mul _)
  linarith

end ProbabilityTheory
end
