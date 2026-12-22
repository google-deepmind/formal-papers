module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeGaussTrunc

/-!
# Edge Gaussian Comparison (Diagonal Adjustment and 5th-Order Lindeberg Bridge)

Pure-proofs under standard Lean axioms of the two main edge Gaussian comparison theorems for
`F(H) = twEdgeCut₁ (edgeResolventInt H E₁ E₂ η₂)`:

1. `HasHybridStrongLocalLaw` / `hasHybridStrongLocalLaw_def`: uniform entrywise local-law tail
   control across all hybrid product measures along a Lindeberg path.
2. `edgeCutoff_diagAdj_compare`: diagonal-adjustment Gaussian comparison between
   `gaussEnsembleMeasure S` and `gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)`.
3. `edgeCutoff_tilde_gauss_compare`: 5th-order edge Lindeberg comparison between any bounded
   2-moment-matching product ensemble `Measure.pi μ` and `gaussEnsembleMeasure S`, using the
   1-step resolvent killing bound `abs_integral_iteratedDeriv_three_edgeCutoff_le`.
-/

public section
noncomputable section

open Finset Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped BigOperators ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

section EdgeGaussianComparison

/-- Uniform entrywise local-law tail bound on `{E₁, E₂}` at scale `η₁` across all hybrid
product measures `hybridCoordMeasure μ₁ μ₂ e γ`. -/
def HasHybridStrongLocalLaw {N : ℕ} (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N)
    (E₁ E₂ η₁ δ₁ p_bad : ℝ) : Prop :=
  ∀ γ ≤ Fintype.card (GoeUpTri N),
    (Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)).real
      {x | ¬ ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
        ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
            else 0)‖ ≤ δ₁} ≤ p_bad

/-- Definitional expansion of `HasHybridStrongLocalLaw`. -/
theorem hasHybridStrongLocalLaw_def {N : ℕ} (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) (E₁ E₂ η₁ δ₁ p_bad : ℝ) :
    HasHybridStrongLocalLaw μ₁ μ₂ e E₁ E₂ η₁ δ₁ p_bad ↔
      ∀ γ ≤ Fintype.card (GoeUpTri N),
        (Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)).real
          {x | ¬ ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
            ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
              (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
                else 0)‖ ≤ δ₁} ≤ p_bad := Iff.rfl

private def cEdgeSm : ℝ := exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le.choose

private def cEdgeDet : ℝ := exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le_det.choose

private def cEdgeKill : ℝ := abs_integral_iteratedDeriv_three_edgeCutoff_le.choose

private lemma cEdgeDet_bound {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (i j : Fin N) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (t : ℝ) :
    |iteratedDeriv k (fun s : ℝ ↦
      twEdgeCut₁ (edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η)) t| ≤
      cEdgeDet * η⁻¹ ^ k :=
  exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le_det.choose_spec.2 hA i j E₁ E₂
    hη hη1 hk1 hk5 t

private lemma sqrt_div_pow_eq {c₂ : ℝ} {N : ℕ} (hc₂ : 0 < c₂) (hNpos : (0 : ℝ) < N) (k : ℕ) :
    (Real.sqrt (c₂ / (N : ℝ))) ^ k = (Real.sqrt c₂) ^ k * (N : ℝ) ^ (-(k : ℝ) / 2) := by
  rw [Real.sqrt_div hc₂.le, div_pow, div_eq_mul_inv, Real.sqrt_eq_rpow (N : ℝ),
    ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le]
  congr 2; ring

private lemma edgeCutoff_F_meas_bd {N : ℕ} (E₁ E₂ : ℝ) {η₂ : ℝ} (hη₂ : 0 < η₂) :
    let F : (GoeUpTri N → ℝ) → ℝ :=
      fun x ↦ twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
    Measurable F ∧ (∀ x, |F x| ≤ 1) ∧
    (∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ∀ p : GoeUpTri N,
      ContDiff ℝ 5 (fun t : ℝ ↦
        twEdgeCut₁ (edgeResolventInt (A +
            t • Matrix.symmElementary p.val.1 p.val.2) E₁ E₂ η₂))) := by
  intro F
  refine ⟨(tw_cd_edgeCut₁.continuous.comp
      (continuous_edgeResolventInt_coords E₁ E₂ hη₂.ne')).measurable,
    fun x ↦ by
      have hb := edgeCutoff_bounds (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
      exact abs_le.mpr ⟨by linarith, hb.2⟩,
    fun A hA p ↦ tw_cd_edgeCut₁.comp
      ((contDiff_edgeResolventInt hA (Matrix.isHermitian_symmElementary p.val.1 p.val.2)
        E₁ E₂ hη₂).of_le (WithTop.coe_le_coe.mpr le_top))⟩

private lemma good_deriv_bounds_at_coord {N : ℕ} {B κ η₁ η₂ δ₁ Ψ : ℝ}
    (hB0 : 0 ≤ B) (hB : 50 * B ≤ 1 / 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2)
    (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (hη₁1 : η₁ ≤ 1) (hδ₁0 : 0 ≤ δ₁)
    (hΨ0 : 0 < Ψ) (hΨ1 : 13 * Ψ ≤ 1 / 2)
    (hΛΨ : 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 13 * Ψ)
    {E₁ E₂ : ℝ} (hE₁ : |E₁ - 2| ≤ κ) (hE₂ : |E₂ - 2| ≤ κ)
    {x : GoeUpTri N → ℝ} (hxB : ∀ q : GoeUpTri N, |x q| ≤ B)
    (hxLL : ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
      ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩ else 0)‖ ≤ δ₁)
    (p : GoeUpTri N) {t : ℝ} (ht : |t| ≤ B) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      |iteratedDeriv k (fun s : ℝ ↦
        twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p s)) E₁ E₂ η₂)) t| ≤
          cEdgeSm * (13 * Ψ)) ∧
    |iteratedDeriv 5 (fun s : ℝ ↦
      twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p s)) E₁ E₂ η₂)) t| ≤
        cEdgeSm := by
  have hsh : (fun s : ℝ ↦ twEdgeCut₁ (edgeResolventInt
      (symmMatrixOfCoords (Function.update x p s)) E₁ E₂ η₂)) =
      fun s ↦ twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p 0) +
        s • Matrix.symmElementary p.val.1 p.val.2) E₁ E₂ η₂) :=
    funext fun s ↦ by rw [symmMatrixOfCoords_update]
  rw [hsh]
  have hreal (a b : Fin N) : (symmMatrixOfCoords (Function.update x p 0) a b).im = 0 :=
    (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_symmMatrixOfCoords N) _ a b
  exact exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le.choose_spec.2
    (symmMatrixOfCoords_isHermitian _) hreal p.val.1 p.val.2 (K := 3) (Λ := 13 * Ψ)
    hη₂ (by norm_num) (by norm_num) (by positivity) (hΨ1.trans (by norm_num)) fun E' hE' ↦ by
      have hp := good_pert_two_coord hB0 hB hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ1 hΛΨ hE₁ hE₂
        hxB hxLL p p (s := t) ht E' hE'
      rw [Function.update_idem, symmMatrixOfCoords_update] at hp
      exact ⟨fun a _ b _ ↦ hp.2.1 a b, fun a _ ↦ hp.2.2.1 a, fun hne ↦ hp.2.2.2 _ _ hne⟩

private lemma diag_algebra_combine {N : ℕ} (hN : 1 ≤ N) {c₂ c₃ Ψ η₂ p_bad E_exp C_sm C_det : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (hΨ0 : 0 < Ψ) (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1)
    (hp_bad : 0 ≤ p_bad) (hE_nn : 0 ≤ E_exp) (hC_sm : 0 < C_sm) (hC_det : 0 < C_det) :
    let b := (2 * c₃ + 4 * c₂) / (N : ℝ)
    12 * (N : ℝ) ^ 2 * E_exp + (N : ℝ) *
      ((9 / 2 : ℝ) * b * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 2 * p_bad) +
        (1 / 2 : ℝ) * b ^ 2 * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad)) ≤
      1000 * (C_sm + C_det + 1) * (c₂ + c₃ + 1) ^ 2 *
        (Ψ + η₂⁻¹ ^ 4 * p_bad + (N : ℝ) ^ 2 * E_exp) := by
  intro b
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hη₂_inv1 : 1 ≤ η₂⁻¹ := (one_le_inv₀ hη₂).mpr hη₂1
  have hNb : (N : ℝ) * b = 2 * c₃ + 4 * c₂ := by dsimp only [b]; field_simp [hNpos.ne']
  have hNb2 : (N : ℝ) * b ^ 2 ≤ (2 * c₃ + 4 * c₂) ^ 2 := by
    rw [show (N : ℝ) * b ^ 2 = (2 * c₃ + 4 * c₂) ^ 2 * (N : ℝ)⁻¹ by
      dsimp only [b]; field_simp [hNpos.ne']]
    exact mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ hN1)
  have hη24 : η₂⁻¹ ^ 2 ≤ η₂⁻¹ ^ 4 := pow_le_pow_right₀ hη₂_inv1 (by norm_num)
  have hc_ge1 : 2 * c₃ + 4 * c₂ ≤ 4 * (c₂ + c₃ + 1) ^ 2 := by nlinarith
  have hc_ge2 : (2 * c₃ + 4 * c₂) ^ 2 ≤ 16 * (c₂ + c₃ + 1) ^ 2 := by nlinarith
  have h1 : (N : ℝ) * ((9 / 2 : ℝ) * b * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 2 * p_bad)) ≤
      18 * (c₂ + c₃ + 1) ^ 2 * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad) := by
    rw [show (N : ℝ) * ((9 / 2 : ℝ) * b * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 2 * p_bad)) =
      (9 / 2 : ℝ) * ((N : ℝ) * b) * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 2 * p_bad) by ring, hNb]
    exact mul_le_mul (by linarith)
      (by nlinarith [mul_le_mul_of_nonneg_left hη24 (by positivity : 0 ≤ C_det * p_bad)])
      (by positivity) (by positivity)
  have h2 : (N : ℝ) * ((1 / 2 : ℝ) * b ^ 2 * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad)) ≤
      8 * (c₂ + c₃ + 1) ^ 2 * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad) := by
    rw [show (N : ℝ) * ((1 / 2 : ℝ) * b ^ 2 * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad)) =
      (1 / 2 : ℝ) * ((N : ℝ) * b ^ 2) * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : 13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad ≤
      13 * (C_sm + C_det + 1) * (Ψ + η₂⁻¹ ^ 4 * p_bad) := by
    nlinarith [show 0 ≤ Ψ by positivity, show 0 ≤ η₂⁻¹ ^ 4 * p_bad by positivity]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 26 * (c₂ + c₃ + 1) ^ 2)
  have h5 : (12 : ℝ) ≤ 1000 * (C_sm + C_det + 1) * (c₂ + c₃ + 1) ^ 2 := by
    nlinarith [show 1 ≤ C_sm + C_det + 1 by linarith, show 1 ≤ (c₂ + c₃ + 1) ^ 2 by nlinarith]
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ (N : ℝ) ^ 2 * E_exp)
  have hnn : 0 ≤ (C_sm + C_det + 1) * (c₂ + c₃ + 1) ^ 2 * (Ψ + η₂⁻¹ ^ 4 * p_bad) := by positivity
  have hdist : (N : ℝ) * ((9 / 2 : ℝ) * b * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 2 * p_bad) +
      (1 / 2 : ℝ) * b ^ 2 * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad)) =
      (N : ℝ) * ((9 / 2 : ℝ) * b * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 2 * p_bad)) +
      (N : ℝ) * ((1 / 2 : ℝ) * b ^ 2 * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad)) := by ring
  linarith only [hdist, h1, h2, h4, h6, hnn]

/-- **Diagonal-adjustment Gaussian comparison**: compares `gaussEnsembleMeasure S` with
`gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)` on `twEdgeCut₁ ∘ edgeResolventInt`, telescoping
only over the `N` diagonal coordinates (where the 4th-order Taylor expansion gives `O(Ψ)`). -/
theorem edgeCutoff_diagAdj_compare :
    ∃ C_d : ℝ, 0 < C_d ∧
    ∀ {N : ℕ}, 1 ≤ N →
    ∀ {c₂ c₃ B κ η₁ η₂ δ₁ Ψ p_bad : ℝ},
      0 < c₂ → 0 ≤ c₃ → 0 < B → 50 * B ≤ 1 / 2 →
      0 ≤ κ → κ ≤ 1 / 2 → 0 < η₂ → η₂ ≤ η₁ → η₁ ≤ 1 →
      0 ≤ δ₁ → 0 < Ψ → 13 * Ψ ≤ 1 / 2 →
      3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 13 * Ψ →
      0 ≤ p_bad →
      2 * Real.exp (-B ^ 2 / (2 * ((2 * c₃ + 4 * c₂) / (N : ℝ)))) ≤ 1 / 2 →
      ∀ (E₁ E₂ : ℝ), |E₁ - 2| ≤ κ → |E₂ - 2| ≤ κ →
      ∀ (S : Matrix (Fin N) (Fin N) ℝ),
        (∀ i j : Fin N, 0 ≤ S i j ∧ S i j ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ)) →
      ∀ (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N),
        HasHybridStrongLocalLaw
          (fun p : GoeUpTri N ↦ truncGaussMeasure (S p.val.1 p.val.2) B)
          (fun p : GoeUpTri N ↦ truncGaussMeasure (diagAdjVariance S c₂ c₃ p.val.1 p.val.2) B)
          e E₁ E₂ η₁ δ₁ p_bad →
        |∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
            ∂gaussEnsembleMeasure S -
          ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
            ∂gaussEnsembleMeasure (diagAdjVariance S c₂ c₃)| ≤
          C_d * (c₂ + c₃ + 1) ^ 2 *
            (Ψ + η₂⁻¹ ^ 4 * p_bad +
              (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * ((2 * c₃ + 4 * c₂) / (N : ℝ))))) := by
  have hC_sm_pos : 0 < cEdgeSm :=
    exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le.choose_spec.1
  have hC_det_pos : 0 < cEdgeDet :=
    exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le_det.choose_spec.1
  refine ⟨1000 * (cEdgeSm + cEdgeDet + 1), by positivity,
    fun {N} hN {c₂ c₃ B κ η₁ η₂ δ₁ Ψ p_bad} hc₂ hc₃ hB hB50 hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ0 hΨ1
      hΛΨ hp_bad htail E₁ E₂ hE₁ hE₂ S hS hrow e hHSLL ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set S_adj := diagAdjVariance S c₂ c₃; set b : ℝ := (2 * c₃ + 4 * c₂) / (N : ℝ)
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hS_b (p : GoeUpTri N) : 0 ≤ S p.val.1 p.val.2 ∧ S p.val.1 p.val.2 ≤ b :=
    ⟨(hS _ _).1, (hS _ _).2.trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)⟩
  have hSadj_b (p : GoeUpTri N) : 0 ≤ S_adj p.val.1 p.val.2 ∧ S_adj p.val.1 p.val.2 ≤ b := by
    by_cases hp : p.val.1 = p.val.2
    · rw [hp]; have hd := abs_diagAdjVariance_sub_le hc₂ hrow p.val.2
      obtain ⟨_, hhi⟩ := abs_le.mp hd.2
      have h0 := (hS p.val.2 p.val.2).1; have h1 := (hS p.val.2 p.val.2).2
      refine ⟨by dsimp only [S_adj]; linarith [show 0 ≤ 2 * c₂ / (N : ℝ) by positivity], ?_⟩
      dsimp only [S_adj, b]
      have : (2 * c₃ + 3 * c₂) / (N : ℝ) + c₂ / (N : ℝ) = (2 * c₃ + 4 * c₂) / (N : ℝ) := by ring
      linarith
    · have heq : S_adj p.val.1 p.val.2 = S p.val.1 p.val.2 := by
        simp [S_adj, diagAdjVariance_def, hp]
      rw [heq]; exact hS_b p
  set F : (GoeUpTri N → ℝ) → ℝ :=
    fun x ↦ twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
  obtain ⟨hF_meas, hF_bd, hF_cd⟩ := edgeCutoff_F_meas_bd (N := N) E₁ E₂ hη₂
  have htr1 : |∫ x, F x ∂gaussEnsembleMeasure S - ∫ x, F x ∂truncGaussEnsembleMeasure S B| ≤
      6 * (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * b)) := by
    simpa using abs_integral_gaussEnsemble_sub_truncGaussEnsemble_le hb_pos hS_b hB zero_le_one
      htail hF_meas hF_bd
  have htr2 : |∫ x, F x ∂gaussEnsembleMeasure S_adj -
      ∫ x, F x ∂truncGaussEnsembleMeasure S_adj B| ≤
      6 * (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * b)) := by
    simpa using abs_integral_gaussEnsemble_sub_truncGaussEnsemble_le hb_pos hSadj_b hB zero_le_one
      htail hF_meas hF_bd
  let μ₁ (p : GoeUpTri N) := truncGaussMeasure (S p.val.1 p.val.2) B
  let μ₂ (p : GoeUpTri N) := truncGaussMeasure (S_adj p.val.1 p.val.2) B
  let a (γ : ℕ) : ℝ := ∫ x, F x ∂Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)
  obtain ⟨h0_m, hlast_m⟩ := hybridCoordMeasure_endpoints μ₁ μ₂ e
  have h0 : a 0 = ∫ x, F x ∂truncGaussEnsembleMeasure S B := by
    dsimp only [a]; rw [h0_m, truncGaussEnsembleMeasure_def]
  have hlast : a (Fintype.card (GoeUpTri N)) = ∫ x, F x ∂truncGaussEnsembleMeasure S_adj B := by
    dsimp only [a]; rw [hlast_m, truncGaussEnsembleMeasure_def]
  have hstep_off (γ : ℕ) (hγ : γ < Fintype.card (GoeUpTri N))
      (hne : (e ⟨γ, hγ⟩).val.1 ≠ (e ⟨γ, hγ⟩).val.2) : a γ - a (γ + 1) = 0 := by
    have heq_m : hybridCoordMeasure μ₁ μ₂ e γ = hybridCoordMeasure μ₁ μ₂ e (γ + 1) := by
      funext q; rw [hybridCoordMeasure_def, hybridCoordMeasure_def]
      by_cases hqp : q = e ⟨γ, hγ⟩
      · subst hqp; simp only [Equiv.symm_apply_apply, lt_self_iff_false, ↓reduceIte,
          lt_add_iff_pos_right, zero_lt_one, μ₁, μ₂, S_adj, diagAdjVariance_def,
          Matrix.of_apply, hne]
      · have hne' : (e.symm q : ℕ) ≠ γ := fun h ↦
          hqp (e.symm.injective (Fin.ext (by simp [h])))
        simp [show (e.symm q : ℕ) < γ + 1 ↔ (e.symm q : ℕ) < γ by omega]
    dsimp only [a]; rw [heq_m, sub_self]
  set M_step : ℝ := (9 / 2 : ℝ) * b * (13 * cEdgeSm * Ψ + cEdgeDet * η₂⁻¹ ^ 2 * p_bad) +
    (1 / 2 : ℝ) * b ^ 2 * (13 * cEdgeSm * Ψ + cEdgeDet * η₂⁻¹ ^ 4 * p_bad)
  have hstep_diag (γ : ℕ) (hγ : γ < Fintype.card (GoeUpTri N))
      (heq : (e ⟨γ, hγ⟩).val.1 = (e ⟨γ, hγ⟩).val.2) : |a γ - a (γ + 1)| ≤ M_step := by
    set p := e ⟨γ, hγ⟩; let ν := hybridCoordMeasure μ₁ μ₂ e γ
    have _ : ∀ q, IsProbabilityMeasure (ν q) := hybridCoordMeasure_prob μ₁ μ₂ e γ
    obtain ⟨hm2_1, _, hm4_1, _⟩ := truncGaussMeasure_moments hb_pos (hS_b p).1 (hS_b p).2 hB htail
    obtain ⟨hm2_2, _, hm4_2, _⟩ :=
      truncGaussMeasure_moments hb_pos (hSadj_b p).1 (hSadj_b p).2 hB htail
    have hvar_diff : |∫ t, t ^ 2 ∂(μ₁ p) - ∫ t, t ^ 2 ∂(μ₂ p)| ≤ 9 * b := by
      have hexp1 : Real.exp (-B ^ 2 / (4 * b)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      have hSdiff : |S p.val.1 p.val.2 - S_adj p.val.1 p.val.2| ≤ b := by
        rw [heq, abs_sub_comm]
        exact (abs_diagAdjVariance_sub_le hc₂ hrow p.val.2).2.trans
          (div_le_div_of_nonneg_right (by linarith) hNpos.le)
      rw [show ∫ t, t ^ 2 ∂(μ₁ p) - ∫ t, t ^ 2 ∂(μ₂ p) =
        (∫ t, t ^ 2 ∂(μ₁ p) - S p.val.1 p.val.2) + (S p.val.1 p.val.2 - S_adj p.val.1 p.val.2) -
        (∫ t, t ^ 2 ∂(μ₂ p) - S_adj p.val.1 p.val.2) by ring]
      have htri := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add hm2_1 hSdiff)) hm2_2)
      nlinarith
    have h4_sum : ∫ t, |t| ^ 4 ∂(μ₁ p) + ∫ t, |t| ^ 4 ∂(μ₂ p) ≤ 12 * b ^ 2 := by
      have h4eq : (fun t : ℝ ↦ |t| ^ 4) = fun t ↦ t ^ 4 :=
        funext fun t ↦ by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
      rw [h4eq]; linarith
    set Good : Set (GoeUpTri N → ℝ) := {x | (∀ q : GoeUpTri N, |x q| ≤ B) ∧
      ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
        ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩ else 0)‖ ≤ δ₁}
    have hνB (q : GoeUpTri N) : ∀ᵐ t ∂(ν q), |t| ≤ B := by
      dsimp only [ν]; rw [hybridCoordMeasure_def]
      split_ifs <;> exact truncGaussMeasure_ae_abs_le hB.le
    have hGood_bad : (Measure.pi ν).real Goodᶜ ≤ p_bad :=
      good_event_compl_le hνB ((hasHybridStrongLocalLaw_def _ _ _ _ _ _ _ _).mp hHSLL γ hγ.le)
    have hpt_bd (x : GoeUpTri N → ℝ) {M₂ M₄ : ℝ} (hM₂ : |iteratedDeriv 2 (fun s ↦
        F (Function.update x p s)) 0| ≤ M₂)
        (hM₄ : ∀ t ∈ Icc (-B) B, |iteratedDeriv 4 (fun s ↦ F (Function.update x p s)) t| ≤ M₄) :
        |(∫ t, F (Function.update x p t) ∂(μ₁ p)) -
          (∫ t, F (Function.update x p t) ∂(μ₂ p))| ≤
          (9 / 2 : ℝ) * b * M₂ + (1 / 2 : ℝ) * b ^ 2 * M₄ := by
      have hcd : ContDiff ℝ 4 (fun s : ℝ ↦ F (Function.update x p s)) := by
        have hsh : (fun s ↦ F (Function.update x p s)) = fun s ↦
            twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p 0) +
              s • Matrix.symmElementary p.val.1 p.val.2) E₁ E₂ η₂) :=
          funext fun s ↦ by dsimp only [F]; rw [symmMatrixOfCoords_update]
        rw [hsh]; exact (hF_cd _ (symmMatrixOfCoords_isHermitian _) p).of_le (by norm_num)
      have hM4_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ 0 ⟨by linarith, hB.le⟩)
      have ht := taylor_integral_sub_le_four (μ := μ₁ p) (ν := μ₂ p) hcd hB.le
        (truncGaussMeasure_ae_abs_le hB.le) (truncGaussMeasure_ae_abs_le hB.le) hM₄
        (integral_id_truncGaussMeasure _ _) (integral_id_truncGaussMeasure _ _)
        (integral_cube_truncGaussMeasure _ _) (integral_cube_truncGaussMeasure _ _)
      have h1 := mul_le_mul hvar_diff hM₂ (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h4_sum (by positivity : 0 ≤ M₄ / 24)
      linarith
    rw [show a γ - a (γ + 1) = _ from (hybrid_step_fubini μ₁ μ₂ e hF_meas hF_bd γ hγ).2.2]
    set Cg : ℝ := (9 / 2 : ℝ) * b * (13 * cEdgeSm * Ψ) + (1 / 2 : ℝ) * b ^ 2 * (13 * cEdgeSm * Ψ)
    set Cb : ℝ := (9 / 2 : ℝ) * b * (cEdgeDet * η₂⁻¹ ^ 2) +
      (1 / 2 : ℝ) * b ^ 2 * (cEdgeDet * η₂⁻¹ ^ 4)
    refine (abs_integral_le_of_good_bad (Good := Good) (Cg := Cg) (Cb := Cb) (p_bad := p_bad)
      (by positivity) (by positivity) hGood_bad (fun x hx ↦ ?_) (fun x ↦ ?_)).trans_eq
      (by dsimp only [Cg, Cb, M_step]; ring)
    · have hg0 := (good_deriv_bounds_at_coord hB.le hB50 hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ0 hΨ1
        hΛΨ hE₁ hE₂ hx.1 hx.2 p (t := 0) (by rw [abs_zero]; exact hB.le)).1 2
        (by norm_num) (by norm_num)
      refine hpt_bd x (by linarith) fun t ht ↦ ?_
      have hg4 := (good_deriv_bounds_at_coord hB.le hB50 hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ0 hΨ1
        hΛΨ hE₁ hE₂ hx.1 hx.2 p (t := t) (abs_le.mpr ht)).1 4 (by norm_num) (by norm_num)
      linarith
    · have hsh : (fun s ↦ F (Function.update x p s)) = fun s ↦
          twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p 0) +
            s • Matrix.symmElementary p.val.1 p.val.2) E₁ E₂ η₂) :=
        funext fun s ↦ by dsimp only [F]; rw [symmMatrixOfCoords_update]
      refine hpt_bd x ?_ fun t _ ↦ ?_
      · rw [hsh]; exact cEdgeDet_bound (symmMatrixOfCoords_isHermitian _) p.val.1 p.val.2 E₁ E₂ hη₂
          (hη.trans hη₁1) (by norm_num) (by norm_num) 0
      · rw [hsh]; exact cEdgeDet_bound (symmMatrixOfCoords_isHermitian _) p.val.1 p.val.2 E₁ E₂ hη₂
          (hη.trans hη₁1) (by norm_num) (by norm_num) t
  have htel : a 0 - a (Fintype.card (GoeUpTri N)) =
      ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), (a γ - a (γ + 1)) := by
    induction Fintype.card (GoeUpTri N) with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  let diagIdx : Finset ℕ := (Finset.range (Fintype.card (GoeUpTri N))).filter fun γ ↦
    if h : γ < Fintype.card (GoeUpTri N) then (e ⟨γ, h⟩).val.1 = (e ⟨γ, h⟩).val.2 else False
  have hmid : |a 0 - a (Fintype.card (GoeUpTri N))| ≤ (N : ℝ) * M_step := by
    rw [htel]
    calc |∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), (a γ - a (γ + 1))|
        ≤ ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), |a γ - a (γ + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ γ ∈ diagIdx, |a γ - a (γ + 1)| := by
          have hsub : diagIdx ⊆ Finset.range (Fintype.card (GoeUpTri N)) := Finset.filter_subset _ _
          rw [← Finset.sum_subset hsub]
          intro γ hγ hnot
          have hlt := Finset.mem_range.mp hγ
          have hne : (e ⟨γ, hlt⟩).val.1 ≠ (e ⟨γ, hlt⟩).val.2 := fun h ↦
            hnot (Finset.mem_filter.mpr ⟨hγ, by simp [hlt, h]⟩)
          rw [hstep_off γ hlt hne, abs_zero]
      _ ≤ ∑ _γ ∈ diagIdx, M_step := Finset.sum_le_sum fun γ hγ ↦ by
          have h' := Finset.mem_filter.mp hγ; have hlt := Finset.mem_range.mp h'.1
          exact hstep_diag γ hlt (by simpa [hlt] using h'.2)
      _ = (diagIdx.card : ℝ) * M_step := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * M_step := mul_le_mul_of_nonneg_right (card_upperTri_and_diag hN e).2
          (by dsimp only [M_step]; positivity)
  have htri : |∫ x, F x ∂gaussEnsembleMeasure S - ∫ x, F x ∂gaussEnsembleMeasure S_adj| ≤
      |∫ x, F x ∂gaussEnsembleMeasure S - ∫ x, F x ∂truncGaussEnsembleMeasure S B| +
      |a 0 - a (Fintype.card (GoeUpTri N))| +
      |∫ x, F x ∂gaussEnsembleMeasure S_adj - ∫ x, F x ∂truncGaussEnsembleMeasure S_adj B| := by
    rw [h0, hlast]
    have h1 := abs_sub_le (∫ x, F x ∂gaussEnsembleMeasure S)
      (∫ x, F x ∂truncGaussEnsembleMeasure S B) (∫ x, F x ∂gaussEnsembleMeasure S_adj)
    have h2 := abs_sub_le (∫ x, F x ∂truncGaussEnsembleMeasure S B)
      (∫ x, F x ∂truncGaussEnsembleMeasure S_adj B) (∫ x, F x ∂gaussEnsembleMeasure S_adj)
    rw [abs_sub_comm (∫ x, F x ∂truncGaussEnsembleMeasure S_adj B)] at h2; linarith
  have hcomb := diag_algebra_combine hN hc₂ hc₃ hΨ0 hη₂ (hη.trans hη₁1) hp_bad
    (Real.exp_pos _).le hC_sm_pos hC_det_pos (E_exp := Real.exp (-B ^ 2 / (2 * b)))
  dsimp only [M_step, b] at htr1 htr2 hmid hcomb ⊢
  linarith only [htri, htr1, htr2, hmid, hcomb]

private lemma exp_tail_le_half {N : ℕ} (hN : 1 ≤ N) {B b : ℝ}
    (hexp : Real.exp (-B ^ 2 / (4 * b)) ≤ (4 * (N : ℝ))⁻¹) :
    2 * Real.exp (-B ^ 2 / (2 * b)) ≤ 1 / 2 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsq : Real.exp (-B ^ 2 / (2 * b)) = (Real.exp (-B ^ 2 / (4 * b))) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; ring
  have hle : Real.exp (-B ^ 2 / (4 * b)) ≤ 1 / 4 :=
    hexp.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith))
  rw [hsq]; nlinarith [Real.exp_pos (-B ^ 2 / (4 * b))]

private lemma hybrid_nu_moment_props {N : ℕ} (hN : 1 ≤ N) {c₂ c₃ B m₃_c : ℝ}
    (hc₂ : 0 < c₂) (hB : 0 < B)
    (hexp : Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ)))) ≤ (4 * (N : ℝ))⁻¹)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS_sym : S.IsSymm)
    (hS : ∀ i j : Fin N, 0 ≤ S i j ∧ S i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    (μ : GoeUpTri N → Measure ℝ)
    (hμB : ∀ q, ∀ᵐ t ∂(μ q), |t| ≤ B) (hμ1 : ∀ q, ∫ t, t ∂(μ q) = 0)
    (hμ2 : ∀ q, ∫ t, t ^ 2 ∂(μ q) = S q.val.1 q.val.2)
    (hμ3 : ∀ q, ∫ t, |t| ^ 3 ∂(μ q) ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2))
    (hm₃_c : 0 ≤ m₃_c)
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) (γ : ℕ) :
    let ν := hybridCoordMeasure μ (fun p : GoeUpTri N ↦ truncGaussMeasure (S p.val.1 p.val.2) B) e γ
    (∀ q, ∀ᵐ t ∂(ν q), |t| ≤ B) ∧ (∀ q, ∫ t, t ∂(ν q) = 0) ∧
    (∀ q, ∫ t, t ^ 2 ∂(ν q) ≤ 2 * c₂ / (N : ℝ)) ∧
    (∀ q, ∫ t, |t| ^ 3 ∂(ν q) ≤ (m₃_c + 4 * (Real.sqrt c₂) ^ 3) * (N : ℝ) ^ (-(3 : ℝ) / 2)) ∧
    (∀ i : Fin N, |∑ k : Fin N, (∫ t, t ^ 2 ∂(ν (if h : i ≤ k then ⟨(i, k), h⟩
      else ⟨(k, i), le_of_not_ge h⟩))) - 1| ≤ (c₃ + c₂) / (N : ℝ)) := by
  intro ν
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set b : ℝ := c₂ / (N : ℝ); have hb_pos : 0 < b := div_pos hc₂ hNpos
  have htail : 2 * Real.exp (-B ^ 2 / (2 * b)) ≤ 1 / 2 := exp_tail_le_half hN hexp
  have hν2_diff (q : GoeUpTri N) : |∫ t, t ^ 2 ∂(ν q) - S q.val.1 q.val.2| ≤ c₂ / (N : ℝ) ^ 2 := by
    dsimp only [ν]; rw [hybridCoordMeasure_def]; split_ifs
    · obtain ⟨hm2q, _, _, _⟩ :=
        truncGaussMeasure_moments hb_pos (hS q.val.1 q.val.2).1 (hS q.val.1 q.val.2).2 hB htail
      calc |∫ t, t ^ 2 ∂truncGaussMeasure (S q.val.1 q.val.2) B - S q.val.1 q.val.2|
          ≤ 4 * b * Real.exp (-B ^ 2 / (4 * b)) := hm2q
        _ ≤ 4 * b * (4 * (N : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = c₂ / (N : ℝ) ^ 2 := by dsimp only [b]; field_simp [hNpos.ne']
    · rw [hμ2 q, sub_self, abs_zero]; positivity
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [ν]; rw [hybridCoordMeasure_def]; split_ifs
    · exact truncGaussMeasure_ae_abs_le hB.le
    · exact hμB q
  · dsimp only [ν]; rw [hybridCoordMeasure_def]; split_ifs
    · exact integral_id_truncGaussMeasure _ _
    · exact hμ1 q
  · have h1 := (abs_le.mp (hν2_diff q)).2
    have h2 : c₂ / (N : ℝ) ^ 2 ≤ c₂ / (N : ℝ) :=
      div_le_div_of_nonneg_left hc₂.le hNpos (by nlinarith)
    have h3 : S q.val.1 q.val.2 ≤ c₂ / (N : ℝ) := (hS q.val.1 q.val.2).2
    have h4 : 2 * c₂ / (N : ℝ) = c₂ / (N : ℝ) + c₂ / (N : ℝ) := by ring
    linarith
  · dsimp only [ν]; rw [hybridCoordMeasure_def]; split_ifs
    · obtain ⟨_, hm3q, _, _⟩ :=
        truncGaussMeasure_moments hb_pos (hS q.val.1 q.val.2).1 (hS q.val.1 q.val.2).2 hB htail
      have hsq := sqrt_div_pow_eq hc₂ hNpos 3
      have hnn : 0 ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2) := by positivity
      have hm3' : ∫ t, |t| ^ 3 ∂truncGaussMeasure (S q.val.1 q.val.2) B ≤
          4 * (Real.sqrt c₂) ^ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2) :=
        hm3q.trans_eq (by dsimp only [b]; rw [hsq]; norm_num; ring)
      linarith
    · have hnn : 0 ≤ 4 * (Real.sqrt c₂) ^ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2) := by positivity
      linarith [hμ3 q]
  · let pk (k : Fin N) : GoeUpTri N :=
      if h : i ≤ k then ⟨(i, k), h⟩ else ⟨(k, i), le_of_not_ge h⟩
    have hS_pk (k : Fin N) : S (pk k).val.1 (pk k).val.2 = S i k := by
      dsimp only [pk]; split_ifs
      · rfl
      · exact congr_fun (congr_fun hS_sym i) k
    have hdiff_sum : |∑ k : Fin N, (∫ t, t ^ 2 ∂(ν (pk k)) - S i k)| ≤ c₂ / (N : ℝ) := by
      calc |∑ k : Fin N, (∫ t, t ^ 2 ∂(ν (pk k)) - S i k)|
          ≤ ∑ k : Fin N, |∫ t, t ^ 2 ∂(ν (pk k)) - S i k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, (c₂ / (N : ℝ) ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by rw [← hS_pk k]; exact hν2_diff (pk k)
        _ = (N : ℝ) * (c₂ / (N : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = c₂ / (N : ℝ) := by field_simp [hNpos.ne']
    rw [show ∑ k : Fin N, ∫ t, t ^ 2 ∂(ν (pk k)) - 1 =
      (∑ k : Fin N, (∫ t, t ^ 2 ∂(ν (pk k)) - S i k)) + (∑ k : Fin N, S i k - 1) by
        rw [Finset.sum_sub_distrib]; ring]
    exact (abs_add_le _ _).trans (by linarith [hdiff_sum, hrow i, add_div c₃ c₂ (N : ℝ)])

private lemma step_algebra_T3_diag {N : ℕ} (hN : 1 ≤ N)
    {m₃_c Ψ η₂ p_bad C_sm C_det C_all c_tot Δ3 D3 : ℝ}
    (hm₃_c : 0 ≤ m₃_c) (hΨ0 : 0 < Ψ) (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1) (hp_bad : 0 ≤ p_bad)
    (hC_det : 0 ≤ C_det) (hCsm : C_sm ≤ C_all) (hCdet : C_det ≤ C_all) (hCall0 : 0 ≤ C_all)
    (hct0 : 0 ≤ c_tot) (hm3_ct5 : m₃_c ≤ c_tot ^ 5)
    (hD3_nn : 0 ≤ D3) (hΔ3 : Δ3 ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2))
    (hD3 : D3 ≤ 13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 3 * p_bad) :
    (1 / 6 : ℝ) * Δ3 * D3 ≤ 15 * C_all * c_tot ^ 5 *
      ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN32 : 0 ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hNpos.le _
  have hη35 : η₂⁻¹ ^ 3 ≤ η₂⁻¹ ^ 5 :=
    pow_le_pow_right₀ ((one_le_inv₀ hη₂).mpr hη₂1) (by norm_num)
  have hη5p0 : 0 ≤ η₂⁻¹ ^ 5 * p_bad := mul_nonneg (pow_nonneg (inv_nonneg.mpr hη₂.le) 5) hp_bad
  have hN32η5p : 0 ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad :=
    mul_nonneg (mul_nonneg hN32 (pow_nonneg (inv_nonneg.mpr hη₂.le) 5)) hp_bad
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hΔ3 (by norm_num : (0 : ℝ) ≤ 1 / 6))
    hD3 hD3_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (mul_nonneg hm₃_c hN32))
  have hbd1 : 13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 3 * p_bad ≤ 13 * C_all * (Ψ + η₂⁻¹ ^ 5 * p_bad) := by
    have h3 := mul_le_mul_of_nonneg_left hη35 (mul_nonneg hC_det hp_bad)
    have ha := mul_le_mul_of_nonneg_right hCsm hΨ0.le
    have hb := mul_le_mul_of_nonneg_right hCdet hη5p0
    have hnn := mul_nonneg hCall0 hη5p0
    linarith only [h3, ha, hb, hnn]
  have h2 := mul_le_mul_of_nonneg_left hbd1
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (mul_nonneg hm₃_c hN32))
  have h3 := mul_le_mul_of_nonneg_right hm3_ct5
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 6) hCall0)
      (add_nonneg (mul_nonneg hN32 hΨ0.le) hN32η5p))
  have hnn := mul_nonneg (mul_nonneg hCall0 (pow_nonneg hct0 5))
    (add_nonneg (mul_nonneg hN32 hΨ0.le) hN32η5p)
  have heq1 : (1 / 6 : ℝ) * (m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2)) *
      (13 * C_all * (Ψ + η₂⁻¹ ^ 5 * p_bad)) = m₃_c * ((13 / 6 : ℝ) * C_all *
      ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad)) := by ring
  have heq2 : c_tot ^ 5 * ((13 / 6 : ℝ) * C_all *
      ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad)) =
      (13 / 6 : ℝ) * (C_all * c_tot ^ 5 *
      ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad)) := by ring
  linarith only [hprod, h2, h3, hnn, heq1, heq2]

private lemma step_algebra_T3_off {N : ℕ} (hN : 1 ≤ N)
    {m₃_c Ψ η₂ p_bad C_k C_all c_tot K Δ3 D3 : ℝ}
    (hm₃_c : 0 ≤ m₃_c) (hΨ0 : 0 < Ψ) (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1) (hp_bad : 0 ≤ p_bad)
    (hC_k : 0 < C_k) (hCk : C_k ≤ C_all) (hCall0 : 0 ≤ C_all)
    (hct0 : 0 ≤ c_tot) (hm3_ct : m₃_c ≤ c_tot) (hK0 : 0 ≤ K) (hK_le : K ≤ 8 * c_tot ^ 2)
    (hD3_nn : 0 ≤ D3) (hΔ3 : Δ3 ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2))
    (hD3 : D3 ≤ C_k * K ^ 2 *
      (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad)) :
    (1 / 6 : ℝ) * Δ3 * D3 ≤ 15 * C_all * c_tot ^ 5 *
      ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ +
        (N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN32 : 0 ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hNpos.le _
  have hη35 : η₂⁻¹ ^ 3 ≤ η₂⁻¹ ^ 5 :=
    pow_le_pow_right₀ ((one_le_inv₀ hη₂).mpr hη₂1) (by norm_num)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hΔ3 (by norm_num : (0 : ℝ) ≤ 1 / 6))
    hD3 hD3_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (mul_nonneg hm₃_c hN32))
  have hsq_le : K ^ 2 ≤ 64 * c_tot ^ 4 :=
    (pow_le_pow_left₀ hK0 hK_le 2).trans_eq (by ring)
  have hc_prod : (1 / 6 : ℝ) * m₃_c * C_k * K ^ 2 ≤ 15 * C_all * c_tot ^ 5 := by
    have h2 := mul_le_mul (mul_le_mul hm3_ct hCk hC_k.le hct0)
      hsq_le (sq_nonneg K) (mul_nonneg hct0 hCall0)
    have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hnn := mul_nonneg hCall0 (pow_nonneg hct0 5)
    have heq1 : (1 / 6 : ℝ) * (m₃_c * C_k * K ^ 2) = (1 / 6 : ℝ) * m₃_c * C_k * K ^ 2 := by ring
    have heq2 : (1 / 6 : ℝ) * (c_tot * C_all * (64 * c_tot ^ 4)) =
        (64 / 6 : ℝ) * (C_all * c_tot ^ 5) := by ring
    linarith only [h2', hnn, heq1, heq2]
  have hr1 : (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 2) = (N : ℝ) ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hr2 : (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ)⁻¹ = (N : ℝ) ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]; congr 1; ring
  have hS_le : (N : ℝ) ^ (-(3 : ℝ) / 2) *
      (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad) ≤
      (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ +
      (N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad := by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη35 hp_bad) hN32
    have hexp1 : (N : ℝ) ^ (-(3 : ℝ) / 2) *
        (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad) =
        (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ +
        (N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * (η₂⁻¹ ^ 3 * p_bad) := by
      linear_combination Ψ * hr1 + hr2
    linarith only [hexp1, h3]
  have hSnn : 0 ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) *
      (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad) :=
    mul_nonneg hN32 (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hNpos.le _) hΨ0.le)) (inv_nonneg.mpr hNpos.le))
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hη₂.le) 3) hp_bad))
  have hm := mul_le_mul hc_prod hS_le hSnn
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) hCall0) (pow_nonneg hct0 5))
  have hpeq : (1 / 6 : ℝ) * (m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2)) *
      (C_k * K ^ 2 * (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad)) =
      ((1 / 6 : ℝ) * m₃_c * C_k * K ^ 2) * ((N : ℝ) ^ (-(3 : ℝ) / 2) *
        (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad)) := by ring
  linarith only [hprod, hm, hpeq]

private lemma step_algebra_T4 {N : ℕ} (hN : 1 ≤ N)
    {A4 Ψ η₂ p_bad C_sm C_det C_all c_tot Δ4 D4 : ℝ}
    (hA4_0 : 0 ≤ A4) (hA4_le : A4 ≤ 7 * c_tot ^ 5)
    (hΨ0 : 0 < Ψ) (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1) (hp_bad : 0 ≤ p_bad)
    (hC_det : 0 ≤ C_det) (hCsm : C_sm ≤ C_all) (hCdet : C_det ≤ C_all) (hCall0 : 0 ≤ C_all)
    (hct0 : 0 ≤ c_tot) (hD4_nn : 0 ≤ D4)
    (hΔ4 : Δ4 ≤ A4 * (N : ℝ) ^ (-(2 : ℝ)))
    (hD4 : D4 ≤ 13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad) :
    (1 / 24 : ℝ) * Δ4 * D4 ≤ 4 * C_all * c_tot ^ 5 *
      ((N : ℝ) ^ (-(2 : ℝ)) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN2 : 0 ≤ (N : ℝ) ^ (-(2 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hη45 : η₂⁻¹ ^ 4 ≤ η₂⁻¹ ^ 5 :=
    pow_le_pow_right₀ ((one_le_inv₀ hη₂).mpr hη₂1) (by norm_num)
  have hN2_32 : (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hη5p0 : 0 ≤ η₂⁻¹ ^ 5 * p_bad := mul_nonneg (pow_nonneg (inv_nonneg.mpr hη₂.le) 5) hp_bad
  have hN32η5p : 0 ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _)
      (pow_nonneg (inv_nonneg.mpr hη₂.le) 5)) hp_bad
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hΔ4 (by norm_num : (0 : ℝ) ≤ 1 / 24))
    hD4 hD4_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24) (mul_nonneg hA4_0 hN2))
  have hD4_le : 13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad ≤
      13 * C_all * (Ψ + η₂⁻¹ ^ 5 * p_bad) := by
    have h4 := mul_le_mul_of_nonneg_left hη45 (mul_nonneg hC_det hp_bad)
    have ha := mul_le_mul_of_nonneg_right hCsm hΨ0.le
    have hb := mul_le_mul_of_nonneg_right hCdet hη5p0
    have hnn := mul_nonneg hCall0 hη5p0
    linarith only [h4, ha, hb, hnn]
  have hN_le : (N : ℝ) ^ (-(2 : ℝ)) * (Ψ + η₂⁻¹ ^ 5 * p_bad) ≤
      (N : ℝ) ^ (-(2 : ℝ)) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad := by
    have := mul_le_mul_of_nonneg_right hN2_32 hη5p0; linarith only [this]
  have hD4N : (N : ℝ) ^ (-(2 : ℝ)) * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad) ≤
      13 * C_all * ((N : ℝ) ^ (-(2 : ℝ)) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad) := by
    have h1a := mul_le_mul_of_nonneg_left hD4_le hN2
    have h1b := mul_le_mul_of_nonneg_left hN_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13) hCall0)
    have heq : (N : ℝ) ^ (-(2 : ℝ)) * (13 * C_all * (Ψ + η₂⁻¹ ^ 5 * p_bad)) =
        13 * C_all * ((N : ℝ) ^ (-(2 : ℝ)) * (Ψ + η₂⁻¹ ^ 5 * p_bad)) := by ring
    linarith only [h1a, h1b, heq]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hA4_le (by norm_num : (0 : ℝ) ≤ 1 / 24)) hD4N
    (mul_nonneg hN2 (hD4_nn.trans hD4))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (pow_nonneg hct0 5)))
  have hnn : 0 ≤ C_all * c_tot ^ 5 *
      ((N : ℝ) ^ (-(2 : ℝ)) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad) :=
    mul_nonneg (mul_nonneg hCall0 (pow_nonneg hct0 5))
      (add_nonneg (mul_nonneg hN2 hΨ0.le) hN32η5p)
  have heq1 : (1 / 24 : ℝ) * (A4 * (N : ℝ) ^ (-(2 : ℝ))) *
      (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad) =
      ((1 / 24 : ℝ) * A4) *
        ((N : ℝ) ^ (-(2 : ℝ)) * (13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad)) := by ring
  have heq2 : (1 / 24 : ℝ) * (7 * c_tot ^ 5) *
      (13 * C_all * ((N : ℝ) ^ (-(2 : ℝ)) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad)) =
      (91 / 24 : ℝ) * (C_all * c_tot ^ 5 *
        ((N : ℝ) ^ (-(2 : ℝ)) * Ψ + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad)) := by ring
  linarith only [hprod, h1, hnn, heq1, heq2]

private lemma step_algebra_T5 {N : ℕ} (hN : 1 ≤ N)
    {A5 η₂ p_bad C_sm C_det C_all c_tot m5s : ℝ}
    (hA5_0 : 0 ≤ A5) (hA5_le : A5 ≤ 19 * c_tot ^ 5)
    (hη₂ : 0 < η₂) (hp_bad : 0 ≤ p_bad) (hC_sm : 0 < C_sm) (hC_det : 0 < C_det)
    (hCsm : C_sm ≤ C_all) (hCdet : C_det ≤ C_all) (hCall0 : 0 ≤ C_all) (hct0 : 0 ≤ c_tot)
    (hm5 : m5s ≤ A5 * (N : ℝ) ^ (-(5 : ℝ) / 2)) :
    (m5s / 120) * (C_sm + C_det * η₂⁻¹ ^ 5 * p_bad) ≤ C_all * c_tot ^ 5 *
      ((N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN52 : 0 ≤ (N : ℝ) ^ (-(5 : ℝ) / 2) := Real.rpow_nonneg hNpos.le _
  have hN52_32 : (N : ℝ) ^ (-(5 : ℝ) / 2) ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hη5p0 : 0 ≤ η₂⁻¹ ^ 5 * p_bad := mul_nonneg (pow_nonneg (inv_nonneg.mpr hη₂.le) 5) hp_bad
  have hN32η5p : 0 ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _)
      (pow_nonneg (inv_nonneg.mpr hη₂.le) 5)) hp_bad
  have hC5 : C_sm + C_det * η₂⁻¹ ^ 5 * p_bad ≤ C_all * (1 + η₂⁻¹ ^ 5 * p_bad) := by
    have hb := mul_le_mul_of_nonneg_right hCdet hη5p0; linarith only [hCsm, hb]
  have hN5 : (N : ℝ) ^ (-(5 : ℝ) / 2) * (1 + η₂⁻¹ ^ 5 * p_bad) ≤
      (N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad := by
    have := mul_le_mul_of_nonneg_right hN52_32 hη5p0; linarith only [this]
  have hC5_nn : 0 ≤ C_sm + C_det * η₂⁻¹ ^ 5 * p_bad :=
    add_nonneg hC_sm.le (mul_nonneg (mul_nonneg hC_det.le
      (pow_nonneg (inv_nonneg.mpr hη₂.le) 5)) hp_bad)
  have hprod := mul_le_mul (div_le_div_of_nonneg_right hm5 (by norm_num : (0 : ℝ) ≤ 120))
    hC5 hC5_nn (div_nonneg (mul_nonneg hA5_0 hN52) (by norm_num : (0 : ℝ) ≤ 120))
  have h2 := mul_le_mul (div_le_div_of_nonneg_right hA5_le (by norm_num : (0 : ℝ) ≤ 120))
    (mul_le_mul_of_nonneg_left hN5 hCall0)
    (mul_nonneg hCall0 (mul_nonneg hN52 (by linarith only [hη5p0])))
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 19) (pow_nonneg hct0 5))
      (by norm_num : (0 : ℝ) ≤ 120))
  have hnn : 0 ≤ C_all * c_tot ^ 5 *
      ((N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad) :=
    mul_nonneg (mul_nonneg hCall0 (pow_nonneg hct0 5)) (add_nonneg hN52 hN32η5p)
  have heq1 : A5 * (N : ℝ) ^ (-(5 : ℝ) / 2) / 120 * (C_all * (1 + η₂⁻¹ ^ 5 * p_bad)) =
      (A5 / 120) * (C_all * ((N : ℝ) ^ (-(5 : ℝ) / 2) * (1 + η₂⁻¹ ^ 5 * p_bad))) := by ring
  have heq2 : 19 * c_tot ^ 5 / 120 *
      (C_all * ((N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad)) =
      (19 / 120 : ℝ) * (C_all * c_tot ^ 5 *
        ((N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad)) := by ring
  linarith only [hprod, h2, hnn, heq1, heq2]

private lemma sum_four_weighted_le {C1 C2 x1 x2 x3 x4 x5 x6 t2 t3 t4 t5 : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hx4 : 0 ≤ x4) (hx5 : 0 ≤ x5) (hx6 : 0 ≤ x6)
    (h2 : t2 ≤ 2 * C1 * C2 * x6) (h3 : t3 ≤ 15 * C1 * C2 * (x1 + x2 + x3 + x4 + x5))
    (h4 : t4 ≤ 4 * C1 * C2 * (x2 + x5)) (h5 : t5 ≤ C1 * C2 * (x3 + x5)) :
    t2 + t3 + t4 + t5 ≤ 200 * C1 * C2 * (x1 + x2 + x3 + x4 + x5 + x6) := by
  have hC := mul_nonneg hC1 hC2
  have := mul_nonneg hC hx1; have := mul_nonneg hC hx2; have := mul_nonneg hC hx3
  have := mul_nonneg hC hx4; have := mul_nonneg hC hx5; have := mul_nonneg hC hx6
  linarith

private lemma step_algebra_combine {N : ℕ} (hN : 1 ≤ N)
    {c₂ c₃ m₃_c m₄_c m₅_c Ψ η₂ p_bad E_exp C_sm C_det C_k Δ2 Δ3 Δ4 m5s D2 D3 D4 : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (hm₃_c : 0 ≤ m₃_c) (hm₄_c : 0 ≤ m₄_c) (hm₅_c : 0 ≤ m₅_c)
    (hΨ0 : 0 < Ψ) (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1) (hp_bad : 0 ≤ p_bad) (hE_nn : 0 ≤ E_exp)
    (hC_sm : 0 < C_sm) (hC_det : 0 < C_det) (hC_k : 0 < C_k)
    (hD2_nn : 0 ≤ D2) (hD3_nn : 0 ≤ D3) (hD4_nn : 0 ≤ D4)
    (hΔ2 : Δ2 ≤ 4 * (c₂ / (N : ℝ)) * E_exp) (hD2 : D2 ≤ C_det * η₂⁻¹ ^ 2)
    (hΔ3 : Δ3 ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2))
    (hΔ4 : Δ4 ≤ (m₄_c + 6 * c₂ ^ 2) * (N : ℝ) ^ (-(2 : ℝ)))
    (hD4 : D4 ≤ 13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 4 * p_bad)
    (hm5 : m5s ≤ (m₅_c + 18 * (Real.sqrt c₂) ^ 5) * (N : ℝ) ^ (-(5 : ℝ) / 2))
    (isDiag : Prop) [Decidable isDiag]
    (hD3 : D3 ≤ if isDiag then 13 * C_sm * Ψ + C_det * η₂⁻¹ ^ 3 * p_bad
      else C_k * (2 * c₂ + (c₃ + c₂) + (m₃_c + 4 * (Real.sqrt c₂) ^ 3) + 1) ^ 2 *
        (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad)) :
    let c_tot := c₂ + c₃ + m₃_c + m₄_c + m₅_c + 1
    (1 / 2 : ℝ) * Δ2 * D2 + (1 / 6 : ℝ) * Δ3 * D3 + (1 / 24 : ℝ) * Δ4 * D4 +
      (m5s / 120) * (C_sm + C_det * η₂⁻¹ ^ 5 * p_bad) ≤
      200 * (C_sm + C_det + C_k + 1) * c_tot ^ 5 *
        ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ +
          (N : ℝ) ^ (-(5 : ℝ) / 2) +
          (if isDiag then (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ else 0) +
          (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad + η₂⁻¹ ^ 2 * E_exp) := by
  intro c_tot
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set C_all : ℝ := C_sm + C_det + C_k + 1
  have hct1 : 1 ≤ c_tot := by dsimp only [c_tot]; linarith only [hc₂, hc₃, hm₃_c, hm₄_c, hm₅_c]
  have hct0 : 0 ≤ c_tot := by linarith only [hct1]
  have hCall0 : 0 ≤ C_all := by dsimp only [C_all]; linarith only [hC_sm, hC_det, hC_k]
  have hc2_ct : c₂ ≤ c_tot := by dsimp only [c_tot]; linarith only [hc₃, hm₃_c, hm₄_c, hm₅_c]
  have hm3_ct : m₃_c ≤ c_tot := by dsimp only [c_tot]; linarith only [hc₂, hc₃, hm₄_c, hm₅_c]
  have hm4_ct : m₄_c ≤ c_tot := by dsimp only [c_tot]; linarith only [hc₂, hc₃, hm₃_c, hm₅_c]
  have hm5_ct : m₅_c ≤ c_tot := by dsimp only [c_tot]; linarith only [hc₂, hc₃, hm₃_c, hm₄_c]
  have hct_pow (k : ℕ) (hk : k ≤ 5) : c_tot ^ k ≤ c_tot ^ 5 := pow_le_pow_right₀ hct1 hk
  have hct_15 : c_tot ≤ c_tot ^ 5 := by simpa using hct_pow 1 (by norm_num)
  have hsc2_le : Real.sqrt c₂ ≤ c_tot := by
    have hsq : 0 ≤ (Real.sqrt c₂ - 1) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt c₂ ≤ c₂ + 1 := by nlinarith only [hsq, Real.sq_sqrt hc₂.le]
    dsimp only [c_tot]; linarith only [h1, hc₃, hm₃_c, hm₄_c, hm₅_c]
  have hsc2_3 : (Real.sqrt c₂) ^ 3 ≤ c_tot ^ 2 := by
    rw [show (Real.sqrt c₂) ^ 3 = c₂ * Real.sqrt c₂ by
      rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, Real.sq_sqrt hc₂.le]]
    exact (mul_le_mul hc2_ct hsc2_le (Real.sqrt_nonneg _) hct0).trans_eq (by ring)
  have hsc2_5 : (Real.sqrt c₂) ^ 5 ≤ c_tot ^ 3 := by
    rw [show (Real.sqrt c₂) ^ 5 = c₂ ^ 2 * Real.sqrt c₂ by
      rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, pow_add, pow_mul, pow_one, Real.sq_sqrt hc₂.le]]
    exact (mul_le_mul (pow_le_pow_left₀ hc₂.le hc2_ct 2) hsc2_le (Real.sqrt_nonneg _)
      (pow_nonneg hct0 2)).trans_eq (by ring)
  have hCsm : C_sm ≤ C_all := by dsimp only [C_all]; linarith only [hC_det, hC_k]
  have hCdet : C_det ≤ C_all := by dsimp only [C_all]; linarith only [hC_sm, hC_k]
  have hCk : C_k ≤ C_all := by dsimp only [C_all]; linarith only [hC_sm, hC_det]
  have hT2 : (1 / 2 : ℝ) * Δ2 * D2 ≤ 2 * C_all * c_tot ^ 5 * (η₂⁻¹ ^ 2 * E_exp) := by
    have hb_le : c₂ / (N : ℝ) ≤ c_tot ^ 5 := ((div_le_self hc₂.le hN1).trans hc2_ct).trans hct_15
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hΔ2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hD2 hD2_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (div_nonneg hc₂.le hNpos.le)) hE_nn))
    have h2 : C_det * (c₂ / (N : ℝ)) ≤ C_all * c_tot ^ 5 :=
      mul_le_mul hCdet hb_le (div_nonneg hc₂.le hNpos.le) hCall0
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two)
      (mul_nonneg (sq_nonneg η₂⁻¹) hE_nn)
    linarith only [hprod, h3]
  have h4le : m₄_c + 6 * c₂ ^ 2 ≤ 7 * c_tot ^ 5 := by
    have hsq := pow_le_pow_left₀ hc₂.le hc2_ct 2
    linarith only [hm4_ct.trans hct_15, hsq, hct_pow 2 (by norm_num)]
  have hT4 := step_algebra_T4 hN (add_nonneg hm₄_c (mul_nonneg (by norm_num) (sq_nonneg c₂)))
    h4le hΨ0 hη₂ hη₂1 hp_bad hC_det.le hCsm hCdet hCall0 hct0 hD4_nn hΔ4 hD4
  have hT5 := step_algebra_T5 hN
    (add_nonneg hm₅_c (mul_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg c₂) 5)))
    (by linarith only [hm5_ct.trans hct_15, hsc2_5, hct_pow 3 (by norm_num)])
    hη₂ hp_bad hC_sm hC_det hCsm hCdet hCall0 hct0 hm5
  have hx1 : 0 ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) (sq_nonneg _)
  have hx2 : 0 ≤ (N : ℝ) ^ (-(2 : ℝ)) * Ψ :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) hΨ0.le
  have hx3 : 0 ≤ (N : ℝ) ^ (-(5 : ℝ) / 2) := Real.rpow_nonneg hNpos.le _
  have hx4 : 0 ≤ if isDiag then (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ else 0 := by
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hNpos.le _) hΨ0.le
    · exact le_rfl
  have hx5 : 0 ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _)
      (pow_nonneg (inv_nonneg.mpr hη₂.le) 5)) hp_bad
  have hx6 : 0 ≤ η₂⁻¹ ^ 2 * E_exp := mul_nonneg (sq_nonneg η₂⁻¹) hE_nn
  have hT3 : (1 / 6 : ℝ) * Δ3 * D3 ≤ 15 * C_all * c_tot ^ 5 *
      ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ + (N : ℝ) ^ (-(5 : ℝ) / 2) +
        (if isDiag then (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ else 0) +
        (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad) := by
    by_cases hd : isDiag
    · rw [ite_eq_left hd] at hD3 ⊢
      have h0 := step_algebra_T3_diag hN hm₃_c hΨ0 hη₂ hη₂1 hp_bad hC_det.le hCsm hCdet hCall0
        hct0 (hm3_ct.trans hct_15) hD3_nn hΔ3 hD3
      exact h0.trans (mul_le_mul_of_nonneg_left (by linarith only [hx1, hx2, hx3])
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) hCall0) (pow_nonneg hct0 5)))
    · rw [ite_eq_right hd] at hD3 ⊢
      have hK0 : 0 ≤ 2 * c₂ + (c₃ + c₂) + (m₃_c + 4 * (Real.sqrt c₂) ^ 3) + 1 := by
        have h3 := pow_nonneg (Real.sqrt_nonneg c₂) 3; linarith only [hc₂, hc₃, hm₃_c, h3]
      have hK_le : 2 * c₂ + (c₃ + c₂) + (m₃_c + 4 * (Real.sqrt c₂) ^ 3) + 1 ≤ 8 * c_tot ^ 2 := by
        have hc1 : c_tot ≤ c_tot ^ 2 := by nlinarith only [hct1]
        dsimp only [c_tot] at hc1 ⊢; linarith only [hc1, hsc2_3, hc₂, hc₃, hm₃_c, hm₄_c, hm₅_c]
      exact (step_algebra_T3_off hN hm₃_c hΨ0 hη₂ hη₂1 hp_bad hC_k hCk hCall0 hct0 hm3_ct
        hK0 hK_le hD3_nn hΔ3 hD3).trans_eq (by congr 1; simp only [add_zero])
  exact sum_four_weighted_le hCall0 (pow_nonneg hct0 5) hx1 hx2 hx3 hx4 hx5 hx6 hT2 hT3 hT4 hT5

private lemma edgeCutoff_tilde_step_bound {N : ℕ} (hN : 1 ≤ N)
    {c₂ c₃ B κ η₁ η₂ δ₁ Ψ m₃_c m₄_c m₅_c p_bad : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (hB : 0 < B) (hB50 : 50 * B ≤ 1 / 2)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (hη₁1 : η₁ ≤ 1)
    (hδ₁0 : 0 ≤ δ₁) (hΨ0 : 0 < Ψ) (hΨ1 : 13 * Ψ ≤ 1 / 2)
    (hΛΨ : 3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 13 * Ψ)
    (hm₃_c : 0 ≤ m₃_c) (hm₄_c : 0 ≤ m₄_c) (hm₅_c : 0 ≤ m₅_c) (hp_bad : 0 ≤ p_bad)
    (hexp : Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ)))) ≤ (4 * (N : ℝ))⁻¹)
    (E₁ E₂ : ℝ) (hE₁ : |E₁ - 2| ≤ κ) (hE₂ : |E₂ - 2| ≤ κ)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS_sym : S.IsSymm)
    (hS : ∀ i j : Fin N, 0 ≤ S i j ∧ S i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    (μ : GoeUpTri N → Measure ℝ) [∀ q, IsProbabilityMeasure (μ q)]
    (hμB : ∀ q, ∀ᵐ t ∂(μ q), |t| ≤ B) (hμ1 : ∀ q, ∫ t, t ∂(μ q) = 0)
    (hμ2 : ∀ q, ∫ t, t ^ 2 ∂(μ q) = S q.val.1 q.val.2)
    (hμ3 : ∀ q, ∫ t, |t| ^ 3 ∂(μ q) ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2))
    (hμ4 : ∀ q, ∫ t, t ^ 4 ∂(μ q) ≤ m₄_c * (N : ℝ) ^ (-(2 : ℝ)))
    (hμ5 : ∀ q, ∫ t, |t| ^ 5 ∂(μ q) ≤ m₅_c * (N : ℝ) ^ (-(5 : ℝ) / 2))
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N)
    (γ : ℕ) (hγ : γ < Fintype.card (GoeUpTri N))
    (hSLL_γ : (Measure.pi (hybridCoordMeasure μ
        (fun p : GoeUpTri N ↦ truncGaussMeasure (S p.val.1 p.val.2) B) e γ)).real
      {x | ¬ ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
        ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩
            else 0)‖ ≤ δ₁} ≤ p_bad) :
    let μ_tr (p : GoeUpTri N) := truncGaussMeasure (S p.val.1 p.val.2) B
    let F (x : GoeUpTri N → ℝ) := twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
    let c_tot := c₂ + c₃ + m₃_c + m₄_c + m₅_c + 1
    |∫ x, F x ∂Measure.pi (hybridCoordMeasure μ μ_tr e γ) -
      ∫ x, F x ∂Measure.pi (hybridCoordMeasure μ μ_tr e (γ + 1))| ≤
      200 * (cEdgeSm + cEdgeDet + cEdgeKill + 1) * c_tot ^ 5 *
        ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ +
          (N : ℝ) ^ (-(5 : ℝ) / 2) +
          (if (e ⟨γ, hγ⟩).val.1 = (e ⟨γ, hγ⟩).val.2 then (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ else 0) +
          (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad +
          η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ))))) := by
  intro μ_tr F c_tot
  have hC_sm_pos : 0 < cEdgeSm :=
    exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le.choose_spec.1
  have hC_det_pos : 0 < cEdgeDet :=
    exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le_det.choose_spec.1
  have hC_k_pos : 0 < cEdgeKill := abs_integral_iteratedDeriv_three_edgeCutoff_le.choose_spec.1
  set p := e ⟨γ, hγ⟩; let ν := hybridCoordMeasure μ μ_tr e γ; set P := Measure.pi ν
  have _ : ∀ q, IsProbabilityMeasure (ν q) := hybridCoordMeasure_prob μ μ_tr e γ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set b : ℝ := c₂ / (N : ℝ); have hb_pos : 0 < b := div_pos hc₂ hNpos
  have htail : 2 * Real.exp (-B ^ 2 / (2 * b)) ≤ 1 / 2 := exp_tail_le_half hN hexp
  obtain ⟨hF_meas, hF_bd, hF_cd⟩ := edgeCutoff_F_meas_bd (N := N) E₁ E₂ hη₂
  obtain ⟨hin1, hin2, hfub⟩ := hybrid_step_fubini μ μ_tr e hF_meas hF_bd γ hγ
  obtain ⟨hνB, hν1', hν2_ub, hν3_ub, hν_row⟩ :=
    hybrid_nu_moment_props hN hc₂ hB hexp S hS_sym hS hrow μ hμB hμ1 hμ2 hμ3 hm₃_c e γ
  let D (k : ℕ) (x : GoeUpTri N → ℝ) : ℝ :=
    iteratedDeriv k (fun s ↦ F (Function.update x p s)) 0
  have hsh_x (x : GoeUpTri N → ℝ) : (fun s ↦ F (Function.update x p s)) = fun s ↦
      twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords (Function.update x p 0) +
        s • Matrix.symmElementary p.val.1 p.val.2) E₁ E₂ η₂) :=
    funext fun s ↦ by dsimp only [F]; rw [symmMatrixOfCoords_update]
  have hD_det_pt (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (x : GoeUpTri N → ℝ) :
      |D k x| ≤ cEdgeDet * η₂⁻¹ ^ k := by
    dsimp only [D]; rw [hsh_x x]
    exact cEdgeDet_bound (symmMatrixOfCoords_isHermitian _) p.val.1 p.val.2 E₁ E₂ hη₂
      (hη.trans hη₁1) hk1 hk5 0
  have hD_int (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : Integrable (D k) P := by
    have hc := continuous_iteratedDeriv_edgeCutoff_edgeResolventInt p E₁ E₂ hη₂ hk1 hk4
    exact Integrable.of_bound hc.aestronglyMeasurable (cEdgeDet * η₂⁻¹ ^ k)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hD_det_pt k hk1 (by omega) x)
  set Δ2 : ℝ := ∫ t, t ^ 2 ∂(μ p) - ∫ t, t ^ 2 ∂(μ_tr p)
  set Δ3 : ℝ := ∫ t, t ^ 3 ∂(μ p) - ∫ t, t ^ 3 ∂(μ_tr p)
  set Δ4 : ℝ := ∫ t, t ^ 4 ∂(μ p) - ∫ t, t ^ 4 ∂(μ_tr p)
  set m5s : ℝ := ∫ t, |t| ^ 5 ∂(μ p) + ∫ t, |t| ^ 5 ∂(μ_tr p)
  have hm5_nn : 0 ≤ m5s := add_nonneg (integral_nonneg fun _ ↦ by positivity)
    (integral_nonneg fun _ ↦ by positivity)
  set Good : Set (GoeUpTri N → ℝ) := {x | (∀ q : GoeUpTri N, |x q| ≤ B) ∧
    ∀ E' ∈ ({E₁, E₂} : Finset ℝ), ∀ a b : Fin N,
      ‖(symmMatrixOfCoords x - (⟨E', η₁⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨E', η₁⟩ else 0)‖ ≤ δ₁}
  have hGood_bad : P.real Goodᶜ ≤ p_bad := good_event_compl_le hνB hSLL_γ
  have hsplit_5 : |∫ x, F x ∂P - ∫ x, F x ∂Measure.pi (hybridCoordMeasure μ μ_tr e (γ + 1))| ≤
      (1 / 2 : ℝ) * |Δ2| * |∫ x, D 2 x ∂P| + (1 / 6 : ℝ) * |Δ3| * |∫ x, D 3 x ∂P| +
      (1 / 24 : ℝ) * |Δ4| * |∫ x, D 4 x ∂P| +
      (m5s / 120) * (cEdgeSm + cEdgeDet * η₂⁻¹ ^ 5 * p_bad) := by
    let lin (x : GoeUpTri N → ℝ) : ℝ :=
      (1 / 2 : ℝ) * Δ2 * D 2 x + (1 / 6 : ℝ) * Δ3 * D 3 x + (1 / 24 : ℝ) * Δ4 * D 4 x
    have hi2' := (hD_int 2 (by norm_num) (by norm_num)).const_mul ((1 / 2 : ℝ) * Δ2)
    have hi3' := (hD_int 3 (by norm_num) (by norm_num)).const_mul ((1 / 6 : ℝ) * Δ3)
    have hi4' := (hD_int 4 (by norm_num) (by norm_num)).const_mul ((1 / 24 : ℝ) * Δ4)
    have hlin_int : Integrable lin P := (hi2'.add hi3').add hi4'
    have hlin_val : ∫ x, lin x ∂P = (1 / 2 : ℝ) * Δ2 * ∫ x, D 2 x ∂P +
        (1 / 6 : ℝ) * Δ3 * ∫ x, D 3 x ∂P + (1 / 24 : ℝ) * Δ4 * ∫ x, D 4 x ∂P := by
      have h1 : ∫ x, lin x ∂P = ∫ x, ((1 / 2 : ℝ) * Δ2 * D 2 x + (1 / 6 : ℝ) * Δ3 * D 3 x) ∂P +
          ∫ x, ((1 / 24 : ℝ) * Δ4 * D 4 x) ∂P := integral_add (hi2'.add hi3') hi4'
      have h2 : ∫ x, ((1 / 2 : ℝ) * Δ2 * D 2 x + (1 / 6 : ℝ) * Δ3 * D 3 x) ∂P =
          ∫ x, ((1 / 2 : ℝ) * Δ2 * D 2 x) ∂P + ∫ x, ((1 / 6 : ℝ) * Δ3 * D 3 x) ∂P :=
        integral_add hi2' hi3'
      rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul]
    have hrem_bd : |∫ x, (((∫ t, F (Function.update x p t) ∂(μ p)) -
        (∫ t, F (Function.update x p t) ∂(μ_tr p))) - lin x) ∂P| ≤
        (m5s / 120) * cEdgeSm + ((m5s / 120) * (cEdgeDet * η₂⁻¹ ^ 5)) * p_bad := by
      refine abs_integral_le_of_good_bad (Good := Good) (by positivity) (by positivity) hGood_bad
        (fun x hx ↦ ?_) (fun x ↦ ?_)
      · have hcd : ContDiff ℝ 5 (fun s ↦ F (Function.update x p s)) := by
          rw [hsh_x x]; exact hF_cd _ (symmMatrixOfCoords_isHermitian _) p
        exact (taylor_integral_sub_five_split hcd hB.le (hμB p)
          (truncGaussMeasure_ae_abs_le hB.le) (M₅ := cEdgeSm) (fun t ht ↦
            (good_deriv_bounds_at_coord hB.le hB50 hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ0 hΨ1
              hΛΨ hE₁ hE₂ hx.1 hx.2 p (abs_le.mpr ht)).2)
          (hμ1 p) (integral_id_truncGaussMeasure _ _)).trans_eq (by ring)
      · have hcd : ContDiff ℝ 5 (fun s ↦ F (Function.update x p s)) := by
          rw [hsh_x x]; exact hF_cd _ (symmMatrixOfCoords_isHermitian _) p
        exact (taylor_integral_sub_five_split hcd hB.le (hμB p)
          (truncGaussMeasure_ae_abs_le hB.le) (M₅ := cEdgeDet * η₂⁻¹ ^ 5) (fun t _ ↦ by
            rw [hsh_x x]; exact cEdgeDet_bound (symmMatrixOfCoords_isHermitian _) p.val.1 p.val.2
              E₁ E₂ hη₂ (hη.trans hη₁1) (by norm_num) le_rfl t)
          (hμ1 p) (integral_id_truncGaussMeasure _ _)).trans_eq (by ring)
    rw [hfub]
    have hsub_int : ∫ x, ((∫ t, F (Function.update x p t) ∂(μ p)) -
        (∫ t, F (Function.update x p t) ∂(μ_tr p))) ∂P - ∫ x, lin x ∂P =
        ∫ x, (((∫ t, F (Function.update x p t) ∂(μ p)) -
          (∫ t, F (Function.update x p t) ∂(μ_tr p))) - lin x) ∂P :=
      (integral_sub (hin1.sub hin2) hlin_int).symm
    have htri := abs_sub_le (∫ x, ((∫ t, F (Function.update x p t) ∂(μ p)) -
      (∫ t, F (Function.update x p t) ∂(μ_tr p))) ∂P) (∫ x, lin x ∂P) 0
    simp only [sub_zero] at htri; rw [hsub_int] at htri
    have hlin_abs : |∫ x, lin x ∂P| ≤ (1 / 2 : ℝ) * |Δ2| * |∫ x, D 2 x ∂P| +
        (1 / 6 : ℝ) * |Δ3| * |∫ x, D 3 x ∂P| + (1 / 24 : ℝ) * |Δ4| * |∫ x, D 4 x ∂P| := by
      rw [hlin_val]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
    have hrem_eq : (m5s / 120) * cEdgeSm + ((m5s / 120) * (cEdgeDet * η₂⁻¹ ^ 5)) * p_bad =
        (m5s / 120) * (cEdgeSm + cEdgeDet * η₂⁻¹ ^ 5 * p_bad) := by ring
    linarith only [htri, hrem_bd, hrem_eq, hlin_abs]
  have hD2_det : |∫ x, D 2 x ∂P| ≤ cEdgeDet * η₂⁻¹ ^ 2 := by
    have h := norm_integral_le_of_norm_le (integrable_const (μ := P) (cEdgeDet * η₂⁻¹ ^ 2))
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hD_det_pt 2 (by norm_num) (by norm_num) x)
    rwa [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at h
  have hDk_bd (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
      |∫ x, D k x ∂P| ≤ 13 * cEdgeSm * Ψ + cEdgeDet * η₂⁻¹ ^ k * p_bad := by
    refine abs_integral_le_of_good_bad (Good := Good) (by positivity) (by positivity) hGood_bad
      (fun x hx ↦ ?_) (fun x ↦ hD_det_pt k hk1 (by omega) x)
    have hg := (good_deriv_bounds_at_coord hB.le hB50 hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ0 hΨ1
      hΛΨ hE₁ hE₂ hx.1 hx.2 p (t := 0) (by rw [abs_zero]; exact hB.le)).1 k hk1 hk4
    linarith
  obtain ⟨hm2_tr, _, hm4_tr, hm5_tr⟩ :=
    truncGaussMeasure_moments hb_pos (hS p.val.1 p.val.2).1 (hS p.val.1 p.val.2).2 hB htail
  have hΔ2 : |Δ2| ≤ 4 * (c₂ / (N : ℝ)) * Real.exp (-B ^ 2 / (4 * b)) := by
    dsimp only [Δ2]; rw [hμ2 p, abs_sub_comm]; exact hm2_tr
  have hΔ3 : |Δ3| ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
    dsimp only [Δ3]; rw [integral_cube_truncGaussMeasure, sub_zero]
    have h1 := norm_integral_le_integral_norm (f := fun t : ℝ ↦ t ^ 3) (μ := μ p)
    simp only [Real.norm_eq_abs, abs_pow] at h1; exact h1.trans (hμ3 p)
  have hΔ4 : |Δ4| ≤ (m₄_c + 6 * c₂ ^ 2) * (N : ℝ) ^ (-(2 : ℝ)) := by
    have h1 : |∫ t, t ^ 4 ∂(μ p)| ≤ m₄_c * (N : ℝ) ^ (-(2 : ℝ)) := by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]; exact hμ4 p
    have h2 : |∫ t, t ^ 4 ∂(μ_tr p)| ≤ 6 * c₂ ^ 2 * (N : ℝ) ^ (-(2 : ℝ)) := by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
      refine hm4_tr.trans_eq ?_
      dsimp only [b]; rw [div_pow, div_eq_mul_inv, Real.rpow_neg hNpos.le, Real.rpow_two]; ring
    exact (abs_sub _ _).trans (by linarith)
  have hm5_bd : m5s ≤ (m₅_c + 18 * (Real.sqrt c₂) ^ 5) * (N : ℝ) ^ (-(5 : ℝ) / 2) := by
    have hsq := sqrt_div_pow_eq hc₂ hNpos 5
    have h2 : ∫ t, |t| ^ 5 ∂(μ_tr p) ≤ 18 * (Real.sqrt c₂) ^ 5 * (N : ℝ) ^ (-(5 : ℝ) / 2) :=
      hm5_tr.trans_eq (by dsimp only [b]; rw [hsq]; norm_num; ring)
    dsimp only [m5s]; linarith [hμ5 p]
  have hD3_bd : |∫ x, D 3 x ∂P| ≤
      (if p.val.1 = p.val.2 then 13 * cEdgeSm * Ψ + cEdgeDet * η₂⁻¹ ^ 3 * p_bad
        else cEdgeKill * (2 * c₂ + (c₃ + c₂) + (m₃_c + 4 * (Real.sqrt c₂) ^ 3) + 1) ^ 2 *
          (Ψ ^ 2 + (N : ℝ) ^ (-(1 : ℝ) / 2) * Ψ + (N : ℝ)⁻¹ + η₂⁻¹ ^ 3 * p_bad)) := by
    split_ifs with hp_eq
    · exact hDk_bd 3 (by norm_num) (by norm_num)
    · exact abs_integral_iteratedDeriv_three_edgeCutoff_le.choose_spec.2 hN (by positivity)
        (by positivity) hB.le hB50 hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ0 hΨ1 hΛΨ (by positivity) hp_bad
        E₁ E₂ hE₁ hE₂ ν hνB hν1' hν2_ub hν3_ub hν_row hSLL_γ p hp_eq
  exact hsplit_5.trans (step_algebra_combine hN hc₂ hc₃ hm₃_c hm₄_c hm₅_c hΨ0 hη₂
    (hη.trans hη₁1) hp_bad (Real.exp_pos _).le hC_sm_pos hC_det_pos hC_k_pos
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hΔ2 hD2_det
    hΔ3 hΔ4 (hDk_bd 4 (by norm_num) le_rfl) hm5_bd (isDiag := p.val.1 = p.val.2) hD3_bd)

private lemma gauss_compare_final_algebra {N : ℕ} (hN : 1 ≤ N)
    {b B Ψ η₂ p_bad C_all c_tot mid tr_err : ℝ}
    (hb_pos : 0 < b) (hΨ0 : 0 < Ψ) (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1) (hp_bad : 0 ≤ p_bad)
    (hC1 : 1 ≤ C_all) (hct1 : 1 ≤ c_tot)
    (hmid : mid ≤ 200 * C_all * c_tot ^ 5 *
      ((N : ℝ) ^ 2 * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ +
          (N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad +
          η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b))) +
        (N : ℝ) * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ)))
    (htr : tr_err ≤ 6 * (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * b))) :
    mid + tr_err ≤ 500 * C_all * c_tot ^ 5 *
      ((N : ℝ) ^ ((1 : ℝ) / 2) * Ψ ^ 2 + Ψ + (N : ℝ) ^ (-(1 : ℝ) / 2) +
        (N : ℝ) ^ ((1 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad +
        (N : ℝ) ^ 2 * η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hη₂_inv1 : 1 ≤ η₂⁻¹ := (one_le_inv₀ hη₂).mpr hη₂1
  have hCc1 : (1 : ℝ) ≤ C_all * c_tot ^ 5 := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hct1)
  have hCc0 : 0 ≤ C_all * c_tot ^ 5 := by linarith only [hCc1]
  have hN2_1 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hNpos]; congr 1; ring
  have hN2_2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(2 : ℝ)) = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
  have hN2_3 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(5 : ℝ) / 2) = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hNpos]; congr 1; ring
  have hN1_diag : (N : ℝ) * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ) ≤ Ψ := by
    have h1 : (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2) = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) + -(3 : ℝ) / 2) := (Real.rpow_add hNpos _ _).symm
        _ = (N : ℝ) ^ (-(1 : ℝ) / 2) := by congr 1; ring
    have h2 : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := by
      rw [← Real.rpow_zero (N : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [← mul_assoc, h1]; exact mul_le_of_le_one_left hΨ0.le h2
  set S_tot : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2) * Ψ ^ 2 + Ψ + (N : ℝ) ^ (-(1 : ℝ) / 2) +
    (N : ℝ) ^ ((1 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad +
    (N : ℝ) ^ 2 * η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b))
  have hNU_eq : (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ +
      (N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad +
      η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b))) = S_tot := by
    dsimp only [S_tot]
    linear_combination (Ψ ^ 2) * hN2_1 + Ψ * hN2_2 + hN2_3 + (η₂⁻¹ ^ 5 * p_bad) * hN2_1
  have hS_t1 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * Ψ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hNpos.le _) (sq_nonneg _)
  have hS_t3 : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hNpos.le _
  have hS_t4 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) (pow_nonneg (inv_nonneg.mpr hη₂.le) 5))
      hp_bad
  have hS_t5 : 0 ≤ (N : ℝ) ^ 2 * η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b)) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
  have hΨ_le : Ψ ≤ S_tot := by dsimp only [S_tot]; linarith only [hS_t1, hS_t3, hS_t4, hS_t5]
  have hexp_le_S : (N : ℝ) ^ 2 * η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b)) ≤ S_tot := by
    dsimp only [S_tot]; linarith only [hS_t1, hΨ0, hS_t3, hS_t4]
  have hmid2 : mid ≤ 400 * C_all * c_tot ^ 5 * S_tot := by
    have hsum : (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ +
        (N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad +
        η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b))) +
        (N : ℝ) * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ) ≤ 2 * S_tot := by
      rw [hNU_eq]; linarith only [hN1_diag, hΨ_le]
    exact hmid.trans ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hC1]))
        (pow_nonneg (by linarith only [hct1]) 5))).trans_eq (by ring))
  have htr2 : tr_err ≤ 6 * C_all * c_tot ^ 5 * S_tot := by
    have hexp_le : Real.exp (-B ^ 2 / (2 * b)) ≤ Real.exp (-B ^ 2 / (4 * b)) :=
      Real.exp_le_exp.mpr (by
        have hpos : 0 ≤ B ^ 2 / (4 * b) :=
          div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hb_pos.le)
        have h1 : -B ^ 2 / (2 * b) = -(2 * (B ^ 2 / (4 * b))) := by field_simp [hb_pos.ne']; ring
        have h2 : -B ^ 2 / (4 * b) = -(B ^ 2 / (4 * b)) := by ring
        linarith only [hpos, h1, h2])
    have h3 : 6 * (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * b)) ≤
        6 * ((N : ℝ) ^ 2 * η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b))) := by
      have ha : Real.exp (-B ^ 2 / (2 * b)) ≤ η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b)) :=
        hexp_le.trans (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (n := 2) hη₂_inv1))
      have hb := mul_le_mul_of_nonneg_left ha
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg (N : ℝ)))
      linarith only [hb]
    have h4 := mul_le_mul hCc1 (h3.trans (mul_le_mul_of_nonneg_left hexp_le_S (by norm_num)))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg (N : ℝ)))
        (Real.exp_pos _).le) hCc0
    linarith only [htr, h4]
  have hnn : 0 ≤ C_all * c_tot ^ 5 * S_tot := mul_nonneg hCc0 (by linarith only [hΨ0, hΨ_le])
  linarith only [hmid2, htr2, hnn]

/-- **5th-order Edge Lindeberg Comparison** between any bounded 2-moment-matching product
ensemble `Measure.pi μ` (e.g. `twoPointEnsembleMeasure S M₃`) and `gaussEnsembleMeasure S` on
`twEdgeCut₁ ∘ edgeResolventInt`, using 1-step resolvent killing on the 3rd off-diagonal
derivative to reduce `N^(1/2) * Ψ` to `N^(1/2) * Ψ ^ 2 + Ψ + N ^ (-1/2)`. -/
theorem edgeCutoff_tilde_gauss_compare :
    ∃ C_g : ℝ, 0 < C_g ∧
    ∀ {N : ℕ}, 1 ≤ N →
    ∀ {c₂ c₃ B κ η₁ η₂ δ₁ Ψ m₃_c m₄_c m₅_c p_bad : ℝ},
      0 < c₂ → 0 ≤ c₃ → 0 < B → 50 * B ≤ 1 / 2 →
      0 ≤ κ → κ ≤ 1 / 2 → 0 < η₂ → η₂ ≤ η₁ → η₁ ≤ 1 →
      0 ≤ δ₁ → 0 < Ψ → 13 * Ψ ≤ 1 / 2 →
      3 * (η₁ / η₂) * (2 * Real.sqrt (κ + η₁) + δ₁) + 50 * B ≤ 13 * Ψ →
      0 ≤ m₃_c → 0 ≤ m₄_c → 0 ≤ m₅_c → 0 ≤ p_bad →
      Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ)))) ≤ (4 * (N : ℝ))⁻¹ →
      ∀ (E₁ E₂ : ℝ), |E₁ - 2| ≤ κ → |E₂ - 2| ≤ κ →
      ∀ (S : Matrix (Fin N) (Fin N) ℝ), S.IsSymm →
        (∀ i j : Fin N, 0 ≤ S i j ∧ S i j ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ)) →
      ∀ (μ : GoeUpTri N → Measure ℝ) [∀ q, IsProbabilityMeasure (μ q)],
        (∀ q, ∀ᵐ t ∂(μ q), |t| ≤ B) → (∀ q, ∫ t, t ∂(μ q) = 0) →
        (∀ q, ∫ t, t ^ 2 ∂(μ q) = S q.val.1 q.val.2) →
        (∀ q, ∫ t, |t| ^ 3 ∂(μ q) ≤ m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2)) →
        (∀ q, ∫ t, t ^ 4 ∂(μ q) ≤ m₄_c * (N : ℝ) ^ (-(2 : ℝ))) →
        (∀ q, ∫ t, |t| ^ 5 ∂(μ q) ≤ m₅_c * (N : ℝ) ^ (-(5 : ℝ) / 2)) →
      ∀ (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N),
        HasHybridStrongLocalLaw μ
          (fun p : GoeUpTri N ↦ truncGaussMeasure (S p.val.1 p.val.2) B) e E₁ E₂ η₁ δ₁ p_bad →
        |∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂) ∂Measure.pi μ -
          ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
            ∂gaussEnsembleMeasure S| ≤
          C_g * (c₂ + c₃ + m₃_c + m₄_c + m₅_c + 1) ^ 5 *
            ((N : ℝ) ^ ((1 : ℝ) / 2) * Ψ ^ 2 + Ψ + (N : ℝ) ^ (-(1 : ℝ) / 2) +
              (N : ℝ) ^ ((1 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad +
              (N : ℝ) ^ 2 * η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ))))) := by
  have hC_sm_pos : 0 < cEdgeSm :=
    exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le.choose_spec.1
  have hC_det_pos : 0 < cEdgeDet :=
    exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le_det.choose_spec.1
  have hC_k_pos : 0 < cEdgeKill := abs_integral_iteratedDeriv_three_edgeCutoff_le.choose_spec.1
  refine ⟨500 * (cEdgeSm + cEdgeDet + cEdgeKill + 1), by positivity,
    fun {N} hN {c₂ c₃ B κ η₁ η₂ δ₁ Ψ m₃_c m₄_c m₅_c p_bad} hc₂ hc₃ hB hB50 hκ0 hκ1 hη₂ hη hη₁1
      hδ₁0 hΨ0 hΨ1 hΛΨ hm₃_c hm₄_c hm₅_c hp_bad hexp E₁ E₂ hE₁ hE₂ S hS_sym hS hrow μ _ hμB hμ1
      hμ2 hμ3 hμ4 hμ5 e hHSLL ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set b : ℝ := c₂ / (N : ℝ); have hb_pos : 0 < b := div_pos hc₂ hNpos
  have htail : 2 * Real.exp (-B ^ 2 / (2 * b)) ≤ 1 / 2 := exp_tail_le_half hN hexp
  set F : (GoeUpTri N → ℝ) → ℝ :=
    fun x ↦ twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
  obtain ⟨hF_meas, hF_bd, _⟩ := edgeCutoff_F_meas_bd (N := N) E₁ E₂ hη₂
  have htr : |∫ x, F x ∂gaussEnsembleMeasure S - ∫ x, F x ∂truncGaussEnsembleMeasure S B| ≤
      6 * (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * b)) := by
    simpa using abs_integral_gaussEnsemble_sub_truncGaussEnsemble_le hb_pos
      (fun p ↦ hS p.val.1 p.val.2) hB zero_le_one htail hF_meas hF_bd
  let μ_tr (p : GoeUpTri N) := truncGaussMeasure (S p.val.1 p.val.2) B
  let a (γ : ℕ) : ℝ := ∫ x, F x ∂Measure.pi (hybridCoordMeasure μ μ_tr e γ)
  obtain ⟨h0_m, hlast_m⟩ := hybridCoordMeasure_endpoints μ μ_tr e
  have h0 : a 0 = ∫ x, F x ∂Measure.pi μ := by dsimp only [a]; rw [h0_m]
  have hlast : a (Fintype.card (GoeUpTri N)) = ∫ x, F x ∂truncGaussEnsembleMeasure S B := by
    dsimp only [a]; rw [hlast_m, truncGaussEnsembleMeasure_def]
  have htel : a 0 - a (Fintype.card (GoeUpTri N)) =
      ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), (a γ - a (γ + 1)) := by
    induction Fintype.card (GoeUpTri N) with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  set C_all : ℝ := cEdgeSm + cEdgeDet + cEdgeKill + 1
  set c_tot : ℝ := c₂ + c₃ + m₃_c + m₄_c + m₅_c + 1
  set U_step : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ ^ 2 + (N : ℝ) ^ (-(2 : ℝ)) * Ψ +
    (N : ℝ) ^ (-(5 : ℝ) / 2) + (N : ℝ) ^ (-(3 : ℝ) / 2) * η₂⁻¹ ^ 5 * p_bad +
    η₂⁻¹ ^ 2 * Real.exp (-B ^ 2 / (4 * b))
  have hstep (γ : ℕ) (hγ : γ < Fintype.card (GoeUpTri N)) :
      |a γ - a (γ + 1)| ≤ 200 * C_all * c_tot ^ 5 *
        (U_step + if (e ⟨γ, hγ⟩).val.1 = (e ⟨γ, hγ⟩).val.2 then (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ
          else 0) :=
    (edgeCutoff_tilde_step_bound hN hc₂ hc₃ hB hB50 hκ0 hκ1 hη₂ hη hη₁1 hδ₁0 hΨ0 hΨ1
      hΛΨ hm₃_c hm₄_c hm₅_c hp_bad hexp E₁ E₂ hE₁ hE₂ S hS_sym hS hrow μ hμB hμ1 hμ2 hμ3 hμ4
      hμ5 e γ hγ ((hasHybridStrongLocalLaw_def _ _ _ _ _ _ _ _).mp hHSLL γ hγ.le)).trans_eq
        (by dsimp only [C_all, c_tot, U_step]; ring)
  obtain ⟨hcard_all, hcard_diag⟩ := card_upperTri_and_diag hN e
  let diagIdx : Finset ℕ := (Finset.range (Fintype.card (GoeUpTri N))).filter fun γ ↦
    if h : γ < Fintype.card (GoeUpTri N) then (e ⟨γ, h⟩).val.1 = (e ⟨γ, h⟩).val.2 else False
  have hsum_diag : ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)),
      (if h : γ < Fintype.card (GoeUpTri N) then
        (if (e ⟨γ, h⟩).val.1 = (e ⟨γ, h⟩).val.2 then (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ else 0) else 0) ≤
      (N : ℝ) * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ) := by
    have heq : ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)),
        (if h : γ < Fintype.card (GoeUpTri N) then
          (if (e ⟨γ, h⟩).val.1 =
              (e ⟨γ, h⟩).val.2 then (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ else 0) else 0) =
        ∑ _γ ∈ diagIdx, ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ) := by
      dsimp only [diagIdx]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun γ hγ ↦ by simp only [Finset.mem_range.mp hγ, ↓reduceDIte]
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_diag (by positivity)
  have hmid : |a 0 - a (Fintype.card (GoeUpTri N))| ≤ 200 * C_all * c_tot ^ 5 *
      ((N : ℝ) ^ 2 * U_step + (N : ℝ) * ((N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ)) := by
    rw [htel]
    calc |∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), (a γ - a (γ + 1))|
        ≤ ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), |a γ - a (γ + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)), (200 * C_all * c_tot ^ 5 *
            (U_step + if h : γ < Fintype.card (GoeUpTri N) then
              (if (e ⟨γ, h⟩).val.1 = (e ⟨γ, h⟩).val.2 then (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ else 0)
              else 0)) :=
          Finset.sum_le_sum fun γ hγ ↦ by
            have hlt := Finset.mem_range.mp hγ; simp only [hlt, ↓reduceDIte]; exact hstep γ hlt
      _ = 200 * C_all * c_tot ^ 5 * ((Fintype.card (GoeUpTri N) : ℝ) * U_step +
            ∑ γ ∈ Finset.range (Fintype.card (GoeUpTri N)),
              (if h : γ < Fintype.card (GoeUpTri N) then
                (if (e ⟨γ, h⟩).val.1 = (e ⟨γ, h⟩).val.2 then (N : ℝ) ^ (-(3 : ℝ) / 2) * Ψ else 0)
                else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hcard_all (by dsimp only [U_step]; positivity))
              hsum_diag) (by positivity)
  have htri : |∫ x, F x ∂Measure.pi μ - ∫ x, F x ∂gaussEnsembleMeasure S| ≤
      |a 0 - a (Fintype.card (GoeUpTri N))| +
      |∫ x, F x ∂gaussEnsembleMeasure S - ∫ x, F x ∂truncGaussEnsembleMeasure S B| := by
    rw [h0, hlast]
    have h1 := abs_sub_le (∫ x, F x ∂Measure.pi μ) (∫ x, F x ∂truncGaussEnsembleMeasure S B)
      (∫ x, F x ∂gaussEnsembleMeasure S)
    rw [abs_sub_comm (∫ x, F x ∂truncGaussEnsembleMeasure S B)] at h1; exact h1
  have hC1 : (1 : ℝ) ≤ C_all := by
    dsimp only [C_all]; linarith only [hC_sm_pos, hC_det_pos, hC_k_pos]
  have hct1 : (1 : ℝ) ≤ c_tot := by
    dsimp only [c_tot]; linarith only [hc₂, hc₃, hm₃_c, hm₄_c, hm₅_c]
  exact htri.trans (gauss_compare_final_algebra hN hb_pos hΨ0 hη₂ (hη.trans hη₁1) hp_bad hC1 hct1
    hmid htr)

end EdgeGaussianComparison

end ProbabilityTheory
