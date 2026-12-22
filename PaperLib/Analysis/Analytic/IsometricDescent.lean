module

public import PaperLib.Analysis.Analytic.StarShapedIntegral

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Descent of Real Analyticity Along Closed Isometric Linear Embeddings

This module proves that real analyticity of a curve `F : ℝ → H` into a real Banach space `H`
descends across any closed isometric linear embedding `ι : H →L[ℝ] C` whenever `ι (F ε) = G ε`
holds locally for a real-analytic curve `G : ℝ → C`, under standard Lean axioms.

## Main declarations

* `AnalyticAt.of_isometry_comp`: pointwise descent of real analyticity along `ι : H →L[ℝ] C`.
* `AnalyticOnNhd.of_isometry_comp`: open-set descent of real analyticity along `ι : H →L[ℝ] C`.

## References

* Riccardo Molinarolo, *Existence of solutions for a singularly perturbed nonlinear
  non-autonomous transmission problem*, arXiv:2211.12533 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set Topology

/-- Real analyticity at `ε₀` descends across a closed isometric linear embedding `ι : H →L[ℝ] C`
of a real Banach space `H` whenever `ι (F ε) = G ε` on a neighborhood of `ε₀`. -/
theorem AnalyticAt.of_isometry_comp
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {ι : H →L[ℝ] C} (hι : Isometry ι) {F : ℝ → H} {G : ℝ → C} {ε₀ : ℝ}
    (hFG : ∀ᶠ ε in 𝓝 ε₀, ι (F ε) = G ε) (hG : AnalyticAt ℝ G ε₀) :
    AnalyticAt ℝ F ε₀ := by
  classical
  rw [AnalyticAt.iff_exists_multilinear_series_bound] at hG ⊢
  obtain ⟨ρ₁, hρ₁_pos, M, hM_pos, p, hp_norm, hp_sum⟩ := hG
  obtain ⟨r, hr_pos, hFG_ball⟩ := Metric.eventually_nhds_iff.mp hFG
  let ρ : ℝ := min ρ₁ r; have hρ_pos : 0 < ρ := lt_min hρ₁_pos hr_pos
  let a : ℕ → C := fun m ↦ p m (fun _ ↦ (1 : ℝ))
  have ha_norm : ∀ m, ‖a m‖ ≤ M * ρ₁⁻¹ ^ m := fun m ↦ ((p m).le_opNorm _).trans
    (by simpa only [norm_one, Finset.prod_const_one, mul_one] using hp_norm m)
  have ha_sum : ∀ ε ∈ Metric.ball ε₀ ρ, HasSum (fun m : ℕ ↦ (ε - ε₀) ^ m • a m) (G ε) :=
    fun ε hε ↦ (hp_sum ε (Metric.ball_subset_ball (min_le_left _ _) hε)).congr_fun fun m ↦ by
      rw [show (fun _ : Fin m ↦ ε - ε₀) = fun _ : Fin m ↦ (ε - ε₀) • (1 : ℝ) from by ext; simp,
        ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
  have ha_mem : ∀ m : ℕ, a m ∈ Set.range (ι : H → C) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      choose b hb using fun k (hk : k < m) ↦ ih k hk
      let g_diff : ℝ → C := fun t ↦ (t ^ m)⁻¹ • (G (ε₀ + t) - ∑ k ∈ Finset.range m, t ^ k • a k)
      have htend : Tendsto g_diff (𝓝[>] (0 : ℝ)) (𝓝 (a m)) := by
        rw [Metric.tendsto_nhds]; intro δ hδ
        let K_bd : ℝ := 2 * M * ρ₁⁻¹ ^ (m + 1); have hK1 : 0 < K_bd + 1 := by positivity
        let η : ℝ := min (min ρ (ρ₁ / 2)) (δ / (K_bd + 1))
        filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < η)] with t ⟨ht_pos, ht_lt⟩
        have hsum_full : HasSum (fun k : ℕ ↦ t ^ k • a k) (G (ε₀ + t)) := by
          simpa only [add_sub_cancel_left] using ha_sum (ε₀ + t) (by
            simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht_pos] using
              ht_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hsum_div : HasSum (fun k : ℕ ↦ t ^ k • a (k + m)) (g_diff t) :=
          (((hasSum_nat_add_iff' m).mpr hsum_full).const_smul (t ^ m)⁻¹).congr_fun fun k ↦ by
            rw [smul_smul, pow_add, mul_comm (t ^ k), ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero m ht_pos.ne'), one_mul]
        have hsum_tail : HasSum (fun k : ℕ ↦ t ^ (k + 1) • a (k + 1 + m)) (g_diff t - a m) := by
          simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, zero_add,
            add_right_comm] using (hasSum_nat_add_iff' 1).mpr hsum_div
        have htr_le : t * ρ₁⁻¹ ≤ 2⁻¹ :=
          (mul_le_mul_of_nonneg_right (ht_lt.trans_le ((min_le_left _ _).trans
            (min_le_right _ _))).le (by positivity)).trans_eq
            (by rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hρ₁_pos.ne', one_mul])
        have hterm : ∀ k : ℕ, ‖t ^ (k + 1) • a (k + 1 + m)‖ ≤
            (M * ρ₁⁻¹ ^ (m + 1) * t) * (2⁻¹ : ℝ) ^ k := fun k ↦ by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht_pos.le _)]
          refine (mul_le_mul_of_nonneg_left (ha_norm _) (by positivity)).trans ?_
          rw [show t ^ (k + 1) * (M * ρ₁⁻¹ ^ (k + 1 + m)) = (M * ρ₁⁻¹ ^ (m + 1) * t) *
              (t * ρ₁⁻¹) ^ k by rw [pow_add, pow_add, pow_add, pow_one, pow_one, mul_pow]; ring]
          gcongr
        have hgeom : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) := by
          simpa only [one_div] using summable_geometric_two
        have hs2 : ∀ s : Finset ℕ, ∑ k ∈ s, (2⁻¹ : ℝ) ^ k ≤ ∑' k : ℕ, (2⁻¹ : ℝ) ^ k := fun s ↦
          hgeom.sum_le_tsum s fun _ _ ↦ by positivity
        have hnorm_le : ‖g_diff t - a m‖ ≤ K_bd * t :=
          le_of_tendsto hsum_tail.norm <| Filter.Eventually.of_forall fun s ↦
            ((norm_sum_le s _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)).trans <|
              (Finset.mul_sum _ _ _).symm.trans_le <| (mul_le_mul_of_nonneg_left (hs2 s)
                (by positivity)).trans_eq (by rw [tsum_geometric_inv_two]; dsimp only [K_bd]; ring)
        rw [dist_eq_norm]
        exact hnorm_le.trans_lt <| ((mul_lt_mul_of_pos_right (lt_add_one K_bd) ht_pos).trans
          (mul_lt_mul_of_pos_left (ht_lt.trans_le (min_le_right _ _)) hK1)).trans_eq
          (mul_div_cancel₀ δ hK1.ne')
      refine hι.isClosedEmbedding.isClosed_range.mem_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hρ_pos] with t ht
      have hFG_t : ι (F (ε₀ + t)) = G (ε₀ + t) := hFG_ball (by
        simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_le (min_le_right _ _))
      refine ⟨(t ^ m)⁻¹ • (F (ε₀ + t) - ∑ k ∈ Finset.range m, t ^ k •
          if hk : k < m then b k hk else 0), ?_⟩
      simp only [g_diff, map_smul, map_sub, map_sum, hFG_t]; congr 2
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hkm : k < m := Finset.mem_range.mp hk; split_ifs; rw [hb]
  choose b hb using ha_mem
  have hb_norm : ∀ m, ‖b m‖ ≤ M * ρ⁻¹ ^ m := fun m ↦ by
    have : ‖b m‖ = ‖a m‖ := by
      rw [← dist_zero_right, ← dist_zero_right, ← map_zero ι, ← hb m, hι.dist_eq]
    exact this ▸ (ha_norm m).trans (by gcongr; exact min_le_left _ _)
  refine ⟨ρ, hρ_pos, M, hM_pos, fun m ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (b m),
    fun m ↦ by rw [ContinuousMultilinearMap.norm_mkPiRing]; exact hb_norm m, fun ε hε ↦ ?_⟩
  have hsummable : Summable fun m : ℕ ↦ (ε - ε₀) ^ m • b m :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [norm_smul, norm_pow, Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hb_norm m) (by positivity)).trans_eq
        (by rw [div_eq_mul_inv, mul_pow]; ring))
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ_pos).mpr
        (by simpa [Metric.mem_ball, dist_eq_norm] using hε))).mul_left M)).of_norm
  have hsum_ι : HasSum (fun m : ℕ ↦ (ε - ε₀) ^ m • a m) (ι (∑' m : ℕ, (ε - ε₀) ^ m • b m)) :=
    (hsummable.hasSum.map ι.toAddMonoidHom ι.continuous).congr_fun fun m ↦ by
      symm; change ι ((ε - ε₀) ^ m • b m) = (ε - ε₀) ^ m • a m; rw [map_smul, hb m]
  have hs := hsummable.hasSum
  rw [hι.injective ((hsum_ι.unique (ha_sum ε hε)).trans
    (hFG_ball ((mem_ball.mp hε).trans_le (min_le_right _ _))).symm)] at hs
  exact hs.congr_fun fun m ↦ by
    rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin]

/-- Open-set real analyticity descent across a closed isometric linear embedding `ι : H →L[ℝ] C`
of a real Banach space `H`. -/
theorem AnalyticOnNhd.of_isometry_comp
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {ι : H →L[ℝ] C} (hι : Isometry ι) {F : ℝ → H} {G : ℝ → C} {U : Set ℝ}
    (hU : IsOpen U) (hFG : ∀ ε ∈ U, ι (F ε) = G ε) (hG : AnalyticOnNhd ℝ G U) :
    AnalyticOnNhd ℝ F U :=
  fun ε₀ hε₀ ↦ (hG ε₀ hε₀).of_isometry_comp hι (Filter.eventually_of_mem (hU.mem_nhds hε₀) hFG)
