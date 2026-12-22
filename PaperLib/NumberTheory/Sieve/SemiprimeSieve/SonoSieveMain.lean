module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.BilinearApprox

import PaperLib.NumberTheory.Sieve.SemiprimeSieve.PrimeAsymptotics
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveDiagonalization
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SieveIntegration

/-!
# Main-Term Asymptotics for Sono's Multidimensional Sieve ($S_1$ and $S_{2,A}$)

This module proves the main-term asymptotic limits for `sonoS1Main` and `sonoS2AMain`.

## Main declarations

- `tendsto_sqfreeTotientSum_wTrick_div`
- `tendsto_sonoS1Main_div`, `tendsto_sonoS2AMain_div`

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory SemiprimeSieve
open scoped Topology

namespace PaperLib.SemiprimeSieve

/-! ### 3. Main-term asymptotics for $S_1$ and $S_{2,A}$ -/

/-- Helper: ratio `Nat.sqfreeTotientSum (wTrickModulus N) (N^(θ/2 - δ)) / (c_W * log R_real) → 1`,
and similarly at `⌈R_real⌉₊`. -/
theorem tendsto_sqfreeTotientSum_wTrick_div {θ δ : ℝ} (hδ₁ : δ < θ / 2) :
    Tendsto (fun N : ℕ ↦
      Nat.sqfreeTotientSum (wTrickModulus N) ((N : ℝ) ^ (θ / 2 - δ)) /
        (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
          Real.log ((N : ℝ) ^ (θ / 2 - δ)))) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ ↦
      Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) /
        (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
          Real.log ((N : ℝ) ^ (θ / 2 - δ)))) atTop (𝓝 1) := by
  have hexp : 0 < θ / 2 - δ := by linarith
  obtain ⟨E, hE_nn, hE_bd, hE_lim⟩ := exists_sqfreeTotientSum_wTrick_err_div_cW
  have h1 : Tendsto (fun N : ℕ ↦
      Nat.sqfreeTotientSum (wTrickModulus N) ((N : ℝ) ^ (θ / 2 - δ)) /
        (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
          Real.log ((N : ℝ) ^ (θ / 2 - δ)))) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmaj : Tendsto (fun N : ℕ ↦
        (θ / 2 - δ)⁻¹ * (E N /
          (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ))))
        atTop (𝓝 0) := by
      simpa using hE_lim.const_mul (θ / 2 - δ)⁻¹
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [eventually_ge_atTop 16] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hR1 : 1 ≤ (N : ℝ) ^ (θ / 2 - δ) := Real.one_le_rpow hN1.le hexp.le
    have hlogR : Real.log ((N : ℝ) ^ (θ / 2 - δ)) = (θ / 2 - δ) * Real.log (N : ℝ) :=
      Real.log_rpow hN_pos _
    have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
    have hφ_pos : (0 : ℝ) < ((wTrickModulus N).totient : ℝ) :=
      Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
    set D : ℝ := ((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
      Real.log ((N : ℝ) ^ (θ / 2 - δ))
    have hD_pos : 0 < D := by dsimp [D]; rw [hlogR]; positivity
    rw [Real.norm_eq_abs, div_sub_one hD_pos.ne', abs_div, abs_of_pos hD_pos]
    calc |Nat.sqfreeTotientSum (wTrickModulus N) ((N : ℝ) ^ (θ / 2 - δ)) - D| / D
        ≤ E N / D := div_le_div_of_nonneg_right (hE_bd N hN _ hR1) hD_pos.le
      _ = (θ / 2 - δ)⁻¹ * (E N /
            (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ))) := by
          dsimp [D]; rw [hlogR]; field_simp [hexp.ne', hW_pos.ne', hφ_pos.ne', hlogN.ne']
  refine ⟨h1, ?_⟩
  -- For ⌈R_real⌉₊, difference from S_W(R_real) is at most 1, and 1 / (c_W * log R_real) → 0
  have hinv_zero : Tendsto (fun N : ℕ ↦
      1 / (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
        Real.log ((N : ℝ) ^ (θ / 2 - δ)))) atTop (𝓝 0) := by
    have hW_log := tendsto_wTrickModulus_div_log_rpow_zero (α := 1) one_pos
    have hmaj : Tendsto (fun N : ℕ ↦
        (θ / 2 - δ)⁻¹ * ((wTrickModulus N : ℝ) / (Real.log (N : ℝ)) ^ (1 : ℝ))) atTop (𝓝 0) := by
      simpa using hW_log.const_mul (θ / 2 - δ)⁻¹
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 16] with N hN
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hlogR : 0 < Real.log ((N : ℝ) ^ (θ / 2 - δ)) := Real.log_pos (Real.one_lt_rpow hN1 hexp)
      have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
      have hφ_pos : (0 : ℝ) < ((wTrickModulus N).totient : ℝ) :=
        Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
      positivity
    · filter_upwards [eventually_ge_atTop 16] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
      have hlogR : Real.log ((N : ℝ) ^ (θ / 2 - δ)) = (θ / 2 - δ) * Real.log (N : ℝ) :=
        Real.log_rpow hN_pos _
      have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
      have hφ1 : (1 : ℝ) ≤ ((wTrickModulus N).totient : ℝ) :=
        Nat.one_le_cast.mpr (totient_wTrickModulus_pos N)
      rw [hlogR, Real.rpow_one]
      have h1_le : (wTrickModulus N : ℝ)⁻¹ ≤
          ((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hφ1 hW_pos.le
      calc 1 / (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
              ((θ / 2 - δ) * Real.log (N : ℝ)))
          ≤ 1 / ((wTrickModulus N : ℝ)⁻¹ * ((θ / 2 - δ) * Real.log (N : ℝ))) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_right h1_le (by positivity))
        _ = (θ / 2 - δ)⁻¹ * ((wTrickModulus N : ℝ) / Real.log (N : ℝ)) := by
            field_simp [hexp.ne', hW_pos.ne', hlogN.ne']
  have hdiff_zero : Tendsto (fun N : ℕ ↦
      (Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) -
        Nat.sqfreeTotientSum (wTrickModulus N) ((N : ℝ) ^ (θ / 2 - δ))) /
        (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
          Real.log ((N : ℝ) ^ (θ / 2 - δ)))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hinv_zero
    · filter_upwards [eventually_ge_atTop 16] with N hN
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hlogR : 0 < Real.log ((N : ℝ) ^ (θ / 2 - δ)) := Real.log_pos (Real.one_lt_rpow hN1 hexp)
      have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
      have hφ_pos : (0 : ℝ) < ((wTrickModulus N).totient : ℝ) :=
        Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
      have hsub : Nat.sqfreeCoprimeFinset (wTrickModulus N) ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊ ⊆
          Nat.sqfreeCoprimeFinset (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ := by
        intro u hu
        rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨a, b, c, d⟩
        exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨a, b.trans (Nat.floor_le_ceil _), c, d⟩
      have hge : Nat.sqfreeTotientSum (wTrickModulus N) ((N : ℝ) ^ (θ / 2 - δ)) ≤
          Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) := by
        rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def, Nat.floor_natCast]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      exact div_nonneg (sub_nonneg.mpr hge) (by positivity)
    · filter_upwards [eventually_ge_atTop 16] with N hN
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hlogR : 0 < Real.log ((N : ℝ) ^ (θ / 2 - δ)) := Real.log_pos (Real.one_lt_rpow hN1 hexp)
      have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
      have hφ_pos : (0 : ℝ) < ((wTrickModulus N).totient : ℝ) :=
        Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
      have hsub : Nat.sqfreeCoprimeFinset (wTrickModulus N) ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊ ⊆
          Nat.sqfreeCoprimeFinset (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ := by
        intro u hu
        rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨a, b, c, d⟩
        exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨a, b.trans (Nat.floor_le_ceil _), c, d⟩
      have hsdiff_sub :
          Nat.sqfreeCoprimeFinset (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ \
            Nat.sqfreeCoprimeFinset (wTrickModulus N) ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊ ⊆
          {⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊} := by
        intro u hu
        rcases Finset.mem_sdiff.mp hu with ⟨h1, h2⟩
        rcases Nat.mem_sqfreeCoprimeFinset_iff.mp h1 with ⟨a, b, c, d⟩
        have hgt : ⌊(N : ℝ) ^ (θ / 2 - δ)⌋₊ < u := by
          by_contra hle; exact h2 (Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨a, by omega, c, d⟩)
        have hceil_le : ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ ≤ u :=
          Nat.ceil_le.mpr ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)).le
        exact Finset.mem_singleton.mpr (by omega)
      have hle1 : Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) -
          Nat.sqfreeTotientSum (wTrickModulus N) ((N : ℝ) ^ (θ / 2 - δ)) ≤ 1 := by
        rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def, Nat.floor_natCast,
          ← Finset.sum_sdiff hsub, add_sub_cancel_right]
        calc _ ≤ ∑ u ∈ ({⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊} : Finset ℕ), (u.totient : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun _ _ _ ↦ by positivity
          _ = ((⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).totient : ℝ)⁻¹ := Finset.sum_singleton _ _
          _ ≤ 1 := by
              have hpos : 1 ≤ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ :=
                Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
              exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hpos))
      exact div_le_div_of_nonneg_right hle1 (by positivity)
  have hsum := h1.add hdiff_zero
  rw [add_zero] at hsum
  refine hsum.congr fun N ↦ by ring

private lemma tendsto_floor_wTrickCutoff_atTop :
    Tendsto (fun N : ℕ ↦ ⌊wTrickCutoff N⌋₊) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp tendsto_wTrickCutoff_atTop (b : ℝ)
  exact ⟨N₀, fun N hN ↦ Nat.le_floor (hN₀ N hN)⟩

/-- Main-term asymptotic for $S_1$:
`sonoS1Main θ δ N F / sonoNormFactor k θ δ N → ((θ - 2 * δ) / 2) * sonoIntegralI k F`. -/
theorem tendsto_sonoS1Main_div
    {k : ℕ} (hk : 1 ≤ k) {θ δ : ℝ} (hδ₁ : δ < θ / 2)
    {F : (Fin k → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk k → F u = 0) :
    Tendsto (fun N : ℕ ↦ sonoS1Main θ δ N F / sonoNormFactor k θ δ N)
      atTop (𝓝 (((θ - 2 * δ) / 2) * sonoIntegralI k F)) := by
  have hexp : 0 < θ / 2 - δ := by linarith
  have hθ' : 0 < θ - 2 * δ := by linarith
  obtain ⟨M_F, L_F, hM_F, hL_F, hF_bd, hF_lip⟩ :=
    exists_bound_and_lipschitz_of_contDiff_simplexRk hF_smooth hF_supp
  obtain ⟨C₁, hC₁, hdiag⟩ := abs_selbergS1QuadForm_sub_diag_le k
  obtain ⟨E, hE_nn, hE_bd, hE_lim⟩ := exists_sqfreeTotientSum_wTrick_err_div_cW
  obtain ⟨hSW_lim, hSWc_lim⟩ := tendsto_sqfreeTotientSum_wTrick_div hδ₁
  -- Reduce to showing Q_S1 / (c_W * log R_real)^k → sonoIntegralI k F
  have hQ_lim :
      Tendsto (fun N : ℕ ↦
        (∑ v₁ ∈ Nat.selbergSupportFinset k (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          ∑ v₂ ∈ Nat.selbergSupportFinset k (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
            if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
              Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) v₁ *
              Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) v₂ /
              ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
            else 0) /
          (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
            Real.log ((N : ℝ) ^ (θ / 2 - δ))) ^ k)
        atTop (𝓝 (sonoIntegralI k F)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose bin count m₁ so the Lipschitz discretization error is < ε / 3
    set K_lip : ℝ := (k : ℝ) * 2 ^ (k - 1) * (6 * M_F * L_F)
    obtain ⟨m₁, hm₁_pos, hm₁_lt⟩ : ∃ m₁ : ℕ, 1 ≤ m₁ ∧ K_lip / (m₁ : ℝ) < ε / 3 := by
      obtain ⟨m₁, hm₁⟩ := exists_nat_gt (K_lip / (ε / 3))
      refine ⟨max 1 m₁, le_max_left _ _, ?_⟩
      have hm1_pos : (0 : ℝ) < (max 1 m₁ : ℕ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      rw [div_lt_iff₀ hm1_pos]
      have hgt : K_lip / (ε / 3) < (max 1 m₁ : ℕ) :=
        hm₁.trans_le (Nat.cast_le.mpr (le_max_right _ _))
      rw [div_lt_iff₀ (by positivity)] at hgt
      linarith
    have hB0_lim : Tendsto (fun N : ℕ ↦ ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp
          tendsto_floor_wTrickCutoff_atTop).atTop_add tendsto_const_nhds)
    have hdiag_lim : Tendsto (fun N : ℕ ↦
        (C₁ * M_F ^ 2 + (k : ℝ) ^ 2 * M_F ^ 2) * ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹ *
          (Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) /
            (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
              Real.log ((N : ℝ) ^ (θ / 2 - δ)))) ^ k) atTop (𝓝 0) := by
      simpa using ((hB0_lim.const_mul (C₁ * M_F ^ 2 + (k : ℝ) ^ 2 * M_F ^ 2)).mul
        (hSWc_lim.pow k))
    have hE_scaled : Tendsto (fun N : ℕ ↦
        (k : ℝ) * 2 ^ (k - 1) * (2 * (m₁ : ℝ) * M_F ^ 2) * ((θ / 2 - δ)⁻¹ *
          (E N / (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ)))))
        atTop (𝓝 0) := by
      simpa using (hE_lim.const_mul (θ / 2 - δ)⁻¹).const_mul
        ((k : ℝ) * 2 ^ (k - 1) * (2 * (m₁ : ℝ) * M_F ^ 2))
    have hev : ∀ᶠ N : ℕ in atTop,
        16 ≤ N ∧
        9 ≤ ⌊wTrickCutoff N⌋₊ ∧
        2 ≤ wTrickModulus N ∧
        Nat.sqfreeTotientSum (wTrickModulus N) ((N : ℝ) ^ (θ / 2 - δ)) /
          (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
            Real.log ((N : ℝ) ^ (θ / 2 - δ))) ≤ 2 ∧
        (C₁ * M_F ^ 2 + (k : ℝ) ^ 2 * M_F ^ 2) * ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹ *
          (Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) /
            (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
              Real.log ((N : ℝ) ^ (θ / 2 - δ)))) ^ k < ε / 3 ∧
        (k : ℝ) * 2 ^ (k - 1) * (2 * (m₁ : ℝ) * M_F ^ 2) * ((θ / 2 - δ)⁻¹ *
          (E N / (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ)))) <
          ε / 3 := by
      have hcut9 : ∀ᶠ N : ℕ in atTop, 9 ≤ ⌊wTrickCutoff N⌋₊ :=
        tendsto_floor_wTrickCutoff_atTop.eventually (eventually_ge_atTop 9)
      have hW2 : ∀ᶠ N : ℕ in atTop, 2 ≤ wTrickModulus N := by
        filter_upwards [hcut9] with N h9
        exact Nat.le_of_dvd (wTrickModulus_pos N)
          (prime_dvd_wTrickModulus_of_le Nat.prime_two (by omega))
      filter_upwards [eventually_ge_atTop 16, hcut9, hW2,
        (tendsto_order.mp hSW_lim).2 2 (by norm_num),
        (tendsto_order.mp hdiag_lim).2 (ε / 3) (by positivity),
        (tendsto_order.mp hE_scaled).2 (ε / 3) (by positivity)] with N h16 h9 hW2 hSW2 hd3 he3
      exact ⟨h16, h9, hW2, hSW2.le, hd3, he3⟩
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rcases hN₀ N hN with ⟨h16, h9, hW2, hSW2, hd3, he3⟩
    rw [Real.dist_eq]
    set W := wTrickModulus N
    set R_real := (N : ℝ) ^ (θ / 2 - δ)
    set R := ⌈R_real⌉₊
    set B₀ := ⌊wTrickCutoff N⌋₊
    set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hR1 : 1 < R_real := Real.one_lt_rpow hN1 hexp
    have hR_pos : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hlogR_eq : Real.log R_real = (θ / 2 - δ) * Real.log (N : ℝ) := Real.log_rpow hN_pos _
    have hlogR : 0 < Real.log R_real := Real.log_pos hR1
    have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
    have hφ_pos : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
    have hcW_pos : 0 < cW := div_pos hφ_pos hW_pos
    set D : ℝ := cW * Real.log R_real
    have hD_pos : 0 < D := mul_pos hcW_pos hlogR
    have hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W := fun p hp hle ↦
      prime_dvd_wTrickModulus_of_le hp hle
    -- Step 1: Diagonalization
    have h1 := hdiag h9 hW2 hR_pos hW_primes hM_F (sonoY_supp R_real W F)
      (abs_sonoY_le R_real W hM_F hF_bd)
    -- Step 2: Restrict diagonal sum to ⌊R_real⌋₊ and replace sonoY by F
    set U := Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊
    have hdiag_floor :
        (∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ Nat.sqfreeCoprimeFinset W R),
          (sonoY R_real W F u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ)) =
        ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
          (sonoY R_real W F u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ) := by
      refine sum_piFinset_ceil_eq_floor hR1 fun u ⟨j, hj⟩ ↦ ?_
      have hy0 : sonoY R_real W F u = 0 := by
        by_contra hne
        have hlt := (sonoY_supp R_real W F u hne).1
        have hsq := (sonoY_supp R_real W F u hne).2.1
        have hpos : ∀ l : Fin k, 1 ≤ u l := fun l ↦
          Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hsq.ne_zero
            (Finset.prod_eq_zero (Finset.mem_univ l) h0))
        have hle : u j ≤ ∏ l : Fin k, u l :=
          Finset.single_le_prod (fun l _ ↦ hpos l) (Finset.mem_univ j)
        omega
      simp [hy0]
    have h2 :
        |(∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
            (sonoY R_real W F u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ)) -
          (∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
            (F (fun i ↦ Real.log (u i : ℝ) / Real.log R_real)) ^ 2 /
              ∏ i : Fin k, ((u i).totient : ℝ))| ≤
          ((k : ℝ) ^ 2 * M_F ^ 2 / ((B₀ : ℝ) - 1)) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ u ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
          |(sonoY R_real W F u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ) -
            (F (fun i ↦ Real.log (u i : ℝ) / Real.log R_real)) ^ 2 /
              ∏ i : Fin k, ((u i).totient : ℝ)| ≤
            if ¬ Squarefree (∏ i : Fin k, u i) then
              M_F ^ 2 * (∏ i : Fin k, ((u i).totient : ℝ))⁻¹
            else 0 := by
        intro u hu
        by_cases hsq : Squarefree (∏ i : Fin k, u i)
        · simp only [hsq, not_true_eq_false, ↓reduceIte]
          have hcopW : (∏ i : Fin k, u i).Coprime W :=
            Nat.Coprime.prod_left fun i _ ↦
              (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu i)).2.2.2
          by_cases hlt : (∏ i : Fin k, u i) < R
          · have hmem : u ∈ Nat.selbergSupportFinset k W ⌈R_real⌉₊ :=
              Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq, hcopW⟩
            rw [sonoY_def]; simp only [hmem, ↓reduceIte, sub_self, abs_zero, le_refl]
          · have hnmem : u ∉ Nat.selbergSupportFinset k W ⌈R_real⌉₊ := fun hm ↦
              hlt (Nat.mem_selbergSupportFinset_iff.mp hm).1
            have hy0 : sonoY R_real W F u = 0 := by rw [sonoY_def]; simp only [hnmem, ↓reduceIte]
            have hgeR : R_real ≤ (∏ i : Fin k, (u i : ℝ)) := by
              have hge : R ≤ ∏ i : Fin k, u i := by omega
              have hcast : ((∏ i : Fin k, u i : ℕ) : ℝ) = ∏ i : Fin k, (u i : ℝ) := by
                push_cast; rfl
              rw [← hcast]
              exact (Nat.le_ceil R_real).trans (Nat.cast_le.mpr hge)
            have hsum_ge1 : 1 ≤ ∑ i : Fin k, Real.log (u i : ℝ) / Real.log R_real := by
              rw [← Finset.sum_div, ← Real.log_prod (fun i _ ↦
                (Nat.cast_pos.mpr
                  (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu i)).1).ne')]
              exact (one_le_div hlogR).mpr (Real.log_le_log (by linarith) hgeR)
            have hF0 : F (fun i ↦ Real.log (u i : ℝ) / Real.log R_real) = 0 :=
              contDiff_supp_eq_zero_of_sum_ge_one hk hF_smooth.continuous hF_supp hsum_ge1
            simp [hy0, hF0]
        · simp only [hsq, not_false_eq_true, ↓reduceIte]
          have hnmem : u ∉ Nat.selbergSupportFinset k W ⌈R_real⌉₊ := fun hm ↦
            hsq (Nat.mem_selbergSupportFinset_iff.mp hm).2.1
          have hy0 : sonoY R_real W F u = 0 := by rw [sonoY_def]; simp only [hnmem, ↓reduceIte]
          rw [hy0, zero_pow two_ne_zero, zero_div, zero_sub, abs_neg, abs_div,
            abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦
              Nat.cast_nonneg _), div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (F (fun i ↦ Real.log (u i : ℝ) / Real.log R_real)) ^ 2
              = |F (fun i ↦ Real.log (u i : ℝ) / Real.log R_real)| ^ 2 := (sq_abs _).symm
            _ ≤ M_F ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hF_bd _) 2
      have hnsq := sum_piFinset_not_squarefree_prod_le (k := k) (R := ⌊R_real⌋₊) h9 hW_primes
      have hSW_mono : Nat.sqfreeTotientSum W (⌊R_real⌋₊ : ℝ) ≤
          Nat.sqfreeTotientSum W (R : ℝ) := by
        rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def,
          Nat.floor_natCast, Nat.floor_natCast]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        intro u hu
        rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨a, b, c, d⟩
        exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨a, b.trans (Nat.floor_le_ceil _), c, d⟩
      have hB0_pos : (0 : ℝ) < (B₀ : ℝ) - 1 := by
        have : (9 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast h9
        linarith
      calc _ ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ U), |_| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
              if ¬ Squarefree (∏ i : Fin k, u i) then
                M_F ^ 2 * (∏ i : Fin k, ((u i).totient : ℝ))⁻¹ else 0 :=
            Finset.sum_le_sum hterm
        _ = M_F ^ 2 * ∑ u ∈ (Fintype.piFinset (fun _ : Fin k ↦ U)).filter
              (fun u ↦ ¬ Squarefree (∏ i : Fin k, u i)),
              (∏ i : Fin k, ((u i).totient : ℝ))⁻¹ := by
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
        _ ≤ M_F ^ 2 * (((k : ℝ) ^ 2 / ((B₀ : ℝ) - 1)) *
              (Nat.sqfreeTotientSum W (⌊R_real⌋₊ : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left hnsq (sq_nonneg _)
        _ ≤ M_F ^ 2 * (((k : ℝ) ^ 2 / ((B₀ : ℝ) - 1)) *
              (Nat.sqfreeTotientSum W (R : ℝ)) ^ k) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.sqfreeTotientSum_nonneg _ _) hSW_mono k)
                (by positivity)) (sq_nonneg _)
        _ = _ := by ring
    -- Step 3: k-dimensional Stieltjes integration of F^2
    have hF2_bd : ∀ u ∈ unitCube k, |(F u) ^ 2| ≤ M_F ^ 2 := fun u _ ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF_bd u) 2
    have hF2_lip : ∀ u ∈ unitCube k, ∀ v ∈ unitCube k,
        |(F u) ^ 2 - (F v) ^ 2| ≤ (2 * M_F * L_F) * ‖u - v‖ := fun u _ v _ ↦ by
      rw [sq_sub_sq, abs_mul]
      have hadd : |F u + F v| ≤ 2 * M_F := (abs_add_le _ _).trans (by linarith [hF_bd u, hF_bd v])
      calc |F u + F v| * |F u - F v| ≤ (2 * M_F) * (L_F * ‖u - v‖) :=
            mul_le_mul hadd (hF_lip u v) (abs_nonneg _) (by positivity)
        _ = (2 * M_F * L_F) * ‖u - v‖ := by ring
    have h3 := abs_sum_piFinset_sub_integral_le (d := k) (W := W) hm₁_pos hR1 hcW_pos.le (hE_nn N)
      (sq_nonneg M_F) (by positivity : 0 ≤ 2 * M_F * L_F)
      (fun y hy1 _ ↦ hE_bd N h16 y hy1) hF2_bd hF2_lip
    rw [← sonoIntegralI_eq_unitCube hF_supp] at h3
    -- Combine Steps 1, 2, 3 and divide by D^k
    rw [hdiag_floor] at h1
    have hcomb := (abs_sub_le _ (∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
      (sonoY R_real W F u) ^ 2 / ∏ i : Fin k, ((u i).totient : ℝ)) _).trans
      (add_le_add h1 ((abs_sub_le _ (∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
        (F (fun i ↦ Real.log (u i : ℝ) / Real.log R_real)) ^ 2 /
          ∏ i : Fin k, ((u i).totient : ℝ)) _).trans (add_le_add h2 h3)))
    have hD_pow : 0 < D ^ k := pow_pos hD_pos k
    have hdiv_eq :
        (∑ v₁ ∈ Nat.selbergSupportFinset k W R,
          ∑ v₂ ∈ Nat.selbergSupportFinset k W R,
            if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
              Nat.selbergTupleLambda W R (sonoY R_real W F) v₁ *
              Nat.selbergTupleLambda W R (sonoY R_real W F) v₂ /
              ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
            else 0) / D ^ k - sonoIntegralI k F =
        ((∑ v₁ ∈ Nat.selbergSupportFinset k W R,
            ∑ v₂ ∈ Nat.selbergSupportFinset k W R,
              if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
                Nat.selbergTupleLambda W R (sonoY R_real W F) v₁ *
                Nat.selbergTupleLambda W R (sonoY R_real W F) v₂ /
                ∏ i : Fin k, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
              else 0) - D ^ k * sonoIntegralI k F) / D ^ k := by
      field_simp [hD_pow.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hD_pow]
    have hSW_le_2D : Nat.sqfreeTotientSum W R_real ≤ 2 * D := by
      have := (div_le_iff₀ hD_pos).mp hSW2; linarith
    have hmax_le : max (Nat.sqfreeTotientSum W R_real) D ≤ 2 * D :=
      max_le hSW_le_2D (by linarith)
    have hpiece3 :
        ((k : ℝ) * (max (Nat.sqfreeTotientSum W R_real) D) ^ (k - 1) *
          ((2 * M_F * L_F / (m₁ : ℝ)) * (Nat.sqfreeTotientSum W R_real + D) +
            2 * (m₁ : ℝ) * M_F ^ 2 * E N)) / D ^ k ≤
        K_lip / (m₁ : ℝ) +
        (k : ℝ) * 2 ^ (k - 1) * (2 * (m₁ : ℝ) * M_F ^ 2) * ((θ / 2 - δ)⁻¹ *
          (E N / (cW * Real.log (N : ℝ)))) := by
      have hDk : D ^ k = D ^ (k - 1) * D := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have hED : E N / D = (θ / 2 - δ)⁻¹ * (E N / (cW * Real.log (N : ℝ))) := by
        dsimp [D]; rw [hlogR_eq]; field_simp [hexp.ne', hcW_pos.ne', (Real.log_pos hN1).ne']
      calc _ ≤ ((k : ℝ) * (2 * D) ^ (k - 1) *
                ((2 * M_F * L_F / (m₁ : ℝ)) * (3 * D) + 2 * (m₁ : ℝ) * M_F ^ 2 * E N)) /
                (D ^ (k - 1) * D) := by
              rw [← hDk]
              refine div_le_div_of_nonneg_right ?_ hD_pow.le
              have hnn1 : 0 ≤ max (Nat.sqfreeTotientSum W R_real) D :=
                le_trans hD_pos.le (le_max_right _ _)
              have hnn2 : 0 ≤ (2 * M_F * L_F / (m₁ : ℝ)) * (Nat.sqfreeTotientSum W R_real + D) +
                  2 * (m₁ : ℝ) * M_F ^ 2 * E N := by
                have := Nat.sqfreeTotientSum_nonneg W R_real
                have := hE_nn N
                positivity
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hnn1 hmax_le (k - 1)) (Nat.cast_nonneg k))
                (add_le_add (mul_le_mul_of_nonneg_left
                  (show Nat.sqfreeTotientSum W R_real + D ≤ 3 * D by linarith) (by positivity))
                  le_rfl)
                hnn2 (by positivity)
        _ = (k : ℝ) * 2 ^ (k - 1) * (6 * M_F * L_F) / (m₁ : ℝ) +
            (k : ℝ) * 2 ^ (k - 1) * (2 * (m₁ : ℝ) * M_F ^ 2) * (E N / D) := by
              rw [mul_pow]; field_simp [hD_pos.ne']; ring
        _ = _ := by rw [hED]
    have hpiece12 :
        (C₁ * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k +
          (k : ℝ) ^ 2 * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k) /
          D ^ k =
        (C₁ * M_F ^ 2 + (k : ℝ) ^ 2 * M_F ^ 2) * ((B₀ : ℝ) - 1)⁻¹ *
          (Nat.sqfreeTotientSum W (R : ℝ) / D) ^ k := by
      rw [div_pow]; field_simp [hD_pow.ne']
    calc _ ≤ (C₁ * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k +
              ((k : ℝ) ^ 2 * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k +
                (k : ℝ) * (max (Nat.sqfreeTotientSum W R_real) D) ^ (k - 1) *
                  ((2 * M_F * L_F / (m₁ : ℝ)) * (Nat.sqfreeTotientSum W R_real + D) +
                    2 * (m₁ : ℝ) * M_F ^ 2 * E N))) / D ^ k :=
          div_le_div_of_nonneg_right hcomb hD_pow.le
      _ = (C₁ * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k +
            (k : ℝ) ^ 2 * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k) /
            D ^ k +
          ((k : ℝ) * (max (Nat.sqfreeTotientSum W R_real) D) ^ (k - 1) *
            ((2 * M_F * L_F / (m₁ : ℝ)) * (Nat.sqfreeTotientSum W R_real + D) +
              2 * (m₁ : ℝ) * M_F ^ 2 * E N)) / D ^ k := by ring
      _ ≤ (C₁ * M_F ^ 2 + (k : ℝ) ^ 2 * M_F ^ 2) * ((B₀ : ℝ) - 1)⁻¹ *
            (Nat.sqfreeTotientSum W (R : ℝ) / D) ^ k +
          (K_lip / (m₁ : ℝ) +
            (k : ℝ) * 2 ^ (k - 1) * (2 * (m₁ : ℝ) * M_F ^ 2) * ((θ / 2 - δ)⁻¹ *
              (E N / (cW * Real.log (N : ℝ))))) := by
          rw [hpiece12]; exact add_le_add le_rfl hpiece3
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  -- Multiply by (θ - 2δ) / 2 and rewrite sonoS1Main / sonoNormFactor
  have hmul := hQ_lim.const_mul ((θ - 2 * δ) / 2)
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [sonoS1Main_def, sonoNormFactor_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
  have hφ_pos : (0 : ℝ) < ((wTrickModulus N).totient : ℝ) :=
    Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
  have hlogR : 0 < Real.log ((N : ℝ) ^ (θ / 2 - δ)) := Real.log_pos (Real.one_lt_rpow hN1 hexp)
  rw [mul_pow, div_pow, pow_succ]
  field_simp [hθ'.ne', hN_pos.ne', hW_pos.ne', hφ_pos.ne', hlogR.ne']

/-- Main-term asymptotic for $S_{2,A}^{(m)}$:
`sonoS2AMain θ η δ N F m / sonoNormFactor (d + 1) θ δ N →
((θ - 2 * δ)^2 / 4) * log((1 - η) / η) * sonoIntegralJ m F`. -/
theorem tendsto_sonoS2AMain_div
    {d : ℕ} (hd : 1 ≤ d) {θ η δ : ℝ} (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    (m : Fin (d + 1)) :
    Tendsto (fun N : ℕ ↦ sonoS2AMain θ η δ N F m / sonoNormFactor (d + 1) θ δ N)
      atTop (𝓝 (((θ - 2 * δ) ^ 2 / 4) * Real.log ((1 - η) / η) * sonoIntegralJ m F)) := by
  have hexp : 0 < θ / 2 - δ := by linarith
  have hθ' : 0 < θ - 2 * δ := by linarith
  obtain ⟨M_F, L_F, hM_F, hL_F, hF_bd, hF_lip⟩ :=
    exists_bound_and_lipschitz_of_contDiff_simplexRk hF_smooth hF_supp
  obtain ⟨hA_bd, hA_lip⟩ :=
    fiberA_bound_and_lipschitz m hL_F hF_supp hF_smooth.continuous hF_bd hF_lip
  obtain ⟨C_diag, hC_diag, hB2⟩ := abs_selbergS2BilinForm_sub_integral_le hd
  obtain ⟨E, hE_nn, hE_bd, hE_lim⟩ := exists_sqfreeTotientSum_wTrick_err_div_cW
  obtain ⟨hSW_lim, hSWc_lim⟩ := tendsto_sqfreeTotientSum_wTrick_div hδ₁
  -- Limit of B_S2(W, R, sonoY, sonoY, m) / (c_W * log R_real)^(d + 2) → sonoIntegralJ m F
  have hB_lim :
      Tendsto (fun N : ℕ ↦
        (∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
          ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) (m.insertNth 1 v₁') *
              Nat.selbergTupleLambda (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊
                (sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F) (m.insertNth 1 v₂') /
              ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
            else 0) /
          (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
            Real.log ((N : ℝ) ^ (θ / 2 - δ))) ^ (d + 2))
        atTop (𝓝 (sonoIntegralJ m F)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set K_lip : ℝ := 2 * M_F * 2 ^ d * 3 * (3 * L_F) + (d : ℝ) * 2 ^ (d - 1) * (6 * M_F * L_F)
    obtain ⟨m₁, hm₁_pos, hm₁_lt⟩ : ∃ m₁ : ℕ, 1 ≤ m₁ ∧ K_lip / (m₁ : ℝ) < ε / 3 := by
      obtain ⟨m₁, hm₁⟩ := exists_nat_gt (K_lip / (ε / 3))
      refine ⟨max 1 m₁, le_max_left _ _, ?_⟩
      have hm1_pos : (0 : ℝ) < (max 1 m₁ : ℕ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      rw [div_lt_iff₀ hm1_pos]
      have hgt : K_lip / (ε / 3) < (max 1 m₁ : ℕ) :=
        hm₁.trans_le (Nat.cast_le.mpr (le_max_right _ _))
      rw [div_lt_iff₀ (by positivity)] at hgt
      linarith
    have hB0_lim : Tendsto (fun N : ℕ ↦ ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp
          tendsto_floor_wTrickCutoff_atTop).atTop_add tendsto_const_nhds)
    set K_diag : ℝ := (C_diag + (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ))) * M_F ^ 2
    have hdiag_lim : Tendsto (fun N : ℕ ↦
        K_diag * ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹ *
          (Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) /
            (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
              Real.log ((N : ℝ) ^ (θ / 2 - δ)))) ^ (d + 2)) atTop (𝓝 0) := by
      simpa using ((hB0_lim.const_mul K_diag).mul (hSWc_lim.pow (d + 2)))
    set K_E : ℝ := (2 * 2 ^ d * 3 + (d : ℝ) * 2 ^ (d - 1)) * (2 * (m₁ : ℝ) * M_F ^ 2)
    have hE_scaled : Tendsto (fun N : ℕ ↦
        K_E * ((θ / 2 - δ)⁻¹ *
          (E N / (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ)))))
        atTop (𝓝 0) := by
      simpa using (hE_lim.const_mul (θ / 2 - δ)⁻¹).const_mul K_E
    have hev : ∀ᶠ N : ℕ in atTop,
        16 ≤ N ∧
        9 ≤ ⌊wTrickCutoff N⌋₊ ∧
        2 ≤ wTrickModulus N ∧
        Nat.sqfreeTotientSum (wTrickModulus N) ((N : ℝ) ^ (θ / 2 - δ)) /
          (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
            Real.log ((N : ℝ) ^ (θ / 2 - δ))) ≤ 2 ∧
        K_diag * ((⌊wTrickCutoff N⌋₊ : ℝ) - 1)⁻¹ *
          (Nat.sqfreeTotientSum (wTrickModulus N) (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) /
            (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) *
              Real.log ((N : ℝ) ^ (θ / 2 - δ)))) ^ (d + 2) < ε / 3 ∧
        K_E * ((θ / 2 - δ)⁻¹ *
          (E N / (((wTrickModulus N).totient : ℝ) / (wTrickModulus N : ℝ) * Real.log (N : ℝ)))) <
          ε / 3 := by
      have hcut9 : ∀ᶠ N : ℕ in atTop, 9 ≤ ⌊wTrickCutoff N⌋₊ :=
        tendsto_floor_wTrickCutoff_atTop.eventually (eventually_ge_atTop 9)
      have hW2 : ∀ᶠ N : ℕ in atTop, 2 ≤ wTrickModulus N := by
        filter_upwards [hcut9] with N h9
        exact Nat.le_of_dvd (wTrickModulus_pos N)
          (prime_dvd_wTrickModulus_of_le Nat.prime_two (by omega))
      filter_upwards [eventually_ge_atTop 16, hcut9, hW2,
        (tendsto_order.mp hSW_lim).2 2 (by norm_num),
        (tendsto_order.mp hdiag_lim).2 (ε / 3) (by positivity),
        (tendsto_order.mp hE_scaled).2 (ε / 3) (by positivity)] with N h16 h9 hW2 hSW2 hd3 he3
      exact ⟨h16, h9, hW2, hSW2.le, hd3, he3⟩
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rcases hN₀ N hN with ⟨h16, h9, hW2, hSW2, hd3, he3⟩
    rw [Real.dist_eq]
    set W := wTrickModulus N
    set R_real := (N : ℝ) ^ (θ / 2 - δ)
    set R := ⌈R_real⌉₊
    set B₀ := ⌊wTrickCutoff N⌋₊
    set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hR1 : 1 < R_real := Real.one_lt_rpow hN1 hexp
    have hlogR_eq : Real.log R_real = (θ / 2 - δ) * Real.log (N : ℝ) := Real.log_rpow hN_pos _
    have hlogR : 0 < Real.log R_real := Real.log_pos hR1
    have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
    have hφ_pos : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
    have hcW_pos : 0 < cW := div_pos hφ_pos hW_pos
    set D : ℝ := cW * Real.log R_real
    have hD_pos : 0 < D := mul_pos hcW_pos hlogR
    have hD_pow : 0 < D ^ (d + 2) := pow_pos hD_pos (d + 2)
    let gA : (Fin d → ℝ) → ℝ → ℝ := fun v t ↦ F (m.insertNth t v)
    have hG_eq : ∀ v : Fin d → ℝ,
        (∫ t in (0 : ℝ)..1, gA v t) = fiberA m F (fun j ↦ v ((equivFinPred m).symm j)) :=
      fun v ↦ (fiberA_comp_equivFinPred m hF_supp v).symm
    have hg_lip : ∀ v ∈ unitCube d, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |gA v s - gA v t| ≤ L_F * |s - t| := fun v _ s _ t _ ↦ by
      have hnorm : ‖m.insertNth (α := fun _ ↦ ℝ) s v - m.insertNth (α := fun _ ↦ ℝ) t v‖ ≤
          |s - t| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro i
        by_cases hi : i = m
        · subst hi; simp [Real.norm_eq_abs]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp
      exact (hF_lip _ _).trans (mul_le_mul_of_nonneg_left hnorm hL_F)
    have hpert : ∀ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊),
        Squarefree (∏ j : Fin d, u' j) →
        ∀ r₀ ∈ Nat.sqfreeCoprimeFinset W ⌊R_real⌋₊, r₀.Coprime (∏ j : Fin d, u' j) →
        |sonoY R_real W F (m.insertNth r₀ u') -
          gA (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)
            (Real.log (r₀ : ℝ) / Real.log R_real)| ≤ 0 := by
      intro u' hu' hsq_u' r₀ hr₀ hcop_r₀
      have hvec_eq :
          (fun i : Fin (d + 1) ↦
            Real.log ((m.insertNth (α := fun _ ↦ ℕ) r₀ u' i : ℕ) : ℝ) / Real.log R_real) =
          m.insertNth (Real.log (r₀ : ℝ) / Real.log R_real)
            (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real) := by
        ext i
        by_cases hi : i = m
        · subst hi; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp
      have hsq_all : Squarefree (∏ i : Fin (d + 1), m.insertNth r₀ u' i) := by
        rw [prod_insertNth]
        exact (Nat.squarefree_mul hcop_r₀).mpr
          ⟨(Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀).2.2.1, hsq_u'⟩
      have hcopW : (∏ i : Fin (d + 1), m.insertNth r₀ u' i).Coprime W := by
        rw [prod_insertNth]
        exact (Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀).2.2.2.mul_left
          (Nat.Coprime.prod_left fun j _ ↦
            (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu' j)).2.2.2)
      by_cases hlt : (∏ i : Fin (d + 1), m.insertNth r₀ u' i) < R
      · have hmem : m.insertNth r₀ u' ∈ Nat.selbergSupportFinset (d + 1) W ⌈R_real⌉₊ :=
          Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq_all, hcopW⟩
        rw [sonoY_def]; simp only [hmem, ↓reduceIte, gA, hvec_eq, sub_self, abs_zero, le_refl]
      · have hnmem : m.insertNth r₀ u' ∉ Nat.selbergSupportFinset (d + 1) W ⌈R_real⌉₊ := fun hm ↦
          hlt (Nat.mem_selbergSupportFinset_iff.mp hm).1
        have hy0 : sonoY R_real W F (m.insertNth r₀ u') = 0 := by
          rw [sonoY_def]; simp only [hnmem, ↓reduceIte]
        have hpos_all : ∀ i : Fin (d + 1), 1 ≤ m.insertNth (α := fun _ ↦ ℕ) r₀ u' i := fun i ↦ by
          by_cases hi : i = m
          · subst hi; simpa using (Nat.mem_sqfreeCoprimeFinset_iff.mp hr₀).1
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            simpa using (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu' j)).1
        have hgeR : R_real ≤ ∏ i : Fin (d + 1),
            ((m.insertNth (α := fun _ ↦ ℕ) r₀ u' i : ℕ) : ℝ) := by
          have hge : R ≤ ∏ i : Fin (d + 1), m.insertNth (α := fun _ ↦ ℕ) r₀ u' i := by omega
          have hcast : ((∏ i : Fin (d + 1), m.insertNth (α := fun _ ↦ ℕ) r₀ u' i : ℕ) : ℝ) =
              ∏ i : Fin (d + 1), ((m.insertNth (α := fun _ ↦ ℕ) r₀ u' i : ℕ) : ℝ) := by
            push_cast; rfl
          rw [← hcast]
          exact (Nat.le_ceil R_real).trans (Nat.cast_le.mpr hge)
        have hsum_ge1 :
            1 ≤ ∑ i : Fin (d + 1),
              Real.log ((m.insertNth (α := fun _ ↦ ℕ) r₀ u' i : ℕ) : ℝ) / Real.log R_real := by
          rw [← Finset.sum_div, ← Real.log_prod (fun i _ ↦ (Nat.cast_pos.mpr (hpos_all i)).ne')]
          exact (one_le_div hlogR).mpr (Real.log_le_log (by linarith) hgeR)
        have hF0 : F (m.insertNth (Real.log (r₀ : ℝ) / Real.log R_real)
            (fun j ↦ Real.log (u' j : ℝ) / Real.log R_real)) = 0 := by
          rw [← hvec_eq]
          exact contDiff_supp_eq_zero_of_sum_ge_one (by omega) hF_smooth.continuous hF_supp
            hsum_ge1
        simp [hy0, gA, hF0]
    have hmain := hB2 h9 hW2 hm₁_pos (fun p hp hle ↦ prime_dvd_wTrickModulus_of_le hp hle)
      hR1 hcW_pos.le (hE_nn N) hM_F hM_F hL_F hL_F le_rfl le_rfl
      (fun y hy1 _ ↦ hE_bd N h16 y hy1) m
      (sonoY_supp R_real W F) (sonoY_supp R_real W F)
      (abs_sonoY_le R_real W hM_F hF_bd) (abs_sonoY_le R_real W hM_F hF_bd)
      (fun v _ t _ ↦ hF_bd _) (fun v _ t _ ↦ hF_bd _) hg_lip hg_lip
      (fun v _ ↦ by rw [hG_eq]; exact hA_bd v) (fun v _ ↦ by rw [hG_eq]; exact hA_bd v)
      (fun v₁ _ v₂ _ ↦ by rw [hG_eq, hG_eq]; exact hA_lip v₁ v₂)
      (fun v₁ _ v₂ _ ↦ by rw [hG_eq, hG_eq]; exact hA_lip v₁ v₂)
      (fun u' hu' hsq r₀ hr₀ hcop ↦ ⟨hpert u' hu' hsq r₀ hr₀ hcop, hpert u' hu' hsq r₀ hr₀ hcop⟩)
    have hint_J :
        (∫ v in unitCube d, (∫ t in (0 : ℝ)..1, gA v t) * (∫ t in (0 : ℝ)..1, gA v t)) =
        sonoIntegralJ m F := by
      rw [sonoIntegralJ_def, integral_unitCubeHat_eq_unitCube m]
      have hmeas : MeasurableSet (unitCube d) := by
        rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      refine MeasureTheory.setIntegral_congr_fun hmeas fun v _ ↦ by rw [hG_eq, sq]
    rw [hint_J] at hmain
    -- Divide hmain by D^(d + 2)
    have hSW_le_SWc : Nat.sqfreeTotientSum W R_real ≤ Nat.sqfreeTotientSum W (R : ℝ) := by
      rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def, Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      intro u hu
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hu with ⟨a, b, c, e⟩
      exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨a, b.trans (Nat.floor_le_ceil _), c, e⟩
    have hSW_le_2D : Nat.sqfreeTotientSum W R_real ≤ 2 * D := by
      have := (div_le_iff₀ hD_pos).mp hSW2; linarith
    have hSW_add : Nat.sqfreeTotientSum W R_real + D ≤ 3 * D := by linarith
    have hmax_le : max (Nat.sqfreeTotientSum W R_real) D ≤ 2 * D :=
      max_le hSW_le_2D (by linarith)
    have hED : E N / D = (θ / 2 - δ)⁻¹ * (E N / (cW * Real.log (N : ℝ))) := by
      dsimp [D]; rw [hlogR_eq]; field_simp [hexp.ne', hcW_pos.ne', (Real.log_pos hN1).ne']
    have hdiv_eq :
        (∑ v₁' ∈ Nat.selbergSupportFinset d W R,
          ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
            if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              Nat.selbergTupleLambda W R (sonoY R_real W F) (m.insertNth 1 v₁') *
              Nat.selbergTupleLambda W R (sonoY R_real W F) (m.insertNth 1 v₂') /
              ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
            else 0) / D ^ (d + 2) - sonoIntegralJ m F =
        ((∑ v₁' ∈ Nat.selbergSupportFinset d W R,
            ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
              if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                Nat.selbergTupleLambda W R (sonoY R_real W F) (m.insertNth 1 v₁') *
                Nat.selbergTupleLambda W R (sonoY R_real W F) (m.insertNth 1 v₂') /
                ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
              else 0) - D ^ (d + 2) * sonoIntegralJ m F) / D ^ (d + 2) := by
      field_simp [hD_pow.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hD_pow]
    have hSW_nn : 0 ≤ Nat.sqfreeTotientSum W R_real := Nat.sqfreeTotientSum_nonneg W R_real
    have hB0_pos : (0 : ℝ) < (B₀ : ℝ) - 1 := by
      have : (9 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast h9
      linarith
    have hbound_num :
        C_diag * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) +
          (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_F ^ 2 / ((B₀ : ℝ) - 1) *
            (Nat.sqfreeTotientSum W R_real) ^ (d + 2) +
          2 * M_F * 0 * (Nat.sqfreeTotientSum W R_real) ^ (d + 2) +
          2 * M_F * (Nat.sqfreeTotientSum W R_real) ^ d *
            (Nat.sqfreeTotientSum W R_real + D) *
            ((L_F / (m₁ : ℝ)) * (Nat.sqfreeTotientSum W R_real + D) +
              2 * (m₁ : ℝ) * M_F * E N) +
          D ^ 2 * (d : ℝ) * (max (Nat.sqfreeTotientSum W R_real) D) ^ (d - 1) *
            ((2 * M_F * L_F / (m₁ : ℝ)) * (Nat.sqfreeTotientSum W R_real + D) +
              2 * (m₁ : ℝ) * M_F ^ 2 * E N) ≤
        (K_diag * ((B₀ : ℝ) - 1)⁻¹ * (Nat.sqfreeTotientSum W (R : ℝ) / D) ^ (d + 2) +
          K_lip / (m₁ : ℝ) + K_E * (E N / D)) * D ^ (d + 2) := by
      have h12 :
          C_diag * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) +
          (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_F ^ 2 / ((B₀ : ℝ) - 1) *
            (Nat.sqfreeTotientSum W R_real) ^ (d + 2) ≤
          K_diag * ((B₀ : ℝ) - 1)⁻¹ * (Nat.sqfreeTotientSum W (R : ℝ) / D) ^ (d + 2) *
            D ^ (d + 2) := by
        have hpow_le : (Nat.sqfreeTotientSum W R_real) ^ (d + 2) ≤
            (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) :=
          pow_le_pow_left₀ hSW_nn hSW_le_SWc (d + 2)
        have hcancel : (Nat.sqfreeTotientSum W (R : ℝ) / D) ^ (d + 2) * D ^ (d + 2) =
            (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) := by
          rw [div_pow]; field_simp [hD_pow.ne']
        rw [mul_assoc, hcancel]
        calc C_diag * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) +
                (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_F ^ 2 / ((B₀ : ℝ) - 1) *
                  (Nat.sqfreeTotientSum W R_real) ^ (d + 2)
            ≤ C_diag * M_F ^ 2 / ((B₀ : ℝ) - 1) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) +
                (2 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * M_F ^ 2 / ((B₀ : ℝ) - 1) *
                  (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          _ = K_diag * ((B₀ : ℝ) - 1)⁻¹ * (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) := by
              dsimp [K_diag]; field_simp [hB0_pos.ne']
      have h4 :
          2 * M_F * (Nat.sqfreeTotientSum W R_real) ^ d * (Nat.sqfreeTotientSum W R_real + D) *
            ((L_F / (m₁ : ℝ)) * (Nat.sqfreeTotientSum W R_real + D) +
              2 * (m₁ : ℝ) * M_F * E N) ≤
          (2 * M_F * 2 ^ d * 3 * (3 * L_F) / (m₁ : ℝ) +
            2 * 2 ^ d * 3 * (2 * (m₁ : ℝ) * M_F ^ 2) * (E N / D)) * D ^ (d + 2) := by
        have hEN : 0 ≤ E N := hE_nn N
        calc _ ≤ 2 * M_F * (2 * D) ^ d * (3 * D) *
                ((L_F / (m₁ : ℝ)) * (3 * D) + 2 * (m₁ : ℝ) * M_F * E N) := by
              gcongr
          _ = (2 * M_F * 2 ^ d * 3 * (3 * L_F) / (m₁ : ℝ) +
                2 * 2 ^ d * 3 * (2 * (m₁ : ℝ) * M_F ^ 2) * (E N / D)) * D ^ (d + 2) := by
              rw [mul_pow, pow_add]; field_simp [hD_pos.ne']
      have h5 :
          D ^ 2 * (d : ℝ) * (max (Nat.sqfreeTotientSum W R_real) D) ^ (d - 1) *
            ((2 * M_F * L_F / (m₁ : ℝ)) * (Nat.sqfreeTotientSum W R_real + D) +
              2 * (m₁ : ℝ) * M_F ^ 2 * E N) ≤
          ((d : ℝ) * 2 ^ (d - 1) * (6 * M_F * L_F) / (m₁ : ℝ) +
            (d : ℝ) * 2 ^ (d - 1) * (2 * (m₁ : ℝ) * M_F ^ 2) * (E N / D)) * D ^ (d + 2) := by
        have hEN : 0 ≤ E N := hE_nn N
        have hpow_d : D ^ 2 * D ^ (d - 1) * D = D ^ (d + 2) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        calc _ ≤ D ^ 2 * (d : ℝ) * (2 * D) ^ (d - 1) *
                ((2 * M_F * L_F / (m₁ : ℝ)) * (3 * D) + 2 * (m₁ : ℝ) * M_F ^ 2 * E N) := by
              gcongr
          _ = ((d : ℝ) * 2 ^ (d - 1) * (6 * M_F * L_F) / (m₁ : ℝ) +
                (d : ℝ) * 2 ^ (d - 1) * (2 * (m₁ : ℝ) * M_F ^ 2) * (E N / D)) *
                (D ^ 2 * D ^ (d - 1) * D) := by
              rw [mul_pow]; field_simp [hD_pos.ne']; ring
          _ = _ := by rw [hpow_d]
      have hcombine :
          K_diag * ((B₀ : ℝ) - 1)⁻¹ * (Nat.sqfreeTotientSum W (R : ℝ) / D) ^ (d + 2) *
              D ^ (d + 2) +
            (2 * M_F * 2 ^ d * 3 * (3 * L_F) / (m₁ : ℝ) +
              2 * 2 ^ d * 3 * (2 * (m₁ : ℝ) * M_F ^ 2) * (E N / D)) * D ^ (d + 2) +
            ((d : ℝ) * 2 ^ (d - 1) * (6 * M_F * L_F) / (m₁ : ℝ) +
              (d : ℝ) * 2 ^ (d - 1) * (2 * (m₁ : ℝ) * M_F ^ 2) * (E N / D)) * D ^ (d + 2) =
          (K_diag * ((B₀ : ℝ) - 1)⁻¹ * (Nat.sqfreeTotientSum W (R : ℝ) / D) ^ (d + 2) +
            K_lip / (m₁ : ℝ) + K_E * (E N / D)) * D ^ (d + 2) := by
        dsimp [K_lip, K_E]; ring
      linarith
    have hdiv_le := (div_le_div_of_nonneg_right (hmain.trans hbound_num) hD_pow.le)
    rw [mul_div_cancel_right₀ _ hD_pow.ne'] at hdiv_le
    rw [hED] at hdiv_le
    linarith
  -- Combine with piBetaCoprime asymptotic and sonoNormFactor identity
  have hpi := tendsto_piBetaCoprime_one_div hη₀ hη₁
  have hprod := (hpi.const_mul ((θ - 2 * δ) ^ 2 / 4)).mul hB_lim
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [sonoS2AMain_def, sonoNormFactor_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogR_eq : Real.log ((N : ℝ) ^ (θ / 2 - δ)) = (θ / 2 - δ) * Real.log (N : ℝ) :=
    Real.log_rpow hN_pos _
  have hW_pos : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
  have hφ_pos : (0 : ℝ) < ((wTrickModulus N).totient : ℝ) :=
    Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
  rw [hlogR_eq, mul_pow, div_pow, mul_pow, mul_pow, pow_succ, pow_succ]
  field_simp [hθ'.ne', hexp.ne', hN_pos.ne', hlogN.ne', hW_pos.ne', hφ_pos.ne']
  ring

end PaperLib.SemiprimeSieve
