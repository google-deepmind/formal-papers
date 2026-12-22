module

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Probability.Moments.StieltjesContinuedFraction

import PaperLib.Probability.Moments.CarlemanWeakConvergence

/-!
# Wall's Continued-Fraction Hausdorff Moment Theorem

This module proves Wall's 1940 continued-fraction characterization and uniqueness theorem for
moment sequences supported on `[0, ξ]` (`ξ ≥ 0`) and on `unitInterval` (`[0, 1]`) under standard
Lean axioms:

* `MeasureTheory.unique_representsStieltjesMoment_Icc`: two finite Borel measures on `[0, ∞)` with
  zero mass on `(ξ, ∞)` and identical moments are equal.
* `MeasureTheory.exists_representsStieltjesMoment_Icc_iff_wallSFrac`: a real sequence `a : ℕ → ℝ`
  admits a representing finite Borel measure on `[0, ξ]` if and only if
  `mk a = C c * sFraction (fun k ↦ ξ * (1 - g k) * g (k + 1))` for some `c ≥ 0` and
  `g : ℕ → ℝ` with `g 0 = 0` and `g k ∈ [0, 1]` for all `k`.
* `MeasureTheory.exists_representsHausdorffMoment_iff_wallSFrac`: specialization to Hausdorff
  moment representations on `unitInterval`.

## Main declarations

* `MeasureTheory.unique_representsStieltjesMoment_Icc`
* `MeasureTheory.exists_representsStieltjesMoment_Icc_iff_wallSFrac`
* `MeasureTheory.exists_representsHausdorffMoment_iff_wallSFrac`

## References

* Alan D. Sokal, James Walrad, *Continued-fraction characterization of Stieltjes moment
  sequences with support in $[\xi, \infty)$*, arXiv:2404.12131 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal unitInterval

section WallCharacterization

open MeasureTheory Filter Topology PowerSeries PaperLib.PowerSeries

private lemma representsStieltjesMoment_ae_nonneg {ρ : Measure ℝ} {b : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) : ∀ᵐ x ∂ρ, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  convert hρ.measure_Iio_zero using 2
  ext x
  simp

private noncomputable def wallG (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if wallG α k = 1 then 0 else α k / (1 - wallG α k)

private lemma wallG_zero (α : ℕ → ℝ) : wallG α 0 = 0 := rfl

private lemma wallG_succ (α : ℕ → ℝ) (k : ℕ) :
    wallG α (k + 1) = if wallG α k = 1 then 0 else α k / (1 - wallG α k) := rfl

private lemma wall_trunc_prod_id {α β g : ℕ → ℝ} {b0 : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hg0 : g 0 = 0) (hb0 : b0 = 1 - g 1)
    (hα : ∀ j < m, (1 - g j) * g (j + 1) = α j)
    (hβ : ∀ j < m - 1, g (j + 1) * (1 - g (j + 2)) = β j) :
    g m * (b0 * ∏ j ∈ Finset.range (m - 1), β j) =
      (∏ j ∈ Finset.range m, α j) * (1 - g m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.succ_sub_one]
  induction k with
  | zero =>
    have h0 := hα 0 Nat.zero_lt_one
    rw [hg0, sub_zero, one_mul] at h0
    simp [Finset.range_one, hb0, ← h0, mul_comm]
  | succ k ih =>
    have hαk : (1 - g (k + 1)) * g (k + 2) = α (k + 1) := hα (k + 1) (by omega)
    have hβk : g (k + 1) * (1 - g (k + 2)) = β k := hβ k (by omega)
    have ih' := ih (by omega) (fun j hj ↦ hα j (by omega)) (fun j hj ↦ hβ j (by omega))
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      g (k + 2) * (b0 * ((∏ j ∈ Finset.range k, β j) * β k))
        = g (k + 2) * (b0 * (∏ j ∈ Finset.range k, β j)) * (g (k + 1) * (1 - g (k + 2))) := by
            rw [hβk]; ring
      _ = (g (k + 1) * (b0 * ∏ j ∈ Finset.range k, β j)) * g (k + 2) * (1 - g (k + 2)) := by
            ring
      _ = ((∏ j ∈ Finset.range (k + 1), α j) * (1 - g (k + 1))) * g (k + 2) *
            (1 - g (k + 2)) := by rw [ih']
      _ = (∏ j ∈ Finset.range (k + 1), α j) * ((1 - g (k + 1)) * g (k + 2)) *
            (1 - g (k + 2)) := by ring
      _ = (∏ j ∈ Finset.range (k + 1), α j) * α (k + 1) * (1 - g (k + 2)) := by rw [hαk]

private lemma wall_step_equation {a b α β : ℕ → ℝ} (ha0 : a 0 = 1) (ha_s : mk a = sFraction α)
    (hb_def : ∀ n, b n = a n - a (n + 1)) (hb_s : mk b = C (b 0) * sFraction β)
    {g : ℕ → ℝ} (hg0 : g 0 = 0) {m : ℕ}
    (hm : 1 ≤ m) (hα : ∀ j < m, (1 - g j) * g (j + 1) = α j)
    (hβ : ∀ j < m - 1, g (j + 1) * (1 - g (j + 2)) = β j) :
    (b 0 * ∏ j ∈ Finset.range (m - 1), β j) * β (m - 1) =
      (∏ j ∈ Finset.range m, α j) * (1 - g m - α m) := by
  let h : ℕ → ℝ := fun j ↦ if j ≤ m then g j else 0
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hh1 : h 1 = g 1 := by simp [h, hm]
  have hhm1 : h (m + 1) = 0 := by simp [h]
  let Fh : ℝ⟦X⟧ := sFraction fun k ↦ (1 - h k) * h (k + 1)
  have hh_α : ∀ j < m, (1 - h j) * h (j + 1) = α j := fun j hj ↦ by
    have hj0 : j ≤ m := by omega
    have hj1 : j + 1 ≤ m := by omega
    dsimp only [h]
    split_ifs
    exact hα j hj
  have hdiff_F : coeff (m + 1) (mk a) - coeff (m + 1) Fh =
      (∏ j ∈ Finset.range m, α j) * α m := by
    rw [ha_s]
    have hs := coeff_succ_sFraction_sub (d₁ := α) (d₂ := fun k ↦ (1 - h k) * h (k + 1))
      fun j hj ↦ (hh_α j hj).symm
    have hzm : (1 - h m) * h (m + 1) = 0 := by rw [hhm1, mul_zero]
    rw [hzm, sub_zero] at hs
    exact hs
  have hwall := sFraction_wall_diff_eq hh0
  change mk (fun n ↦ coeff n Fh - coeff (n + 1) Fh) =
      C (1 - h 1) * sFraction (fun k ↦ h (k + 1) * (1 - h (k + 2))) at hwall
  have hb0_eq : b 0 = 1 - g 1 := by
    have h1 := congrArg (coeff 1) ha_s
    rw [coeff_mk, ← stieltjesUnit_eq_sFraction, coeff_one_stieltjesUnit] at h1
    have h0 := hα 0 hm
    rw [hg0, sub_zero, one_mul] at h0
    rw [hb_def 0, ha0, h1, ← h0]
  have hFm : coeff m Fh = a m := by
    have hc := coeff_sFraction_congr (d₁ := fun k ↦ (1 - h k) * h (k + 1)) (d₂ := α)
      (fun j hj ↦ hh_α j hj) le_rfl
    rw [← coeff_mk m a, ha_s]
    exact hc
  have hLHS_m : coeff m (mk (fun n ↦ coeff n Fh - coeff (n + 1) Fh)) =
      a m - coeff (m + 1) Fh := by
    rw [coeff_mk, hFm]
  let γ : ℕ → ℝ := fun k ↦ h (k + 1) * (1 - h (k + 2))
  have hγ_eq : ∀ j < m - 1, β j = γ j := fun j hj ↦ by
    have hj1 : j + 1 ≤ m := by omega
    have hj2 : j + 2 ≤ m := by omega
    dsimp only [γ, h]
    split_ifs
    exact (hβ j hj).symm
  have hγ_last : γ (m - 1) = g m := by
    dsimp only [γ, h]
    split_ifs with h1 h2
    · exfalso; omega
    · rw [show m - 1 + 1 = m by omega]; ring
    · exfalso; omega
    · exfalso; omega
  have hRHS_diff : coeff m (mk b) - coeff m (mk (fun n ↦ coeff n Fh - coeff (n + 1) Fh)) =
      b 0 * (∏ j ∈ Finset.range (m - 1), β j) * (β (m - 1) - g m) := by
    have hsub_s := coeff_succ_sFraction_sub hγ_eq
    rw [Nat.sub_add_cancel hm, hγ_last] at hsub_s
    rw [hwall, hb_s, hh1, ← hb0_eq]
    simp only [coeff_C_mul]
    rw [← mul_sub, hsub_s, mul_assoc]
  have hLHS_diff : coeff m (mk b) - coeff m (mk (fun n ↦ coeff n Fh - coeff (n + 1) Fh)) =
      -((∏ j ∈ Finset.range m, α j) * α m) := by
    rw [hLHS_m, coeff_mk, hb_def m, ← hdiff_F, coeff_mk]
    ring
  have heq : b 0 * (∏ j ∈ Finset.range (m - 1), β j) * (β (m - 1) - g m) =
      -((∏ j ∈ Finset.range m, α j) * α m) := hRHS_diff.symm.trans hLHS_diff
  have hprod := wall_trunc_prod_id hm hg0 hb0_eq hα hβ
  linear_combination heq + hprod

private lemma exists_wallG_of_unit_Icc {ρ : Measure ℝ} {a : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ a) (hIoi : ρ (Set.Ioi 1) = 0) (ha0 : a 0 = 1) :
    ∃ g : ℕ → ℝ, g 0 = 0 ∧ (∀ k, g k ∈ Set.Icc (0 : ℝ) 1) ∧
      mk a = sFraction fun k ↦ (1 - g k) * g (k + 1) := by
  have := hρ.isFiniteMeasure
  obtain ⟨c_a, α, _, hα_nn, hα_std, ha_s⟩ :=
    exists_representsStieltjesMoment_iff_sFraction.mp ⟨ρ, hρ⟩
  have hca_eq : c_a = 1 := by simpa [ha0] using (congrArg (coeff 0) ha_s).symm
  subst hca_eq
  rw [map_one, one_mul] at ha_s
  let b : ℕ → ℝ := fun n ↦ a n - a (n + 1)
  have hb_def : ∀ n, b n = a n - a (n + 1) := fun _ ↦ rfl
  have hIcc : ρ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hρ.measure_Iio_zero hIoi)
    rcases lt_or_ge x 0 with hlt | hge
    · exact Or.inl hlt
    · right; by_contra hle; exact hx ⟨hge, not_lt.mp hle⟩
  have hae_Icc : ∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hIcc
  let ν := ρ.withDensity fun x ↦ ENNReal.ofReal (1 - x)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h1x_nn : 0 ≤ᵐ[ρ] fun x : ℝ ↦ 1 - x := hae_Icc.mono fun x hx ↦ sub_nonneg.mpr hx.2
    have h1x_int : Integrable (fun x : ℝ ↦ 1 - x) ρ :=
      (integrable_const (1 : ℝ)).sub (by simpa using hρ.integrable_pow 1)
    rw [← ofReal_integral_eq_lintegral_ofReal h1x_int h1x_nn]
    exact ENNReal.ofReal_lt_top
  have hν_rep : RepresentsStieltjesMoment ν b := by
    have hf_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 - x)) := by fun_prop
    have hf_lt : ∀ᵐ x ∂ρ, ENNReal.ofReal (1 - x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    refine ⟨hν_fin, ?_, fun m ↦ ?_⟩
    · dsimp only [ν]
      rw [withDensity_apply _ measurableSet_Iio]
      exact setLIntegral_measure_zero _ _ hρ.measure_Iio_zero
    · have hint_ν : Integrable (fun x : ℝ ↦ x ^ m) ν := by
        refine ⟨(continuous_id.pow m).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul ρ hf_meas
          (by fun_prop : Measurable fun x : ℝ ↦ ‖x ^ m‖ₑ)]
        have hle_lint : ∫⁻ x : ℝ, ENNReal.ofReal (1 - x) * ‖x ^ m‖ₑ ∂ρ ≤
            ∫⁻ x : ℝ, ‖x ^ m‖ₑ ∂ρ := by
          refine lintegral_mono_ae (hae_Icc.mono fun x hx ↦ ?_)
          have h1 : ENNReal.ofReal (1 - x) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [hx.1])
          calc ENNReal.ofReal (1 - x) * ‖x ^ m‖ₑ ≤ 1 * ‖x ^ m‖ₑ := by gcongr
            _ = ‖x ^ m‖ₑ := one_mul _
        exact lt_of_le_of_lt hle_lint (hρ.integrable_pow m).hasFiniteIntegral
      refine ⟨hint_ν, ?_⟩
      rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt (fun x : ℝ ↦ x ^ m)]
      simp_rw [smul_eq_mul]
      have heq_ae : (fun x : ℝ ↦ (ENNReal.ofReal (1 - x)).toReal * x ^ m) =ᵐ[ρ]
          fun x : ℝ ↦ x ^ m - x ^ (m + 1) :=
        hae_Icc.mono fun x hx ↦ by
          dsimp only
          rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2), sub_mul, one_mul, pow_succ']
      rw [integral_congr_ae heq_ae,
        integral_sub (hρ.integrable_pow m) (hρ.integrable_pow (m + 1)),
        hρ.integral_pow_eq m, hρ.integral_pow_eq (m + 1)]
  rcases eq_or_ne (b 0) 0 with hb0 | hb0
  · have ha1 : a 1 = 1 := by simp only [b, ha0] at hb0; linarith
    have hae_eq1 : ∀ᵐ x ∂ρ, x = 1 := by
      have h0 : ∫ x : ℝ, (1 - x) ∂ρ = 0 := by
        rw [integral_sub (integrable_const (1 : ℝ)) (by simpa using hρ.integrable_pow 1),
          integral_const, smul_eq_mul, mul_one,
          show ρ.real Set.univ = a 0 by simpa using hρ.integral_pow_eq 0,
          show (∫ x : ℝ, x ∂ρ) = a 1 by simpa using hρ.integral_pow_eq 1,
          ha0, ha1, sub_self]
      have hv : ∫ x : ℝ, max 0 (1 - x) ∂ρ = 0 := by
        rwa [integral_congr_ae (g := fun x : ℝ ↦ max 0 (1 - x))
          (hae_Icc.mono fun x hx ↦ by
            dsimp only; exact (max_eq_right (sub_nonneg.mpr hx.2)).symm)] at h0
      have hae_zero : ∀ᵐ x ∂ρ, max 0 (1 - x) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_left _ _)
          (((integrable_const (1 : ℝ)).sub (by simpa using hρ.integrable_pow 1)).congr
            (hae_Icc.mono fun x hx ↦ by
              dsimp only; exact (max_eq_right (sub_nonneg.mpr hx.2)).symm))).mp hv
      filter_upwards [hae_Icc, hae_zero] with x hx hmx
      rw [max_eq_right (sub_nonneg.mpr hx.2)] at hmx
      linarith
    have ha_one : ∀ n, a n = 1 := fun n ↦ by
      rw [← hρ.integral_pow_eq n,
        integral_congr_ae (g := fun _ : ℝ ↦ (1 : ℝ))
          (hae_eq1.mono fun x hx ↦ by dsimp only; rw [hx, one_pow]),
        integral_const, smul_eq_mul, mul_one]
      simpa [ha0] using hρ.integral_pow_eq 0
    let g : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    refine ⟨g, by simp [g], fun k ↦ by dsimp [g]; split_ifs <;> norm_num, ?_⟩
    have hs1 : sFraction (fun k ↦ (1 - g k) * g (k + 1)) =
        sFraction (fun k ↦ if k = 0 then (1 : ℝ) else 0) := by
      congr 1; funext k; rcases k with _ | _ | k <;> simp [g]
    have hs_inv : sFraction (fun k ↦ if k = 0 then (1 : ℝ) else 0) = mk (fun _ ↦ (1 : ℝ)) := by
      have hm1 : mk (fun _ : ℕ ↦ (1 : ℝ)) * (1 - X) = 1 := by
        ext n
        cases n with
        | zero => simp [coeff_zero_eq_constantCoeff_apply]
        | succ n =>
          simp only [mul_sub, mul_one, map_sub, coeff_one,
            ite_eq_right (Nat.succ_ne_zero n), coeff_mk]
          rw [mul_comm _ X, coeff_succ_X_mul, coeff_mk, sub_self]
      have hg_shift : ∀ k, (if k = 0 then mk (fun _ : ℕ ↦ (1 : ℝ)) else 1) *
          (1 - C (if k = 0 then (1 : ℝ) else 0) * X *
            (if k + 1 = 0 then mk (fun _ : ℕ ↦ (1 : ℝ)) else 1)) = 1 := fun k ↦ by
        cases k with
        | zero => simpa using hm1
        | succ k => simp
      have h0 : (if (0 : ℕ) = 0 then mk (fun _ : ℕ ↦ (1 : ℝ)) else 1) = mk (fun _ ↦ (1 : ℝ)) := rfl
      rw [← h0, ← eq_sFraction_of_shift hg_shift]
    rw [hs1, hs_inv]
    ext n; simp [ha_one n]
  · obtain ⟨cb, β, _, hβ_nn, _, hb_s⟩ :=
      exists_representsStieltjesMoment_iff_sFraction.mp ⟨ν, hν_rep⟩
    have hb0_pos : 0 < b 0 := by
      have h0 : b 0 = ν.real Set.univ := by simpa using (hν_rep.integral_pow_eq 0).symm
      exact lt_of_le_of_ne (by rw [h0]; exact ENNReal.toReal_nonneg) (Ne.symm hb0)
    have hcb_eq : cb = b 0 := by simpa using (congrArg (coeff 0) hb_s).symm
    subst hcb_eq
    let g := wallG α
    have hg0 : g 0 = 0 := wallG_zero α
    have hmain : ∀ m : ℕ,
        (∀ j ≤ m, g j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j < m, (1 - g j) * g (j + 1) = α j) ∧
        ((∀ j < m, α j ≠ 0) → ∀ j < m - 1, g (j + 1) * (1 - g (j + 2)) = β j) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun j hj ↦ by rw [Nat.le_zero.mp hj, hg0]; exact ⟨le_rfl, zero_le_one⟩,
          fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      | succ m ih =>
        rcases ih with ⟨ih_icc, ih_α, ih_β⟩
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
        · have hg1 : g 1 = α 0 := by simp [g, wallG_succ, hg0]
          have hb0_eq : b 0 = 1 - α 0 := by
            have h1 := congrArg (coeff 1) ha_s
            rw [coeff_mk, ← stieltjesUnit_eq_sFraction, coeff_one_stieltjesUnit] at h1
            rw [hb_def 0, ha0, h1]
          have hα0_le : α 0 ≤ 1 := by linarith
          refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun _ j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
          · rcases Nat.lt_or_eq_of_le hj with hj0 | rfl
            · exact ih_icc j (by omega)
            · rw [hg1]; exact ⟨hα_nn 0, hα0_le⟩
          · rw [Nat.lt_one_iff.mp hj, hg0, hg1]; ring
        · by_cases hzero : ∃ j < m, α j = 0
          · rcases hzero with ⟨j₀, hj₀, hαj₀⟩
            have hαm : α m = 0 := isStandardSFrac_iff.mp hα_std (by omega) hαj₀
            have hg_succ : g (m + 1) = 0 := by
              dsimp only [g]; rw [wallG_succ]; split_ifs <;> simp [hαm]
            refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun hall ↦ absurd hαj₀ (hall j₀ (by omega))⟩
            · rcases Nat.lt_or_eq_of_le hj with hj' | rfl
              · exact ih_icc j (by omega)
              · rw [hg_succ]; exact ⟨le_rfl, zero_le_one⟩
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
              · exact ih_α j hj'
              · rw [hg_succ, hαm, mul_zero]
          · push Not at hzero
            have hβ_ih := ih_β hzero
            have heq := wall_step_equation ha0 ha_s hb_def hb_s hg0 hm1 ih_α hβ_ih
            have hprod_α : 0 < ∏ j ∈ Finset.range m, α j :=
              Finset.prod_pos fun j hj ↦ lt_of_le_of_ne (hα_nn j)
                (Ne.symm (hzero j (Finset.mem_range.mp hj)))
            have hlhs_nn : 0 ≤ (b 0 * ∏ j ∈ Finset.range (m - 1), β j) * β (m - 1) :=
              mul_nonneg (mul_nonneg hb0_pos.le (Finset.prod_nonneg fun j _ ↦ hβ_nn j))
                (hβ_nn (m - 1))
            have h1g_nonneg : 0 ≤ 1 - g m - α m := by
              rw [heq] at hlhs_nn
              exact nonneg_of_mul_nonneg_right hlhs_nn hprod_α
            by_cases hgm1 : g m = 1
            · have hαm0 : α m = 0 := le_antisymm (by linarith) (hα_nn m)
              have hg_succ : g (m + 1) = 0 := by
                dsimp only [g]; rw [wallG_succ]; split_ifs <;> simp_all
              refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_,
                  fun hall ↦ absurd hαm0 (hall m (Nat.lt_succ_self m))⟩
              · rcases Nat.lt_or_eq_of_le hj with hj' | rfl
                · exact ih_icc j (by omega)
                · rw [hg_succ]; exact ⟨le_rfl, zero_le_one⟩
              · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
                · exact ih_α j hj'
                · rw [hg_succ, hαm0, mul_zero]
            · have hgm_lt : g m < 1 := lt_of_le_of_ne (ih_icc m le_rfl).2 hgm1
              have h1mg_pos : 0 < 1 - g m := sub_pos.mpr hgm_lt
              have hg_succ : g (m + 1) = α m / (1 - g m) := by
                dsimp only [g]
                rw [wallG_succ]
                split_ifs with h
                · exact absurd h hgm1
                · rfl
              have hαm_le : α m ≤ 1 - g m := by linarith
              have hg_succ_icc : g (m + 1) ∈ Set.Icc (0 : ℝ) 1 := by
                rw [hg_succ]
                exact ⟨div_nonneg (hα_nn m) h1mg_pos.le, (div_le_one h1mg_pos).mpr hαm_le⟩
              have hα_succ : (1 - g m) * g (m + 1) = α m := by
                rw [hg_succ]; exact mul_div_cancel₀ _ h1mg_pos.ne'
              refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun _ j hj ↦ ?_⟩
              · rcases Nat.lt_or_eq_of_le hj with hj' | rfl
                · exact ih_icc j (by omega)
                · exact hg_succ_icc
              · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
                · exact ih_α j hj'
                · exact hα_succ
              · rcases Nat.lt_or_eq_of_le (by omega : j ≤ m - 1) with hj' | rfl
                · exact hβ_ih j (by omega)
                · have hgj_lt : ∀ r ≤ m, g r < 1 := fun r hrm ↦ by
                    rcases Nat.lt_or_eq_of_le hrm with hr | rfl
                    · refine lt_of_le_of_ne (ih_icc r hr.le).2 fun hr1 ↦ ?_
                      have h0 := ih_α r hr
                      rw [hr1, sub_self, zero_mul] at h0
                      exact hzero r hr h0.symm
                    · exact hgm_lt
                  have hgj_pos : ∀ r, 1 ≤ r → r ≤ m → 0 < g r := fun r hr1 hrm ↦ by
                    have h0 := ih_α (r - 1) (by omega)
                    rw [show r - 1 + 1 = r by omega] at h0
                    have h1mg : 0 < 1 - g (r - 1) := sub_pos.mpr (hgj_lt (r - 1) (by omega))
                    have hpos_α : 0 < α (r - 1) :=
                      lt_of_le_of_ne (hα_nn (r - 1)) (Ne.symm (hzero (r - 1) (by omega)))
                    nlinarith [h0, h1mg, (ih_icc r hrm).1]
                  have hprod_β : 0 < b 0 * ∏ i ∈ Finset.range (m - 1), β i := by
                    refine mul_pos hb0_pos (Finset.prod_pos fun i hi ↦ ?_)
                    have him : i < m - 1 := Finset.mem_range.mp hi
                    rw [← hβ_ih i him]
                    exact mul_pos (hgj_pos (i + 1) (by omega) (by omega))
                      (sub_pos.mpr (hgj_lt (i + 2) (by omega)))
                  have hb0_eq : b 0 = 1 - g 1 := by
                    have h1 := congrArg (coeff 1) ha_s
                    rw [coeff_mk, ← stieltjesUnit_eq_sFraction, coeff_one_stieltjesUnit] at h1
                    have h0 := ih_α 0 hm1
                    rw [hg0, sub_zero, one_mul] at h0
                    rw [hb_def 0, ha0, h1, ← h0]
                  have htp := wall_trunc_prod_id hm1 hg0 hb0_eq ih_α hβ_ih
                  have hmul : (b 0 * ∏ i ∈ Finset.range (m - 1), β i) *
                        (g m * (1 - g (m + 1))) =
                      (b 0 * ∏ i ∈ Finset.range (m - 1), β i) * β (m - 1) := by
                    have h1m : 1 - g (m + 1) = (1 - g m - α m) / (1 - g m) := by
                      rw [hg_succ]; field_simp [h1mg_pos.ne']
                    calc
                      (b 0 * ∏ i ∈ Finset.range (m - 1), β i) * (g m * (1 - g (m + 1)))
                        = (g m * (b 0 * ∏ i ∈ Finset.range (m - 1), β i)) *
                            ((1 - g m - α m) / (1 - g m)) := by rw [h1m]; ring
                      _ = ((∏ j ∈ Finset.range m, α j) * (1 - g m)) *
                            ((1 - g m - α m) / (1 - g m)) := by rw [htp]
                      _ = (∏ j ∈ Finset.range m, α j) * (1 - g m - α m) := by
                            field_simp [h1mg_pos.ne']
                      _ = (b 0 * ∏ i ∈ Finset.range (m - 1), β i) * β (m - 1) := heq.symm
                  rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
                  exact mul_left_cancel₀ hprod_β.ne' hmul
    refine ⟨g, hg0, fun k ↦ (hmain k).1 k le_rfl, ?_⟩
    rw [ha_s]
    congr 1; funext k
    exact ((hmain (k + 1)).2.1 k (Nat.lt_succ_self k)).symm

private lemma le_mul_pow_of_wallSFrac {ξ c : ℝ} (hξ : 0 ≤ ξ) (hc : 0 ≤ c) {g a : ℕ → ℝ}
    (hg : ∀ k, g k ∈ Set.Icc (0 : ℝ) 1)
    (ha : mk a = C c * sFraction fun k ↦ ξ * (1 - g k) * g (k + 1)) (n : ℕ) :
    a n ≤ c * ξ ^ n := by
  let g' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else g k
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg' : ∀ k, g' k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    dsimp [g']
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hg k
  have hle_α : ∀ k, ξ * (1 - g k) * g (k + 1) ≤ ξ * (1 - g' k) * g' (k + 1) := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [g', ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, sub_zero,
        mul_one]
      have h1 : 1 - g 0 ≤ 1 := by linarith [(hg 0).1]
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left h1 hξ) (hg 1).1
    · simp [g', hk.ne']
  have hnn_α : ∀ k, 0 ≤ ξ * (1 - g k) * g (k + 1) := fun k ↦
    mul_nonneg (mul_nonneg hξ (sub_nonneg.mpr (hg k).2)) (hg (k + 1)).1
  have ha_le : a n ≤ c * coeff n (sFraction fun k ↦ ξ * (1 - g' k) * g' (k + 1)) := by
    have hn := congrArg (coeff n) ha
    rw [coeff_mk, coeff_C_mul] at hn
    rw [hn]
    exact mul_le_mul_of_nonneg_left (coeff_sFraction_mono hnn_α hle_α n) hc
  let F : ℝ⟦X⟧ := sFraction fun k ↦ (1 - g' k) * g' (k + 1)
  have hresc : sFraction (fun k ↦ ξ * (1 - g' k) * g' (k + 1)) = rescale ξ F := by
    have hfun : (fun k ↦ ξ * (1 - g' k) * g' (k + 1)) =
        fun k ↦ ξ * ((1 - g' k) * g' (k + 1)) := funext fun k ↦ mul_assoc _ _ _
    rw [hfun, sFraction_const_mul]
  have hF_anti : ∀ k, coeff (k + 1) F ≤ coeff k F := fun k ↦ by
    have hkc := congrArg (coeff k) (sFraction_wall_diff_eq hg'0)
    simp only [coeff_mk, coeff_C_mul] at hkc
    have hnn_rhs : 0 ≤ (1 - g' 1) * coeff k (sFraction fun j ↦ g' (j + 1) * (1 - g' (j + 2))) :=
      mul_nonneg (sub_nonneg.mpr (hg' 1).2)
        (coeff_sFraction_nonneg
          (fun j ↦ mul_nonneg (hg' (j + 1)).1 (sub_nonneg.mpr (hg' (j + 2)).2)) k)
    change coeff k F - coeff (k + 1) F =
        (1 - g' 1) * coeff k (sFraction fun j ↦ g' (j + 1) * (1 - g' (j + 2))) at hkc
    linarith
  have hF_le_one : coeff n F ≤ 1 := by
    have hdec : ∀ m, coeff m F ≤ coeff 0 F := fun m ↦ by
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact (hF_anti m).trans ih
    have h0 : coeff 0 F = 1 := by rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_sFraction]
    exact (hdec n).trans_eq h0
  rw [hresc, coeff_rescale] at ha_le
  refine ha_le.trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact mul_le_of_le_one_right (pow_nonneg hξ n) hF_le_one

private lemma measure_Ioi_eq_zero_of_moment_le_pow {ρ : Measure ℝ} {a : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ a) {ξ c : ℝ} (hξ : 0 ≤ ξ) (_hc : 0 ≤ c)
    (hle : ∀ n : ℕ, a n ≤ c * ξ ^ n) :
    ρ (Set.Ioi ξ) = 0 := by
  have := hρ.isFiniteMeasure
  rcases eq_or_lt_of_le hξ with rfl | hξ_pos
  · have ha1 : a 1 ≤ 0 := by simpa using hle 1
    have hae := representsStieltjesMoment_ae_nonneg hρ
    have hint : Integrable (fun x : ℝ ↦ x) ρ := by simpa using hρ.integrable_pow 1
    have h1 : ∫ x : ℝ, x ∂ρ = a 1 := by simpa using hρ.integral_pow_eq 1
    have h0 : ∫ x : ℝ, x ∂ρ = 0 := le_antisymm (h1.le.trans ha1) (integral_nonneg_of_ae hae)
    have hae_zero : ∀ᵐ x ∂ρ, x = 0 := (integral_eq_zero_iff_of_nonneg_ae hae hint).mp h0
    refine measure_mono_null (fun x (hx : 0 < x) ↦ hx.ne') (ae_iff.mp hae_zero)
  · have hIci : ∀ ε > (0 : ℝ), ρ (Set.Ici (ξ + ε)) = 0 := fun ε hε ↦ by
      have hmul_le : ∀ n : ℕ, (ξ + ε) ^ n * ρ.real (Set.Ici (ξ + ε)) ≤ c * ξ ^ n := fun n ↦ by
        have h1 : (ξ + ε) ^ n * ρ.real (Set.Ici (ξ + ε)) ≤ ∫ x in Set.Ici (ξ + ε), x ^ n ∂ρ := by
          rw [mul_comm, ← smul_eq_mul, ← MeasureTheory.setIntegral_const]
          exact setIntegral_mono_on
            (integrableOn_const (C := (ξ + ε) ^ n) (hs := (measure_lt_top ρ _).ne))
            (hρ.integrable_pow n).integrableOn measurableSet_Ici fun x hx ↦
            pow_le_pow_left₀ (by linarith) hx n
        have h2 : ∫ x in Set.Ici (ξ + ε), x ^ n ∂ρ ≤ ∫ x : ℝ, x ^ n ∂ρ := by
          refine setIntegral_le_integral (hρ.integrable_pow n) ?_
          filter_upwards [representsStieltjesMoment_ae_nonneg hρ] with x hx
          exact pow_nonneg hx n
        exact h1.trans (h2.trans ((hρ.integral_pow_eq n).symm ▸ hle n))
      have hreal_le : ∀ n : ℕ, ρ.real (Set.Ici (ξ + ε)) ≤ c * (ξ / (ξ + ε)) ^ n := fun n ↦ by
        have hpos : 0 < (ξ + ε) ^ n := pow_pos (by linarith) n
        rw [div_pow, mul_div_assoc', le_div_iff₀ hpos, mul_comm]
        exact hmul_le n
      have hratio : ξ / (ξ + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have htend : Tendsto (fun n : ℕ ↦ c * (ξ / (ξ + ε)) ^ n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hξ (by linarith)) hratio)
      have hreal0 : ρ.real (Set.Ici (ξ + ε)) = 0 :=
        le_antisymm (ge_of_tendsto htend (Eventually.of_forall hreal_le)) ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top ρ _)
    have hEq : Set.Ioi ξ = ⋃ k : ℕ, Set.Ici (ξ + ((k : ℝ) + 1)⁻¹) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨k, by rw [one_div] at hk; linarith⟩
      · have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
    rw [hEq]
    exact measure_iUnion_null fun k ↦ hIci _ (by positivity)

/-- **Uniqueness on `[0, ξ]`**: if `ρ₁` is a Stieltjes representing measure for `a` assigning zero
measure to `(ξ, ∞)`, then any other Stieltjes representing measure `ρ₂` for `a` equals `ρ₁`. -/
theorem MeasureTheory.unique_representsStieltjesMoment_Icc {ξ : ℝ} {ρ₁ ρ₂ : Measure ℝ}
    {a : ℕ → ℝ} (hρ₁ : RepresentsStieltjesMoment ρ₁ a) (hIoi₁ : ρ₁ (Set.Ioi ξ) = 0)
    (hρ₂ : RepresentsStieltjesMoment ρ₂ a) :
    ρ₁ = ρ₂ := by
  have := hρ₁.isFiniteMeasure
  have := hρ₂.isFiniteMeasure
  have hIcc₁ : ρ₁ (Set.Icc 0 ξ)ᶜ = 0 :=
    measure_mono_null (fun x hx ↦ by
      rcases lt_or_ge x 0 with h | h
      · exact Or.inl h
      · right; by_contra hle; exact hx ⟨h, not_lt.mp hle⟩)
      (measure_union_null hρ₁.measure_Iio_zero hIoi₁)
  rcases eq_or_ne (a 0) 0 with ha0 | ha0
  · have h10 : ρ₁ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      refine ((ENNReal.toReal_eq_zero_iff _).mp ?_).resolve_right (measure_ne_top ρ₁ _)
      change ρ₁.real Set.univ = 0
      simpa [ha0] using hρ₁.integral_pow_eq 0
    have h20 : ρ₂ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      refine ((ENNReal.toReal_eq_zero_iff _).mp ?_).resolve_right (measure_ne_top ρ₂ _)
      change ρ₂.real Set.univ = 0
      simpa [ha0] using hρ₂.integral_pow_eq 0
    exact h10.trans h20.symm
  · have ha0_pos : 0 < a 0 := lt_of_le_of_ne
      (by simp [← hρ₁.integral_pow_eq 0])
      (Ne.symm ha0)
    let p₁ : ProbabilityMeasure ℝ :=
      ⟨ENNReal.ofReal (a 0)⁻¹ • ρ₁, (hρ₁.smul (inv_pos.mpr ha0_pos).le).isProbabilityMeasure
        (by simp [ha0])⟩
    let p₂ : ProbabilityMeasure ℝ :=
      ⟨ENNReal.ofReal (a 0)⁻¹ • ρ₂, (hρ₂.smul (inv_pos.mpr ha0_pos).le).isProbabilityMeasure
        (by simp [ha0])⟩
    have hp1_supp : (p₁ : Measure ℝ) (Set.Icc 0 ξ)ᶜ = 0 := by
      simp [p₁, hIcc₁]
    have hdet := ProbabilityTheory.isMomentDeterminate_of_isCompact_support isCompact_Icc hp1_supp
    have hp_eq : p₂ = p₁ := hdet.eq_of_forall_integral_pow_eq fun k ↦ by
      have hm1 := hρ₁.smul (inv_pos.mpr ha0_pos).le
      have hm2 := hρ₂.smul (inv_pos.mpr ha0_pos).le
      refine ⟨hm2.integrable_pow k, ?_⟩
      change ∫ x : ℝ, x ^ k ∂(ENNReal.ofReal (a 0)⁻¹ • ρ₂) =
        ∫ x : ℝ, x ^ k ∂(ENNReal.ofReal (a 0)⁻¹ • ρ₁)
      rw [hm2.integral_pow_eq k, hm1.integral_pow_eq k]
    have hmeas_eq : ENNReal.ofReal (a 0)⁻¹ • ρ₁ = ENNReal.ofReal (a 0)⁻¹ • ρ₂ :=
      (congrArg Subtype.val hp_eq).symm
    have heq' := congrArg (fun μ : Measure ℝ ↦ ENNReal.ofReal (a 0) • μ) hmeas_eq
    simpa [smul_smul, ← ENNReal.ofReal_mul ha0_pos.le, mul_inv_cancel₀ ha0_pos.ne'] using heq'

/-- **Wall's (1940) S-fraction characterization on `[0, ξ]`**: for `ξ ≥ 0` and `a : ℕ → ℝ`,
existence of a finite Borel measure representing `a` with support in `[0, ξ]` is equivalent to
`mk a = C c * sFraction (fun k ↦ ξ * (1 - g k) * g (k + 1))` with `c ≥ 0`, `g 0 = 0`, and
`g k ∈ [0, 1]` for all `k` (equivalently with `g 0 ∈ [0, 1]`). -/
theorem MeasureTheory.exists_representsStieltjesMoment_Icc_iff_wallSFrac {ξ : ℝ} (hξ : 0 ≤ ξ)
    {a : ℕ → ℝ} :
    (∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a ∧ ρ (Set.Ioi ξ) = 0) ↔
      ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
        mk a = C c * sFraction fun k ↦ ξ * (1 - g k) * g (k + 1) := by
  constructor
  · rintro ⟨ρ, hρ, hIoi⟩
    rcases eq_or_ne (a 0) 0 with ha0 | ha0
    · refine ⟨0, 0, le_rfl, rfl, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
      have ha_zero : a = 0 := funext fun n ↦ by
        have hsq := hρ.isHankelPosSemidef.sq_add_le_mul 0 n
        rw [zero_add, ha0, zero_mul] at hsq
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      subst ha_zero
      ext n; simp
    · have ha0_pos : 0 < a 0 := lt_of_le_of_ne
        (by simp [← hρ.integral_pow_eq 0])
        (Ne.symm ha0)
      rcases eq_or_lt_of_le hξ with rfl | hξ_pos
      · have hzero_n : ∀ n ≥ 1, a n = 0 := fun n hn ↦ by
          have hcompl : ρ ({(0 : ℝ)}ᶜ) = 0 := by
            refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hρ.measure_Iio_zero hIoi)
            exact lt_or_gt_of_ne hx
          have hae0 : ∀ᵐ x ∂ρ, x = 0 := by
            rw [ae_iff]
            simpa [Set.compl_def] using hcompl
          rw [← hρ.integral_pow_eq n,
            integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℝ))
              (hae0.mono fun x hx ↦ by dsimp only; rw [hx, zero_pow (by omega)]),
            integral_zero]
        refine ⟨a 0, 0, ha0_pos.le, rfl, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
        have hzero : (fun k : ℕ ↦ (0 : ℝ) * (1 - (0 : ℕ → ℝ) k) * (0 : ℕ → ℝ) (k + 1)) = 0 := by
          funext k; simp
        have hs0 : sFraction (0 : ℕ → ℝ) = 1 := by simpa using sFraction_mul_one_sub (0 : ℕ → ℝ)
        rw [hzero, hs0, mul_one]
        ext n
        cases n with
        | zero => simp [coeff_zero_eq_constantCoeff_apply]
        | succ n => simp [hzero_n (n + 1) (Nat.succ_pos n)]
      · let b : ℕ → ℝ := fun n ↦ (a 0)⁻¹ * (ξ⁻¹) ^ n * a n
        let ρ₁ : Measure ℝ := (ENNReal.ofReal (a 0)⁻¹ • ρ).map fun x ↦ ξ⁻¹ * x
        have hρ₁ : RepresentsStieltjesMoment ρ₁ b := by
          have h1 := (hρ.smul (inv_pos.mpr ha0_pos).le).map_const_mul (inv_pos.mpr hξ_pos).le
          refine ⟨h1.isFiniteMeasure, h1.measure_Iio_zero, fun m ↦ ⟨h1.integrable_pow m, ?_⟩⟩
          rw [h1.integral_pow_eq m]
          dsimp only [b]; ring
        have hIoi₁ : ρ₁ (Set.Ioi 1) = 0 := by
          rw [Measure.map_apply (measurable_const_mul ξ⁻¹) measurableSet_Ioi]
          have hpre : (fun x : ℝ ↦ ξ⁻¹ * x) ⁻¹' Set.Ioi 1 = Set.Ioi ξ := by
            ext x
            simp only [Set.mem_preimage, Set.mem_Ioi]
            rw [lt_inv_mul_iff₀ hξ_pos, mul_one]
          rw [hpre]
          simp [hIoi]
        have hb0 : b 0 = 1 := by simp [b, ha0]
        obtain ⟨g, hg0, hgcc, hbs⟩ := exists_wallG_of_unit_Icc hρ₁ hIoi₁ hb0
        refine ⟨a 0, g, ha0_pos.le, hg0, hgcc, ?_⟩
        have hfun : (fun k ↦ ξ * (1 - g k) * g (k + 1)) =
            fun k ↦ ξ * ((1 - g k) * g (k + 1)) := funext fun k ↦ mul_assoc _ _ _
        rw [hfun, sFraction_const_mul, ← hbs]
        ext n
        simp only [coeff_C_mul, coeff_rescale, coeff_mk, b]
        calc
          a n = (a 0 * (a 0)⁻¹) * ((ξ ^ n * (ξ⁻¹) ^ n) * a n) := by
                rw [mul_inv_cancel₀ ha0, ← mul_pow, mul_inv_cancel₀ hξ_pos.ne', one_pow,
                  one_mul, one_mul]
          _ = a 0 * (ξ ^ n * ((a 0)⁻¹ * (ξ⁻¹) ^ n * a n)) := by ring
  · rintro ⟨c, g, hc, _, hgcc, ha⟩
    have hα_nn : ∀ k, 0 ≤ ξ * (1 - g k) * g (k + 1) := fun k ↦
      mul_nonneg (mul_nonneg hξ (sub_nonneg.mpr (hgcc k).2)) (hgcc (k + 1)).1
    obtain ⟨ρ, hρ⟩ := exists_representsStieltjesMoment_of_sFraction hc hα_nn ha
    exact ⟨ρ, hρ, measure_Ioi_eq_zero_of_moment_le_pow hρ hξ hc
      (le_mul_pow_of_wallSFrac hξ hc hgcc ha)⟩

/-- **Wall's (1940) Hausdorff moment characterization on `unitInterval`**: a sequence `a : ℕ → ℝ`
is a Hausdorff moment sequence on `[0, 1]` if and only if there exist `c ≥ 0` and
`g : ℕ → ℝ` with `g 0 = 0` and `g k ∈ [0, 1]` for all `k` such that
`mk a = C c * sFraction (fun k ↦ (1 - g k) * g (k + 1))`. -/
theorem MeasureTheory.exists_representsHausdorffMoment_iff_wallSFrac {a : ℕ → ℝ} :
    (∃ ν : Measure unitInterval, TauCeti.RepresentsHausdorffMoment ν a) ↔
      ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
        mk a = C c * sFraction fun k ↦ (1 - g k) * g (k + 1) := by
  have hbridge : (∃ ν : Measure unitInterval, TauCeti.RepresentsHausdorffMoment ν a) ↔
      (∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a ∧ ρ (Set.Ioi 1) = 0) := by
    constructor
    · rintro ⟨ν, hν⟩
      have := hν.isFiniteMeasure
      let ρ : Measure ℝ := ν.map (Subtype.val : unitInterval → ℝ)
      have hmeas : Measurable (Subtype.val : unitInterval → ℝ) := measurable_subtypeVal
      have hIio : ρ (Set.Iio 0) = 0 := by
        rw [Measure.map_apply hmeas measurableSet_Iio]
        have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Iio 0 = ∅ := by
          ext x; simp [x.property.1.not_gt]
        simp [hpre]
      have hIoi : ρ (Set.Ioi 1) = 0 := by
        rw [Measure.map_apply hmeas measurableSet_Ioi]
        have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Ioi 1 = ∅ := by
          ext x; simp [x.property.2.not_gt]
        simp [hpre]
      refine ⟨ρ, ⟨inferInstance, hIio, fun m ↦ ?_⟩, hIoi⟩
      have haesm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ m) ρ :=
        (continuous_id.pow m).aestronglyMeasurable
      have hint : Integrable (fun x : ℝ ↦ x ^ m) ρ :=
        (integrable_map_measure haesm hmeas.aemeasurable).mpr
          ((continuous_subtypeVal.pow m).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      refine ⟨hint, ?_⟩
      rw [← hν.integral_pow_eq m]
      exact integral_map hmeas.aemeasurable (continuous_id.pow m).aestronglyMeasurable
    · rintro ⟨ρ, hρ, hIoi⟩
      have := hρ.isFiniteMeasure
      let emb := unitInterval.measurableEmbedding_subtypeVal
      let ν : Measure unitInterval := ρ.comap (Subtype.val : unitInterval → ℝ)
      have hIcc : ρ (Set.range (Subtype.val : unitInterval → ℝ))ᶜ = 0 := by
        rw [Subtype.range_coe_subtype]
        refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hρ.measure_Iio_zero hIoi)
        rcases lt_or_ge x 0 with h | h
        · exact Or.inl h
        · right; by_contra hle; exact hx ⟨h, not_lt.mp hle⟩
      have hmap : ν.map (Subtype.val : unitInterval → ℝ) = ρ := by
        rw [emb.map_comap]
        exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hIcc)
      have hν_fin : IsFiniteMeasure ν := ⟨by
        have hrng : Set.range (Subtype.val : unitInterval → ℝ) = Set.Icc (0 : ℝ) 1 :=
          Subtype.range_coe_subtype
        have h1 : ν Set.univ = ρ (Set.Icc (0 : ℝ) 1) := by
          rw [Measure.comap_apply _ emb.injective emb.measurableSet_image' _ MeasurableSet.univ,
            Set.image_univ, hrng]
        rw [h1]
        exact measure_lt_top ρ _⟩
      refine ⟨ν, TauCeti.representsHausdorffMoment_iff.mpr ⟨hν_fin, fun m ↦ ?_⟩⟩
      rw [← hρ.integral_pow_eq m, ← hmap]
      exact (integral_map emb.measurable.aemeasurable
        (continuous_id.pow m).aestronglyMeasurable).symm
  rw [hbridge, exists_representsStieltjesMoment_Icc_iff_wallSFrac zero_le_one]
  refine exists_congr fun c ↦ exists_congr fun g ↦ ?_
  simp only [one_mul]

end WallCharacterization
