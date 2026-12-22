module

public import PaperLib.Geometry.SymplecticFloer.CylinderHamiltonian
public import PaperLib.Geometry.SymplecticFloer.FourierGalerkin
public import PaperLib.Geometry.SymplecticFloer.GalerkinAction
public import PaperLib.Geometry.SymplecticFloer.LinkingMinimax

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Linking bounds, Palais-Smale condition, and uniform `H^1` estimates for the cylinder action. -/

public section

namespace TauCeti

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff InnerProductSpace

section NonResonanceAndEstimates

private noncomputable def nonResConst (α : ℝ) : ℝ :=
  min (α - Real.pi) (min ((2 / 3) * (2 * Real.pi - α)) (Real.pi / 2))

private lemma nonResConst_pos {α : ℝ} (hα_lo : Real.pi < α) (hα_hi : α < 2 * Real.pi) :
    0 < nonResConst α := by
  unfold nonResConst
  exact lt_min (by linarith) (lt_min (by linarith) (by positivity))

private lemma nonResConst_mul_le_alpha {α : ℝ} (hα_lo : Real.pi < α) (hα_hi : α < 2 * Real.pi)
    (k : ℤ) :
    nonResConst α * (1 + |(k : ℝ)|) ≤ |2 * Real.pi * (k : ℝ) - 2 * α| := by
  have hδ1 : nonResConst α ≤ α - Real.pi := min_le_left _ _
  have hδ2 : nonResConst α ≤ (2 / 3) * (2 * Real.pi - α) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : nonResConst α ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_right _ _)
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, abs_zero, add_zero, mul_one, mul_zero, zero_sub, abs_neg,
      abs_of_pos (show 0 < 2 * α by linarith [Real.pi_pos])]
    linarith [Real.pi_pos]
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [Int.cast_one, abs_one, mul_one]
      rw [abs_of_neg (show 2 * Real.pi - 2 * α < 0 by linarith)]
      linarith
    · by_cases hk2 : k = 2
      · subst hk2
        have hpos : 0 < 2 * Real.pi * (2 : ℝ) - 2 * α := by linarith
        have habs : |(2 : ℝ)| = 2 := by norm_num
        simp only [Int.cast_ofNat]
        rw [habs, abs_of_pos hpos]
        linarith
      · by_cases hk3 : 3 ≤ k
        · have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          have hpos : 0 < 2 * Real.pi * (k : ℝ) - 2 * α := by nlinarith [Real.pi_pos]
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ)), abs_of_pos hpos]
          nlinarith [Real.pi_pos]
        · have hk_neg : k ≤ -1 := by omega
          have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk_neg
          have hneg : 2 * Real.pi * (k : ℝ) - 2 * α < 0 := by nlinarith [Real.pi_pos]
          rw [abs_of_nonpos (by linarith : (k : ℝ) ≤ 0), abs_of_neg hneg]
          nlinarith [Real.pi_pos]

private lemma nonResConst_mul_le_eps {α : ℝ} (hα_lo : Real.pi < α) (hα_hi : α < 2 * Real.pi)
    (k : ℤ) :
    nonResConst α * (1 + |(k : ℝ)|) ≤ |2 * Real.pi * (k : ℝ) - 2 * (Real.pi / 2)| := by
  have hδ3 : nonResConst α ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrew : 2 * Real.pi * (k : ℝ) - 2 * (Real.pi / 2) = Real.pi * (2 * (k : ℝ) - 1) := by ring
  rw [hrew]
  by_cases hk0 : k ≤ 0
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    have hneg : Real.pi * (2 * (k : ℝ) - 1) < 0 := by nlinarith [Real.pi_pos]
    rw [abs_of_nonpos hkR, abs_of_neg hneg]
    nlinarith [Real.pi_pos]
  · have hk1 : 1 ≤ k := by omega
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hpos : 0 < Real.pi * (2 * (k : ℝ) - 1) := by nlinarith [Real.pi_pos]
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ)), abs_of_pos hpos]
    nlinarith [Real.pi_pos]

private lemma realInnerC_firstProjCLM_restProjCLM {n : ℕ} [NeZero n]
    (u v : EuclideanSpace ℂ (Fin n)) :
    realInnerC (firstProjCLM n u) (restProjCLM n v) = 0 := by
  rw [realInnerC_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = 0 <;> simp [hj]

private lemma norm_sq_linComb_proj {n : ℕ} [NeZero n] (a b : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖a • firstProjCLM n z + b • restProjCLM n z‖ ^ 2 =
      a ^ 2 * firstSq z + b ^ 2 * restSq z := by
  rw [norm_sq_add_realInnerC, realInnerC_real_smul_left, realInnerC_real_smul_right,
    realInnerC_firstProjCLM_restProjCLM, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, norm_sq_firstProjCLM, norm_sq_restProjCLM]
  ring

private lemma integral_fourierExp_linear_part {n N : ℕ} [NeZero n]
    (α ε : ℝ) (z₀ : EuclideanSpace ℂ (Fin n)) (u : GalerkinV n N)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    ∫ t in (0 : ℝ)..1,
        fourierExp (-k) t •
          ((2 * α) • firstProjCLM n (galerkinLoop z₀ u t) +
            (2 * ε) • restProjCLM n (galerkinLoop z₀ u t)) =
      (2 * α) • firstProjCLM n (totalCoeff z₀ u k) +
        (2 * ε) • restProjCLM n (totalCoeff z₀ u k) := by
  have hpt : ∀ t : ℝ,
      fourierExp (-k) t •
          ((2 * α) • firstProjCLM n (galerkinLoop z₀ u t) +
            (2 * ε) • restProjCLM n (galerkinLoop z₀ u t)) =
        ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          fourierExp (l - k) t •
            ((2 * α) • firstProjCLM n (totalCoeff z₀ u l) +
              (2 * ε) • restProjCLM n (totalCoeff z₀ u l)) := by
    intro t
    rw [galerkinLoop_eq_sum_totalCoeff, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [firstProjCLM_complex_smul, restProjCLM_complex_smul, smul_comm (2 * α), smul_comm (2 * ε),
      ← smul_add, smul_smul, fourierExp_mul_fourierExp]
    have hsub : -k + l = l - k := by omega
    rw [hsub]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_single k]
    · rw [integral_fourierExp_smul_const]
      simp
    · intro l _ hlk
      have hne : l - k ≠ 0 := sub_ne_zero.mpr hlk
      rw [integral_fourierExp_smul_const]
      simp [hne]
    · intro hnot
      exact absurd hk hnot
  · intro l _
    exact ((continuous_fourierExp (l - k)).smul continuous_const).intervalIntegrable 0 1

private lemma h1_bound_from_galerkinGrad {n N : ℕ} [NeZero n]
    {r₁ M m : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (d : ModifiedCylinderHam n r₁ M m z₀ H) (u : GalerkinV n N) :
    let δ : ℝ := nonResConst d.α
    let e : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦
      gradC d.Hbar (galerkinLoop z₀ u t) -
        ((2 * d.α) • firstProjCLM n (galerkinLoop z₀ u t) +
          (2 * d.ε) • restProjCLM n (galerkinLoop z₀ u t))
    ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      δ ^ 2 * (1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ u k‖ ^ 2 ≤
        ‖galerkinWeight k • modeCoeff n N k (galerkinGrad d.Hbar z₀ u) +
          ∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖ ^ 2 := by
  intro δ e k hk
  have hδ_pos : 0 < δ := nonResConst_pos d.hα_lo d.hα_hi
  have hgrad_cont : Continuous (fun t ↦ gradC d.Hbar (galerkinLoop z₀ u t)) :=
    (contDiff_gradC (k := (1 : ℕ∞)) d.hHbar_contDiff).continuous.comp
      (continuous_galerkinLoop z₀ u)
  have hp1 : Continuous (fun t ↦ firstProjCLM n (galerkinLoop z₀ u t)) :=
    (firstProjCLM n).continuous.comp (continuous_galerkinLoop z₀ u)
  have hp2 : Continuous (fun t ↦ restProjCLM n (galerkinLoop z₀ u t)) :=
    (restProjCLM n).continuous.comp (continuous_galerkinLoop z₀ u)
  have hlin_cont : Continuous (fun t ↦
      (2 * d.α) • firstProjCLM n (galerkinLoop z₀ u t) +
        (2 * d.ε) • restProjCLM n (galerkinLoop z₀ u t)) :=
    (hp1.const_smul (2 * d.α)).add (hp2.const_smul (2 * d.ε))
  have hmode :
      galerkinWeight k • modeCoeff n N k (galerkinGrad d.Hbar z₀ u) =
        (2 * Real.pi * (k : ℝ)) • totalCoeff z₀ u k -
          ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC d.Hbar (galerkinLoop z₀ u t) := by
    rw [modeCoeff_galerkinGrad d.Hbar z₀ u hk, smul_smul,
      mul_inv_cancel₀ (galerkinWeight_pos k).ne', one_smul]
    congr 1
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0]
  have hint_e :
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t =
        (∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC d.Hbar (galerkinLoop z₀ u t)) -
          ((2 * d.α) • firstProjCLM n (totalCoeff z₀ u k) +
            (2 * d.ε) • restProjCLM n (totalCoeff z₀ u k)) := by
    have hpt : (fun t ↦ fourierExp (-k) t • e t) = fun t ↦
        fourierExp (-k) t • gradC d.Hbar (galerkinLoop z₀ u t) -
          fourierExp (-k) t • ((2 * d.α) • firstProjCLM n (galerkinLoop z₀ u t) +
            (2 * d.ε) • restProjCLM n (galerkinLoop z₀ u t)) := by
      ext t; simp [e, smul_sub]
    have hfg_cont : Continuous (fun t ↦ fourierExp (-k) t • gradC d.Hbar (galerkinLoop z₀ u t)) :=
      (continuous_fourierExp (-k)).smul hgrad_cont
    have hfl_cont : Continuous (fun t ↦
        fourierExp (-k) t • ((2 * d.α) • firstProjCLM n (galerkinLoop z₀ u t) +
          (2 * d.ε) • restProjCLM n (galerkinLoop z₀ u t))) :=
      (continuous_fourierExp (-k)).smul hlin_cont
    rw [hpt, intervalIntegral.integral_sub (hfg_cont.intervalIntegrable 0 1)
        (hfl_cont.intervalIntegrable 0 1),
      integral_fourierExp_linear_part d.α d.ε z₀ u hk]
  have hsum_eq :
      galerkinWeight k • modeCoeff n N k (galerkinGrad d.Hbar z₀ u) +
          ∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t =
        (2 * Real.pi * (k : ℝ) - 2 * d.α) • firstProjCLM n (totalCoeff z₀ u k) +
          (2 * Real.pi * (k : ℝ) - 2 * d.ε) • restProjCLM n (totalCoeff z₀ u k) := by
    rw [hmode, hint_e]
    set v₁ : EuclideanSpace ℂ (Fin n) := firstProjCLM n (totalCoeff z₀ u k)
    set v₂ : EuclideanSpace ℂ (Fin n) := restProjCLM n (totalCoeff z₀ u k)
    have hsplit : totalCoeff z₀ u k = v₁ + v₂ := (firstProjCLM_add_restProjCLM _).symm
    rw [hsplit]
    module
  rw [hsum_eq, norm_sq_linComb_proj]
  have hα_sq : δ ^ 2 * (1 + |(k : ℝ)|) ^ 2 ≤ (2 * Real.pi * (k : ℝ) - 2 * d.α) ^ 2 := by
    have h := nonResConst_mul_le_alpha d.hα_lo d.hα_hi k
    have hsq := pow_le_pow_left₀ (by positivity) h 2
    simpa [mul_pow, sq_abs] using hsq
  have hε_sq : δ ^ 2 * (1 + |(k : ℝ)|) ^ 2 ≤ (2 * Real.pi * (k : ℝ) - 2 * d.ε) ^ 2 := by
    rw [d.hε_eq]
    have h := nonResConst_mul_le_eps d.hα_lo d.hα_hi k
    have hsq := pow_le_pow_left₀ (by positivity) h 2
    simpa [mul_pow, sq_abs] using hsq
  rw [← firstSq_add_restSq (totalCoeff z₀ u k), mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right hα_sq (firstSq_nonneg _))
    (mul_le_mul_of_nonneg_right hε_sq (restSq_nonneg _))

private lemma h1_bound_of_critPt {n N : ℕ} [NeZero n]
    {r₁ M m : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (d : ModifiedCylinderHam n r₁ M m z₀ H) {u : GalerkinV n N}
    (hcrit : galerkinGrad d.Hbar z₀ u = 0) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ u k‖ ^ 2 ≤
      (d.K₀ / nonResConst d.α) ^ 2 := by
  let δ : ℝ := nonResConst d.α
  have hδ_pos : 0 < δ := nonResConst_pos d.hα_lo d.hα_hi
  let e : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦
    gradC d.Hbar (galerkinLoop z₀ u t) -
      ((2 * d.α) • firstProjCLM n (galerkinLoop z₀ u t) +
        (2 * d.ε) • restProjCLM n (galerkinLoop z₀ u t))
  have he_cont : Continuous e := by
    have h1 : Continuous (fun t ↦ gradC d.Hbar (galerkinLoop z₀ u t)) :=
      (contDiff_gradC (k := (1 : ℕ∞)) d.hHbar_contDiff).continuous.comp
        (continuous_galerkinLoop z₀ u)
    have hp1 : Continuous (fun t ↦ firstProjCLM n (galerkinLoop z₀ u t)) :=
      (firstProjCLM n).continuous.comp (continuous_galerkinLoop z₀ u)
    have hp2 : Continuous (fun t ↦ restProjCLM n (galerkinLoop z₀ u t)) :=
      (restProjCLM n).continuous.comp (continuous_galerkinLoop z₀ u)
    have h2 : Continuous (fun t ↦ (2 * d.α) • firstProjCLM n (galerkinLoop z₀ u t) +
        (2 * d.ε) • restProjCLM n (galerkinLoop z₀ u t)) :=
      (hp1.const_smul (2 * d.α)).add (hp2.const_smul (2 * d.ε))
    exact h1.sub h2
  have hsum :
      δ ^ 2 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ u k‖ ^ 2 ≤
        d.K₀ ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          δ ^ 2 * ((1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ u k‖ ^ 2)
        ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have h := h1_bound_from_galerkinGrad d u k hk
          rw [hcrit, map_zero, smul_zero, zero_add] at h
          linarith
      _ ≤ ∫ t in (0 : ℝ)..1, ‖e t‖ ^ 2 := bessel_ineq_finset _ he_cont
      _ ≤ ∫ _t in (0 : ℝ)..1, d.K₀ ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((continuous_norm.comp he_cont |>.pow 2).intervalIntegrable 0 1)
            intervalIntegrable_const fun t _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (d.hgrad_linear_err _) 2
      _ = d.K₀ ^ 2 := by simp
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hδ_pos), mul_comm]
  exact hsum

private lemma palais_smale_bounded {n N : ℕ} [NeZero n]
    {r₁ M m : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (d : ModifiedCylinderHam n r₁ M m z₀ H)
    (u : ℕ → GalerkinV n N)
    (hgrad_lim : Tendsto (fun j ↦ ‖galerkinGrad d.Hbar z₀ (u j)‖) atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range u) := by
  let δ : ℝ := nonResConst d.α
  have hδ_pos : 0 < δ := nonResConst_pos d.hα_lo d.hα_hi
  rw [Metric.tendsto_atTop] at hgrad_lim
  obtain ⟨J, hJ⟩ := hgrad_lim 1 zero_lt_one
  let G : ℝ := (Finset.range (J + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩
    (fun j ↦ ‖galerkinGrad d.Hbar z₀ (u j)‖) + 1
  have hgrad_ub : ∀ j : ℕ, ‖galerkinGrad d.Hbar z₀ (u j)‖ ≤ G := by
    intro j
    by_cases hj : j < J + 1
    · have hle := Finset.le_sup' (f := fun i ↦ ‖galerkinGrad d.Hbar z₀ (u i)‖)
        (Finset.mem_range.mpr hj)
      dsimp [G]; linarith
    · have hjJ : J ≤ j := by omega
      have h1 := hJ j hjJ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      have hsup_nn : 0 ≤ (Finset.range (J + 1)).sup'
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩
          (fun i ↦ ‖galerkinGrad d.Hbar z₀ (u i)‖) :=
        le_trans (norm_nonneg _)
          (Finset.le_sup' (f := fun i ↦ ‖galerkinGrad d.Hbar z₀ (u i)‖)
            (Finset.mem_range.mpr (Nat.succ_pos J)))
      dsimp [G]; linarith
  let W : ℝ := 2 * Real.pi * ((N : ℝ) + 1)
  have hW_pos : 0 < W := by dsimp [W]; positivity
  let Rsq : ℝ :=
    2 * ‖z₀‖ ^ 2 + (2 * Real.pi / δ ^ 2) * (2 * W * G ^ 2 + 2 * d.K₀ ^ 2)
  rw [Metric.isBounded_iff_subset_closedBall (0 : GalerkinV n N)]
  refine ⟨Real.sqrt (max Rsq 0), ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖u j‖ ^ 2 ≤ Rsq := by
    let e : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦
      gradC d.Hbar (galerkinLoop z₀ (u j) t) -
        ((2 * d.α) • firstProjCLM n (galerkinLoop z₀ (u j) t) +
          (2 * d.ε) • restProjCLM n (galerkinLoop z₀ (u j) t))
    have he_cont : Continuous e := by
      have h1 : Continuous (fun t ↦ gradC d.Hbar (galerkinLoop z₀ (u j) t)) :=
        (contDiff_gradC (k := (1 : ℕ∞)) d.hHbar_contDiff).continuous.comp
          (continuous_galerkinLoop z₀ (u j))
      have hp1 : Continuous (fun t ↦ firstProjCLM n (galerkinLoop z₀ (u j) t)) :=
        (firstProjCLM n).continuous.comp (continuous_galerkinLoop z₀ (u j))
      have hp2 : Continuous (fun t ↦ restProjCLM n (galerkinLoop z₀ (u j) t)) :=
        (restProjCLM n).continuous.comp (continuous_galerkinLoop z₀ (u j))
      have h2 : Continuous (fun t ↦ (2 * d.α) • firstProjCLM n (galerkinLoop z₀ (u j) t) +
          (2 * d.ε) • restProjCLM n (galerkinLoop z₀ (u j) t)) :=
        (hp1.const_smul (2 * d.α)).add (hp2.const_smul (2 * d.ε))
      exact h1.sub h2
    have hH1_j :
        δ ^ 2 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ (u j) k‖ ^ 2 ≤
          2 * W * G ^ 2 + 2 * d.K₀ ^ 2 := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          δ ^ 2 * ((1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ (u j) k‖ ^ 2) ≤
            2 * (galerkinWeight k ^ 2 * ‖modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2) +
              2 * ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖ ^ 2 := by
        intro k hk
        have h1 := h1_bound_from_galerkinGrad d (u j) k hk
        have htri : ‖galerkinWeight k • modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j)) +
              ∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖ ^ 2 ≤
            2 * ‖galerkinWeight k • modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2 +
              2 * ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖ ^ 2 := by
          have ha := norm_add_le
            (galerkinWeight k • modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j)))
            (∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) ha 2
          nlinarith [sq_nonneg
            (‖galerkinWeight k • modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ -
              ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖)]
        rw [norm_smul, Real.norm_of_nonneg (galerkinWeight_pos k).le, mul_pow] at htri
        linarith
      have hw_le : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), galerkinWeight k ≤ W := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        by_cases hk0 : k = 0
        · subst hk0; rw [galerkinWeight_zero]; dsimp [W]
          nlinarith [Real.two_le_pi, Nat.cast_nonneg (α := ℝ) N]
        · rw [galerkinWeight_of_ne_zero hk0]
          have hka : |(k : ℝ)| ≤ (N : ℝ) := by
            have : |k| ≤ (N : ℤ) := abs_le.mpr hk
            have hcast : (|k| : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast this
            simpa [Int.cast_abs] using hcast
          dsimp [W]; nlinarith [Real.pi_pos]
      have hgrad_sum :
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              galerkinWeight k ^ 2 * ‖modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2 ≤
            W * G ^ 2 := by
        calc
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              galerkinWeight k ^ 2 * ‖modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2
            ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                W * (galerkinWeight k * ‖modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hnn : 0 ≤ galerkinWeight k *
                  ‖modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2 :=
                mul_nonneg (galerkinWeight_pos k).le (sq_nonneg _)
              have hsq : galerkinWeight k ^ 2 *
                    ‖modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2 =
                  galerkinWeight k * (galerkinWeight k *
                    ‖modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2) := by ring
              rw [hsq]
              exact mul_le_mul_of_nonneg_right (hw_le k hk) hnn
          _ = W * ‖galerkinGrad d.Hbar z₀ (u j)‖ ^ 2 := by
              rw [← Finset.mul_sum, ← norm_sq_galerkinV]
          _ ≤ W * G ^ 2 := by
              gcongr
              exact hgrad_ub j
      have he_sum :
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖ ^ 2 ≤ d.K₀ ^ 2 := by
        calc
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖ ^ 2
            ≤ ∫ t in (0 : ℝ)..1, ‖e t‖ ^ 2 := bessel_ineq_finset _ he_cont
          _ ≤ ∫ _t in (0 : ℝ)..1, d.K₀ ^ 2 := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((continuous_norm.comp he_cont |>.pow 2).intervalIntegrable 0 1)
                intervalIntegrable_const fun t _ ↦
                  pow_le_pow_left₀ (norm_nonneg _) (d.hgrad_linear_err _) 2
          _ = d.K₀ ^ 2 := by simp
      calc
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            δ ^ 2 * ((1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ (u j) k‖ ^ 2)
          ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (2 * (galerkinWeight k ^ 2 * ‖modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2) +
                2 * ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖ ^ 2) :=
            Finset.sum_le_sum hterm
        _ = 2 * (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              galerkinWeight k ^ 2 * ‖modeCoeff n N k (galerkinGrad d.Hbar z₀ (u j))‖ ^ 2) +
            2 * (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • e t‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (W * G ^ 2) + 2 * d.K₀ ^ 2 := by linarith
        _ = 2 * W * G ^ 2 + 2 * d.K₀ ^ 2 := by ring
    have hu_le_H1 :
        ‖u j‖ ^ 2 ≤ 2 * ‖z₀‖ ^ 2 +
          2 * Real.pi * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ (u j) k‖ ^ 2 := by
      rw [norm_sq_galerkinV]
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0, Finset.mul_sum, ← Finset.add_sum_erase _ _ h0]
      have hmode0 : galerkinWeight 0 * ‖modeCoeff n N 0 (u j)‖ ^ 2 ≤
          2 * ‖z₀‖ ^ 2 +
            2 * Real.pi * ((1 + |((0 : ℤ) : ℝ)|) ^ 2 * ‖totalCoeff z₀ (u j) 0‖ ^ 2) := by
        simp only [galerkinWeight_zero, one_mul, Int.cast_zero, abs_zero, add_zero, one_pow,
          totalCoeff_zero]
        have htri : ‖modeCoeff n N 0 (u j)‖ ≤ ‖z₀ + modeCoeff n N 0 (u j)‖ + ‖z₀‖ := by
          simpa only [add_sub_cancel_left] using norm_sub_le (z₀ + modeCoeff n N 0 (u j)) z₀
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        nlinarith [sq_nonneg (‖z₀ + modeCoeff n N 0 (u j)‖ - ‖z₀‖),
          sq_nonneg ‖z₀ + modeCoeff n N 0 (u j)‖]
      have hrest :
          ∑ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0,
              galerkinWeight k * ‖modeCoeff n N k (u j)‖ ^ 2 ≤
            ∑ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0,
              2 * Real.pi * ((1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ (u j) k‖ ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
        rw [galerkinWeight_of_ne_zero hne, totalCoeff_of_ne_zero z₀ (u j) hne]
        have hka : |(k : ℝ)| ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (k : ℝ)]
        have hpi : 2 * Real.pi * |(k : ℝ)| ≤ 2 * Real.pi * (1 + |(k : ℝ)|) ^ 2 := by
          nlinarith [Real.pi_pos]
        nlinarith [sq_nonneg ‖modeCoeff n N k (u j)‖]
      linarith
    have hdiv :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ (u j) k‖ ^ 2 ≤
          (2 * W * G ^ 2 + 2 * d.K₀ ^ 2) / δ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hδ_pos), mul_comm]
      exact hH1_j
    have hmul : 2 * Real.pi * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ (u j) k‖ ^ 2 ≤
        (2 * Real.pi / δ ^ 2) * (2 * W * G ^ 2 + 2 * d.K₀ ^ 2) := by
      calc
        2 * Real.pi * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ (u j) k‖ ^ 2
          ≤ 2 * Real.pi * ((2 * W * G ^ 2 + 2 * d.K₀ ^ 2) / δ ^ 2) := by gcongr
        _ = (2 * Real.pi / δ ^ 2) * (2 * W * G ^ 2 + 2 * d.K₀ ^ 2) := by ring
    dsimp [Rsq]
    linarith
  have hsq : ‖u j‖ ^ 2 ≤ (Real.sqrt (max Rsq 0)) ^ 2 := by
    rw [Real.sq_sqrt (le_max_right _ _)]
    exact hnorm_sq.trans (le_max_left _ _)
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

end NonResonanceAndEstimates

section LinkingBounds

private noncomputable def linkingDir (n N : ℕ) [NeZero n] (hN : 1 ≤ N) : GalerkinZ n N :=
  WithLp.toLp 2 fun p : Fin N × Fin n × Fin 2 ↦
    if p = (⟨0, hN⟩, (0 : Fin n), (0 : Fin 2)) then (1 : ℝ) else 0

private lemma norm_linkingDir {n N : ℕ} [NeZero n] (hN : 1 ≤ N) :
    ‖linkingDir n N hN‖ = 1 := by
  have hsq : ‖linkingDir n N hN‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single ((⟨0, hN⟩ : Fin N), (0 : Fin n), (0 : Fin 2))]
    · simp [linkingDir]
    · intro p _ hp
      simp [linkingDir, hp]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  nlinarith [norm_nonneg (linkingDir n N hN)]

private lemma modeCoeff_linkingDir_one {n N : ℕ} [NeZero n] (hN : 1 ≤ N)
    {u : GalerkinV n N} {s : ℝ} (hsnd : WithLp.snd u = s • linkingDir n N hN) :
    firstSq (modeCoeff n N 1 u) = s ^ 2 / (2 * Real.pi) ∧
      restSq (modeCoeff n N 1 u) = 0 ∧
      ‖modeCoeff n N 1 u‖ ^ 2 = s ^ 2 / (2 * Real.pi) := by
  have h1_eq : (1 : ℤ) = ((⟨0, hN⟩ : Fin N).val : ℤ) + 1 := by simp
  have hw1 : galerkinWeight 1 = 2 * Real.pi := by
    rw [galerkinWeight_of_ne_zero one_ne_zero]; simp
  have hcoord : ∀ j : Fin n,
      modeCoeff n N 1 u j =
        if j = 0 then ⟨(Real.sqrt (2 * Real.pi))⁻¹ * s, 0⟩ else 0 := by
    intro j
    rw [h1_eq, modeCoeff_pos_apply, ← h1_eq, hw1, hsnd]
    by_cases hj : j = 0
    · subst hj
      exact Complex.ext (by simp [linkingDir]) (by simp [linkingDir])
    · exact Complex.ext (by simp [linkingDir, hj]) (by simp [linkingDir, hj])
  have hfs : firstSq (modeCoeff n N 1 u) = s ^ 2 / (2 * Real.pi) := by
    rw [firstSq_def, hcoord 0]
    simp only [↓reduceIte, Complex.sq_norm, Complex.normSq_mk, mul_zero, add_zero]
    rw [← sq, mul_pow, inv_pow, Real.sq_sqrt (by positivity), div_eq_inv_mul]
  have hrs : restSq (modeCoeff n N 1 u) = 0 := by
    rw [restSq_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, hcoord j]
  refine ⟨hfs, hrs, ?_⟩
  rw [← firstSq_add_restSq, hfs, hrs, add_zero]

private lemma modeCoeff_linkingDir_gt_one {n N : ℕ} [NeZero n] (hN : 1 ≤ N)
    {u : GalerkinV n N} {s : ℝ} (hsnd : WithLp.snd u = s • linkingDir n N hN)
    {k : ℤ} (hk : 2 ≤ k) :
    modeCoeff n N k u = 0 := by
  by_cases hhi : k ≤ (N : ℤ)
  · let m : Fin N := ⟨(k - 1).toNat, by omega⟩
    have hkm : (m.val : ℤ) + 1 = k := by dsimp [m]; omega
    have hm0 : m ≠ ⟨0, hN⟩ := by
      intro h; have := congrArg Fin.val h; dsimp [m] at this; omega
    ext j
    rw [← hkm, modeCoeff_pos_apply, hsnd]
    exact Complex.ext (by simp [linkingDir, hm0]) (by simp [linkingDir, hm0])
  · exact modeCoeff_eq_zero_of_not_mem (by simp only [Finset.mem_Icc]; omega) u

private lemma galerkinAction_ge_on_gamma {n N : ℕ} [NeZero n]
    {r₁ M m : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (d : ModifiedCylinderHam n r₁ M m z₀ H) :
    let ρ : ℝ := min 1 (Real.pi / Real.sqrt (2 * d.C₄))
    ∀ u ∈ linkingGamma (Y := GalerkinY n N) (Z := GalerkinZ n N) ρ,
      ρ ^ 2 / 4 ≤ galerkinAction d.Hbar z₀ u := by
  intro ρ u hu
  rw [mem_linkingGamma_iff] at hu
  rcases hu with ⟨hfst, hsnd⟩
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos Real.pi_pos (Real.sqrt_pos.mpr
    (mul_pos two_pos d.hC₄_pos)))
  have hquad :
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 =
        ρ ^ 2 / 2 := by
    have hunion : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        Finset.Icc (-(N : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hneg0 : ∑ k ∈ Finset.Icc (-(N : ℤ)) 0, Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [modeCoeff_eq_zero_of_fst_zero hfst (Finset.mem_Icc.mp hk).2]; simp
    rw [hneg0, zero_add]
    have hpos_eq :
        ∑ k ∈ Finset.Icc 1 (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 =
          (1 / 2) * ∑ k ∈ Finset.Icc 1 (N : ℤ), galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hne : k ≠ 0 := by omega
      have hkn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ k by omega)
      rw [galerkinWeight_of_ne_zero hne, abs_of_nonneg hkn]
      ring
    rw [hpos_eq, ← norm_sq_galerkinZ, hsnd]
    ring
  have hloop_sub : ∀ t : ℝ,
      galerkinLoop z₀ u t - z₀ =
        ∑ m : Fin N, fourierExp ((m.val : ℤ) + 1) t • modeCoeff n N ((m.val : ℤ) + 1) u := by
    intro t
    rw [galerkinLoop_def, add_sub_cancel_left]
    have hunion : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        Finset.Icc (-(N : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hneg0 : ∑ k ∈ Finset.Icc (-(N : ℤ)) 0, fourierExp k t • modeCoeff n N k u = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [modeCoeff_eq_zero_of_fst_zero hfst (Finset.mem_Icc.mp hk).2]; simp
    rw [hneg0, zero_add]
    symm
    refine Finset.sum_bij (fun (m : Fin N) _ ↦ (m.val : ℤ) + 1) ?_ ?_ ?_ ?_
    · intro m _; simp only [Finset.mem_Icc]; omega
    · intro m₁ _ m₂ _ h; ext; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro _ _; rfl
  have hint_ub : ∫ t in (0 : ℝ)..1, d.Hbar (galerkinLoop z₀ u t) ≤ ρ ^ 2 / 4 := by
    have h1 : ∫ t in (0 : ℝ)..1, d.Hbar (galerkinLoop z₀ u t) ≤
        ∫ t in (0 : ℝ)..1, d.C₄ * ‖galerkinLoop z₀ u t - z₀‖ ^ 4 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((d.hHbar_contDiff.continuous.comp (continuous_galerkinLoop z₀ u)).intervalIntegrable 0 1)
        ((continuous_const.mul ((continuous_norm.comp
          ((continuous_galerkinLoop z₀ u).sub continuous_const)).pow 4)).intervalIntegrable 0 1)
        fun t _ ↦ d.hHbar_quartic_upper _
    have h2 : ∫ t in (0 : ℝ)..1, d.C₄ * ‖galerkinLoop z₀ u t - z₀‖ ^ 4 =
        d.C₄ * ∫ t in (0 : ℝ)..1,
          ‖∑ m : Fin N, fourierExp ((m.val : ℤ) + 1) t • modeCoeff n N ((m.val : ℤ) +
              1) u‖ ^ 4 := by
      simp_rw [hloop_sub]
      exact intervalIntegral.integral_const_mul _ _
    have h3 : ∑ m : Fin N, ((m.val : ℝ) + 1) * ‖modeCoeff n N ((m.val : ℤ) + 1) u‖ ^ 2 =
        ρ ^ 2 / (2 * Real.pi) := by
      have hz := norm_sq_galerkinZ_fin u
      rw [hsnd] at hz
      have hfactor :
          ∑ m : Fin N, 2 * Real.pi * ((m.val : ℝ) + 1) * ‖modeCoeff n N ((m.val : ℤ) + 1) u‖ ^ 2 =
            (2 * Real.pi) * ∑ m : Fin N,
              ((m.val : ℝ) + 1) * ‖modeCoeff n N ((m.val : ℤ) + 1) u‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hfactor] at hz
      rw [eq_div_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      linarith
    have h4 : ∫ t in (0 : ℝ)..1, d.Hbar (galerkinLoop z₀ u t) ≤
        d.C₄ * (2 * (ρ ^ 2 / (2 * Real.pi)) ^ 2) := by
      calc
        ∫ t in (0 : ℝ)..1, d.Hbar (galerkinLoop z₀ u t)
          ≤ d.C₄ * ∫ t in (0 : ℝ)..1,
              ‖∑ m : Fin N, fourierExp ((m.val : ℤ) + 1) t •
                modeCoeff n N ((m.val : ℤ) + 1) u‖ ^ 4 := by linarith
        _ ≤ d.C₄ * (2 * (∑ m : Fin N,
              ((m.val : ℝ) + 1) * ‖modeCoeff n N ((m.val : ℤ) + 1) u‖ ^ 2) ^ 2) := by
            gcongr
            · exact d.hC₄_pos.le
            · exact hHalf_l4_bound (fun m ↦ modeCoeff n N ((m.val : ℤ) + 1) u)
        _ = d.C₄ * (2 * (ρ ^ 2 / (2 * Real.pi)) ^ 2) := by rw [h3]
    have hC₄_pos : 0 < d.C₄ := d.hC₄_pos
    have hρ_le : ρ ≤ Real.pi / Real.sqrt (2 * d.C₄) := min_le_right _ _
    have hρ_sq : ρ ^ 2 ≤ Real.pi ^ 2 / (2 * d.C₄) := by
      have hsq := pow_le_pow_left₀ hρ_pos.le hρ_le 2
      rwa [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * d.C₄)] at hsq
    have hcoeff : d.C₄ * ρ ^ 2 / (2 * Real.pi ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmul : 2 * d.C₄ * ρ ^ 2 ≤ Real.pi ^ 2 := by
        rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d.C₄), mul_comm] at hρ_sq
      linarith
    have halg : d.C₄ * (2 * (ρ ^ 2 / (2 * Real.pi)) ^ 2) =
        (d.C₄ * ρ ^ 2 / (2 * Real.pi ^ 2)) * ρ ^ 2 := by
      field_simp [Real.pi_ne_zero]
    rw [halg] at h4
    have h5 : (d.C₄ * ρ ^ 2 / (2 * Real.pi ^ 2)) * ρ ^ 2 ≤ (1 / 4) * ρ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ρ)
    linarith
  rw [galerkinAction_def, hquad]
  linarith

private lemma galerkinAction_le_coercive {n N : ℕ} [NeZero n] (hN : 1 ≤ N)
    {r₁ M m : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (d : ModifiedCylinderHam n r₁ M m z₀ H) {u : GalerkinV n N} {s : ℝ}
    (hsnd : WithLp.snd u = s • linkingDir n N hN) :
    let μ : ℝ := min ((d.α - Real.pi) / (2 * Real.pi)) (min (d.ε / 2) (1 / 2))
    galerkinAction d.Hbar z₀ u ≤
      -μ * (‖WithLp.fst u‖ ^ 2 + s ^ 2) + (d.C₀ + d.ε * ‖z₀‖ ^ 2) := by
  intro μ
  have hε_pos : 0 < d.ε := by rw [d.hε_eq]; positivity
  have hε_le_α : d.ε ≤ d.α := by rw [d.hε_eq]; linarith [d.hα_lo, Real.pi_pos]
  have hquad_le :
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 =
        s ^ 2 / 2 - (1 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1),
          galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
    have hunion : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        Finset.Icc (-(N : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hpos_part :
        ∑ k ∈ Finset.Icc 1 (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 = s ^ 2 / 2 := by
      have h1mem : (1 : ℤ) ∈ Finset.Icc 1 (N : ℤ) := by simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (1 : ℤ)]
      · have h1 := (modeCoeff_linkingDir_one hN hsnd).2.2
        rw [h1, Int.cast_one]; field_simp [Real.pi_ne_zero]
      · intro k hk _
        have hk2 : 2 ≤ k := by simp only [Finset.mem_Icc] at hk; omega
        rw [modeCoeff_linkingDir_gt_one hN hsnd hk2]; simp
      · intro hnot; exact absurd h1mem hnot
    have hneg_part :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) 0, Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 =
          -(1 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1),
            galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) 0 := by simp only [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0mem]
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_add]
      have herase : (Finset.Icc (-(N : ℤ)) 0).erase 0 = Finset.Icc (-(N : ℤ)) (-1) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herase, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
      have hk_le : (k : ℝ) ≤ 0 := by
        exact_mod_cast (show k ≤ 0 by simp only [Finset.mem_Icc] at hk; omega)
      rw [galerkinWeight_of_ne_zero hkne, abs_of_nonpos hk_le]
      ring
    rw [hpos_part, hneg_part]
    ring
  have hint_lb :
      (d.α / (2 * Real.pi)) * s ^ 2 + (d.ε / 2) * ‖modeCoeff n N 0 u‖ ^ 2 -
          (d.C₀ + d.ε * ‖z₀‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..1, d.Hbar (galerkinLoop z₀ u t) := by
    have h1 : ∫ t in (0 : ℝ)..1,
          (d.α * firstSq (galerkinLoop z₀ u t) + d.ε * restSq (galerkinLoop z₀ u t) - d.C₀) ≤
        ∫ t in (0 : ℝ)..1, d.Hbar (galerkinLoop z₀ u t) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_
        ((d.hHbar_contDiff.continuous.comp (continuous_galerkinLoop z₀ u)).intervalIntegrable 0 1)
        fun t _ ↦ d.hHbar_quad_lower _
      exact ((continuous_const.mul (contDiff_firstSq.continuous.comp
          (continuous_galerkinLoop z₀ u))).add
        (continuous_const.mul (contDiff_restSq.continuous.comp
          (continuous_galerkinLoop z₀ u)))).sub continuous_const |>.intervalIntegrable 0 1
    have h2 :
        ∫ t in (0 : ℝ)..1,
            (d.α * firstSq (galerkinLoop z₀ u t) + d.ε * restSq (galerkinLoop z₀ u t) - d.C₀) =
          d.α * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), firstSq (totalCoeff z₀ u k) +
            d.ε * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), restSq (totalCoeff z₀ u k) - d.C₀ := by
      have hintF : IntervalIntegrable (fun t ↦ d.α * firstSq (galerkinLoop z₀ u t)) volume 0 1 :=
        (continuous_const.mul (contDiff_firstSq.continuous.comp
          (continuous_galerkinLoop z₀ u))).intervalIntegrable 0 1
      have hintR : IntervalIntegrable (fun t ↦ d.ε * restSq (galerkinLoop z₀ u t)) volume 0 1 :=
        (continuous_const.mul (contDiff_restSq.continuous.comp
          (continuous_galerkinLoop z₀ u))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (hintF.add hintR) intervalIntegrable_const,
        intervalIntegral.integral_add hintF hintR,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_firstSq_galerkinLoop, integral_restSq_galerkinLoop]
      simp
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
    have h1mem : (1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
    have hF_lb :
        firstSq (totalCoeff z₀ u 0) + firstSq (totalCoeff z₀ u 1) ≤
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), firstSq (totalCoeff z₀ u k) := by
      have hsub : ({0, 1} : Finset ℤ) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun k ↦
        firstSq (totalCoeff z₀ u k)) (fun _ _ _ ↦ firstSq_nonneg _)
      simpa [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] using hsum_pair
    have hR_lb :
        restSq (totalCoeff z₀ u 0) ≤
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), restSq (totalCoeff z₀ u k) :=
      Finset.single_le_sum (f := fun k ↦ restSq (totalCoeff z₀ u k))
        (fun _ _ ↦ restSq_nonneg _) h0mem
    have hmode1 : firstSq (totalCoeff z₀ u 1) = s ^ 2 / (2 * Real.pi) := by
      rw [totalCoeff_of_ne_zero z₀ u one_ne_zero]
      exact (modeCoeff_linkingDir_one hN hsnd).1
    have hmode0 : (d.ε / 2) * ‖modeCoeff n N 0 u‖ ^ 2 - d.ε * ‖z₀‖ ^ 2 ≤
        d.α * firstSq (totalCoeff z₀ u 0) + d.ε * restSq (totalCoeff z₀ u 0) := by
      have htri : ‖modeCoeff n N 0 u‖ ≤ ‖totalCoeff z₀ u 0‖ + ‖z₀‖ := by
        have hsub : modeCoeff n N 0 u = totalCoeff z₀ u 0 - z₀ := by
          rw [totalCoeff_zero]; abel
        rw [hsub]; exact norm_sub_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2' : ‖modeCoeff n N 0 u‖ ^ 2 ≤ 2 * ‖totalCoeff z₀ u 0‖ ^ 2 + 2 * ‖z₀‖ ^ 2 := by
        nlinarith [sq_nonneg (‖totalCoeff z₀ u 0‖ - ‖z₀‖)]
      have hnorm : d.ε * ‖totalCoeff z₀ u 0‖ ^ 2 ≤
          d.α * firstSq (totalCoeff z₀ u 0) + d.ε * restSq (totalCoeff z₀ u 0) := by
        rw [← firstSq_add_restSq (totalCoeff z₀ u 0)]
        nlinarith [firstSq_nonneg (totalCoeff z₀ u 0)]
      nlinarith
    have hα_pos : 0 < d.α := Real.pi_pos.trans d.hα_lo
    have hmul1 : d.α * (firstSq (totalCoeff z₀ u 0) + s ^ 2 / (2 * Real.pi)) ≤
        d.α * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), firstSq (totalCoeff z₀ u k) := by
      rw [← hmode1]; exact mul_le_mul_of_nonneg_left hF_lb hα_pos.le
    have hmul2 : d.ε * restSq (totalCoeff z₀ u 0) ≤
        d.ε * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), restSq (totalCoeff z₀ u k) :=
      mul_le_mul_of_nonneg_left hR_lb hε_pos.le
    have hrew : d.α * (s ^ 2 / (2 * Real.pi)) = (d.α / (2 * Real.pi)) * s ^ 2 := by ring
    linarith
  have hfst_split :
      ‖WithLp.fst u‖ ^ 2 = ‖modeCoeff n N 0 u‖ ^ 2 +
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1), galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
    rw [norm_sq_galerkinY]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) 0 := by simp only [Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ h0mem]
    have herase : (Finset.Icc (-(N : ℤ)) 0).erase 0 = Finset.Icc (-(N : ℤ)) (-1) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase, galerkinWeight_zero, one_mul]
  have hμ1 : μ ≤ (d.α - Real.pi) / (2 * Real.pi) := min_le_left _ _
  have hμ2 : μ ≤ d.ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hneg_nn : 0 ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1),
      galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (galerkinWeight_pos k).le (sq_nonneg _)
  have hs_coeff : s ^ 2 / 2 - (d.α / (2 * Real.pi)) * s ^ 2 =
      -((d.α - Real.pi) / (2 * Real.pi)) * s ^ 2 := by
    field_simp [Real.pi_ne_zero]; ring
  rw [galerkinAction_def, hquad_le]
  nlinarith [sq_nonneg s, sq_nonneg ‖modeCoeff n N 0 u‖]

private lemma galerkinAction_le_zero_on_bdry {n N : ℕ} [NeZero n] (hN : 1 ≤ N)
    {r₁ M m : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (d : ModifiedCylinderHam n r₁ M m z₀ H) :
    let ρ : ℝ := min 1 (Real.pi / Real.sqrt (2 * d.C₄))
    let μ : ℝ := min ((d.α - Real.pi) / (2 * Real.pi)) (min (d.ε / 2) (1 / 2))
    let τ : ℝ := max (ρ + 1) (Real.sqrt ((d.C₀ + d.ε * ‖z₀‖ ^ 2) / μ) + 1)
    ∀ u ∈ linkingSigmaBoundary (Y := GalerkinY n N) (linkingDir n N hN) τ,
      galerkinAction d.Hbar z₀ u ≤ 0 := by
  intro ρ μ τ u hu
  rw [mem_linkingSigmaBoundary_iff, mem_linkingSigma_iff] at hu
  rcases hu with ⟨⟨_, s, hs0, _, hsnd⟩, hbdry⟩
  have hε_pos : 0 < d.ε := by rw [d.hε_eq]; positivity
  have hμ_pos : 0 < μ := lt_min (div_pos (by linarith [d.hα_lo]) (by positivity))
    (lt_min (by positivity) (by norm_num))
  have hτ_mul : d.C₀ + d.ε * ‖z₀‖ ^ 2 ≤ μ * τ ^ 2 := by
    have hle : Real.sqrt ((d.C₀ + d.ε * ‖z₀‖ ^ 2) / μ) ≤ τ :=
      le_trans (by linarith) (le_max_right _ _)
    have hnn : 0 ≤ (d.C₀ + d.ε * ‖z₀‖ ^ 2) / μ := by
      have := d.hC₀_nonneg; positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt hnn, div_le_iff₀ hμ_pos] at hsq
    linarith
  rcases hbdry with hfst_eq | hsnd0 | hsnd_τ
  · have hcoerc := galerkinAction_le_coercive hN d hsnd
    have hτ_le : τ ^ 2 ≤ ‖WithLp.fst u‖ ^ 2 + s ^ 2 := by
      rw [hfst_eq]; linarith [sq_nonneg s]
    nlinarith
  · have hquad_le :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      by_cases hk : 1 ≤ k
      · rw [modeCoeff_eq_zero_of_snd_zero hsnd0 hk]; simp
      · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
        have hpk : Real.pi * (k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hkR
        nlinarith [sq_nonneg ‖modeCoeff n N k u‖]
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, d.Hbar (galerkinLoop z₀ u t) :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ d.hHbar_nonneg _
    rw [galerkinAction_def]
    linarith
  · have hs_eq : s = τ := by
      have hnorm : ‖s • linkingDir n N hN‖ = ‖τ • linkingDir n N hN‖ := by rw [← hsnd, hsnd_τ]
      rw [norm_smul, norm_smul, norm_linkingDir hN, mul_one, mul_one] at hnorm
      have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos Real.pi_pos (Real.sqrt_pos.mpr
        (mul_pos two_pos d.hC₄_pos)))
      have hτ_pos : 0 < τ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      rw [Real.norm_of_nonneg hs0, Real.norm_of_nonneg hτ_pos.le] at hnorm
      exact hnorm
    have hcoerc := galerkinAction_le_coercive hN d hsnd
    have hτ_le : τ ^ 2 ≤ ‖WithLp.fst u‖ ^ 2 + s ^ 2 := by
      rw [hs_eq]; linarith [sq_nonneg ‖WithLp.fst u‖]
    nlinarith

end LinkingBounds

/-- Uniform Galerkin critical point existence for a modified cylinder Hamiltonian:. -/
theorem exists_galerkin_critPt_cylinder {n : ℕ} [NeZero n]
    {r₁ M m : ℝ} {z₀ : EuclideanSpace ℂ (Fin n)} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (d : ModifiedCylinderHam n r₁ M m z₀ H) :
    ∃ γ C₁ : ℝ, 0 < γ ∧ 0 ≤ C₁ ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∃ u : GalerkinV n N,
          galerkinGrad d.Hbar z₀ u = 0 ∧
          γ ≤ galerkinAction d.Hbar z₀ u ∧
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (1 + |(k : ℝ)|) ^ 2 * ‖totalCoeff z₀ u k‖ ^ 2 ≤ C₁ ^ 2 := by
  let ρ : ℝ := min 1 (Real.pi / Real.sqrt (2 * d.C₄))
  let γ : ℝ := ρ ^ 2 / 4
  let μ : ℝ := min ((d.α - Real.pi) / (2 * Real.pi)) (min (d.ε / 2) (1 / 2))
  let τ : ℝ := max (ρ + 1) (Real.sqrt ((d.C₀ + d.ε * ‖z₀‖ ^ 2) / μ) + 1)
  let C₁ : ℝ := d.K₀ / nonResConst d.α
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos Real.pi_pos (Real.sqrt_pos.mpr
    (mul_pos two_pos d.hC₄_pos)))
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hρτ : ρ < τ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hC₁_nn : 0 ≤ C₁ := div_nonneg d.hK₀_nonneg (nonResConst_pos d.hα_lo d.hα_hi).le
  refine ⟨γ, C₁, hγ_pos, hC₁_nn, fun N hN ↦ ?_⟩
  obtain ⟨hg_diff, L_N, hL_N, hg_bound⟩ :=
    differentiable_galerkinGrad_and_bound (N := N) d.hL_nonneg d.hHbar_contDiff
      d.hfderiv_grad_le z₀
  obtain ⟨u, hgrad, hact⟩ := exists_critPt_linkingMinimax
    (Y := GalerkinY n N) (Z := GalerkinZ n N)
    (e := linkingDir n N hN) (ρ := ρ) (τ := τ) (γ := γ) (L := L_N)
    (F := galerkinAction d.Hbar z₀) (gF := galerkinGrad d.Hbar z₀)
    (norm_linkingDir hN) hρ_pos hρτ hγ_pos hL_N
    (hasFDerivAt_galerkinAction d.hHbar_contDiff z₀)
    hg_diff hg_bound
    (galerkinAction_ge_on_gamma d)
    (galerkinAction_le_zero_on_bdry hN d)
    (fun _ _ seq _ hgrad_lim ↦ palais_smale_bounded d seq hgrad_lim)
  exact ⟨u, hgrad, hact, h1_bound_of_critPt d hgrad⟩

end TauCeti
