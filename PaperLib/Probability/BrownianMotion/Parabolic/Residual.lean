module

public import PaperLib.Probability.BrownianMotion.Parabolic.Gaussian

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Residual Independence and Exact Error Variance for Parabolic Brownian Approximations

This module establishes the independence of the full parabolic approximation residual process
`u ↦ B u - piecewiseParabolic B T N u` from the finite family of normalized cell coefficients
`(parabolicStdInc B T N i, parabolicStdTilt B T N i)` (`i : Fin N`), together with the exact
pointwise variance formula and uniform upper bound:

1. **Residual covariance and process independence**:
   `IsBrownianReal.covariance_residual_parabolicStdCoeffs` and
   `IsBrownianReal.indepFun_residual_parabolicStdCoeffs`.
2. **Exact residual variance and tight bounds**:
   `IsBrownianReal.variance_residual_piecewiseParabolic`
   (`Var[B u - piecewiseParabolic B T N u; P]` equal to
   `(u - t_i)(t_{i+1} - u)(h^2 - 3(u - t_i)(t_{i+1} - u)) / h^3`),
   `IsBrownianReal.variance_residual_piecewiseParabolic_le` (`≤ (T / N) / 12`), and
   `IsBrownianReal.variance_residual_piecewiseParabolic_midpoint` (`= (T / N) / 16` at cell
   midpoints).

## Main declarations

* `ProbabilityTheory.IsBrownianReal.covariance_residual_parabolicStdCoeffs`
* `ProbabilityTheory.IsBrownianReal.indepFun_residual_parabolicStdCoeffs`
* `ProbabilityTheory.IsBrownianReal.variance_residual_piecewiseParabolic`
* `ProbabilityTheory.IsBrownianReal.variance_residual_piecewiseParabolic_le`
* `ProbabilityTheory.IsBrownianReal.variance_residual_piecewiseParabolic_midpoint`

## References

* Josselin Garnier, Laurent Mertz, *A control variate method based on polynomial approximation
  of Brownian path*, arXiv:2511.08021 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section ResidualIndependence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Zero covariance between the parabolic residual `B u - piecewiseParabolic B T N u` and every
normalized coefficient `parabolicStdInc B T N i` and `parabolicStdTilt B T N i`. -/
theorem IsBrownianReal.covariance_residual_parabolicStdCoeffs (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (u : ℝ≥0) (i : Fin N) (b : Bool) :
    cov[fun ω ↦ B u ω - piecewiseParabolic B T N u ω,
      if b then parabolicStdInc B T N i else parabolicStdTilt B T N i; P] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have hsqrt : Real.sqrt ((T : ℝ) / N) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hsq : Real.sqrt ((T : ℝ) / N) ^ 2 = (T : ℝ) / N := Real.sq_sqrt hh.le
  let t : ℕ → ℝ≥0 := parabolicGridPt T N
  have hm (s : ℝ≥0) : MemLp (B s) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval s).memLp (memLp_id_gaussianReal 2)
  have hm_T (s₁ s₂ : ℝ≥0) : MemLp (parabolicTilt B s₁ s₂) 2 P :=
    hB.memLp_parabolicTilt s₁ s₂ (by simp)
  have hGp_F : IsGaussianProcess (fun p : Fin N × Bool ↦
      if p.2 then parabolicStdInc B T N p.1 else parabolicStdTilt B T N p.1) P :=
    isGaussianProcess_parabolicStdCoeffs hB T N
  have hm_Y : MemLp (if b then parabolicStdInc B T N i else parabolicStdTilt B T N i) 2 P :=
    (hGp_F.hasGaussianLaw_eval (i, b)).memLp_two
  rcases le_or_gt T u with hTu | huT
  · have hres_eq : (fun ω ↦ B u ω - piecewiseParabolic B T N u ω) =
        fun ω ↦ B u ω - B T ω := by
      ext ω
      rw [piecewiseParabolic_of_ge B hT hN hTu ω]
    rw [hres_eq]
    have hi_le : t i ≤ t (i + 1) := parabolicGridPt_mono T N (Nat.le_succ i)
    have hi1_T : t (i + 1) ≤ T := by
      simpa only [t, parabolicGridPt_self T hN.ne'] using
        parabolicGridPt_mono T N (Nat.succ_le_of_lt i.isLt)
    have hT_u : T ≤ u := hTu
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, parabolicStdTilt_def]
      rw [covariance_fun_div_right, covariance_const_mul_right,
        hB.covariance_sub_parabolicTilt_of_le_ge hi_le hi1_T hT_u]
      simp
    · simp only [↓reduceIte, parabolicStdInc_def]
      rw [covariance_fun_div_right, covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _),
        hB.toIsPreBrownianReal.covariance_eval, hB.toIsPreBrownianReal.covariance_eval,
        hB.toIsPreBrownianReal.covariance_eval, hB.toIsPreBrownianReal.covariance_eval,
        NNReal.coe_min, NNReal.coe_min, NNReal.coe_min, NNReal.coe_min]
      have h1 : t (i + 1) ≤ u := hi1_T.trans hT_u
      have h2 : t i ≤ T := hi_le.trans hi1_T
      have h3 : t i ≤ u := h2.trans hT_u
      simp only [t, min_eq_right (NNReal.coe_le_coe.mpr h1),
        min_eq_right (NNReal.coe_le_coe.mpr h3),
        min_eq_right (NNReal.coe_le_coe.mpr hi1_T), min_eq_right (NNReal.coe_le_coe.mpr h2)]
      ring
  · set k : ℕ := parabolicCellIdx T N u
    have hk : k < N := parabolicCellIdx_lt T hN u
    obtain ⟨hk_lo, hk_hi⟩ := mem_Icc_parabolicCellIdx hT hN huT
    have hstep_k : (t (k + 1) : ℝ) - (t k : ℝ) = (T : ℝ) / N :=
      coe_parabolicGridPt_sub T hN.ne' k
    have hres_eq : (fun ω ↦ B u ω - piecewiseParabolic B T N u ω) =
        fun ω ↦ (B u ω - B (t k) ω) -
          ((u : ℝ) - t k) / ((t (k + 1) : ℝ) - t k) * (B (t (k + 1)) ω - B (t k) ω) -
          6 * ((u : ℝ) - t k) * ((t (k + 1) : ℝ) - u) / ((t (k + 1) : ℝ) - t k) ^ 2 *
            parabolicTilt B (t k) (t (k + 1)) ω := by
      ext ω
      rw [piecewiseParabolic_of_mem_Icc B hT hk hk_lo hk_hi ω, parabolicApprox_apply,
        parabolicInterp_apply]
      ring
    rw [hres_eq]
    have hm1 : MemLp (fun ω ↦ B u ω - B (t k) ω) 2 P := (hm u).sub (hm (t k))
    have hm2 : MemLp (fun ω ↦ ((u : ℝ) - t k) / ((t (k + 1) : ℝ) - t k) *
        (B (t (k + 1)) ω - B (t k) ω)) 2 P := ((hm (t (k + 1))).sub (hm (t k))).const_mul _
    have hm12 : MemLp (fun ω ↦ B u ω - B (t k) ω -
        ((u : ℝ) - t k) / ((t (k + 1) : ℝ) - t k) * (B (t (k + 1)) ω - B (t k) ω)) 2 P :=
      hm1.sub hm2
    have hm3 : MemLp (fun ω ↦ 6 * ((u : ℝ) - t k) * ((t (k + 1) : ℝ) - u) /
        ((t (k + 1) : ℝ) - t k) ^ 2 * parabolicTilt B (t k) (t (k + 1)) ω) 2 P :=
      (hm_T (t k) (t (k + 1))).const_mul _
    rw [covariance_fun_sub_left hm12 hm3 hm_Y, covariance_fun_sub_left hm1 hm2 hm_Y,
      covariance_const_mul_left, covariance_const_mul_left]
    have hc1 : cov[fun ω ↦ B u ω - B (t k) ω,
        if b then parabolicStdInc B T N i else parabolicStdTilt B T N i; P] =
      if (k : ℕ) = i then
        if b then ((u : ℝ) - t k) / Real.sqrt ((T : ℝ) / N)
        else Real.sqrt 12 * ((u : ℝ) - t k) * ((t (k + 1) : ℝ) - u) /
          (2 * ((T : ℝ) / N) * Real.sqrt ((T : ℝ) / N))
      else 0 := by
      have hi_le : t i ≤ t (i + 1) := parabolicGridPt_mono T N (Nat.le_succ i)
      rcases lt_trichotomy k i with hki | hki_eq | hik
      · have hki' : (k : ℕ) ≠ i := hki.ne
        simp only [hki', ↓reduceIte]
        have hk1_i : t (k + 1) ≤ t i := parabolicGridPt_mono T N hki
        have hu_i : u ≤ t i := hk_hi.trans hk1_i
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, parabolicStdTilt_def]
          rw [covariance_fun_div_right, covariance_const_mul_right,
            hB.covariance_sub_parabolicTilt_of_le_le hk_lo (hk_hi.trans hk1_i) hi_le]
          simp
        · simp only [↓reduceIte, parabolicStdInc_def]
          rw [covariance_fun_div_right, covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _),
            hB.toIsPreBrownianReal.covariance_eval, hB.toIsPreBrownianReal.covariance_eval,
            hB.toIsPreBrownianReal.covariance_eval, hB.toIsPreBrownianReal.covariance_eval,
            NNReal.coe_min, NNReal.coe_min, NNReal.coe_min, NNReal.coe_min]
          have h1 : u ≤ t (i + 1) := hu_i.trans hi_le
          have h2 : t k ≤ t i := hk_lo.trans hu_i
          have h3 : t k ≤ t (i + 1) := hk_lo.trans h1
          simp only [t, min_eq_left (NNReal.coe_le_coe.mpr h1),
            min_eq_left (NNReal.coe_le_coe.mpr hu_i),
            min_eq_left (NNReal.coe_le_coe.mpr h3), min_eq_left (NNReal.coe_le_coe.mpr h2)]
          ring
      · simp only [hki_eq, ↓reduceIte]
        have hi_eq : k = (i : ℕ) := hki_eq
        dsimp only [t] at *
        have hk_lo' : parabolicGridPt T N ↑i ≤ u := by
          simpa only [k, hki_eq] using hk_lo
        have hk_hi' : u ≤ parabolicGridPt T N (↑i + 1) := by
          simpa only [k, hki_eq] using hk_hi
        simp only [hi_eq] at hstep_k ⊢
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, parabolicStdTilt_def]
          rw [covariance_fun_div_right, covariance_const_mul_right,
            hB.covariance_sub_parabolicTilt_of_mem_Icc hk_lo' hk_hi', hstep_k]
          ring
        · simp only [↓reduceIte, parabolicStdInc_def]
          rw [covariance_fun_div_right,
            hB.toIsPreBrownianReal.covariance_sub_left_of_le hk_lo' hk_hi']
      · have hki' : k ≠ (i : ℕ) := hik.ne'
        simp only [hki', ↓reduceIte]
        have hi1_k : t (i + 1) ≤ t k := parabolicGridPt_mono T N hik
        have hi1_u : t (i + 1) ≤ u := hi1_k.trans hk_lo
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, parabolicStdTilt_def]
          rw [covariance_fun_div_right, covariance_const_mul_right,
            hB.covariance_sub_parabolicTilt_of_le_ge hi_le hi1_k hk_lo]
          simp
        · simp only [↓reduceIte, parabolicStdInc_def]
          rw [covariance_fun_div_right, covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _),
            hB.toIsPreBrownianReal.covariance_eval, hB.toIsPreBrownianReal.covariance_eval,
            hB.toIsPreBrownianReal.covariance_eval, hB.toIsPreBrownianReal.covariance_eval,
            NNReal.coe_min, NNReal.coe_min, NNReal.coe_min, NNReal.coe_min]
          have h1 : t (i + 1) ≤ t k := hi1_k
          have h2 : t i ≤ u := hi_le.trans hi1_u
          have h3 : t i ≤ t k := hi_le.trans h1
          simp only [t, min_eq_right (NNReal.coe_le_coe.mpr hi1_u),
            min_eq_right (NNReal.coe_le_coe.mpr h2),
            min_eq_right (NNReal.coe_le_coe.mpr h1), min_eq_right (NNReal.coe_le_coe.mpr h3)]
          ring
    have hc2 : cov[fun ω ↦ B (t (k + 1)) ω - B (t k) ω,
        if b then parabolicStdInc B T N i else parabolicStdTilt B T N i; P] =
      if (k : ℕ) = i ∧ b = true then Real.sqrt ((T : ℝ) / N) else 0 := by
      have hsub_eq : (fun ω ↦ B (t (k + 1)) ω - B (t k) ω) =
          fun ω ↦ Real.sqrt ((T : ℝ) / N) * parabolicStdInc B T N k ω := by
        ext ω
        simp only [parabolicStdInc_def, t]
        exact (mul_div_cancel₀ _ hsqrt).symm
      rw [hsub_eq, covariance_const_mul_left]
      have hcov_ki := covariance_parabolicStdCoeffs hB hT hN (⟨k, hk⟩, true) (i, b)
      have hcov_ki' : cov[parabolicStdInc B T N k,
          if b then parabolicStdInc B T N i else parabolicStdTilt B T N i; P] =
          if (k : ℕ) = i ∧ b = true then 1 else 0 := by
        simpa [Fin.ext_iff, Bool.true_eq] using hcov_ki
      rw [hcov_ki']
      split_ifs <;> ring
    have hc3 : cov[parabolicTilt B (t k) (t (k + 1)),
        if b then parabolicStdInc B T N i else parabolicStdTilt B T N i; P] =
      if (k : ℕ) = i ∧ b = false then
        Real.sqrt ((T : ℝ) / N) / Real.sqrt 12 else 0 := by
      have htilt_eq : parabolicTilt B (t k) (t (k + 1)) =
          fun ω ↦ (Real.sqrt ((T : ℝ) / N) / Real.sqrt 12) * parabolicStdTilt B T N k ω := by
        ext ω
        simp only [parabolicStdTilt_def, t]
        field_simp [hsqrt, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 12)).ne']
      rw [htilt_eq, covariance_const_mul_left]
      have hcov_ki := covariance_parabolicStdCoeffs hB hT hN (⟨k, hk⟩, false) (i, b)
      have hcov_ki'' : cov[parabolicStdTilt B T N k,
          if b then parabolicStdInc B T N i else parabolicStdTilt B T N i; P] =
          if (k : ℕ) = i ∧ b = false then 1 else 0 := by
        simpa [Fin.ext_iff, Bool.false_eq] using hcov_ki
      rw [hcov_ki'']
      split_ifs <;> ring
    rw [hc1, hc2, hc3, hstep_k]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
    by_cases hki : (k : ℕ) = i
    · cases b <;>
        simp only [hki, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true]
      · have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
        field_simp [hsqrt, hh.ne', hN_ne, hT_ne,
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 12)).ne']
        rw [hsq]
        field_simp [hN_ne]
        ring_nf
        rw [h12]
        ring
      · field_simp [hsqrt, hh.ne', hN_ne, hT_ne]
        rw [hsq]
        field_simp [hN_ne]
        ring
    · simp [hki]

/-- **Residual independence**: for `0 < T` and `0 < N`, the entire residual process
`u ↦ B u - piecewiseParabolic B T N u` (`u : ℝ≥0`) is independent (`IndepFun`) of the finite
collection of normalized cell increments and parabolic tilts
`(parabolicStdInc B T N i, parabolicStdTilt B T N i)` (`(i, b) : Fin N × Bool`). -/
theorem IsBrownianReal.indepFun_residual_parabolicStdCoeffs (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    IndepFun
      (fun ω (u : ℝ≥0) ↦ B u ω - piecewiseParabolic B T N u ω)
      (fun ω (p : Fin N × Bool) ↦
        if p.2 then parabolicStdInc B T N p.1 ω else parabolicStdTilt B T N p.1 ω) P := by
  let X : ℝ≥0 → Ω → ℝ := fun u ω ↦ B u ω - piecewiseParabolic B T N u ω
  let Y : (Fin N × Bool) → Ω → ℝ := fun p ω ↦
    if p.2 then parabolicStdInc B T N p.1 ω else parabolicStdTilt B T N p.1 ω
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    refine hB.isGaussianProcess_sum_elim_parabolicTilt.of_isGaussianProcess fun q ↦ ?_
    rcases q with u | ⟨i, b⟩
    · rcases le_or_gt T u with hTu | huT
      · have hge (ω : Ω) : X u ω = B u ω - B T ω := by
          dsimp only [X]
          rw [piecewiseParabolic_of_ge B hT hN hTu ω]
        let J : Finset (ℝ≥0 ⊕ (ℝ≥0 ⊕ (ℝ≥0 × ℝ≥0))) := {Sum.inl u, Sum.inl T}
        let K : (J → ℝ) →L[ℝ] ℝ :=
          { toFun x := x ⟨Sum.inl u, by simp [J]⟩ - x ⟨Sum.inl T, by simp [J]⟩
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }
        refine ⟨J, K, fun ω ↦ ?_⟩
        dsimp only [Sum.elim_inl]
        rw [hge ω]
        simp [K]
      · set k : ℕ := parabolicCellIdx T N u
        have hk : k < N := parabolicCellIdx_lt T hN u
        obtain ⟨hk_lo, hk_hi⟩ := mem_Icc_parabolicCellIdx hT hN huT
        let t₀ := parabolicGridPt T N k
        let t₁ := parabolicGridPt T N (k + 1)
        let α : ℝ := ((u : ℝ) - t₀) / ((t₁ : ℝ) - t₀)
        let β : ℝ := 6 * ((u : ℝ) - t₀) * ((t₁ : ℝ) - u) / ((t₁ : ℝ) - t₀) ^ 2
        have hcell (ω : Ω) : X u ω =
            B u ω - (B t₀ ω + α * (B t₁ ω - B t₀ ω) + β * parabolicTilt B t₀ t₁ ω) := by
          dsimp only [X]
          rw [piecewiseParabolic_of_mem_Icc B hT hk hk_lo hk_hi ω, parabolicApprox_apply,
            parabolicInterp_apply]
        classical
        let J : Finset (ℝ≥0 ⊕ (ℝ≥0 ⊕ (ℝ≥0 × ℝ≥0))) :=
          {Sum.inl u, Sum.inl t₀, Sum.inl t₁, Sum.inr (.inr (t₀, t₁))}
        let K : (J → ℝ) →L[ℝ] ℝ :=
          { toFun x := x ⟨Sum.inl u, by simp [J]⟩ -
              (x ⟨Sum.inl t₀, by simp [J]⟩ + α * (x ⟨Sum.inl t₁, by simp [J]⟩ -
                x ⟨Sum.inl t₀, by simp [J]⟩) +
                β * x ⟨Sum.inr (.inr (t₀, t₁)), by simp [J]⟩)
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }
        refine ⟨J, K, fun ω ↦ ?_⟩
        dsimp only [Sum.elim_inl]
        rw [hcell ω]
        simp [K]
    · let t₀ := parabolicGridPt T N i
      let t₁ := parabolicGridPt T N (i + 1)
      by_cases hb : b
      · classical
        let J : Finset (ℝ≥0 ⊕ (ℝ≥0 ⊕ (ℝ≥0 × ℝ≥0))) := {Sum.inl t₀, Sum.inl t₁}
        let K : (J → ℝ) →L[ℝ] ℝ :=
          { toFun x := (x ⟨Sum.inl t₁, by simp [J]⟩ - x ⟨Sum.inl t₀, by simp [J]⟩) /
              Real.sqrt ((T : ℝ) / N)
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }
        refine ⟨J, K, fun ω ↦ ?_⟩
        simp [K, Y, hb, parabolicStdInc_def, t₀, t₁]
      · let J : Finset (ℝ≥0 ⊕ (ℝ≥0 ⊕ (ℝ≥0 × ℝ≥0))) := {Sum.inr (.inr (t₀, t₁))}
        let K : (J → ℝ) →L[ℝ] ℝ :=
          { toFun x := Real.sqrt 12 * x ⟨Sum.inr (.inr (t₀, t₁)), by simp [J]⟩ /
              Real.sqrt ((T : ℝ) / N)
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }
        refine ⟨J, K, fun ω ↦ ?_⟩
        simp [K, Y, hb, parabolicStdTilt_def, t₀, t₁]
  refine hXY.indepFun_of_covariance_eq_zero
    (fun u ↦ (hXY.hasGaussianLaw_eval (.inl u)).aemeasurable)
    (fun p ↦ (hXY.hasGaussianLaw_eval (.inr p)).aemeasurable) fun u ⟨i, b⟩ ↦ ?_
  cases b
  · simpa only [X, Y, Bool.false_eq_true, ↓reduceIte] using
      hB.covariance_residual_parabolicStdCoeffs hT hN u i false
  · simpa only [X, Y, ↓reduceIte] using
      hB.covariance_residual_parabolicStdCoeffs hT hN u i true

/-- Exact pointwise variance of the parabolic approximation residual
`B u - piecewiseParabolic B T N u` on any cell `u ∈ [i * h, (i + 1) * h]` (`i < N`,
`h = T / N`):
`Var[B u - piecewiseParabolic B T N u; P] =`
`(u - t_i)(t_{i+1} - u)(h^2 - 3(u - t_i)(t_{i+1} - u)) / h^3`. -/
theorem IsBrownianReal.variance_residual_piecewiseParabolic (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N i : ℕ} (hi : i < N) {u : ℝ≥0}
    (hlo : parabolicGridPt T N i ≤ u) (hhi : u ≤ parabolicGridPt T N (i + 1)) :
    Var[fun ω ↦ B u ω - piecewiseParabolic B T N u ω; P] =
      ((u : ℝ) - parabolicGridPt T N i) * ((parabolicGridPt T N (i + 1) : ℝ) - u) *
        (((T : ℝ) / N) ^ 2 -
          3 * ((u : ℝ) - parabolicGridPt T N i) * ((parabolicGridPt T N (i + 1) : ℝ) - u)) /
        ((T : ℝ) / N) ^ 3 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have hsqrt : Real.sqrt ((T : ℝ) / N) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hsq : Real.sqrt ((T : ℝ) / N) ^ 2 = (T : ℝ) / N := Real.sq_sqrt hh.le
  let h : ℝ := (T : ℝ) / N
  let t₀ : ℝ≥0 := parabolicGridPt T N i
  let t₁ : ℝ≥0 := parabolicGridPt T N (i + 1)
  let d : ℝ := (u : ℝ) - t₀
  let e : ℝ := (t₁ : ℝ) - u
  have hde : d + e = h := by
    dsimp only [d, e, t₀, t₁, h]
    linarith [coe_parabolicGridPt_sub T hN.ne' i]
  have hu_eq : (u : ℝ) = (i : ℝ) * h + d := by
    dsimp only [d, t₀, h]
    simp [coe_parabolicGridPt, mul_div_assoc]
  let g : ℕ → Ω → ℝ := parabolicStdInc B T N
  let g' : ℕ → Ω → ℝ := parabolicStdTilt B T N
  let P_lin : Ω → ℝ := fun ω ↦
    Real.sqrt h * (∑ j ∈ Finset.range i, g j ω) +
      (d / Real.sqrt h) * g i ω +
      (Real.sqrt 3 * d * e / h ^ (3 / 2 : ℝ)) * g' i ω
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    have hm0 : MemLp (B 0) 2 P :=
      (hB.toIsPreBrownianReal.hasLaw_eval 0).memLp (memLp_id_gaussianReal 2)
    have hv0 : Var[B 0; P] = 0 := by
      rw [← covariance_self hm0.aemeasurable, hB.toIsPreBrownianReal.covariance_eval, min_self,
        NNReal.coe_zero]
    filter_upwards [ae_eq_integral_of_variance_eq_zero hm0 hv0] with ω hω
    simpa [hB.toIsPreBrownianReal.integral_eval 0] using hω
  have hPN_ae : (fun ω ↦ piecewiseParabolic B T N u ω) =ᵐ[P] P_lin := by
    have hpt := piecewiseParabolicOfCoeffs_of_mem_Icc hT hi (B 0) g g' hlo hhi
    filter_upwards [hB0_ae] with ω h0
    rw [piecewiseParabolic_def]
    dsimp only [P_lin]
    rw [hpt ω, h0]
    simp only [zero_add, coe_parabolicGridPt, mul_div_assoc, d, e, t₀, t₁, h]
  have hres_ae : (fun ω ↦ B u ω - piecewiseParabolic B T N u ω) =ᵐ[P]
      (fun ω ↦ B u ω - P_lin ω) := by
    filter_upwards [hPN_ae] with ω hω
    simp [hω]
  rw [variance_congr hres_ae]
  have hm_B : MemLp (B u) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  have hm_F (p : Fin N × Bool) : MemLp (if p.2 then g p.1 else g' p.1) 2 P :=
    ((isGaussianProcess_parabolicStdCoeffs hB T N).hasGaussianLaw_eval p).memLp_two
  have hm_g (j : ℕ) (hj : j < N) : MemLp (g j) 2 P := by
    simpa using hm_F (⟨j, hj⟩, true)
  have hm_g' (j : ℕ) (hj : j < N) : MemLp (g' j) 2 P := by
    simpa using hm_F (⟨j, hj⟩, false)
  have hm_sum0 : MemLp (fun ω ↦ ∑ j ∈ Finset.range i, g j ω) 2 P := by
    simpa only [← Finset.sum_apply] using
      memLp_finsetSum' (Finset.range i) fun j hj ↦ hm_g j (lt_trans (Finset.mem_range.mp hj) hi)
  have hm_sum : MemLp (fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω)) 2 P :=
    hm_sum0.const_mul _
  have hm_P : MemLp P_lin 2 P :=
    (hm_sum.add ((hm_g i hi).const_mul _)).add ((hm_g' i hi).const_mul _)
  have hm_res : MemLp (fun ω ↦ B u ω - P_lin ω) 2 P := hm_B.sub hm_P
  have hcov_ortho (j : ℕ) (hj : j < N) (b : Bool) :
      cov[fun ω ↦ B u ω - P_lin ω, if b then g j else g' j; P] = 0 := by
    have h1 := hB.covariance_residual_parabolicStdCoeffs hT hN u ⟨j, hj⟩ b
    refine (TauCeti.covariance_congr_ae hres_ae.symm EventuallyEq.rfl).trans h1
  have hcov_sum : cov[fun ω ↦ B u ω - P_lin ω,
      fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω); P] = 0 := by
    rw [covariance_const_mul_right,
      covariance_fun_sum_right' (fun j hj ↦ hm_g j (lt_trans (Finset.mem_range.mp hj) hi))
        hm_res,
      Finset.sum_eq_zero fun j hj ↦ ?_, mul_zero]
    exact hcov_ortho j (lt_trans (Finset.mem_range.mp hj) hi) true
  have hcov_res_P : cov[fun ω ↦ B u ω - P_lin ω, P_lin; P] = 0 := by
    have hP_def : P_lin =
        (fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω)) +
          ((fun ω ↦ (d / Real.sqrt h) * g i ω) +
            (fun ω ↦ (Real.sqrt 3 * d * e / h ^ (3 / 2 : ℝ)) * g' i ω)) := by
      ext ω; simp [P_lin, add_assoc]
    have ho_t : cov[fun ω ↦ B u ω - P_lin ω, g i; P] = 0 := by
      simpa using hcov_ortho i hi true
    have ho_f : cov[fun ω ↦ B u ω - P_lin ω, g' i; P] = 0 := by
      simpa using hcov_ortho i hi false
    rw [show cov[fun ω ↦ B u ω - P_lin ω, P_lin; P] =
        cov[fun ω ↦ B u ω - P_lin ω,
          (fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω)) +
            ((fun ω ↦ (d / Real.sqrt h) * g i ω) +
              (fun ω ↦ (Real.sqrt 3 * d * e / h ^ (3 / 2 : ℝ)) * g' i ω)); P] by rw [hP_def]]
    rw [covariance_add_right hm_res hm_sum
        (((hm_g i hi).const_mul _).add ((hm_g' i hi).const_mul _)),
      hcov_sum, zero_add,
      covariance_add_right hm_res ((hm_g i hi).const_mul _) ((hm_g' i hi).const_mul _),
      covariance_const_mul_right, covariance_const_mul_right, ho_t, ho_f]
    ring
  have hcov_BP : cov[B u, P_lin; P] = Var[P_lin; P] := by
    have h0 := covariance_fun_sub_left hm_B hm_P hm_P
    rw [hcov_res_P, covariance_self hm_P.aemeasurable] at h0
    linarith
  have hvar_res : Var[fun ω ↦ B u ω - P_lin ω; P] = Var[B u; P] - Var[P_lin; P] := by
    change Var[B u - P_lin; P] = Var[B u; P] - Var[P_lin; P]
    rw [variance_sub hm_B hm_P, hcov_BP]
    ring
  have hvar_B : Var[B u; P] = (i : ℝ) * h + d := by
    rw [← covariance_self hm_B.aemeasurable, hB.toIsPreBrownianReal.covariance_eval, min_self,
      ← hu_eq]
  have hcov_gg (a b : ℕ) (ha : a < N) (hb : b < N) :
      cov[g a, g b; P] = if a = b then 1 else 0 := by
    have h := covariance_parabolicStdCoeffs hB hT hN (⟨a, ha⟩, true) (⟨b, hb⟩, true)
    simpa [g, Fin.ext_iff] using h
  have hcov_gg' (a b : ℕ) (ha : a < N) (hb : b < N) :
      cov[g a, g' b; P] = 0 := by
    have h := covariance_parabolicStdCoeffs hB hT hN (⟨a, ha⟩, true) (⟨b, hb⟩, false)
    simpa [g, g'] using h
  have hcov_g'g' : cov[g' i, g' i; P] = 1 := by
    have h := covariance_parabolicStdCoeffs hB hT hN (⟨i, hi⟩, false) (⟨i, hi⟩, false)
    simpa [g'] using h
  have hvar_sum : Var[fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω); P] =
      (i : ℝ) * h := by
    rw [variance_const_mul, ← covariance_self hm_sum0.aemeasurable,
      covariance_fun_sum_fun_sum'
        (fun j hj ↦ hm_g j (lt_trans (Finset.mem_range.mp hj) hi))
        (fun j hj ↦ hm_g j (lt_trans (Finset.mem_range.mp hj) hi))]
    have hdiag : ∑ j ∈ Finset.range i, ∑ m ∈ Finset.range i, cov[g j, g m; P] = i := by
      calc
        ∑ j ∈ Finset.range i, ∑ m ∈ Finset.range i, cov[g j, g m; P]
          = ∑ j ∈ Finset.range i, ∑ m ∈ Finset.range i, (if j = m then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun m hm ↦ ?_
              exact hcov_gg j m (lt_trans (Finset.mem_range.mp hj) hi)
                (lt_trans (Finset.mem_range.mp hm) hi)
        _ = ∑ _j ∈ Finset.range i, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp [hj]
        _ = i := by simp
    rw [hdiag, hsq]
    ring
  have hcov_sum_gi :
      cov[fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω),
        fun ω ↦ (d / Real.sqrt h) * g i ω; P] = 0 := by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_left' (fun j hj ↦ hm_g j (lt_trans (Finset.mem_range.mp hj) hi))
        (hm_g i hi)]
    have hzero : ∑ j ∈ Finset.range i, cov[g j, g i; P] = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ne : j ≠ i := (Finset.mem_range.mp hj).ne
      rw [hcov_gg j i (lt_trans (Finset.mem_range.mp hj) hi) hi]
      split_ifs with heq
      · exact absurd heq hj_ne
      · rfl
    rw [hzero, mul_zero, mul_zero]
  have hcov_sum_g'i :
      cov[fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω),
        fun ω ↦ (Real.sqrt 3 * d * e / h ^ (3 / 2 : ℝ)) * g' i ω; P] = 0 := by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_left' (fun j hj ↦ hm_g j (lt_trans (Finset.mem_range.mp hj) hi))
        (hm_g' i hi)]
    have hzero : ∑ j ∈ Finset.range i, cov[g j, g' i; P] = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hcov_gg' j i (lt_trans (Finset.mem_range.mp hj) hi) hi
    rw [hzero, mul_zero, mul_zero]
  have hcov_gi_g'i :
      cov[fun ω ↦ (d / Real.sqrt h) * g i ω,
        fun ω ↦ (Real.sqrt 3 * d * e / h ^ (3 / 2 : ℝ)) * g' i ω; P] = 0 := by
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov_gg' i i hi hi, mul_zero,
      mul_zero]
  have hsq_h : Real.sqrt h ^ 2 = h := hsq
  have hvar_gi : Var[fun ω ↦ (d / Real.sqrt h) * g i ω; P] = d ^ 2 / h := by
    rw [variance_const_mul, ← covariance_self (hm_g i hi).aemeasurable, hcov_gg i i hi hi]
    simp only [↓reduceIte, mul_one, div_pow]
    rw [hsq_h]
  have hvar_g'i : Var[fun ω ↦ (Real.sqrt 3 * d * e / h ^ (3 / 2 : ℝ)) * g' i ω; P] =
      3 * d ^ 2 * e ^ 2 / h ^ 3 := by
    rw [variance_const_mul, ← covariance_self (hm_g' i hi).aemeasurable, hcov_g'g', mul_one,
      div_pow]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hh_nonneg : 0 ≤ h := hh.le
    have hr3 : (h ^ (3 / 2 : ℝ)) ^ 2 = h ^ 3 := by
      rw [← Real.rpow_natCast (h ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hh_nonneg,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [mul_pow, mul_pow, h3, hr3]
  have hvar_P : Var[P_lin; P] = (i : ℝ) * h + d ^ 2 / h + 3 * d ^ 2 * e ^ 2 / h ^ 3 := by
    have hP_def : P_lin =
        (fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω) + (d / Real.sqrt h) * g i ω) +
          (fun ω ↦ (Real.sqrt 3 * d * e / h ^ (3 / 2 : ℝ)) * g' i ω) := by
      ext ω; simp [P_lin]
    have hm_sg : MemLp (fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω) +
        (d / Real.sqrt h) * g i ω) 2 P := hm_sum.add ((hm_g i hi).const_mul _)
    have hcov_split :
        cov[fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω) + (d / Real.sqrt h) * g i ω,
          fun ω ↦ (Real.sqrt 3 * d * e / h ^ (3 / 2 : ℝ)) * g' i ω; P] = 0 := by
      rw [show (fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω) + (d / Real.sqrt h) * g i ω) =
          (fun ω ↦ Real.sqrt h * (∑ j ∈ Finset.range i, g j ω)) +
            (fun ω ↦ (d / Real.sqrt h) * g i ω) from rfl,
        covariance_add_left hm_sum ((hm_g i hi).const_mul _) ((hm_g' i hi).const_mul _),
        hcov_sum_g'i, hcov_gi_g'i, add_zero]
    rw [hP_def, variance_add hm_sg ((hm_g' i hi).const_mul _), hcov_split, mul_zero, add_zero,
      variance_fun_add hm_sum ((hm_g i hi).const_mul _), hcov_sum_gi, mul_zero, add_zero,
      hvar_sum, hvar_gi, hvar_g'i]
  have hh' : h ≠ 0 := hh.ne'
  rw [hvar_res, hvar_B, hvar_P]
  calc
    (i : ℝ) * h + d - ((i : ℝ) * h + d ^ 2 / h + 3 * d ^ 2 * e ^ 2 / h ^ 3)
      = d * (h - d) / h - 3 * d ^ 2 * e ^ 2 / h ^ 3 := by
          field_simp [hh']
          ring
    _ = d * e / h - 3 * d ^ 2 * e ^ 2 / h ^ 3 := by rw [← hde]; ring_nf
    _ = d * e * (h ^ 2 - 3 * d * e) / h ^ 3 := by
          field_simp [hh']

/-- Uniform upper bound on the parabolic residual variance:
`Var[B u - piecewiseParabolic B T N u; P] ≤ (T / N) / 12` for all `u ≤ T`. -/
theorem IsBrownianReal.variance_residual_piecewiseParabolic_le (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {u : ℝ≥0} (hu : u ≤ T) :
    Var[fun ω ↦ B u ω - piecewiseParabolic B T N u ω; P] ≤ ((T : ℝ) / N) / 12 := by
  rcases hu.eq_or_lt with hu_eq | hu_lt
  · rw [hu_eq]
    have hres0 : (fun ω ↦ B T ω - piecewiseParabolic B T N T ω) = 0 := by
      ext ω
      simp [piecewiseParabolic_of_ge B hT hN le_rfl ω]
    rw [hres0, variance_zero]
    positivity
  · set i : ℕ := parabolicCellIdx T N u
    have hi : i < N := parabolicCellIdx_lt T hN u
    obtain ⟨hlo, hhi⟩ := mem_Icc_parabolicCellIdx hT hN hu_lt
    rw [hB.variance_residual_piecewiseParabolic hT hi hlo hhi]
    have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
    let d : ℝ := (u : ℝ) - parabolicGridPt T N i
    let e : ℝ := (parabolicGridPt T N (i + 1) : ℝ) - u
    have hde : d + e = (T : ℝ) / N := by
      dsimp only [d, e]
      linarith [coe_parabolicGridPt_sub T hN.ne' i]
    have hsq : 0 ≤ ((T : ℝ) / N) ^ 2 * (1 / 12 : ℝ) * (((T : ℝ) / N) ^ 2) -
        d * e * (((T : ℝ) / N) ^ 2 - 3 * d * e) := by
      nlinarith [sq_nonneg (6 * (d * e) - ((T : ℝ) / N) ^ 2)]
    rw [div_le_div_iff₀ (pow_pos hh 3) (by norm_num)]
    nlinarith [pow_pos hh 2]

/-- Exact residual variance at the midpoint `u = (t_i + t_{i+1}) / 2` of any cell:
`Var[B u - piecewiseParabolic B T N u; P] = (T / N) / 16`. -/
theorem IsBrownianReal.variance_residual_piecewiseParabolic_midpoint (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N i : ℕ} (hi : i < N) :
    let u : ℝ≥0 := ⟨((parabolicGridPt T N i : ℝ) + parabolicGridPt T N (i + 1)) / 2, by positivity⟩
    Var[fun ω ↦ B u ω - piecewiseParabolic B T N u ω; P] = ((T : ℝ) / N) / 16 := by
  intro u
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have hstep : (parabolicGridPt T N (i + 1) : ℝ) - parabolicGridPt T N i = (T : ℝ) / N :=
    coe_parabolicGridPt_sub T hN.ne' i
  have hlo : parabolicGridPt T N i ≤ u := by
    rw [← NNReal.coe_le_coe]
    change (parabolicGridPt T N i : ℝ) ≤ ((parabolicGridPt T N i : ℝ) +
      parabolicGridPt T N (i + 1)) / 2
    linarith
  have hhi : u ≤ parabolicGridPt T N (i + 1) := by
    rw [← NNReal.coe_le_coe]
    change ((parabolicGridPt T N i : ℝ) + parabolicGridPt T N (i + 1)) / 2 ≤
      parabolicGridPt T N (i + 1)
    linarith
  rw [hB.variance_residual_piecewiseParabolic hT hi hlo hhi]
  have hd : (u : ℝ) - parabolicGridPt T N i = ((T : ℝ) / N) / 2 := by
    change ((parabolicGridPt T N i : ℝ) + parabolicGridPt T N (i + 1)) / 2 -
      parabolicGridPt T N i = (T : ℝ) / N / 2
    linarith
  have he : (parabolicGridPt T N (i + 1) : ℝ) - u = ((T : ℝ) / N) / 2 := by
    change (parabolicGridPt T N (i + 1) : ℝ) -
      ((parabolicGridPt T N i : ℝ) + parabolicGridPt T N (i + 1)) / 2 = (T : ℝ) / N / 2
    linarith
  rw [hd, he]
  field_simp [hh.ne']
  ring

end ResidualIndependence

end ProbabilityTheory
