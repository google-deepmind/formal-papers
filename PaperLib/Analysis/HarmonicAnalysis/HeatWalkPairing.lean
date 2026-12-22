module

public import PaperLib.Analysis.HarmonicAnalysis.HeatPairingLimit
public import PaperLib.Analysis.HarmonicAnalysis.HeatWalkMoments
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.MeasureTheory.Integral.UniformRiemannSum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Heat-Walk Pairing Limit and Spatial-Tail Estimate

This module proves that the discrete space-probability pairing of
`heatWalkN (negTransposeOp d (Fin d))` and `heatWalkM` converges to `heatPairing` (defined in
`PaperLib.Analysis.HarmonicAnalysis.HeatPairingLimit`) as the number of random-walk steps
`N → ∞`, and establishes uniform spatial-tail smallness of the discrete pairing outside large
Euclidean balls.

## Main results

* `PaperLib.HarmonicAnalysis.tendsto_heatWalk_pairing_T`: convergence of the discrete pairing
  `∫ x, ∫ ω, inner ℝ (heatWalkN (negTransposeOp d (Fin d)) F T N N x ω) (heatWalkM G T N N x ω)`
  to `heatPairing F G T` as `N → ∞`.
* `PaperLib.HarmonicAnalysis.heatWalk_pairing_tail_small`: uniform spatial-tail smallness of
  the discrete pairing outside large Euclidean balls.

## References

* R. Bañuelos and G. Wang, *Sharp inequalities for martingales with applications to the
  Beurling-Ahlfors and Riesz transforms*, Duke Math. J. 80 (1995), 575–600.
* F. Nazarov and A. Volberg, *Heating of the Ahlfors-Beurling operator and estimates of its
  norm*, St. Petersburg Math. J. 15 (2004), 563–573.
* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform

namespace PaperLib.HarmonicAnalysis

/-! ### Remainder bound and discrete-to-continuous pairing limit -/

private lemma rademacherStepVec_apply_eq {N d : ℕ} (k : ℕ) (ω : RademacherSpace N d) (m : Fin d) :
    (rademacherStepVec k ω).ofLp m = rademacherSign k m ω :=
  rademacherStepVec_apply k ω m

private lemma rademacherWalk_eq_smul_sum {N d : ℕ} (step : ℝ) (k : ℕ)
    (ω : RademacherSpace N d) :
    rademacherWalk N d step k ω = step • ∑ j ∈ Finset.range k, rademacherStepVec j ω := by
  induction k with
  | zero => simp [rademacherWalk_zero]
  | succ k ih => rw [rademacherWalk_succ, ih, Finset.sum_range_succ, smul_add]

private lemma memLp_integrable_inner {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ inner ℝ (f x) (g x)) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))

private lemma signVec_apply_eq {d : ℕ} (s : Fin d → Bool) (m : Fin d) :
    (signVec s).ofLp m = if s m = true then 1 else -1 := rfl

private lemma sum_sign_bool_eq_zero' {d : ℕ} (m : Fin d) :
    ∑ s : Fin d → Bool, (if s m = true then (1 : ℝ) else -1) = 0 := by
  have hpart := (Finset.univ : Finset (Fin d → Bool)).sum_filter_add_sum_filter_not
    (fun s ↦ s m = true) (fun s ↦ if s m = true then (1 : ℝ) else -1)
  have h1 : ∑ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ s m = true),
      (if s m = true then (1 : ℝ) else -1) =
      (Finset.univ.filter (fun s : Fin d → Bool ↦ s m = true)).card := by
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ s m = true),
          (if s m = true then (1 : ℝ) else -1)
        = ∑ _ ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ s m = true), (1 : ℝ) :=
          Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_filter.mp hs).2]
      _ = _ := by simp
  have h2 : ∑ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ ¬s m = true),
      (if s m = true then (1 : ℝ) else -1) =
      -((Finset.univ.filter (fun s : Fin d → Bool ↦ ¬s m = true)).card : ℝ) := by
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ ¬s m = true),
          (if s m = true then (1 : ℝ) else -1)
        = ∑ _ ∈ Finset.univ.filter (fun s : Fin d → Bool ↦ ¬s m = true), (-1 : ℝ) :=
          Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_filter.mp hs).2]
      _ = _ := by simp
  have hcard : (Finset.univ.filter (fun s : Fin d → Bool ↦ s m = true)).card =
      (Finset.univ.filter (fun s : Fin d → Bool ↦ ¬s m = true)).card := by
    refine Finset.card_bij (fun s _ ↦ Function.update s m (!s m)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self] at hs ⊢
      simp [hs]
    · intro s₁ _ s₂ _ heq; ext i
      by_cases hi : i = m
      · subst hi
        have h := congrFun heq i
        simp only [Function.update_self] at h
        cases h1' : s₁ i <;> cases h2' : s₂ i <;> simp_all
      · have h := congrFun heq i; simpa [Function.update_of_ne hi] using h
    · intro s hs; refine ⟨Function.update s m (!s m), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self] at hs ⊢
        simp [hs]
      · ext i; by_cases hi : i = m
        · subst hi; simp
        · simp [Function.update_of_ne hi]
  have hcard' : ((Finset.univ.filter (fun s : Fin d → Bool ↦ s m = true)).card : ℝ) =
      ((Finset.univ.filter (fun s : Fin d → Bool ↦ ¬s m = true)).card : ℝ) :=
    congrArg Nat.cast hcard
  linarith

private lemma norm_heatWalkRem_le {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {N k : ℕ}, 0 ≤ T → k < N →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d),
        ‖heatWalkRem F T N k x ω‖ ≤ C * (T / N) := by
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := heatExt_taylor_second F
  refine ⟨2 * C₀ * (2 * d + 1), by positivity, ?_⟩
  intro T N k hT hk x ω
  set h : ℝ := T / N
  have hh : 0 ≤ h := div_nonneg hT (Nat.cast_nonneg N)
  have ht : h ≤ T - (k : ℝ) * h := by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
    have hkh : ((k + 1 : ℕ) : ℝ) * h ≤ T :=
      (mul_le_mul_of_nonneg_right hk1 hh).trans_eq (by dsimp [h]; field_simp [hN0])
    push_cast at hkh; linarith
  set y : EuclideanSpace ℝ (Fin d) := x + rademacherWalk N d (Real.sqrt (2 * h)) k ω
  set v : EuclideanSpace ℝ (Fin d) := Real.sqrt (2 * h) • rademacherStepVec k ω
  have hsum_signVec : ∑ s : Fin d → Bool, signVec s = 0 := by
    ext m; simp only [PiLp.zero_apply]
    have hsum_apply : (∑ s : Fin d → Bool, signVec s).ofLp m =
        ∑ s : Fin d → Bool, (signVec s).ofLp m := by
      rw [WithLp.ofLp_sum]; exact Finset.sum_apply m Finset.univ (fun s ↦ (signVec s).ofLp)
    rw [hsum_apply]; simpa [signVec_apply_eq] using sum_sign_bool_eq_zero' m
  have hrem_eq : heatWalkRem F T N k x ω =
      (heatExt F (T - (k : ℝ) * h - h) (y + v) - heatExt F (T - (k : ℝ) * h) y -
        fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y v) -
      ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
        (heatExt F (T - (k : ℝ) * h - h) (y + Real.sqrt (2 * h) • signVec s) -
          heatExt F (T - (k : ℝ) * h) y -
          fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y (Real.sqrt (2 * h) • signVec s)) := by
    rw [heatWalkRem_apply, heatWalkM_succ_of_lt F T N hk]
    have ht1 : T - ((k + 1 : ℕ) : ℝ) * h = T - (k : ℝ) * h - h := by push_cast; ring
    have hy1 : x + rademacherWalk N d (Real.sqrt (2 * h)) (k + 1) ω = y + v := by
      rw [rademacherWalk_succ]; dsimp [y, v]; abel
    have hderiv_v : fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y v =
        ∑ m : Fin d, rademacherSign k m ω • heatWalkA F T N k x ω m := by
      have hv_sum : v = ∑ m : Fin d, (Real.sqrt (2 * h) * rademacherSign k m ω) •
          EuclideanSpace.single m (1 : ℝ) := by
        ext m; rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [v, PiLp.smul_apply, EuclideanSpace.single, mul_comm]
      rw [hv_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, heatWalkA_apply,
        fderiv_heatExt_apply F (T - (k : ℝ) * h) y (EuclideanSpace.single m (1 : ℝ))]
      change (Real.sqrt (2 * h) * rademacherSign k m ω) • _ =
        rademacherSign k m ω • Real.sqrt (2 * h) • _
      rw [mul_comm, mul_smul]
    have hsum_deriv : ∑ s : Fin d → Bool,
        fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y (Real.sqrt (2 * h) • signVec s) = 0 := by
      rw [← map_sum, ← Finset.smul_sum, hsum_signVec, smul_zero, map_zero]
    simp only [Finset.sum_sub_distrib, hsum_deriv, sub_zero, smul_sub,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    rw [Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat,
      smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    dsimp [h] at ht1 hy1 ⊢
    rw [ht1, hy1, hderiv_v]; abel
  have hv_sq : ‖v‖ ^ 2 = 2 * d * h := by
    have hstep_sq : ‖rademacherStepVec k ω‖ ^ 2 = (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs, rademacherSign_sq hk]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith), hstep_sq]; ring
  have hs_sq : ∀ s : Fin d → Bool, ‖Real.sqrt (2 * h) • signVec s‖ ^ 2 = 2 * d * h := fun s ↦ by
    have hsn : ‖signVec s‖ ^ 2 = (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [signVec_apply_eq]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith), hsn]; ring
  have hb1 : ‖heatExt F (T - (k : ℝ) * h - h) (y + v) - heatExt F (T - (k : ℝ) * h) y -
      fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y v‖ ≤ C₀ * (2 * d + 1) * h :=
    (hC₀ y v hh ht).trans_eq (by rw [hv_sq]; ring)
  have hb2 : ‖((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
        (heatExt F (T - (k : ℝ) * h - h) (y + Real.sqrt (2 * h) • signVec s) -
          heatExt F (T - (k : ℝ) * h) y -
          fderiv ℝ (heatExt F (T - (k : ℝ) * h)) y (Real.sqrt (2 * h) • signVec s))‖ ≤
      C₀ * (2 * d + 1) * h := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((2 : ℝ) ^ d)⁻¹ * ‖∑ s : Fin d → Bool, _‖
        ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ s : Fin d → Bool, ‖_‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ _ : Fin d → Bool, C₀ * (2 * d + 1) * h := by
          gcongr with s _
          exact (hC₀ y (Real.sqrt (2 * h) • signVec s) hh ht).trans_eq (by rw [hs_sq s]; ring)
      _ = C₀ * (2 * d + 1) * h := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hrem_eq]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma heatWalkB_L1_le {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {T : ℝ} (hT : 0 ≤ T) {N k : ℕ} (hk : k < N) (m : Fin d) (ω : RademacherSpace N d) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖heatWalkB F T N k x ω m‖ ≤
      Real.sqrt (2 * (T / N)) *
        ∑ i : Fin d, ∫ y : EuclideanSpace ℝ (Fin d),
          ‖LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F y‖ := by
  have hpt : ∀ x, ‖heatWalkB F T N k x ω m‖ ≤
      Real.sqrt (2 * (T / N)) * ∑ i : Fin d,
        ‖heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
          (T - (k : ℝ) * (T / N))
          (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω)‖ := by
    intro x
    have hsq : ‖heatWalkB F T N k x ω m‖ ^ 2 ≤
        (Real.sqrt (2 * (T / N)) * ∑ i : Fin d,
          ‖heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
            (T - (k : ℝ) * (T / N))
            (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have h1 : ∑ i : Fin d, ∑ l : Fin d, ‖(heatWalkB F T N k x ω m).ofLp (i, l)‖ ^ 2 ≤
          ∑ i : Fin d, (Real.sqrt (2 * (T / N)) ^ 2 *
            ‖heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N))
              (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω)‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hl : ∑ l : Fin d, ‖(heatWalkB F T N k x ω m).ofLp (i, l)‖ ^ 2 =
            Real.sqrt (2 * (T / N)) ^ 2 * ∑ l : Fin d,
              (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
                (T - (k : ℝ) * (T / N))
                (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω)).ofLp (m, l) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [heatWalkB_apply, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq]
        rw [hl]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine le_trans ?_ (Finset.single_le_sum (fun m' _ ↦
          Finset.sum_nonneg fun l _ ↦ sq_nonneg _) (Finset.mem_univ m))
        simp [Real.norm_eq_abs, sq_abs]
      refine h1.trans ?_
      rw [← Finset.mul_sum, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _) (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (2 * (T / N)) * ∑ i : Fin d,
        ‖heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
          (T - (k : ℝ) * (T / N))
          (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω)‖) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ memLp_one_iff_integrable.mp
      (memLp_heatExt_any_time_comp_add _ le_rfl _ _).norm).const_mul _
  calc ∫ x : EuclideanSpace ℝ (Fin d), ‖heatWalkB F T N k x ω m‖
      ≤ ∫ x, Real.sqrt (2 * (T / N)) * ∑ i : Fin d,
          ‖heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
            (T - (k : ℝ) * (T / N))
            (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω)‖ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_rhs (Filter.Eventually.of_forall hpt)
    _ = Real.sqrt (2 * (T / N)) * ∑ i : Fin d,
          ∫ y : EuclideanSpace ℝ (Fin d),
            ‖heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N)) y‖ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
          memLp_one_iff_integrable.mp (memLp_heatExt_any_time_comp_add _ le_rfl _ _).norm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact integral_add_right_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
            (T - (k : ℝ) * (T / N)) y‖) _
    _ ≤ Real.sqrt (2 * (T / N)) * ∑ i : Fin d, ∫ y : EuclideanSpace ℝ (Fin d),
          ‖LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F y‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Real.sqrt_nonneg _)
        have hk_le : (k : ℝ) * (T / N) ≤ T := by
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
          have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.le
          exact (mul_le_mul_of_nonneg_right hk' (by positivity)).trans_eq (by field_simp [hN0])
        have h1 := eLpNorm_heatExt_le (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
          le_rfl (sub_nonneg.mpr hk_le)
        have hL1_eq := integral_norm_rpow_eq_eLpNorm_toReal_rpow (r := 1) one_pos
          (memLp_heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
            (by simp) (sub_nonneg.mpr hk_le))
        have hF_eq := integral_norm_rpow_eq_eLpNorm_toReal_rpow (r := 1) one_pos
          (by
            simpa using
              (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F).memLp 1 one_ne_zero)
        simp only [Real.rpow_one, ENNReal.ofReal_one] at hL1_eq hF_eq
        rw [hL1_eq, hF_eq]
        exact ENNReal.toReal_mono
          ((LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F).memLp
            1 one_ne_zero).eLpNorm_lt_top.ne h1

private lemma heatWalkM_telescope {d : ℕ}
    (G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (T : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ω : RademacherSpace N d) :
    heatWalkM G T N N x ω =
      heatExt G T x +
        ∑ j ∈ Finset.range N,
          ((∑ n : Fin d, rademacherSign j n ω • heatWalkA G T N j x ω n) +
            heatWalkRem G T N j x ω) := by
  have htel : ∀ m ≤ N, heatWalkM G T N m x ω =
      heatExt G T x + ∑ j ∈ Finset.range m,
        ((∑ n : Fin d, rademacherSign j n ω • heatWalkA G T N j x ω n) +
          heatWalkRem G T N j x ω) := by
    intro m hm
    induction m with
    | zero => simp
    | succ j ih =>
      rw [heatWalkM_step_eq G T N j x ω, ih (Nat.le_of_lt hm), Finset.sum_range_succ]; abel
  exact htel N le_rfl

private lemma heatWalkRem_prefixEq {d : ℕ}
    (G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (T : ℝ) (N : ℕ) {j k : ℕ} (hjk : j < k) (x : EuclideanSpace ℝ (Fin d))
    {ω₁ ω₂ : RademacherSpace N d} (hω : rademacherPrefixEq k ω₁ ω₂) :
    heatWalkRem G T N j x ω₁ = heatWalkRem G T N j x ω₂ := by
  rw [heatWalkRem_apply, heatWalkRem_apply]
  have hM1 := heatWalkM_prefixEq G T N j x (rademacherPrefixEq_mono hjk.le hω)
  have hM2 := heatWalkM_prefixEq G T N (j + 1) x (rademacherPrefixEq_mono hjk hω)
  rw [hM1, hM2]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hA := heatWalkA_prefixEq G T N j x n (rademacherPrefixEq_mono hjk.le hω)
  have hsig : rademacherSign j n ω₁ = rademacherSign j n ω₂ :=
    rademacherSign_eq_of_prefixEq hjk n hω
  rw [hA, hsig]

private lemma heatWalk_pairing_omega_exp {d : ℕ}
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (T : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ ω : RademacherSpace N d,
      inner ℝ (heatWalkN (negTransposeOp d (Fin d)) F T N N x ω)
        (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)) =
    (∑ k ∈ Finset.range N, ∫ ω : RademacherSpace N d,
      ∑ m : Fin d, inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m)
        ∂(rademacherMeasure N d)) +
    ∑ k ∈ Finset.range N, ∫ ω : RademacherSpace N d,
      inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
        (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d) := by
  have hN_sum : ∀ ω, heatWalkN (negTransposeOp d (Fin d)) F T N N x ω =
      ∑ k ∈ Finset.range N, ∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m := by
    intro ω
    rw [heatWalkN_eq_sum (negTransposeOp d (Fin d)) F T N N x ω]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hBA : negTransposeOp d (Fin d) (heatWalkA F T N k x ω) m = heatWalkB F T N k x ω m := by
      ext q; rw [negTransposeOp_apply, heatWalkA_apply, heatWalkB_apply, PiLp.smul_apply,
        smul_eq_mul, neg_mul]
    rw [hBA]
  simp_rw [hN_sum, heatWalkM_telescope, inner_add_right, sum_inner]
  rw [integral_add (.of_finite) (.of_finite)]
  have h0 : ∫ ω : RademacherSpace N d,
      ∑ k ∈ Finset.range N, ∑ m : Fin d,
        inner ℝ (rademacherSign k m ω • heatWalkB F T N k x ω m)
          (heatExt G T x) ∂(rademacherMeasure N d) = 0 := by
    rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp_rw [inner_smul_left, starRingEnd_apply, star_trivial]
    rw [integral_finsetSum Finset.univ (fun _ _ ↦ .of_finite)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hf_pref : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ →
        inner ℝ (heatWalkB F T N k x ω₁ m) (heatExt G T x) =
        inner ℝ (heatWalkB F T N k x ω₂ m) (heatExt G T x) := fun ω₁ ω₂ hω ↦ by
      rw [heatWalkB_prefixEq F T N k x m hω]
    have hfac : ∀ ω, rademacherSign k m ω * inner ℝ (heatWalkB F T N k x ω m) (heatExt G T x) =
        inner ℝ (heatWalkB F T N k x ω m) (heatExt G T x) *
          (if (ω ⟨k, Finset.mem_range.mp hk⟩) m = true then (1 : ℝ) else -1) := fun ω ↦ by
      rw [mul_comm, rademacherSign_of_lt (Finset.mem_range.mp hk)]
    simp_rw [hfac]
    rw [rademacher_step_integral_factor (Finset.mem_range.mp hk) hf_pref
      (fun σ : Fin d → Bool ↦ if σ m = true then (1 : ℝ) else -1)]
    rw [sum_sign_bool_eq_zero' m, mul_zero, mul_zero]
  rw [h0, zero_add]
  have hsplit_sum : ∀ ω, (∑ k ∈ Finset.range N, ∑ m : Fin d, inner ℝ
      (rademacherSign k m ω • heatWalkB F T N k x ω m)
      (∑ j ∈ Finset.range N,
        ((∑ n : Fin d, rademacherSign j n ω • heatWalkA G T N j x ω n) +
          heatWalkRem G T N j x ω))) =
      (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
        inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
          (∑ n : Fin d, rademacherSign j n ω • heatWalkA G T N j x ω n)) +
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
          (heatWalkRem G T N j x ω)) := by
    intro ω
    have hsum_m : ∀ k y, (∑ m : Fin d,
        inner ℝ (rademacherSign k m ω • heatWalkB F T N k x ω m) y) =
        inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m) y :=
      fun k y ↦ (sum_inner _ _ _).symm
    simp_rw [hsum_m, inner_sum, inner_add_right, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
    · exact Finset.sum_comm
  simp_rw [hsplit_sum]
  rw [integral_add (.of_finite) (.of_finite)]
  congr 1
  · rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_finsetSum _ (fun _ _ ↦ .of_finite),
      Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun hk' ↦ absurd hk hk')]
    · simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      simp_rw [integral_finsetSum Finset.univ (fun _ _ ↦ .of_finite)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single m (fun n _ hn ↦ ?_) (fun hm' ↦ absurd (Finset.mem_univ m) hm')]
      · have hsq : ∀ ω, rademacherSign k m ω * (rademacherSign k m ω *
            inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m)) =
            inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m) := fun ω ↦ by
          rw [← mul_assoc, ← sq, rademacherSign_sq (Finset.mem_range.mp hk), one_mul]
        simp_rw [hsq]
      · have hord := rademacher_sign_orthogonal_expectation (N := N) (d := d)
          (j := k) (k := k) (m₁ := m) (m₂ := n)
          (a := fun ω ↦ inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω n))
          (b := fun _ ↦ 1)
          (fun ω₁ ω₂ hω ↦ by
            rw [heatWalkB_prefixEq F T N k x m hω, heatWalkA_prefixEq G T N k x n hω])
          (fun _ _ _ ↦ rfl)
        simp only [hn.symm, false_and, and_false, ↓reduceIte] at hord
        simpa [mul_assoc, mul_left_comm, mul_comm] using hord
    · simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      rw [integral_finsetSum Finset.univ (fun _ _ ↦ .of_finite)]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [integral_finsetSum Finset.univ (fun _ _ ↦ .of_finite)]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hj_lt : j < N := Finset.mem_range.mp ‹j ∈ Finset.range N›
      have hk_lt : k < N := Finset.mem_range.mp hk
      rcases lt_or_gt_of_ne hj with hjk | hkj
      · have hpref : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ →
            rademacherSign j n ω₁ *
              inner ℝ (heatWalkB F T N k x ω₁ m) (heatWalkA G T N j x ω₁ n) =
            rademacherSign j n ω₂ *
              inner ℝ (heatWalkB F T N k x ω₂ m) (heatWalkA G T N j x ω₂ n) := by
          intro ω₁ ω₂ hω
          have hsig : rademacherSign j n ω₁ = rademacherSign j n ω₂ :=
            rademacherSign_eq_of_prefixEq hjk n hω
          rw [hsig, heatWalkB_prefixEq F T N k x m hω,
            heatWalkA_prefixEq G T N j x n (rademacherPrefixEq_mono hjk.le hω)]
        have hfac : ∀ ω, rademacherSign k m ω * (rademacherSign j n ω *
              inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N j x ω n)) =
            (rademacherSign j n ω *
              inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N j x ω n)) *
              (if (ω ⟨k, hk_lt⟩) m = true then (1 : ℝ) else -1) := fun ω ↦ by
          rw [rademacherSign_of_lt hk_lt]; ring
        simp_rw [hfac]
        rw [rademacher_step_integral_factor hk_lt hpref
          (fun σ : Fin d → Bool ↦ if σ m = true then (1 : ℝ) else -1),
          sum_sign_bool_eq_zero' m, mul_zero, mul_zero]
      · have hpref : ∀ ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ →
            rademacherSign k m ω₁ *
              inner ℝ (heatWalkB F T N k x ω₁ m) (heatWalkA G T N j x ω₁ n) =
            rademacherSign k m ω₂ *
              inner ℝ (heatWalkB F T N k x ω₂ m) (heatWalkA G T N j x ω₂ n) := by
          intro ω₁ ω₂ hω
          have hsig : rademacherSign k m ω₁ = rademacherSign k m ω₂ :=
            rademacherSign_eq_of_prefixEq hkj m hω
          rw [hsig, heatWalkB_prefixEq F T N k x m (rademacherPrefixEq_mono hkj.le hω),
            heatWalkA_prefixEq G T N j x n hω]
        have hfac : ∀ ω, rademacherSign k m ω * (rademacherSign j n ω *
              inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N j x ω n)) =
            (rademacherSign k m ω *
              inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N j x ω n)) *
              (if (ω ⟨j, hj_lt⟩) n = true then (1 : ℝ) else -1) := fun ω ↦ by
          rw [rademacherSign_of_lt hj_lt]; ring
        simp_rw [hfac]
        rw [rademacher_step_integral_factor hj_lt hpref
          (fun σ : Fin d → Bool ↦ if σ n = true then (1 : ℝ) else -1),
          sum_sign_bool_eq_zero' n, mul_zero, mul_zero]
  · rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ (fun _ _ ↦ .of_finite), Finset.sum_eq_single j]
    · simp_rw [sum_inner]
    · intro k hk hkj
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hk_lt : k < N := Finset.mem_range.mp hk
      rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
      · refine heatWalkRem_orthogonal G T N hj_lt x (fun ω ↦
            ∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m) fun ω₁ ω₂ hω ↦ ?_
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [rademacherSign_eq_of_prefixEq hkj_lt m hω,
          heatWalkB_prefixEq F T N k x m (rademacherPrefixEq_mono hkj_lt.le hω)]
      · simp_rw [sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
        rw [integral_finsetSum Finset.univ (fun _ _ ↦ .of_finite)]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hpref : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ →
            inner ℝ (heatWalkB F T N k x ω₁ m) (heatWalkRem G T N j x ω₁) =
            inner ℝ (heatWalkB F T N k x ω₂ m) (heatWalkRem G T N j x ω₂) := fun ω₁ ω₂ hω ↦ by
          rw [heatWalkB_prefixEq F T N k x m hω, heatWalkRem_prefixEq G T N hjk_lt x hω]
        have hfac : ∀ ω, rademacherSign k m ω *
              inner ℝ (heatWalkB F T N k x ω m) (heatWalkRem G T N j x ω) =
            inner ℝ (heatWalkB F T N k x ω m) (heatWalkRem G T N j x ω) *
              (if (ω ⟨k, hk_lt⟩) m = true then (1 : ℝ) else -1) := fun ω ↦ by
          rw [mul_comm, rademacherSign_of_lt hk_lt]
        simp_rw [hfac]
        rw [rademacher_step_integral_factor hk_lt hpref
          (fun σ : Fin d → Bool ↦ if σ m = true then (1 : ℝ) else -1),
          sum_sign_bool_eq_zero' m, mul_zero, mul_zero]
    · intro hj'; exact absurd hj hj'

private lemma heatWalk_pairing_rem_decomp {d : ℕ}
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (_hN : 1 ≤ N) :
    (∫ x : EuclideanSpace ℝ (Fin d),
      ∫ ω : RademacherSpace N d,
        inner ℝ (heatWalkN (negTransposeOp d (Fin d)) F T N N x ω)
          (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)) =
    (-2 * ∑ k ∈ Finset.range N, (T / N) * ∫ x : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin d, ∑ m : Fin d, ∑ l : Fin d,
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
            (T - (k : ℝ) * (T / N)) x (m, l) *
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G)
            (T - (k : ℝ) * (T / N)) x (i, l)) +
      ∑ k ∈ Finset.range N, ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
            (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d) := by
  have hint_main : ∀ k ∈ Finset.range N,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω : RademacherSpace N d,
          ∑ m : Fin d, inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m)
          ∂(rademacherMeasure N d)) volume := by
    intro k _
    have hfin : (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ ω : RademacherSpace N d,
            ∑ m : Fin d, inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m)
            ∂(rademacherMeasure N d)) =
        fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
          ∑ m : Fin d, inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m) := by
      ext x; rw [integral_fintype .of_finite]; rfl
    rw [hfin]
    refine integrable_finsetSum Finset.univ fun ω _ ↦
      (integrable_finsetSum Finset.univ fun m _ ↦ ?_).const_mul _
    exact memLp_integrable_inner
      (memLp_heatWalkB F T N k ω m (by norm_num : (1 : ENNReal) ≤ 2))
      (memLp_heatWalkA G T N k ω m (by norm_num : (1 : ENNReal) ≤ 2))
  have hint_rem : ∀ k ∈ Finset.range N,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω : RademacherSpace N d,
          inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
            (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d)) volume := by
    intro k _
    have hfin : (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ ω : RademacherSpace N d,
            inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
              (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d)) =
        fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
          inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
            (heatWalkRem G T N k x ω) := by
      ext x; rw [integral_fintype .of_finite]; rfl
    rw [hfin]
    refine integrable_finsetSum Finset.univ fun ω _ ↦ ?_
    have hm1 : MemLp (fun x ↦ ∑ m : Fin d,
        rademacherSign k m ω • heatWalkB F T N k x ω m) 2 volume :=
      memLp_finsetSum Finset.univ fun m _ ↦
        (memLp_heatWalkB F T N k ω m (by norm_num : (1 : ENNReal) ≤ 2)).const_smul
          (rademacherSign k m ω)
    exact (memLp_integrable_inner hm1
      (memLp_heatWalkRem G T N k ω (by norm_num : (1 : ENNReal) ≤ 2))).const_mul _
  simp_rw [heatWalk_pairing_omega_exp]
  rw [integral_add (integrable_finsetSum _ hint_main) (integrable_finsetSum _ hint_rem),
    integral_finsetSum _ hint_main, integral_finsetSum _ hint_rem]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfin : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω : RademacherSpace N d,
          ∑ m : Fin d, inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m)
          ∂(rademacherMeasure N d)) =
      fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
        ∑ m : Fin d, inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m) := by
    ext x; rw [integral_fintype .of_finite]; rfl
  have hinner_eq : ∀ (ω : RademacherSpace N d) (x : EuclideanSpace ℝ (Fin d)),
      ∑ m : Fin d, inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m) =
        -2 * (T / N) * ∑ i : Fin d, ∑ m : Fin d, ∑ l : Fin d,
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
            (T - (k : ℝ) * (T / N))
            (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) (m, l) *
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G)
            (T - (k : ℝ) * (T / N))
            (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) (i, l) := by
    intro ω x
    have h1 : ∀ m : Fin d,
        inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m) =
          ∑ i : Fin d, ∑ l : Fin d, (-2 * (T / N)) *
            (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N))
              (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) (m, l) *
            heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G)
              (T - (k : ℝ) * (T / N))
              (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) (i, l)) := by
      intro m
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [heatWalkB_apply, heatWalkA_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply,
        star_trivial]
      have hsq : Real.sqrt (2 * (T / N)) * Real.sqrt (2 * (T / N)) = 2 * (T / N) := by
        by_cases hN0' : N = 0
        · subst hN0'; simp
        · exact Real.mul_self_sqrt (by positivity)
      calc _ = -(Real.sqrt (2 * (T / N)) * Real.sqrt (2 * (T / N))) *
              ((heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
                (T - (k : ℝ) * (T / N))
                (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω)).ofLp (m, l) *
              (heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G)
                (T - (k : ℝ) * (T / N))
                (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω)).ofLp (i, l)) := by ring
        _ = _ := by rw [hsq]; ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hfin, integral_finsetSum Finset.univ fun ω _ ↦
    (integrable_finsetSum Finset.univ fun m _ ↦
      memLp_integrable_inner
        (memLp_heatWalkB F T N k ω m (by norm_num : (1 : ENNReal) ≤ 2))
        (memLp_heatWalkA G T N k ω m (by norm_num : (1 : ENNReal) ≤ 2))).const_mul _]
  have hω_eval : ∀ ω : RademacherSpace N d,
      ∫ x : EuclideanSpace ℝ (Fin d), (rademacherMeasure N d).real {ω} *
          ∑ m : Fin d, inner ℝ (heatWalkB F T N k x ω m) (heatWalkA G T N k x ω m) =
        (rademacherMeasure N d).real {ω} * (-2 * (T / N) * ∫ x : EuclideanSpace ℝ (Fin d),
          ∑ i : Fin d, ∑ m : Fin d, ∑ l : Fin d,
            heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N)) x (m, l) *
            heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G)
              (T - (k : ℝ) * (T / N)) x (i, l)) := by
    intro ω
    simp_rw [hinner_eq ω, integral_const_mul]
    congr 2
    exact integral_add_right_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, ∑ m : Fin d, ∑ l : Fin d,
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
          (T - (k : ℝ) * (T / N)) y (m, l) *
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G)
          (T - (k : ℝ) * (T / N)) y (i, l)) _
  simp_rw [hω_eval, ← Finset.sum_mul]
  have hprob1 : ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} = 1 := by
    have hconst1 := integral_const (μ := rademacherMeasure N d) (1 : ℝ)
    rw [integral_fintype .of_finite] at hconst1
    simp only [probReal_univ, smul_eq_mul, mul_one] at hconst1
    exact hconst1
  rw [hprob1, one_mul]; ring

private lemma heatWalk_pairing_rem_tendsto {d : ℕ}
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        ∫ x : EuclideanSpace ℝ (Fin d),
          ∫ ω : RademacherSpace N d,
            inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
              (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d))
      Filter.atTop (nhds 0) := by
  set L1_F : ℝ := ∑ i : Fin d, ∫ y : EuclideanSpace ℝ (Fin d),
    ‖LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F y‖
  obtain ⟨Crem, hCrem_nn, hCrem⟩ := norm_heatWalkRem_le G
  have hbd : ∀ {N : ℕ}, 1 ≤ N →
      |∑ k ∈ Finset.range N, ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
            (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d)| ≤
        (Crem * d * Real.sqrt (2 * T) * T * L1_F) / Real.sqrt (N : ℝ) := by
    intro N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hterm_bd : ∀ k ∈ Finset.range N,
        |∫ x : EuclideanSpace ℝ (Fin d), ∫ ω : RademacherSpace N d,
          inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
            (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d)| ≤
          Crem * (T / N) * (d * Real.sqrt (2 * (T / N)) * L1_F) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hpt_x : ∀ x : EuclideanSpace ℝ (Fin d),
          |∫ ω : RademacherSpace N d,
            inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
              (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d)| ≤
            Crem * (T / N) * ∫ ω : RademacherSpace N d,
              ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ∂(rademacherMeasure N d) := by
        intro x
        refine (abs_integral_le_integral_abs).trans ?_
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (.of_finite) (Filter.Eventually.of_forall fun ω ↦ ?_)
        have h1 : |inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
              (heatWalkRem G T N k x ω)| ≤
            ‖∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m‖ *
              ‖heatWalkRem G T N k x ω‖ := by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _
        have h2 : ‖∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m‖ ≤
            ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_rademacherSign_le_one k m ω)
        have h3 := hCrem hT.le hk_lt x ω
        calc |inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
                (heatWalkRem G T N k x ω)|
            ≤ (∑ m : Fin d, ‖heatWalkB F T N k x ω m‖) * (Crem * (T / N)) :=
              h1.trans (mul_le_mul h2 h3 (norm_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          _ = _ := mul_comm _ _
      have hint_rhs_x : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          Crem * (T / N) * ∫ ω : RademacherSpace N d,
            ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ∂(rademacherMeasure N d)) volume := by
        have hfin2 : ∀ x : EuclideanSpace ℝ (Fin d),
              (∫ ω : RademacherSpace N d,
                ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ∂(rademacherMeasure N d)) =
              ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
                ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ := fun x ↦ by
          rw [integral_fintype .of_finite]; rfl
        simp_rw [hfin2]
        exact (integrable_finsetSum Finset.univ fun ω _ ↦
          (integrable_finsetSum Finset.univ fun m _ ↦
            memLp_one_iff_integrable.mp
              (memLp_heatWalkB F T N k ω m le_rfl).norm).const_mul _).const_mul _
      calc |∫ x : EuclideanSpace ℝ (Fin d), ∫ ω : RademacherSpace N d,
            inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
              (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d)|
          ≤ ∫ x : EuclideanSpace ℝ (Fin d), |∫ ω : RademacherSpace N d,
              inner ℝ (∑ m : Fin d, rademacherSign k m ω • heatWalkB F T N k x ω m)
                (heatWalkRem G T N k x ω) ∂(rademacherMeasure N d)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : EuclideanSpace ℝ (Fin d), Crem * (T / N) *
              ∫ ω : RademacherSpace N d,
                ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ∂(rademacherMeasure N d) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              hint_rhs_x (Filter.Eventually.of_forall hpt_x)
        _ = Crem * (T / N) * ∫ ω : RademacherSpace N d,
              (∑ m : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), ‖heatWalkB F T N k x ω m‖)
              ∂(rademacherMeasure N d) := by
            rw [integral_const_mul]
            congr 1
            have hfin2 : (fun x : EuclideanSpace ℝ (Fin d) ↦
                  ∫ ω : RademacherSpace N d,
                    ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ ∂(rademacherMeasure N d)) =
                fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
                  ∑ m : Fin d, ‖heatWalkB F T N k x ω m‖ := by
              ext x; rw [integral_fintype .of_finite]; rfl
            rw [hfin2, integral_finsetSum Finset.univ (fun ω _ ↦
              (integrable_finsetSum Finset.univ fun m _ ↦
                memLp_one_iff_integrable.mp
                  (memLp_heatWalkB F T N k ω m le_rfl).norm).const_mul _),
              integral_fintype .of_finite]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦
              memLp_one_iff_integrable.mp (memLp_heatWalkB F T N k ω m le_rfl).norm]; rfl
        _ ≤ Crem * (T / N) * ∫ _ : RademacherSpace N d,
              (d * Real.sqrt (2 * (T / N)) * L1_F) ∂(rademacherMeasure N d) := by
            refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
                integral_nonneg fun _ ↦ norm_nonneg _)
              (.of_finite) (Filter.Eventually.of_forall fun ω ↦ ?_)) (by positivity)
            calc ∑ m : Fin d, ∫ x, ‖heatWalkB F T N k x ω m‖
                ≤ ∑ _ : Fin d, Real.sqrt (2 * (T / N)) * L1_F :=
                  Finset.sum_le_sum fun m _ ↦ heatWalkB_L1_le F hT.le hk_lt m ω
              _ = d * Real.sqrt (2 * (T / N)) * L1_F := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ = Crem * (T / N) * (d * Real.sqrt (2 * (T / N)) * L1_F) := by
            rw [integral_const]; simp [probReal_univ]
    calc |∑ k ∈ Finset.range N, _|
        ≤ ∑ k ∈ Finset.range N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range N, Crem * (T / N) * (d * Real.sqrt (2 * (T / N)) * L1_F) :=
          Finset.sum_le_sum hterm_bd
      _ = (N : ℝ) * (Crem * (T / N) * (d * (Real.sqrt (2 * T) / Real.sqrt N) * L1_F)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [show 2 * (T / N) = (2 * T) / N by ring, Real.sqrt_div (by positivity)]
      _ = (Crem * d * Real.sqrt (2 * T) * T * L1_F) / Real.sqrt (N : ℝ) := by
          field_simp [hN0.ne']
  have hsqrt_top : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv0 : Filter.Tendsto
      (fun N : ℕ ↦ (Crem * d * Real.sqrt (2 * T) * T * L1_F) / Real.sqrt (N : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.mp (eventually_ge_atTop 1) (Eventually.of_forall fun N hN ↦ ?_)) hdiv0
  simpa [Real.norm_eq_abs] using hbd hN

/-- Convergence of the discrete space-probability pairing between
`heatWalkN (negTransposeOp d (Fin d))` and `heatWalkM` to the continuous pairing `heatPairing F G T`
as `N → ∞`. -/
theorem tendsto_heatWalk_pairing_T {d : ℕ}
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN (negTransposeOp d (Fin d)) F T N N x ω)
            (heatWalkM G T N N x ω) ∂(rademacherMeasure N d))
      Filter.atTop
      (nhds (heatPairing F G T)) := by
  have hmain_tend : Filter.Tendsto (fun N : ℕ ↦ -2 * ∑ k ∈ Finset.range N, (T / N) *
        ∫ x : EuclideanSpace ℝ (Fin d),
          ∑ i : Fin d, ∑ m : Fin d, ∑ l : Fin d,
            heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F)
              (T - (k : ℝ) * (T / N)) x (m, l) *
            heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G)
              (T - (k : ℝ) * (T / N)) x (i, l))
      Filter.atTop (nhds (heatPairing F G T)) := by
    rw [heatPairing_apply]
    refine tendsto_const_nhds.mul ?_
    let ϕ : ℝ → ℝ := fun t ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, ∑ m : Fin d, ∑ l : Fin d,
        heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) F) t x (m, l) *
          heatExt (LineDeriv.lineDerivOp (EuclideanSpace.single m (1 : ℝ)) G) t x (i, l)
    have hcont : ContinuousOn ϕ (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT.le]
      exact (continuousOn_heatPairing_integrand F G).mono Set.Icc_subset_Ici_self
    have hriem := PaperLib.MeasureTheory.tendsto_rightRiemannSum_of_continuousOn hcont
    refine hriem.congr' (Eventually.mp (eventually_ge_atTop 1)
      (Eventually.of_forall fun N hN ↦ ?_))
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    symm
    change ∑ k ∈ Finset.range N, (T / N) * ϕ (T - (k : ℝ) * (T / N)) =
      ∑ j ∈ Finset.range N, ((T - 0) / (N : ℝ)) • ϕ (0 + ((j + 1 : ℕ) : ℝ) * ((T - 0) / (N : ℝ)))
    rw [← Finset.sum_range_reflect (fun k ↦ (T / N) * ϕ (T - (k : ℝ) * (T / N))) N]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hcast : ((N - 1 - j : ℕ) : ℝ) = (N : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have heq : T - ((N - 1 - j : ℕ) : ℝ) * (T / N) =
        0 + ((j + 1 : ℕ) : ℝ) * ((T - 0) / (N : ℝ)) := by
      rw [hcast]; push_cast; field_simp [hN0]; ring
    rw [heq]
    simp only [sub_zero, zero_add, smul_eq_mul]
  have hsum_tend := hmain_tend.add (heatWalk_pairing_rem_tendsto F G hT)
  rw [add_zero] at hsum_tend
  refine hsum_tend.congr' (Eventually.mp (eventually_ge_atTop 1)
    (Eventually.of_forall fun N hN ↦ (heatWalk_pairing_rem_decomp F G hT.le hN).symm))

/-! ### Uniform spatial-tail estimate outside large balls -/

/-- Uniform spatial-tail estimate: for fixed `T > 0` and `δ > 0`, the pairing of
`heatWalkN (negTransposeOp d (Fin d))` and `heatWalkM` outside `Metric.ball 0 R` is `< δ` for all
large `R` and all sufficiently large `N`. -/
theorem heatWalk_pairing_tail_small {d : ℕ}
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ N in Filter.atTop,
      |∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN (negTransposeOp d (Fin d)) F T N N x ω) (heatWalkM G T N N x ω)
          ∂(rademacherMeasure N d)| < δ := by
  set AF : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖F x‖ ^ 2
  have hAF_nn : 0 ≤ AF := integral_nonneg fun _ ↦ sq_nonneg _
  set η : ℝ := δ / (2 * Real.sqrt (AF + 1))
  have hη_pos : 0 < η := by positivity
  -- Choose K > 0 so the Chebyshev probability tail (2 * d * T / K^2) * ‖G‖_2^2 < η^2 / 16
  set AG : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), ‖G x‖ ^ 2
  have hAG_nn : 0 ≤ AG := integral_nonneg fun _ ↦ sq_nonneg _
  set K : ℝ := Real.sqrt (32 * (d : ℝ) * T * (AG + 1) / η ^ 2) + 1
  have hK_pos : 0 < K := by positivity
  -- Choose n₀ ∈ ℕ so ∫ y in (ball 0 n₀)ᶜ, ‖G y‖^2 < η^2 / 16
  have htend_tail : Filter.Tendsto
      (fun n : ℕ ↦ ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))ᶜ, ‖G y‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hanti : Antitone (fun n : ℕ ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))ᶜ) := by
      intro m n hmn y hy
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy ⊢
      exact le_trans (Nat.cast_le.mpr hmn) hy
    have hinter : (⋂ n : ℕ, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))ᶜ) = ∅ := by
      ext y; simp only [Set.mem_iInter, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right,
        not_lt, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      exact exists_nat_gt ‖y‖
    have hres := MeasureTheory.tendsto_setIntegral_of_antitone
      (fun n ↦ measurableSet_ball.compl) hanti
      ⟨0, (G.memLp 2 two_ne_zero).norm.integrable_sq.integrableOn⟩
    simpa [hinter] using hres
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp htend_tail (η ^ 2 / 16) (by positivity)
  have hG_tail_n₀ : ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n₀ : ℝ))ᶜ, ‖G y‖ ^ 2 <
      η ^ 2 / 16 := by
    have h0 := hn₀ n₀ le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ sq_nonneg _)] at h0
  refine ⟨K + (n₀ : ℝ) + 1, by positivity, fun R hR ↦ ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := eLpNorm_heatWalkAvgStepErr_le G (p := 2) (by norm_num)
  have hN_err : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ C * T ^ 2 / (N : ℝ) < η / 2 := by
    have hdiv0 : Filter.Tendsto (fun N : ℕ ↦ C * T ^ 2 / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (eventually_ge_atTop 1).and ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdiv0 (η / 2) (by positivity)
    rw [eventually_atTop]
    refine ⟨N₁, fun N hN ↦ ?_⟩
    have h0 := hN₁ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
  filter_upwards [hN_err] with N ⟨hN1, hCN⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Bound second moment of S_N: ∫ ω, ‖S_N(ω)‖^2 = 2 * d * T
  have hS_L2 : ∫ ω : RademacherSpace N d,
      ‖rademacherWalk N d (Real.sqrt (2 * (T / N))) N ω‖ ^ 2 ∂(rademacherMeasure N d) =
      2 * (d : ℝ) * T := by
    have hwalk : ∀ ω : RademacherSpace N d,
        ‖rademacherWalk N d (Real.sqrt (2 * (T / N))) N ω‖ ^ 2 =
          (2 * (T / N)) * ∑ m : Fin d, (∑ k ∈ Finset.range N, rademacherSign k m ω) ^ 2 := by
      intro ω
      rw [rademacherWalk_eq_smul_sum, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact rademacherStepVec_apply_eq k ω m
    simp_rw [hwalk]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun _ _ ↦ .of_finite)]
    have hm_sq : ∀ m : Fin d,
        ∫ ω : RademacherSpace N d, (∑ k ∈ Finset.range N, rademacherSign k m ω) ^ 2
          ∂(rademacherMeasure N d) = (N : ℝ) := by
      intro m
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [integral_finsetSum _ (fun _ _ ↦ .of_finite)]
      have hdiag : ∀ k ∈ Finset.range N,
          (∫ ω : RademacherSpace N d, ∑ j ∈ Finset.range N,
            rademacherSign k m ω * rademacherSign j m ω ∂(rademacherMeasure N d)) = 1 := by
        intro k hk
        rw [integral_finsetSum _ (fun _ _ ↦ .of_finite),
          Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk' ↦ absurd hk hk')]
        · simp_rw [← sq, rademacherSign_sq (Finset.mem_range.mp hk)]
          rw [integral_const]; simp [probReal_univ]
        · have hord := rademacher_sign_orthogonal_expectation (N := N) (d := d)
            (j := k) (k := j) (m₁ := m) (m₂ := m)
            (a := fun _ ↦ 1) (b := fun _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
          simp only [hjk.symm, false_and, ↓reduceIte] at hord
          simpa using hord
      rw [Finset.sum_congr rfl hdiag]
      simp
    simp_rw [hm_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  have hM_split : ∀ ω : RademacherSpace N d,
      (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ‖heatWalkM G T N N x ω‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ‖G (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) N ω)‖ ^ 2) ^ ((1 : ℝ) / 2) +
        C * T ^ 2 / N := by
    intro ω
    set Sω := rademacherWalk N d (Real.sqrt (2 * (T / N))) N ω
    set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d) := fun x ↦ G (x + Sω)
    set err_fn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d) :=
      fun x ↦ ∑ k ∈ Finset.range N, heatWalkAvgStepErr G T N k x ω
    have hM_eq : (fun x ↦ heatWalkM G T N N x ω) = g - err_fn := by
      funext x; exact heatWalkM_final_eq G T hN1 x ω
    have h_res_eq : ∀ (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d))
        (hh : MemLp h 2 volume),
        (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖h x‖ ^ 2) ^ ((1 : ℝ) / 2) =
          (eLpNorm h 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ)).toReal :=
      fun h hh ↦ by
      have hint : IntegrableOn (fun x ↦ ‖h x‖ ^ (2 : ℝ))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ volume := by
        simpa using hh.norm.integrable_sq.integrableOn
      have hof : ENNReal.ofReal (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
            ‖h x‖ ^ (2 : ℝ)) =
          (eLpNorm h 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ)) ^
            (2 : ℝ) := by
        rw [eLpNorm_eq_eLpNorm' two_ne_zero (by simp) hh.aestronglyMeasurable.restrict,
          ENNReal.toReal_ofNat, eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul,
          one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
          ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ by positivity)]
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      have h1 := congr_arg ENNReal.toReal hof
      rw [ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ by positivity),
        ← ENNReal.toReal_rpow] at h1
      have := congr_arg (fun z : ℝ ↦ z ^ ((1 : ℝ) / 2)) h1
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel (by norm_num),
        Real.rpow_one] at this
      simpa using this
    have hg_mem : MemLp g 2 volume :=
      (G.memLp 2 two_ne_zero).comp_measurePreserving (measurePreserving_add_right volume Sω)
    have herr_mem : MemLp err_fn 2 volume := by
      refine memLp_finsetSum (Finset.range N) fun k _ ↦ ?_
      have heq : (fun x ↦ heatWalkAvgStepErr G T N k x ω) =
          fun x ↦ ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
            heatExt G (T - ((k + 1 : ℕ) : ℝ) * (T / N))
              (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω +
                Real.sqrt (2 * (T / N)) • signVec s) -
            heatExt G (T - (k : ℝ) * (T / N))
              (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) k ω) := by
        funext x; exact heatWalkAvgStepErr_apply G T N k x ω
      rw [heq]
      refine MemLp.sub ?_ (memLp_heatExt_any_time_comp_add G (by norm_num) _ _)
      refine MemLp.const_smul (memLp_finsetSum Finset.univ fun s _ ↦ ?_) ((2 : ℝ) ^ d)⁻¹
      simpa [add_assoc] using memLp_heatExt_any_time_comp_add G (by norm_num) _ _
    have hM_mem := memLp_heatWalkM G T N N ω (by norm_num : (1 : ENNReal) ≤ 2)
    rw [h_res_eq _ hM_mem, h_res_eq _ hg_mem]
    have htri := eLpNorm_sub_le
      (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ)
      (f := g) (g := err_fn) (p := 2) (by norm_num)
    have hfin_g :
        eLpNorm g 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) ≠ ⊤ :=
      (hg_mem.mono_measure Measure.restrict_le_self).eLpNorm_lt_top.ne
    have hfin_e :
        eLpNorm err_fn 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) ≠ ⊤ :=
      (herr_mem.mono_measure Measure.restrict_le_self).eLpNorm_lt_top.ne
    have hle1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_g, hfin_e⟩) htri
    rw [ENNReal.toReal_add hfin_g hfin_e, ← hM_eq] at hle1
    have herr_le :
        (eLpNorm err_fn 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ)).toReal ≤
        C * T ^ 2 / N := by
      have hmono : eLpNorm err_fn 2
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) ≤
          eLpNorm err_fn 2 volume :=
        eLpNorm_mono_measure err_fn Measure.restrict_le_self
      have htri2 : eLpNorm err_fn 2 volume ≤
          ∑ k ∈ Finset.range N, eLpNorm (fun x ↦ heatWalkAvgStepErr G T N k x ω) 2 volume := by
        have herr_sum : err_fn = ∑ k ∈ Finset.range N,
            fun x ↦ heatWalkAvgStepErr G T N k x ω := by funext x; simp [err_fn]
        rw [herr_sum]; exact eLpNorm_sum_le (by norm_num)
      have hsum_le : ∑ k ∈ Finset.range N,
            eLpNorm (fun x ↦ heatWalkAvgStepErr G T N k x ω) 2 volume ≤
          ENNReal.ofReal (C * T ^ 2 / N) := by
        calc ∑ k ∈ Finset.range N, _
            ≤ ∑ _ ∈ Finset.range N, ENNReal.ofReal (C * (T / N) ^ 2) :=
              Finset.sum_le_sum fun k hk ↦ hC hT hN1 (Finset.mem_range.mp hk) ω
          _ = ENNReal.ofReal (C * T ^ 2 / N) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
              congr 1; rw [div_pow]; field_simp [hN0]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans (htri2.trans hsum_le))).trans
        (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
    exact hle1.trans (add_le_add le_rfl herr_le)
  have hM_sq : ∀ ω : RademacherSpace N d,
      ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖heatWalkM G T N N x ω‖ ^ 2 ≤
        ((∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          ‖G (x + rademacherWalk N d (Real.sqrt (2 * (T / N))) N ω)‖ ^ 2) ^ ((1 : ℝ) / 2) +
          C * T ^ 2 / N) ^ 2 := by
    intro ω
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg
      (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ sq_nonneg _) _) (hM_split ω)
      (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ sq_nonneg _),
      one_div_mul_cancel (by norm_num), Real.rpow_one] at h1
    simpa [Real.rpow_two] using h1
  set S : RademacherSpace N d → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ rademacherWalk N d (Real.sqrt (2 * (T / N))) N ω
  have hG_omega : ∫ ω : RademacherSpace N d,
      (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2)
      ∂(rademacherMeasure N d) ≤ η ^ 2 / 8 := by
    have hpt_ω : ∀ ω : RademacherSpace N d,
        ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2 ≤
          η ^ 2 / 16 + {ω' : RademacherSpace N d | K < ‖S ω'‖}.indicator (fun _ ↦ AG) ω := by
      intro ω
      by_cases hωK : ‖S ω‖ ≤ K
      · have hsub : (fun y ↦ y - S ω) ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ⊆
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n₀ : ℝ))ᶜ := by
          intro y hy
          simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right,
            not_lt] at hy ⊢
          have htri := norm_sub_le y (S ω)
          linarith
        have heq : ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2 =
            ∫ y in (fun z ↦ z - S ω) ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
              ‖G y‖ ^ 2 := by
          rw [← integral_indicator measurableSet_ball.compl,
            ← integral_indicator ((measurable_sub_const (S ω)) measurableSet_ball.compl)]
          rw [← integral_add_right_eq_self
            (fun y ↦ ((fun z ↦ z - S ω) ⁻¹'
              (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ).indicator
              (fun z ↦ ‖G z‖ ^ 2) y) (S ω)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ
          · have hx' : x + S ω ∈ (fun z ↦ z - S ω) ⁻¹'
                (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by simpa using hx
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
          · have hx' : x + S ω ∉ (fun z ↦ z - S ω) ⁻¹'
                (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by simpa using hx
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
        have hle1 : ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2 ≤
            η ^ 2 / 16 := by
          rw [heq]
          refine (setIntegral_mono_set (G.memLp 2 two_ne_zero).norm.integrable_sq.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall hsub)).trans hG_tail_n₀.le
        have hind_nn : 0 ≤ {ω' : RademacherSpace N d | K < ‖S ω'‖}.indicator (fun _ ↦ AG) ω :=
          Set.indicator_nonneg (fun _ _ ↦ hAG_nn) _
        linarith
      · have hω_gt : K < ‖S ω‖ := lt_of_not_ge hωK
        have hind_eq : {ω' : RademacherSpace N d | K < ‖S ω'‖}.indicator (fun _ ↦ AG) ω = AG :=
          Set.indicator_of_mem hω_gt _
        have hle2 : ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2 ≤
            AG := by
          have hint_shift : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖G (x + S ω)‖ ^ 2)
              volume :=
            ((G.memLp 2 two_ne_zero).comp_measurePreserving
              (measurePreserving_add_right volume (S ω))).norm.integrable_sq
          calc ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2
              ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖G (x + S ω)‖ ^ 2 :=
                setIntegral_le_integral hint_shift (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            _ = AG := integral_add_right_eq_self (fun y ↦ ‖G y‖ ^ 2) (S ω)
        rw [hind_eq]
        linarith [sq_nonneg η]
    have hmarkov : (rademacherMeasure N d).real {ω' : RademacherSpace N d | K < ‖S ω'‖} ≤
        2 * (d : ℝ) * T / K ^ 2 := by
      have hsub_sq : {ω' : RademacherSpace N d | K < ‖S ω'‖} ⊆
          {ω' : RademacherSpace N d | K ^ 2 ≤ ‖S ω'‖ ^ 2} := by
        intro ω' hω'
        change K < ‖S ω'‖ at hω'
        exact sq_le_sq' (by linarith [norm_nonneg (S ω')]) (le_of_lt hω')
      have hmeas_mono : (rademacherMeasure N d).real {ω' : RademacherSpace N d | K < ‖S ω'‖} ≤
          (rademacherMeasure N d).real {ω' : RademacherSpace N d | K ^ 2 ≤ ‖S ω'‖ ^ 2} :=
        measureReal_mono hsub_sq
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := rademacherMeasure N d)
        (f := fun ω' ↦ ‖S ω'‖ ^ 2) (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (.of_finite) (K ^ 2)
      rw [hS_L2] at hmk
      have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK_pos
      have hmk' : (rademacherMeasure N d).real {ω' : RademacherSpace N d | K ^ 2 ≤ ‖S ω'‖ ^ 2} ≤
          2 * (d : ℝ) * T / K ^ 2 := (le_div_iff₀' hK2).mpr hmk
      exact hmeas_mono.trans hmk'
    have hK_sq_ge : 32 * (d : ℝ) * T * (AG + 1) / η ^ 2 ≤ K ^ 2 := by
      have hsqrt_le : Real.sqrt (32 * (d : ℝ) * T * (AG + 1) / η ^ 2) ≤ K := by
        dsimp [K]; linarith
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have htail_bd : (rademacherMeasure N d).real {ω' : RademacherSpace N d | K < ‖S ω'‖} * AG ≤
        η ^ 2 / 16 := by
      have h1 : 2 * (d : ℝ) * T / K ^ 2 * AG ≤ η ^ 2 / 16 := by
        have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK_pos
        have hmul : 2 * (d : ℝ) * T * AG ≤ (η ^ 2 / 16) * K ^ 2 := by
          have h2 : 32 * (d : ℝ) * T * (AG + 1) ≤ η ^ 2 * K ^ 2 :=
            ((div_le_iff₀ (sq_pos_of_pos hη_pos)).mp hK_sq_ge).trans_eq (mul_comm _ _)
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hT.le) (by norm_num : (0 : ℝ) ≤ 2)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hK2]
        linarith
      exact (mul_le_mul_of_nonneg_right hmarkov hAG_nn).trans h1
    calc ∫ ω : RademacherSpace N d,
          (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2)
          ∂(rademacherMeasure N d)
        ≤ ∫ ω : RademacherSpace N d,
            (η ^ 2 / 16 + {ω' : RademacherSpace N d | K < ‖S ω'‖}.indicator (fun _ ↦ AG) ω)
            ∂(rademacherMeasure N d) :=
          integral_mono (.of_finite) (.of_finite) hpt_ω
      _ = (∫ _ : RademacherSpace N d, η ^ 2 / 16 ∂(rademacherMeasure N d)) +
            ∫ ω : RademacherSpace N d,
              {ω' : RademacherSpace N d | K < ‖S ω'‖}.indicator (fun _ ↦ AG) ω
              ∂(rademacherMeasure N d) :=
          integral_add (.of_finite) (.of_finite)
      _ = η ^ 2 / 16 + (rademacherMeasure N d).real {ω' : RademacherSpace N d | K < ‖S ω'‖} *
            AG := by
          rw [integral_const, probReal_univ, one_smul, integral_indicator .of_discrete,
            setIntegral_const, smul_eq_mul]
      _ ≤ η ^ 2 / 16 + η ^ 2 / 16 := add_le_add le_rfl htail_bd
      _ = η ^ 2 / 8 := by ring
  have hM_L2_tail :
      ∫ ω : RademacherSpace N d,
        (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖heatWalkM G T N N x ω‖ ^ 2)
        ∂(rademacherMeasure N d) < η ^ 2 := by
    have hpt2 : ∀ ω : RademacherSpace N d,
        ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖heatWalkM G T N N x ω‖ ^ 2 ≤
          2 * (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2) +
            2 * (C * T ^ 2 / N) ^ 2 := fun ω ↦ by
      have h_sq_le : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      refine (hM_sq ω).trans ((h_sq_le _ _).trans_eq ?_)
      rw [← Real.rpow_two,
        ← Real.rpow_mul (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ sq_nonneg _),
        one_div_mul_cancel (by norm_num), Real.rpow_one]
    calc ∫ ω : RademacherSpace N d,
          (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖heatWalkM G T N N x ω‖ ^ 2)
          ∂(rademacherMeasure N d)
        ≤ ∫ ω : RademacherSpace N d,
            (2 * (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2) +
              2 * (C * T ^ 2 / N) ^ 2) ∂(rademacherMeasure N d) :=
          integral_mono (.of_finite) (.of_finite) hpt2
      _ = 2 * (∫ ω : RademacherSpace N d,
            (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖G (x + S ω)‖ ^ 2)
            ∂(rademacherMeasure N d)) + 2 * (C * T ^ 2 / N) ^ 2 := by
          rw [integral_add (.of_finite) (.of_finite), integral_const_mul, integral_const,
            probReal_univ, one_smul]
      _ ≤ 2 * (η ^ 2 / 8) + 2 * (C * T ^ 2 / N) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hG_omega (by norm_num)) le_rfl
      _ < 2 * (η ^ 2 / 8) + 2 * (η / 2) ^ 2 := by
          have hsq_lt : (C * T ^ 2 / (N : ℝ)) ^ 2 < (η / 2) ^ 2 :=
            pow_lt_pow_left₀ hCN (by positivity) (by norm_num)
          linarith
      _ = 3 / 4 * η ^ 2 := by ring
      _ < η ^ 2 := by nlinarith [sq_pos_of_pos hη_pos]
  let Φ := negTransposeOp d (Fin d)
  have hint_N2 : ∀ ω : RademacherSpace N d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖heatWalkN Φ F T N N x ω‖ ^ 2) volume :=
    fun ω ↦ (memLp_heatWalkN Φ F T N N ω (by norm_num : (1 : ENNReal) ≤ 2)).norm.integrable_sq
  have hint_M2 : ∀ ω : RademacherSpace N d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖heatWalkM G T N N x ω‖ ^ 2) volume :=
    fun ω ↦ (memLp_heatWalkM G T N N ω (by norm_num : (1 : ENNReal) ≤ 2)).norm.integrable_sq
  have hint_NM : ∀ ω : RademacherSpace N d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖) volume := fun ω ↦
    (memLp_heatWalkN Φ F T N N ω (by norm_num : (1 : ENNReal) ≤ 2)).norm.integrable_mul
      (memLp_heatWalkM G T N N ω (by norm_num : (1 : ENNReal) ≤ 2)).norm
  have hint_inner_x : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ ω : RademacherSpace N d,
        inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ volume := by
    have hfin : (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ ω : RademacherSpace N d,
            inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)) =
        fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) := by
      ext x; rw [integral_fintype .of_finite]; rfl
    rw [IntegrableOn, hfin]
    refine integrable_finsetSum Finset.univ fun ω _ ↦ ?_
    exact (memLp_integrable_inner
      (memLp_heatWalkN Φ F T N N ω (by norm_num : (1 : ENNReal) ≤ 2))
      (memLp_heatWalkM G T N N ω (by norm_num : (1 : ENNReal) ≤ 2))).integrableOn.const_mul _
  have hint_norm_x : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ ω : RademacherSpace N d,
        ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖ ∂(rademacherMeasure N d))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ volume := by
    have hfin : (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ ω : RademacherSpace N d,
            ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖ ∂(rademacherMeasure N d)) =
        fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
          (‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖) := by
      ext x; rw [integral_fintype .of_finite]; rfl
    rw [IntegrableOn, hfin]
    exact integrable_finsetSum Finset.univ fun ω _ ↦ (hint_NM ω).integrableOn.const_mul _
  have hN_L2_tail :
      ∫ ω : RademacherSpace N d,
        (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖heatWalkN Φ F T N N x ω‖ ^ 2)
        ∂(rademacherMeasure N d) ≤ AF := by
    have hswap : ∫ ω : RademacherSpace N d,
          (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖heatWalkN Φ F T N N x ω‖ ^ 2)
          ∂(rademacherMeasure N d) =
        ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          ∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d) := by
      have hfin : (fun x : EuclideanSpace ℝ (Fin d) ↦
            ∫ ω : RademacherSpace N d,
              ‖heatWalkN Φ F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d)) =
          fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
            ‖heatWalkN Φ F T N N x ω‖ ^ 2 := by
        ext x; rw [integral_fintype .of_finite]; rfl
      rw [hfin, integral_finsetSum Finset.univ (fun ω _ ↦ (hint_N2 ω).integrableOn.const_mul _),
        integral_fintype .of_finite]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [integral_const_mul]; rfl
    have hint_N_tot : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d))
        volume := by
      have hfin : (fun x : EuclideanSpace ℝ (Fin d) ↦
            ∫ ω : RademacherSpace N d,
              ‖heatWalkN Φ F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d)) =
          fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
            ‖heatWalkN Φ F T N N x ω‖ ^ 2 := by
        ext x; rw [integral_fintype .of_finite]; rfl
      rw [hfin]
      exact integrable_finsetSum Finset.univ fun ω _ ↦ (hint_N2 ω).const_mul _
    rw [hswap]
    calc ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          ∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d)
        ≤ ∫ x : EuclideanSpace ℝ (Fin d),
            ∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ 2 ∂(rademacherMeasure N d) :=
          setIntegral_le_integral hint_N_tot
            (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      _ ≤ AF := heatWalkN_L2_bound F hT.le N
  set c : ℝ := η / Real.sqrt (AF + 1)
  have hc_pos : 0 < c := by positivity
  have hswap_NM : ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ∫ ω : RademacherSpace N d,
          ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖ ∂(rademacherMeasure N d) =
      ∫ ω : RademacherSpace N d,
        (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖) ∂(rademacherMeasure N d) := by
    have hfin : (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ ω : RademacherSpace N d,
            ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖ ∂(rademacherMeasure N d)) =
        fun x ↦ ∑ ω : RademacherSpace N d, (rademacherMeasure N d).real {ω} *
          (‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖) := by
      ext x; rw [integral_fintype .of_finite]; rfl
    rw [hfin, integral_finsetSum Finset.univ (fun ω _ ↦ (hint_NM ω).integrableOn.const_mul _),
      integral_fintype .of_finite]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [integral_const_mul]; rfl
  have hpt_young : ∀ (ω : RademacherSpace N d) (x : EuclideanSpace ℝ (Fin d)),
      ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖ ≤
        (c / 2) * ‖heatWalkN Φ F T N N x ω‖ ^ 2 + (1 / (2 * c)) * ‖heatWalkM G T N N x ω‖ ^ 2 := by
    intro ω x
    have h2 : 2 * c * (‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖) ≤
        c ^ 2 * ‖heatWalkN Φ F T N N x ω‖ ^ 2 + ‖heatWalkM G T N N x ω‖ ^ 2 := by
      nlinarith [sq_nonneg (c * ‖heatWalkN Φ F T N N x ω‖ - ‖heatWalkM G T N N x ω‖)]
    calc ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖
        = (2 * c * (‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖)) / (2 * c) := by
          field_simp [hc_pos.ne']
      _ ≤ (c ^ 2 * ‖heatWalkN Φ F T N N x ω‖ ^ 2 + ‖heatWalkM G T N N x ω‖ ^ 2) / (2 * c) :=
          div_le_div_of_nonneg_right h2 (by positivity)
      _ = (c / 2) * ‖heatWalkN Φ F T N N x ω‖ ^ 2 +
            (1 / (2 * c)) * ‖heatWalkM G T N N x ω‖ ^ 2 := by
          field_simp [hc_pos.ne']
  have hω_young : ∀ ω : RademacherSpace N d,
      ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖ ≤
      (c / 2) * (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          ‖heatWalkN Φ F T N N x ω‖ ^ 2) +
        (1 / (2 * c)) * (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          ‖heatWalkM G T N N x ω‖ ^ 2) := by
    intro ω
    have hint_sum : IntegrableOn (fun x ↦
        (c / 2) * ‖heatWalkN Φ F T N N x ω‖ ^ 2 +
          (1 / (2 * c)) * ‖heatWalkM G T N N x ω‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ volume := by
      change Integrable ((fun x ↦ (c / 2) * ‖heatWalkN Φ F T N N x ω‖ ^ 2) +
        (fun x ↦ (1 / (2 * c)) * ‖heatWalkM G T N N x ω‖ ^ 2))
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ)
      exact ((hint_N2 ω).integrableOn.const_mul (c / 2)).add
        ((hint_M2 ω).integrableOn.const_mul (1 / (2 * c)))
    calc ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖
        ≤ ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
            ((c / 2) * ‖heatWalkN Φ F T N N x ω‖ ^ 2 +
              (1 / (2 * c)) * ‖heatWalkM G T N N x ω‖ ^ 2) :=
          setIntegral_mono_on (hint_NM ω).integrableOn hint_sum measurableSet_ball.compl
            (fun x _ ↦ hpt_young ω x)
      _ = (c / 2) * (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
            ‖heatWalkN Φ F T N N x ω‖ ^ 2) +
          (1 / (2 * c)) * (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
            ‖heatWalkM G T N N x ω‖ ^ 2) := by
          rw [integral_add ((hint_N2 ω).integrableOn.const_mul _)
            ((hint_M2 ω).integrableOn.const_mul _), integral_const_mul, integral_const_mul]
  calc |∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)|
      ≤ ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          |∫ ω : RademacherSpace N d,
            inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          ∫ ω : RademacherSpace N d,
            ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖ ∂(rademacherMeasure N d) := by
        refine setIntegral_mono_on hint_inner_x.abs hint_norm_x measurableSet_ball.compl
          fun x _ ↦ ?_
        refine abs_integral_le_integral_abs.trans (integral_mono (.of_finite) (.of_finite)
          fun ω ↦ ?_)
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _
    _ = ∫ ω : RademacherSpace N d,
          (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
            ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖) ∂(rademacherMeasure N d) :=
        hswap_NM
    _ ≤ ∫ ω : RademacherSpace N d,
          ((c / 2) * (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
              ‖heatWalkN Φ F T N N x ω‖ ^ 2) +
            (1 / (2 * c)) * (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
              ‖heatWalkM G T N N x ω‖ ^ 2)) ∂(rademacherMeasure N d) :=
        integral_mono (.of_finite) (.of_finite) hω_young
    _ = (c / 2) * (∫ ω : RademacherSpace N d,
          (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖heatWalkN Φ F T N N x ω‖ ^ 2)
          ∂(rademacherMeasure N d)) +
        (1 / (2 * c)) * (∫ ω : RademacherSpace N d,
          (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖heatWalkM G T N N x ω‖ ^ 2)
          ∂(rademacherMeasure N d)) := by
        rw [integral_add (.of_finite) (.of_finite), integral_const_mul, integral_const_mul]
    _ < (c / 2) * (AF + 1) + (1 / (2 * c)) * η ^ 2 := by
        have h1 : (c / 2) * (∫ ω : RademacherSpace N d,
              (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
                ‖heatWalkN Φ F T N N x ω‖ ^ 2) ∂(rademacherMeasure N d)) < (c / 2) * (AF + 1) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hN_L2_tail (by linarith)) (by positivity)
        have h2 : (1 / (2 * c)) * (∫ ω : RademacherSpace N d,
              (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
                ‖heatWalkM G T N N x ω‖ ^ 2) ∂(rademacherMeasure N d)) < (1 / (2 * c)) * η ^ 2 :=
          mul_lt_mul_of_pos_left hM_L2_tail (by positivity)
        linarith
    _ = δ / 2 := by
        have hsq_pos : 0 < Real.sqrt (AF + 1) := Real.sqrt_pos.mpr (by linarith)
        dsimp [c, η]
        field_simp [hsq_pos.ne', hδ.ne']
        rw [Real.sq_sqrt (by linarith)]; ring
    _ < δ := half_lt_self hδ

end PaperLib.HarmonicAnalysis

end

end

