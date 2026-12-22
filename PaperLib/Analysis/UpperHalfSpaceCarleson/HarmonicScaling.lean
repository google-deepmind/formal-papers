module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicInterior

import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Harmonic Vertical-Shift Stability, Isotropic Dilation Scaling, and Bloch Equivalence

This module proves vertical-shift stability of `H^{α, 2}`, exact isotropic dilation scaling of
`H^{α, 2}`, `ℋ^{α, 2}`, and `HB`, monotonicity `ℋ^{γ, 2} ⊆ ℋ^{α, 2}` for `γ ≤ α`, and the
unconditional harmonic Bloch equivalence `HB = ℋ^{β, 2}` for every `β > 0`.

## Main declarations

* `MeasureTheory.isHarmonicOnUpperHalfSpace_shift`,
  `MeasureTheory.totalGradNormSq_shift`,
  `MeasureTheory.harmonicCarlesonSeminorm_shift_le`.
* `MeasureTheory.harmonicCarlesonSeminorm_isotropicDilation`,
  `MeasureTheory.scaledHarmonicCarlesonSeminorm_isotropicDilation`,
  `MeasureTheory.harmonicBlochSeminorm_isotropicDilation`.
* `MeasureTheory.scaledHarmonicCarlesonSeminorm_le_of_le`,
  `MeasureTheory.scaledHarmonicCarlesonSeminorm_le_harmonicBlochSeminorm`,
  `MeasureTheory.harmonicBlochSeminorm_le_scaledHarmonicCarlesonSeminorm`,
  `MeasureTheory.memScaledHarmonicCarleson_iff_memHarmonicBloch`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma ennrpow_sq_half_hs (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_neg_mul_rpow_hs {r a : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal (r ^ a) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, ENNReal.ofReal_one]

private lemma ofReal_rpow_half_eq_sqrt_hs {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

private lemma withLp_prod_ext_hs {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

/-! ### 1. Vertical-shift stability and exact isotropic dilation scaling
(`lem:uhc-harmonic-interior`(iii), `thm:uhc-scaled-harmonic`(i)) -/

section ShiftAndDilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Vertical translation preserves harmonicity on the upper half-space. -/
theorem isHarmonicOnUpperHalfSpace_shift {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IsHarmonicOnUpperHalfSpace (fun x t ↦ u x (t + δ)) := by
  intro z hz
  set v : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), δ)
  have hshift : toUpperHalfSpace (fun x t ↦ u x (t + δ)) =
      fun w ↦ toUpperHalfSpace u (w + v) := by
    ext w
    rw [toUpperHalfSpace_apply, toUpperHalfSpace_apply]
    simp [v]
  rw [hshift]
  have hz' : z + v ∈ upperHalfSpaceSet E := by
    change 0 < z.snd + δ; linarith [show 0 < z.snd from hz]
  obtain ⟨hcd, hlap⟩ := hu (z + v) hz'
  refine ⟨hcd.comp z (contDiffAt_id.add contDiffAt_const), ?_⟩
  have hev : ∀ᶠ w in 𝓝 z, Δ (toUpperHalfSpace u) (w + v) = 0 :=
    (continuous_id.add continuous_const).continuousAt.tendsto.eventually hlap
  filter_upwards [hev] with w hw
  have hlap_tr : Δ (fun y ↦ toUpperHalfSpace u (y + v)) w = Δ (toUpperHalfSpace u) (w + v) :=
    congrFun (TauCeti.laplacian_comp_add_right (toUpperHalfSpace u) v) w
  exact hlap_tr.trans hw

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem totalGradNormSq_shift (u : E → ℝ → ℝ) (δ : ℝ) (x : E) (t : ℝ) :
    totalGradNormSq (fun y s ↦ u y (s + δ)) x t = totalGradNormSq u x (t + δ) := by
  have hshift : toUpperHalfSpace (fun y s ↦ u y (s + δ)) =
      fun w ↦ toUpperHalfSpace u (w + WithLp.toLp 2 ((0 : E), δ)) := by
    ext w
    rw [toUpperHalfSpace_apply, toUpperHalfSpace_apply]
    simp
  rw [totalGradNormSq_def, totalGradNormSq_def, hshift, fderiv_comp_add_right]
  have : WithLp.toLp 2 (x, t) + WithLp.toLp 2 ((0 : E), δ) = WithLp.toLp 2 (x, t + δ) :=
    withLp_prod_ext_hs (by simp) (by simp)
  rw [this]

/-- **Vertical-shift stability of `H^{α, 2}`** ( (iii)):
for `α < 1`, `u` harmonic on `E × (0, ∞)`, and `δ > 0`,
`‖u(·, · + δ)‖_{H^{α, 2}} ≤ C(E, α) ‖u‖_{H^{α, 2}}` with `C(E, α)` independent of `δ`.
-/
theorem harmonicCarlesonSeminorm_shift_le {α : ℝ} (hα : α < 1) {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) {δ : ℝ} (hδ : 0 < δ) :
    harmonicCarlesonSeminorm α (fun x t ↦ u x (t + δ)) ≤
      ENNReal.ofReal (Real.sqrt (max ((2 : ℝ) ^ (2 * α + (finrank ℝ E : ℝ)))
        (volume.real (ball (0 : E) 1) / 2 *
          ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 2 * α + 2) /
            volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))))) *
        harmonicCarlesonSeminorm α u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set C1 : ℝ := (2 : ℝ) ^ (2 * α + n)
  set C2 : ℝ := volume.real (ball (0 : E) 1) / 2 *
    ((2 : ℝ) ^ (2 * n + 2 * α + 2) / volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))
  set C : ℝ := max C1 C2
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left C1 C2)
  suffices hsq : harmonicCarlesonSeminorm α (fun x t ↦ u x (t + δ)) ^ 2 ≤
      ENNReal.ofReal C * harmonicCarlesonSeminorm α u ^ 2 by
    have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [ennrpow_sq_half_hs, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_hs,
      ofReal_rpow_half_eq_sqrt_hs hC0] at hr
    exact hr
  rw [harmonicCarlesonSeminorm_sq_le_iff]
  intro x₀ r hr
  by_cases hδr : δ ≤ r
  · have hinner (x : E) : ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (fun y s ↦ u y (s + δ)) x t * t) ≤
        ∫⁻ s in Ioo (0 : ℝ) (2 * r), ENNReal.ofReal (totalGradNormSq u x s * s) := by
      have hsub : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq u x (t + δ) * t) ≤
          ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq u x (t + δ) * (t + δ)) :=
        setLIntegral_mono' measurableSet_Ioo fun t _ ↦
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith)
            (totalGradNormSq_nonneg u x (t + δ)))
      have hchg : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq u x (t + δ) * (t + δ)) =
          ∫⁻ s in Ioo δ (r + δ), ENNReal.ofReal (totalGradNormSq u x s * s) := by
        have h1 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun s ↦ (Ioo δ (r + δ)).indicator
            (fun τ ↦ ENNReal.ofReal (totalGradNormSq u x τ * τ)) s) δ
        rw [lintegral_indicator measurableSet_Ioo] at h1
        rw [← h1, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Ioo (0 : ℝ) r
        · have ht' : t + δ ∈ Ioo δ (r + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          simp [ht, ht']
        · have ht' : t + δ ∉ Ioo δ (r + δ) := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
          simp [ht, ht']
      calc ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq (fun y s ↦ u y (s + δ)) x t * t)
        _ = ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq u x (t + δ) * t) :=
            setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [totalGradNormSq_shift]
        _ ≤ ∫⁻ s in Ioo δ (r + δ), ENNReal.ofReal (totalGradNormSq u x s * s) := hchg ▸ hsub
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) (2 * r), ENNReal.ofReal (totalGradNormSq u x s * s) :=
            lintegral_mono_set (Ioo_subset_Ioo hδ.le (by linarith))
    have hbox : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (fun y s ↦ u y (s + δ)) x t * t) ≤
        ∫⁻ x in ball x₀ (2 * r), ∫⁻ s in Ioo (0 : ℝ) (2 * r),
          ENNReal.ofReal (totalGradNormSq u x s * s) :=
      (setLIntegral_mono' measurableSet_ball fun x _ ↦ hinner x).trans
        (lintegral_mono_set (ball_subset_ball (by linarith)))
    have hpow : ENNReal.ofReal (r ^ (-(2 * α + n))) =
        ENNReal.ofReal C1 * ENNReal.ofReal ((2 * r) ^ (-(2 * α + n))) := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hr.le, ← mul_assoc,
        show C1 * (2 : ℝ) ^ (-(2 * α + n)) = 1 by
          dsimp [C1]; rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero], one_mul]
    calc ENNReal.ofReal (r ^ (-(2 * α + n))) * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (fun y s ↦ u y (s + δ)) x t * t)
      _ ≤ ENNReal.ofReal C1 * (ENNReal.ofReal ((2 * r) ^ (-(2 * α + n))) *
            ∫⁻ x in ball x₀ (2 * r), ∫⁻ s in Ioo (0 : ℝ) (2 * r),
              ENNReal.ofReal (totalGradNormSq u x s * s)) := by
          rw [hpow, mul_assoc]; exact mul_le_mul_right (mul_le_mul_right hbox _) _
      _ ≤ ENNReal.ofReal C * harmonicCarlesonSeminorm α u ^ 2 :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C1 C2))
            (le_harmonicCarlesonSeminorm_sq x₀ (by positivity))
  · have hδr' : r < δ := lt_of_not_ge hδr
    set K : ℝ := (2 : ℝ) ^ (2 * n + 2 * α + 2) / volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
    have hK0 : 0 ≤ K := by positivity
    have hpt (x : E) {t : ℝ} (ht : 0 < t) :
        ENNReal.ofReal (totalGradNormSq (fun y s ↦ u y (s + δ)) x t) ≤
          ENNReal.ofReal (K * δ ^ (2 * (α - 1))) * harmonicCarlesonSeminorm α u ^ 2 := by
      rw [totalGradNormSq_shift]
      have hbd := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hu x
        (show 0 < t + δ by linarith)
      have hsq' := pow_le_pow_left hbd 2
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (totalGradNormSq_nonneg _ _ _),
        mul_pow, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hK0,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (by linarith) _),
        ← ENNReal.ofReal_mul hK0] at hsq'
      refine hsq'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ hK0)) _)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith),
        show (α - 1) * ((2 : ℕ) : ℝ) = 2 * (α - 1) by simp; ring]
      exact Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by linarith)
    have htime (x : E) : ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (fun y s ↦ u y (s + δ)) x t * t) ≤
        ENNReal.ofReal (r ^ 2 / 2 * (K * δ ^ (2 * (α - 1)))) *
          harmonicCarlesonSeminorm α u ^ 2 := by
      have ht_int : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal t = ENNReal.ofReal (r ^ 2 / 2) := by
        have hint : IntegrableOn (fun t : ℝ ↦ t) (Ioo 0 r) volume :=
          (continuousOn_id.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦ ht.1.le),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
          integral_id]
        ring_nf
      calc ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq (fun y s ↦ u y (s + δ)) x t * t)
        _ = ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq (fun y s ↦ u y (s + δ)) x t) *
              ENNReal.ofReal t :=
            setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦
              ENNReal.ofReal_mul (totalGradNormSq_nonneg _ _ _)
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) r,
              (ENNReal.ofReal (K * δ ^ (2 * (α - 1))) * harmonicCarlesonSeminorm α u ^ 2) *
                ENNReal.ofReal t :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦ mul_le_mul_left (hpt x ht.1) _
        _ = (ENNReal.ofReal (K * δ ^ (2 * (α - 1))) * harmonicCarlesonSeminorm α u ^ 2) *
              ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal t :=
            lintegral_const_mul _ ENNReal.measurable_ofReal
        _ = ENNReal.ofReal (r ^ 2 / 2 * (K * δ ^ (2 * (α - 1)))) *
              harmonicCarlesonSeminorm α u ^ 2 := by
            rw [ht_int, mul_right_comm, mul_comm (ENNReal.ofReal (K * _)),
              ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (r ^ (-(2 * α + n))) * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (fun y s ↦ u y (s + δ)) x t * t)
      _ ≤ ENNReal.ofReal (r ^ (-(2 * α + n))) * (volume (ball x₀ r) *
            (ENNReal.ofReal (r ^ 2 / 2 * (K * δ ^ (2 * (α - 1)))) *
              harmonicCarlesonSeminorm α u ^ 2)) := by
          refine mul_le_mul_right ?_ _
          calc _ ≤ ∫⁻ _ in ball x₀ r,
                    ENNReal.ofReal (r ^ 2 / 2 * (K * δ ^ (2 * (α - 1)))) *
                      harmonicCarlesonSeminorm α u ^ 2 :=
                setLIntegral_mono' measurableSet_ball fun x _ ↦ htime x
            _ = _ := by rw [setLIntegral_const, mul_comm]
      _ = ENNReal.ofReal (C2 * (r / δ) ^ (2 * (1 - α))) * harmonicCarlesonSeminorm α u ^ 2 := by
          rw [Measure.addHaar_ball_of_pos volume x₀ hr, ← Real.rpow_natCast r,
            ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
            ← measureReal_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hpow : r ^ (-(2 * α + n)) * r ^ n * (r ^ 2 * δ ^ (2 * (α - 1))) =
              (r / δ) ^ (2 * (1 - α)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity), Real.inv_rpow hδ.le,
              ← Real.rpow_neg hδ.le, ← Real.rpow_natCast r 2, Nat.cast_ofNat]
            calc r ^ (-(2 * α + n)) * r ^ n * (r ^ (2 : ℝ) * δ ^ (2 * (α - 1)))
              _ = (r ^ (-(2 * α + n)) * r ^ n * r ^ (2 : ℝ)) * δ ^ (2 * (α - 1)) := by ring
              _ = r ^ (-(2 * α + n) + n + 2) * δ ^ (2 * (α - 1)) := by
                  rw [← Real.rpow_add hr, ← Real.rpow_add hr]
              _ = r ^ (2 * (1 - α)) * δ ^ (-(2 * (1 - α))) := by congr 2 <;> ring
          dsimp [C2]
          calc r ^ (-(2 * α + n)) * r ^ n * volume.real (ball (0 : E) 1) *
                (r ^ 2 / 2 * (K * δ ^ (2 * (α - 1))))
            _ = volume.real (ball (0 : E) 1) / 2 * K *
                  (r ^ (-(2 * α + n)) * r ^ n * (r ^ 2 * δ ^ (2 * (α - 1)))) := by ring
            _ = volume.real (ball (0 : E) 1) / 2 * K * (r / δ) ^ (2 * (1 - α)) := by rw [hpow]
      _ ≤ ENNReal.ofReal C * harmonicCarlesonSeminorm α u ^ 2 := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hrδ : (r / δ) ^ (2 * (1 - α)) ≤ 1 :=
            Real.rpow_le_one (by positivity) ((div_le_one hδ).mpr hδr'.le) (by linarith)
          exact (mul_le_of_le_one_right (by positivity) hrδ).trans (le_max_right C1 C2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma totalGradNormSq_isotropicDilation (u : E → ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (x : E) (t : ℝ) :
    totalGradNormSq (fun y s ↦ u (c • y) (c * s)) x t =
      c ^ 2 * totalGradNormSq u (c • x) (c * t) := by
  have heq : toUpperHalfSpace (fun y s ↦ u (c • y) (c * s)) =
      fun z ↦ toUpperHalfSpace u (c • z) := by
    ext z
    rw [toUpperHalfSpace_apply, toUpperHalfSpace_apply]
    simp [smul_eq_mul]
  rw [totalGradNormSq_def, totalGradNormSq_def, heq]
  set z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t)
  have hcz : c • z = WithLp.toLp 2 (c • x, c * t) :=
    withLp_prod_ext_hs (by simp [z]) (by simp [z, smul_eq_mul])
  rw [← hcz]
  let sc : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) := c • ContinuousLinearMap.id ℝ _
  let scInv : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) := c⁻¹ • ContinuousLinearMap.id ℝ _
  by_cases hd : DifferentiableAt ℝ (toUpperHalfSpace u) (c • z)
  · have hfd : fderiv ℝ (fun w ↦ toUpperHalfSpace u (c • w)) z =
        c • fderiv ℝ (toUpperHalfSpace u) (c • z) := by
      have h1 := (hd.hasFDerivAt.comp z (sc.hasFDerivAt (x := z))).fderiv
      change fderiv ℝ (fun w ↦ toUpperHalfSpace u (c • w)) z =
        (fderiv ℝ (toUpperHalfSpace u) (c • z)).comp sc at h1
      ext v; simpa [sc] using congrArg (fun L ↦ L v) h1
    rw [hfd, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  · have hnd : ¬ DifferentiableAt ℝ (fun w ↦ toUpperHalfSpace u (c • w)) z := fun h ↦ hd <| by
      have hsc_eq : scInv (c • z) = z := by
        simp [scInv, smul_smul, mul_inv_cancel₀ hc.ne']
      have h2 := (hsc_eq.symm ▸ h).comp (c • z) (scInv.differentiableAt (x := c • z))
      have hfun : ((fun w ↦ toUpperHalfSpace u (c • w)) ∘ scInv) = toUpperHalfSpace u := by
        ext w; simp [Function.comp, scInv, smul_smul, mul_inv_cancel₀ hc.ne']
      rwa [hfun] at h2
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]; simp

private lemma lintegral_box_isotropicDilation (u : E → ℝ → ℝ) (γ : ℝ) {c : ℝ} (hc : 0 < c)
    (x₀ : E) (r : ℝ) :
    ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq (fun y s ↦ u (c • y) (c * s)) x t * t ^ γ) =
      ENNReal.ofReal (c ^ (1 - γ - (finrank ℝ E : ℝ))) *
        ∫⁻ y in ball (c • x₀) (c * r), ∫⁻ s in Ioo (0 : ℝ) (c * r),
          ENNReal.ofReal (totalGradNormSq u y s * s ^ γ) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hinner (x : E) : ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq (fun y s ↦ u (c • y) (c * s)) x t * t ^ γ) =
      ENNReal.ofReal (c ^ (1 - γ)) * ∫⁻ s in Ioo (0 : ℝ) (c * r),
        ENNReal.ofReal (totalGradNormSq u (c • x) s * s ^ γ) := by
    have hchg : ∫⁻ s in Ioo (0 : ℝ) (c * r), ENNReal.ofReal (totalGradNormSq u (c • x) s * s ^ γ) =
        ENNReal.ofReal c * ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq u (c • x) (c * t) * (c * t) ^ γ) := by
      have hmap : (volume : Measure ℝ).map (fun t : ℝ ↦ c * t) = ENNReal.ofReal c⁻¹ • volume := by
        simpa [Real.norm_of_nonneg hc.le, abs_of_pos hc, smul_eq_mul] using
          Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
      have h1 := lintegral_map_equiv (μ := (volume : Measure ℝ))
        (fun s : ℝ ↦ (Ioo (0 : ℝ) (c * r)).indicator
          (fun τ ↦ ENNReal.ofReal (totalGradNormSq u (c • x) τ * τ ^ γ)) s)
        (MeasurableEquiv.smul₀ (G₀ := ℝ) (α := ℝ) c hc.ne')
      simp only [MeasurableEquiv.coe_smul₀, smul_eq_mul] at h1
      rw [hmap, lintegral_smul_measure, lintegral_indicator measurableSet_Ioo] at h1
      have h2 : ∫⁻ t, (Ioo (0 : ℝ) (c * r)).indicator
            (fun τ ↦ ENNReal.ofReal (totalGradNormSq u (c • x) τ * τ ^ γ)) (c * t) =
          ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (totalGradNormSq u (c • x) (c * t) * (c * t) ^ γ) := by
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Ioo (0 : ℝ) r
        · have ht' : c * t ∈ Ioo (0 : ℝ) (c * r) :=
            ⟨mul_pos hc ht.1, mul_lt_mul_of_pos_left ht.2 hc⟩
          simp [ht, ht']
        · have ht' : c * t ∉ Ioo (0 : ℝ) (c * r) := fun h ↦
            ht ⟨(mul_pos_iff_of_pos_left hc).mp h.1, (mul_lt_mul_iff_right₀ hc).mp h.2⟩
          simp [ht, ht']
      rw [h2, smul_eq_mul] at h1
      have hinv : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
      calc _ = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ s in Ioo (0 : ℝ) (c * r),
                ENNReal.ofReal (totalGradNormSq u (c • x) s * s ^ γ)) := by
              rw [← mul_assoc, hinv, one_mul]
        _ = ENNReal.ofReal c * ∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (totalGradNormSq u (c • x) (c * t) * (c * t) ^ γ) := by rw [h1]
    rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [totalGradNormSq_isotropicDilation u hc x t, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hc.le ht.1.le]
    have hcpow : c ^ (1 - γ) * c * c ^ γ = c ^ 2 := by
      calc c ^ (1 - γ) * c * c ^ γ
        _ = c ^ (1 - γ) * c ^ (1 : ℝ) * c ^ γ := by rw [Real.rpow_one]
        _ = c ^ ((1 - γ) + 1 + γ) := by rw [← Real.rpow_add hc, ← Real.rpow_add hc]
        _ = c ^ (2 : ℝ) := by congr 1; ring
        _ = c ^ 2 := by rw [← Real.rpow_natCast c 2, Nat.cast_ofNat]
    calc c ^ 2 * totalGradNormSq u (c • x) (c * t) * t ^ γ
      _ = (c ^ (1 - γ) * c * c ^ γ) * totalGradNormSq u (c • x) (c * t) * t ^ γ := by rw [hcpow]
      _ = c ^ (1 - γ) * c * (totalGradNormSq u (c • x) (c * t) * (c ^ γ * t ^ γ)) := by ring
  have hspatial : ∀ F : E → ℝ≥0∞,
      ∫⁻ x in ball x₀ r, F (c • x) =
        ENNReal.ofReal (c ^ (-n)) * ∫⁻ y in ball (c • x₀) (c * r), F y := by
    intro F
    have hmap : (volume : Measure E).map (MeasurableEquiv.smul₀ c hc.ne') =
        ENNReal.ofReal (c ^ (-n)) • (volume : Measure E) := by
      have h1 := Measure.map_addHaar_smul (volume : Measure E) hc.ne'
      have h2 : ENNReal.ofReal (|c| ^ finrank ℝ E)⁻¹ = ENNReal.ofReal (c ^ (-n)) := by
        rw [abs_of_pos hc, ← Real.rpow_natCast c, Real.rpow_neg hc.le]
      simpa [MeasurableEquiv.coe_smul₀, h2] using h1
    have h1 := lintegral_map_equiv (μ := (volume : Measure E))
      (fun y ↦ (ball (c • x₀) (c * r)).indicator F y) (MeasurableEquiv.smul₀ c hc.ne')
    rw [hmap, lintegral_smul_measure, lintegral_indicator measurableSet_ball, smul_eq_mul] at h1
    rw [h1, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x ↦ ?_
    simp only [MeasurableEquiv.coe_smul₀]
    have hmem : c • x ∈ ball (c • x₀) (c * r) ↔ x ∈ ball x₀ r := by
      simp only [mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le,
        mul_lt_mul_iff_right₀ hc]
    by_cases hx : x ∈ ball x₀ r
    · simp [hx, hmem.mpr hx]
    · simp [hx, mt hmem.mp hx]
  calc ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq (fun y s ↦ u (c • y) (c * s)) x t * t ^ γ)
    _ = ∫⁻ x in ball x₀ r, ENNReal.ofReal (c ^ (1 - γ)) *
          ∫⁻ s in Ioo (0 : ℝ) (c * r), ENNReal.ofReal (totalGradNormSq u (c • x) s * s ^ γ) :=
        setLIntegral_congr_fun measurableSet_ball fun x _ ↦ hinner x
    _ = ENNReal.ofReal (c ^ (1 - γ)) * ∫⁻ x in ball x₀ r,
          ∫⁻ s in Ioo (0 : ℝ) (c * r), ENNReal.ofReal (totalGradNormSq u (c • x) s * s ^ γ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (c ^ (1 - γ)) * (ENNReal.ofReal (c ^ (-n)) *
          ∫⁻ y in ball (c • x₀) (c * r), ∫⁻ s in Ioo (0 : ℝ) (c * r),
            ENNReal.ofReal (totalGradNormSq u y s * s ^ γ)) := by
        rw [hspatial (fun y ↦ ∫⁻ s in Ioo (0 : ℝ) (c * r),
          ENNReal.ofReal (totalGradNormSq u y s * s ^ γ))]
    _ = ENNReal.ofReal (c ^ (1 - γ - n)) *
          ∫⁻ y in ball (c • x₀) (c * r), ∫⁻ s in Ioo (0 : ℝ) (c * r),
            ENNReal.ofReal (totalGradNormSq u y s * s ^ γ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hc]; ring_nf

/-- **Exact isotropic dilation scaling of `H^{α, 2}`** ( (iii)):
`‖u(λ·, λ·)‖_{H^{α, 2}} = λ^α ‖u‖_{H^{α, 2}}` for every `λ > 0` (correcting the exponent typo
`2(α - 1)` in Lemma 5(iii) of the source reference).
-/
theorem harmonicCarlesonSeminorm_isotropicDilation (α : ℝ) (u : E → ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    harmonicCarlesonSeminorm α (fun x t ↦ u (c • x) (c * t)) =
      ENNReal.ofReal (c ^ α) * harmonicCarlesonSeminorm α u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  suffices hsq : harmonicCarlesonSeminorm α (fun x t ↦ u (c • x) (c * t)) ^ 2 =
      ENNReal.ofReal (c ^ (2 * α)) * harmonicCarlesonSeminorm α u ^ 2 by
    have hr := congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ)) hsq
    simp only [ennrpow_sq_half_hs,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)] at hr
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc.le _) (by positivity),
      ← Real.rpow_mul hc.le, show 2 * α * (1 / 2 : ℝ) = α by ring] at hr
    exact hr
  have hbox (x₀ : E) {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal (r ^ (-(2 * α + n))) * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (fun y s ↦ u (c • y) (c * s)) x t * t) =
        ENNReal.ofReal (c ^ (2 * α)) * (ENNReal.ofReal ((c * r) ^ (-(2 * α + n))) *
          ∫⁻ y in ball (c • x₀) (c * r), ∫⁻ s in Ioo (0 : ℝ) (c * r),
            ENNReal.ofReal (totalGradNormSq u y s * s)) := by
    have h1 := lintegral_box_isotropicDilation u 1 hc x₀ r
    simp only [Real.rpow_one] at h1
    rw [h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.mul_rpow hc.le hr.le, ← mul_assoc, ← Real.rpow_add hc]
    change r ^ (-(2 * α + n)) * c ^ (1 - 1 - n) = c ^ (2 * α + -(2 * α + n)) * r ^ (-(2 * α + n))
    rw [mul_comm (r ^ (-(2 * α + n)))]; congr 2; ring
  apply le_antisymm
  · rw [harmonicCarlesonSeminorm_sq_le_iff]
    intro x₀ r hr
    rw [hbox x₀ hr]
    exact mul_le_mul_right (le_harmonicCarlesonSeminorm_sq (c • x₀) (mul_pos hc hr)) _
  · have hinv : ENNReal.ofReal (c ^ (2 * α)) * ENNReal.ofReal (c ^ (-(2 * α))) = 1 := by
      rw [mul_comm]; exact ofReal_rpow_neg_mul_rpow_hs hc
    have hle : harmonicCarlesonSeminorm α u ^ 2 ≤
        ENNReal.ofReal (c ^ (-(2 * α))) *
          harmonicCarlesonSeminorm α (fun x t ↦ u (c • x) (c * t)) ^ 2 := by
      rw [harmonicCarlesonSeminorm_sq_le_iff]
      intro y₀ R hR
      have hb := hbox (c⁻¹ • y₀) (r := c⁻¹ * R) (mul_pos (inv_pos.mpr hc) hR)
      rw [smul_inv_smul₀ hc.ne', mul_inv_cancel_left₀ hc.ne'] at hb
      calc ENNReal.ofReal (R ^ (-(2 * α + n))) *
            ∫⁻ y in ball y₀ R, ∫⁻ s in Ioo (0 : ℝ) R, ENNReal.ofReal (totalGradNormSq u y s * s)
        _ = ENNReal.ofReal (c ^ (-(2 * α))) * (ENNReal.ofReal (c ^ (2 * α)) *
              (ENNReal.ofReal (R ^ (-(2 * α + n))) *
                ∫⁻ y in ball y₀ R, ∫⁻ s in Ioo (0 : ℝ) R,
                  ENNReal.ofReal (totalGradNormSq u y s * s))) := by
            rw [← mul_assoc, mul_comm (ENNReal.ofReal (c ^ (-(2 * α)))), hinv, one_mul]
        _ = ENNReal.ofReal (c ^ (-(2 * α))) * (ENNReal.ofReal ((c⁻¹ * R) ^ (-(2 * α + n))) *
              ∫⁻ x in ball (c⁻¹ • y₀) (c⁻¹ * R), ∫⁻ t in Ioo (0 : ℝ) (c⁻¹ * R),
                ENNReal.ofReal (totalGradNormSq (fun y s ↦ u (c • y) (c * s)) x t * t)) := by
            rw [hb]
        _ ≤ ENNReal.ofReal (c ^ (-(2 * α))) *
              harmonicCarlesonSeminorm α (fun x t ↦ u (c • x) (c * t)) ^ 2 :=
            mul_le_mul_right (le_harmonicCarlesonSeminorm_sq (c⁻¹ • y₀) (by positivity)) _
    calc ENNReal.ofReal (c ^ (2 * α)) * harmonicCarlesonSeminorm α u ^ 2
      _ ≤ ENNReal.ofReal (c ^ (2 * α)) * (ENNReal.ofReal (c ^ (-(2 * α))) *
            harmonicCarlesonSeminorm α (fun x t ↦ u (c • x) (c * t)) ^ 2) :=
          mul_le_mul_right hle _
      _ = harmonicCarlesonSeminorm α (fun x t ↦ u (c • x) (c * t)) ^ 2 := by
          rw [← mul_assoc, hinv, one_mul]

/-- **Exact isotropic dilation invariance of `ℋ^{α, 2}`** ( (i)):
`‖u(λ·, λ·)‖_{ℋ^{α, 2}} = ‖u‖_{ℋ^{α, 2}}` for every `λ > 0`.
-/
theorem scaledHarmonicCarlesonSeminorm_isotropicDilation (α : ℝ) (u : E → ℝ → ℝ)
    {c : ℝ} (hc : 0 < c) :
    scaledHarmonicCarlesonSeminorm α (fun x t ↦ u (c • x) (c * t)) =
      scaledHarmonicCarlesonSeminorm α u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  suffices hsq : scaledHarmonicCarlesonSeminorm α (fun x t ↦ u (c • x) (c * t)) ^ 2 =
      scaledHarmonicCarlesonSeminorm α u ^ 2 by
    have hr := congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ)) hsq
    rwa [ennrpow_sq_half_hs, ennrpow_sq_half_hs] at hr
  have hbox (x₀ : E) {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal (r ^ (-(2 * α + n))) * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (fun y s ↦ u (c • y) (c * s)) x t * t ^ (1 + 2 * α)) =
        ENNReal.ofReal ((c * r) ^ (-(2 * α + n))) *
          ∫⁻ y in ball (c • x₀) (c * r), ∫⁻ s in Ioo (0 : ℝ) (c * r),
            ENNReal.ofReal (totalGradNormSq u y s * s ^ (1 + 2 * α)) := by
    rw [lintegral_box_isotropicDilation u (1 + 2 * α) hc x₀ r, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.mul_rpow hc.le hr.le, mul_comm (c ^ (-(2 * α + n))),
      show 1 - (1 + 2 * α) - (finrank ℝ E : ℝ) = -(2 * α + n) by dsimp [n]; ring]
  apply le_antisymm
  · rw [scaledHarmonicCarlesonSeminorm_sq_le_iff]
    intro x₀ r hr
    rw [hbox x₀ hr]
    exact le_scaledHarmonicCarlesonSeminorm_sq (c • x₀) (mul_pos hc hr)
  · rw [scaledHarmonicCarlesonSeminorm_sq_le_iff]
    intro y₀ R hR
    have hb := hbox (c⁻¹ • y₀) (r := c⁻¹ * R) (mul_pos (inv_pos.mpr hc) hR)
    rw [smul_inv_smul₀ hc.ne', mul_inv_cancel_left₀ hc.ne'] at hb
    rw [← hb]
    exact le_scaledHarmonicCarlesonSeminorm_sq (c⁻¹ • y₀) (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Exact isotropic dilation invariance of the harmonic Bloch seminorm `HB`**. -/
theorem harmonicBlochSeminorm_isotropicDilation (u : E → ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    harmonicBlochSeminorm (fun x t ↦ u (c • x) (c * t)) = harmonicBlochSeminorm u := by
  have hpt (x : E) {t : ℝ} (ht : 0 < t) :
      t * Real.sqrt (totalGradNormSq (fun y s ↦ u (c • y) (c * s)) x t) =
        (c * t) * Real.sqrt (totalGradNormSq u (c • x) (c * t)) := by
    rw [totalGradNormSq_isotropicDilation u hc x t, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]; ring
  apply le_antisymm
  · rw [harmonicBlochSeminorm_le_iff]
    intro x t ht
    rw [hpt x ht]
    exact le_harmonicBlochSeminorm (c • x) (mul_pos hc ht)
  · rw [harmonicBlochSeminorm_le_iff]
    intro y s hs
    have h1 := hpt (c⁻¹ • y) (t := c⁻¹ * s) (mul_pos (inv_pos.mpr hc) hs)
    rw [smul_inv_smul₀ hc.ne', mul_inv_cancel_left₀ hc.ne'] at h1
    rw [← h1]
    exact le_harmonicBlochSeminorm (c⁻¹ • y) (by positivity)

end ShiftAndDilation

/-! ### 2. Monotonicity chain and harmonic Bloch equivalence (`thm:uhc-scaled-harmonic`(ii)) -/

section MonotonicityAndBloch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Monotonicity of scaling-invariant harmonic Carleson seminorms**:
for `γ ≤ α`, `‖u‖_{ℋ^{α, 2}} ≤ ‖u‖_{ℋ^{γ, 2}}` ( (ii)).
-/
theorem scaledHarmonicCarlesonSeminorm_le_of_le {γ α : ℝ} (hγα : γ ≤ α) (u : E → ℝ → ℝ) :
    scaledHarmonicCarlesonSeminorm α u ≤ scaledHarmonicCarlesonSeminorm γ u := by
  suffices hsq : scaledHarmonicCarlesonSeminorm α u ^ 2 ≤ scaledHarmonicCarlesonSeminorm γ u ^ 2 by
    have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ennrpow_sq_half_hs, ennrpow_sq_half_hs] at hr
  rw [scaledHarmonicCarlesonSeminorm_sq_le_iff]
  intro x₀ r hr
  set n : ℝ := (finrank ℝ E : ℝ)
  have hfac : ENNReal.ofReal (r ^ (-(2 * α + n))) =
      ENNReal.ofReal (r ^ (-(2 * γ + n))) * ENNReal.ofReal (r ^ (2 * (γ - α))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr]; congr 2; ring
  rw [hfac, mul_assoc]
  refine (mul_le_mul_right ?_ _).trans (le_scaledHarmonicCarlesonSeminorm_sq (α := γ) x₀ hr)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htr : (t / r) ^ (2 * (α - γ)) ≤ 1 :=
    Real.rpow_le_one (div_nonneg ht.1.le hr.le) ((div_le_one hr).mpr ht.2.le) (by linarith)
  have hpow : r ^ (2 * (γ - α)) * t ^ (1 + 2 * α) =
      (t / r) ^ (2 * (α - γ)) * t ^ (1 + 2 * γ) := by
    rw [div_eq_mul_inv, Real.mul_rpow ht.1.le (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le, mul_right_comm, ← Real.rpow_add ht.1, mul_comm (t ^ _)]
    congr 1
    · congr 1; ring
    · congr 1; ring
  calc r ^ (2 * (γ - α)) * (totalGradNormSq u x t * t ^ (1 + 2 * α))
    _ = totalGradNormSq u x t * (r ^ (2 * (γ - α)) * t ^ (1 + 2 * α)) := by ring
    _ = totalGradNormSq u x t * ((t / r) ^ (2 * (α - γ)) * t ^ (1 + 2 * γ)) := by rw [hpow]
    _ ≤ totalGradNormSq u x t * (1 * t ^ (1 + 2 * γ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right htr (Real.rpow_nonneg ht.1.le _))
          (totalGradNormSq_nonneg u x t)
    _ = totalGradNormSq u x t * t ^ (1 + 2 * γ) := by rw [one_mul]

/-- **Harmonic Bloch dominates `ℋ^{β, 2}`** for every `β > 0`
( (ii)).
-/
theorem scaledHarmonicCarlesonSeminorm_le_harmonicBlochSeminorm {β : ℝ} (hβ : 0 < β)
    (u : E → ℝ → ℝ) :
    scaledHarmonicCarlesonSeminorm β u ≤
      ENNReal.ofReal (Real.sqrt (volume.real (ball (0 : E) 1) / (2 * β))) *
        harmonicBlochSeminorm u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  suffices hsq : scaledHarmonicCarlesonSeminorm β u ^ 2 ≤
      ENNReal.ofReal (ω / (2 * β)) * harmonicBlochSeminorm u ^ 2 by
    have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [ennrpow_sq_half_hs, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_hs,
      ofReal_rpow_half_eq_sqrt_hs (by positivity)] at hr
    exact hr
  rw [scaledHarmonicCarlesonSeminorm_sq_le_iff]
  intro x₀ r hr
  have hpt (x : E) {t : ℝ} (ht : 0 < t) :
      ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 + 2 * β)) ≤
        harmonicBlochSeminorm u ^ 2 * ENNReal.ofReal (t ^ (2 * β - 1)) := by
    have hbl := pow_le_pow_left (le_harmonicBlochSeminorm (u := u) x ht) 2
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow,
      Real.sq_sqrt (totalGradNormSq_nonneg u x t)] at hbl
    have hpow : totalGradNormSq u x t * t ^ (1 + 2 * β) =
        (t ^ 2 * totalGradNormSq u x t) * t ^ (2 * β - 1) := by
      have ht_add : t ^ 2 * t ^ (2 * β - 1) = t ^ (1 + 2 * β) := by
        rw [← Real.rpow_natCast t 2, Nat.cast_ofNat, ← Real.rpow_add ht]; congr 1; ring
      calc totalGradNormSq u x t * t ^ (1 + 2 * β)
        _ = totalGradNormSq u x t * (t ^ 2 * t ^ (2 * β - 1)) := by rw [ht_add]
        _ = (t ^ 2 * totalGradNormSq u x t) * t ^ (2 * β - 1) := by ring
    rw [hpow, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg t) (totalGradNormSq_nonneg u x t))]
    exact mul_le_mul_left hbl _
  have htime : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (2 * β - 1)) =
      ENNReal.ofReal (r ^ (2 * β) / (2 * β)) := by
    have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * β - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hintOn : IntegrableOn (fun t : ℝ ↦ t ^ (2 * β - 1)) (Ioo 0 r) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hint
    have hsum : 2 * β - 1 + 1 = 2 * β := by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hintOn
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith)), hsum, Real.zero_rpow (by linarith), sub_zero]
  calc ENNReal.ofReal (r ^ (-(2 * β + n))) * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq u x t * t ^ (1 + 2 * β))
    _ ≤ ENNReal.ofReal (r ^ (-(2 * β + n))) * ∫⁻ _ in ball x₀ r,
          (harmonicBlochSeminorm u ^ 2 * ENNReal.ofReal (r ^ (2 * β) / (2 * β))) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_) _
        calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) r,
                  harmonicBlochSeminorm u ^ 2 * ENNReal.ofReal (t ^ (2 * β - 1)) :=
              setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hpt x ht.1
          _ = harmonicBlochSeminorm u ^ 2 *
                ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (2 * β - 1)) :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
          _ = _ := by rw [htime]
    _ = ENNReal.ofReal (ω / (2 * β)) * harmonicBlochSeminorm u ^ 2 := by
        rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume x₀ hr, ← Real.rpow_natCast r,
          ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
          ← measureReal_def]
        have hre : ENNReal.ofReal (r ^ (-(2 * β + n))) *
            (harmonicBlochSeminorm u ^ 2 * ENNReal.ofReal (r ^ (2 * β) / (2 * β)) *
              (ENNReal.ofReal (r ^ n) * ENNReal.ofReal ω)) =
            (ENNReal.ofReal (r ^ (-(2 * β + n))) * ENNReal.ofReal (r ^ (2 * β) / (2 * β)) *
              ENNReal.ofReal (r ^ n) * ENNReal.ofReal ω) * harmonicBlochSeminorm u ^ 2 := by ring
        rw [hre]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : r ^ (-(2 * β + n)) * r ^ (2 * β) * r ^ n = 1 := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
          have : -(2 * β + n) + 2 * β + n = 0 := by ring
          rw [this, Real.rpow_zero]
        calc r ^ (-(2 * β + n)) * (r ^ (2 * β) / (2 * β)) * r ^ n * ω
          _ = (r ^ (-(2 * β + n)) * r ^ (2 * β) * r ^ n) * (ω / (2 * β)) := by ring
          _ = ω / (2 * β) := by rw [hpow, one_mul]

/-- **`ℋ^{α, 2}` dominates harmonic Bloch** for every harmonic function `u` and every `α: ℝ`
( (ii)).
-/
theorem harmonicBlochSeminorm_le_scaledHarmonicCarlesonSeminorm (α : ℝ) {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) :
    harmonicBlochSeminorm u ≤
      ENNReal.ofReal (Real.sqrt (max ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 4 * α + 2))
        ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ))) /
        volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))) *
        scaledHarmonicCarlesonSeminorm α u :=
  harmonicBlochSeminorm_le_iff.mpr fun x _ ht ↦
    norm_fderiv_upperHalfSpace_le_scaledHarmonicCarlesonSeminorm α hu x ht

/-- **Exact identification `ℋ^{β, 2} = HB`** for every `β > 0`
( (ii)).
-/
theorem memScaledHarmonicCarleson_iff_memHarmonicBloch {β : ℝ} (hβ : 0 < β) (u : E → ℝ → ℝ) :
    MemScaledHarmonicCarleson β u ↔ MemHarmonicBloch u := by
  constructor
  · rintro ⟨hu, hlt⟩
    refine ⟨hu, (harmonicBlochSeminorm_le_scaledHarmonicCarlesonSeminorm β hu).trans_lt ?_⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt
  · rintro ⟨hu, hlt⟩
    refine ⟨hu, (scaledHarmonicCarlesonSeminorm_le_harmonicBlochSeminorm hβ u).trans_lt ?_⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

end MonotonicityAndBloch

end MeasureTheory
