module

public import PaperLib.Analysis.Calculus.LiquidDrop.NewtonianBall

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.BoundedVariation.Dilation

/-!
# Pointwise Newtonian Potential, Ground-State Theory, and Specific Binding Energy

Three-dimensional potential-theoretic and variational theory for Gamow's liquid-drop model on
`EuclideanSpace ℝ (Fin 3)`:

1. **Pointwise Newtonian potential and Riesz–Talenti bathtub bound**: Bochner potential
   `newtonianPotential s x = ∫ y in s, ‖x - y‖⁻¹`, integrability on every finite-volume
   null-measurable set, connection to `PaperLib.LiquidDrop.coulombInteraction`, exact interior and
   exterior
   evaluations on open and closed balls of arbitrary center, and the sharp bathtub bound
   `newtonianPotential s x ≤ 2 * π * ballRadiusOfVolume (volume.real s) ^ 2`.
2. **Ground-state energy curve, minimizers, binary fission, and `LiquidDropConjecture`**:
   `liquidDropGroundStateENNReal V`, `liquidDropGroundState V`, `IsLiquidDropMinimizer V Ω`,
   isoperimetric and ball bounds, `V ^ (2 / 3)` scaling and monotonicity, standard Lean axioms
   strict fission
   bound `liquidDropGroundState V < ballLiquidDropOfVolume V` for `V > ballFissionMass` via two
   distant equal-volume balls, and the canonical `Prop` formulation `LiquidDropConjecture` of the
   Choksi–Peletier / Gamow liquid-drop conjecture together with conditional consequences.
3. **Specific binding energy per particle `e_*` and sharp scaling inequality**:
   `specificBindingEnergyENNReal`, `specificBindingEnergy`, positivity and explicit upper bound
   `specificBindingEnergy ≤ 3 * (9 * π / 5) ^ (1 / 3)`, the scale-invariant inequality
   `(volume.real Ω) ^ 3 ≤ (27 / (4 * specificBindingEnergy ^ 3)) * P(Ω) ^ 2 * D(Ω)`, and both sharp
   equality characterizations (up to positive dilation vs. at unit scale with virial equipartition
   `P(Ω) = 2 * D(Ω)`).

## Main declarations

* `PaperLib.LiquidDrop.newtonianPotential`,
  `PaperLib.LiquidDrop.integrableOn_inv_norm_sub_of_volume_ne_top`,
  `PaperLib.LiquidDrop.newtonianPotential_ball_of_le`,
  `PaperLib.LiquidDrop.newtonianPotential_ball_of_ge`,
  `PaperLib.LiquidDrop.newtonianPotential_closedBall_of_le`,
  `PaperLib.LiquidDrop.newtonianPotential_closedBall_of_ge`,
  `PaperLib.LiquidDrop.newtonianPotential_le_two_pi_mul_ballRadiusOfVolume_sq`,
  `PaperLib.LiquidDrop.newtonianPotential_le_two_pi_mul_sq_of_volume_eq`.
* `PaperLib.LiquidDrop.liquidDropGroundStateENNReal`, `PaperLib.LiquidDrop.liquidDropGroundState`,
  `PaperLib.LiquidDrop.IsLiquidDropMinimizer`,
  `PaperLib.LiquidDrop.liquidDropGroundState_lt_ballLiquidDropOfVolume_of_gt`,
  `PaperLib.LiquidDrop.not_isLiquidDropMinimizer_ball_of_gt`,
  `PaperLib.LiquidDrop.LiquidDropConjecture`.
* `PaperLib.LiquidDrop.specificBindingEnergyENNReal`, `PaperLib.LiquidDrop.specificBindingEnergy`,
  `PaperLib.LiquidDrop.specificBindingEnergy_pos`, `PaperLib.LiquidDrop.specificBindingEnergy_le`,
  `PaperLib.LiquidDrop.volume_real_pow_three_le_mul_perimeter_sq_coulombEnergyReal`,
  `PaperLib.LiquidDrop.volume_real_pow_three_eq_mul_perimeter_sq_coulombEnergyReal_iff`,
  `PaperLib.LiquidDrop.liquidDropEnergyReal_eq_specificBindingEnergy_mul_iff`.

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.LiquidDrop

open MeasureTheory Metric Set Filter TopologicalSpace InnerProductSpace TauCeti
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Pointwise Newtonian potential and Riesz–Talenti bathtub bound -/

section NewtonianPotential3D

/-- Pointwise Newtonian potential `∫ y in s, ‖x - y‖⁻¹` of a subset `s ⊆ ℝ³`. -/
@[expose]
def newtonianPotential (s : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y in s, ‖x - y‖⁻¹

/-- Definitional unfolding of `PaperLib.LiquidDrop.newtonianPotential`. -/
theorem newtonianPotential_def (s : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianPotential s x = ∫ y in s, ‖x - y‖⁻¹ := rfl

@[simp, grind =]
theorem newtonianPotential_empty (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianPotential ∅ x = 0 := by
  simp [newtonianPotential_def]

/-- Pointwise nonnegativity of `PaperLib.LiquidDrop.newtonianPotential`. -/
theorem newtonianPotential_nonneg (s : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ newtonianPotential s x := by
  rw [newtonianPotential_def]
  exact integral_nonneg fun _ ↦ inv_nonneg.mpr (norm_nonneg _)

/-- Congruence of `PaperLib.LiquidDrop.newtonianPotential` under almost-everywhere set equality. -/
theorem newtonianPotential_congr_ae {s t : Set (EuclideanSpace ℝ (Fin 3))}
    (hst : s =ᵐ[volume] t) (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianPotential s x = newtonianPotential t x := by
  rw [newtonianPotential_def, newtonianPotential_def, setIntegral_congr_set hst]

/-- In `ℝ³`, `y ↦ ‖x - y‖⁻¹` is Lebesgue integrable on every finite-volume null-measurable set. -/
theorem integrableOn_inv_norm_sub_of_volume_ne_top {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤) (x : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖⁻¹) s volume := by
  have hsplit : s = (s ∩ ball x 1) ∪ (s \ ball x 1) := (inter_union_sdiff s (ball x 1)).symm
  rw [hsplit]
  refine IntegrableOn.union
    ((integrableOn_inv_norm_sub_ball x x 1).mono_set inter_subset_right) ?_
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖⁻¹)
      (volume.restrict (s \ ball x 1)) :=
    ((continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) (s \ ball x 1) volume :=
    integrableOn_const ((measure_mono sdiff_subset).trans_lt hs_fin.lt_top).ne
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem₀ (hs.diff measurableSet_ball.nullMeasurableSet)] with y hy
  have hge : 1 ≤ ‖x - y‖ := by
    simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy.2
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_le_one_of_one_le₀ hge

/-- Coercion `ENNReal.ofReal (newtonianPotential s x)` as a lower Lebesgue integral on finite-volume
null-measurable sets in `ℝ³`. -/
theorem ofReal_newtonianPotential {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤) (x : EuclideanSpace ℝ (Fin 3)) :
    ENNReal.ofReal (newtonianPotential s x) = ∫⁻ y in s, (‖x - y‖ₑ)⁻¹ := by
  rw [newtonianPotential_def,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_norm_sub_of_volume_ne_top hs hs_fin x)
      (ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with y hyx
  rw [← ofReal_norm, ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm))]

/-- On any finite-volume null-measurable set `t ⊆ ℝ³`, `newtonianPotential s` is integrable. -/
theorem integrableOn_newtonianPotential {s t : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤)
    (ht : NullMeasurableSet t volume) (ht_fin : volume t ≠ ⊤) :
    IntegrableOn (newtonianPotential s) t volume := by
  let s' := toMeasurable volume s
  have hs'_m : MeasurableSet s' := measurableSet_toMeasurable volume s
  have hs'_fin : volume s' ≠ ⊤ := by rwa [measure_toMeasurable]
  have hcongr : newtonianPotential s = newtonianPotential s' := by
    ext x; exact newtonianPotential_congr_ae hs.toMeasurable_ae_eq.symm x
  rw [hcongr]
  have hm_lint : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ ∫⁻ y in s', (‖x - y‖ₑ)⁻¹ := by
    have hk : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        s'.indicator (fun y ↦ (‖p.1 - y‖ₑ)⁻¹) p.2 :=
      Measurable.indicator (continuous_fst.sub continuous_snd).eNorm.measurable.inv
        (hs'_m.preimage measurable_snd)
    simpa [lintegral_indicator hs'_m] using hk.lintegral_prod_right'
  have hm_pot : Measurable (newtonianPotential s') := by
    have heq : newtonianPotential s' = fun x ↦ (∫⁻ y in s', (‖x - y‖ₑ)⁻¹).toReal := by
      ext x
      rw [← ofReal_newtonianPotential hs'_m.nullMeasurableSet hs'_fin x,
        ENNReal.toReal_ofReal (newtonianPotential_nonneg s' x)]
    rw [heq]
    exact hm_lint.ennreal_toReal
  refine ⟨hm_pot.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (newtonianPotential_nonneg s'))]
  simp_rw [ofReal_newtonianPotential hs'_m.nullMeasurableSet hs'_fin]
  exact (coulombInteraction_ne_top ht ht_fin hs'_m.nullMeasurableSet hs'_fin).lt_top

/-- Mutual Coulomb interaction expressed as the Bochner integral of
`PaperLib.LiquidDrop.newtonianPotential`. -/
theorem setIntegral_newtonianPotential {s t : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤)
    (ht : NullMeasurableSet t volume) (ht_fin : volume t ≠ ⊤) :
    (∫ x in t, newtonianPotential s x) = (coulombInteraction t s).toReal := by
  have hint := integrableOn_newtonianPotential hs hs_fin ht ht_fin
  have hnn : 0 ≤ ∫ x in t, newtonianPotential s x :=
    integral_nonneg fun x ↦ newtonianPotential_nonneg s x
  rw [← ENNReal.toReal_ofReal hnn,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (newtonianPotential_nonneg s))]
  simp_rw [ofReal_newtonianPotential hs hs_fin]
  rfl

/-- Translation covariance of `PaperLib.LiquidDrop.newtonianPotential`. -/
theorem newtonianPotential_image_add_left (s : Set (EuclideanSpace ℝ (Fin 3)))
    (c x : EuclideanSpace ℝ (Fin 3)) :
    newtonianPotential ((c + ·) '' s) x = newtonianPotential s (x - c) := by
  rw [newtonianPotential_def, newtonianPotential_def,
    ← (measurePreserving_add_left volume c).setIntegral_preimage_emb
      (measurableEmbedding_addLeft c) (fun y ↦ ‖x - y‖⁻¹) ((c + ·) '' s),
    preimage_image_eq s (add_right_injective c)]
  congr 1 with z; congr 2; abel

private lemma ball_eq_image_add_left_zero (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    ball c R = (c + ·) '' ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
  ext y; simp only [mem_ball, mem_image, dist_eq_norm, sub_zero]
  exact ⟨fun hy ↦ ⟨y - c, by simpa using hy, by abel⟩,
    fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy]; simpa using hz⟩

/-- **Newtonian potential inside and on an open ball `ball c R` in `ℝ³`.** -/
theorem newtonianPotential_ball_of_le {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 ≤ R) (hx : ‖x - c‖ ≤ R) :
    newtonianPotential (ball c R) x = 2 * Real.pi * R ^ 2 - 2 * Real.pi / 3 * ‖x - c‖ ^ 2 := by
  rw [ball_eq_image_add_left_zero c R, newtonianPotential_image_add_left, newtonianPotential_def,
    setIntegral_ball_inv_norm_sub_of_le hR hx]

/-- **Newtonian potential outside and on an open ball `ball c R` in `ℝ³`.** -/
theorem newtonianPotential_ball_of_ge {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 ≤ R) (hx : R ≤ ‖x - c‖) :
    newtonianPotential (ball c R) x = 4 * Real.pi / 3 * R ^ 3 * ‖x - c‖⁻¹ := by
  rw [ball_eq_image_add_left_zero c R, newtonianPotential_image_add_left, newtonianPotential_def,
    setIntegral_ball_inv_norm_sub_of_ge hR hx]

/-- Exact Newtonian potential `2 * π * R ^ 2` at the center of an open ball `ball x R`. -/
@[simp, grind =]
theorem newtonianPotential_ball_self (x : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    newtonianPotential (ball x R) x = 2 * Real.pi * R ^ 2 := by
  rw [newtonianPotential_ball_of_le hR (by simp [hR])]; simp

/-- **Newtonian potential inside and on a closed ball `closedBall c R` in `ℝ³`.** -/
theorem newtonianPotential_closedBall_of_le {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 ≤ R) (hx : ‖x - c‖ ≤ R) :
    newtonianPotential (closedBall c R) x =
      2 * Real.pi * R ^ 2 - 2 * Real.pi / 3 * ‖x - c‖ ^ 2 := by
  rw [newtonianPotential_congr_ae (closedBall_ae_eq_ball_fin_three c R),
    newtonianPotential_ball_of_le hR hx]

/-- **Newtonian potential outside and on a closed ball `closedBall c R` in `ℝ³`.** -/
theorem newtonianPotential_closedBall_of_ge {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 ≤ R) (hx : R ≤ ‖x - c‖) :
    newtonianPotential (closedBall c R) x = 4 * Real.pi / 3 * R ^ 3 * ‖x - c‖⁻¹ := by
  rw [newtonianPotential_congr_ae (closedBall_ae_eq_ball_fin_three c R),
    newtonianPotential_ball_of_ge hR hx]

/-- Exact Newtonian potential `2 * π * R ^ 2` at the center of a closed ball `closedBall x R`. -/
@[simp, grind =]
theorem newtonianPotential_closedBall_self (x : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    newtonianPotential (closedBall x R) x = 2 * Real.pi * R ^ 2 := by
  rw [newtonianPotential_closedBall_of_le hR (by simp [hR])]; simp

/-- **Riesz–Talenti bathtub bound on the Newtonian potential in `ℝ³`.** Every finite-volume
null-measurable set `s ⊆ ℝ³` satisfies
`newtonianPotential s x ≤ 2 * π * ballRadiusOfVolume (volume.real s) ^ 2` for all `x ∈ ℝ³`. -/
theorem newtonianPotential_le_two_pi_mul_ballRadiusOfVolume_sq
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : NullMeasurableSet s volume)
    (hs_fin : volume s ≠ ⊤) (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianPotential s x ≤ 2 * Real.pi * ballRadiusOfVolume (volume.real s) ^ 2 := by
  let s' := toMeasurable volume s
  have hs'_m : MeasurableSet s' := measurableSet_toMeasurable volume s
  have hs'_vol : volume s' = volume s := measure_toMeasurable s
  have hs'_fin : volume s' ≠ ⊤ := hs'_vol.symm ▸ hs_fin
  have hs'_rvol : volume.real s' = volume.real s := by simp [measureReal_def, hs'_vol]
  rw [newtonianPotential_congr_ae hs.toMeasurable_ae_eq.symm x, ← hs'_rvol]
  rcases eq_or_ne (volume s') 0 with hs'0 | hs'0
  · rw [newtonianPotential_congr_ae (ae_eq_empty.mpr hs'0) x, newtonianPotential_empty]
    positivity
  have hm_pos : 0 < volume.real s' := ENNReal.toReal_pos hs'0 hs'_fin
  let R := ballRadiusOfVolume (volume.real s')
  have hR : 0 < R := ballRadiusOfVolume_pos hm_pos
  let B := ball x R
  have hB_vol : volume B = volume s' := by
    rw [volume_ball_ballRadiusOfVolume, ofReal_measureReal hs'_fin]
  have hB_rvol : volume.real B = volume.real s' := by simp [measureReal_def, hB_vol]
  have hu1 : (s' ∩ B) ∪ (s' \ B) = s' := inter_union_sdiff s' B
  have hu2 : (s' ∩ B) ∪ (B \ s') = B := by rw [inter_comm]; exact inter_union_sdiff B s'
  have hd1 : Disjoint (s' ∩ B) (s' \ B) := disjoint_inf_sdiff
  have hd2 : Disjoint (s' ∩ B) (B \ s') := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  have hv1 : volume.real (s' ∩ B) + volume.real (s' \ B) = volume.real s' := by
    rw [← measureReal_union hd1 (hs'_m.diff measurableSet_ball)
      ((measure_mono inter_subset_left).trans_lt hs'_fin.lt_top).ne
      ((measure_mono sdiff_subset).trans_lt hs'_fin.lt_top).ne, hu1]
  have hv2 : volume.real (s' ∩ B) + volume.real (B \ s') = volume.real B := by
    rw [← measureReal_union hd2 (measurableSet_ball.diff hs'_m)
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne, hu2]
  have hdiff_eq : volume.real (s' \ B) = volume.real (B \ s') := by linarith [hB_rvol]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖x - y‖⁻¹
  have hg_s : IntegrableOn g s' volume :=
    integrableOn_inv_norm_sub_of_volume_ne_top hs'_m.nullMeasurableSet hs'_fin x
  have hg_B : IntegrableOn g B volume := integrableOn_inv_norm_sub_ball x x R
  have hint_s : ∫ y in s', g y = (∫ y in s' ∩ B, g y) + ∫ y in s' \ B, g y := by
    rw [← setIntegral_union hd1 (hs'_m.diff measurableSet_ball)
      (hg_s.mono_set inter_subset_left) (hg_s.mono_set sdiff_subset), hu1]
  have hint_B : ∫ y in B, g y = (∫ y in s' ∩ B, g y) + ∫ y in B \ s', g y := by
    rw [← setIntegral_union hd2 (measurableSet_ball.diff hs'_m)
      (hg_B.mono_set inter_subset_right) (hg_B.mono_set sdiff_subset), hu2]
  have hub : ∫ y in s' \ B, g y ≤ volume.real (s' \ B) * R⁻¹ := by
    calc ∫ y in s' \ B, g y
        ≤ ∫ _ in s' \ B, R⁻¹ := setIntegral_mono_on (hg_s.mono_set sdiff_subset)
            (integrableOn_const ((measure_mono sdiff_subset).trans_lt hs'_fin.lt_top).ne)
            (hs'_m.diff measurableSet_ball) fun y hy ↦ inv_anti₀ hR
              (by simpa [B, mem_ball, dist_eq_norm, norm_sub_rev] using hy.2)
      _ = volume.real (s' \ B) * R⁻¹ := by rw [setIntegral_const, smul_eq_mul]
  have hlb : volume.real (B \ s') * R⁻¹ ≤ ∫ y in B \ s', g y := by
    calc volume.real (B \ s') * R⁻¹
        = ∫ _ in B \ s', R⁻¹ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in B \ s', g y := by
          refine setIntegral_mono_ae_restrict
            (integrableOn_const ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne)
            (hg_B.mono_set sdiff_subset) ?_
          filter_upwards [ae_restrict_mem (measurableSet_ball.diff hs'_m),
            ae_restrict_of_ae (volume.ae_ne x)] with y hy hyx
          exact inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm))
            (by simpa [dist_eq_norm, norm_sub_rev] using (mem_ball.mp hy.1).le)
  rw [hdiff_eq] at hub
  calc newtonianPotential s' x = ∫ y in s', g y := rfl
    _ ≤ ∫ y in B, g y := by linarith [hint_s, hint_B, hub, hlb]
    _ = 2 * Real.pi * R ^ 2 := newtonianPotential_ball_self x hR.le

/-- **Equal-volume ball form of the Riesz–Talenti bathtub bound.** If `s ⊆ ℝ³` is null-measurable
with `volume s = volume (ball 0 R)` (`0 ≤ R`), then `newtonianPotential s x ≤ 2 * π * R ^ 2`. -/
theorem newtonianPotential_le_two_pi_mul_sq_of_volume_eq
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : NullMeasurableSet s volume) {R : ℝ} (hR : 0 ≤ R)
    (hvol : volume s = volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R))
    (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianPotential s x ≤ 2 * Real.pi * R ^ 2 := by
  have hs_fin : volume s ≠ ⊤ := hvol ▸ measure_ball_ne_top
  have hrad : ballRadiusOfVolume (volume.real s) = R := by
    rw [measureReal_def, hvol, volume_ball_fin_three_of_nonneg 0 hR,
      ENNReal.toReal_ofReal (by positivity), ballRadiusOfVolume_four_pi_div_three_mul_cube hR]
  simpa [hrad] using newtonianPotential_le_two_pi_mul_ballRadiusOfVolume_sq hs hs_fin x

end NewtonianPotential3D

/-! ### 2. Ground-state energy curve, minimizers, binary fission, and `LiquidDropConjecture` -/

section GroundStateAndConjecture

/-- Three-dimensional Gamow ground-state energy infimum `E(V)` in `[0, ∞]` over Borel-measurable
subsets `Ω ⊆ ℝ³` of volume `ENNReal.ofReal V`. -/
@[expose]
def liquidDropGroundStateENNReal (V : ℝ) : ℝ≥0∞ :=
  ⨅ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (_ : MeasurableSet Ω)
    (_ : volume Ω = ENNReal.ofReal V), liquidDropEnergy Ω

/-- Definitional unfolding of `PaperLib.LiquidDrop.liquidDropGroundStateENNReal`. -/
theorem liquidDropGroundStateENNReal_def (V : ℝ) :
    liquidDropGroundStateENNReal V =
      ⨅ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (_ : MeasurableSet Ω)
        (_ : volume Ω = ENNReal.ofReal V), liquidDropEnergy Ω := rfl

/-- Real-valued Gamow ground-state energy profile `(liquidDropGroundStateENNReal V).toReal`. -/
@[expose]
def liquidDropGroundState (V : ℝ) : ℝ := (liquidDropGroundStateENNReal V).toReal

/-- Definitional unfolding of `PaperLib.LiquidDrop.liquidDropGroundState`. -/
theorem liquidDropGroundState_def (V : ℝ) :
    liquidDropGroundState V = (liquidDropGroundStateENNReal V).toReal := rfl

/-- Predicate expressing that `Ω ⊆ ℝ³` minimizes `PaperLib.LiquidDrop.liquidDropEnergy` at volume
`V`. -/
@[expose]
def IsLiquidDropMinimizer (V : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  MeasurableSet Ω ∧ volume Ω = ENNReal.ofReal V ∧
    liquidDropEnergy Ω = liquidDropGroundStateENNReal V

/-- Definitional unfolding of `PaperLib.LiquidDrop.IsLiquidDropMinimizer`. -/
theorem isLiquidDropMinimizer_def (V : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsLiquidDropMinimizer V Ω = (MeasurableSet Ω ∧ volume Ω = ENNReal.ofReal V ∧
      liquidDropEnergy Ω = liquidDropGroundStateENNReal V) := rfl

@[grind =]
theorem isLiquidDropMinimizer_iff {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    IsLiquidDropMinimizer V Ω ↔ MeasurableSet Ω ∧ volume Ω = ENNReal.ofReal V ∧
      liquidDropEnergy Ω = liquidDropGroundStateENNReal V := Iff.rfl

/-- Equivalent characterization of `liquidDropGroundStateENNReal` over null-measurable sets. -/
theorem liquidDropGroundStateENNReal_eq_iInf_nullMeasurableSet (V : ℝ) :
    liquidDropGroundStateENNReal V =
      ⨅ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (_ : NullMeasurableSet Ω volume)
        (_ : volume Ω = ENNReal.ofReal V), liquidDropEnergy Ω := by
  refine le_antisymm (le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hv ↦ ?_)
    (le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hv ↦
      iInf_le_of_le Ω (iInf_le_of_le hΩ.nullMeasurableSet (iInf_le _ hv)))
  let Ω' := toMeasurable volume Ω
  refine iInf_le_of_le Ω' (iInf_le_of_le (measurableSet_toMeasurable volume Ω)
    (iInf_le_of_le (by rw [measure_toMeasurable, hv]) ?_))
  rw [liquidDropEnergy_congr_ae hΩ.toMeasurable_ae_eq]

/-- Ball competitor bound `liquidDropGroundStateENNReal V ≤ .ofReal (ballLiquidDropOfVolume V)`. -/
theorem liquidDropGroundStateENNReal_le_ballLiquidDropOfVolume (V : ℝ) :
    liquidDropGroundStateENNReal V ≤ ENNReal.ofReal (ballLiquidDropOfVolume V) :=
  (iInf_le_of_le (ball (0 : EuclideanSpace ℝ (Fin 3)) (ballRadiusOfVolume V))
    (iInf_le_of_le measurableSet_ball (iInf_le _ (volume_ball_ballRadiusOfVolume 0 V)))).trans_eq
    (liquidDropEnergy_ball_ballRadiusOfVolume 0 V)

/-- Finiteness of `PaperLib.LiquidDrop.liquidDropGroundStateENNReal` for every `V : ℝ`. -/
theorem liquidDropGroundStateENNReal_ne_top (V : ℝ) : liquidDropGroundStateENNReal V ≠ ⊤ :=
  ((liquidDropGroundStateENNReal_le_ballLiquidDropOfVolume V).trans_lt ENNReal.ofReal_lt_top).ne

/-- Coercion `ENNReal.ofReal (liquidDropGroundState V) = liquidDropGroundStateENNReal V`. -/
theorem ofReal_liquidDropGroundState (V : ℝ) :
    ENNReal.ofReal (liquidDropGroundState V) = liquidDropGroundStateENNReal V :=
  ENNReal.ofReal_toReal (liquidDropGroundStateENNReal_ne_top V)

@[simp, grind =]
theorem liquidDropGroundStateENNReal_of_nonpos {V : ℝ} (hV : V ≤ 0) :
    liquidDropGroundStateENNReal V = 0 := by
  simpa [hV] using liquidDropGroundStateENNReal_le_ballLiquidDropOfVolume V

@[simp, grind =]
theorem liquidDropGroundState_of_nonpos {V : ℝ} (hV : V ≤ 0) : liquidDropGroundState V = 0 := by
  simp [liquidDropGroundState_def, hV]

/-- Real-valued characterization of `PaperLib.LiquidDrop.IsLiquidDropMinimizer`. -/
theorem isLiquidDropMinimizer_iff_real {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    IsLiquidDropMinimizer V Ω ↔
      MeasurableSet Ω ∧ volume Ω = ENNReal.ofReal V ∧ liquidDropEnergy Ω ≠ ⊤ ∧
        liquidDropEnergyReal Ω = liquidDropGroundState V := by
  rw [isLiquidDropMinimizer_iff, liquidDropEnergyReal_def, liquidDropGroundState_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hfin, hr⟩ ↦ ?_⟩
  · exact ⟨h ▸ liquidDropGroundStateENNReal_ne_top V, congrArg ENNReal.toReal h⟩
  · exact (ENNReal.toReal_eq_toReal_iff' hfin (liquidDropGroundStateENNReal_ne_top V)).mp hr

/-- Every competitor `Ω'` of volume `ENNReal.ofReal V` has energy at least that of any minimizer. -/
theorem IsLiquidDropMinimizer.le_liquidDropEnergy {V : ℝ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin 3))} (h : IsLiquidDropMinimizer V Ω)
    (hΩ' : NullMeasurableSet Ω' volume) (hv' : volume Ω' = ENNReal.ofReal V) :
    liquidDropEnergy Ω ≤ liquidDropEnergy Ω' := by
  rw [h.2.2, liquidDropGroundStateENNReal_eq_iInf_nullMeasurableSet]
  exact iInf_le_of_le Ω' (iInf_le_of_le hΩ' (iInf_le _ hv'))

/-- Real-valued ball competitor upper bound `liquidDropGroundState V ≤ ballLiquidDropOfVolume V`. -/
theorem liquidDropGroundState_le_ballLiquidDropOfVolume (V : ℝ) :
    liquidDropGroundState V ≤ ballLiquidDropOfVolume V :=
  ENNReal.toReal_le_of_le_ofReal (ballLiquidDropOfVolume_nonneg V)
    (liquidDropGroundStateENNReal_le_ballLiquidDropOfVolume V)

/-- Isoperimetric lower bound `ballPerimeterOfVolume V ≤ liquidDropGroundState V`. -/
theorem ballPerimeterOfVolume_le_liquidDropGroundState (V : ℝ) :
    ballPerimeterOfVolume V ≤ liquidDropGroundState V := by
  refine (ENNReal.ofReal_le_iff_le_toReal (liquidDropGroundStateENNReal_ne_top V)).mp ?_
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hv ↦ ?_
  have hfin : volume Ω ≠ ⊤ := hv ▸ ENNReal.ofReal_ne_top
  have hVr : ballPerimeterOfVolume V = ballPerimeterOfVolume (volume.real Ω) := by
    rcases le_or_gt V 0 with hV | hV
    · rw [ballPerimeterOfVolume_of_nonpos hV, measureReal_def, hv, ENNReal.ofReal_of_nonpos hV,
        ENNReal.toReal_zero, ballPerimeterOfVolume_of_nonpos le_rfl]
    · rw [measureReal_def, hv, ENNReal.toReal_ofReal hV.le]
  rw [hVr, liquidDropEnergy_def]
  exact (ballPerimeterOfVolume_le_perimeter hΩ.nullMeasurableSet hfin).trans le_self_add

/-- Uniform linear lower bound `(2 * π / 3) ^ (1 / 3) * max V 0 ≤ liquidDropGroundState V`. -/
theorem mul_le_liquidDropGroundState (V : ℝ) :
    (2 * Real.pi / 3) ^ (1 / 3 : ℝ) * max V 0 ≤ liquidDropGroundState V := by
  rcases le_or_gt V 0 with hV | hV
  · rw [max_eq_right hV, mul_zero]; exact ENNReal.toReal_nonneg
  · rw [max_eq_left hV.le]
    refine (ENNReal.ofReal_le_iff_le_toReal (liquidDropGroundStateENNReal_ne_top V)).mp ?_
    refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hv ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ← hv]
    exact mul_volume_le_liquidDropEnergy_fin_three hΩ.nullMeasurableSet

/-- Strict positivity of `PaperLib.LiquidDrop.liquidDropGroundState` for all `V > 0`. -/
theorem liquidDropGroundState_pos {V : ℝ} (hV : 0 < V) : 0 < liquidDropGroundState V :=
  (by rw [max_eq_left hV.le]; positivity :
    0 < (2 * Real.pi / 3) ^ (1 / 3 : ℝ) * max V 0).trans_le (mul_le_liquidDropGroundState V)

/-- Scaling inequality: for `0 < V₁ ≤ V₂`,
`liquidDropGroundState V₁ ≤ (V₁ / V₂) ^ (2 / 3) * liquidDropGroundState V₂`. -/
theorem liquidDropGroundState_le_rpow_mul {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hle : V₁ ≤ V₂) :
    liquidDropGroundState V₁ ≤ (V₁ / V₂) ^ (2 / 3 : ℝ) * liquidDropGroundState V₂ := by
  have hV₂ : 0 < V₂ := hV₁.trans_le hle
  let r : ℝ := (V₁ / V₂) ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hV₁ hV₂) _
  have hr1 : r ≤ 1 := by
    simpa using Real.rpow_le_rpow (by positivity) ((div_le_one hV₂).mpr hle) (by norm_num)
  have hr2 : r ^ 2 = (V₁ / V₂) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hr3 : r ^ 3 = V₁ / V₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hc0 : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h_div : liquidDropGroundStateENNReal V₁ / ENNReal.ofReal (r ^ 2) ≤
      liquidDropGroundStateENNReal V₂ := by
    refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hv ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    have hv_smul : volume (r • Ω) = ENNReal.ofReal V₁ := by
      rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg hr.le,
        finrank_euclideanSpace, Fintype.card_fin, hr3, hv,
        ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hV₂.ne']
    refine (iInf_le_of_le (r • Ω)
      (iInf_le_of_le (measurableSet_smul_of_pos hr hΩ) (iInf_le _ hv_smul))).trans ?_
    rw [liquidDropEnergy_smul hr, finrank_euclideanSpace, Fintype.card_fin, liquidDropEnergy_def,
      mul_add]
    have hr52 : r ^ (2 * 3 - 1) ≤ r ^ 2 := by
      have hr3_le : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hr1
      calc r ^ 5 = r ^ 2 * r ^ 3 := by ring
        _ ≤ r ^ 2 * 1 := by gcongr
        _ = r ^ 2 := mul_one _
    gcongr
  have h_inf : liquidDropGroundStateENNReal V₁ ≤
      ENNReal.ofReal (r ^ 2) * liquidDropGroundStateENNReal V₂ := by
    rw [mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)).mp h_div
  rw [liquidDropGroundState_def, liquidDropGroundState_def, ← hr2]
  exact (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (liquidDropGroundStateENNReal_ne_top V₂))
    h_inf).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])

/-- Global monotonicity of `PaperLib.LiquidDrop.liquidDropGroundState` on `ℝ`. -/
theorem monotone_liquidDropGroundState : Monotone liquidDropGroundState := by
  intro V₁ V₂ hle
  rcases le_or_gt V₁ 0 with hV₁ | hV₁
  · rw [liquidDropGroundState_of_nonpos hV₁]; exact ENNReal.toReal_nonneg
  · refine (liquidDropGroundState_le_rpow_mul hV₁ hle).trans ?_
    have hV₂ : 0 < V₂ := hV₁.trans_le hle
    have h1 : (V₁ / V₂) ^ (2 / 3 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow (div_nonneg hV₁.le hV₂.le) ((div_le_one hV₂).mpr hle)
        (by norm_num)
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg h1

/-- Exact characterization of zero-volume liquid-drop minimizers: Borel-measurable null sets. -/
theorem isLiquidDropMinimizer_zero_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))} :
    IsLiquidDropMinimizer 0 Ω ↔
      MeasurableSet Ω ∧ Ω =ᵐ[volume] (∅ : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [isLiquidDropMinimizer_iff, ENNReal.ofReal_zero, liquidDropGroundStateENNReal_of_nonpos le_rfl]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hv, _⟩ ↦ ae_eq_empty.mpr hv, fun hae ↦ ?_⟩
  exact ⟨ae_eq_empty.mp hae, by rw [liquidDropEnergy_congr_ae hae, liquidDropEnergy_empty]⟩

/-- Non-vacuity witness: `∅` minimizes `PaperLib.LiquidDrop.liquidDropEnergy` at volume `0`. -/
theorem isLiquidDropMinimizer_zero_empty :
    IsLiquidDropMinimizer 0 (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  isLiquidDropMinimizer_zero_iff.mpr ⟨MeasurableSet.empty, EventuallyEqSet.rfl⟩

/-- **Binary fission theorem. (under standard Lean axioms)** For every volume `V > ballFissionMass`,
  placing two open
balls of volume `V / 2` sufficiently far apart strictly beats the single ball of volume `V`:
`liquidDropGroundState V < ballLiquidDropOfVolume V`. -/
theorem liquidDropGroundState_lt_ballLiquidDropOfVolume_of_gt {V : ℝ}
    (hV : ballFissionMass < V) :
    liquidDropGroundState V < ballLiquidDropOfVolume V := by
  have hV_pos : 0 < V := ballFissionMass_pos.trans hV
  have hsplit : 2 * ballLiquidDropOfVolume (V / 2) < ballLiquidDropOfVolume V :=
    (two_mul_half_lt_ballLiquidDropOfVolume_iff hV_pos).mpr hV
  let δ : ℝ := (ballLiquidDropOfVolume V - 2 * ballLiquidDropOfVolume (V / 2)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let r : ℝ := ballRadiusOfVolume (V / 2)
  have hr : 0 < r := ballRadiusOfVolume_pos (half_pos hV_pos)
  let L : ℝ := max 1 ((V / 2) ^ 2 / δ) + 1
  have hL_pos : 0 < L := by positivity
  have hL_small : L⁻¹ * (V / 2) * (V / 2) < δ := by
    have hgt : (V / 2) ^ 2 / δ < L := (le_max_right _ _).trans_lt (lt_add_one _)
    have hmul := (div_lt_iff₀ hδ).mp hgt
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_lt_iff₀ hL_pos]
    nlinarith
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c₂ : EuclideanSpace ℝ (Fin 3) := (2 * r + L) • e₀
  have hc₂ : ‖c₂‖ = 2 * r + L := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  let B₁ := ball (0 : EuclideanSpace ℝ (Fin 3)) r
  let B₂ := ball c₂ r
  have hsep_cl : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, ∀ y ∈ closedBall c₂ r,
      L ≤ dist x y := fun x hx y hy ↦ by
    have hx' : ‖x‖ ≤ r := by simpa using mem_closedBall.mp hx
    have hy' : ‖y - c₂‖ ≤ r := mem_closedBall.mp hy
    have htri : ‖c₂‖ ≤ ‖x - y‖ + ‖x‖ + ‖y - c₂‖ := by
      calc ‖c₂‖ = ‖(y - x) + x - (y - c₂)‖ := by congr 1; abel
        _ ≤ ‖(y - x) + x‖ + ‖y - c₂‖ := norm_sub_le _ _
        _ ≤ ‖y - x‖ + ‖x‖ + ‖y - c₂‖ := by gcongr; exact norm_add_le _ _
        _ = ‖x - y‖ + ‖x‖ + ‖y - c₂‖ := by rw [norm_sub_rev]
    rw [dist_eq_norm]; linarith
  have hdisj_cl : Disjoint (closure B₁) (closure B₂) := by
    rw [closure_ball 0 hr.ne', closure_ball c₂ hr.ne']
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have := hsep_cl z hz1 z hz2
    rw [dist_self] at this; linarith
  have hdisj : Disjoint B₁ B₂ := hdisj_cl.mono subset_closure subset_closure
  have hvol_union : volume (B₁ ∪ B₂) = ENNReal.ofReal V := by
    rw [measure_union hdisj measurableSet_ball,
      volume_ball_ballRadiusOfVolume, volume_ball_ballRadiusOfVolume,
      ← ENNReal.ofReal_add (half_pos hV_pos).le (half_pos hV_pos).le, add_halves]
  have h2b_nn : 0 ≤ 2 * ballLiquidDropOfVolume (V / 2) :=
    mul_nonneg zero_le_two (ballLiquidDropOfVolume_nonneg _)
  have henergy_le : liquidDropEnergy (B₁ ∪ B₂) ≤
      ENNReal.ofReal (2 * ballLiquidDropOfVolume (V / 2) + L⁻¹ * (V / 2) * (V / 2)) := by
    rw [liquidDropEnergy_union_of_disjoint_closure measurableSet_ball.nullMeasurableSet
      measurableSet_ball.nullMeasurableSet hdisj_cl,
      liquidDropEnergy_ball_ballRadiusOfVolume, liquidDropEnergy_ball_ballRadiusOfVolume]
    have hint_le : coulombInteraction B₁ B₂ ≤ ENNReal.ofReal (L⁻¹ * (V / 2) * (V / 2)) := by
      refine (coulombInteraction_le_of_dist_ge hL_pos fun x hx y hy ↦
        hsep_cl x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)).trans_eq ?_
      rw [volume_ball_ballRadiusOfVolume, volume_ball_ballRadiusOfVolume,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine (add_le_add_right hint_le _).trans_eq ?_
    rw [← ENNReal.ofReal_add (ballLiquidDropOfVolume_nonneg _) (ballLiquidDropOfVolume_nonneg _),
      ← two_mul, ← ENNReal.ofReal_add h2b_nn (by positivity)]
  have hgs_le : liquidDropGroundState V ≤
      2 * ballLiquidDropOfVolume (V / 2) + L⁻¹ * (V / 2) * (V / 2) :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg h2b_nn (by positivity))
      ((iInf_le_of_le (B₁ ∪ B₂)
        (iInf_le_of_le (measurableSet_ball.union measurableSet_ball)
          (iInf_le _ hvol_union))).trans henergy_le)
  dsimp only [δ] at hL_small; linarith

/-- For `V > ballFissionMass`, no single open ball of volume `V` minimizes `liquidDropEnergy`. -/
theorem not_isLiquidDropMinimizer_ball_of_gt {V : ℝ} (hV : ballFissionMass < V)
    (c : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsLiquidDropMinimizer V (ball c (ballRadiusOfVolume V)) := by
  intro hmin
  have hreal := (isLiquidDropMinimizer_iff_real.mp hmin).2.2.2
  rw [liquidDropEnergyReal_ball_ballRadiusOfVolume] at hreal
  exact (liquidDropGroundState_lt_ballLiquidDropOfVolume_of_gt hV).ne' hreal

/-- For `V > ballFissionMass`, no single closed ball of volume `V` minimizes `liquidDropEnergy`. -/
theorem not_isLiquidDropMinimizer_closedBall_of_gt {V : ℝ} (hV : ballFissionMass < V)
    (c : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsLiquidDropMinimizer V (closedBall c (ballRadiusOfVolume V)) := by
  intro hmin
  refine not_isLiquidDropMinimizer_ball_of_gt hV c ?_
  rw [isLiquidDropMinimizer_iff] at hmin ⊢
  exact ⟨measurableSet_ball, volume_ball_ballRadiusOfVolume c V,
    (liquidDropEnergy_congr_ae (closedBall_ae_eq_ball_fin_three c _)).symm.trans hmin.2.2⟩

/-- **The Gamow / Choksi–Peletier Liquid-Drop Conjecture** (`conj:min-LD`):
(a) for every `0 < V ≤ ballFissionMass`, open balls of volume `V` (up to null sets) uniquely
minimize `PaperLib.LiquidDrop.liquidDropEnergy` among Borel-measurable sets of volume `V`;
(b) for every `V > ballFissionMass`, no minimizer exists. -/
@[expose]
def LiquidDropConjecture : Prop :=
  (∀ V : ℝ, 0 < V → V ≤ ballFissionMass → ∀ Ω : Set (EuclideanSpace ℝ (Fin 3)),
    IsLiquidDropMinimizer V Ω ↔
      (MeasurableSet Ω ∧ ∃ x₀ : EuclideanSpace ℝ (Fin 3),
        Ω =ᵐ[volume] Metric.ball x₀ (ballRadiusOfVolume V))) ∧
  (∀ V : ℝ, ballFissionMass < V →
    ¬ ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsLiquidDropMinimizer V Ω)

/-- Definitional unfolding of `PaperLib.LiquidDrop.LiquidDropConjecture`. -/
theorem liquidDropConjecture_def :
    LiquidDropConjecture =
      ((∀ V : ℝ, 0 < V → V ≤ ballFissionMass → ∀ Ω : Set (EuclideanSpace ℝ (Fin 3)),
        IsLiquidDropMinimizer V Ω ↔
          (MeasurableSet Ω ∧ ∃ x₀ : EuclideanSpace ℝ (Fin 3),
            Ω =ᵐ[volume] Metric.ball x₀ (ballRadiusOfVolume V))) ∧
      (∀ V : ℝ, ballFissionMass < V →
        ¬ ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsLiquidDropMinimizer V Ω)) := rfl

/-- Conditional sub-fission ball uniqueness under `PaperLib.LiquidDrop.LiquidDropConjecture`. -/
theorem LiquidDropConjecture.isLiquidDropMinimizer_iff_ae_eq_ball
    (h : LiquidDropConjecture) {V : ℝ} (hV₀ : 0 < V) (hV : V ≤ ballFissionMass)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsLiquidDropMinimizer V Ω ↔
      MeasurableSet Ω ∧ ∃ x₀ : EuclideanSpace ℝ (Fin 3),
        Ω =ᵐ[volume] ball x₀ (ballRadiusOfVolume V) :=
  h.1 V hV₀ hV Ω

/-- Conditional closed-ball uniqueness equivalence under `PaperLib.LiquidDrop.LiquidDropConjecture`.
-/
theorem LiquidDropConjecture.isLiquidDropMinimizer_iff_ae_eq_closedBall
    (h : LiquidDropConjecture) {V : ℝ} (hV₀ : 0 < V) (hV : V ≤ ballFissionMass)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsLiquidDropMinimizer V Ω ↔
      MeasurableSet Ω ∧ ∃ x₀ : EuclideanSpace ℝ (Fin 3),
        Ω =ᵐ[volume] closedBall x₀ (ballRadiusOfVolume V) := by
  rw [h.isLiquidDropMinimizer_iff_ae_eq_ball hV₀ hV]
  refine and_congr_right fun _ ↦ exists_congr fun x₀ ↦
    ⟨fun hae ↦ hae.trans (closedBall_ae_eq_ball_fin_three x₀ _).symm,
      fun hae ↦ hae.trans (closedBall_ae_eq_ball_fin_three x₀ _)⟩

/-- Conditional optimality of every open ball of volume `0 ≤ V ≤ ballFissionMass` under
`PaperLib.LiquidDrop.LiquidDropConjecture`. -/
theorem LiquidDropConjecture.isLiquidDropMinimizer_ball
    (h : LiquidDropConjecture) {V : ℝ} (hV₀ : 0 ≤ V) (hV : V ≤ ballFissionMass)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    IsLiquidDropMinimizer V (ball x₀ (ballRadiusOfVolume V)) := by
  rcases eq_or_lt_of_le hV₀ with rfl | hpos
  · simp [isLiquidDropMinimizer_zero_empty]
  · exact (h.1 V hpos hV _).mpr ⟨measurableSet_ball, x₀, EventuallyEqSet.rfl⟩

/-- Conditional exact ground-state formula `liquidDropGroundState V = ballLiquidDropOfVolume V`
for `0 ≤ V ≤ ballFissionMass` under `PaperLib.LiquidDrop.LiquidDropConjecture`. -/
theorem LiquidDropConjecture.liquidDropGroundState_eq_ballLiquidDropOfVolume
    (h : LiquidDropConjecture) {V : ℝ} (hV₀ : 0 ≤ V) (hV : V ≤ ballFissionMass) :
    liquidDropGroundState V = ballLiquidDropOfVolume V := by
  have hmin := (isLiquidDropMinimizer_iff_real.mp (h.isLiquidDropMinimizer_ball hV₀ hV 0)).2.2.2
  rwa [liquidDropEnergyReal_ball_ballRadiusOfVolume, eq_comm] at hmin

/-- Conditional nonexistence of minimizers above `ballFissionMass` under
`PaperLib.LiquidDrop.LiquidDropConjecture`. -/
theorem LiquidDropConjecture.not_isLiquidDropMinimizer_of_gt
    (h : LiquidDropConjecture) {V : ℝ} (hV : ballFissionMass < V)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsLiquidDropMinimizer V Ω :=
  fun hΩ ↦ h.2 V hV ⟨Ω, hΩ⟩

end GroundStateAndConjecture

/-! ### 3. Specific binding energy per particle `e_*` and sharp scaling inequality -/

section SpecificBindingEnergy

/-- Minimal specific energy per unit volume `e_*` in `[0, ∞]` over Borel-measurable sets
`Ω ⊆ ℝ³` with `0 < volume Ω < ⊤`. -/
@[expose]
def specificBindingEnergyENNReal : ℝ≥0∞ :=
  ⨅ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (_ : MeasurableSet Ω)
    (_ : 0 < volume Ω) (_ : volume Ω ≠ ⊤), liquidDropEnergy Ω / volume Ω

/-- Definitional unfolding of `PaperLib.LiquidDrop.specificBindingEnergyENNReal`. -/
theorem specificBindingEnergyENNReal_def :
    specificBindingEnergyENNReal =
      ⨅ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (_ : MeasurableSet Ω)
        (_ : 0 < volume Ω) (_ : volume Ω ≠ ⊤), liquidDropEnergy Ω / volume Ω := rfl

/-- Real-valued minimal specific energy per unit volume `specificBindingEnergyENNReal.toReal`. -/
@[expose]
def specificBindingEnergy : ℝ := specificBindingEnergyENNReal.toReal

/-- Definitional unfolding of `PaperLib.LiquidDrop.specificBindingEnergy`. -/
theorem specificBindingEnergy_def :
    specificBindingEnergy = specificBindingEnergyENNReal.toReal := rfl

/-- Spherical upper bound `specificBindingEnergyENNReal ≤ .ofReal (3 * (9 * π / 5) ^ (1 / 3))`. -/
theorem specificBindingEnergyENNReal_le :
    specificBindingEnergyENNReal ≤ ENNReal.ofReal (3 * (9 * Real.pi / 5) ^ (1 / 3 : ℝ)) := by
  have hmc : 0 < ballCriticalMass := by rw [ballCriticalMass_def]; norm_num
  let Ω₀ := ball (0 : EuclideanSpace ℝ (Fin 3)) (ballRadiusOfVolume ballCriticalMass)
  have hv₀ : volume Ω₀ = ENNReal.ofReal ballCriticalMass :=
    volume_ball_ballRadiusOfVolume 0 ballCriticalMass
  have hpos₀ : 0 < volume Ω₀ := hv₀ ▸ ENNReal.ofReal_pos.mpr hmc
  have hfin₀ : volume Ω₀ ≠ ⊤ := hv₀ ▸ ENNReal.ofReal_ne_top
  refine (iInf_le_of_le Ω₀ (iInf_le_of_le measurableSet_ball
    (iInf_le_of_le hpos₀ (iInf_le _ hfin₀)))).trans_eq ?_
  rw [liquidDropEnergy_ball_ballRadiusOfVolume, hv₀, ← ENNReal.ofReal_div_of_pos hmc,
    ballLiquidDropOfVolume_ballCriticalMass_div]

/-- Finiteness of `PaperLib.LiquidDrop.specificBindingEnergyENNReal`. -/
theorem specificBindingEnergyENNReal_ne_top : specificBindingEnergyENNReal ≠ ⊤ :=
  (specificBindingEnergyENNReal_le.trans_lt ENNReal.ofReal_lt_top).ne

/-- Coercion `ENNReal.ofReal specificBindingEnergy = specificBindingEnergyENNReal`. -/
theorem ofReal_specificBindingEnergy :
    ENNReal.ofReal specificBindingEnergy = specificBindingEnergyENNReal :=
  ENNReal.ofReal_toReal specificBindingEnergyENNReal_ne_top

/-- Explicit spherical upper bound `specificBindingEnergy ≤ 3 * (9 * π / 5) ^ (1 / 3)`. -/
theorem specificBindingEnergy_le :
    specificBindingEnergy ≤ 3 * (9 * Real.pi / 5) ^ (1 / 3 : ℝ) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) specificBindingEnergyENNReal_le

/-- Standard Lean axioms lower bound `ENNReal.ofReal ((2 * π / 3) ^ (1 / 3)) ≤
  specificBindingEnergyENNReal`
from ball-averaged BV–Coulomb screening. -/
theorem le_specificBindingEnergyENNReal :
    ENNReal.ofReal ((2 * Real.pi / 3) ^ (1 / 3 : ℝ)) ≤ specificBindingEnergyENNReal := by
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hpos ↦ le_iInf fun hfin ↦ ?_
  exact (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl hfin)).mpr
    (mul_volume_le_liquidDropEnergy_fin_three hΩ.nullMeasurableSet)

/-- Quantitative lower bound `(2 * π / 3) ^ (1 / 3) ≤ specificBindingEnergy`. -/
theorem two_pi_div_three_rpow_le_specificBindingEnergy :
    (2 * Real.pi / 3) ^ (1 / 3 : ℝ) ≤ specificBindingEnergy :=
  (ENNReal.ofReal_le_iff_le_toReal specificBindingEnergyENNReal_ne_top).mp
    le_specificBindingEnergyENNReal

/-- Strict positivity `0 < specificBindingEnergy` of the minimal specific energy per particle. -/
theorem specificBindingEnergy_pos : 0 < specificBindingEnergy :=
  (by positivity : 0 < (2 * Real.pi / 3) ^ (1 / 3 : ℝ)).trans_le
    two_pi_div_three_rpow_le_specificBindingEnergy

/-- Pointwise `ℝ≥0∞` bound `specificBindingEnergyENNReal * volume Ω ≤ liquidDropEnergy Ω`
for every Borel-measurable finite-volume set `Ω ⊆ ℝ³`. -/
theorem specificBindingEnergyENNReal_mul_volume_le {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) :
    specificBindingEnergyENNReal * volume Ω ≤ liquidDropEnergy Ω := by
  rcases eq_or_ne (volume Ω) 0 with hv0 | hv0
  · simp [hv0]
  have hle : specificBindingEnergyENNReal ≤ liquidDropEnergy Ω / volume Ω :=
    iInf_le_of_le Ω (iInf_le_of_le hΩ (iInf_le_of_le (pos_iff_ne_zero.mpr hv0) (iInf_le _ hfin)))
  exact (ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hfin)).mp hle

/-- Real-valued bound `specificBindingEnergy * volume.real Ω ≤ liquidDropEnergyReal Ω`
for every Borel-measurable set `Ω ⊆ ℝ³` of finite volume and finite perimeter. -/
theorem specificBindingEnergy_mul_volume_real_le {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    specificBindingEnergy * volume.real Ω ≤ liquidDropEnergyReal Ω := by
  have hEfin : liquidDropEnergy Ω ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hP, coulombEnergy_ne_top hΩ.nullMeasurableSet hfin⟩
  have h := specificBindingEnergyENNReal_mul_volume_le hΩ hfin
  rw [← ofReal_specificBindingEnergy, ← ofReal_measureReal hfin,
    ← ENNReal.ofReal_mul specificBindingEnergy_pos.le] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hEfin).mp h

private lemma virial_scale_identity {P D r : ℝ} (hP : 0 < P) (hD : 0 < D) (hr : 0 < r) :
    let r₀ := (P / (2 * D)) ^ (1 / 3 : ℝ)
    (3 * D * r₀ ^ 2) ^ 3 = 27 / 4 * P ^ 2 * D ∧
      r⁻¹ * P + r ^ 2 * D - 3 * D * r₀ ^ 2 = D * r⁻¹ * (r - r₀) ^ 2 * (r + 2 * r₀) := by
  intro r₀
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  have hr₀3 : r₀ ^ 3 = P / (2 * D) := by
    dsimp only [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hP_eq : P = 2 * D * r₀ ^ 3 := by
    field_simp [hD.ne'] at hr₀3; linarith
  refine ⟨?_, ?_⟩
  · calc (3 * D * r₀ ^ 2) ^ 3 = 27 * D ^ 3 * (r₀ ^ 3) ^ 2 := by ring
      _ = 27 / 4 * P ^ 2 * D := by rw [hr₀3]; field_simp [hD.ne']; ring
  · rw [hP_eq]; field_simp [hr.ne']; ring

private lemma specificBindingEnergy_mul_le_three_mul_coulomb_rpow
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) (hpos : 0 < volume Ω)
    (hfin : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    let P := (perimeter volume ⊤ Ω).toReal
    let D := coulombEnergyReal Ω
    let r₀ := (P / (2 * D)) ^ (1 / 3 : ℝ)
    0 < P ∧ 0 < D ∧ 0 < r₀ ∧ specificBindingEnergy * volume.real Ω ≤ 3 * D * r₀ ^ 2 := by
  intro P D r₀
  have hV : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin
  have hP_pos : 0 < P := by
    have h1 : 0 < ballPerimeterOfVolume (volume.real Ω) := by
      rw [ballPerimeterOfVolume_def, max_eq_left hV.le]; positivity
    exact h1.trans_le ((ENNReal.ofReal_le_iff_le_toReal hP).mp
      (ballPerimeterOfVolume_le_perimeter hΩ.nullMeasurableSet hfin))
  have hDfin : coulombEnergy Ω ≠ ⊤ := coulombEnergy_ne_top hΩ.nullMeasurableSet hfin
  have hD_pos : 0 < D :=
    ENNReal.toReal_pos (coulombEnergy_pos_of_volume_ne_zero hpos.ne').ne' hDfin
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨hP_pos, hD_pos, hr₀, ?_⟩
  have hsmul_fin : volume (r₀ • Ω) ≠ ⊤ := by
    rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg hr₀.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hsmul_P : perimeter volume ⊤ (r₀ • Ω) ≠ ⊤ := by
    rw [perimeter_smul hr₀.ne' (V := ⊤) (Ω := ⊤) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP
  have hle := specificBindingEnergy_mul_volume_real_le (measurableSet_smul_of_pos hr₀ hΩ)
    hsmul_fin hsmul_P
  have hv_smul : volume.real (r₀ • Ω) = r₀ ^ 3 * volume.real Ω := by
    rw [measureReal_def,
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg hr₀.le,
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  rw [hv_smul, liquidDropEnergyReal_smul hr₀ hP hDfin, finrank_euclideanSpace, Fintype.card_fin]
    at hle
  have hdiv : specificBindingEnergy * volume.real Ω ≤ r₀⁻¹ * P + r₀ ^ 2 * D := by
    have hr₀3_pos : 0 < r₀ ^ 3 := by positivity
    refine le_of_mul_le_mul_left ?_ hr₀3_pos
    calc r₀ ^ 3 * (specificBindingEnergy * volume.real Ω)
        = specificBindingEnergy * (r₀ ^ 3 * volume.real Ω) := by ring
      _ ≤ r₀ ^ (3 - 1) * P + r₀ ^ (2 * 3 - 1) * D := hle
      _ = r₀ ^ 3 * (r₀⁻¹ * P + r₀ ^ 2 * D) := by
          norm_num; field_simp [hr₀.ne']
  have hid := (virial_scale_identity hP_pos hD_pos hr₀).2
  rw [sub_self, zero_pow (by norm_num), mul_zero, zero_mul] at hid
  linarith

/-- **Sharp scale-invariant inequality in `ℝ` (`lem:estar-ineq`).** Every Borel-measurable set
`Ω ⊆ ℝ³` of finite volume and finite perimeter satisfies
`volume.real Ω ^ 3 ≤ 27 / (4 * specificBindingEnergy ^ 3) * (perimeter volume ⊤ Ω).toReal ^ 2 *
  coulombEnergyReal Ω`. -/
theorem volume_real_pow_three_le_mul_perimeter_sq_coulombEnergyReal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    volume.real Ω ^ 3 ≤
      27 / (4 * specificBindingEnergy ^ 3) *
        (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω := by
  have he_pos := specificBindingEnergy_pos
  rcases eq_or_ne (volume Ω) 0 with hv0 | hv0
  · simp only [measureReal_def, hv0, ENNReal.toReal_zero, zero_pow (by norm_num : 3 ≠ 0)]
    have hD_nn : 0 ≤ coulombEnergyReal Ω := coulombEnergyReal_nonneg Ω
    positivity
  obtain ⟨hP_pos, hD_pos, hr₀, hle⟩ :=
    specificBindingEnergy_mul_le_three_mul_coulomb_rpow hΩ (pos_iff_ne_zero.mpr hv0) hfin hP
  have hcube_eq := (virial_scale_identity hP_pos hD_pos hr₀).1
  have hcube_le : (specificBindingEnergy * volume.real Ω) ^ 3 ≤
      27 / 4 * (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω :=
    (pow_le_pow_left₀ (by positivity) hle 3).trans_eq hcube_eq
  have he3_pos : 0 < specificBindingEnergy ^ 3 := by positivity
  refine (mul_le_mul_iff_right₀ he3_pos).mp ?_
  calc specificBindingEnergy ^ 3 * volume.real Ω ^ 3
      = (specificBindingEnergy * volume.real Ω) ^ 3 := by ring
    _ ≤ 27 / 4 * (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω := hcube_le
    _ = specificBindingEnergy ^ 3 *
          (27 / (4 * specificBindingEnergy ^ 3) *
            (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω) := by
        field_simp [he_pos.ne']

/-- **Sharp scale-invariant inequality in `[0, ∞]` (`lem:estar-ineq`).** Every Borel-measurable
finite-volume set `Ω ⊆ ℝ³` satisfies
`volume Ω ^ 3 ≤ ENNReal.ofReal (27 / (4 * specificBindingEnergy ^ 3)) *
  perimeter volume ⊤ Ω ^ 2 * coulombEnergy Ω`. -/
theorem volume_pow_three_le_mul_perimeter_sq_coulombEnergy
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) :
    volume Ω ^ 3 ≤
      ENNReal.ofReal (27 / (4 * specificBindingEnergy ^ 3)) *
        perimeter volume ⊤ Ω ^ 2 * coulombEnergy Ω := by
  have he_pos := specificBindingEnergy_pos
  rcases eq_or_ne (volume Ω) 0 with hv0 | hv0
  · simp [hv0]
  have hD0 : coulombEnergy Ω ≠ 0 := (coulombEnergy_pos_of_volume_ne_zero hv0).ne'
  have hDfin : coulombEnergy Ω ≠ ⊤ := coulombEnergy_ne_top hΩ.nullMeasurableSet hfin
  rcases eq_or_ne (perimeter volume ⊤ Ω) ⊤ with hPtop | hPfin
  · have hc0 : ENNReal.ofReal (27 / (4 * specificBindingEnergy ^ 3)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    simp [hPtop, ENNReal.mul_top hc0, ENNReal.top_mul hD0]
  rw [← ofReal_measureReal hfin, ← ENNReal.ofReal_pow measureReal_nonneg,
    ← ENNReal.ofReal_toReal hPfin, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ofReal_coulombEnergyReal hDfin,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (volume_real_pow_three_le_mul_perimeter_sq_coulombEnergyReal hΩ hfin hPfin)

/-- **Sharp scale-invariant equality characterization for `lem:estar-ineq`.** For `Ω ⊆ ℝ³`
measurable with `0 < volume Ω < ⊤` and finite perimeter, equality holds in
`volume_real_pow_three_le_mul_perimeter_sq_coulombEnergyReal` if and only if some positive dilation
`r • Ω` (`r > 0`) achieves the minimal specific energy `specificBindingEnergy`. -/
theorem volume_real_pow_three_eq_mul_perimeter_sq_coulombEnergyReal_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    volume.real Ω ^ 3 =
        27 / (4 * specificBindingEnergy ^ 3) *
          (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω ↔
      ∃ r : ℝ, 0 < r ∧
        liquidDropEnergyReal (r • Ω) = specificBindingEnergy * volume.real (r • Ω) := by
  have he_pos := specificBindingEnergy_pos
  have hDfin : coulombEnergy Ω ≠ ⊤ := coulombEnergy_ne_top hΩ.nullMeasurableSet hfin
  obtain ⟨hP_pos, hD_pos, hr₀, hle₀⟩ :=
    specificBindingEnergy_mul_le_three_mul_coulomb_rpow hΩ hpos hfin hP
  set P := (perimeter volume ⊤ Ω).toReal
  set D := coulombEnergyReal Ω
  set r₀ := (P / (2 * D)) ^ (1 / 3 : ℝ)
  have hsmul_real : ∀ {r : ℝ}, 0 < r →
      (liquidDropEnergyReal (r • Ω) = specificBindingEnergy * volume.real (r • Ω) ↔
        r⁻¹ * P + r ^ 2 * D = specificBindingEnergy * volume.real Ω) := fun {r} hr ↦ by
    have hv_smul : volume.real (r • Ω) = r ^ 3 * volume.real Ω := by
      rw [measureReal_def,
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg hr.le,
        finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), measureReal_def]
    rw [hv_smul, liquidDropEnergyReal_smul hr hP hDfin, finrank_euclideanSpace, Fintype.card_fin]
    have hr3_ne : r ^ 3 ≠ 0 := by positivity
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · refine mul_left_cancel₀ hr3_ne ?_
      calc r ^ 3 * (r⁻¹ * P + r ^ 2 * D) = r ^ (3 - 1) * P + r ^ (2 * 3 - 1) * D := by
            norm_num; field_simp [hr.ne']
        _ = r ^ 3 * (specificBindingEnergy * volume.real Ω) := by linarith
    · calc r ^ (3 - 1) * P + r ^ (2 * 3 - 1) * D
          = r ^ 3 * (r⁻¹ * P + r ^ 2 * D) := by norm_num; field_simp [hr.ne']
        _ = specificBindingEnergy * (r ^ 3 * volume.real Ω) := by rw [h]; ring
  refine ⟨fun heq ↦ ⟨r₀, hr₀, (hsmul_real hr₀).mpr ?_⟩, fun ⟨r, hr, hr_eq⟩ ↦ ?_⟩
  · obtain ⟨hcube_eq, hid₀⟩ := virial_scale_identity hP_pos hD_pos hr₀
    rw [sub_self, zero_pow (by norm_num), mul_zero, zero_mul] at hid₀
    have heV_cube : (specificBindingEnergy * volume.real Ω) ^ 3 = (3 * D * r₀ ^ 2) ^ 3 := by
      rw [hcube_eq, mul_pow, heq]; field_simp [he_pos.ne']
    have heV_eq : specificBindingEnergy * volume.real Ω = 3 * D * r₀ ^ 2 :=
      (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp heV_cube
    linarith
  · have hr_val := (hsmul_real hr).mp hr_eq
    obtain ⟨hcube_eq, hid⟩ := virial_scale_identity hP_pos hD_pos hr
    have hge : 3 * D * r₀ ^ 2 ≤ r⁻¹ * P + r ^ 2 * D := by
      have : 0 ≤ D * r⁻¹ * (r - r₀) ^ 2 * (r + 2 * r₀) := by positivity
      linarith
    have heV_eq : specificBindingEnergy * volume.real Ω = 3 * D * r₀ ^ 2 := by linarith
    have heV_cube : (specificBindingEnergy * volume.real Ω) ^ 3 = 27 / 4 * P ^ 2 * D := by
      rw [heV_eq, hcube_eq]
    have he3_ne : specificBindingEnergy ^ 3 ≠ 0 := by positivity
    refine mul_left_cancel₀ he3_ne ?_
    calc specificBindingEnergy ^ 3 * volume.real Ω ^ 3
        = (specificBindingEnergy * volume.real Ω) ^ 3 := by ring
      _ = 27 / 4 * P ^ 2 * D := heV_cube
      _ = specificBindingEnergy ^ 3 * (27 / (4 * specificBindingEnergy ^ 3) * P ^ 2 * D) := by
          field_simp [he_pos.ne']

/-- **Sharp unit-scale equality characterization (`ℰ(Ω) = e_* |Ω|`).** For `Ω ⊆ ℝ³` measurable
with `0 < volume Ω < ⊤` and finite perimeter, `liquidDropEnergyReal Ω = specificBindingEnergy *
volume.real Ω` holds if and only if equality holds in the scale-invariant cubic inequality AND
virial equipartition `(perimeter volume ⊤ Ω).toReal = 2 * coulombEnergyReal Ω` holds. -/
theorem liquidDropEnergyReal_eq_specificBindingEnergy_mul_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    liquidDropEnergyReal Ω = specificBindingEnergy * volume.real Ω ↔
      volume.real Ω ^ 3 =
          27 / (4 * specificBindingEnergy ^ 3) *
            (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω ∧
        (perimeter volume ⊤ Ω).toReal = 2 * coulombEnergyReal Ω := by
  have he_pos := specificBindingEnergy_pos
  have hDfin : coulombEnergy Ω ≠ ⊤ := coulombEnergy_ne_top hΩ.nullMeasurableSet hfin
  obtain ⟨hP_pos, hD_pos, hr₀, hle₀⟩ :=
    specificBindingEnergy_mul_le_three_mul_coulomb_rpow hΩ hpos hfin hP
  set P := (perimeter volume ⊤ Ω).toReal
  set D := coulombEnergyReal Ω
  set r₀ := (P / (2 * D)) ^ (1 / 3 : ℝ)
  obtain ⟨hcube_eq, hid1⟩ := virial_scale_identity hP_pos hD_pos one_pos
  simp only [inv_one, one_mul, one_pow] at hid1
  refine ⟨fun h1 ↦ ?_, fun ⟨hcube, hvir⟩ ↦ ?_⟩
  · have hscale_eq : volume.real Ω ^ 3 =
        27 / (4 * specificBindingEnergy ^ 3) * P ^ 2 * D :=
      (volume_real_pow_three_eq_mul_perimeter_sq_coulombEnergyReal_iff hΩ hpos hfin hP).mpr
        ⟨1, one_pos, by simpa using h1⟩
    rw [liquidDropEnergyReal_eq_add hP hDfin] at h1
    have hdiff0 : D * (1 - r₀) ^ 2 * (1 + 2 * r₀) = 0 := by
      have : P + D ≤ 3 * D * r₀ ^ 2 := h1 ▸ hle₀
      have : 0 ≤ D * (1 - r₀) ^ 2 * (1 + 2 * r₀) := by positivity
      linarith
    have hr₀_eq1 : r₀ = 1 := by
      have hsq : (1 - r₀) ^ 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right (by positivity))).resolve_left
          hD_pos.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    have hr₀3 : r₀ ^ 3 = P / (2 * D) := by
      dsimp only [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hr₀_eq1, one_pow] at hr₀3
    exact ⟨hscale_eq, by field_simp [hD_pos.ne'] at hr₀3; linarith⟩
  · have hr₀_eq1 : r₀ = 1 := by
      dsimp only [r₀]; rw [hvir, div_self (by positivity)]; norm_num
    rw [liquidDropEnergyReal_eq_add hP hDfin]
    have heV_cube : (specificBindingEnergy * volume.real Ω) ^ 3 = (P + D) ^ 3 := by
      calc (specificBindingEnergy * volume.real Ω) ^ 3
          = specificBindingEnergy ^ 3 * volume.real Ω ^ 3 := by ring
        _ = 27 / 4 * P ^ 2 * D := by rw [hcube]; field_simp [he_pos.ne']
        _ = (3 * D * r₀ ^ 2) ^ 3 := hcube_eq.symm
        _ = (P + D) ^ 3 := by rw [hr₀_eq1, hvir]; ring
    exact ((pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp heV_cube).symm

end SpecificBindingEnergy

end PaperLib.LiquidDrop
