module

public import PaperLib.Analysis.Calculus.LiquidDrop.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Frontier
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Three-Dimensional Newtonian Ball Potential, Exact Ball Energy, and Critical Masses

Three-dimensional potential-theoretic and geometric foundations for Gamow's liquid-drop model on
`EuclideanSpace ℝ (Fin 3)`:

1. **Newton's spherical shell theorem and ball potential**: exact evaluation of
   `∫ θ : sphere 0 1, ‖x - r • θ‖⁻¹ ∂volume.toSphere = 4 * π * (max ‖x‖ r)⁻¹` via harmonicity of
   `TauCeti.newtonianKernel 3`, interior and exterior ball potential formulas, and exact open- and
   closed-ball Coulomb (`16 * π ^ 2 / 15 * R ^ 5`), perimeter (`4 * π * R ^ 2`), and liquid-drop
   energies.
2. **Mass-parameterized spherical formulas and `m ^ (5 / 3)` Riesz bound**: explicit radius
   `ballRadiusOfVolume m`, perimeter `ballPerimeterOfVolume m`, Coulomb energy
   `ballCoulombOfVolume m`, total ball energy `ballLiquidDropOfVolume m`, finiteness of mutual and
   self Coulomb energies on finite-volume sets, and 3D isoperimetric lower bound.
3. **Spherical droplet phase diagram and thresholds**: critical mass `ballCriticalMass = 5 / 2`
   minimizing specific ball energy `ballLiquidDropOfVolume m / m` (`= 3 * (9 * π / 5) ^ (1 / 3)`),
   Bohr–Wheeler binary fission mass `ballFissionMass = 5 * 2 ^ (2 / 3) / (2 ^ (1 / 3) + 1) =
   5 * (2 - 2 ^ (2 / 3)) / (2 ^ (2 / 3) - 1)`, and quantitative bounds
   `1 < (4 / 3) * √(10 / 3) < ballCriticalMass < 3 < ballFissionMass < 4`.
4. **Three-dimensional BV–Coulomb screening and interpolation**: additive screening, multiplicative
   cubic interpolation `|s| ^ 3 ≤ (81 / (8 * π)) * D(s) * P(s) ^ 2`, and uniform linear lower bound
   `(2 * π / 3) ^ (1 / 3) * |s| ≤ E(s)`.

## Main declarations

* `PaperLib.LiquidDrop.integral_toSphere_inv_norm_sub`,
  `PaperLib.LiquidDrop.setIntegral_ball_inv_norm_sub_of_le`,
  `PaperLib.LiquidDrop.setIntegral_ball_inv_norm_sub_of_ge`: Newton's spherical shell theorem and
  interior /
  exterior ball potentials in `ℝ³`.
* `PaperLib.LiquidDrop.coulombEnergy_ball`, `PaperLib.LiquidDrop.coulombEnergy_closedBall`,
  `PaperLib.LiquidDrop.perimeter_ball_fin_three`,
  `PaperLib.LiquidDrop.perimeter_closedBall_fin_three`,
  `PaperLib.LiquidDrop.liquidDropEnergy_ball`, `PaperLib.LiquidDrop.liquidDropEnergy_closedBall`:
  exact open- and
  closed-ball energies in `[0, ∞]` and `ℝ`.
* `PaperLib.LiquidDrop.ballRadiusOfVolume`, `PaperLib.LiquidDrop.ballPerimeterOfVolume`,
  `PaperLib.LiquidDrop.ballCoulombOfVolume`,
  `PaperLib.LiquidDrop.ballLiquidDropOfVolume`,
  `PaperLib.LiquidDrop.coulombEnergy_le_ballCoulombOfVolume`:
  mass-parameterized spherical formulas and explicit `m ^ (5 / 3)` Riesz upper bound.
* `PaperLib.LiquidDrop.ballCriticalMass`, `PaperLib.LiquidDrop.ballFissionMass`,
  `PaperLib.LiquidDrop.ballFissionMass_eq_sub_div_sub`,
  `PaperLib.LiquidDrop.ballLiquidDropOfVolume_div_self_min`,
  `PaperLib.LiquidDrop.two_mul_half_lt_ballLiquidDropOfVolume_iff`:
  exact spherical phase diagram, rationalized fission threshold, and numerical enclosures.
* `PaperLib.LiquidDrop.volume_le_coulombEnergy_add_perimeter_fin_three`,
  `PaperLib.LiquidDrop.volume_cube_le_coulombEnergy_mul_perimeter_sq_fin_three`,
  `PaperLib.LiquidDrop.mul_volume_le_liquidDropEnergy_fin_three`: 3D screening, cubic interpolation,
  and
  uniform linear energy lower bound.

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.LiquidDrop

open MeasureTheory Metric Set Filter TopologicalSpace InnerProductSpace TauCeti
open scoped ENNReal Pointwise RealInnerProductSpace Topology

section DimensionThree

/-! ### 1. Newton's spherical shell theorem and exact open/closed ball energies -/

private lemma volume_real_unitBall_fin_three :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

/-- Volume of an open ball `ball c R` (`0 ≤ R`) in `ℝ³`: `4 * π / 3 * R ^ 3`. -/
theorem volume_ball_fin_three_of_nonneg (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball c R) = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := by
  rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_ball_center c R,
    EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Every closed ball in `ℝ³` coincides almost everywhere with the concentric open ball of the
same radius. -/
theorem closedBall_ae_eq_ball_fin_three (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    closedBall c R =ᵐ[volume] ball c R :=
  ae_eq_set.mpr
    ⟨measure_mono_null
        (fun _ hx ↦ mem_sphere.mpr
          (le_antisymm (mem_closedBall.mp hx.1) (not_lt.mp fun h ↦ hx.2 (mem_ball.mpr h))))
        (Measure.addHaar_sphere volume c R),
      by simp [sdiff_eq_empty.mpr ball_subset_closedBall]⟩

private lemma toSphere_real_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace, Fintype.card_fin,
    Nat.cast_ofNat, volume_real_unitBall_fin_three]; ring

private lemma setIntegral_Ioo_pow {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∫ r in Ioo a b, r ^ n = (b ^ (n + 1) - a ^ (n + 1)) / (n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_pow]

/-- **Newton's spherical shell theorem in `ℝ³`.** Integrating `θ ↦ ‖x - r • θ‖⁻¹` over the unit
sphere with canonical surface measure `volume.toSphere` gives `4 * π * (max ‖x‖ r)⁻¹` for every
`r ≥ 0` with `r ≠ ‖x‖`. -/
theorem integral_toSphere_inv_norm_sub (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ}
    (hr : 0 ≤ r) (hrx : r ≠ ‖x‖) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖x - r • (θ : EuclideanSpace ℝ (Fin 3))‖⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      4 * Real.pi * (max ‖x‖ r)⁻¹ := by
  have hext : ∀ y : EuclideanSpace ℝ (Fin 3), ∀ ρ : ℝ, 0 ≤ ρ → ρ < ‖y‖ →
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖y - ρ • (θ : EuclideanSpace ℝ (Fin 3))‖⁻¹
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 4 * Real.pi * ‖y‖⁻¹ := by
    intro y ρ hρ0 hρy
    have hharm : HarmonicOnNhd (fun z ↦ newtonianKernel 3 (z - y))
        (closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ) :=
      (harmonicOnNhd_newtonianKernel_sub 3 y).mono fun z hz hzy ↦
        hρy.not_ge (by rw [mem_singleton_iff.mp hzy] at hz; simpa using hz)
    have hmvp := hharm.integral_toSphere_eq (μ := volume) hρ0
    simp only [zero_add, zero_sub, smul_eq_mul, toSphere_real_univ_fin_three] at hmvp
    have hrew : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖y - ρ • (θ : EuclideanSpace ℝ (Fin 3))‖⁻¹ =
          4 * Real.pi * newtonianKernel 3 (ρ • (θ : EuclideanSpace ℝ (Fin 3)) - y) := fun θ ↦ by
      rw [newtonianKernel_three, norm_sub_rev]; field_simp [Real.pi_ne_zero]
    simp_rw [hrew]; rw [integral_const_mul, hmvp, newtonianKernel_three, norm_neg]
    field_simp [Real.pi_ne_zero]
  rcases lt_or_gt_of_ne hrx with hlt | hgt
  · rw [max_eq_left hlt.le]; exact hext x r hr hlt
  · rw [max_eq_right hgt.le]
    by_cases hx0 : x = 0
    · subst hx0
      simp_rw [show ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖(0 : EuclideanSpace ℝ (Fin 3)) - r • (θ : EuclideanSpace ℝ (Fin 3))‖⁻¹ = r⁻¹ from
        fun θ ↦ by rw [zero_sub, norm_neg, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
          Real.norm_of_nonneg hr]]
      rw [integral_const, smul_eq_mul, toSphere_real_univ_fin_three]
    · set ρ₀ := ‖x‖; have hxpos : 0 < ρ₀ := norm_pos_iff.mpr hx0
      obtain ⟨v, hv, hxv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ x = ρ₀ • v :=
        ⟨ρ₀⁻¹ • x, by simp [ρ₀, norm_smul, hxpos.ne'], by simp [smul_smul, hxpos.ne']⟩
      have hsym : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖x - r • (θ : EuclideanSpace ℝ (Fin 3))‖ =
            ‖r • v - ρ₀ • (θ : EuclideanSpace ℝ (Fin 3))‖ := fun θ ↦ by
        have hsq : ‖ρ₀ • v - r • (θ : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
            ‖r • v - ρ₀ • (θ : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
            hv, norm_eq_of_mem_sphere θ]
          simp only [Real.norm_of_nonneg hxpos.le, Real.norm_of_nonneg hr, mul_one,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          rw [real_inner_comm]; ring
        rw [hxv]; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      simp_rw [hsym]
      have hrv : ‖r • v‖ = r := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hr]
      rw [hext (r • v) ρ₀ hxpos.le (by rwa [hrv]), hrv]

/-- In `ℝ³`, `y ↦ ‖x - y‖⁻¹` is Lebesgue integrable on every open ball `ball c R`. -/
theorem integrableOn_inv_norm_sub_ball (x c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖⁻¹) (ball c R) volume := by
  let S : ℝ := ‖x - c‖ + max R 0 + 1
  have hsub : ball c R ⊆ ball x S := fun y hy ↦ by
    rcases le_or_gt R 0 with hR | hR
    · exact False.elim (by simp [ball_eq_empty.mpr hR] at hy)
    · rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖y - x‖ = ‖(y - c) - (x - c)‖ := by congr 1; abel
        _ ≤ ‖y - c‖ + ‖x - c‖ := norm_sub_le _ _
        _ < S := by simp only [S]; linarith [le_max_left R 0]
  refine IntegrableOn.mono_set ?_ hsub
  have hrad : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x‖⁻¹) (ball x S) volume := by
    rw [integrableOn_fun_norm_sub_addHaar, finrank_euclideanSpace, Fintype.card_fin]
    simp only [Nat.add_one_sub_one, smul_eq_mul]
    exact ((continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun r hr ↦ by dsimp only [id]; field_simp [hr.1.ne']) measurableSet_Ioo
  exact hrad.congr_fun (fun y _ ↦ by rw [norm_sub_rev]) measurableSet_ball

/-- **Newtonian potential inside and on a ball in `ℝ³`.** For `0 ≤ R` and `‖x‖ ≤ R`,
`∫ y in ball 0 R, ‖x - y‖⁻¹ = 2 * π * R ^ 2 - (2 * π / 3) * ‖x‖ ^ 2`. -/
theorem setIntegral_ball_inv_norm_sub_of_le {x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 ≤ R) (hxR : ‖x‖ ≤ R) :
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖x - y‖⁻¹) =
      2 * Real.pi * R ^ 2 - 2 * Real.pi / 3 * ‖x‖ ^ 2 := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hx0 : ‖x‖ = 0 := le_antisymm hxR (norm_nonneg x)
    rw [hx0]; simp
  rw [setIntegral_ball_zero_eq_integral_Ioo (integrableOn_inv_norm_sub_ball x 0 R),
    finrank_euclideanSpace, Fintype.card_fin]
  simp only [Nat.add_one_sub_one, smul_eq_mul]
  have hae : (fun r : ℝ ↦ r ^ 2 * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖x - r • (θ : EuclideanSpace ℝ (Fin 3))‖⁻¹ ∂volume.toSphere) =ᵐ[volume.restrict (Ioo 0 R)]
      fun r : ℝ ↦ r ^ 2 * (4 * Real.pi * (max ‖x‖ r)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (volume.ae_ne ‖x‖)] with r hrIoo hrne
    rw [integral_toSphere_inv_norm_sub x hrIoo.1.le hrne]
  rw [integral_congr_ae hae]
  by_cases hx0 : x = 0
  · subst hx0
    have hcongr : EqOn
        (fun r : ℝ ↦ r ^ 2 * (4 * Real.pi * (max ‖(0 : EuclideanSpace ℝ (Fin 3))‖ r)⁻¹))
        (fun r : ℝ ↦ 4 * Real.pi * r ^ 1) (Ioo 0 R) := fun r hr ↦ by
      dsimp only; rw [norm_zero, max_eq_right hr.1.le]; field_simp [hr.1.ne']
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      setIntegral_Ioo_pow hRpos.le 1, norm_zero]; ring
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hcont : Continuous fun r : ℝ ↦ r ^ 2 * (4 * Real.pi * (max ‖x‖ r)⁻¹) :=
      (continuous_pow 2).mul (continuous_const.mul ((continuous_const.max continuous_id).inv₀
        fun _ ↦ (hxpos.trans_le (le_max_left _ _)).ne'))
    have hdisj : Disjoint (Ioo 0 ‖x‖) (Ico ‖x‖ R) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
    rw [← Ioo_union_Ico_eq_Ioo hxpos hxR,
      setIntegral_union hdisj measurableSet_Ico
        (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self),
      integral_Ico_eq_integral_Ioo,
      setIntegral_congr_fun (s := Ioo 0 ‖x‖) measurableSet_Ioo
        (g := fun r ↦ (4 * Real.pi * ‖x‖⁻¹) * r ^ 2)
        (fun r hr ↦ by dsimp only; rw [max_eq_left hr.2.le]; ring),
      setIntegral_congr_fun (s := Ioo ‖x‖ R) measurableSet_Ioo
        (g := fun r ↦ 4 * Real.pi * r ^ 1)
        (fun r hr ↦ by dsimp only; rw [max_eq_right hr.1.le]; field_simp [(hxpos.trans hr.1).ne']),
      integral_const_mul, integral_const_mul,
      setIntegral_Ioo_pow hxpos.le 2, setIntegral_Ioo_pow hxR 1]
    field_simp [hxpos.ne']; ring

/-- **Newtonian potential outside and on a ball in `ℝ³`.** For `0 ≤ R ≤ ‖x‖`,
`∫ y in ball 0 R, ‖x - y‖⁻¹ = (4 * π / 3) * R ^ 3 * ‖x‖⁻¹`. -/
theorem setIntegral_ball_inv_norm_sub_of_ge {x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 ≤ R) (hRx : R ≤ ‖x‖) :
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖x - y‖⁻¹) =
      4 * Real.pi / 3 * R ^ 3 * ‖x‖⁻¹ := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  rw [setIntegral_ball_zero_eq_integral_Ioo (integrableOn_inv_norm_sub_ball x 0 R),
    finrank_euclideanSpace, Fintype.card_fin]
  simp only [Nat.add_one_sub_one, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun r ↦ (4 * Real.pi * ‖x‖⁻¹) * r ^ 2)
      (fun r hr ↦ by
        have hlt : r < ‖x‖ := hr.2.trans_le hRx
        rw [integral_toSphere_inv_norm_sub x hr.1.le hlt.ne, max_eq_left hlt.le]; ring),
    integral_const_mul, setIntegral_Ioo_pow hRpos.le 2]
  ring

/-- **Exact Coulomb self-energy of an open ball in `ℝ³`.** Every ball `ball c R` (`0 ≤ R`)
satisfies `coulombEnergy (ball c R) = ENNReal.ofReal (16 * π ^ 2 / 15 * R ^ 5)`. -/
theorem coulombEnergy_ball (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    coulombEnergy (ball c R) = ENNReal.ofReal (16 * Real.pi ^ 2 / 15 * R ^ 5) := by
  have hshift : ball c R = (c + ·) '' ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
    ext x; simp only [mem_ball, mem_image, dist_eq_norm, sub_zero]
    exact ⟨fun hx ↦ ⟨x - c, by simpa using hx, by abel⟩,
      fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy]; simpa using hy⟩
  rw [hshift, coulombEnergy_image_add_left]
  rcases eq_or_lt_of_le hR with rfl | _
  · simp
  rw [coulombEnergy_def]
  have hinner : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 3)) R, (‖x - y‖ₑ)⁻¹) =
        ENNReal.ofReal (2 * Real.pi * R ^ 2 - 2 * Real.pi / 3 * ‖x‖ ^ 2) := fun x hx ↦ by
    have hae : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖x - y‖ₑ)⁻¹) =ᵐ[
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R)]
        fun y ↦ ENNReal.ofReal (‖x - y‖⁻¹) := by
      filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with y hyx
      rw [← ofReal_norm, ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm))]
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_norm_sub_ball x 0 R)
        (ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _)),
      setIntegral_ball_inv_norm_sub_of_le hR (mem_ball_zero_iff.mp hx).le]
  rw [setLIntegral_congr_fun measurableSet_ball hinner]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 * Real.pi * R ^ 2 - 2 * Real.pi / 3 * ‖x‖ ^ 2
  have hg_int : IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume :=
    (show Continuous g by fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R) |>.mono_set ball_subset_closedBall
  have hg_nn : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) R), 0 ≤ g x := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxR : ‖x‖ ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using (mem_ball_zero_iff.mp hx).le)
    dsimp only [g]; nlinarith [Real.pi_pos]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  have houter : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R, g x) =
      32 * Real.pi ^ 2 / 15 * R ^ 5 := by
    rw [setIntegral_ball_zero_eq_integral_Ioo hg_int, finrank_euclideanSpace, Fintype.card_fin]
    simp only [Nat.add_one_sub_one, smul_eq_mul]
    have hc : EqOn (fun r : ℝ ↦ r ^ 2 * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          g (r • (θ : EuclideanSpace ℝ (Fin 3))) ∂volume.toSphere)
        (fun r : ℝ ↦ (8 * Real.pi ^ 2 * R ^ 2) * r ^ 2 - (8 * Real.pi ^ 2 / 3) * r ^ 4)
        (Ioo 0 R) := fun r hr ↦ by
      simp_rw [show ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          g (r • (θ : EuclideanSpace ℝ (Fin 3))) =
            2 * Real.pi * R ^ 2 - 2 * Real.pi / 3 * r ^ 2 from
        fun θ ↦ by simp [g, norm_smul, norm_eq_of_mem_sphere θ, Real.norm_of_nonneg hr.1.le]]
      rw [integral_const, smul_eq_mul, toSphere_real_univ_fin_three]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hc,
      integral_sub
        (((continuous_pow 2).const_mul _).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (((continuous_pow 4).const_mul _).integrableOn_Icc.mono_set Ioo_subset_Icc_self),
      integral_const_mul, integral_const_mul, setIntegral_Ioo_pow hR 2, setIntegral_Ioo_pow hR 4]
    ring
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [houter, hhalf, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- Real-valued Coulomb self-energy of an open ball in `ℝ³`. -/
theorem coulombEnergyReal_ball (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    coulombEnergyReal (ball c R) = 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
  rw [coulombEnergyReal_def, coulombEnergy_ball c hR, ENNReal.toReal_ofReal (by positivity)]

/-- Exact Coulomb self-energy of a closed ball in `ℝ³`. -/
theorem coulombEnergy_closedBall (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    coulombEnergy (closedBall c R) = ENNReal.ofReal (16 * Real.pi ^ 2 / 15 * R ^ 5) := by
  rw [coulombEnergy_congr_ae (closedBall_ae_eq_ball_fin_three c R), coulombEnergy_ball c hR]

/-- Real-valued Coulomb self-energy of a closed ball in `ℝ³`. -/
theorem coulombEnergyReal_closedBall (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    coulombEnergyReal (closedBall c R) = 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
  rw [coulombEnergyReal_congr_ae (closedBall_ae_eq_ball_fin_three c R),
    coulombEnergyReal_ball c hR]

/-- De Giorgi perimeter of an open ball in `ℝ³`: `perimeter volume ⊤ (ball c R) = 4 * π * R ^ 2`. -/
theorem perimeter_ball_fin_three (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    perimeter volume ⊤ (ball c R) = ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  rw [perimeter_ball hRpos, finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one,
    Nat.cast_ofNat, volume_ball_fin_three_of_nonneg 0 zero_le_one,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- De Giorgi perimeter of a closed ball in `ℝ³`: `4 * π * R ^ 2`. -/
theorem perimeter_closedBall_fin_three (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    perimeter volume ⊤ (closedBall c R) = ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  rw [perimeter_congr_ae (by simpa [Opens.coe_top] using closedBall_ae_eq_ball_fin_three c R),
    perimeter_ball_fin_three c hR]

/-- Exact Gamow liquid-drop energy of an open ball in `ℝ³`. -/
theorem liquidDropEnergy_ball (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    liquidDropEnergy (ball c R) =
      ENNReal.ofReal (4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5) := by
  rw [liquidDropEnergy_def, perimeter_ball_fin_three c hR, coulombEnergy_ball c hR,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Exact real-valued Gamow liquid-drop energy of an open ball in `ℝ³`. -/
theorem liquidDropEnergyReal_ball (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    liquidDropEnergyReal (ball c R) = 4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
  rw [liquidDropEnergyReal_def, liquidDropEnergy_ball c hR, ENNReal.toReal_ofReal (by positivity)]

/-- Exact Gamow liquid-drop energy of a closed ball in `ℝ³`. -/
theorem liquidDropEnergy_closedBall (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    liquidDropEnergy (closedBall c R) =
      ENNReal.ofReal (4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5) := by
  rw [liquidDropEnergy_congr_ae (closedBall_ae_eq_ball_fin_three c R), liquidDropEnergy_ball c hR]

/-- Exact real-valued Gamow liquid-drop energy of a closed ball in `ℝ³`. -/
theorem liquidDropEnergyReal_closedBall (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    liquidDropEnergyReal (closedBall c R) =
      4 * Real.pi * R ^ 2 + 16 * Real.pi ^ 2 / 15 * R ^ 5 := by
  rw [liquidDropEnergyReal_congr_ae (closedBall_ae_eq_ball_fin_three c R),
    liquidDropEnergyReal_ball c hR]

/-! ### 2. Mass-parameterized ball formulas and `m ^ (5 / 3)` Riesz bound -/

/-- Radius `(3 * max m 0 / (4 * π)) ^ (1 / 3)` of an open ball of volume `max m 0` in `ℝ³`. -/
@[expose]
def ballRadiusOfVolume (m : ℝ) : ℝ := (3 * max m 0 / (4 * Real.pi)) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `PaperLib.LiquidDrop.ballRadiusOfVolume`. -/
theorem ballRadiusOfVolume_def (m : ℝ) :
    ballRadiusOfVolume m = (3 * max m 0 / (4 * Real.pi)) ^ (1 / 3 : ℝ) := rfl

@[simp, grind =]
theorem ballRadiusOfVolume_of_nonpos {m : ℝ} (hm : m ≤ 0) : ballRadiusOfVolume m = 0 := by
  rw [ballRadiusOfVolume_def, max_eq_right hm]; norm_num

theorem ballRadiusOfVolume_nonneg (m : ℝ) : 0 ≤ ballRadiusOfVolume m :=
  Real.rpow_nonneg (by positivity) _

theorem ballRadiusOfVolume_pos {m : ℝ} (hm : 0 < m) : 0 < ballRadiusOfVolume m := by
  rw [ballRadiusOfVolume_def, max_eq_left hm.le]; exact Real.rpow_pos_of_pos (by positivity) _

theorem ballRadiusOfVolume_pow_three (m : ℝ) :
    ballRadiusOfVolume m ^ 3 = 3 * max m 0 / (4 * Real.pi) := by
  rw [ballRadiusOfVolume_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- `ballRadiusOfVolume` inverts `4 * π / 3 * R ^ 3` for every `0 ≤ R`. -/
@[simp, grind =]
theorem ballRadiusOfVolume_four_pi_div_three_mul_cube {R : ℝ} (hR : 0 ≤ R) :
    ballRadiusOfVolume (4 * Real.pi / 3 * R ^ 3) = R := by
  refine (pow_left_inj₀ (ballRadiusOfVolume_nonneg _) hR (by norm_num : 3 ≠ 0)).mp ?_
  rw [ballRadiusOfVolume_pow_three, max_eq_left (by positivity)]; field_simp [Real.pi_ne_zero]

/-- An open ball of radius `ballRadiusOfVolume m` in `ℝ³` has volume `ENNReal.ofReal m`. -/
theorem volume_ball_ballRadiusOfVolume (c : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    volume (ball c (ballRadiusOfVolume m)) = ENNReal.ofReal m := by
  rcases le_or_gt m 0 with hm | hm
  · rw [ballRadiusOfVolume_of_nonpos hm, ball_zero, measure_empty, ENNReal.ofReal_of_nonpos hm]
  · rw [volume_ball_fin_three_of_nonneg c (ballRadiusOfVolume_nonneg m),
      ballRadiusOfVolume_pow_three, max_eq_left hm.le]
    congr 1; field_simp [Real.pi_ne_zero]

/-- A closed ball of radius `ballRadiusOfVolume m` in `ℝ³` has volume `ENNReal.ofReal m`. -/
theorem volume_closedBall_ballRadiusOfVolume (c : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    volume (closedBall c (ballRadiusOfVolume m)) = ENNReal.ofReal m := by
  rw [measure_congr (closedBall_ae_eq_ball_fin_three c _), volume_ball_ballRadiusOfVolume]

/-- For finite-volume `s ⊆ ℝ³`, `symmetrizedBall volume s = ball 0 (ballRadiusOfVolume |s|)`. -/
theorem symmetrizedBall_eq_ball_ballRadiusOfVolume {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs_fin : volume s ≠ ⊤) :
    symmetrizedBall volume s = ball (0 : EuclideanSpace ℝ (Fin 3))
      (ballRadiusOfVolume (volume.real s)) :=
  symmetrizedBall_eq_ball_of_measure_ball_eq volume <| by
    rw [volume_ball_ballRadiusOfVolume, ofReal_measureReal hs_fin]

/-- Perimeter `(36 * π) ^ (1 / 3) * max m 0 ^ (2 / 3)` of a ball of volume `max m 0` in `ℝ³`. -/
@[expose]
def ballPerimeterOfVolume (m : ℝ) : ℝ := (36 * Real.pi) ^ (1 / 3 : ℝ) * max m 0 ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `PaperLib.LiquidDrop.ballPerimeterOfVolume`. -/
theorem ballPerimeterOfVolume_def (m : ℝ) :
    ballPerimeterOfVolume m = (36 * Real.pi) ^ (1 / 3 : ℝ) * max m 0 ^ (2 / 3 : ℝ) := rfl

@[simp, grind =]
theorem ballPerimeterOfVolume_of_nonpos {m : ℝ} (hm : m ≤ 0) : ballPerimeterOfVolume m = 0 := by
  rw [ballPerimeterOfVolume_def, max_eq_right hm]; norm_num

theorem ballPerimeterOfVolume_nonneg (m : ℝ) : 0 ≤ ballPerimeterOfVolume m := by
  rw [ballPerimeterOfVolume_def]; positivity

/-- Coulomb self-energy `(1 / 5) * (36 * π) ^ (1 / 3) * max m 0 ^ (5 / 3)` of a ball of volume
`max m 0` in `ℝ³`. -/
@[expose]
def ballCoulombOfVolume (m : ℝ) : ℝ :=
  (1 / 5 : ℝ) * (36 * Real.pi) ^ (1 / 3 : ℝ) * max m 0 ^ (5 / 3 : ℝ)

/-- Definitional unfolding of `PaperLib.LiquidDrop.ballCoulombOfVolume`. -/
theorem ballCoulombOfVolume_def (m : ℝ) :
    ballCoulombOfVolume m =
      (1 / 5 : ℝ) * (36 * Real.pi) ^ (1 / 3 : ℝ) * max m 0 ^ (5 / 3 : ℝ) := rfl

@[simp, grind =]
theorem ballCoulombOfVolume_of_nonpos {m : ℝ} (hm : m ≤ 0) : ballCoulombOfVolume m = 0 := by
  rw [ballCoulombOfVolume_def, max_eq_right hm]; norm_num

theorem ballCoulombOfVolume_nonneg (m : ℝ) : 0 ≤ ballCoulombOfVolume m := by
  rw [ballCoulombOfVolume_def]; positivity

/-- Exact proportionality `ballCoulombOfVolume m = (max m 0 / 5) * ballPerimeterOfVolume m`. -/
theorem ballCoulombOfVolume_eq_mul_ballPerimeterOfVolume (m : ℝ) :
    ballCoulombOfVolume m = (max m 0 / 5) * ballPerimeterOfVolume m := by
  rw [ballCoulombOfVolume_def, ballPerimeterOfVolume_def]
  have hexp : max m 0 ^ (5 / 3 : ℝ) = max m 0 * max m 0 ^ (2 / 3 : ℝ) := by
    rcases eq_or_lt_of_le (le_max_right m 0) with h0 | hpos
    · rw [← h0]; norm_num
    · calc max m 0 ^ (5 / 3 : ℝ) = max m 0 ^ ((1 : ℝ) + 2 / 3) := by norm_num
        _ = max m 0 ^ (1 : ℝ) * max m 0 ^ (2 / 3 : ℝ) := Real.rpow_add hpos 1 (2 / 3)
        _ = max m 0 * max m 0 ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
  rw [hexp]; ring

/-- Gamow liquid-drop energy `ballPerimeterOfVolume m + ballCoulombOfVolume m` of a ball of volume
`max m 0` in `ℝ³`. -/
@[expose]
def ballLiquidDropOfVolume (m : ℝ) : ℝ := ballPerimeterOfVolume m + ballCoulombOfVolume m

/-- Definitional unfolding of `PaperLib.LiquidDrop.ballLiquidDropOfVolume`. -/
theorem ballLiquidDropOfVolume_def (m : ℝ) :
    ballLiquidDropOfVolume m = ballPerimeterOfVolume m + ballCoulombOfVolume m := rfl

@[simp, grind =]
theorem ballLiquidDropOfVolume_of_nonpos {m : ℝ} (hm : m ≤ 0) : ballLiquidDropOfVolume m = 0 := by
  simp [ballLiquidDropOfVolume_def, hm]

theorem ballLiquidDropOfVolume_nonneg (m : ℝ) : 0 ≤ ballLiquidDropOfVolume m :=
  add_nonneg (ballPerimeterOfVolume_nonneg m) (ballCoulombOfVolume_nonneg m)

/-- Identity `4 * π * ballRadiusOfVolume m ^ 2 = ballPerimeterOfVolume m`. -/
theorem four_pi_mul_ballRadiusOfVolume_sq (m : ℝ) :
    4 * Real.pi * ballRadiusOfVolume m ^ 2 = ballPerimeterOfVolume m := by
  have hR3 := ballRadiusOfVolume_pow_three m
  have hnn := ballPerimeterOfVolume_nonneg m
  refine (pow_left_inj₀ (by positivity) hnn (by norm_num : 3 ≠ 0)).mp ?_
  have hL : (4 * Real.pi * ballRadiusOfVolume m ^ 2) ^ 3 = 36 * Real.pi * max m 0 ^ 2 := by
    calc (4 * Real.pi * ballRadiusOfVolume m ^ 2) ^ 3
        = (4 * Real.pi) ^ 3 * (ballRadiusOfVolume m ^ 3) ^ 2 := by ring
      _ = 36 * Real.pi * max m 0 ^ 2 := by rw [hR3]; field_simp [Real.pi_ne_zero]; ring
  have hR : ballPerimeterOfVolume m ^ 3 = 36 * Real.pi * max m 0 ^ 2 := by
    rw [ballPerimeterOfVolume_def, mul_pow, ← Real.rpow_natCast ((36 * Real.pi) ^ _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (max m 0 ^ _),
      ← Real.rpow_mul (le_max_right m 0)]
    norm_num
  exact hL.trans hR.symm

/-- Perimeter of `ball c (ballRadiusOfVolume m)` in `ℝ³`. -/
theorem perimeter_ball_ballRadiusOfVolume (c : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    perimeter volume ⊤ (ball c (ballRadiusOfVolume m)) =
      ENNReal.ofReal (ballPerimeterOfVolume m) := by
  rw [perimeter_ball_fin_three c (ballRadiusOfVolume_nonneg m), four_pi_mul_ballRadiusOfVolume_sq]

/-- Coulomb self-energy of `ball c (ballRadiusOfVolume m)` equals
`ENNReal.ofReal (ballCoulombOfVolume m)`. -/
theorem coulombEnergy_ball_ballRadiusOfVolume (c : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    coulombEnergy (ball c (ballRadiusOfVolume m)) = ENNReal.ofReal (ballCoulombOfVolume m) := by
  rw [coulombEnergy_ball c (ballRadiusOfVolume_nonneg m)]
  congr 1
  calc 16 * Real.pi ^ 2 / 15 * ballRadiusOfVolume m ^ 5
      = (4 * Real.pi / 15) * ballRadiusOfVolume m ^ 3 *
          (4 * Real.pi * ballRadiusOfVolume m ^ 2) := by ring
    _ = (max m 0 / 5) * ballPerimeterOfVolume m := by
        rw [ballRadiusOfVolume_pow_three, four_pi_mul_ballRadiusOfVolume_sq]
        field_simp [Real.pi_ne_zero]; ring
    _ = ballCoulombOfVolume m := (ballCoulombOfVolume_eq_mul_ballPerimeterOfVolume m).symm

/-- Real-valued Coulomb self-energy of `ball c (ballRadiusOfVolume m)`. -/
theorem coulombEnergyReal_ball_ballRadiusOfVolume (c : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    coulombEnergyReal (ball c (ballRadiusOfVolume m)) = ballCoulombOfVolume m := by
  rw [coulombEnergyReal_def, coulombEnergy_ball_ballRadiusOfVolume,
    ENNReal.toReal_ofReal (ballCoulombOfVolume_nonneg m)]

/-- Gamow liquid-drop energy of `ball c (ballRadiusOfVolume m)`. -/
theorem liquidDropEnergy_ball_ballRadiusOfVolume (c : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    liquidDropEnergy (ball c (ballRadiusOfVolume m)) =
      ENNReal.ofReal (ballLiquidDropOfVolume m) := by
  rw [liquidDropEnergy_def, perimeter_ball_ballRadiusOfVolume,
    coulombEnergy_ball_ballRadiusOfVolume, ballLiquidDropOfVolume_def,
    ENNReal.ofReal_add (ballPerimeterOfVolume_nonneg m) (ballCoulombOfVolume_nonneg m)]

/-- Real-valued Gamow liquid-drop energy of `ball c (ballRadiusOfVolume m)`. -/
theorem liquidDropEnergyReal_ball_ballRadiusOfVolume (c : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    liquidDropEnergyReal (ball c (ballRadiusOfVolume m)) = ballLiquidDropOfVolume m := by
  rw [liquidDropEnergyReal_def, liquidDropEnergy_ball_ballRadiusOfVolume,
    ENNReal.toReal_ofReal (ballLiquidDropOfVolume_nonneg m)]

/-- **Explicit `m ^ (5 / 3)` Riesz upper bound on Coulomb self-energy in `ℝ³`.** -/
theorem coulombEnergy_le_ballCoulombOfVolume {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤) :
    coulombEnergy s ≤ ENNReal.ofReal (ballCoulombOfVolume (volume.real s)) := by
  calc coulombEnergy s ≤ coulombEnergy (symmetrizedBall volume s) :=
        coulombEnergy_le_symmetrizedBall hs
    _ = ENNReal.ofReal (ballCoulombOfVolume (volume.real s)) := by
        rw [symmetrizedBall_eq_ball_ballRadiusOfVolume hs_fin,
          coulombEnergy_ball_ballRadiusOfVolume]

/-- Finiteness of `PaperLib.LiquidDrop.coulombEnergy` for every finite-volume null-measurable set in
`ℝ³`. -/
theorem coulombEnergy_ne_top {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤) : coulombEnergy s ≠ ⊤ :=
  ((coulombEnergy_le_ballCoulombOfVolume hs hs_fin).trans_lt ENNReal.ofReal_lt_top).ne

/-- Real-valued `m ^ (5 / 3)` Riesz upper bound on `PaperLib.LiquidDrop.coulombEnergyReal` in `ℝ³`.
-/
theorem coulombEnergyReal_le_ballCoulombOfVolume {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤) :
    coulombEnergyReal s ≤ ballCoulombOfVolume (volume.real s) :=
  ENNReal.toReal_le_of_le_ofReal (ballCoulombOfVolume_nonneg _)
    (coulombEnergy_le_ballCoulombOfVolume hs hs_fin)

/-- Finiteness of `PaperLib.LiquidDrop.coulombInteraction` for finite-volume null-measurable sets in
`ℝ³`. -/
theorem coulombInteraction_ne_top {s t : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤)
    (ht : NullMeasurableSet t volume) (ht_fin : volume t ≠ ⊤) :
    coulombInteraction s t ≠ ⊤ := by
  let R := max (ballRadiusOfVolume (volume.real s)) (ballRadiusOfVolume (volume.real t))
  have hle : coulombInteraction s t ≤
      2 * coulombEnergy (ball (0 : EuclideanSpace ℝ (Fin 3)) R) := by
    calc coulombInteraction s t
        ≤ coulombInteraction (symmetrizedBall volume s) (symmetrizedBall volume t) :=
          coulombInteraction_le_symmetrizedBall hs ht
      _ ≤ coulombInteraction (ball (0 : EuclideanSpace ℝ (Fin 3)) R)
            (ball (0 : EuclideanSpace ℝ (Fin 3)) R) := by
          rw [symmetrizedBall_eq_ball_ballRadiusOfVolume hs_fin,
            symmetrizedBall_eq_ball_ballRadiusOfVolume ht_fin]
          exact coulombInteraction_mono (ball_subset_ball (le_max_left _ _))
            (ball_subset_ball (le_max_right _ _))
      _ = 2 * coulombEnergy (ball (0 : EuclideanSpace ℝ (Fin 3)) R) :=
          (two_mul_coulombEnergy _).symm
  rw [coulombEnergy_ball 0 ((ballRadiusOfVolume_nonneg _).trans (le_max_left _ _))] at hle
  exact (hle.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)).ne

/-- Sharp three-dimensional isoperimetric lower bound in `ballPerimeterOfVolume` form. -/
theorem ballPerimeterOfVolume_le_perimeter {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : NullMeasurableSet s volume) (hs_fin : volume s ≠ ⊤) :
    ENNReal.ofReal (ballPerimeterOfVolume (volume.real s)) ≤ perimeter volume ⊤ s := by
  rcases eq_or_ne (volume s) 0 with hs0 | hs0
  · simp [measureReal_def, hs0]
  have hiso := hs.ofReal_mul_volume_real_rpow_mul_le_perimeter hs_fin hs0
  rw [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
    volume_real_unitBall_fin_three] at hiso
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hiso
  rw [ballPerimeterOfVolume_def, max_eq_left measureReal_nonneg]
  have hc : (36 * Real.pi) ^ (1 / 3 : ℝ) = 3 * (4 * Real.pi / 3) ^ (3 : ℝ)⁻¹ :=
    (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp <| by
      rw [mul_pow, ← Real.rpow_natCast ((36 * Real.pi) ^ _), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((4 * Real.pi / 3) ^ _), ← Real.rpow_mul (by positivity)]
      norm_num; ring
  rw [hc, show (1 - (3 : ℝ)⁻¹) = (2 / 3 : ℝ) by norm_num]

/-! ### 3. Spherical droplet phase diagram, fission threshold, and numerical bounds -/

/-- Critical mass `m_{c₁} = 5 / 2` minimizing `ballLiquidDropOfVolume m / m` on `(0, ∞)`. -/
@[expose]
def ballCriticalMass : ℝ := 5 / 2

/-- Definitional unfolding of `PaperLib.LiquidDrop.ballCriticalMass`. -/
theorem ballCriticalMass_def : ballCriticalMass = 5 / 2 := rfl

/-- Symmetric binary fission threshold `m_{fis} = 5 * 2 ^ (2 / 3) / (2 ^ (1 / 3) + 1)` where a
single ball of volume `m` matches two infinitely separated balls of volume `m / 2`. -/
@[expose]
def ballFissionMass : ℝ := 5 * (2 : ℝ) ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (1 / 3 : ℝ) + 1)

/-- Definitional unfolding of `PaperLib.LiquidDrop.ballFissionMass`. -/
theorem ballFissionMass_def :
    ballFissionMass = 5 * (2 : ℝ) ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (1 / 3 : ℝ) + 1) := rfl

private lemma two_rpow_one_third_props :
    0 < (2 : ℝ) ^ (1 / 3 : ℝ) ∧
      ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 ∧
      (2 : ℝ) ^ (2 / 3 : ℝ) = ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  refine ⟨by positivity, ?_, ?_⟩ <;>
    (rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num)

/-- Equivalent `V_*` form `ballFissionMass = 5 * (2 - 2 ^ (2 / 3)) / (2 ^ (2 / 3) - 1)`. -/
theorem ballFissionMass_eq_sub_div_sub :
    ballFissionMass = 5 * (2 - (2 : ℝ) ^ (2 / 3 : ℝ)) / ((2 : ℝ) ^ (2 / 3 : ℝ) - 1) := by
  rw [ballFissionMass_def]
  obtain ⟨_, hq3, hq2⟩ := two_rpow_one_third_props
  set q := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hq_gt : 1 < q := by
    simpa using Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 2) (by norm_num)
  rw [hq2]
  field_simp [(by nlinarith : q ^ 2 - 1 ≠ 0), (by positivity : q + 1 ≠ 0)]
  nlinarith [hq3]

/-- Virial equipartition `ballPerimeterOfVolume m = 2 * ballCoulombOfVolume m` holds for `m > 0`
if and only if `m = ballCriticalMass`. -/
theorem ballPerimeterOfVolume_eq_two_mul_ballCoulombOfVolume_iff {m : ℝ} (hm : 0 < m) :
    ballPerimeterOfVolume m = 2 * ballCoulombOfVolume m ↔ m = ballCriticalMass := by
  rw [ballCoulombOfVolume_eq_mul_ballPerimeterOfVolume, max_eq_left hm.le, ballCriticalMass_def]
  have hPpos : 0 < ballPerimeterOfVolume m := by
    rw [ballPerimeterOfVolume_def, max_eq_left hm.le]; positivity
  exact ⟨fun h ↦ by linarith [mul_right_cancel₀ hPpos.ne' (by linarith : 1 * _ = 2 * (m / 5) * _)],
    fun h ↦ by rw [h]; ring⟩

private lemma ball_specific_diff {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ballLiquidDropOfVolume m₂ / m₂ - ballLiquidDropOfVolume m₁ / m₁ =
      (36 * Real.pi) ^ (1 / 3 : ℝ) / (5 * m₁ ^ (1 / 3 : ℝ) * m₂ ^ (1 / 3 : ℝ)) *
        ((m₂ ^ (1 / 3 : ℝ) - m₁ ^ (1 / 3 : ℝ)) *
          (m₁ ^ (1 / 3 : ℝ) * m₂ ^ (1 / 3 : ℝ) *
            (m₁ ^ (1 / 3 : ℝ) + m₂ ^ (1 / 3 : ℝ)) - 5)) := by
  have hsp : ∀ {m : ℝ}, 0 < m → ballLiquidDropOfVolume m / m =
      (36 * Real.pi) ^ (1 / 3 : ℝ) *
        ((m ^ (1 / 3 : ℝ))⁻¹ + (m ^ (1 / 3 : ℝ)) ^ 2 / 5) := fun {m} hm ↦ by
    set t := m ^ (1 / 3 : ℝ); have ht : 0 < t := Real.rpow_pos_of_pos hm _
    have hm3 : t ^ 3 = m := by rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; norm_num
    have hm23 : m ^ (2 / 3 : ℝ) = t ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; norm_num
    have hm53 : m ^ (5 / 3 : ℝ) = t ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; norm_num
    rw [ballLiquidDropOfVolume_def, ballPerimeterOfVolume_def, ballCoulombOfVolume_def,
      max_eq_left hm.le, hm23, hm53, ← hm3]
    field_simp [ht.ne']
  rw [hsp hm₂, hsp hm₁]
  have ht₁ : (m₁ ^ (1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hm₁ _).ne'
  have ht₂ : (m₂ ^ (1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hm₂ _).ne'
  field_simp [ht₁, ht₂]; ring

private lemma two_mul_ballCriticalMass_rpow_cube :
    2 * (ballCriticalMass ^ (1 / 3 : ℝ)) ^ 3 = 5 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by rw [ballCriticalMass_def]; norm_num),
    ballCriticalMass_def]; norm_num

/-- Exact value `3 * (9 * π / 5) ^ (1 / 3)` of the minimum specific ball energy at
`ballCriticalMass`. -/
theorem ballLiquidDropOfVolume_ballCriticalMass_div :
    ballLiquidDropOfVolume ballCriticalMass / ballCriticalMass =
      3 * (9 * Real.pi / 5) ^ (1 / 3 : ℝ) := by
  have hmc : 0 < ballCriticalMass := by rw [ballCriticalMass_def]; norm_num
  have hvir := (ballPerimeterOfVolume_eq_two_mul_ballCoulombOfVolume_iff hmc).mpr rfl
  have hlhs_nn : 0 ≤ ballLiquidDropOfVolume ballCriticalMass / ballCriticalMass :=
    div_nonneg (ballLiquidDropOfVolume_nonneg _) hmc.le
  refine (pow_left_inj₀ hlhs_nn (by positivity) (by norm_num : 3 ≠ 0)).mp ?_
  have hlhs : ballLiquidDropOfVolume ballCriticalMass / ballCriticalMass =
      (3 / 5 : ℝ) * (36 * Real.pi) ^ (1 / 3 : ℝ) * (5 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [ballLiquidDropOfVolume_def,
      show ballCoulombOfVolume ballCriticalMass = ballPerimeterOfVolume ballCriticalMass / 2 by
        linarith,
      ballPerimeterOfVolume_def, max_eq_left hmc.le, ballCriticalMass_def]
    ring
  rw [hlhs, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((36 * Real.pi) ^ _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((5 / 2 : ℝ) ^ _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((9 * Real.pi / 5) ^ _),
    ← Real.rpow_mul (by positivity)]
  norm_num; ring

/-- Global minimization of `ballLiquidDropOfVolume m / m` on `(0, ∞)` at `ballCriticalMass`. -/
theorem ballLiquidDropOfVolume_div_self_min {m : ℝ} (hm : 0 < m) :
    ballLiquidDropOfVolume ballCriticalMass / ballCriticalMass ≤
      ballLiquidDropOfVolume m / m := by
  have hmc : 0 < ballCriticalMass := by rw [ballCriticalMass_def]; norm_num
  have hdiff := ball_specific_diff hmc hm
  set a := ballCriticalMass ^ (1 / 3 : ℝ); set t := m ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hmc _; have ht : 0 < t := Real.rpow_pos_of_pos hm _
  have hfac : (t - a) * (a * t * (a + t) - 5) = a * (t - a) ^ 2 * (t + 2 * a) := by
    nlinarith [two_mul_ballCriticalMass_rpow_cube]
  rw [hfac] at hdiff
  linarith [show 0 ≤ (36 * Real.pi) ^ (1 / 3 : ℝ) / (5 * a * t) *
    (a * (t - a) ^ 2 * (t + 2 * a)) by positivity]

/-- Equality in `ballLiquidDropOfVolume_div_self_min` holds iff `m = ballCriticalMass`. -/
theorem ballLiquidDropOfVolume_div_self_eq_min_iff {m : ℝ} (hm : 0 < m) :
    ballLiquidDropOfVolume m / m =
      ballLiquidDropOfVolume ballCriticalMass / ballCriticalMass ↔ m = ballCriticalMass := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hmc : 0 < ballCriticalMass := by rw [ballCriticalMass_def]; norm_num
  have hdiff := ball_specific_diff hmc hm
  set a := ballCriticalMass ^ (1 / 3 : ℝ); set t := m ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hmc _; have ht : 0 < t := Real.rpow_pos_of_pos hm _
  have hfac : (t - a) * (a * t * (a + t) - 5) = a * (t - a) ^ 2 * (t + 2 * a) := by
    nlinarith [two_mul_ballCriticalMass_rpow_cube]
  rw [heq, sub_self, hfac] at hdiff
  have hc : (36 * Real.pi) ^ (1 / 3 : ℝ) / (5 * a * t) ≠ 0 := by positivity
  have hz : (t - a) ^ 2 = 0 := by
    have h0 := (mul_eq_zero.mp hdiff.symm).resolve_left hc
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (by positivity))).resolve_left ha.ne'
  have hta : t = a := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  calc m = t ^ 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; norm_num
    _ = a ^ 3 := by rw [hta]
    _ = ballCriticalMass := by rw [← Real.rpow_natCast, ← Real.rpow_mul hmc.le]; norm_num

/-- Strict decrease of `m ↦ ballLiquidDropOfVolume m / m` on `Ioc 0 ballCriticalMass`. -/
theorem strictAntiOn_ballLiquidDropOfVolume_div_self :
    StrictAntiOn (fun m ↦ ballLiquidDropOfVolume m / m) (Ioc 0 ballCriticalMass) := by
  intro m₁ hm₁ m₂ hm₂ hlt; dsimp only
  have hmc : 0 < ballCriticalMass := by rw [ballCriticalMass_def]; norm_num
  have hdiff := ball_specific_diff hm₁.1 hm₂.1
  set t₁ := m₁ ^ (1 / 3 : ℝ); set t₂ := m₂ ^ (1 / 3 : ℝ); set a := ballCriticalMass ^ (1 / 3 : ℝ)
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hm₁.1 _
  have ht₂ : 0 < t₂ := Real.rpow_pos_of_pos hm₂.1 _
  have ht_lt : t₁ < t₂ := Real.rpow_lt_rpow hm₁.1.le hlt (by norm_num)
  have ht₂_le : t₂ ≤ a := Real.rpow_le_rpow hm₂.1.le hm₂.2 (by norm_num)
  have hlt5 : t₁ * t₂ * (t₁ + t₂) < 5 := by
    have h12 : t₁ * t₂ < a ^ 2 := by nlinarith [ht₁, ht₂, ht_lt, ht₂_le]
    nlinarith [h12, ht₁, ht₂, ht_lt, ht₂_le, two_mul_ballCriticalMass_rpow_cube]
  have hneg : (36 * Real.pi) ^ (1 / 3 : ℝ) / (5 * t₁ * t₂) *
      ((t₂ - t₁) * (t₁ * t₂ * (t₁ + t₂) - 5)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt) (sub_neg.mpr hlt5))
  linarith

/-- Strict increase of `m ↦ ballLiquidDropOfVolume m / m` on `Ici ballCriticalMass`. -/
theorem strictMonoOn_ballLiquidDropOfVolume_div_self :
    StrictMonoOn (fun m ↦ ballLiquidDropOfVolume m / m) (Ici ballCriticalMass) := by
  intro m₁ hm₁ m₂ _ hlt; dsimp only
  have hmc : 0 < ballCriticalMass := by rw [ballCriticalMass_def]; norm_num
  have hm₁_pos : 0 < m₁ := hmc.trans_le hm₁
  have hm₂_pos : 0 < m₂ := hm₁_pos.trans hlt
  have hdiff := ball_specific_diff hm₁_pos hm₂_pos
  set t₁ := m₁ ^ (1 / 3 : ℝ); set t₂ := m₂ ^ (1 / 3 : ℝ); set a := ballCriticalMass ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hmc _
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hm₁_pos _
  have ht₂ : 0 < t₂ := Real.rpow_pos_of_pos hm₂_pos _
  have ha_le : a ≤ t₁ := Real.rpow_le_rpow hmc.le hm₁ (by norm_num)
  have ht_lt : t₁ < t₂ := Real.rpow_lt_rpow hm₁_pos.le hlt (by norm_num)
  have hgt5 : 5 < t₁ * t₂ * (t₁ + t₂) := by
    have h1 : a ^ 2 < t₁ * t₂ := by nlinarith [ha, ha_le, ht_lt]
    nlinarith [ha, h1, ha_le, ht_lt, two_mul_ballCriticalMass_rpow_cube]
  have hpos : 0 < (36 * Real.pi) ^ (1 / 3 : ℝ) / (5 * t₁ * t₂) *
      ((t₂ - t₁) * (t₁ * t₂ * (t₁ + t₂) - 5)) :=
    mul_pos (by positivity) (mul_pos (sub_pos.mpr ht_lt) (sub_pos.mpr hgt5))
  linarith

/-- Strict separation `ballCriticalMass < ballFissionMass`. -/
theorem ballCriticalMass_lt_ballFissionMass : ballCriticalMass < ballFissionMass := by
  rw [ballCriticalMass_def, ballFissionMass_def]
  set q := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hq_gt : 1 < q := by
    simpa using Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hq2 : (2 : ℝ) ^ (2 / 3 : ℝ) = q ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  rw [hq2, div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith

/-- Strict positivity of `PaperLib.LiquidDrop.ballFissionMass`. -/
theorem ballFissionMass_pos : 0 < ballFissionMass :=
  (by rw [ballCriticalMass_def]; norm_num : 0 < ballCriticalMass).trans
    ballCriticalMass_lt_ballFissionMass

/-- Numerical bound `1 < ballCriticalMass`. -/
theorem one_lt_ballCriticalMass : 1 < ballCriticalMass := by
  rw [ballCriticalMass_def]; norm_num

/-- Numerical bound `(4 / 3) * √(10 / 3) < ballCriticalMass` (`≈ 2.434 < 2.5`), separating the
stationary mean-convexity threshold from `ballCriticalMass`. -/
theorem four_div_three_mul_sqrt_ten_div_three_lt_ballCriticalMass :
    (4 / 3 : ℝ) * Real.sqrt (10 / 3) < ballCriticalMass := by
  rw [ballCriticalMass_def]
  refine (sq_lt_sq₀ (by positivity) (by norm_num)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Numerical lower bound `3 < ballFissionMass` (`ballFissionMass ≈ 3.512`). -/
theorem three_lt_ballFissionMass : 3 < ballFissionMass := by
  rw [ballFissionMass_def]
  obtain ⟨hq_pos, hq3, hq2⟩ := two_rpow_one_third_props
  set q := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hq_lb : (5 / 4 : ℝ) < q :=
    (pow_lt_pow_iff_left₀ (by norm_num) hq_pos.le (by norm_num : 3 ≠ 0)).mp
      (by rw [hq3]; norm_num)
  rw [hq2, lt_div_iff₀ (by positivity)]
  have : 0 < 5 * (q - 5 / 4) ^ 2 + (19 / 2) * (q - 5 / 4) + 17 / 16 := by positivity
  nlinarith

/-- Numerical upper bound `ballFissionMass < 4` (`ballFissionMass ≈ 3.512`). -/
theorem ballFissionMass_lt_four : ballFissionMass < 4 := by
  rw [ballFissionMass_def]
  obtain ⟨hq_pos, hq3, hq2⟩ := two_rpow_one_third_props
  set q := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hq_ub : q < 13 / 10 :=
    (pow_lt_pow_iff_left₀ hq_pos.le (by norm_num) (by norm_num : 3 ≠ 0)).mp
      (by rw [hq3]; norm_num)
  rw [hq2, div_lt_iff₀ (by positivity)]
  have : 5 * (q - 13 / 10) * (q + 1 / 2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  nlinarith

private lemma ballLiquidDropOfVolume_sub_two_mul_half {m : ℝ} (hm : 0 < m) :
    ballLiquidDropOfVolume m - 2 * ballLiquidDropOfVolume (m / 2) =
      (36 * Real.pi) ^ (1 / 3 : ℝ) * m ^ (2 / 3 : ℝ) *
        ((2 : ℝ) ^ (1 / 3 : ℝ) - 1) * (m / ballFissionMass - 1) := by
  obtain ⟨hq_pos, hq3, hq2⟩ := two_rpow_one_third_props
  set q := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hm23_half : (m / 2) ^ (2 / 3 : ℝ) = m ^ (2 / 3 : ℝ) / q ^ 2 := by
    rw [Real.div_rpow hm.le zero_le_two, hq2]
  have hm53 : m ^ (5 / 3 : ℝ) = m * m ^ (2 / 3 : ℝ) := by
    calc m ^ (5 / 3 : ℝ) = m ^ ((1 : ℝ) + 2 / 3) := by norm_num
      _ = m ^ (1 : ℝ) * m ^ (2 / 3 : ℝ) := Real.rpow_add hm 1 (2 / 3)
      _ = m * m ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
  have hm53_half : (m / 2) ^ (5 / 3 : ℝ) = m * m ^ (2 / 3 : ℝ) / (2 * q ^ 2) := by
    rw [Real.div_rpow hm.le zero_le_two, hm53]
    have h253 : (2 : ℝ) ^ (5 / 3 : ℝ) = 2 * q ^ 2 := by
      calc (2 : ℝ) ^ (5 / 3 : ℝ) = (2 : ℝ) ^ ((1 : ℝ) + 2 / 3) := by norm_num
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_add two_pos 1 (2 / 3)
        _ = 2 * q ^ 2 := by rw [Real.rpow_one, hq2]
    rw [h253]
  rw [ballLiquidDropOfVolume_def, ballLiquidDropOfVolume_def,
    ballPerimeterOfVolume_def, ballPerimeterOfVolume_def,
    ballCoulombOfVolume_def, ballCoulombOfVolume_def,
    max_eq_left hm.le, max_eq_left (half_pos hm).le,
    hm23_half, hm53, hm53_half, ballFissionMass_def, hq2]
  field_simp [hq_pos.ne', (by positivity : q + 1 ≠ 0)]; nlinarith [hq3]

private lemma fission_prefactor_pos {m : ℝ} (hm : 0 < m) :
    0 < (36 * Real.pi) ^ (1 / 3 : ℝ) * m ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (1 / 3 : ℝ) - 1) := by
  have hq : 1 < (2 : ℝ) ^ (1 / 3 : ℝ) := by
    simpa using Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 2) (by norm_num)
  exact mul_pos (by positivity) (sub_pos.mpr hq)

/-- A single ball of volume `m > 0` strictly beats two infinitely separated half-volume balls iff
`m < ballFissionMass`. -/
theorem ballLiquidDropOfVolume_lt_two_mul_half_iff {m : ℝ} (hm : 0 < m) :
    ballLiquidDropOfVolume m < 2 * ballLiquidDropOfVolume (m / 2) ↔ m < ballFissionMass := by
  have hsub := ballLiquidDropOfVolume_sub_two_mul_half hm
  have hfp := fission_prefactor_pos hm; have hmf := ballFissionMass_pos
  exact ⟨fun hlt ↦ (div_lt_one hmf).mp (by nlinarith),
    fun hlt ↦ by nlinarith [(div_lt_one hmf).mpr hlt]⟩

/-- `ballLiquidDropOfVolume m = 2 * ballLiquidDropOfVolume (m / 2)` for `m > 0` iff
`m = ballFissionMass`. -/
theorem ballLiquidDropOfVolume_eq_two_mul_half_iff {m : ℝ} (hm : 0 < m) :
    ballLiquidDropOfVolume m = 2 * ballLiquidDropOfVolume (m / 2) ↔ m = ballFissionMass := by
  have hsub := ballLiquidDropOfVolume_sub_two_mul_half hm
  have hfp := fission_prefactor_pos hm; have hmf := ballFissionMass_pos
  exact ⟨fun heq ↦ (div_eq_one_iff_eq hmf.ne').mp (by nlinarith),
    fun heq ↦ by nlinarith [(div_eq_one_iff_eq hmf.ne').mpr heq]⟩

/-- Two infinitely separated half-volume balls strictly beat a single ball of volume `m > 0` iff
`ballFissionMass < m`. -/
theorem two_mul_half_lt_ballLiquidDropOfVolume_iff {m : ℝ} (hm : 0 < m) :
    2 * ballLiquidDropOfVolume (m / 2) < ballLiquidDropOfVolume m ↔ ballFissionMass < m := by
  have hsub := ballLiquidDropOfVolume_sub_two_mul_half hm
  have hfp := fission_prefactor_pos hm; have hmf := ballFissionMass_pos
  exact ⟨fun hgt ↦ (one_lt_div hmf).mp (by nlinarith),
    fun hgt ↦ by nlinarith [(one_lt_div hmf).mpr hgt]⟩

/-! ### 4. Three-dimensional BV–Coulomb screening, cubic interpolation, and linear lower bound -/

/-- **Three-dimensional additive BV–Coulomb screening bound.** For every null-measurable
`s ⊆ ℝ³` and `R > 0`,
`volume s ≤ ENNReal.ofReal (3 / (2 * π * R ^ 2)) * coulombEnergy s +
  ENNReal.ofReal R * perimeter volume ⊤ s`. -/
theorem volume_le_coulombEnergy_add_perimeter_fin_three
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : NullMeasurableSet s volume) {R : ℝ} (hR : 0 < R) :
    volume s ≤ ENNReal.ofReal (3 / (2 * Real.pi * R ^ 2)) * coulombEnergy s +
      ENNReal.ofReal R * perimeter volume ⊤ s := by
  have hvpos : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ≠ 0 :=
    (measure_ball_pos volume 0 hR).ne'
  have hvfin : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ≠ ⊤ := measure_ball_ne_top
  have hmul : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R) * volume s ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R) *
        (ENNReal.ofReal (3 / (2 * Real.pi * R ^ 2)) * coulombEnergy s +
          ENNReal.ofReal R * perimeter volume ⊤ s) := by
    refine (volume_ball_mul_volume_le_coulombEnergy_add_perimeter hs hR).trans_eq ?_
    rw [mul_add, volume_ball_fin_three_of_nonneg 0 hR.le]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hR.le]
    congr 1; field_simp [Real.pi_ne_zero, hR.ne']; ring
  calc volume s = (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R))⁻¹ *
        (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R) * volume s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hvpos hvfin, one_mul]
    _ ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R))⁻¹ *
        (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R) *
          (ENNReal.ofReal (3 / (2 * Real.pi * R ^ 2)) * coulombEnergy s +
            ENNReal.ofReal R * perimeter volume ⊤ s)) := by gcongr
    _ = ENNReal.ofReal (3 / (2 * Real.pi * R ^ 2)) * coulombEnergy s +
          ENNReal.ofReal R * perimeter volume ⊤ s := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hvpos hvfin, one_mul]

/-- **Three-dimensional multiplicative cubic interpolation.** Every finite-volume null-measurable
`s ⊆ ℝ³` satisfies
`volume s ^ 3 ≤ ENNReal.ofReal (81 / (8 * π)) * coulombEnergy s * perimeter volume ⊤ s ^ 2`. -/
theorem volume_cube_le_coulombEnergy_mul_perimeter_sq_fin_three
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : NullMeasurableSet s volume)
    (hs_fin : volume s ≠ ⊤) :
    volume s ^ 3 ≤
      ENNReal.ofReal (81 / (8 * Real.pi)) * coulombEnergy s * perimeter volume ⊤ s ^ 2 := by
  rcases eq_or_ne (volume s) 0 with hs0 | hs0
  · simp [hs0]
  have hD0 : coulombEnergy s ≠ 0 := (coulombEnergy_pos_of_volume_ne_zero hs0).ne'
  have hDfin : coulombEnergy s ≠ ⊤ := coulombEnergy_ne_top hs hs_fin
  rcases eq_or_ne (perimeter volume ⊤ s) ⊤ with hPtop | hPfin
  · have hc0 : ENNReal.ofReal (81 / (8 * Real.pi)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    simp [hPtop, ENNReal.mul_top (mul_ne_zero hc0 hD0)]
  have hPpos : 0 < (perimeter volume ⊤ s).toReal := by
    have h1 : 0 < ballPerimeterOfVolume (volume.real s) := by
      have : 0 < volume.real s := ENNReal.toReal_pos hs0 hs_fin
      rw [ballPerimeterOfVolume_def, max_eq_left this.le]; positivity
    exact h1.trans_le ((ENNReal.ofReal_le_iff_le_toReal hPfin).mp
      (ballPerimeterOfVolume_le_perimeter hs hs_fin))
  have hDpos : 0 < (coulombEnergy s).toReal := ENNReal.toReal_pos hD0 hDfin
  set D := (coulombEnergy s).toReal; set P := (perimeter volume ⊤ s).toReal
  let R : ℝ := (3 * D / (Real.pi * P)) ^ (1 / 3 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR3 : R ^ 3 = 3 * D / (Real.pi * P) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hadd := volume_le_coulombEnergy_add_perimeter_fin_three hs hR
  rw [← ofReal_measureReal hs_fin, ← ENNReal.ofReal_toReal hDfin, ← ENNReal.ofReal_toReal hPfin,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hR.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hadd
  have hle_real : volume.real s ≤ 3 / (2 * Real.pi * R ^ 2) * D + R * P :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hadd
  have hcube_real : volume.real s ^ 3 ≤ 81 / (8 * Real.pi) * D * P ^ 2 := by
    calc volume.real s ^ 3
        ≤ (3 / (2 * Real.pi * R ^ 2) * D + R * P) ^ 3 :=
          pow_le_pow_left₀ measureReal_nonneg hle_real 3
      _ = (3 / 2 * R * P) ^ 3 := by
          congr 1
          have hRP := (div_eq_iff (by positivity : Real.pi * P ≠ 0)).mp hR3.symm
          field_simp [Real.pi_ne_zero, hR.ne']; nlinarith
      _ = 81 / (8 * Real.pi) * D * P ^ 2 := by
          calc (3 / 2 * R * P) ^ 3 = 27 / 8 * R ^ 3 * P ^ 3 := by ring
            _ = 81 / (8 * Real.pi) * D * P ^ 2 := by
                rw [hR3]; field_simp [Real.pi_ne_zero, hPpos.ne']; ring
  rw [← ofReal_measureReal hs_fin, ← ENNReal.ofReal_pow measureReal_nonneg,
    ← ENNReal.ofReal_toReal hDfin, ← ENNReal.ofReal_toReal hPfin,
    ← ENNReal.ofReal_pow hPpos.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hcube_real

/-- **Uniform linear volume lower bound on three-dimensional Gamow liquid-drop energy.** Every
null-measurable set `s ⊆ ℝ³` (of finite or infinite volume) satisfies
`ENNReal.ofReal ((2 * π / 3) ^ (1 / 3)) * volume s ≤ liquidDropEnergy s`. -/
theorem mul_volume_le_liquidDropEnergy_fin_three
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : NullMeasurableSet s volume) :
    ENNReal.ofReal ((2 * Real.pi / 3) ^ (1 / 3 : ℝ)) * volume s ≤ liquidDropEnergy s := by
  let R₀ : ℝ := (3 / (2 * Real.pi)) ^ (1 / 3 : ℝ)
  have hR₀ : 0 < R₀ := Real.rpow_pos_of_pos (by positivity) _
  have hR₀3 : R₀ ^ 3 = 3 / (2 * Real.pi) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hcoeff : 3 / (2 * Real.pi * R₀ ^ 2) = R₀ := by
    have h1 := (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hR₀3.symm
    field_simp [Real.pi_ne_zero, hR₀.ne']; nlinarith
  have hinv : (2 * Real.pi / 3) ^ (1 / 3 : ℝ) * R₀ = 1 := by
    refine (pow_left_inj₀ (by positivity) zero_le_one (by norm_num : 3 ≠ 0)).mp ?_
    rw [mul_pow, hR₀3, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  calc ENNReal.ofReal ((2 * Real.pi / 3) ^ (1 / 3 : ℝ)) * volume s
      ≤ ENNReal.ofReal ((2 * Real.pi / 3) ^ (1 / 3 : ℝ)) *
          (ENNReal.ofReal R₀ * coulombEnergy s + ENNReal.ofReal R₀ * perimeter volume ⊤ s) := by
        gcongr
        simpa [hcoeff] using volume_le_coulombEnergy_add_perimeter_fin_three hs hR₀
    _ = liquidDropEnergy s := by
        rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hinv,
          ENNReal.ofReal_one, one_mul, add_comm, liquidDropEnergy_def]

end DimensionThree

end PaperLib.LiquidDrop
