/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.TorsionalRigidity.Basic
public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Basic
public import PaperLib.Meta.Megatheorem

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pólya–Saint-Venant Inequality, Planar Ellipses, and Quantitative Saint-Venant Stability

This module establishes the variational symmetrization and quantitative stability theory for
Saint-Venant torsional rigidity `TauCeti.PDE.torsionalRigidity` on `W^{1,2}_0(Ω)`:

1. **Scale-invariant ball formulas, Pólya–Saint-Venant inequality, and disjoint-domain additivity**:
   exact evaluation of `|B(x₀, R)|^{-(d+2)/d} T(B(x₀, R))` and `T(Ω*)` under standard Lean axioms,
   the classical Pólya–Saint-Venant inequality `T(Ω) ≤ T(Ω*)` for bounded (and general
   finite-measure) open sets `Ω ⊆ ℝ^d` (`d ≥ 1`) via Schwarz symmetrization in `W^{1,2}_0`,
   additivity `T(U₁ ⊔ U₂) = T(U₁) + T(U₂)` over disjoint bounded open sets, and a `d = 1`
   punctured-interval counterexample showing that `(Ω : Set _) =ᵐ[volume] B(0, R)` does not imply
   `T(Ω) = T(Ω*)`.
2. **Exact planar ellipse stress function and torsional rigidity**: pullback of the unit disk
   torsion stress function along `!₂[x 0 / a, x 1 / b]` via `TauCeti.W1p.compL` under standard Lean
   axioms, yielding `u_{E_{a,b}}(x) = a² b² / (2 (a² + b²)) * (1 - (x 0 / a)² - (x 1 / b)²)` a.e.,
   `|E_{a,b}| = π a b`, and `T(E_{a,b}) = π a³ b³ / (a² + b²)`.
3. **Sharpness of the quadratic Fraenkel-asymmetry exponent `2`**: two-sided asymptotic bounds on
   the unit-area ellipse family `E_ε = planarEllipseOpen (1 + ε) (1 + ε)⁻¹` (`O(ε²)` rigidity
   deficit vs `Ω(ε)` Fraenkel asymmetry), proving under standard Lean axioms that no dimensional
   constant `C > 0` can hold with exponent `p < 2` even over nonempty bounded open sets in `ℝ²`.
4. **Brasco–De Philippis–Velichkov quantitative Saint-Venant inequality**: canonical missing-pillar
   `megatheorem brasco_dePhilippis_velichkov_torsionalRigidity` for `d ≥ 2`, together with its
   equimeasurable-ball corollary `quantitative_saint_venant_symmetrizedBall` and equality-rigidity
   implication `exists_ae_eq_ball_of_torsionalRigidity_eq_symmetrizedBall`.

## Main declarations

* `PaperLib.TorsionalRigidity.volume_rpow_mul_torsionalRigidity_ball`,
  `PaperLib.TorsionalRigidity.volume_rpow_mul_torsionalRigidity_ball_eq`,
  `PaperLib.TorsionalRigidity.torsionalRigidity_symmetrizedBallOpens`: scale-invariant ball value
  and exact formula for `T(Ω*)`.
* `PaperLib.TorsionalRigidity.torsionalRigidity_le_symmetrizedBallOpens`,
  `PaperLib.TorsionalRigidity.bddAbove_range_torsionFunctional_of_volume_ne_top`,
  `PaperLib.TorsionalRigidity.torsionalRigidity_le_symmetrizedBallOpens_of_volume_ne_top`:
  Pólya–Saint-Venant inequality under standard Lean axioms.
* `PaperLib.TorsionalRigidity.torsionalRigidity_sup_of_disjoint`,
  `PaperLib.TorsionalRigidity.exists_punctured_interval_ae_eq_ball_torsionalRigidity_lt`:
  disjoint-domain additivity and capacity-vs-measure counterexample to the naive equality converse.
* `PaperLib.TorsionalRigidity.planarEllipseOpen`,
  `PaperLib.TorsionalRigidity.isBounded_planarEllipseOpen`,
  `PaperLib.TorsionalRigidity.volume_planarEllipse`,
  `PaperLib.TorsionalRigidity.volume_real_planarEllipse`,
  `PaperLib.TorsionalRigidity.value_torsionStressFunction_planarEllipse_ae`,
  `PaperLib.TorsionalRigidity.torsionalRigidity_planarEllipse`: exact planar ellipse geometry and
  torsion formulas.
* `PaperLib.TorsionalRigidity.torsionalRigidity_deficit_planarEllipse_unitArea_le`,
  `PaperLib.TorsionalRigidity.fraenkelAsymmetry_planarEllipse_unitArea_ge`,
  `PaperLib.TorsionalRigidity.exists_planarEllipse_pos_asymmetry_strict_deficit`,
  `PaperLib.TorsionalRigidity.not_exists_bounded_saint_venant_exponent_lt_two`,
  `PaperLib.TorsionalRigidity.not_exists_saint_venant_exponent_lt_two`: exponent-`2` optimality
  under standard Lean axioms.
* `PaperLib.TorsionalRigidity.brasco_dePhilippis_velichkov_torsionalRigidity`,
  `PaperLib.TorsionalRigidity.quantitative_saint_venant_symmetrizedBall`,
  `PaperLib.TorsionalRigidity.exists_ae_eq_ball_of_torsionalRigidity_eq_symmetrizedBall`:
  Brasco–De Philippis–Velichkov quantitative Saint-Venant pillar and `@[megatheorem_corollary]`
  consequences.

## References

* Vincenzo Amato, Luca Barbato, *On the stability of the annulus for the torsion of multiply
  connected domains*, arXiv:2506.07592 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.TorsionalRigidity

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Module
  PaperLib.Geometry.MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology symmDiff

/-! ### 1. Scale-Invariant Ball Formulas, Pólya–Saint-Venant, and Disjoint Additivity -/

section ScaleInvariantAndPolya

variable {d : ℕ}

private theorem nontrivial_euclideanSpace_of_neZero [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.finrank_pos_iff.1 (by
    rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))

/-- **Scale-invariant ball torsional rigidity**: for `d ≥ 1`, `x₀ ∈ ℝ^d`, and `R > 0`,
`|B(x₀, R)|^{-(d+2)/d} T(B(x₀, R)) = 4 |B(0, 1)|^{-2/d} / (d (d + 2))`. -/
theorem volume_rpow_mul_torsionalRigidity_ball [NeZero d]
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.ball x₀ R) ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
      torsionalRigidity (ballOpen x₀ R) =
    4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (-(2 / (d : ℝ))) /
      ((d : ℝ) * ((d : ℝ) + 2)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hvol : volume.real (Metric.ball x₀ R) = R ^ d * ω := by
    simpa [ω, finrank_euclideanSpace_fin] using
      (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_real_ball_of_pos x₀ hR
  have hR_rpow : (R ^ d) ^ (-(((d : ℝ) + 2) / (d : ℝ))) = (R ^ (d + 2))⁻¹ := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_mul hR.le, mul_neg, mul_div_cancel₀ _ hd_pos.ne',
      Real.rpow_neg hR.le, show (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
  have hω_rpow : ω ^ (-(((d : ℝ) + 2) / (d : ℝ))) * ω = ω ^ (-(2 / (d : ℝ))) := by
    nth_rw 2 [← Real.rpow_one ω]
    rw [← Real.rpow_add hω_pos]; congr 1; field_simp [hd_pos.ne']; ring
  rw [hvol, torsionalRigidity_ball x₀ hR, Real.mul_rpow (pow_nonneg hR.le d) hω_pos.le]
  change (R ^ d) ^ (-(((d : ℝ) + 2) / (d : ℝ))) * ω ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
      (4 * ω * R ^ (d + 2) / ((d : ℝ) * ((d : ℝ) + 2))) =
    4 * ω ^ (-(2 / (d : ℝ))) / ((d : ℝ) * ((d : ℝ) + 2))
  rw [hR_rpow]
  calc (R ^ (d + 2))⁻¹ * ω ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
        (4 * ω * R ^ (d + 2) / ((d : ℝ) * ((d : ℝ) + 2)))
      = 4 * (ω ^ (-(((d : ℝ) + 2) / (d : ℝ))) * ω) *
          ((R ^ (d + 2))⁻¹ * R ^ (d + 2)) / ((d : ℝ) * ((d : ℝ) + 2)) := by ring
    _ = 4 * ω ^ (-(2 / (d : ℝ))) / ((d : ℝ) * ((d : ℝ) + 2)) := by
        rw [hω_rpow, inv_mul_cancel₀ (pow_pos hR (d + 2)).ne', mul_one]

/-- The scale-invariant quantity `|B(x, R)|^{-(d+2)/d} T(B(x, R))` is independent of center and
positive radius. -/
theorem volume_rpow_mul_torsionalRigidity_ball_eq [NeZero d]
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    volume.real (Metric.ball x₁ R₁) ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
      torsionalRigidity (ballOpen x₁ R₁) =
    volume.real (Metric.ball x₂ R₂) ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
      torsionalRigidity (ballOpen x₂ R₂) := by
  rw [volume_rpow_mul_torsionalRigidity_ball x₁ hR₁,
    volume_rpow_mul_torsionalRigidity_ball x₂ hR₂]

/-- **Exact torsional rigidity of the symmetrized ball**: for any open set `Ω ⊆ ℝ^d` (`d ≥ 1`) of
finite Lebesgue measure, `T(Ω*) = 4 |B(0, 1)|^{-2/d} / (d (d + 2)) * |Ω|^{(d+2)/d}`. -/
theorem torsionalRigidity_symmetrizedBallOpens [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    torsionalRigidity (symmetrizedBallOpens volume Ω) =
      4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (-(2 / (d : ℝ))) /
        ((d : ℝ) * ((d : ℝ) + 2)) *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (((d : ℝ) + 2) / (d : ℝ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hexp_pos : 0 < ((d : ℝ) + 2) / (d : ℝ) := by positivity
  rcases eq_or_ne (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) 0 with h0 | hpos_ne
  · have hvol0 : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hR0 : symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [symmetrizedRadius_def, finrank_euclideanSpace_fin, ite_eq_right (NeZero.ne d),
        hvol0, zero_div, Real.zero_rpow (inv_ne_zero hd_pos.ne')]
    have hbot : symmetrizedBallOpens volume Ω = ⊥ := SetLike.ext' (by
      rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume hfin, hR0,
        Metric.ball_zero]; rfl)
    rw [hbot, torsionalRigidity_bot, hvol0, Real.zero_rpow hexp_pos.ne', mul_zero]
  · have hpos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) := pos_iff_ne_zero.2 hpos_ne
    set R := symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have hR : 0 < R := symmetrizedRadius_pos volume hpos hfin
    have hball_eq : symmetrizedBallOpens volume Ω = ballOpen 0 R := SetLike.ext' (by
      rw [coe_symmetrizedBallOpens, coe_ballOpen]
      exact symmetrizedBall_eq_ball_symmetrizedRadius volume hfin)
    have hvol_eq : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) =
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [measureReal_def, measureReal_def, addHaar_ball_symmetrizedRadius volume hfin]
    have hv_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      ENNReal.toReal_pos hpos_ne hfin
    have hinv := volume_rpow_mul_torsionalRigidity_ball (0 : EuclideanSpace ℝ (Fin d)) hR
    rw [hvol_eq, ← hball_eq] at hinv
    calc torsionalRigidity (symmetrizedBallOpens volume Ω)
        = (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
            torsionalRigidity (symmetrizedBallOpens volume Ω)) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (((d : ℝ) + 2) / (d : ℝ)) := by
            rw [mul_comm, ← mul_assoc, ← Real.rpow_add hv_pos, add_neg_cancel, Real.rpow_zero,
              one_mul]
      _ = _ := by rw [hinv]

/-- **Pólya–Saint-Venant Inequality**: for every bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), torsional
rigidity increases under Schwarz symmetrization: `T(Ω) ≤ T(Ω*)`. -/
theorem torsionalRigidity_le_symmetrizedBallOpens [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    torsionalRigidity Ω ≤ torsionalRigidity (symmetrizedBallOpens volume Ω) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by decide
  let u : W1p0 volume Ω 2 := torsionStressFunction hΩ
  let uS : W1p0 volume (symmetrizedBallOpens volume Ω) 2 :=
    W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  have hpair : torsionPairing uS = torsionPairing u := by
    let fS : EuclideanSpace ℝ (Fin d) → ℝ :=
      W1p.value (uS : W1p volume (symmetrizedBallOpens volume Ω) 2)
    have hres : (∫ x, fS x ∂volume.restrict
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        ∫ x, fS x ∂volume.restrict
          (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      congrArg (fun ν ↦ ∫ x, fS x ∂ν) (by rw [coe_symmetrizedBallOpens])
    rw [torsionPairing_def, torsionPairing_def]
    exact hres.trans <| (W1p0.setIntegral_comp_abs_schwarzSymmetrization (μ := volume)
      hΩ hp1 hp_top u measurable_id).trans <|
      integral_congr_ae ((value_torsionStressFunction_ae_nonneg hΩ).mono fun _ ↦ abs_of_nonneg)
  have henergy : dirichletEnergy uS ≤ dirichletEnergy u := by
    rw [dirichletEnergy_def, dirichletEnergy_def]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (W1p0.norm_gradient_schwarzSymmetrization_le hΩ hp1 hp_top u) 2
  have hJ : torsionFunctional u ≤ torsionFunctional uS := by
    rw [torsionFunctional_def, torsionFunctional_def, hpair]; linarith
  calc torsionalRigidity Ω
      = 4 * torsionPairing u :=
        torsionalRigidity_eq_four_mul_torsionPairing_torsionStressFunction hΩ
    _ = 4 * torsionFunctional u := by rw [torsionFunctional_torsionStressFunction hΩ]
    _ ≤ 4 * torsionFunctional uS := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ torsionalRigidity (symmetrizedBallOpens volume Ω) :=
        four_mul_torsionFunctional_le_torsionalRigidity
          (isBounded_symmetrizedBallOpens volume hΩ) uS

private theorem continuous_w1p_torsionExpr {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    Continuous (fun u : W1p volume Ω 2 ↦
      2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x) -
        ‖W1p.gradient u‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hfin
  have hexpr : (fun u : W1p volume Ω 2 ↦
      2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x) - ‖W1p.gradient u‖ ^ 2) =
      fun u : W1p volume Ω 2 ↦
        2 * W1p.integralL u - ‖W1p.gradient u‖ ^ 2 := by
    ext u; rw [W1p.integralL_apply]
  rw [hexpr]; fun_prop

private theorem four_mul_torsionFunctional_le_symmetrizedBallOpens_of_volume_ne_top [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) (u : W1p0 volume Ω 2) :
    4 * torsionFunctional u ≤ torsionalRigidity (symmetrizedBallOpens volume Ω) := by
  have hΩS_bdd : Bornology.IsBounded
      (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_symmetrizedBallOpens]; exact isBounded_symmetrizedBall volume hfin
  have hclosed : IsClosed {w : W1p volume Ω 2 |
      4 * (2 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value w x) -
        ‖W1p.gradient w‖ ^ 2) ≤ torsionalRigidity (symmetrizedBallOpens volume Ω)} :=
    isClosed_le (continuous_const.mul (continuous_w1p_torsionExpr hfin)) continuous_const
  have hmem := w1p0Submodule_subset_of_isClosed (p := 2) hclosed (fun φ ↦ ?_) u.property
  · simpa [torsionFunctional_def, torsionPairing_def, dirichletEnergy_def] using hmem
  · obtain ⟨R, _, hball⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball_lt
      (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d))
    let U : Opens (EuclideanSpace ℝ (Fin d)) := Ω ⊓ ballOpen 0 R
    have hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBounded_ballOpen 0 R).subset inf_le_right
    have hsuppU : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ (U : Set _) :=
      subset_inter φ.tsupport_subset (by rwa [coe_ballOpen])
    let φU : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsuppU⟩
    let uU : W1p0 volume U 2 :=
      ⟨W1p.ofTestFunctionₗ volume U 2 φU, W1p.ofTestFunctionₗ_mem_w1p0Submodule φU⟩
    have hv_eq : (∫ x in (Ω : Set _), W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x) =
        torsionPairing uU := by
      rw [torsionPairing_def,
        integral_congr_ae (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ),
        integral_congr_ae (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := 2) φU)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsuppU hm)).symm
    have hgrad_all : ∀ {W : Opens (EuclideanSpace ℝ (Fin d))} (ψ : 𝓓(W, ℝ)),
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume W 2 ψ)‖ ^ 2 =
          ∫ x, ‖∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := fun {W} ψ ↦ by
      let uW : W1p0 volume W 2 :=
        ⟨W1p.ofTestFunctionₗ volume W 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
      have h1 : ‖W1p.gradient (W1p.ofTestFunctionₗ volume W 2 ψ)‖ ^ 2 =
          ∫ x in (W : Set (EuclideanSpace ℝ (Fin d))),
            ‖W1p.gradient (uW : W1p volume W 2) x‖ ^ 2 := by
        rw [← dirichletEnergy_eq_setIntegral, dirichletEnergy_def]
      have hgae : (fun x ↦ ‖W1p.gradient (uW : W1p volume W 2) x‖ ^ 2)
          =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ ‖∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ] with x hx
        dsimp only [uW]; rw [W1p.gradient_ofTestFunctionₗ, hx]
      rw [h1, integral_congr_ae hgae]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hf0 : fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
        fderiv_of_notMem_tsupport ℝ fun hx' ↦ hx (ψ.tsupport_subset hx')
      simp [gradient, hf0]
    have hmonoS : symmetrizedBallOpens volume U ≤ symmetrizedBallOpens volume Ω := by
      rw [← SetLike.coe_subset_coe, coe_symmetrizedBallOpens, coe_symmetrizedBallOpens]
      exact symmetrizedBall_mono volume (SetLike.coe_subset_coe.2 inf_le_left)
    calc 4 * (2 * (∫ x in (Ω : Set _), W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x) -
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2)
        = 4 * torsionFunctional uU := by
            rw [torsionFunctional_def, dirichletEnergy_def, hv_eq, hgrad_all φ, hgrad_all φU]; rfl
      _ ≤ torsionalRigidity U := four_mul_torsionFunctional_le_torsionalRigidity hU_bdd uU
      _ ≤ torsionalRigidity (symmetrizedBallOpens volume U) :=
          torsionalRigidity_le_symmetrizedBallOpens hU_bdd
      _ ≤ torsionalRigidity (symmetrizedBallOpens volume Ω) :=
          torsionalRigidity_mono hmonoS hΩS_bdd

/-- Every open set `Ω ⊆ ℝ^d` (`d ≥ 1`) of finite Lebesgue measure has a genuinely bounded-above
torsion functional range on `W^{1,2}_0(Ω)`. -/
theorem bddAbove_range_torsionFunctional_of_volume_ne_top [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    BddAbove (Set.range (torsionFunctional (Omega := Ω))) := by
  refine ⟨torsionalRigidity (symmetrizedBallOpens volume Ω) / 4, ?_⟩
  rintro _ ⟨u, rfl⟩
  linarith [four_mul_torsionFunctional_le_symmetrizedBallOpens_of_volume_ne_top hfin u]

/-- **Pólya–Saint-Venant Inequality for arbitrary finite-measure open sets**: for any open set
`Ω ⊆ ℝ^d` (`d ≥ 1`) with `volume Ω ≠ ∞`, `T(Ω) ≤ T(Ω*)`. -/
theorem torsionalRigidity_le_symmetrizedBallOpens_of_volume_ne_top [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    torsionalRigidity Ω ≤ torsionalRigidity (symmetrizedBallOpens volume Ω) := by
  rw [torsionalRigidity_def]
  have hle : sSup (Set.range (torsionFunctional (Omega := Ω))) ≤
      torsionalRigidity (symmetrizedBallOpens volume Ω) / 4 := by
    refine csSup_le ⟨0, 0, torsionFunctional_zero⟩ ?_
    rintro _ ⟨u, rfl⟩
    linarith [four_mul_torsionFunctional_le_symmetrizedBallOpens_of_volume_ne_top hfin u]
  linarith

private theorem exists_cut_testFunction_of_disjoint {A B V : Opens (EuclideanSpace ℝ (Fin d))}
    (hdAB : Disjoint (A : Set (EuclideanSpace ℝ (Fin d))) (B : Set _))
    (φ : 𝓓(V, ℝ)) (hts : tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ (A : Set _) ∪ (B : Set _)) :
    ∃ ψ : 𝓓(A, ℝ), ∀ x, (ψ : _ → ℝ) x = (A : Set _).indicator (φ : _ → ℝ) x := by
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) \ (B : Set _)
  have hK_cpt : IsCompact K := φ.hasCompactSupport.isCompact.diff B.isOpen
  have hK_sub : K ⊆ (A : Set _) := fun x ⟨hxK, hxB⟩ ↦
    (hts hxK).resolve_right hxB
  let f : EuclideanSpace ℝ (Fin d) → ℝ := (A : Set _).indicator (φ : _ → ℝ)
  have hf_zero : ∀ x ∉ K, f x = 0 := fun x hxK ↦ by
    dsimp only [f]
    by_cases hxA : x ∈ (A : Set (EuclideanSpace ℝ (Fin d)))
    · rw [Set.indicator_of_mem hxA]
      exact image_eq_zero_of_notMem_tsupport fun hxT ↦ hxK ⟨hxT, Set.disjoint_left.1 hdAB hxA⟩
    · exact Set.indicator_of_notMem hxA _
  have hf_supp : Function.support f ⊆ K := fun x hx ↦ by by_contra hxK; exact hx (hf_zero x hxK)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hxA : x ∈ (A : Set (EuclideanSpace ℝ (Fin d)))
    · refine φ.contDiff.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [A.isOpen.mem_nhds hxA] with y hy using Set.indicator_of_mem hy _
    · refine (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds fun h ↦ hxA (hK_sub h)] with y hy
        using hf_zero y hy
  exact ⟨⟨f, hf_smooth, HasCompactSupport.of_support_subset_isCompact hK_cpt hf_supp,
    ((closure_mono hf_supp).trans_eq hK_cpt.isClosed.closure_eq).trans hK_sub⟩, fun _ ↦ rfl⟩

private theorem value_extendByZeroL_ofTestFunction_ae {A V : Opens (EuclideanSpace ℝ (Fin d))}
    (hAV : A ≤ V) {φ : 𝓓(V, ℝ)} {ψ : 𝓓(A, ℝ)}
    (hψ : ∀ x, (ψ : _ → ℝ) x = (A : Set _).indicator (φ : _ → ℝ) x) :
    (W1p.value (W1p0.extendByZeroL hAV
        ⟨W1p.ofTestFunctionₗ volume A 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ :
        W1p volume V 2) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))]
      (A : Set _).indicator (φ : _ → ℝ) := by
  let uA : W1p0 volume A 2 :=
    ⟨W1p.ofTestFunctionₗ volume A 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hext := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) A.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.2 hAV) (W1p.value (uA : W1p volume A 2))
  rw [EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet] at hext ⊢
  filter_upwards [hext, (ae_restrict_iff' A.isOpen.measurableSet).1
    (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := A) (p := 2) ψ)] with x hx1 hx2 hxV
  change (W1p.value (W1p0.extendByZeroL hAV uA : W1p volume V 2) : _ → ℝ) x = _
  rw [W1p0.value_extendByZeroL, hx1 hxV]
  by_cases hxA : x ∈ (A : Set (EuclideanSpace ℝ (Fin d)))
  · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA, hx2 hxA, hψ x,
      Set.indicator_of_mem hxA]
  · simp [hxA]

private theorem norm_add_sq_map {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : V →ₗ[ℝ] H) (u v : V) :
    ‖L (u + v)‖ ^ 2 = ‖L u‖ ^ 2 + 2 * ⟪L u, L v⟫_ℝ + ‖L v‖ ^ 2 := by
  rw [map_add, norm_add_sq_real]

private theorem dirichletEnergy_add_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p0 volume Ω 2) :
    dirichletEnergy (u + v) = dirichletEnergy u + 2 * dirichletBilin u v + dirichletEnergy v := by
  simpa only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, ← dirichletEnergy_def, ← dirichletBilin_def] using
    norm_add_sq_map ((W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).toLinearMap.comp
      (w1p0Submodule volume Ω 2).toSubmodule.subtype) u v

private theorem torsionFunctional_add_of_dirichletBilin_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w₁ w₂ : W1p0 volume Ω 2) (h0 : dirichletBilin w₁ w₂ = 0) :
    torsionFunctional (w₁ + w₂) = torsionFunctional w₁ + torsionFunctional w₂ := by
  have hp := torsionPairing_add hΩ w₁ w₂
  have he := dirichletEnergy_add_eq w₁ w₂
  rw [torsionFunctional_def, torsionFunctional_def, torsionFunctional_def, hp, he, h0]
  ring

private theorem torsionFunctional_extendByZeroL_add_of_disjoint
    {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint (U₁ : Set (EuclideanSpace ℝ (Fin d))) (U₂ : Set _))
    (hU₁₂ : Bornology.IsBounded ((U₁ ⊔ U₂ : Opens _) : Set (EuclideanSpace ℝ (Fin d))))
    (v₁ : W1p0 volume U₁ 2) (v₂ : W1p0 volume U₂ 2) :
    torsionFunctional (W1p0.extendByZeroL le_sup_left v₁ + W1p0.extendByZeroL le_sup_right v₂) =
      torsionFunctional v₁ + torsionFunctional v₂ := by
  have hbilin0 : dirichletBilin (W1p0.extendByZeroL (Omega' := U₁ ⊔ U₂) le_sup_left v₁)
      (W1p0.extendByZeroL (Omega' := U₁ ⊔ U₂) le_sup_right v₂) = 0 := by
    rw [dirichletBilin_eq_setIntegral,
      W1p0.gradient_extendByZeroL (Omega' := U₁ ⊔ U₂) le_sup_left v₁,
      W1p0.gradient_extendByZeroL (Omega' := U₁ ⊔ U₂) le_sup_right v₂]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) U₁.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.2 (le_sup_left : U₁ ≤ U₁ ⊔ U₂))
        (W1p.gradient (v₁ : W1p volume U₁ 2)),
      coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) U₂.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.2 (le_sup_right : U₂ ≤ U₁ ⊔ U₂))
        (W1p.gradient (v₂ : W1p volume U₂ 2))] with x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply]
    by_cases hmem1 : x ∈ (U₁ : Set (EuclideanSpace ℝ (Fin d)))
    · rw [Set.indicator_of_notMem (Set.disjoint_left.1 hdisj hmem1), inner_zero_right]
    · rw [Set.indicator_of_notMem hmem1, inner_zero_left]
  rw [torsionFunctional_add_of_dirichletBilin_eq_zero hU₁₂ _ _ hbilin0,
    torsionFunctional_extendByZeroL hU₁₂ le_sup_left v₁,
    torsionFunctional_extendByZeroL hU₁₂ le_sup_right v₂]

/-- **Disjoint-domain additivity of torsional rigidity**: for disjoint bounded open sets
`U₁, U₂ ⊆ ℝ^d` (`d ≥ 1`), `T(U₁ ⊔ U₂) = T(U₁) + T(U₂)`. -/
theorem torsionalRigidity_sup_of_disjoint [NeZero d]
    {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint (U₁ : Set (EuclideanSpace ℝ (Fin d))) (U₂ : Set _))
    (hU₁ : Bornology.IsBounded (U₁ : Set (EuclideanSpace ℝ (Fin d))))
    (hU₂ : Bornology.IsBounded (U₂ : Set (EuclideanSpace ℝ (Fin d)))) :
    torsionalRigidity (U₁ ⊔ U₂) = torsionalRigidity U₁ + torsionalRigidity U₂ := by
  have hU₁₂ : Bornology.IsBounded ((U₁ ⊔ U₂ : Opens _) : Set (EuclideanSpace ℝ (Fin d))) :=
    hU₁.union hU₂
  refine le_antisymm ?_ ?_
  · rw [torsionalRigidity_def]
    have hsup : sSup (Set.range (torsionFunctional (Omega := U₁ ⊔ U₂))) ≤
        (torsionalRigidity U₁ + torsionalRigidity U₂) / 4 := by
      refine csSup_le ⟨0, 0, torsionFunctional_zero⟩ ?_
      rintro _ ⟨ψ, rfl⟩
      have hclosed : IsClosed {w : W1p volume (U₁ ⊔ U₂) 2 |
          4 * (2 * (∫ x in ((U₁ ⊔ U₂ : Opens _) : Set _), W1p.value w x) -
            ‖W1p.gradient w‖ ^ 2) ≤ torsionalRigidity U₁ + torsionalRigidity U₂} :=
        isClosed_le
          (continuous_const.mul (continuous_w1p_torsionExpr hU₁₂.measure_lt_top.ne))
          continuous_const
      have hmem := w1p0Submodule_subset_of_isClosed (p := 2) hclosed (fun φ ↦ ?_) ψ.property
      · have hle : 4 * torsionFunctional ψ ≤ torsionalRigidity U₁ + torsionalRigidity U₂ := by
          simpa [torsionFunctional_def, torsionPairing_def, dirichletEnergy_def] using hmem
        linarith
      · obtain ⟨φ₁, hφ₁⟩ := exists_cut_testFunction_of_disjoint hdisj φ φ.tsupport_subset
        obtain ⟨φ₂, hφ₂⟩ := exists_cut_testFunction_of_disjoint hdisj.symm φ
          (φ.tsupport_subset.trans (by simp [Opens.coe_sup, Set.union_comm]))
        let u₁ : W1p0 volume U₁ 2 :=
          ⟨W1p.ofTestFunctionₗ volume U₁ 2 φ₁, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₁⟩
        let u₂ : W1p0 volume U₂ 2 :=
          ⟨W1p.ofTestFunctionₗ volume U₂ 2 φ₂, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₂⟩
        let w₁ : W1p0 volume (U₁ ⊔ U₂) 2 := W1p0.extendByZeroL le_sup_left u₁
        let w₂ : W1p0 volume (U₁ ⊔ U₂) 2 := W1p0.extendByZeroL le_sup_right u₂
        have hw_eq : W1p.ofTestFunctionₗ volume (U₁ ⊔ U₂) 2 φ =
            ((w₁ + w₂ : W1p0 volume (U₁ ⊔ U₂) 2) : W1p volume (U₁ ⊔ U₂) 2) := by
          refine W1p.ext_value (Lp.ext ?_)
          filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U₁ ⊔ U₂) (p := 2) φ,
            W1p.value_add_ae (w₁ : W1p volume (U₁ ⊔ U₂) 2) (w₂ : W1p volume (U₁ ⊔ U₂) 2),
            value_extendByZeroL_ofTestFunction_ae (le_sup_left : U₁ ≤ U₁ ⊔ U₂) hφ₁,
            value_extendByZeroL_ofTestFunction_ae (le_sup_right : U₂ ≤ U₁ ⊔ U₂) hφ₂,
            ae_restrict_mem (U₁ ⊔ U₂).isOpen.measurableSet]
            with x hφ hadd hw1 hw2 hxU
          rw [hφ, Submodule.coe_add, hadd, Pi.add_apply, hw1, hw2]
          rcases hxU with hx1 | hx2
          · simp [hx1, Set.disjoint_left.1 hdisj hx1]
          · simp [Set.disjoint_right.1 hdisj hx2, hx2]
        have hJw := torsionFunctional_extendByZeroL_add_of_disjoint hdisj hU₁₂ u₁ u₂
        change 4 * (2 * (∫ x in ((U₁ ⊔ U₂ : Opens _) : Set _),
            W1p.value (W1p.ofTestFunctionₗ volume (U₁ ⊔ U₂) 2 φ) x) -
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume (U₁ ⊔ U₂) 2 φ)‖ ^ 2) ≤
          torsionalRigidity U₁ + torsionalRigidity U₂
        rw [hw_eq, ← dirichletEnergy_def, ← torsionPairing_def, ← torsionFunctional_def, hJw]
        linarith [four_mul_torsionFunctional_le_torsionalRigidity hU₁ u₁,
          four_mul_torsionFunctional_le_torsionalRigidity hU₂ u₂]
    linarith
  · have hadd_le : ∀ (v₁ : W1p0 volume U₁ 2) (v₂ : W1p0 volume U₂ 2),
        4 * torsionFunctional v₁ + 4 * torsionFunctional v₂ ≤ torsionalRigidity (U₁ ⊔ U₂) := by
      intro v₁ v₂
      have hJw := torsionFunctional_extendByZeroL_add_of_disjoint hdisj hU₁₂ v₁ v₂
      linarith [four_mul_torsionFunctional_le_torsionalRigidity hU₁₂
        (W1p0.extendByZeroL le_sup_left v₁ + W1p0.extendByZeroL le_sup_right v₂)]
    have h1 : ∀ v₂ : W1p0 volume U₂ 2,
        torsionalRigidity U₁ + 4 * torsionFunctional v₂ ≤ torsionalRigidity (U₁ ⊔ U₂) := fun v₂ ↦ by
      rw [torsionalRigidity_def (Omega := U₁)]
      have hsup1 : sSup (Set.range (torsionFunctional (Omega := U₁))) ≤
          (torsionalRigidity (U₁ ⊔ U₂) - 4 * torsionFunctional v₂) / 4 := by
        refine csSup_le ⟨0, 0, torsionFunctional_zero⟩ ?_; rintro _ ⟨v₁, rfl⟩
        linarith [hadd_le v₁ v₂]
      linarith
    rw [torsionalRigidity_def (Omega := U₂)]
    have hsup2 : sSup (Set.range (torsionFunctional (Omega := U₂))) ≤
        (torsionalRigidity (U₁ ⊔ U₂) - torsionalRigidity U₁) / 4 := by
      refine csSup_le ⟨0, 0, torsionFunctional_zero⟩ ?_; rintro _ ⟨v₂, rfl⟩; linarith [h1 v₂]
    linarith

/-- **Counterexample to the naive converse of Saint-Venant equality rigidity**: in `ℝ¹`,
the punctured interval `Ω = (-1, 0) ∪ (0, 1)` is bounded, nonempty, satisfies
`(Ω : Set _) =ᵐ[volume] B(0, 1)` and `fraenkelAsymmetry volume Ω = 0`, yet removing `{0}` (positive
`2`-capacity, zero Lebesgue measure) strictly lowers torsional rigidity: `T(Ω) < T(Ω*)`. -/
theorem exists_punctured_interval_ae_eq_ball_torsionalRigidity_lt :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin 1)),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 1))) =ᵐ[volume]
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1))
          (symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      fraenkelAsymmetry volume (Ω : Set (EuclideanSpace ℝ (Fin 1))) = 0 ∧
      torsionalRigidity Ω < torsionalRigidity (symmetrizedBallOpens volume Ω) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := nontrivial_euclideanSpace_of_neZero
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  let U₁ : Opens (EuclideanSpace ℝ (Fin 1)) := ballOpen (-(1 / 2 : ℝ) • e₀) (1 / 2)
  let U₂ : Opens (EuclideanSpace ℝ (Fin 1)) := ballOpen ((1 / 2 : ℝ) • e₀) (1 / 2)
  let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := U₁ ⊔ U₂
  have hmem_U₁ : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ (U₁ : Set _) ↔ |x 0 + 1 / 2| < 1 / 2 := by
    intro x; rw [coe_ballOpen, Metric.mem_ball, dist_eq_norm, he₀_norm]
    have hcoord : (x - -(1 / 2 : ℝ) • e₀) 0 = x 0 + 1 / 2 := by simp [e₀]
    rw [hcoord]
  have hmem_U₂ : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ (U₂ : Set _) ↔ |x 0 - 1 / 2| < 1 / 2 := by
    intro x; rw [coe_ballOpen, Metric.mem_ball, dist_eq_norm, he₀_norm]
    have hcoord : (x - (1 / 2 : ℝ) • e₀) 0 = x 0 - 1 / 2 := by simp [e₀]
    rw [hcoord]
  have hdisj : Disjoint (U₁ : Set (EuclideanSpace ℝ (Fin 1))) (U₂ : Set _) :=
    Set.disjoint_left.2 fun x hx1 hx2 ↦ by
      rw [hmem_U₁] at hx1; rw [hmem_U₂] at hx2; linarith [abs_lt.1 hx1, abs_lt.1 hx2]
  have hΩ_eq_diff : (Ω : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0} := by
    ext x
    rw [Opens.coe_sup, Set.mem_union, hmem_U₁, hmem_U₂, Set.mem_sdiff, Set.mem_singleton_iff,
      Metric.mem_ball, dist_zero_right, he₀_norm,
      show (x = 0 ↔ x 0 = 0) from ⟨fun h ↦ by simp [h], fun h ↦ by ext i; fin_cases i; exact h⟩]
    constructor
    · rintro (h1 | h2)
      · exact ⟨abs_lt.2 ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩,
          by linarith [(abs_lt.1 h1).2]⟩
      · exact ⟨abs_lt.2 ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩,
          by linarith [(abs_lt.1 h2).1]⟩
    · rintro ⟨hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (abs_lt.2 ⟨by linarith [(abs_lt.1 hb).1], by linarith⟩)
      · exact Or.inr (abs_lt.2 ⟨by linarith, by linarith [(abs_lt.1 hb).2]⟩)
  have hae_ball : (Ω : Set (EuclideanSpace ℝ (Fin 1))) =ᵐ[volume]
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [hΩ_eq_diff]
    exact sdiff_ae_eq_self.2 (measure_mono_null Set.inter_subset_right (measure_singleton 0))
  have hvol_eq : volume (Ω : Set (EuclideanSpace ℝ (Fin 1))) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := measure_congr hae_ball
  have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hR1 : symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
    rw [symmetrizedRadius_def, ite_eq_right (by rw [finrank_euclideanSpace_fin]; decide),
      show volume.real (Ω : Set (EuclideanSpace ℝ (Fin 1))) =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) by
        rw [measureReal_def, measureReal_def, hvol_eq],
      div_self hω_pos.ne', Real.one_rpow]
  have hΩS_eq : symmetrizedBallOpens volume Ω = ballOpen (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    SetLike.ext' (by
      rw [coe_symmetrizedBallOpens, coe_ballOpen,
        symmetrizedBall_eq_ball_symmetrizedRadius volume
          (hvol_eq.trans_lt measure_ball_lt_top).ne, hR1])
  have hα0 : fraenkelAsymmetry volume (Ω : Set (EuclideanSpace ℝ (Fin 1))) = 0 :=
    (fraenkelAsymmetry_eq_zero_iff volume Ω.isOpen.measurableSet.nullMeasurableSet
      (hvol_eq ▸ Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one)
      (hvol_eq.trans_lt measure_ball_lt_top).ne).2 ⟨0, by rwa [hR1]⟩
  have hT_lt : torsionalRigidity Ω < torsionalRigidity (symmetrizedBallOpens volume Ω) := by
    rw [hΩS_eq, torsionalRigidity_sup_of_disjoint hdisj (isBounded_ballOpen _ _)
      (isBounded_ballOpen _ _),
      torsionalRigidity_ball (-(1 / 2 : ℝ) • e₀) (by norm_num : (0 : ℝ) < 1 / 2),
      torsionalRigidity_ball ((1 / 2 : ℝ) • e₀) (by norm_num : (0 : ℝ) < 1 / 2),
      torsionalRigidity_ball (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one]
    norm_num at *; linarith
  exact ⟨Ω, (isBounded_ballOpen _ _).union (isBounded_ballOpen _ _),
    ⟨(1 / 2 : ℝ) • e₀, Or.inr (by
      rw [show (U₂ : Set _) = Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 2) from coe_ballOpen _ _]
      exact Metric.mem_ball_self (by norm_num))⟩,
    by rwa [hR1], hα0, hT_lt⟩

end ScaleInvariantAndPolya

/-! ### 2. Exact Planar Ellipse Torsion Stress Function and Torsional Rigidity -/

section PlanarEllipse

/-- The planar ellipse set `{x ∈ ℝ² | (x 0 / a)² + (x 1 / b)² < 1}` is open for all `a, b : ℝ`. -/
theorem isOpen_planarEllipse (a b : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin 2) | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 < 1} :=
  isOpen_lt (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.div_const a).pow 2).add
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.div_const b).pow 2)))) continuous_const

/-- The open planar ellipse `{x ∈ ℝ² | (x 0 / a)² + (x 1 / b)² < 1}` bundled as an element of
`Opens (EuclideanSpace ℝ (Fin 2))`. For `a > 0` and `b > 0` this is the bounded centered ellipse
with semi-axes `a` and `b`. -/
def planarEllipseOpen (a b : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 < 1},
    isOpen_planarEllipse a b⟩

/-- Definitional formula for `planarEllipseOpen`. -/
theorem planarEllipseOpen_def (a b : ℝ) :
    planarEllipseOpen a b =
      ⟨{x : EuclideanSpace ℝ (Fin 2) | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 < 1},
        isOpen_planarEllipse a b⟩ := by rfl

@[simp, grind =]
theorem coe_planarEllipseOpen (a b : ℝ) :
    (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 < 1} := by rfl

@[simp, grind =]
theorem mem_planarEllipseOpen {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarEllipseOpen a b ↔ (x 0 / a) ^ 2 + (x 1 / b) ^ 2 < 1 := by rfl

/-- When `a = b = R > 0`, `planarEllipseOpen R R` coincides with `ballOpen 0 R`. -/
theorem planarEllipseOpen_self_eq_ballOpen {R : ℝ} (hR : 0 < R) :
    planarEllipseOpen R R = ballOpen (0 : EuclideanSpace ℝ (Fin 2)) R := by
  apply SetLike.ext'; ext x
  rw [coe_planarEllipseOpen, coe_ballOpen, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
    ← sq_lt_sq₀ (norm_nonneg x) hR.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow, div_pow, ← add_div,
    div_lt_one (sq_pos_of_pos hR)]

private def diagPlanarCLM (α β : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![α, β])

private theorem diagPlanarCLM_apply_zero (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagPlanarCLM α β x 0 = α * x 0 := by
  rw [diagPlanarCLM, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]; simp

private theorem diagPlanarCLM_apply_one (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagPlanarCLM α β x 1 = β * x 1 := by
  rw [diagPlanarCLM, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]; simp

private theorem diagPlanarCLM_comp_apply {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    diagPlanarCLM a b (diagPlanarCLM a⁻¹ b⁻¹ x) = x := by
  ext i; fin_cases i
  · change diagPlanarCLM a b (diagPlanarCLM a⁻¹ b⁻¹ x) 0 = x 0
    rw [diagPlanarCLM_apply_zero, diagPlanarCLM_apply_zero, ← mul_assoc, mul_inv_cancel₀ ha,
      one_mul]
  · change diagPlanarCLM a b (diagPlanarCLM a⁻¹ b⁻¹ x) 1 = x 1
    rw [diagPlanarCLM_apply_one, diagPlanarCLM_apply_one, ← mul_assoc, mul_inv_cancel₀ hb,
      one_mul]

private theorem diagPlanarCLM_inv_comp_apply {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) :
    diagPlanarCLM a⁻¹ b⁻¹ (diagPlanarCLM a b y) = y := by
  ext i; fin_cases i
  · change diagPlanarCLM a⁻¹ b⁻¹ (diagPlanarCLM a b y) 0 = y 0
    rw [diagPlanarCLM_apply_zero, diagPlanarCLM_apply_zero, ← mul_assoc, inv_mul_cancel₀ ha,
      one_mul]
  · change diagPlanarCLM a⁻¹ b⁻¹ (diagPlanarCLM a b y) 1 = y 1
    rw [diagPlanarCLM_apply_one, diagPlanarCLM_apply_one, ← mul_assoc, inv_mul_cancel₀ hb,
      one_mul]

private theorem det_diagPlanarCLM (α β : ℝ) : (diagPlanarCLM α β).det = α * β := by
  rw [diagPlanarCLM, Matrix.det_toEuclideanCLM_diagonal, Fin.prod_univ_two]; simp

private theorem preimage_diagPlanarCLM_unitBall (a b : ℝ) :
    diagPlanarCLM a⁻¹ b⁻¹ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
    ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    diagPlanarCLM_apply_zero, diagPlanarCLM_apply_one, coe_planarEllipseOpen, Set.mem_ofPred_eq,
    div_eq_inv_mul, div_eq_inv_mul]

/-- Every open planar ellipse `planarEllipseOpen a b` with `a > 0`, `b > 0` is bounded. -/
theorem isBounded_planarEllipseOpen {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Bornology.IsBounded (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := a + b)).subset
    fun x hx ↦ ?_
  rw [coe_planarEllipseOpen, Set.mem_ofPred_eq] at hx
  have hx0 : (x 0 / a) ^ 2 < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hx
  have hx1 : (x 1 / b) ^ 2 < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hx
  have habs0 : |x 0| < a := by
    have h := (sq_lt_one_iff_abs_lt_one (x 0 / a)).1 hx0
    rwa [abs_div, abs_of_pos ha, div_lt_one ha] at h
  have habs1 : |x 1| < b := by
    have h := (sq_lt_one_iff_abs_lt_one (x 1 / b)).1 hx1
    rwa [abs_div, abs_of_pos hb, div_lt_one hb] at h
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg x) (by positivity),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- The origin `0` belongs to `planarEllipseOpen a b` for all `a, b : ℝ`. -/
theorem zero_mem_planarEllipseOpen (a b : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarEllipseOpen a b := by
  simp [mem_planarEllipseOpen]

/-- **Exact `ℝ≥0∞` volume of an open planar ellipse**: for `a > 0`, `b > 0`,
`volume (planarEllipseOpen a b) = ENNReal.ofReal (Real.pi * a * b)`. -/
theorem volume_planarEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal (Real.pi * a * b) := by
  have hdet : LinearMap.det (diagPlanarCLM a⁻¹ b⁻¹).toLinearMap ≠ 0 := by
    rw [← ContinuousLinearMap.det, det_diagPlanarCLM]
    exact mul_ne_zero (inv_ne_zero ha.ne') (inv_ne_zero hb.ne')
  rw [← preimage_diagPlanarCLM_unitBall a b,
    show (diagPlanarCLM a⁻¹ b⁻¹ : _ → _) = (diagPlanarCLM a⁻¹ b⁻¹).toLinearMap from rfl,
    Measure.addHaar_preimage_linearMap volume hdet,
    ← ContinuousLinearMap.det, det_diagPlanarCLM, ← mul_inv, inv_inv,
    abs_of_pos (mul_pos ha hb), EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one,
    one_pow, one_mul, ← ENNReal.ofReal_mul (mul_nonneg ha.le hb.le)]
  ring_nf

/-- **Exact area of an open planar ellipse**: for `a > 0`, `b > 0`,
`volume.real (planarEllipseOpen a b) = Real.pi * a * b`. -/
theorem volume_real_planarEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.real (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2))) =
      Real.pi * a * b := by
  rw [measureReal_def, volume_planarEllipse ha hb, ENNReal.toReal_ofReal (by positivity)]

/-- **Exact torsional rigidity of the planar unit disk**: `T(B(0, 1)) = π / 2` in `ℝ²`. -/
theorem torsionalRigidity_unitDisk :
    torsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi / 2 := by
  rw [torsionalRigidity_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one, measureReal_def,
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal Real.pi_nonneg]
  norm_num; ring

private def ellipseStressProfile (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a ^ 2 * b ^ 2 / (2 * (a ^ 2 + b ^ 2)) * (1 - (x 0 / a) ^ 2 - (x 1 / b) ^ 2)

private theorem contDiff_ellipseStressProfile (a b : ℝ) :
    ContDiff ℝ 2 (ellipseStressProfile a b) := by
  unfold ellipseStressProfile
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.mul ((contDiff_const.sub ((hc0.div_const a).pow 2)).sub
    ((hc1.div_const b).pow 2))

private theorem laplacian_coord_sq (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y i) ^ 2) x = 2 := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hsq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y i) ^ 2) = fun y ↦ ℓ y * ℓ y := by
    ext y; simp [ℓ, sq]
  have hΔℓ : Δ (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 := by
    ext y
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (EuclideanSpace.basisFun (Fin 2) ℝ)) y]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [iteratedFDeriv_two_apply, show fderiv ℝ (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ ℓ from
      funext fun _ ↦ ℓ.fderiv, fderiv_const_apply, zero_apply, zero_apply]
  have hgradℓ : ‖∇ (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 = 1 := by
    rw [norm_gradient_eq_norm_fderiv, ℓ.fderiv]
    refine le_antisymm
      ((sq_le_one_iff₀ (norm_nonneg ℓ)).2 <| ContinuousLinearMap.opNorm_le_bound ℓ zero_le_one
        fun v ↦ by rw [one_mul]; exact PiLp.norm_apply_le v i) ?_
    have h1 : (1 : ℝ) ≤ ‖ℓ‖ := by
      have := ℓ.le_opNorm (EuclideanSpace.single i (1 : ℝ))
      rwa [show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 by simp,
        show ‖ℓ (EuclideanSpace.single i (1 : ℝ))‖ = 1 by simp [ℓ], mul_one] at this
    nlinarith
  rw [hsq, ℓ.contDiff.contDiffAt.laplacian_fun_mul ℓ.contDiff.contDiffAt, hΔℓ, Pi.zero_apply,
    mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq, hgradℓ, mul_one]

private theorem laplacian_ellipseStressProfile {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (ellipseStressProfile a b) x = -1 := by
  let c₀ : ℝ := a ^ 2 * b ^ 2 / (2 * (a ^ 2 + b ^ 2))
  let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2
  let q₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 1) ^ 2
  have hq₀ : ContDiff ℝ 2 q₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2
  have hq₁ : ContDiff ℝ 2 q₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2
  let s₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ a⁻¹ ^ 2 • q₀ y
  let s₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ b⁻¹ ^ 2 • q₁ y
  have hs₀ : ContDiff ℝ 2 s₀ := hq₀.const_smul (a⁻¹ ^ 2)
  have hs₁ : ContDiff ℝ 2 s₁ := hq₁.const_smul (b⁻¹ ^ 2)
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) - s₀
  have hg₁ : ContDiff ℝ 2 g₁ := contDiff_const.sub hs₀
  have hsub_cd : ContDiff ℝ 2 (g₁ - s₁) := hg₁.sub hs₁
  have hfun : ellipseStressProfile a b = c₀ • (g₁ - s₁) := by
    ext y
    dsimp only [ellipseStressProfile, c₀, q₀, q₁, s₀, s₁, g₁, Pi.smul_apply, Pi.sub_apply]
    simp only [smul_eq_mul, div_eq_inv_mul, mul_pow]
  rw [hfun, laplacian_smul c₀ hsub_cd.contDiffAt,
    hg₁.contDiffAt.laplacian_sub hs₁.contDiffAt,
    contDiff_const.contDiffAt.laplacian_sub hs₀.contDiffAt,
    show s₀ = a⁻¹ ^ 2 • q₀ from rfl, show s₁ = b⁻¹ ^ 2 • q₁ from rfl,
    laplacian_smul (a⁻¹ ^ 2) hq₀.contDiffAt, laplacian_smul (b⁻¹ ^ 2) hq₁.contDiffAt,
    laplacian_const, Pi.zero_apply, laplacian_coord_sq 0 x, laplacian_coord_sq 1 x]
  simp only [smul_eq_mul, c₀]
  have hab2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  field_simp [ha.ne', hb.ne', hab2]; ring

/-- **Exact weak torsion stress function of an open planar ellipse**: for `a > 0`, `b > 0`,
`u_{E_{a,b}}(x) = a² b² / (2 (a² + b²)) * (1 - (x 0 / a)² - (x 1 / b)²)` almost everywhere on
`planarEllipseOpen a b`. -/
theorem value_torsionStressFunction_planarEllipse_ae {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    W1p.value (torsionStressFunction (isBounded_planarEllipseOpen ha hb) :
        W1p volume (planarEllipseOpen a b) 2)
      =ᵐ[volume.restrict (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ a ^ 2 * b ^ 2 / (2 * (a ^ 2 + b ^ 2)) * (1 - (x 0 / a) ^ 2 - (x 1 / b) ^ 2) := by
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hB_coe : (B : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := coe_ballOpen 0 1
  let Φ := diagPlanarCLM a⁻¹ b⁻¹
  let Ψ := diagPlanarCLM a b
  have hΦ_diff : DifferentiableOn ℝ Φ (planarEllipseOpen a b) := Φ.differentiable.differentiableOn
  have hinj : InjOn Φ (planarEllipseOpen a b) := fun x₁ _ x₂ _ h12 ↦ by
    have := congrArg Ψ h12
    rwa [diagPlanarCLM_comp_apply ha.ne' hb.ne', diagPlanarCLM_comp_apply ha.ne' hb.ne'] at this
  have hmaps : MapsTo Φ (planarEllipseOpen a b) (B : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun x hx ↦ by
      rw [hB_coe, ← Set.mem_preimage, preimage_diagPlanarCLM_unitBall]
      exact hx
  have hL : ∀ x ∈ (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2))),
      ‖fderiv ℝ Φ x‖ ≤ ‖Φ‖ := fun x _ ↦ by rw [Φ.fderiv]
  have hc_pos : 0 < (a * b)⁻¹ := by positivity
  have hdet : ∀ x ∈ (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2))),
      (a * b)⁻¹ ≤ |(fderiv ℝ Φ x).det| := fun x _ ↦ by
    rw [Φ.fderiv, det_diagPlanarCLM, ← mul_inv, abs_of_pos hc_pos]
  have hΨ_maps : MapsTo Ψ (B : Set (EuclideanSpace ℝ (Fin 2))) (planarEllipseOpen a b) :=
    fun y hy ↦ by
      rw [hB_coe] at hy
      rw [← preimage_diagPlanarCLM_unitBall, Set.mem_preimage,
        diagPlanarCLM_inv_comp_apply ha.ne' hb.ne']
      exact hy
  have hΨΦ : LeftInvOn Ψ Φ (planarEllipseOpen a b) := fun x _ ↦
    diagPlanarCLM_comp_apply ha.ne' hb.ne' x
  let uB : W1p0 volume B 2 :=
    torsionStressFunction (isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let w₀ : W1p volume (planarEllipseOpen a b) 2 :=
    W1p.compL Φ (by norm_num) hΦ_diff hinj hmaps hL hc_pos hdet (uB : W1p volume B 2)
  let uE : W1p0 volume (planarEllipseOpen a b) 2 :=
    (2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)) •
      ⟨w₀, W1p.compL_mem_w1p0Submodule_of_leftInvOn Φ (by norm_num) hΦ_diff hinj hmaps hL hc_pos
        hdet Ψ.continuous.continuousOn hΨ_maps hΨΦ uB.property⟩
  let fB : EuclideanSpace ℝ (Fin 2) → ℝ := W1p.value (uB : W1p volume B 2)
  have huB_ae : fB =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
      fun y ↦ (1 ^ 2 - ‖y - 0‖ ^ 2) / (2 * (2 : ℝ)) := by
    have hball_ae : fB =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
        fun y ↦ (1 ^ 2 - ‖y - 0‖ ^ 2) / (2 * (2 : ℝ)) :=
      value_torsionStressFunction_ball_ae (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
    rwa [← hB_coe] at hball_ae
  have hpull_uB : ∀ᵐ x ∂volume.restrict (planarEllipseOpen a b : Set _),
      W1p.value (uB : W1p volume B 2) (Φ x) = (1 ^ 2 - ‖Φ x - 0‖ ^ 2) / (2 * (2 : ℝ)) :=
    ae_comp_of_map_absolutelyContinuous
      (hΦ_diff.continuousOn.aemeasurable (planarEllipseOpen a b).isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn volume (planarEllipseOpen a b).isOpen
          hΦ_diff hinj hmaps hc_pos hdet))
      huB_ae
  have huE_ae : W1p.value (uE : W1p volume (planarEllipseOpen a b) 2)
      =ᵐ[volume.restrict (planarEllipseOpen a b : Set _)] ellipseStressProfile a b := by
    filter_upwards [W1p.value_smul_ae (2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)) w₀,
      W1p.value_compL_ae Φ (by norm_num) hΦ_diff hinj hmaps hL hc_pos hdet (uB : W1p volume B 2),
      hpull_uB] with x h1 h2 h3
    change W1p.value ((2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)) • w₀) x = ellipseStressProfile a b x
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, sub_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      diagPlanarCLM_apply_zero, diagPlanarCLM_apply_one]
    dsimp only [ellipseStressProfile]
    have hab2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp [ha.ne', hb.ne', hab2]; ring
  have huE_eq : uE = torsionStressFunction (isBounded_planarEllipseOpen ha hb) := by
    refine eq_torsionStressFunction_of_isTorsionStressFunction
      (isBounded_planarEllipseOpen ha hb) ?_
    rw [isTorsionStressFunction_iff]; intro v
    have : IsFiniteMeasure
        (volume.restrict (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.2 (isBounded_planarEllipseOpen ha hb).measure_lt_top.ne
    have hΔ_eq : Δ (ellipseStressProfile a b) = fun _ ↦ (-1 : ℝ) :=
      funext (laplacian_ellipseStressProfile ha hb)
    have hΔ_mem : MemLp (Δ (ellipseStressProfile a b)) 2
        (volume.restrict (planarEllipseOpen a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [hΔ_eq]; exact memLp_const (-1 : ℝ)
    have hgreen := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (contDiff_ellipseStressProfile a b).contDiffOn huE_ae hΔ_mem v
    have hbilin : dirichletBilin uE v =
        energyFormH1 (fun _ ↦ 1) 0 0 (uE : W1p volume (planarEllipseOpen a b) 2)
          (v : W1p volume (planarEllipseOpen a b) 2) := by
      rw [dirichletBilin_eq_setIntegral, energyFormH1_one_zero_zero_apply]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hbilin, hgreen, torsionPairing_def, hΔ_eq]; simp
  rw [← huE_eq]; exact huE_ae

/-- **Exact Saint-Venant torsional rigidity of an open planar ellipse**: for `a > 0`, `b > 0`,
`T(planarEllipseOpen a b) = π a³ b³ / (a² + b²)`. -/
theorem torsionalRigidity_planarEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    torsionalRigidity (planarEllipseOpen a b) =
      Real.pi * a ^ 3 * b ^ 3 / (a ^ 2 + b ^ 2) := by
  let Φ := diagPlanarCLM a⁻¹ b⁻¹
  have hΦ_emb : MeasurableEmbedding (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨fun x₁ x₂ h12 ↦ ?_, Φ.continuous.measurable, fun s hs ↦ ?_⟩
    · have := congrArg (diagPlanarCLM a b) h12
      rwa [diagPlanarCLM_comp_apply ha.ne' hb.ne', diagPlanarCLM_comp_apply ha.ne' hb.ne'] at this
    · have himg : Φ '' s = diagPlanarCLM a b ⁻¹' s := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; rwa [Set.mem_preimage, diagPlanarCLM_comp_apply ha.ne' hb.ne']
        · intro hy; exact ⟨diagPlanarCLM a b y, hy, diagPlanarCLM_inv_comp_apply ha.ne' hb.ne' y⟩
      rw [himg]; exact (diagPlanarCLM a b).continuous.measurable hs
  have hdet : LinearMap.det Φ.toLinearMap ≠ 0 := by
    rw [← ContinuousLinearMap.det, det_diagPlanarCLM]
    exact mul_ne_zero (inv_ne_zero ha.ne') (inv_ne_zero hb.ne')
  have hmap_vol : Measure.map Φ (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal (a * b) • volume := by
    rw [show (Φ : _ → _) = Φ.toLinearMap from rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
      ← ContinuousLinearMap.det, det_diagPlanarCLM, ← mul_inv, inv_inv,
      abs_of_pos (mul_pos ha hb)]
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 - ‖y‖ ^ 2) / 4
  have hab2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hG_pull : ∀ x : EuclideanSpace ℝ (Fin 2),
      ellipseStressProfile a b x =
        (2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)) * G (Φ x) := fun x ↦ by
    dsimp only [ellipseStressProfile, G, Φ]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, diagPlanarCLM_apply_zero, diagPlanarCLM_apply_one]
    field_simp [ha.ne', hb.ne', hab2]; ring
  let uB0 : W1p0 volume (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 :=
    torsionStressFunction (isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let fB0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    W1p.value (uB0 : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) 2)
  have hint_B : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, G y) = Real.pi / 8 := by
    have hTB := torsionalRigidity_eq_four_mul_integral_torsionStressFunction
      (isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1)
    rw [torsionalRigidity_unitDisk] at hTB
    have haeB_ball : fB0 =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] G := by
      filter_upwards [value_torsionStressFunction_ball_ae
        (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with y hy
      dsimp only [fB0, uB0, G]; rw [hy]; simp; ring
    have hresB : (∫ x in (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1 : Set _), fB0 x) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, fB0 x :=
      congrArg (fun ν ↦ ∫ x, fB0 x ∂ν) (by rw [coe_ballOpen])
    change Real.pi / 2 = 4 * ∫ x in (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1 : Set _), fB0 x
      at hTB
    rw [hresB, integral_congr_ae haeB_ball] at hTB; linarith
  rw [torsionalRigidity_eq_four_mul_integral_torsionStressFunction
      (isBounded_planarEllipseOpen ha hb),
    integral_congr_ae (value_torsionStressFunction_planarEllipse_ae ha hb)]
  change 4 * (∫ x in (planarEllipseOpen a b : Set _), ellipseStressProfile a b x) = _
  simp_rw [hG_pull]
  rw [integral_const_mul, ← preimage_diagPlanarCLM_unitBall a b,
    ← hΦ_emb.setIntegral_map G (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
    hmap_vol, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (mul_nonneg ha.le hb.le), smul_eq_mul, hint_B]
  field_simp [hab2]; ring

end PlanarEllipse

/-! ### 3. Sharpness of the Quadratic Fraenkel-Asymmetry Exponent `2` -/

section ExponentSharpness

/-- For every `ε > -1`, the unit-area planar ellipse `planarEllipseOpen (1 + ε) (1 + ε)⁻¹` has
area `π`, matching the unit disk `B(0, 1) ⊆ ℝ²`. -/
theorem volume_real_planarEllipse_unitArea {ε : ℝ} (hε : -1 < ε) :
    volume.real (planarEllipseOpen (1 + ε) (1 + ε)⁻¹ : Set (EuclideanSpace ℝ (Fin 2))) =
      Real.pi := by
  have h1 : 0 < 1 + ε := by linarith
  rw [volume_real_planarEllipse h1 (inv_pos.2 h1), mul_assoc, mul_inv_cancel₀ h1.ne', mul_one]

/-- For every `ε > -1`, the symmetrized ball of `planarEllipseOpen (1 + ε) (1 + ε)⁻¹` is the
planar unit disk `ballOpen 0 1`. -/
theorem symmetrizedBallOpens_planarEllipse_unitArea {ε : ℝ} (hε : -1 < ε) :
    symmetrizedBallOpens volume (planarEllipseOpen (1 + ε) (1 + ε)⁻¹) =
      ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have h1 : 0 < 1 + ε := by linarith
  have hvol : volume (planarEllipseOpen (1 + ε) (1 + ε)⁻¹ : Set (EuclideanSpace ℝ (Fin 2))) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [volume_planarEllipse h1 (inv_pos.2 h1), mul_assoc, mul_inv_cancel₀ h1.ne', mul_one,
      EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul]
  apply SetLike.ext'; rw [coe_symmetrizedBallOpens, coe_ballOpen]
  exact symmetrizedBall_eq_ball_of_measure_ball_eq volume hvol.symm

/-- **Quadratic torsional-rigidity deficit upper bound for unit-area ellipses**: for every `ε > 0`,
`T(B(0, 1)) - T(planarEllipseOpen (1 + ε) (1 + ε)⁻¹) ≤ (9 π / 4) ε²`. -/
theorem torsionalRigidity_deficit_planarEllipse_unitArea_le {ε : ℝ} (hε0 : 0 < ε) :
    torsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) -
      torsionalRigidity (planarEllipseOpen (1 + ε) (1 + ε)⁻¹) ≤
      (9 * Real.pi / 4) * ε ^ 2 := by
  have h1 : 0 < 1 + ε := by linarith
  rw [torsionalRigidity_unitDisk, torsionalRigidity_planarEllipse h1 (inv_pos.2 h1)]
  set u : ℝ := 1 + ε
  have hu2_ge : 2 ≤ u ^ 2 + u⁻¹ ^ 2 := by
    have hexp : (u - u⁻¹) ^ 2 = u ^ 2 + u⁻¹ ^ 2 - 2 := by
      rw [sub_sq, mul_assoc, mul_inv_cancel₀ h1.ne', mul_one]; ring
    linarith [sq_nonneg (u - u⁻¹)]
  have hnum_eq : Real.pi / 2 - Real.pi * u ^ 3 * u⁻¹ ^ 3 / (u ^ 2 + u⁻¹ ^ 2) =
      Real.pi * (ε * (2 + ε) / u) ^ 2 / (2 * (u ^ 2 + u⁻¹ ^ 2)) := by
    have hu3 : u ^ 3 * u⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h1.ne', one_pow]
    rw [mul_assoc Real.pi (u ^ 3) (u⁻¹ ^ 3), hu3, mul_one]
    have hpos_den : u ^ 2 + u⁻¹ ^ 2 ≠ 0 := by linarith
    dsimp only [u]; field_simp [h1.ne', hpos_den]; ring
  rw [hnum_eq]
  have hquot_le : (ε * (2 + ε) / u) ^ 2 ≤ 9 * ε ^ 2 := by
    have hq : ε * (2 + ε) / u ≤ 3 * ε := by rw [div_le_iff₀ h1]; dsimp only [u]; nlinarith
    have hq_nn : 0 ≤ ε * (2 + ε) / u := by positivity
    nlinarith [sq_nonneg (3 * ε - ε * (2 + ε) / u)]
  calc Real.pi * (ε * (2 + ε) / u) ^ 2 / (2 * (u ^ 2 + u⁻¹ ^ 2))
      ≤ Real.pi * (9 * ε ^ 2) / (2 * 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hquot_le Real.pi_pos.le)
          (by norm_num) (by linarith)
    _ = (9 * Real.pi / 4) * ε ^ 2 := by ring

private def signFlipLin (σ₀ σ₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (Matrix.diagonal ![σ₀, σ₁])

private theorem signFlipLin_apply_zero (σ₀ σ₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    signFlipLin σ₀ σ₁ x 0 = σ₀ * x 0 := by
  rw [signFlipLin, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Fin.sum_univ_two]; simp

private theorem signFlipLin_apply_one (σ₀ σ₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    signFlipLin σ₀ σ₁ x 1 = σ₁ * x 1 := by
  rw [signFlipLin, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Fin.sum_univ_two]; simp

private theorem signFlipLin_involutive (σ₀ σ₁ : ℝ) (h0 : σ₀ ^ 2 = 1) (h1 : σ₁ ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    signFlipLin σ₀ σ₁ (signFlipLin σ₀ σ₁ x) = x := by
  ext i; fin_cases i
  · change signFlipLin σ₀ σ₁ (signFlipLin σ₀ σ₁ x) 0 = x 0
    rw [signFlipLin_apply_zero, signFlipLin_apply_zero, ← mul_assoc, ← sq, h0, one_mul]
  · change signFlipLin σ₀ σ₁ (signFlipLin σ₀ σ₁ x) 1 = x 1
    rw [signFlipLin_apply_one, signFlipLin_apply_one, ← mul_assoc, ← sq, h1, one_mul]

private def signFlipLIE (σ₀ σ₁ : ℝ) (h0 : σ₀ ^ 2 = 1) (h1 : σ₁ ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toLinearEquiv :=
      { signFlipLin σ₀ σ₁ with
        invFun := signFlipLin σ₀ σ₁
        left_inv := signFlipLin_involutive σ₀ σ₁ h0 h1
        right_inv := signFlipLin_involutive σ₀ σ₁ h0 h1 }
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖signFlipLin σ₀ σ₁ x 0‖ ^ 2 + ‖signFlipLin σ₀ σ₁ x 1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs, sq_abs, signFlipLin_apply_zero, signFlipLin_apply_one,
        mul_pow, mul_pow, h0, h1, one_mul, one_mul] }

private theorem shell_coords_estimates {ε t s a₀ a₁ σ₀ σ₁ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (ht1 : 4 / 5 < t) (ht2 : t < 9 / 10)
    (hs1 : Real.sqrt (1 - t ^ 2) < s) (hs2 : s < Real.sqrt (1 - t ^ 2) + ε / 24)
    (hσ₀_sq : σ₀ ^ 2 = 1) (hσ₁_sq : σ₁ ^ 2 = 1)
    (hσ₀_opp : σ₀ * a₀ ≤ 0) (hσ₁_opp : σ₁ * a₁ ≤ 0) :
    1 ≤ (σ₀ * t - a₀) ^ 2 + (σ₁ * s - a₁) ^ 2 ∧
      (σ₀ * t / (1 + ε)) ^ 2 + (σ₁ * s / (1 + ε)⁻¹) ^ 2 < 1 := by
  have h1 : 0 < 1 + ε := by linarith
  have ht_pos : 0 < t := by linarith
  have hc_nn : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hs_pos : 0 < s := lt_of_le_of_lt (Real.sqrt_nonneg _) hs1
  refine ⟨?_, ?_⟩
  · have hsq_t : t ^ 2 ≤ (σ₀ * t - a₀) ^ 2 := by
      have : (σ₀ * t - a₀) ^ 2 = σ₀ ^ 2 * t ^ 2 - 2 * t * (σ₀ * a₀) + a₀ ^ 2 := by ring
      rw [this, hσ₀_sq, one_mul]; nlinarith [sq_nonneg a₀]
    have hs_sq : 1 - t ^ 2 < s ^ 2 := by
      have := (sq_lt_sq₀ (Real.sqrt_nonneg (1 - t ^ 2)) hs_pos.le).2 hs1
      rwa [Real.sq_sqrt hc_nn] at this
    have hsq_s : 1 - t ^ 2 < (σ₁ * s - a₁) ^ 2 := by
      have : (σ₁ * s - a₁) ^ 2 = σ₁ ^ 2 * s ^ 2 - 2 * s * (σ₁ * a₁) + a₁ ^ 2 := by ring
      rw [this, hσ₁_sq, one_mul]; nlinarith [sq_nonneg a₁]
    linarith
  · rw [div_inv_eq_mul,
      show (σ₀ * t / (1 + ε)) ^ 2 = t ^ 2 / (1 + ε) ^ 2 by
        rw [mul_div_assoc, mul_pow, hσ₀_sq, one_mul, div_pow],
      show (σ₁ * s * (1 + ε)) ^ 2 = s ^ 2 * (1 + ε) ^ 2 by
        rw [mul_assoc, mul_pow, hσ₁_sq, one_mul, mul_pow],
      div_add' _ _ _ (sq_pos_of_pos h1).ne', div_lt_one (sq_pos_of_pos h1)]
    have hc_lt : Real.sqrt (1 - t ^ 2) < 3 / 5 := (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
    have hs_sq_lt : s ^ 2 < 1 - t ^ 2 + ε / 20 + ε ^ 2 / 576 := by
      have hlt := (sq_lt_sq₀ hs_pos.le (by positivity)).2 hs2
      rw [add_sq, Real.sq_sqrt hc_nn] at hlt; nlinarith
    have h14_pos : 0 < (1 + ε) ^ 4 - 1 := by
      rw [show (1 + ε) ^ 4 - 1 = ε * (4 + 6 * ε + 4 * ε ^ 2 + ε ^ 3) by ring]; positivity
    have h14_ub : (1 + ε) ^ 4 ≤ 1 + (47 / 10) * ε := by
      have hexp : (1 + ε) ^ 4 = 1 + 4 * ε + 6 * ε ^ 2 + 4 * ε ^ 3 + ε ^ 4 := by ring
      have he2 : ε ^ 2 ≤ (1 / 10) * ε := by nlinarith
      have he3 : ε ^ 3 ≤ (1 / 100) * ε := by nlinarith
      have he4 : ε ^ 4 ≤ (1 / 1000) * ε := by nlinarith
      linarith
    have ht_sq_gt : 16 / 25 < t ^ 2 := by nlinarith
    have hp4 : 0 < (1 + ε) ^ 4 := pow_pos h1 4
    have h2 : ε ^ 2 ≤ (1 / 10) * ε := by nlinarith
    calc t ^ 2 + s ^ 2 * (1 + ε) ^ 2 * (1 + ε) ^ 2
        = t ^ 2 + (1 + ε) ^ 4 * s ^ 2 := by ring
      _ < t ^ 2 + (1 + ε) ^ 4 * (1 - t ^ 2 + ε / 20 + ε ^ 2 / 576) := by nlinarith
      _ = (1 + ε) ^ 4 - ((1 + ε) ^ 4 - 1) * t ^ 2 +
            (1 + ε) ^ 4 * (ε / 20 + ε ^ 2 / 576) := by ring
      _ < (9 / 25) * (1 + (47 / 10) * ε) + 16 / 25 +
            2 * (ε / 20 + (1 / 10) * ε / 576) := by nlinarith
      _ < (1 + ε) ^ 2 := by nlinarith [sq_nonneg ε]

/-- **Linear Fraenkel-asymmetry lower bound for unit-area ellipses**: for `0 < ε ≤ 1 / 10`,
`ε / (240 π) ≤ fraenkelAsymmetry volume (planarEllipseOpen (1 + ε) (1 + ε)⁻¹)`. -/
theorem fraenkelAsymmetry_planarEllipse_unitArea_ge {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ε / (240 * Real.pi) ≤
      fraenkelAsymmetry volume
        (planarEllipseOpen (1 + ε) (1 + ε)⁻¹ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_euclideanSpace_of_neZero
  let Eε : Set (EuclideanSpace ℝ (Fin 2)) :=
    (planarEllipseOpen (1 + ε) (1 + ε)⁻¹ : Set (EuclideanSpace ℝ (Fin 2)))
  have h1 : 0 < 1 + ε := by linarith
  have hvol : volume Eε = ENNReal.ofReal Real.pi := by
    dsimp only [Eε]
    rw [volume_planarEllipse h1 (inv_pos.2 h1), mul_assoc, mul_inv_cancel₀ h1.ne', mul_one]
  have hpos : 0 < volume Eε := by rw [hvol]; exact ENNReal.ofReal_pos.2 Real.pi_pos
  have hfin : volume Eε ≠ ∞ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hvol_real : volume.real Eε = Real.pi := volume_real_planarEllipse_unitArea (by linarith)
  have hR1 : symmetrizedRadius volume Eε = 1 := by
    rw [symmetrizedRadius_def, ite_eq_right (by rw [finrank_euclideanSpace_fin]; decide),
      hvol_real, measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one,
      one_pow, one_mul, ENNReal.toReal_ofReal Real.pi_nonneg, div_self Real.pi_ne_zero,
      Real.one_rpow]
  rw [le_fraenkelAsymmetry_iff hpos.ne' hfin]
  intro x₀
  rw [hR1, hvol_real, ← div_div, div_le_div_iff_of_pos_right Real.pi_pos]
  let Sprod : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 4 / 5 < p.1 ∧ p.1 < 9 / 10 ∧
      Real.sqrt (1 - p.1 ^ 2) < p.2 ∧ p.2 < Real.sqrt (1 - p.1 ^ 2) + ε / 24}
  have hSprod_meas : MeasurableSet Sprod := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (1 - p.1 ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))
    have hopen : IsOpen Sprod := by
      have heq : Sprod =
          (({p : ℝ × ℝ | (4 / 5 : ℝ) < p.1} ∩ {p : ℝ × ℝ | p.1 < 9 / 10}) ∩
            {p : ℝ × ℝ | Real.sqrt (1 - p.1 ^ 2) < p.2}) ∩
            {p : ℝ × ℝ | p.2 < Real.sqrt (1 - p.1 ^ 2) + ε / 24} := by
        ext p; simp [Sprod, and_assoc]
      rw [heq]
      exact (((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).inter
        (isOpen_lt hcont continuous_snd)).inter
        (isOpen_lt continuous_snd (hcont.add continuous_const))
    exact hopen.measurableSet
  have hSprod_vol : (volume.prod volume) Sprod = ENNReal.ofReal (ε / 240) := by
    rw [Measure.prod_apply hSprod_meas]
    have hslice : (fun t : ℝ ↦ volume (Prod.mk t ⁻¹' Sprod)) =
        (Ioo (4 / 5 : ℝ) (9 / 10)).indicator (fun _ ↦ ENNReal.ofReal (ε / 24)) := by
      ext t
      by_cases ht : t ∈ Ioo (4 / 5 : ℝ) (9 / 10)
      · rw [Set.indicator_of_mem ht, show Prod.mk t ⁻¹' Sprod =
            Ioo (Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2) + ε / 24) by
          ext s; simp [Sprod, ht.1, ht.2, Set.mem_Ioo], Real.volume_Ioo, add_sub_cancel_left]
      · rw [Set.indicator_of_notMem ht, show Prod.mk t ⁻¹' Sprod = ∅ by
          ext s; simp only [Set.mem_preimage, Sprod, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]; exact fun h45 h910 _ _ ↦ ht ⟨h45, h910⟩, measure_empty]
    rw [hslice, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  let Φ₂ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hΦ₂_mp : MeasurePreserving Φ₂ volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let σ₀ : ℝ := if 0 ≤ x₀ 0 then -1 else 1
  let σ₁ : ℝ := if 0 ≤ x₀ 1 then -1 else 1
  have hσ₀_sq : σ₀ ^ 2 = 1 := by dsimp only [σ₀]; split_ifs <;> norm_num
  have hσ₁_sq : σ₁ ^ 2 = 1 := by dsimp only [σ₁]; split_ifs <;> norm_num
  have hσ₀_opp : σ₀ * x₀ 0 ≤ 0 := by
    by_cases h : 0 ≤ x₀ 0
    · have hσ : σ₀ = -1 := by simp [σ₀, h]
      rw [hσ]; linarith
    · have hσ : σ₀ = 1 := by simp [σ₀, h]
      rw [hσ]; linarith
  have hσ₁_opp : σ₁ * x₀ 1 ≤ 0 := by
    by_cases h : 0 ≤ x₀ 1
    · have hσ : σ₁ = -1 := by simp [σ₁, h]
      rw [hσ]; linarith
    · have hσ : σ₁ = 1 := by simp [σ₁, h]
      rw [hσ]; linarith
  let Rσ := signFlipLIE σ₀ σ₁ hσ₀_sq hσ₁_sq
  let W : Set (EuclideanSpace ℝ (Fin 2)) := Rσ ⁻¹' (Φ₂ ⁻¹' Sprod)
  have hW_vol : volume W = ENNReal.ofReal (ε / 240) := by
    dsimp only [W]
    rw [Rσ.measurePreserving.measure_preimage (hΦ₂_mp.measurable hSprod_meas).nullMeasurableSet,
      hΦ₂_mp.measure_preimage hSprod_meas.nullMeasurableSet, hSprod_vol]
  have hW_sub : W ⊆ Eε ∆ Metric.ball x₀ 1 := fun x hx ↦ by
    obtain ⟨ht1, ht2, hs1, hs2⟩ : 4 / 5 < Rσ x 0 ∧ Rσ x 0 < 9 / 10 ∧
      Real.sqrt (1 - (Rσ x 0) ^ 2) < Rσ x 1 ∧
      Rσ x 1 < Real.sqrt (1 - (Rσ x 0) ^ 2) + ε / 24 := hx
    have hRσ_inv : Rσ (Rσ x) = x := signFlipLin_involutive σ₀ σ₁ hσ₀_sq hσ₁_sq x
    have hx0_eq : x 0 = σ₀ * Rσ x 0 := by
      have h0 : Rσ (Rσ x) 0 = σ₀ * Rσ x 0 := signFlipLin_apply_zero σ₀ σ₁ (Rσ x)
      rwa [hRσ_inv] at h0
    have hx1_eq : x 1 = σ₁ * Rσ x 1 := by
      have h1' : Rσ (Rσ x) 1 = σ₁ * Rσ x 1 := signFlipLin_apply_one σ₀ σ₁ (Rσ x)
      rwa [hRσ_inv] at h1'
    obtain ⟨hout, hin⟩ := shell_coords_estimates hε0 hε1 ht1 ht2 hs1 hs2
      hσ₀_sq hσ₁_sq hσ₀_opp hσ₁_opp
    refine Or.inl ⟨?_, ?_⟩
    · dsimp only [Eε]
      rw [coe_planarEllipseOpen, Set.mem_ofPred_eq, hx0_eq, hx1_eq]
      exact hin
    · rw [Metric.mem_ball, dist_eq_norm, not_lt]
      have hsq_ge : 1 ≤ ‖x - x₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, PiLp.sub_apply, PiLp.sub_apply, hx0_eq, hx1_eq]
        exact hout
      exact (one_le_sq_iff₀ (norm_nonneg (x - x₀))).1 hsq_ge
  have hsd_fin : volume (Eε ∆ Metric.ball x₀ 1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
  have hle_real := measureReal_mono hW_sub hsd_fin
  rwa [measureReal_def, hW_vol, ENNReal.toReal_ofReal (by positivity)] at hle_real

/-- **Strict Pólya–Saint-Venant separation witness**: the smooth bounded connected planar ellipse
`Ω = planarEllipseOpen (11 / 10) (10 / 11)` has strictly positive Fraenkel asymmetry and strictly
smaller torsional rigidity than its symmetrized ball `Ω* = B(0, 1)`. -/
theorem exists_planarEllipse_pos_asymmetry_strict_deficit :
    let Ω := planarEllipseOpen (11 / 10) (10 / 11)
    0 < fraenkelAsymmetry volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    torsionalRigidity Ω < torsionalRigidity (symmetrizedBallOpens volume Ω) := by
  dsimp only
  have heq : planarEllipseOpen (11 / 10) (10 / 11) =
      planarEllipseOpen (1 + (1 / 10 : ℝ)) (1 + (1 / 10 : ℝ))⁻¹ := by congr 1 <;> norm_num
  rw [heq]
  refine ⟨lt_of_lt_of_le (by positivity)
    (fraenkelAsymmetry_planarEllipse_unitArea_ge (by norm_num) le_rfl), ?_⟩
  rw [symmetrizedBallOpens_planarEllipse_unitArea (by norm_num),
    torsionalRigidity_unitDisk, torsionalRigidity_planarEllipse (by norm_num) (by norm_num)]
  have hmul := mul_lt_mul_of_pos_left
    (by norm_num : (1 : ℝ) / ((11 / 10) ^ 2 + (10 / 11) ^ 2) < 1 / 2) Real.pi_pos
  linarith [show Real.pi * (1 + 1 / 10) ^ 3 * ((1 + 1 / 10)⁻¹) ^ 3 /
      ((1 + 1 / 10) ^ 2 + ((1 + 1 / 10)⁻¹) ^ 2) =
    Real.pi * ((1 : ℝ) / ((11 / 10) ^ 2 + (10 / 11) ^ 2)) by norm_num; ring]

/-- **Sharpness of the quadratic exponent `2` on nonempty bounded open planar domains**: for every
exponent `p < 2`, there does NOT exist a constant `C > 0` such that
`C * α(Ω) ^ p ≤ |B(0, 1)|⁻² T(B(0, 1)) - |Ω|⁻² T(Ω)` holds for all nonempty bounded open sets
`Ω ⊆ ℝ²`. -/
theorem not_exists_bounded_saint_venant_exponent_lt_two {p : ℝ} (hp : p < 2) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty →
        C * fraenkelAsymmetry volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ p ≤
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ (-2 : ℝ) *
            torsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) -
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (-2 : ℝ) *
            torsionalRigidity Ω := by
  rintro ⟨C, hC, hbound⟩
  have hpi_ball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal Real.pi_nonneg]
  have hstep : ∀ {ε : ℝ}, 0 < ε →
      C * fraenkelAsymmetry volume
        (planarEllipseOpen (1 + ε) (1 + ε)⁻¹ : Set (EuclideanSpace ℝ (Fin 2))) ^ p ≤
      2 * ε ^ 2 := by
    intro ε hε0
    have h1 : 0 < 1 + ε := by linarith
    let Ωε := planarEllipseOpen (1 + ε) (1 + ε)⁻¹
    have hle := hbound Ωε (isBounded_planarEllipseOpen h1 (inv_pos.2 h1))
      ⟨0, zero_mem_planarEllipseOpen (1 + ε) (1 + ε)⁻¹⟩
    rw [hpi_ball, volume_real_planarEllipse_unitArea (by linarith), ← mul_sub,
      show Real.pi ^ (-2 : ℝ) = (Real.pi ^ 2)⁻¹ by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le,
          Real.rpow_natCast]] at hle
    have hdef := torsionalRigidity_deficit_planarEllipse_unitArea_le hε0
    calc C * fraenkelAsymmetry volume (Ωε : Set (EuclideanSpace ℝ (Fin 2))) ^ p
        ≤ (Real.pi ^ 2)⁻¹ * ((9 * Real.pi / 4) * ε ^ 2) :=
          hle.trans (mul_le_mul_of_nonneg_left hdef (by positivity))
      _ = (9 / (4 * Real.pi)) * ε ^ 2 := by field_simp [Real.pi_ne_zero]
      _ ≤ 2 * ε ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
          rw [div_le_iff₀ (by positivity)]
          linarith [Real.two_le_pi]
  rcases le_or_gt p 0 with hp0 | hp_pos
  · set ε : ℝ := min (1 / 10) (Real.sqrt (C * (2 : ℝ) ^ p / 4))
    have hε0 : 0 < ε := lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
    have hε10 : ε ≤ 1 / 10 := min_le_left _ _
    have hα_pos : 0 < fraenkelAsymmetry volume
        (planarEllipseOpen (1 + ε) (1 + ε)⁻¹ : Set (EuclideanSpace ℝ (Fin 2))) :=
      lt_of_lt_of_le (by positivity) (fraenkelAsymmetry_planarEllipse_unitArea_ge hε0 hε10)
    have hrpow_ge : (2 : ℝ) ^ p ≤ fraenkelAsymmetry volume
        (planarEllipseOpen (1 + ε) (1 + ε)⁻¹ : Set (EuclideanSpace ℝ (Fin 2))) ^ p :=
      Real.rpow_le_rpow_of_nonpos hα_pos (fraenkelAsymmetry_le_two _ _) hp0
    have h1 := (mul_le_mul_of_nonneg_left hrpow_ge hC.le).trans (hstep hε0)
    have hε_sq : ε ^ 2 ≤ C * (2 : ℝ) ^ p / 4 :=
      (pow_le_pow_left₀ hε0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    have hpos_C2 : 0 < C * (2 : ℝ) ^ p := by positivity
    linarith
  · set K : ℝ := C * ((240 * Real.pi)⁻¹) ^ p
    have hK : 0 < K := by positivity
    have h2p : 0 < 2 - p := by linarith
    set ε : ℝ := min (1 / 10) ((K / 4) ^ ((2 - p)⁻¹))
    have hε0 : 0 < ε := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    have hε10 : ε ≤ 1 / 10 := min_le_left _ _
    have hrpow_ge : (ε / (240 * Real.pi)) ^ p ≤ fraenkelAsymmetry volume
        (planarEllipseOpen (1 + ε) (1 + ε)⁻¹ : Set (EuclideanSpace ℝ (Fin 2))) ^ p :=
      Real.rpow_le_rpow (by positivity) (fraenkelAsymmetry_planarEllipse_unitArea_ge hε0 hε10)
        hp_pos.le
    have h1 : K * ε ^ p ≤ 2 * ε ^ 2 := by
      calc K * ε ^ p
          = C * (ε / (240 * Real.pi)) ^ p := by
              dsimp only [K]; rw [div_eq_mul_inv, Real.mul_rpow hε0.le (by positivity)]; ring
        _ ≤ C * fraenkelAsymmetry volume
              (planarEllipseOpen (1 + ε) (1 + ε)⁻¹ : Set (EuclideanSpace ℝ (Fin 2))) ^ p :=
            mul_le_mul_of_nonneg_left hrpow_ge hC.le
        _ ≤ 2 * ε ^ 2 := hstep hε0
    have hpow_split : 2 * ε ^ (2 : ℕ) = (2 * ε ^ (2 - p)) * ε ^ p := by
      rw [mul_assoc, mul_comm (ε ^ (2 - p)) (ε ^ p), ← Real.rpow_add hε0, ← Real.rpow_natCast ε 2]
      congr 2; push_cast; ring
    rw [hpow_split] at h1
    have hK_le : K ≤ 2 * ε ^ (2 - p) :=
      le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hε0 p)
    have hε_ub : ε ^ (2 - p) ≤ K / 4 :=
      (Real.rpow_le_rpow hε0.le (min_le_right _ _) h2p.le).trans_eq
        (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h2p.ne', Real.rpow_one])
    linarith

/-- **Sharpness of the quadratic exponent `2` over finite-measure open planar sets**: for every
`p < 2`, no constant `C > 0` satisfies the scale-invariant Saint-Venant inequality with exponent
`p` across all open sets `Ω ⊆ ℝ²` of finite positive Lebesgue measure. -/
theorem not_exists_saint_venant_exponent_lt_two {p : ℝ} (hp : p < 2) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
        0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ∞ →
        C * fraenkelAsymmetry volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ p ≤
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ (-2 : ℝ) *
            torsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) -
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ (-2 : ℝ) *
            torsionalRigidity Ω := by
  rintro ⟨C, hC, h⟩
  exact not_exists_bounded_saint_venant_exponent_lt_two hp ⟨C, hC, fun Ω hΩ hne ↦
    h Ω (Ω.isOpen.measure_pos volume hne) hΩ.measure_lt_top.ne⟩

end ExponentSharpness

/-! ### 4. Brasco–De Philippis–Velichkov Quantitative Saint-Venant Inequality and Corollaries -/

/-- **Brasco–De Philippis–Velichkov Quantitative Saint-Venant Inequality**: in every dimension
`d ≥ 2`, there exists a constant `C > 0` depending only on `d` such that for every open set
`Ω ⊆ ℝ^d` of finite positive Lebesgue measure and every open Euclidean ball `B(x₀, R)` (`R > 0`),
the scale-invariant torsional rigidity deficit bounds the squared Fraenkel asymmetry:
`C * α(Ω)² ≤ |B(x₀, R)|^{-(d+2)/d} T(B(x₀, R)) - |Ω|^{-(d+2)/d} T(Ω)`.

Reference: L. Brasco, G. De Philippis, and B. Velichkov, *Faber–Krahn inequalities in sharp
quantitative form*, Duke Math. J. 164 (2015), no. 9, 1777–1831. -/
megatheorem brasco_dePhilippis_velichkov_torsionalRigidity (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ →
        ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
          C * fraenkelAsymmetry volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 ≤
            volume.real (Metric.ball x₀ R) ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
              torsionalRigidity (ballOpen x₀ R) -
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
              torsionalRigidity Ω

/-- **Quantitative Saint-Venant inequality in equimeasurable-ball difference form**: in every
dimension `d ≥ 2`, there exists a constant `C > 0` depending only on `d` such that for every open
set `Ω ⊆ ℝ^d` of finite Lebesgue measure,
`C |Ω|^{(d+2)/d} α(Ω)² ≤ T(Ω*) - T(Ω)`. -/
@[megatheorem_corollary]
theorem quantitative_saint_venant_symmetrizedBall (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ →
        C * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (((d : ℝ) + 2) / (d : ℝ)) *
            fraenkelAsymmetry volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 ≤
          torsionalRigidity (symmetrizedBallOpens volume Ω) - torsionalRigidity Ω := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero
  obtain ⟨C, hC, hBDV⟩ := brasco_dePhilippis_velichkov_torsionalRigidity d hd
  refine ⟨C, hC, fun Ω hfin ↦ ?_⟩
  rcases eq_or_ne (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) 0 with h0 | hpos_ne
  · have hvol0 : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hΩ_bot : Ω = ⊥ := by
      apply SetLike.ext'
      by_contra hne
      exact absurd h0 (Ω.isOpen.measure_pos volume (Set.ne_empty_iff_nonempty.1 hne)).ne'
    have hexp_pos : 0 < ((d : ℝ) + 2) / (d : ℝ) := by positivity
    rw [hvol0, Real.zero_rpow hexp_pos.ne', mul_zero, zero_mul,
      torsionalRigidity_symmetrizedBallOpens hfin, hvol0, Real.zero_rpow hexp_pos.ne', mul_zero,
      hΩ_bot, torsionalRigidity_bot, sub_self]
  · have hpos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) := pos_iff_ne_zero.2 hpos_ne
    set R := symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have hR : 0 < R := symmetrizedRadius_pos volume hpos hfin
    have hball_eq : symmetrizedBallOpens volume Ω = ballOpen 0 R := SetLike.ext' (by
      rw [coe_symmetrizedBallOpens, coe_ballOpen]
      exact symmetrizedBall_eq_ball_symmetrizedRadius volume hfin)
    have hvol_eq : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) =
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [measureReal_def, measureReal_def, addHaar_ball_symmetrizedRadius volume hfin]
    have hv_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      ENNReal.toReal_pos hpos_ne hfin
    have hstep := hBDV Ω hpos hfin 0 hR
    rw [hvol_eq, ← hball_eq, ← mul_sub] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep
      (Real.rpow_nonneg hv_pos.le (((d : ℝ) + 2) / (d : ℝ)))
    rw [← mul_assoc (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ _)
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ _),
      ← Real.rpow_add hv_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    linarith

/-- **Equality rigidity for the Pólya–Saint-Venant inequality (`→` direction)**: in dimension
`d ≥ 2`, if an open set `Ω ⊆ ℝ^d` of finite positive Lebesgue measure satisfies
`T(Ω) = T(Ω*)`, then `Ω` agrees almost everywhere with an open Euclidean ball of radius
`symmetrizedRadius volume Ω`. -/
@[megatheorem_corollary]
theorem exists_ae_eq_ball_of_torsionalRigidity_eq_symmetrizedBall {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    (heq : torsionalRigidity Ω = torsionalRigidity (symmetrizedBallOpens volume Ω)) :
    ∃ x₀ : EuclideanSpace ℝ (Fin d),
      (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
        Metric.ball x₀ (symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero
  obtain ⟨C, hC, hQSV⟩ := quantitative_saint_venant_symmetrizedBall d hd
  have hle := hQSV Ω hfin
  rw [heq, sub_self] at hle
  have hv_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.toReal_pos hpos.ne' hfin
  have hcoeff_pos :
      0 < C * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (((d : ℝ) + 2) / (d : ℝ)) :=
    mul_pos hC (Real.rpow_pos_of_pos hv_pos _)
  have hsq_zero : fraenkelAsymmetry volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hcoeff_pos) (sq_nonneg _)
  exact (fraenkelAsymmetry_eq_zero_iff volume Ω.isOpen.measurableSet.nullMeasurableSet hpos hfin).1
    (sq_eq_zero_iff.1 hsq_zero)

end PaperLib.TorsionalRigidity

end

