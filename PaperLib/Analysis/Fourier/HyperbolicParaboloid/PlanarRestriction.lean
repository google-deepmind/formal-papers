/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Conjecture

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Fourier.HausdorffYoung

/-!
# Fefferman's Planar Fourier Restriction Theorem (`d = 2`)

This module proves (under standard Lean axioms) Fefferman's (1970) optimal Fourier extension
estimate for the truncated planar parabola (`m = 1`, ambient dimension `d = 2`) and thereby
settles `HyperbolicParaboloidRestrictionConjectureAt 1`.

For `p > 4` and any sign vector `v : Fin 1 → ℝ` (`IsSignVec v`, so `v = ![1]` or `v = ![-1]`),
the extension operator `hpExt v` on `hpUnitCube 1` satisfies the quantitative bound

`eLpNorm (hpExt v f) (ENNReal.ofReal p) volume ≤`
`  ENNReal.ofReal ((2 * (p - 2) / (p - 4)) ^ ((p - 2) / (2 * p))) *`
`    eLpNorm f (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1))`

for every `f` integrable on `hpUnitCube 1`.

The proof squares `hpExt (fun _ ↦ 1) f`, uses reflection symmetry across the diagonal to
reduce `[0, 1]^2` to the open simplex `Δ = {(ξ, η) | 0 < η < ξ < 1}`, applies the explicit
sum-of-squares diffeomorphism `Φ(ξ, η) = (ξ + η, ξ^2 + η^2)` (whose Jacobian determinant has
absolute value `2 * (ξ - η)`) to realize `(hpExt (fun _ ↦ 1) f)^2 = 𝓕⁻ G`, bounds `‖G‖_{r'}`
at `r' = p / (p - 2) ∈ (1, 2)` via weighted Cauchy–Schwarz, Tonelli's theorem, and the 1D singular
kernel integral `∫_0^1 |ξ - η|^{1 - r'} dη ≤ 2 / (2 - r')`, and concludes by the
Hausdorff–Young inequality (`MeasureTheory.Integrable.eLpNorm_fourier_le`) at conjugate exponent
`r = p / 2` together with Hölder's inequality on `[0, 1]`.

## Main declarations

* `MeasureTheory.fefferman_planar_restriction_unit`: quantitative `L^p([0, 1]) → L^p(ℝ^2)` bound
  for `v = fun _ ↦ 1` and `4 < p`.
* `MeasureTheory.eLpNorm_hpExt_le_of_four_lt`: quantitative `L^p([0, 1]) → L^p(ℝ^2)` bound for
  any sign vector `v : Fin 1 → ℝ` and `4 < p`.
* `MeasureTheory.fefferman_planar_restriction`: `IsHpExtensionBound 1 v (ENNReal.ofReal p)
  (ENNReal.ofReal p)` for `4 < p` and `IsSignVec v`.
* `MeasureTheory.hyperbolicParaboloidRestrictionConjectureAt_one`: unconditional proof of
  `HyperbolicParaboloidRestrictionConjectureAt 1`.
* `MeasureTheory.isHpExtensionBound_six_six_d2`, `MeasureTheory.hpExt_d2_nonempty_witness`:
  concrete `L^6 → L^6` restriction and non-vacuity witnesses.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace MeasureTheory

/-! ### Coordinate equivalences for `m = 1` and `d = 2` -/

section PlanarEquivs

private def hpOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem hpOneEquiv_symm_apply (t : ℝ) :
    hpOneEquiv.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl

private theorem measurePreserving_hpOneEquiv :
    MeasurePreserving hpOneEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private theorem hpOneEquiv_symm_image_Icc :
    hpOneEquiv.symm '' Set.Icc (0 : ℝ) 1 = hpUnitCube 1 := by
  ext ξ'
  simp only [Set.mem_image, Set.mem_Icc, mem_hpUnitCube_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    simpa [hpOneEquiv_symm_apply] using ht
  · intro h
    refine ⟨ξ' 0, h 0, ?_⟩
    ext i
    rw [Fin.eq_zero i]
    rfl

private theorem measurePreserving_hpOneEquiv_symm_Icc :
    MeasurePreserving hpOneEquiv.symm (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume.restrict (hpUnitCube 1)) := by
  have h := (measurePreserving_hpOneEquiv.symm).restrict_image_emb
    hpOneEquiv.symm.measurableEmbedding (Set.Icc (0 : ℝ) 1)
  rwa [hpOneEquiv_symm_image_Icc] at h

private def hpTwoEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem hpTwoEquiv_symm_apply (p : ℝ × ℝ) :
    hpTwoEquiv.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private theorem measurePreserving_hpTwoEquiv :
    MeasurePreserving hpTwoEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private theorem inner_hpTwoEquiv_symm (x : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    ⟪hpTwoEquiv.symm q, x⟫ = x 0 * q.1 + x 1 * q.2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    hpTwoEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private theorem inner_hpLift_ones_hpOneEquiv (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪x, hpLift (fun _ : Fin 1 ↦ (1 : ℝ)) (hpOneEquiv.symm t)⟫ = x 0 * t + x 1 * t ^ 2 := by
  have h0 : hpLift (fun _ : Fin 1 ↦ (1 : ℝ)) (hpOneEquiv.symm t) 0 = t := by
    simpa [hpOneEquiv_symm_apply] using
      hpLift_apply_castSucc (fun _ : Fin 1 ↦ (1 : ℝ)) (hpOneEquiv.symm t) 0
  have h1 : hpLift (fun _ : Fin 1 ↦ (1 : ℝ)) (hpOneEquiv.symm t) 1 = t ^ 2 := by
    have hlast := hpLift_apply_last (fun _ : Fin 1 ↦ (1 : ℝ)) (hpOneEquiv.symm t)
    simpa [hpQuadForm_apply, hpOneEquiv_symm_apply] using hlast
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, h0, h1]
  ring

end PlanarEquivs

/-! ### Sum-of-squares diffeomorphism on the open simplex -/

section SumOfSquaresDiffeomorphism

private def planarTriangle : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1}

private def planarTriangleSwap : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

private def planarImage : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ^ 2 < 2 * q.2 ∧ 0 < q.1 - Real.sqrt (2 * q.2 - q.1 ^ 2) ∧
    q.1 + Real.sqrt (2 * q.2 - q.1 ^ 2) < 2}

private def planarPhi (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, p.1 ^ 2 + p.2 ^ 2)

private def planarPsi (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 + Real.sqrt (2 * q.2 - q.1 ^ 2)) / 2, (q.1 - Real.sqrt (2 * q.2 - q.1 ^ 2)) / 2)

private def planarDPhi (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1, 1; 2 * p.1, 2 * p.2]).toContinuousLinearMap

private theorem isOpen_planarTriangle : IsOpen planarTriangle :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))

private theorem measurableSet_planarTriangle : MeasurableSet planarTriangle :=
  isOpen_planarTriangle.measurableSet

private theorem isOpen_planarTriangleSwap : IsOpen planarTriangleSwap :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

private theorem measurableSet_planarTriangleSwap : MeasurableSet planarTriangleSwap :=
  isOpen_planarTriangleSwap.measurableSet

private theorem isOpen_planarImage : IsOpen planarImage := by
  have hsqrt : Continuous fun q : ℝ × ℝ ↦ Real.sqrt (2 * q.2 - q.1 ^ 2) :=
    ((continuous_const.mul continuous_snd).sub (continuous_fst.pow 2)).sqrt
  exact (isOpen_lt (continuous_fst.pow 2) (continuous_const.mul continuous_snd)).inter
    ((isOpen_lt continuous_const (continuous_fst.sub hsqrt)).inter
      (isOpen_lt (continuous_fst.add hsqrt) continuous_const))

private theorem measurableSet_planarImage : MeasurableSet planarImage :=
  isOpen_planarImage.measurableSet

private theorem continuous_planarPsi : Continuous planarPsi := by
  have hsqrt : Continuous fun q : ℝ × ℝ ↦ Real.sqrt (2 * q.2 - q.1 ^ 2) :=
    ((continuous_const.mul continuous_snd).sub (continuous_fst.pow 2)).sqrt
  exact ((continuous_fst.add hsqrt).div_const 2).prodMk
    ((continuous_fst.sub hsqrt).div_const 2)

private theorem planarTriangle_subset_Icc_prod :
    planarTriangle ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨ξ, η⟩ ⟨h0, h1, h2⟩
  exact ⟨⟨by linarith, h2.le⟩, ⟨h0.le, by linarith⟩⟩

private theorem planarTriangleSwap_subset_Icc_prod :
    planarTriangleSwap ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨ξ, η⟩ ⟨h0, h1, h2⟩
  exact ⟨⟨h0.le, by linarith⟩, ⟨by linarith, h2.le⟩⟩

private theorem disjoint_planarTriangle_swap : Disjoint planarTriangle planarTriangleSwap := by
  rw [Set.disjoint_left]
  rintro ⟨ξ, η⟩ ⟨_, h1, _⟩ ⟨_, h2, _⟩
  linarith

private theorem swap_image_planarTriangle : Prod.swap '' planarTriangle = planarTriangleSwap := by
  ext ⟨ξ, η⟩
  simp only [Set.mem_image, planarTriangle, planarTriangleSwap, Set.mem_ofPred_eq, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact hab
  · intro h
    exact ⟨η, ξ, h, rfl, rfl⟩

private theorem volume_fst_eq_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = c} = 0 := by
  have hset : {p : ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ Set.univ := by
    ext p; simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private theorem volume_snd_eq_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = c} = 0 := by
  have hset : {p : ℝ × ℝ | p.2 = c} = Set.univ ×ˢ ({c} : Set ℝ) := by
    ext p; simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private theorem volume_diag_eq_zero :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) := by
      ext y; simp [eq_comm]
    rw [hpre, Real.volume_singleton]
  simp_rw [hslice, lintegral_zero]

private theorem Icc_prod_ae_eq_planarTriangle_union :
    Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =ᵐ[volume]
      planarTriangle ∪ planarTriangleSwap := by
  have hsub : (planarTriangle ∪ planarTriangleSwap) \
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = ∅ := by
    rw [Set.sdiff_eq_empty]
    exact Set.union_subset planarTriangle_subset_Icc_prod planarTriangleSwap_subset_Icc_prod
  have hdiff : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \
      (planarTriangle ∪ planarTriangleSwap) ⊆
      {p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.1 = 1} ∪ {p : ℝ × ℝ | p.2 = 0} ∪
        {p : ℝ × ℝ | p.2 = 1} ∪ {p : ℝ × ℝ | p.1 = p.2} := by
    rintro ⟨ξ, η⟩ ⟨⟨⟨hξ0, hξ1⟩, ⟨hη0, hη1⟩⟩, hnot⟩
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hmem
    rcases hmem with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have hξ0' : 0 < ξ := lt_of_le_of_ne hξ0 (Ne.symm h1)
    have hξ1' : ξ < 1 := lt_of_le_of_ne hξ1 h2
    have hη0' : 0 < η := lt_of_le_of_ne hη0 (Ne.symm h3)
    have hη1' : η < 1 := lt_of_le_of_ne hη1 h4
    rcases lt_or_gt_of_ne h5 with hlt | hgt
    · exact hnot (Or.inr ⟨hξ0', hlt, hη1'⟩)
    · exact hnot (Or.inl ⟨hη0', hgt, hξ1'⟩)
  have hnull : (volume : Measure (ℝ × ℝ))
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \ (planarTriangle ∪ planarTriangleSwap)) = 0 := by
    refine measure_mono_null hdiff ?_
    refine measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (volume_fst_eq_zero 0) (volume_fst_eq_zero 1))
      (volume_snd_eq_zero 0)) (volume_snd_eq_zero 1)) volume_diag_eq_zero
  rw [MeasureTheory.ae_eq_set]
  refine ⟨hnull, ?_⟩
  rw [hsub, measure_empty]

private theorem planarPsi_planarPhi {p : ℝ × ℝ} (hp : p ∈ planarTriangle) :
    planarPsi (planarPhi p) = p := by
  rcases hp with ⟨_, hlt, _⟩
  have hdiff : 0 < p.1 - p.2 := sub_pos.mpr hlt
  have hrad : 2 * (p.1 ^ 2 + p.2 ^ 2) - (p.1 + p.2) ^ 2 = (p.1 - p.2) ^ 2 := by ring
  rw [planarPhi, planarPsi, hrad, Real.sqrt_sq hdiff.le]
  ext <;> dsimp <;> ring

private theorem injOn_planarPhi : Set.InjOn planarPhi planarTriangle :=
  fun _ hx _ hy hxy ↦ by
    have := congrArg planarPsi hxy
    rwa [planarPsi_planarPhi hx, planarPsi_planarPhi hy] at this

private theorem planarPhi_mem_planarImage {p : ℝ × ℝ} (hp : p ∈ planarTriangle) :
    planarPhi p ∈ planarImage := by
  rcases hp with ⟨h0, h1, h2⟩
  have hdiff : 0 < p.1 - p.2 := sub_pos.mpr h1
  have hrad : 2 * (p.1 ^ 2 + p.2 ^ 2) - (p.1 + p.2) ^ 2 = (p.1 - p.2) ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp [planarPhi]
    nlinarith [sq_pos_of_pos hdiff]
  · dsimp [planarPhi]
    rw [hrad, Real.sqrt_sq hdiff.le]
    linarith
  · dsimp [planarPhi]
    rw [hrad, Real.sqrt_sq hdiff.le]
    linarith

private theorem planarPsi_mem_planarTriangle {q : ℝ × ℝ} (hq : q ∈ planarImage) :
    planarPsi q ∈ planarTriangle := by
  rcases hq with ⟨h1, h2, h3⟩
  have hs : 0 < Real.sqrt (2 * q.2 - q.1 ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr h1)
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [planarPsi] <;> linarith

private theorem planarPhi_planarPsi {q : ℝ × ℝ} (hq : q ∈ planarImage) :
    planarPhi (planarPsi q) = q := by
  have hsq : Real.sqrt (2 * q.2 - q.1 ^ 2) ^ 2 = 2 * q.2 - q.1 ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hq.1.le)
  ext <;> dsimp [planarPhi, planarPsi]
  · ring
  · linear_combination hsq / 2

private theorem planarPhi_image_planarTriangle : planarPhi '' planarTriangle = planarImage := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact planarPhi_mem_planarImage hp
  · intro hq
    exact ⟨planarPsi q, planarPsi_mem_planarTriangle hq, planarPhi_planarPsi hq⟩

private theorem hasFDerivAt_planarPhi (p : ℝ × ℝ) :
    HasFDerivAt planarPhi (planarDPhi p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ)).add (hasFDerivAt_snd (𝕜 := ℝ))
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have ha : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      simpa [smul_smul] using ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2)
    have hb : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa [smul_smul] using ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2)
    exact ha.add hb
  have hL : (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) = planarDPhi p := by
    dsimp only [planarDPhi]
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ext <;> simp
  exact hL ▸ (h1.prodMk h2)

private theorem det_planarDPhi (p : ℝ × ℝ) :
    (planarDPhi p).det = 2 * (p.2 - p.1) := by
  dsimp only [planarDPhi]
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

private theorem abs_det_planarDPhi_of_mem {p : ℝ × ℝ} (hp : p ∈ planarTriangle) :
    |(planarDPhi p).det| = 2 * (p.1 - p.2) := by
  rw [det_planarDPhi, show 2 * (p.2 - p.1) = -(2 * (p.1 - p.2)) by ring, abs_neg,
    abs_of_pos (mul_pos zero_lt_two (sub_pos.mpr hp.2.1))]

end SumOfSquaresDiffeomorphism

/-! ### 1D singular kernel integral estimate -/

section KernelIntegral

private theorem lintegral_Icc_abs_sub_rpow_le {r' : ℝ} (hr'2 : r' < 2)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ η in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (|ξ - η| ^ (1 - r')) ∂volume) ≤
      ENNReal.ofReal (2 / (2 - r')) := by
  have hα : -1 < 1 - r' := by linarith
  have h2r : 0 < 2 - r' := by linarith
  have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) ξ ∪ Set.Ioc ξ 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc hξ.1 hξ.2).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) ξ) (Set.Ioc ξ 1) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hleft :
      (∫⁻ η in Set.Ioc (0 : ℝ) ξ, ENNReal.ofReal (|ξ - η| ^ (1 - r')) ∂volume) =
        ENNReal.ofReal (ξ ^ (2 - r') / (2 - r')) := by
    have hint_t : IntervalIntegrable (fun t : ℝ ↦ t ^ (1 - r')) volume 0 ξ :=
      intervalIntegral.intervalIntegrable_rpow' hα
    have hint_sub : IntervalIntegrable (fun η : ℝ ↦ (ξ - η) ^ (1 - r')) volume 0 ξ := by
      simpa [sub_zero, sub_self] using (hint_t.comp_sub_left ξ).symm
    have hint_on : IntegrableOn (fun η : ℝ ↦ (ξ - η) ^ (1 - r')) (Set.Ioc 0 ξ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hξ.1).mp hint_sub
    have hnn : ∀ᵐ η ∂volume.restrict (Set.Ioc 0 ξ), 0 ≤ (ξ - η) ^ (1 - r') := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact Real.rpow_nonneg (sub_nonneg.mpr hη.2) _
    have hcongr : Set.EqOn (fun η : ℝ ↦ ENNReal.ofReal (|ξ - η| ^ (1 - r')))
        (fun η : ℝ ↦ ENNReal.ofReal ((ξ - η) ^ (1 - r'))) (Set.Ioc 0 ξ) := by
      intro η hη
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr hη.2)]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le hξ.1,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (1 - r')) ξ,
      sub_zero, sub_self, integral_rpow (Or.inl hα)]
    have hpow : (1 - r' : ℝ) + 1 = 2 - r' := by ring
    rw [hpow, Real.zero_rpow h2r.ne', sub_zero]
  have hright :
      (∫⁻ η in Set.Ioc ξ 1, ENNReal.ofReal (|ξ - η| ^ (1 - r')) ∂volume) =
        ENNReal.ofReal ((1 - ξ) ^ (2 - r') / (2 - r')) := by
    have hint_t : IntervalIntegrable (fun t : ℝ ↦ t ^ (1 - r')) volume 0 (1 - ξ) :=
      intervalIntegral.intervalIntegrable_rpow' hα
    have hint_sub : IntervalIntegrable (fun η : ℝ ↦ (η - ξ) ^ (1 - r')) volume ξ 1 := by
      simpa [sub_self, sub_sub_cancel] using hint_t.comp_sub_right ξ
    have hint_on : IntegrableOn (fun η : ℝ ↦ (η - ξ) ^ (1 - r')) (Set.Ioc ξ 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hξ.2).mp hint_sub
    have hnn : ∀ᵐ η ∂volume.restrict (Set.Ioc ξ 1), 0 ≤ (η - ξ) ^ (1 - r') := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact Real.rpow_nonneg (sub_nonneg.mpr hη.1.le) _
    have hcongr : Set.EqOn (fun η : ℝ ↦ ENNReal.ofReal (|ξ - η| ^ (1 - r')))
        (fun η : ℝ ↦ ENNReal.ofReal ((η - ξ) ^ (1 - r'))) (Set.Ioc ξ 1) := by
      intro η hη
      dsimp only
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hη.1)]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le hξ.2,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (1 - r')) ξ,
      sub_self, integral_rpow (Or.inl hα)]
    have hpow : (1 - r' : ℝ) + 1 = 2 - r' := by ring
    rw [hpow, Real.zero_rpow h2r.ne', sub_zero]
  calc
    (∫⁻ η in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (|ξ - η| ^ (1 - r')) ∂volume)
        = ∫⁻ η in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (|ξ - η| ^ (1 - r')) ∂volume :=
          setLIntegral_congr Ioc_ae_eq_Icc.symm
    _ = (∫⁻ η in Set.Ioc (0 : ℝ) ξ, ENNReal.ofReal (|ξ - η| ^ (1 - r')) ∂volume) +
          (∫⁻ η in Set.Ioc ξ 1, ENNReal.ofReal (|ξ - η| ^ (1 - r')) ∂volume) := by
          rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    _ = ENNReal.ofReal (ξ ^ (2 - r') / (2 - r')) +
          ENNReal.ofReal ((1 - ξ) ^ (2 - r') / (2 - r')) := by rw [hleft, hright]
    _ = ENNReal.ofReal (ξ ^ (2 - r') / (2 - r') + (1 - ξ) ^ (2 - r') / (2 - r')) :=
          (ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hξ.1 _) h2r.le)
            (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hξ.2) _) h2r.le)).symm
    _ ≤ ENNReal.ofReal (2 / (2 - r')) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ξ ^ (2 - r') ≤ 1 := Real.rpow_le_one hξ.1 hξ.2 h2r.le
          have h2 : (1 - ξ) ^ (2 - r') ≤ 1 :=
            Real.rpow_le_one (sub_nonneg.mpr hξ.2) (by linarith [hξ.1]) h2r.le
          rw [← add_div]
          exact div_le_div_of_nonneg_right ((add_le_add h1 h2).trans_eq (by norm_num)) h2r.le

end KernelIntegral

/-! ### Fefferman's planar restriction theorem (`d = 2`) -/

section FeffermanPlanarRestriction

local instance instIsAddHaarMeasureVolumeProdReal :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

private theorem eLpNorm_sq_eq_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : AEStronglyMeasurable g μ) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ g x ^ 2) (ENNReal.ofReal r) μ =
      eLpNorm g (ENNReal.ofReal (2 * r)) μ ^ (2 : ℝ) := by
  have hg2 : AEStronglyMeasurable (fun x ↦ g x ^ 2) μ := hg.pow 2
  have hnorm : ∀ x : α, ‖g x ^ 2‖ₑ = ‖g x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [eNorm_eq_nnNorm, nnNorm_pow, ENNReal.coe_pow, ← eNorm_eq_nnNorm, ENNReal.rpow_two]
  rw [eLpNorm_congr_eNorm_ae hg2 (hg.eNorm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ hnorm), eLpNorm_eNorm_rpow g hg zero_lt_two,
    ← ENNReal.ofReal_mul hr.le, mul_comm r 2]

private theorem two_mul_le_sq_add_sq_ennreal (x y : ℝ≥0∞) :
    2 * x * y ≤ x ^ 2 + y ^ 2 := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp [ENNReal.top_pow]
  rcases eq_or_ne y ∞ with rfl | hy
  · simp [ENNReal.top_pow]
  have hx' : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
  have hy' : y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy).symm
  rw [hx', hy', ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (x.toReal - y.toReal)]

/-- **Fefferman's planar restriction theorem (`v = 1`, quantitative):** for `p > 4`,
`hpExt (fun _ ↦ 1)` maps `L^p([0, 1]) → L^p(ℝ^2)` with explicit operator norm bound
`(2 * (p - 2) / (p - 4)) ^ ((p - 2) / (2 * p))`. -/
theorem fefferman_planar_restriction_unit {p : ℝ} (hp : 4 < p)
    {f : EuclideanSpace ℝ (Fin 1) → ℂ} (hf : IntegrableOn f (hpUnitCube 1) volume) :
    eLpNorm (hpExt (fun _ : Fin 1 ↦ (1 : ℝ)) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 * (p - 2) / (p - 4)) ^ ((p - 2) / (2 * p))) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hp4 : 0 < p - 4 := by linarith
  set C : ℝ := (2 * (p - 2) / (p - 4)) ^ ((p - 2) / (2 * p))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos (mul_pos zero_lt_two hp2) hp4) _
  by_cases hfp : MemLp f (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1))
  swap
  · have htop : eLpNorm f (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) = ∞ := by
      simpa [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hp0).ne'] using hfp
    have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
    rw [htop, ENNReal.mul_top hC0]
    exact le_top
  let v₀ : Fin 1 → ℝ := fun _ ↦ 1
  let f' : EuclideanSpace ℝ (Fin 1) → ℂ := hf.aestronglyMeasurable.mk f
  have hf_ae : f =ᵐ[volume.restrict (hpUnitCube 1)] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf'_int : IntegrableOn f' (hpUnitCube 1) volume := hf.congr_fun_ae hf_ae
  have hext_eq : hpExt v₀ f = hpExt v₀ f' := funext fun x ↦ hpExt_congr_ae v₀ hf_ae x
  have hnorm_eq : eLpNorm f (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) =
      eLpNorm f' (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) := eLpNorm_congr_ae hf_ae
  rw [hext_eq, hnorm_eq]
  let f₀ : ℝ → ℂ := f' ∘ hpOneEquiv.symm
  have hf₀_meas : Measurable f₀ := hf'_sm.measurable.comp hpOneEquiv.symm.measurable
  have hf₀_int : IntegrableOn f₀ (Set.Icc (0 : ℝ) 1) volume :=
    (measurePreserving_hpOneEquiv_symm_Icc.integrable_comp_emb
      hpOneEquiv.symm.measurableEmbedding).mpr hf'_int
  have hf₀_norm : eLpNorm f' (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) =
      eLpNorm f₀ (ENNReal.ofReal p) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [← measurePreserving_hpOneEquiv_symm_Icc.map_eq,
      hpOneEquiv.symm.measurableEmbedding.eLpNorm_map_measure]
  let G₀ : ℝ × ℝ → ℂ := fun q ↦
    if q ∈ planarImage then
      (f₀ (planarPsi q).1 * f₀ (planarPsi q).2) / (((planarPsi q).1 - (planarPsi q).2 : ℝ) : ℂ)
    else 0
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun ζ ↦ G₀ (hpTwoEquiv ζ)
  have hG₀_apply_phi : ∀ {q : ℝ × ℝ}, q ∈ planarTriangle →
      G₀ (planarPhi q) = (f₀ q.1 * f₀ q.2) / ((q.1 - q.2 : ℝ) : ℂ) := by
    intro q hq
    have hphi : planarPhi q ∈ planarImage := planarPhi_mem_planarImage hq
    have hpsi : planarPsi (planarPhi q) = q := planarPsi_planarPhi hq
    dsimp only [G₀]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hphi hn), hpsi]
  have hG₀_apply_not : ∀ {u : ℝ × ℝ}, u ∉ planarImage → G₀ u = 0 := by
    intro u hu
    dsimp only [G₀]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hu)
  have hG₀_meas : Measurable G₀ := by
    refine Measurable.ite measurableSet_planarImage ?_ measurable_const
    have hnum : Measurable fun q : ℝ × ℝ ↦ f₀ (planarPsi q).1 * f₀ (planarPsi q).2 :=
      (hf₀_meas.comp (continuous_fst.comp continuous_planarPsi).measurable).mul
        (hf₀_meas.comp (continuous_snd.comp continuous_planarPsi).measurable)
    have hden : Measurable fun q : ℝ × ℝ ↦ (((planarPsi q).1 - (planarPsi q).2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        ((continuous_fst.comp continuous_planarPsi).sub
          (continuous_snd.comp continuous_planarPsi)).measurable
    exact hnum.div hden
  have hG_meas : Measurable G := hG₀_meas.comp hpTwoEquiv.measurable
  have hG_int : Integrable G volume := by
    have hprod_int : IntegrableOn (fun q : ℝ × ℝ ↦ f₀ q.1 * f₀ q.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hf₀_int.mul_prod hf₀_int
    have htri_int : IntegrableOn (fun q : ℝ × ℝ ↦ (2 : ℂ) * (f₀ q.1 * f₀ q.2))
        planarTriangle volume :=
      IntegrableOn.mono_set (hprod_int.const_mul (2 : ℂ)) planarTriangle_subset_Icc_prod
    have hdet_int : IntegrableOn (fun q : ℝ × ℝ ↦ |(planarDPhi q).det| • G₀ (planarPhi q))
        planarTriangle volume := by
      refine htri_int.congr_fun (fun q hq ↦ ?_) measurableSet_planarTriangle
      have hne : ((q.1 - q.2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq.2.1).ne'
      rw [hG₀_apply_phi hq, abs_det_planarDPhi_of_mem hq, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_ofNat, mul_assoc, mul_div_cancel₀ _ hne]
    have himg_int : IntegrableOn G₀ planarImage volume := by
      rw [← planarPhi_image_planarTriangle]
      exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        measurableSet_planarTriangle (fun q _ ↦ (hasFDerivAt_planarPhi q).hasFDerivWithinAt)
        injOn_planarPhi G₀).mpr hdet_int
    have hG₀_int : Integrable G₀ volume := by
      have hind : planarImage.indicator G₀ = G₀ := by
        ext q
        by_cases hq : q ∈ planarImage
        · simp [hq]
        · simp [hq, hG₀_apply_not hq]
      rw [← hind, integrable_indicator_iff measurableSet_planarImage]
      exact himg_int
    exact (measurePreserving_hpTwoEquiv.integrable_comp_emb
      hpTwoEquiv.measurableEmbedding).mpr hG₀_int
  have hsq_fourier : ∀ x : EuclideanSpace ℝ (Fin 2), hpExt v₀ f' x ^ 2 = 𝓕 G (-x) := by
    intro x
    let g_x : ℝ → ℂ := fun t ↦ Real.fourierChar (x 0 * t + x 1 * t ^ 2) • f₀ t
    have hg_cont : Continuous fun t : ℝ ↦ (Real.fourierChar (x 0 * t + x 1 * t ^ 2) : ℂ) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        ((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2))))
    have hg_int : IntegrableOn g_x (Set.Icc (0 : ℝ) 1) volume := by
      have hg_meas : Measurable g_x := by
        have hmul : Measurable ((fun t : ℝ ↦ (Real.fourierChar (x 0 * t + x 1 * t ^ 2) : ℂ)) *
            f₀) := hg_cont.measurable.mul hf₀_meas
        convert hmul using 1
        ext t
        simp [g_x, Circle.smul_def]
      exact hf₀_int.norm.mono' hg_meas.aestronglyMeasurable
        (ae_of_all _ fun t ↦ by simp [g_x, Circle.norm_smul])
    have hext_1d : hpExt v₀ f' x = ∫ t in Set.Icc (0 : ℝ) 1, g_x t := by
      rw [hpExt_def, hpExtOn_def, ← hpOneEquiv_symm_image_Icc,
        measurePreserving_hpOneEquiv.symm.setIntegral_image_emb
          hpOneEquiv.symm.measurableEmbedding]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      change Real.fourierChar ⟪x, hpLift v₀ (hpOneEquiv.symm t)⟫ • f₀ t = g_x t
      simp [g_x, v₀, inner_hpLift_ones_hpOneEquiv]
    have hprod_int : IntegrableOn (fun q : ℝ × ℝ ↦ g_x q.1 * g_x q.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hg_int.mul_prod hg_int
    have hswap_eq :
        (∫ q in planarTriangleSwap, g_x q.1 * g_x q.2) =
          ∫ q in planarTriangle, g_x q.1 * g_x q.2 := by
      rw [← swap_image_planarTriangle, Measure.volume_eq_prod,
        Measure.measurePreserving_swap.setIntegral_image_emb
          MeasurableEquiv.prodComm.measurableEmbedding]
      refine setIntegral_congr_fun measurableSet_planarTriangle fun q _ ↦ ?_
      simp [mul_comm]
    have hphase : ∀ q : ℝ × ℝ,
        g_x q.1 * g_x q.2 =
          Real.fourierChar (x 0 * (planarPhi q).1 + x 1 * (planarPhi q).2) •
            (f₀ q.1 * f₀ q.2) := by
      intro q
      simp only [g_x, planarPhi, Circle.smul_def, smul_eq_mul,
        show x 0 * (q.1 + q.2) + x 1 * (q.1 ^ 2 + q.2 ^ 2) =
          (x 0 * q.1 + x 1 * q.1 ^ 2) + (x 0 * q.2 + x 1 * q.2 ^ 2) by ring,
        Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
      ring
    calc
      hpExt v₀ f' x ^ 2 =
          (∫ t in Set.Icc (0 : ℝ) 1, g_x t) * ∫ s in Set.Icc (0 : ℝ) 1, g_x s := by
          rw [sq, hext_1d]
      _ = ∫ q in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, g_x q.1 * g_x q.2 := by
          rw [Measure.volume_eq_prod, setIntegral_prod_mul]
      _ = ∫ q in planarTriangle ∪ planarTriangleSwap, g_x q.1 * g_x q.2 :=
          setIntegral_congr_set Icc_prod_ae_eq_planarTriangle_union
      _ = (∫ q in planarTriangle, g_x q.1 * g_x q.2) +
            ∫ q in planarTriangleSwap, g_x q.1 * g_x q.2 :=
          setIntegral_union disjoint_planarTriangle_swap measurableSet_planarTriangleSwap
            (hprod_int.mono_set planarTriangle_subset_Icc_prod)
            (hprod_int.mono_set planarTriangleSwap_subset_Icc_prod)
      _ = 2 * ∫ q in planarTriangle, g_x q.1 * g_x q.2 := by rw [hswap_eq, two_mul]
      _ = ∫ q in planarTriangle, (2 : ℂ) * (g_x q.1 * g_x q.2) :=
          (integral_const_mul (2 : ℂ) _).symm
      _ = ∫ q in planarTriangle, |(planarDPhi q).det| •
            (Real.fourierChar (x 0 * (planarPhi q).1 + x 1 * (planarPhi q).2) •
              G₀ (planarPhi q)) := by
          refine setIntegral_congr_fun measurableSet_planarTriangle fun q hq ↦ ?_
          have hne : ((q.1 - q.2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq.2.1).ne'
          rw [hphase q, hG₀_apply_phi hq, abs_det_planarDPhi_of_mem hq]
          simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          field_simp [hne]
      _ = ∫ u in planarImage,
            Real.fourierChar (x 0 * u.1 + x 1 * u.2) • G₀ u := by
          rw [← planarPhi_image_planarTriangle]
          exact (integral_image_eq_integral_abs_det_fderiv_smul volume
            measurableSet_planarTriangle (fun q _ ↦ (hasFDerivAt_planarPhi q).hasFDerivWithinAt)
            injOn_planarPhi
            (fun u : ℝ × ℝ ↦ Real.fourierChar (x 0 * u.1 + x 1 * u.2) • G₀ u)).symm
      _ = ∫ u : ℝ × ℝ, Real.fourierChar (x 0 * u.1 + x 1 * u.2) • G₀ u := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
          rw [hG₀_apply_not hu, smul_zero]
      _ = ∫ ζ : EuclideanSpace ℝ (Fin 2), Real.fourierChar ⟪ζ, x⟫ • G ζ := by
          rw [← measurePreserving_hpTwoEquiv.integral_comp hpTwoEquiv.measurableEmbedding]
          refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
          have hinn : ⟪ζ, x⟫ = x 0 * (hpTwoEquiv ζ).1 + x 1 * (hpTwoEquiv ζ).2 := by
            simpa using inner_hpTwoEquiv_symm x (hpTwoEquiv ζ)
          simp [G, hinn]
      _ = 𝓕⁻ G x := by rw [Real.fourierInv_eq]
      _ = 𝓕 G (-x) := Real.fourierInv_eq_fourier_neg G x
  let r : ℝ := p / 2
  let r' : ℝ := p / (p - 2)
  have hr_pos : 0 < r := by positivity
  have hr'_gt1 : 1 < r' := by
    rw [one_lt_div hp2]
    linarith
  have hr'_lt2 : r' < 2 := by
    rw [div_lt_iff₀ hp2]
    linarith
  have hr'_pos : 0 < r' := by linarith
  have hconj : Real.HolderConjugate r' r := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr'_gt1, ?_⟩
    simp only [r', r]
    field_simp
    ring
  have henn_conj : (ENNReal.ofReal r').conjExponent = ENNReal.ofReal r :=
    hconj.ennrealOfReal.conjExponent_eq
  have hr'_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r' := by
    simpa using ENNReal.ofReal_le_ofReal hr'_gt1.le
  have hr'_le2 : ENNReal.ofReal r' ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hr'_lt2.le
  have h2r'_lt_p : 2 * r' ≤ p := by
    dsimp [r']
    rw [mul_div_assoc', div_le_iff₀ hp2]
    nlinarith
  have hK_eq : 2 / (2 - r') = 2 * (p - 2) / (p - 4) := by
    dsimp [r']
    have h2r' : 2 - p / (p - 2) = (p - 4) / (p - 2) := by
      field_simp [hp2.ne']
      ring
    rw [h2r', div_div_eq_mul_div]
  have h2mr'_pos : 0 < 2 - r' := by linarith
  have hG_r'_lintegral :
      (∫⁻ ζ, ‖G ζ‖ₑ ^ r' ∂volume) ≤
        ENNReal.ofReal (2 / (2 - r')) *
          ∫⁻ ξ in Set.Icc (0 : ℝ) 1, ‖f₀ ξ‖ₑ ^ (2 * r') ∂volume := by
    have hpt : ∀ q ∈ planarTriangle,
        ENNReal.ofReal |(planarDPhi q).det| * ‖G₀ (planarPhi q)‖ₑ ^ r' ≤
          (‖f₀ q.1‖ₑ ^ (2 * r') + ‖f₀ q.2‖ₑ ^ (2 * r')) *
            ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) := by
      intro q hq
      have hqdiff : 0 < q.1 - q.2 := sub_pos.mpr hq.2.1
      have hnorm : ‖G₀ (planarPhi q)‖ₑ =
          ‖f₀ q.1‖ₑ * ‖f₀ q.2‖ₑ / ENNReal.ofReal (q.1 - q.2) := by
        rw [hG₀_apply_phi hq, ← ofReal_norm, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hqdiff.le, ENNReal.ofReal_div_of_pos hqdiff,
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      have hpow_inv :
          ENNReal.ofReal (q.1 - q.2) * (ENNReal.ofReal (q.1 - q.2) ^ r')⁻¹ =
            ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) := by
        rw [abs_of_pos hqdiff, ENNReal.ofReal_rpow_of_pos hqdiff,
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hqdiff _),
          ← ENNReal.ofReal_mul hqdiff.le, Real.rpow_sub hqdiff, Real.rpow_one, div_eq_mul_inv]
      calc
        ENNReal.ofReal |(planarDPhi q).det| * ‖G₀ (planarPhi q)‖ₑ ^ r'
            = (2 * ENNReal.ofReal (q.1 - q.2)) *
                ((‖f₀ q.1‖ₑ * ‖f₀ q.2‖ₑ) ^ r' / ENNReal.ofReal (q.1 - q.2) ^ r') := by
              rw [abs_det_planarDPhi_of_mem hq, ENNReal.ofReal_mul zero_le_two,
                ENNReal.ofReal_ofNat, hnorm, ENNReal.div_rpow_of_nonneg _ _ hr'_pos.le]
        _ = (2 * ‖f₀ q.1‖ₑ ^ r' * ‖f₀ q.2‖ₑ ^ r') *
              (ENNReal.ofReal (q.1 - q.2) * (ENNReal.ofReal (q.1 - q.2) ^ r')⁻¹) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le, div_eq_mul_inv]
              ring
        _ = (2 * ‖f₀ q.1‖ₑ ^ r' * ‖f₀ q.2‖ₑ ^ r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) := by
              rw [hpow_inv]
        _ ≤ ((‖f₀ q.1‖ₑ ^ r') ^ 2 + (‖f₀ q.2‖ₑ ^ r') ^ 2) *
              ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) := by
              gcongr
              exact two_mul_le_sq_add_sq_ennreal _ _
        _ = (‖f₀ q.1‖ₑ ^ (2 * r') + ‖f₀ q.2‖ₑ ^ (2 * r')) *
              ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) := by
              rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
                mul_comm r' 2]
    have hmeas1 : Measurable fun q : ℝ × ℝ ↦
        ‖f₀ q.1‖ₑ ^ (2 * r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) := by
      have hm1 : Measurable fun q : ℝ × ℝ ↦ ‖f₀ q.1‖ₑ ^ (2 * r') :=
        ((hf₀_meas.comp measurable_fst).eNorm).pow_const _
      have hm2 : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _)
      exact hm1.mul hm2
    have hswap_lint :
        (∫⁻ q in planarTriangle,
            ‖f₀ q.2‖ₑ ^ (2 * r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) ∂volume) =
          ∫⁻ q in planarTriangleSwap,
            ‖f₀ q.1‖ₑ ^ (2 * r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) ∂volume := by
      have hmp_swap :
          MeasurePreserving Prod.swap (volume.restrict planarTriangle)
            (volume.restrict planarTriangleSwap) := by
        have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).restrict_image_emb
            MeasurableEquiv.prodComm.measurableEmbedding planarTriangle
        rwa [swap_image_planarTriangle, ← Measure.volume_eq_prod] at h
      rw [← hmp_swap.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding]
      refine setLIntegral_congr_fun measurableSet_planarTriangle fun q _ ↦ ?_
      simp [abs_sub_comm]
    calc
      (∫⁻ ζ, ‖G ζ‖ₑ ^ r' ∂volume)
          = ∫⁻ u : ℝ × ℝ, ‖G₀ u‖ₑ ^ r' ∂volume := by
              rw [← measurePreserving_hpTwoEquiv.lintegral_comp_emb
                hpTwoEquiv.measurableEmbedding]
      _ = ∫⁻ u in planarImage, ‖G₀ u‖ₑ ^ r' ∂volume := by
            rw [← lintegral_add_compl (fun u ↦ ‖G₀ u‖ₑ ^ r') measurableSet_planarImage]
            have hzero : (∫⁻ u in planarImageᶜ, ‖G₀ u‖ₑ ^ r' ∂volume) = 0 := by
              have hcon : Set.EqOn (fun u ↦ ‖G₀ u‖ₑ ^ r') (fun _ ↦ 0) planarImageᶜ := by
                intro u hu
                dsimp only
                rw [hG₀_apply_not hu, eNorm_zero, ENNReal.zero_rpow_of_pos hr'_pos]
              rw [setLIntegral_congr_fun measurableSet_planarImage.compl hcon, lintegral_zero]
            rw [hzero, add_zero]
      _ = ∫⁻ q in planarTriangle,
            ENNReal.ofReal |(planarDPhi q).det| * ‖G₀ (planarPhi q)‖ₑ ^ r' ∂volume := by
            rw [← planarPhi_image_planarTriangle]
            exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
              measurableSet_planarTriangle (fun q _ ↦ (hasFDerivAt_planarPhi q).hasFDerivWithinAt)
              injOn_planarPhi _
      _ ≤ ∫⁻ q in planarTriangle,
            (‖f₀ q.1‖ₑ ^ (2 * r') + ‖f₀ q.2‖ₑ ^ (2 * r')) *
              ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) ∂volume :=
            setLIntegral_mono' measurableSet_planarTriangle hpt
      _ = (∫⁻ q in planarTriangle,
              ‖f₀ q.1‖ₑ ^ (2 * r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) ∂volume) +
            (∫⁻ q in planarTriangle,
              ‖f₀ q.2‖ₑ ^ (2 * r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) ∂volume) := by
            simp_rw [add_mul]
            exact lintegral_add_left hmeas1 _
      _ = (∫⁻ q in planarTriangle,
              ‖f₀ q.1‖ₑ ^ (2 * r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) ∂volume) +
            (∫⁻ q in planarTriangleSwap,
              ‖f₀ q.1‖ₑ ^ (2 * r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) ∂volume) := by
            rw [hswap_lint]
      _ = ∫⁻ q in planarTriangle ∪ planarTriangleSwap,
            ‖f₀ q.1‖ₑ ^ (2 * r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) ∂volume :=
            (lintegral_union measurableSet_planarTriangleSwap disjoint_planarTriangle_swap).symm
      _ ≤ ∫⁻ q in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
            ‖f₀ q.1‖ₑ ^ (2 * r') * ENNReal.ofReal (|q.1 - q.2| ^ (1 - r')) ∂volume :=
            lintegral_mono_set (Set.union_subset planarTriangle_subset_Icc_prod
              planarTriangleSwap_subset_Icc_prod)
      _ = ∫⁻ ξ in Set.Icc (0 : ℝ) 1,
            (∫⁻ η in Set.Icc (0 : ℝ) 1,
              ‖f₀ ξ‖ₑ ^ (2 * r') * ENNReal.ofReal (|ξ - η| ^ (1 - r')) ∂volume) ∂volume := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
              lintegral_prod _ hmeas1.aemeasurable]
      _ = ∫⁻ ξ in Set.Icc (0 : ℝ) 1,
            ‖f₀ ξ‖ₑ ^ (2 * r') *
              (∫⁻ η in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (|ξ - η| ^ (1 - r')) ∂volume)
                ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ ?_
            exact lintegral_const_mul _
              (ENNReal.continuous_ofReal.measurable.comp
                ((continuous_abs.comp (continuous_const.sub continuous_id)).measurable.pow_const
                  _))
      _ ≤ ∫⁻ ξ in Set.Icc (0 : ℝ) 1,
            ‖f₀ ξ‖ₑ ^ (2 * r') * ENNReal.ofReal (2 / (2 - r')) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun ξ hξ ↦ ?_)
            gcongr
            exact lintegral_Icc_abs_sub_rpow_le hr'_lt2 hξ
      _ = ENNReal.ofReal (2 / (2 - r')) *
            ∫⁻ ξ in Set.Icc (0 : ℝ) 1, ‖f₀ ξ‖ₑ ^ (2 * r') ∂volume := by
            rw [lintegral_mul_const _ (hf₀_meas.eNorm.pow_const _), mul_comm]
  have hG_norm :
      eLpNorm G (ENNReal.ofReal r') volume ≤
        ENNReal.ofReal ((2 / (2 - r')) ^ (1 / r')) *
          eLpNorm f' (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) ^ (2 : ℝ) := by
    have hIcc_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    have heLp_G :
        eLpNorm G (ENNReal.ofReal r') volume = (∫⁻ ζ, ‖G ζ‖ₑ ^ r' ∂volume) ^ (1 / r') := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr'_pos).ne'
        ENNReal.ofReal_ne_top hG_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hr'_pos.le]
    have heLp_f0 :
        eLpNorm f₀ (ENNReal.ofReal (2 * r')) (volume.restrict (Set.Icc (0 : ℝ) 1)) =
          (∫⁻ ξ in Set.Icc (0 : ℝ) 1, ‖f₀ ξ‖ₑ ^ (2 * r') ∂volume) ^ (1 / (2 * r')) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_pos.mpr (mul_pos zero_lt_two hr'_pos)).ne' ENNReal.ofReal_ne_top
        hf₀_meas.aestronglyMeasurable, ENNReal.toReal_ofReal (mul_pos zero_lt_two hr'_pos).le]
    have hexp : (1 / (2 * r')) * 2 = 1 / r' := by
      field_simp [hr'_pos.ne']
    calc
      eLpNorm G (ENNReal.ofReal r') volume
          = (∫⁻ ζ, ‖G ζ‖ₑ ^ r' ∂volume) ^ (1 / r') := heLp_G
      _ ≤ (ENNReal.ofReal (2 / (2 - r')) *
            ∫⁻ ξ in Set.Icc (0 : ℝ) 1, ‖f₀ ξ‖ₑ ^ (2 * r') ∂volume) ^ (1 / r') :=
            ENNReal.rpow_le_rpow hG_r'_lintegral (by positivity)
      _ = ENNReal.ofReal (2 / (2 - r')) ^ (1 / r') *
            (∫⁻ ξ in Set.Icc (0 : ℝ) 1, ‖f₀ ξ‖ₑ ^ (2 * r') ∂volume) ^ (1 / r') :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal ((2 / (2 - r')) ^ (1 / r')) *
            ((∫⁻ ξ in Set.Icc (0 : ℝ) 1, ‖f₀ ξ‖ₑ ^ (2 * r') ∂volume) ^
              (1 / (2 * r'))) ^ (2 : ℝ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg zero_le_two h2mr'_pos.le)
              (by positivity), ← ENNReal.rpow_mul, hexp]
      _ = ENNReal.ofReal ((2 / (2 - r')) ^ (1 / r')) *
            eLpNorm f₀ (ENNReal.ofReal (2 * r'))
              (volume.restrict (Set.Icc (0 : ℝ) 1)) ^ (2 : ℝ) := by
            rw [heLp_f0]
      _ ≤ ENNReal.ofReal ((2 / (2 - r')) ^ (1 / r')) *
            eLpNorm f₀ (ENNReal.ofReal p) (volume.restrict (Set.Icc (0 : ℝ) 1)) ^ (2 : ℝ) := by
            gcongr
            exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h2r'_lt_p)
      _ = ENNReal.ofReal ((2 / (2 - r')) ^ (1 / r')) *
            eLpNorm f' (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) ^ (2 : ℝ) := by
            rw [hf₀_norm]
  have hsq_norm :
      eLpNorm (hpExt v₀ f') (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 / (2 - r')) ^ (1 / r')) *
          eLpNorm f' (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) ^ (2 : ℝ) := by
    have h2r : 2 * r = p := by dsimp [r]; ring
    calc
      eLpNorm (hpExt v₀ f') (ENNReal.ofReal p) volume ^ (2 : ℝ)
          = eLpNorm (fun x ↦ hpExt v₀ f' x ^ 2) (ENNReal.ofReal r) volume := by
              rw [eLpNorm_sq_eq_eLpNorm (continuous_hpExt v₀ hf'_int).aestronglyMeasurable hr_pos,
                h2r]
      _ = eLpNorm (fun x ↦ 𝓕 G (-x)) (ENNReal.ofReal r) volume := by
            simp_rw [hsq_fourier]
      _ = eLpNorm (𝓕 G) (ENNReal.ofReal r) volume :=
            eLpNorm_comp_measurePreserving hG_int.continuous_fourier.aestronglyMeasurable
              (Measure.measurePreserving_neg volume)
      _ ≤ eLpNorm G (ENNReal.ofReal r') volume := by
            simpa [henn_conj] using hG_int.eLpNorm_fourier_le hr'_ge1 hr'_le2
      _ ≤ ENNReal.ofReal ((2 / (2 - r')) ^ (1 / r')) *
            eLpNorm f' (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) ^ (2 : ℝ) := hG_norm
  have hsqrt_le := ENNReal.rpow_le_rpow hsq_norm (by positivity : 0 ≤ (1 / 2 : ℝ))
  have hexp_C : (1 / r') * (1 / 2 : ℝ) = (p - 2) / (2 * p) := by
    dsimp [r']
    field_simp [hp0.ne', hp2.ne']
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul (eLpNorm f' _ _), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two h2mr'_pos.le) _)
      (by positivity),
    ← Real.rpow_mul (div_nonneg zero_le_two h2mr'_pos.le), hK_eq, hexp_C] at hsqrt_le
  exact hsqrt_le

private theorem isSignVec_fin_one_eq_or_neg {v : Fin 1 → ℝ} (hv : IsSignVec v) :
    v = (fun _ ↦ 1) ∨ -v = (fun _ ↦ 1) := by
  rcases hv 0 with h | h
  · right
    ext i
    rw [Fin.eq_zero i, Pi.neg_apply, h]
    norm_num
  · left
    ext i
    rw [Fin.eq_zero i, h]

/-- **Fefferman's planar restriction theorem (any sign vector, quantitative):** for `p > 4`
and any sign vector `v : Fin 1 → ℝ`, `hpExt v` maps `L^p([0, 1]) → L^p(ℝ^2)` with constant
`(2 * (p - 2) / (p - 4)) ^ ((p - 2) / (2 * p))`. -/
theorem eLpNorm_hpExt_le_of_four_lt {p : ℝ} (hp : 4 < p) {v : Fin 1 → ℝ} (hv : IsSignVec v)
    {f : EuclideanSpace ℝ (Fin 1) → ℂ} (hf : IntegrableOn f (hpUnitCube 1) volume) :
    eLpNorm (hpExt v f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 * (p - 2) / (p - 4)) ^ ((p - 2) / (2 * p))) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (hpUnitCube 1)) := by
  rcases isSignVec_fin_one_eq_or_neg hv with rfl | hneg
  · exact fefferman_planar_restriction_unit hp hf
  · have hv' : v = -(fun _ : Fin 1 ↦ (1 : ℝ)) := by
      rw [← neg_neg v, hneg]
    rw [hv', eLpNorm_hpExt_neg]
    exact fefferman_planar_restriction_unit hp hf

/-- **Fefferman's planar restriction theorem (`d = 2`):** for every `p > 4` and sign vector
`v : Fin 1 → ℝ`, `IsHpExtensionBound 1 v (ENNReal.ofReal p) (ENNReal.ofReal p)` holds. -/
theorem fefferman_planar_restriction {p : ℝ} (hp : 4 < p) {v : Fin 1 → ℝ} (hv : IsSignVec v) :
    IsHpExtensionBound 1 v (ENNReal.ofReal p) (ENNReal.ofReal p) := by
  have hp2 : 0 < p - 2 := by linarith
  have hp4 : 0 < p - 4 := by linarith
  let C : ℝ≥0 := ⟨(2 * (p - 2) / (p - 4)) ^ ((p - 2) / (2 * p)),
    Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_two hp2.le) hp4.le) _⟩
  refine ⟨C, fun f hf ↦ ?_⟩
  have hC_coe : (C : ℝ≥0∞) =
      ENNReal.ofReal ((2 * (p - 2) / (p - 4)) ^ ((p - 2) / (2 * p))) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [← hpExt_eq, hC_coe]
  exact eLpNorm_hpExt_le_of_four_lt hp hv hf

/-- **Solution of the planar Hyperbolic Paraboloid Restriction Conjecture (`m = 1`, `d = 2`):**
`HyperbolicParaboloidRestrictionConjectureAt 1` holds unconditionally under standard Lean
axioms. -/
theorem hyperbolicParaboloidRestrictionConjectureAt_one :
    HyperbolicParaboloidRestrictionConjectureAt 1 := by
  intro v
  rw [hyperbolicParaboloidRestrictionConjectureFor_iff_real]
  intro _ hv p hp
  have hp4 : 4 < p := by
    have h4 : (2 : ℝ) + 2 / ((1 : ℕ) : ℝ) = 4 := by norm_num
    linarith
  exact fefferman_planar_restriction hp4 hv

/-- Concrete `L^6([0, 1]) → L^6(ℝ^2)` restriction witness for the planar parabola `v = ![1]`. -/
theorem isHpExtensionBound_six_six_d2 : IsHpExtensionBound 1 ![1] 6 6 := by
  have hv : IsSignVec (![1] : Fin 1 → ℝ) := fun i ↦ by
    rw [Fin.eq_zero i]
    exact Or.inr rfl
  simpa using fefferman_planar_restriction (by norm_num : (4 : ℝ) < 6) hv

/-- Concrete non-vacuity witness at `p = 6`, `v = ![1]`: the constant profile `1` on `[0, 1]`
satisfies `hpExt ![1] 1 0 = 1` and `0 < ‖hpExt ![1] 1‖_{L^6(ℝ^2)} < ∞`. -/
theorem hpExt_d2_nonempty_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℂ := fun _ ↦ 1
    hpExt (m := 1) ![1] f 0 = 1 ∧
      0 < eLpNorm (hpExt (m := 1) ![1] f) (ENNReal.ofReal 6) volume ∧
      eLpNorm (hpExt (m := 1) ![1] f) (ENNReal.ofReal 6) volume < ∞ := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → ℂ := fun _ ↦ 1
  have : IsFiniteMeasure (volume.restrict (hpUnitCube 1)) :=
    ⟨by simp [volume_hpUnitCube]⟩
  have hf6 : MemLp f (ENNReal.ofReal 6) (volume.restrict (hpUnitCube 1)) := memLp_const (1 : ℂ)
  have hf1 : IntegrableOn f (hpUnitCube 1) volume :=
    memLp_one_iff_integrable.1 (hf6.mono_exponent (by norm_num))
  have hval0 : hpExt (m := 1) ![1] f 0 = 1 := by
    rw [hpExt_def, hpExtOn_def]
    simp only [inner_zero_left, AddChar.map_zero_eq_one, one_smul, f]
    rw [setIntegral_const, Complex.real_smul, mul_one]
    simp [Measure.real, volume_hpUnitCube]
  have hcont : Continuous (hpExt (m := 1) ![1] f) := continuous_hpExt ![1] hf1
  have hpos : 0 < eLpNorm (hpExt (m := 1) ![1] f) (ENNReal.ofReal 6) volume := by
    rw [pos_iff_ne_zero]
    intro h0
    have hae : hpExt (m := 1) ![1] f =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num)).1 h0
    have heq : hpExt (m := 1) ![1] f = 0 := Measure.eq_of_ae_eq hae hcont continuous_zero
    have : hpExt (m := 1) ![1] f 0 = 0 := congrFun heq 0
    rw [hval0] at this
    norm_num at this
  have hfin : eLpNorm (hpExt (m := 1) ![1] f) (ENNReal.ofReal 6) volume < ∞ := by
    obtain ⟨C, hC⟩ := isHpExtensionBound_six_six_d2
    have hle := hC f hf1
    have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
    rw [← h6]
    exact hle.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (by simpa [← h6] using hf6.eLpNorm_lt_top))
  exact ⟨hval0, hpos, hfin⟩

end FeffermanPlanarRestriction

end MeasureTheory

end
