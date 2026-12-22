/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicProjection
public import TauCeti.MeasureTheory.Measure.Lebesgue.CubeSlice

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weighted Boxes, Vaaler Cube-Slicing, and Lattice Box Counting

This module defines `ℓ_∞` weighted boxes
`weightedBox h Λ U = {x ∈ Λ | ∀ j, |(weightedEmbed h x) j| ≤ U}` and the unit cube-slice volume
`cubeSliceVol h Λ` in `latSpan h Λ`, proves Vaaler's lower bound
`2 ^ finrank ℤ Λ ≤ cubeSliceVol h Λ`, and establishes Minkowski counting and `t`-fold sumset
inclusions for `weightedBox h Λ U`.
-/

public section

open BigOperators MeasureTheory Metric Set
open scoped Matrix ENNReal Pointwise

namespace NumberField.YuPadic

section WeightedBoxAndCubeSlice

/-- Weighted `ℓ_∞` box `Λ ∩ {∀ j, |(weightedEmbed h x) j| ≤ U}` inside `ℤ^n`. -/
def weightedBox {n : ℕ} (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ)) (U : ℝ) :
    Set (Fin n → ℤ) :=
  {x | x ∈ Λ ∧ ∀ j, |(weightedEmbed h x) j| ≤ U}

@[simp]
theorem mem_weightedBox {n : ℕ} {h : Fin n → ℝ} {Λ : Submodule ℤ (Fin n → ℤ)} {U : ℝ}
    {x : Fin n → ℤ} :
    x ∈ weightedBox h Λ U ↔ x ∈ Λ ∧ ∀ j, |(weightedEmbed h x) j| ≤ U := by
  rfl

theorem zero_mem_weightedBox {n : ℕ} {h : Fin n → ℝ} {Λ : Submodule ℤ (Fin n → ℤ)} {U : ℝ}
    (hU : 0 ≤ U) : (0 : Fin n → ℤ) ∈ weightedBox h Λ U :=
  ⟨Λ.zero_mem, fun j ↦ by simp [hU]⟩

theorem weightedBall_subset_weightedBox {n : ℕ} (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ))
    (U : ℝ) : weightedBall h Λ U ⊆ weightedBox h Λ U := by
  intro x hx
  rw [mem_weightedBall] at hx
  refine ⟨hx.1, fun j ↦ ?_⟩
  have hj : ‖(weightedEmbed h x) j‖ ≤ ‖weightedEmbed h x‖ := PiLp.norm_apply_le _ j
  rw [Real.norm_eq_abs] at hj
  exact hj.trans hx.2

theorem weightedBox_subset_weightedBall {n : ℕ} (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ))
    {U : ℝ} (hU : 0 ≤ U) :
    weightedBox h Λ U ⊆ weightedBall h Λ (Real.sqrt (n : ℝ) * U) := by
  rintro x ⟨hxΛ, hxbox⟩
  rw [mem_weightedBall]
  refine ⟨hxΛ, ?_⟩
  have hsq : ‖weightedEmbed h x‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * U) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ j : Fin n, ‖(weightedEmbed h x) j‖ ^ 2
        = ∑ j : Fin n, |(weightedEmbed h x) j| ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin n, U ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have := hxbox j; nlinarith [abs_nonneg ((weightedEmbed h x) j)]
      _ = (n : ℝ) * U ^ 2 := by simp
  nlinarith [norm_nonneg (weightedEmbed h x), mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hU]

theorem finite_weightedBox {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) (U : ℝ) :
    (weightedBox h Λ U).Finite := by
  by_cases hU : 0 ≤ U
  · exact (finite_weightedBall hh Λ (Real.sqrt (n : ℝ) * U)).subset
      (weightedBox_subset_weightedBall h Λ hU)
  · by_cases hn : n = 0
    · subst hn
      exact Set.toFinite _
    · have hEmpty : weightedBox h Λ U = ∅ := by
        ext x
        simp only [mem_weightedBox, mem_empty_iff_false, iff_false, not_and, not_forall, not_le]
        intro _
        refine ⟨⟨0, Nat.pos_of_ne_zero hn⟩, lt_of_lt_of_le (not_le.mp hU) (abs_nonneg _)⟩
      rw [hEmpty]; exact Set.finite_empty

theorem sumset_weightedBox_subset {n : ℕ} (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ))
    (U : ℝ) (t : ℕ) :
    sumset t (weightedBox h Λ U) ⊆ weightedBox h Λ ((t : ℝ) * U) := by
  intro x hx
  rw [mem_sumset] at hx
  rcases hx with ⟨f, hf, rfl⟩
  refine ⟨Submodule.sum_mem _ fun s _ ↦ (hf s).1, fun j ↦ ?_⟩
  rw [map_sum]
  have hsum : (∑ s : Fin t, weightedEmbed h (f s)) j = ∑ s : Fin t, (weightedEmbed h (f s)) j := by
    simp
  rw [hsum]
  calc |∑ s : Fin t, (weightedEmbed h (f s)) j|
      ≤ ∑ s : Fin t, |(weightedEmbed h (f s)) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin t, U := Finset.sum_le_sum fun s _ ↦ (hf s).2 j
    _ = (t : ℝ) * U := by simp

/-- The `r`-dimensional Lebesgue volume of the unit cube slice
`{x : latSpan h Λ | ∀ j, |x j| ≤ 1}` in `latSpan h Λ`. -/
noncomputable def cubeSliceVol {n : ℕ} (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ)) : ℝ :=
  volume.real {x : latSpan h Λ | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1}

theorem cubeSliceVol_def {n : ℕ} (h : Fin n → ℝ) (Λ : Submodule ℤ (Fin n → ℤ)) :
    cubeSliceVol h Λ =
      volume.real {x : latSpan h Λ | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} := by rfl

theorem cubeSlice_subset_closedBall {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    {x : W | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} ⊆
      closedBall (0 : W) (Real.sqrt (n : ℝ)) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
    change ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ j : Fin n, ‖(x : EuclideanSpace ℝ (Fin n)) j‖ ^ 2
        = ∑ j : Fin n, |(x : EuclideanSpace ℝ (Fin n)) j| ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have := hx j; nlinarith [abs_nonneg ((x : EuclideanSpace ℝ (Fin n)) j)]
      _ = (n : ℝ) := by simp
  nlinarith [norm_nonneg x, Real.sqrt_nonneg (n : ℝ)]

theorem cubeSlice_measure_lt_top {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    volume {x : W | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} < ⊤ :=
  lt_of_le_of_lt (measure_mono (cubeSlice_subset_closedBall W)) measure_closedBall_lt_top

/-- **Vaaler's cube-slicing bound** for any submodule `W ≤ EuclideanSpace ℝ (Fin n)`. -/
theorem two_pow_finrank_le_volume_real_cubeSlice {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (2 : ℝ) ^ Module.finrank ℝ W ≤
      volume.real {x : W | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} := by
  have h := Submodule.two_pow_finrank_le_volume_setOf_forall_abs_le_one W
  have hreal := ENNReal.toReal_mono (cubeSlice_measure_lt_top W).ne h
  simpa [measureReal_def] using hreal

/-- **Vaaler's cube-slicing bound** for `cubeSliceVol h Λ`: `2 ^ finrank ℤ Λ ≤ cubeSliceVol h Λ`. -/
theorem two_pow_finrank_le_cubeSliceVol {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    (2 : ℝ) ^ Module.finrank ℤ Λ ≤ cubeSliceVol h Λ := by
  have h := two_pow_finrank_le_volume_real_cubeSlice (latSpan h Λ)
  rwa [finrank_latSpan hh Λ] at h

theorem cubeSliceVol_pos {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) : 0 < cubeSliceVol h Λ :=
  lt_of_lt_of_le (by positivity) (two_pow_finrank_le_cubeSliceVol hh Λ)

theorem latSpan_bot {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) :
    latSpan h (⊥ : Submodule ℤ (Fin n → ℤ)) = ⊥ :=
  Submodule.finrank_eq_zero.mp (by rw [finrank_latSpan hh ⊥, finrank_bot])

theorem cubeSliceVol_bot {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j) :
    cubeSliceVol h (⊥ : Submodule ℤ (Fin n → ℤ)) = 1 := by
  have hspan : latSpan h (⊥ : Submodule ℤ (Fin n → ℤ)) = ⊥ := latSpan_bot hh
  have hsub : {x : latSpan h (⊥ : Submodule ℤ (Fin n → ℤ)) |
      ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} = Set.univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    have hx0 : (x : EuclideanSpace ℝ (Fin n)) = 0 :=
      (Submodule.mem_bot ℝ).mp (hspan ▸ x.property)
    intro j; simp [hx0]
  rw [cubeSliceVol, hsub]
  have hdim : Module.finrank ℝ (latSpan h (⊥ : Submodule ℤ (Fin n → ℤ))) = 0 := by
    rw [hspan, finrank_bot]
  let iso : latSpan h (⊥ : Submodule ℤ (Fin n → ℤ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
    ((stdOrthonormalBasis ℝ _).reindex (finCongr hdim)).repr
  have hmp : MeasurePreserving iso.toHomeomorph.toMeasurableEquiv volume volume :=
    iso.measurePreserving
  have hvol0 : volume (Set.univ : Set (latSpan h (⊥ : Submodule ℤ (Fin n → ℤ)))) =
      volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
    simpa [Set.preimage_univ] using hmp.measure_preimage_equiv Set.univ
  have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [volume_euclideanSpace_eq_dirac]; simp
  rw [measureReal_def, hvol0, hvol]; simp

theorem cubeSliceVol_le_unitBallVol_mul_sqrt_pow {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ : Submodule ℤ (Fin n → ℤ)) :
    cubeSliceVol h Λ ≤
      unitBallVol (Module.finrank ℤ Λ) * Real.sqrt (n : ℝ) ^ Module.finrank ℤ Λ := by
  set r := Module.finrank ℤ Λ
  have hmono : cubeSliceVol h Λ ≤
      volume.real (closedBall (0 : latSpan h Λ) (Real.sqrt (n : ℝ))) :=
    measureReal_mono (cubeSlice_subset_closedBall (latSpan h Λ)) measure_closedBall_lt_top.ne
  refine hmono.trans ?_
  have hmp : MeasurePreserving (latIso hh Λ).toHomeomorph.toMeasurableEquiv volume volume :=
    (latIso hh Λ).measurePreserving
  have hpre : (latIso hh Λ).toHomeomorph.toMeasurableEquiv ⁻¹'
      closedBall (0 : EuclideanSpace ℝ (Fin r)) (Real.sqrt (n : ℝ)) =
      closedBall (0 : latSpan h Λ) (Real.sqrt (n : ℝ)) := by
    ext x; simp
  have hvol_eq : volume.real (closedBall (0 : latSpan h Λ) (Real.sqrt (n : ℝ))) =
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin r)) (Real.sqrt (n : ℝ))) := by
    rw [← hpre, measureReal_def, measureReal_def, hmp.measure_preimage_equiv]
  rw [hvol_eq]
  have hball_le : ∀ m : ℕ, volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m))
      (Real.sqrt (n : ℝ))) ≤ unitBallVol m * Real.sqrt (n : ℝ) ^ m := fun m ↦ by
    by_cases hm : m = 0
    · subst hm
      rw [unitBallVol_zero, pow_zero, mul_one]
      have hcb : closedBall (0 : EuclideanSpace ℝ (Fin 0)) (Real.sqrt (n : ℝ)) = Set.univ := by
        ext x
        simp only [mem_closedBall_zero_iff, mem_univ, iff_true]
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0, norm_zero]
        exact Real.sqrt_nonneg _
      have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
        rw [volume_euclideanSpace_eq_dirac]; simp
      rw [hcb, measureReal_def, hvol]; simp
    · rw [volume_real_closedBall_eq_unitBallVol (Nat.pos_of_ne_zero hm) (Real.sqrt_nonneg _)]
  exact hball_le r

end WeightedBoxAndCubeSlice

section LatticeBoxCounting

private theorem volume_real_preimage_scaled_cubeSlice {n d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W) {R : ℝ} (hR : 0 ≤ R) :
    volume.real {u : EuclideanSpace ℝ (Fin d) |
      ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R} =
      volume.real {w : W | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} * R ^ d := by
  have hmp : MeasurePreserving T.toHomeomorph.toMeasurableEquiv volume volume :=
    T.measurePreserving
  have hpre : T.toHomeomorph.toMeasurableEquiv ⁻¹'
      {w : W | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ R} =
      {u : EuclideanSpace ℝ (Fin d) | ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R} := rfl
  rw [← hpre, measureReal_def, hmp.measure_preimage_equiv, ← measureReal_def]
  have hdim : Module.finrank ℝ W = d := by
    rw [← T.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  by_cases hR0 : R = 0
  · subst hR0
    by_cases hd0 : d = 0
    · subst hd0
      have hset : {w : W | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 0} =
          {w : W | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} := by
        ext w
        have hw0 : w = 0 := by
          let _ : Subsingleton W := Module.finrank_zero_iff.mp hdim
          exact Subsingleton.elim w 0
        simp [hw0]
      rw [hset, pow_zero, mul_one]
    · have hsub : {w : W | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 0} = {0} := by
        ext w
        simp only [mem_ofPred_eq, mem_singleton_iff]
        constructor
        · intro h; apply Subtype.ext; ext j
          have := h j; simp [abs_nonpos_iff.mp this]
        · rintro rfl j; simp
      rw [hsub, zero_pow hd0, mul_zero, measureReal_def]
      let _ : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
      simp
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hscale : {w : W | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ R} =
        R • {w : W | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} := by
      ext w
      rw [mem_smul_set_iff_inv_smul_mem₀ hRpos.ne']
      simp only [mem_ofPred_eq, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_inv, abs_of_pos hRpos]
      refine forall_congr' fun j ↦ ?_
      rw [inv_mul_le_iff₀ hRpos, mul_one]
    rw [hscale, measureReal_def, Measure.addHaar_smul, hdim, abs_of_pos (pow_pos hRpos d),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hRpos.le _), mul_comm]
    rfl

private theorem norm_le_of_mem_boxCenteredDomain {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Module.Basis (Fin d) ℤ L) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ (-(1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin d))) +ᵥ
      ZSpan.fundamentalDomain (e.ofZLatticeBasis ℝ L)) :
    ‖p‖ ≤ (∑ i, ‖(e i : EuclideanSpace ℝ (Fin d))‖) / 2 := by
  rcases hp with ⟨w, hw, rfl⟩
  let B := e.ofZLatticeBasis ℝ L
  rw [ZSpan.mem_fundamentalDomain] at hw
  have hsum : (-(1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin d))) +ᵥ w =
      ∑ i, (B.repr w i - 1 / 2) • (e i : EuclideanSpace ℝ (Fin d)) := by
    rw [vadd_eq_add]
    conv_lhs => rw [← B.sum_repr w]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [B, Module.Basis.ofZLatticeBasis_apply]
    rw [← add_smul]
    congr 1; ring
  dsimp only
  rw [hsum]
  calc ‖∑ i, (B.repr w i - 1 / 2) • (e i : EuclideanSpace ℝ (Fin d))‖
      ≤ ∑ i, ‖(B.repr w i - 1 / 2) • (e i : EuclideanSpace ℝ (Fin d))‖ := norm_sum_le _ _
    _ = ∑ i, |B.repr w i - 1 / 2| * ‖(e i : EuclideanSpace ℝ (Fin d))‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, (1 / 2 : ℝ) * ‖(e i : EuclideanSpace ℝ (Fin d))‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩) (norm_nonneg _)
    _ = (∑ i, ‖(e i : EuclideanSpace ℝ (Fin d))‖) / 2 := by rw [← Finset.mul_sum]; ring

private theorem norm_le_sqrt_mul_of_box {n d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W) {R : ℝ} (hR : 0 ≤ R)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R) :
    ‖u‖ ≤ Real.sqrt (n : ℝ) * R := by
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * R) ^ 2 := by
    rw [← T.norm_map u, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    change ‖(T u : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n, ‖(T u : EuclideanSpace ℝ (Fin n)) j‖ ^ 2
        = ∑ j : Fin n, |(T u : EuclideanSpace ℝ (Fin n)) j| ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin n, R ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have := hu j; nlinarith [abs_nonneg ((T u : EuclideanSpace ℝ (Fin n)) j)]
      _ = (n : ℝ) * R ^ 2 := by simp
  nlinarith [norm_nonneg u, mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hR]

/-- Lower bound on the number of lattice points of `L ≤ EuclideanSpace ℝ (Fin d)` whose image
under a linear isometry `T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W` lies in the `ℓ_∞` box of
radius `R`. -/
theorem lattice_box_ncard_ge {n d : ℕ} (hd : 0 < d)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Module.Basis (Fin d) ℤ L) {R : ℝ}
    (hR : (∑ i, ‖(e i : EuclideanSpace ℝ (Fin d))‖) / 2 ≤ R) :
    volume.real {w : W | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} *
        (R - (∑ i, ‖(e i : EuclideanSpace ℝ (Fin d))‖) / 2) ^ d /
        ZLattice.covolume L volume ≤
      (({u : EuclideanSpace ℝ (Fin d) |
          ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R} ∩ (L : Set _)).ncard : ℝ) := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  set D2 : ℝ := (∑ i, ‖(e i : EuclideanSpace ℝ (Fin d))‖) / 2
  set c : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin d))
  set P : Set (EuclideanSpace ℝ (Fin d)) :=
    (-c) +ᵥ ZSpan.fundamentalDomain (e.ofZLatticeBasis ℝ L)
  have hP_norm : ∀ p ∈ P, ‖p‖ ≤ D2 := fun p hp ↦ by
    apply norm_le_of_mem_boxCenteredDomain e
    simpa [P, c, neg_smul] using hp
  set B_big : Set (EuclideanSpace ℝ (Fin d)) :=
    {u | ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R}
  set B_small : Set (EuclideanSpace ℝ (Fin d)) :=
    {u | ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R - D2}
  set S : Set (EuclideanSpace ℝ (Fin d)) := B_big ∩ (L : Set _)
  have hRnn : 0 ≤ R :=
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_two).trans hR
  have hSfin : S.Finite :=
    (finite_closedBall_inter_lattice L (Real.sqrt (n : ℝ) * R)).subset fun u ⟨huB, huL⟩ ↦
      ⟨mem_closedBall_zero_iff.mpr (norm_le_sqrt_mul_of_box T hRnn huB), huL⟩
  have hfd : IsAddFundamentalDomain L P volume := by
    have h := (ZLattice.isAddFundamentalDomain e volume).vadd_of_comm (-c)
    simpa [P] using h
  have hcover : B_small ⊆ ⋃ y ∈ hSfin.toFinset, y +ᵥ P := by
    intro x hx
    obtain ⟨g, hg, _⟩ :=
      ZSpan.exist_unique_vadd_mem_fundamentalDomain (e.ofZLatticeBasis ℝ L) (x + c)
    have hgL : (g : EuclideanSpace ℝ (Fin d)) ∈ L :=
      (le_iff_mem_imp_mem.mp (Module.Basis.ofZLatticeBasis_span ℝ L e).le) g.property
    let y : EuclideanSpace ℝ (Fin d) := -(g : EuclideanSpace ℝ (Fin d))
    have hyL : y ∈ L := L.neg_mem hgL
    have hpP : x - y ∈ P := by
      refine ⟨(g : EuclideanSpace ℝ (Fin d)) +ᵥ (x + c), hg, ?_⟩
      simp only [vadd_eq_add, y]; abel
    have hp_norm : ‖x - y‖ ≤ D2 := hP_norm (x - y) hpP
    have hyB : y ∈ B_big := by
      intro j
      have hcoord : (T y : EuclideanSpace ℝ (Fin n)) j =
          (T x : EuclideanSpace ℝ (Fin n)) j - (T (x - y) : EuclideanSpace ℝ (Fin n)) j := by
        have hEq : y = x - (x - y) := by abel
        conv_lhs => rw [hEq, map_sub]
        rfl
      have hTp : |(T (x - y) : EuclideanSpace ℝ (Fin n)) j| ≤ D2 := by
        have hj : ‖(T (x - y) : EuclideanSpace ℝ (Fin n)) j‖ ≤
            ‖(T (x - y) : EuclideanSpace ℝ (Fin n))‖ := PiLp.norm_apply_le _ j
        rw [Real.norm_eq_abs] at hj
        exact hj.trans (by change ‖T (x - y)‖ ≤ D2; rw [T.norm_map]; exact hp_norm)
      have hx_j := hx j
      rw [hcoord]
      exact (abs_sub _ _).trans (by linarith)
    refine Set.mem_iUnion₂.mpr ⟨y, hSfin.mem_toFinset.mpr ⟨hyB, hyL⟩, x - y, hpP, ?_⟩
    simp [vadd_eq_add]
  have hvolP : volume P = ENNReal.ofReal (ZLattice.covolume L volume) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hfd, measureReal_def,
      ENNReal.ofReal_toReal]
    exact ((ZSpan.fundamentalDomain_isBounded (e.ofZLatticeBasis ℝ L)).vadd _).measure_lt_top.ne
  have hvadd : ∀ y : EuclideanSpace ℝ (Fin d), volume (y +ᵥ P) = volume P := fun y ↦ by
    have heq : y +ᵥ P = (fun z ↦ -y + z) ⁻¹' P := by
      ext z; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, h⟩ ↦ by rwa [← h, neg_add_cancel_left],
        fun h ↦ ⟨-y + z, h, add_neg_cancel_left y z⟩⟩
    rw [heq]; exact measure_preimage_add volume (-y) P
  have hvol_le : volume B_small ≤
      (hSfin.toFinset.card : ENNReal) * ENNReal.ofReal (ZLattice.covolume L volume) := by
    calc volume B_small
        ≤ volume (⋃ y ∈ hSfin.toFinset, y +ᵥ P) := measure_mono hcover
      _ ≤ ∑ y ∈ hSfin.toFinset, volume (y +ᵥ P) := measure_biUnion_finset_le _ _
      _ = ∑ _y ∈ hSfin.toFinset, volume P := Finset.sum_congr rfl fun y _ ↦ hvadd y
      _ = (hSfin.toFinset.card : ENNReal) * ENNReal.ofReal (ZLattice.covolume L volume) := by
          rw [Finset.sum_const, nsmul_eq_mul, hvolP]
  have hrhs_ne : (hSfin.toFinset.card : ENNReal) *
      ENNReal.ofReal (ZLattice.covolume L volume) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hrhs_ne hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos L volume).le, ← measureReal_def,
    volume_real_preimage_scaled_cubeSlice T (sub_nonneg.mpr hR),
    ← Set.ncard_eq_toFinset_card S hSfin] at hreal
  exact (div_le_iff₀ (ZLattice.covolume_pos L volume)).mpr hreal

/-- Upper bound on the number of lattice points of `L ≤ EuclideanSpace ℝ (Fin d)` whose image
under a linear isometry `T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W` lies in the `ℓ_∞` box of
radius `R`. -/
theorem lattice_box_ncard_le {n d : ℕ} (hd : 0 < d)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Module.Basis (Fin d) ℤ L) {R : ℝ} (hR : 0 ≤ R) :
    (({u : EuclideanSpace ℝ (Fin d) |
        ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R} ∩ (L : Set _)).ncard : ℝ) ≤
      volume.real {w : W | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} *
        (R + (∑ i, ‖(e i : EuclideanSpace ℝ (Fin d))‖) / 2) ^ d /
        ZLattice.covolume L volume := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  set D2 : ℝ := (∑ i, ‖(e i : EuclideanSpace ℝ (Fin d))‖) / 2
  set c : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • ∑ i, (e i : EuclideanSpace ℝ (Fin d))
  set P : Set (EuclideanSpace ℝ (Fin d)) :=
    (-c) +ᵥ ZSpan.fundamentalDomain (e.ofZLatticeBasis ℝ L)
  have hP_norm : ∀ p ∈ P, ‖p‖ ≤ D2 := fun p hp ↦ by
    apply norm_le_of_mem_boxCenteredDomain e
    simpa [P, c, neg_smul] using hp
  set B_in : Set (EuclideanSpace ℝ (Fin d)) :=
    {u | ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R}
  set B_out : Set (EuclideanSpace ℝ (Fin d)) :=
    {u | ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R + D2}
  set S : Set (EuclideanSpace ℝ (Fin d)) := B_in ∩ (L : Set _)
  have hSfin : S.Finite :=
    (finite_closedBall_inter_lattice L (Real.sqrt (n : ℝ) * R)).subset fun u ⟨huB, huL⟩ ↦
      ⟨mem_closedBall_zero_iff.mpr (norm_le_sqrt_mul_of_box T hR huB), huL⟩
  let s := hSfin.toFinset
  have hfd : IsAddFundamentalDomain L P volume := by
    have h := (ZLattice.isAddFundamentalDomain e volume).vadd_of_comm (-c)
    simpa [P] using h
  have hsub : (⋃ y ∈ s, y +ᵥ P) ⊆ B_out := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, p, hpP, rfl⟩
    have hyB : y ∈ B_in := (hSfin.mem_toFinset.mp hy).1
    intro j
    have hcoord : (T (y +ᵥ p) : EuclideanSpace ℝ (Fin n)) j =
        (T y : EuclideanSpace ℝ (Fin n)) j + (T p : EuclideanSpace ℝ (Fin n)) j := by
      change (T (y + p) : EuclideanSpace ℝ (Fin n)) j = _
      rw [map_add]; rfl
    have hTp : |(T p : EuclideanSpace ℝ (Fin n)) j| ≤ D2 := by
      have hj : ‖(T p : EuclideanSpace ℝ (Fin n)) j‖ ≤ ‖(T p : EuclideanSpace ℝ (Fin n))‖ :=
        PiLp.norm_apply_le _ j
      rw [Real.norm_eq_abs] at hj
      exact hj.trans (by change ‖T p‖ ≤ D2; rw [T.norm_map]; exact hP_norm p hpP)
    rw [hcoord]
    exact (abs_add_le _ _).trans (add_le_add (hyB j) hTp)
  have hdisj : Set.PairwiseDisjoint (s : Set (EuclideanSpace ℝ (Fin d))) (fun y ↦ y +ᵥ P) := by
    intro y₁ hy₁ y₂ hy₂ hne
    have hy₁L : y₁ ∈ L := (hSfin.mem_toFinset.mp hy₁).2
    have hy₂L : y₂ ∈ L := (hSfin.mem_toFinset.mp hy₂).2
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, h2⟩
    have hu0 : (y₂ - y₁) + u₂ = u₁ := by
      have h2' : y₂ + u₂ = y₁ + u₁ := by simpa [vadd_eq_add] using h2
      calc (y₂ - y₁) + u₂ = (y₂ + u₂) - y₁ := by abel
        _ = (y₁ + u₁) - y₁ := by rw [h2']
        _ = u₁ := by abel
    have huniq := ZSpan.exist_unique_vadd_mem_fundamentalDomain (e.ofZLatticeBasis ℝ L) (u₂ + c)
    rcases hu₁ with ⟨w₁, hw₁, hw₁_eq⟩
    rcases hu₂ with ⟨w₂, hw₂, hw₂_eq⟩
    have hw2_eq : u₂ + c = w₂ := by
      have h' : -c + w₂ = u₂ := by simpa [vadd_eq_add] using hw₂_eq
      rw [← h']; abel
    have hdiff_mem : y₂ - y₁ ∈ Submodule.span ℤ (Set.range (e.ofZLatticeBasis ℝ L)) := by
      rw [Module.Basis.ofZLatticeBasis_span]; exact L.sub_mem hy₂L hy₁L
    have h1 : (⟨y₂ - y₁, hdiff_mem⟩ : Submodule.span ℤ (Set.range (e.ofZLatticeBasis ℝ L))) +ᵥ
        (u₂ + c) ∈ ZSpan.fundamentalDomain (e.ofZLatticeBasis ℝ L) := by
      have heq : (⟨y₂ - y₁, hdiff_mem⟩ : Submodule.span ℤ (Set.range (e.ofZLatticeBasis ℝ L))) +ᵥ
          (u₂ + c) = w₁ := by
        have h' : -c + w₁ = u₁ := by simpa [vadd_eq_add] using hw₁_eq
        change (y₂ - y₁) + (u₂ + c) = w₁
        rw [← add_assoc, hu0, ← h']; abel
      rwa [heq]
    have h0' : (0 : Submodule.span ℤ (Set.range (e.ofZLatticeBasis ℝ L))) +ᵥ
        (u₂ + c) ∈ ZSpan.fundamentalDomain (e.ofZLatticeBasis ℝ L) := by
      rw [zero_vadd, hw2_eq]; exact hw₂
    exact hne (sub_eq_zero.mp (congrArg Subtype.val (huniq.unique h1 h0'))).symm
  have hPmeas : MeasurableSet P :=
    (ZSpan.fundamentalDomain_measurableSet (e.ofZLatticeBasis ℝ L)).const_vadd _
  have hvolP : volume P = ENNReal.ofReal (ZLattice.covolume L volume) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hfd, measureReal_def,
      ENNReal.ofReal_toReal]
    exact ((ZSpan.fundamentalDomain_isBounded (e.ofZLatticeBasis ℝ L)).vadd _).measure_lt_top.ne
  have hvadd : ∀ y : EuclideanSpace ℝ (Fin d), volume (y +ᵥ P) = volume P := fun y ↦ by
    have heq : y +ᵥ P = (fun z ↦ -y + z) ⁻¹' P := by
      ext z; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, h⟩ ↦ by rwa [← h, neg_add_cancel_left],
        fun h ↦ ⟨-y + z, h, add_neg_cancel_left y z⟩⟩
    rw [heq]; exact measure_preimage_add volume (-y) P
  have hvol_le : (s.card : ENNReal) *
      ENNReal.ofReal (ZLattice.covolume L volume) ≤ volume B_out := by
    have hsum_eq : (s.card : ENNReal) * ENNReal.ofReal (ZLattice.covolume L volume) =
        ∑ y ∈ s, volume (y +ᵥ P) := by
      calc (s.card : ENNReal) * ENNReal.ofReal (ZLattice.covolume L volume)
          = ∑ _y ∈ s, volume P := by rw [Finset.sum_const, nsmul_eq_mul, hvolP]
        _ = ∑ y ∈ s, volume (y +ᵥ P) := Finset.sum_congr rfl fun y _ ↦ (hvadd y).symm
    rw [hsum_eq, ← measure_biUnion_finset hdisj fun y _ ↦ hPmeas.const_vadd y]
    exact measure_mono hsub
  have hRD2 : 0 ≤ R + D2 :=
    add_nonneg hR (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_two)
  have hBout_lt : volume B_out < ⊤ :=
    lt_of_le_of_lt (measure_mono fun u hu ↦
      mem_closedBall_zero_iff.mpr (norm_le_sqrt_mul_of_box T hRD2 hu)) measure_closedBall_lt_top
  have hreal := ENNReal.toReal_mono hBout_lt.ne hvol_le
  dsimp only [s] at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos L volume).le, ← measureReal_def,
    volume_real_preimage_scaled_cubeSlice T hRD2,
    ← Set.ncard_eq_toFinset_card S hSfin] at hreal
  exact (le_div_iff₀ (ZLattice.covolume_pos L volume)).mpr hreal

/-- Exact `t`-fold sumset decomposition inside an `ℓ_∞` box by Euclidean division of basis
coordinates. -/
theorem lattice_box_sumset_mem {n r : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (T : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] W)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) (e : Module.Basis (Fin r) ℤ L)
    {U : ℝ} {t : ℕ} (ht : 1 ≤ t) {x : EuclideanSpace ℝ (Fin r)} (hxL : x ∈ L)
    (hxbox : ∀ j, |(T x : EuclideanSpace ℝ (Fin n)) j| ≤
      (t : ℝ) * (U - ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖)) :
    ∃ f : Fin t → EuclideanSpace ℝ (Fin r),
      (∀ s, f s ∈ L ∧ ∀ j, |(T (f s) : EuclideanSpace ℝ (Fin n)) j| ≤ U) ∧ ∑ s, f s = x := by
  let c : Fin r → ℤ := fun i ↦ e.repr ⟨x, hxL⟩ i
  have htZ : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  let m : Fin t → Fin r → ℤ := fun s i ↦
    c i / (t : ℤ) + if (s : ℤ) < c i % (t : ℤ) then 1 else 0
  let f : Fin t → EuclideanSpace ℝ (Fin r) := fun s ↦
    ∑ i, m s i • (e i : EuclideanSpace ℝ (Fin r))
  have hx_eq : x = ∑ i, c i • (e i : EuclideanSpace ℝ (Fin r)) := by
    have h := congrArg Subtype.val (e.sum_repr ⟨x, hxL⟩).symm
    simpa only [Submodule.coe_sum, SetLike.val_smul, c] using h
  refine ⟨f, fun s ↦ ⟨Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (e i).property, fun j ↦ ?_⟩, ?_⟩
  · have hdiff : f s - ((t : ℝ)⁻¹ • x) =
        ∑ i, ((m s i : ℝ) - (c i : ℝ) / (t : ℝ)) • (e i : EuclideanSpace ℝ (Fin r)) := by
      conv_lhs => rw [hx_eq]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← sub_smul]
      congr 1; ring
    have hbound : ∀ i, |(m s i : ℝ) - (c i : ℝ) / (t : ℝ)| ≤ 1 := fun i ↦ by
      have hdiv := Int.mul_ediv_add_emod (c i) (t : ℤ)
      have hrem_nn : 0 ≤ c i % (t : ℤ) := Int.emod_nonneg _ htZ.ne'
      have hrem_lt : c i % (t : ℤ) < (t : ℤ) := Int.emod_lt_of_pos _ htZ
      have hdivR : (c i : ℝ) / (t : ℝ) =
          ((c i / (t : ℤ) : ℤ) : ℝ) + ((c i % (t : ℤ) : ℤ) : ℝ) / (t : ℝ) := by
        have hcast : (c i : ℝ) = (t : ℝ) * ((c i / (t : ℤ) : ℤ) : ℝ) +
            ((c i % (t : ℤ) : ℤ) : ℝ) := by exact_mod_cast hdiv.symm
        rw [hcast]; field_simp [htR.ne']
      have hrem0 : (0 : ℝ) ≤ ((c i % (t : ℤ) : ℤ) : ℝ) / (t : ℝ) :=
        div_nonneg (by exact_mod_cast hrem_nn) htR.le
      have hrem1 : ((c i % (t : ℤ) : ℤ) : ℝ) / (t : ℝ) ≤ 1 := by
        rw [div_le_one htR]; exact_mod_cast hrem_lt.le
      by_cases hlt : (s : ℤ) < c i % (t : ℤ)
      · have hm : (m s i : ℝ) = ((c i / (t : ℤ) : ℤ) : ℝ) + 1 := by simp [m, hlt]
        rw [hm, hdivR, abs_le]; exact ⟨by linarith, by linarith⟩
      · have hm : (m s i : ℝ) = ((c i / (t : ℤ) : ℤ) : ℝ) := by simp [m, hlt]
        rw [hm, hdivR, abs_le]; exact ⟨by linarith, by linarith⟩
    have hnorm_diff : ‖f s - (t : ℝ)⁻¹ • x‖ ≤ ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
      rw [hdiff]
      calc ‖∑ i, ((m s i : ℝ) - (c i : ℝ) / (t : ℝ)) • (e i : EuclideanSpace ℝ (Fin r))‖
          ≤ ∑ i, ‖((m s i : ℝ) - (c i : ℝ) / (t : ℝ)) • (e i : EuclideanSpace ℝ (Fin r))‖ :=
            norm_sum_le _ _
        _ = ∑ i, |(m s i : ℝ) - (c i : ℝ) / (t : ℝ)| * ‖(e i : EuclideanSpace ℝ (Fin r))‖ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i, 1 * ‖(e i : EuclideanSpace ℝ (Fin r))‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)
        _ = ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by simp
    have hcoord_diff : |(T (f s - (t : ℝ)⁻¹ • x) : EuclideanSpace ℝ (Fin n)) j| ≤
        ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
      have hj : ‖(T (f s - (t : ℝ)⁻¹ • x) : EuclideanSpace ℝ (Fin n)) j‖ ≤
          ‖(T (f s - (t : ℝ)⁻¹ • x) : EuclideanSpace ℝ (Fin n))‖ := PiLp.norm_apply_le _ j
      rw [Real.norm_eq_abs] at hj
      exact hj.trans (by change ‖T _‖ ≤ _; rw [T.norm_map]; exact hnorm_diff)
    have hscaled : |(T ((t : ℝ)⁻¹ • x) : EuclideanSpace ℝ (Fin n)) j| ≤
        U - ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
      have heq : (T ((t : ℝ)⁻¹ • x) : EuclideanSpace ℝ (Fin n)) j =
          (t : ℝ)⁻¹ * (T x : EuclideanSpace ℝ (Fin n)) j := by
        rw [map_smul]; rfl
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr htR), inv_mul_le_iff₀ htR]
      exact hxbox j
    have hsplit : (T (f s) : EuclideanSpace ℝ (Fin n)) j =
        (T ((t : ℝ)⁻¹ • x) : EuclideanSpace ℝ (Fin n)) j +
        (T (f s - (t : ℝ)⁻¹ • x) : EuclideanSpace ℝ (Fin n)) j := by
      have : f s = (t : ℝ)⁻¹ • x + (f s - (t : ℝ)⁻¹ • x) := by abel
      conv_lhs => rw [this, map_add]
      rfl
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [hx_eq]
    calc ∑ s : Fin t, f s
        = ∑ i : Fin r, (∑ s : Fin t, m s i) • (e i : EuclideanSpace ℝ (Fin r)) := by
          simp only [f]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_smul]
      _ = ∑ i : Fin r, c i • (e i : EuclideanSpace ℝ (Fin r)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hrem_nn : 0 ≤ c i % (t : ℤ) := Int.emod_nonneg _ htZ.ne'
          have hrem_lt : c i % (t : ℤ) < (t : ℤ) := Int.emod_lt_of_pos _ htZ
          set remN : ℕ := (c i % (t : ℤ)).toNat
          have hremN_eq : (remN : ℤ) = c i % (t : ℤ) := Int.toNat_of_nonneg hrem_nn
          have hremN_le : remN ≤ t := by omega
          have hcount : (∑ s : Fin t, if (s : ℤ) < c i % (t : ℤ) then (1 : ℤ) else 0) =
              c i % (t : ℤ) := by
            rw [← hremN_eq, Finset.sum_boole]
            have hcard : (Finset.univ.filter (fun s : Fin t ↦ (s : ℤ) < (remN : ℤ))).card =
                remN := by
              have hfilt : Finset.univ.filter (fun s : Fin t ↦ (s : ℤ) < (remN : ℤ)) =
                  Finset.univ.filter (fun s : Fin t ↦ (s : ℕ) < remN) := by ext s; simp
              rw [hfilt]
              have hbij : (Finset.univ.filter (fun s : Fin t ↦ (s : ℕ) < remN)).card =
                  (Finset.range remN).card := by
                refine Finset.card_bij (fun s _ ↦ (s : ℕ)) ?_ ?_ ?_
                · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
                · intro s₁ _ s₂ _ h; exact Fin.ext h
                · intro k hk
                  exact ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hremN_le⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
              rw [hbij, Finset.card_range]
            rw [hcard]
          simp only [m, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, hcount]
          exact Int.mul_ediv_add_emod (c i) (t : ℤ)

/-- Combined Minkowski counting and sumset inclusion bounds on `weightedBox h Λ U`. -/
theorem weightedBox_minkowski_bounds {n : ℕ} {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ j, δ ≤ h j) (Λ : Submodule ℤ (Fin n → ℤ)) (hr : 0 < Module.finrank ℤ Λ)
    {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcov : (Module.finrank ℤ Λ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ / unitBallVol (Module.finrank ℤ Λ)) *
        latCovolume h Λ / δ ^ (Module.finrank ℤ Λ - 1) ≤ ε * U) :
    let r := Module.finrank ℤ Λ
    ((1 - ε) ^ r * cubeSliceVol h Λ * U ^ r / latCovolume h Λ ≤
        ((weightedBox h Λ U).ncard : ℝ)) ∧
    (((weightedBox h Λ U).ncard : ℝ) ≤
        (1 + ε) ^ r * cubeSliceVol h Λ * U ^ r / latCovolume h Λ) ∧
    (∀ t : ℕ, 1 ≤ t →
      weightedBox h Λ ((1 - ε) * (t : ℝ) * U) ⊆ sumset t (weightedBox h Λ U)) ∧
    (∀ t : ℕ,
      ((sumset t (weightedBox h Λ U)).ncard : ℝ) ≤
        cubeSliceVol h Λ * ((t : ℝ) * U + ε * U / 2) ^ r / latCovolume h Λ) := by
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  set r := Module.finrank ℤ Λ
  let _ : DiscreteTopology (latRealize hhpos Λ) := discreteTopology_latRealize hhpos Λ
  let _ : IsZLattice ℝ (latRealize hhpos Λ) := isZLattice_latRealize hhpos Λ
  have hmin : ∀ y ∈ latRealize hhpos Λ, y ≠ 0 → δ ≤ ‖y‖ := by
    intro y hy hy0
    rw [← range_latRealizeMap hhpos Λ] at hy
    rcases hy with ⟨x, rfl⟩
    rw [norm_latRealizeMap]
    have hx0 : (x : Fin n → ℤ) ≠ 0 := fun h0 ↦ hy0 (by
      have : x = 0 := Subtype.ext h0; rw [this, map_zero])
    exact norm_weightedEmbed_ge_of_ne_zero hδ.le hh hx0
  obtain ⟨e, he⟩ := exists_short_basis_sum_norm_le hr (latRealize hhpos Λ) hδ hmin
  rw [covolume_latRealize_eq_latCovolume hhpos Λ] at he
  set D := ∑ i, ‖(e i : EuclideanSpace ℝ (Fin r))‖
  have hD_le : D ≤ ε * U := he.trans hcov
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hU_nn : 0 ≤ U := by
    by_cases hεz : ε = 0
    · subst hεz; rw [zero_mul] at hcov
      have hpos : 0 < (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * latCovolume h Λ /
          δ ^ (r - 1) := by
        have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have := unitBallVol_pos r; have := latCovolume_pos hhpos Λ; positivity
      linarith
    · have hεp : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
      nlinarith
  let T : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] latSpan h Λ := (latIso hhpos Λ).symm
  have hT_map : ∀ x : Λ, ((T (latRealizeMap hhpos Λ x) : latSpan h Λ) : EuclideanSpace ℝ (Fin n)) =
      weightedEmbed h x.val := fun x ↦ by
    dsimp only [T]
    rw [latRealizeMap_eq_latIso, LinearIsometryEquiv.symm_apply_apply]
  have hcard_eq : ∀ R : ℝ,
      (weightedBox h Λ R).ncard =
        ({u : EuclideanSpace ℝ (Fin r) | ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R} ∩
          (latRealize hhpos Λ : Set _)).ncard := fun R ↦ by
    refine Set.ncard_congr (fun x hx ↦ latRealizeMap hhpos Λ ⟨x, hx.1⟩) ?_ ?_ ?_
    · intro x hx
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [hT_map ⟨x, hx.1⟩]; exact hx.2 j
      · rw [← range_latRealizeMap hhpos Λ]; exact ⟨⟨x, hx.1⟩, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ hxy
      exact congrArg Subtype.val (latRealizeMap_injective hhpos Λ hxy)
    · rintro y ⟨hyB, hyL⟩
      rw [← range_latRealizeMap hhpos Λ] at hyL
      rcases hyL with ⟨x, rfl⟩
      refine ⟨x.val, ⟨x.property, fun j ↦ ?_⟩, rfl⟩
      rw [← hT_map x]; exact hyB j
  have hVpos : 0 < latCovolume h Λ := latCovolume_pos hhpos Λ
  have hCpos : 0 < cubeSliceVol h Λ := cubeSliceVol_pos hhpos Λ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hD2_le : D / 2 ≤ U := by nlinarith
    have hge := lattice_box_ncard_ge hr T (latRealize hhpos Λ) e hD2_le
    rw [covolume_latRealize_eq_latCovolume hhpos Λ, ← hcard_eq U] at hge
    refine le_trans ?_ hge
    have hEq : (1 - ε) ^ r * cubeSliceVol h Λ * U ^ r = cubeSliceVol h Λ * ((1 - ε) * U) ^ r := by
      rw [mul_pow]; ring
    rw [hEq]
    change cubeSliceVol h Λ * ((1 - ε) * U) ^ r / latCovolume h Λ ≤
      cubeSliceVol h Λ * (U - D / 2) ^ r / latCovolume h Λ
    gcongr; nlinarith
  · have hle := lattice_box_ncard_le hr T (latRealize hhpos Λ) e hU_nn
    rw [covolume_latRealize_eq_latCovolume hhpos Λ, ← hcard_eq U] at hle
    refine hle.trans ?_
    have hEq : (1 + ε) ^ r * cubeSliceVol h Λ * U ^ r = cubeSliceVol h Λ * ((1 + ε) * U) ^ r := by
      rw [mul_pow]; ring
    rw [hEq]
    change cubeSliceVol h Λ * (U + D / 2) ^ r / latCovolume h Λ ≤
      cubeSliceVol h Λ * ((1 + ε) * U) ^ r / latCovolume h Λ
    gcongr; nlinarith
  · intro t ht x hx
    rw [mem_sumset]
    have hxbox : ∀ j, |(T (latRealizeMap hhpos Λ ⟨x, hx.1⟩) : EuclideanSpace ℝ (Fin n)) j| ≤
        (t : ℝ) * (U - D) := fun j ↦ by
      rw [hT_map ⟨x, hx.1⟩]
      calc |(weightedEmbed h x) j| ≤ (1 - ε) * (t : ℝ) * U := hx.2 j
        _ = (t : ℝ) * (U - ε * U) := by ring
        _ ≤ (t : ℝ) * (U - D) := by gcongr
    have hyL : latRealizeMap hhpos Λ ⟨x, hx.1⟩ ∈ latRealize hhpos Λ := by
      rw [← range_latRealizeMap hhpos Λ]; exact ⟨⟨x, hx.1⟩, rfl⟩
    obtain ⟨f, hf, hsum⟩ := lattice_box_sumset_mem T (latRealize hhpos Λ) e ht hyL hxbox
    have hpre : ∀ s, ∃ y : Λ, latRealizeMap hhpos Λ y = f s := fun s ↦ by
      have hm := (hf s).1; rw [← range_latRealizeMap hhpos Λ] at hm; exact hm
    choose g hg using hpre
    refine ⟨fun s ↦ (g s : Fin n → ℤ), fun s ↦ ⟨(g s).property, fun j ↦ ?_⟩, ?_⟩
    · rw [← hT_map (g s), hg s]; exact (hf s).2 j
    · have hsum_sub : ∑ s, g s = ⟨x, hx.1⟩ := by
        apply latRealizeMap_injective hhpos Λ
        rw [map_sum]; exact (Finset.sum_congr rfl fun s _ ↦ hg s).trans hsum
      simpa only [Submodule.coe_sum] using congrArg Subtype.val hsum_sub
  · intro t
    have hsub := sumset_weightedBox_subset h Λ U t
    have hmono : ((sumset t (weightedBox h Λ U)).ncard : ℝ) ≤
        ((weightedBox h Λ ((t : ℝ) * U)).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub (finite_weightedBox hhpos Λ _)
    have hle := lattice_box_ncard_le hr T (latRealize hhpos Λ) e
      (mul_nonneg (Nat.cast_nonneg t) hU_nn)
    rw [covolume_latRealize_eq_latCovolume hhpos Λ, ← hcard_eq ((t : ℝ) * U)] at hle
    refine hmono.trans (hle.trans ?_)
    change cubeSliceVol h Λ * ((t : ℝ) * U + D / 2) ^ r / latCovolume h Λ ≤ _
    gcongr

end LatticeBoxCounting

end NumberField.YuPadic
