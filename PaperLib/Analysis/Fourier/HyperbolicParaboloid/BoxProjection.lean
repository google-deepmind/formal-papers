/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.DimensionFreeRiesz.Directional
public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Projection

import PaperLib.Analysis.Fourier.DimensionFreeRiesz.Slicing

/-!
# Coordinate-Strip Frequency Projections, Bounded-Overlap Re-Tiling, and Grid Monotonicity

Sharp `L^p` (`1 < p < ∞`) Fourier multiplier bounds (proved under standard Lean axioms) for
coordinate half-spaces, slabs, and partial coordinate strips in `EuclideanSpace ℝ (Fin d)`,
together with general bounded-overlap `ℓ^p(L^p)` frequency re-tiling and coarser-to-finer
monotonicity across hyperbolic paraboloid grid partitions `hpGridCollection`:

* `MeasureTheory.hpHalfSpacePos`, `MeasureTheory.hpCoordSlab`, `MeasureTheory.hpCoordStrip`:
  closed coordinate half-spaces `{ξ | a ≤ ξ i}`, coordinate slabs `{ξ | ξ i ∈ [a, b]}`, and
  partial coordinate strips `{ξ | ∀ i ∈ I, ξ i ∈ [a i, b i]}`, connected to `hpGridBox` and
  horizontal cylinders via `hpGridBox_eq_hpCoordStrip` and `hpGridBox_cyl_eq_hpCoordStrip`.
* `MeasureTheory.freqProj_hpHalfSpacePos_zero`,
  `MeasureTheory.exists_eLpNorm_freqProj_hpHalfSpacePos_le`,
  `MeasureTheory.freqProj_hpCoordSlab_of_le`,
  `MeasureTheory.exists_eLpNorm_freqProj_hpCoordSlab_le`,
  `MeasureTheory.exists_eLpNorm_freqProj_hpCoordStrip_le`: representation of coordinate half-space
  frequency projections via `TauCeti.dirHilbertTransform`, translation invariance via
  `freqAffinePullback`, slab differencing, and uniform `L^p` boundedness (`1 < p < ∞`) of
  `freqProj (hpCoordStrip I a b)` independent of `I`, `a`, and `b`.
* `MeasureTheory.eLpNorm_sum_hpCoordStrip_retile_ennreal_le`,
  `MeasureTheory.eLpNorm_sum_hpCoordStrip_retile_le`,
  `MeasureTheory.eLpNorm_sum_attach_hpCoordStrip_retile_le`: `ℓ^p(L^p)` re-tiling inequality
  comparing coordinate-strip projections `S u` (`(S u ∩ E) =ₐₑ (B u ∩ E)`) against any bounded-
  multiplicity a.e.-disjoint refinement `V v`.
* `MeasureTheory.eLpNorm_hpGridCollection_mono_le`: coarser-to-finer `ℓ^p(L^p)` monotonicity
  between `hpGridCollection v α R` and `hpGridCollection v β R` (`α ≤ β`, `1 ≤ R`, `1 < p`) with
  explicit geometric loss `(∏ i, R ^ (β i - α i)) ^ (1 - 1 / p)` and constant depending only on
  `m` and `p`.

## Main declarations

* `MeasureTheory.hpHalfSpacePos`, `MeasureTheory.hpCoordSlab`, `MeasureTheory.hpCoordStrip`,
  `MeasureTheory.hpGridBox_eq_hpCoordStrip`, `MeasureTheory.hpGridBox_cyl_eq_hpCoordStrip`.
* `MeasureTheory.freqProj_hpHalfSpacePos_zero`,
  `MeasureTheory.exists_eLpNorm_freqProj_hpHalfSpacePos_le`,
  `MeasureTheory.freqProj_hpCoordSlab_of_le`,
  `MeasureTheory.exists_eLpNorm_freqProj_hpCoordSlab_le`,
  `MeasureTheory.exists_eLpNorm_freqProj_hpCoordStrip_le`.
* `MeasureTheory.eLpNorm_sum_hpCoordStrip_retile_ennreal_le`,
  `MeasureTheory.eLpNorm_sum_hpCoordStrip_retile_le`,
  `MeasureTheory.eLpNorm_sum_attach_hpCoordStrip_retile_le`.
* `MeasureTheory.eLpNorm_hpGridCollection_mono_le`.
* `MeasureTheory.freqProj_hpCoordStrip_unitLocBump_witness`,
  `MeasureTheory.hpGridCollection_mono_saddle_witness`.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace SchwartzMap

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Coordinate half-spaces, slabs, and partial coordinate strips -/

section CoordinateStrips

/-- Closed positive coordinate half-space `{ξ | a ≤ ξ i}` in `EuclideanSpace ℝ (Fin d)`. -/
def hpHalfSpacePos {d : ℕ} (i : Fin d) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | a ≤ ξ i}

theorem hpHalfSpacePos_def {d : ℕ} (i : Fin d) (a : ℝ) :
    hpHalfSpacePos i a = {ξ : EuclideanSpace ℝ (Fin d) | a ≤ ξ i} := by
  unfold hpHalfSpacePos
  rfl

@[simp, grind =]
theorem mem_hpHalfSpacePos_iff {d : ℕ} {i : Fin d} {a : ℝ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ hpHalfSpacePos i a ↔ a ≤ ξ i := by
  rw [hpHalfSpacePos_def]
  rfl

/-- Every coordinate half-space `hpHalfSpacePos i a` is closed. -/
theorem isClosed_hpHalfSpacePos {d : ℕ} (i : Fin d) (a : ℝ) :
    IsClosed (hpHalfSpacePos i a) := by
  rw [hpHalfSpacePos_def]
  exact isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- Every coordinate half-space `hpHalfSpacePos i a` is Borel measurable. -/
theorem measurableSet_hpHalfSpacePos {d : ℕ} (i : Fin d) (a : ℝ) :
    MeasurableSet (hpHalfSpacePos i a) :=
  (isClosed_hpHalfSpacePos i a).measurableSet

/-- Positive coordinate half-spaces `hpHalfSpacePos i a` are antitone in the threshold `a`. -/
theorem hpHalfSpacePos_antitone {d : ℕ} (i : Fin d) {a b : ℝ} (hab : a ≤ b) :
    hpHalfSpacePos i b ⊆ hpHalfSpacePos i a :=
  fun _ hξ ↦ hab.trans (mem_hpHalfSpacePos_iff.mp hξ)

/-- Closed single-coordinate slab `{ξ | ξ i ∈ [a, b]}` in `EuclideanSpace ℝ (Fin d)`. -/
def hpCoordSlab {d : ℕ} (i : Fin d) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ξ i ∈ Set.Icc a b}

theorem hpCoordSlab_def {d : ℕ} (i : Fin d) (a b : ℝ) :
    hpCoordSlab i a b = {ξ : EuclideanSpace ℝ (Fin d) | ξ i ∈ Set.Icc a b} := by
  unfold hpCoordSlab
  rfl

@[simp, grind =]
theorem mem_hpCoordSlab_iff {d : ℕ} {i : Fin d} {a b : ℝ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ hpCoordSlab i a b ↔ ξ i ∈ Set.Icc a b := by
  rw [hpCoordSlab_def]
  rfl

/-- Every coordinate slab `hpCoordSlab i a b` is closed. -/
theorem isClosed_hpCoordSlab {d : ℕ} (i : Fin d) (a b : ℝ) :
    IsClosed (hpCoordSlab i a b) := by
  rw [hpCoordSlab_def]
  exact isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- Every coordinate slab `hpCoordSlab i a b` is Borel measurable. -/
theorem measurableSet_hpCoordSlab {d : ℕ} (i : Fin d) (a b : ℝ) :
    MeasurableSet (hpCoordSlab i a b) :=
  (isClosed_hpCoordSlab i a b).measurableSet

/-- When `b < a`, the coordinate slab `hpCoordSlab i a b` is empty. -/
theorem hpCoordSlab_eq_empty_of_lt {d : ℕ} (i : Fin d) {a b : ℝ} (hba : b < a) :
    hpCoordSlab i a b = ∅ := by
  ext ξ
  simp [Set.Icc_eq_empty (not_le.mpr hba)]

/-- Partial coordinate strip `{ξ | ∀ i ∈ I, ξ i ∈ [a i, b i]}` in `EuclideanSpace ℝ (Fin d)`
constraining only coordinates in `I : Finset (Fin d)`. -/
def hpCoordStrip {d : ℕ} (I : Finset (Fin d)) (a b : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i ∈ I, ξ i ∈ Set.Icc (a i) (b i)}

theorem hpCoordStrip_def {d : ℕ} (I : Finset (Fin d)) (a b : Fin d → ℝ) :
    hpCoordStrip I a b =
      {ξ : EuclideanSpace ℝ (Fin d) | ∀ i ∈ I, ξ i ∈ Set.Icc (a i) (b i)} := by
  unfold hpCoordStrip
  rfl

@[simp, grind =]
theorem mem_hpCoordStrip_iff {d : ℕ} {I : Finset (Fin d)} {a b : Fin d → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ hpCoordStrip I a b ↔ ∀ i ∈ I, ξ i ∈ Set.Icc (a i) (b i) := by
  rw [hpCoordStrip_def]
  rfl

/-- Every partial coordinate strip `hpCoordStrip I a b` is closed. -/
theorem isClosed_hpCoordStrip {d : ℕ} (I : Finset (Fin d)) (a b : Fin d → ℝ) :
    IsClosed (hpCoordStrip I a b) := by
  have heq : hpCoordStrip I a b = ⋂ i ∈ I, hpCoordSlab i (a i) (b i) := by
    ext ξ
    simp
  rw [heq]
  exact isClosed_biInter fun i _ ↦ isClosed_hpCoordSlab i (a i) (b i)

/-- Every partial coordinate strip `hpCoordStrip I a b` is Borel measurable. -/
theorem measurableSet_hpCoordStrip {d : ℕ} (I : Finset (Fin d)) (a b : Fin d → ℝ) :
    MeasurableSet (hpCoordStrip I a b) :=
  (isClosed_hpCoordStrip I a b).measurableSet

/-- Constraining no coordinates yields the full space `Set.univ`. -/
@[simp]
theorem hpCoordStrip_empty {d : ℕ} (a b : Fin d → ℝ) :
    hpCoordStrip ∅ a b = Set.univ := by
  ext ξ
  simp

/-- Constraining a singleton `{i}` yields `hpCoordSlab i (a i) (b i)`. -/
@[simp]
theorem hpCoordStrip_singleton {d : ℕ} (i : Fin d) (a b : Fin d → ℝ) :
    hpCoordStrip {i} a b = hpCoordSlab i (a i) (b i) := by
  ext ξ
  simp

/-- Inserting a coordinate index intersects `hpCoordStrip I a b` with the corresponding slab. -/
theorem hpCoordStrip_insert {d : ℕ} (i : Fin d) (I : Finset (Fin d)) (a b : Fin d → ℝ) :
    hpCoordStrip (insert i I) a b = hpCoordSlab i (a i) (b i) ∩ hpCoordStrip I a b := by
  ext ξ
  simp

/-- Every anisotropic grid box `hpGridBox α R c` in `EuclideanSpace ℝ (Fin m)` is a full
coordinate strip `hpCoordStrip Finset.univ`. -/
theorem hpGridBox_eq_hpCoordStrip {m : ℕ} (α : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    hpGridBox α R c =
      hpCoordStrip Finset.univ (fun i ↦ (c i : ℝ) * R ^ (-α i))
        (fun i ↦ ((c i : ℝ) + 1) * R ^ (-α i)) := by
  ext ξ'
  simp

/-- Every horizontal cylinder `{ξ | hpHorizProj ξ ∈ hpGridBox α R c}` in
`EuclideanSpace ℝ (Fin (m + 1))` is a partial coordinate strip over the first `m` coordinates. -/
theorem hpGridBox_cyl_eq_hpCoordStrip {m : ℕ} (α : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    {ξ : EuclideanSpace ℝ (Fin (m + 1)) | hpHorizProj ξ ∈ hpGridBox α R c} =
      hpCoordStrip (Finset.univ.map Fin.castSuccEmb)
        (Fin.snoc (fun i ↦ (c i : ℝ) * R ^ (-α i)) 0)
        (Fin.snoc (fun i ↦ ((c i : ℝ) + 1) * R ^ (-α i)) 0) := by
  ext ξ
  simp [Fin.snoc_castSucc]

end CoordinateStrips

/-! ### Uniform `L^p` boundedness (`1 < p < ∞`) via directional Hilbert transforms -/

section StripLpBounds

private theorem lp_fourier_injective {d : ℕ} :
    Function.Injective (fun f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
  (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).injective

private theorem volume_coord_eq_const_zero {d : ℕ} (j : Fin d) (a : ℝ) :
    volume {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} = 0 := by
  classical
  have hmeas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} =
      Set.univ.pi fun i : Fin d ↦ if i = j then ({a} : Set ℝ) else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hxj i
      by_cases hi : i = j
      · subst hi
        simp [hxj]
      · simp [hi]
    · intro h
      simpa using h j
  rw [hpre, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp

private theorem inner_single_one_right {d : ℕ} (i : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ = ξ i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hne
    simp [EuclideanSpace.single, hne.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Sharp frequency projection onto the coordinate half-space `{ξ | 0 ≤ ξ i}` equals
`(1 / 2) • (f + i • H_{e_i} f)` in `L²`, where `H_{e_i}` is `TauCeti.dirHilbertTransform` along
the `i`-th standard basis vector. -/
theorem freqProj_hpHalfSpacePos_zero {d : ℕ} (i : Fin d)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqProj (hpHalfSpacePos i 0) (measurableSet_hpHalfSpacePos i 0) f =
      (1 / 2 : ℂ) • (f + Complex.I •
        TauCeti.dirHilbertTransform ℂ (EuclideanSpace.single i (1 : ℝ)) f) := by
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let Φ := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  refine lp_fourier_injective ?_
  dsimp only
  have hrhs_four :
      (𝓕 ((1 / 2 : ℂ) • (f + Complex.I • TauCeti.dirHilbertTransform ℂ e_i f)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      (1 / 2 : ℂ) • ((𝓕 f : Lp ℂ 2 volume) +
        Complex.I • (TauCeti.dirHilbertSymbolLp e_i • (𝓕 f : Lp ℂ 2 volume))) := by
    change Φ ((1 / 2 : ℂ) • (f + Complex.I • TauCeti.dirHilbertTransform ℂ e_i f)) = _
    rw [map_smul, map_add, map_smul]
    change (1 / 2 : ℂ) • ((𝓕 f : Lp ℂ 2 volume) +
        Complex.I • (𝓕 (TauCeti.dirHilbertTransform ℂ e_i f) : Lp ℂ 2 volume)) = _
    rw [TauCeti.fourier_dirHilbertTransform]
  rw [hrhs_four]
  refine Lp.ext ?_
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 f
  let m_i : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    TauCeti.dirHilbertSymbolLp e_i • g
  have hnull : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ξ i ≠ 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_coord_eq_const_zero i 0)] with ξ hξ
    exact hξ
  filter_upwards [fourier_freqProj_ae (hpHalfSpacePos i 0) (measurableSet_hpHalfSpacePos i 0) f,
    Lp.coeFn_smul (1 / 2 : ℂ) (g + Complex.I • m_i),
    Lp.coeFn_add g (Complex.I • m_i),
    Lp.coeFn_smul Complex.I m_i,
    Lp.coeFn_lpSMul (r := 2) (TauCeti.dirHilbertSymbolLp e_i) g,
    TauCeti.coeFn_dirHilbertSymbolLp e_i,
    hnull] with ξ hlhs hsm12 hadd hsmI hmul hsym hne
  change ⇑(𝓕 (freqProj (hpHalfSpacePos i 0) (measurableSet_hpHalfSpacePos i 0) f) :
      Lp ℂ 2 volume) ξ =
    ⇑((1 / 2 : ℂ) • (g + Complex.I • m_i)) ξ
  rw [hlhs, hsm12, Pi.smul_apply, hadd, Pi.add_apply, hsmI, Pi.smul_apply, hmul, Pi.smul_apply',
    hsym, TauCeti.dirHilbertSymbol_def, inner_single_one_right i ξ]
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hnot : ξ ∉ hpHalfSpacePos i 0 := by
      simp [not_le.mpr hneg]
    rw [Set.indicator_of_notMem hnot, Real.sign_of_neg hneg]
    push_cast
    have hI2 : Complex.I * (-Complex.I * -1 * ⇑g ξ) = -⇑g ξ := by
      calc Complex.I * (-Complex.I * -1 * ⇑g ξ)
          = (Complex.I * Complex.I) * ⇑g ξ := by ring
        _ = -⇑g ξ := by rw [Complex.I_mul_I]; ring
    rw [hI2]
    ring
  · have hmem : ξ ∈ hpHalfSpacePos i 0 := mem_hpHalfSpacePos_iff.mpr hpos.le
    rw [Set.indicator_of_mem hmem, Real.sign_of_pos hpos]
    push_cast
    have hI2 : Complex.I * (-Complex.I * 1 * ⇑g ξ) = ⇑g ξ := by
      calc Complex.I * (-Complex.I * 1 * ⇑g ξ)
          = -(Complex.I * Complex.I) * ⇑g ξ := by ring
        _ = ⇑g ξ := by rw [Complex.I_mul_I]; ring
    rw [hI2]
    ring

private theorem eLpNorm_freqAffinePullback_refl {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) {p : ℝ≥0∞}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    eLpNorm ⇑(freqAffinePullback (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) b f)
        p volume =
      eLpNorm ⇑f p volume := by
  rw [eLpNorm_freqAffinePullback]
  have hdet : ((ContinuousLinearEquiv.refl ℝ
      (EuclideanSpace ℝ (Fin d))).toLinearEquiv.toLinearMap).det = 1 :=
    LinearMap.det_id
  rw [hdet, abs_one, Real.one_rpow, ENNReal.ofReal_one, one_mul]

private theorem freqProj_hpHalfSpacePos_eq_pullback {d : ℕ} (i : Fin d) (a : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let A := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
    let b := EuclideanSpace.single i (-a)
    freqProj (hpHalfSpacePos i a) (measurableSet_hpHalfSpacePos i a) f =
      freqAffinePullback A b
        (freqProj (hpHalfSpacePos i 0) (measurableSet_hpHalfSpacePos i 0)
          (freqAffinePullback A (-b) f)) := by
  intro A b
  have hpre : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ A ξ + b) ⁻¹' hpHalfSpacePos i 0 =
      hpHalfSpacePos i a := by
    ext ξ
    simp [A, b, EuclideanSpace.single]
  have hcongr : freqProj (hpHalfSpacePos i a) (measurableSet_hpHalfSpacePos i a) =
      freqProj ((fun ξ ↦ A ξ + b) ⁻¹' hpHalfSpacePos i 0)
        ((measurableSet_hpHalfSpacePos i 0).preimage
          (A.continuous.add continuous_const).measurable) :=
    freqProj_congr_ae _ _ (by rw [hpre]; simp)
  have hinv : freqAffinePullback A b (freqAffinePullback A (-b) f) = f := by
    simpa [A] using freqAffinePullback_symm A (-b) f
  calc freqProj (hpHalfSpacePos i a) (measurableSet_hpHalfSpacePos i a) f
      = freqProj ((fun ξ ↦ A ξ + b) ⁻¹' hpHalfSpacePos i 0)
          ((measurableSet_hpHalfSpacePos i 0).preimage
            (A.continuous.add continuous_const).measurable)
          (freqAffinePullback A b (freqAffinePullback A (-b) f)) := by
          rw [hcongr, hinv]
    _ = freqAffinePullback A b
          (freqProj (hpHalfSpacePos i 0) (measurableSet_hpHalfSpacePos i 0)
            (freqAffinePullback A (-b) f)) :=
          freqProj_freqAffinePullback A b (measurableSet_hpHalfSpacePos i 0)
            (freqAffinePullback A (-b) f)

/-- Dimension-free and threshold-free `L^p` (`1 < p < ∞`) boundedness of coordinate half-space
frequency projections `freqProj (hpHalfSpacePos i a)`. -/
theorem exists_eLpNorm_freqProj_hpHalfSpacePos_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {d : ℕ} (i : Fin d) (a : ℝ)
        (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        eLpNorm (freqProj (hpHalfSpacePos i a) (measurableSet_hpHalfSpacePos i a) f) p volume ≤
          (C : ℝ≥0∞) * eLpNorm f p volume := by
  obtain ⟨h_p, hhp_pos, hhp⟩ := TauCeti.exists_dimFree_eLpNorm_dirHilbertTransform_le hp1 hp_top
  refine ⟨1 + h_p, by positivity, fun {d} i a f ↦ ?_⟩
  have hzero : ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (freqProj (hpHalfSpacePos i 0) (measurableSet_hpHalfSpacePos i 0) g) p volume ≤
        ((1 + h_p : ℝ≥0) : ℝ≥0∞) * eLpNorm g p volume := by
    intro g
    let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let h := TauCeti.dirHilbertTransform ℂ e_i g
    rw [freqProj_hpHalfSpacePos_zero i g]
    have hcoe_sm12 := Lp.coeFn_smul (1 / 2 : ℂ) (g + Complex.I • h)
    have hcoe_add := Lp.coeFn_add g (Complex.I • h)
    have hcoe_smI := Lp.coeFn_smul Complex.I h
    rw [eLpNorm_congr_ae hcoe_sm12, eLpNorm_const_smul]
    have h12_le : ‖(1 / 2 : ℂ)‖ₑ ≤ 1 := by
      have hnorm : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
      rw [eNorm_eq_nnNorm]
      exact ENNReal.coe_le_one_iff.mpr hnorm
    have hsum_le : eLpNorm ⇑(g + Complex.I • h) p volume ≤
        eLpNorm ⇑g p volume + eLpNorm ⇑h p volume := by
      rw [eLpNorm_congr_ae hcoe_add]
      refine (eLpNorm_add_le hp1.le).trans ?_
      rw [eLpNorm_congr_ae hcoe_smI, eLpNorm_const_smul]
      simp [eNorm_eq_nnNorm]
    calc ‖(1 / 2 : ℂ)‖ₑ * eLpNorm ⇑(g + Complex.I • h) p volume
        ≤ 1 * (eLpNorm ⇑g p volume + eLpNorm ⇑h p volume) :=
          mul_le_mul h12_le hsum_le zero_le zero_le
      _ = eLpNorm ⇑g p volume + eLpNorm ⇑h p volume := one_mul _
      _ ≤ 1 * eLpNorm ⇑g p volume + (h_p : ℝ≥0∞) * eLpNorm ⇑g p volume := by
          rw [one_mul]
          exact add_le_add le_rfl (hhp e_i g)
      _ = ((1 + h_p : ℝ≥0) : ℝ≥0∞) * eLpNorm ⇑g p volume := by
          rw [← add_mul, ENNReal.coe_add, ENNReal.coe_one]
  let A := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
  let b := EuclideanSpace.single i (-a)
  rw [freqProj_hpHalfSpacePos_eq_pullback i a f, eLpNorm_freqAffinePullback_refl]
  exact (hzero (freqAffinePullback A (-b) f)).trans_eq
    (by rw [eLpNorm_freqAffinePullback_refl])

/-- For `a ≤ b`, the sharp frequency projection onto `hpCoordSlab i a b` equals the difference of
the half-space projections at `a` and `b`. -/
theorem freqProj_hpCoordSlab_of_le {d : ℕ} (i : Fin d) {a b : ℝ} (hab : a ≤ b) :
    freqProj (hpCoordSlab i a b) (measurableSet_hpCoordSlab i a b) =
      freqProj (hpHalfSpacePos i a) (measurableSet_hpHalfSpacePos i a) -
        freqProj (hpHalfSpacePos i b) (measurableSet_hpHalfSpacePos i b) := by
  have hsub : hpHalfSpacePos i b ⊆ hpHalfSpacePos i a := hpHalfSpacePos_antitone i hab
  have hsd : symmDiff (hpCoordSlab i a b) (hpHalfSpacePos i a \ hpHalfSpacePos i b) ⊆
      {ξ : EuclideanSpace ℝ (Fin d) | ξ i = b} := by
    rintro ξ (⟨⟨ha, hb⟩, hnot⟩ | ⟨⟨ha, hnotb⟩, hnot⟩)
    · simp only [Set.mem_sdiff, mem_hpHalfSpacePos_iff, not_and, not_le] at hnot
      exact le_antisymm hb (not_lt.mp fun hlt ↦ absurd hlt (not_lt.mpr (le_of_not_gt (hnot ha))))
    · exact absurd ⟨ha, (not_le.mp hnotb).le⟩ hnot
  have hnull : volume (symmDiff (hpCoordSlab i a b)
      (hpHalfSpacePos i a \ hpHalfSpacePos i b)) = 0 :=
    measure_mono_null hsd (volume_coord_eq_const_zero i b)
  rw [freqProj_congr_ae (measurableSet_hpCoordSlab i a b)
    ((measurableSet_hpHalfSpacePos i a).diff (measurableSet_hpHalfSpacePos i b)) hnull]
  exact freqProj_sub_of_subset (measurableSet_hpHalfSpacePos i b)
    (measurableSet_hpHalfSpacePos i a) hsub

/-- Dimension-free and endpoint-free `L^p` (`1 < p < ∞`) boundedness of single-coordinate slab
frequency projections `freqProj (hpCoordSlab i a b)`. -/
theorem exists_eLpNorm_freqProj_hpCoordSlab_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, 1 ≤ C ∧
      ∀ {d : ℕ} (i : Fin d) (a b : ℝ)
        (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        eLpNorm (freqProj (hpCoordSlab i a b) (measurableSet_hpCoordSlab i a b) f) p volume ≤
          (C : ℝ≥0∞) * eLpNorm f p volume := by
  obtain ⟨C₀, _, hC₀⟩ := exists_eLpNorm_freqProj_hpHalfSpacePos_le hp1 hp_top
  refine ⟨max (2 * C₀) 1, le_max_right _ 1, fun {d} i a b f ↦ ?_⟩
  rcases le_or_gt a b with hab | hba
  · rw [freqProj_hpCoordSlab_of_le i hab, sub_apply,
      eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
    calc eLpNorm (⇑(freqProj (hpHalfSpacePos i a) (measurableSet_hpHalfSpacePos i a) f) -
            ⇑(freqProj (hpHalfSpacePos i b) (measurableSet_hpHalfSpacePos i b) f)) p volume
        ≤ eLpNorm ⇑(freqProj (hpHalfSpacePos i a) (measurableSet_hpHalfSpacePos i a) f) p volume +
            eLpNorm ⇑(freqProj (hpHalfSpacePos i b) (measurableSet_hpHalfSpacePos i b) f)
              p volume :=
          eLpNorm_sub_le hp1.le
      _ ≤ (C₀ : ℝ≥0∞) * eLpNorm ⇑f p volume + (C₀ : ℝ≥0∞) * eLpNorm ⇑f p volume :=
          add_le_add (hC₀ i a f) (hC₀ i b f)
      _ = ((2 * C₀ : ℝ≥0) : ℝ≥0∞) * eLpNorm ⇑f p volume := by
          rw [← add_mul, ← ENNReal.coe_add, two_mul]
      _ ≤ ((max (2 * C₀) 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm ⇑f p volume :=
          mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ 1)) _
  · have hemp := hpCoordSlab_eq_empty_of_lt i hba
    have hzero : freqProj (hpCoordSlab i a b) (measurableSet_hpCoordSlab i a b) f = 0 := by
      rw [freqProj_congr_ae (measurableSet_hpCoordSlab i a b) MeasurableSet.empty
        (by rw [hemp]; simp), freqProj_empty, zero_apply]
    rw [hzero, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume)]
    simp

/-- Uniform `L^p` (`1 < p < ∞`) boundedness of partial coordinate-strip frequency projections
`freqProj (hpCoordStrip I a b)` in dimension `d`, with constant depending only on `d` and `p`
(independent of `I`, `a`, `b`, and `f`). -/
theorem exists_eLpNorm_freqProj_hpCoordStrip_le {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (I : Finset (Fin d)) (a b : Fin d → ℝ)
        (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        eLpNorm (freqProj (hpCoordStrip I a b) (measurableSet_hpCoordStrip I a b) f) p volume ≤
          (C : ℝ≥0∞) * eLpNorm f p volume := by
  obtain ⟨C₁, hC₁_ge, hC₁⟩ := exists_eLpNorm_freqProj_hpCoordSlab_le hp1 hp_top
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge
  refine ⟨C₁ ^ d, pow_pos hC₁_pos d, fun I a b f ↦ ?_⟩
  have hind : ∀ (J : Finset (Fin d)) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (freqProj (hpCoordStrip J a b) (measurableSet_hpCoordStrip J a b) g) p volume ≤
        ((C₁ ^ J.card : ℝ≥0) : ℝ≥0∞) * eLpNorm g p volume := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro g
      have huniv : freqProj (hpCoordStrip ∅ a b) (measurableSet_hpCoordStrip ∅ a b) g = g := by
        rw [freqProj_congr_ae (measurableSet_hpCoordStrip ∅ a b) MeasurableSet.univ
          (by rw [hpCoordStrip_empty]; simp), freqProj_univ, ContinuousLinearMap.id_apply]
      rw [huniv]
      simp
    | insert i J hi ih =>
      intro g
      have hins : freqProj (hpCoordStrip (insert i J) a b)
          (measurableSet_hpCoordStrip (insert i J) a b) g =
          freqProj (hpCoordSlab i (a i) (b i)) (measurableSet_hpCoordSlab i (a i) (b i))
            (freqProj (hpCoordStrip J a b) (measurableSet_hpCoordStrip J a b) g) := by
        rw [freqProj_freqProj_eq_inter]
        exact congrFun (congrArg DFunLike.coe
          (freqProj_congr_ae _ _ (by rw [hpCoordStrip_insert]; simp))) g
      rw [hins, Finset.card_insert_of_notMem hi, pow_succ']
      calc eLpNorm (freqProj (hpCoordSlab i (a i) (b i))
              (measurableSet_hpCoordSlab i (a i) (b i))
              (freqProj (hpCoordStrip J a b) (measurableSet_hpCoordStrip J a b) g)) p volume
          ≤ (C₁ : ℝ≥0∞) * eLpNorm (freqProj (hpCoordStrip J a b)
              (measurableSet_hpCoordStrip J a b) g) p volume :=
            hC₁ i (a i) (b i) _
        _ ≤ (C₁ : ℝ≥0∞) * (((C₁ ^ J.card : ℝ≥0) : ℝ≥0∞) * eLpNorm g p volume) :=
            mul_le_mul_right (ih g) _
        _ = ((C₁ * C₁ ^ J.card : ℝ≥0) : ℝ≥0∞) * eLpNorm g p volume := by
            rw [← mul_assoc, ENNReal.coe_mul]
  have hcard : I.card ≤ d := (Finset.card_le_univ I).trans_eq (Fintype.card_fin d)
  have hpow : C₁ ^ I.card ≤ C₁ ^ d := pow_le_pow_right₀ hC₁_ge hcard
  exact (hind I f).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hpow) _)

end StripLpBounds

/-! ### Bounded-overlap coordinate-strip re-tiling in `L^p` -/

section StripRetiling

private theorem freqProj_eq_freqProj_hpCoordStrip_sum {d : ℕ} {κ : Type*}
    {E S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (I : Finset (Fin d)) (a b : Fin d → ℝ)
    (hSB : volume (symmDiff (S ∩ E) (hpCoordStrip I a b ∩ E)) = 0)
    (t : Finset κ) {V : κ → Set (EuclideanSpace ℝ (Fin d))}
    (hV : ∀ v ∈ t, MeasurableSet (V v))
    (hdisj : ∀ v₁ ∈ t, ∀ v₂ ∈ t, v₁ ≠ v₂ → volume (V v₁ ∩ V v₂) = 0)
    (hcov : volume ((hpCoordStrip I a b ∩ E) \ ⋃ v ∈ t, V v) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport E f) :
    freqProj S hS f =
      freqProj (hpCoordStrip I a b) (measurableSet_hpCoordStrip I a b)
        (∑ v ∈ t.attach, freqProj (V v.val) (hV v.val v.property) f) := by
  classical
  rw [hasFourierSupport_iff] at hf
  let B := hpCoordStrip I a b
  let hB := measurableSet_hpCoordStrip I a b
  let g_sum : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ∑ v ∈ t.attach, freqProj (V v.val) (hV v.val v.property) f
  refine lp_fourier_injective ?_
  dsimp only
  have hmap_sum : (𝓕 g_sum : Lp ℂ 2 volume) =
      ∑ v ∈ t.attach, (𝓕 (freqProj (V v.val) (hV v.val v.property) f) : Lp ℂ 2 volume) :=
    map_sum (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) _ _
  refine Lp.ext ?_
  have hSB_ae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ξ ∉ symmDiff (S ∩ E) (B ∩ E) := compl_mem_ae_iff.mpr hSB
  have hcov_ae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ξ ∉ (B ∩ E) \ ⋃ v ∈ t, V v := compl_mem_ae_iff.mpr hcov
  have hdisj_ae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ v₁ ∈ t, ∀ v₂ ∈ t, v₁ ≠ v₂ → ξ ∉ V v₁ ∩ V v₂ := by
    refine (ae_ball_iff t.countable_toSet).mpr fun v₁ hv₁ ↦
      (ae_ball_iff t.countable_toSet).mpr fun v₂ hv₂ ↦ ?_
    by_cases hne : v₁ = v₂
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hne h
    · filter_upwards [compl_mem_ae_iff.mpr (hdisj v₁ hv₁ v₂ hv₂ hne)] with ξ hnot _
      exact hnot
  have hV_ae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ v ∈ t.attach,
        ⇑(𝓕 (freqProj (V v.val) (hV v.val v.property) f) : Lp ℂ 2 volume) ξ =
          (V v.val).indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ :=
    (ae_ball_iff t.attach.countable_toSet).mpr fun v _ ↦
      fourier_freqProj_ae (V v.val) (hV v.val v.property) f
  have hg_sum_ae : ⇑(𝓕 g_sum : Lp ℂ 2 volume) =ᵐ[volume]
      ⇑(∑ v ∈ t.attach, (𝓕 (freqProj (V v.val) (hV v.val v.property) f) : Lp ℂ 2 volume)) := by
    rw [hmap_sum]
  filter_upwards [hf, hSB_ae, hcov_ae, hdisj_ae, hV_ae,
    fourier_freqProj_ae S hS f,
    fourier_freqProj_ae B hB g_sum,
    hg_sum_ae,
    Lp.coeFn_fun_finsetSum t.attach
      (fun v ↦ (𝓕 (freqProj (V v.val) (hV v.val v.property) f) : Lp ℂ 2 volume))]
    with ξ hξE hξSB hξcov hξdisj hξV hlhs hrhs hg_eq hsum
  rw [hlhs, hrhs]
  by_cases hmemE : ξ ∈ E
  · have hSB_iff : ξ ∈ S ↔ ξ ∈ B := by
      constructor
      · intro hξS
        by_contra hnotB
        exact hξSB (Or.inl ⟨⟨hξS, hmemE⟩, fun hBE ↦ hnotB hBE.1⟩)
      · intro hξB
        by_contra hnotS
        exact hξSB (Or.inr ⟨⟨hξB, hmemE⟩, fun hSE ↦ hnotS hSE.1⟩)
    by_cases hξB : ξ ∈ B
    · have hξS : ξ ∈ S := hSB_iff.mpr hξB
      rw [Set.indicator_of_mem hξS, Set.indicator_of_mem hξB, hg_eq, hsum]
      have hcov_ex : ∃ v₀ ∈ t, ξ ∈ V v₀ := by
        by_contra hnot
        push Not at hnot
        exact hξcov ⟨⟨hξB, hmemE⟩, by simpa [Set.mem_iUnion] using hnot⟩
      rcases hcov_ex with ⟨v₀, hv₀, hξv₀⟩
      have hsum_ind : ∑ v ∈ t.attach,
            ⇑(𝓕 (freqProj (V v.val) (hV v.val v.property) f) : Lp ℂ 2 volume) ξ =
          ∑ v ∈ t.attach, (V v.val).indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ :=
        Finset.sum_congr rfl fun v hv ↦ hξV v hv
      rw [hsum_ind]
      have hsingle : ∑ v ∈ t.attach, (V v.val).indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ =
          (V v₀).indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ :=
        Finset.sum_eq_single (⟨v₀, hv₀⟩ : {v // v ∈ t})
          (fun v _ hne ↦ by
            have hvalne : v.val ≠ v₀ := fun heq ↦ hne (Subtype.ext heq)
            have hnotv : ξ ∉ V v.val := fun hξv ↦ hξdisj v.val v.property v₀ hv₀ hvalne ⟨hξv, hξv₀⟩
            exact Set.indicator_of_notMem hnotv _)
          (fun hnotmem ↦ absurd (Finset.mem_attach t ⟨v₀, hv₀⟩) hnotmem)
      rw [hsingle, Set.indicator_of_mem hξv₀]
    · have hnotS : ξ ∉ S := fun hξS ↦ hξB (hSB_iff.mp hξS)
      rw [Set.indicator_of_notMem hnotS, Set.indicator_of_notMem hξB]
  · have hf0 : ⇑(𝓕 f : Lp ℂ 2 volume) ξ = 0 := hξE hmemE
    have hlhs0 : S.indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ = 0 := by
      by_cases hξS : ξ ∈ S <;> simp [hξS, hf0]
    have hsum0 : ⇑(𝓕 g_sum : Lp ℂ 2 volume) ξ = 0 := by
      rw [hg_eq, hsum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [hξV v hv]
      by_cases hξv : ξ ∈ V v.val <;> simp [hξv, hf0]
    rw [hlhs0]
    by_cases hξB : ξ ∈ B <;> simp [hξB, hsum0]

/-- `ENNReal`-exponent bounded-overlap `ℓ^p(L^p)` re-tiling inequality (`1 < p < ∞`) for families
of measurable sets `S u` whose restriction to `E` coincides almost everywhere with partial
coordinate strips `hpCoordStrip (I u) (a u) (b u) ∩ E`. -/
theorem eLpNorm_sum_hpCoordStrip_retile_ennreal_le {d : ℕ} {ι κ : Type*} [DecidableEq κ]
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) {C : ℝ≥0}
    (hC : ∀ (I₀ : Finset (Fin d)) (a₀ b₀ : Fin d → ℝ)
      (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (freqProj (hpCoordStrip I₀ a₀ b₀) (measurableSet_hpCoordStrip I₀ a₀ b₀) g) p volume ≤
        (C : ℝ≥0∞) * eLpNorm g p volume)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (𝓤 : Finset ι) (I : ι → Finset (Fin d)) (a b : ι → Fin d → ℝ)
    (S : ι → Set (EuclideanSpace ℝ (Fin d))) (hSu : ∀ u, MeasurableSet (S u))
    (hSB : ∀ u ∈ 𝓤, volume (symmDiff (S u ∩ E) (hpCoordStrip (I u) (a u) (b u) ∩ E)) = 0)
    (𝓥 : Finset κ) (V : κ → Set (EuclideanSpace ℝ (Fin d))) (hV : ∀ v, MeasurableSet (V v))
    (sub : ι → Finset κ) (hsub : ∀ u ∈ 𝓤, sub u ⊆ 𝓥)
    {M K : ℕ} (hM : ∀ u ∈ 𝓤, (sub u).card ≤ M)
    (hK : ∀ v ∈ 𝓥, (𝓤.filter fun u ↦ v ∈ sub u).card ≤ K)
    (hdisj : ∀ u ∈ 𝓤, ∀ v₁ ∈ sub u, ∀ v₂ ∈ sub u, v₁ ≠ v₂ → volume (V v₁ ∩ V v₂) = 0)
    (hcov : ∀ u ∈ 𝓤, volume ((hpCoordStrip (I u) (a u) (b u) ∩ E) \ ⋃ v ∈ sub u, V v) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : HasFourierSupport E f) :
    (∑ u ∈ 𝓤, eLpNorm (freqProj (S u) (hSu u) f) p volume ^ p.toReal) ^ (1 / p.toReal) ≤
      (C : ℝ≥0∞) * (M : ℝ≥0∞) ^ (1 - 1 / p.toReal) * (K : ℝ≥0∞) ^ (1 / p.toReal) *
        (∑ v ∈ 𝓥, eLpNorm (freqProj (V v) (hV v) f) p volume ^ p.toReal) ^ (1 / p.toReal) := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpr
  have hinv_pos : 0 < 1 / p.toReal := one_div_pos.mpr hpr_pos
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.mpr (div_le_one_of_le₀ hpr.le hpr_pos.le)
  let A_v : κ → ℝ≥0∞ := fun v ↦ eLpNorm (freqProj (V v) (hV v) f) p volume ^ p.toReal
  let W : ℝ≥0∞ := (C : ℝ≥0∞) * (M : ℝ≥0∞) ^ (1 - 1 / p.toReal)
  have hu_bound : ∀ u ∈ 𝓤,
      eLpNorm (freqProj (S u) (hSu u) f) p volume ^ p.toReal ≤
        W ^ p.toReal * ∑ v ∈ sub u, A_v v := by
    intro u hu
    have hproj_eq := freqProj_eq_freqProj_hpCoordStrip_sum (hSu u) (I u) (a u) (b u)
      (hSB u hu) (sub u) (fun v _ ↦ hV v) (hdisj u hu) (hcov u hu) hf
    have hsum_att : (∑ v ∈ (sub u).attach, freqProj (V v.val) (hV v.val) f) =
        ∑ v ∈ sub u, freqProj (V v) (hV v) f :=
      Finset.sum_attach (sub u) (fun v ↦ freqProj (V v) (hV v) f)
    rw [hproj_eq, hsum_att]
    have hstrip := hC (I u) (a u) (b u) (∑ v ∈ sub u, freqProj (V v) (hV v) f)
    have hcoe_sum : ⇑(∑ v ∈ sub u, freqProj (V v) (hV v) f) =ᵐ[volume]
        ∑ v ∈ sub u, ⇑(freqProj (V v) (hV v) f) := by
      filter_upwards [Lp.coeFn_fun_finsetSum (sub u) (fun v ↦ freqProj (V v) (hV v) f)] with x hx
      rw [hx, Finset.sum_apply]
    have hhold := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm (sub u) hp1.le hp1.le hp_top
      (fun v ↦ ⇑(freqProj (V v) (hV v) f)) volume
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ hp0 hp_top] at hhold
    have hcard_rpow : ((sub u).card : ℝ≥0∞) ^ (1 - 1 / p.toReal) ≤
        (M : ℝ≥0∞) ^ (1 - 1 / p.toReal) :=
      ENNReal.rpow_le_rpow (Nat.cast_le.mpr (hM u hu)) hexp_nn
    have hnorm_le : eLpNorm (freqProj (hpCoordStrip (I u) (a u) (b u))
          (measurableSet_hpCoordStrip (I u) (a u) (b u))
          (∑ v ∈ sub u, freqProj (V v) (hV v) f)) p volume ≤
        W * (∑ v ∈ sub u, A_v v) ^ (1 / p.toReal) := by
      refine hstrip.trans ?_
      rw [eLpNorm_congr_ae hcoe_sum]
      calc (C : ℝ≥0∞) * eLpNorm (∑ v ∈ sub u, ⇑(freqProj (V v) (hV v) f)) p volume
          ≤ (C : ℝ≥0∞) * (((sub u).card : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
              (∑ v ∈ sub u, A_v v) ^ (1 / p.toReal)) :=
            mul_le_mul_right hhold _
        _ ≤ (C : ℝ≥0∞) * ((M : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
              (∑ v ∈ sub u, A_v v) ^ (1 / p.toReal)) :=
            mul_le_mul_right (mul_le_mul_left hcard_rpow _) _
        _ = W * (∑ v ∈ sub u, A_v v) ^ (1 / p.toReal) := by rw [← mul_assoc]
    calc eLpNorm (freqProj (hpCoordStrip (I u) (a u) (b u))
            (measurableSet_hpCoordStrip (I u) (a u) (b u))
            (∑ v ∈ sub u, freqProj (V v) (hV v) f)) p volume ^ p.toReal
        ≤ (W * (∑ v ∈ sub u, A_v v) ^ (1 / p.toReal)) ^ p.toReal :=
          ENNReal.rpow_le_rpow hnorm_le hpr_pos.le
      _ = W ^ p.toReal * (((∑ v ∈ sub u, A_v v) ^ (1 / p.toReal)) ^ p.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le
      _ = W ^ p.toReal * ∑ v ∈ sub u, A_v v := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one]
  have hdouble : ∑ u ∈ 𝓤, ∑ v ∈ sub u, A_v v ≤ (K : ℝ≥0∞) * ∑ v ∈ 𝓥, A_v v := by
    have hexpand : ∑ u ∈ 𝓤, ∑ v ∈ sub u, A_v v =
        ∑ u ∈ 𝓤, ∑ v ∈ 𝓥, if v ∈ sub u then A_v v else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_filter]
      exact congrArg (fun s ↦ ∑ v ∈ s, A_v v)
        (Finset.inter_eq_right.mpr (hsub u hu)).symm
    rw [hexpand, Finset.sum_comm]
    calc ∑ v ∈ 𝓥, ∑ u ∈ 𝓤, (if v ∈ sub u then A_v v else 0)
        = ∑ v ∈ 𝓥, ((𝓤.filter fun u ↦ v ∈ sub u).card : ℝ≥0∞) * A_v v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ 𝓥, (K : ℝ≥0∞) * A_v v :=
          Finset.sum_le_sum fun v hv ↦ mul_le_mul_left (Nat.cast_le.mpr (hK v hv)) _
      _ = (K : ℝ≥0∞) * ∑ v ∈ 𝓥, A_v v := (Finset.mul_sum 𝓥 A_v (K : ℝ≥0∞)).symm
  have hsum_le : ∑ u ∈ 𝓤, eLpNorm (freqProj (S u) (hSu u) f) p volume ^ p.toReal ≤
      W ^ p.toReal * ((K : ℝ≥0∞) * ∑ v ∈ 𝓥, A_v v) := by
    calc ∑ u ∈ 𝓤, eLpNorm (freqProj (S u) (hSu u) f) p volume ^ p.toReal
        ≤ ∑ u ∈ 𝓤, W ^ p.toReal * ∑ v ∈ sub u, A_v v := Finset.sum_le_sum hu_bound
      _ = W ^ p.toReal * ∑ u ∈ 𝓤, ∑ v ∈ sub u, A_v v :=
          (Finset.mul_sum 𝓤 _ (W ^ p.toReal)).symm
      _ ≤ W ^ p.toReal * ((K : ℝ≥0∞) * ∑ v ∈ 𝓥, A_v v) :=
          mul_le_mul_right hdouble _
  calc (∑ u ∈ 𝓤, eLpNorm (freqProj (S u) (hSu u) f) p volume ^ p.toReal) ^ (1 / p.toReal)
      ≤ (W ^ p.toReal * ((K : ℝ≥0∞) * ∑ v ∈ 𝓥, A_v v)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hsum_le hinv_pos.le
    _ = (W ^ p.toReal) ^ (1 / p.toReal) *
          ((K : ℝ≥0∞) ^ (1 / p.toReal) * (∑ v ∈ 𝓥, A_v v) ^ (1 / p.toReal)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hinv_pos.le]
    _ = W * (K : ℝ≥0∞) ^ (1 / p.toReal) * (∑ v ∈ 𝓥, A_v v) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
        ring

/-- Real-exponent (`1 < p`) bounded-overlap `ℓ^p(L^p)` re-tiling inequality for coordinate-strip
projections `S u` (`(S u ∩ E) =ₐₑ (hpCoordStrip (I u) (a u) (b u) ∩ E)`) refined by a family of
measurable sets `V v` with maximum per-strip size `M` and maximum overlap `K`. -/
theorem eLpNorm_sum_hpCoordStrip_retile_le {d : ℕ} {ι κ : Type*} [DecidableEq κ]
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0}
    (hC : ∀ (I₀ : Finset (Fin d)) (a₀ b₀ : Fin d → ℝ)
      (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (freqProj (hpCoordStrip I₀ a₀ b₀) (measurableSet_hpCoordStrip I₀ a₀ b₀) g)
          (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (𝓤 : Finset ι) (I : ι → Finset (Fin d)) (a b : ι → Fin d → ℝ)
    (S : ι → Set (EuclideanSpace ℝ (Fin d))) (hSu : ∀ u, MeasurableSet (S u))
    (hSB : ∀ u ∈ 𝓤, volume (symmDiff (S u ∩ E) (hpCoordStrip (I u) (a u) (b u) ∩ E)) = 0)
    (𝓥 : Finset κ) (V : κ → Set (EuclideanSpace ℝ (Fin d))) (hV : ∀ v, MeasurableSet (V v))
    (sub : ι → Finset κ) (hsub : ∀ u ∈ 𝓤, sub u ⊆ 𝓥)
    {M K : ℕ} (hM : ∀ u ∈ 𝓤, (sub u).card ≤ M)
    (hK : ∀ v ∈ 𝓥, (𝓤.filter fun u ↦ v ∈ sub u).card ≤ K)
    (hdisj : ∀ u ∈ 𝓤, ∀ v₁ ∈ sub u, ∀ v₂ ∈ sub u, v₁ ≠ v₂ → volume (V v₁ ∩ V v₂) = 0)
    (hcov : ∀ u ∈ 𝓤, volume ((hpCoordStrip (I u) (a u) (b u) ∩ E) \ ⋃ v ∈ sub u, V v) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : HasFourierSupport E f) :
    (∑ u ∈ 𝓤, eLpNorm (freqProj (S u) (hSu u) f) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((C : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p)) *
        (∑ v ∈ 𝓥, eLpNorm (freqProj (V v) (hV v) f) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_q : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp
  have hp_top_q : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hmain := eLpNorm_sum_hpCoordStrip_retile_ennreal_le hp1_q hp_top_q hC 𝓤 I a b S hSu hSB
    𝓥 V hV sub hsub hM hK hdisj hcov hf
  rw [htoReal] at hmain
  refine hmain.trans_eq ?_
  congr 1
  have h1p_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp.le hp_pos.le)
  have hinv_nn : 0 ≤ 1 / p := (one_div_pos.mpr hp_pos).le
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg M) h1p_nn,
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg K) hinv_nn,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Attached-index (`𝓤.attach`, `𝓥.attach`) variant of `eLpNorm_sum_hpCoordStrip_retile_le` when
measurability proofs `hSu : ∀ u ∈ 𝓤, MeasurableSet (S u)` and `hV : ∀ v ∈ 𝓥, MeasurableSet (V v)`
are scoped to members of `𝓤` and `𝓥`. -/
theorem eLpNorm_sum_attach_hpCoordStrip_retile_le {d : ℕ} {ι κ : Type*} [DecidableEq κ]
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0}
    (hC : ∀ (I₀ : Finset (Fin d)) (a₀ b₀ : Fin d → ℝ)
      (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (freqProj (hpCoordStrip I₀ a₀ b₀) (measurableSet_hpCoordStrip I₀ a₀ b₀) g)
          (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (𝓤 : Finset ι) (I : ι → Finset (Fin d)) (a b : ι → Fin d → ℝ)
    (S : ι → Set (EuclideanSpace ℝ (Fin d))) (hSu : ∀ u ∈ 𝓤, MeasurableSet (S u))
    (hSB : ∀ u ∈ 𝓤, volume (symmDiff (S u ∩ E) (hpCoordStrip (I u) (a u) (b u) ∩ E)) = 0)
    (𝓥 : Finset κ) (V : κ → Set (EuclideanSpace ℝ (Fin d))) (hV : ∀ v ∈ 𝓥, MeasurableSet (V v))
    (sub : ι → Finset κ) (hsub : ∀ u ∈ 𝓤, sub u ⊆ 𝓥)
    {M K : ℕ} (hM : ∀ u ∈ 𝓤, (sub u).card ≤ M)
    (hK : ∀ v ∈ 𝓥, (𝓤.filter fun u ↦ v ∈ sub u).card ≤ K)
    (hdisj : ∀ u ∈ 𝓤, ∀ v₁ ∈ sub u, ∀ v₂ ∈ sub u, v₁ ≠ v₂ → volume (V v₁ ∩ V v₂) = 0)
    (hcov : ∀ u ∈ 𝓤, volume ((hpCoordStrip (I u) (a u) (b u) ∩ E) \ ⋃ v ∈ sub u, V v) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : HasFourierSupport E f) :
    (∑ u ∈ 𝓤.attach,
        eLpNorm (freqProj (S u.val) (hSu u.val u.property) f) (ENNReal.ofReal p) volume ^ p) ^
            (1 / p) ≤
      ENNReal.ofReal ((C : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p)) *
        (∑ v ∈ 𝓥.attach,
          eLpNorm (freqProj (V v.val) (hV v.val v.property) f) (ENNReal.ofReal p) volume ^ p) ^
              (1 / p) := by
  classical
  let sub' : {u // u ∈ 𝓤} → Finset {v // v ∈ 𝓥} := fun u ↦
    𝓥.attach.filter fun v ↦ v.val ∈ sub u.val
  have hcard_sub' : ∀ u ∈ 𝓤.attach, (sub' u).card ≤ M := by
    intro u _
    have hinj : ∀ x ∈ sub' u, ∀ y ∈ sub' u, x.val = y.val → x = y :=
      fun _ _ _ _ h ↦ Subtype.ext h
    have hmap : (sub' u).image Subtype.val ⊆ sub u.val := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hmap).trans (hM u.val u.property)
  have hcard_K' : ∀ v ∈ 𝓥.attach, (𝓤.attach.filter fun u ↦ v ∈ sub' u).card ≤ K := by
    intro v _
    have hinj : ∀ x ∈ (𝓤.attach.filter fun u ↦ v ∈ sub' u),
        ∀ y ∈ (𝓤.attach.filter fun u ↦ v ∈ sub' u), x.val = y.val → x = y :=
      fun _ _ _ _ h ↦ Subtype.ext h
    have hmap : ((𝓤.attach.filter fun u ↦ v ∈ sub' u).image Subtype.val) ⊆
        𝓤.filter fun u ↦ v.val ∈ sub u := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      have hw' := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨w.property, (Finset.mem_filter.mp hw').2⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hmap).trans (hK v.val v.property)
  refine eLpNorm_sum_hpCoordStrip_retile_le hp hC 𝓤.attach (fun u ↦ I u.val) (fun u ↦ a u.val)
    (fun u ↦ b u.val) (fun u ↦ S u.val) (fun u ↦ hSu u.val u.property)
        (fun u _ ↦ hSB u.val u.property) 𝓥.attach
    (fun v ↦ V v.val) (fun v ↦ hV v.val v.property) sub' (fun _ _ ↦ Finset.filter_subset _ _)
    hcard_sub' hcard_K' (fun u _ v₁ hv₁ v₂ hv₂ hne ↦ hdisj u.val u.property v₁.val
      (Finset.mem_filter.mp hv₁).2 v₂.val (Finset.mem_filter.mp hv₂).2
      (fun heq ↦ hne (Subtype.ext heq))) (fun u _ ↦ ?_) hf
  have hunion_eq : (⋃ v ∈ sub' u, V v.val) = ⋃ v ∈ sub u.val, V v := by
    ext ξ
    simp only [Set.mem_iUnion, sub', Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨v, hv, hξ⟩
      exact ⟨v.val, hv, hξ⟩
    · rintro ⟨v, hv, hξ⟩
      exact ⟨⟨v, hsub u.val u.property hv⟩, hv, hξ⟩
  rw [hunion_eq]
  exact hcov u.val u.property

end StripRetiling

/-! ### Coarser-to-finer hyperbolic paraboloid grid monotonicity -/

section GridMonotonicity

private theorem card_Icc_ceil_sub_one_floor_add_le (s r : ℝ) :
    (Finset.Icc ⌈s - 1⌉ ⌊s + r⌋).card ≤ Nat.floor r + 2 := by
  rw [Int.card_Icc]
  have hup : (⌊s + r⌋ : ℝ) ≤ s + r := Int.floor_le (s + r)
  have hlow : s - 1 ≤ (⌈s - 1⌉ : ℝ) := Int.le_ceil (s - 1)
  have hlt_r : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
  have hcast : ((⌊s + r⌋ - ⌈s - 1⌉ : ℤ) : ℝ) < (((Nat.floor r : ℤ) + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hilt : ⌊s + r⌋ - ⌈s - 1⌉ < (Nat.floor r : ℤ) + 2 := Int.cast_lt.mp hcast
  exact Int.toNat_le.mpr (by omega)

private theorem card_Icc_ceil_sub_one_floor_add_le_three (s : ℝ) {r : ℝ} (hr : r ≤ 1) :
    (Finset.Icc ⌈s - 1⌉ ⌊s + r⌋).card ≤ 3 := by
  rw [Int.card_Icc]
  have hup : (⌊s + r⌋ : ℝ) ≤ s + r := Int.floor_le (s + r)
  have hlow : s - 1 ≤ (⌈s - 1⌉ : ℝ) := Int.le_ceil (s - 1)
  have hcast : ((⌊s + r⌋ - ⌈s - 1⌉ : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hilt : ⌊s + r⌋ - ⌈s - 1⌉ < 3 := Int.cast_lt.mp hcast
  exact Int.toNat_le.mpr (by omega)

/-- Coarser-to-finer `ℓ^p(L^p)` monotonicity (`1 < p`, `α ≤ β`, `1 ≤ R`) across hyperbolic
paraboloid grid collections `hpGridCollection v α R` and `hpGridCollection v β R`, with constant
`C > 0` depending only on `m` and `p` (independent of `v`, `α`, `β`, `R`, and `f`). -/
theorem eLpNorm_hpGridCollection_mono_le (m : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v α β : Fin m → ℝ), (∀ i, α i ≤ β i) →
        ∀ {R : ℝ}, 1 ≤ R →
          ∀ {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))},
            HasFourierSupport (hpNbhd v R⁻¹) f →
            (∑ τ ∈ (hpGridCollection v α R).attach,
                eLpNorm (freqProj τ.val (measurableSet_of_mem_hpGridCollection τ.property) f)
                  (ENNReal.ofReal p) volume ^ p) ^ (1 / p) ≤
              ENNReal.ofReal (C * (∏ i : Fin m, R ^ (β i - α i)) ^ (1 - 1 / p)) *
                (∑ θ ∈ (hpGridCollection v β R).attach,
                  eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) f)
                    (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_q : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp
  have hp_top_q : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_freqProj_hpCoordStrip_le (d := m + 1) hp1_q hp_top_q
  refine ⟨(C₀ : ℝ) * 3 ^ m, by positivity, fun v α β hαβ {R} hR {f} hf ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let 𝓤 := hpGridCollection v α R
  let 𝓥 := hpGridCollection v β R
  let E := hpNbhd v R⁻¹
  let I₀ : Finset (Fin (m + 1)) := Finset.univ.map Fin.castSuccEmb
  let c₁_of : 𝓤 → (Fin m → ℤ) := fun τ ↦
    ((mem_hpGridCollection_iff hR_pos).mp τ.property).choose
  have hc₁_eq : ∀ τ : 𝓤, τ.val = hpGridPiece v α R (c₁_of τ) :=
    fun τ ↦ ((mem_hpGridCollection_iff hR_pos).mp τ.property).choose_spec.2
  let a_fn : Set (EuclideanSpace ℝ (Fin (m + 1))) → Fin (m + 1) → ℝ := fun τ ↦
    if h : τ ∈ 𝓤 then
      Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ (c₁_of ⟨τ, h⟩ i : ℝ) * R ^ (-α i)) 0
    else 0
  let b_fn : Set (EuclideanSpace ℝ (Fin (m + 1))) → Fin (m + 1) → ℝ := fun τ ↦
    if h : τ ∈ 𝓤 then
      Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ ((c₁_of ⟨τ, h⟩ i : ℝ) + 1) * R ^ (-α i)) 0
    else 0
  have hB_eq : ∀ τ (hτ : τ ∈ 𝓤), hpCoordStrip I₀ (a_fn τ) (b_fn τ) ∩ E = τ := by
    intro τ hτ
    have ha : a_fn τ =
        Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ (c₁_of ⟨τ, hτ⟩ i : ℝ) * R ^ (-α i)) 0 := by
      simp [a_fn, hτ]
    have hb : b_fn τ =
        Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ ((c₁_of ⟨τ, hτ⟩ i : ℝ) + 1) * R ^ (-α i)) 0 := by
      simp [b_fn, hτ]
    rw [ha, hb, ← hpGridBox_cyl_eq_hpCoordStrip α R (c₁_of ⟨τ, hτ⟩), ← hpGridPiece_def]
    exact (hc₁_eq ⟨τ, hτ⟩).symm
  let sub : Set (EuclideanSpace ℝ (Fin (m + 1))) → Finset (Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
    fun τ ↦ 𝓥.filter fun θ ↦ (τ ∩ θ).Nonempty
  let M : ℕ := ∏ i : Fin m, (Nat.floor (R ^ (β i - α i)) + 2)
  let K : ℕ := 3 ^ m
  have hM_bound : ∀ τ ∈ 𝓤, (sub τ).card ≤ M := by
    intro τ hτ
    let c₁ := c₁_of ⟨τ, hτ⟩
    let J_M : Finset (Fin m → ℤ) := Fintype.piFinset fun i : Fin m ↦
      Finset.Icc ⌈(c₁ i : ℝ) * R ^ (β i - α i) - 1⌉
        ⌊(c₁ i : ℝ) * R ^ (β i - α i) + R ^ (β i - α i)⌋
    have hsub_img : sub τ ⊆ J_M.image (hpGridPiece v β R) := by
      intro θ hθ
      obtain ⟨hθ𝓥, ξ, hξτ, hξθ⟩ := Finset.mem_filter.mp hθ
      obtain ⟨c₂, _, rfl⟩ := (mem_hpGridCollection_iff hR_pos).mp hθ𝓥
      have hξτ' : ξ ∈ hpGridPiece v α R c₁ := hc₁_eq ⟨τ, hτ⟩ ▸ hξτ
      refine Finset.mem_image.mpr ⟨c₂, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, rfl⟩
      have hb₁ := (mem_hpGridPiece_iff.mp hξτ').1 i
      have hb₂ := (mem_hpGridPiece_iff.mp hξθ).1 i
      have hpow_β : 0 < R ^ β i := Real.rpow_pos_of_pos hR_pos (β i)
      have hmul_β : R ^ (-β i) * R ^ β i = 1 := by
        rw [Real.rpow_neg hR_pos.le, inv_mul_cancel₀ hpow_β.ne']
      have hmul_αβ : R ^ (-α i) * R ^ β i = R ^ (β i - α i) := by
        rw [← Real.rpow_add hR_pos, sub_eq_neg_add]
      constructor
      · refine Int.ceil_le.mpr ?_
        have h1 : (c₁ i : ℝ) * R ^ (-α i) * R ^ β i ≤ ((c₂ i : ℝ) + 1) * R ^ (-β i) * R ^ β i :=
          mul_le_mul_of_nonneg_right (hb₁.1.trans hb₂.2) hpow_β.le
        rw [mul_assoc, hmul_αβ, mul_assoc, hmul_β, mul_one] at h1
        linarith
      · refine Int.le_floor.mpr ?_
        have h2 : (c₂ i : ℝ) * R ^ (-β i) * R ^ β i ≤ ((c₁ i : ℝ) + 1) * R ^ (-α i) * R ^ β i :=
          mul_le_mul_of_nonneg_right (hb₂.1.trans hb₁.2) hpow_β.le
        rw [mul_assoc, hmul_β, mul_one, mul_assoc, hmul_αβ, add_one_mul] at h2
        exact h2
    calc (sub τ).card
        ≤ (J_M.image (hpGridPiece v β R)).card := Finset.card_le_card hsub_img
      _ ≤ J_M.card := Finset.card_image_le
      _ = ∏ i : Fin m, (Finset.Icc ⌈(c₁ i : ℝ) * R ^ (β i - α i) - 1⌉
            ⌊(c₁ i : ℝ) * R ^ (β i - α i) + R ^ (β i - α i)⌋).card := Fintype.card_piFinset _
      _ ≤ ∏ i : Fin m, (Nat.floor (R ^ (β i - α i)) + 2) :=
          Finset.prod_le_prod fun i _ ↦ card_Icc_ceil_sub_one_floor_add_le _ _
  have hK_bound : ∀ θ ∈ 𝓥, (𝓤.filter fun τ ↦ θ ∈ sub τ).card ≤ K := by
    intro θ hθ
    obtain ⟨c₂, _, rfl⟩ := (mem_hpGridCollection_iff hR_pos).mp hθ
    let J_K : Finset (Fin m → ℤ) := Fintype.piFinset fun i : Fin m ↦
      Finset.Icc ⌈(c₂ i : ℝ) * R ^ (α i - β i) - 1⌉
        ⌊(c₂ i : ℝ) * R ^ (α i - β i) + R ^ (α i - β i)⌋
    have hfilt_img : (𝓤.filter fun τ ↦ hpGridPiece v β R c₂ ∈ sub τ) ⊆
        J_K.image (hpGridPiece v α R) := by
      intro τ hτ
      obtain ⟨hτ𝓤, hmem_sub⟩ := Finset.mem_filter.mp hτ
      obtain ⟨_, ξ, hξτ, hξθ⟩ := Finset.mem_filter.mp hmem_sub
      obtain ⟨c₁, _, rfl⟩ := (mem_hpGridCollection_iff hR_pos).mp hτ𝓤
      refine Finset.mem_image.mpr ⟨c₁, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, rfl⟩
      have hb₁ := (mem_hpGridPiece_iff.mp hξτ).1 i
      have hb₂ := (mem_hpGridPiece_iff.mp hξθ).1 i
      have hpow_α : 0 < R ^ α i := Real.rpow_pos_of_pos hR_pos (α i)
      have hmul_α : R ^ (-α i) * R ^ α i = 1 := by
        rw [Real.rpow_neg hR_pos.le, inv_mul_cancel₀ hpow_α.ne']
      have hmul_βα : R ^ (-β i) * R ^ α i = R ^ (α i - β i) := by
        rw [← Real.rpow_add hR_pos, sub_eq_neg_add]
      constructor
      · refine Int.ceil_le.mpr ?_
        have h1 : (c₂ i : ℝ) * R ^ (-β i) * R ^ α i ≤ ((c₁ i : ℝ) + 1) * R ^ (-α i) * R ^ α i :=
          mul_le_mul_of_nonneg_right (hb₂.1.trans hb₁.2) hpow_α.le
        rw [mul_assoc, hmul_βα, mul_assoc, hmul_α, mul_one] at h1
        linarith
      · refine Int.le_floor.mpr ?_
        have h2 : (c₁ i : ℝ) * R ^ (-α i) * R ^ α i ≤ ((c₂ i : ℝ) + 1) * R ^ (-β i) * R ^ α i :=
          mul_le_mul_of_nonneg_right (hb₁.1.trans hb₂.2) hpow_α.le
        rw [mul_assoc, hmul_α, mul_one, mul_assoc, hmul_βα, add_one_mul] at h2
        exact h2
    calc (𝓤.filter fun τ ↦ hpGridPiece v β R c₂ ∈ sub τ).card
        ≤ (J_K.image (hpGridPiece v α R)).card := Finset.card_le_card hfilt_img
      _ ≤ J_K.card := Finset.card_image_le
      _ = ∏ i : Fin m, (Finset.Icc ⌈(c₂ i : ℝ) * R ^ (α i - β i) - 1⌉
            ⌊(c₂ i : ℝ) * R ^ (α i - β i) + R ^ (α i - β i)⌋).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin m, 3 := Finset.prod_le_prod fun i _ ↦ by
          have hr_le : R ^ (α i - β i) ≤ 1 := by
            simpa [Real.rpow_zero] using
              Real.rpow_le_rpow_of_exponent_le hR (sub_nonpos.mpr (hαβ i))
          exact card_Icc_ceil_sub_one_floor_add_le_three _ hr_le
      _ = 3 ^ m := by simp
  have hSB : ∀ τ ∈ 𝓤, volume (symmDiff (τ ∩ E)
      (hpCoordStrip I₀ (a_fn τ) (b_fn τ) ∩ E)) = 0 := by
    intro τ hτ
    rw [hB_eq τ hτ, Set.inter_eq_left.mpr (subset_hpNbhd_of_mem_hpGridCollection hτ),
      symmDiff_self, Set.bot_eq_empty, measure_empty]
  have hcov : ∀ τ ∈ 𝓤, volume ((hpCoordStrip I₀ (a_fn τ) (b_fn τ) ∩ E) \
      ⋃ θ ∈ sub τ, θ) = 0 := by
    intro τ hτ
    rw [hB_eq τ hτ]
    have hemp : τ \ (⋃ θ ∈ sub τ, θ) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨hξτ, hnot⟩ ↦ hnot ?_
      have hξE : ξ ∈ hpNbhd v R⁻¹ := subset_hpNbhd_of_mem_hpGridCollection hτ hξτ
      rw [← hpGridCollection_biUnion_eq v β hR_pos] at hξE
      obtain ⟨θ, hθ, hξθ⟩ := Set.mem_iUnion₂.mp hξE
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hθ, ⟨ξ, hξτ, hξθ⟩⟩) hξθ
    rw [hemp, measure_empty]
  have hretile := eLpNorm_sum_attach_hpCoordStrip_retile_le hp hC₀ 𝓤 (fun _ ↦ I₀) a_fn b_fn
    id (fun _ hτ ↦ measurableSet_of_mem_hpGridCollection hτ) hSB 𝓥 id
    (fun _ hθ ↦ measurableSet_of_mem_hpGridCollection hθ) sub
    (fun _ _ ↦ Finset.filter_subset _ _) hM_bound hK_bound
    (fun _ _ θ₁ hθ₁ θ₂ hθ₂ hne ↦
      volume_inter_eq_zero_of_ne_mem_hpGrid (Finset.mem_filter.mp hθ₁).1
        (Finset.mem_filter.mp hθ₂).1 hne) hcov hf
  dsimp only [id] at hretile
  refine hretile.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h1p_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp.le hp_pos.le)
  have hM_real : (M : ℝ) ≤ 3 ^ m * ∏ i : Fin m, R ^ (β i - α i) := by
    dsimp only [M]
    rw [Nat.cast_prod,
      show (3 : ℝ) ^ m * ∏ i : Fin m, R ^ (β i - α i) =
        ∏ i : Fin m, (3 * R ^ (β i - α i)) by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
    have hr_ge : 1 ≤ R ^ (β i - α i) := Real.one_le_rpow hR (sub_nonneg.mpr (hαβ i))
    have hfl_le : (Nat.floor (R ^ (β i - α i)) : ℝ) ≤ R ^ (β i - α i) :=
      Nat.floor_le (by positivity)
    push_cast
    linarith
  have hprod_pos : 0 < ∏ i : Fin m, R ^ (β i - α i) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos hR_pos _
  have hK_real : (K : ℝ) = (3 : ℝ) ^ m := by simp [K]
  calc (C₀ : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p)
      ≤ (C₀ : ℝ) * ((3 : ℝ) ^ m * ∏ i : Fin m, R ^ (β i - α i)) ^ (1 - 1 / p) *
          ((3 : ℝ) ^ m) ^ (1 / p) := by
        rw [hK_real]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg M) hM_real h1p_nn)
            (by positivity)) (by positivity)
    _ = (C₀ : ℝ) * (((3 : ℝ) ^ m) ^ (1 - 1 / p) * ((3 : ℝ) ^ m) ^ (1 / p)) *
          (∏ i : Fin m, R ^ (β i - α i)) ^ (1 - 1 / p) := by
        rw [Real.mul_rpow (by positivity) hprod_pos.le]
        ring
    _ = ((C₀ : ℝ) * 3 ^ m) * (∏ i : Fin m, R ^ (β i - α i)) ^ (1 - 1 / p) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 3 ^ m), sub_add_cancel, Real.rpow_one]

end GridMonotonicity

/-! ### Non-vacuity and concrete dimension-3 witnesses -/

section Witnesses

/-- Non-vacuity witness in `ℝ³` (`d = 3`, `p = 4`): `unitLocBump 3` projects nontrivially onto the
proper coordinate strip `[-1, 1]³` with finite nonzero `L⁴` norm, while `(2, 0, 0)` lies outside
the strip. -/
theorem freqProj_hpCoordStrip_unitLocBump_witness :
    let S := hpCoordStrip (d := 3) Finset.univ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
    let f := (unitLocBump 3).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    EuclideanSpace.single 0 (2 : ℝ) ∉ S ∧
      freqProj S (measurableSet_hpCoordStrip _ _ _) f = f ∧
      0 < eLpNorm ⇑(freqProj S (measurableSet_hpCoordStrip _ _ _) f) 4 volume ∧
      eLpNorm ⇑(freqProj S (measurableSet_hpCoordStrip _ _ _) f) 4 volume < ∞ := by
  intro S f
  obtain ⟨hf_ne, hf_ball, _⟩ := freqProj_unitLocBump_eq_self 3
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ S := by
    intro ξ hξ i _
    rw [Metric.mem_ball, dist_zero_right] at hξ
    have hi : |ξ i| ≤ 1 := by
      have hle : ‖ξ i‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
      rw [Real.norm_eq_abs] at hle
      exact hle.trans hξ.le
    exact abs_le.mp hi
  have hf_S : HasFourierSupport S f := hf_ball.mono hsub
  have hproj : freqProj S (measurableSet_hpCoordStrip _ _ _) f = f :=
    freqProj_eq_self_of_hasFourierSupport (measurableSet_hpCoordStrip _ _ _) hf_S
  refine ⟨?_, hproj, ?_, ?_⟩
  · intro hmem
    have h0 := mem_hpCoordStrip_iff.mp hmem 0 (Finset.mem_univ 0)
    simp [EuclideanSpace.single] at h0
  · rw [hproj]
    have hne0 : eLpNorm ⇑f 4 volume ≠ 0 := by
      intro h0
      have hae0 : ⇑f =ᵐ[volume] 0 :=
        (eLpNorm_eq_zero_iff (by norm_num : (4 : ℝ≥0∞) ≠ 0)).mp h0
      apply hf_ne
      refine Lp.ext ?_
      filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))]
        with x hx hz
      exact hx.trans hz.symm
    exact pos_iff_ne_zero.mpr hne0
  · rw [hproj, eLpNorm_congr_ae ((unitLocBump 3).coeFn_toLp (p := 2) (by norm_num) volume)]
    exact ((unitLocBump 3).memLp 4 (by norm_num) volume).eLpNorm_lt_top

/-- Non-vacuity witness for `eLpNorm_hpGridCollection_mono_le` in `ℝ³` (`m = 2`, saddle signature
`![1, -1]`, `p = 4`, `R = 4`, `α = 1 / 2 ≤ β = 1`): `locBump` at scale `R = 4` embeds into `L²` as
a nonzero function with Fourier support in `hpNbhd ![1, -1] 4⁻¹`, strictly positive coarse-grid
`ℓ⁴(L⁴)` sum over `hpGridCollection v α 4`, and finite finer-grid `ℓ⁴(L⁴)` sum over
`hpGridCollection v β 4`. -/
theorem hpGridCollection_mono_saddle_witness :
    let v : Fin 2 → ℝ := ![1, -1]
    let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := locBump (by norm_num : (0 : ℝ) < 4) 0
    let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := g.toLp 2 volume
    f ≠ 0 ∧
      HasFourierSupport (hpNbhd v (4 : ℝ)⁻¹) f ∧
      0 < (∑ τ ∈ (hpGridCollection v α 4).attach,
          eLpNorm (freqProj τ.val (measurableSet_of_mem_hpGridCollection τ.property) f)
            (ENNReal.ofReal 4) volume ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ∧
      (∑ θ ∈ (hpGridCollection v β 4).attach,
          eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) f)
            (ENNReal.ofReal 4) volume ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) < ∞ := by
  intro v α β g f
  have hf_ne : f ≠ 0 := by
    intro h0
    have hae : (g : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [g.coeFn_toLp (p := 2) (by norm_num) volume,
        Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with x hx hz
      have hfx : ⇑(g.toLp 2 volume) x = ⇑f x := rfl
      rw [← hx, hfx, h0, hz]
    have heq0 := (Continuous.ae_eq_iff_eq volume g.continuous continuous_zero).mp hae
    have h1 := one_le_norm_locBump (d := 3) (by norm_num : (0 : ℝ) < 4)
      (y := 0) (x := 0) (by simp)
    rw [congrFun heq0 0] at h1
    norm_num at h1
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (4 : ℝ)⁻¹ ⊆
      hpNbhd v (4 : ℝ)⁻¹ := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ hpParaboloid v := by
      refine ⟨0, zero_mem_hpUnitCube 2, ?_⟩
      ext i
      fin_cases i
      · exact hpLift_apply_castSucc v 0 0
      · exact hpLift_apply_castSucc v 0 1
      · exact (hpLift_apply_last v 0).trans (hpQuadForm_zero v)
    rw [mem_hpNbhd_iff]
    exact (Metric.infDist_le_dist_of_mem h0_mem).trans (by simpa [dist_zero_right] using hξ)
  have hf_supp : HasFourierSupport (hpNbhd v (4 : ℝ)⁻¹) f :=
    (freqProj_schwartz_toLp (measurableSet_hpNbhd v (4 : ℝ)⁻¹) g
      ((tsupport_fourier_locBump (by norm_num : (0 : ℝ) < 4) 0).trans hball_sub)).1
  have hcoarse_pos : 0 < (∑ τ ∈ (hpGridCollection v α 4).attach,
      eLpNorm (freqProj τ.val (measurableSet_of_mem_hpGridCollection τ.property) f)
        (ENNReal.ofReal 4) volume ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 4 := (ENNReal.one_lt_ofReal.mpr (by norm_num)).le
    have hq0 : ENNReal.ofReal 4 ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hceil := eLpNorm_le_card_rpow_sum_freqProj hq1 ENNReal.ofReal_ne_top
      (hpGridCollection v α 4) (fun _ hτ ↦ measurableSet_of_mem_hpGridCollection hτ)
      (fun _ h1 _ h2 hne ↦ volume_inter_eq_zero_of_ne_mem_hpGrid h1 h2 hne)
      (by rw [hpGridCollection_biUnion_eq v α (by norm_num), Set.sdiff_self, measure_empty])
      hf_supp
    rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 4)] at hceil
    have hf_pos : 0 < eLpNorm ⇑f (ENNReal.ofReal 4) volume := by
      refine pos_iff_ne_zero.mpr fun h0 ↦ hf_ne ?_
      have hae0 : ⇑f =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hq0).mp h0
      refine Lp.ext ?_
      filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))]
        with x hx hz
      exact hx.trans hz.symm
    refine pos_iff_ne_zero.mpr fun hsum0 ↦ ?_
    rw [hsum0, mul_zero] at hceil
    exact (hf_pos.trans_le hceil).false
  refine ⟨hf_ne, hf_supp, hcoarse_pos, ?_⟩
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_freqProj_hpCoordStrip_le (d := 3)
    (p := ENNReal.ofReal 4) (ENNReal.one_lt_ofReal.mpr (by norm_num)) ENNReal.ofReal_ne_top
  have hf_p_lt : eLpNorm ⇑f (ENNReal.ofReal 4) volume < ∞ := by
    rw [eLpNorm_congr_ae (g.coeFn_toLp (p := 2) (by norm_num) volume)]
    exact (g.memLp (ENNReal.ofReal 4) (by simp) volume).eLpNorm_lt_top
  have hsum_lt : ∑ θ ∈ (hpGridCollection v β 4).attach,
      eLpNorm (freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) f)
        (ENNReal.ofReal 4) volume ^ (4 : ℝ) < ∞ := by
    refine ENNReal.sum_lt_top.mpr fun θ _ ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    obtain ⟨c, _, hθ_eq⟩ := (mem_hpGridCollection_iff (by norm_num : (0 : ℝ) < 4)).mp θ.property
    let I₀ : Finset (Fin 3) := Finset.univ.map Fin.castSuccEmb
    let a₀ := Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin 2 ↦ (c i : ℝ) * (4 : ℝ) ^ (-β i)) 0
    let b₀ := Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin 2 ↦ ((c i : ℝ) + 1) * (4 : ℝ) ^ (-β i)) 0
    have hproj_eq : freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) f =
        freqProj (hpCoordStrip I₀ a₀ b₀) (measurableSet_hpCoordStrip I₀ a₀ b₀) f := by
      have hcyl : hpCoordStrip I₀ a₀ b₀ ∩ hpNbhd v (4 : ℝ)⁻¹ = θ.val := by
        rw [← hpGridBox_cyl_eq_hpCoordStrip β 4 c, ← hpGridPiece_def, hθ_eq]
      calc freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) f
          = freqProj (hpCoordStrip I₀ a₀ b₀ ∩ hpNbhd v (4 : ℝ)⁻¹)
              ((measurableSet_hpCoordStrip I₀ a₀ b₀).inter (measurableSet_hpNbhd v (4 : ℝ)⁻¹)) f :=
            congrFun (congrArg DFunLike.coe
              (freqProj_congr_ae _ _ (by rw [hcyl]; simp))) f
        _ = freqProj (hpCoordStrip I₀ a₀ b₀) (measurableSet_hpCoordStrip I₀ a₀ b₀)
              (freqProj (hpNbhd v (4 : ℝ)⁻¹) (measurableSet_hpNbhd v (4 : ℝ)⁻¹) f) :=
            (freqProj_freqProj_eq_inter _ _ _ _ f).symm
        _ = freqProj (hpCoordStrip I₀ a₀ b₀) (measurableSet_hpCoordStrip I₀ a₀ b₀) f := by
            rw [freqProj_eq_self_of_hasFourierSupport (measurableSet_hpNbhd v (4 : ℝ)⁻¹) hf_supp]
    rw [hproj_eq]
    exact ((hC I₀ a₀ b₀ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf_p_lt)).ne
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hsum_lt.ne

end Witnesses

end MeasureTheory

end
