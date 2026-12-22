module

public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Basic
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Algebra.Module.ZLattice.Scaling

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Scaled Lattice Quantizers and Conway-Sloane Voronoi Codes

Foundational theory for scalar-rescaled lattice quantizers `Q_{cL}(x) = c • Q(c⁻¹ • x)`, interior
and boundary-consistency properties of minimum-distance Voronoi regions, Conway-Sloane nested
lattice Voronoi codes `A_r = L ∩ (r • Ω(Q))`, their canonical quotient identification
`L / rL ≃ A_r` of cardinality `r^d`, and matrix-generator Voronoi encoding and decoding.

## Main declarations

- `PaperLib.InformationTheory.scaleQuantizer`,
  `PaperLib.InformationTheory.quantizerRegion_scaleQuantizer`,
  `PaperLib.InformationTheory.IsLatticeQuantizer.scaleQuantizer`,
  `PaperLib.InformationTheory.IsMinDistQuantizer.scaleQuantizer`,
  `PaperLib.InformationTheory.scaleQuantizer_lexVoronoiQuantizer`,
  `PaperLib.InformationTheory.quantizerSecondMoment_scaleQuantizer`,
  `PaperLib.InformationTheory.quantizerNSM_scaleQuantizer`
- `PaperLib.InformationTheory.IsMinDistQuantizer.interior_voronoiCell_subset_quantizerRegion`,
  `PaperLib.InformationTheory.IsMinDistQuantizer.zero_mem_interior_quantizerRegion`,
  `PaperLib.InformationTheory.IsBoundaryTieConsistent`,
  `PaperLib.InformationTheory.IsBoundaryTieConsistent.convex_quantizerRegion`,
  `PaperLib.InformationTheory.isBoundaryTieConsistent_lexVoronoiQuantizer`,
  `PaperLib.InformationTheory.convex_quantizerRegion_lexVoronoiQuantizer`
- `PaperLib.InformationTheory.voronoiCode`,
  `PaperLib.InformationTheory.mem_voronoiCode_iff_quantizerRegion`,
  `PaperLib.InformationTheory.voronoiCode_subset_smul_voronoiCell`,
  `PaperLib.InformationTheory.inter_smul_interior_voronoiCell_subset_voronoiCode`,
  `PaperLib.InformationTheory.voronoiCodeQuotientEquiv`,
  `PaperLib.InformationTheory.finite_voronoiCode`,
  `PaperLib.InformationTheory.natCard_voronoiCode`,
  `PaperLib.InformationTheory.voronoiCodeBasisEquiv`
- `PaperLib.InformationTheory.matrixIntCoords`, `PaperLib.InformationTheory.voronoiDecode`,
  `PaperLib.InformationTheory.voronoiEncode`,
  `PaperLib.InformationTheory.voronoiDecode_mem_voronoiCode`,
  `PaperLib.InformationTheory.voronoiCodeMatrixEquiv`,
  `PaperLib.InformationTheory.voronoiDecode_voronoiEncode_eq_iff`

## References

* Iris Kaplan, Or Ordentlich, *High-Rate Nested-Lattice Quantized Matrix Multiplication with
  Small Lookup Tables*, arXiv:2505.13164 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Module Set Submodule
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.InformationTheory

section ScaleQuantizer

/-- Scalar-rescaled quantizer `Q_{cL}(x) = c • Q(c⁻¹ • x)` for a real scale `c`. -/
def scaleQuantizer {E : Type*} [SMul ℝ E] (c : ℝ) (Q : E → E) (x : E) : E :=
  c • Q (c⁻¹ • x)

/-- Definitional unfolding of `PaperLib.InformationTheory.scaleQuantizer`. -/
theorem scaleQuantizer_def {E : Type*} [SMul ℝ E] (c : ℝ) (Q : E → E) (x : E) :
    scaleQuantizer c Q x = c • Q (c⁻¹ • x) := by rfl

@[simp, grind =]
theorem scaleQuantizer_apply {E : Type*} [SMul ℝ E] (c : ℝ) (Q : E → E) (x : E) :
    scaleQuantizer c Q x = c • Q (c⁻¹ • x) := by rfl

@[simp]
theorem scaleQuantizer_one {E : Type*} [AddCommGroup E] [Module ℝ E] (Q : E → E) :
    scaleQuantizer 1 Q = Q := by
  ext x; simp

theorem scaleQuantizer_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : E → E}
    (hQ0 : Q 0 = 0) (c : ℝ) : scaleQuantizer c Q 0 = 0 := by
  simp [hQ0]

theorem scaleQuantizer_mul {E : Type*} [AddCommGroup E] [Module ℝ E] (c₁ c₂ : ℝ) (Q : E → E) :
    scaleQuantizer c₁ (scaleQuantizer c₂ Q) = scaleQuantizer (c₁ * c₂) Q := by
  ext x
  simp only [scaleQuantizer_apply, smul_smul, mul_inv_rev]

/-- For `c ≠ 0`, the fundamental decision region of `scaleQuantizer c Q` is `c • Ω(Q)`. -/
theorem quantizerRegion_scaleQuantizer {E : Type*} [AddCommGroup E] [Module ℝ E] {c : ℝ}
    (hc : c ≠ 0) (Q : E → E) :
    quantizerRegion (scaleQuantizer c Q) = c • quantizerRegion Q := by
  ext x
  rw [mem_quantizerRegion_iff, scaleQuantizer_apply, smul_eq_zero, or_iff_right hc,
    Set.mem_smul_set_iff_inv_smul_mem₀ hc, mem_quantizerRegion_iff]

/-- Scaling a lattice quantizer `Q` for `L` by `c ≠ 0` yields a lattice quantizer for `c • L`. -/
theorem IsLatticeQuantizer.scaleQuantizer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} {Q : E → E}
    (hQ : IsLatticeQuantizer L Q) {c : ℝ} (hc : c ≠ 0) :
    IsLatticeQuantizer (c • L) (PaperLib.InformationTheory.scaleQuantizer c Q) := by
  refine (isLatticeQuantizer_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · exact (continuous_const_smul c).measurable.comp
      (hQ.measurable.comp (continuous_const_smul c⁻¹).measurable)
  · intro x
    exact Submodule.smul_mem_pointwise_smul (Q (c⁻¹ • x)) c L (hQ.map_mem _)
  · intro x y hy
    obtain ⟨w, hwL, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    simp only [scaleQuantizer_apply, smul_add, inv_smul_smul₀ hc, hQ.map_add_mem _ hwL]

/-- Scaling a minimum-distance quantizer `Q` for `L` by `c ≠ 0` yields a minimum-distance
quantizer for `c • L`. -/
theorem IsMinDistQuantizer.scaleQuantizer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} {Q : E → E}
    (hQ : IsMinDistQuantizer L Q) {c : ℝ} (hc : c ≠ 0) :
    IsMinDistQuantizer (c • L) (PaperLib.InformationTheory.scaleQuantizer c Q) := by
  refine (isMinDistQuantizer_iff _ _).mpr ⟨hQ.toIsLatticeQuantizer.scaleQuantizer hc, ?_⟩
  intro x y hy
  obtain ⟨w, hwL, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  have h1 : x - PaperLib.InformationTheory.scaleQuantizer c Q x = c • (c⁻¹ • x - Q (c⁻¹ • x)) := by
    simp [scaleQuantizer_apply, smul_sub, smul_inv_smul₀ hc]
  have h2 : x - c • w = c • (c⁻¹ • x - w) := by
    rw [smul_sub, smul_inv_smul₀ hc]
  rw [h1, h2, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hQ.norm_sub_le (c⁻¹ • x) hwL) (norm_nonneg c)

private lemma toLex_smul_le_toLex_smul_iff {n : ℕ} {c : ℝ} (hc : 0 < c) (a b : Fin n → ℝ) :
    toLex (c • a) ≤ toLex (c • b) ↔ toLex a ≤ toLex b := by
  have hlt : toLex (c • a) < toLex (c • b) ↔ toLex a < toLex b := by
    change Pi.Lex (· < ·) (· < ·) (c • a) (c • b) ↔ Pi.Lex (· < ·) (· < ·) a b
    simp only [Pi.Lex, Pi.smul_apply, smul_eq_mul]
    exact exists_congr fun i ↦
      and_congr (forall_congr' fun j ↦ forall_congr' fun _ ↦
        mul_eq_mul_left_iff.trans (or_iff_left hc.ne'))
        ⟨fun h ↦ lt_of_mul_lt_mul_left h hc.le, fun h ↦ mul_lt_mul_of_pos_left h hc⟩
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  exact or_congr hlt (by simp [hc.ne'])

/-- Positive scalar scaling commutes with `lexVoronoiQuantizer`: for `c > 0`,
`scaleQuantizer c (lexVoronoiQuantizer L) = lexVoronoiQuantizer (c • L)`. -/
theorem scaleQuantizer_lexVoronoiQuantizer {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] {c : ℝ} (hc : 0 < c) :
    scaleQuantizer c (lexVoronoiQuantizer L) =
      @lexVoronoiQuantizer n (c • L) (by let _ : NeZero c := ⟨hc.ne'⟩; infer_instance) := by
  let _ : NeZero c := ⟨hc.ne'⟩
  funext x
  symm
  rw [lexVoronoiQuantizer_eq_iff]
  have hmin := (isMinDistQuantizer_lexVoronoiQuantizer L).scaleQuantizer hc.ne'
  refine ⟨mem_nearestLatticePoints_iff.mpr
    ⟨hmin.map_mem x, fun z hz ↦ hmin.norm_sub_le x hz⟩, fun z hz ↦ ?_⟩
  rw [mem_nearestLatticePoints_iff] at hz
  obtain ⟨w, hwL, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz.1
  have hwN : w ∈ nearestLatticePoints L (c⁻¹ • x) := by
    rw [mem_nearestLatticePoints_iff]
    refine ⟨hwL, fun u huL ↦ ?_⟩
    have hle := hz.2 (c • u) (Submodule.smul_mem_pointwise_smul u c L huL)
    have h1 : x - c • w = c • (c⁻¹ • x - w) := by rw [smul_sub, smul_inv_smul₀ hc.ne']
    have h2 : x - c • u = c • (c⁻¹ • x - u) := by rw [smul_sub, smul_inv_smul₀ hc.ne']
    rw [h1, h2, norm_smul, norm_smul] at hle
    exact le_of_mul_le_mul_left hle (by simpa [Real.norm_of_nonneg hc.le] using hc)
  have hlex := (lexVoronoiQuantizer_spec L (c⁻¹ • x)).2 w hwN
  simpa [scaleQuantizer_apply] using (toLex_smul_le_toLex_smul_iff hc _ _).mpr hlex

private lemma setIntegral_smul_of_pos_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Set E) {a : ℝ} (ha : 0 < a) (f : E → ℝ) :
    ∫ y in a • S, f y = a ^ Module.finrank ℝ E * ∫ x in S, f (a • x) := by
  rw [(volume : Measure E).setIntegral_comp_smul_of_pos f S ha, smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero _ ha.ne')]

private lemma setIntegral_smul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Set E) {c : ℝ} (hc : c ≠ 0) :
    ∫ y in c • S, ‖y‖ ^ 2 = |c| ^ Module.finrank ℝ E * ∫ x in S, ‖c • x‖ ^ 2 := by
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · have hpos : 0 < -c := neg_pos.mpr hlt
    have hset : c • S = (-c) • (Neg.neg ⁻¹' S) := by
      ext y
      simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hc,
        Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne', Set.mem_preimage, inv_neg, neg_smul, neg_neg]
    rw [hset, abs_of_neg hlt, setIntegral_smul_of_pos_eq _ hpos]
    congr 1
    have hmp : MeasurePreserving (Neg.neg : E → E) volume volume := Measure.measurePreserving_neg _
    have hpre := hmp.setIntegral_preimage_emb (Homeomorph.neg E).measurableEmbedding
      (fun x : E ↦ ‖(-c) • x‖ ^ 2) S
    simpa [norm_smul, Real.norm_eq_abs, abs_neg] using hpre
  · exact absurd rfl hc
  · rw [abs_of_pos hgt]
    exact setIntegral_smul_of_pos_eq S hgt (fun y : E ↦ ‖y‖ ^ 2)

/-- Second moment of a scaled lattice quantizer: `E(Q_{cL}) = c² * E(Q)` for `c ≠ 0`. -/
theorem quantizerSecondMoment_scaleQuantizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E}
    (hQ : IsLatticeQuantizer L Q) {c : ℝ} (hc : c ≠ 0) :
    quantizerSecondMoment (scaleQuantizer c Q) = c ^ 2 * quantizerSecondMoment Q := by
  let _ : NeZero c := ⟨hc⟩
  have hQc := hQ.scaleQuantizer hc
  have h2 : ∫ x in quantizerRegion Q, ‖c • x‖ ^ 2 = c ^ 2 * ∫ x in quantizerRegion Q, ‖x‖ ^ 2 := by
    simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
  rw [quantizerSecondMoment_def, quantizerSecondMoment_def,
    quantizerRegion_scaleQuantizer hc, setIntegral_smul_norm_sq _ hc, h2,
    ← quantizerRegion_scaleQuantizer hc, hQc.volume_real_quantizerRegion_eq_covolume,
    hQ.volume_real_quantizerRegion_eq_covolume, ZLattice.covolume_smul L volume]
  have hpow : |c| ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr hc)
  field_simp [hpow]

/-- Scale invariance of the normalized second moment for `scaleQuantizer c Q` (`c ≠ 0`). -/
theorem quantizerNSM_scaleQuantizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 0 < Module.finrank ℝ E) {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : E → E} (hQ : IsLatticeQuantizer L Q) {c : ℝ} (hc : c ≠ 0) :
    quantizerNSM (scaleQuantizer c Q) = quantizerNSM Q := by
  let _ : NeZero c := ⟨hc⟩
  have hQc := hQ.scaleQuantizer hc
  have habs : 0 < |c| := abs_pos.mpr hc
  have hcov : 0 ≤ ZLattice.covolume L volume := (ZLattice.covolume_pos L volume).le
  have hrpow : (|c| ^ Module.finrank ℝ E) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) = c ^ 2 := by
    rw [← Real.rpow_natCast |c|, ← Real.rpow_mul habs.le,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hdim.ne'), Real.rpow_two, sq_abs]
  rw [quantizerNSM_def, quantizerNSM_def, quantizerSecondMoment_scaleQuantizer hQ hc,
    hQc.volume_real_quantizerRegion_eq_covolume, hQ.volume_real_quantizerRegion_eq_covolume,
    ZLattice.covolume_smul L volume,
    Real.mul_rpow (pow_nonneg habs.le _) hcov, hrpow]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h1 : (Module.finrank ℝ E : ℝ) *
      (c ^ 2 * ZLattice.covolume L volume ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ))) =
      c ^ 2 * ((Module.finrank ℝ E : ℝ) *
        ZLattice.covolume L volume ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ))) := by ring
  rw [h1, mul_div_mul_left _ _ hc2]

end ScaleQuantizer

section InteriorAndTieConsistency

/-- Every interior point of the closed Voronoi cell `ZLattice.voronoiCell L` lies in the
fundamental decision region `Ω(Q)` of any minimum-distance quantizer `Q` for `L`. -/
theorem IsMinDistQuantizer.interior_voronoiCell_subset_quantizerRegion {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {L : Submodule ℤ E}
    {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    interior (ZLattice.voronoiCell L) ⊆ quantizerRegion Q := by
  intro x hx
  rw [mem_quantizerRegion_iff]
  by_contra hne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  set y : E := Q x
  have hyL : y ∈ L := hQ.map_mem x
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hne
  have hxV : x ∈ ZLattice.voronoiCell L := interior_subset hx
  have hnorm_eq : ‖x - y‖ = ‖x‖ :=
    le_antisymm (hQ.norm_sub_le x L.zero_mem |>.trans (by simp))
      ((ZLattice.mem_voronoiCell_iff.mp hxV) y hyL)
  have hinner : 2 * ⟪x, y⟫ = ‖y‖ ^ 2 := by
    have hsq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 := by rw [hnorm_eq]
    rw [norm_sub_sq_real] at hsq
    linarith
  set t : ℝ := min (1 / 2 : ℝ) (ε / (2 * ‖y‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have hxt_ball : x + t • y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    calc t * ‖y‖ ≤ (ε / (2 * ‖y‖)) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hy_pos.le
      _ = ε / 2 := by field_simp [hy_pos.ne']
      _ < ε := half_lt_self hε
  have hxt_le : ‖x + t • y‖ ^ 2 ≤ ‖(x + t • y) - y‖ ^ 2 := by
    have h := (ZLattice.mem_voronoiCell_iff.mp (hball hxt_ball)) y hyL
    exact sq_le_sq' (by linarith [norm_nonneg (x + t • y), norm_nonneg ((x + t • y) - y)]) h
  have hrew : (x + t • y) - y = x - (1 - t) • y := by
    rw [sub_smul, one_smul]; abel
  rw [hrew, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right,
    real_inner_smul_right, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le,
    Real.norm_of_nonneg (by linarith [min_le_left (1 / 2 : ℝ) (ε / (2 * ‖y‖))] : 0 ≤ 1 - t)]
    at hxt_le
  nlinarith [sq_pos_of_pos hy_pos]

/-- For a discrete lattice `L`, `0` lies in the interior of `Ω(Q)` for every minimum-distance
quantizer `Q`. -/
theorem IsMinDistQuantizer.zero_mem_interior_quantizerRegion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {L : Submodule ℤ E} [DiscreteTopology L]
    {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    (0 : E) ∈ interior (quantizerRegion Q) := by
  have h := interior_mono hQ.interior_voronoiCell_subset_quantizerRegion
  rw [interior_interior] at h
  exact h (ZLattice.zero_mem_interior_voronoiCell L)

/-- A quantizer `Q` for `L` is **boundary-tie consistent** if whenever `u ∈ Ω(Q)` and
`v ∈ 𝒱(L)` satisfy `nearestLatticePoints L v ⊆ nearestLatticePoints L u`, then `v ∈ Ω(Q)`. -/
def IsBoundaryTieConsistent {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (Q : E → E) : Prop :=
  ∀ u ∈ quantizerRegion Q, ∀ v ∈ ZLattice.voronoiCell L,
    nearestLatticePoints L v ⊆ nearestLatticePoints L u → v ∈ quantizerRegion Q

/-- Definitional unfolding of `PaperLib.InformationTheory.IsBoundaryTieConsistent`. -/
theorem isBoundaryTieConsistent_def {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (Q : E → E) : IsBoundaryTieConsistent L Q =
      (∀ u ∈ quantizerRegion Q, ∀ v ∈ ZLattice.voronoiCell L,
        nearestLatticePoints L v ⊆ nearestLatticePoints L u → v ∈ quantizerRegion Q) := by rfl

@[grind =]
theorem isBoundaryTieConsistent_iff {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (Q : E → E) : IsBoundaryTieConsistent L Q ↔
      ∀ u ∈ quantizerRegion Q, ∀ v ∈ ZLattice.voronoiCell L,
        nearestLatticePoints L v ⊆ nearestLatticePoints L u → v ∈ quantizerRegion Q := by
  exact Iff.rfl

/-- Every boundary-tie consistent minimum-distance quantizer has a convex fundamental region
`Ω(Q)`. -/
theorem IsBoundaryTieConsistent.convex_quantizerRegion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {L : Submodule ℤ E} {Q : E → E}
    (hQ : IsMinDistQuantizer L Q) (htie : IsBoundaryTieConsistent L Q) :
    Convex ℝ (quantizerRegion Q) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | _
    · simp only [add_zero] at hab; subst hab; simpa using hx
    · set z : E := a • x + b • y
      have hxV : x ∈ ZLattice.voronoiCell L := hQ.quantizerRegion_subset_voronoiCell hx
      have hyV : y ∈ ZLattice.voronoiCell L := hQ.quantizerRegion_subset_voronoiCell hy
      have hzV : z ∈ ZLattice.voronoiCell L := ZLattice.convex_voronoiCell L hxV hyV ha hb hab
      refine htie x hx z hzV fun w hw ↦ ?_
      rw [mem_nearestLatticePoints_iff] at hw ⊢
      have hzw_eq : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 := by
        have hle1 : ‖z - w‖ ≤ ‖z‖ := by simpa using hw.2 0 L.zero_mem
        have hle2 : ‖z‖ ≤ ‖z - w‖ := (ZLattice.mem_voronoiCell_iff.mp hzV) w hw.1
        rw [le_antisymm hle1 hle2]
      have hzw_inner : 2 * ⟪z, w⟫ = ‖w‖ ^ 2 := by
        rw [norm_sub_sq_real] at hzw_eq; linarith
      have hx_inner : 2 * ⟪x, w⟫ ≤ ‖w‖ ^ 2 := by
        have h := (ZLattice.mem_voronoiCell_iff.mp hxV) w hw.1
        have hsq : ‖x‖ ^ 2 ≤ ‖x - w‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg (x - w)]) h
        rw [norm_sub_sq_real] at hsq; linarith
      have hy_inner : 2 * ⟪y, w⟫ ≤ ‖w‖ ^ 2 := by
        have h := (ZLattice.mem_voronoiCell_iff.mp hyV) w hw.1
        have hsq : ‖y‖ ^ 2 ≤ ‖y - w‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg y, norm_nonneg (y - w)]) h
        rw [norm_sub_sq_real] at hsq; linarith
      have hcomb : a * (2 * ⟪x, w⟫) + b * (2 * ⟪y, w⟫) = (a + b) * ‖w‖ ^ 2 := by
        rw [hab, one_mul, ← hzw_inner]
        simp only [z, inner_add_left, real_inner_smul_left]
        ring
      have hxeq : 2 * ⟪x, w⟫ = ‖w‖ ^ 2 := by
        by_contra hne
        have hlt : 2 * ⟪x, w⟫ < ‖w‖ ^ 2 := lt_of_le_of_ne hx_inner hne
        have h1 : a * (2 * ⟪x, w⟫) < a * ‖w‖ ^ 2 := mul_lt_mul_of_pos_left hlt ha_pos
        have h2 : b * (2 * ⟪y, w⟫) ≤ b * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hy_inner hb
        linarith
      refine ⟨hw.1, fun u huL ↦ ?_⟩
      have hxw : ‖x - w‖ = ‖x‖ := by
        have hsq : ‖x - w‖ ^ 2 = ‖x‖ ^ 2 := by rw [norm_sub_sq_real]; linarith
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
      rw [hxw]
      exact (ZLattice.mem_voronoiCell_iff.mp hxV) u huL

/-- `lexVoronoiQuantizer L` is boundary-tie consistent for every discrete lattice `L`. -/
theorem isBoundaryTieConsistent_lexVoronoiQuantizer {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    IsBoundaryTieConsistent L (lexVoronoiQuantizer L) := by
  intro u hu v hvV hsub
  rw [mem_quantizerRegion_iff, lexVoronoiQuantizer_eq_iff] at hu ⊢
  refine ⟨mem_nearestLatticePoints_iff.mpr
    ⟨L.zero_mem, fun z hzL ↦ by simpa using (ZLattice.mem_voronoiCell_iff.mp hvV) z hzL⟩,
    fun z hzN ↦ hu.2 z (hsub hzN)⟩

/-- The fundamental decision region `Ω(lexVoronoiQuantizer L)` is always convex. -/
theorem convex_quantizerRegion_lexVoronoiQuantizer {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    Convex ℝ (quantizerRegion (lexVoronoiQuantizer L)) :=
  (isBoundaryTieConsistent_lexVoronoiQuantizer L).convex_quantizerRegion
    (isMinDistQuantizer_lexVoronoiQuantizer L)

private lemma voronoiCell_smul_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    ZLattice.voronoiCell (c • L) = c • ZLattice.voronoiCell L := by
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · have hpos : 0 < -c := neg_pos.mpr hlt
    have hL : (-c) • L = c • L := by
      ext x
      simp only [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨fun ⟨w, hwL, hw⟩ ↦ ⟨-w, L.neg_mem hwL, by simpa [neg_smul, smul_neg] using hw⟩,
        fun ⟨w, hwL, hw⟩ ↦ ⟨-w, L.neg_mem hwL, by simpa [neg_smul, smul_neg] using hw⟩⟩
    rw [← hL, voronoiCell_smul L hpos]
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne',
      Set.mem_smul_set_iff_inv_smul_mem₀ hc]
    exact ⟨fun h ↦ by simpa [inv_neg, neg_smul] using ZLattice.neg_mem_voronoiCell h,
      fun h ↦ by simpa [inv_neg, neg_smul] using ZLattice.neg_mem_voronoiCell h⟩
  · exact absurd rfl hc
  · exact voronoiCell_smul L hgt

/-- Boundary-tie consistency is preserved under nonzero scalar scaling `scaleQuantizer c Q`. -/
theorem isBoundaryTieConsistent_scaleQuantizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} {Q : E → E}
    (htie : IsBoundaryTieConsistent L Q) {c : ℝ} (hc : c ≠ 0) :
    IsBoundaryTieConsistent (c • L) (scaleQuantizer c Q) := by
  intro u hu v hvV hsub
  rw [quantizerRegion_scaleQuantizer hc, Set.mem_smul_set_iff_inv_smul_mem₀ hc] at hu ⊢
  rw [voronoiCell_smul_of_ne_zero L hc, Set.mem_smul_set_iff_inv_smul_mem₀ hc] at hvV
  refine htie (c⁻¹ • u) hu (c⁻¹ • v) hvV fun w hw ↦ ?_
  rw [mem_nearestLatticePoints_iff] at hw ⊢
  have hcw : c • w ∈ nearestLatticePoints (c • L) v := by
    rw [mem_nearestLatticePoints_iff]
    refine ⟨Submodule.smul_mem_pointwise_smul w c L hw.1, fun z hz ↦ ?_⟩
    obtain ⟨z₀, hz₀L, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    have h1 : v - c • w = c • (c⁻¹ • v - w) := by rw [smul_sub, smul_inv_smul₀ hc]
    have h2 : v - c • z₀ = c • (c⁻¹ • v - z₀) := by rw [smul_sub, smul_inv_smul₀ hc]
    rw [h1, h2, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hw.2 z₀ hz₀L) (norm_nonneg c)
  have hcu := mem_nearestLatticePoints_iff.mp (hsub hcw)
  refine ⟨hw.1, fun z₀ hz₀L ↦ ?_⟩
  have hle := hcu.2 (c • z₀) (Submodule.smul_mem_pointwise_smul z₀ c L hz₀L)
  have h1 : u - c • w = c • (c⁻¹ • u - w) := by rw [smul_sub, smul_inv_smul₀ hc]
  have h2 : u - c • z₀ = c • (c⁻¹ • u - z₀) := by rw [smul_sub, smul_inv_smul₀ hc]
  rw [h1, h2, norm_smul, norm_smul] at hle
  exact le_of_mul_le_mul_left hle (norm_pos_iff.mpr hc)

end InteriorAndTieConsistency

section VoronoiCode

/-- Every minimum-distance quantizer maps `0` to `0`. -/
theorem IsMinDistQuantizer.map_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) : Q 0 = 0 := by
  have h := hQ.norm_sub_le 0 L.zero_mem
  simpa using h

/-- Every minimum-distance quantizer fixes every lattice point `y ∈ L`. -/
theorem IsMinDistQuantizer.map_mem_self {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {L : Submodule ℤ E} {Q : E → E} (hQ : IsMinDistQuantizer L Q) {y : E} (hy : y ∈ L) :
    Q y = y := by
  simpa [hQ.map_zero] using hQ.map_add_mem 0 hy

/-- The Conway-Sloane nested-lattice Voronoi code `A_r = L ∩ (r • Ω(Q))` at scale `r : ℝ`. -/
def voronoiCode {E : Type*} [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E) (Q : E → E)
    (r : ℝ) : Set E :=
  (L : Set E) ∩ (r • quantizerRegion Q)

/-- Definitional unfolding of `PaperLib.InformationTheory.voronoiCode`. -/
theorem voronoiCode_def {E : Type*} [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E) (Q : E → E)
    (r : ℝ) : voronoiCode L Q r = (L : Set E) ∩ (r • quantizerRegion Q) := by rfl

@[simp, grind =]
theorem mem_voronoiCode_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E}
    {Q : E → E} {r : ℝ} {y : E} :
    y ∈ voronoiCode L Q r ↔ y ∈ L ∧ y ∈ r • quantizerRegion Q := by exact Iff.rfl

/-- For `r ≠ 0`, `y ∈ voronoiCode L Q r` iff `y ∈ L` and `r⁻¹ • y ∈ Ω(Q)`. -/
theorem mem_voronoiCode_iff_quantizerRegion {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Submodule ℤ E} {Q : E → E} {r : ℝ} (hr : r ≠ 0) {y : E} :
    y ∈ voronoiCode L Q r ↔ y ∈ L ∧ r⁻¹ • y ∈ quantizerRegion Q := by
  rw [mem_voronoiCode_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hr]

theorem zero_mem_voronoiCode {E : Type*} [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E)
    {Q : E → E} (hQ0 : Q 0 = 0) (r : ℝ) : (0 : E) ∈ voronoiCode L Q r := by
  rw [mem_voronoiCode_iff]
  exact ⟨L.zero_mem, ⟨0, mem_quantizerRegion_iff.mpr hQ0, smul_zero r⟩⟩

/-- For any minimum-distance quantizer `Q` and `r ≥ 0`, `A_r ⊆ L ∩ (r • 𝒱(L))`. -/
theorem voronoiCode_subset_smul_voronoiCell {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {L : Submodule ℤ E} {Q : E → E}
    (hQ : IsMinDistQuantizer L Q) {r : ℝ} (hr : 0 ≤ r) :
    voronoiCode L Q r ⊆ (L : Set E) ∩ (r • ZLattice.voronoiCell L) := by
  rintro y ⟨hyL, hyr⟩
  refine ⟨hyL, ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · obtain ⟨u, -, rfl⟩ := Set.mem_smul_set.mp hyr
    rw [zero_smul]
    exact ⟨0, ZLattice.zero_mem_voronoiCell L, zero_smul ℝ (0 : E)⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne'] at hyr ⊢
    exact hQ.quantizerRegion_subset_voronoiCell hyr

/-- For any minimum-distance quantizer `Q` and `r > 0`, `L ∩ (r • interior (𝒱(L))) ⊆ A_r`. -/
theorem inter_smul_interior_voronoiCell_subset_voronoiCode {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {L : Submodule ℤ E} {Q : E → E}
    (hQ : IsMinDistQuantizer L Q) {r : ℝ} (hr : 0 < r) :
    (L : Set E) ∩ (r • interior (ZLattice.voronoiCell L)) ⊆ voronoiCode L Q r := by
  rintro y ⟨hyL, hyr⟩
  rw [mem_voronoiCode_iff_quantizerRegion hr.ne']
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne'] at hyr
  exact ⟨hyL, hQ.interior_voronoiCell_subset_quantizerRegion hyr⟩

/-- Monotonicity of `voronoiCode L Q r` in `r ≥ 0` when `Ω(Q)` is convex and contains `0`. -/
theorem voronoiCode_mono_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E}
    {Q : E → E} (hconv : Convex ℝ (quantizerRegion Q)) (h0 : (0 : E) ∈ quantizerRegion Q)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    voronoiCode L Q r₁ ⊆ voronoiCode L Q r₂ := by
  rintro y ⟨hyL, u, hu, rfl⟩
  refine ⟨hyL, ?_⟩
  rcases eq_or_lt_of_le (hr₁.trans hle) with hr₂0 | hr₂_pos
  · have hr₁0 : r₁ = 0 := le_antisymm (hle.trans hr₂0.symm.le) hr₁
    subst hr₁0 hr₂0
    exact ⟨0, h0, by simp⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr₂_pos.ne', smul_smul]
    have hcoeff : 0 ≤ r₂⁻¹ * r₁ ∧ r₂⁻¹ * r₁ ≤ 1 :=
      ⟨mul_nonneg (inv_nonneg.mpr hr₂_pos.le) hr₁,
        (inv_mul_le_iff₀ hr₂_pos).mpr (by simpa using hle)⟩
    have hcomb : (1 - r₂⁻¹ * r₁) • (0 : E) + (r₂⁻¹ * r₁) • u ∈ quantizerRegion Q :=
      hconv h0 hu (sub_nonneg.mpr hcoeff.2) hcoeff.1 (sub_add_cancel 1 _)
    simpa using hcomb

/-- Canonical representative `v - Q_{rL}(v)` of `v ∈ L` in `voronoiCode L Q r`. -/
def voronoiCodeRep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (L : Submodule ℤ E) {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (r : ℕ) [NeZero r] (v : L) : voronoiCode L Q r :=
  ⟨(v : E) - scaleQuantizer (r : ℝ) Q (v : E), by
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    have hQv : Q ((r : ℝ)⁻¹ • (v : E)) ∈ L := hQ.map_mem _
    have hsmul : (r : ℝ) • Q ((r : ℝ)⁻¹ • (v : E)) ∈ L := by
      simpa [Nat.cast_smul_eq_nsmul] using L.nsmul_mem hQv r
    rw [mem_voronoiCode_iff_quantizerRegion hr, scaleQuantizer_apply]
    refine ⟨L.sub_mem v.property hsmul, ?_⟩
    rw [mem_quantizerRegion_iff, smul_sub, inv_smul_smul₀ hr]
    exact mem_quantizerRegion_iff.mp (hQ.sub_map_mem_quantizerRegion _)⟩

/-- Canonical quotient bijection `(L ⧸ (r • L).submoduleOf L) ≃ voronoiCode L Q r` for any
lattice quantizer `Q` and positive natural `r` (`[NeZero r]`). -/
def voronoiCodeQuotientEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (L : Submodule ℤ E) {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (r : ℕ) [NeZero r] :
    (L ⧸ ((r : ℝ) • L).submoduleOf L) ≃ voronoiCode L Q r where
  toFun q := Quotient.liftOn q (voronoiCodeRep L hQ r) fun v₁ v₂ hrel ↦ by
    have hsub : v₁ - v₂ ∈ ((r : ℝ) • L).submoduleOf L :=
      (Submodule.Quotient.eq _).mp (Quotient.sound hrel)
    rw [ZLattice.mem_smul_submoduleOf_iff] at hsub
    obtain ⟨w, hw⟩ := hsub
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    have hv_diff : (v₁ : E) - (v₂ : E) = (r : ℝ) • (w : E) := by
      have h1 : (v₁ : E) - (v₂ : E) = ((v₁ - v₂ : L) : E) := by rfl
      rw [h1, ← hw, Submodule.coe_smul_of_tower, Nat.cast_smul_eq_nsmul]
    have harg : (r : ℝ)⁻¹ • (v₁ : E) = (r : ℝ)⁻¹ • (v₂ : E) + (w : E) := by
      rw [show (v₁ : E) = (v₂ : E) + (r : ℝ) • (w : E) by rw [← hv_diff]; abel,
        smul_add, inv_smul_smul₀ hr]
    ext
    simp only [voronoiCodeRep, scaleQuantizer_apply, harg, hQ.map_add_mem _ w.property, smul_add]
    calc (v₁ : E) - ((r : ℝ) • Q ((r : ℝ)⁻¹ • (v₂ : E)) + (r : ℝ) • (w : E))
        = ((v₁ : E) - (v₂ : E)) + (v₂ : E) - (r : ℝ) • Q ((r : ℝ)⁻¹ • (v₂ : E)) -
            (r : ℝ) • (w : E) := by abel
      _ = (r : ℝ) • (w : E) + (v₂ : E) - (r : ℝ) • Q ((r : ℝ)⁻¹ • (v₂ : E)) -
            (r : ℝ) • (w : E) := by rw [hv_diff]
      _ = (v₂ : E) - (r : ℝ) • Q ((r : ℝ)⁻¹ • (v₂ : E)) := by abel
  invFun y := Submodule.Quotient.mk ⟨y.val, (mem_voronoiCode_iff.mp y.property).1⟩
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk ⟨(voronoiCodeRep L hQ r v).val, _⟩ = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, ZLattice.mem_smul_submoduleOf_iff]
      refine ⟨⟨-Q ((r : ℝ)⁻¹ • (v : E)), L.neg_mem (hQ.map_mem _)⟩, ?_⟩
      ext
      simp only [voronoiCodeRep, Submodule.coe_smul_of_tower, AddSubgroupClass.coe_sub,
        scaleQuantizer_apply, ← Nat.cast_smul_eq_nsmul (R := ℝ), smul_neg, sub_sub_cancel_left]
  right_inv y := by
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    change voronoiCodeRep L hQ r ⟨y.val, _⟩ = y
    ext
    simp only [voronoiCodeRep, scaleQuantizer_apply]
    have hyreg : (r : ℝ)⁻¹ • y.val ∈ quantizerRegion Q :=
      (mem_voronoiCode_iff_quantizerRegion hr).mp y.property |>.2
    rw [mem_quantizerRegion_iff.mp hyreg, smul_zero, sub_zero]

@[simp]
theorem voronoiCodeQuotientEquiv_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (L : Submodule ℤ E) {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (r : ℕ) [NeZero r] (v : L) :
    (voronoiCodeQuotientEquiv L hQ r (Submodule.Quotient.mk v) : E) =
      (v : E) - scaleQuantizer (r : ℝ) Q (v : E) := by rfl

@[simp]
theorem voronoiCodeQuotientEquiv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (L : Submodule ℤ E) {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (r : ℕ) [NeZero r] (y : voronoiCode L Q r) :
    (voronoiCodeQuotientEquiv L hQ r).symm y =
      Submodule.Quotient.mk ⟨y.val, (mem_voronoiCode_iff.mp y.property).1⟩ := by rfl

/-- For a full discrete lattice `L` and `r ≠ 0`, `voronoiCode L Q r` is finite. -/
theorem finite_voronoiCode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q) (r : ℕ) [NeZero r] :
    Finite (voronoiCode L Q r) :=
  Finite.of_equiv _ (voronoiCodeQuotientEquiv L hQ r)

/-- Cardinality of a Voronoi code: `|A_r| = r ^ finrank ℝ E` for `r ≠ 0`. -/
theorem natCard_voronoiCode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q) (r : ℕ) [NeZero r] :
    Nat.card (voronoiCode L Q r) = r ^ Module.finrank ℝ E := by
  rw [← Nat.card_congr (voronoiCodeQuotientEquiv L hQ r),
    ZLattice.card_quotient_smul_submoduleOf L r]

/-- Basis-indexed equivalence `(ι → ZMod r) ≃ voronoiCode L Q r` via
`Module.Basis.quotientSmulEquivPiZMod`. -/
def voronoiCodeBasisEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {L : Submodule ℤ E} {Q : E → E}
    (hQ : IsLatticeQuantizer L Q) {ι : Type*} [Fintype ι] (b : Basis ι ℤ L)
    (r : ℕ) [NeZero r] :
    (ι → ZMod r) ≃ voronoiCode L Q r :=
  (b.quotientSmulEquivPiZMod r).symm.toEquiv.trans (voronoiCodeQuotientEquiv L hQ r)

end VoronoiCode

section MatrixVoronoiCodec

/-- For an invertible matrix `G` (`G.det ≠ 0`), integer coordinate combinations `z ↦ G *ᵥ z`
are injective. -/
theorem injective_toLp_mulVec_int {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.det ≠ 0) :
    Function.Injective (fun z : Fin d → ℤ ↦ WithLp.toLp 2 (G *ᵥ fun j ↦ (z j : ℝ))) := by
  intro z₁ z₂ h
  have hsub : G *ᵥ (fun j ↦ ((z₁ - z₂) j : ℝ)) = 0 := by
    ext i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
    simp only [Matrix.mulVec, dotProduct] at h0
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, Int.cast_sub, mul_sub,
      Finset.sum_sub_distrib, h0, sub_self]
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hG hsub
  exact funext fun j ↦ sub_eq_zero.mp (Int.cast_eq_zero.mp (congrFun hz j))

/-- Unique integer coordinate vector `z : Fin d → ℤ` representing `v ∈ G.euclideanColLattice`
when `G.det ≠ 0`. -/
def matrixIntCoords {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    (v : G.euclideanColLattice) : Fin d → ℤ :=
  (existsUnique_of_exists_of_unique
    ((Matrix.mem_euclideanColLattice_iff G v.val).mp v.property)
    (fun _ _ hz₁ hz₂ ↦ injective_toLp_mulVec_int hG (hz₁.trans hz₂.symm))).choose

@[simp]
theorem toLp_mulVec_matrixIntCoords {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    (v : G.euclideanColLattice) :
    WithLp.toLp 2 (G *ᵥ fun j ↦ (matrixIntCoords hG v j : ℝ)) = v.val :=
  (existsUnique_of_exists_of_unique
    ((Matrix.mem_euclideanColLattice_iff G v.val).mp v.property)
    (fun _ _ hz₁ hz₂ ↦ injective_toLp_mulVec_int hG (hz₁.trans hz₂.symm))).choose_spec.1

@[simp]
theorem matrixIntCoords_toLp_mulVec {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    (z : Fin d → ℤ) :
    matrixIntCoords hG ⟨WithLp.toLp 2 (G *ᵥ fun j ↦ (z j : ℝ)),
      (Matrix.mem_euclideanColLattice_iff G _).mpr ⟨z, rfl⟩⟩ = z :=
  injective_toLp_mulVec_int hG (toLp_mulVec_matrixIntCoords hG _)

/-- Explicit inverse-matrix formula: `(G⁻¹ *ᵥ v.1.ofLp) j = matrixIntCoords hG v j`. -/
theorem inv_mulVec_eq_matrixIntCoords {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    (v : G.euclideanColLattice) (j : Fin d) :
    (G⁻¹ *ᵥ v.val.ofLp) j = (matrixIntCoords hG v j : ℝ) := by
  have hv : v.val.ofLp = G *ᵥ fun i ↦ (matrixIntCoords hG v i : ℝ) := by
    simpa using congrArg WithLp.ofLp (toLp_mulVec_matrixIntCoords hG v).symm
  rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG),
    Matrix.one_mulVec]

/-- Conway-Sloane Voronoi decoder `b ↦ G · b - r · Q_L((G · b) / r)` mapping `(Fin d → ZMod r)`
into `A_r = G.euclideanColLattice ∩ (r • Ω(Q))`. -/
def voronoiDecode {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ℕ)
    (b : Fin d → ZMod r) : EuclideanSpace ℝ (Fin d) :=
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (G *ᵥ fun j ↦ ((b j).val : ℝ))
  u - scaleQuantizer (r : ℝ) Q u

/-- Definitional unfolding of `PaperLib.InformationTheory.voronoiDecode`. -/
theorem voronoiDecode_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ℕ)
    (b : Fin d → ZMod r) :
    voronoiDecode G Q r b =
      WithLp.toLp 2 (G *ᵥ fun j ↦ ((b j).val : ℝ)) -
        scaleQuantizer (r : ℝ) Q (WithLp.toLp 2 (G *ᵥ fun j ↦ ((b j).val : ℝ))) := by rfl

private lemma voronoiDecode_of_intCoords {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ) [NeZero r]
    (z : Fin d → ℤ) :
    voronoiDecode G Q r (fun j ↦ (z j : ZMod r)) =
      WithLp.toLp 2 (G *ᵥ fun j ↦ (z j : ℝ)) -
        scaleQuantizer (r : ℝ) Q (WithLp.toLp 2 (G *ᵥ fun j ↦ (z j : ℝ))) := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (G *ᵥ fun j ↦ (z j : ℝ))
  have hmod : ∀ j : Fin d, ∃ k : ℤ, ((z j : ZMod r).val : ℤ) - z j = (r : ℤ) * k := by
    intro j
    have heq : (((z j : ZMod r).val : ℤ) : ZMod r) = (z j : ZMod r) := by simp
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at heq
    exact heq
  choose k hk using hmod
  let u : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (G *ᵥ fun j ↦ (((z j : ZMod r).val : ℤ) : ℝ))
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (G *ᵥ fun j ↦ (k j : ℝ))
  have hwL : w ∈ G.euclideanColLattice :=
    (Matrix.mem_euclideanColLattice_iff G w).mpr ⟨k, rfl⟩
  have hu_eq : u = v + (r : ℝ) • w := by
    ext i
    simp only [u, v, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hkj : (((z j : ZMod r).val : ℤ) : ℝ) = (z j : ℝ) + (r : ℝ) * (k j : ℝ) := by
      exact_mod_cast (by linarith [hk j] : ((z j : ZMod r).val : ℤ) = z j + (r : ℤ) * k j)
    rw [hkj]
    ring
  have hu_def : WithLp.toLp 2 (G *ᵥ fun j ↦ (((z j : ZMod r).val : ℕ) : ℝ)) = u := by
    ext i; simp [u]
  rw [voronoiDecode_def, hu_def, hu_eq, scaleQuantizer_apply, scaleQuantizer_apply,
    smul_add, inv_smul_smul₀ hr, hQ.map_add_mem _ hwL, smul_add]
  abel

/-- Every output of `voronoiDecode G Q r` lies in `voronoiCode G.euclideanColLattice Q r`. -/
theorem voronoiDecode_mem_voronoiCode {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ) [NeZero r]
    (b : Fin d → ZMod r) :
    voronoiDecode G Q r b ∈ voronoiCode G.euclideanColLattice Q r := by
  let v : G.euclideanColLattice :=
    ⟨WithLp.toLp 2 (G *ᵥ fun j ↦ ((b j).val : ℝ)),
      (Matrix.mem_euclideanColLattice_iff G _).mpr ⟨fun j ↦ ((b j).val : ℤ), by simp⟩⟩
  exact (voronoiCodeRep G.euclideanColLattice hQ r v).property

/-- Conway-Sloane Voronoi encoder `x ↦ [G⁻¹ · Q_L(x)] mod r`. -/
def voronoiEncode {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ZMod r :=
  fun j ↦ (matrixIntCoords hG ⟨Q x, hQ.map_mem x⟩ j : ZMod r)

/-- Definitional unfolding of `PaperLib.InformationTheory.voronoiEncode`. -/
theorem voronoiEncode_def {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    (Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    voronoiEncode hG Q hQ r x =
      fun j ↦ (matrixIntCoords hG ⟨Q x, hQ.map_mem x⟩ j : ZMod r) := by rfl

/-- Decoding an encoded vector `voronoiEncode hG Q hQ r x` yields `Q x - Q_{rL}(Q x)`. -/
theorem voronoiDecode_voronoiEncode_eq {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ) [NeZero r]
    (x : EuclideanSpace ℝ (Fin d)) :
    voronoiDecode G Q r (voronoiEncode hG Q hQ r x) =
      Q x - scaleQuantizer (r : ℝ) Q (Q x) := by
  have hz := toLp_mulVec_matrixIntCoords hG ⟨Q x, hQ.map_mem x⟩
  rw [voronoiEncode_def, voronoiDecode_of_intCoords G hQ r, hz]

/-- No-overload characterization of the single-layer Voronoi codec:
`voronoiDecode G Q r (voronoiEncode hG Q hQ r x) = Q x` iff
`Q x ∈ voronoiCode G.euclideanColLattice Q r`. -/
theorem voronoiDecode_voronoiEncode_eq_iff {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ) [NeZero r]
    (x : EuclideanSpace ℝ (Fin d)) :
    voronoiDecode G Q r (voronoiEncode hG Q hQ r x) = Q x ↔
      Q x ∈ voronoiCode G.euclideanColLattice Q r := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [voronoiDecode_voronoiEncode_eq hG hQ r x, mem_voronoiCode_iff_quantizerRegion hr,
    scaleQuantizer_apply, sub_eq_self, smul_eq_zero, or_iff_right hr, mem_quantizerRegion_iff]
  exact ⟨fun h0 ↦ ⟨hQ.map_mem x, h0⟩, fun h ↦ h.2⟩

/-- Injectivity of `voronoiDecode G Q r` when `G.det ≠ 0` and `r ≠ 0`. -/
theorem voronoiDecode_injective {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ) [NeZero r] :
    Function.Injective (voronoiDecode G Q r) := by
  intro b₁ b₂ hdec
  set u₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (G *ᵥ fun j ↦ ((b₁ j).val : ℝ))
  set u₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (G *ᵥ fun j ↦ ((b₂ j).val : ℝ))
  have hdiff : u₁ - u₂ = (r : ℝ) • (Q ((r : ℝ)⁻¹ • u₁) - Q ((r : ℝ)⁻¹ • u₂)) := by
    have h1 : u₁ - (r : ℝ) • Q ((r : ℝ)⁻¹ • u₁) = u₂ - (r : ℝ) • Q ((r : ℝ)⁻¹ • u₂) := hdec
    rw [smul_sub]
    calc u₁ - u₂ = (u₁ - (r : ℝ) • Q ((r : ℝ)⁻¹ • u₁)) + (r : ℝ) • Q ((r : ℝ)⁻¹ • u₁) - u₂ := by
          abel
      _ = (u₂ - (r : ℝ) • Q ((r : ℝ)⁻¹ • u₂)) + (r : ℝ) • Q ((r : ℝ)⁻¹ • u₁) - u₂ := by
          rw [h1]
      _ = (r : ℝ) • Q ((r : ℝ)⁻¹ • u₁) - (r : ℝ) • Q ((r : ℝ)⁻¹ • u₂) := by abel
  let qdiff : G.euclideanColLattice :=
    ⟨Q ((r : ℝ)⁻¹ • u₁) - Q ((r : ℝ)⁻¹ • u₂),
      G.euclideanColLattice.sub_mem (hQ.map_mem _) (hQ.map_mem _)⟩
  let k : Fin d → ℤ := matrixIntCoords hG qdiff
  have hdiff_lat : u₁ - u₂ = WithLp.toLp 2 (G *ᵥ fun j ↦ ((r : ℤ) * k j : ℝ)) := by
    rw [hdiff]
    have hq : qdiff.val = WithLp.toLp 2 (G *ᵥ fun j ↦ (k j : ℝ)) :=
      (toLp_mulVec_matrixIntCoords hG qdiff).symm
    change (r : ℝ) • qdiff.val = _
    rw [hq]
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hu_sub :
      u₁ - u₂ = WithLp.toLp 2 (G *ᵥ fun j ↦ ((((b₁ j).val : ℤ) - ((b₂ j).val : ℤ)) : ℝ)) := by
    ext i
    simp only [u₁, u₂, PiLp.sub_apply, Matrix.mulVec, dotProduct,
      Finset.sum_sub_distrib, Int.cast_natCast, mul_sub]
  have hcoords : (fun j : Fin d ↦ ((b₁ j).val : ℤ) - ((b₂ j).val : ℤ)) =
      fun j ↦ (r : ℤ) * k j :=
    injective_toLp_mulVec_int hG (by simpa using hu_sub.symm.trans hdiff_lat)
  ext j
  have hj := congrFun hcoords j
  have hmod : (((b₁ j).val : ℤ) - ((b₂ j).val : ℤ) : ZMod r) = 0 := by
    rw [← Int.cast_sub, hj, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  simpa [sub_eq_zero] using hmod

/-- The range of `voronoiDecode G Q r` equals `voronoiCode G.euclideanColLattice Q r`. -/
theorem range_voronoiDecode {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ) [NeZero r] :
    Set.range (voronoiDecode G Q r) = voronoiCode G.euclideanColLattice Q r := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨b, rfl⟩
    exact voronoiDecode_mem_voronoiCode G hQ r b
  · obtain ⟨z, hz⟩ := (Matrix.mem_euclideanColLattice_iff G y).mp hy.1
    refine ⟨fun j ↦ (z j : ZMod r), ?_⟩
    rw [voronoiDecode_of_intCoords G hQ r z, hz, scaleQuantizer_apply]
    have hyreg : (r : ℝ)⁻¹ • y ∈ quantizerRegion Q :=
      (mem_voronoiCode_iff_quantizerRegion hr).mp hy |>.2
    rw [mem_quantizerRegion_iff.mp hyreg, smul_zero, sub_zero]

/-- Explicit matrix-coordinate equivalence
`(Fin d → ZMod r) ≃ voronoiCode G.euclideanColLattice Q r` given by `voronoiDecode G Q r`. -/
def voronoiCodeMatrixEquiv {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ) [NeZero r] :
    (Fin d → ZMod r) ≃ voronoiCode G.euclideanColLattice Q r :=
  Equiv.ofBijective
    (fun b ↦ ⟨voronoiDecode G Q r b, voronoiDecode_mem_voronoiCode G hQ r b⟩)
    ⟨fun b₁ b₂ h ↦ voronoiDecode_injective hG hQ r (congrArg Subtype.val h),
      fun ⟨y, hy⟩ ↦ by
        obtain ⟨b, hb⟩ := (range_voronoiDecode G hQ r).symm.subset hy
        exact ⟨b, Subtype.ext hb⟩⟩

@[simp]
theorem voronoiCodeMatrixEquiv_apply {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0)
    {Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hQ : IsLatticeQuantizer G.euclideanColLattice Q) (r : ℕ) [NeZero r]
    (b : Fin d → ZMod r) :
    (voronoiCodeMatrixEquiv hG hQ r b : EuclideanSpace ℝ (Fin d)) = voronoiDecode G Q r b := by rfl

end MatrixVoronoiCodec

end PaperLib.InformationTheory
