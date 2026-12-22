/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Conjecture
public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Projection

import PaperLib.Analysis.HarmonicAnalysis.MultilinearRestriction.CubeProjection
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Parabolic Slab Extension Estimates and Bandlimited $L^p$ Regularity

Bandlimited $L^p$ regularity on `EuclideanSpace ℝ (Fin d)`, unit-cube tiling extension bounds on
the symmetric horizontal box `hpHorizBox m N = [-N, N]^m`, the measure-preserving vertical
parabolic shear `hpVertShearEquiv v`, and the parabolic slab extension bound
`eLpNorm_le_of_fourier_support_slab` for functions whose Fourier transform is supported in an
`L R⁻¹`-thickened parabolic slab above `[-N, N]^m`.

## Main declarations

* `MeasureTheory.memLp_of_hasFourierSupport_isBounded`: every `L²` function with bounded
  measurable Fourier support belongs to `L^p` for all `2 ≤ p ≤ ∞`.
* `MeasureTheory.hpHorizBox`, `MeasureTheory.hpHorizBox_def`, `MeasureTheory.mem_hpHorizBox_iff`,
  `MeasureTheory.isCompact_hpHorizBox`, `MeasureTheory.measurableSet_hpHorizBox`: symmetric
  horizontal frequency box `[-N, N]^m`.
* `MeasureTheory.eLpNorm_hpExtOn_hpHorizBox_le`: parabolic extension bound on `hpHorizBox m N`
  with constant `(2 * N)^m * C_rest` obtained by tiling with unit cubes.
* `MeasureTheory.hpVertShearEquiv`, `MeasureTheory.measurePreserving_hpVertShearEquiv`:
  measure-preserving parabolic shear `(ξ', t) ↦ (ξ', Q_v(ξ') + t)`.
* `MeasureTheory.eLpNorm_le_of_fourier_support_slab`: `L^q` bound (`1 < q`) for functions
  Fourier-supported in a parabolic slab of thickness `2 L R⁻¹` over `[-N, N]^m`.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Pointwise

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Bandlimited $L^p$ regularity -/

section BandlimitedRegularity

/-- Every `L²` function on `EuclideanSpace ℝ (Fin d)` whose Fourier transform vanishes almost
everywhere outside a bounded measurable set `S` automatically belongs to `L^p` for every
`2 ≤ p ≤ ∞`. -/
theorem memLp_of_hasFourierSupport_isBounded {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hSbd : Bornology.IsBounded S) {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hF : HasFourierSupport S F) :
    MemLp F p volume := by
  have hproj : freqProj S hS F = F := freqProj_eq_self_of_hasFourierSupport hS hF
  have htop : MemLp F ∞ volume := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable F)
      (∫ ξ in S, ‖⇑(𝓕 F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖) ?_
    filter_upwards [freqProj_integral_repr_of_isBounded hS hSbd F] with x hx
    rw [show ⇑F x = ⇑(freqProj S hS F) x by rw [hproj], hx]
    calc ‖∫ ξ in S, 𝐞 ⟪x, ξ⟫ • ⇑(𝓕 F : Lp ℂ 2 volume) ξ‖
        ≤ ∫ ξ in S, ‖𝐞 ⟪x, ξ⟫ • ⇑(𝓕 F : Lp ℂ 2 volume) ξ‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ in S, ‖⇑(𝓕 F : Lp ℂ 2 volume) ξ‖ := by simp [Circle.norm_smul]
  exact MemLp.of_le_of_le (Lp.memLp F) htop two_ne_zero hp2 le_top

end BandlimitedRegularity

/-! ### Horizontal box tiling and parabolic slab extension bound -/

section SlabExtensionBound

private theorem eLpNorm_rpow_ofReal_eq_lintegral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {q : ℝ} (hq : 0 < q)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal q) μ ^ q = ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hf, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one]

/-- The symmetric horizontal frequency box `[-N, N]^m` in `EuclideanSpace ℝ (Fin m)`. -/
def hpHorizBox (m N : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {ξ' : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, ξ' i ∈ Set.Icc (-(N : ℝ)) (N : ℝ)}

theorem hpHorizBox_def (m N : ℕ) :
    hpHorizBox m N =
      {ξ' : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, ξ' i ∈ Set.Icc (-(N : ℝ)) (N : ℝ)} := by
  unfold hpHorizBox; rfl

@[simp, grind =]
theorem mem_hpHorizBox_iff {m N : ℕ} {ξ' : EuclideanSpace ℝ (Fin m)} :
    ξ' ∈ hpHorizBox m N ↔ ∀ i : Fin m, ξ' i ∈ Set.Icc (-(N : ℝ)) (N : ℝ) := by
  rw [hpHorizBox_def]; rfl

private theorem hpHorizBox_eq_closedCube (m N : ℕ) :
    hpHorizBox m N = closedCube (0 : EuclideanSpace ℝ (Fin m)) (N : ℝ) := by
  ext ξ'; simp only [mem_hpHorizBox_iff, mem_closedCube_iff, PiLp.zero_apply, sub_zero, abs_le]
  rfl

/-- The symmetric horizontal box `hpHorizBox m N` is compact. -/
theorem isCompact_hpHorizBox (m N : ℕ) : IsCompact (hpHorizBox m N) := by
  rw [hpHorizBox_eq_closedCube]; exact isCompact_closedCube _ _

/-- The symmetric horizontal box `hpHorizBox m N` is Borel measurable. -/
theorem measurableSet_hpHorizBox (m N : ℕ) : MeasurableSet (hpHorizBox m N) :=
  (isCompact_hpHorizBox m N).measurableSet

private theorem volume_coord_eq_zero {d : ℕ} (j : Fin d) (a : ℝ) :
    volume {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} = 0 := by
  classical
  have hmeas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    show (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' {ξ : EuclideanSpace ℝ (Fin d) | ξ j = a} =
      Set.univ.pi fun i : Fin d ↦ if i = j then ({a} : Set ℝ) else Set.univ by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
      exact ⟨fun h i ↦ by by_cases hi : i = j <;> simp [hi, h], fun h ↦ by simpa using h j⟩,
    volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private def hpIntShift {m : ℕ} (z : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ (z i : ℝ)

private def hpHalfOpenCube {m : ℕ} (z : Fin m → ℤ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {ξ' : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, ξ' i ∈ Set.Ico (z i : ℝ) ((z i : ℝ) + 1)}

private theorem measurableSet_hpHalfOpenCube {m : ℕ} (z : Fin m → ℤ) :
    MeasurableSet (hpHalfOpenCube z) := by
  rw [show hpHalfOpenCube z = ⋂ i : Fin m,
      (fun ξ' : EuclideanSpace ℝ (Fin m) ↦ ξ' i) ⁻¹' Set.Ico (z i : ℝ) ((z i : ℝ) + 1) by
    ext; simp [hpHalfOpenCube]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable

private theorem hpHalfOpenCube_ae_eq_vadd {m : ℕ} (z : Fin m → ℤ) :
    hpHalfOpenCube z =ᵐ[volume] hpIntShift z +ᵥ hpUnitCube m := by
  have hsub : hpHalfOpenCube z ⊆ hpIntShift z +ᵥ hpUnitCube m := fun ξ' hξ' ↦
    ⟨ξ' - hpIntShift z, fun i ↦ by
      have hi := Set.mem_Ico.mp (hξ' i)
      simp only [WithLp.ofLp_sub, Pi.sub_apply, hpIntShift, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩, by simp⟩
  refine ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null (t := ⋃ i : Fin m, {ξ' : EuclideanSpace ℝ (Fin m) | ξ' i = (z i : ℝ) + 1})
      ?_ (measure_iUnion_null fun i ↦ volume_coord_eq_zero i ((z i : ℝ) + 1))⟩
  rintro ξ' ⟨⟨η', hη', rfl⟩, hnot⟩
  simp only [hpHalfOpenCube, Set.mem_ofPred_eq, not_forall, vadd_eq_add, WithLp.ofLp_add,
    Pi.add_apply, hpIntShift, Set.mem_Ico] at hnot ⊢
  obtain ⟨i, hi⟩ := hnot; have hηi := Set.mem_Icc.mp (hη' i)
  exact Set.mem_iUnion.mpr ⟨i, by
    by_contra hne; exact hi ⟨by linarith [hηi.1], lt_of_le_of_ne (by linarith [hηi.2]) hne⟩⟩

/-- Parabolic extension bound on the symmetric box `hpHorizBox m N` obtained by decomposing into
`(2 * N)^m` unit-cube translates and applying `isHpExtensionBoundOn_vadd_iff`. -/
theorem eLpNorm_hpExtOn_hpHorizBox_le {m N : ℕ} {v : Fin m → ℝ}
    {q : ℝ} (hq1 : 1 ≤ q) {C_rest : ℝ≥0}
    (hExt : ∀ g : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn g (hpUnitCube m) volume →
      eLpNorm (hpExt v g) (ENNReal.ofReal q) volume ≤
        (C_rest : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) (volume.restrict (hpUnitCube m)))
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : IntegrableOn f (hpHorizBox m N) volume) :
    eLpNorm (hpExtOn (hpHorizBox m N) v f) (ENNReal.ofReal q) volume ≤
      (((2 * N) ^ m * C_rest : ℝ≥0) : ℝ≥0∞) *
        eLpNorm f (ENNReal.ofReal q) (volume.restrict (hpHorizBox m N)) := by
  classical
  let κ : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦
    Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)
  have hκ_card : κ.card = (2 * N) ^ m := by
    rw [Fintype.card_piFinset, show (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).card = 2 * N by
      rw [Int.card_Icc, show (N : ℤ) - 1 + 1 - -(N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]]; simp
  let Uopen : Set (EuclideanSpace ℝ (Fin m)) := ⋃ z ∈ κ, hpHalfOpenCube z
  have hUopen_eq : Uopen = {ξ' : EuclideanSpace ℝ (Fin m) |
      ∀ i : Fin m, ξ' i ∈ Set.Ico (-(N : ℝ)) (N : ℝ)} := by
    ext ξ'; simp only [Uopen, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨z, hz, hξ'⟩ i ↦ ?_, fun hξ' ↦ ?_⟩
    · have hzi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
      have hci := Set.mem_Ico.mp (hξ' i)
      exact ⟨(by exact_mod_cast hzi.1 : -(N : ℝ) ≤ z i).trans hci.1,
        hci.2.trans_le (by exact_mod_cast (by omega : z i + 1 ≤ (N : ℤ)))⟩
    · refine ⟨fun i ↦ ⌊ξ' i⌋, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_,
        fun i ↦ ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
      have hi := Set.mem_Ico.mp (hξ' i)
      exact ⟨Int.le_floor.mpr (by exact_mod_cast hi.1),
        Int.le_sub_one_of_lt (Int.floor_lt.mpr (by exact_mod_cast hi.2))⟩
  have hUopen_sub : Uopen ⊆ hpHorizBox m N := by
    rw [hUopen_eq]; exact fun _ hξ' i ↦ Set.Ico_subset_Icc_self (hξ' i)
  have hUopen_ae : Uopen =ᵐ[volume] hpHorizBox m N := by
    refine ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hUopen_sub, measure_empty],
      measure_mono_null (t := ⋃ i : Fin m, {ξ' : EuclideanSpace ℝ (Fin m) | ξ' i = (N : ℝ)})
        ?_ (measure_iUnion_null fun i ↦ volume_coord_eq_zero i (N : ℝ))⟩
    rw [hUopen_eq]; rintro ξ' ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, not_forall] at h2
    obtain ⟨i, hi⟩ := h2; have h1i := Set.mem_Icc.mp (mem_hpHorizBox_iff.mp h1 i)
    exact Set.mem_iUnion.mpr ⟨i, by by_contra hne; exact hi ⟨h1i.1, lt_of_le_of_ne h1i.2 hne⟩⟩
  have hdisj : Set.Pairwise (κ : Set (Fin m → ℤ))
      (fun z₁ z₂ ↦ Disjoint (hpHalfOpenCube z₁) (hpHalfOpenCube z₂)) := by
    intro z₁ _ z₂ _ hne; rw [Set.disjoint_left]; intro ξ' h1 h2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h1i := Set.mem_Ico.mp (h1 i); have h2i := Set.mem_Ico.mp (h2 i)
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · linarith [show (z₁ i : ℝ) + 1 ≤ (z₂ i : ℝ) by exact_mod_cast hlt]
    · linarith [show (z₂ i : ℝ) + 1 ≤ (z₁ i : ℝ) by exact_mod_cast hlt]
  have hvadd_sub : ∀ z ∈ κ, hpIntShift z +ᵥ hpUnitCube m ⊆ hpHorizBox m N := by
    rintro z hz _ ⟨η', hη', rfl⟩ i
    have hzi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i); have hηi := Set.mem_Icc.mp (hη' i)
    simp only [vadd_eq_add, WithLp.ofLp_add, Pi.add_apply, hpIntShift, Set.mem_Icc]
    have : -(N : ℝ) ≤ (z i : ℝ) := by exact_mod_cast hzi.1
    have : (z i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : z i + 1 ≤ (N : ℤ))
    exact ⟨by linarith, by linarith⟩
  have hsum_pt : hpExtOn (hpHorizBox m N) v f =
      ∑ z ∈ κ, hpExtOn (hpIntShift z +ᵥ hpUnitCube m) v f := by
    ext x
    have hint_box : IntegrableOn (fun ξ' ↦ Real.fourierChar ⟪x, hpLift v ξ'⟫ • f ξ')
        (hpHorizBox m N) volume := by
      have hc : Continuous fun ξ' ↦ (Real.fourierChar ⟪x, hpLift v ξ'⟫ : ℂ) :=
        continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner (continuous_hpLift v)))
      refine hf.norm.mono' ?_ (ae_of_all _ fun _ ↦ by simp [Circle.norm_smul])
      exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
    rw [Finset.sum_apply, hpExtOn_def, ← setIntegral_congr_set hUopen_ae,
      integral_biUnion_finset κ (fun z _ ↦ measurableSet_hpHalfOpenCube z) hdisj
        (fun z hz ↦ hint_box.mono_set ((Set.subset_biUnion_of_mem hz).trans hUopen_sub))]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [setIntegral_congr_set (hpHalfOpenCube_ae_eq_vadd z), ← hpExtOn_def]
  have hvadd_bound : ∀ z ∈ κ,
      eLpNorm (hpExtOn (hpIntShift z +ᵥ hpUnitCube m) v f) (ENNReal.ofReal q) volume ≤
        (C_rest : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal q) (volume.restrict (hpHorizBox m N)) := by
    intro z hz
    have hemb := (MeasurableEquiv.addLeft (hpIntShift z)).measurableEmbedding
    have hmp : MeasurePreserving (fun ζ' : EuclideanSpace ℝ (Fin m) ↦ hpIntShift z + ζ')
        (volume.restrict (hpUnitCube m)) (volume.restrict (hpIntShift z +ᵥ hpUnitCube m)) := by
      rw [← show (fun ζ' : EuclideanSpace ℝ (Fin m) ↦ hpIntShift z + ζ') '' hpUnitCube m =
          hpIntShift z +ᵥ hpUnitCube m by
        ext ξ'; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, eq_comm]]
      exact (measurePreserving_add_left volume (hpIntShift z)).restrict_image_emb hemb
        (hpUnitCube m)
    rw [eLpNorm_hpExtOn_vadd]
    refine (hExt _ ((hmp.integrable_comp_emb hemb).mpr (hf.mono_set (hvadd_sub z hz)))).trans ?_
    have hmap_eq : eLpNorm (f ∘ fun ζ' : EuclideanSpace ℝ (Fin m) ↦ hpIntShift z + ζ')
        (ENNReal.ofReal q) (volume.restrict (hpUnitCube m)) =
        eLpNorm f (ENNReal.ofReal q) (volume.restrict (hpIntShift z +ᵥ hpUnitCube m)) := by
      rw [← hmp.map_eq]; exact (MeasurableEmbedding.eLpNorm_map_measure hemb).symm
    rw [hmap_eq]; gcongr; exact hvadd_sub z hz
  rw [hsum_pt]
  calc eLpNorm (∑ z ∈ κ, hpExtOn (hpIntShift z +ᵥ hpUnitCube m) v f) (ENNReal.ofReal q) volume
      ≤ ∑ z ∈ κ, eLpNorm (hpExtOn (hpIntShift z +ᵥ hpUnitCube m) v f) (ENNReal.ofReal q) volume :=
        eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hq1)
    _ ≤ ∑ _z ∈ κ, (C_rest : ℝ≥0∞) *
          eLpNorm f (ENNReal.ofReal q) (volume.restrict (hpHorizBox m N)) :=
        Finset.sum_le_sum hvadd_bound
    _ = (((2 * N) ^ m * C_rest : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f (ENNReal.ofReal q) (volume.restrict (hpHorizBox m N)) := by
        simp [hκ_card, mul_assoc]

private def hpVertShearProdEquiv {m : ℕ} (v : Fin m → ℝ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) ≃ᵐ (EuclideanSpace ℝ (Fin m) × ℝ) where
  toFun p := (p.1, hpQuadForm v p.1 + p.2)
  invFun p := (p.1, p.2 - hpQuadForm v p.1)
  left_inv p := Prod.ext rfl (by simp)
  right_inv p := Prod.ext rfl (by simp)
  measurable_toFun := measurable_fst.prodMk
    (((measurable_hpQuadForm v).comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk
    (measurable_snd.sub ((measurable_hpQuadForm v).comp measurable_fst))

private theorem measurePreserving_hpVertShearProdEquiv {m : ℕ} (v : Fin m → ℝ) :
    MeasurePreserving (hpVertShearProdEquiv v) (volume.prod volume) (volume.prod volume) := by
  refine ⟨(hpVertShearProdEquiv v).measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (hpVertShearProdEquiv v).measurable hs,
    ← lintegral_indicator_one (hs.preimage (hpVertShearProdEquiv v).measurable),
    ← lintegral_indicator_one hs]
  have hm1 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      s.indicator (1 : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞) (hpVertShearProdEquiv v p))
      (volume.prod volume) :=
    (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
      (hpVertShearProdEquiv v).measurable).aemeasurable
  have hm2 : AEMeasurable (s.indicator (1 : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞))
      (volume.prod volume) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).aemeasurable
  change (∫⁻ p, s.indicator (1 : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞)
      (hpVertShearProdEquiv v p) ∂(volume.prod volume)) = _
  rw [lintegral_prod _ hm1, lintegral_prod _ hm2]
  exact lintegral_congr fun ξ' ↦ lintegral_add_left_eq_self
    (fun τ ↦ s.indicator (1 : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞) (ξ', τ)) (hpQuadForm v ξ')

/-- Measurable vertical parabolic shear equivalence `(ξ', t) ↦ hpSnoc ξ' (hpQuadForm v ξ' + t)`. -/
def hpVertShearEquiv {m : ℕ} (v : Fin m → ℝ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  (hpVertShearProdEquiv v).trans (hpSnocMeasEquiv m).symm

@[simp, grind =]
theorem hpVertShearEquiv_apply {m : ℕ} (v : Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    hpVertShearEquiv v p = hpSnoc p.1 (hpQuadForm v p.1 + p.2) := by
  unfold hpVertShearEquiv; rfl

@[simp, grind =]
theorem hpVertShearEquiv_symm_apply {m : ℕ} (v : Fin m → ℝ)
    (ζ : EuclideanSpace ℝ (Fin (m + 1))) :
    (hpVertShearEquiv v).symm ζ =
      (hpHorizProj ζ, hpLastCoord ζ - hpQuadForm v (hpHorizProj ζ)) := by
  unfold hpVertShearEquiv; rfl

/-- The vertical parabolic shear `hpVertShearEquiv v` preserves Lebesgue measure. -/
theorem measurePreserving_hpVertShearEquiv {m : ℕ} (v : Fin m → ℝ) :
    MeasurePreserving (hpVertShearEquiv v) (volume.prod volume) volume :=
  (measurePreserving_hpSnocMeasEquiv m).symm.comp (measurePreserving_hpVertShearProdEquiv v)

private theorem continuous_hpExtOn_slice {m N : ℕ} (v : Fin m → ℝ)
    {W : EuclideanSpace ℝ (Fin (m + 1)) → ℂ} (hW_cont : Continuous W)
    {B : ℝ} (hW_bdd : ∀ ζ, ‖W ζ‖ ≤ B) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      hpExtOn (hpHorizBox m N) v (fun ξ' ↦ W (hpSnoc ξ' (hpQuadForm v ξ' + p.1))) p.2 := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      hpExtOn (hpHorizBox m N) v (fun ξ' ↦ W (hpSnoc ξ' (hpQuadForm v ξ' + p.1))) p.2) =
      fun p ↦ ∫ ξ' in hpHorizBox m N, (Real.fourierChar ⟪p.2, hpLift v ξ'⟫ : ℂ) *
        W (hpSnoc ξ' (hpQuadForm v ξ' + p.1)) by ext p; simp [hpExtOn_def, Circle.smul_def]]
  refine continuous_of_dominated (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))).restrict
      (hpHorizBox m N))
    (bound := fun _ ↦ B) (fun p ↦ ?_) (fun p ↦ ae_of_all _ fun ξ' ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul]; exact hW_bdd _)
    (integrableOn_const (hs := (isCompact_hpHorizBox m N).measure_lt_top.ne))
    (ae_of_all _ fun ξ' ↦ ?_)
  · exact ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner (continuous_hpLift v)))).mul (hW_cont.comp (continuous_hpSnoc.comp
        (continuous_id.prodMk ((continuous_hpQuadForm v).add continuous_const))))
      ).aestronglyMeasurable
  · exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_snd.inner continuous_const))).mul
      (hW_cont.comp (continuous_hpSnoc.comp
        (continuous_const.prodMk (continuous_const.add continuous_fst))))

private theorem slab_fourier_repr {m N : ℕ} {v : Fin m → ℝ} {L R : ℝ}
    {H : EuclideanSpace ℝ (Fin (m + 1)) → ℂ} (hH_cont : Continuous H) (hH_int : Integrable H volume)
    (hFH_int : Integrable (𝓕 H) volume)
    (hFH_supp : ∀ ζ : EuclideanSpace ℝ (Fin (m + 1)),
      ¬ ((∀ i : Fin m, hpHorizProj ζ i ∈ Set.Icc (-(N : ℝ)) (N : ℝ)) ∧
          |hpLastCoord ζ - hpQuadForm v (hpHorizProj ζ)| ≤ L * R⁻¹) → 𝓕 H ζ = 0)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    H x = ∫ t in Set.Icc (-L * R⁻¹) (L * R⁻¹), Real.fourierChar (hpLastCoord x * t) •
      hpExtOn (hpHorizBox m N) v (fun ξ' ↦ 𝓕 H (hpSnoc ξ' (hpQuadForm v ξ' + t))) x := by
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      Real.fourierChar ⟪hpVertShearEquiv v p, x⟫ • 𝓕 H (hpVertShearEquiv v p))
      (volume.prod volume) := by
    have hc : Continuous fun ζ : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (Real.fourierChar ⟪ζ, x⟫ : ℂ) * 𝓕 H ζ :=
      (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))).mul hH_int.continuous_fourier
    exact ((measurePreserving_hpVertShearEquiv v).integrable_comp_emb
      (hpVertShearEquiv v).measurableEmbedding).mpr
        (hFH_int.norm.mono'
          (by simpa only [Circle.smul_def, smul_eq_mul] using hc.aestronglyMeasurable)
          (ae_of_all _ fun _ ↦ by simp))
  have hinner_split : ∀ (ξ' : EuclideanSpace ℝ (Fin m)) (t : ℝ),
      Real.fourierChar ⟪hpSnoc ξ' (hpQuadForm v ξ' + t), x⟫ •
        𝓕 H (hpSnoc ξ' (hpQuadForm v ξ' + t)) =
        Real.fourierChar (hpLastCoord x * t) •
        (Real.fourierChar ⟪x, hpLift v ξ'⟫ • 𝓕 H (hpSnoc ξ' (hpQuadForm v ξ' + t))) := fun ξ' t ↦ by
    have hip : ⟪hpSnoc ξ' (hpQuadForm v ξ' + t), x⟫ = hpLastCoord x * t + ⟪x, hpLift v ξ'⟫ := by
      conv_lhs => rw [← hpSnoc_hpHorizProj_hpLastCoord x, real_inner_comm]
      conv_rhs =>
        rw [← hpSnoc_hpHorizProj_hpLastCoord x, hpLift_def, inner_hpSnoc, hpLastCoord_hpSnoc]
      rw [inner_hpSnoc]; ring
    rw [hip, Real.fourierChar.map_add_eq_mul, smul_smul]
  rw [(congrFun (hH_cont.fourierInv_fourier_eq hH_int hFH_int) x).symm, Real.fourierInv_eq,
    ← (measurePreserving_hpVertShearEquiv v).integral_comp
      (hpVertShearEquiv v).measurableEmbedding,
    integral_prod_symm _ hprod_int]
  have hslice_eq : ∀ t : ℝ,
      (∫ ξ' : EuclideanSpace ℝ (Fin m),
        Real.fourierChar ⟪hpVertShearEquiv v (ξ', t), x⟫ • 𝓕 H (hpVertShearEquiv v (ξ', t))) =
      Real.fourierChar (hpLastCoord x * t) •
        hpExtOn (hpHorizBox m N) v (fun ξ' ↦ 𝓕 H (hpSnoc ξ' (hpQuadForm v ξ' + t))) x :=
    fun t ↦ by
      simp only [hpVertShearEquiv_apply, hinner_split, Circle.smul_def, smul_eq_mul]
      rw [integral_const_mul, hpExtOn_def]; congr 1; symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ' hξ' ↦ ?_
      have h0 : 𝓕 H (hpSnoc ξ' (hpQuadForm v ξ' + t)) = 0 := by
        refine hFH_supp _ fun ⟨h1, _⟩ ↦ hξ' (mem_hpHorizBox_iff.mpr fun i ↦ ?_)
        simpa only [hpHorizProj_hpSnoc] using h1 i
      simp [h0]
  simp_rw [hslice_eq]; symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  have hw0 : (fun ξ' : EuclideanSpace ℝ (Fin m) ↦ 𝓕 H (hpSnoc ξ' (hpQuadForm v ξ' + t))) = 0 := by
    ext ξ'; refine hFH_supp _ fun ⟨_, h2⟩ ↦ ht ?_
    simp only [hpHorizProj_hpSnoc, hpLastCoord_hpSnoc, add_sub_cancel_left, abs_le] at h2
    exact ⟨by linarith [h2.1], h2.2⟩
  simp [hw0]

/-- **Parabolic Slab Extension Bound:** for `1 < q`, if `H : ℝ^{m + 1} → ℂ` is continuous and
integrable with Fourier transform supported in the `L R⁻¹`-thickened parabolic slab over
`[-N, N]^m`, then any parabolic extension bound on `[0, 1]^m` yields
`‖H‖_{L^q} ≤ (2 N)^m C_rest (2 L)^{1 - 1/q} R^{-(1 - 1/q)} ‖𝓕 H‖_{L^q}`. -/
theorem eLpNorm_le_of_fourier_support_slab {m N : ℕ}
    {v : Fin m → ℝ} (hv : IsSignVec v) {q : ℝ} (hq : 1 < q) {C_rest : ℝ≥0}
    (hExt : ∀ g : EuclideanSpace ℝ (Fin m) → ℂ, IntegrableOn g (hpUnitCube m) volume →
      eLpNorm (hpExt v g) (ENNReal.ofReal q) volume ≤
        (C_rest : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) (volume.restrict (hpUnitCube m)))
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → ℂ} (hH_cont : Continuous H)
    (hH_int : Integrable H volume)
    (hFH_supp : ∀ ζ : EuclideanSpace ℝ (Fin (m + 1)),
      ¬ ((∀ i : Fin m, hpHorizProj ζ i ∈ Set.Icc (-(N : ℝ)) (N : ℝ)) ∧
          |hpLastCoord ζ - hpQuadForm v (hpHorizProj ζ)| ≤ L * R⁻¹) → 𝓕 H ζ = 0) :
    eLpNorm H (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (((2 * N) ^ m : ℝ) * C_rest * (2 * L) ^ (1 - 1 / q) *
          R ^ (-(1 - 1 / q))) *
        eLpNorm (𝓕 H) (ENNReal.ofReal q) volume := by
  let W : EuclideanSpace ℝ (Fin (m + 1)) → ℂ := 𝓕 H
  have hW_cont : Continuous W := hH_int.continuous_fourier
  let rad : ℝ := max (N : ℝ) ((m : ℝ) * (N : ℝ) ^ 2 + L * R⁻¹)
  have hW_int : Integrable W volume := hW_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedCube 0 rad) fun ζ hζ ↦
      by_contra fun hnot ↦ hζ <| hFH_supp ζ fun ⟨hhor, hvert⟩ ↦ hnot <| by
        rw [mem_closedCube_iff]; intro idx; simp only [PiLp.zero_apply, sub_zero]
        refine Fin.lastCases ?_ (fun i ↦ by
          rw [← hpHorizProj_apply]; exact (abs_le.mpr (hhor i)).trans (le_max_left _ _)) idx
        rw [← hpLastCoord_def]
        have hq_le : |hpQuadForm v (hpHorizProj ζ)| ≤ (m : ℝ) * (N : ℝ) ^ 2 := by
          rw [hpQuadForm_def]
          refine (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum (g := fun _ : Fin m ↦ (N : ℝ) ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
          rw [abs_mul, hv.abs_eq_one i, one_mul, abs_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hhor i)) 2
        have htri : |hpLastCoord ζ| ≤
            |hpLastCoord ζ - hpQuadForm v (hpHorizProj ζ)| + |hpQuadForm v (hpHorizProj ζ)| := by
          simpa only [sub_zero] using abs_sub_le (hpLastCoord ζ) (hpQuadForm v (hpHorizProj ζ)) 0
        exact (htri.trans (add_le_add hvert hq_le)).trans
          ((add_comm _ _).trans_le (le_max_right _ _)))
  let I : Set ℝ := Set.Icc (-L * R⁻¹) (L * R⁻¹)
  let wSlice (t : ℝ) (ξ' : EuclideanSpace ℝ (Fin m)) : ℂ := W (hpSnoc ξ' (hpQuadForm v ξ' + t))
  have hwSlice_int : ∀ t : ℝ, IntegrableOn (wSlice t) (hpHorizBox m N) volume := fun t ↦
    (hW_cont.comp (continuous_hpSnoc.comp (continuous_id.prodMk
      ((continuous_hpQuadForm v).add continuous_const)))).continuousOn.integrableOn_compact
      (isCompact_hpHorizBox m N)
  have hExt_joint_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      hpExtOn (hpHorizBox m N) v (wSlice p.1) p.2 :=
    continuous_hpExtOn_slice v hW_cont fun ζ ↦ Real.norm_fourier_le_integral_norm H ζ
  have hq0 : 0 < q := zero_lt_one.trans hq
  let q' : ℝ := q / (q - 1)
  have hq_conj : Real.HolderConjugate q q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩; dsimp [q']; field_simp [(by linarith : q - 1 ≠ 0), hq0.ne']; ring
  have hvol_I : volume I = ENNReal.ofReal (2 * L * R⁻¹) := by
    simp only [I, Real.volume_Icc]; congr 1; ring
  have hpt_rpow : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      ‖H x‖ₑ ^ q ≤ (volume I) ^ (q - 1) *
        ∫⁻ t in I, ‖hpExtOn (hpHorizBox m N) v (wSlice t) x‖ₑ ^ q := fun x ↦ by
    have hcont_t : Continuous fun t : ℝ ↦ ‖hpExtOn (hpHorizBox m N) v (wSlice t) x‖ :=
      (hExt_joint_cont.comp (continuous_id.prodMk continuous_const)).norm
    have hnorm_le : ‖H x‖ ≤ ∫ t in I, ‖hpExtOn (hpHorizBox m N) v (wSlice t) x‖ := by
      rw [slab_fourier_repr hH_cont hH_int hW_int hFH_supp x]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [I, neg_mul, Circle.norm_smul]; rfl
    have henorm_le : ‖H x‖ₑ ≤ ∫⁻ t in I, ‖hpExtOn (hpHorizBox m N) v (wSlice t) x‖ₑ := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal hnorm_le).trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal
        (hcont_t.continuousOn.integrableOn_compact isCompact_Icc)
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun _ ↦ ofReal_norm _
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) hq_conj
      (f := fun t : ℝ ↦ ‖hpExtOn (hpHorizBox m N) v (wSlice t) x‖ₑ)
      ((hExt_joint_cont.comp (continuous_id.prodMk continuous_const)).eNorm.aemeasurable)
      aemeasurable_const (g := fun _ ↦ (1 : ℝ≥0∞))
    simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ] at hhold
    have hpow := ENNReal.rpow_le_rpow (henorm_le.trans hhold) hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one, ← ENNReal.rpow_mul,
      show (1 / q') * q = q - 1 by dsimp [q']; rw [one_div_div, div_mul_cancel₀ _ hq0.ne'],
      mul_comm] at hpow
    exact hpow
  have hslice_bound : ∀ t : ℝ, (∫⁻ x, ‖hpExtOn (hpHorizBox m N) v (wSlice t) x‖ₑ ^ q) ≤
      (((2 * N) ^ m * C_rest : ℝ≥0) : ℝ≥0∞) ^ q *
        ∫⁻ ξ' in hpHorizBox m N, ‖wSlice t ξ'‖ₑ ^ q := fun t ↦ by
    have hpow := ENNReal.rpow_le_rpow (eLpNorm_hpExtOn_hpHorizBox_le hq.le hExt (hwSlice_int t))
      hq0.le
    rw [eLpNorm_rpow_ofReal_eq_lintegral hq0
        (continuous_hpExtOn v (hwSlice_int t)).aestronglyMeasurable,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      eLpNorm_rpow_ofReal_eq_lintegral hq0 (hwSlice_int t).aestronglyMeasurable] at hpow
    exact hpow
  have hshear_lint : (∫⁻ t in I, ∫⁻ ξ' in hpHorizBox m N, ‖wSlice t ξ'‖ₑ ^ q) ≤
      ∫⁻ ζ, ‖W ζ‖ₑ ^ q :=
    calc (∫⁻ t in I, ∫⁻ ξ' in hpHorizBox m N, ‖wSlice t ξ'‖ₑ ^ q)
        ≤ ∫⁻ t : ℝ, ∫⁻ ξ' : EuclideanSpace ℝ (Fin m), ‖W (hpVertShearEquiv v (ξ', t))‖ₑ ^ q :=
          (setLIntegral_le_lintegral I _).trans
            (lintegral_mono fun _ ↦ setLIntegral_le_lintegral (hpHorizBox m N) _)
      _ = ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ,
            ‖W (hpVertShearEquiv v p)‖ₑ ^ q ∂(volume.prod volume) :=
          (lintegral_prod_symm _ ((hW_cont.measurable.comp
            (hpVertShearEquiv v).measurable).eNorm.pow_const q).aemeasurable).symm
      _ = ∫⁻ ζ, ‖W ζ‖ₑ ^ q :=
          (measurePreserving_hpVertShearEquiv v).lintegral_comp_emb
            (hpVertShearEquiv v).measurableEmbedding (fun ζ ↦ ‖W ζ‖ₑ ^ q)
  have hlint_H : (∫⁻ x, ‖H x‖ₑ ^ q) ≤
      (volume I) ^ (q - 1) * (((2 * N) ^ m * C_rest : ℝ≥0) : ℝ≥0∞) ^ q * ∫⁻ ζ, ‖W ζ‖ₑ ^ q :=
    calc (∫⁻ x, ‖H x‖ₑ ^ q)
        ≤ ∫⁻ x, (volume I) ^ (q - 1) *
            ∫⁻ t in I, ‖hpExtOn (hpHorizBox m N) v (wSlice t) x‖ₑ ^ q :=
          lintegral_mono hpt_rpow
      _ = (volume I) ^ (q - 1) *
            ∫⁻ x, ∫⁻ t in I, ‖hpExtOn (hpHorizBox m N) v (wSlice t) x‖ₑ ^ q :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            (by rw [hvol_I]; exact ENNReal.ofReal_ne_top))
      _ = (volume I) ^ (q - 1) *
            ∫⁻ t in I, ∫⁻ x, ‖hpExtOn (hpHorizBox m N) v (wSlice t) x‖ₑ ^ q := by
          congr 1; exact (lintegral_lintegral_swap (μ := volume.restrict I) (ν := volume)
            (hExt_joint_cont.eNorm.measurable.pow_const q).aemeasurable).symm
      _ ≤ (volume I) ^ (q - 1) * ∫⁻ t in I, (((2 * N) ^ m * C_rest : ℝ≥0) : ℝ≥0∞) ^ q *
            ∫⁻ ξ' in hpHorizBox m N, ‖wSlice t ξ'‖ₑ ^ q := by gcongr with t; exact hslice_bound t
      _ = (volume I) ^ (q - 1) * (((2 * N) ^ m * C_rest : ℝ≥0) : ℝ≥0∞) ^ q *
            ∫⁻ t in I, ∫⁻ ξ' in hpHorizBox m N, ‖wSlice t ξ'‖ₑ ^ q := by
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top), mul_assoc]
      _ ≤ (volume I) ^ (q - 1) * (((2 * N) ^ m * C_rest : ℝ≥0) : ℝ≥0∞) ^ q * ∫⁻ ζ, ‖W ζ‖ₑ ^ q :=
          by gcongr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      hH_cont.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      hW_cont.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  have hroot := ENNReal.rpow_le_rpow hlint_H (by positivity : 0 ≤ 1 / q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hroot
  refine hroot.trans_eq <| congrArg (· * _) ?_
  have h1q_nn : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hq0).mpr hq.le)
  have hR_pow : (2 * L * R⁻¹) ^ (1 - 1 / q) = (2 * L) ^ (1 - 1 / q) * R ^ (-(1 - 1 / q)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one R,
      ← Real.rpow_mul hR.le, neg_one_mul]
  rw [hvol_I, show (q - 1) * (1 / q) = 1 - 1 / q by field_simp [hq0.ne'],
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h1q_nn, hR_pow,
    show (((2 * N) ^ m * C_rest : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (((2 * N) ^ m : ℝ) * C_rest) by
      rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hR.le _))]
  congr 1; ring

end SlabExtensionBound

end MeasureTheory

end
