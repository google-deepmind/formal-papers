module

public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Algebra.Module.ZLattice.Scaling

/-!
# Voronoi Optimality, Linear Transport, Dilation Laws, and Cubic Lattice Witnesses

Builds on `PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Defs` to establish:

1. Unconditional extended optimality (`E_∞(Q₀) ≤ E_∞(Q)`), real Voronoi optimality (`E(L) ≤ E(Q)`
   and `G(L) ≤ G(Q)`), and strict suboptimality by local re-routing (`E(L) < E(Q)` and
   `G(L) < G(Q)`).
2. Linear image transport of lattice quantizers (`R(Qtilde) = Aᵀ R(Q) A`, `E`, `G`) and positive
   scalar dilation laws (`V(aL) = aV(L)`, `E(aL) = a²E(L)`, `R(aL) = a²R(L)`, `G(aL) = G(L)`).
3. Exact Voronoi cells, covolumes, second moments, correlation matrices, and NSMs of standard cubic
   lattices `ℤⁿ` (`G(ℤⁿ) = 1 / 12`, `R(ℤⁿ) = (1 / 12) Iₙ`), together with the coordinatewise
   `floorQuantizer` separation witness (`1 / 12 < 1 / 3`).

## Main declarations

- `PaperLib.InformationTheory.IsMinDistQuantizer.quantizerESecondMoment_le`,
  `PaperLib.InformationTheory.quantizerESecondMoment_lexVoronoiQuantizer_le`,
  `PaperLib.InformationTheory.voronoiSecondMoment_le_quantizerSecondMoment`,
  `PaperLib.InformationTheory.voronoiNSM_le_quantizerNSM`,
  `PaperLib.InformationTheory.voronoiSecondMoment_lt_quantizerSecondMoment_of_exists_lt`,
  `PaperLib.InformationTheory.voronoiNSM_lt_quantizerNSM_of_exists_lt`
- `PaperLib.InformationTheory.isLatticeQuantizer_map_toEuclideanLin`,
  `PaperLib.InformationTheory.quantizerCorrelationMatrix_map_toEuclideanLin`,
  `PaperLib.InformationTheory.quantizerSecondMoment_map_toEuclideanLin`,
  `PaperLib.InformationTheory.quantizerNSM_map_toEuclideanLin`
- `PaperLib.InformationTheory.voronoiCell_smul`,
  `PaperLib.InformationTheory.voronoiSecondMoment_smul`,
  `PaperLib.InformationTheory.voronoiNSM_smul`,
  `PaperLib.InformationTheory.voronoiCorrelationMatrix_smul`
- `PaperLib.InformationTheory.voronoiCell_stdEuclideanLattice_eq`,
  `PaperLib.InformationTheory.covolume_stdEuclideanLattice`,
  `PaperLib.InformationTheory.voronoiCorrelationMatrix_stdEuclideanLattice`,
  `PaperLib.InformationTheory.voronoiSecondMoment_stdEuclideanLattice`,
  `PaperLib.InformationTheory.voronoiNSM_stdEuclideanLattice`,
  `PaperLib.InformationTheory.floorQuantizer`,
  `PaperLib.InformationTheory.isLatticeQuantizer_floorQuantizer`,
  `PaperLib.InformationTheory.voronoiNSM_lt_quantizerNSM_floorQuantizer_one`

## References

* Erik Agrell, Bruce Allen, *On the best lattice quantizers*, arXiv:2202.09605 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Module Set Submodule
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.InformationTheory

section Optimality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unconditional extended optimality**: `E_∞(Q₀) ≤ E_∞(Q)` in `ℝ≥0∞`. -/
theorem IsMinDistQuantizer.quantizerESecondMoment_le {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q₀ Q : E → E}
    (hQ₀ : IsMinDistQuantizer L Q₀) (hQ : IsLatticeQuantizer L Q) :
    quantizerESecondMoment Q₀ ≤ quantizerESecondMoment Q := by
  rw [quantizerESecondMoment_def, quantizerESecondMoment_def,
    hQ₀.toIsLatticeQuantizer.volume_quantizerRegion_eq_volume_voronoiCell,
    hQ.volume_quantizerRegion_eq_volume_voronoiCell]
  refine mul_le_mul_right ?_ _
  let A : L → Set E := fun g ↦ quantizerRegion Q ∩ Q₀ ⁻¹' {(g : E)}
  let B : L → Set E := fun g ↦ quantizerRegion Q₀ ∩ Q ⁻¹' {-(g : E)}
  have hA_meas : ∀ g, MeasurableSet (A g) := fun _ ↦
    hQ.measurableSet_quantizerRegion.inter (hQ₀.measurable (measurableSet_singleton _))
  have hB_meas : ∀ g, MeasurableSet (B g) := fun _ ↦
    hQ₀.measurableSet_quantizerRegion.inter (hQ.measurable (measurableSet_singleton _))
  have hA_disj : Pairwise (Disjoint on A) := fun _ _ hne ↦ Set.disjoint_left.mpr
    fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  have hB_disj : Pairwise (Disjoint on B) := fun _ _ hne ↦ Set.disjoint_left.mpr
    fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hne (Subtype.ext (neg_injective (h₁.symm.trans h₂)))
  have hA_union : (⋃ g, A g) = quantizerRegion Q := Set.ext fun x ↦
    ⟨fun h ↦ let ⟨_, hx, _⟩ := Set.mem_iUnion.mp h; hx,
      fun hx ↦ Set.mem_iUnion.mpr ⟨⟨Q₀ x, hQ₀.map_mem x⟩, hx, rfl⟩⟩
  have hB_union : (⋃ g, B g) = quantizerRegion Q₀ := Set.ext fun x ↦
    ⟨fun h ↦ let ⟨_, hx, _⟩ := Set.mem_iUnion.mp h; hx,
      fun hx ↦ Set.mem_iUnion.mpr ⟨⟨-Q x, L.neg_mem (hQ.map_mem x)⟩, hx, by simp⟩⟩
  have himg_eq : ∀ g : L, ((fun x : E ↦ x - (g : E)) '' A g) = B g := fun g ↦ Set.ext fun y ↦ by
    simp only [A, B, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      mem_quantizerRegion_iff]
    exact ⟨fun ⟨x, ⟨hxQ, hxQ₀⟩, hy⟩ ↦ hy ▸ ⟨by rw [hQ₀.map_sub_mem x g.property, hxQ₀, sub_self],
        by rw [hQ.map_sub_mem x g.property, hxQ, zero_sub]⟩,
      fun ⟨hyQ₀, hyQ⟩ ↦ ⟨y + (g : E), ⟨by rw [hQ.map_add_mem y g.property, hyQ, neg_add_cancel],
        by rw [hQ₀.map_add_mem y g.property, hyQ₀, zero_add]⟩, add_sub_cancel_right y (g : E)⟩⟩
  calc ∫⁻ x in quantizerRegion Q₀, ENNReal.ofReal (‖x‖ ^ 2)
      = ∑' g : L, ∫⁻ y in B g, ENNReal.ofReal (‖y‖ ^ 2) := by
          rw [← hB_union, lintegral_iUnion hB_meas hB_disj]
    _ = ∑' g : L, ∫⁻ x in A g, ENNReal.ofReal (‖x - (g : E)‖ ^ 2) := tsum_congr fun g ↦ by
          rw [← himg_eq g]; simpa only [sub_eq_add_neg] using
            ((MeasureTheory.measurePreserving_add_right (volume : Measure E) (-(g : E)))
              |>.setLIntegral_comp_emb (measurableEmbedding_addRight (-(g : E)))
                (fun y : E ↦ ENNReal.ofReal (‖y‖ ^ 2)) (A g)).symm
    _ ≤ ∑' g : L, ∫⁻ x in A g, ENNReal.ofReal (‖x‖ ^ 2) :=
          tsum_le_tsum fun g ↦ setLIntegral_mono' (hA_meas g) fun x hx ↦
            ENNReal.ofReal_le_ofReal (sq_le_sq'
              (by linarith [norm_nonneg (x - (g : E)), norm_nonneg x])
              (by simpa [(Set.mem_singleton_iff.mp hx.2)] using hQ₀.norm_sub_le x L.zero_mem))
    _ = ∫⁻ x in quantizerRegion Q, ENNReal.ofReal (‖x‖ ^ 2) := by
          rw [← hA_union, lintegral_iUnion hA_meas hA_disj]

/-- Extended second-moment optimality specialized to `lexVoronoiQuantizer L`. -/
theorem quantizerESecondMoment_lexVoronoiQuantizer_le {n : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hQ : IsLatticeQuantizer L Q) :
    quantizerESecondMoment (lexVoronoiQuantizer L) ≤ quantizerESecondMoment Q :=
  (isMinDistQuantizer_lexVoronoiQuantizer L).quantizerESecondMoment_le hQ

/-- **Minimum-distance optimality of the Voronoi second moment**: `E(L) ≤ E(Q)`. -/
theorem voronoiSecondMoment_le_quantizerSecondMoment {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    voronoiSecondMoment L ≤ quantizerSecondMoment Q := by
  obtain ⟨Q₀, hQ₀⟩ := exists_isMinDistQuantizer L
  rw [← hQ₀.quantizerSecondMoment_eq_voronoiSecondMoment]
  have hle := hQ₀.quantizerESecondMoment_le hQ
  rw [hQ₀.toIsLatticeQuantizer.quantizerESecondMoment_eq_ofReal
      ((integrableOn_norm_sq_voronoiCell L).congr_set_ae hQ₀.quantizerRegion_ae_eq_voronoiCell),
    hQ.quantizerESecondMoment_eq_ofReal hInt] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (quantizerSecondMoment_nonneg Q)).mp hle

/-- **Minimum-distance optimality of the Voronoi NSM**: `G(L) ≤ G(Q)` in positive dimension. -/
theorem voronoiNSM_le_quantizerNSM (hdim : 0 < Module.finrank ℝ E) {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume) :
    voronoiNSM L ≤ quantizerNSM Q := by
  rw [voronoiNSM_def, quantizerNSM_def, hQ.volume_real_quantizerRegion_eq_covolume,
    ZLattice.volume_voronoiCell_eq_covolume]
  exact div_le_div_of_nonneg_right (voronoiSecondMoment_le_quantizerSecondMoment hQ hInt)
    (mul_pos (Nat.cast_pos.mpr hdim) (Real.rpow_pos_of_pos (ZLattice.covolume_pos L volume) _)).le

/-- Minimum-distance optimality `E(L) ≤ E(Q)` for quantizers with bounded decision region. -/
theorem voronoiSecondMoment_le_quantizerSecondMoment_of_isBounded {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hbdd : Bornology.IsBounded (quantizerRegion Q)) :
    voronoiSecondMoment L ≤ quantizerSecondMoment Q :=
  voronoiSecondMoment_le_quantizerSecondMoment hQ (integrableOn_norm_sq_of_isBounded hbdd)

/-- Minimum-distance optimality `G(L) ≤ G(Q)` for quantizers with bounded decision region in
positive dimension. -/
theorem voronoiNSM_le_quantizerNSM_of_isBounded (hdim : 0 < Module.finrank ℝ E)
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E}
    (hQ : IsLatticeQuantizer L Q) (hbdd : Bornology.IsBounded (quantizerRegion Q)) :
    voronoiNSM L ≤ quantizerNSM Q :=
  voronoiNSM_le_quantizerNSM hdim hQ (integrableOn_norm_sq_of_isBounded hbdd)

/-- **Strict suboptimality by local re-routing**: if a measurable positive-volume subset `U ⊆ Ω(Q)`
is strictly closer to some `y₀ ∈ L` than to `0`, then `E(L) < E(Q)`. -/
theorem voronoiSecondMoment_lt_quantizerSecondMoment_of_exists_lt {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume)
    {U : Set E} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ quantizerRegion Q)
    (hU_pos : 0 < volume U) {y₀ : E} (hy₀ : y₀ ∈ L) (hU_lt : ∀ x ∈ U, ‖x - y₀‖ < ‖x‖) :
    voronoiSecondMoment L < quantizerSecondMoment Q := by
  classical
  have hy₀_ne : y₀ ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hU_pos.ne'
    intro h0; have hlt := hU_lt x₀ hx₀; rw [h0, sub_zero] at hlt; exact lt_irrefl _ hlt
  let Q' : E → E := fun x ↦ if x - Q x ∈ U then Q x + y₀ else Q x
  have hQ' : IsLatticeQuantizer L Q' := (isLatticeQuantizer_iff _ _).mpr
    ⟨Measurable.ite ((measurable_id.sub hQ.measurable) hU_meas) (hQ.measurable.add_const y₀)
        hQ.measurable,
      fun x ↦ by dsimp only [Q']; split_ifs <;> [exact L.add_mem (hQ.map_mem x) hy₀;
        exact hQ.map_mem x],
      fun x y hy ↦ by
        have hres : (x + y) - Q (x + y) = x - Q x := by rw [hQ.map_add_mem x hy]; abel
        dsimp only [Q']; rw [hres]; split_ifs
        · rw [hQ.map_add_mem x hy]; abel
        · exact hQ.map_add_mem x hy⟩
  let Ushift : Set E := (fun x : E ↦ x + (-y₀)) '' U
  have hUshift_meas : MeasurableSet Ushift :=
    (measurableEmbedding_addRight (-y₀)).measurableSet_image.mpr hU_meas
  have hreg_eq : quantizerRegion Q' = (quantizerRegion Q \ U) ∪ Ushift := by
    ext y; simp only [mem_quantizerRegion_iff, Q', Set.mem_union, Set.mem_sdiff, Ushift,
      Set.mem_image]
    by_cases hyU : y - Q y ∈ U <;> simp only [hyU, ↓reduceIte]
    · refine ⟨fun hyQ ↦ Or.inr ⟨y + y₀, by rwa [eq_neg_of_add_eq_zero_left hyQ,
        sub_neg_eq_add] at hyU, by abel⟩, ?_⟩
      rintro (⟨hyQ, hy_nU⟩ | ⟨x, hxU, rfl⟩)
      · rw [hyQ, sub_zero] at hyU; exact absurd hyU hy_nU
      · rw [← sub_eq_add_neg, hQ.map_sub_mem x hy₀, mem_quantizerRegion_iff.mp (hU_sub hxU),
          zero_sub, neg_add_cancel]
    · refine ⟨fun hyQ ↦ Or.inl ⟨hyQ, fun hy_mem ↦ hyU (by rwa [hyQ, sub_zero])⟩, ?_⟩
      rintro (⟨hyQ, _⟩ | ⟨x, hxU, rfl⟩)
      · exact hyQ
      · exfalso; apply hyU
        rwa [← sub_eq_add_neg, hQ.map_sub_mem x hy₀, mem_quantizerRegion_iff.mp (hU_sub hxU),
          zero_sub, sub_neg_eq_add, sub_add_cancel]
  have hdisj : Disjoint (quantizerRegion Q \ U) Ushift := Set.disjoint_left.mpr fun y ⟨hyQ, _⟩
    ⟨x, hxU, hxy⟩ ↦ hy₀_ne <| by
      change x + -y₀ = y at hxy
      have hy0 : Q (x + -y₀) = 0 := hxy ▸ mem_quantizerRegion_iff.mp hyQ
      rwa [← sub_eq_add_neg, hQ.map_sub_mem x hy₀, mem_quantizerRegion_iff.mp (hU_sub hxU),
        zero_sub, neg_eq_zero] at hy0
  have hIntU : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) U volume := hInt.mono_set hU_sub
  have hIntDiff : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q \ U) volume :=
    hInt.mono_set Set.sdiff_subset
  have hIntSub : IntegrableOn (fun x : E ↦ ‖x - y₀‖ ^ 2) U volume :=
    hIntU.mono' ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hU_meas] with x hxU
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [norm_nonneg (x - y₀), norm_nonneg x]) (hU_lt x hxU).le)
  have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure E) (-y₀)
  have hshift_int : ∫ y in Ushift, ‖y‖ ^ 2 = ∫ x in U, ‖x - y₀‖ ^ 2 := by
    simpa only [sub_eq_add_neg] using
      hmp.setIntegral_image_emb (measurableEmbedding_addRight (-y₀)) (fun y : E ↦ ‖y‖ ^ 2) U
  have hIntUshift : IntegrableOn (fun y : E ↦ ‖y‖ ^ 2) Ushift volume := by
    rw [hmp.integrableOn_image (measurableEmbedding_addRight (-y₀))]
    simpa only [Function.comp_def, sub_eq_add_neg] using hIntSub
  have hpos_on : ∀ x ∈ U, 0 < ‖x‖ ^ 2 - ‖x - y₀‖ ^ 2 := fun x hxU ↦ by
    have h1 := hU_lt x hxU; nlinarith [norm_nonneg (x - y₀), norm_nonneg x]
  have hstrict_diff : 0 < ∫ x in U, (‖x‖ ^ 2 - ‖x - y₀‖ ^ 2) := by
    refine (MeasureTheory.setIntegral_nonneg hU_meas fun x hxU ↦ (hpos_on x hxU).le).lt_of_ne'
      fun h0 ↦ hU_pos.ne' <| by
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_iff' hU_meas).mpr (Eventually.of_forall fun x hxU ↦ (hpos_on x hxU).le))
          (hIntU.sub hIntSub)).mp h0
        have hbot : (volume.restrict U) {_x : E | ¬False} = 0 := ae_iff.mp (by
          filter_upwards [hae, ae_restrict_mem hU_meas] with x hx0 hxU
          exact (hpos_on x hxU).ne' (by simpa using hx0))
        rw [← Measure.restrict_apply_univ U]; simpa using hbot
  have hint_Q : ∫ x in quantizerRegion Q, ‖x‖ ^ 2 =
      (∫ x in quantizerRegion Q \ U, ‖x‖ ^ 2) + ∫ x in U, ‖x‖ ^ 2 := by
    rw [← setIntegral_union disjoint_sdiff_self_left hU_meas hIntDiff hIntU,
      Set.sdiff_union_of_subset hU_sub]
  have hlt_int : ∫ x in quantizerRegion Q', ‖x‖ ^ 2 < ∫ x in quantizerRegion Q, ‖x‖ ^ 2 := by
    rw [hreg_eq, setIntegral_union hdisj hUshift_meas hIntDiff hIntUshift, hshift_int, hint_Q]
    have hsub := integral_sub hIntU hIntSub
    change ∫ x in U, (‖x‖ ^ 2 - ‖x - y₀‖ ^ 2) = _ at hsub; linarith
  have hlt_mom : quantizerSecondMoment Q' < quantizerSecondMoment Q := by
    rw [quantizerSecondMoment_def, quantizerSecondMoment_def,
      hQ'.volume_real_quantizerRegion_eq_covolume, hQ.volume_real_quantizerRegion_eq_covolume]
    exact div_lt_div_of_pos_right hlt_int (ZLattice.covolume_pos L volume)
  exact (voronoiSecondMoment_le_quantizerSecondMoment hQ'
    (hreg_eq ▸ hIntDiff.union hIntUshift)).trans_lt hlt_mom

/-- Strict NSM suboptimality `G(L) < G(Q)` via local re-routing in positive dimension. -/
theorem voronoiNSM_lt_quantizerNSM_of_exists_lt (hdim : 0 < Module.finrank ℝ E)
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E}
    (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume)
    {U : Set E} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ quantizerRegion Q)
    (hU_pos : 0 < volume U) {y₀ : E} (hy₀ : y₀ ∈ L) (hU_lt : ∀ x ∈ U, ‖x - y₀‖ < ‖x‖) :
    voronoiNSM L < quantizerNSM Q := by
  rw [voronoiNSM_def, quantizerNSM_def, hQ.volume_real_quantizerRegion_eq_covolume,
    ZLattice.volume_voronoiCell_eq_covolume]
  exact div_lt_div_of_pos_right
    (voronoiSecondMoment_lt_quantizerSecondMoment_of_exists_lt hQ hInt hU_meas hU_sub hU_pos hy₀
      hU_lt)
    (mul_pos (Nat.cast_pos.mpr hdim) (Real.rpow_pos_of_pos (ZLattice.covolume_pos L volume) _))

/-- Strict second-moment suboptimality `E(L) < E(Q)` via local re-routing for bounded `Ω(Q)`. -/
theorem voronoiSecondMoment_lt_quantizerSecondMoment_of_exists_lt_of_isBounded
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E}
    (hQ : IsLatticeQuantizer L Q) (hbdd : Bornology.IsBounded (quantizerRegion Q))
    {U : Set E} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ quantizerRegion Q)
    (hU_pos : 0 < volume U) {y₀ : E} (hy₀ : y₀ ∈ L) (hU_lt : ∀ x ∈ U, ‖x - y₀‖ < ‖x‖) :
    voronoiSecondMoment L < quantizerSecondMoment Q :=
  voronoiSecondMoment_lt_quantizerSecondMoment_of_exists_lt hQ
    (integrableOn_norm_sq_of_isBounded hbdd) hU_meas hU_sub hU_pos hy₀ hU_lt

/-- Strict NSM suboptimality `G(L) < G(Q)` via local re-routing for bounded `Ω(Q)` in positive
dimension. -/
theorem voronoiNSM_lt_quantizerNSM_of_exists_lt_of_isBounded (hdim : 0 < Module.finrank ℝ E)
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {Q : E → E}
    (hQ : IsLatticeQuantizer L Q) (hbdd : Bornology.IsBounded (quantizerRegion Q))
    {U : Set E} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ quantizerRegion Q)
    (hU_pos : 0 < volume U) {y₀ : E} (hy₀ : y₀ ∈ L) (hU_lt : ∀ x ∈ U, ‖x - y₀‖ < ‖x‖) :
    voronoiNSM L < quantizerNSM Q :=
  voronoiNSM_lt_quantizerNSM_of_exists_lt hdim hQ
    (integrableOn_norm_sq_of_isBounded hbdd) hU_meas hU_sub hU_pos hy₀ hU_lt

end Optimality

section TransportAndScaling

section LatticeMapHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Expresses the image of `L` under `e : E ≃L[ℝ] E` as `ZLattice.comap ℝ L e.symm`. -/
theorem map_continuousLinearEquiv_eq_comap (L : Submodule ℤ E) (e : E ≃L[ℝ] E) :
    L.map (e.toLinearMap.restrictScalars ℤ) =
      ZLattice.comap ℝ L (e.symm : E ≃L[ℝ] E).toLinearMap := by
  ext y; simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, ZLattice.mem_comap]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (by simpa using hx),
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- The image of a discrete lattice under a continuous linear equivalence is discrete. -/
theorem discreteTopology_map_continuousLinearEquiv (L : Submodule ℤ E) [DiscreteTopology L]
    (e : E ≃L[ℝ] E) : DiscreteTopology (L.map (e.toLinearMap.restrictScalars ℤ)) := by
  rw [map_continuousLinearEquiv_eq_comap]
  exact ZLattice.comap_discreteTopology ℝ L e.symm.continuous e.symm.injective

/-- The image of a full lattice under a continuous linear equivalence spans the ambient space. -/
theorem isZLattice_map_continuousLinearEquiv (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (e : E ≃L[ℝ] E)
    [DiscreteTopology (L.map (e.toLinearMap.restrictScalars ℤ))] :
    IsZLattice ℝ (L.map (e.toLinearMap.restrictScalars ℤ)) where
  span_top := by
    have hmap : ((L.map (e.toLinearMap.restrictScalars ℤ) : Submodule ℤ E) : Set E) =
        (e : E →ₗ[ℝ] E) '' (L : Set E) := by ext y; simp
    rw [hmap, ← Submodule.map_span (e : E →ₗ[ℝ] E) (L : Set E), IsZLattice.span_top,
      Submodule.map_top, LinearEquiv.range (e : E ≃ₗ[ℝ] E)]

/-- Covolume transformation of a full discrete lattice under a continuous linear equivalence. -/
theorem covolume_map_continuousLinearEquiv [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (e : E ≃L[ℝ] E)
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    ZLattice.covolume (L.map (e.toLinearMap.restrictScalars ℤ)) μ =
      |LinearMap.det (e : E →ₗ[ℝ] E)| * ZLattice.covolume L μ := by
  rw [map_continuousLinearEquiv_eq_comap, ZLattice.covolume_comap_continuousLinearEquiv L e.symm μ]
  have hdet : LinearMap.det (e.symm : E →ₗ[ℝ] E) = (LinearMap.det (e : E →ₗ[ℝ] E))⁻¹ := by
    simpa [LinearEquiv.coe_toLinearMap] using LinearEquiv.det_coe_symm (e : E ≃ₗ[ℝ] E)
  rw [hdet, abs_inv, inv_inv]

end LatticeMapHelpers

section MatrixTransport
variable {n : ℕ}

private def rowMulEquiv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofLinearMap (Matrix.toEuclideanLin Aᵀ) (Matrix.toEuclideanLin (A⁻¹)ᵀ)
    (by rw [← Matrix.toLpLin_mul_same, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.transpose_one, Matrix.toLpLin_one])
    (by rw [← Matrix.toLpLin_mul_same, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
      Matrix.transpose_one, Matrix.toLpLin_one])).toContinuousLinearEquiv

private lemma det_rowMulEquiv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    LinearMap.det ((rowMulEquiv A hA : EuclideanSpace ℝ (Fin n) ≃L[ℝ] _) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = A.det := by
  change LinearMap.det (Matrix.toEuclideanLin Aᵀ) = A.det
  rw [LinearMap.det_toLpLin, Matrix.det_transpose]

/-- Right-multiplication by an invertible matrix `A` pushes forward a lattice quantizer `Q`
for `L` to a lattice quantizer `y ↦ Q (y A⁻¹) A` for `L A`. -/
theorem isLatticeQuantizer_map_toEuclideanLin
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hQ : IsLatticeQuantizer L Q) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    IsLatticeQuantizer (L.map ((Matrix.toEuclideanLin Aᵀ).restrictScalars ℤ))
      (fun y ↦ Matrix.toEuclideanLin Aᵀ (Q (Matrix.toEuclideanLin (A⁻¹)ᵀ y))) := by
  let e := rowMulEquiv A hA
  refine (isLatticeQuantizer_iff _ _).mpr
    ⟨e.continuous.measurable.comp (hQ.measurable.comp e.symm.continuous.measurable),
      fun y ↦ ⟨Q (Matrix.toEuclideanLin (A⁻¹)ᵀ y), hQ.map_mem _, by simp⟩,
      fun y z ⟨x, hxL, hzx⟩ ↦ ?_⟩
  rw [← hzx]; change e (Q (e.symm (y + e x))) = e (Q (e.symm y)) + e x
  rw [map_add, e.symm_apply_apply, hQ.map_add_mem (e.symm y) hxL, map_add]

/-- The fundamental decision region of the transported quantizer `y ↦ Q (y A⁻¹) A` equals
`Ω(Q) A`. -/
theorem quantizerRegion_map_toEuclideanLin
    (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    quantizerRegion (fun y ↦ Matrix.toEuclideanLin Aᵀ (Q (Matrix.toEuclideanLin (A⁻¹)ᵀ y))) =
      Matrix.toEuclideanLin Aᵀ '' quantizerRegion Q := by
  let e := rowMulEquiv A hA
  ext y; simp only [mem_quantizerRegion_iff, Set.mem_image]
  refine ⟨fun hy ↦ ⟨e.symm y, e.injective (by
    simpa [map_zero] using show e (Q (e.symm y)) = 0 from hy), e.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩; change e (Q (e.symm (e x))) = 0
  rw [e.symm_apply_apply, hx, map_zero]

/-- Covolume transformation under right-multiplication by an invertible square matrix `A`:
`covolume (L A) = |det A| * covolume L`. -/
theorem covolume_map_toEuclideanLin (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    ZLattice.covolume (L.map ((Matrix.toEuclideanLin Aᵀ).restrictScalars ℤ)) volume =
      |A.det| * ZLattice.covolume L volume := by
  simpa [rowMulEquiv, det_rowMulEquiv A hA] using
    covolume_map_continuousLinearEquiv L (rowMulEquiv A hA) volume

/-- Integrability of `‖y‖ ^ 2` transfers across the linear image `Ω(Q) A`. -/
theorem integrableOn_norm_sq_image_toEuclideanLin
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      (Matrix.toEuclideanLin Aᵀ '' quantizerRegion Q) volume := by
  let e := rowMulEquiv A hA
  let f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := e
  change IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) (f '' quantizerRegion Q) volume
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    hQ.measurableSet_quantizerRegion (fun _ _ ↦ f.hasFDerivWithinAt) e.injective.injOn]
  refine (hInt.const_mul (|f.det| * ‖f‖ ^ 2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
    mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq'
    (by linarith [norm_nonneg (f x), norm_nonneg x, f.le_opNorm x]) (f.le_opNorm x)) (abs_nonneg _)

/-- **Correlation matrix transport**: `R(Qtilde) = Aᵀ R(Q) A` for `Qtilde(y) = Q(y A⁻¹) A`. -/
theorem quantizerCorrelationMatrix_map_toEuclideanLin
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    quantizerCorrelationMatrix
        (fun y ↦ Matrix.toEuclideanLin Aᵀ (Q (Matrix.toEuclideanLin (A⁻¹)ᵀ y))) =
      Aᵀ * quantizerCorrelationMatrix Q * A := by
  let e := rowMulEquiv A hA
  let f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := e
  have hreg : quantizerRegion
      (fun y ↦ Matrix.toEuclideanLin Aᵀ (Q (Matrix.toEuclideanLin (A⁻¹)ᵀ y))) =
      (e : _ → _) '' quantizerRegion Q := quantizerRegion_map_toEuclideanLin Q hA
  have hvol : volume.real ((e : _ → _) '' quantizerRegion Q) =
      |A.det| * volume.real (quantizerRegion Q) := by
    rw [measureReal_def, Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), det_rowMulEquiv A hA, ← measureReal_def]
  have hdet : |f.det| = |A.det| := congrArg abs (det_rowMulEquiv A hA)
  ext i j; rw [quantizerCorrelationMatrix_apply, hreg, hvol,
    show (e : _ → _) = (f : _ → _) from rfl,
    integral_image_eq_integral_abs_det_fderiv_smul volume hQ.measurableSet_quantizerRegion
      (f := (f : _ → _)) (f' := fun _ ↦ f) (fun _ _ ↦ f.hasFDerivWithinAt) e.injective.injOn]
  have hlin : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : Fin n),
      (f x) r = ∑ k : Fin n, x k * A k r := fun x r ↦ by
    change (Matrix.toEuclideanLin Aᵀ x) r = _
    rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change Aᵀ r k * x k = x k * A k r; rw [Matrix.transpose_apply, mul_comm]
  have hint_kl : ∀ k l : Fin n,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (A k i * A l j) * (x k * x l))
        (quantizerRegion Q) volume :=
    fun k l ↦ (integrableOn_mul_coords_of_norm_sq hInt k l).const_mul _
  have he_int : ∫ x in quantizerRegion Q, |f.det| • ((f x) i * (f x) j) =
      |A.det| * ∑ k : Fin n, ∑ l : Fin n,
        A k i * (∫ x in quantizerRegion Q, x k * x l) * A l j := by
    simp_rw [smul_eq_mul, hdet, integral_const_mul]; congr 1
    simp_rw [show ∀ x : EuclideanSpace ℝ (Fin n),
        (f x) i * (f x) j = ∑ k : Fin n, ∑ l : Fin n, (A k i * A l j) * (x k * x l) from fun x ↦ by
      simp_rw [hlin, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_kl k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint_kl k l]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]; ring
  rw [he_int, mul_div_mul_left _ _ (abs_ne_zero.mpr hA)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, quantizerCorrelationMatrix_apply,
    Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Second-moment transport**: `E(Qtilde) = tr (A Aᵀ R(Q))` for `Qtilde(y) = Q(y A⁻¹) A`. -/
theorem quantizerSecondMoment_map_toEuclideanLin
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    quantizerSecondMoment
        (fun y ↦ Matrix.toEuclideanLin Aᵀ (Q (Matrix.toEuclideanLin (A⁻¹)ᵀ y))) =
      (A * Aᵀ * quantizerCorrelationMatrix Q).trace := by
  have hInt' : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      (quantizerRegion (fun y ↦ Matrix.toEuclideanLin Aᵀ (Q (Matrix.toEuclideanLin (A⁻¹)ᵀ y))))
      volume :=
    quantizerRegion_map_toEuclideanLin Q hA ▸ integrableOn_norm_sq_image_toEuclideanLin hQ hInt hA
  rw [← trace_quantizerCorrelationMatrix hInt',
    quantizerCorrelationMatrix_map_toEuclideanLin hQ hInt hA,
    Matrix.trace_mul_comm (Aᵀ * quantizerCorrelationMatrix Q) A, ← Matrix.mul_assoc]

/-- **NSM transport**: exact normalized second moment formula for `y ↦ Q(y A⁻¹) A` when `0 < n`.
-/
theorem quantizerNSM_map_toEuclideanLin (hn : 0 < n)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hQ : IsLatticeQuantizer L Q)
    (hInt : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (quantizerRegion Q) volume)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    quantizerNSM
        (fun y ↦ Matrix.toEuclideanLin Aᵀ (Q (Matrix.toEuclideanLin (A⁻¹)ᵀ y))) =
      (A * Aᵀ * quantizerCorrelationMatrix Q).trace /
        ((n : ℝ) * (ZLattice.covolume L volume * |A.det|) ^ ((2 : ℝ) / (n : ℝ))) := by
  have _ : NeZero n := ⟨hn.ne'⟩
  let e := rowMulEquiv A hA
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := L.map (e.toLinearMap.restrictScalars ℤ)
  have hdisc' : DiscreteTopology L' := discreteTopology_map_continuousLinearEquiv L e
  have hlat' : IsZLattice ℝ L' := isZLattice_map_continuousLinearEquiv L e
  have hQtilde : IsLatticeQuantizer L' _ := isLatticeQuantizer_map_toEuclideanLin hQ hA
  rw [quantizerNSM_def, quantizerSecondMoment_map_toEuclideanLin hQ hInt hA,
    finrank_euclideanSpace_fin, hQtilde.volume_real_quantizerRegion_eq_covolume,
    show ZLattice.covolume L' volume = |A.det| * ZLattice.covolume L volume from
      covolume_map_toEuclideanLin L hA, mul_comm |A.det|]

end MatrixTransport

section ScalarScaling

section GeneralSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive scalar scaling of the Voronoi cell: `voronoiCell (a • L) = a • voronoiCell L`. -/
theorem voronoiCell_smul (L : Submodule ℤ E) {a : ℝ} (ha : 0 < a) :
    ZLattice.voronoiCell (a • L) = a • ZLattice.voronoiCell L := by
  ext x
  rw [ZLattice.mem_voronoiCell_iff, Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne',
    ZLattice.mem_voronoiCell_iff]
  refine ⟨fun h y hyL ↦ ?_, fun h z hz ↦ ?_⟩
  · have h2 : a * ‖a⁻¹ • x‖ ≤ a * ‖a⁻¹ • x - y‖ := by
      calc a * ‖a⁻¹ • x‖ = ‖a‖ * ‖a⁻¹ • x‖ := by rw [Real.norm_of_nonneg ha.le]
        _ = ‖a • (a⁻¹ • x)‖ := (norm_smul a (a⁻¹ • x)).symm
        _ = ‖x‖ := by rw [smul_inv_smul₀ ha.ne']
        _ ≤ ‖x - a • y‖ := h (a • y) (Submodule.smul_mem_pointwise_smul y a L hyL)
        _ = ‖a • (a⁻¹ • x - y)‖ := by rw [smul_sub, smul_inv_smul₀ ha.ne']
        _ = ‖a‖ * ‖a⁻¹ • x - y‖ := norm_smul a (a⁻¹ • x - y)
        _ = a * ‖a⁻¹ • x - y‖ := by rw [Real.norm_of_nonneg ha.le]
    exact le_of_mul_le_mul_left h2 ha
  · obtain ⟨y, hyL, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    calc ‖x‖ = ‖a • (a⁻¹ • x)‖ := by rw [smul_inv_smul₀ ha.ne']
      _ = ‖a‖ * ‖a⁻¹ • x‖ := norm_smul a (a⁻¹ • x)
      _ = a * ‖a⁻¹ • x‖ := by rw [Real.norm_of_nonneg ha.le]
      _ ≤ a * ‖a⁻¹ • x - y‖ := mul_le_mul_of_nonneg_left (h y hyL) ha.le
      _ = ‖a‖ * ‖a⁻¹ • x - y‖ := by rw [Real.norm_of_nonneg ha.le]
      _ = ‖a • (a⁻¹ • x - y)‖ := (norm_smul a (a⁻¹ • x - y)).symm
      _ = ‖x - a • y‖ := by rw [smul_sub, smul_inv_smul₀ ha.ne']

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma setIntegral_voronoiCell_smul (L : Submodule ℤ E) {a : ℝ} (ha : 0 < a) (f : E → ℝ) :
    ∫ y in ZLattice.voronoiCell (a • L), f y =
      a ^ Module.finrank ℝ E * ∫ x in ZLattice.voronoiCell L, f (a • x) := by
  have h := (volume : Measure E).setIntegral_comp_smul_of_pos f (ZLattice.voronoiCell L) ha
  rw [← voronoiCell_smul L ha, smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

private lemma volume_real_voronoiCell_smul (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {a : ℝ} (ha : 0 < a) : volume.real (ZLattice.voronoiCell (a • L)) =
      a ^ Module.finrank ℝ E * volume.real (ZLattice.voronoiCell L) := by
  have hne : NeZero a := ⟨ha.ne'⟩
  rw [ZLattice.volume_voronoiCell_eq_covolume, ZLattice.volume_voronoiCell_eq_covolume,
    ZLattice.covolume_smul L volume, abs_of_pos ha]

/-- Second moment scaling for `0 < a`: `E(a • L) = a² * E(L)`. -/
theorem voronoiSecondMoment_smul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : ℝ} (ha : 0 < a) : voronoiSecondMoment (a • L) = a ^ 2 * voronoiSecondMoment L := by
  have h2 : ∫ x in ZLattice.voronoiCell L, ‖a • x‖ ^ 2 =
      a ^ 2 * ∫ x in ZLattice.voronoiCell L, ‖x‖ ^ 2 := by
    simp_rw [norm_smul, Real.norm_of_nonneg ha.le, mul_pow, integral_const_mul]
  rw [voronoiSecondMoment_def, voronoiSecondMoment_def,
    setIntegral_voronoiCell_smul L ha (fun y : E ↦ ‖y‖ ^ 2), h2, volume_real_voronoiCell_smul L ha]
  field_simp [pow_ne_zero (Module.finrank ℝ E) ha.ne']

/-- **Scale invariance of the Voronoi NSM**: `G(a • L) = G(L)` for `0 < finrank ℝ E`, `0 < a`. -/
theorem voronoiNSM_smul (hdim : 0 < Module.finrank ℝ E) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {a : ℝ} (ha : 0 < a) :
    voronoiNSM (a • L) = voronoiNSM L := by
  have hrpow : (a ^ Module.finrank ℝ E) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) = a ^ 2 := by
    rw [← Real.rpow_natCast a, ← Real.rpow_mul ha.le,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hdim.ne'), Real.rpow_two]
  have hvol_nn : 0 ≤ volume.real (ZLattice.voronoiCell L) := ENNReal.toReal_nonneg
  rw [voronoiNSM_def, voronoiNSM_def, voronoiSecondMoment_smul L ha,
    volume_real_voronoiCell_smul L ha, Real.mul_rpow (pow_nonneg ha.le _) hvol_nn,
    hrpow, show (Module.finrank ℝ E : ℝ) *
      (a ^ 2 * volume.real (ZLattice.voronoiCell L) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ))) =
    a ^ 2 * ((Module.finrank ℝ E : ℝ) *
      volume.real (ZLattice.voronoiCell L) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ))) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]

end GeneralSpace

/-- Voronoi correlation matrix scaling for `0 < a`: `R(a • L) = a² • R(L)`. -/
theorem voronoiCorrelationMatrix_smul {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : ℝ} (ha : 0 < a) :
    voronoiCorrelationMatrix (a • L) = a ^ 2 • voronoiCorrelationMatrix L := by
  ext i j; simp only [voronoiCorrelationMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hint := setIntegral_voronoiCell_smul L ha (fun y : EuclideanSpace ℝ (Fin n) ↦ y i * y j)
  have h2 : ∫ x in ZLattice.voronoiCell L, (a • x) i * (a • x) j =
      a ^ 2 * ∫ x in ZLattice.voronoiCell L, x i * x j := by
    simp_rw [PiLp.smul_apply, smul_eq_mul]
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ a * x i * (a * x j)) =
      fun x ↦ a ^ 2 * (x i * x j) by ext x; ring, integral_const_mul]
  rw [hint, h2, volume_real_voronoiCell_smul L ha, finrank_euclideanSpace_fin]
  field_simp [pow_ne_zero n ha.ne']

end ScalarScaling
end TransportAndScaling

section CubicAndOneDimWitnesses

private lemma setIntegral_euclidean_box_prod {n : ℕ} (S : Fin n → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (g : Fin n → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin n) in {x | ∀ i, x i ∈ S i}, ∏ i, g i (x i) =
      ∏ i, ∫ u in S i, g i u := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ S i} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Set.univ.pi S by ext; simp [Set.mem_pi]]
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
    |>.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
    (fun x : Fin n → ℝ ↦ ∏ i, g i (x i)) (Set.univ.pi S)).trans ?_
  rw [← integral_indicator (MeasurableSet.univ_pi hS),
    show (Set.univ.pi S).indicator (fun x : Fin n → ℝ ↦ ∏ i, g i (x i)) =
        fun x ↦ ∏ i, (S i).indicator (g i) (x i) by
      ext x; by_cases hx : x ∈ Set.univ.pi S
      · rw [Set.indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
      · rw [Set.indicator_of_notMem hx]
        rcases not_forall.mp (by simpa [Set.mem_pi] using hx) with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm,
    MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ integral_indicator (hS i)

private lemma setIntegral_box_coord_sq {n : ℕ} (S : Set ℝ) (hS : MeasurableSet S)
    (h1 : ∫ _u in S, (1 : ℝ) = 1) (i : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n) in {x | ∀ k, x k ∈ S}, x i ^ 2 = ∫ u in S, u ^ 2 := by
  have hprod : (fun x : EuclideanSpace ℝ (Fin n) ↦ x i ^ 2) =
      fun x ↦ ∏ k : Fin n, (if k = i then (x k) ^ 2 else 1) := by
    ext x; rw [Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  rw [hprod, setIntegral_euclidean_box_prod _ (fun _ ↦ hS) (fun k u ↦ if k = i then u ^ 2 else 1),
    Finset.prod_eq_single i (fun k _ hki ↦ by simp only [hki, ↓reduceIte]; exact h1)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private lemma integral_Icc_half_one : ∫ _u in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) = 1 := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]; norm_num

/-- **Exact Voronoi cell of `ℤⁿ`**: `voronoiCell (stdEuclideanLattice n) = {x | ∀ i, |x i| ≤ 1/2}`.
-/
theorem voronoiCell_stdEuclideanLattice_eq (n : ℕ) :
    ZLattice.voronoiCell (ZLattice.stdEuclideanLattice n) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1 / 2} := by
  ext x; rw [ZLattice.mem_voronoiCell_iff]
  constructor
  · intro hx i
    let eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have heᵢ_mem : eᵢ ∈ ZLattice.stdEuclideanLattice n := ZLattice.mem_stdEuclideanLattice_iff.2
      fun j ↦ by by_cases h : j = i <;> [exact ⟨1, by simp [eᵢ, h]⟩; exact ⟨0, by simp [eᵢ, h]⟩]
    have hsq1 : ‖x‖ ^ 2 ≤ ‖x - eᵢ‖ ^ 2 := by
      have h := hx eᵢ heᵢ_mem; nlinarith [norm_nonneg x, norm_nonneg (x - eᵢ)]
    have hsq2 : ‖x‖ ^ 2 ≤ ‖x + eᵢ‖ ^ 2 := by
      have h := hx (-eᵢ) ((ZLattice.stdEuclideanLattice n).neg_mem heᵢ_mem)
      rw [sub_neg_eq_add] at h; nlinarith [norm_nonneg x, norm_nonneg (x + eᵢ)]
    rw [norm_sub_sq_real, show ‖eᵢ‖ = 1 by simp [eᵢ, PiLp.norm_single],
      EuclideanSpace.inner_single_right] at hsq1
    rw [norm_add_sq_real, show ‖eᵢ‖ = 1 by simp [eᵢ, PiLp.norm_single],
      EuclideanSpace.inner_single_right] at hsq2
    simp only [one_mul, RCLike.conj_to_real] at hsq1 hsq2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro hx y hyL
    have hsq : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨m, hm⟩ := (ZLattice.mem_stdEuclideanLattice_iff.1 hyL) i
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hm]
      obtain ⟨hlo, hhi⟩ := abs_le.1 (hx i)
      rcases lt_trichotomy m 0 with hm' | rfl | hm'
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm'
        nlinarith
      · simp
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        nlinarith
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]

/-- Exact Voronoi interval `[-1/2, 1/2]` for `ℤ ⊂ ℝ¹`. -/
theorem voronoiCell_stdEuclideanLattice_one :
    ZLattice.voronoiCell (ZLattice.stdEuclideanLattice 1) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
  rw [voronoiCell_stdEuclideanLattice_eq]
  ext x; simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Set.mem_Icc, abs_le]; norm_num

/-- Unit covolume `covolume (ℤⁿ) = 1`. -/
theorem covolume_stdEuclideanLattice (n : ℕ) :
    ZLattice.covolume (ZLattice.stdEuclideanLattice n) volume = 1 := by
  rw [← ZLattice.volume_voronoiCell_eq_covolume, voronoiCell_stdEuclideanLattice_eq,
    show {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1 / 2} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        Set.univ.pi (fun _ ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) by
      ext x; simp [Set.mem_Icc, abs_le, Pi.le_def, forall_and]; norm_num,
    measureReal_def,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]; norm_num

/-- Exact Voronoi correlation matrix of `ℤⁿ`: `R(ℤⁿ) = (1 / 12) Iₙ`. -/
theorem voronoiCorrelationMatrix_stdEuclideanLattice (n : ℕ) :
    voronoiCorrelationMatrix (ZLattice.stdEuclideanLattice n) =
      (1 / 12 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hcell : ZLattice.voronoiCell (ZLattice.stdEuclideanLattice n) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
    rw [voronoiCell_stdEuclideanLattice_eq]
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]; norm_num
  have hvol : volume.real (ZLattice.voronoiCell (ZLattice.stdEuclideanLattice n)) = 1 := by
    rw [ZLattice.volume_voronoiCell_eq_covolume, covolume_stdEuclideanLattice]
  ext i j; rw [voronoiCorrelationMatrix_apply, hvol, div_one, hcell, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, mul_one,
      show (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x i) = fun x ↦ x i ^ 2 by ext x; ring,
      setIntegral_box_coord_sq _ measurableSet_Icc integral_Icc_half_one i,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
    norm_num
  · rw [Matrix.one_apply_ne hij, mul_zero]
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) =
        fun x ↦ ∏ k : Fin n, (if k = i ∨ k = j then x k else 1) by
      ext x
      rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]), Finset.prod_pair hij]; simp,
      setIntegral_euclidean_box_prod _ (fun _ ↦ measurableSet_Icc)
        (fun k u ↦ if k = i ∨ k = j then u else 1)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp only [true_or, ↓reduceIte, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_id]
      norm_num)

/-- Exact Voronoi second moment of `ℤⁿ`: `E(ℤⁿ) = n / 12`. -/
theorem voronoiSecondMoment_stdEuclideanLattice (n : ℕ) :
    voronoiSecondMoment (ZLattice.stdEuclideanLattice n) = (n : ℝ) / 12 := by
  rw [← trace_voronoiCorrelationMatrix, voronoiCorrelationMatrix_stdEuclideanLattice]
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact Voronoi NSM of `ℤⁿ` for `0 < n`: `G(ℤⁿ) = 1 / 12`. -/
theorem voronoiNSM_stdEuclideanLattice {n : ℕ} (hn : 0 < n) :
    voronoiNSM (ZLattice.stdEuclideanLattice n) = 1 / 12 := by
  rw [voronoiNSM_def, voronoiSecondMoment_stdEuclideanLattice,
    ZLattice.volume_voronoiCell_eq_covolume, covolume_stdEuclideanLattice,
    finrank_euclideanSpace_fin, Real.one_rpow, mul_one,
    div_div, mul_comm (12 : ℝ) (n : ℝ), ← div_div, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- Unit covolume `covolume (ℤ) = 1` in dimension `1`. -/
theorem covolume_stdEuclideanLattice_one :
    ZLattice.covolume (ZLattice.stdEuclideanLattice 1) volume = 1 := covolume_stdEuclideanLattice 1

/-- Exact Voronoi second moment `E(ℤ) = 1 / 12` in dimension `1`. -/
theorem voronoiSecondMoment_stdEuclideanLattice_one :
    voronoiSecondMoment (ZLattice.stdEuclideanLattice 1) = 1 / 12 := by
  simpa using voronoiSecondMoment_stdEuclideanLattice 1

/-- Exact Voronoi NSM `G(ℤ) = 1 / 12` in dimension `1`. -/
theorem voronoiNSM_stdEuclideanLattice_one :
    voronoiNSM (ZLattice.stdEuclideanLattice 1) = 1 / 12 := voronoiNSM_stdEuclideanLattice one_pos

/-- Exact Voronoi correlation matrix `R(ℤ) = (1 / 12) I₁` in dimension `1`. -/
theorem voronoiCorrelationMatrix_stdEuclideanLattice_one :
    voronoiCorrelationMatrix (ZLattice.stdEuclideanLattice 1) =
      (1 / 12 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  voronoiCorrelationMatrix_stdEuclideanLattice 1

/-- Coordinatewise floor quantizer `Q_floor(x)_i = ⌊x_i⌋` for `ℤⁿ`. -/
def floorQuantizer (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (⌊x i⌋ : ℝ)

/-- Definitional unfolding of `PaperLib.InformationTheory.floorQuantizer`. -/
theorem floorQuantizer_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    floorQuantizer n x = WithLp.toLp 2 fun i ↦ (⌊x i⌋ : ℝ) := by rfl

@[simp, grind =] theorem floorQuantizer_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    floorQuantizer n x i = (⌊x i⌋ : ℝ) := by rfl

/-- `floorQuantizer n` is a Borel-measurable lattice quantizer for `ℤⁿ`. -/
theorem isLatticeQuantizer_floorQuantizer (n : ℕ) :
    IsLatticeQuantizer (ZLattice.stdEuclideanLattice n) (floorQuantizer n) :=
  (isLatticeQuantizer_iff _ _).mpr
    ⟨(MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp (Measurable.of_eval fun i ↦
        measurable_from_top.comp (Int.measurable_floor (R := ℝ).comp
          (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable)),
      fun x ↦ ZLattice.mem_stdEuclideanLattice_iff.2 fun i ↦ ⟨⌊x i⌋, rfl⟩,
      fun x y hy ↦ by ext i; obtain ⟨m, hm⟩ := (ZLattice.mem_stdEuclideanLattice_iff.1 hy) i
                      simp [hm, Int.floor_add_intCast]⟩

/-- The fundamental decision region of `floorQuantizer n` is the half-open unit cube `[0, 1)ⁿ`. -/
theorem quantizerRegion_floorQuantizer (n : ℕ) :
    quantizerRegion (floorQuantizer n) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Ico (0 : ℝ) 1} := by
  ext x; simp only [mem_quantizerRegion_iff, Set.mem_ofPred_eq, Set.mem_Ico]
  refine ⟨fun hx i ↦ Int.floor_eq_zero_iff.mp (Int.cast_eq_zero.mp
      (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx : (⌊x i⌋ : ℝ) = 0)),
    fun hx ↦ by ext i; simp [floorQuantizer_apply, Int.floor_eq_zero_iff.mpr (hx i)]⟩

/-- In dimension `1`, the fundamental decision region of `floorQuantizer 1` is `[0, 1)`. -/
theorem quantizerRegion_floorQuantizer_one :
    quantizerRegion (floorQuantizer 1) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (0 : ℝ) 1} := by
  rw [quantizerRegion_floorQuantizer]; ext x; simp

/-- Second moment of the floor quantizer on `ℤⁿ`: `E(Q_floor) = n / 3`. -/
theorem quantizerSecondMoment_floorQuantizer (n : ℕ) :
    quantizerSecondMoment (floorQuantizer n) = (n : ℝ) / 3 := by
  have hQ := isLatticeQuantizer_floorQuantizer n
  rw [quantizerSecondMoment_def, hQ.volume_real_quantizerRegion_eq_covolume,
    covolume_stdEuclideanLattice, div_one, quantizerRegion_floorQuantizer]
  have hbdd : Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Ico (0 : ℝ) 1} := by
    have hcpt : IsCompact
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} := by
      rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} =
          (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' Set.univ.pi (fun _ ↦ Set.Icc 0 1) by
        ext; simp [Set.mem_Icc, Pi.le_def, forall_and]]
      exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    exact hcpt.isBounded.subset fun _ hx i ↦ Set.Ico_subset_Icc_self (hx i)
  have hbox_int : ∀ i : Fin n,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x i ^ 2)
        {x : EuclideanSpace ℝ (Fin n) | ∀ k : Fin n, x k ∈ Set.Ico (0 : ℝ) 1} volume := fun i ↦
    (integrableOn_norm_sq_of_isBounded hbdd).mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        obtain ⟨hlo, hhi⟩ := abs_le.1 (PiLp.norm_apply_le x i)
        exact sq_le_sq' hlo hhi)
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) = fun x ↦ ∑ i : Fin n, x i ^ 2 by
      ext x; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs],
    integral_finsetSum _ fun i _ ↦ hbox_int i]
  have h1 : ∫ _u in Set.Ico (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le zero_le_one]; norm_num
  have hsq : ∫ u in Set.Ico (0 : ℝ) 1, u ^ 2 = 1 / 3 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  simp_rw [setIntegral_box_coord_sq _ measurableSet_Ico h1, hsq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Normalized second moment of the floor quantizer on `ℤⁿ` (`0 < n`): `G(Q_floor) = 1 / 3`. -/
theorem quantizerNSM_floorQuantizer {n : ℕ} (hn : 0 < n) :
    quantizerNSM (floorQuantizer n) = 1 / 3 := by
  have hQ := isLatticeQuantizer_floorQuantizer n
  rw [quantizerNSM_def, quantizerSecondMoment_floorQuantizer,
    hQ.volume_real_quantizerRegion_eq_covolume, covolume_stdEuclideanLattice,
    finrank_euclideanSpace_fin, Real.one_rpow, mul_one,
    div_div, mul_comm (3 : ℝ) (n : ℝ), ← div_div, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- Sharp separation witness on `ℤ ⊂ ℝ¹`: `G(ℤ) = 1 / 12 < 1 / 3 = G(Q_floor)`. -/
theorem voronoiNSM_lt_quantizerNSM_floorQuantizer_one :
    voronoiNSM (ZLattice.stdEuclideanLattice 1) < quantizerNSM (floorQuantizer 1) := by
  rw [voronoiNSM_stdEuclideanLattice_one, quantizerNSM_floorQuantizer one_pos]; norm_num

/-- Non-tautology witness: the constant zero map is not a lattice quantizer for `ℤ ⊂ ℝ¹`. -/
theorem not_isLatticeQuantizer_zero_stdEuclideanLattice_one :
    ¬ IsLatticeQuantizer (ZLattice.stdEuclideanLattice 1) 0 := by
  intro hQ
  have h := hQ.map_add_mem 0 (y := EuclideanSpace.single 0 1)
    (ZLattice.mem_stdEuclideanLattice_iff.2 fun i ↦ ⟨1, by rw [Fin.eq_zero i]; simp⟩)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h

/-- Non-tautology witness: `floorQuantizer 1` is not a minimum-distance quantizer. -/
theorem not_isMinDistQuantizer_floorQuantizer_one :
    ¬ IsMinDistQuantizer (ZLattice.stdEuclideanLattice 1) (floorQuantizer 1) := by
  intro hQ
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 4 : ℝ)
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hle := hQ.norm_sub_le x (y := y)
    (ZLattice.mem_stdEuclideanLattice_iff.2 fun i ↦ ⟨1, by rw [Fin.eq_zero i]; simp [y]⟩)
  rw [show floorQuantizer 1 x = 0 by
    ext i; simp only [floorQuantizer_apply, PiLp.zero_apply, Int.cast_eq_zero,
      Int.floor_eq_zero_iff, x]; norm_num, sub_zero] at hle
  have hnorm_x : ‖x‖ = 3 / 4 := by
    rw [EuclideanSpace.norm_eq]; simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, x, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hnorm_xy : ‖x - y‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq]; simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, x, y,
      PiLp.single_apply, ite_true]
    rw [show (3 / 4 - 1 : ℝ) ^ 2 = (1 / 4 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  linarith

end CubicAndOneDimWitnesses
end PaperLib.InformationTheory
end
