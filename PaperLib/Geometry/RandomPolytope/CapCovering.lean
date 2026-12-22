module

public import PaperLib.Geometry.RandomPolytope.BoundaryCap
public import PaperLib.Geometry.RandomPolytope.BoundarySample

import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Sphere Covering Nets, Local Packing, Boundary-Cap Hausdorff Equivalence, and Empty-Cap Bounds

Reusable geometric covering and probabilistic avoidance lemmas for boundary caps of `C²_+` convex
bodies:
- Uniform Euclidean Hausdorff covering nets (`Metric.exists_sphere_covering_net`) and local
  separated packings (`Metric.exists_sphere_local_packing`) on `Metric.sphere (0 : E) 1` in
  dimension `d ≥ 2`.
- Boundary-cap hitting criteria controlling
  `Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)`
  (`ConvexBody.hausdorffDist_le_of_forall_boundaryCap_nonempty` and
  `ConvexBody.le_hausdorffDist_of_boundaryCap_empty`).
- A second-moment / Chebyshev upper bound on the probability that none of a finite family of
  pairwise disjoint measurable sets is avoided by all `n` independent samples
  (`MeasureTheory.second_moment_disjoint_avoidance_le`).

## Main declarations

- **Sphere nets & packing** (`Metric`): `Metric.exists_sphere_covering_net`,
  `Metric.exists_sphere_local_packing`.
- **Boundary-cap Hausdorff bounds** (`ConvexBody`):
  `ConvexBody.hausdorffDist_le_of_forall_boundaryCap_nonempty`,
  `ConvexBody.le_hausdorffDist_of_boundaryCap_empty`.
- **Product-measure second-moment avoidance** (`MeasureTheory`):
  `MeasureTheory.second_moment_disjoint_avoidance_le`.
- **Non-vacuity witness** (`ConvexBody`):
  `ConvexBody.boundaryCap_hausdorffDist_unitBall_two_witness`.

## References

* Joscha Prochno, Carsten Schütt, Mathias Sonnleitner, Elisabeth M. Werner, *Random
  approximation of convex bodies in Hausdorff metric*, arXiv:2404.02870 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace

/-! ### 1. Sphere Covering Nets and Local Separated Packings -/

namespace Metric

private lemma sphere_measure_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    0 < μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) ∧
    μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) < ∞ ∧
    (∃ r₀_S γ₀_S : ℝ, 0 < r₀_S ∧ 0 < γ₀_S ∧
      ∀ u ∈ Metric.sphere (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ r₀_S →
        ENNReal.ofReal (γ₀_S * r ^ (Module.finrank ℝ E - 1)) ≤
          μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1 ∩ Metric.closedBall u r)) ∧
    (∃ C_S : ℝ, 0 < C_S ∧ ∀ u : E, ∀ r : ℝ, 0 < r →
      μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1 ∩ Metric.closedBall u r) ≤
        ENNReal.ofReal (C_S * r ^ (Module.finrank ℝ E - 1))) := by
  let B : ConvexBody E := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB_C2 : B.IsC2Plus := ConvexBody.IsC2Plus.closedBall (0 : E) zero_lt_one
  have hB_fr : frontier (B : Set E) = Metric.sphere (0 : E) 1 := by
    rw [ConvexBody.coe_closedBall, frontier_closedBall 0 one_ne_zero]
  obtain ⟨hpos, hfin⟩ := hB_C2.euclideanHausdorffMeasure_frontier_pos_and_lt_top hdim
  obtain ⟨r₀_S, γ₀_S, hr₀, hγ₀, hahlf⟩ := hB_C2.exists_frontier_lower_ahlfors hdim
  rw [hB_fr] at hpos hfin
  simp_rw [hB_fr] at hahlf
  let d := Module.finrank ℝ E
  let C_S : ℝ := (d : ℝ) * (2 : ℝ) ^ (d - 1) * ConvexBody.unitBallVol d
  have hC_S_pos : 0 < C_S := mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity))
    (ConvexBody.unitBallVol_pos d)
  refine ⟨hpos, hfin, ⟨r₀_S, γ₀_S, hr₀, hγ₀, hahlf⟩, ⟨C_S, hC_S_pos, fun u r hr ↦ ?_⟩⟩
  have hsub : Metric.sphere (0 : E) 1 ∩ Metric.closedBall u r ⊆
      frontier (Metric.ball (0 : E) 1) ∩ Metric.ball u (2 * r) := by
    rw [frontier_ball 0 one_ne_zero]
    exact Set.inter_subset_inter_right _ (Metric.closedBall_subset_ball (by linarith))
  have hupp := (measure_mono hsub).trans
    ((convex_ball (0 : E) 1).euclideanHausdorffMeasure_frontier_inter_ball_le
      isOpen_ball u (by positivity : 0 < 2 * r))
  have hvol : (volume : Measure E) (Metric.ball (0 : E) 1) =
      ENNReal.ofReal (ConvexBody.unitBallVol d) := by
    have h1 : (volume : Measure E).real (Metric.ball (0 : E) 1) = ConvexBody.unitBallVol d := by
      rw [TauCeti.volume_real_unitBall, ConvexBody.unitBallVol_def, TauCeti.volume_real_unitBall,
        finrank_euclideanSpace_fin]
    rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real_def, h1]
  refine hupp.trans_eq ?_
  rw [hvol, ← ENNReal.ofReal_natCast (Module.finrank ℝ E),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))]
  congr 1; dsimp [C_S, d]; rw [mul_pow]; ring

/-- **Global sphere `ρ`-covering net**: in any finite-dimensional real inner product space `E` of
dimension `d ≥ 2`, there exist constants `C_net > 0` and `ρ_max > 0` such that every `0 < ρ ≤ ρ_max`
admits a finite `ρ`-net `Y ⊆ Metric.sphere (0 : E) 1` with `Y.card * ρ ^ (d - 1) ≤ C_net`. -/
theorem exists_sphere_covering_net {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ C_net ρ_max : ℝ, 0 < C_net ∧ 0 < ρ_max ∧ ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ_max →
      ∃ Y : Finset E, (Y : Set E) ⊆ Metric.sphere (0 : E) 1 ∧
        Metric.sphere (0 : E) 1 ⊆ ⋃ u ∈ Y, Metric.closedBall u ρ ∧
        (Y.card : ℝ) * ρ ^ (Module.finrank ℝ E - 1) ≤ C_net := by
  classical
  obtain ⟨-, hfin, ⟨r₀_S, γ₀_S, hr₀, hγ₀, hahlf⟩, -⟩ := sphere_measure_bounds (E := E) hdim
  set P_S : ℝ := (μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1)).toReal
  let C_net : ℝ := (P_S + 1) * (2 : ℝ) ^ (Module.finrank ℝ E - 1) / γ₀_S
  have hC_net : 0 < C_net := by
    have : 0 ≤ P_S := ENNReal.toReal_nonneg; positivity
  refine ⟨C_net, 2 * r₀_S, hC_net, mul_pos two_pos hr₀, fun {ρ} hρ hρ_le ↦ ?_⟩
  let ε : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hcard_le : ∀ s : Finset E, (s : Set E) ⊆ Metric.sphere (0 : E) 1 →
      Metric.IsSeparated ε (s : Set E) →
      (s.card : ℝ) * ρ ^ (Module.finrank ℝ E - 1) ≤ C_net := fun s hs_sub hs_sep ↦ by
    have hdisj : (s : Set E).PairwiseDisjoint
        (fun u ↦ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u (ρ / 2)) :=
      fun u hu v hv huv ↦ (hs_sep.pairwiseDisjoint_closedBall hu hv huv).mono
        Set.inter_subset_right Set.inter_subset_right
    have hunion_sub : (⋃ u ∈ s, (Metric.sphere (0 : E) 1 ∩ Metric.closedBall u (ρ / 2))) ⊆
        Metric.sphere (0 : E) 1 := Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
    have hsum : ENNReal.ofReal ((s.card : ℝ) * (γ₀_S * (ρ / 2) ^ (Module.finrank ℝ E - 1))) ≤
        μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const]
      refine (Finset.sum_le_sum fun u hu ↦
        hahlf u (hs_sub (Finset.mem_coe.mpr hu)) (ρ / 2) (half_pos hρ) (by linarith)).trans ?_
      rw [← measure_biUnion_finset hdisj fun _ _ ↦
        (isClosed_sphere.measurableSet.inter measurableSet_closedBall)]
      exact measure_mono hunion_sub
    have hsum_real : (s.card : ℝ) * (γ₀_S * (ρ / 2) ^ (Module.finrank ℝ E - 1)) ≤ P_S := by
      have h1 := ENNReal.toReal_mono hfin.ne hsum
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hpow : (ρ / 2) ^ (Module.finrank ℝ E - 1) =
        ρ ^ (Module.finrank ℝ E - 1) / (2 : ℝ) ^ (Module.finrank ℝ E - 1) := div_pow ρ 2 _
    rw [hpow] at hsum_real
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank ℝ E - 1) := by positivity
    rw [show (s.card : ℝ) * (γ₀_S * (ρ ^ (Module.finrank ℝ E - 1) /
        (2 : ℝ) ^ (Module.finrank ℝ E - 1))) =
        ((s.card : ℝ) * ρ ^ (Module.finrank ℝ E - 1)) *
          (γ₀_S / (2 : ℝ) ^ (Module.finrank ℝ E - 1)) by ring] at hsum_real
    have h1 : (s.card : ℝ) * ρ ^ (Module.finrank ℝ E - 1) ≤
        P_S * (2 : ℝ) ^ (Module.finrank ℝ E - 1) / γ₀_S := by
      rw [le_div_iff₀ hγ₀]
      have hmul := mul_le_mul_of_nonneg_right hsum_real h2pow_pos.le
      calc (s.card : ℝ) * ρ ^ (Module.finrank ℝ E - 1) * γ₀_S
          = (s.card : ℝ) * ρ ^ (Module.finrank ℝ E - 1) *
              (γ₀_S / (2 : ℝ) ^ (Module.finrank ℝ E - 1)) *
              (2 : ℝ) ^ (Module.finrank ℝ E - 1) := by field_simp [h2pow_pos.ne']
        _ ≤ P_S * (2 : ℝ) ^ (Module.finrank ℝ E - 1) := hmul
    exact h1.trans (by
      dsimp [C_net]; gcongr; exact le_add_of_nonneg_right zero_le_one)
  have hpack_le : (Metric.packingNumber ε (Metric.sphere (0 : E) 1) : ℝ≥0∞) ≤
      ENNReal.ofReal (C_net / ρ ^ (Module.finrank ℝ E - 1)) :=
    TauCeti.packingNumber_le_of_forall_finset_card_le ENNReal.ofReal_ne_top
      fun s hs_sub hs_sep ↦ by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (pow_pos hρ _)).mpr (hcard_le s hs_sub hs_sep))
  have hpack_ne_top : Metric.packingNumber ε (Metric.sphere (0 : E) 1) ≠ ⊤ := fun htop ↦
    ENNReal.ofReal_ne_top (top_le_iff.mp (by rwa [htop, ENat.toENNReal_top] at hpack_le))
  let N : Set E := Metric.maximalSeparatedSet ε (Metric.sphere (0 : E) 1)
  have hN_fin : N.Finite := Set.encard_ne_top_iff.mp
    (by rw [Metric.encard_maximalSeparatedSet hpack_ne_top]; exact hpack_ne_top)
  let Y : Finset E := hN_fin.toFinset
  have hY_coe : (Y : Set E) = N := hN_fin.coe_toFinset
  have hY_sub : (Y : Set E) ⊆ Metric.sphere (0 : E) 1 :=
    hY_coe.trans_subset Metric.maximalSeparatedSet_subset
  have hY_cov : Metric.sphere (0 : E) 1 ⊆ ⋃ u ∈ Y, Metric.closedBall u ρ := fun x hx ↦ by
    obtain ⟨y, hyN, hxy⟩ := Set.mem_iUnion₂.mp
      (Metric.isCover_iff_subset_iUnion_closedBall.mp
        (Metric.isCover_maximalSeparatedSet (A := Metric.sphere (0 : E) 1) hpack_ne_top) hx)
    exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_coe.mp (hY_coe.symm ▸ hyN), hxy⟩
  exact ⟨Y, hY_sub, hY_cov, hcard_le Y hY_sub
    (by rw [hY_coe]; exact Metric.isSeparated_maximalSeparatedSet)⟩

/-- **Local sphere `δ`-separated packing**: in dimension `d ≥ 2`, every neighborhood
`Metric.sphere (0 : E) 1 ∩ Metric.closedBall u₀ ρ₀` (`u₀ ∈ sphere 0 1`, `ρ₀ > 0`) admits constants
`c_pack > 0` and `δ_max > 0` such that for every `0 < δ ≤ δ_max` there is a `δ`-separated finite
subset `S` of cardinality `c_pack ≤ S.card * δ ^ (d - 1)`. -/
theorem exists_sphere_local_packing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {u₀ : E} (hu₀ : u₀ ∈ Metric.sphere (0 : E) 1)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ c_pack δ_max : ℝ, 0 < c_pack ∧ 0 < δ_max ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_max →
      ∃ S : Finset E, (S : Set E) ⊆ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u₀ ρ₀ ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ < dist u v) ∧
        c_pack ≤ (S.card : ℝ) * δ ^ (Module.finrank ℝ E - 1) := by
  classical
  obtain ⟨-, hfin, ⟨r₀_S, γ₀_S, hr₀, hγ₀, hahlf⟩, ⟨C_S, hC_S, hupp⟩⟩ :=
    sphere_measure_bounds (E := E) hdim
  let A : Set E := Metric.sphere (0 : E) 1 ∩ Metric.closedBall u₀ ρ₀
  let r₁ : ℝ := min ρ₀ r₀_S
  have hr₁_pos : 0 < r₁ := lt_min hρ₀ hr₀
  have hA_low : ENNReal.ofReal (γ₀_S * r₁ ^ (Module.finrank ℝ E - 1)) ≤
      μHE[Module.finrank ℝ E - 1] A :=
    (hahlf u₀ hu₀ r₁ hr₁_pos (min_le_right _ _)).trans
      (measure_mono (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall
        (min_le_left _ _))))
  let c_pack : ℝ := γ₀_S * r₁ ^ (Module.finrank ℝ E - 1) / C_S
  have hc_pack : 0 < c_pack := div_pos (mul_pos hγ₀ (pow_pos hr₁_pos _)) hC_S
  refine ⟨c_pack, 2 * r₀_S, hc_pack, mul_pos two_pos hr₀, fun {δ} hδ hδ_le ↦ ?_⟩
  let ε : ℝ≥0 := ⟨δ, hδ.le⟩
  have hcard_le : ∀ s : Finset E, (s : Set E) ⊆ A → Metric.IsSeparated ε (s : Set E) →
      (s.card : ℝ) ≤ (μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1)).toReal /
        (γ₀_S * (δ / 2) ^ (Module.finrank ℝ E - 1)) := fun s hs_sub hs_sep ↦ by
    have hdisj : (s : Set E).PairwiseDisjoint
        (fun u ↦ Metric.sphere (0 : E) 1 ∩ Metric.closedBall u (δ / 2)) :=
      fun u hu v hv huv ↦ (hs_sep.pairwiseDisjoint_closedBall hu hv huv).mono
        Set.inter_subset_right Set.inter_subset_right
    have hsum : ENNReal.ofReal ((s.card : ℝ) * (γ₀_S * (δ / 2) ^ (Module.finrank ℝ E - 1))) ≤
        μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const]
      refine (Finset.sum_le_sum fun u hu ↦
        hahlf u (hs_sub (Finset.mem_coe.mpr hu)).1 (δ / 2) (half_pos hδ) (by linarith)).trans ?_
      rw [← measure_biUnion_finset hdisj fun _ _ ↦
        (isClosed_sphere.measurableSet.inter measurableSet_closedBall)]
      exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
    have hreal : (s.card : ℝ) * (γ₀_S * (δ / 2) ^ (Module.finrank ℝ E - 1)) ≤
        (μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1)).toReal := by
      have h1 := ENNReal.toReal_mono hfin.ne hsum
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    exact (le_div_iff₀ (mul_pos hγ₀ (pow_pos (half_pos hδ) _))).mpr hreal
  let B_bd : ℝ := (μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1)).toReal /
    (γ₀_S * (δ / 2) ^ (Module.finrank ℝ E - 1))
  have hpack_le : (Metric.packingNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal B_bd :=
    TauCeti.packingNumber_le_of_forall_finset_card_le ENNReal.ofReal_ne_top
      fun s hs_sub hs_sep ↦ by
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (hcard_le s hs_sub hs_sep)
  have hpack_ne_top : Metric.packingNumber ε A ≠ ⊤ := fun htop ↦
    ENNReal.ofReal_ne_top (top_le_iff.mp (by rwa [htop, ENat.toENNReal_top] at hpack_le))
  let N : Set E := Metric.maximalSeparatedSet ε A
  have hN_fin : N.Finite := Set.encard_ne_top_iff.mp
    (by rw [Metric.encard_maximalSeparatedSet hpack_ne_top]; exact hpack_ne_top)
  let S : Finset E := hN_fin.toFinset
  have hS_coe : (S : Set E) = N := hN_fin.coe_toFinset
  have hS_sub : (S : Set E) ⊆ A := hS_coe.trans_subset Metric.maximalSeparatedSet_subset
  have hS_sep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ < dist u v := fun u hu v hv huv ↦ by
    have huN : u ∈ Metric.maximalSeparatedSet ε A := by
      change u ∈ N; rw [← hS_coe]; exact hu
    have hvN : v ∈ Metric.maximalSeparatedSet ε A := by
      change v ∈ N; rw [← hS_coe]; exact hv
    have hsep := Metric.isSeparated_maximalSeparatedSet huN hvN huv
    dsimp only at hsep
    rw [edist_dist, show ((ε : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal δ by
      rw [ENNReal.ofReal_eq_coe_nnreal hδ.le]; rfl] at hsep
    by_contra hle; push Not at hle
    exact hsep.not_ge (ENNReal.ofReal_le_ofReal hle)
  have hA_cov : A ⊆ ⋃ u ∈ S, (Metric.sphere (0 : E) 1 ∩ Metric.closedBall u δ) := fun x hx ↦ by
    obtain ⟨y, hyN, hxy⟩ := Set.mem_iUnion₂.mp
      (Metric.isCover_iff_subset_iUnion_closedBall.mp
        (Metric.isCover_maximalSeparatedSet (A := A) hpack_ne_top) hx)
    exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_coe.mp (hS_coe.symm ▸ hyN), ⟨hx.1, hxy⟩⟩
  have hsum_upp : μHE[Module.finrank ℝ E - 1] A ≤
      ENNReal.ofReal ((S.card : ℝ) * (C_S * δ ^ (Module.finrank ℝ E - 1))) := by
    calc μHE[Module.finrank ℝ E - 1] A
        ≤ μHE[Module.finrank ℝ E - 1]
            (⋃ u ∈ S, (Metric.sphere (0 : E) 1 ∩ Metric.closedBall u δ)) := measure_mono hA_cov
      _ ≤ ∑ u ∈ S, μHE[Module.finrank ℝ E - 1] (Metric.sphere (0 : E) 1 ∩ Metric.closedBall u δ) :=
          measure_biUnion_finset_le S _
      _ ≤ ∑ _u ∈ S, ENNReal.ofReal (C_S * δ ^ (Module.finrank ℝ E - 1)) :=
          Finset.sum_le_sum fun u _ ↦ hupp u δ hδ
      _ = ENNReal.ofReal ((S.card : ℝ) * (C_S * δ ^ (Module.finrank ℝ E - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  have hreal_ineq : γ₀_S * r₁ ^ (Module.finrank ℝ E - 1) ≤
      (S.card : ℝ) * (C_S * δ ^ (Module.finrank ℝ E - 1)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hA_low.trans hsum_upp)
  refine ⟨S, hS_sub, hS_sep, ?_⟩
  rw [show c_pack = (γ₀_S * r₁ ^ (Module.finrank ℝ E - 1)) / C_S from rfl, div_le_iff₀ hC_S]
  linarith

end Metric

/-! ### 2. Boundary-Cap Hitting Criteria for Random Polytope Hausdorff Distance -/

namespace ConvexBody

/-- If every height-`r` boundary cap `K.boundaryCap u r` (`u ∈ sphere 0 1`) contains at least one
sample point `ω i`, then `Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) ≤ r`. -/
theorem hausdorffDist_le_of_forall_boundaryCap_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} {n : ℕ} (hn : 1 ≤ n) {ω : Fin n → E}
    (hω : Set.range ω ⊆ frontier (K : Set E)) {r : ℝ} (hr : 0 ≤ r)
    (hcov : ∀ u : Metric.sphere (0 : E) 1, (K.boundaryCap (u : E) r ∩ Set.range ω).Nonempty) :
    Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) ≤ r := by
  have : NeZero n := ⟨by omega⟩
  let C : Set E := Convex.randomBoundaryHull n ω
  have hCK : C ⊆ (K : Set E) :=
    Convex.randomBoundaryHull_subset_of_range_subset K.convex
      (hω.trans (frontier_subset_closure.trans_eq K.isClosed.closure_eq))
  have hC_cpt : IsCompact C := Convex.isCompact_randomBoundaryHull n ω
  have hC_ne : C.Nonempty := Convex.nonempty_randomBoundaryHull n ω
  refine Metric.hausdorffDist_le_of_infDist hr (fun w hw ↦ ?_)
    fun y hy ↦ by rw [Metric.infDist_zero_of_mem (hCK hy)]; exact hr
  obtain ⟨p, hpC, hp_min⟩ :=
    hC_cpt.exists_isMinOn hC_ne (continuous_const.dist continuous_id).continuousOn
  by_cases hwp : w = p
  · subst hwp; exact (Metric.infDist_le_dist_of_mem hpC).trans (by rw [dist_self]; exact hr)
  have hwp_pos : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwp)
  have hproj : ∀ z ∈ C, ⟪w - p, z - p⟫ ≤ 0 := fun z hz ↦ by
    by_contra hpos_inner; push Not at hpos_inner
    set t : ℝ := min 1 (⟪w - p, z - p⟫ / (‖z - p‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos_inner (by positivity))
    have hcomb_mem : (1 - t) • p + t • z ∈ C :=
      (Convex.convex_randomBoundaryHull n ω) hpC hz
        (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t)
    have hmin_d : dist w p ≤ dist w ((1 - t) • p + t • z) := isMinOn_iff.mp hp_min _ hcomb_mem
    rw [dist_eq_norm, dist_eq_norm] at hmin_d
    have hsq_le : ‖w - p‖ ^ 2 ≤ ‖w - ((1 - t) • p + t • z)‖ ^ 2 := by
      nlinarith [norm_nonneg (w - p)]
    have hexp : ‖w - ((1 - t) • p + t • z)‖ ^ 2 =
        ‖w - p‖ ^ 2 - 2 * t * ⟪w - p, z - p⟫ + t ^ 2 * ‖z - p‖ ^ 2 := by
      rw [show w - ((1 - t) • p + t • z) = (w - p) - t • (z - p) by module,
        norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have ht_bound : t * (‖z - p‖ ^ 2 + 1) ≤ ⟪w - p, z - p⟫ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [sq_nonneg ‖z - p‖]
  set u : E := ‖w - p‖⁻¹ • (w - p)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwp_pos.le), inv_mul_cancel₀ hwp_pos.ne']
  obtain ⟨z, hz_cap, i, rfl⟩ := hcov ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
  have hzC : ω i ∈ C := subset_convexHull ℝ (Set.range ω) (Set.mem_range_self i)
  have huz_le : ⟪u, ω i⟫ ≤ ⟪u, p⟫ := by
    have h2 : ⟪u, ω i - p⟫ ≤ 0 := by
      dsimp only [u]; rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hwp_pos.le) (hproj _ hzC)
    rw [inner_sub_right] at h2; linarith
  have hcap : K.innerSupportFun u - ⟪ω i, u⟫ ≤ r := (mem_boundaryCap_iff.mp hz_cap).2
  have huw : ⟪u, w⟫ ≤ K.innerSupportFun u := by
    rw [real_inner_comm]; exact K.inner_le_innerSupportFun u hw
  have hwp_eq : ‖w - p‖ = ⟪u, w⟫ - ⟪u, p⟫ := by
    rw [← inner_sub_right]; dsimp only [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hwp_pos.ne']
  calc Metric.infDist w C ≤ dist w p := Metric.infDist_le_dist_of_mem hpC
    _ = ‖w - p‖ := dist_eq_norm w p
    _ ≤ r := by rw [hwp_eq, real_inner_comm (ω i) u] at *; linarith

/-- If some boundary cap `K.boundaryCap u r` (`u ∈ sphere 0 1`) contains no sample point `ω i`,
then `r ≤ Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)` for `C²_+` convex
bodies `K`. -/
theorem le_hausdorffDist_of_boundaryCap_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E} (hK : K.IsC2Plus)
    {n : ℕ} (hn : 1 ≤ n) {ω : Fin n → E} (hω : Set.range ω ⊆ frontier (K : Set E))
    {r : ℝ} (u : Metric.sphere (0 : E) 1) (hemp : K.boundaryCap (u : E) r ∩ Set.range ω = ∅) :
    r ≤ Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) := by
  have : NeZero n := ⟨by omega⟩
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hu_ne : (u : E) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  let x_u : E := gradient K.innerSupportFun (u : E)
  have hx_u_K : x_u ∈ (K : Set E) :=
    (frontier_subset_closure.trans_eq K.isClosed.closure_eq) (hK.mem_frontier_gradient hu)
  have hx_u_inner : ⟪x_u, (u : E)⟫ = K.innerSupportFun (u : E) :=
    inner_gradient_self_eq (isC2Plus_iff.mp hK).1
      (fun y _ hc ↦ K.innerSupportFun_smul_of_nonneg y hc) hu_ne
  let H_half : Set E := {y : E | ⟪y, (u : E)⟫ ≤ K.innerSupportFun (u : E) - r}
  have hH_conv : Convex ℝ H_half := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change ⟪a • y₁ + b • y₂, (u : E)⟫ ≤ K.innerSupportFun (u : E) - r
    have h1 : ⟪y₁, (u : E)⟫ ≤ K.innerSupportFun (u : E) - r := hy₁
    have h2 : ⟪y₂, (u : E)⟫ ≤ K.innerSupportFun (u : E) - r := hy₂
    have h1a := mul_le_mul_of_nonneg_left h1 ha
    have h2b := mul_le_mul_of_nonneg_left h2 hb
    have hsum : a * (K.innerSupportFun (u : E) - r) + b * (K.innerSupportFun (u : E) - r) =
        K.innerSupportFun (u : E) - r := by
      linear_combination (K.innerSupportFun (u : E) - r) * hab
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith
  have hω_half : Set.range ω ⊆ H_half := by
    rintro _ ⟨i, rfl⟩
    by_contra hnot
    have hlt : K.innerSupportFun (u : E) - ⟪ω i, (u : E)⟫ ≤ r := by
      change ¬⟪ω i, (u : E)⟫ ≤ K.innerSupportFun (u : E) - r at hnot
      push Not at hnot; linarith
    have hmem : ω i ∈ K.boundaryCap (u : E) r ∩ Set.range ω :=
      ⟨mem_boundaryCap_iff.mpr ⟨hω ⟨i, rfl⟩, hlt⟩, Set.mem_range_self i⟩
    rw [hemp] at hmem; exact hmem
  have hC_half : Convex.randomBoundaryHull n ω ⊆ H_half :=
    Convex.randomBoundaryHull_subset_of_range_subset hH_conv hω_half
  have hC_ne : (Convex.randomBoundaryHull n ω).Nonempty := Convex.nonempty_randomBoundaryHull n ω
  have hC_cpt : IsCompact (Convex.randomBoundaryHull n ω) := Convex.isCompact_randomBoundaryHull n ω
  have hfin : Metric.hausdorffEDist (K : Set E) (Convex.randomBoundaryHull n ω) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty hC_ne K.isCompact.isBounded
      hC_cpt.isBounded
  have hinf : r ≤ Metric.infDist x_u (Convex.randomBoundaryHull n ω) := by
    refine (Metric.le_infDist hC_ne).mpr fun y hy ↦ ?_
    have hy_in : ⟪y, (u : E)⟫ ≤ K.innerSupportFun (u : E) - r := hC_half hy
    have h1 : r ≤ ⟪x_u - y, (u : E)⟫ := by rw [inner_sub_left, hx_u_inner]; linarith
    have h2 : ⟪x_u - y, (u : E)⟫ ≤ dist x_u y := by
      rw [dist_eq_norm]
      simpa [hu] using real_inner_le_norm (x_u - y) (u : E)
    exact h1.trans h2
  exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hx_u_K hfin)

end ConvexBody

/-! ### 3. Second-Moment Bound for Avoiding Pairwise Disjoint Events -/

namespace MeasureTheory

/-- **Second-moment avoidance bound for pairwise disjoint events**: let `ν` be a probability
measure on `E`, `n : ℕ`, and `{A u | u ∈ S}` a nonempty finite family of pairwise disjoint
measurable sets with `ν.real (A u) ≤ p_max < 1`. Under the product measure `ν^{\otimes n}`,
the probability that every `A u` (`u ∈ S`) contains at least one coordinate is at most
`(∑ u ∈ S, (1 - ν.real (A u)) ^ n)⁻¹`. -/
theorem second_moment_disjoint_avoidance_le {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (n : ℕ) (S : Finset E) (hS_ne : S.Nonempty) (A : E → Set E)
    (hA_meas : ∀ u ∈ S, MeasurableSet (A u)) (hA_disj : (S : Set E).PairwiseDisjoint A)
    {p_max : ℝ} (hp_max : p_max < 1) (hp_ub : ∀ u ∈ S, (ν (A u)).toReal ≤ p_max) :
    let μ_n : Measure (Fin n → E) := Measure.pi (fun _ : Fin n ↦ ν)
    let E_u : E → Set (Fin n → E) := fun u ↦ Set.univ.pi (fun _ : Fin n ↦ (A u)ᶜ)
    0 < ∑ u ∈ S, (1 - (ν (A u)).toReal) ^ n ∧
    μ_n.real {ω : Fin n → E | ∀ u ∈ S, ω ∉ E_u u} ≤
      (∑ u ∈ S, (1 - (ν (A u)).toReal) ^ n)⁻¹ := by
  classical
  let μ_n : Measure (Fin n → E) := Measure.pi (fun _ : Fin n ↦ ν)
  let E_u : E → Set (Fin n → E) := fun u ↦ Set.univ.pi (fun _ : Fin n ↦ (A u)ᶜ)
  have : IsProbabilityMeasure μ_n := by dsimp [μ_n]; infer_instance
  have hEu_meas : ∀ u ∈ S, MeasurableSet (E_u u) := fun u hu ↦
    MeasurableSet.univ_pi fun _ ↦ (hA_meas u hu).compl
  have hp_compl : ∀ u ∈ S, (ν (A u)ᶜ).toReal = 1 - (ν (A u)).toReal := fun u hu ↦ by
    rw [← measureReal_def, measureReal_compl (hA_meas u hu), probReal_univ]; rfl
  have hEu_real : ∀ u ∈ S, μ_n.real (E_u u) = (1 - (ν (A u)).toReal) ^ n := fun u hu ↦ by
    rw [measureReal_def, show μ_n = Measure.pi (fun _ : Fin n ↦ ν) from rfl, Measure.pi_pi,
      Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow, hp_compl u hu]
  have hp_lt1 : ∀ u ∈ S, (ν (A u)).toReal < 1 := fun u hu ↦ (hp_ub u hu).trans_lt hp_max
  have hm_pos : 0 < ∑ u ∈ S, (1 - (ν (A u)).toReal) ^ n :=
    Finset.sum_pos (fun u hu ↦ pow_pos (by linarith [hp_lt1 u hu]) n) hS_ne
  refine ⟨hm_pos, ?_⟩
  let f : E → (Fin n → E) → ℝ := fun u ↦ (E_u u).indicator (fun _ ↦ 1)
  have hf_int : ∀ u ∈ S, Integrable (f u) μ_n := fun u hu ↦
    (integrable_const (1 : ℝ)).indicator (hEu_meas u hu)
  have hf_mul_int : ∀ u ∈ S, ∀ v ∈ S, Integrable (fun ω ↦ f u ω * f v ω) μ_n :=
    fun u hu v hv ↦ by
      have hmul_eq : (fun ω ↦ f u ω * f v ω) = (E_u u ∩ E_u v).indicator (fun _ ↦ (1 : ℝ)) :=
        funext fun ω ↦ by dsimp [f]; by_cases h1 : ω ∈ E_u u <;> by_cases h2 : ω ∈ E_u v <;>
          simp [h1, h2]
      rw [hmul_eq]
      exact (integrable_const (1 : ℝ)).indicator ((hEu_meas u hu).inter (hEu_meas v hv))
  let Z : (Fin n → E) → ℝ := fun ω ↦ ∑ u ∈ S, f u ω
  have hZ_int : Integrable Z μ_n := integrable_finsetSum S hf_int
  have hZ_sq_eq : (fun ω ↦ Z ω ^ 2) = fun ω ↦ ∑ u ∈ S, ∑ v ∈ S, f u ω * f v ω :=
    funext fun ω ↦ by dsimp [Z]; rw [sq, Finset.sum_mul_sum]
  have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) μ_n := by
    rw [hZ_sq_eq]
    exact integrable_finsetSum S fun u hu ↦ integrable_finsetSum S fun v hv ↦ hf_mul_int u hu v hv
  let m : ℝ := ∑ u ∈ S, (1 - (ν (A u)).toReal) ^ n
  have hEZ : ∫ ω, Z ω ∂μ_n = m := by
    dsimp [Z]; rw [integral_finsetSum S hf_int]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [integral_indicator_const _ (hEu_meas u hu), smul_eq_mul, mul_one, hEu_real u hu]
  have hEuv : ∀ u ∈ S, ∀ v ∈ S,
      ∫ ω, f u ω * f v ω ∂μ_n - μ_n.real (E_u u) * μ_n.real (E_u v) ≤
        if u = v then μ_n.real (E_u u) else 0 := fun u hu v hv ↦ by
    have hmul_eq : (fun ω ↦ f u ω * f v ω) = (E_u u ∩ E_u v).indicator (fun _ ↦ (1 : ℝ)) :=
      funext fun ω ↦ by dsimp [f]; by_cases h1 : ω ∈ E_u u <;> by_cases h2 : ω ∈ E_u v <;>
        simp [h1, h2]
    rw [hmul_eq, integral_indicator_const _ ((hEu_meas u hu).inter (hEu_meas v hv)), smul_eq_mul,
      mul_one]
    by_cases huv : u = v
    · subst huv; simp only [ite_true, Set.inter_self]
      linarith [sq_nonneg (μ_n.real (E_u u))]
    · simp only [huv, ite_false]
      have hinter_eq : E_u u ∩ E_u v = Set.univ.pi (fun _ : Fin n ↦ (A u ∪ A v)ᶜ) := by
        ext ω
        simp only [E_u, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_compl_iff, Set.mem_union,
          not_or]
        exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩,
          fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
      have hdisj : Disjoint (A u) (A v) := hA_disj hu hv huv
      have hunion_le : (ν (A u)).toReal + (ν (A v)).toReal ≤ 1 := by
        rw [← measureReal_def, ← measureReal_def,
          ← measureReal_union hdisj (hA_meas v hv) (measure_ne_top _ _) (measure_ne_top _ _)]
        exact (measureReal_mono (μ := ν) (Set.subset_univ _)
          (measure_ne_top ν Set.univ)).trans_eq probReal_univ
      have hcompl_uv : (ν (A u ∪ A v)ᶜ).toReal =
          1 - (ν (A u)).toReal - (ν (A v)).toReal := by
        rw [← measureReal_def, measureReal_compl ((hA_meas u hu).union (hA_meas v hv)),
          probReal_univ,
          measureReal_union hdisj (hA_meas v hv) (measure_ne_top _ _) (measure_ne_top _ _)]
        dsimp [Measure.real]; ring
      have hmeas_uv : μ_n.real (E_u u ∩ E_u v) =
          (1 - (ν (A u)).toReal - (ν (A v)).toReal) ^ n := by
        rw [hinter_eq, measureReal_def, show μ_n = Measure.pi (fun _ : Fin n ↦ ν) from rfl,
          Measure.pi_pi, Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow, hcompl_uv]
      have h1uv : 1 - (ν (A u)).toReal - (ν (A v)).toReal ≤
          (1 - (ν (A u)).toReal) * (1 - (ν (A v)).toReal) := by
        have hnn : 0 ≤ (ν (A u)).toReal * (ν (A v)).toReal :=
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        linarith
      have hpow_le : (1 - (ν (A u)).toReal - (ν (A v)).toReal) ^ n ≤
          (1 - (ν (A u)).toReal) ^ n * (1 - (ν (A v)).toReal) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) h1uv n
      rw [hEu_real u hu, hEu_real v hv, hmeas_uv]; linarith
  have hvar_le : ∫ ω, (Z ω - m) ^ 2 ∂μ_n ≤ m := by
    have hvar_eq : ∫ ω, (Z ω - m) ^ 2 ∂μ_n = ∫ ω, Z ω ^ 2 ∂μ_n - m ^ 2 := by
      have hsub : (fun ω ↦ (Z ω - m) ^ 2) = fun ω ↦ Z ω ^ 2 - (2 * m * Z ω - m ^ 2) :=
        funext fun ω ↦ by ring
      rw [hsub, integral_sub (f := fun ω ↦ Z ω ^ 2) (g := fun ω ↦ 2 * m * Z ω - m ^ 2)
          hZ_sq_int ((hZ_int.const_mul (2 * m)).sub (integrable_const _)),
        integral_sub (f := fun ω ↦ 2 * m * Z ω) (g := fun _ ↦ m ^ 2)
          (hZ_int.const_mul (2 * m)) (integrable_const _),
        integral_const_mul, hEZ, integral_const, probReal_univ, one_smul]
      ring
    rw [hvar_eq, hZ_sq_eq, integral_finsetSum S fun u hu ↦
      integrable_finsetSum S fun v hv ↦ hf_mul_int u hu v hv]
    have hm_sq : m ^ 2 = ∑ u ∈ S, ∑ v ∈ S, μ_n.real (E_u u) * μ_n.real (E_u v) := by
      have hm_eq : m = ∑ u ∈ S, μ_n.real (E_u u) :=
        Finset.sum_congr rfl fun u hu ↦ (hEu_real u hu).symm
      rw [hm_eq, sq, Finset.sum_mul_sum]
    have hrow : ∀ u ∈ S,
        ∫ ω, (∑ v ∈ S, f u ω * f v ω) ∂μ_n = ∑ v ∈ S, ∫ ω, f u ω * f v ω ∂μ_n :=
      fun u hu ↦ integral_finsetSum S fun v hv ↦ hf_mul_int u hu v hv
    rw [hm_sq, ← Finset.sum_sub_distrib]
    calc ∑ u ∈ S, ((∫ ω, (∑ v ∈ S, f u ω * f v ω) ∂μ_n) -
            ∑ v ∈ S, μ_n.real (E_u u) * μ_n.real (E_u v))
        = ∑ u ∈ S, ((∑ v ∈ S, ∫ ω, f u ω * f v ω ∂μ_n) -
            ∑ v ∈ S, μ_n.real (E_u u) * μ_n.real (E_u v)) :=
          Finset.sum_congr rfl fun u hu ↦ by rw [hrow u hu]
      _ = ∑ u ∈ S, ∑ v ∈ S, (∫ ω, f u ω * f v ω ∂μ_n - μ_n.real (E_u u) * μ_n.real (E_u v)) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ u ∈ S, ∑ v ∈ S, (if u = v then μ_n.real (E_u u) else 0) :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hEuv u hu v hv
      _ = ∑ u ∈ S, μ_n.real (E_u u) :=
          Finset.sum_congr rfl fun u hu ↦ by simp [hu]
      _ = m := Finset.sum_congr rfl fun u hu ↦ hEu_real u hu
  let B : Set (Fin n → E) := {ω : Fin n → E | ∀ u ∈ S, ω ∉ E_u u}
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋂ u ∈ S, (E_u u)ᶜ by ext ω; simp [B]]
    exact MeasurableSet.biInter S.countable_toSet fun u hu ↦ (hEu_meas u hu).compl
  have hB_ind : ∀ ω : Fin n → E, B.indicator (fun _ ↦ m ^ 2) ω ≤ (Z ω - m) ^ 2 := fun ω ↦ by
    by_cases hωB : ω ∈ B
    · have hZ0 : Z ω = 0 := Finset.sum_eq_zero fun u hu ↦
        Set.indicator_of_notMem (hωB u hu) _
      rw [Set.indicator_of_mem hωB, hZ0, zero_sub, neg_sq]
    · rw [Set.indicator_of_notMem hωB]; exact sq_nonneg _
  have hZ_sub_sq_int : Integrable (fun ω ↦ (Z ω - m) ^ 2) μ_n := by
    have hsub : (fun ω ↦ (Z ω - m) ^ 2) = fun ω ↦ Z ω ^ 2 - (2 * m * Z ω - m ^ 2) :=
      funext fun ω ↦ by ring
    rw [hsub]
    exact hZ_sq_int.sub ((hZ_int.const_mul (2 * m)).sub (integrable_const _))
  have hcheb : m ^ 2 * μ_n.real B ≤ m := by
    calc m ^ 2 * μ_n.real B
        = ∫ ω, B.indicator (fun _ ↦ m ^ 2) ω ∂μ_n := by
          rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, (Z ω - m) ^ 2 ∂μ_n :=
          integral_mono ((integrable_const _).indicator hB_meas) hZ_sub_sq_int hB_ind
      _ ≤ m := hvar_le
  have hB_le : μ_n.real B ≤ m⁻¹ := by
    rw [← one_div, le_div_iff₀ hm_pos]
    have h1 := (mul_le_mul_of_nonneg_left hcheb (inv_pos.mpr hm_pos).le).trans_eq
      (inv_mul_cancel₀ hm_pos.ne')
    calc μ_n.real B * m = m⁻¹ * (m ^ 2 * μ_n.real B) := by field_simp [hm_pos.ne']
      _ ≤ 1 := h1
  exact hB_le

end MeasureTheory

/-! ### 4. Non-Vacuity Witness -/

namespace ConvexBody

/-- Active witness on `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin 2))`: for `u = e₀` and the
singleton sample `ω ≡ -u`, `boundaryCap u (1 / 2)` avoids `Set.range ω`, giving
`1 / 2 ≤ δ_H(closedUnitBall (EuclideanSpace ℝ (Fin 2)), {-u})`. -/
theorem boundaryCap_hausdorffDist_unitBall_two_witness :
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨u₀, mem_sphere_zero_iff_norm.mpr (by simp [u₀])⟩
    let ω : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -(u : EuclideanSpace ℝ (Fin 2))
    (closedUnitBall (EuclideanSpace ℝ (Fin 2))).boundaryCap
      (u : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∩ Set.range ω = ∅ ∧
    1 / 2 ≤ Metric.hausdorffDist
      (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)))
      (Convex.randomBoundaryHull 1 ω) := by
  dsimp only
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨u₀, mem_sphere_zero_iff_norm.mpr (by simp [u₀])⟩
  let ω : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -(u : EuclideanSpace ℝ (Fin 2))
  have hu_fr : -(u : EuclideanSpace ℝ (Fin 2)) ∈
      frontier (closedUnitBall (EuclideanSpace ℝ (Fin 2)) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_closedUnitBall, frontier_closedBall 0 one_ne_zero, mem_sphere_zero_iff_norm, norm_neg]
    exact norm_eq_of_mem_sphere u
  have hemp : (closedUnitBall (EuclideanSpace ℝ (Fin 2))).boundaryCap
      (u : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∩ Set.range ω = ∅ := by
    ext x; constructor
    · rintro ⟨hx_cap, i, rfl⟩
      exact boundaryCap_unitBall_two_witness.2 hx_cap
    · intro h; exact False.elim h
  have hC2 : (closedUnitBall (EuclideanSpace ℝ (Fin 2))).IsC2Plus := isC2Plus_closedUnitBall 2
  have hω_sub : Set.range ω ⊆
      frontier (closedUnitBall (EuclideanSpace ℝ (Fin 2)) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨i, rfl⟩; exact hu_fr
  exact ⟨hemp, le_hausdorffDist_of_boundaryCap_empty hC2 le_rfl hω_sub u hemp⟩

end ConvexBody
