module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.RandomPolytope.BoundarySample

import PaperLib.Geometry.RandomPolytope.SmoothCurvature
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Dümbgen–Walther Exponential Tail Bounds and `L^p`-Moment Convergence

This module establishes the stochastic half of the Dümbgen–Walther boundary approximation lemma
for smooth convex bodies with Lipschitz Gauss map and lower Ahlfors regular boundary, specializes
the resulting stretched-exponential tail bounds to `C²_+` convex bodies, and proves the uniform
integrability bridge upgrading rescaled Hausdorff convergence in probability to `L^p`-moment
convergence (`1 ≤ p`).

## Main declarations

- **Dümbgen–Walther stochastic tail bounds** (`ConvexBody`):
  `ConvexBody.exists_dumbgen_walther_tail_bound`,
  `ConvexBody.exists_dumbgen_walther_uniform_exp_tail`.
- **`C²_+` specializations** (`ConvexBody`):
  `ConvexBody.IsC2Plus.exists_dumbgen_walther_tail_bound`,
  `ConvexBody.IsC2Plus.exists_dumbgen_walther_uniform_exp_tail`.
- **Uniform moments and convergence-in-probability to `L^p`-moment bridge** (`ConvexBody`):
  `ConvexBody.IsC2Plus.exists_uniform_rpow_moment_bound`,
  `ConvexBody.IsC2Plus.tendsto_integral_rpow_of_tendsto_in_prob`,
  `ConvexBody.IsC2Plus.tendsto_integral_of_tendsto_in_prob`.
- **Non-vacuity witness** (`ConvexBody`):
  `ConvexBody.exists_dumbgen_walther_tail_bound_unitBall_two`.

## References

* Joscha Prochno, Carsten Schütt, Mathias Sonnleitner, Elisabeth M. Werner, *Random
  approximation of convex bodies in Hausdorff metric*, arXiv:2404.02870 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ConvexBody

/-! ### 1. Boundary packing, covering, and Dümbgen–Walther exponential tail bounds -/

section TailBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma boundaryUniformMeasure_frontier_sdiff_le {K s : Set E}
    [IsProbabilityMeasure (Convex.boundaryUniformMeasure K)] (hs : MeasurableSet s) {p : ℝ}
    (hp0 : 0 ≤ p) (hp_le : ENNReal.ofReal p ≤ Convex.boundaryUniformMeasure K s) :
    Convex.boundaryUniformMeasure K (frontier K \ s) ≤ ENNReal.ofReal (1 - p) := by
  have hp1 : p ≤ 1 := ENNReal.ofReal_le_one.mp (hp_le.trans prob_le_one)
  refine (ENNReal.add_le_add_iff_right (@ENNReal.ofReal_ne_top p)).mp ?_
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]
  exact (add_le_add_right hp_le _).trans
    ((measure_union Set.disjoint_sdiff_left hs).symm.trans_le prob_le_one)

private lemma exists_closedBall_quarter_prob_lower {K : Set E}
    (hpos : 0 < μHE[Module.finrank ℝ E - 1] (frontier K))
    (hfin : μHE[Module.finrank ℝ E - 1] (frontier K) < ∞)
    {r₀ γ₀ D₁ : ℝ} (hr₀ : 0 < r₀) (hγ₀ : 0 < γ₀) (hD₁ : 0 < D₁)
    (hahlf : ∀ x ∈ frontier K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ENNReal.ofReal (γ₀ * r ^ (Module.finrank ℝ E - 1)) ≤
        μHE[Module.finrank ℝ E - 1] (frontier K ∩ Metric.closedBall x r)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ frontier K, ∀ δ : ℝ, 0 < δ → δ ≤ D₁ →
      ENNReal.ofReal (c₀ * δ ^ (Module.finrank ℝ E - 1)) ≤
        Convex.boundaryUniformMeasure K (Metric.closedBall x (δ / 4)) := by
  set m := Module.finrank ℝ E - 1
  set P_K : ℝ := (μHE[m] (frontier K)).toReal
  have hPK_pos : 0 < P_K := ENNReal.toReal_pos hpos.ne' hfin.ne
  let κ : ℝ := min (1 / 4) (r₀ / D₁)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (div_pos hr₀ hD₁)
  let c₀ : ℝ := (γ₀ * κ ^ m) / P_K
  refine ⟨c₀, div_pos (mul_pos hγ₀ (pow_pos hκ_pos m)) hPK_pos, fun x hx δ hδ0 hδD ↦ ?_⟩
  have hr_r₀ : κ * δ ≤ r₀ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hδ0.le).trans
      ((mul_le_mul_of_nonneg_left hδD (div_nonneg hr₀.le hD₁.le)).trans_eq
        (div_mul_cancel₀ r₀ hD₁.ne'))
  have hr_q : κ * δ ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ0.le).trans_eq (by ring)
  have hlow : ENNReal.ofReal (γ₀ * κ ^ m * δ ^ m) ≤
      μHE[m] (frontier K ∩ Metric.closedBall x (δ / 4)) := by
    rw [show γ₀ * κ ^ m * δ ^ m = γ₀ * (κ * δ) ^ m by rw [mul_pow]; ring]
    exact (hahlf x hx (κ * δ) (mul_pos hκ_pos hδ0) hr_r₀).trans
      (measure_mono (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hr_q)))
  rw [Convex.boundaryUniformMeasure_apply measurableSet_closedBall, Set.inter_comm,
    ← ENNReal.ofReal_toReal hfin.ne, show c₀ * δ ^ m = P_K⁻¹ * (γ₀ * κ ^ m * δ ^ m) by
      dsimp [c₀]; ring,
    ENNReal.ofReal_mul (inv_nonneg.mpr hPK_pos.le), ENNReal.ofReal_inv_of_pos hPK_pos]
  gcongr

private lemma exists_finset_half_net_card_le {K : Set E}
    [IsProbabilityMeasure (Convex.boundaryUniformMeasure K)] {c₀ δ : ℝ} (hc₀ : 0 < c₀)
    (hδ : 0 < δ)
    (hq : ∀ x ∈ frontier K,
      ENNReal.ofReal (c₀ * δ ^ (Module.finrank ℝ E - 1)) ≤
        Convex.boundaryUniformMeasure K (Metric.closedBall x (δ / 4))) :
    ∃ Y : Finset E, (Y : Set E) ⊆ frontier K ∧
      frontier K ⊆ ⋃ y ∈ Y, Metric.closedBall y (δ / 2) ∧
      (Y.card : ℝ) ≤ (c₀ * δ ^ (Module.finrank ℝ E - 1))⁻¹ := by
  classical
  set m := Module.finrank ℝ E - 1
  set p : ℝ := c₀ * δ ^ m
  have hp_pos : 0 < p := mul_pos hc₀ (pow_pos hδ m)
  let ε : ℝ≥0 := ⟨δ / 2, (half_pos hδ).le⟩
  have hcard_le : ∀ s : Finset E, (s : Set E) ⊆ frontier K → Metric.IsSeparated ε (s : Set E) →
      (s.card : ℝ) ≤ p⁻¹ := fun s hs_sub hs_sep ↦ by
    have hrad : δ / 4 = (ε : ℝ) / 2 := by change δ / 4 = (δ / 2) / 2; ring
    have hdisj : (s : Set E).PairwiseDisjoint (fun y ↦ Metric.closedBall y (δ / 4)) := by
      simpa only [hrad] using hs_sep.pairwiseDisjoint_closedBall
    have hsum : ENNReal.ofReal ((s.card : ℝ) * p) ≤ 1 := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const]
      exact (Finset.sum_le_sum fun y hy ↦ hq y (hs_sub (Finset.mem_coe.mpr hy))).trans
        ((measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall).symm.trans_le
          prob_le_one)
    simpa only [mul_one] using (le_inv_mul_iff₀' hp_pos).mpr (ENNReal.ofReal_le_one.mp hsum)
  have hpack_le : (Metric.packingNumber ε (frontier K) : ℝ≥0∞) ≤ ENNReal.ofReal p⁻¹ :=
    TauCeti.packingNumber_le_of_forall_finset_card_le ENNReal.ofReal_ne_top fun s hs_sub hs_sep ↦ by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (hcard_le s hs_sub hs_sep)
  have hpack_ne_top : Metric.packingNumber ε (frontier K) ≠ ⊤ := fun htop ↦
    ENNReal.ofReal_ne_top (top_le_iff.mp (by rwa [htop, ENat.toENNReal_top] at hpack_le))
  let N : Set E := Metric.maximalSeparatedSet ε (frontier K)
  have hN_fin : N.Finite := Set.encard_ne_top_iff.mp
    (by rw [Metric.encard_maximalSeparatedSet hpack_ne_top]; exact hpack_ne_top)
  let Y : Finset E := hN_fin.toFinset
  have hY_coe : (Y : Set E) = N := hN_fin.coe_toFinset
  have hY_sub : (Y : Set E) ⊆ frontier K := hY_coe.trans_subset Metric.maximalSeparatedSet_subset
  have hY_cov : frontier K ⊆ ⋃ y ∈ Y, Metric.closedBall y (δ / 2) := fun x hx ↦ by
    obtain ⟨y, hyN, hxy⟩ := Set.mem_iUnion₂.mp
      (Metric.isCover_iff_subset_iUnion_closedBall.mp
        (Metric.isCover_maximalSeparatedSet (A := frontier K) hpack_ne_top) hx)
    exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_coe.mp (hY_coe.symm ▸ hyN), hxy⟩
  exact ⟨Y, hY_sub, hY_cov, hcard_le Y hY_sub
    (by rw [hY_coe]; exact Metric.isSeparated_maximalSeparatedSet)⟩

private lemma dumbgen_walther_single_scale_prob_le {K : ConvexBody E} (hSmooth : K.IsSmooth)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlip : ∀ x ∈ frontier (K : Set E), ∀ y ∈ frontier (K : Set E),
      ‖K.outerNormal hSmooth x - K.outerNormal hSmooth y‖ ≤ ℓ * ‖x - y‖)
    [IsProbabilityMeasure (Convex.boundaryUniformMeasure (K : Set E))]
    {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hq : ∀ x ∈ frontier (K : Set E),
      ENNReal.ofReal (c₀ * δ ^ (Module.finrank ℝ E - 1)) ≤
        Convex.boundaryUniformMeasure (K : Set E) (Metric.closedBall x (δ / 4)))
    {n : ℕ} (hn : 1 ≤ n) :
    (Convex.boundarySampleMeasure (K : Set E) n
      {ω : Fin n → E |
        ℓ * δ ^ 2 < Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)}).toReal ≤
      (c₀ * δ ^ (Module.finrank ℝ E - 1))⁻¹ *
        Real.exp (-((n : ℝ) * (c₀ * δ ^ (Module.finrank ℝ E - 1)))) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  set p : ℝ := c₀ * δ ^ (Module.finrank ℝ E - 1)
  have hp_pos : 0 < p := mul_pos hc₀ (pow_pos hδ _)
  obtain ⟨Y, hY_sub, hY_cov, hY_card⟩ := exists_finset_half_net_card_le hc₀ hδ hq
  obtain ⟨y₀, hy₀⟩ : (frontier (K : Set E)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : Convex.boundaryUniformMeasure (K : Set E) Set.univ = 1 := measure_univ
    rw [Convex.boundaryUniformMeasure_apply MeasurableSet.univ, Set.univ_inter, hemp,
      measure_empty, mul_zero] at h1
    exact zero_ne_one h1
  have hp_le1 : p ≤ 1 := ENNReal.ofReal_le_one.mp ((hq y₀ hy₀).trans prob_le_one)
  let μ_n := Convex.boundarySampleMeasure (K : Set E) n
  have : IsProbabilityMeasure μ_n := by
    rw [show μ_n = Convex.boundarySampleMeasure (K : Set E) n from rfl,
      Convex.boundarySampleMeasure_def]; infer_instance
  let Ω₀ : Set (Fin n → E) := {ω | Set.range ω ⊆ frontier (K : Set E)}
  have hΩ₀_compl : μ_n Ω₀ᶜ = 0 :=
    ae_iff.mp (Convex.ae_range_subset_frontier_boundarySampleMeasure (K : Set E) n)
  have hcov_ev : {ω : Fin n → E |
      ℓ * δ ^ 2 < Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} ∩ Ω₀ ⊆
        ⋃ y ∈ Y, Set.univ.pi (fun _ : Fin n ↦
          frontier (K : Set E) \ Metric.closedBall y (δ / 2)) := fun ω ⟨hgt, hωfr⟩ ↦ by
    by_contra hnot
    have hmeet : ∀ y ∈ Y, ∃ i : Fin n, ω i ∈ Metric.closedBall y (δ / 2) := fun y hy ↦ by
      by_contra hno; push Not at hno
      exact hnot (Set.mem_iUnion₂.mpr ⟨y, hy, fun i _ ↦ ⟨hωfr ⟨i, rfl⟩, hno i⟩⟩)
    have hcov_ω : frontier (K : Set E) ⊆ ⋃ z ∈ Set.range ω, Metric.closedBall z δ := fun x hx ↦ by
      obtain ⟨y, hyY, hxy⟩ := Set.mem_iUnion₂.mp (hY_cov hx)
      obtain ⟨i, hi⟩ := hmeet y hyY
      refine Set.mem_iUnion₂.mpr ⟨ω i, Set.mem_range_self i, ?_⟩
      rw [Metric.mem_closedBall] at hxy hi ⊢
      linarith [dist_triangle_right x (ω i) y]
    have hle := hausdorffDist_convexHull_le_of_lipschitz_outerNormal K hSmooth hℓ.le hlip
      (Set.range_nonempty ω) hωfr hcov_ω
    rw [← Convex.randomBoundaryHull_def] at hle
    exact hgt.not_ge hle
  have hy_cyl : ∀ y ∈ Y, μ_n (Set.univ.pi fun _ : Fin n ↦
      frontier (K : Set E) \ Metric.closedBall y (δ / 2)) ≤ ENNReal.ofReal ((1 - p) ^ n) :=
    fun y hyY ↦ by
      have hsdiff := boundaryUniformMeasure_frontier_sdiff_le measurableSet_closedBall hp_pos.le
        ((hq y (hY_sub (Finset.mem_coe.mpr hyY))).trans
          (measure_mono (Metric.closedBall_subset_closedBall (by linarith : δ / 4 ≤ δ / 2))))
      rw [show μ_n = Convex.boundarySampleMeasure (K : Set E) n from rfl,
        Convex.boundarySampleMeasure_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
        ENNReal.ofReal_pow (sub_nonneg.mpr hp_le1) n]
      exact pow_le_pow_left hsdiff n
  have hmeas_le : μ_n {ω : Fin n → E |
      ℓ * δ ^ 2 < Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} ≤
        ENNReal.ofReal ((Y.card : ℝ) * (1 - p) ^ n) := by
    calc μ_n {ω | ℓ * δ ^ 2 < Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)}
        ≤ μ_n ({ω | ℓ * δ ^ 2 <
            Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} ∩ Ω₀) + μ_n Ω₀ᶜ :=
          (measure_mono fun ω hω ↦ (Classical.em (ω ∈ Ω₀)).elim
            (fun h ↦ Or.inl ⟨hω, h⟩) Or.inr).trans (measure_union_le _ _)
      _ ≤ ∑ y ∈ Y, μ_n (Set.univ.pi fun _ : Fin n ↦
            frontier (K : Set E) \ Metric.closedBall y (δ / 2)) := by
          rw [hΩ₀_compl, add_zero]
          exact (measure_mono hcov_ev).trans (measure_biUnion_finset_le Y _)
      _ ≤ ENNReal.ofReal ((Y.card : ℝ) * (1 - p) ^ n) := by
          refine (Finset.sum_le_sum hy_cyl).trans_eq ?_
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  have hexp : (1 - p) ^ n ≤ Real.exp (-((n : ℝ) * p)) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hp_le1)
      (by linarith [Real.add_one_le_exp (-p)] : 1 - p ≤ Real.exp (-p)) n).trans_eq
      (by rw [← Real.exp_natCast_mul]; congr 1; ring)
  exact (ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp_le1) n)) hmeas_le).trans
    (mul_le_mul hY_card hexp (pow_nonneg (sub_nonneg.mpr hp_le1) n) (inv_nonneg.mpr hp_pos.le))

/-- **Dümbgen–Walther stochastic exponential tail bound**: if `K ⊆ E` (`2 ≤ Module.finrank ℝ E`)
is a smooth convex body whose outer unit normal map is `ℓ`-Lipschitz (`ℓ > 0`) on `∂K`, with
`0 < μHE[Module.finrank ℝ E - 1](∂K) < ∞` and lower `(Module.finrank ℝ E - 1)`-Ahlfors regular
boundary on `(0, r₀]`, then there exist constants `C₁, c₂ > 0` depending only on `K` such that for
all `n ≥ 2` and `t > 0`, the event `(n / log n) ^ (2 / (d - 1)) * δ_H(K, K_n) > t` has probability
at most `C₁ * t ^ (-(d - 1) / 2) * n ^ (1 - c₂ * t ^ ((d - 1) / 2))`. -/
theorem exists_dumbgen_walther_tail_bound (hdim : 2 ≤ Module.finrank ℝ E) {K : ConvexBody E}
    (hSmooth : K.IsSmooth) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlip : ∀ x ∈ frontier (K : Set E), ∀ y ∈ frontier (K : Set E),
      ‖K.outerNormal hSmooth x - K.outerNormal hSmooth y‖ ≤ ℓ * ‖x - y‖)
    (hpos : 0 < μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)))
    (hfin : μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)) < ∞)
    {r₀ γ₀ : ℝ} (hr₀ : 0 < r₀) (hγ₀ : 0 < γ₀)
    (hahlf : ∀ x ∈ frontier (K : Set E), ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ENNReal.ofReal (γ₀ * r ^ (Module.finrank ℝ E - 1)) ≤
        μHE[Module.finrank ℝ E - 1] (frontier (K : Set E) ∩ Metric.closedBall x r)) :
    ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 < t →
      (Convex.boundarySampleMeasure (K : Set E) n
        {ω : Fin n → E |
          t < ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
            Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)}).toReal ≤
        C₁ * t ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
          (n : ℝ) ^ ((1 : ℝ) - c₂ * t ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  set d := Module.finrank ℝ E
  set m := d - 1
  have hm_eq : (m : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set β : ℝ := ((d : ℝ) - 1) / 2
  have : IsProbabilityMeasure (Convex.boundaryUniformMeasure (K : Set E)) :=
    Convex.isProbabilityMeasure_boundaryUniformMeasure hpos hfin
  let D_max : ℝ := max (Metric.diam (K : Set E)) 1
  let D₁ : ℝ := Real.sqrt (D_max / ℓ)
  have hD₁_pos : 0 < D₁ :=
    Real.sqrt_pos.mpr (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hℓ)
  obtain ⟨c₀, hc₀_pos, hq⟩ :=
    exists_closedBall_quarter_prob_lower hpos hfin hr₀ hγ₀ hD₁_pos hahlf
  let c₂ : ℝ := c₀ * ℓ ^ (-β)
  have hc₂_pos : 0 < c₂ := mul_pos hc₀_pos (Real.rpow_pos_of_pos hℓ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₁ : ℝ := (c₂ * Real.log 2)⁻¹
  have hC₁_pos : 0 < C₁ := inv_pos.mpr (mul_pos hc₂_pos hlog2_pos)
  refine ⟨C₁, c₂, hC₁_pos, hc₂_pos, fun n hn t ht ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlogn_ge
  set q_n : ℝ := Real.log (n : ℝ) / (n : ℝ)
  have hqn_pos : 0 < q_n := div_pos hlogn_pos hn_pos
  set α_n : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1))
  have hα_pos : 0 < α_n := Real.rpow_pos_of_pos (div_pos hn_pos hlogn_pos) _
  have hαq : α_n * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1)) = 1 := by
    rw [← Real.mul_rpow (div_nonneg hn_pos.le hlogn_pos.le) hqn_pos.le,
      show (n : ℝ) / Real.log (n : ℝ) * q_n = 1 by
        dsimp [q_n]; field_simp [hn_pos.ne', hlogn_pos.ne'],
      Real.one_rpow]
  by_cases hdiam : Metric.diam (K : Set E) ≤ t / α_n
  · have hzero : Convex.boundarySampleMeasure (K : Set E) n
        {ω : Fin n → E | t < α_n *
          Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [Convex.ae_hausdorffDist_randomBoundaryHull_le_diam
        K.convex K.isCompact hn1] with ω hle
      exact not_lt.mpr ((mul_le_mul_of_nonneg_left hle hα_pos.le).trans
        (by rwa [le_div_iff₀' hα_pos] at hdiam))
    rw [hzero, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg hC₁_pos.le (Real.rpow_pos_of_pos ht _).le)
      (Real.rpow_pos_of_pos hn_pos _).le
  · push Not at hdiam
    let δ : ℝ := Real.sqrt (t / ℓ) * q_n ^ ((1 : ℝ) / ((d : ℝ) - 1))
    have hδ_pos : 0 < δ :=
      mul_pos (Real.sqrt_pos.mpr (div_pos ht hℓ)) (Real.rpow_pos_of_pos hqn_pos _)
    have hℓδ_sq : ℓ * δ ^ 2 = t / α_n := by
      have hq2 : (q_n ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ 2 = q_n ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hqn_pos.le]; congr 1; push_cast; ring
      have h1 : ℓ * δ ^ 2 = t * q_n ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by
        dsimp [δ]; rw [mul_pow, Real.sq_sqrt (div_nonneg ht.le hℓ.le), hq2]; field_simp [hℓ.ne']
      rw [h1, eq_div_iff hα_pos.ne', mul_assoc, mul_comm (q_n ^ _) α_n, hαq, mul_one]
    have hδ_le_D₁ : δ ≤ D₁ := by
      have hsq : δ ^ 2 ≤ D_max / ℓ :=
        (le_div_iff₀' hℓ).mpr (hℓδ_sq.trans_le (hdiam.le.trans (le_max_left _ _)))
      simpa [D₁, Real.sqrt_sq hδ_pos.le] using Real.sqrt_le_sqrt hsq
    have hev_eq : {ω : Fin n → E | t < α_n *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} =
        {ω : Fin n → E | ℓ * δ ^ 2 <
          Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)} := by
      ext ω; simp only [Set.mem_ofPred_eq, hℓδ_sq, div_lt_iff₀' hα_pos]
    rw [hev_eq]
    have hprob := dumbgen_walther_single_scale_prob_le hSmooth hℓ hlip hc₀_pos hδ_pos
      (fun x hx ↦ hq x hx δ hδ_pos hδ_le_D₁) hn1
    have hc₀δ : c₀ * δ ^ m = c₂ * t ^ β * q_n := by
      have hqm : (q_n ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ m = q_n := by
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hqn_pos.le, ← hm_eq,
          one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      have htm : (Real.sqrt (t / ℓ)) ^ m = ℓ ^ (-β) * t ^ β := by
        rw [← Real.rpow_natCast _ m, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (div_nonneg ht.le hℓ.le),
          show (1 / 2 : ℝ) * (m : ℝ) = β by rw [hm_eq]; dsimp [β]; ring,
          Real.div_rpow ht.le hℓ.le, div_eq_mul_inv, ← Real.rpow_neg hℓ.le]; ring
      dsimp [δ, c₂]; rw [mul_pow, htm, hqm]; ring
    have hinv_le : (c₀ * δ ^ m)⁻¹ ≤ C₁ * t ^ (-β) * (n : ℝ) := by
      have htβ_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht β
      rw [hc₀δ, show (c₂ * t ^ β * q_n)⁻¹ = c₂⁻¹ * t ^ (-β) * ((n : ℝ) / Real.log (n : ℝ)) by
        rw [Real.rpow_neg ht.le]; dsimp [q_n]
        field_simp [hc₂_pos.ne', htβ_pos.ne', hn_pos.ne', hlogn_pos.ne']]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hlog2_pos hlogn_ge)
        (mul_nonneg (inv_nonneg.mpr hc₂_pos.le) (Real.rpow_pos_of_pos ht _).le)).trans_eq
          (by dsimp [C₁]; rw [mul_inv]; ring)
    have hexp_eq : Real.exp (-((n : ℝ) * (c₀ * δ ^ m))) = (n : ℝ) ^ (-(c₂ * t ^ β)) := by
      rw [hc₀δ, show -((n : ℝ) * (c₂ * t ^ β * q_n)) = Real.log (n : ℝ) * -(c₂ * t ^ β) by
        dsimp [q_n]; field_simp [hn_pos.ne'], ← Real.rpow_def_of_pos hn_pos]
    exact hprob.trans ((mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le).trans_eq
      (by rw [hexp_eq, mul_assoc (C₁ * t ^ (-β)), sub_eq_add_neg, Real.rpow_add hn_pos,
        Real.rpow_one]))

/-- **Uniform stretched-exponential tail bound**: under the hypotheses of
`exists_dumbgen_walther_tail_bound`, there exist constants `t₀, C₀, η > 0` depending only on `K`
such that for all `n ≥ 2` and `t ≥ t₀`,
`P((n / log n) ^ (2 / (d - 1)) * δ_H(K, K_n) > t) ≤ C₀ * exp(-η * t ^ ((d - 1) / 2))`. -/
theorem exists_dumbgen_walther_uniform_exp_tail (hdim : 2 ≤ Module.finrank ℝ E) {K : ConvexBody E}
    (hSmooth : K.IsSmooth) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlip : ∀ x ∈ frontier (K : Set E), ∀ y ∈ frontier (K : Set E),
      ‖K.outerNormal hSmooth x - K.outerNormal hSmooth y‖ ≤ ℓ * ‖x - y‖)
    (hpos : 0 < μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)))
    (hfin : μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)) < ∞)
    {r₀ γ₀ : ℝ} (hr₀ : 0 < r₀) (hγ₀ : 0 < γ₀)
    (hahlf : ∀ x ∈ frontier (K : Set E), ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ENNReal.ofReal (γ₀ * r ^ (Module.finrank ℝ E - 1)) ≤
        μHE[Module.finrank ℝ E - 1] (frontier (K : Set E) ∩ Metric.closedBall x r)) :
    ∃ t₀ C₀ η : ℝ, 0 < t₀ ∧ 0 < C₀ ∧ 0 < η ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, t₀ ≤ t →
      (Convex.boundarySampleMeasure (K : Set E) n
        {ω : Fin n → E |
          t < ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
            Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)}).toReal ≤
        C₀ * Real.exp (-η * t ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  obtain ⟨C₁, c₂, hC₁, hc₂, htail⟩ :=
    exists_dumbgen_walther_tail_bound hdim hSmooth hℓ hlip hpos hfin hr₀ hγ₀ hahlf
  set β : ℝ := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hdim_real : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hβ_pos : 0 < β := div_pos (by linarith) two_pos
  let t₀ : ℝ := max 1 ((2 / c₂) ^ (1 / β))
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  let η : ℝ := c₂ * Real.log 2 / 2
  refine ⟨t₀, C₁, η, zero_lt_one.trans_le ht₀_ge1, hC₁,
    div_pos (mul_pos hc₂ (Real.log_pos one_lt_two)) two_pos, fun n hn t htt₀ ↦ ?_⟩
  have ht1 : 1 ≤ t := ht₀_ge1.trans htt₀
  have ht_neg_le : t ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht1 (neg_nonpos.mpr hβ_pos.le)
  have hc₂t_ge2 : 2 ≤ c₂ * t ^ β := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg zero_le_two hc₂.le) _)
      ((le_max_right _ _).trans htt₀) hβ_pos.le
    rw [← Real.rpow_mul (div_nonneg zero_le_two hc₂.le), one_div_mul_cancel hβ_pos.ne',
      Real.rpow_one, div_le_iff₀' hc₂] at h
    exact h
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pow_le : (n : ℝ) ^ ((1 : ℝ) - c₂ * t ^ β) ≤ Real.exp (-η * t ^ β) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith : 1 - c₂ * t ^ β ≤ -(c₂ / 2) * t ^ β)).trans
      ((Real.rpow_le_rpow_of_nonpos two_pos hn_ge2 (by linarith)).trans_eq
        (by rw [Real.rpow_def_of_pos two_pos]; congr 1; dsimp [η]; ring))
  exact (htail n hn t (zero_lt_one.trans_le ht1)).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left ht_neg_le hC₁.le) hn_pow_le
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg hC₁.le zero_le_one)).trans_eq (by ring))

/-! ### 2. Specializations to `C²_+` convex bodies -/

variable [FiniteDimensional ℝ E]

/-- **Dümbgen–Walther tail bound for `C²_+` convex bodies**: for any `C²_+` convex body `K ⊆ E`
in dimension `d ≥ 2`, there exist `C₁, c₂ > 0` such that for all `n ≥ 2` and `t > 0`, the event
`(n / log n) ^ (2 / (d - 1)) * δ_H(K, K_n) > t` has probability at most
`C₁ * t ^ (-(d - 1) / 2) * n ^ (1 - c₂ * t ^ ((d - 1) / 2))`. -/
theorem IsC2Plus.exists_dumbgen_walther_tail_bound (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ConvexBody E} (hK : K.IsC2Plus) :
    ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 < t →
      (Convex.boundarySampleMeasure (K : Set E) n
        {ω : Fin n → E |
          t < ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
            Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)}).toReal ≤
        C₁ * t ^ (-(((Module.finrank ℝ E : ℝ) - 1) / 2)) *
          (n : ℝ) ^ ((1 : ℝ) - c₂ * t ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  obtain ⟨ℓ, hℓ, hlip⟩ := hK.exists_lipschitz_outerNormal hdim
  obtain ⟨hpos, hfin⟩ := hK.euclideanHausdorffMeasure_frontier_pos_and_lt_top hdim
  obtain ⟨r₀, γ₀, hr₀, hγ₀, hahlf⟩ := hK.exists_frontier_lower_ahlfors hdim
  exact ConvexBody.exists_dumbgen_walther_tail_bound hdim (hK.isSmooth hdim) hℓ
    (fun x hx y hy ↦ (hlip x hx y hy).1) hpos hfin hr₀ hγ₀ hahlf

/-- **Uniform stretched-exponential tail bound for `C²_+` convex bodies**: for any `C²_+` convex
body `K ⊆ E` in dimension `d ≥ 2`, there exist `t₀, C₀, η > 0` such that for all `n ≥ 2` and
`t ≥ t₀`, `P((n / log n) ^ (2 / (d - 1)) * δ_H(K, K_n) > t) ≤ C₀ * exp(-η * t ^ ((d - 1) / 2))`. -/
theorem IsC2Plus.exists_dumbgen_walther_uniform_exp_tail (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ConvexBody E} (hK : K.IsC2Plus) :
    ∃ t₀ C₀ η : ℝ, 0 < t₀ ∧ 0 < C₀ ∧ 0 < η ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, t₀ ≤ t →
      (Convex.boundarySampleMeasure (K : Set E) n
        {ω : Fin n → E |
          t < ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
            Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)}).toReal ≤
        C₀ * Real.exp (-η * t ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  obtain ⟨ℓ, hℓ, hlip⟩ := hK.exists_lipschitz_outerNormal hdim
  obtain ⟨hpos, hfin⟩ := hK.euclideanHausdorffMeasure_frontier_pos_and_lt_top hdim
  obtain ⟨r₀, γ₀, hr₀, hγ₀, hahlf⟩ := hK.exists_frontier_lower_ahlfors hdim
  exact ConvexBody.exists_dumbgen_walther_uniform_exp_tail hdim (hK.isSmooth hdim) hℓ
    (fun x hx y hy ↦ (hlip x hx y hy).1) hpos hfin hr₀ hγ₀ hahlf

end TailBounds

/-! ### 3. Uniform moments and convergence-in-probability to `L^p`-moment bridge -/

section MomentBridge

private lemma exp_neg_rpow_le_inv_sq {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) :
    ∃ K_exp : ℝ, 0 < K_exp ∧ ∀ s : ℝ, 1 ≤ s →
      Real.exp (-η * s ^ γ) ≤ K_exp * s ^ (-2 : ℝ) := by
  let k : ℕ := ⌈2 / γ⌉₊ + 1
  have hk_cast_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hkγ_ge2 : 2 ≤ γ * (k : ℝ) :=
    (div_le_iff₀' hγ).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  let c_k : ℝ := (η / (k : ℝ)) ^ k
  have hck_pos : 0 < c_k := pow_pos (div_pos hη hk_cast_pos) k
  refine ⟨c_k⁻¹, inv_pos.mpr hck_pos, fun s hs1 ↦ ?_⟩
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  let u : ℝ := η * s ^ γ
  have hu_pos : 0 < u := mul_pos hη (Real.rpow_pos_of_pos hs_pos γ)
  have hexp_ge : c_k * s ^ (2 : ℝ) ≤ Real.exp u := by
    have hpow := (pow_le_pow_left₀ (div_nonneg hu_pos.le hk_cast_pos.le)
      (by linarith [Real.add_one_le_exp (u / (k : ℝ))] : u / (k : ℝ) ≤ Real.exp (u / (k : ℝ)))
      k).trans_eq (by rw [← Real.exp_natCast_mul, mul_div_cancel₀ u hk_cast_pos.ne'])
    have hlhs : (u / (k : ℝ)) ^ k = c_k * s ^ (γ * (k : ℝ)) := by
      dsimp [u, c_k]
      rw [show η * s ^ γ / (k : ℝ) = (η / (k : ℝ)) * s ^ γ by ring, mul_pow,
        ← Real.rpow_natCast (s ^ γ) k, ← Real.rpow_mul hs_pos.le]
    rw [hlhs] at hpow
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1 hkγ_ge2)
      hck_pos.le).trans hpow
  rw [show -η * s ^ γ = -u by dsimp [u]; ring, Real.exp_neg, Real.rpow_neg hs_pos.le, ← mul_inv]
  exact inv_anti₀ (mul_pos hck_pos (Real.rpow_pos_of_pos hs_pos 2)) hexp_ge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_and_integral_rescaled_rpow {K : ConvexBody E}
    (hpos : 0 < μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)))
    (hfin : μHE[Module.finrank ℝ E - 1] (frontier (K : Set E)) < ∞)
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun ω : Fin n → E ↦
      (((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)) ^ q)
      (Convex.boundarySampleMeasure (K : Set E) n) ∧
    ((n : ℝ) / Real.log (n : ℝ)) ^ (2 * q / ((Module.finrank ℝ E : ℝ) - 1)) *
      ∫ ω, (Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)) ^ q
        ∂(Convex.boundarySampleMeasure (K : Set E) n) =
      ∫ ω, (((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)) ^ q
        ∂(Convex.boundarySampleMeasure (K : Set E) n) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log two_pos (by exact_mod_cast hn))
  set α_n : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))
  have hα_nn : 0 ≤ α_n := Real.rpow_nonneg (div_nonneg hn_pos.le hlogn_pos.le) _
  have hα_pow : α_n ^ q =
      ((n : ℝ) / Real.log (n : ℝ)) ^ (2 * q / ((Module.finrank ℝ E : ℝ) - 1)) := by
    dsimp [α_n]; rw [← Real.rpow_mul (div_nonneg hn_pos.le hlogn_pos.le)]; congr 1; ring
  have hfun : (fun ω : Fin n → E ↦
      (α_n * Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)) ^ q) =
      fun ω ↦ α_n ^ q * (Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)) ^ q :=
    funext fun _ ↦ Real.mul_rpow hα_nn Metric.hausdorffDist_nonneg
  rw [hfun]
  exact ⟨(Convex.integrable_rpow_hausdorffDist_randomBoundaryHull
    K.convex K.isCompact hpos hfin hn1 hq).const_mul (α_n ^ q),
    by rw [← hα_pow, integral_const_mul]⟩

/-- **Uniform `L^q` rescaled Hausdorff moment bound**: for any `C²_+` convex body `K ⊆ E` in
dimension `d ≥ 2` and any `q > 0`, the rescaled `q`-th moments
`((n / log n) ^ (2 * q / (d - 1))) * E[δ_H(K, K_n) ^ q]` are uniformly bounded over all `n ≥ 2`. -/
theorem IsC2Plus.exists_uniform_rpow_moment_bound (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ConvexBody E} (hK : K.IsC2Plus) {q : ℝ} (hq : 0 < q) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
      ((n : ℝ) / Real.log (n : ℝ)) ^ (2 * q / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ ω, (Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)) ^ q
          ∂(Convex.boundarySampleMeasure (K : Set E) n) ≤ B := by
  obtain ⟨hpos, hfin⟩ := hK.euclideanHausdorffMeasure_frontier_pos_and_lt_top hdim
  obtain ⟨t₀, C₀, η, ht₀, hC₀, hη, htail⟩ := hK.exists_dumbgen_walther_uniform_exp_tail hdim
  set d := Module.finrank ℝ E
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
  set β : ℝ := ((d : ℝ) - 1) / 2
  have hβ_pos : 0 < β := div_pos (by linarith) two_pos
  obtain ⟨K_exp, hK_exp, hexp_bound⟩ := exp_neg_rpow_le_inv_sq hη (div_pos hβ_pos hq)
  let s₀ : ℝ := max 1 (t₀ ^ q)
  have hs₀_ge1 : 1 ≤ s₀ := le_max_left _ _
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans_le hs₀_ge1
  refine ⟨s₀ + C₀ * K_exp, by positivity, fun n hn ↦ ?_⟩
  let μ_n := Convex.boundarySampleMeasure (K : Set E) n
  have : IsProbabilityMeasure μ_n := Convex.isProbabilityMeasure_boundarySampleMeasure hpos hfin n
  set α_n : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1))
  have hα_nn : 0 ≤ α_n := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n)
    ((Real.log_pos one_lt_two).trans_le
      (Real.log_le_log two_pos (by exact_mod_cast hn))).le) _
  let Y_n : (Fin n → E) → ℝ :=
    fun ω ↦ α_n * Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)
  let Z_n : (Fin n → E) → ℝ := fun ω ↦ (Y_n ω) ^ q
  obtain ⟨hZ_int, hlhs_eq⟩ := integrable_and_integral_rescaled_rpow hpos hfin hn hq.le
  rw [hlhs_eq, hZ_int.integral_eq_integral_meas_lt
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (mul_nonneg hα_nn
      Metric.hausdorffDist_nonneg) q)]
  let f₁ : ℝ → ℝ := (Set.Ioc 0 s₀).indicator (fun _ ↦ 1)
  let f₂ : ℝ → ℝ := (Set.Ioi s₀).indicator (fun s ↦ C₀ * K_exp * s ^ (-2 : ℝ))
  have hf₁_int : IntegrableOn f₁ (Set.Ioi 0) volume :=
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hf₂_int : IntegrableOn f₂ (Set.Ioi 0) volume :=
    (IntegrableOn.integrable_indicator
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs₀_pos).const_mul _)
      measurableSet_Ioi).integrableOn
  have hdom : ∀ s ∈ Set.Ioi (0 : ℝ), μ_n.real {ω | s < Z_n ω} ≤ f₁ s + f₂ s :=
    fun s (hs0 : 0 < s) ↦ by
      have hf₁_nn : 0 ≤ f₁ s := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s
      have hf₂_nn : 0 ≤ f₂ s := Set.indicator_nonneg
        (fun x (hx : s₀ < x) ↦ by have := hs₀_pos.trans hx; positivity) s
      by_cases hss₀ : s ≤ s₀
      · have h1 : μ_n.real {ω | s < Z_n ω} ≤ 1 := by
          simpa [measureReal_def] using
            ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ_n))
        have : f₁ s = 1 := Set.indicator_of_mem (⟨hs0, hss₀⟩ : s ∈ Set.Ioc 0 s₀) _
        linarith
      · push Not at hss₀
        have hsq_t₀ : t₀ ≤ s ^ (1 / q) := by
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg ht₀.le q)
            ((le_max_right _ _).trans hss₀.le) (one_div_pos.mpr hq).le
          rwa [← Real.rpow_mul ht₀.le, mul_one_div_cancel hq.ne', Real.rpow_one] at h2
        have hev : {ω | s < Z_n ω} = {ω | s ^ (1 / q) < Y_n ω} := by
          ext ω; simp only [Set.mem_ofPred_eq, Z_n]
          have hY_nn : 0 ≤ Y_n ω := mul_nonneg hα_nn Metric.hausdorffDist_nonneg
          refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
          · have := Real.rpow_lt_rpow hs0.le hlt (one_div_pos.mpr hq)
            rwa [← Real.rpow_mul hY_nn, mul_one_div_cancel hq.ne', Real.rpow_one] at this
          · have := Real.rpow_lt_rpow (Real.rpow_nonneg hs0.le _) hlt hq
            rwa [← Real.rpow_mul hs0.le, one_div_mul_cancel hq.ne', Real.rpow_one] at this
        have hprob_s : μ_n.real {ω | s < Z_n ω} ≤ C₀ * K_exp * s ^ (-2 : ℝ) := by
          rw [hev, measureReal_def]
          exact (htail n hn (s ^ (1 / q)) hsq_t₀).trans
            ((by rw [← Real.rpow_mul hs0.le, one_div_mul_eq_div] :
              C₀ * Real.exp (-η * (s ^ (1 / q)) ^ β) = C₀ * Real.exp (-η * s ^ (β / q))).trans_le
              ((mul_le_mul_of_nonneg_left (hexp_bound s (hs₀_ge1.trans hss₀.le)) hC₀.le).trans_eq
                (mul_assoc _ _ _).symm))
        have hf₂_eq : f₂ s = C₀ * K_exp * s ^ (-2 : ℝ) :=
          Set.indicator_of_mem (hss₀ : s ∈ Set.Ioi s₀) _
        linarith
  have hg_int : IntegrableOn (fun s ↦ μ_n.real {ω | s < Z_n ω}) (Set.Ioi 0) volume := by
    refine (hf₁_int.add hf₂_int).mono' ((Antitone.measurable fun _ _ hab ↦
      measure_mono fun _ h ↦ lt_of_le_of_lt hab h).ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs0
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact hdom s hs0
  have hint₁ : ∫ s in Set.Ioi 0, f₁ s = s₀ := by
    dsimp [f₁]; rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le hs₀_pos.le, sub_zero]
  have hint₂ : ∫ s in Set.Ioi 0, f₂ s ≤ C₀ * K_exp := by
    dsimp [f₂]; rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hs₀_pos.le), integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs₀_pos,
      show (-2 : ℝ) + 1 = -1 by norm_num, neg_div_neg_eq, div_one]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hs₀_ge1 (by norm_num)) (by positivity)).trans_eq
      (mul_one _)
  exact (setIntegral_mono_on hg_int (hf₁_int.add hf₂_int) measurableSet_Ioi hdom).trans
    ((integral_add hf₁_int hf₂_int).trans_le (add_le_add hint₁.le hint₂))

/-- **Convergence-in-probability to `L^p`-moment bridge on `C²_+` convex bodies**: if `K ⊆ E`
(`d = dim E ≥ 2`) is of class `C²_+`, `c ≥ 0`, `p ≥ 1`, and the rescaled Hausdorff distance
`Y_n = (n / log n) ^ (2 / (d - 1)) * δ_H(K, K_n)` converges in `boundarySampleMeasure`-probability
to `c`, then `(n / log n) ^ (2 * p / (d - 1)) * E[δ_H(K, K_n) ^ p] → c ^ p` as `n → ∞`. -/
theorem IsC2Plus.tendsto_integral_rpow_of_tendsto_in_prob (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ConvexBody E} (hK : K.IsC2Plus) {c : ℝ} (hc : 0 ≤ c) {p : ℝ} (hp : 1 ≤ p)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ Convex.boundarySampleMeasure (K : Set E) n
        {ω : Fin n → E |
          ε ≤ |((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
            Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) - c|})
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ (2 * p / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ ω, (Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)) ^ p
          ∂(Convex.boundarySampleMeasure (K : Set E) n))
      atTop (𝓝 (c ^ p)) := by
  obtain ⟨hpos, hfin⟩ := hK.euclideanHausdorffMeasure_frontier_pos_and_lt_top hdim
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp1_pos : 0 < p + 1 := by linarith
  obtain ⟨B, hB_pos, hB⟩ := hK.exists_uniform_rpow_moment_bound hdim hp1_pos
  set d := Module.finrank ℝ E
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let M : ℝ := max (c + 1) (3 * B / ε₀ + 1)
  have hcM : c < M := (lt_add_one c).trans_le (le_max_left _ _)
  have hM_pos : 0 < M := hc.trans_lt hcM
  have hBM_lt : M⁻¹ * B < ε₀ / 3 := by
    have h := (div_lt_iff₀ hε₀).mp ((lt_add_one _).trans_le (le_max_right _ _) : 3 * B / ε₀ < M)
    rw [inv_mul_lt_iff₀ hM_pos]; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    ((continuous_id.rpow_const fun _ ↦ Or.inr hp0).continuousAt (x := c)) (ε₀ / 3) (by positivity)
  let δ : ℝ := min δ₁ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
  let K_M : ℝ := M ^ p + c ^ p
  have hKM_pos : 0 < K_M :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hM_pos p) (Real.rpow_nonneg hc p)
  have hprob_real : Tendsto (fun n : ℕ ↦ K_M *
      (Convex.boundarySampleMeasure (K : Set E) n
        {ω : Fin n → E |
          δ ≤ |((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1)) *
            Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) - c|}).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (hprob δ hδ_pos)).const_mul K_M
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hprob_real (ε₀ / 3) (by positivity)
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  let μ_n := Convex.boundarySampleMeasure (K : Set E) n
  have : IsProbabilityMeasure μ_n := Convex.isProbabilityMeasure_boundarySampleMeasure hpos hfin n
  set α_n : ℝ := ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((d : ℝ) - 1))
  have hα_pos : 0 < α_n := Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega))
    ((Real.log_pos one_lt_two).trans_le (Real.log_le_log two_pos (by exact_mod_cast hn2)))) _
  let Y_n : (Fin n → E) → ℝ :=
    fun ω ↦ α_n * Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)
  obtain ⟨hYp_int, hYp_eq⟩ := integrable_and_integral_rescaled_rpow hpos hfin hn2 hp0
  obtain ⟨hYp1_int, hYp1_eq⟩ := integrable_and_integral_rescaled_rpow hpos hfin hn2 hp1_pos.le
  let E_mid : Set (Fin n → E) := {ω | δ ≤ |Y_n ω - c|}
  have hEmid_meas : MeasurableSet E_mid := measurableSet_le measurable_const
    (((Convex.measurable_hausdorffDist_randomBoundaryHull (K : Set E) n).const_mul α_n).sub_const
      c).norm
  have hpw : ∀ ω : Fin n → E, |(Y_n ω) ^ p - c ^ p| ≤
      ε₀ / 3 + E_mid.indicator (fun _ ↦ K_M) ω + M⁻¹ * (Y_n ω) ^ (p + 1) := fun ω ↦ by
    have hY_nn : 0 ≤ Y_n ω := mul_nonneg hα_pos.le Metric.hausdorffDist_nonneg
    have hind_nn : 0 ≤ E_mid.indicator (fun _ ↦ K_M) ω :=
      Set.indicator_nonneg (fun _ _ ↦ hKM_pos.le) ω
    have htail_nn : 0 ≤ M⁻¹ * (Y_n ω) ^ (p + 1) :=
      mul_nonneg (inv_nonneg.mpr hM_pos.le) (Real.rpow_nonneg hY_nn _)
    by_cases hmid : ω ∈ E_mid
    · by_cases hYM : Y_n ω ≤ M
      · have habs : |(Y_n ω) ^ p - c ^ p| ≤ K_M :=
          (abs_sub _ _).trans ((by
            rw [abs_of_nonneg (Real.rpow_nonneg hY_nn p), abs_of_nonneg (Real.rpow_nonneg hc p)] :
              |(Y_n ω) ^ p| + |c ^ p| = (Y_n ω) ^ p + c ^ p).trans_le
            (add_le_add_left (Real.rpow_le_rpow hY_nn hYM hp0) _))
        rw [Set.indicator_of_mem hmid]; linarith
      · push Not at hYM
        have hcp_le : c ^ p ≤ (Y_n ω) ^ p := Real.rpow_le_rpow hc (hcM.trans hYM).le hp0
        have habs : |(Y_n ω) ^ p - c ^ p| ≤ M⁻¹ * (Y_n ω) ^ (p + 1) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hcp_le),
            Real.rpow_add_one (hM_pos.trans hYM).ne']
          have h1 : (Y_n ω) ^ p ≤ M⁻¹ * ((Y_n ω) ^ p * Y_n ω) := by
            rw [le_inv_mul_iff₀ hM_pos, mul_comm M]
            exact mul_le_mul_of_nonneg_left hYM.le (Real.rpow_nonneg hY_nn p)
          linarith [Real.rpow_nonneg hc p]
        linarith
    · have habs : |(Y_n ω) ^ p - c ^ p| < ε₀ / 3 := by
        simpa only [Real.dist_eq, id_eq] using
          hδ₁ (by rw [Real.dist_eq]; exact (not_le.mp hmid).trans_le (min_le_left _ _))
      linarith
  have hdiff_eq : (∫ ω, (Y_n ω) ^ p ∂μ_n) - c ^ p = ∫ ω, ((Y_n ω) ^ p - c ^ p) ∂μ_n := by
    rw [integral_sub hYp_int (integrable_const (c ^ p)), integral_const, probReal_univ, one_smul]
  have hrhs_int : ∫ ω, (ε₀ / 3 + E_mid.indicator (fun _ ↦ K_M) ω + M⁻¹ * (Y_n ω) ^ (p + 1)) ∂μ_n =
      ε₀ / 3 + K_M * (μ_n E_mid).toReal + M⁻¹ * ∫ ω, (Y_n ω) ^ (p + 1) ∂μ_n := by
    have hi1 : Integrable (fun _ : Fin n → E ↦ ε₀ / 3) μ_n := integrable_const _
    have hi2 : Integrable (E_mid.indicator fun _ : Fin n → E ↦ K_M) μ_n :=
      (integrable_const K_M).indicator hEmid_meas
    have hi3 : Integrable (fun ω : Fin n → E ↦ M⁻¹ * (Y_n ω) ^ (p + 1)) μ_n :=
      hYp1_int.const_mul M⁻¹
    have hadd1 := integral_add (hi1.add hi2) hi3
    have hadd2 := integral_add hi1 hi2
    simp only [Pi.add_apply] at hadd1
    rw [hadd1, hadd2, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hEmid_meas, smul_eq_mul, mul_comm _ K_M, measureReal_def,
      integral_const_mul]
  have hmid_lt : K_M * (μ_n E_mid).toReal < ε₀ / 3 := by
    have h := hN₀ n ((le_max_left _ _).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hKM_pos.le ENNReal.toReal_nonneg)] at h
  have htail_le : M⁻¹ * ∫ ω, (Y_n ω) ^ (p + 1) ∂μ_n ≤ M⁻¹ * B := by
    rw [← hYp1_eq]; exact mul_le_mul_of_nonneg_left (hB n hn2) (inv_nonneg.mpr hM_pos.le)
  rw [Real.dist_eq, hYp_eq, hdiff_eq]
  calc |∫ ω, ((Y_n ω) ^ p - c ^ p) ∂μ_n|
      ≤ ∫ ω, |(Y_n ω) ^ p - c ^ p| ∂μ_n := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ε₀ / 3 + E_mid.indicator (fun _ ↦ K_M) ω + M⁻¹ * (Y_n ω) ^ (p + 1)) ∂μ_n :=
        integral_mono (hYp_int.sub (integrable_const _)).norm
          (((integrable_const _).add ((integrable_const K_M).indicator hEmid_meas)).add
            (hYp1_int.const_mul M⁻¹)) hpw
    _ = ε₀ / 3 + K_M * (μ_n E_mid).toReal + M⁻¹ * ∫ ω, (Y_n ω) ^ (p + 1) ∂μ_n := hrhs_int
    _ < ε₀ := by linarith

/-- **Convergence-in-probability to expectation bridge (`p = 1`) on `C²_+` convex bodies**: if
`K ⊆ E` (`d = dim E ≥ 2`) is of class `C²_+`, `c ≥ 0`, and
`(n / log n) ^ (2 / (d - 1)) * δ_H(K, K_n)` converges in `boundarySampleMeasure`-probability to
`c`, then `(n / log n) ^ (2 / (d - 1)) * E[δ_H(K, K_n)] → c` as `n → ∞`. -/
theorem IsC2Plus.tendsto_integral_of_tendsto_in_prob (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ConvexBody E} (hK : K.IsC2Plus) {c : ℝ} (hc : 0 ≤ c)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ Convex.boundarySampleMeasure (K : Set E) n
        {ω : Fin n → E |
          ε ≤ |((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
            Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω) - c|})
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / Real.log (n : ℝ)) ^ ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ ω, Metric.hausdorffDist (K : Set E) (Convex.randomBoundaryHull n ω)
          ∂(Convex.boundarySampleMeasure (K : Set E) n))
      atTop (𝓝 c) := by
  simpa only [mul_one, Real.rpow_one] using
    hK.tendsto_integral_rpow_of_tendsto_in_prob hdim hc le_rfl hprob

end MomentBridge

/-! ### 4. Non-vacuity witness on the planar Euclidean unit disk -/

section Witnesses

/-- Active witness on `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin 2))`: the closed Euclidean
unit disk is a `C²_+` convex body whose uniform boundary measure is a probability measure and whose
random boundary hull satisfies the Dümbgen–Walther `O(t ^ (-1 / 2) * n ^ (1 - c₂ * t ^ (1 / 2)))`
exponential tail bound. -/
theorem exists_dumbgen_walther_tail_bound_unitBall_two :
    IsProbabilityMeasure
      (Convex.boundaryUniformMeasure
        (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 < t →
      (Convex.boundarySampleMeasure
        (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2))) n
        {ω : Fin n → EuclideanSpace ℝ (Fin 2) |
          t < ((n : ℝ) / Real.log (n : ℝ)) ^ (2 : ℝ) *
            Metric.hausdorffDist
              (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)))
              (Convex.randomBoundaryHull n ω)}).toReal ≤
        C₁ * t ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) - c₂ * t ^ (1 / 2 : ℝ)) := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hB : (closedUnitBall (EuclideanSpace ℝ (Fin 2))).IsC2Plus := isC2Plus_closedUnitBall 2
  obtain ⟨hpos, hfin⟩ := hB.euclideanHausdorffMeasure_frontier_pos_and_lt_top hdim
  obtain ⟨C₁, c₂, hC₁, hc₂, htail⟩ := hB.exists_dumbgen_walther_tail_bound hdim
  refine ⟨Convex.isProbabilityMeasure_boundaryUniformMeasure hpos hfin, C₁, c₂, hC₁, hc₂,
    fun n hn t ht ↦ ?_⟩
  have h := htail n hn t ht
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h
  exact h

end Witnesses

end ConvexBody
