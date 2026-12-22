module

public import PaperLib.MeasureTheory.OptimalTransport.TransportRays.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Regularity of Transport Ray Lengths and Nullity of Endpoints

This module develops the quantitative gradient regularity on interior transport-ray strata,
step-translation invariance, upper semicontinuity, Borel measurability of forward and backward
ray-length functions, and additive Haar nullity of non-trivial transport ray endpoints in $L^1$
optimal transport, proved under standard Lean axioms:

1. **Differentiability locus, ray-length functions, and interior strata**:
   `MeasureTheory.rayDiffLocus` (domain differentiability points),
   `MeasureTheory.rayUpperLen` and `MeasureTheory.rayLowerLen` (forward and backward maximal
   saturated ray lengths along `∇ u z`), and `MeasureTheory.rayInteriorStratum` (interior points
   of positive margin `r`).
2. **Quantitative gradient Lipschitz bound and step identities**:
   `MeasureTheory.norm_gradient_sub_gradient_le_of_sub_eq_of_lipschitzOnWith`,
   `MeasureTheory.lipschitzOnWith_gradient_rayInteriorStratum_of_lipschitzOnWith`,
   `MeasureTheory.lipschitzOnWith_gradient_rayInteriorStratum_inv_nat`,
   `MeasureTheory.rayUpperLen_sub_step`, `MeasureTheory.rayLowerLen_sub_step`,
   `MeasureTheory.rayUpperLen_add_step`, and `MeasureTheory.rayLowerLen_add_step`.
3. **Upper semicontinuity and Borel measurability**:
   `MeasureTheory.upperSemicontinuousOn_rayUpperLen_of_lipschitzOnWith`,
   `MeasureTheory.upperSemicontinuousOn_rayUpperLen`,
   `MeasureTheory.upperSemicontinuousOn_rayLowerLen_of_lipschitzOnWith`,
   `MeasureTheory.upperSemicontinuousOn_rayLowerLen`, and Borel measurability of superlevel,
   strict superlevel, and level sets on `rayDiffLocus`.
4. **Nullity of transport ray endpoints**:
   `MeasureTheory.volume_rayUpperEndpoints_eq_zero_of_lipschitzOnWith`,
   `MeasureTheory.volume_rayUpperEndpoints_eq_zero`,
   `MeasureTheory.volume_rayLowerEndpoints_eq_zero_of_lipschitzOnWith`, and
   `MeasureTheory.volume_rayLowerEndpoints_eq_zero`.
5. **Positive and negative witnesses on `ℝ`**:
   explicit ray-length computations on `[0, 2]`, essentiality of positive opposite ray length
   for endpoint nullity on `[0, 1]`, and essentiality of domain boundedness on `ℝ`.

## Main declarations

- `MeasureTheory.rayDiffLocus`, `MeasureTheory.rayDiffLocus_def`,
  `MeasureTheory.mem_rayDiffLocus_iff`, `MeasureTheory.rayDiffLocus_neg`,
  `MeasureTheory.measurableSet_rayDiffLocus`.
- `MeasureTheory.rayUpperLen`, `MeasureTheory.rayUpperLen_def`,
  `MeasureTheory.rayUpperLen_nonneg`, `MeasureTheory.rayUpperLen_eq_zero_of_notMem`,
  `MeasureTheory.rayUpperLen_bddAbove`, `MeasureTheory.le_rayUpperLen_of_mem`,
  `MeasureTheory.rayUpperLen_mem_of_isCompact`,
  `MeasureTheory.norm_gradient_eq_one_of_rayUpperLen_pos`, `MeasureTheory.le_rayUpperLen_iff`.
- `MeasureTheory.rayLowerLen`, `MeasureTheory.rayLowerLen_def`,
  `MeasureTheory.rayLowerLen_eq_rayUpperLen_neg`, `MeasureTheory.rayLowerLen_nonneg`,
  `MeasureTheory.rayLowerLen_bddAbove`, `MeasureTheory.le_rayLowerLen_of_mem`,
  `MeasureTheory.rayLowerLen_mem_of_isCompact`,
  `MeasureTheory.norm_gradient_eq_one_of_rayLowerLen_pos`, `MeasureTheory.le_rayLowerLen_iff`,
  `MeasureTheory.le_rayLowerLen_of_sub_eq_dist_of_lipschitzOnWith`,
  `MeasureTheory.le_rayLowerLen_of_sub_eq_dist`.
- `MeasureTheory.rayInteriorStratum`, `MeasureTheory.rayInteriorStratum_def`,
  `MeasureTheory.mem_rayInteriorStratum_iff`.
- `MeasureTheory.norm_gradient_sub_gradient_le_of_sub_eq_of_lipschitzOnWith`,
  `MeasureTheory.lipschitzOnWith_gradient_rayInteriorStratum_of_lipschitzOnWith`,
  `MeasureTheory.lipschitzOnWith_gradient_rayInteriorStratum_inv_nat`,
  `MeasureTheory.lipschitzOnWith_gradient_rayInteriorStratum_inv_nat_succ`,
  `MeasureTheory.rayUpperLen_sub_step`, `MeasureTheory.rayLowerLen_sub_step`,
  `MeasureTheory.rayUpperLen_add_step`, `MeasureTheory.rayLowerLen_add_step`.
- `MeasureTheory.upperSemicontinuousOn_rayUpperLen_of_lipschitzOnWith`,
  `MeasureTheory.upperSemicontinuousOn_rayUpperLen`,
  `MeasureTheory.upperSemicontinuousOn_rayLowerLen_of_lipschitzOnWith`,
  `MeasureTheory.upperSemicontinuousOn_rayLowerLen`,
  `MeasureTheory.measurableSet_rayUpperLen_ge`, `MeasureTheory.measurableSet_rayUpperLen_gt`,
  `MeasureTheory.measurableSet_rayUpperLen_eq`,
  `MeasureTheory.measurableSet_rayUpperLen_eq_zero`,
  `MeasureTheory.measurableSet_rayLowerLen_ge`, `MeasureTheory.measurableSet_rayLowerLen_gt`,
  `MeasureTheory.measurableSet_rayLowerLen_eq`,
  `MeasureTheory.measurableSet_rayLowerLen_eq_zero`.
- `MeasureTheory.volume_rayUpperEndpoints_eq_zero_of_lipschitzOnWith`,
  `MeasureTheory.volume_rayUpperEndpoints_eq_zero`,
  `MeasureTheory.volume_rayLowerEndpoints_eq_zero_of_lipschitzOnWith`,
  `MeasureTheory.volume_rayLowerEndpoints_eq_zero`.
- `MeasureTheory.rayLen_neg_id_interval_witness`,
  `MeasureTheory.volume_rayUpperEndpoints_zero_potential_witness`,
  `MeasureTheory.not_bddAbove_rayUpperLen_univ_id_witness`.

## References

* Tristan Milne, Étienne Bilocq, Adrian Nachman, *Trust the Critics: Generatorless and
  Multipurpose WGANs with Initial Convergence Guarantees*, arXiv:2111.15099 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Metric Set Filter InnerProductSpace Bornology
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology NNReal ENNReal

namespace MeasureTheory

/-! ### 1. Differentiability locus, ray-length functions, and interior strata -/

section DiffLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The domain differentiability locus `rayDiffLocus Ω u` is the subset of `Ω` consisting of
points where `u : E → ℝ` is Fréchet differentiable. -/
def rayDiffLocus (Ω : Set E) (u : E → ℝ) : Set E :=
  {x ∈ Ω | DifferentiableAt ℝ u x}

/-- Equational unfolding of `MeasureTheory.rayDiffLocus`. -/
theorem rayDiffLocus_def (Ω : Set E) (u : E → ℝ) :
    rayDiffLocus Ω u = {x ∈ Ω | DifferentiableAt ℝ u x} :=
  rfl

/-- Membership characterization for `MeasureTheory.rayDiffLocus`. -/
@[simp, grind =]
theorem mem_rayDiffLocus_iff {Ω : Set E} {u : E → ℝ} {x : E} :
    x ∈ rayDiffLocus Ω u ↔ x ∈ Ω ∧ DifferentiableAt ℝ u x :=
  Iff.rfl

/-- Negating a potential preserves its domain differentiability locus. -/
@[simp]
theorem rayDiffLocus_neg (Ω : Set E) (u : E → ℝ) :
    rayDiffLocus Ω (-u) = rayDiffLocus Ω u := by
  ext x
  simp [differentiableAt_neg_iff]

/-- If `Ω` is measurable in an open-measurable normed space, then `rayDiffLocus Ω u` is
measurable. -/
theorem measurableSet_rayDiffLocus [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : Set E} (hΩ : MeasurableSet Ω) (u : E → ℝ) :
    MeasurableSet (rayDiffLocus Ω u) :=
  hΩ.inter (measurableSet_of_differentiableAt ℝ u)

end DiffLocus

section RayLengths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The forward ray-length function `rayUpperLen Ω u z` is the supremum of all `t ≥ 0` such that
`z + t • ∇ u z ∈ Ω` and `u (z + t • ∇ u z) - u z = t` (taking `0` if empty or unbounded). -/
def rayUpperLen (Ω : Set E) (u : E → ℝ) (z : E) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ z + t • ∇ u z ∈ Ω ∧ u (z + t • ∇ u z) - u z = t}

/-- Equational unfolding of `MeasureTheory.rayUpperLen`. -/
theorem rayUpperLen_def (Ω : Set E) (u : E → ℝ) (z : E) :
    rayUpperLen Ω u z =
      sSup {t : ℝ | 0 ≤ t ∧ z + t • ∇ u z ∈ Ω ∧ u (z + t • ∇ u z) - u z = t} :=
  rfl

/-- The forward ray-length function is everywhere nonnegative. -/
theorem rayUpperLen_nonneg (Ω : Set E) (u : E → ℝ) (z : E) :
    0 ≤ rayUpperLen Ω u z :=
  Real.sSup_nonneg fun _ ht => ht.1

/-- If the forward half-ray starting at `z` in direction `∇ u z` never meets `Ω`, then
`rayUpperLen Ω u z = 0`. -/
theorem rayUpperLen_eq_zero_of_notMem {Ω : Set E} {u : E → ℝ} {z : E}
    (h : ∀ t : ℝ, 0 ≤ t → z + t • ∇ u z ∉ Ω) :
    rayUpperLen Ω u z = 0 := by
  rw [rayUpperLen_def]
  have hempty : {t : ℝ | 0 ≤ t ∧ z + t • ∇ u z ∈ Ω ∧ u (z + t • ∇ u z) - u z = t} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun ht0 htΩ => False.elim (h t ht0 htΩ)
  rw [hempty, Real.sSup_empty]

/-- At any point where `u` is not Fréchet differentiable, `rayUpperLen Ω u z = 0`. -/
theorem rayUpperLen_eq_zero_of_not_differentiableAt {Ω : Set E} {u : E → ℝ} {z : E}
    (h : ¬ DifferentiableAt ℝ u z) :
    rayUpperLen Ω u z = 0 := by
  refine le_antisymm ?_ (rayUpperLen_nonneg Ω u z)
  rw [rayUpperLen_def]
  refine Real.sSup_nonpos fun t ⟨_, _, hu⟩ => ?_
  rw [gradient_eq_zero_of_not_differentiableAt h, smul_zero, add_zero, sub_self] at hu
  linarith

/-- On a bounded set `Ω`, the defining set of `rayUpperLen Ω u z` is bounded above. -/
theorem rayUpperLen_bddAbove {Ω : Set E} (hΩ : IsBounded Ω) (u : E → ℝ) (z : E) :
    BddAbove {t : ℝ | 0 ≤ t ∧ z + t • ∇ u z ∈ Ω ∧ u (z + t • ∇ u z) - u z = t} := by
  by_cases hgrad : ∇ u z = 0
  · refine ⟨0, fun t ⟨_, _, hu⟩ => ?_⟩
    rw [hgrad, smul_zero, add_zero, sub_self] at hu
    linarith
  · obtain ⟨R, hR⟩ := hΩ.subset_closedBall z
    refine ⟨R / ‖∇ u z‖, fun t ⟨ht0, htΩ, _⟩ => ?_⟩
    have hball : dist (z + t • ∇ u z) z ≤ R := mem_closedBall.1 (hR htΩ)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0] at hball
    exact (le_div_iff₀ (norm_pos_iff.2 hgrad)).2 hball

/-- Any witness `t ≥ 0` in the defining set of `rayUpperLen Ω u z` bounds `rayUpperLen Ω u z`
from below when `Ω` is bounded. -/
theorem le_rayUpperLen_of_mem {Ω : Set E} (hΩ : IsBounded Ω) {u : E → ℝ} {z : E} {t : ℝ}
    (ht0 : 0 ≤ t) (htΩ : z + t • ∇ u z ∈ Ω) (htu : u (z + t • ∇ u z) - u z = t) :
    t ≤ rayUpperLen Ω u z :=
  le_csSup (rayUpperLen_bddAbove hΩ u z) ⟨ht0, htΩ, htu⟩

/-- When `Ω` is compact, `u` is continuous on `Ω`, and `z ∈ Ω`, the supremum `rayUpperLen Ω u z`
is attained in `Ω`. -/
theorem rayUpperLen_mem_of_isCompact {Ω : Set E} (hΩ : IsCompact Ω) {u : E → ℝ}
    (hu : ContinuousOn u Ω) {z : E} (hz : z ∈ Ω) :
    z + rayUpperLen Ω u z • ∇ u z ∈ Ω ∧
      u (z + rayUpperLen Ω u z • ∇ u z) - u z = rayUpperLen Ω u z := by
  let f : ℝ → E := fun t => z + t • ∇ u z
  let A : Set ℝ := {t : ℝ | 0 ≤ t} ∩ f ⁻¹' Ω
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ z + t • ∇ u z ∈ Ω ∧ u (z + t • ∇ u z) - u z = t}
  have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hA_closed : IsClosed A := isClosed_Ici.inter (hΩ.isClosed.preimage hf_cont)
  have hS_eq : S = A ∩ (fun t : ℝ => u (f t) - u z - t) ⁻¹' {0} := by
    ext t
    simp [S, A, f, sub_eq_zero, and_assoc]
  have hcont_on : ContinuousOn (fun t : ℝ => u (f t) - u z - t) A :=
    ((hu.comp hf_cont.continuousOn (inter_subset_right : A ⊆ f ⁻¹' Ω)).sub
      continuousOn_const).sub continuousOn_id
  have hS_closed : IsClosed S :=
    hS_eq ▸ hcont_on.preimage_isClosed_of_isClosed hA_closed isClosed_singleton
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa [S] using hz, by simp⟩
  have hmem := hS_closed.csSup_mem hS_ne (rayUpperLen_bddAbove hΩ.isBounded u z)
  exact ⟨hmem.2.1, hmem.2.2⟩

private lemma exists_pos_mem_of_rayUpperLen_pos {Ω : Set E} {u : E → ℝ} {z : E}
    (hpos : 0 < rayUpperLen Ω u z) :
    ∃ t : ℝ, 0 < t ∧ z + t • ∇ u z ∈ Ω ∧ u (z + t • ∇ u z) - u z = t := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ z + t • ∇ u z ∈ Ω ∧ u (z + t • ∇ u z) - u z = t}
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hzero : rayUpperLen Ω u z = 0 := by
      rw [rayUpperLen_def]
      change sSup S = 0
      rw [h, Real.sSup_empty]
    linarith
  obtain ⟨t, htS, htpos⟩ := exists_lt_of_lt_csSup hne hpos
  exact ⟨t, htpos, htS.2.1, htS.2.2⟩

/-- At any domain differentiability point `z` of a potential `u` that is `1`-Lipschitz on a
convex set `Ω`, positivity of `rayUpperLen Ω u z` forces `‖∇ u z‖ = 1`. -/
theorem norm_gradient_eq_one_of_rayUpperLen_pos {Ω : Set E} (hΩ : Convex ℝ Ω) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) {z : E} (hz : z ∈ rayDiffLocus Ω u)
    (hpos : 0 < rayUpperLen Ω u z) :
    ‖∇ u z‖ = 1 := by
  obtain ⟨t, ht_pos, htΩ, htu⟩ := exists_pos_mem_of_rayUpperLen_pos hpos
  have hge : 1 ≤ ‖∇ u z‖ := by
    have hd := hu.dist_le_mul (z + t • ∇ u z) htΩ z hz.1
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hd
    have hle := (le_abs_self _).trans hd
    rw [htu] at hle
    exact (le_mul_iff_one_le_right ht_pos).1 hle
  have hgrad_pos : 0 < ‖∇ u z‖ := lt_of_lt_of_le zero_lt_one hge
  have hle : ‖∇ u z‖ ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1
      (Asymptotics.isLittleO_iff.1 (hasGradientAt_iff_isLittleO.1 hz.2.hasGradientAt) hε)
    let θ : ℝ := min 1 (δ / (2 * t * ‖∇ u z‖))
    have hθ_pos : 0 < θ := lt_min zero_lt_one (by positivity)
    have hθ_le_one : θ ≤ 1 := min_le_left _ _
    have hθ_le_δ : θ ≤ δ / (2 * t * ‖∇ u z‖) := min_le_right _ _
    let p : E := (1 - θ) • z + θ • (z + t • ∇ u z)
    have hp_eq : p = z + (θ * t) • ∇ u z := by dsimp [p]; module
    have hp_mem : p ∈ Ω := hΩ hz.1 htΩ (sub_nonneg.2 hθ_le_one) hθ_pos.le (sub_add_cancel 1 θ)
    have hp_sub : p - z = (θ * t) • ∇ u z := by rw [hp_eq, add_sub_cancel_left]
    have hp_norm : ‖p - z‖ = θ * t * ‖∇ u z‖ := by
      rw [hp_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg hθ_pos.le ht_pos.le), mul_assoc]
    have hp_ball : p ∈ ball z δ := by
      rw [mem_ball, dist_eq_norm, hp_norm]
      calc θ * t * ‖∇ u z‖ ≤ (δ / (2 * t * ‖∇ u z‖)) * t * ‖∇ u z‖ := by gcongr
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ_pos
    have herr : ‖u p - u z - ⟪∇ u z, p - z⟫_ℝ‖ ≤ ε * ‖p - z‖ := hδ hp_ball
    rw [Real.norm_eq_abs] at herr
    have herr_lower := (abs_le.1 herr).1
    have hinner : ⟪∇ u z, p - z⟫_ℝ = θ * t * ‖∇ u z‖ ^ 2 := by
      rw [hp_sub, inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc]
    have hlip : u p - u z ≤ θ * t * ‖∇ u z‖ := by
      have hd := hu.dist_le_mul p hp_mem z hz.1
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, hp_norm] at hd
      exact (le_abs_self _).trans hd
    have hcomb : θ * t * ‖∇ u z‖ * ‖∇ u z‖ ≤ θ * t * ‖∇ u z‖ * (1 + ε) := by
      rw [hinner, hp_norm] at herr_lower
      linarith
    linarith [le_of_mul_le_mul_left hcomb (show 0 < θ * t * ‖∇ u z‖ by positivity)]
  exact le_antisymm hle hge

/-- On a compact convex set `Ω`, for a `1`-Lipschitz potential `u` on `Ω` and a differentiability
point `z ∈ rayDiffLocus Ω u`, a nonnegative `t` satisfies `t ≤ rayUpperLen Ω u z` if and only if
`z + t • ∇ u z ∈ Ω` and `u (z + t • ∇ u z) - u z = t`. -/
theorem le_rayUpperLen_iff {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E} (hz : z ∈ rayDiffLocus Ω u)
    {t : ℝ} (ht : 0 ≤ t) :
    t ≤ rayUpperLen Ω u z ↔ z + t • ∇ u z ∈ Ω ∧ u (z + t • ∇ u z) - u z = t := by
  refine ⟨fun ht_le => ?_, fun ⟨htΩ, htu⟩ => le_rayUpperLen_of_mem hΩ_comp.isBounded ht htΩ htu⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hz.1
  · set T : ℝ := rayUpperLen Ω u z
    have hT_pos : 0 < T := lt_of_lt_of_le ht_pos ht_le
    have hgrad : ‖∇ u z‖ = 1 := norm_gradient_eq_one_of_rayUpperLen_pos hΩ_conv hu hz hT_pos
    obtain ⟨hxΩ, hxu⟩ := rayUpperLen_mem_of_isCompact hΩ_comp hu.continuousOn hz.1
    let x : E := z + T • ∇ u z
    have hxz : u x - u z = dist x z := by
      rw [dist_eq_norm, show x - z = T • ∇ u z by dsimp [x]; module, norm_smul, hgrad, mul_one,
        Real.norm_of_nonneg hT_pos.le]
      exact hxu
    let s : ℝ := t / T
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht hT_pos.le, (div_le_one hT_pos).2 ht_le⟩
    have h1ms_Icc : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs_Icc.2, by linarith [hs_Icc.1]⟩
    have hpt : z + t • ∇ u z = (1 - (1 - s)) • x + (1 - s) • z := by
      have hst : s * T = t := div_mul_cancel₀ t hT_pos.ne'
      dsimp [x]
      calc z + t • ∇ u z = z + (s * T) • ∇ u z := by rw [hst]
        _ = (1 - (1 - s)) • (z + T • ∇ u z) + (1 - s) • z := by module
    rw [hpt]
    refine ⟨hΩ_conv hxΩ hz.1 (sub_nonneg.2 h1ms_Icc.2) h1ms_Icc.1 (sub_add_cancel 1 _), ?_⟩
    rw [lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ_conv hxΩ hz.1 hxz h1ms_Icc]
    have hlin : (1 - (1 - s)) * u x + (1 - s) * u z - u z = s * (u x - u z) := by ring
    rw [hlin, show u x - u z = T from hxu]
    exact div_mul_cancel₀ t hT_pos.ne'

/-- The backward ray-length function `rayLowerLen Ω u z` is the supremum of all `t ≥ 0` such that
`z - t • ∇ u z ∈ Ω` and `u (z - t • ∇ u z) - u z = -t` (taking `0` if empty or unbounded). -/
def rayLowerLen (Ω : Set E) (u : E → ℝ) (z : E) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ z - t • ∇ u z ∈ Ω ∧ u (z - t • ∇ u z) - u z = -t}

/-- Equational unfolding of `MeasureTheory.rayLowerLen`. -/
theorem rayLowerLen_def (Ω : Set E) (u : E → ℝ) (z : E) :
    rayLowerLen Ω u z =
      sSup {t : ℝ | 0 ≤ t ∧ z - t • ∇ u z ∈ Ω ∧ u (z - t • ∇ u z) - u z = -t} :=
  rfl

/-- The backward ray-length function of `u` equals the forward ray-length function of `-u`. -/
theorem rayLowerLen_eq_rayUpperLen_neg (Ω : Set E) (u : E → ℝ) (z : E) :
    rayLowerLen Ω u z = rayUpperLen Ω (-u) z := by
  rw [rayLowerLen_def, rayUpperLen_def]
  congr 1
  ext t
  simp only [mem_ofPred_eq, TauCeti.gradient_neg, smul_neg, ← sub_eq_add_neg, Pi.neg_apply]
  constructor <;> rintro ⟨ht0, htΩ, hu⟩ <;> exact ⟨ht0, htΩ, by linarith⟩

/-- The backward ray-length function is everywhere nonnegative. -/
theorem rayLowerLen_nonneg (Ω : Set E) (u : E → ℝ) (z : E) :
    0 ≤ rayLowerLen Ω u z :=
  rayLowerLen_eq_rayUpperLen_neg Ω u z ▸ rayUpperLen_nonneg Ω (-u) z

/-- If the backward half-ray starting at `z` in direction `-∇ u z` never meets `Ω`, then
`rayLowerLen Ω u z = 0`. -/
theorem rayLowerLen_eq_zero_of_notMem {Ω : Set E} {u : E → ℝ} {z : E}
    (h : ∀ t : ℝ, 0 ≤ t → z - t • ∇ u z ∉ Ω) :
    rayLowerLen Ω u z = 0 := by
  rw [rayLowerLen_eq_rayUpperLen_neg]
  exact rayUpperLen_eq_zero_of_notMem fun t ht => by
    simpa [TauCeti.gradient_neg, smul_neg, ← sub_eq_add_neg] using h t ht

/-- At any point where `u` is not Fréchet differentiable, `rayLowerLen Ω u z = 0`. -/
theorem rayLowerLen_eq_zero_of_not_differentiableAt {Ω : Set E} {u : E → ℝ} {z : E}
    (h : ¬ DifferentiableAt ℝ u z) :
    rayLowerLen Ω u z = 0 := by
  rw [rayLowerLen_eq_rayUpperLen_neg]
  exact rayUpperLen_eq_zero_of_not_differentiableAt fun hn => h (by simpa using hn.neg)

/-- On a bounded set `Ω`, the defining set of `rayLowerLen Ω u z` is bounded above. -/
theorem rayLowerLen_bddAbove {Ω : Set E} (hΩ : IsBounded Ω) (u : E → ℝ) (z : E) :
    BddAbove {t : ℝ | 0 ≤ t ∧ z - t • ∇ u z ∈ Ω ∧ u (z - t • ∇ u z) - u z = -t} := by
  convert rayUpperLen_bddAbove hΩ (-u) z using 1
  ext t
  simp only [mem_ofPred_eq, TauCeti.gradient_neg, smul_neg, ← sub_eq_add_neg, Pi.neg_apply]
  constructor <;> rintro ⟨ht0, htΩ, hu⟩ <;> exact ⟨ht0, htΩ, by linarith⟩

/-- Any witness `t ≥ 0` in the defining set of `rayLowerLen Ω u z` bounds `rayLowerLen Ω u z`
from below when `Ω` is bounded. -/
theorem le_rayLowerLen_of_mem {Ω : Set E} (hΩ : IsBounded Ω) {u : E → ℝ} {z : E} {t : ℝ}
    (ht0 : 0 ≤ t) (htΩ : z - t • ∇ u z ∈ Ω) (htu : u (z - t • ∇ u z) - u z = -t) :
    t ≤ rayLowerLen Ω u z :=
  le_csSup (rayLowerLen_bddAbove hΩ u z) ⟨ht0, htΩ, htu⟩

/-- When `Ω` is compact, `u` is continuous on `Ω`, and `z ∈ Ω`, the supremum `rayLowerLen Ω u z`
is attained in `Ω`. -/
theorem rayLowerLen_mem_of_isCompact {Ω : Set E} (hΩ : IsCompact Ω) {u : E → ℝ}
    (hu : ContinuousOn u Ω) {z : E} (hz : z ∈ Ω) :
    z - rayLowerLen Ω u z • ∇ u z ∈ Ω ∧
      u (z - rayLowerLen Ω u z • ∇ u z) - u z = -rayLowerLen Ω u z := by
  have h := rayUpperLen_mem_of_isCompact hΩ hu.neg hz
  rw [← rayLowerLen_eq_rayUpperLen_neg] at h
  simp only [TauCeti.gradient_neg, smul_neg, ← sub_eq_add_neg, Pi.neg_apply] at h
  exact ⟨h.1, by linarith [h.2]⟩

/-- At any domain differentiability point `z` of a potential `u` that is `1`-Lipschitz on a
convex set `Ω`, positivity of `rayLowerLen Ω u z` forces `‖∇ u z‖ = 1`. -/
theorem norm_gradient_eq_one_of_rayLowerLen_pos {Ω : Set E} (hΩ : Convex ℝ Ω) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) {z : E} (hz : z ∈ rayDiffLocus Ω u)
    (hpos : 0 < rayLowerLen Ω u z) :
    ‖∇ u z‖ = 1 := by
  rw [rayLowerLen_eq_rayUpperLen_neg] at hpos
  have hz' : z ∈ rayDiffLocus Ω (-u) := by simpa [rayDiffLocus_neg] using hz
  simpa [TauCeti.gradient_neg] using norm_gradient_eq_one_of_rayUpperLen_pos hΩ hu.neg hz' hpos

/-- On a compact convex set `Ω`, for a `1`-Lipschitz potential `u` on `Ω` and a differentiability
point `z ∈ rayDiffLocus Ω u`, a nonnegative `t` satisfies `t ≤ rayLowerLen Ω u z` if and only if
`z - t • ∇ u z ∈ Ω` and `u (z - t • ∇ u z) - u z = -t`. -/
theorem le_rayLowerLen_iff {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E} (hz : z ∈ rayDiffLocus Ω u)
    {t : ℝ} (ht : 0 ≤ t) :
    t ≤ rayLowerLen Ω u z ↔ z - t • ∇ u z ∈ Ω ∧ u (z - t • ∇ u z) - u z = -t := by
  rw [rayLowerLen_eq_rayUpperLen_neg]
  have hz' : z ∈ rayDiffLocus Ω (-u) := by simpa [rayDiffLocus_neg] using hz
  have hiff := le_rayUpperLen_iff hΩ_comp hΩ_conv hu.neg hz' ht
  simp only [TauCeti.gradient_neg, smul_neg, ← sub_eq_add_neg, Pi.neg_apply] at hiff
  rw [hiff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩

/-- If `Ω` is bounded and convex with nonempty interior, `u` is `1`-Lipschitz on `Ω`, and `(z, y)`
is a saturated segment in `Ω` with `z ∈ rayDiffLocus Ω u`, then `dist z y ≤ rayLowerLen Ω u z`.
-/
theorem le_rayLowerLen_of_sub_eq_dist_of_lipschitzOnWith {Ω : Set E} (hΩ_bdd : IsBounded Ω)
    (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) {z y : E} (hz : z ∈ rayDiffLocus Ω u) (hy : y ∈ Ω)
    (hne : z ≠ y) (hzy : u z - u y = dist z y) :
    dist z y ≤ rayLowerLen Ω u z := by
  have hg : ∇ u z = (‖z - y‖)⁻¹ • (z - y) := by
    refine eq_unitVec_of_hasGradientWithinAt_lipschitzOnWith_one hu hΩ_conv hint hz.1 hy hne hzy
      (left_mem_Icc.2 zero_le_one) ?_
    rw [sub_zero, one_smul, zero_smul, add_zero, hasGradientWithinAt_iff_hasFDerivWithinAt,
      toDual_gradient]
    exact hz.2.hasFDerivAt.hasFDerivWithinAt
  have hpt : z - dist z y • ∇ u z = y := by
    rw [hg, dist_eq_norm, smul_smul, mul_inv_cancel₀ (norm_sub_pos_iff.2 hne).ne', one_smul]
    module
  have hpt_mem : z - dist z y • ∇ u z ∈ Ω := hpt.symm ▸ hy
  have hpt_u : u (z - dist z y • ∇ u z) - u z = -dist z y := by rw [hpt]; linarith
  exact le_rayLowerLen_of_mem hΩ_bdd dist_nonneg hpt_mem hpt_u

/-- Global `LipschitzWith 1 u` specialization of
`MeasureTheory.le_rayLowerLen_of_sub_eq_dist_of_lipschitzOnWith` (requiring neither convexity nor
nonempty interior). -/
theorem le_rayLowerLen_of_sub_eq_dist {Ω : Set E} (hΩ_bdd : IsBounded Ω) {u : E → ℝ}
    (hu : LipschitzWith 1 u) {z y : E} (hz : z ∈ rayDiffLocus Ω u) (hy : y ∈ Ω)
    (hne : z ≠ y) (hzy : u z - u y = dist z y) :
    dist z y ≤ rayLowerLen Ω u z := by
  have hg : ∇ u z = (‖z - y‖)⁻¹ • (z - y) :=
    eq_unitVec_of_hasGradientAt_of_sub_eq_dist hu hne hzy (left_mem_Icc.2 zero_le_one)
      (by simpa using hz.2.hasGradientAt)
  have hpt : z - dist z y • ∇ u z = y := by
    rw [hg, dist_eq_norm, smul_smul, mul_inv_cancel₀ (norm_sub_pos_iff.2 hne).ne', one_smul]
    module
  have hpt_mem : z - dist z y • ∇ u z ∈ Ω := hpt.symm ▸ hy
  have hpt_u : u (z - dist z y • ∇ u z) - u z = -dist z y := by rw [hpt]; linarith
  exact le_rayLowerLen_of_mem hΩ_bdd dist_nonneg hpt_mem hpt_u

/-- The interior stratum `rayInteriorStratum Ω u r` at margin `r` consists of points in
`rayDiffLocus Ω u` whose forward and backward ray lengths both strictly exceed `r`. -/
def rayInteriorStratum (Ω : Set E) (u : E → ℝ) (r : ℝ) : Set E :=
  {z ∈ rayDiffLocus Ω u | r < min (rayLowerLen Ω u z) (rayUpperLen Ω u z)}

/-- Equational unfolding of `MeasureTheory.rayInteriorStratum`. -/
theorem rayInteriorStratum_def (Ω : Set E) (u : E → ℝ) (r : ℝ) :
    rayInteriorStratum Ω u r =
      {z ∈ rayDiffLocus Ω u | r < min (rayLowerLen Ω u z) (rayUpperLen Ω u z)} :=
  rfl

/-- Membership characterization for `MeasureTheory.rayInteriorStratum`. -/
@[simp, grind =]
theorem mem_rayInteriorStratum_iff {Ω : Set E} {u : E → ℝ} {r : ℝ} {z : E} :
    z ∈ rayInteriorStratum Ω u r ↔
      z ∈ rayDiffLocus Ω u ∧ r < min (rayLowerLen Ω u z) (rayUpperLen Ω u z) :=
  Iff.rfl

end RayLengths

/-! ### 2. Quantitative gradient Lipschitz bound and step identities -/

section StepAndLipschitzGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma unit_gradient_and_affine_extension_of_lipschitzOnWith {u : E → ℝ} {Ω : Set E}
    (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω) {z : E} {r : ℝ} (hr : 0 < r)
    (hz_mem : z ∈ Ω) (hzp_mem : z + r • ∇ u z ∈ Ω) (hzm_mem : z - r • ∇ u z ∈ Ω)
    (hz_norm : ‖∇ u z‖ ≤ 1)
    (hzp : u (z + r • ∇ u z) - u z = r) (hzm : u (z - r • ∇ u z) - u z = -r) :
    ‖∇ u z‖ = 1 ∧
      ∀ τ ∈ Icc (-r) r, z + τ • ∇ u z ∈ Ω ∧ u (z + τ • ∇ u z) = u z + τ := by
  have hge : 1 ≤ ‖∇ u z‖ := by
    have hd := hu.dist_le_mul (z + r • ∇ u z) hzp_mem z hz_mem
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le] at hd
    have hr_le := (le_abs_self _).trans hd
    rw [hzp] at hr_le
    exact le_of_mul_le_mul_left (by simpa using hr_le) hr
  have hnorm : ‖∇ u z‖ = 1 := le_antisymm hz_norm hge
  refine ⟨hnorm, fun τ hτ => ?_⟩
  let x₀ : E := z + r • ∇ u z
  let y₀ : E := z - r • ∇ u z
  have hxy : u x₀ - u y₀ = dist x₀ y₀ := by
    rw [dist_eq_norm, show x₀ - y₀ = (2 * r) • ∇ u z by dsimp [x₀, y₀]; module, norm_smul,
      hnorm, mul_one, Real.norm_of_nonneg (by positivity)]
    dsimp [x₀, y₀]
    linarith
  let θ : ℝ := (r - τ) / (2 * r)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hτ.2]) (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    linarith [hτ.1]
  have hpt : z + τ • ∇ u z = (1 - θ) • x₀ + θ • y₀ := by
    have hcomb : (1 - θ) • (z + r • ∇ u z) + θ • (z - r • ∇ u z) =
        ((1 - θ) + θ) • z + ((1 - θ) * r - θ * r) • ∇ u z := by module
    have hcoeff : (1 - θ) * r - θ * r = τ := by dsimp [θ]; field_simp; ring
    dsimp [x₀, y₀]
    rw [hcomb, sub_add_cancel, one_smul, hcoeff]
  rw [hpt]
  refine ⟨hΩ hzp_mem hzm_mem (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ), ?_⟩
  rw [lineMap_eq_of_lipschitzOnWith_one_sub_eq_dist hu hΩ hzp_mem hzm_mem hxy hθ]
  dsimp [θ, x₀, y₀]
  rw [show u (z + r • ∇ u z) = u z + r by linarith, show u (z - r • ∇ u z) = u z - r by linarith]
  field_simp
  ring

/-- Domain-restricted Caffarelli–Feldman–McCann gradient Lipschitz bound: if `u` is `1`-Lipschitz
on a convex set `Ω`, `z, w' ∈ Ω` satisfy `‖∇ u z‖ ≤ 1`, `‖∇ u w'‖ ≤ 1`, and `u` extends linearly
by `±r` along `∇ u z` and `∇ u w'` within `Ω`, then `‖∇ u z - ∇ u w'‖ ≤ (4 / r) * ‖z - w'‖`. -/
theorem norm_gradient_sub_gradient_le_of_sub_eq_of_lipschitzOnWith {u : E → ℝ} {Ω : Set E}
    (hu : LipschitzOnWith 1 u Ω) (hΩ : Convex ℝ Ω) {z w' : E} {r : ℝ} (hr : 0 < r)
    (hz_mem : z ∈ Ω) (hw_mem : w' ∈ Ω)
    (hzp_mem : z + r • ∇ u z ∈ Ω) (hzm_mem : z - r • ∇ u z ∈ Ω)
    (hwp_mem : w' + r • ∇ u w' ∈ Ω) (hwm_mem : w' - r • ∇ u w' ∈ Ω)
    (hz_norm : ‖∇ u z‖ ≤ 1) (hw_norm : ‖∇ u w'‖ ≤ 1)
    (hzp : u (z + r • ∇ u z) - u z = r) (hzm : u (z - r • ∇ u z) - u z = -r)
    (hwp : u (w' + r • ∇ u w') - u w' = r) (hwm : u (w' - r • ∇ u w') - u w' = -r) :
    ‖∇ u z - ∇ u w'‖ ≤ (4 / r) * ‖z - w'‖ := by
  obtain ⟨ha_norm, hza⟩ := unit_gradient_and_affine_extension_of_lipschitzOnWith hu hΩ hr
    hz_mem hzp_mem hzm_mem hz_norm hzp hzm
  obtain ⟨hb_norm, hwb⟩ := unit_gradient_and_affine_extension_of_lipschitzOnWith hu hΩ hr
    hw_mem hwp_mem hwm_mem hw_norm hwp hwm
  rcases le_or_gt (r / 2) ‖z - w'‖ with hfar | hnear
  · calc ‖∇ u z - ∇ u w'‖ ≤ ‖∇ u z‖ + ‖∇ u w'‖ := norm_sub_le _ _
      _ = 2 := by rw [ha_norm, hb_norm]; norm_num
      _ = (4 / r) * (r / 2) := by field_simp; norm_num
      _ ≤ (4 / r) * ‖z - w'‖ := mul_le_mul_of_nonneg_left hfar (by positivity)
  · let t₀ : ℝ := u z - u w'
    have ht₀_abs : |t₀| ≤ ‖z - w'‖ := by
      simpa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using
        hu.dist_le_mul z hz_mem w' hw_mem
    let σ : ℝ := r - ‖z - w'‖
    have hσ_gt : r / 2 < σ := by dsimp [σ]; linarith
    have hσ_pos : 0 < σ := lt_trans (half_pos hr) hσ_gt
    have ht₀_mem : t₀ ∈ Icc (-r) r :=
      ⟨by linarith [(neg_le_abs t₀).trans ht₀_abs, hnear],
        by linarith [(le_abs_self t₀).trans ht₀_abs, hnear]⟩
    have ht₀p_mem : t₀ + σ ∈ Icc (-r) r :=
      ⟨by linarith [(neg_le_abs t₀).trans ht₀_abs, hσ_pos],
        by dsimp [σ]; linarith [(le_abs_self t₀).trans ht₀_abs]⟩
    have ht₀m_mem : t₀ - σ ∈ Icc (-r) r :=
      ⟨by dsimp [σ]; linarith [(neg_le_abs t₀).trans ht₀_abs],
        by linarith [(le_abs_self t₀).trans ht₀_abs, hσ_pos, hnear]⟩
    have hσ_mem : σ ∈ Icc (-r) r := ⟨by linarith, by dsimp [σ]; linarith [norm_nonneg (z - w')]⟩
    have hnegσ_mem : -σ ∈ Icc (-r) r := ⟨by dsimp [σ]; linarith [norm_nonneg (z - w')], by linarith⟩
    let w'' : E := w' + t₀ • ∇ u w'
    have hlevel : u z = u w'' := by dsimp [w'']; rw [(hwb t₀ ht₀_mem).2]; dsimp [t₀]; ring
    have hlem := norm_sub_le_div_of_levelSet_sub_eq_of_lipschitzOnWith hu hσ_pos
      (hza σ hσ_mem).1
      (by rw [show z - σ • ∇ u z = z + (-σ) • ∇ u z by module]; exact (hza (-σ) hnegσ_mem).1)
      (by rw [show w'' + σ • ∇ u w' = w' + (t₀ + σ) • ∇ u w' by dsimp [w'']; module]
          exact (hwb (t₀ + σ) ht₀p_mem).1)
      (by rw [show w'' - σ • ∇ u w' = w' + (t₀ - σ) • ∇ u w' by dsimp [w'']; module]
          exact (hwb (t₀ - σ) ht₀m_mem).1)
      hlevel ha_norm hb_norm
      (by rw [(hza σ hσ_mem).2]; ring)
      (by rw [show z - σ • ∇ u z = z + (-σ) • ∇ u z by module, (hza (-σ) hnegσ_mem).2]; ring)
      (by rw [show w'' + σ • ∇ u w' = w' + (t₀ + σ) • ∇ u w' by dsimp [w'']; module,
            (hwb (t₀ + σ) ht₀p_mem).2, ← hlevel]; dsimp [t₀]; ring)
      (by rw [show w'' - σ • ∇ u w' = w' + (t₀ - σ) • ∇ u w' by dsimp [w'']; module,
            (hwb (t₀ - σ) ht₀m_mem).2, ← hlevel]; dsimp [t₀]; ring)
    have hw''_dist : ‖w'' - z‖ ≤ 2 * ‖z - w'‖ := by
      have hw''_sub : w'' - z = (w' - z) + t₀ • ∇ u w' := by dsimp [w'']; module
      calc ‖w'' - z‖ = ‖(w' - z) + t₀ • ∇ u w'‖ := by rw [hw''_sub]
        _ ≤ ‖w' - z‖ + ‖t₀ • ∇ u w'‖ := norm_add_le _ _
        _ = ‖z - w'‖ + |t₀| := by
            rw [norm_sub_rev w' z, norm_smul, Real.norm_eq_abs, hb_norm, mul_one]
        _ ≤ 2 * ‖z - w'‖ := by linarith
    calc ‖∇ u z - ∇ u w'‖ ≤ ‖w'' - z‖ / σ := hlem
      _ ≤ (2 * ‖z - w'‖) / σ := div_le_div_of_nonneg_right hw''_dist hσ_pos.le
      _ ≤ (2 * ‖z - w'‖) / (r / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos hr) hσ_gt.le
      _ = (4 / r) * ‖z - w'‖ := by field_simp; ring

/-- On a compact convex set `Ω`, the gradient of a `1`-Lipschitz potential `u` on `Ω` is
`(4 / r)`-Lipschitz on the interior stratum `rayInteriorStratum Ω u r` for every `r > 0`. -/
theorem lipschitzOnWith_gradient_rayInteriorStratum_of_lipschitzOnWith {Ω : Set E}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω)
    {r : ℝ} (hr : 0 < r) :
    LipschitzOnWith ⟨4 / r, by positivity⟩ (∇ u) (rayInteriorStratum Ω u r) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w' hw' => ?_
  rw [mem_rayInteriorStratum_iff, lt_min_iff] at hz hw'
  have hz_norm : ‖∇ u z‖ ≤ 1 :=
    (norm_gradient_eq_one_of_rayUpperLen_pos hΩ_conv hu hz.1 (hr.trans hz.2.2)).le
  have hw_norm : ‖∇ u w'‖ ≤ 1 :=
    (norm_gradient_eq_one_of_rayUpperLen_pos hΩ_conv hu hw'.1 (hr.trans hw'.2.2)).le
  obtain ⟨hzp_mem, hzp⟩ := (le_rayUpperLen_iff hΩ_comp hΩ_conv hu hz.1 hr.le).1 hz.2.2.le
  obtain ⟨hzm_mem, hzm⟩ := (le_rayLowerLen_iff hΩ_comp hΩ_conv hu hz.1 hr.le).1 hz.2.1.le
  obtain ⟨hwp_mem, hwp⟩ := (le_rayUpperLen_iff hΩ_comp hΩ_conv hu hw'.1 hr.le).1 hw'.2.2.le
  obtain ⟨hwm_mem, hwm⟩ := (le_rayLowerLen_iff hΩ_comp hΩ_conv hu hw'.1 hr.le).1 hw'.2.1.le
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_gradient_sub_gradient_le_of_sub_eq_of_lipschitzOnWith hu hΩ_conv hr hz.1.1 hw'.1.1
    hzp_mem hzm_mem hwp_mem hwm_mem hz_norm hw_norm hzp hzm hwp hwm

/-- On the interior stratum of margin `(j : ℝ)⁻¹` (`0 < j`), the gradient `∇ u` is
`4 * j`-Lipschitz. -/
theorem lipschitzOnWith_gradient_rayInteriorStratum_inv_nat {Ω : Set E}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω)
    {j : ℕ} (hj : 0 < j) :
    LipschitzOnWith ⟨4 * (j : ℝ), by positivity⟩ (∇ u)
      (rayInteriorStratum Ω u (j : ℝ)⁻¹) := by
  have hconst : (⟨4 * (j : ℝ), by positivity⟩ : ℝ≥0) = ⟨4 / (j : ℝ)⁻¹, by positivity⟩ := by
    ext
    simp [div_inv_eq_mul]
  rw [hconst]
  exact lipschitzOnWith_gradient_rayInteriorStratum_of_lipschitzOnWith hΩ_comp hΩ_conv hu
    (inv_pos.2 (Nat.cast_pos.2 hj))

/-- On the interior stratum of margin `((j : ℝ) + 1)⁻¹`, the gradient `∇ u` is
`4 * (j + 1)`-Lipschitz. -/
theorem lipschitzOnWith_gradient_rayInteriorStratum_inv_nat_succ {Ω : Set E}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω)
    (j : ℕ) :
    LipschitzOnWith ⟨4 * ((j : ℝ) + 1), by positivity⟩ (∇ u)
      (rayInteriorStratum Ω u ((j : ℝ) + 1)⁻¹) := by
  simpa [Nat.cast_succ] using
    lipschitzOnWith_gradient_rayInteriorStratum_inv_nat hΩ_comp hΩ_conv hu (Nat.succ_pos j)

private lemma rayDiffLocus_and_gradient_sub_step_aux {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < rayLowerLen Ω u z)
    (hopen : ∀ {y w : E}, y ∈ Ω → z ≠ y → u z - u y = dist z y →
      w ∈ openSegment ℝ z y → HasGradientAt u ((‖z - y‖)⁻¹ • (z - y)) w) :
    z - η • ∇ u z ∈ rayDiffLocus Ω u ∧ ∇ u (z - η • ∇ u z) = ∇ u z ∧
      u (z - η • ∇ u z) - u z = -η := by
  rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
  · simpa using hz
  · set L : ℝ := rayLowerLen Ω u z
    have hL_pos : 0 < L := lt_trans hη_pos hη
    have hgrad_norm : ‖∇ u z‖ = 1 :=
      norm_gradient_eq_one_of_rayLowerLen_pos hΩ_conv hu hz hL_pos
    obtain ⟨hyΩ, hyu⟩ := rayLowerLen_mem_of_isCompact hΩ_comp hu.continuousOn hz.1
    let y : E := z - L • ∇ u z
    have hzy_norm : ‖z - y‖ = L := by
      rw [show z - y = L • ∇ u z by dsimp [y]; module, norm_smul, hgrad_norm, mul_one,
        Real.norm_of_nonneg hL_pos.le]
    have hne : z ≠ y := sub_ne_zero.1 (norm_ne_zero_iff.1 (hzy_norm.symm ▸ hL_pos.ne'))
    have hzy : u z - u y = dist z y := by rw [dist_eq_norm, hzy_norm]; linarith [hyu]
    let θ : ℝ := η / L
    have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hη_pos hL_pos, (div_lt_one hL_pos).2 hη⟩
    have hz'_eq : z - η • ∇ u z = (1 - θ) • z + θ • y := by
      have hθL : θ * L = η := div_mul_cancel₀ η hL_pos.ne'
      dsimp [y]
      calc z - η • ∇ u z = z - (θ * L) • ∇ u z := by rw [hθL]
        _ = (1 - θ) • z + θ • (z - L • ∇ u z) := by module
    have hz'Ω : z - η • ∇ u z ∈ Ω :=
      hz'_eq ▸ hΩ_conv hz.1 hyΩ (sub_nonneg.2 hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
    have hz'_open : z - η • ∇ u z ∈ openSegment ℝ z y := by
      rw [openSegment_eq_image]
      exact ⟨θ, hθ, hz'_eq.symm⟩
    have hg := hopen hyΩ hne hzy hz'_open
    have hgrad_eq : ∇ u (z - η • ∇ u z) = ∇ u z := by
      rw [hg.gradient, hzy_norm, show z - y = L • ∇ u z by dsimp [y]; module,
        smul_smul, inv_mul_cancel₀ hL_pos.ne', one_smul]
    exact ⟨⟨hz'Ω, hg.differentiableAt⟩, hgrad_eq,
      ((le_rayLowerLen_iff hΩ_comp hΩ_conv hu hz hη₀).1 hη.le).2⟩

private lemma rayLen_sub_step_of_aux {Ω : Set E} (hΩ_comp : IsCompact Ω)
    {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < rayLowerLen Ω u z)
    (hz' : z - η • ∇ u z ∈ rayDiffLocus Ω u)
    (hgrad : ∇ u (z - η • ∇ u z) = ∇ u z) (hdrop : u (z - η • ∇ u z) - u z = -η) :
    rayUpperLen Ω u (z - η • ∇ u z) = rayUpperLen Ω u z + η ∧
      rayLowerLen Ω u (z - η • ∇ u z) = rayLowerLen Ω u z - η := by
  let z' : E := z - η • ∇ u z
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · set T' : ℝ := rayUpperLen Ω u z'
    obtain ⟨hmem', hxu⟩ := rayUpperLen_mem_of_isCompact hΩ_comp hu.continuousOn hz'.1
    rcases le_total T' η with hle | hge
    · exact hle.trans (le_add_of_nonneg_left (rayUpperLen_nonneg Ω u z))
    · have hpt : z + (T' - η) • ∇ u z = z' + T' • ∇ u z' := by dsimp [z']; rw [hgrad]; module
      have hmem : z + (T' - η) • ∇ u z ∈ Ω := hpt ▸ hmem'
      have hu_eq : u (z + (T' - η) • ∇ u z) - u z = T' - η := by
        rw [hpt]
        have hsum : u (z' + T' • ∇ u z') - u z =
            (u (z' + T' • ∇ u z') - u z') + (u z' - u z) := by ring
        linarith
      linarith [le_rayUpperLen_of_mem hΩ_comp.isBounded (sub_nonneg.2 hge) hmem hu_eq]
  · set T : ℝ := rayUpperLen Ω u z
    obtain ⟨hmem', hxu⟩ := rayUpperLen_mem_of_isCompact hΩ_comp hu.continuousOn hz.1
    have hpt : z' + (T + η) • ∇ u z' = z + T • ∇ u z := by dsimp [z']; rw [hgrad]; module
    have hmem : z' + (T + η) • ∇ u z' ∈ Ω := hpt ▸ hmem'
    have hu_eq : u (z' + (T + η) • ∇ u z') - u z' = T + η := by
      rw [hpt]
      have hsum : u (z + T • ∇ u z) - u z' =
          (u (z + T • ∇ u z) - u z) - (u z' - u z) := by ring
      linarith
    exact le_rayUpperLen_of_mem hΩ_comp.isBounded
      (add_nonneg (rayUpperLen_nonneg Ω u z) hη₀) hmem hu_eq
  · set L' : ℝ := rayLowerLen Ω u z'
    obtain ⟨hmem', hxu⟩ := rayLowerLen_mem_of_isCompact hΩ_comp hu.continuousOn hz'.1
    have hpt : z - (L' + η) • ∇ u z = z' - L' • ∇ u z' := by dsimp [z']; rw [hgrad]; module
    have hmem : z - (L' + η) • ∇ u z ∈ Ω := hpt ▸ hmem'
    have hu_eq : u (z - (L' + η) • ∇ u z) - u z = -(L' + η) := by
      rw [hpt]
      have hsum : u (z' - L' • ∇ u z') - u z =
          (u (z' - L' • ∇ u z') - u z') + (u z' - u z) := by ring
      linarith
    linarith [le_rayLowerLen_of_mem hΩ_comp.isBounded
      (add_nonneg (rayLowerLen_nonneg Ω u z') hη₀) hmem hu_eq]
  · set L : ℝ := rayLowerLen Ω u z
    obtain ⟨hmem', hxu⟩ := rayLowerLen_mem_of_isCompact hΩ_comp hu.continuousOn hz.1
    have hpt : z' - (L - η) • ∇ u z' = z - L • ∇ u z := by dsimp [z']; rw [hgrad]; module
    have hmem : z' - (L - η) • ∇ u z' ∈ Ω := hpt ▸ hmem'
    have hu_eq : u (z' - (L - η) • ∇ u z') - u z' = -(L - η) := by
      rw [hpt]
      have hsum : u (z - L • ∇ u z) - u z' =
          (u (z - L • ∇ u z) - u z) - (u z' - u z) := by ring
      linarith
    exact le_rayLowerLen_of_mem hΩ_comp.isBounded (sub_nonneg.2 hη.le) hmem hu_eq

private lemma sub_step_all_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) (hz_int : z ∈ interior Ω) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < rayLowerLen Ω u z) :
    z - η • ∇ u z ∈ rayDiffLocus Ω u ∧ ∇ u (z - η • ∇ u z) = ∇ u z ∧
      rayUpperLen Ω u (z - η • ∇ u z) = rayUpperLen Ω u z + η ∧
      rayLowerLen Ω u (z - η • ∇ u z) = rayLowerLen Ω u z - η := by
  obtain ⟨hz', hgrad, hdrop⟩ :=
    rayDiffLocus_and_gradient_sub_step_aux hΩ_comp hΩ_conv hu hz hη₀ hη
      fun hy hne hxy hw =>
        hasGradientAt_interior_openSegment_of_lipschitzOnWith_one hu hΩ_conv hz.1 hy hne hxy hw
          (hΩ_conv.openSegment_interior_self_subset_interior hz_int hy hw)
  exact ⟨hz', hgrad, rayLen_sub_step_of_aux hΩ_comp hu hz hη₀ hη hz' hgrad hdrop⟩

private lemma sub_step_all {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzWith 1 u) {z : E} (hz : z ∈ rayDiffLocus Ω u) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < rayLowerLen Ω u z) :
    z - η • ∇ u z ∈ rayDiffLocus Ω u ∧ ∇ u (z - η • ∇ u z) = ∇ u z ∧
      rayUpperLen Ω u (z - η • ∇ u z) = rayUpperLen Ω u z + η ∧
      rayLowerLen Ω u (z - η • ∇ u z) = rayLowerLen Ω u z - η := by
  have hu_on : LipschitzOnWith 1 u Ω := (lipschitzOnWith_univ.2 hu).mono (subset_univ Ω)
  obtain ⟨hz', hgrad, hdrop⟩ :=
    rayDiffLocus_and_gradient_sub_step_aux hΩ_comp hΩ_conv hu_on hz hη₀ hη
      fun _ hne hxy hw => hasGradientAt_openSegment_of_lipschitzWith_one hu hne hxy hw
  exact ⟨hz', hgrad, rayLen_sub_step_of_aux hΩ_comp hu_on hz hη₀ hη hz' hgrad hdrop⟩

/-- Backward step preservation of the differentiability locus for a potential `1`-Lipschitz on
a compact convex set `Ω`, starting from an interior point `z ∈ interior Ω`. -/
theorem mem_rayDiffLocus_sub_step_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) (hz_int : z ∈ interior Ω) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < rayLowerLen Ω u z) :
    z - η • ∇ u z ∈ rayDiffLocus Ω u :=
  (sub_step_all_of_lipschitzOnWith hΩ_comp hΩ_conv hu hz hz_int hη₀ hη).1

/-- Backward step invariance of the gradient for a potential `1`-Lipschitz on a compact convex
set `Ω`, starting from an interior point `z ∈ interior Ω`. -/
theorem gradient_sub_step_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) (hz_int : z ∈ interior Ω) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < rayLowerLen Ω u z) :
    ∇ u (z - η • ∇ u z) = ∇ u z :=
  (sub_step_all_of_lipschitzOnWith hΩ_comp hΩ_conv hu hz hz_int hη₀ hη).2.1

/-- Backward step identity for `rayUpperLen` for a potential `1`-Lipschitz on a compact convex
set `Ω`, starting from an interior point `z ∈ interior Ω`. -/
theorem rayUpperLen_sub_step_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) (hz_int : z ∈ interior Ω) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < rayLowerLen Ω u z) :
    rayUpperLen Ω u (z - η • ∇ u z) = rayUpperLen Ω u z + η :=
  (sub_step_all_of_lipschitzOnWith hΩ_comp hΩ_conv hu hz hz_int hη₀ hη).2.2.1

/-- Backward step identity for `rayLowerLen` for a potential `1`-Lipschitz on a compact convex
set `Ω`, starting from an interior point `z ∈ interior Ω`. -/
theorem rayLowerLen_sub_step_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) (hz_int : z ∈ interior Ω) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < rayLowerLen Ω u z) :
    rayLowerLen Ω u (z - η • ∇ u z) = rayLowerLen Ω u z - η :=
  (sub_step_all_of_lipschitzOnWith hΩ_comp hΩ_conv hu hz hz_int hη₀ hη).2.2.2

/-- Backward step preservation of the differentiability locus for a globally `1`-Lipschitz
potential on a compact convex set `Ω`. -/
theorem mem_rayDiffLocus_sub_step {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzWith 1 u) {z : E} (hz : z ∈ rayDiffLocus Ω u) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < rayLowerLen Ω u z) :
    z - η • ∇ u z ∈ rayDiffLocus Ω u :=
  (sub_step_all hΩ_comp hΩ_conv hu hz hη₀ hη).1

/-- Backward step invariance of the gradient for a globally `1`-Lipschitz potential on a compact
convex set `Ω`. -/
theorem gradient_sub_step {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzWith 1 u) {z : E} (hz : z ∈ rayDiffLocus Ω u) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < rayLowerLen Ω u z) :
    ∇ u (z - η • ∇ u z) = ∇ u z :=
  (sub_step_all hΩ_comp hΩ_conv hu hz hη₀ hη).2.1

/-- Backward step identity for `rayUpperLen` for a globally `1`-Lipschitz potential on a compact
convex set `Ω`. -/
theorem rayUpperLen_sub_step {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzWith 1 u) {z : E} (hz : z ∈ rayDiffLocus Ω u) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < rayLowerLen Ω u z) :
    rayUpperLen Ω u (z - η • ∇ u z) = rayUpperLen Ω u z + η :=
  (sub_step_all hΩ_comp hΩ_conv hu hz hη₀ hη).2.2.1

/-- Backward step identity for `rayLowerLen` for a globally `1`-Lipschitz potential on a compact
convex set `Ω`. -/
theorem rayLowerLen_sub_step {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzWith 1 u) {z : E} (hz : z ∈ rayDiffLocus Ω u) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < rayLowerLen Ω u z) :
    rayLowerLen Ω u (z - η • ∇ u z) = rayLowerLen Ω u z - η :=
  (sub_step_all hΩ_comp hΩ_conv hu hz hη₀ hη).2.2.2

/-- Forward step preservation of the differentiability locus for a potential `1`-Lipschitz on
a compact convex set `Ω`, starting from an interior point `z ∈ interior Ω`. -/
theorem mem_rayDiffLocus_add_step_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) (hz_int : z ∈ interior Ω) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < rayUpperLen Ω u z) :
    z + η • ∇ u z ∈ rayDiffLocus Ω u := by
  simpa [rayDiffLocus_neg, TauCeti.gradient_neg, smul_neg, sub_neg_eq_add] using
    mem_rayDiffLocus_sub_step_of_lipschitzOnWith hΩ_comp hΩ_conv hu.neg
      (by simpa [rayDiffLocus_neg] using hz) hz_int hη₀
      (by simpa [rayLowerLen_eq_rayUpperLen_neg] using hη)

/-- Forward step invariance of the gradient for a potential `1`-Lipschitz on a compact convex
set `Ω`, starting from an interior point `z ∈ interior Ω`. -/
theorem gradient_add_step_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) (hz_int : z ∈ interior Ω) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < rayUpperLen Ω u z) :
    ∇ u (z + η • ∇ u z) = ∇ u z := by
  simpa [TauCeti.gradient_neg, smul_neg, sub_neg_eq_add] using
    gradient_sub_step_of_lipschitzOnWith hΩ_comp hΩ_conv hu.neg
      (by simpa [rayDiffLocus_neg] using hz) hz_int hη₀
      (by simpa [rayLowerLen_eq_rayUpperLen_neg] using hη)

/-- Forward step identity for `rayUpperLen` for a potential `1`-Lipschitz on a compact convex
set `Ω`, starting from an interior point `z ∈ interior Ω`. -/
theorem rayUpperLen_add_step_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) (hz_int : z ∈ interior Ω) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < rayUpperLen Ω u z) :
    rayUpperLen Ω u (z + η • ∇ u z) = rayUpperLen Ω u z - η := by
  simpa [rayLowerLen_eq_rayUpperLen_neg, TauCeti.gradient_neg, smul_neg, sub_neg_eq_add] using
    rayLowerLen_sub_step_of_lipschitzOnWith hΩ_comp hΩ_conv hu.neg
      (by simpa [rayDiffLocus_neg] using hz) hz_int hη₀
      (by simpa [rayLowerLen_eq_rayUpperLen_neg] using hη)

/-- Forward step identity for `rayLowerLen` for a potential `1`-Lipschitz on a compact convex
set `Ω`, starting from an interior point `z ∈ interior Ω`. -/
theorem rayLowerLen_add_step_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) {z : E}
    (hz : z ∈ rayDiffLocus Ω u) (hz_int : z ∈ interior Ω) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < rayUpperLen Ω u z) :
    rayLowerLen Ω u (z + η • ∇ u z) = rayLowerLen Ω u z + η := by
  simpa [rayLowerLen_eq_rayUpperLen_neg, TauCeti.gradient_neg, smul_neg, sub_neg_eq_add] using
    rayUpperLen_sub_step_of_lipschitzOnWith hΩ_comp hΩ_conv hu.neg
      (by simpa [rayDiffLocus_neg] using hz) hz_int hη₀
      (by simpa [rayLowerLen_eq_rayUpperLen_neg] using hη)

/-- Forward step preservation of the differentiability locus for a globally `1`-Lipschitz
potential on a compact convex set `Ω`. -/
theorem mem_rayDiffLocus_add_step {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzWith 1 u) {z : E} (hz : z ∈ rayDiffLocus Ω u) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < rayUpperLen Ω u z) :
    z + η • ∇ u z ∈ rayDiffLocus Ω u := by
  simpa [rayDiffLocus_neg, TauCeti.gradient_neg, smul_neg, sub_neg_eq_add] using
    mem_rayDiffLocus_sub_step hΩ_comp hΩ_conv hu.neg (by simpa [rayDiffLocus_neg] using hz)
      hη₀ (by simpa [rayLowerLen_eq_rayUpperLen_neg] using hη)

/-- Forward step invariance of the gradient for a globally `1`-Lipschitz potential on a compact
convex set `Ω`. -/
theorem gradient_add_step {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzWith 1 u) {z : E} (hz : z ∈ rayDiffLocus Ω u) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < rayUpperLen Ω u z) :
    ∇ u (z + η • ∇ u z) = ∇ u z := by
  simpa [TauCeti.gradient_neg, smul_neg, sub_neg_eq_add] using
    gradient_sub_step hΩ_comp hΩ_conv hu.neg (by simpa [rayDiffLocus_neg] using hz)
      hη₀ (by simpa [rayLowerLen_eq_rayUpperLen_neg] using hη)

/-- Forward step identity for `rayUpperLen` for a globally `1`-Lipschitz potential on a compact
convex set `Ω`. -/
theorem rayUpperLen_add_step {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzWith 1 u) {z : E} (hz : z ∈ rayDiffLocus Ω u) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < rayUpperLen Ω u z) :
    rayUpperLen Ω u (z + η • ∇ u z) = rayUpperLen Ω u z - η := by
  simpa [rayLowerLen_eq_rayUpperLen_neg, TauCeti.gradient_neg, smul_neg, sub_neg_eq_add] using
    rayLowerLen_sub_step hΩ_comp hΩ_conv hu.neg (by simpa [rayDiffLocus_neg] using hz)
      hη₀ (by simpa [rayLowerLen_eq_rayUpperLen_neg] using hη)

/-- Forward step identity for `rayLowerLen` for a globally `1`-Lipschitz potential on a compact
convex set `Ω`. -/
theorem rayLowerLen_add_step {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : LipschitzWith 1 u) {z : E} (hz : z ∈ rayDiffLocus Ω u) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < rayUpperLen Ω u z) :
    rayLowerLen Ω u (z + η • ∇ u z) = rayLowerLen Ω u z + η := by
  simpa [rayLowerLen_eq_rayUpperLen_neg, TauCeti.gradient_neg, smul_neg, sub_neg_eq_add] using
    rayUpperLen_sub_step hΩ_comp hΩ_conv hu.neg (by simpa [rayDiffLocus_neg] using hz)
      hη₀ (by simpa [rayLowerLen_eq_rayUpperLen_neg] using hη)

end StepAndLipschitzGradient

/-! ### 3. Upper semicontinuity and Borel measurability -/

section UpperSemicontinuousMeas

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma measurableSet_ge_of_upperSemicontinuousOn {f : E → ℝ} {s : Set E}
    (hs : MeasurableSet s) (hf : UpperSemicontinuousOn f s) (c : ℝ) :
    MeasurableSet {x ∈ s | c ≤ f x} := by
  obtain ⟨v, hv_closed, hv_eq⟩ := upperSemicontinuousOn_iff_preimage_Ici.1 hf c
  have hset : {x ∈ s | c ≤ f x} = s ∩ v := by
    simpa only [inter_def, mem_preimage, mem_Ici] using hv_eq
  exact hset ▸ hs.inter hv_closed.measurableSet

private lemma measurableSet_gt_of_upperSemicontinuousOn {f : E → ℝ} {s : Set E}
    (hs : MeasurableSet s) (hf : UpperSemicontinuousOn f s) (c : ℝ) :
    MeasurableSet {x ∈ s | c < f x} := by
  have hset : {x ∈ s | c < f x} = ⋃ n : ℕ, {x ∈ s | c + 1 / ((n : ℝ) + 1) ≤ f x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨hx, hcx⟩ => ?_, fun ⟨n, hx, hle⟩ =>
      ⟨hx, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hcx)
    exact ⟨n, hx, by linarith⟩
  exact hset ▸ MeasurableSet.iUnion fun n => measurableSet_ge_of_upperSemicontinuousOn hs hf _

private lemma measurableSet_eq_of_upperSemicontinuousOn {f : E → ℝ} {s : Set E}
    (hs : MeasurableSet s) (hf : UpperSemicontinuousOn f s) (c : ℝ) :
    MeasurableSet {x ∈ s | f x = c} := by
  have hset : {x ∈ s | f x = c} = {x ∈ s | c ≤ f x} \ {x ∈ s | c < f x} := by
    ext x
    simp only [Set.mem_sdiff, mem_ofPred_eq]
    refine ⟨fun ⟨hx, hfx⟩ => ⟨⟨hx, hfx.ge⟩, fun h => lt_irrefl _ (hfx ▸ h.2)⟩,
      fun ⟨⟨hx, hle⟩, hngt⟩ => ⟨hx, le_antisymm ?_ hle⟩⟩
    by_contra! hlt
    exact hngt ⟨hx, hlt⟩
  exact hset ▸ (measurableSet_ge_of_upperSemicontinuousOn hs hf c).diff
    (measurableSet_gt_of_upperSemicontinuousOn hs hf c)

end UpperSemicontinuousMeas

section UpperSemicontinuityAndMeasurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma upperSemicontinuousOn_rayUpperLen_aux {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω)
    (hnorm : ∀ x ∈ rayDiffLocus Ω u, ‖∇ u x‖ ≤ 1) :
    UpperSemicontinuousOn (rayUpperLen Ω u) (rayDiffLocus Ω u) := by
  rw [upperSemicontinuousOn_iff_frequently]
  intro x hx c hfreq
  rcases le_or_gt c 0 with hc | hc_pos
  · exact hc.trans (rayUpperLen_nonneg Ω u x)
  · have hex : ∀ n : ℕ, ∃ y : E, y ∈ rayDiffLocus Ω u ∧
        dist y x < 1 / ((n : ℝ) + 1) ∧ c ≤ rayUpperLen Ω u y := fun n => by
      have hev : ∀ᶠ y in 𝓝[rayDiffLocus Ω u] x,
          y ∈ rayDiffLocus Ω u ∧ dist y x < 1 / ((n : ℝ) + 1) :=
        eventually_nhdsWithin_iff.2 (Filter.mem_of_superset
          (Metric.ball_mem_nhds x (by positivity)) fun y hy hmem => ⟨hmem, hy⟩)
      obtain ⟨y, hy_ge, hy_mem, hy_ball⟩ := (hfreq.and_eventually hev).exists
      exact ⟨y, hy_mem, hy_ball, hy_ge⟩
    choose xseq hxseq_mem hxseq_dist hxseq_ge using hex
    have hxseq_tendsto : Tendsto xseq atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => (hxseq_dist n).trans (lt_of_le_of_lt ?_ hN)⟩
      gcongr
    have hgrad_sphere : ∀ n : ℕ, ∇ u (xseq n) ∈ sphere (0 : E) 1 := fun n => by
      rw [mem_sphere_zero_iff_norm]
      exact norm_gradient_eq_one_of_rayUpperLen_pos hΩ_conv hu (hxseq_mem n)
        (lt_of_lt_of_le hc_pos (hxseq_ge n))
    obtain ⟨v, hv_sphere, φ, hφ_mono, hv_lim⟩ :=
      (isCompact_sphere (0 : E) 1).tendsto_subseq hgrad_sphere
    have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv_sphere
    let pseq : ℕ → E := fun k => xseq (φ k) + c • ∇ u (xseq (φ k))
    have hp_mem : ∀ k : ℕ, pseq k ∈ Ω := fun k =>
      ((le_rayUpperLen_iff hΩ_comp hΩ_conv hu (hxseq_mem (φ k)) hc_pos.le).1
        (hxseq_ge (φ k))).1
    have hp_diff : ∀ k : ℕ, u (pseq k) - u (xseq (φ k)) = c := fun k =>
      ((le_rayUpperLen_iff hΩ_comp hΩ_conv hu (hxseq_mem (φ k)) hc_pos.le).1
        (hxseq_ge (φ k))).2
    have hx_sub_lim : Tendsto (fun k => xseq (φ k)) atTop (𝓝 x) :=
      hxseq_tendsto.comp hφ_mono.tendsto_atTop
    have hp_lim : Tendsto pseq atTop (𝓝 (x + c • v)) :=
      hx_sub_lim.add (tendsto_const_nhds.smul hv_lim)
    have hlim_mem : x + c • v ∈ Ω := hΩ_comp.isClosed.mem_of_tendsto hp_lim (.of_forall hp_mem)
    have hu_p_lim : Tendsto (fun k => u (pseq k)) atTop (𝓝 (u (x + c • v))) :=
      (hu.continuousOn (x + c • v) hlim_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim (.of_forall hp_mem))
    have hu_x_lim : Tendsto (fun k => u (xseq (φ k))) atTop (𝓝 (u x)) :=
      (hu.continuousOn x hx.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_sub_lim
          (.of_forall fun k => (hxseq_mem (φ k)).1))
    have hlim_diff : u (x + c • v) - u x = c :=
      tendsto_nhds_unique (hu_p_lim.sub hu_x_lim) (by simpa only [hp_diff] using tendsto_const_nhds)
    have hdist_eq : dist (x + c • v) x = c := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
        Real.norm_of_nonneg hc_pos.le]
    have hne : x + c • v ≠ x := fun h => by rw [h, dist_self] at hdist_eq; linarith
    have hgrad_x : ∇ u x = v := by
      have hunit := eq_unitVec_of_hasGradientAt_of_norm_le_one hu hΩ_conv hlim_mem hx.1 hne
        (hlim_diff.trans hdist_eq.symm) (right_mem_Icc.2 zero_le_one) (hnorm x hx)
        (by simpa using hx.2.hasGradientAt)
      rw [show (x + c • v) - x = c • v by module, norm_smul, hv_norm, mul_one,
        Real.norm_of_nonneg hc_pos.le, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at hunit
      exact hunit
    exact le_rayUpperLen_of_mem hΩ_comp.isBounded hc_pos.le (hgrad_x ▸ hlim_mem)
      (hgrad_x ▸ hlim_diff)

/-- Upper semicontinuity of `rayUpperLen Ω u` on `rayDiffLocus Ω u` for a potential `1`-Lipschitz
on a compact convex set `Ω` with nonempty interior. -/
theorem upperSemicontinuousOn_rayUpperLen_of_lipschitzOnWith {Ω : Set E}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) :
    UpperSemicontinuousOn (rayUpperLen Ω u) (rayDiffLocus Ω u) := by
  refine upperSemicontinuousOn_rayUpperLen_aux hΩ_comp hΩ_conv hu fun x hx => ?_
  have hg : HasGradientWithinAt u (∇ u x) Ω x := by
    rw [hasGradientWithinAt_iff_hasFDerivWithinAt, toDual_gradient]
    exact hx.2.hasFDerivAt.hasFDerivWithinAt
  simpa only [NNReal.coe_one] using
    norm_le_of_hasGradientWithinAt_lipschitzOnWith hΩ_conv hint hu hx.1 hg

/-- Upper semicontinuity of `rayUpperLen Ω u` on `rayDiffLocus Ω u` for a globally `1`-Lipschitz
potential on a compact convex set `Ω`. -/
theorem upperSemicontinuousOn_rayUpperLen {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) :
    UpperSemicontinuousOn (rayUpperLen Ω u) (rayDiffLocus Ω u) := by
  refine upperSemicontinuousOn_rayUpperLen_aux hΩ_comp hΩ_conv
    ((lipschitzOnWith_univ.2 hu).mono (subset_univ Ω)) fun x _ => ?_
  simpa using norm_gradient_apply_le_of_lipschitzWith hu x

/-- Upper semicontinuity of `rayLowerLen Ω u` on `rayDiffLocus Ω u` for a potential `1`-Lipschitz
on a compact convex set `Ω` with nonempty interior. -/
theorem upperSemicontinuousOn_rayLowerLen_of_lipschitzOnWith {Ω : Set E}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) :
    UpperSemicontinuousOn (rayLowerLen Ω u) (rayDiffLocus Ω u) := by
  simpa only [rayDiffLocus_neg, funext (rayLowerLen_eq_rayUpperLen_neg Ω u)] using
    upperSemicontinuousOn_rayUpperLen_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu.neg

/-- Upper semicontinuity of `rayLowerLen Ω u` on `rayDiffLocus Ω u` for a globally `1`-Lipschitz
potential on a compact convex set `Ω`. -/
theorem upperSemicontinuousOn_rayLowerLen {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) :
    UpperSemicontinuousOn (rayLowerLen Ω u) (rayDiffLocus Ω u) := by
  simpa only [rayDiffLocus_neg, funext (rayLowerLen_eq_rayUpperLen_neg Ω u)] using
    upperSemicontinuousOn_rayUpperLen hΩ_comp hΩ_conv hu.neg

section Measurability

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Borel measurability of superlevel sets of `rayUpperLen Ω u` on `rayDiffLocus Ω u` for a
potential `1`-Lipschitz on a compact convex set `Ω` with nonempty interior. -/
theorem measurableSet_rayUpperLen_ge_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | c ≤ rayUpperLen Ω u x} :=
  measurableSet_ge_of_upperSemicontinuousOn
    (measurableSet_rayDiffLocus hΩ_comp.isClosed.measurableSet u)
    (upperSemicontinuousOn_rayUpperLen_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu) c

/-- Borel measurability of superlevel sets of `rayUpperLen Ω u` on `rayDiffLocus Ω u` for a
globally `1`-Lipschitz potential on a compact convex set `Ω`. -/
theorem measurableSet_rayUpperLen_ge {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | c ≤ rayUpperLen Ω u x} :=
  measurableSet_ge_of_upperSemicontinuousOn
    (measurableSet_rayDiffLocus hΩ_comp.isClosed.measurableSet u)
    (upperSemicontinuousOn_rayUpperLen hΩ_comp hΩ_conv hu) c

/-- Borel measurability of strict superlevel sets of `rayUpperLen Ω u` on `rayDiffLocus Ω u` for
a potential `1`-Lipschitz on a compact convex set `Ω` with nonempty interior. -/
theorem measurableSet_rayUpperLen_gt_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | c < rayUpperLen Ω u x} :=
  measurableSet_gt_of_upperSemicontinuousOn
    (measurableSet_rayDiffLocus hΩ_comp.isClosed.measurableSet u)
    (upperSemicontinuousOn_rayUpperLen_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu) c

/-- Borel measurability of strict superlevel sets of `rayUpperLen Ω u` on `rayDiffLocus Ω u` for
a globally `1`-Lipschitz potential on a compact convex set `Ω`. -/
theorem measurableSet_rayUpperLen_gt {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | c < rayUpperLen Ω u x} :=
  measurableSet_gt_of_upperSemicontinuousOn
    (measurableSet_rayDiffLocus hΩ_comp.isClosed.measurableSet u)
    (upperSemicontinuousOn_rayUpperLen hΩ_comp hΩ_conv hu) c

/-- Borel measurability of level sets of `rayUpperLen Ω u` on `rayDiffLocus Ω u` for a potential
`1`-Lipschitz on a compact convex set `Ω` with nonempty interior. -/
theorem measurableSet_rayUpperLen_eq_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = c} :=
  measurableSet_eq_of_upperSemicontinuousOn
    (measurableSet_rayDiffLocus hΩ_comp.isClosed.measurableSet u)
    (upperSemicontinuousOn_rayUpperLen_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu) c

/-- Borel measurability of level sets of `rayUpperLen Ω u` on `rayDiffLocus Ω u` for a globally
`1`-Lipschitz potential on a compact convex set `Ω`. -/
theorem measurableSet_rayUpperLen_eq {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = c} :=
  measurableSet_eq_of_upperSemicontinuousOn
    (measurableSet_rayDiffLocus hΩ_comp.isClosed.measurableSet u)
    (upperSemicontinuousOn_rayUpperLen hΩ_comp hΩ_conv hu) c

/-- Borel measurability of the zero-upper-length locus `{x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x
= 0}` for a potential `1`-Lipschitz on a compact convex set `Ω` with nonempty interior. -/
theorem measurableSet_rayUpperLen_eq_zero_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = 0} :=
  measurableSet_rayUpperLen_eq_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu 0

/-- Borel measurability of the zero-upper-length locus `{x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x
= 0}` for a globally `1`-Lipschitz potential on a compact convex set `Ω`. -/
theorem measurableSet_rayUpperLen_eq_zero {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = 0} :=
  measurableSet_rayUpperLen_eq hΩ_comp hΩ_conv hu 0

/-- Borel measurability of superlevel sets of `rayLowerLen Ω u` on `rayDiffLocus Ω u` for a
potential `1`-Lipschitz on a compact convex set `Ω` with nonempty interior. -/
theorem measurableSet_rayLowerLen_ge_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | c ≤ rayLowerLen Ω u x} := by
  simpa only [rayDiffLocus_neg, rayLowerLen_eq_rayUpperLen_neg] using
    measurableSet_rayUpperLen_ge_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu.neg c

/-- Borel measurability of superlevel sets of `rayLowerLen Ω u` on `rayDiffLocus Ω u` for a
globally `1`-Lipschitz potential on a compact convex set `Ω`. -/
theorem measurableSet_rayLowerLen_ge {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | c ≤ rayLowerLen Ω u x} := by
  simpa only [rayDiffLocus_neg, rayLowerLen_eq_rayUpperLen_neg] using
    measurableSet_rayUpperLen_ge hΩ_comp hΩ_conv hu.neg c

/-- Borel measurability of strict superlevel sets of `rayLowerLen Ω u` on `rayDiffLocus Ω u` for
a potential `1`-Lipschitz on a compact convex set `Ω` with nonempty interior. -/
theorem measurableSet_rayLowerLen_gt_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | c < rayLowerLen Ω u x} := by
  simpa only [rayDiffLocus_neg, rayLowerLen_eq_rayUpperLen_neg] using
    measurableSet_rayUpperLen_gt_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu.neg c

/-- Borel measurability of strict superlevel sets of `rayLowerLen Ω u` on `rayDiffLocus Ω u` for
a globally `1`-Lipschitz potential on a compact convex set `Ω`. -/
theorem measurableSet_rayLowerLen_gt {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | c < rayLowerLen Ω u x} := by
  simpa only [rayDiffLocus_neg, rayLowerLen_eq_rayUpperLen_neg] using
    measurableSet_rayUpperLen_gt hΩ_comp hΩ_conv hu.neg c

/-- Borel measurability of level sets of `rayLowerLen Ω u` on `rayDiffLocus Ω u` for a potential
`1`-Lipschitz on a compact convex set `Ω` with nonempty interior. -/
theorem measurableSet_rayLowerLen_eq_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | rayLowerLen Ω u x = c} := by
  simpa only [rayDiffLocus_neg, rayLowerLen_eq_rayUpperLen_neg] using
    measurableSet_rayUpperLen_eq_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu.neg c

/-- Borel measurability of level sets of `rayLowerLen Ω u` on `rayDiffLocus Ω u` for a globally
`1`-Lipschitz potential on a compact convex set `Ω`. -/
theorem measurableSet_rayLowerLen_eq {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) (c : ℝ) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | rayLowerLen Ω u x = c} := by
  simpa only [rayDiffLocus_neg, rayLowerLen_eq_rayUpperLen_neg] using
    measurableSet_rayUpperLen_eq hΩ_comp hΩ_conv hu.neg c

/-- Borel measurability of the zero-lower-length locus `{x ∈ rayDiffLocus Ω u | rayLowerLen Ω u x
= 0}` for a potential `1`-Lipschitz on a compact convex set `Ω` with nonempty interior. -/
theorem measurableSet_rayLowerLen_eq_zero_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {u : E → ℝ}
    (hu : LipschitzOnWith 1 u Ω) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | rayLowerLen Ω u x = 0} :=
  measurableSet_rayLowerLen_eq_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu 0

/-- Borel measurability of the zero-lower-length locus `{x ∈ rayDiffLocus Ω u | rayLowerLen Ω u x
= 0}` for a globally `1`-Lipschitz potential on a compact convex set `Ω`. -/
theorem measurableSet_rayLowerLen_eq_zero {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) :
    MeasurableSet {x ∈ rayDiffLocus Ω u | rayLowerLen Ω u x = 0} :=
  measurableSet_rayLowerLen_eq hΩ_comp hΩ_conv hu 0

end Measurability

end UpperSemicontinuityAndMeasurability

/-! ### 4. Nullity of transport ray endpoints -/

section NullityOfEndpoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **Nullity of upper transport ray endpoints**: for a potential `u` that is `1`-Lipschitz on
a compact convex set `Ω`, the set of differentiability points in `Ω` with `rayUpperLen Ω u x = 0`
and `0 < rayLowerLen Ω u x` has additive Haar measure zero. -/
theorem volume_rayUpperEndpoints_eq_zero_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) :
    volume {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = 0 ∧ 0 < rayLowerLen Ω u x} = 0 := by
  by_cases hint : (interior Ω).Nonempty
  · let S : ℝ → Set E := fun r =>
      {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = 0 ∧ r < rayLowerLen Ω u x}
    have hcov : {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = 0 ∧ 0 < rayLowerLen Ω u x} ⊆
        ⋃ k : ℕ, S (1 / ((k : ℝ) + 1)) := by
      rintro x ⟨hx, hx0, hxpos⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hxpos
      exact mem_iUnion.2 ⟨k, hx, hx0, hk⟩
    refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
    set r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by positivity
    have hsub_int : S r ⊆ (S r ∩ interior Ω) ∪ frontier Ω := fun x hx => by
      classical
      exact if hxint : x ∈ interior Ω then Or.inl ⟨hx, hxint⟩
        else Or.inr ⟨subset_closure hx.1.1, hxint⟩
    refine measure_mono_null hsub_int (measure_union_null ?_ (hΩ_conv.addHaar_frontier volume))
    let T : ℝ → Set E := fun t =>
      {y ∈ rayDiffLocus Ω u | rayUpperLen Ω u y = t ∧ r / 2 < rayLowerLen Ω u y}
    have hT_meas : ∀ t : ℝ, MeasurableSet (T t) := fun t => by
      have hTeq : T t = {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = t} ∩
          {x ∈ rayDiffLocus Ω u | r / 2 < rayLowerLen Ω u x} := by
        ext y
        simp only [T, Set.mem_inter_iff, mem_ofPred_eq]
        tauto
      rw [hTeq]
      exact (measurableSet_rayUpperLen_eq_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu t).inter
        (measurableSet_rayLowerLen_gt_of_lipschitzOnWith hΩ_comp hΩ_conv hint hu (r / 2))
    have hT_disj : Pairwise fun t₁ t₂ => Disjoint (T t₁) (T t₂) := fun t₁ t₂ hne =>
      disjoint_left.2 fun y ⟨_, ht₁, _⟩ ⟨_, ht₂, _⟩ => hne (ht₁.symm.trans ht₂)
    have hT_fin : volume (⋃ t : ℝ, T t) ≠ ∞ :=
      ((measure_mono (iUnion_subset fun _ (_ : E) (hy : _ ∈ T _) => hy.1.1)).trans_lt
        hΩ_comp.measure_lt_top).ne
    have hT_count : Set.Countable {t : ℝ | 0 < volume (T t)} :=
      Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top volume hT_meas hT_disj hT_fin
    have hIoo_uncount : ¬ (Ioo (0 : ℝ) (r / 2)).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (half_pos hr), not_le]
      exact Cardinal.aleph0_lt_continuum
    have hex_t : ∃ t ∈ Ioo (0 : ℝ) (r / 2), volume (T t) = 0 := by
      by_contra hnone
      push Not at hnone
      exact hIoo_uncount (hT_count.mono fun t ht => pos_iff_ne_zero.2 (hnone t ht))
    obtain ⟨t, ht_Ioo, ht_null⟩ := hex_t
    let Φ : E → E := fun y => y + t • ∇ u y
    have hT_stratum : T t ⊆ rayInteriorStratum Ω u (t / 2) := fun y ⟨hy, hy_up, hy_low⟩ =>
      ⟨hy, lt_min (by linarith [ht_Ioo.1, ht_Ioo.2]) (by linarith [ht_Ioo.1, hy_up])⟩
    have hgrad_lip : LipschitzOnWith ⟨4 / (t / 2), div_nonneg (by norm_num)
        (half_pos ht_Ioo.1).le⟩ (∇ u) (T t) :=
      (lipschitzOnWith_gradient_rayInteriorStratum_of_lipschitzOnWith hΩ_comp hΩ_conv hu
        (half_pos ht_Ioo.1)).mono hT_stratum
    have hΦ_lip : LipschitzOnWith ⟨1 + 8, by positivity⟩ Φ (T t) := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
      have hdg := hgrad_lip.dist_le_mul y₁ hy₁ y₂ hy₂
      rw [dist_eq_norm, dist_eq_norm] at hdg
      change ‖∇ u y₁ - ∇ u y₂‖ ≤ 4 / (t / 2) * ‖y₁ - y₂‖ at hdg
      rw [dist_eq_norm, dist_eq_norm]
      change ‖Φ y₁ - Φ y₂‖ ≤ (1 + 8 : ℝ) * ‖y₁ - y₂‖
      have hsub : Φ y₁ - Φ y₂ = (y₁ - y₂) + t • (∇ u y₁ - ∇ u y₂) := by dsimp [Φ]; module
      calc ‖Φ y₁ - Φ y₂‖ = ‖(y₁ - y₂) + t • (∇ u y₁ - ∇ u y₂)‖ := by rw [hsub]
        _ ≤ ‖y₁ - y₂‖ + ‖t • (∇ u y₁ - ∇ u y₂)‖ := norm_add_le _ _
        _ = ‖y₁ - y₂‖ + t * ‖∇ u y₁ - ∇ u y₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht_Ioo.1.le]
        _ ≤ ‖y₁ - y₂‖ + t * (4 / (t / 2) * ‖y₁ - y₂‖) := by gcongr; exact ht_Ioo.1.le
        _ = (1 + 8 : ℝ) * ‖y₁ - y₂‖ := by have ht0 := ht_Ioo.1.ne'; field_simp; ring
    have hΦ_null : volume (Φ '' T t) = 0 :=
      hΦ_lip.addHaar_image_eq_zero volume volume le_rfl ht_null
    refine measure_mono_null (fun x ⟨⟨hx_diff, hx_up, hx_low⟩, hx_int⟩ => ?_) hΦ_null
    have hxt_lt : t < rayLowerLen Ω u x := lt_trans (lt_trans ht_Ioo.2 (half_lt_self hr)) hx_low
    let y : E := x - t • ∇ u x
    have hy_diff := mem_rayDiffLocus_sub_step_of_lipschitzOnWith hΩ_comp hΩ_conv hu hx_diff hx_int
      ht_Ioo.1.le hxt_lt
    have hy_grad := gradient_sub_step_of_lipschitzOnWith hΩ_comp hΩ_conv hu hx_diff hx_int
      ht_Ioo.1.le hxt_lt
    have hy_up : rayUpperLen Ω u y = t := by
      rw [rayUpperLen_sub_step_of_lipschitzOnWith hΩ_comp hΩ_conv hu hx_diff hx_int
        ht_Ioo.1.le hxt_lt, hx_up, zero_add]
    have hy_low : r / 2 < rayLowerLen Ω u y := by
      rw [rayLowerLen_sub_step_of_lipschitzOnWith hΩ_comp hΩ_conv hu hx_diff hx_int
        ht_Ioo.1.le hxt_lt]
      linarith [ht_Ioo.2, hx_low]
    refine ⟨y, ⟨hy_diff, hy_up, hy_low⟩, ?_⟩
    dsimp [Φ, y]
    rw [hy_grad]
    module
  · have hemp : interior Ω = ∅ := Set.not_nonempty_iff_eq_empty.1 hint
    have hsub : {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = 0 ∧ 0 < rayLowerLen Ω u x} ⊆
        frontier Ω := fun x ⟨hx, _, _⟩ => ⟨subset_closure hx.1, hemp ▸ notMem_empty x⟩
    exact measure_mono_null hsub (hΩ_conv.addHaar_frontier volume)

/-- Global `LipschitzWith 1 u` specialization of
`MeasureTheory.volume_rayUpperEndpoints_eq_zero_of_lipschitzOnWith`. -/
theorem volume_rayUpperEndpoints_eq_zero {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) :
    volume {x ∈ rayDiffLocus Ω u | rayUpperLen Ω u x = 0 ∧ 0 < rayLowerLen Ω u x} = 0 :=
  volume_rayUpperEndpoints_eq_zero_of_lipschitzOnWith hΩ_comp hΩ_conv
    ((lipschitzOnWith_univ.2 hu).mono (subset_univ Ω))

/-- **Nullity of lower transport ray endpoints**: for a potential `u` that is `1`-Lipschitz on
a compact convex set `Ω`, the set of differentiability points in `Ω` with `rayLowerLen Ω u x = 0`
and `0 < rayUpperLen Ω u x` has additive Haar measure zero. -/
theorem volume_rayLowerEndpoints_eq_zero_of_lipschitzOnWith {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzOnWith 1 u Ω) :
    volume {x ∈ rayDiffLocus Ω u | rayLowerLen Ω u x = 0 ∧ 0 < rayUpperLen Ω u x} = 0 := by
  simpa only [rayDiffLocus_neg, rayLowerLen_eq_rayUpperLen_neg, neg_neg] using
    volume_rayUpperEndpoints_eq_zero_of_lipschitzOnWith hΩ_comp hΩ_conv hu.neg

/-- Global `LipschitzWith 1 u` specialization of
`MeasureTheory.volume_rayLowerEndpoints_eq_zero_of_lipschitzOnWith`. -/
theorem volume_rayLowerEndpoints_eq_zero {Ω : Set E} (hΩ_comp : IsCompact Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : LipschitzWith 1 u) :
    volume {x ∈ rayDiffLocus Ω u | rayLowerLen Ω u x = 0 ∧ 0 < rayUpperLen Ω u x} = 0 :=
  volume_rayLowerEndpoints_eq_zero_of_lipschitzOnWith hΩ_comp hΩ_conv
    ((lipschitzOnWith_univ.2 hu).mono (subset_univ Ω))

end NullityOfEndpoints

/-! ### 5. Positive and negative witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: for `u x = -x` on `[0, 2]`, the midpoint `1` has unit forward and
backward ray lengths, while the upper ray endpoint `0` has `rayUpperLen = 0` and
`rayLowerLen = 2`. -/
theorem rayLen_neg_id_interval_witness :
    rayUpperLen (Icc (0 : ℝ) 2) (fun x : ℝ ↦ -x) 1 = 1 ∧
      rayLowerLen (Icc (0 : ℝ) 2) (fun x : ℝ ↦ -x) 1 = 1 ∧
      rayUpperLen (Icc (0 : ℝ) 2) (fun x : ℝ ↦ -x) 0 = 0 ∧
      rayLowerLen (Icc (0 : ℝ) 2) (fun x : ℝ ↦ -x) 0 = 2 := by
  have hgrad : ∀ x : ℝ, ∇ (fun y : ℝ ↦ -y) x = -1 := fun x =>
    ((hasDerivAt_id x).neg.hasGradientAt').gradient
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rayUpperLen_def]
    have hset : {t : ℝ | 0 ≤ t ∧ (1 : ℝ) + t • ∇ (fun y : ℝ ↦ -y) 1 ∈ Icc (0 : ℝ) 2 ∧
        -(1 + t • ∇ (fun y : ℝ ↦ -y) 1) - (-1) = t} = Icc (0 : ℝ) 1 := by
      ext t
      simp only [hgrad, smul_eq_mul, mul_neg, mul_one, mem_ofPred_eq, mem_Icc]
      exact ⟨fun ⟨ht0, ⟨_, h2⟩, _⟩ => ⟨ht0, by linarith⟩,
        fun ⟨ht0, ht1⟩ => ⟨ht0, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [hset, csSup_Icc zero_le_one]
  · rw [rayLowerLen_def]
    have hset : {t : ℝ | 0 ≤ t ∧ (1 : ℝ) - t • ∇ (fun y : ℝ ↦ -y) 1 ∈ Icc (0 : ℝ) 2 ∧
        -(1 - t • ∇ (fun y : ℝ ↦ -y) 1) - (-1) = -t} = Icc (0 : ℝ) 1 := by
      ext t
      simp only [hgrad, smul_eq_mul, mul_neg, mul_one, mem_ofPred_eq, mem_Icc]
      exact ⟨fun ⟨ht0, ⟨_, h2⟩, _⟩ => ⟨ht0, by linarith⟩,
        fun ⟨ht0, ht1⟩ => ⟨ht0, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [hset, csSup_Icc zero_le_one]
  · rw [rayUpperLen_def]
    have hset : {t : ℝ | 0 ≤ t ∧ (0 : ℝ) + t • ∇ (fun y : ℝ ↦ -y) 0 ∈ Icc (0 : ℝ) 2 ∧
        -(0 + t • ∇ (fun y : ℝ ↦ -y) 0) - (-0) = t} = {0} := by
      ext t
      simp only [hgrad, smul_eq_mul, mul_neg, mul_one, mem_ofPred_eq, mem_Icc,
        mem_singleton_iff]
      exact ⟨fun ⟨ht0, ⟨h1, _⟩, _⟩ => by linarith, fun h => by subst h; norm_num⟩
    rw [hset, csSup_singleton]
  · rw [rayLowerLen_def]
    have hset : {t : ℝ | 0 ≤ t ∧ (0 : ℝ) - t • ∇ (fun y : ℝ ↦ -y) 0 ∈ Icc (0 : ℝ) 2 ∧
        -(0 - t • ∇ (fun y : ℝ ↦ -y) 0) - (-0) = -t} = Icc (0 : ℝ) 2 := by
      ext t
      simp only [hgrad, smul_eq_mul, mul_neg, mul_one, mem_ofPred_eq, mem_Icc]
      exact ⟨fun ⟨ht0, ⟨_, h2⟩, _⟩ => ⟨ht0, by linarith⟩,
        fun ⟨ht0, ht2⟩ => ⟨ht0, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [hset, csSup_Icc (by norm_num)]

/-- Sharpness witness for `0 < rayLowerLen` in endpoint nullity: for the zero potential on
`[0, 1] ⊆ ℝ`, every point of `[0, 1]` has `rayUpperLen = 0`, so the set
`{x ∈ rayDiffLocus (Icc 0 1) 0 | rayUpperLen (Icc 0 1) 0 x = 0}` has measure `1 ≠ 0`. -/
theorem volume_rayUpperEndpoints_zero_potential_witness :
    volume {x ∈ rayDiffLocus (Icc (0 : ℝ) 1) 0 | rayUpperLen (Icc (0 : ℝ) 1) 0 x = 0} = 1 := by
  have hset : {x ∈ rayDiffLocus (Icc (0 : ℝ) 1) 0 | rayUpperLen (Icc (0 : ℝ) 1) 0 x = 0} =
      Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_rayDiffLocus_iff]
    refine ⟨fun h => h.1.1, fun hx => ⟨⟨hx, differentiableAt_const 0⟩, ?_⟩⟩
    rw [rayUpperLen_def]
    have h0 : {t : ℝ | 0 ≤ t ∧ x + t • ∇ (0 : ℝ → ℝ) x ∈ Icc (0 : ℝ) 1 ∧
        (0 : ℝ → ℝ) (x + t • ∇ (0 : ℝ → ℝ) x) - (0 : ℝ → ℝ) x = t} = {0} := by
      ext t
      simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, mem_singleton_iff]
      exact ⟨fun ⟨_, _, ht⟩ => ht.symm, fun h => by subst h; simpa using hx⟩
    rw [h0, csSup_singleton]
  rw [hset, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Sharpness witness for boundedness in `rayUpperLen_bddAbove`: on `Ω = univ` with `u = id`,
the defining set of `rayUpperLen univ id 0` is `[0, ∞)` and is not bounded above. -/
theorem not_bddAbove_rayUpperLen_univ_id_witness :
    ¬ BddAbove {t : ℝ | 0 ≤ t ∧ (0 : ℝ) + t • ∇ (id : ℝ → ℝ) 0 ∈ univ ∧
      id ((0 : ℝ) + t • ∇ (id : ℝ → ℝ) 0) - id 0 = t} := by
  have hgrad : ∇ (id : ℝ → ℝ) 0 = 1 := ((hasDerivAt_id (0 : ℝ)).hasGradientAt').gradient
  have hset : {t : ℝ | 0 ≤ t ∧ (0 : ℝ) + t • ∇ (id : ℝ → ℝ) 0 ∈ univ ∧
      id ((0 : ℝ) + t • ∇ (id : ℝ → ℝ) 0) - id 0 = t} = Ici (0 : ℝ) := by
    ext t
    simp [hgrad]
  rw [hset]
  exact not_bddAbove_Ici 0

end Witnesses

end MeasureTheory
