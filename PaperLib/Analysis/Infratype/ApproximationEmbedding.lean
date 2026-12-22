module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic

import Mathlib.Topology.ContinuousMap.Polynomial
import TauCeti.Analysis.Convex.PartitionOfUnity
import TauCeti.Analysis.Normed.Module.ApproximationProperty.SequenceSpace

/-!
# Metric Approximation Property of `C(K, 𝕜)` and Banach–Alaoglu Isometric Embedding

For every compact topological space `K` (without assuming Hausdorff separation) and scalar field
`𝕜` satisfying `RCLike 𝕜`, the Banach space `C(K, 𝕜)` of continuous scalar-valued functions with
the supremum norm satisfies the metric approximation property (and hence the bounded and plain
approximation properties). Combining this with the Banach–Alaoglu compactness of the weak-star
closed dual unit ball and the Hahn–Banach norming functional theorem embeds every normed `𝕜`-vector
space `E` linearly and isometrically into a Banach space `C(WeakDual.closedUnitBall 𝕜 E, 𝕜)`
enjoying the metric approximation property.

1. **Partition-of-unity contractive finite-rank operators (`ContinuousMap.partitionOfUnityCLM`)**:
   given `s : Finset K` and `ρ : PartitionOfUnity s K`, the interpolation operator
   `f ↦ ∑ k : s, f (k : K) • (x ↦ (ρ k x : 𝕜))` is a continuous `𝕜`-linear contraction on
   `C(K, 𝕜)` whose range is finite-dimensional of `𝕜`-dimension at most `s.card`.
2. **Metric approximation property of `C(K, 𝕜)`
   (`TauCeti.hasMetricApproximationProperty_continuousMap`)**: covering a norm-compact set
   `A ⊆ C(K, 𝕜)` by finitely many `ε / 3`-balls and approximating the centers uniformly via a
   continuous tent partition of unity yields uniform approximation on `A` by a contractive
   finite-rank operator.
3. **Weak-star dual closed unit ball and Banach–Alaoglu isometric embedding
   (`WeakDual.closedUnitBall`, `WeakDual.evalClosedUnitBallₗᵢ`,
   `TauCeti.exists_linearIsometry_hasMetricApproximationProperty`)**: compactness of
   `WeakDual.closedUnitBall 𝕜 E` and the `𝕜`-linear isometric point-evaluation embedding
   `E →ₗᵢ[𝕜] C(WeakDual.closedUnitBall 𝕜 E, 𝕜)`.
4. **Infinite-dimensional witnesses**: infinite-dimensionality and metric/plain approximation
   properties of `C(unitInterval, ℝ)` and `lp (fun _ : ℕ ↦ ℝ) 1`.

## Main declarations

* `ContinuousMap.partitionOfUnityCLM`: contractive finite-rank interpolation operator on `C(K, 𝕜)`
  associated to `s : Finset K` and `ρ : PartitionOfUnity s K`.
* `ContinuousMap.norm_partitionOfUnityCLM_le_one`,
  `ContinuousMap.hasFiniteRange_partitionOfUnityCLM`,
  `ContinuousMap.finrank_range_partitionOfUnityCLM_le`: operator-norm bound `≤ 1` and finite-rank
  bounds for `ContinuousMap.partitionOfUnityCLM`.
* `TauCeti.hasMetricApproximationProperty_continuousMap`,
  `TauCeti.hasBoundedApproximationProperty_continuousMap`,
  `TauCeti.hasApproximationProperty_continuousMap`: metric, bounded, and plain approximation
  properties of `C(K, 𝕜)`.
* `WeakDual.closedUnitBall`, `WeakDual.isCompact_closedUnitBall`,
  `WeakDual.instCompactSpaceClosedUnitBall`: weak-star closed unit ball of `WeakDual 𝕜 E` and its
  Banach–Alaoglu compactness.
* `WeakDual.evalClosedUnitBallₗᵢ`: canonical `𝕜`-linear isometric embedding
  `E →ₗᵢ[𝕜] C(WeakDual.closedUnitBall 𝕜 E, 𝕜)`.
* `TauCeti.hasMetricApproximationProperty_continuousMap_closedUnitBall`,
  `TauCeti.hasApproximationProperty_continuousMap_closedUnitBall`,
  `TauCeti.exists_linearIsometry_hasMetricApproximationProperty`: universal linear isometric
  embedding of any normed `𝕜`-vector space into a complete normed space with the metric
  approximation property.
* `TauCeti.not_finiteDimensional_continuousMap_unitInterval_real`,
  `TauCeti.hasMetricApproximationProperty_continuousMap_unitInterval_real`,
  `TauCeti.hasApproximationProperty_continuousMap_unitInterval_real`,
  `TauCeti.not_finiteDimensional_lp_one_real`,
  `TauCeti.hasMetricApproximationProperty_lp_one_real`,
  `TauCeti.hasApproximationProperty_lp_one_real`,
  `TauCeti.hasMetricApproximationProperty_continuousMap_closedUnitBall_lp_one_real`:
  infinite-dimensional witnesses on `C(unitInterval, ℝ)` and `lp (fun _ : ℕ ↦ ℝ) 1`.

## References

* Vladimir Kadets, Artur Kulykov, Olha Shevchenko, *Connection between the Riemann integrability
  of a multi-valued function and of its convex hull*, arXiv:2105.10681 (2021) (source licensed
  under CC BY 4.0).
-/

public section

universe u v

open Metric Set
open scoped NNReal ENNReal

namespace ContinuousMap

section PartitionOfUnityCLM

variable {K 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜]

/-- Continuous `𝕜`-linear finite-rank contractive interpolation operator on `C(K, 𝕜)` associated
to a finite subset `s : Finset K` and a continuous partition of unity `ρ : PartitionOfUnity s K`,
sending `f` to `∑ k : s, f (k : K) • (x ↦ (ρ k x : 𝕜))`. -/
noncomputable def partitionOfUnityCLM (s : Finset K) (ρ : PartitionOfUnity s K) :
    C(K, 𝕜) →L[𝕜] C(K, 𝕜) :=
  ∑ k : s, (ContinuousMap.evalCLM (R := 𝕜) (k : K)).smulRight
    (⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩ : C(K, 𝕜))

/-- Definitional expansion of `ContinuousMap.partitionOfUnityCLM` as a finite sum of rank-one
point-evaluation operators weighted by `ρ`. -/
theorem partitionOfUnityCLM_def (s : Finset K) (ρ : PartitionOfUnity s K) :
    (partitionOfUnityCLM s ρ : C(K, 𝕜) →L[𝕜] C(K, 𝕜)) =
      ∑ k : s, (ContinuousMap.evalCLM (R := 𝕜) (k : K)).smulRight
        (⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩ : C(K, 𝕜)) := by
  rfl

/-- Applying `ContinuousMap.partitionOfUnityCLM s ρ` to `f : C(K, 𝕜)` produces the finite linear
combination `∑ k : s, f (k : K) • (x ↦ (ρ k x : 𝕜))`. -/
@[simp, grind =]
theorem partitionOfUnityCLM_apply (s : Finset K) (ρ : PartitionOfUnity s K) (f : C(K, 𝕜)) :
    partitionOfUnityCLM s ρ f =
      ∑ k : s, f (k : K) • (⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩ : C(K, 𝕜)) := by
  simp [partitionOfUnityCLM_def]

/-- Pointwise evaluation of `ContinuousMap.partitionOfUnityCLM s ρ f` at `x : K`. -/
theorem partitionOfUnityCLM_apply_apply (s : Finset K) (ρ : PartitionOfUnity s K)
    (f : C(K, 𝕜)) (x : K) :
    partitionOfUnityCLM s ρ f x = ∑ k : s, f (k : K) * (ρ k x : 𝕜) := by
  simp

/-- Every partition-of-unity interpolation operator `ContinuousMap.partitionOfUnityCLM s ρ` on
`C(K, 𝕜)` is a contraction (`‖partitionOfUnityCLM s ρ‖ ≤ 1`). -/
theorem norm_partitionOfUnityCLM_le_one (s : Finset K) (ρ : PartitionOfUnity s K) :
    ‖(partitionOfUnityCLM s ρ : C(K, 𝕜) →L[𝕜] C(K, 𝕜))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun f hf ↦ by
    rw [partitionOfUnityCLM_apply]
    exact ρ.norm_sum_smul_le_one fun k ↦ (f.norm_coe_le_norm k).trans hf.le

private lemma range_partitionOfUnityCLM_le_span (s : Finset K) (ρ : PartitionOfUnity s K) :
    LinearMap.range (partitionOfUnityCLM s ρ : C(K, 𝕜) →L[𝕜] C(K, 𝕜)).toLinearMap ≤
      Submodule.span 𝕜
        (Set.range fun k : s ↦ (⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩ : C(K, 𝕜))) := by
  rintro _ ⟨f, rfl⟩
  change partitionOfUnityCLM s ρ f ∈ _
  rw [partitionOfUnityCLM_apply]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Every partition-of-unity interpolation operator `ContinuousMap.partitionOfUnityCLM s ρ` on
`C(K, 𝕜)` has finite-dimensional range. -/
theorem hasFiniteRange_partitionOfUnityCLM (s : Finset K) (ρ : PartitionOfUnity s K) :
    (partitionOfUnityCLM s ρ : C(K, 𝕜) →L[𝕜] C(K, 𝕜)).toLinearMap.HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range]
  let v : s → C(K, 𝕜) := fun k ↦ ⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩
  have hfg : (Submodule.span 𝕜 (Set.range v)).FG := Submodule.fg_span (Set.finite_range v)
  have : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range v)) := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite 𝕜
      (LinearMap.range (partitionOfUnityCLM s ρ : C(K, 𝕜) →L[𝕜] C(K, 𝕜)).toLinearMap) :=
    FiniteDimensional.of_injective
      (Submodule.inclusion (range_partitionOfUnityCLM_le_span s ρ))
      (Submodule.inclusion_injective _)
  exact Submodule.FG.of_finite

/-- The `𝕜`-dimension of the range of `ContinuousMap.partitionOfUnityCLM s ρ` is at most
`s.card`. -/
theorem finrank_range_partitionOfUnityCLM_le (s : Finset K) (ρ : PartitionOfUnity s K) :
    Module.finrank 𝕜
      (LinearMap.range (partitionOfUnityCLM s ρ : C(K, 𝕜) →L[𝕜] C(K, 𝕜)).toLinearMap) ≤
      s.card := by
  let v : s → C(K, 𝕜) := fun k ↦ ⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩
  have hfg : (Submodule.span 𝕜 (Set.range v)).FG := Submodule.fg_span (Set.finite_range v)
  have : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range v)) := Module.Finite.iff_fg.mpr hfg
  calc Module.finrank 𝕜
        (LinearMap.range (partitionOfUnityCLM s ρ : C(K, 𝕜) →L[𝕜] C(K, 𝕜)).toLinearMap)
      ≤ Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) :=
        Submodule.finrank_mono (range_partitionOfUnityCLM_le_span s ρ)
    _ ≤ Fintype.card s := finrank_range_le_card v
    _ = s.card := Fintype.card_coe s

end PartitionOfUnityCLM

end ContinuousMap

namespace TauCeti

section ContinuousMapAP

variable (𝕜 K : Type*) [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K]

/-- For every compact topological space `K` and scalar field `𝕜` with `RCLike 𝕜`, the Banach space
`C(K, 𝕜)` of continuous `𝕜`-valued functions satisfies the metric approximation property. -/
theorem hasMetricApproximationProperty_continuousMap :
    HasMetricApproximationProperty 𝕜 C(K, 𝕜) := by
  rw [hasMetricApproximationProperty_iff, hasBoundedApproximationPropertyWith_iff]
  intro A hA ε hε
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun f : A ↦ ball (f : C(K, 𝕜)) (ε / 3))
    (fun _ ↦ isOpen_ball) (fun g hg ↦ mem_iUnion.mpr ⟨⟨g, hg⟩, mem_ball_self hη⟩)
  let F : t → C(K, 𝕜) := fun i ↦ (i : A).val
  obtain ⟨s, ρ, hρ⟩ := ContinuousMap.exists_partitionOfUnity_norm_sum_smul_sub_le F hη
  let P : C(K, 𝕜) →L[𝕜] C(K, 𝕜) := ContinuousMap.partitionOfUnityCLM s ρ
  have hP_norm : ‖P‖ ≤ 1 := ContinuousMap.norm_partitionOfUnityCLM_le_one s ρ
  refine ⟨P, ContinuousMap.hasFiniteRange_partitionOfUnityCLM s ρ, NNReal.coe_one ▸ hP_norm,
    fun g hg ↦ ?_⟩
  obtain ⟨i, hi, hgi⟩ := mem_iUnion₂.mp (ht hg)
  have hgi' : ‖g - F ⟨i, hi⟩‖ < ε / 3 := by simpa [F, dist_eq_norm] using hgi
  have hPi : ‖P (F ⟨i, hi⟩) - F ⟨i, hi⟩‖ ≤ ε / 3 := by
    simpa only [P, ContinuousMap.partitionOfUnityCLM_apply] using hρ ⟨i, hi⟩
  calc ‖P g - g‖
      = ‖P (g - F ⟨i, hi⟩) + (P (F ⟨i, hi⟩) - F ⟨i, hi⟩) + (F ⟨i, hi⟩ - g)‖ := by
        congr 1; rw [map_sub]; abel
    _ ≤ ‖P (g - F ⟨i, hi⟩)‖ + ‖P (F ⟨i, hi⟩) - F ⟨i, hi⟩‖ + ‖F ⟨i, hi⟩ - g‖ := norm_add₃_le
    _ ≤ ‖P‖ * ‖g - F ⟨i, hi⟩‖ + (ε / 3) + ‖g - F ⟨i, hi⟩‖ := by
        gcongr
        · exact P.le_opNorm (g - F ⟨i, hi⟩)
        · exact (norm_sub_rev _ _).le
    _ ≤ 1 * ‖g - F ⟨i, hi⟩‖ + (ε / 3) + ‖g - F ⟨i, hi⟩‖ := by gcongr
    _ < 1 * (ε / 3) + (ε / 3) + (ε / 3) := by linarith
    _ = ε := by ring

/-- For every compact topological space `K` and scalar field `𝕜` with `RCLike 𝕜`, the Banach space
`C(K, 𝕜)` satisfies the bounded approximation property. -/
theorem hasBoundedApproximationProperty_continuousMap :
    HasBoundedApproximationProperty 𝕜 C(K, 𝕜) :=
  (hasMetricApproximationProperty_continuousMap 𝕜 K).hasBoundedApproximationProperty

/-- For every compact topological space `K` and scalar field `𝕜` with `RCLike 𝕜`, the Banach space
`C(K, 𝕜)` satisfies Grothendieck's approximation property. -/
theorem hasApproximationProperty_continuousMap :
    HasApproximationProperty 𝕜 C(K, 𝕜) :=
  (hasBoundedApproximationProperty_continuousMap 𝕜 K).hasApproximationProperty

end ContinuousMapAP

end TauCeti

namespace WeakDual

section ClosedUnitBall

variable (𝕜 E : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The closed unit ball `{φ : WeakDual 𝕜 E | ‖WeakDual.toStrongDual φ‖ ≤ 1}` of the continuous
dual of `E`, equipped with the subspace topology inherited from the weak-star topology on
`WeakDual 𝕜 E`. -/
noncomputable def closedUnitBall : Set (WeakDual 𝕜 E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1

/-- Definitional characterization of `WeakDual.closedUnitBall` as the preimage of the dual-norm
closed unit ball under `WeakDual.toStrongDual`. -/
theorem closedUnitBall_def :
    closedUnitBall 𝕜 E = WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := by
  rfl

variable {𝕜 E} in
/-- A functional `φ : WeakDual 𝕜 E` belongs to `WeakDual.closedUnitBall 𝕜 E` if and only if its
operator norm is at most `1`. -/
@[simp, grind =]
theorem mem_closedUnitBall_iff {φ : WeakDual 𝕜 E} :
    φ ∈ closedUnitBall 𝕜 E ↔ ‖WeakDual.toStrongDual φ‖ ≤ 1 := by
  simp [closedUnitBall_def]

/-- The zero functional belongs to `WeakDual.closedUnitBall 𝕜 E`. -/
theorem zero_mem_closedUnitBall : (0 : WeakDual 𝕜 E) ∈ closedUnitBall 𝕜 E := by
  simp

/-- The weak-star closed dual unit ball `WeakDual.closedUnitBall 𝕜 E` is nonempty. -/
theorem nonempty_closedUnitBall : (closedUnitBall 𝕜 E).Nonempty :=
  ⟨0, zero_mem_closedUnitBall 𝕜 E⟩

/-- The weak-star closed dual unit ball `WeakDual.closedUnitBall 𝕜 E` is closed in
`WeakDual 𝕜 E`. -/
theorem isClosed_closedUnitBall : IsClosed (closedUnitBall 𝕜 E) :=
  isClosed_closedBall 0 1

/-- **Banach–Alaoglu compactness of the dual unit ball**: for `RCLike 𝕜`, the closed dual unit ball
`WeakDual.closedUnitBall 𝕜 E` is compact in `WeakDual 𝕜 E`. -/
theorem isCompact_closedUnitBall : IsCompact (closedUnitBall 𝕜 E) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact isCompact_closedBall 0 1

/-- Compact-space instance on the weak-star closed dual unit ball `WeakDual.closedUnitBall 𝕜 E`. -/
instance instCompactSpaceClosedUnitBall : CompactSpace (closedUnitBall 𝕜 E) :=
  isCompact_iff_compactSpace.mp (isCompact_closedUnitBall 𝕜 E)

end ClosedUnitBall

section EvalClosedUnitBall

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Canonical `𝕜`-linear isometric point-evaluation embedding of a normed `𝕜`-vector space `E` into
the Banach space `C(WeakDual.closedUnitBall 𝕜 E, 𝕜)` of weak-star continuous functions on the
closed dual unit ball, sending `x : E` to `φ ↦ (φ : WeakDual 𝕜 E) x`. -/
noncomputable def evalClosedUnitBallₗᵢ : E →ₗᵢ[𝕜] C(closedUnitBall 𝕜 E, 𝕜) where
  toFun x := ⟨fun φ ↦ (φ : WeakDual 𝕜 E) x,
    WeakDual.continuous_eval continuous_subtypeVal x⟩
  map_add' x y := by ext φ; exact map_add (φ : WeakDual 𝕜 E) x y
  map_smul' c x := by ext φ; exact map_smul (φ : WeakDual 𝕜 E) c x
  norm_map' x := by
    let F : C(closedUnitBall 𝕜 E, 𝕜) :=
      ⟨fun φ ↦ (φ : WeakDual 𝕜 E) x, WeakDual.continuous_eval continuous_subtypeVal x⟩
    change ‖F‖ = ‖x‖
    apply le_antisymm
    · refine (ContinuousMap.norm_le F (norm_nonneg x)).mpr fun φ ↦ ?_
      have hφ : ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E)‖ ≤ 1 :=
        mem_closedUnitBall_iff.mp φ.property
      calc ‖F φ‖ = ‖(WeakDual.toStrongDual (φ : WeakDual 𝕜 E)) x‖ := rfl
        _ ≤ ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E)‖ * ‖x‖ :=
            (WeakDual.toStrongDual (φ : WeakDual 𝕜 E)).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg x)
        _ = ‖x‖ := one_mul ‖x‖
    · by_cases hx : x = 0
      · simp [hx]
      · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
        let φ₀ : closedUnitBall 𝕜 E := ⟨StrongDual.toWeakDual g, by simp [hg_norm.le]⟩
        calc ‖x‖ = ‖(‖x‖ : 𝕜)‖ := by simp
          _ = ‖g x‖ := by rw [hgx]
          _ = ‖F φ₀‖ := rfl
          _ ≤ ‖F‖ := F.norm_coe_le_norm φ₀

/-- Definitional description of `WeakDual.evalClosedUnitBallₗᵢ 𝕜 E x` as a bundled continuous map
on `WeakDual.closedUnitBall 𝕜 E`. -/
theorem evalClosedUnitBallₗᵢ_def (x : E) :
    evalClosedUnitBallₗᵢ 𝕜 E x =
      ⟨fun φ ↦ (φ : WeakDual 𝕜 E) x,
        WeakDual.continuous_eval continuous_subtypeVal x⟩ := by
  rfl

variable {𝕜 E} in
/-- Evaluating `WeakDual.evalClosedUnitBallₗᵢ 𝕜 E x` at `φ : WeakDual.closedUnitBall 𝕜 E` returns
`(φ : WeakDual 𝕜 E) x`. -/
@[simp, grind =]
theorem evalClosedUnitBallₗᵢ_apply (x : E) (φ : closedUnitBall 𝕜 E) :
    evalClosedUnitBallₗᵢ 𝕜 E x φ = (φ : WeakDual 𝕜 E) x := by
  rfl

end EvalClosedUnitBall

end WeakDual

namespace TauCeti

section BanachAlaogluEmbedding

/-- For any seminormed `𝕜`-vector space `E` over `RCLike 𝕜`, the Banach space
`C(WeakDual.closedUnitBall 𝕜 E, 𝕜)` of weak-star continuous functions on the closed dual unit ball
satisfies the metric approximation property. -/
theorem hasMetricApproximationProperty_continuousMap_closedUnitBall (𝕜 E : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasMetricApproximationProperty 𝕜 C(WeakDual.closedUnitBall 𝕜 E, 𝕜) :=
  hasMetricApproximationProperty_continuousMap 𝕜 (WeakDual.closedUnitBall 𝕜 E)

/-- For any seminormed `𝕜`-vector space `E` over `RCLike 𝕜`, the Banach space
`C(WeakDual.closedUnitBall 𝕜 E, 𝕜)` satisfies Grothendieck's approximation property. -/
theorem hasApproximationProperty_continuousMap_closedUnitBall (𝕜 E : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasApproximationProperty 𝕜 C(WeakDual.closedUnitBall 𝕜 E, 𝕜) :=
  hasApproximationProperty_continuousMap 𝕜 (WeakDual.closedUnitBall 𝕜 E)

/-- **Banach–Alaoglu isometric embedding into a metric-AP Banach space**: every normed `𝕜`-vector
space `E` (`RCLike 𝕜`) embeds `𝕜`-linearly and isometrically into a Banach space `Z` in
`Type (max u v)` that satisfies both the metric approximation property and the approximation
property. -/
theorem exists_linearIsometry_hasMetricApproximationProperty (𝕜 : Type u) (E : Type v)
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ∃ (Z : Type (max u v)) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z)
      (_ : CompleteSpace Z),
      HasMetricApproximationProperty 𝕜 Z ∧ HasApproximationProperty 𝕜 Z ∧
        Nonempty (E →ₗᵢ[𝕜] Z) :=
  ⟨C(WeakDual.closedUnitBall 𝕜 E, 𝕜), inferInstance, inferInstance,
    (ContinuousMap.isometryEquivBoundedOfCompact (WeakDual.closedUnitBall 𝕜 E) 𝕜).completeSpace,
    hasMetricApproximationProperty_continuousMap_closedUnitBall 𝕜 E,
    hasApproximationProperty_continuousMap_closedUnitBall 𝕜 E,
    ⟨WeakDual.evalClosedUnitBallₗᵢ 𝕜 E⟩⟩

end BanachAlaogluEmbedding

section Witnesses

/-- The real Banach space `C(unitInterval, ℝ)` of continuous functions on `[0, 1]` is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_continuousMap_unitInterval_real :
    ¬ FiniteDimensional ℝ C(unitInterval, ℝ) := by
  intro hfin
  have hinj : Function.Injective
      (Polynomial.toContinuousMapOnAlgHom (R := ℝ) unitInterval).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).mono fun x hx ↦ ?_
    have hx0 := DFunLike.congr_fun hp ⟨x, hx⟩
    simpa [Polynomial.IsRoot] using hx0
  have : FiniteDimensional ℝ (Polynomial ℝ) :=
    FiniteDimensional.of_injective _ hinj
  have hli : LinearIndependent ℝ (fun k : ℕ ↦ Polynomial.monomial k (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    simpa [Polynomial.coeff_monomial, Finsupp.single_apply, hi] using
      congr_arg (fun p ↦ p.coeff i) hc
  have hcard := hli.lt_aleph0_of_finiteDimensional
  simp at hcard

/-- The real Banach space `C(unitInterval, ℝ)` satisfies the metric approximation property. -/
theorem hasMetricApproximationProperty_continuousMap_unitInterval_real :
    HasMetricApproximationProperty ℝ C(unitInterval, ℝ) :=
  hasMetricApproximationProperty_continuousMap ℝ unitInterval

/-- The real Banach space `C(unitInterval, ℝ)` satisfies Grothendieck's approximation property. -/
theorem hasApproximationProperty_continuousMap_unitInterval_real :
    HasApproximationProperty ℝ C(unitInterval, ℝ) :=
  hasApproximationProperty_continuousMap ℝ unitInterval

/-- The real Banach sequence space `lp (fun _ : ℕ ↦ ℝ) 1` (`ℓ¹(ℕ, ℝ)`) is infinite-dimensional
over `ℝ`. -/
theorem not_finiteDimensional_lp_one_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro hfin
  have hcard :=
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 1)).lt_aleph0_of_finiteDimensional
  simp at hcard

/-- The real Banach sequence space `lp (fun _ : ℕ ↦ ℝ) 1` (`ℓ¹(ℕ, ℝ)`) satisfies the metric
approximation property. -/
theorem hasMetricApproximationProperty_lp_one_real :
    HasMetricApproximationProperty ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  hasMetricApproximationProperty_lp ENNReal.one_ne_top

/-- The real Banach sequence space `lp (fun _ : ℕ ↦ ℝ) 1` (`ℓ¹(ℕ, ℝ)`) satisfies Grothendieck's
approximation property. -/
theorem hasApproximationProperty_lp_one_real :
    HasApproximationProperty ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  hasMetricApproximationProperty_lp_one_real.hasBoundedApproximationProperty
    |>.hasApproximationProperty

/-- The Banach–Alaoglu target space `C(WeakDual.closedUnitBall ℝ (lp (fun _ : ℕ ↦ ℝ) 1), ℝ)`
for `ℓ¹(ℕ, ℝ)` satisfies the metric approximation property. -/
theorem hasMetricApproximationProperty_continuousMap_closedUnitBall_lp_one_real :
    HasMetricApproximationProperty ℝ
      C(WeakDual.closedUnitBall ℝ (lp (fun _ : ℕ ↦ ℝ) 1), ℝ) :=
  hasMetricApproximationProperty_continuousMap_closedUnitBall ℝ (lp (fun _ : ℕ ↦ ℝ) 1)

end Witnesses

end TauCeti
