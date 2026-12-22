/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
public import TauCeti.Analysis.Normed.Operator.Nuclear
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Module.ApproximationProperty.CompactOperator
import TauCeti.Analysis.Normed.Module.ApproximationProperty.TensorProduct
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Metric approximation property of inner product spaces and Hilbert duals

Every inner product space `H` over `ℝ` or `ℂ` (not necessarily complete) has the metric
approximation property. Given a norm-compact subset `K ⊆ H` and `ε > 0`, a finite `(ε / 2)`-net
`t ⊆ K` spans a finite-dimensional, hence complete, subspace `S = span 𝕜 t` of `H`. The orthogonal
projection `S.starProjection : H →L[𝕜] H` is a finite-rank contraction whose distance to the
identity on `K` is strictly less than `ε`.

For a complete Hilbert space `H`, the strong dual `StrongDual 𝕜 H` also has the metric
approximation property: pulling a compact set `K ⊆ StrongDual 𝕜 H` back along the
Fréchet–Riesz isometry `(InnerProductSpace.toDual 𝕜 H).symm`, the precomposition
`ContinuousLinearMap.precomp 𝕜 S.starProjection` is a finite-rank contraction on `StrongDual 𝕜 H`
approximating the identity uniformly on `K`.

Combining these facts with Grothendieck's theory of the approximation property yields:

* every compact operator `T : F →L[𝕜] H` from a seminormed space into an inner product space is
  an operator-norm limit of a sequence of bounded finite-rank operators;
* for a complete Hilbert space `H`, the canonical nuclear map
  `CompletedProjectiveTensor.toContinuousLinearMap` is injective (equivalently has trivial kernel)
  both when the target is `H` and when the source is `H`.

## Main declarations

* `TauCeti.hasMetricApproximationProperty_of_innerProductSpace`: every inner product space over
  `ℝ` or `ℂ` has the metric approximation property.
* `TauCeti.hasBoundedApproximationProperty_of_innerProductSpace`: every inner product space over
  `ℝ` or `ℂ` has the bounded approximation property.
* `TauCeti.hasApproximationProperty_of_innerProductSpace`: every inner product space over `ℝ` or
  `ℂ` has the approximation property.
* `TauCeti.hasMetricApproximationProperty_strongDual_of_innerProductSpace`: the strong dual of a
  Hilbert space has the metric approximation property.
* `TauCeti.hasApproximationProperty_strongDual_of_innerProductSpace`: the strong dual of a Hilbert
  space has the approximation property.
* `TauCeti.IsCompactOperator.mem_closure_setOf_hasFiniteRange_of_innerProductSpace`: every compact
  operator into an inner product space lies in the operator-norm closure of bounded finite-rank
  operators.
* `TauCeti.IsCompactOperator.exists_seq_hasFiniteRange_tendsto_of_innerProductSpace`: every compact
  operator into an inner product space is the operator-norm limit of a sequence of bounded
  finite-rank operators.
* `TauCeti.CompletedProjectiveTensor.injective_toContinuousLinearMap_of_innerProductSpace`: the
  canonical nuclear map `E* ⊗̂π H → (E →L[𝕜] H)` is injective for a Hilbert space `H`.
* `TauCeti.CompletedProjectiveTensor.injective_toContinuousLinearMap_of_innerProductSpace_left`:
  the canonical nuclear map `H* ⊗̂π F → (H →L[𝕜] F)` is injective for a Hilbert space `H` and a
  Banach space `F`.
* `TauCeti.CompletedProjectiveTensor.ker_toContinuousLinearMap_eq_bot_of_innerProductSpace`: the
  kernel of `E* ⊗̂π H → (E →L[𝕜] H)` is trivial for a Hilbert space `H`.
* `TauCeti.CompletedProjectiveTensor.ker_toContinuousLinearMap_eq_bot_of_innerProductSpace_left`:
  the kernel of `H* ⊗̂π F → (H →L[𝕜] F)` is trivial for a Hilbert space `H` and a Banach space `F`.

## References

* A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math.
  Soc. **16** (1955).
* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002, Chapter 4.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Section 3.4.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace TauCeti

section InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every inner product space over `ℝ` or `ℂ` (not necessarily complete) has the metric
approximation property: on any norm-compact set, the orthogonal projection onto the span of a
finite net is a finite-rank contraction approximating the identity uniformly. -/
theorem hasMetricApproximationProperty_of_innerProductSpace :
    HasMetricApproximationProperty 𝕜 H := by
  rw [hasMetricApproximationProperty_iff, hasBoundedApproximationPropertyWith_iff]
  intro K hK ε hε
  obtain ⟨t, _, ht, hKt⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (ε / 2) (half_pos hε)
  let S : Submodule 𝕜 H := Submodule.span 𝕜 t
  have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 ht
  have : CompleteSpace S := FiniteDimensional.completeSpace 𝕜 S
  let T : H →L[𝕜] H := S.starProjection
  have hT_fin : T.toLinearMap.HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range, S.range_starProjection]
    exact Submodule.fg_span ht
  have hT_norm : ‖T‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    simpa using S.starProjection_norm_le
  refine ⟨T, hT_fin, hT_norm, fun x hx ↦ ?_⟩
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (hKt hx)
  have hyS : y ∈ S := Submodule.subset_span hyt
  have hdist : ‖x - y‖ < ε / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hxy
  have hmin : ‖T x - x‖ ≤ ‖x - y‖ := by
    rw [norm_sub_rev, S.starProjection_minimal x]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨y, hyS⟩ : S)
  exact hmin.trans_lt (hdist.trans (half_lt_self hε))

/-- Every inner product space over `ℝ` or `ℂ` has the bounded approximation property. -/
theorem hasBoundedApproximationProperty_of_innerProductSpace :
    HasBoundedApproximationProperty 𝕜 H :=
  hasMetricApproximationProperty_of_innerProductSpace.hasBoundedApproximationProperty

/-- Every inner product space over `ℝ` or `ℂ` has the approximation property. -/
theorem hasApproximationProperty_of_innerProductSpace :
    HasApproximationProperty 𝕜 H :=
  hasBoundedApproximationProperty_of_innerProductSpace.hasApproximationProperty

end InnerProductSpace

section StrongDual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The strong dual of a Hilbert space over `ℝ` or `ℂ` has the metric approximation property. -/
theorem hasMetricApproximationProperty_strongDual_of_innerProductSpace :
    HasMetricApproximationProperty 𝕜 (StrongDual 𝕜 H) := by
  rw [hasMetricApproximationProperty_iff, hasBoundedApproximationPropertyWith_iff]
  intro K hK ε hε
  let e := (InnerProductSpace.toDual 𝕜 H).symm
  have hK' : IsCompact (e '' K) := hK.image e.continuous
  obtain ⟨t, _, ht, hKt⟩ :=
    Metric.finite_approx_of_totallyBounded hK'.totallyBounded (ε / 2) (half_pos hε)
  let S : Submodule 𝕜 H := Submodule.span 𝕜 t
  have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 ht
  have : CompleteSpace S := FiniteDimensional.completeSpace 𝕜 S
  let P : H →L[𝕜] H := S.starProjection
  let Q : StrongDual 𝕜 H →L[𝕜] StrongDual 𝕜 H := ContinuousLinearMap.precomp 𝕜 P
  have hQ_fin : Q.toLinearMap.HasFiniteRange := by
    have : FiniteDimensional 𝕜 (StrongDual 𝕜 S) := ContinuousLinearMap.finiteDimensional
    have hP : P = S.subtypeL ∘L S.orthogonalProjectionOnto := rfl
    have hQ : Q =
        (ContinuousLinearMap.precomp 𝕜 S.orthogonalProjectionOnto :
          StrongDual 𝕜 S →L[𝕜] StrongDual 𝕜 H) ∘L
        (ContinuousLinearMap.precomp 𝕜 S.subtypeL : StrongDual 𝕜 H →L[𝕜] StrongDual 𝕜 S) := by
      rw [show Q = ContinuousLinearMap.precomp 𝕜 (S.subtypeL ∘L S.orthogonalProjectionOnto) from
        congrArg (ContinuousLinearMap.precomp 𝕜) hP]
      exact ContinuousLinearMap.precomp_comp S.orthogonalProjectionOnto S.subtypeL
    rw [hQ, ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  have hQ_norm : ‖Q‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_one]
    exact (ContinuousLinearMap.norm_precomp_le P).trans S.starProjection_norm_le
  refine ⟨Q, hQ_fin, hQ_norm, fun g hg ↦ ?_⟩
  let y : H := e g
  have hyK' : y ∈ e '' K := ⟨g, hg, rfl⟩
  obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (hKt hyK')
  have hzS : z ∈ S := Submodule.subset_span hzt
  have hdist : ‖y - z‖ < ε / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hyz
  have hmin : ‖P y - y‖ ≤ ‖y - z‖ := by
    rw [norm_sub_rev, S.starProjection_minimal y]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨z, hzS⟩ : S)
  have hQg : Q g - g = InnerProductSpace.toDual 𝕜 H (P y - y) := by
    ext x
    have hgy : InnerProductSpace.toDual 𝕜 H y = g :=
      (InnerProductSpace.toDual 𝕜 H).apply_symm_apply g
    change g (P x) - g x = ⟪P y - y, x⟫_𝕜
    rw [← hgy, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      ← S.inner_starProjection_left_eq_right y x, inner_sub_left]
  rw [hQg, (InnerProductSpace.toDual 𝕜 H).norm_map]
  exact hmin.trans_lt (hdist.trans (half_lt_self hε))

/-- The strong dual of a Hilbert space over `ℝ` or `ℂ` has the approximation property. -/
theorem hasApproximationProperty_strongDual_of_innerProductSpace :
    HasApproximationProperty 𝕜 (StrongDual 𝕜 H) :=
  hasMetricApproximationProperty_strongDual_of_innerProductSpace
    |>.hasBoundedApproximationProperty.hasApproximationProperty

end StrongDual

section CompactOperator

variable {𝕜 F H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every compact operator from a seminormed space into an inner product space lies in the
operator-norm closure of bounded finite-rank operators. -/
theorem IsCompactOperator.mem_closure_setOf_hasFiniteRange_of_innerProductSpace
    {T : F →L[𝕜] H} (hT : IsCompactOperator T) :
    T ∈ closure {R : F →L[𝕜] H | R.toLinearMap.HasFiniteRange} :=
  hasApproximationProperty_of_innerProductSpace.mem_closure_setOf_hasFiniteRange hT

/-- Every compact operator from a seminormed space into an inner product space is the
operator-norm limit of a sequence of bounded finite-rank operators. -/
theorem IsCompactOperator.exists_seq_hasFiniteRange_tendsto_of_innerProductSpace
    {T : F →L[𝕜] H} (hT : IsCompactOperator T) :
    ∃ R : ℕ → F →L[𝕜] H,
      (∀ n, (R n).toLinearMap.HasFiniteRange) ∧ Tendsto R atTop (𝓝 T) :=
  mem_closure_iff_seq_limit.mp
    (IsCompactOperator.mem_closure_setOf_hasFiniteRange_of_innerProductSpace hT)

end CompactOperator

namespace CompletedProjectiveTensor

section TargetHilbert

variable {𝕜 E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For a normed space `E` and a Hilbert space `H`, the canonical nuclear operator map
`E* ⊗̂π H → (E →L[𝕜] H)` is injective. -/
theorem injective_toContinuousLinearMap_of_innerProductSpace :
    Function.Injective (toContinuousLinearMap 𝕜 E H) :=
  injective_toContinuousLinearMap_of_hasApproximationProperty
    hasApproximationProperty_of_innerProductSpace

/-- For a normed space `E` and a Hilbert space `H`, the canonical nuclear operator map
`E* ⊗̂π H → (E →L[𝕜] H)` has trivial kernel. -/
theorem ker_toContinuousLinearMap_eq_bot_of_innerProductSpace :
    (toContinuousLinearMap 𝕜 E H).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr injective_toContinuousLinearMap_of_innerProductSpace

end TargetHilbert

section SourceHilbert

variable {𝕜 H F : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- For a Hilbert space `H` and a Banach space `F`, the canonical nuclear operator map
`H* ⊗̂π F → (H →L[𝕜] F)` is injective. -/
theorem injective_toContinuousLinearMap_of_innerProductSpace_left :
    Function.Injective (toContinuousLinearMap 𝕜 H F) :=
  injective_toContinuousLinearMap_of_hasApproximationProperty_strongDual
    hasApproximationProperty_strongDual_of_innerProductSpace

/-- For a Hilbert space `H` and a Banach space `F`, the canonical nuclear operator map
`H* ⊗̂π F → (H →L[𝕜] F)` has trivial kernel. -/
theorem ker_toContinuousLinearMap_eq_bot_of_innerProductSpace_left :
    (toContinuousLinearMap 𝕜 H F).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr injective_toContinuousLinearMap_of_innerProductSpace_left

end SourceHilbert

end CompletedProjectiveTensor

end TauCeti
