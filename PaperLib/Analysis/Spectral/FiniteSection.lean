/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
public import TauCeti.Analysis.Normed.Ring.StableSequence

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Stability
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.Analysis.Normed.Operator.StableSequence

/-!
# Finite-Section Truncation, Orthogonal Corner Inversion, and Gram Stability

Operator-norm finite-section theory for compact operators, compact perturbations of the identity,
orthogonal corner supplements, coercive operators, and Gram matrices on real and complex Hilbert
spaces:

* **Strong projections and compact operators**: any uniformly norm-bounded net `(P i)` converging
  strongly to the identity satisfies `P i ∘L K → K` in operator norm for compact `K`, and when
  self-adjoint also `K ∘L P i → K` and `P i ∘L K ∘L P i → K`. In a countable Hilbert basis `b`,
  an operator `K` is compact if and only if its zero-extended finite sections
  `K.zeroExtendedFiniteSection b n` (equivalently `b.finiteProjection n ∘L K` or
  `K ∘L b.finiteProjection n`) converge to `K` in operator norm.
* **Orthogonal corner supplements**: for a linear isometry `J : K →ₗᵢ[𝕜] H` with projection
  `P = J.cornerEmbedding 1`, the corner supplement
  `J.cornerSupplement A := (1 - P) + J.cornerEmbedding A` is a unital `*`-homomorphism satisfying
  `IsUnit (J.cornerSupplement A) ↔ IsUnit A`, `Ring.inverse (J.cornerSupplement A) =
  J.cornerSupplement (Ring.inverse A)` for units `A`, exact Pythagorean evaluation
  `‖J.cornerSupplement A x‖ ^ 2 = ‖(1 - P) x‖ ^ 2 + ‖A (J† x)‖ ^ 2`, and sharp norm bounds
  `‖A‖ ≤ ‖J.cornerSupplement A‖ ≤ max 1 ‖A‖` (with equality when `P ≠ 1`).
* **Compact perturbations of the identity**: if `IsCompactOperator (T - 1)`, then the finite-section
  supplements `T.finiteSectionSupplement b n = (1 - P_n) + P_n ∘L T ∘L P_n` converge to `T` in
  operator norm, `IsUnit T ↔ IsStableSequence (T.finiteSection b)`, and for invertible `T` (or
  invertible `B` with `Ring.inverse B - 1` compact), the inverse supplements
  `(1 - P_n) + J_n (Ring.inverse (T.finiteSection b n)) J_n†` converge in operator norm to
  `Ring.inverse T` (respectively `B`).
* **Coercive operators and Gram matrices**: coercivity `c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜`
  (`0 < c`) passes unconditionally to every isometric compression `T.compression J`, yielding
  invertibility and `‖Ring.inverse (T.compression J)‖ ≤ c⁻¹`. Finite sections coincide via
  `Matrix.toEuclideanCLM` with `T.finiteSectionMatrix b n`, specializing to positive-definite
  Gram matrices `Matrix.gram 𝕜 (fun i ↦ S (b i))` when `T = S† ∘L S` with `S` bounded below,
  as well as positive-definite Gram matrices for general linearly independent and Riesz sequences.
* **Concrete `ℓ²(ℕ, ℝ)` examples**: a positive coercive harmonic compact-perturbation example
  and sharpness counterexamples for the compactness and invertibility hypotheses.

## Main declarations

* `ContinuousLinearMap.tendsto_comp_of_isCompactOperator`,
  `ContinuousLinearMap.tendsto_comp_right_of_isCompactOperator`,
  `ContinuousLinearMap.tendsto_comp_comp_of_isCompactOperator`,
  `Submodule.tendsto_starProjection_comp_starProjection_of_isCompactOperator`,
  `ContinuousLinearMap.tendsto_zeroExtendedFiniteSection_of_isCompactOperator`,
  `ContinuousLinearMap.isCompactOperator_iff_tendsto_zeroExtendedFiniteSection`.
* `LinearIsometry.cornerSupplement`, `LinearIsometry.cornerSupplement_mul`,
  `LinearIsometry.isUnit_cornerSupplement_iff`, `LinearIsometry.ringInverse_cornerSupplement`,
  `LinearIsometry.norm_cornerSupplement_sq_apply`, `LinearIsometry.norm_cornerSupplement_le`,
  `LinearIsometry.norm_cornerSupplement_eq_max`.
* `ContinuousLinearMap.finiteSectionSupplement`,
  `ContinuousLinearMap.tendsto_finiteSectionSupplement_of_isCompactOperator`,
  `ContinuousLinearMap.eventually_isUnit_finiteSection_of_isCompactOperator`,
  `ContinuousLinearMap.tendsto_ringInverse_finiteSectionSupplement_of_isCompactOperator`,
  `ContinuousLinearMap.isUnit_iff_isStableSequence_of_isCompactOperator`,
  `ContinuousLinearMap.tendsto_cornerEmbedding_ringInverse_finiteSection_of_isCompactOperator`.
* `ContinuousLinearMap.isUnit_and_norm_ringInverse_le_compression_of_coercive`,
  `ContinuousLinearMap.isStableSequence_finiteSection_of_coercive`,
  `ContinuousLinearMap.finiteSectionMatrix`,
  `ContinuousLinearMap.toEuclideanCLM_finiteSectionMatrix`,
  `ContinuousLinearMap.posDef_gram_of_forall_mul_norm_le`,
  `Matrix.norm_toEuclideanCLM_inv_gram_le_of_lowerRiesz`.
* `lp.stdRealBasis`, `lp.harmonicSeqLInfty`,
  `ContinuousLinearMap.harmonicCompactOp`,
  `ContinuousLinearMap.harmonicUnitCompactPert_witness`,
  `ContinuousLinearMap.twoMulOne_not_tendsto_finiteSectionSupplement_witness`,
  `ContinuousLinearMap.rankOnePert_not_isStableSequence_witness`.

## References

* Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional Bandlimited Functions via
  Frames*, arXiv:1009.2043 (2010) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Topology TauCeti
open scoped InnerProductSpace ComplexOrder ENNReal NNReal

/-! ### Part 1: Strong projections and operator-norm approximation of compact operators -/

namespace ContinuousLinearMap

section CompactProjection

variable {𝕜 E F H ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If a uniformly norm-bounded family of operators `P i` on `H` converges strongly to the
identity along a filter `l`, then `P i ∘L K` converges to `K` in operator norm for every compact
operator `K : E →L[𝕜] H`. -/
theorem tendsto_comp_of_isCompactOperator {l : Filter ι} {P : ι → H →L[𝕜] H} {C : ℝ}
    (hP : ∀ i, ‖P i‖ ≤ C) (hlim : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    {K : E →L[𝕜] H} (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ P i ∘L K) l (𝓝 K) := by
  have hbound : ∀ i, ‖(1 : H →L[𝕜] H) - P i‖ ≤ 1 + C := fun i ↦
    (norm_sub_le _ _).trans (add_le_add norm_id_le (hP i))
  have hnull : ∀ x, Tendsto (fun i ↦ ((1 : H →L[𝕜] H) - P i) x) l (𝓝 0) := fun x ↦ by
    have hsub := tendsto_const_nhds (x := x).sub (hlim x)
    simpa only [sub_apply, one_apply_eq_self, sub_self] using hsub
  have hdiff : Tendsto (fun i ↦ ((1 : H →L[𝕜] H) - P i) ∘L K) l (𝓝 0) :=
    tendsto_comp_zero_of_isCompactOperator hbound hnull K hK
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_zero_iff_norm_tendsto_zero.mp hdiff).congr fun i ↦ ?_
  rw [sub_comp, one_def, id_comp, norm_sub_rev]

variable [CompleteSpace H] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- If a uniformly norm-bounded family of self-adjoint operators `P i` on a Hilbert space `H`
converges strongly to the identity along `l`, then `K ∘L P i` converges to `K` in operator norm
for every compact operator `K : H →L[𝕜] F`. -/
theorem tendsto_comp_right_of_isCompactOperator {l : Filter ι} {P : ι → H →L[𝕜] H} {C : ℝ}
    (hP : ∀ i, ‖P i‖ ≤ C) (hPsa : ∀ i, IsSelfAdjoint (P i))
    (hlim : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    {K : H →L[𝕜] F} (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ K ∘L P i) l (𝓝 K) := by
  have hAdj : Tendsto (fun i ↦ P i ∘L K.adjoint) l (𝓝 K.adjoint) :=
    tendsto_comp_of_isCompactOperator hP hlim hK.adjoint
  rw [tendsto_iff_norm_sub_tendsto_zero] at hAdj ⊢
  refine hAdj.congr fun i ↦ ?_
  have hPadj : (P i).adjoint = P i := by simpa [star_eq_adjoint] using (hPsa i).star_eq
  calc
    ‖P i ∘L K.adjoint - K.adjoint‖ = ‖(P i ∘L K.adjoint - K.adjoint).adjoint‖ :=
      (LinearIsometryEquiv.norm_map _ _).symm
    _ = ‖K ∘L P i - K‖ := by simp [adjoint_comp, hPadj]

/-- If a uniformly norm-bounded family of self-adjoint operators `P i` on a Hilbert space `H`
converges strongly to the identity along `l`, then the two-sided compressions `P i ∘L K ∘L P i`
converge to `K` in operator norm for every compact operator `K : H →L[𝕜] H`. -/
theorem tendsto_comp_comp_of_isCompactOperator {l : Filter ι} {P : ι → H →L[𝕜] H} {C : ℝ}
    (hP : ∀ i, ‖P i‖ ≤ C) (hPsa : ∀ i, IsSelfAdjoint (P i))
    (hlim : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    {K : H →L[𝕜] H} (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ P i ∘L K ∘L P i) l (𝓝 K) := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [Filter.filter_eq_bot_of_isEmpty l]
  have hL : Tendsto (fun i ↦ P i ∘L K) l (𝓝 K) :=
    tendsto_comp_of_isCompactOperator hP hlim hK
  have hR : Tendsto (fun i ↦ K ∘L P i) l (𝓝 K) :=
    tendsto_comp_right_of_isCompactOperator hP hPsa hlim hK
  have hC : 0 ≤ C := (norm_nonneg _).trans (hP (Classical.arbitrary ι))
  rw [tendsto_iff_norm_sub_tendsto_zero] at hL hR ⊢
  have hbound : ∀ i, ‖P i ∘L K ∘L P i - K‖ ≤ C * ‖K ∘L P i - K‖ + ‖P i ∘L K - K‖ := fun i ↦ by
    have hsplit : P i ∘L K ∘L P i - K = P i ∘L (K ∘L P i - K) + (P i ∘L K - K) := by
      ext x; simp
    calc
      ‖P i ∘L K ∘L P i - K‖
          ≤ ‖P i ∘L (K ∘L P i - K)‖ + ‖P i ∘L K - K‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖P i‖ * ‖K ∘L P i - K‖ + ‖P i ∘L K - K‖ := by gcongr; exact opNorm_comp_le _ _
      _ ≤ C * ‖K ∘L P i - K‖ + ‖P i ∘L K - K‖ := by gcongr; exact hP i
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa using (hR.const_mul C).add hL

end CompactProjection

end ContinuousLinearMap

namespace Submodule

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Preorder ι]

/-- Along a monotone net of closed submodules whose union has dense span in `H`, the two-sided
orthogonal-projection compressions of a compact operator converge to it in operator norm. -/
theorem tendsto_starProjection_comp_starProjection_of_isCompactOperator
    (U : ι → Submodule 𝕜 H) [∀ i, (U i).HasOrthogonalProjection]
    (hU : Monotone U) (hdense : ⊤ ≤ (⨆ i, U i).topologicalClosure)
    {K : H →L[𝕜] H} (hK : IsCompactOperator K) :
    Tendsto (fun i ↦ (U i).starProjection ∘L K ∘L (U i).starProjection) atTop (𝓝 K) :=
  ContinuousLinearMap.tendsto_comp_comp_of_isCompactOperator
    (fun i ↦ (U i).starProjection_norm_le)
    (fun i ↦ isSelfAdjoint_starProjection (U i))
    (fun x ↦ starProjection_tendsto_self U hU x hdense)
    hK

end Submodule

namespace ContinuousLinearMap

section HilbertBasisCompact

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Left finite-coordinate projections of a compact operator converge to it in operator norm. -/
theorem tendsto_finiteProjection_comp_of_isCompactOperator (b : HilbertBasis ℕ 𝕜 H)
    {K : H →L[𝕜] H} (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ b.finiteProjection n ∘L K) atTop (𝓝 K) :=
  tendsto_comp_of_isCompactOperator b.norm_finiteProjection_le b.tendsto_finiteProjection hK

/-- Right finite-coordinate projections of a compact operator converge to it in operator norm. -/
theorem tendsto_comp_finiteProjection_of_isCompactOperator (b : HilbertBasis ℕ 𝕜 H)
    {K : H →L[𝕜] H} (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ K ∘L b.finiteProjection n) atTop (𝓝 K) :=
  tendsto_comp_right_of_isCompactOperator
    b.norm_finiteProjection_le
    (fun n ↦ by rw [IsSelfAdjoint, star_eq_adjoint, b.adjoint_finiteProjection])
    b.tendsto_finiteProjection
    hK

/-- The zero-extended finite sections of a compact operator converge to it in operator norm. -/
theorem tendsto_zeroExtendedFiniteSection_of_isCompactOperator (b : HilbertBasis ℕ 𝕜 H)
    {K : H →L[𝕜] H} (hK : IsCompactOperator K) :
    Tendsto (fun n ↦ K.zeroExtendedFiniteSection b n) atTop (𝓝 K) := by
  simp_rw [zeroExtendedFiniteSection_eq]
  exact tendsto_comp_comp_of_isCompactOperator
    b.norm_finiteProjection_le
    (fun n ↦ by rw [IsSelfAdjoint, star_eq_adjoint, b.adjoint_finiteProjection])
    b.tendsto_finiteProjection
    hK

private theorem hasFiniteRange_finiteProjection (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    ((b.finiteProjection n : H →L[𝕜] H) : H →ₗ[𝕜] H).HasFiniteRange := by
  have hcomp : ((b.finiteProjection n : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      ((b.finiteInclusion n).toContinuousLinearMap :
        EuclideanSpace 𝕜 (Fin (n + 1)) →ₗ[𝕜] H) ∘ₗ
        (b.coordinateCutoff n : H →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (n + 1))) := by
    rw [← b.finiteInclusion_comp_coordinateCutoff n]
    rfl
  rw [hcomp]
  exact (LinearMap.HasFiniteRange.of_finite_dom (V := EuclideanSpace 𝕜 (Fin (n + 1)))).comp_right _

private theorem isCompactOperator_finiteProjection_comp [LocallyCompactSpace 𝕜]
    (b : HilbertBasis ℕ 𝕜 H) (T : H →L[𝕜] H) (n : ℕ) :
    IsCompactOperator (b.finiteProjection n ∘L T) :=
  ((hasFiniteRange_finiteProjection b n).comp_right (T : H →ₗ[𝕜] H)).isCompactOperator

private theorem isCompactOperator_comp_finiteProjection [LocallyCompactSpace 𝕜]
    (b : HilbertBasis ℕ 𝕜 H) (T : H →L[𝕜] H) (n : ℕ) :
    IsCompactOperator (T ∘L b.finiteProjection n) :=
  ((hasFiniteRange_finiteProjection b n).comp_left (T : H →ₗ[𝕜] H)).isCompactOperator

/-- Over a locally compact scalar field (`ℝ` or `ℂ`), an operator on a Hilbert space with a
countable Hilbert basis is compact if and only if its zero-extended finite sections converge to it
in operator norm. -/
theorem isCompactOperator_iff_tendsto_zeroExtendedFiniteSection [LocallyCompactSpace 𝕜]
    (b : HilbertBasis ℕ 𝕜 H) (K : H →L[𝕜] H) :
    IsCompactOperator K ↔ Tendsto (fun n ↦ K.zeroExtendedFiniteSection b n) atTop (𝓝 K) := by
  refine ⟨fun hK ↦ tendsto_zeroExtendedFiniteSection_of_isCompactOperator b hK, fun hlim ↦ ?_⟩
  refine isCompactOperator_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  rw [zeroExtendedFiniteSection_eq]
  exact isCompactOperator_finiteProjection_comp b (K ∘L b.finiteProjection n) n

/-- Over a locally compact scalar field, an operator is compact if and only if its left
finite-coordinate projections `b.finiteProjection n ∘L K` converge to it in operator norm. -/
theorem isCompactOperator_iff_tendsto_finiteProjection_comp [LocallyCompactSpace 𝕜]
    (b : HilbertBasis ℕ 𝕜 H) (K : H →L[𝕜] H) :
    IsCompactOperator K ↔ Tendsto (fun n ↦ b.finiteProjection n ∘L K) atTop (𝓝 K) :=
  ⟨fun hK ↦ tendsto_finiteProjection_comp_of_isCompactOperator b hK, fun hlim ↦
    isCompactOperator_of_tendsto hlim
      (Eventually.of_forall fun n ↦ isCompactOperator_finiteProjection_comp b K n)⟩

/-- Over a locally compact scalar field, an operator is compact if and only if its right
finite-coordinate projections `K ∘L b.finiteProjection n` converge to it in operator norm. -/
theorem isCompactOperator_iff_tendsto_comp_finiteProjection [LocallyCompactSpace 𝕜]
    (b : HilbertBasis ℕ 𝕜 H) (K : H →L[𝕜] H) :
    IsCompactOperator K ↔ Tendsto (fun n ↦ K ∘L b.finiteProjection n) atTop (𝓝 K) :=
  ⟨fun hK ↦ tendsto_comp_finiteProjection_of_isCompactOperator b hK, fun hlim ↦
    isCompactOperator_of_tendsto hlim
      (Eventually.of_forall fun n ↦ isCompactOperator_comp_finiteProjection b K n)⟩

end HilbertBasisCompact

end ContinuousLinearMap

/-! ### Part 2: Orthogonal corner supplements, inversion, and isometric norm identities -/

namespace LinearIsometry

open ContinuousLinearMap

variable {𝕜 K H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The orthogonal corner supplement `(1 - J ∘L J†) + J.cornerEmbedding A` extending an operator
`A : K →L[𝕜] K` by the identity on the orthogonal complement of `range J`. -/
def cornerSupplement (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) : H →L[𝕜] H :=
  (1 - J.cornerEmbedding 1) + J.cornerEmbedding A

theorem cornerSupplement_def (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) :
    J.cornerSupplement A = (1 - J.cornerEmbedding 1) + J.cornerEmbedding A := by
  rfl

@[simp, grind =]
theorem cornerSupplement_apply (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) (x : H) :
    J.cornerSupplement A x =
      (x - J (J.toContinuousLinearMap.adjoint x)) + J (A (J.toContinuousLinearMap.adjoint x)) := by
  simp [cornerSupplement_def, ContinuousLinearMap.one_def]

/-- The unit corner `J.cornerEmbedding 1 = J ∘L J†` is a star projection. -/
theorem isStarProjection_cornerEmbedding_one (J : K →ₗᵢ[𝕜] H) :
    IsStarProjection (J.cornerEmbedding 1) := by
  rw [isStarProjection_iff, IsIdempotentElem, ← J.cornerEmbedding_mul, mul_one,
    IsSelfAdjoint, ← J.cornerEmbedding_star, star_one]
  exact ⟨rfl, rfl⟩

/-- Extending the identity on `K` by the identity on `(range J)ᗮ` gives the ambient identity. -/
@[simp]
theorem cornerSupplement_one (J : K →ₗᵢ[𝕜] H) : J.cornerSupplement 1 = 1 := by
  simp [cornerSupplement_def]

/-- Extending the identity `ContinuousLinearMap.id 𝕜 K` gives `ContinuousLinearMap.id 𝕜 H`. -/
@[simp]
theorem cornerSupplement_id (J : K →ₗᵢ[𝕜] H) :
    J.cornerSupplement (ContinuousLinearMap.id 𝕜 K) = ContinuousLinearMap.id 𝕜 H :=
  J.cornerSupplement_one

/-- Corner supplementation is multiplicative. -/
@[simp]
theorem cornerSupplement_mul (J : K →ₗᵢ[𝕜] H) (A B : K →L[𝕜] K) :
    J.cornerSupplement A * J.cornerSupplement B = J.cornerSupplement (A * B) := by
  have h1 : (1 - J.cornerEmbedding 1) * (1 - J.cornerEmbedding 1) = 1 - J.cornerEmbedding 1 := by
    have hp : J.cornerEmbedding 1 * J.cornerEmbedding 1 = J.cornerEmbedding 1 := by
      rw [← J.cornerEmbedding_mul, mul_one]
    calc
      (1 - J.cornerEmbedding 1) * (1 - J.cornerEmbedding 1)
          = 1 - J.cornerEmbedding 1 - J.cornerEmbedding 1 +
              J.cornerEmbedding 1 * J.cornerEmbedding 1 := by noncomm_ring
      _ = 1 - J.cornerEmbedding 1 := by rw [hp]; abel
  have h2 (X : K →L[𝕜] K) : (1 - J.cornerEmbedding 1) * J.cornerEmbedding X = 0 := by
    rw [sub_mul, one_mul, ← J.cornerEmbedding_mul, one_mul, sub_self]
  have h3 (X : K →L[𝕜] K) : J.cornerEmbedding X * (1 - J.cornerEmbedding 1) = 0 := by
    rw [mul_sub, mul_one, ← J.cornerEmbedding_mul, mul_one, sub_self]
  calc
    J.cornerSupplement A * J.cornerSupplement B
        = (1 - J.cornerEmbedding 1) * (1 - J.cornerEmbedding 1) +
            (1 - J.cornerEmbedding 1) * J.cornerEmbedding B +
            J.cornerEmbedding A * (1 - J.cornerEmbedding 1) +
            J.cornerEmbedding A * J.cornerEmbedding B := by
          rw [cornerSupplement_def, cornerSupplement_def]; noncomm_ring
    _ = J.cornerSupplement (A * B) := by
          rw [h1, h2, h3, ← J.cornerEmbedding_mul, add_zero, add_zero]; rfl

/-- Corner supplementation preserves composition. -/
@[simp]
theorem cornerSupplement_comp (J : K →ₗᵢ[𝕜] H) (A B : K →L[𝕜] K) :
    J.cornerSupplement A ∘L J.cornerSupplement B = J.cornerSupplement (A ∘L B) :=
  J.cornerSupplement_mul A B

/-- Corner supplementation commutes with adjoints. -/
@[simp]
theorem cornerSupplement_adjoint (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) :
    (J.cornerSupplement A).adjoint = J.cornerSupplement A.adjoint := by
  have hp : (J.cornerEmbedding 1).adjoint = J.cornerEmbedding 1 := by
    rw [J.adjoint_cornerEmbedding, adjoint_one]
  rw [cornerSupplement_def, cornerSupplement_def, map_add, map_sub, adjoint_one, hp,
    J.adjoint_cornerEmbedding]

/-- Compressing `J.cornerSupplement A` along `J` recovers `A`. -/
@[simp]
theorem compression_cornerSupplement (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) :
    (J.cornerSupplement A).compression J.toContinuousLinearMap = A := by
  have h1 : (1 : H →L[𝕜] H).compression J.toContinuousLinearMap = 1 := by
    ext y
    rw [compression_apply, one_apply_eq_self, one_apply_eq_self]
    exact DFunLike.congr_fun J.adjoint_comp_self y
  rw [cornerSupplement_def, compression_add, compression_sub, h1, J.compression_cornerEmbedding,
    J.compression_cornerEmbedding, sub_self, zero_add]

/-- A corner supplement acts on `J y` as `J (A y)`. -/
theorem cornerSupplement_apply_isometry (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) (y : K) :
    J.cornerSupplement A (J y) = J (A y) := by
  have h : J.toContinuousLinearMap.adjoint (J y) = y := DFunLike.congr_fun J.adjoint_comp_self y
  rw [cornerSupplement_apply, h, sub_self, zero_add]

/-- `J.cornerSupplement A` is invertible in `H →L[𝕜] H` if and only if `A` is invertible in
`K →L[𝕜] K`. -/
theorem isUnit_cornerSupplement_iff (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) :
    IsUnit (J.cornerSupplement A) ↔ IsUnit A := by
  refine ⟨fun hU ↦ ?_, fun hA ↦ ?_⟩
  · obtain ⟨U, hUeq⟩ := hU
    set V := (U⁻¹ : (H →L[𝕜] H)ˣ).val.compression J.toContinuousLinearMap
    have hUV : (U⁻¹ : (H →L[𝕜] H)ˣ).val * J.cornerSupplement A = 1 := by
      rw [← hUeq, Units.inv_mul]
    have hVU : J.cornerSupplement A * (U⁻¹ : (H →L[𝕜] H)ˣ).val = 1 := by
      rw [← hUeq, Units.mul_inv]
    have hJadj : J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap = 1 :=
      J.adjoint_comp_self
    have hJsupp : ∀ z, J.toContinuousLinearMap.adjoint (J.cornerSupplement A z) =
        A (J.toContinuousLinearMap.adjoint z) := fun z ↦ by
      have hsub : J.toContinuousLinearMap.adjoint (z - J (J.toContinuousLinearMap.adjoint z)) =
          0 := by
        rw [map_sub]
        have heq := DFunLike.congr_fun hJadj (J.toContinuousLinearMap.adjoint z)
        simp only [comp_apply, one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap] at heq
        rw [heq, sub_self]
      rw [cornerSupplement_apply, map_add, hsub, zero_add]
      have heq := DFunLike.congr_fun hJadj (A (J.toContinuousLinearMap.adjoint z))
      simpa only [comp_apply, one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap] using heq
    have hVA : V * A = 1 := by
      ext y
      have hy : (U⁻¹ : (H →L[𝕜] H)ˣ).val (J.cornerSupplement A (J y)) = J y := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hUV (J y)
      rw [mul_apply_eq_comp, one_apply_eq_self]
      simp only [V, compression_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [← J.cornerSupplement_apply_isometry A y, hy]
      exact DFunLike.congr_fun hJadj y
    have hAV : A * V = 1 := by
      ext y
      have hy : J.cornerSupplement A ((U⁻¹ : (H →L[𝕜] H)ˣ).val (J y)) = J y := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hVU (J y)
      rw [mul_apply_eq_comp, one_apply_eq_self]
      simp only [V, compression_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [← hJsupp, hy]
      exact DFunLike.congr_fun hJadj y
    exact ⟨⟨A, V, hAV, hVA⟩, rfl⟩
  · obtain ⟨u, rfl⟩ := hA
    refine ⟨⟨J.cornerSupplement u.val, J.cornerSupplement u.inv, ?_, ?_⟩, rfl⟩ <;>
      simp

/-- The inverse of `J.cornerSupplement A` for a unit `A` is `J.cornerSupplement (Ring.inverse A)`.
(When `A` is not a unit, `Ring.inverse (J.cornerSupplement A) = 0`, whereas `J.cornerSupplement 0 =
1 - J.cornerEmbedding 1`.) -/
theorem ringInverse_cornerSupplement (J : K →ₗᵢ[𝕜] H) {A : K →L[𝕜] K} (hA : IsUnit A) :
    Ring.inverse (J.cornerSupplement A) = J.cornerSupplement (Ring.inverse A) := by
  obtain ⟨u, rfl⟩ := hA
  let uH : (H →L[𝕜] H)ˣ := ⟨J.cornerSupplement u.val, J.cornerSupplement u.inv,
    by simp, by simp⟩
  have huinv : (uH⁻¹ : (H →L[𝕜] H)ˣ) = J.cornerSupplement (u⁻¹ : (K →L[𝕜] K)ˣ) := rfl
  calc
    Ring.inverse (J.cornerSupplement u.val) = Ring.inverse (uH : H →L[𝕜] H) := rfl
    _ = (uH⁻¹ : (H →L[𝕜] H)ˣ) := Ring.inverse_unit uH
    _ = J.cornerSupplement (u⁻¹ : (K →L[𝕜] K)ˣ) := huinv
    _ = J.cornerSupplement (Ring.inverse (u : K →L[𝕜] K)) := by rw [Ring.inverse_unit]

/-- When `A` is not a unit, `Ring.inverse (J.cornerSupplement A) = 0`. -/
theorem ringInverse_cornerSupplement_of_not_isUnit (J : K →ₗᵢ[𝕜] H) {A : K →L[𝕜] K}
    (hA : ¬ IsUnit A) : Ring.inverse (J.cornerSupplement A) = 0 :=
  Ring.inverse_non_unit _ (mt (J.isUnit_cornerSupplement_iff A).mp hA)

/-- **Pythagorean formula for a corner supplement**: `‖J.cornerSupplement A x‖² =
‖(1 - J.cornerEmbedding 1) x‖² + ‖A (J† x)‖²`. -/
theorem norm_cornerSupplement_sq_apply (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) (x : H) :
    ‖J.cornerSupplement A x‖ ^ 2 =
      ‖(1 - J.cornerEmbedding 1) x‖ ^ 2 + ‖A (J.toContinuousLinearMap.adjoint x)‖ ^ 2 := by
  have horth : ⟪(1 - J.cornerEmbedding 1) x, J.cornerEmbedding A x⟫_𝕜 = 0 := by
    rw [cornerEmbedding_apply_apply]
    change ⟪(1 - J.cornerEmbedding 1) x,
      J.toContinuousLinearMap (A (J.toContinuousLinearMap.adjoint x))⟫_𝕜 = 0
    rw [← adjoint_inner_left J.toContinuousLinearMap]
    have hzero : J.toContinuousLinearMap.adjoint ((1 - J.cornerEmbedding 1) x) = 0 := by
      simp only [sub_apply, one_apply_eq_self, cornerEmbedding_one, comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, map_sub]
      have heq := DFunLike.congr_fun J.adjoint_comp_self (J.toContinuousLinearMap.adjoint x)
      simp only [comp_apply, one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap] at heq
      rw [heq, sub_self]
    rw [hzero, inner_zero_left]
  have hsq : ‖(1 - J.cornerEmbedding 1) x + J.cornerEmbedding A x‖ ^ 2 =
      ‖(1 - J.cornerEmbedding 1) x‖ ^ 2 + ‖J.cornerEmbedding A x‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [cornerSupplement_def, add_apply, hsq, cornerEmbedding_apply_apply, J.norm_map]

/-- The operator norm of `J.cornerSupplement A` is bounded above by `max 1 ‖A‖`. -/
theorem norm_cornerSupplement_le (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) :
    ‖J.cornerSupplement A‖ ≤ max 1 ‖A‖ := by
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have h1 : ‖(1 - J.cornerEmbedding 1) x‖ ^ 2 ≤
      (max 1 ‖A‖) ^ 2 * ‖(1 - J.cornerEmbedding 1) x‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by
      have := le_max_left (1 : ℝ) ‖A‖
      nlinarith)
  have h2 : ‖A (J.toContinuousLinearMap.adjoint x)‖ ^ 2 ≤
      (max 1 ‖A‖) ^ 2 * ‖J.toContinuousLinearMap.adjoint x‖ ^ 2 := by
    have hAx : ‖A (J.toContinuousLinearMap.adjoint x)‖ ≤
        max 1 ‖A‖ * ‖J.toContinuousLinearMap.adjoint x‖ :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right 1 ‖A‖) (norm_nonneg _))
    nlinarith [norm_nonneg (A (J.toContinuousLinearMap.adjoint x)),
      norm_nonneg (J.toContinuousLinearMap.adjoint x)]
  have hpyth : ‖(1 - J.cornerEmbedding 1) x‖ ^ 2 + ‖J.toContinuousLinearMap.adjoint x‖ ^ 2 =
      ‖x‖ ^ 2 := by
    have hnorm := J.norm_cornerSupplement_sq_apply 1 x
    rw [cornerSupplement_one, one_apply_eq_self, one_apply_eq_self] at hnorm
    exact hnorm.symm
  have hsq : ‖J.cornerSupplement A x‖ ^ 2 ≤ (max 1 ‖A‖ * ‖x‖) ^ 2 := by
    calc
      ‖J.cornerSupplement A x‖ ^ 2
          = ‖(1 - J.cornerEmbedding 1) x‖ ^ 2 + ‖A (J.toContinuousLinearMap.adjoint x)‖ ^ 2 :=
            J.norm_cornerSupplement_sq_apply A x
      _ ≤ (max 1 ‖A‖) ^ 2 * ‖(1 - J.cornerEmbedding 1) x‖ ^ 2 +
            (max 1 ‖A‖) ^ 2 * ‖J.toContinuousLinearMap.adjoint x‖ ^ 2 := add_le_add h1 h2
      _ = (max 1 ‖A‖) ^ 2 *
            (‖(1 - J.cornerEmbedding 1) x‖ ^ 2 + ‖J.toContinuousLinearMap.adjoint x‖ ^ 2) := by
            ring
      _ = (max 1 ‖A‖ * ‖x‖) ^ 2 := by rw [hpyth]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp hsq

/-- `‖A‖ ≤ ‖J.cornerSupplement A‖`. -/
theorem norm_le_norm_cornerSupplement (J : K →ₗᵢ[𝕜] H) (A : K →L[𝕜] K) :
    ‖A‖ ≤ ‖J.cornerSupplement A‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  calc
    ‖A y‖ = ‖J (A y)‖ := (J.norm_map _).symm
    _ = ‖J.cornerSupplement A (J y)‖ := by rw [J.cornerSupplement_apply_isometry]
    _ ≤ ‖J.cornerSupplement A‖ * ‖J y‖ := (J.cornerSupplement A).le_opNorm _
    _ = ‖J.cornerSupplement A‖ * ‖y‖ := by rw [J.norm_map]

omit [CompleteSpace K] [CompleteSpace H] in
private lemma exists_ne_zero_of_clm_ne_zero {f : H →L[𝕜] H} (hf : f ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (ContinuousLinearMap.ext h)

/-- Whenever `J` is not surjective (so `J.cornerEmbedding 1 ≠ 1`), `‖J.cornerSupplement A‖ =
max 1 ‖A‖`. -/
theorem norm_cornerSupplement_eq_max (J : K →ₗᵢ[𝕜] H) (hJ : J.cornerEmbedding 1 ≠ 1)
    (A : K →L[𝕜] K) : ‖J.cornerSupplement A‖ = max 1 ‖A‖ := by
  refine le_antisymm (J.norm_cornerSupplement_le A) (max_le ?_ (J.norm_le_norm_cornerSupplement A))
  have hne : (1 - J.cornerEmbedding 1 : H →L[𝕜] H) ≠ 0 := sub_ne_zero.mpr hJ.symm
  obtain ⟨v, hv⟩ := exists_ne_zero_of_clm_ne_zero hne
  set w : H := (1 - J.cornerEmbedding 1) v
  have hw0 : w ≠ 0 := hv
  have hJw : J.toContinuousLinearMap.adjoint w = 0 := by
    simp only [w, sub_apply, one_apply_eq_self, cornerEmbedding_one, comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, map_sub]
    have heq := DFunLike.congr_fun J.adjoint_comp_self (J.toContinuousLinearMap.adjoint v)
    simp only [comp_apply, one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap] at heq
    rw [heq, sub_self]
  have hsupp_w : J.cornerSupplement A w = w := by
    have hp : J.cornerEmbedding 1 w = 0 := by
      rw [cornerEmbedding_one, comp_apply, hJw, map_zero]
    have h1 : (1 - J.cornerEmbedding 1) w = w := by
      rw [sub_apply, one_apply_eq_self, hp, sub_zero]
    rw [cornerSupplement_def, add_apply, h1, cornerEmbedding_apply_apply, hJw, map_zero,
      J.map_zero, add_zero]
  have hnorm : ‖w‖ ≤ ‖J.cornerSupplement A‖ * ‖w‖ := by
    simpa [hsupp_w] using (J.cornerSupplement A).le_opNorm w
  exact le_of_mul_le_mul_right (by simpa using hnorm) (norm_pos_iff.mpr hw0)

end LinearIsometry

/-! ### Part 3: Finite-section supplements and compact perturbations of the identity -/

namespace ContinuousLinearMap

section FiniteSectionSupplement

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- The `(n + 1)`-st finite-section supplement `(1 - P_n) + P_n ∘L T ∘L P_n` of an operator
`T : H →L[𝕜] H` with respect to a countable Hilbert basis `b`. -/
def finiteSectionSupplement (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) : H →L[𝕜] H :=
  (b.finiteInclusion n).cornerSupplement (T.finiteSection b n)

theorem finiteSectionSupplement_def (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    T.finiteSectionSupplement b n =
      (b.finiteInclusion n).cornerSupplement (T.finiteSection b n) := by
  rfl

/-- Unfolding `finiteSectionSupplement` in terms of `b.finiteProjection n`. -/
theorem finiteSectionSupplement_eq_proj (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    T.finiteSectionSupplement b n =
      (1 - b.finiteProjection n) + b.finiteProjection n ∘L T ∘L b.finiteProjection n := by
  rw [finiteSectionSupplement_def, LinearIsometry.cornerSupplement_def,
    LinearIsometry.cornerEmbedding_one, finiteSection_def,
    LinearIsometry.cornerEmbedding_compression, HilbertBasis.adjoint_finiteInclusion,
    HilbertBasis.finiteInclusion_comp_coordinateCutoff, compression_def,
    HilbertBasis.adjoint_finiteProjection]

/-- Unfolding `finiteSectionSupplement` in terms of `zeroExtendedFiniteSection`. -/
theorem finiteSectionSupplement_eq (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    T.finiteSectionSupplement b n =
      (1 - b.finiteProjection n) + T.zeroExtendedFiniteSection b n := by
  rw [finiteSectionSupplement_eq_proj, zeroExtendedFiniteSection_eq]

@[simp]
theorem finiteSectionSupplement_one (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    (1 : H →L[𝕜] H).finiteSectionSupplement b n = 1 := by
  rw [finiteSectionSupplement_def, one_def, finiteSection_id, LinearIsometry.cornerSupplement_id]

@[simp]
theorem finiteSectionSupplement_adjoint (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    (T.finiteSectionSupplement b n).adjoint = T.adjoint.finiteSectionSupplement b n := by
  rw [finiteSectionSupplement_def, LinearIsometry.cornerSupplement_adjoint, adjoint_finiteSection,
    finiteSectionSupplement_def]

theorem isUnit_finiteSectionSupplement_iff (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    IsUnit (T.finiteSectionSupplement b n) ↔ IsUnit (T.finiteSection b n) :=
  (b.finiteInclusion n).isUnit_cornerSupplement_iff _

theorem ringInverse_finiteSectionSupplement (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) {n : ℕ}
    (hu : IsUnit (T.finiteSection b n)) :
    Ring.inverse (T.finiteSectionSupplement b n) =
      (1 - b.finiteProjection n) +
        (b.finiteInclusion n).cornerEmbedding (Ring.inverse (T.finiteSection b n)) := by
  rw [finiteSectionSupplement_def, (b.finiteInclusion n).ringInverse_cornerSupplement hu,
    LinearIsometry.cornerSupplement_def, LinearIsometry.cornerEmbedding_one,
    HilbertBasis.adjoint_finiteInclusion, HilbertBasis.finiteInclusion_comp_coordinateCutoff]

theorem norm_finiteSectionSupplement_le (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    ‖T.finiteSectionSupplement b n‖ ≤ max 1 ‖T.finiteSection b n‖ :=
  (b.finiteInclusion n).norm_cornerSupplement_le _

theorem norm_finiteSection_le_finiteSectionSupplement (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H)
    (n : ℕ) : ‖T.finiteSection b n‖ ≤ ‖T.finiteSectionSupplement b n‖ :=
  (b.finiteInclusion n).norm_le_norm_cornerSupplement _

/-- If `T - 1` is compact, then `T.finiteSectionSupplement b n` converges to `T` in operator
norm. -/
theorem tendsto_finiteSectionSupplement_of_isCompactOperator {T : H →L[𝕜] H}
    (hK : IsCompactOperator (T - 1 : H →L[𝕜] H)) (b : HilbertBasis ℕ 𝕜 H) :
    Tendsto (fun n ↦ T.finiteSectionSupplement b n) atTop (𝓝 T) := by
  have hdiff : (fun n ↦ T.finiteSectionSupplement b n) =
      fun n ↦ (T - 1).zeroExtendedFiniteSection b n + 1 := by
    funext n
    rw [finiteSectionSupplement_eq_proj, zeroExtendedFiniteSection_eq, sub_comp, comp_sub,
      one_def, id_comp, HilbertBasis.finiteProjection_comp_self]
    abel
  rw [hdiff]
  have hlim :
      Tendsto (fun n ↦ (T - 1).zeroExtendedFiniteSection b n + 1) atTop (𝓝 ((T - 1) + 1)) :=
    (tendsto_zeroExtendedFiniteSection_of_isCompactOperator b hK).add tendsto_const_nhds
  simpa only [sub_add_cancel] using hlim

/-- If `T` is invertible and `T - 1` is compact, then `T.finiteSection b n` is eventually
invertible. -/
theorem eventually_isUnit_finiteSection_of_isCompactOperator {T : H →L[𝕜] H}
    (hT : IsUnit T) (hK : IsCompactOperator (T - 1 : H →L[𝕜] H)) (b : HilbertBasis ℕ 𝕜 H) :
    ∀ᶠ n in atTop, IsUnit (T.finiteSection b n) := by
  have hlim := tendsto_finiteSectionSupplement_of_isCompactOperator hK b
  have hev : ∀ᶠ n in atTop, IsUnit (T.finiteSectionSupplement b n) :=
    hlim.eventually (Units.isOpen.mem_nhds hT)
  exact hev.mono fun n hn ↦ (isUnit_finiteSectionSupplement_iff T b n).mp hn

/-- If `T` is invertible and `T - 1` is compact, then the corner-supplemented finite-section
inverses `(1 - P_n) + J_n (T_n)⁻¹ J_n†` converge to `T⁻¹` in operator norm. -/
theorem tendsto_ringInverse_finiteSectionSupplement_of_isCompactOperator {T : H →L[𝕜] H}
    (hT : IsUnit T) (hK : IsCompactOperator (T - 1 : H →L[𝕜] H)) (b : HilbertBasis ℕ 𝕜 H) :
    Tendsto (fun n ↦ (1 - b.finiteProjection n) +
        (b.finiteInclusion n).cornerEmbedding (Ring.inverse (T.finiteSection b n)))
      atTop (𝓝 (Ring.inverse T)) := by
  have hlim := tendsto_finiteSectionSupplement_of_isCompactOperator hK b
  have hinv : Tendsto (fun n ↦ Ring.inverse (T.finiteSectionSupplement b n)) atTop
      (𝓝 (Ring.inverse T)) :=
    (NormedRing.inverse_continuousAt hT.unit).tendsto.comp hlim
  refine hinv.congr' ?_
  filter_upwards [eventually_isUnit_finiteSection_of_isCompactOperator hT hK b] with n hn
  exact ringInverse_finiteSectionSupplement T b hn

/-- **Invertibility equivalence for compact perturbations of the identity**: if `T - 1` is compact,
then `T` is invertible if and only if its finite-section sequence `T.finiteSection b` is
stable. -/
theorem isUnit_iff_isStableSequence_of_isCompactOperator {T : H →L[𝕜] H}
    (hK : IsCompactOperator (T - 1 : H →L[𝕜] H)) (b : HilbertBasis ℕ 𝕜 H) :
    IsUnit T ↔ IsStableSequence (T.finiteSection b) := by
  refine ⟨fun hT ↦ ?_, isUnit_of_isStableSequence_finiteSection⟩
  have hunit := eventually_isUnit_finiteSection_of_isCompactOperator hT hK b
  have hlim := tendsto_ringInverse_finiteSectionSupplement_of_isCompactOperator hT hK b
  have hnorm : Tendsto (fun n ↦ ‖(1 - b.finiteProjection n) +
      (b.finiteInclusion n).cornerEmbedding (Ring.inverse (T.finiteSection b n))‖)
      atTop (𝓝 ‖Ring.inverse T‖) := hlim.norm
  have hbd : ∀ᶠ n in atTop,
      ‖Ring.inverse (T.finiteSection b n)‖ ≤ ‖Ring.inverse T‖ + 1 := by
    filter_upwards [hunit, hnorm.eventually (gt_mem_nhds (lt_add_one ‖Ring.inverse T‖))] with
      n hnu hn
    calc
      ‖Ring.inverse (T.finiteSection b n)‖
          ≤ ‖(b.finiteInclusion n).cornerSupplement (Ring.inverse (T.finiteSection b n))‖ :=
            (b.finiteInclusion n).norm_le_norm_cornerSupplement _
      _ = ‖(1 - b.finiteProjection n) +
            (b.finiteInclusion n).cornerEmbedding (Ring.inverse (T.finiteSection b n))‖ := by
          rw [LinearIsometry.cornerSupplement_def, LinearIsometry.cornerEmbedding_one,
            HilbertBasis.adjoint_finiteInclusion,
            HilbertBasis.finiteInclusion_comp_coordinateCutoff]
      _ ≤ ‖Ring.inverse T‖ + 1 := hn.le
  exact (isStableSequence_def _).mpr ⟨‖Ring.inverse T‖ + 1, hunit.and hbd⟩

omit [CompleteSpace H] in
/-- If `B` is a unit and `B - 1` is compact, then `Ring.inverse B - 1` is also compact. -/
theorem isCompactOperator_ringInverse_sub_one {B : H →L[𝕜] H} (hB : IsUnit B)
    (hK : IsCompactOperator (B - 1 : H →L[𝕜] H)) :
    IsCompactOperator (Ring.inverse B - 1 : H →L[𝕜] H) := by
  have heq : (Ring.inverse B - 1 : H →L[𝕜] H) = -(Ring.inverse B * (B - 1)) := by
    rw [mul_sub, mul_one, Ring.inverse_mul_cancel B hB, neg_sub]
  rw [heq]
  exact (hK.clm_comp (Ring.inverse B)).neg

/-- **Inverse truncation formula**: if `B` is invertible and `Ring.inverse B - 1` is compact, then
`(Ring.inverse B).finiteSection b n` is eventually invertible and `(1 - P_n) + J_n ((B⁻¹)_n)⁻¹ J_n†`
converges to `B` in operator norm (and `-P_n + J_n ((B⁻¹)_n)⁻¹ J_n†` converges to `B - 1`). -/
theorem tendsto_ringInverse_finiteSectionSupplement_inv_of_isCompactOperator {B : H →L[𝕜] H}
    (hB : IsUnit B) (hK : IsCompactOperator (Ring.inverse B - 1 : H →L[𝕜] H))
    (b : HilbertBasis ℕ 𝕜 H) :
    (∀ᶠ n in atTop, IsUnit ((Ring.inverse B).finiteSection b n)) ∧
      Tendsto (fun n ↦ (1 - b.finiteProjection n) +
          (b.finiteInclusion n).cornerEmbedding
            (Ring.inverse ((Ring.inverse B).finiteSection b n)))
        atTop (𝓝 B) ∧
      Tendsto (fun n ↦ -b.finiteProjection n +
          (b.finiteInclusion n).cornerEmbedding
            (Ring.inverse ((Ring.inverse B).finiteSection b n)))
        atTop (𝓝 (B - 1)) := by
  have hBinv : IsUnit (Ring.inverse B) := isUnit_ringInverse.mpr hB
  have hunit := eventually_isUnit_finiteSection_of_isCompactOperator hBinv hK b
  have hlim := tendsto_ringInverse_finiteSectionSupplement_of_isCompactOperator hBinv hK b
  rw [Ring.inverse_inverse hB] at hlim
  refine ⟨hunit, hlim, ?_⟩
  have hsub := hlim.sub (tendsto_const_nhds (x := (1 : H →L[𝕜] H)))
  refine hsub.congr fun n ↦ ?_
  abel

/-- For any `y : H`, the zero-extended finite-section solution equals the corner embedding of the
finite-section inverse applied to `y`. -/
theorem finiteInclusion_ringInverse_coordinateCutoff_eq (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H)
    (n : ℕ) (y : H) :
    b.finiteInclusion n (Ring.inverse (T.finiteSection b n) (b.coordinateCutoff n y)) =
      (b.finiteInclusion n).cornerEmbedding (Ring.inverse (T.finiteSection b n)) y := by
  simp [LinearIsometry.cornerEmbedding_apply_apply]

/-- If `T` is invertible and `T - 1` is compact, then the corner-embedded finite-section inverses
converge strongly to `Ring.inverse T`. -/
theorem tendsto_cornerEmbedding_ringInverse_finiteSection_of_isCompactOperator {T : H →L[𝕜] H}
    (hT : IsUnit T) (hK : IsCompactOperator (T - 1 : H →L[𝕜] H)) (b : HilbertBasis ℕ 𝕜 H)
    (y : H) :
    Tendsto (fun n ↦ (b.finiteInclusion n).cornerEmbedding (Ring.inverse (T.finiteSection b n)) y)
      atTop (𝓝 (Ring.inverse T y)) := by
  have hlim := ((ContinuousLinearMap.apply 𝕜 H y).continuous.tendsto (Ring.inverse T)).comp
    (tendsto_ringInverse_finiteSectionSupplement_of_isCompactOperator hT hK b)
  have hproj : Tendsto (fun n ↦ (1 - b.finiteProjection n) y) atTop (𝓝 0) := by
    simpa only [sub_apply, one_apply_eq_self, sub_self] using
      (tendsto_const_nhds (x := y)).sub (b.tendsto_finiteProjection y)
  simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply, add_apply,
    add_sub_cancel_left, sub_zero] using hlim.sub hproj

end FiniteSectionSupplement

end ContinuousLinearMap

/-! ### Part 4: Coercive operators, compression stability, and Gram matrices -/

namespace ContinuousLinearMap

section CoerciveCompression

variable {𝕜 K H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Coercivity passes to every isometric compression `T.compression J.toContinuousLinearMap` with
the exact same coercivity constant. -/
theorem coercive_compression (J : K →ₗᵢ[𝕜] H) {T : H →L[𝕜] H} {c : ℝ}
    (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜) (y : K) :
    c * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, T.compression J.toContinuousLinearMap y⟫_𝕜 := by
  rw [inner_compression_apply, ← J.norm_map y]
  exact hcoer (J y)

/-- An isometric compression of a uniformly coercive operator (`c > 0`) is invertible with inverse
norm at most `c⁻¹`. -/
theorem isUnit_and_norm_ringInverse_le_compression_of_coercive (J : K →ₗᵢ[𝕜] H)
    {T : H →L[𝕜] H} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜) :
    IsUnit (T.compression J.toContinuousLinearMap) ∧
      ‖Ring.inverse (T.compression J.toContinuousLinearMap)‖ ≤ c⁻¹ := by
  set S := T.compression J.toContinuousLinearMap
  have hcoerS : ∀ y, c * ‖y‖ ^ 2 ≤ RCLike.re ⟪S y, y⟫_𝕜 := fun y ↦ by
    rw [inner_re_symm]
    exact coercive_compression J hcoer y
  refine ⟨isUnit_of_coercive S hc hcoerS, ?_⟩
  refine norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr hc.le) fun y ↦ ?_
  have hlow := mul_norm_le_norm_apply_of_coercive S hcoerS y
  rw [← le_inv_mul_iff₀ hc] at hlow
  exact hlow

/-- Every finite section of a uniformly coercive operator is invertible with inverse norm at most
`c⁻¹`; in particular the finite sections form a stable sequence and `T` itself is invertible with
`‖Ring.inverse T‖ ≤ c⁻¹`. -/
theorem isStableSequence_finiteSection_of_coercive {T : H →L[𝕜] H} {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜) (b : HilbertBasis ℕ 𝕜 H) :
    (∀ n, IsUnit (T.finiteSection b n) ∧ ‖Ring.inverse (T.finiteSection b n)‖ ≤ c⁻¹) ∧
      IsStableSequence (T.finiteSection b) ∧ IsUnit T ∧ ‖Ring.inverse T‖ ≤ c⁻¹ := by
  have hall : ∀ n, IsUnit (T.finiteSection b n) ∧ ‖Ring.inverse (T.finiteSection b n)‖ ≤ c⁻¹ :=
    fun n ↦ by
      rw [finiteSection_def]
      exact isUnit_and_norm_ringInverse_le_compression_of_coercive (b.finiteInclusion n) hc hcoer
  have hstab : IsStableSequence (T.finiteSection b) :=
    (isStableSequence_def _).mpr ⟨c⁻¹, Eventually.of_forall hall⟩
  have hT := isUnit_and_norm_ringInverse_le_of_finiteSection (Eventually.of_forall hall)
  exact ⟨hall, hstab, hT.1, hT.2⟩

/-- Coercive compact perturbation of the identity: unconditional invertibility of every finite
section with uniform inverse norm bound `c⁻¹` and operator-norm convergence of the inverse
supplements to `Ring.inverse T`. -/
theorem tendsto_ringInverse_finiteSectionSupplement_of_coercive_of_isCompactOperator
    {T : H →L[𝕜] H} {c : ℝ} (hc : 0 < c) (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜)
    (hK : IsCompactOperator (T - 1 : H →L[𝕜] H)) (b : HilbertBasis ℕ 𝕜 H) :
    (∀ n, IsUnit (T.finiteSection b n) ∧ ‖Ring.inverse (T.finiteSection b n)‖ ≤ c⁻¹) ∧
      IsUnit T ∧
      Tendsto (fun n ↦ (1 - b.finiteProjection n) +
          (b.finiteInclusion n).cornerEmbedding (Ring.inverse (T.finiteSection b n)))
        atTop (𝓝 (Ring.inverse T)) := by
  have hst := isStableSequence_finiteSection_of_coercive hc hcoer b
  exact ⟨hst.1, hst.2.2.1,
    tendsto_ringInverse_finiteSectionSupplement_of_isCompactOperator hst.2.2.1 hK b⟩

end CoerciveCompression

section FiniteSectionMatrix

variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `(n + 1) × (n + 1)` matrix `(⟪b i, T (b j)⟫_𝕜)` representing `T.finiteSection b n`. -/
def finiteSectionMatrix (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.of fun (i j : Fin (n + 1)) ↦ ⟪b i, T (b j)⟫_𝕜

theorem finiteSectionMatrix_def (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    T.finiteSectionMatrix b n = Matrix.of fun (i j : Fin (n + 1)) ↦ ⟪b i, T (b j)⟫_𝕜 := by
  rfl

@[simp, grind =]
theorem finiteSectionMatrix_apply (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ)
    (i j : Fin (n + 1)) : T.finiteSectionMatrix b n i j = ⟪b i, T (b j)⟫_𝕜 := by
  rfl

variable [CompleteSpace H]

/-- `Matrix.toEuclideanCLM` maps `T.finiteSectionMatrix b n` to `T.finiteSection b n`. -/
@[simp]
theorem toEuclideanCLM_finiteSectionMatrix (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (T.finiteSectionMatrix b n) = T.finiteSection b n := by
  ext x i
  rw [Matrix.toEuclideanCLM_apply_apply, finiteSection_apply]
  have hx : b.finiteInclusion n x = ∑ j : Fin (n + 1), x j • b j := b.finiteInclusion_apply n x
  rw [hx, map_sum]
  simp only [map_smul, b.repr_apply_apply, inner_sum, inner_smul_right, finiteSectionMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The matrix inverse of `T.finiteSectionMatrix b n` acts on Euclidean space as
`Ring.inverse (T.finiteSection b n)`. -/
@[simp]
theorem toEuclideanCLM_inv_finiteSectionMatrix (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (T.finiteSectionMatrix b n)⁻¹ =
      Ring.inverse (T.finiteSection b n) := by
  rw [← toEuclideanCLM_finiteSectionMatrix T b n, Matrix.nonsing_inv_eq_ringInverse]
  set M := T.finiteSectionMatrix b n
  by_cases hM : IsUnit M
  · obtain ⟨u, hu⟩ := hM
    let e : (EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)))ˣ :=
      Units.map (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := 𝕜)).toMonoidHom u
    have he : (e : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1))) =
        Matrix.toEuclideanCLM (𝕜 := 𝕜) M := by
      rw [← hu]; rfl
    rw [← hu, Ring.inverse_unit u, hu, ← he, Ring.inverse_unit e]
    rfl
  · have hM' : ¬ IsUnit (Matrix.toEuclideanCLM (𝕜 := 𝕜) M) := fun h ↦ by
      have h' := IsUnit.map
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin (n + 1))).symm.toMulEquiv.toMonoidHom h
      change IsUnit ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin (n + 1))).symm
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) M)) at h'
      rw [StarAlgEquiv.symm_apply_apply] at h'
      exact hM h'
    rw [Ring.inverse_non_unit _ hM, Ring.inverse_non_unit _ hM', map_zero]

/-- `T.finiteSectionMatrix b n` is Hermitian whenever `T` is self-adjoint. -/
theorem isHermitian_finiteSectionMatrix {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) : (T.finiteSectionMatrix b n).IsHermitian := by
  ext i j
  have hTadj : T.adjoint = T := by simpa [star_eq_adjoint] using hT.star_eq
  simp only [Matrix.conjTranspose_apply, finiteSectionMatrix_apply, RCLike.star_def,
    inner_conj_symm]
  rw [← adjoint_inner_left, hTadj]

/-- Invertibility of `T.finiteSection b n` is equivalent to nonzero determinant of
`T.finiteSectionMatrix b n`. -/
theorem isUnit_finiteSection_iff_det_ne_zero (T : H →L[𝕜] H) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    IsUnit (T.finiteSection b n) ↔ (T.finiteSectionMatrix b n).det ≠ 0 := by
  rw [← toEuclideanCLM_finiteSectionMatrix T b n]
  have heq : IsUnit (Matrix.toEuclideanCLM (𝕜 := 𝕜) (T.finiteSectionMatrix b n)) ↔
      IsUnit (T.finiteSectionMatrix b n) :=
    ⟨fun h ↦ by
        have h' := IsUnit.map
          (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin (n + 1))).symm.toMulEquiv.toMonoidHom h
        change IsUnit ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin (n + 1))).symm
          (Matrix.toEuclideanCLM (𝕜 := 𝕜) (T.finiteSectionMatrix b n))) at h'
        rwa [StarAlgEquiv.symm_apply_apply] at h',
      fun h ↦ IsUnit.map
        (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin (n + 1))).toMulEquiv.toMonoidHom h⟩
  rw [heq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

variable [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']

/-- The finite-section matrix of `S† ∘L S` is the Gram matrix of `(S (b i))_{i < n + 1}`. -/
@[simp]
theorem finiteSectionMatrix_adjoint_comp_self (S : H →L[𝕜] H') (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    (S.adjoint ∘L S).finiteSectionMatrix b n = Matrix.gram 𝕜 (fun i : Fin (n + 1) ↦ S (b i)) := by
  ext i j
  simp [finiteSectionMatrix_apply, comp_apply, adjoint_inner_right, Matrix.gram_apply]

/-- If `S : H →L[𝕜] H'` is bounded below (`c * ‖x‖ ≤ ‖S x‖` with `0 < c`), then `S† ∘L S` is
coercive with constant `c²`, every Gram matrix `Matrix.gram 𝕜 (fun i : Fin (n + 1) ↦ S (b i))` is
positive definite with positive determinant, and every finite section `(S† ∘L S).finiteSection b n`
is invertible with inverse norm at most `(c ^ 2)⁻¹`. -/
theorem posDef_gram_of_forall_mul_norm_le {S : H →L[𝕜] H'} {c : ℝ} (hc : 0 < c)
    (hS : ∀ x, c * ‖x‖ ≤ ‖S x‖) (b : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    (Matrix.gram 𝕜 (fun i : Fin (n + 1) ↦ S (b i))).PosDef ∧
      0 < (Matrix.gram 𝕜 (fun i : Fin (n + 1) ↦ S (b i))).det ∧
      IsUnit ((S.adjoint ∘L S).finiteSection b n) ∧
      ‖Ring.inverse ((S.adjoint ∘L S).finiteSection b n)‖ ≤ (c ^ 2)⁻¹ := by
  have hcoer : ∀ x, c ^ 2 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (S.adjoint ∘L S) x⟫_𝕜 := fun x ↦ by
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq]
    have hx := hS x
    have hsq : (c * ‖x‖) ^ 2 ≤ ‖S x‖ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg x)) (norm_nonneg _)).mpr hx
    linarith [show (c * ‖x‖) ^ 2 = c ^ 2 * ‖x‖ ^ 2 by ring]
  have hstab := isStableSequence_finiteSection_of_coercive (sq_pos_of_pos hc) hcoer b
  obtain ⟨hunit, hnorm⟩ := hstab.1 n
  have hinj : Function.Injective S := injective_of_forall_norm_le (M := c⁻¹) fun x ↦ by
    have hx := hS x
    rwa [← le_inv_mul_iff₀ hc] at hx
  have hli : LinearIndependent 𝕜 (fun i : Fin (n + 1) ↦ S (b i)) :=
    (b.orthonormal.comp Fin.val Fin.val_injective).linearIndependent.map'
      (S : H →ₗ[𝕜] H') (LinearMap.ker_eq_bot.mpr hinj)
  have hpos : (Matrix.gram 𝕜 (fun i : Fin (n + 1) ↦ S (b i))).PosDef :=
    Matrix.posDef_gram_of_linearIndependent hli
  exact ⟨hpos, hpos.det_pos, hunit, hnorm⟩

end FiniteSectionMatrix

end ContinuousLinearMap

namespace Matrix

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every finite segment of a linearly independent sequence has a positive-definite, invertible Gram
matrix with positive determinant. -/
theorem posDef_gram_of_linearIndependent_nat {f : ℕ → H} (hf : LinearIndependent 𝕜 f) (n : ℕ) :
    (gram 𝕜 (fun i : Fin (n + 1) ↦ f i)).PosDef ∧
      0 < (gram 𝕜 (fun i : Fin (n + 1) ↦ f i)).det ∧
      IsUnit (gram 𝕜 (fun i : Fin (n + 1) ↦ f i)) := by
  have hli : LinearIndependent 𝕜 (fun i : Fin (n + 1) ↦ f i) :=
    hf.comp Fin.val Fin.val_injective
  have hpos := Matrix.posDef_gram_of_linearIndependent hli
  exact ⟨hpos, hpos.det_pos, hpos.isUnit⟩

/-- Under a lower Riesz bound `a * ∑ i, ‖c i‖ ^ 2 ≤ ‖∑ i, c i • f i‖ ^ 2` (`0 < a`), the inverse
Gram matrix acts on `EuclideanSpace 𝕜 ι` with operator norm at most `a⁻¹`. -/
theorem norm_toEuclideanCLM_inv_gram_le_of_lowerRiesz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → H) {a : ℝ} (ha : 0 < a)
    (hRiesz : ∀ c : EuclideanSpace 𝕜 ι, a * ‖c‖ ^ 2 ≤ ‖∑ i, c i • f i‖ ^ 2) :
    (gram 𝕜 f).PosDef ∧
      IsUnit (toEuclideanCLM (𝕜 := 𝕜) (gram 𝕜 f)) ∧
      ‖Ring.inverse (toEuclideanCLM (𝕜 := 𝕜) (gram 𝕜 f))‖ ≤ a⁻¹ := by
  set G := gram 𝕜 f
  have hquad : ∀ c : EuclideanSpace 𝕜 ι,
      a * ‖c‖ ^ 2 ≤ RCLike.re ⟪c, toEuclideanCLM (𝕜 := 𝕜) G c⟫_𝕜 := fun c ↦ by
    have h1 : ⟪c, toEuclideanCLM (𝕜 := 𝕜) G c⟫_𝕜 = star c.ofLp ⬝ᵥ G *ᵥ c.ofLp := by
      simp only [PiLp.inner_apply, toEuclideanCLM_apply, toLpLin_apply, dotProduct, mulVec,
        Finset.mul_sum, RCLike.inner_apply']
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.star_def, mul_comm, mul_assoc]
    have hdot := star_dotProduct_gram_mulVec (𝕜 := 𝕜) f c.ofLp c.ofLp
    have hre : RCLike.re ⟪∑ i, c i • f i, ∑ i, c i • f i⟫_𝕜 = ‖∑ i, c i • f i‖ ^ 2 :=
      inner_self_eq_norm_sq _
    rw [h1, hdot, hre]
    exact hRiesz c
  have hcoer : ∀ c : EuclideanSpace 𝕜 ι,
      a * ‖c‖ ^ 2 ≤ RCLike.re ⟪toEuclideanCLM (𝕜 := 𝕜) G c, c⟫_𝕜 := fun c ↦ by
    rw [inner_re_symm]
    exact hquad c
  have hunit : IsUnit (toEuclideanCLM (𝕜 := 𝕜) G) :=
    ContinuousLinearMap.isUnit_of_coercive _ ha hcoer
  have hnorm : ‖Ring.inverse (toEuclideanCLM (𝕜 := 𝕜) G)‖ ≤ a⁻¹ := by
    refine ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le
      (inv_nonneg.mpr ha.le) fun c ↦ ?_
    have hlow := ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive _ hcoer c
    rwa [← le_inv_mul_iff₀ ha] at hlow
  have hpos : G.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_gram 𝕜 f) fun c hc ↦ ?_
    have hdot := star_dotProduct_gram_mulVec (𝕜 := 𝕜) f c c
    have hc' : WithLp.toLp 2 c ≠ 0 := fun h ↦ hc (congrArg WithLp.ofLp h)
    have hpos_norm : 0 < ‖∑ i, c i • f i‖ ^ 2 := by
      have hR := hRiesz (WithLp.toLp 2 c)
      have hc2 : 0 < ‖WithLp.toLp 2 c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc')
      have hpos1 : 0 < a * ‖WithLp.toLp 2 c‖ ^ 2 := mul_pos ha hc2
      exact hpos1.trans_le (by simpa using hR)
    rw [hdot, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), ← RCLike.ofReal_pow]
    exact (RCLike.ofReal_pos (K := 𝕜)).mpr hpos_norm
  exact ⟨hpos, hunit, hnorm⟩

end Matrix

/-! ### Part 5: Concrete `ℓ²(ℕ, ℝ)` positive and sharpness witnesses -/

namespace lp

open scoped lp

/-- The standard orthonormal Hilbert basis of `ℓ²(ℕ, ℝ)`. -/
def stdRealBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- The `n`-th vector of `lp.stdRealBasis` is `lp.single 2 n 1`. -/
theorem stdRealBasis_apply (n : ℕ) :
    stdRealBasis n = lp.single 2 n (1 : ℝ) := by
  rw [← stdRealBasis.repr_symm_single n]
  rfl

/-- The bounded antitone sequence `((n + 1)⁻¹)_{n ∈ ℕ}` in `ℓ^∞(ℕ, ℝ)`. -/
def harmonicSeqLInfty : ℓ^∞(ℕ, ℝ) :=
  lp.ofAntitone ℝ (c := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, by positivity⟩)
    (fun m n hmn ↦ by
      change ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))

/-- Evaluation of `lp.harmonicSeqLInfty` at index `n`. -/
@[simp]
theorem harmonicSeqLInfty_apply (n : ℕ) :
    harmonicSeqLInfty n = ((n : ℝ) + 1)⁻¹ :=
  lp.ofAntitone_apply ℝ _ n

end lp

namespace ContinuousLinearMap

section Witnesses

open scoped lp

/-- The compact harmonic diagonal operator `(xₙ) ↦ ((n + 1)⁻¹ xₙ)` on `ℓ²(ℕ, ℝ)`. -/
def harmonicCompactOp :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) lp.harmonicSeqLInfty

/-- Entrywise evaluation of `ContinuousLinearMap.harmonicCompactOp`. -/
@[simp]
theorem harmonicCompactOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicCompactOp x n = ((n : ℝ) + 1)⁻¹ * x n := by
  rw [harmonicCompactOp, lp.diagonalCLM_apply, lp.harmonicSeqLInfty_apply]

private lemma isCompactOperator_harmonicCompactOp : IsCompactOperator harmonicCompactOp := by
  refine lp.isCompactOperator_diagonalCLM lp.harmonicSeqLInfty ?_
  rw [Nat.cofinite_eq_atTop]
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine htend.congr fun n ↦ ?_
  rw [lp.harmonicSeqLInfty_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma not_finiteDimensional_l2_nat_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  have horth : Orthonormal ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
    refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
    · rw [lp.norm_single (by norm_num), norm_one]
    · dsimp only
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    simpa [Cardinal.mk_nat] using horth.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- **Positive witness on `ℓ²(ℕ, ℝ)`**: `T = 1 + diag((n + 1)⁻¹)` is a coercive compact
perturbation of the identity; `T` and every finite section `T_n` are invertible with inverse norm
`≤ 1`, every finite-section matrix is positive definite, and the inverse supplements converge to
`T⁻¹` in operator norm. -/
theorem harmonicUnitCompactPert_witness :
    let T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := 1 + harmonicCompactOp
    IsCompactOperator (T - 1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ x, 1 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℝ) ∧
      IsUnit T ∧
      ‖Ring.inverse T‖ ≤ 1 ∧
      (∀ n, IsUnit (T.finiteSection lp.stdRealBasis n) ∧
        ‖Ring.inverse (T.finiteSection lp.stdRealBasis n)‖ ≤ 1 ∧
        (T.finiteSectionMatrix lp.stdRealBasis n).PosDef) ∧
      Tendsto (fun n ↦ (1 - lp.stdRealBasis.finiteProjection n) +
          (lp.stdRealBasis.finiteInclusion n).cornerEmbedding
            (Ring.inverse (T.finiteSection lp.stdRealBasis n)))
        atTop (𝓝 (Ring.inverse T)) := by
  intro T
  have hK : IsCompactOperator (T - 1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
    simpa [T, add_sub_cancel_left] using isCompactOperator_harmonicCompactOp
  have hcoer : ∀ x, 1 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℝ := fun x ↦ by
    have hDnonneg : 0 ≤ ⟪x, harmonicCompactOp x⟫_ℝ := by
      have hpos : ∀ i : ℕ, 0 ≤ x i * (lp.harmonicSeqLInfty i * x i) := fun i ↦ by
        have hi : 0 ≤ lp.harmonicSeqLInfty i := by
          rw [lp.harmonicSeqLInfty_apply]
          positivity
        nlinarith [sq_nonneg (x i)]
      have hsum := lp.hasSum_inner (𝕜 := ℝ) x (harmonicCompactOp x)
      have hsum' : HasSum (fun i : ℕ ↦ x i * (lp.harmonicSeqLInfty i * x i))
          ⟪x, harmonicCompactOp x⟫_ℝ :=
        hsum.congr_fun fun i ↦ by simp [harmonicCompactOp, mul_comm]
      exact hsum'.nonneg hpos
    rw [one_mul, RCLike.re_to_real]
    have hTx : T x = x + harmonicCompactOp x := by simp [T]
    rw [hTx, inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  have hconv := tendsto_ringInverse_finiteSectionSupplement_of_coercive_of_isCompactOperator
    one_pos hcoer hK lp.stdRealBasis
  have hstab := isStableSequence_finiteSection_of_coercive one_pos hcoer lp.stdRealBasis
  refine ⟨hK, hcoer, hconv.2.1, by simpa using hstab.2.2.2, fun n ↦ ?_, hconv.2.2⟩
  obtain ⟨hunit, hnorm⟩ := hconv.1 n
  refine ⟨hunit, by simpa using hnorm, ?_⟩
  have hmat : T.finiteSectionMatrix lp.stdRealBasis n =
      Matrix.diagonal (fun i : Fin (n + 1) ↦ 1 + ((i : ℝ) + 1)⁻¹) := by
    ext i j
    rw [finiteSectionMatrix_apply, Matrix.diagonal_apply]
    simp only [T, add_apply, one_apply_eq_self, harmonicCompactOp, lp.stdRealBasis_apply]
    rw [lp.diagonalCLM_single, inner_add_right, lp.inner_single_left, lp.inner_single_left,
      lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      simp [lp.harmonicSeqLInfty_apply]
    · have hij' : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      simp [hij, hij']
  rw [hmat]
  exact Matrix.PosDef.diagonal fun i ↦ by positivity

/-- **Sharpness of compactness**: on `ℓ²(ℕ, ℝ)`, `T = 2 • 1` is invertible, yet `T - 1 = 1` is not
compact and `‖T.finiteSectionSupplement lp.stdRealBasis n - T‖ ≥ 1` (and
`‖(1 - P_n) + J_n (T_n)⁻¹ J_n† - T⁻¹‖ ≥ 1/2`) for every `n`. -/
theorem twoMulOne_not_tendsto_finiteSectionSupplement_witness :
    let T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := (2 : ℝ) • 1
    IsUnit T ∧
      ¬ IsCompactOperator (T - 1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ n, 1 ≤ ‖T.finiteSectionSupplement lp.stdRealBasis n - T‖) ∧
      ∀ n, (1 / 2 : ℝ) ≤ ‖(1 - lp.stdRealBasis.finiteProjection n) +
        (lp.stdRealBasis.finiteInclusion n).cornerEmbedding
          (Ring.inverse (T.finiteSection lp.stdRealBasis n)) - Ring.inverse T‖ := by
  intro T
  have hTunit : IsUnit T := by
    refine ⟨⟨T, (2⁻¹ : ℝ) • 1, ?_, ?_⟩, rfl⟩ <;>
      · ext x; simp [T, smul_smul]
  have hTinv : Ring.inverse T = (2⁻¹ : ℝ) • 1 := by
    let u : (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)ˣ :=
      ⟨T, (2⁻¹ : ℝ) • 1, by ext x; simp [T, smul_smul], by ext x; simp [T, smul_smul]⟩
    exact Ring.inverse_unit u
  have hnot : ¬ IsCompactOperator (T - 1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
    have hsub : (T - 1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) = 1 := by
      ext x; simp [T, two_smul]
    rw [hsub]
    intro hcomp
    have hfin := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)
      (E := lp (fun _ : ℕ ↦ ℝ) 2)).mp (by simpa [one_def] using hcomp)
    exact not_finiteDimensional_l2_nat_real hfin
  refine ⟨hTunit, hnot, fun n ↦ ?_, fun n ↦ ?_⟩
  · set e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.stdRealBasis (n + 1)
    have henorm : ‖e‖ = 1 := lp.stdRealBasis.orthonormal.1 (n + 1)
    have hPe : lp.stdRealBasis.finiteProjection n e = 0 := by
      simp [e, HilbertBasis.finiteProjection_basis]
    have hval : (T.finiteSectionSupplement lp.stdRealBasis n - T) e = -e := by
      rw [sub_apply, finiteSectionSupplement_eq_proj, add_apply, sub_apply, one_apply_eq_self,
        comp_apply, comp_apply, hPe, map_zero, map_zero, add_zero, sub_zero]
      have hTe : T e = (2 : ℝ) • e := rfl
      rw [hTe, ← one_smul ℝ e]
      simp [two_smul]
    have hle := (T.finiteSectionSupplement lp.stdRealBasis n - T).le_opNorm e
    rwa [hval, norm_neg, henorm, mul_one] at hle
  · set e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.stdRealBasis (n + 1)
    have henorm : ‖e‖ = 1 := lp.stdRealBasis.orthonormal.1 (n + 1)
    have hce : lp.stdRealBasis.coordinateCutoff n e = 0 := by
      ext i
      have hne : (i : ℕ) ≠ n + 1 := by omega
      simp [e, HilbertBasis.repr_self, lp.single_apply, hne]
    have hPe : lp.stdRealBasis.finiteProjection n e = 0 := by
      simp [e, HilbertBasis.finiteProjection_basis]
    have hval : ((1 - lp.stdRealBasis.finiteProjection n) +
        (lp.stdRealBasis.finiteInclusion n).cornerEmbedding
          (Ring.inverse (T.finiteSection lp.stdRealBasis n)) - Ring.inverse T) e =
        (1 / 2 : ℝ) • e := by
      rw [sub_apply, add_apply, sub_apply, one_apply_eq_self, hPe, sub_zero,
        LinearIsometry.cornerEmbedding_apply_apply, HilbertBasis.adjoint_finiteInclusion, hce,
        map_zero, map_zero, add_zero, hTinv, smul_apply, one_apply_eq_self, sub_eq_add_neg,
        ← neg_smul]
      conv_lhs => lhs; rw [← one_smul ℝ e]
      rw [← add_smul]
      congr 1
      norm_num
    have hle := ((1 - lp.stdRealBasis.finiteProjection n) +
        (lp.stdRealBasis.finiteInclusion n).cornerEmbedding
          (Ring.inverse (T.finiteSection lp.stdRealBasis n)) - Ring.inverse T).le_opNorm e
    rw [hval, norm_smul, henorm, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num)] at hle
    exact hle

/-- **Sharpness of invertibility**: on `ℓ²(ℕ, ℝ)`, `T = 1 - rankOne ℝ e₀ e₀` has finite-rank
(hence compact) perturbation `T - 1`, yet `T e₀ = 0`, so `T` is not invertible and every finite
section `T_n` is singular (`¬ IsStableSequence (T.finiteSection lp.stdRealBasis)`). -/
theorem rankOnePert_not_isStableSequence_witness :
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.stdRealBasis 0
    let T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
      1 - InnerProductSpace.rankOne ℝ e0 e0
    IsCompactOperator (T - 1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ¬ IsUnit T ∧
      (∀ n, ¬ IsUnit (T.finiteSection lp.stdRealBasis n)) ∧
      ¬ IsStableSequence (T.finiteSection lp.stdRealBasis) := by
  intro e0 T
  have he0_norm : ‖e0‖ = 1 := lp.stdRealBasis.orthonormal.1 0
  have he0_ne : e0 ≠ 0 := fun h ↦ by simp [h] at he0_norm
  have hK : IsCompactOperator (T - 1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
    have hsub : (T - 1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) =
        -InnerProductSpace.rankOne ℝ e0 e0 := by
      ext x; simp [T]
    rw [hsub]
    refine IsCompactOperator.neg ?_
    have hfin : ((InnerProductSpace.rankOne ℝ e0 e0 :
        lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).HasFiniteRange := by
      refine lp.stdRealBasis.hasFiniteRange_of_apply_eq_zero _ {0} fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by simpa using hi
      have horth : ⟪e0, lp.stdRealBasis i⟫_ℝ = 0 :=
        lp.stdRealBasis.orthonormal.2 (Ne.symm hi0)
      simp [InnerProductSpace.rankOne_apply, horth]
    exact hfin.isCompactOperator
  have hTe0 : T e0 = 0 := by
    simp [T, InnerProductSpace.rankOne_apply, he0_norm]
  have hnotT : ¬ IsUnit T := fun hU ↦ he0_ne <| by
    have h := congrArg (fun S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦ S e0)
      (Ring.inverse_mul_cancel T hU)
    simp only [mul_apply_eq_comp, hTe0, map_zero, one_apply_eq_self] at h
    exact h.symm
  have hsing : ∀ n, ¬ IsUnit (T.finiteSection lp.stdRealBasis n) := fun n hu ↦ by
    let v : EuclideanSpace ℝ (Fin (n + 1)) := PiLp.single 2 0 (1 : ℝ)
    have hv_ne : v ≠ 0 := fun h ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ u 0) h
      simp [v] at this
    have hv_inc : lp.stdRealBasis.finiteInclusion n v = e0 := by
      simp [v, e0]
    have hTv : T.finiteSection lp.stdRealBasis n v = 0 := by
      ext i
      rw [finiteSection_apply, hv_inc, hTe0, map_zero]
      rfl
    have h := congrArg (fun S ↦ S v) (Ring.inverse_mul_cancel _ hu)
    simp only [mul_apply_eq_comp, hTv, map_zero, one_apply_eq_self] at h
    exact hv_ne h.symm
  have hnotstab : ¬ IsStableSequence (T.finiteSection lp.stdRealBasis) := fun h ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp h.eventually_isUnit
    exact hsing N (hN N le_rfl)
  exact ⟨hK, hnotT, hsing, hnotstab⟩

end Witnesses

end ContinuousLinearMap
