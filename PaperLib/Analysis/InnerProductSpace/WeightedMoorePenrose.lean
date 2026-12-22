module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

import PaperLib.Analysis.InnerProductSpace.BlockOperator

/-!
# Weighted Moore–Penrose Pseudoinverses and Schur-Complement Inverses

For a closed-range bounded operator `R : V →L[𝕜] H` and a strictly positive operator
`B : V →L[𝕜] V` (`0 ≤ B` and `IsUnit B`) on complete Hilbert spaces over `RCLike 𝕜`, we construct
the `B`-weighted Moore–Penrose pseudoinverse
`ContinuousLinearMap.weightedMoorePenrose R hR B hB := invSqrt B ∘L (R ∘L invSqrt B)⁺`.
We establish the Penrose, projection, range, kernel, `B`-self-adjointness, uniqueness, and
minimum `B`-norm least-squares properties, together with the Schur-complement inversion identity
`R ∘L Ring.inverse B ∘L R.adjoint = Ring.inverse (W.adjoint ∘L B ∘L W)` for surjective `R`.

## Main declarations

* Construction & characterization: `ContinuousLinearMap.range_comp_invSqrt`,
  `ContinuousLinearMap.isClosed_range_comp_invSqrt`, `ContinuousLinearMap.weightedMoorePenrose`,
  `ContinuousLinearMap.weightedMoorePenrose_def`,
  `ContinuousLinearMap.weightedMoorePenrose_one`.
* Projector, `B`-self-adjointness & uniqueness:
  `ContinuousLinearMap.comp_weightedMoorePenrose_eq_starProjection_range`,
  `ContinuousLinearMap.apply_weightedMoorePenrose_eq_starProjection`,
  `ContinuousLinearMap.apply_weightedMoorePenrose_of_mem_range`,
  `ContinuousLinearMap.comp_weightedMoorePenrose_eq_one_of_surjective`,
  `ContinuousLinearMap.apply_weightedMoorePenrose_of_surjective`,
  `ContinuousLinearMap.weightedMoorePenrose_injective_of_surjective`,
  `ContinuousLinearMap.self_comp_weightedMoorePenrose_comp_self`,
  `ContinuousLinearMap.weightedMoorePenrose_comp_self_comp_weightedMoorePenrose`,
  `ContinuousLinearMap.weightedMoorePenrose_comp_idem`,
  `ContinuousLinearMap.weightedMoorePenrose_apply_of_mem_orthogonal_range`,
  `ContinuousLinearMap.ker_weightedMoorePenrose`,
  `ContinuousLinearMap.ker_weightedMoorePenrose_comp`,
  `ContinuousLinearMap.range_weightedMoorePenrose_comp`,
  `ContinuousLinearMap.range_weightedMoorePenrose`,
  `ContinuousLinearMap.mem_range_weightedMoorePenrose_iff`,
  `ContinuousLinearMap.comp_weightedMoorePenrose_comp_eq_adjoint_comp`,
  `ContinuousLinearMap.inner_weightedMoorePenrose_comp`,
  `ContinuousLinearMap.eq_weightedMoorePenrose_iff`.
* Minimum `B`-norm least-squares:
  `ContinuousLinearMap.weightedMoorePenrose_isLeastSquares`,
  `ContinuousLinearMap.re_inner_weightedMoorePenrose_le_of_isLeastSquares`,
  `ContinuousLinearMap.weightedMoorePenrose_min_weightedNorm`,
  `ContinuousLinearMap.sInf_re_inner_weighted_eq_weightedMoorePenrose`,
  `ContinuousLinearMap.sInf_sqrt_re_inner_weighted_eq_weightedMoorePenrose`,
  `ContinuousLinearMap.eq_weightedMoorePenrose_of_isLeastSquares_of_re_inner_le`,
  `ContinuousLinearMap.existsUnique_minWeightedNorm_leastSquares`.
* Schur-complement inversion identity & finite-dimensional criterion:
  `ContinuousLinearMap.comp_ringInverse_comp_adjoint_comp_weightedMoorePenrose`,
  `ContinuousLinearMap.weightedMoorePenrose_adjoint_comp_comp_ringInverse_comp_adjoint`,
  `ContinuousLinearMap.isStrictlyPositive_comp_ringInverse_comp_adjoint`,
  `ContinuousLinearMap.isStrictlyPositive_weightedMoorePenrose_adjoint_comp`,
  `ContinuousLinearMap.comp_ringInverse_comp_adjoint_eq_ringInverse`,
  `ContinuousLinearMap.weightedMoorePenrose_adjoint_comp_eq_ringInverse`,
  `ContinuousLinearMap.isStrictlyPositive_of_isSelfAdjoint_of_forall_pos`.
* Witnesses: `ContinuousLinearMap.witness_weightedMoorePenrose_finTwo`,
  `ContinuousLinearMap.witness_weightedMoorePenrose_lp`,
  `ContinuousLinearMap.witness_nonStrictlyPositive_diagFinTwo`.

## References

* Xavier Claeys, *A new perspective on the fictitious space lemma*, arXiv:2207.03865 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace InnerProduct lp NNReal

namespace ContinuousLinearMap

section WeightedConstruction

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

section WithRealAlgebra

variable [Algebra ℝ (V →L[𝕜] V)] [IsScalarTower ℝ 𝕜 (V →L[𝕜] V)]

omit [CompleteSpace H] in
/-- Precomposition by `invSqrt B` preserves the range of `R` whenever `B` is strictly positive. -/
theorem range_comp_invSqrt (R : V →L[𝕜] H) {B : V →L[𝕜] V} (hB : IsStrictlyPositive B) :
    (R ∘L invSqrt B).range = R.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨invSqrt B z, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨CFC.sqrt B x, congrArg R (invSqrt_apply_cfcSqrt hB x)⟩

omit [CompleteSpace H] in
/-- Precomposition by `invSqrt B` preserves closedness of the range of `R`. -/
theorem isClosed_range_comp_invSqrt (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    {B : V →L[𝕜] V} (hB : IsStrictlyPositive B) :
    IsClosed ((R ∘L invSqrt B).range : Set H) := by
  rw [range_comp_invSqrt R hB]
  exact hR

private lemma self_comp_invSqrt {B : V →L[𝕜] V} (hB : IsStrictlyPositive B) :
    B ∘L invSqrt B = CFC.sqrt B := by
  calc B ∘L invSqrt B = (CFC.sqrt B ∘L CFC.sqrt B) ∘L invSqrt B := by
        rw [cfcSqrt_comp_cfcSqrt hB.nonneg]
    _ = CFC.sqrt B ∘L (CFC.sqrt B ∘L invSqrt B) := comp_assoc _ _ _
    _ = CFC.sqrt B := by rw [cfcSqrt_comp_invSqrt hB, one_def, comp_id]

private lemma invSqrt_comp_self {B : V →L[𝕜] V} (hB : IsStrictlyPositive B) :
    invSqrt B ∘L B = CFC.sqrt B := by
  calc invSqrt B ∘L B = invSqrt B ∘L (CFC.sqrt B ∘L CFC.sqrt B) := by
        rw [cfcSqrt_comp_cfcSqrt hB.nonneg]
    _ = (invSqrt B ∘L CFC.sqrt B) ∘L CFC.sqrt B := (comp_assoc _ _ _).symm
    _ = CFC.sqrt B := by rw [invSqrt_comp_cfcSqrt hB, one_def, id_comp]

private lemma weighted_adjoint_comm_of_invSqrt_moorePenrose (R : V →L[𝕜] H)
    {B : V →L[𝕜] V} (hB : IsStrictlyPositive B)
    (hRB : IsClosed ((R ∘L invSqrt B).range : Set H)) :
    let W := invSqrt B ∘L (R ∘L invSqrt B).moorePenrose hRB
    B ∘L (W ∘L R) = (W ∘L R).adjoint ∘L B := by
  intro W
  let RB : V →L[𝕜] H := R ∘L invSqrt B
  let Q : V →L[𝕜] V := RB.moorePenrose hRB ∘L RB
  have hQ_adj : Q.adjoint = Q := by
    rw [show Q = RB.kerᗮ.starProjection from
      RB.moorePenrose_comp_eq_starProjection_ker_orthogonal hRB]
    exact (isSelfAdjoint_starProjection RB.kerᗮ).adjoint_eq
  have hWR : W ∘L R = invSqrt B ∘L Q ∘L CFC.sqrt B := by
    calc W ∘L R = invSqrt B ∘L (RB.moorePenrose hRB ∘L R) := by
          simp only [W, RB, comp_assoc]
      _ = invSqrt B ∘L (RB.moorePenrose hRB ∘L (R ∘L (invSqrt B ∘L CFC.sqrt B))) := by
            rw [invSqrt_comp_cfcSqrt hB, one_def, comp_id]
      _ = invSqrt B ∘L Q ∘L CFC.sqrt B := by simp only [Q, RB, comp_assoc]
  have h1 : B ∘L (W ∘L R) = CFC.sqrt B ∘L Q ∘L CFC.sqrt B := by
    rw [hWR, ← comp_assoc B (invSqrt B), self_comp_invSqrt hB, comp_assoc]
  have h2 : (W ∘L R).adjoint ∘L B = CFC.sqrt B ∘L Q ∘L CFC.sqrt B := by
    calc (W ∘L R).adjoint ∘L B
        = (CFC.sqrt B ∘L Q ∘L invSqrt B) ∘L B := by
            simp only [hWR, adjoint_comp, adjoint_cfcSqrt, adjoint_invSqrt, hQ_adj, comp_assoc]
      _ = CFC.sqrt B ∘L Q ∘L (invSqrt B ∘L B) := by simp only [comp_assoc]
      _ = CFC.sqrt B ∘L Q ∘L CFC.sqrt B := by rw [invSqrt_comp_self hB]
  exact h1.trans h2.symm

end WithRealAlgebra

section LocalRealAlgebra

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

/-- The `B`-weighted Moore–Penrose pseudoinverse `R†_B = B⁻¹/² (R B⁻¹/²)⁺` of a closed-range
bounded operator `R : V →L[𝕜] H` with respect to a strictly positive weight `B : V →L[𝕜] V`. -/
@[expose]
def weightedMoorePenrose (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) : H →L[𝕜] V :=
  invSqrt B ∘L (R ∘L invSqrt B).moorePenrose (isClosed_range_comp_invSqrt R hR hB)

/-- `R ∘L R†_B` is the orthogonal projection onto `R.range`. -/
@[simp]
theorem comp_weightedMoorePenrose_eq_starProjection_range (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    [R.range.HasOrthogonalProjection] :
    R ∘L weightedMoorePenrose R hR B hB = R.range.starProjection := by
  let RB : V →L[𝕜] H := R ∘L invSqrt B
  have hrange : RB.range = R.range := range_comp_invSqrt R hB
  have hRB : IsClosed (RB.range : Set H) := hrange ▸ hR
  have : RB.range.HasOrthogonalProjection := by
    rw [hrange]
    infer_instance
  calc R ∘L weightedMoorePenrose R hR B hB
      = (R ∘L invSqrt B) ∘L RB.moorePenrose hRB := by
          simp only [weightedMoorePenrose, RB, comp_assoc]
    _ = RB.range.starProjection := RB.comp_moorePenrose_eq_starProjection_range hRB
    _ = R.range.starProjection := by simp only [hrange]

/-- Pointwise form of `R ∘L R†_B = P_{ran R}`. -/
theorem apply_weightedMoorePenrose_eq_starProjection (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    [R.range.HasOrthogonalProjection] (y : H) :
    R (weightedMoorePenrose R hR B hB y) = R.range.starProjection y :=
  DFunLike.congr_fun (comp_weightedMoorePenrose_eq_starProjection_range R hR B hB) y

/-- On `R.range`, `weightedMoorePenrose R hR B hB` is a right inverse of `R`. -/
theorem apply_weightedMoorePenrose_of_mem_range (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {y : H} (hy : y ∈ R.range) :
    R (weightedMoorePenrose R hR B hB y) = y := by
  have : CompleteSpace R.range := hR.completeSpace_coe
  rw [apply_weightedMoorePenrose_eq_starProjection, Submodule.starProjection_eq_self_iff.mpr hy]

/-- When `R` is surjective, `R ∘L R†_B = 1`. -/
theorem comp_weightedMoorePenrose_eq_one_of_surjective {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    R ∘L weightedMoorePenrose R hR B hB = 1 := by
  ext y
  exact apply_weightedMoorePenrose_of_mem_range R hR B hB ⟨hsurj y |>.choose, (hsurj y).choose_spec⟩

/-- Pointwise right-inverse identity `R (R†_B y) = y` when `R` is surjective. -/
theorem apply_weightedMoorePenrose_of_surjective {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (y : H) :
    R (weightedMoorePenrose R hR B hB y) = y :=
  DFunLike.congr_fun (comp_weightedMoorePenrose_eq_one_of_surjective hR hsurj B hB) y

/-- When `R` is surjective, `weightedMoorePenrose R hR B hB` is injective. -/
theorem weightedMoorePenrose_injective_of_surjective {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    Function.Injective (weightedMoorePenrose R hR B hB) := by
  intro y₁ y₂ h
  have h1 := apply_weightedMoorePenrose_of_surjective hR hsurj B hB y₁
  have h2 := apply_weightedMoorePenrose_of_surjective hR hsurj B hB y₂
  rw [← h1, ← h2, h]

/-- First Penrose generalized-inverse equation: `R ∘L (R†_B ∘L R) = R`. -/
theorem self_comp_weightedMoorePenrose_comp_self (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    R ∘L (weightedMoorePenrose R hR B hB ∘L R) = R := by
  ext x
  exact apply_weightedMoorePenrose_of_mem_range R hR B hB (LinearMap.mem_range_self _ x)

/-- Second Penrose generalized-inverse equation: `R†_B ∘L R ∘L R†_B = R†_B`. -/
theorem weightedMoorePenrose_comp_self_comp_weightedMoorePenrose (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    weightedMoorePenrose R hR B hB ∘L R ∘L weightedMoorePenrose R hR B hB =
      weightedMoorePenrose R hR B hB := by
  let RB : V →L[𝕜] H := R ∘L invSqrt B
  have hRB : IsClosed (RB.range : Set H) := isClosed_range_comp_invSqrt R hR hB
  have hmp : RB.moorePenrose hRB ∘L RB ∘L RB.moorePenrose hRB = RB.moorePenrose hRB :=
    coe_injective (RB.isMoorePenroseInverse_moorePenrose hRB).comp_comp_self'
  calc weightedMoorePenrose R hR B hB ∘L R ∘L weightedMoorePenrose R hR B hB
      = invSqrt B ∘L (RB.moorePenrose hRB ∘L RB ∘L RB.moorePenrose hRB) := by
          simp only [weightedMoorePenrose, RB, comp_assoc]
    _ = weightedMoorePenrose R hR B hB := by rw [hmp]; rfl

/-- `R†_B ∘L R` is idempotent. -/
@[simp]
theorem weightedMoorePenrose_comp_idem (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedMoorePenrose R hR B hB ∘L R) ∘L (weightedMoorePenrose R hR B hB ∘L R) =
      weightedMoorePenrose R hR B hB ∘L R := by
  calc (weightedMoorePenrose R hR B hB ∘L R) ∘L (weightedMoorePenrose R hR B hB ∘L R)
      = (weightedMoorePenrose R hR B hB ∘L R ∘L weightedMoorePenrose R hR B hB) ∘L R := by
          simp only [comp_assoc]
    _ = weightedMoorePenrose R hR B hB ∘L R := by
          rw [weightedMoorePenrose_comp_self_comp_weightedMoorePenrose]

/-- `R†_B` vanishes on `R.rangeᗮ`. -/
theorem weightedMoorePenrose_apply_of_mem_orthogonal_range (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {y : H} (hy : y ∈ R.rangeᗮ) :
    weightedMoorePenrose R hR B hB y = 0 := by
  have hy' : y ∈ (R ∘L invSqrt B).rangeᗮ := by
    rwa [range_comp_invSqrt R hB]
  simp only [weightedMoorePenrose, comp_apply,
    (R ∘L invSqrt B).moorePenrose_apply_of_mem_orthogonal_range _ hy', map_zero]

/-- The kernel of `R†_B` equals `R.rangeᗮ`. -/
@[simp]
theorem ker_weightedMoorePenrose (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedMoorePenrose R hR B hB).ker = R.rangeᗮ := by
  have : CompleteSpace R.range := hR.completeSpace_coe
  ext y
  rw [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hy ↦ ?_, fun hy ↦ weightedMoorePenrose_apply_of_mem_orthogonal_range R hR B hB hy⟩
  have hproj : R.range.starProjection y = 0 := by
    rw [← apply_weightedMoorePenrose_eq_starProjection R hR B hB y, hy, map_zero]
  exact R.range.starProjection_apply_eq_zero_iff.mp hproj

/-- The kernel of `R†_B ∘L R` equals `R.ker`. -/
theorem ker_weightedMoorePenrose_comp (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedMoorePenrose R hR B hB ∘L R).ker = R.ker := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe, comp_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  have hRx : (R ∘L (weightedMoorePenrose R hR B hB ∘L R)) x = 0 := by
    rw [comp_apply, comp_apply, hx, map_zero]
  rwa [self_comp_weightedMoorePenrose_comp_self] at hRx

/-- `B`-self-adjointness of `R†_B ∘L R`: `B ∘L (R†_B ∘L R) = (R†_B ∘L R).adjoint ∘L B`. -/
theorem comp_weightedMoorePenrose_comp_eq_adjoint_comp (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    B ∘L (weightedMoorePenrose R hR B hB ∘L R) =
      (weightedMoorePenrose R hR B hB ∘L R).adjoint ∘L B :=
  weighted_adjoint_comm_of_invSqrt_moorePenrose R hB (isClosed_range_comp_invSqrt R hR hB)

/-- `B`-inner-product symmetry of `R†_B ∘L R`: `⟪B (R†_B (R x)), y⟫ = ⟪B x, R†_B (R y)⟫`. -/
theorem inner_weightedMoorePenrose_comp (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (x y : V) :
    ⟪B (weightedMoorePenrose R hR B hB (R x)), y⟫_𝕜 =
      ⟪B x, weightedMoorePenrose R hR B hB (R y)⟫_𝕜 := by
  have h := DFunLike.congr_fun (comp_weightedMoorePenrose_comp_eq_adjoint_comp R hR B hB) x
  calc ⟪B (weightedMoorePenrose R hR B hB (R x)), y⟫_𝕜
      = ⟪((weightedMoorePenrose R hR B hB ∘L R).adjoint ∘L B) x, y⟫_𝕜 := by
          simpa only [comp_apply] using congrArg (fun z ↦ ⟪z, y⟫_𝕜) h
    _ = ⟪B x, weightedMoorePenrose R hR B hB (R y)⟫_𝕜 := by
          rw [comp_apply, adjoint_inner_left]; rfl

/-- **Uniqueness of the weighted Moore–Penrose pseudoinverse.** Any bounded operator `U : H →L[𝕜] V`
satisfying `R ∘L U = P_{ran R}`, `U ∘L R ∘L U = U`, and `B ∘L (U ∘L R) = (U ∘L R).adjoint ∘L B`
equals `R†_B`. -/
theorem eq_weightedMoorePenrose_iff (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (U : H →L[𝕜] V) :
    (∀ [R.range.HasOrthogonalProjection], R ∘L U = R.range.starProjection) ∧
        U ∘L R ∘L U = U ∧ B ∘L (U ∘L R) = (U ∘L R).adjoint ∘L B ↔
      U = weightedMoorePenrose R hR B hB := by
  have : CompleteSpace R.range := hR.completeSpace_coe
  refine ⟨?_, ?_⟩
  · rintro ⟨hRU, hURU, hBUR⟩
    let RB : V →L[𝕜] H := R ∘L invSqrt B
    have hrange : RB.range = R.range := range_comp_invSqrt R hB
    have hRB : IsClosed (RB.range : Set H) := hrange ▸ hR
    let U₀ : H →L[𝕜] V := CFC.sqrt B ∘L U
    have hRBU₀ : RB ∘L U₀ = RB.range.starProjection := by
      calc RB ∘L U₀ = R ∘L (invSqrt B ∘L CFC.sqrt B) ∘L U := by simp only [RB, U₀, comp_assoc]
        _ = R ∘L U := by rw [invSqrt_comp_cfcSqrt hB, one_def, id_comp]
        _ = R.range.starProjection := hRU
        _ = RB.range.starProjection := by simp only [hrange]
    have h1 : RB ∘L U₀ ∘L RB = RB := by
      ext x
      have : CompleteSpace RB.range := hRB.completeSpace_coe
      simpa only [← comp_assoc, comp_apply, hRBU₀] using
        Submodule.starProjection_eq_self_iff.mpr (show RB x ∈ RB.range from ⟨x, rfl⟩)
    have h2 : U₀ ∘L RB ∘L U₀ = U₀ := by
      calc U₀ ∘L RB ∘L U₀
          = CFC.sqrt B ∘L (U ∘L R ∘L (invSqrt B ∘L CFC.sqrt B) ∘L U) := by
              simp only [U₀, RB, comp_assoc]
        _ = CFC.sqrt B ∘L (U ∘L R ∘L U) := by rw [invSqrt_comp_cfcSqrt hB, one_def, id_comp]
        _ = U₀ := by rw [hURU]
    have h3 : (RB ∘L U₀ : H →ₗ[𝕜] H).IsSymmetric := by
      have : CompleteSpace RB.range := hRB.completeSpace_coe
      rw [show ((RB ∘L U₀ : H →L[𝕜] H) : H →ₗ[𝕜] H) =
        (RB.range.starProjection : H →ₗ[𝕜] H) from congrArg toLinearMap hRBU₀]
      exact RB.range.starProjection_isSymmetric
    have hU₀RB_adj : (U₀ ∘L RB).adjoint = U₀ ∘L RB := by
      calc (U₀ ∘L RB).adjoint
          = (CFC.sqrt B ∘L (U ∘L R) ∘L invSqrt B).adjoint := by simp only [U₀, RB, comp_assoc]
        _ = invSqrt B ∘L ((U ∘L R).adjoint ∘L CFC.sqrt B) := by
              rw [adjoint_comp, adjoint_comp, adjoint_invSqrt, adjoint_cfcSqrt, comp_assoc]
        _ = invSqrt B ∘L ((U ∘L R).adjoint ∘L (B ∘L invSqrt B)) := by rw [self_comp_invSqrt hB]
        _ = invSqrt B ∘L ((U ∘L R).adjoint ∘L B) ∘L invSqrt B := by simp only [comp_assoc]
        _ = invSqrt B ∘L (B ∘L (U ∘L R)) ∘L invSqrt B := by rw [hBUR]
        _ = (invSqrt B ∘L B) ∘L (U ∘L R) ∘L invSqrt B := by simp only [comp_assoc]
        _ = U₀ ∘L RB := by
              rw [invSqrt_comp_self hB]
              simp only [U₀, RB, comp_assoc]
    have h4 : (U₀ ∘L RB : V →ₗ[𝕜] V).IsSymmetric :=
      (eq_adjoint_iff (U₀ ∘L RB) (U₀ ∘L RB)).mp hU₀RB_adj.symm
    have hmp : LinearMap.IsMoorePenroseInverse (RB : V →ₗ[𝕜] H) (U₀ : H →ₗ[𝕜] V) :=
      ⟨congrArg toLinearMap h1, congrArg toLinearMap h2, h3, h4⟩
    have hU₀_eq : U₀ = RB.moorePenrose hRB :=
      (RB.eq_moorePenrose_iff_isMoorePenroseInverse hRB U₀).mp hmp
    calc U = (invSqrt B ∘L CFC.sqrt B) ∘L U := by rw [invSqrt_comp_cfcSqrt hB, one_def, id_comp]
      _ = invSqrt B ∘L U₀ := by simp only [U₀, comp_assoc]
      _ = invSqrt B ∘L RB.moorePenrose hRB := by rw [hU₀_eq]
      _ = weightedMoorePenrose R hR B hB := rfl
  · rintro rfl
    exact ⟨fun {_} ↦ comp_weightedMoorePenrose_eq_starProjection_range R hR B hB,
      weightedMoorePenrose_comp_self_comp_weightedMoorePenrose R hR B hB,
      comp_weightedMoorePenrose_comp_eq_adjoint_comp R hR B hB⟩

end LocalRealAlgebra

/-- Definitional formula `weightedMoorePenrose R hR B hB = invSqrt B ∘L (R ∘L invSqrt B)⁺` for
any compatible `[Algebra ℝ (V →L[𝕜] V)]` structure. -/
theorem weightedMoorePenrose_def [Algebra ℝ (V →L[𝕜] V)] [IsScalarTower ℝ 𝕜 (V →L[𝕜] V)]
    (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    (hRB : IsClosed ((R ∘L invSqrt B).range : Set H)) :
    weightedMoorePenrose R hR B hB = invSqrt B ∘L (R ∘L invSqrt B).moorePenrose hRB := by
  symm
  let RB : V →L[𝕜] H := R ∘L invSqrt B
  have hrange : RB.range = R.range := range_comp_invSqrt R hB
  let W : H →L[𝕜] V := invSqrt B ∘L RB.moorePenrose hRB
  refine (eq_weightedMoorePenrose_iff R hR B hB W).mp ⟨?_, ?_, ?_⟩
  · intro _
    have : RB.range.HasOrthogonalProjection := by
      rw [hrange]
      infer_instance
    calc R ∘L W = RB ∘L RB.moorePenrose hRB := by simp only [W, RB, comp_assoc]
      _ = RB.range.starProjection := RB.comp_moorePenrose_eq_starProjection_range hRB
      _ = R.range.starProjection := by simp only [hrange]
  · have hmp : RB.moorePenrose hRB ∘L RB ∘L RB.moorePenrose hRB = RB.moorePenrose hRB :=
      coe_injective (RB.isMoorePenroseInverse_moorePenrose hRB).comp_comp_self'
    calc W ∘L R ∘L W = invSqrt B ∘L (RB.moorePenrose hRB ∘L RB ∘L RB.moorePenrose hRB) := by
          simp only [W, RB, comp_assoc]
      _ = W := by rw [hmp]
  · exact weighted_adjoint_comm_of_invSqrt_moorePenrose R hB hRB

section LocalRealAlgebraPost

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

/-- For the identity weight `B = 1`, `weightedMoorePenrose` reduces to `moorePenrose`. -/
@[simp]
theorem weightedMoorePenrose_one (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (h1 : IsStrictlyPositive (1 : V →L[𝕜] V)) :
    weightedMoorePenrose R hR 1 h1 = R.moorePenrose hR := by
  symm
  refine (eq_weightedMoorePenrose_iff R hR 1 h1 (R.moorePenrose hR)).mp ⟨?_, ?_, ?_⟩
  · intro _
    exact R.comp_moorePenrose_eq_starProjection_range hR
  · exact coe_injective (R.isMoorePenroseInverse_moorePenrose hR).comp_comp_self'
  · have hsym : (R.moorePenrose hR ∘L R).adjoint = R.moorePenrose hR ∘L R := by
      rw [R.moorePenrose_comp_eq_starProjection_ker_orthogonal hR]
      exact (isSelfAdjoint_starProjection R.kerᗮ).adjoint_eq
    rw [one_def, id_comp, comp_id, hsym]

/-- The ranges of `R†_B ∘L R` and `R†_B` coincide. -/
theorem range_weightedMoorePenrose_comp (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedMoorePenrose R hR B hB ∘L R).range = (weightedMoorePenrose R hR B hB).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨R x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨weightedMoorePenrose R hR B hB y, ?_⟩
    simpa only [coe_coe, comp_apply] using DFunLike.congr_fun
      (weightedMoorePenrose_comp_self_comp_weightedMoorePenrose R hR B hB) y

/-- The range of `R†_B` is the preimage of `R.kerᗮ` under `B`. -/
theorem range_weightedMoorePenrose (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedMoorePenrose R hR B hB).range = Submodule.comap (B : V →ₗ[𝕜] V) R.kerᗮ := by
  let RB : V →L[𝕜] H := R ∘L invSqrt B
  have hRB : IsClosed (RB.range : Set H) := isClosed_range_comp_invSqrt R hR hB
  ext x
  rw [Submodule.mem_comap, LinearMap.mem_range]
  simp only [coe_coe, weightedMoorePenrose_def R hR B hB hRB, comp_apply,
    Submodule.mem_orthogonal']
  constructor
  · rintro ⟨y, rfl⟩ u hu
    have huRB : CFC.sqrt B u ∈ RB.ker := by
      rw [LinearMap.mem_ker, coe_coe, show RB (CFC.sqrt B u) = R u from by
        simp only [RB, comp_apply, invSqrt_apply_cfcSqrt hB]]
      exact hu
    have hmem : RB.moorePenrose hRB y ∈ RB.kerᗮ := RB.moorePenrose_apply_mem_ker_orthogonal hRB y
    have horth := (Submodule.mem_orthogonal' RB.ker _).mp hmem (CFC.sqrt B u) huRB
    calc ⟪B (invSqrt B (RB.moorePenrose hRB y)), u⟫_𝕜
        = ⟪invSqrt B (RB.moorePenrose hRB y), B u⟫_𝕜 := by
            rw [← hB.nonneg.isSelfAdjoint.adjoint_eq, adjoint_inner_left,
              hB.nonneg.isSelfAdjoint.adjoint_eq]
      _ = ⟪CFC.sqrt B (invSqrt B (RB.moorePenrose hRB y)), CFC.sqrt B u⟫_𝕜 :=
            inner_apply_eq_inner_cfcSqrt hB.nonneg _ u
      _ = ⟪RB.moorePenrose hRB y, CFC.sqrt B u⟫_𝕜 := by rw [cfcSqrt_apply_invSqrt hB]
      _ = 0 := horth
  · intro hx
    have hmem : CFC.sqrt B x ∈ RB.kerᗮ := by
      rw [Submodule.mem_orthogonal']
      intro z hz
      have hRz : R (invSqrt B z) = 0 := by
        simpa only [RB, LinearMap.mem_ker, coe_coe, comp_apply] using hz
      have hperp := hx (invSqrt B z) hRz
      calc ⟪CFC.sqrt B x, z⟫_𝕜
          = ⟪CFC.sqrt B x, CFC.sqrt B (invSqrt B z)⟫_𝕜 := by rw [cfcSqrt_apply_invSqrt hB]
        _ = ⟪x, B (invSqrt B z)⟫_𝕜 := (inner_apply_eq_inner_cfcSqrt hB.nonneg _ _).symm
        _ = ⟪B x, invSqrt B z⟫_𝕜 := by
              rw [← hB.nonneg.isSelfAdjoint.adjoint_eq, adjoint_inner_right,
                hB.nonneg.isSelfAdjoint.adjoint_eq]
        _ = 0 := hperp
    rw [← RB.range_moorePenrose hRB] at hmem
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, ?_⟩
    calc invSqrt B ((R ∘L invSqrt B).moorePenrose hRB y)
        = invSqrt B (RB.moorePenrose hRB y) := rfl
      _ = invSqrt B (CFC.sqrt B x) := congrArg (invSqrt B) hy
      _ = x := invSqrt_apply_cfcSqrt hB x

/-- Membership criterion for the range of `R†_B`: `x ∈ (R†_B).range ↔ B x ∈ R.kerᗮ`. -/
theorem mem_range_weightedMoorePenrose_iff (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (x : V) :
    x ∈ (weightedMoorePenrose R hR B hB).range ↔ B x ∈ R.kerᗮ := by
  rw [range_weightedMoorePenrose R hR B hB, Submodule.mem_comap]
  rfl

/-! ### Minimum `B`-Norm Least-Squares Characterization -/

/-- `R†_B y` is a least-squares minimizer of `z ↦ ‖R z - y‖`. -/
theorem weightedMoorePenrose_isLeastSquares (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (y : H) (z : V) :
    ‖R (weightedMoorePenrose R hR B hB y) - y‖ ≤ ‖R z - y‖ := by
  have : CompleteSpace R.range := hR.completeSpace_coe
  exact (R.norm_sub_le_iff_apply_eq_starProjection
    (weightedMoorePenrose R hR B hB y) y).mpr
      (apply_weightedMoorePenrose_eq_starProjection R hR B hB y) z

private lemma re_inner_B_eq_norm_cfcSqrt_sq {B : V →L[𝕜] V} (hB : 0 ≤ B) (x : V) :
    RCLike.re ⟪B x, x⟫_𝕜 = ‖CFC.sqrt B x‖ ^ 2 := by
  have hBsa : B.adjoint = B := (nonneg_iff_isPositive.mp hB).isSelfAdjoint.adjoint_eq
  rw [← hBsa, adjoint_inner_left, hBsa, inner_apply_eq_inner_cfcSqrt hB,
    norm_sq_eq_re_inner (𝕜 := 𝕜)]

private lemma re_inner_B_sub_weightedMoorePenrose_eq (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {x : V} {y : H} (hx : ∀ z : V, ‖R x - y‖ ≤ ‖R z - y‖) :
    RCLike.re ⟪B x, x⟫_𝕜 =
      RCLike.re ⟪B (weightedMoorePenrose R hR B hB y), weightedMoorePenrose R hR B hB y⟫_𝕜 +
        RCLike.re ⟪B (x - weightedMoorePenrose R hR B hB y),
          x - weightedMoorePenrose R hR B hB y⟫_𝕜 := by
  let RB : V →L[𝕜] H := R ∘L invSqrt B
  have hrange : RB.range = R.range := range_comp_invSqrt R hB
  have hRB : IsClosed (RB.range : Set H) := hrange ▸ hR
  have : CompleteSpace R.range := hR.completeSpace_coe
  have : CompleteSpace RB.range := hRB.completeSpace_coe
  have hx' : ∀ w : V, ‖RB (CFC.sqrt B x) - y‖ ≤ ‖RB w - y‖ := fun w ↦ by
    have hz := hx (invSqrt B w)
    simpa only [RB, comp_apply, invSqrt_apply_cfcSqrt hB] using hz
  have hproj : RB (CFC.sqrt B x) = RB.range.starProjection y :=
    (RB.norm_sub_le_iff_apply_eq_starProjection (CFC.sqrt B x) y).mp hx'
  have hker : CFC.sqrt B (x - weightedMoorePenrose R hR B hB y) ∈ RB.ker := by
    simp only [LinearMap.mem_ker, coe_coe, map_sub,
      weightedMoorePenrose_def R hR B hB hRB, comp_apply, cfcSqrt_apply_invSqrt hB]
    rw [hproj, RB.apply_moorePenrose_eq_starProjection hRB y, sub_self]
  have horth : ⟪RB.moorePenrose hRB y, CFC.sqrt B (x - weightedMoorePenrose R hR B hB y)⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal' RB.ker _).mp (RB.moorePenrose_apply_mem_ker_orthogonal hRB y) _ hker
  have hadd : CFC.sqrt B x = RB.moorePenrose hRB y +
      CFC.sqrt B (x - weightedMoorePenrose R hR B hB y) := by
    rw [map_sub, show weightedMoorePenrose R hR B hB = invSqrt B ∘L RB.moorePenrose hRB from
      weightedMoorePenrose_def R hR B hB hRB, comp_apply, cfcSqrt_apply_invSqrt hB,
      add_sub_cancel]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← hadd] at hpyth
  have hwt : CFC.sqrt B (weightedMoorePenrose R hR B hB y) = RB.moorePenrose hRB y := by
    rw [weightedMoorePenrose_def R hR B hB hRB, comp_apply, cfcSqrt_apply_invSqrt hB]
  rw [re_inner_B_eq_norm_cfcSqrt_sq hB.nonneg x,
    re_inner_B_eq_norm_cfcSqrt_sq hB.nonneg (weightedMoorePenrose R hR B hB y),
    re_inner_B_eq_norm_cfcSqrt_sq hB.nonneg (x - weightedMoorePenrose R hR B hB y), hwt]
  simpa only [sq] using hpyth

/-- Every least-squares solution `x` of `R x ≈ y` has `B`-quadratic form at least that of
`R†_B y`. -/
theorem re_inner_weightedMoorePenrose_le_of_isLeastSquares (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {x : V} {y : H} (hx : ∀ z : V, ‖R x - y‖ ≤ ‖R z - y‖) :
    RCLike.re ⟪B (weightedMoorePenrose R hR B hB y), weightedMoorePenrose R hR B hB y⟫_𝕜 ≤
      RCLike.re ⟪B x, x⟫_𝕜 := by
  have hpyth := re_inner_B_sub_weightedMoorePenrose_eq R hR B hB hx
  have hnonneg : 0 ≤ RCLike.re ⟪B (x - weightedMoorePenrose R hR B hB y),
      x - weightedMoorePenrose R hR B hB y⟫_𝕜 := by
    have hpos := nonneg_iff_isPositive.mp hB.nonneg
    simpa only [reApplyInnerSelf_apply] using hpos.2 (x - weightedMoorePenrose R hR B hB y)
  linarith

/-- If `R x = y`, then `R†_B y` has minimal `B`-quadratic form:
`Re ⟪B (R†_B y), R†_B y⟫ ≤ Re ⟪B x, x⟫`. -/
theorem weightedMoorePenrose_min_weightedNorm (R : V →L[𝕜] H) (hR : IsClosed (R.range : Set H))
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) {x : V} {y : H} (hx : R x = y) :
    RCLike.re ⟪B (weightedMoorePenrose R hR B hB y), weightedMoorePenrose R hR B hB y⟫_𝕜 ≤
      RCLike.re ⟪B x, x⟫_𝕜 :=
  re_inner_weightedMoorePenrose_le_of_isLeastSquares R hR B hB fun z ↦ by
    rw [hx, sub_self, norm_zero]
    exact norm_nonneg _

/-- Exact infimum formula on `R ⁻¹' {y}` for `y ∈ R.range`:
`inf {Re ⟪B x, x⟫ | R x = y} = Re ⟪B (R†_B y), R†_B y⟫`. -/
theorem sInf_re_inner_weighted_eq_weightedMoorePenrose (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {y : H} (hy : y ∈ R.range) :
    sInf ((fun x : V ↦ RCLike.re ⟪B x, x⟫_𝕜) '' (R ⁻¹' {y})) =
      RCLike.re ⟪B (weightedMoorePenrose R hR B hB y), weightedMoorePenrose R hR B hB y⟫_𝕜 := by
  have hmem : weightedMoorePenrose R hR B hB y ∈ R ⁻¹' {y} :=
    apply_weightedMoorePenrose_of_mem_range R hR B hB hy
  refine le_antisymm (csInf_le ⟨0, by
      rintro _ ⟨x, -, rfl⟩
      exact (nonneg_iff_isPositive.mp hB.nonneg).re_inner_nonneg_left x⟩ ⟨_, hmem, rfl⟩) ?_
  refine le_csInf ⟨_, _, hmem, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact weightedMoorePenrose_min_weightedNorm R hR B hB hx

/-- Exact `B`-norm infimum formula on `R ⁻¹' {y}` for `y ∈ R.range`:
`inf {‖x‖_B | R x = y} = ‖R†_B y‖_B`. -/
theorem sInf_sqrt_re_inner_weighted_eq_weightedMoorePenrose (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {y : H} (hy : y ∈ R.range) :
    sInf ((fun x : V ↦ Real.sqrt (RCLike.re ⟪B x, x⟫_𝕜)) '' (R ⁻¹' {y})) =
      Real.sqrt (RCLike.re ⟪B (weightedMoorePenrose R hR B hB y),
        weightedMoorePenrose R hR B hB y⟫_𝕜) := by
  have hmem : weightedMoorePenrose R hR B hB y ∈ R ⁻¹' {y} :=
    apply_weightedMoorePenrose_of_mem_range R hR B hB hy
  refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; exact Real.sqrt_nonneg _⟩
    ⟨_, hmem, rfl⟩) ?_
  refine le_csInf ⟨_, _, hmem, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Real.sqrt_le_sqrt (weightedMoorePenrose_min_weightedNorm R hR B hB hx)

/-- Any least-squares solution with `B`-quadratic form at most that of `R†_B y` equals
`R†_B y`. -/
theorem eq_weightedMoorePenrose_of_isLeastSquares_of_re_inner_le (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {x : V} {y : H} (hx : ∀ z : V, ‖R x - y‖ ≤ ‖R z - y‖)
    (hle : RCLike.re ⟪B x, x⟫_𝕜 ≤
      RCLike.re ⟪B (weightedMoorePenrose R hR B hB y), weightedMoorePenrose R hR B hB y⟫_𝕜) :
    x = weightedMoorePenrose R hR B hB y := by
  have hpyth := re_inner_B_sub_weightedMoorePenrose_eq R hR B hB hx
  obtain ⟨_, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hB
  have hdiff_le : RCLike.re ⟪B (x - weightedMoorePenrose R hR B hB y),
      x - weightedMoorePenrose R hR B hB y⟫_𝕜 ≤ 0 := by linarith
  have hnorm_sq : c * ‖x - weightedMoorePenrose R hR B hB y‖ ^ 2 ≤ 0 := by
    have hre := hcoer (x - weightedMoorePenrose R hR B hB y)
    rw [inner_re_symm] at hre
    exact hre.trans hdiff_le
  have hsq0 : ‖x - weightedMoorePenrose R hR B hB y‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖x - weightedMoorePenrose R hR B hB y‖]
  have hn0 : ‖x - weightedMoorePenrose R hR B hB y‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

/-- `R†_B y` is the unique minimum-`B`-norm least-squares solution to `R x ≈ y`. -/
theorem existsUnique_minWeightedNorm_leastSquares (R : V →L[𝕜] H)
    (hR : IsClosed (R.range : Set H)) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (y : H) :
    ∃! x : V, (∀ z : V, ‖R x - y‖ ≤ ‖R z - y‖) ∧
      ∀ x' : V, (∀ z : V, ‖R x' - y‖ ≤ ‖R z - y‖) →
        RCLike.re ⟪B x, x⟫_𝕜 ≤ RCLike.re ⟪B x', x'⟫_𝕜 :=
  ⟨weightedMoorePenrose R hR B hB y,
    ⟨weightedMoorePenrose_isLeastSquares R hR B hB y,
      fun _ hx' ↦ re_inner_weightedMoorePenrose_le_of_isLeastSquares R hR B hB hx'⟩,
    fun _ ⟨hx, hmin⟩ ↦ eq_weightedMoorePenrose_of_isLeastSquares_of_re_inner_le R hR B hB hx
      (hmin _ (weightedMoorePenrose_isLeastSquares R hR B hB y))⟩

/-! ### Schur-Complement Inversion Formula -/

/-- When `R` is surjective and `B` is strictly positive,
`(R ∘L Ring.inverse B ∘L R.adjoint) ∘L ((R†_B).adjoint ∘L B ∘L R†_B) = 1`. -/
theorem comp_ringInverse_comp_adjoint_comp_weightedMoorePenrose {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (R ∘L Ring.inverse B ∘L R.adjoint) ∘L
        ((weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L weightedMoorePenrose R hR B hB) = 1 := by
  let W := weightedMoorePenrose R hR B hB
  have hRW : R ∘L W = 1 := comp_weightedMoorePenrose_eq_one_of_surjective hR hsurj B hB
  have hBW : (W ∘L R).adjoint ∘L B = B ∘L (W ∘L R) :=
    (comp_weightedMoorePenrose_comp_eq_adjoint_comp R hR B hB).symm
  have hBinvB : Ring.inverse B ∘L B = 1 := Ring.inverse_mul_cancel B hB.isUnit
  calc (R ∘L Ring.inverse B ∘L R.adjoint) ∘L (W.adjoint ∘L B ∘L W)
      = R ∘L Ring.inverse B ∘L ((W ∘L R).adjoint ∘L B) ∘L W := by
          simp only [adjoint_comp, comp_assoc]
    _ = R ∘L (Ring.inverse B ∘L B) ∘L (W ∘L R) ∘L W := by
          rw [hBW]; simp only [comp_assoc]
    _ = (R ∘L W) ∘L (R ∘L W) := by
          rw [hBinvB, one_def, id_comp]; simp only [comp_assoc]
    _ = 1 := by rw [hRW, one_def, comp_id]

private lemma isSelfAdjoint_comp_ringInverse_comp_adjoint {R : V →L[𝕜] H}
    {B : V →L[𝕜] V} (hB : IsStrictlyPositive B) :
    IsSelfAdjoint (R ∘L Ring.inverse B ∘L R.adjoint) := by
  have hBinv_sa : (Ring.inverse B).adjoint = Ring.inverse B :=
    (nonneg_iff_isPositive.mp hB.ringInverse.nonneg).isSelfAdjoint.adjoint_eq
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint, hBinv_sa, comp_assoc]

private lemma isSelfAdjoint_weightedMoorePenrose_adjoint_comp {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) {B : V →L[𝕜] V} (hB : IsStrictlyPositive B) :
    IsSelfAdjoint ((weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L
      weightedMoorePenrose R hR B hB) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint,
    hB.nonneg.isSelfAdjoint.adjoint_eq, comp_assoc]

/-- Reverse inverse identity for surjective `R` and strictly positive `B`:
`((R†_B).adjoint ∘L B ∘L R†_B) ∘L (R ∘L Ring.inverse B ∘L R.adjoint) = 1`. -/
theorem weightedMoorePenrose_adjoint_comp_comp_ringInverse_comp_adjoint {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    ((weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L weightedMoorePenrose R hR B hB) ∘L
        (R ∘L Ring.inverse B ∘L R.adjoint) = 1 := by
  have hmul := congrArg adjoint
    (comp_ringInverse_comp_adjoint_comp_weightedMoorePenrose hR hsurj B hB)
  rw [adjoint_comp, isSelfAdjoint_comp_ringInverse_comp_adjoint hB |>.adjoint_eq,
    isSelfAdjoint_weightedMoorePenrose_adjoint_comp hR hB |>.adjoint_eq, adjoint_one] at hmul
  exact hmul

/-- For surjective `R` and strictly positive `B`, `R ∘L Ring.inverse B ∘L R.adjoint` is strictly
positive. -/
theorem isStrictlyPositive_comp_ringInverse_comp_adjoint {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive (R ∘L Ring.inverse B ∘L R.adjoint) := by
  let M : H →L[𝕜] H := R ∘L Ring.inverse B ∘L R.adjoint
  let S : H →L[𝕜] H :=
    (weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L weightedMoorePenrose R hR B hB
  have hunit : IsUnit M :=
    ⟨⟨M, S, comp_ringInverse_comp_adjoint_comp_weightedMoorePenrose hR hsurj B hB,
      weightedMoorePenrose_adjoint_comp_comp_ringInverse_comp_adjoint hR hsurj B hB⟩, rfl⟩
  have hpos : 0 ≤ M := by
    have hM_eq : M = (R ∘L invSqrt B) ∘L (R ∘L invSqrt B).adjoint := by
      rw [adjoint_comp, adjoint_invSqrt, ← comp_assoc (R ∘L invSqrt B),
        comp_assoc R (invSqrt B), invSqrt_comp_invSqrt_eq_inv hB]
      rfl
    rw [hM_eq, nonneg_iff_isPositive]
    exact isPositive_self_comp_adjoint _
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hpos, hunit⟩

/-- For surjective `R` and strictly positive `B`, `(R†_B).adjoint ∘L B ∘L R†_B` is strictly
positive. -/
theorem isStrictlyPositive_weightedMoorePenrose_adjoint_comp {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    IsStrictlyPositive ((weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L
      weightedMoorePenrose R hR B hB) := by
  let M : H →L[𝕜] H := R ∘L Ring.inverse B ∘L R.adjoint
  let S : H →L[𝕜] H :=
    (weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L weightedMoorePenrose R hR B hB
  have hunit : IsUnit S :=
    ⟨⟨S, M, weightedMoorePenrose_adjoint_comp_comp_ringInverse_comp_adjoint hR hsurj B hB,
      comp_ringInverse_comp_adjoint_comp_weightedMoorePenrose hR hsurj B hB⟩, rfl⟩
  have hpos : 0 ≤ S := by
    have hS_eq : S = (CFC.sqrt B ∘L weightedMoorePenrose R hR B hB).adjoint ∘L
        (CFC.sqrt B ∘L weightedMoorePenrose R hR B hB) := by
      calc S = (weightedMoorePenrose R hR B hB).adjoint ∘L
              ((CFC.sqrt B ∘L CFC.sqrt B) ∘L weightedMoorePenrose R hR B hB) := by
            simp only [S, cfcSqrt_comp_cfcSqrt hB.nonneg]
        _ = ((weightedMoorePenrose R hR B hB).adjoint ∘L (CFC.sqrt B).adjoint) ∘L
              (CFC.sqrt B ∘L weightedMoorePenrose R hR B hB) := by
            rw [adjoint_cfcSqrt]; simp only [comp_assoc]
        _ = (CFC.sqrt B ∘L weightedMoorePenrose R hR B hB).adjoint ∘L
              (CFC.sqrt B ∘L weightedMoorePenrose R hR B hB) := by
            rw [adjoint_comp]
    rw [hS_eq, nonneg_iff_isPositive]
    exact isPositive_adjoint_comp_self _
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hpos, hunit⟩

/-- Schur-complement inversion formula:
`R ∘L Ring.inverse B ∘L R.adjoint = Ring.inverse ((R†_B).adjoint ∘L B ∘L R†_B)`. -/
theorem comp_ringInverse_comp_adjoint_eq_ringInverse {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    R ∘L Ring.inverse B ∘L R.adjoint =
      Ring.inverse ((weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L
        weightedMoorePenrose R hR B hB) := by
  let M : H →L[𝕜] H := R ∘L Ring.inverse B ∘L R.adjoint
  let S : H →L[𝕜] H :=
    (weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L weightedMoorePenrose R hR B hB
  have hMS : M * S = 1 := comp_ringInverse_comp_adjoint_comp_weightedMoorePenrose hR hsurj B hB
  have hSunit : IsUnit S :=
    (isStrictlyPositive_weightedMoorePenrose_adjoint_comp hR hsurj B hB).isUnit
  calc M = M * (S * Ring.inverse S) := by rw [Ring.mul_inverse_cancel S hSunit, mul_one]
    _ = (M * S) * Ring.inverse S := (mul_assoc _ _ _).symm
    _ = Ring.inverse S := by rw [hMS, one_mul]

/-- Dual Schur-complement inversion formula:
`(R†_B).adjoint ∘L B ∘L R†_B = Ring.inverse (R ∘L Ring.inverse B ∘L R.adjoint)`. -/
theorem weightedMoorePenrose_adjoint_comp_eq_ringInverse {R : V →L[𝕜] H}
    (hR : IsClosed (R.range : Set H)) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    (weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L weightedMoorePenrose R hR B hB =
      Ring.inverse (R ∘L Ring.inverse B ∘L R.adjoint) := by
  let M : H →L[𝕜] H := R ∘L Ring.inverse B ∘L R.adjoint
  let S : H →L[𝕜] H :=
    (weightedMoorePenrose R hR B hB).adjoint ∘L B ∘L weightedMoorePenrose R hR B hB
  have hSM : S * M = 1 :=
    weightedMoorePenrose_adjoint_comp_comp_ringInverse_comp_adjoint hR hsurj B hB
  have hMunit : IsUnit M :=
    (isStrictlyPositive_comp_ringInverse_comp_adjoint hR hsurj B hB).isUnit
  calc S = S * (M * Ring.inverse M) := by rw [Ring.mul_inverse_cancel M hMunit, mul_one]
    _ = (S * M) * Ring.inverse M := (mul_assoc _ _ _).symm
    _ = Ring.inverse M := by rw [hSM, one_mul]

/-- In finite dimension, a self-adjoint operator that is pointwise positive definite
(`∀ v ≠ 0, 0 < RCLike.re ⟪B v, v⟫_𝕜`) is strictly positive (`IsStrictlyPositive B`). -/
theorem isStrictlyPositive_of_isSelfAdjoint_of_forall_pos [FiniteDimensional 𝕜 V]
    {B : V →L[𝕜] V} (hB : IsSelfAdjoint B)
    (hpos : ∀ v : V, v ≠ 0 → 0 < RCLike.re ⟪B v, v⟫_𝕜) :
    IsStrictlyPositive B := by
  rw [isStrictlyPositive_iff_forall_pos_eigenvalues hB rfl]
  intro i
  set hsym := hB.isSymmetric
  set b := hsym.eigenvectorBasis rfl
  have hbi : B (b i) = (hsym.eigenvalues rfl i : 𝕜) • b i := hsym.apply_eigenvectorBasis rfl i
  have hne : b i ≠ 0 := b.orthonormal.ne_zero i
  have hval := hpos (b i) hne
  rwa [hbi, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one i, one_pow, mul_one] at hval

end LocalRealAlgebraPost

end WeightedConstruction

/-! ### Concrete Witnesses and Sharpness -/

section Witnesses

private noncomputable def finTwoSumFunctional : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x 0 + x 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring }

private lemma finTwoSumFunctional_apply (x : EuclideanSpace ℝ (Fin 2)) :
    finTwoSumFunctional x = x 0 + x 1 := rfl

private lemma isStrictlyPositive_diagFinTwo {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    IsStrictlyPositive (diagFinTwo d₀ d₁) := by
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_,
    min d₀ d₁, lt_min hd₀ hd₁, fun x ↦ ?_⟩
  · simp only [coe_coe, diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [RCLike.re_to_real, diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have h0 : min d₀ d₁ ≤ d₀ := min_le_left _ _
    have h1 : min d₀ d₁ ≤ d₁ := min_le_right _ _
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Concrete finite-dimensional witness: for `R(x₀, x₁) = x₀ + x₁` on `ℝ²` and `B = diag(1, 4)`,
`R†(y) = (y/2, y/2)` while `R†_B(y) = (4y/5, y/5) ≠ R†(y)`, and
`R B⁻¹ R* = 5/4 = ((R†_B)* B R†_B)⁻¹`. -/
theorem witness_weightedMoorePenrose_finTwo :
    ∃ (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (hR : IsClosed (R.range : Set ℝ))
      (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hB : IsStrictlyPositive B),
      (∀ x : EuclideanSpace ℝ (Fin 2), R x = x 0 + x 1) ∧
      B = diagFinTwo 1 4 ∧
      R.moorePenrose hR 1 = WithLp.toLp 2 ![1 / 2, 1 / 2] ∧
      R.weightedMoorePenrose hR B hB 1 = WithLp.toLp 2 ![4 / 5, 1 / 5] ∧
      R.weightedMoorePenrose hR B hB ≠ R.moorePenrose hR ∧
      (R ∘L Ring.inverse B ∘L R.adjoint) 1 = 5 / 4 ∧
      Ring.inverse ((R.weightedMoorePenrose hR B hB).adjoint ∘L B ∘L
        R.weightedMoorePenrose hR B hB) 1 = 5 / 4 := by
  let R := finTwoSumFunctional
  let B := diagFinTwo 1 4
  have hR : IsClosed (R.range : Set ℝ) := Submodule.isClosed_of_finiteDimensional _
  have hB : IsStrictlyPositive B := isStrictlyPositive_diagFinTwo zero_lt_one (by norm_num)
  let U0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 ![1 / 2, 1 / 2])
  let U : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 ![4 / 5, 1 / 5])
  have hsurj : Function.Surjective R := fun y ↦ ⟨WithLp.toLp 2 ![y, 0], by
    simp [R, finTwoSumFunctional_apply]⟩
  have hRrange : R.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hU0_eq : U0 = R.moorePenrose hR := by
    refine (R.eq_moorePenrose_iff_isMoorePenroseInverse hR U0).mp ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x
      simp only [LinearMap.comp_apply, coe_coe, U0, smulRight_apply, id_apply,
        R, finTwoSumFunctional_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · refine LinearMap.ext_ring ?_
      ext i
      fin_cases i <;> simp [U0, R, finTwoSumFunctional_apply] <;> norm_num
    · intro x y
      simp only [LinearMap.comp_apply, coe_coe, U0, smulRight_apply, id_apply,
        R, finTwoSumFunctional_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      ring
    · intro x y
      simp only [LinearMap.comp_apply, coe_coe, U0, smulRight_apply, id_apply,
        R, finTwoSumFunctional_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hU_eq : U = R.weightedMoorePenrose hR B hB := by
    refine (eq_weightedMoorePenrose_iff R hR B hB U).mp ⟨?_, ?_, ?_⟩
    · intro _
      simp only [hRrange, Submodule.starProjection_top]
      ext
      simp [R, U, finTwoSumFunctional_apply]
      norm_num
    · ext i
      fin_cases i <;> simp [U, R, finTwoSumFunctional_apply] <;> norm_num
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      refine ext_inner_right ℝ fun y ↦ ?_
      have hsym : ⟪B (U (R x)), y⟫_ℝ = ⟪B x, U (R y)⟫_ℝ := by
        simp only [B, U, R, diagFinTwo_apply, finTwoSumFunctional_apply, smulRight_apply,
          id_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_two, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      simpa only [comp_apply, adjoint_inner_left] using hsym
  have hne : R.weightedMoorePenrose hR B hB ≠ R.moorePenrose hR := by
    intro heq
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun (hU_eq.trans heq |>.trans hU0_eq.symm) 1)
    simp [U, U0] at hval
    norm_num at hval
  have hBinv : Ring.inverse B = diagFinTwo 1 (4 : ℝ)⁻¹ := by
    have hmul : diagFinTwo 1 (4 : ℝ)⁻¹ * B = 1 := by
      ext x i
      fin_cases i <;> simp [B, mul_apply_eq_comp]
    calc Ring.inverse B = (diagFinTwo 1 (4 : ℝ)⁻¹ * B) * Ring.inverse B := by rw [hmul, one_mul]
      _ = diagFinTwo 1 (4 : ℝ)⁻¹ * (B * Ring.inverse B) := mul_assoc _ _ _
      _ = diagFinTwo 1 (4 : ℝ)⁻¹ := by rw [Ring.mul_inverse_cancel B hB.isUnit, mul_one]
  have hRadj : R.adjoint 1 = WithLp.toLp 2 ![1, 1] := by
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [adjoint_inner_right]
    simp only [R, finTwoSumFunctional_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  have hM : (R ∘L Ring.inverse B ∘L R.adjoint) 1 = 5 / 4 := by
    rw [comp_apply, comp_apply, hRadj, hBinv, diagFinTwo_apply, finTwoSumFunctional_apply]
    norm_num
  have hS : Ring.inverse ((R.weightedMoorePenrose hR B hB).adjoint ∘L B ∘L
      R.weightedMoorePenrose hR B hB) 1 = 5 / 4 := by
    rw [← comp_ringInverse_comp_adjoint_eq_ringInverse hR hsurj B hB, hM]
  refine ⟨R, hR, B, hB, fun x ↦ finTwoSumFunctional_apply x, rfl, ?_, ?_, hne, hM, hS⟩
  · simp [← hU0_eq, U0]
  · simp [← hU_eq, U]

/-- Infinite-dimensional witness on `ℓ²(ℕ, ℝ)`: for coordinate projection `R x = x 0` and
weight `(B x) n = (1 + (n + 1)⁻¹) x n`, `R†_B y = lp.single 2 0 y` and
`R B⁻¹ R* = 2⁻¹ = ((R†_B)* B R†_B)⁻¹`. -/
theorem witness_weightedMoorePenrose_lp :
    let R : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
    let b : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨fun n : ℕ ↦ 1 + (n + 1 : ℝ)⁻¹, memℓp_infty ⟨2, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ n + 1)
      linarith⟩⟩
    let B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM (p := 2) b
    ∃ (hR : IsClosed (R.range : Set ℝ)) (hB : IsStrictlyPositive B),
      ∀ y : ℝ, R.weightedMoorePenrose hR B hB y = lp.single 2 0 y ∧
        (R ∘L Ring.inverse B ∘L R.adjoint) y = 2⁻¹ * y ∧
        Ring.inverse ((R.weightedMoorePenrose hR B hB).adjoint ∘L B ∘L
          R.weightedMoorePenrose hR B hB) y = 2⁻¹ * y := by
  intro R b B
  have hR : IsClosed (R.range : Set ℝ) := Submodule.isClosed_of_finiteDimensional _
  have hB : IsStrictlyPositive B := by
    refine isStrictlyPositive_iff_exists_coercive.mpr ⟨isSelfAdjoint_iff_isSymmetric.mpr ?_,
      1, zero_lt_one, ?_⟩
    · intro x y
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      simp only [coe_coe, B, lp.diagonalCLM_apply, b, RCLike.inner_apply, conj_trivial]
      ring
    · intro x
      rw [one_mul, RCLike.re_to_real, lp.inner_eq_tsum, norm_sq_eq_re_inner (𝕜 := ℝ),
        RCLike.re_to_real, lp.inner_eq_tsum]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
      · simp only [B, lp.diagonalCLM_apply, b, lp.coe_mk, RCLike.inner_apply, conj_trivial]
        nlinarith [sq_nonneg (x n), show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity]
      · exact lp.summable_inner (𝕜 := ℝ) x x
      · exact lp.summable_inner (𝕜 := ℝ) x (B x)
  refine ⟨hR, hB, fun y ↦ ?_⟩
  have hsurj : Function.Surjective R := fun r ↦ ⟨lp.single 2 0 r, by simp [R]⟩
  have hRrange : R.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let W₀ : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single 2 (0 : ℕ) (1 : ℝ))
  have hW₀_apply (r : ℝ) : W₀ r = lp.single 2 0 r := by
    simp [W₀, ← lp.single_smul]
  have hW₀_eq : W₀ = R.weightedMoorePenrose hR B hB := by
    refine (eq_weightedMoorePenrose_iff R hR B hB W₀).mp ⟨?_, ?_, ?_⟩
    · intro _
      simp only [hRrange, Submodule.starProjection_top]
      ext
      simp [R, hW₀_apply]
    · ext n
      simp [R, hW₀_apply]
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      refine ext_inner_right ℝ fun z ↦ ?_
      have hsym : ⟪B (W₀ (R x)), z⟫_ℝ = ⟪B x, W₀ (R z)⟫_ℝ := by
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
        have heq1 : ∀ n : ℕ, ⟪B (W₀ (R x)) n, z n⟫_ℝ =
            if n = 0 then 2 * x 0 * z 0 else 0 := fun n ↦ by
          by_cases hn : n = 0
          · subst hn
            simp [B, R, b, hW₀_apply, RCLike.inner_apply, conj_trivial]
            ring
          · simp [B, R, hW₀_apply, lp.single_apply, hn]
        have heq2 : ∀ n : ℕ, ⟪B x n, W₀ (R z) n⟫_ℝ =
            if n = 0 then 2 * x 0 * z 0 else 0 := fun n ↦ by
          by_cases hn : n = 0
          · subst hn
            simp [B, R, b, hW₀_apply, RCLike.inner_apply, conj_trivial]
            ring
          · simp [B, R, hW₀_apply, lp.single_apply, hn]
        simp only [heq1, heq2]
      simpa only [comp_apply, adjoint_inner_left] using hsym
  have hRadj : R.adjoint y = lp.single 2 0 y := by
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [adjoint_inner_right]
    have hsum : ⟪x, lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 y⟫_ℝ = x 0 * y := by
      rw [lp.inner_eq_tsum]
      have hite : ∀ n : ℕ, ⟪x n, (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 y) n⟫_ℝ =
          if n = 0 then x 0 * y else 0 := fun n ↦ by
        by_cases hn : n = 0
        · subst hn
          simp [RCLike.inner_apply, conj_trivial, mul_comm]
        · simp [lp.single_apply, hn]
      simp only [hite, tsum_ite_eq]
    rw [hsum]
    simp [R, RCLike.inner_apply, conj_trivial, mul_comm]
  let bInv : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨fun n : ℕ ↦ (1 + (n + 1 : ℝ)⁻¹)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity])⟩⟩
  have hBinv : Ring.inverse B = lp.diagonalCLM (p := 2) bInv := by
    have hmul : lp.diagonalCLM (p := 2) bInv * B = 1 := by
      ext x n
      simp only [mul_apply_eq_comp, B, lp.diagonalCLM_apply, bInv, b, lp.coe_mk, one_apply_eq_self]
      have hne : (1 + (n + 1 : ℝ)⁻¹) ≠ 0 := by positivity
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    calc Ring.inverse B = (lp.diagonalCLM (p := 2) bInv * B) * Ring.inverse B := by
          rw [hmul, one_mul]
      _ = lp.diagonalCLM (p := 2) bInv * (B * Ring.inverse B) := mul_assoc _ _ _
      _ = lp.diagonalCLM (p := 2) bInv := by
          rw [Ring.mul_inverse_cancel B hB.isUnit, mul_one]
  have hM : (R ∘L Ring.inverse B ∘L R.adjoint) y = 2⁻¹ * y := by
    rw [comp_apply, comp_apply, hRadj, hBinv]
    simp only [R, lp.evalCLM_apply, lp.diagonalCLM_apply, lp.single_apply, bInv]
    norm_num
  have hS : Ring.inverse ((R.weightedMoorePenrose hR B hB).adjoint ∘L B ∘L
      R.weightedMoorePenrose hR B hB) y = 2⁻¹ * y := by
    rw [← comp_ringInverse_comp_adjoint_eq_ringInverse hR hsurj B hB, hM]
  exact ⟨by rw [← hW₀_eq, hW₀_apply], hM, hS⟩

/-- Sharpness of strict positivity: on `EuclideanSpace ℝ (Fin 2)`, `B = diagFinTwo 1 0` is positive
(`0 ≤ B`), yet not strictly positive and not invertible. -/
theorem witness_nonStrictlyPositive_diagFinTwo :
    0 ≤ diagFinTwo 1 0 ∧ ¬ IsStrictlyPositive (diagFinTwo 1 0) ∧ ¬ IsUnit (diagFinTwo 1 0) :=
  ⟨witness_positive_not_strictlyPositive_finTwo.2.1,
    witness_positive_not_strictlyPositive_finTwo.2.2.1,
    fun hu ↦ witness_positive_not_strictlyPositive_finTwo.2.2.1
      (IsStrictlyPositive.iff_of_unital.mpr
        ⟨witness_positive_not_strictlyPositive_finTwo.2.1, hu⟩)⟩

end Witnesses

end ContinuousLinearMap
