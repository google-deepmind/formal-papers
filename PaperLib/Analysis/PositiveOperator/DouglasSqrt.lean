module

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import TauCeti.Analysis.InnerProductSpace.Gram.Factor

import PaperLib.Analysis.PositiveOperator.SqrtLimit

/-!
# Square-Root Douglas Factorization, Support Projections, and Intrinsic Compression

This module develops square-root operator factorization, support projections, and the intrinsic
compression/pullback correspondence for bounded positive operators `0 ≤ R ≤ R₀` on a Hilbert
space `H` over an arbitrary `RCLike 𝕜`:

1. **Square-root range closure and support projection**:
   - `ContinuousLinearMap.sqrtRangeClosure`: the closed subspace
     `R₀.posSqrt.range.topologicalClosure`, equipped with `CompleteSpace` (hence
     `HasOrthogonalProjection`), equal to `R₀.kerᗮ` when `0 ≤ R₀`, and on which `R₀.posSqrt` is
     injective.
   - `ContinuousLinearMap.supportProj`: the orthogonal projection `T.kerᗮ.starProjection`, equal to
     `T.range.topologicalClosure.starProjection` when `T` is self-adjoint, and monotone under the
     Loewner order for positive operators (`0 ≤ A → A ≤ B → B.ker ≤ A.ker ∧
     A.supportProj ≤ B.supportProj`).
2. **Square-root Douglas factorization**:
   - `ContinuousLinearMap.posSqrt_le_norm_of_le`: `‖A.posSqrt x‖ ≤ ‖B.posSqrt x‖` for `0 ≤ A ≤ B`.
   - `ContinuousLinearMap.sqrtFactor`: the canonical contraction `B.sqrtRangeClosure →L[𝕜]
     A.sqrtRangeClosure` constructed via `ContinuousLinearMap.factorThru`, satisfying `‖·‖ ≤ 1`,
     `A.sqrtRangeClosure.subtypeL ∘L A.sqrtFactor B ∘L B.sqrtRangeClosure.orthogonalProjectionOnto
     ∘L B.posSqrt = A.posSqrt`, and hence `A.posSqrt.range ≤ B.posSqrt.range` and
     `A.sqrtRangeClosure ≤ B.sqrtRangeClosure`.
3. **Intrinsic push/pull on `R₀.sqrtRangeClosure`**:
   - `ContinuousLinearMap.intrinsicOp`: the symmetric operator pushforward
     `R₀.posSqrt ∘L (R₀.sqrtRangeClosure.subtypeL ∘L T ∘L
     R₀.sqrtRangeClosure.orthogonalProjectionOnto) ∘L R₀.posSqrt`, proven linear, $*$-preserving,
     order-preserving, order-reflecting (`R₀.intrinsicOp T₁ ≤ R₀.intrinsicOp T₂ ↔ T₁ ≤ T₂`),
     injective, and satisfying `R₀.intrinsicOp 1 = R₀` when `0 ≤ R₀`.
   - `ContinuousLinearMap.intrinsicPull`: the explicit pullback
     `(R.sqrtFactor R₀)† ∘L R.sqrtFactor R₀`, providing the unique operator `0 ≤ T ≤ 1`
     (`‖T‖ ≤ 1`) with `R₀.intrinsicOp T = R` for `0 ≤ R ≤ R₀`
     (`ContinuousLinearMap.existsUnique_intrinsicOp_eq`).
4. **Two-dimensional witnesses**: concrete examples on `EuclideanSpace 𝕜 (Fin 2)` for
   `supportProj` of a rank-one operator, `intrinsicOp`/`intrinsicPull` with `0 < R < R₀`, and
   a non-example with `¬ A.posSqrt.range ≤ B.posSqrt.range` and `¬ A ≤ B`.

## Main declarations

* `ContinuousLinearMap.sqrtRangeClosure`
* `ContinuousLinearMap.sqrtRangeClosure_eq_orthogonal_ker`
* `ContinuousLinearMap.injective_posSqrt_restrict_sqrtRangeClosure`
* `ContinuousLinearMap.supportProj`
* `ContinuousLinearMap.supportProj_le_supportProj_iff`
* `ContinuousLinearMap.ker_le_ker_of_nonneg_of_le`
* `ContinuousLinearMap.posSqrt_le_norm_of_le`
* `ContinuousLinearMap.sqrtFactor`
* `ContinuousLinearMap.range_posSqrt_le_of_nonneg_of_le`
* `ContinuousLinearMap.sqrtRangeClosure_le_of_nonneg_of_le`
* `ContinuousLinearMap.intrinsicOp`
* `ContinuousLinearMap.intrinsicOp_le_intrinsicOp_iff`
* `ContinuousLinearMap.intrinsicOp_injective`
* `ContinuousLinearMap.intrinsicPull`
* `ContinuousLinearMap.existsUnique_intrinsicOp_eq`

## References

* James Tian, *Alternating Weighted Residual Flows and the Non-Commutative Gap*,
  arXiv:2512.06968 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct

namespace ContinuousLinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

section SqrtRangeAndSupport

/-- The closed Hilbert subspace given by the topological closure of the range of `R₀.posSqrt`. -/
noncomputable def sqrtRangeClosure (R₀ : H →L[𝕜] H) : Submodule 𝕜 H :=
  R₀.posSqrt.range.topologicalClosure

/-- Unfolding characterization of `sqrtRangeClosure`. -/
theorem sqrtRangeClosure_def (R₀ : H →L[𝕜] H) :
    R₀.sqrtRangeClosure = R₀.posSqrt.range.topologicalClosure :=
  rfl

instance instCompleteSpaceSqrtRangeClosure (R₀ : H →L[𝕜] H) : CompleteSpace R₀.sqrtRangeClosure :=
  R₀.posSqrt.range.isClosed_topologicalClosure.completeSpace_coe

/-- Every value of `R₀.posSqrt` lies in `R₀.sqrtRangeClosure`. -/
@[simp]
theorem posSqrt_apply_mem_sqrtRangeClosure (R₀ : H →L[𝕜] H) (x : H) :
    R₀.posSqrt x ∈ R₀.sqrtRangeClosure :=
  R₀.posSqrt.range.le_topologicalClosure ⟨x, rfl⟩

/-- The orthogonal projection onto `R₀.sqrtRangeClosure` fixes every vector `R₀.posSqrt x`. -/
@[simp]
theorem starProjection_sqrtRangeClosure_posSqrt_apply (R₀ : H →L[𝕜] H) (x : H) :
    R₀.sqrtRangeClosure.starProjection (R₀.posSqrt x) = R₀.posSqrt x :=
  Submodule.starProjection_eq_self_iff.mpr (posSqrt_apply_mem_sqrtRangeClosure R₀ x)

/-- Composing the orthogonal projection onto `R₀.sqrtRangeClosure` with `R₀.posSqrt` returns
`R₀.posSqrt`. -/
@[simp]
theorem starProjection_sqrtRangeClosure_comp_posSqrt (R₀ : H →L[𝕜] H) :
    R₀.sqrtRangeClosure.starProjection ∘L R₀.posSqrt = R₀.posSqrt := by
  ext x
  exact starProjection_sqrtRangeClosure_posSqrt_apply R₀ x

/-- The square-root range closure of `0` is `⊥`. -/
@[simp]
theorem sqrtRangeClosure_zero : (0 : H →L[𝕜] H).sqrtRangeClosure = ⊥ := by
  simp [sqrtRangeClosure]

/-- The square-root range closure of `1` is `⊤`. -/
@[simp]
theorem sqrtRangeClosure_one : (1 : H →L[𝕜] H).sqrtRangeClosure = ⊤ := by
  rw [sqrtRangeClosure, posSqrt_one]
  exact top_unique fun x _ ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩

/-- For a positive operator `R₀`, the closure of the range of `R₀.posSqrt` equals `R₀.kerᗮ`. -/
theorem sqrtRangeClosure_eq_orthogonal_ker {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) :
    R₀.sqrtRangeClosure = R₀.kerᗮ :=
  topologicalClosure_range_posSqrt hR₀

/-- For a positive operator `R₀`, the restriction of `R₀.posSqrt` to `R₀.sqrtRangeClosure` is
injective. -/
theorem injective_posSqrt_restrict_sqrtRangeClosure {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) :
    Function.Injective (fun u : R₀.sqrtRangeClosure ↦ R₀.posSqrt u) := by
  intro u v huv
  dsimp only at huv
  have hzero : R₀.posSqrt ((u : H) - v) = 0 := by rw [map_sub, huv, sub_self]
  have hker : (u : H) - v ∈ R₀.ker := by
    rw [← ker_posSqrt hR₀]
    exact hzero
  have horth : (u : H) - v ∈ R₀.kerᗮ := by
    rw [← sqrtRangeClosure_eq_orthogonal_ker hR₀]
    exact Submodule.sub_mem _ u.property v.property
  have hbot : (u : H) - v ∈ (⊥ : Submodule 𝕜 H) := by
    rw [← R₀.ker.inf_orthogonal_eq_bot]
    exact ⟨hker, horth⟩
  exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp hbot))

/-- The map `R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt` has dense range in
`R₀.sqrtRangeClosure`. -/
theorem denseRange_orthogonalProjectionOnto_comp_posSqrt (R₀ : H →L[𝕜] H) :
    DenseRange (R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt) := by
  intro u
  have hu : (u : H) ∈ closure (R₀.posSqrt.range : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact u.property
  have hmem := image_closure_subset_closure_image
    R₀.sqrtRangeClosure.orthogonalProjectionOnto.continuous (Set.mem_image_of_mem _ hu)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u] at hmem
  refine closure_mono ?_ hmem
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨x, rfl⟩

/-- The **support projection** of a bounded operator `T : H →L[𝕜] H`, defined as the orthogonal
projection onto `T.kerᗮ`. -/
noncomputable def supportProj (T : H →L[𝕜] H) : H →L[𝕜] H :=
  T.kerᗮ.starProjection

/-- Unfolding characterization of `supportProj`. -/
theorem supportProj_def (T : H →L[𝕜] H) : T.supportProj = T.kerᗮ.starProjection :=
  rfl

/-- Every support projection is an orthogonal (star) projection. -/
@[simp]
theorem isStarProjection_supportProj (T : H →L[𝕜] H) : IsStarProjection T.supportProj :=
  isStarProjection_starProjection

/-- Every support projection is nonnegative in the Loewner order. -/
theorem supportProj_nonneg (T : H →L[𝕜] H) : 0 ≤ T.supportProj :=
  nonneg_iff_isPositive.mpr (IsPositive.of_isStarProjection T.isStarProjection_supportProj)

/-- Every support projection is self-adjoint. -/
theorem isSelfAdjoint_supportProj (T : H →L[𝕜] H) : IsSelfAdjoint T.supportProj :=
  T.isStarProjection_supportProj.isSelfAdjoint

/-- Every support projection equals its own adjoint. -/
@[simp]
theorem adjoint_supportProj (T : H →L[𝕜] H) : T.supportProj† = T.supportProj :=
  T.isSelfAdjoint_supportProj.adjoint_eq

/-- Every support projection is idempotent. -/
@[simp]
theorem supportProj_comp_supportProj (T : H →L[𝕜] H) :
    T.supportProj ∘L T.supportProj = T.supportProj :=
  T.isStarProjection_supportProj.isIdempotentElem.eq

/-- The support projection of `0` is `0`. -/
@[simp]
theorem supportProj_zero : (0 : H →L[𝕜] H).supportProj = 0 := by
  simp [supportProj]

/-- The support projection of `1` is `1`. -/
@[simp]
theorem supportProj_one : (1 : H →L[𝕜] H).supportProj = 1 := by
  have hker : (1 : H →L[𝕜] H).kerᗮ = ⊤ := by
    rw [Submodule.orthogonal_eq_top_iff]
    ext x
    simp
  rw [supportProj_def, Submodule.starProjection_inj.mpr hker, Submodule.starProjection_top']

/-- For a self-adjoint operator `T`, `T.supportProj` is the orthogonal projection onto the closure
of the range of `T`. -/
theorem supportProj_eq_starProjection_topologicalClosure_range {T : H →L[𝕜] H}
    (hT : IsSelfAdjoint T) [T.range.topologicalClosure.HasOrthogonalProjection] :
    T.supportProj = T.range.topologicalClosure.starProjection := by
  rw [supportProj_def, Submodule.starProjection_inj, T.orthogonal_ker, hT.adjoint_eq]

/-- For a positive operator `R₀`, `R₀.supportProj` equals the orthogonal projection onto
`R₀.sqrtRangeClosure`. -/
theorem supportProj_eq_starProjection_sqrtRangeClosure {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) :
    R₀.supportProj = R₀.sqrtRangeClosure.starProjection :=
  Submodule.starProjection_inj.mpr (sqrtRangeClosure_eq_orthogonal_ker hR₀).symm

/-- For bounded operators `A, B : H →L[𝕜] H`, `A.supportProj ≤ B.supportProj` if and only if
`B.ker ≤ A.ker`. -/
theorem supportProj_le_supportProj_iff {A B : H →L[𝕜] H} :
    A.supportProj ≤ B.supportProj ↔ B.ker ≤ A.ker := by
  rw [supportProj_def, supportProj_def, Submodule.starProjection_le_starProjection_iff]
  constructor
  · intro h
    have : CompleteSpace A.ker := A.isClosed_ker.completeSpace_coe
    calc
      B.ker ≤ B.kerᗮᗮ := B.ker.le_orthogonal_orthogonal
      _ ≤ A.kerᗮᗮ := Submodule.orthogonal_le h
      _ = A.ker := A.ker.orthogonal_orthogonal
  · exact fun h ↦ Submodule.orthogonal_le h

/-- If `0 ≤ A` and `A ≤ B`, then `B.ker ≤ A.ker`. -/
theorem ker_le_ker_of_nonneg_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    B.ker ≤ A.ker := by
  intro x hx
  have hB : 0 ≤ B := hA.trans hAB
  have hxB : B x = 0 := hx
  have hre : RCLike.re ⟪A x, x⟫_𝕜 ≤ RCLike.re ⟪B x, x⟫_𝕜 := by
    have hpos := (le_def.mp hAB).re_inner_nonneg_left x
    simp only [sub_apply, inner_sub_left, map_sub] at hpos
    linarith
  have hsq : ‖A.posSqrt x‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_posSqrt_apply_sq hA]
    simpa [hxB] using hre
  have hsqrt0 : A.posSqrt x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  change A x = 0
  rw [← posSqrt_posSqrt_apply hA x, hsqrt0, map_zero]

/-- If `0 ≤ A` and `A ≤ B`, then `A.supportProj ≤ B.supportProj`. -/
theorem supportProj_le_of_nonneg_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    A.supportProj ≤ B.supportProj :=
  supportProj_le_supportProj_iff.mpr (ker_le_ker_of_nonneg_of_le hA hAB)

end SqrtRangeAndSupport

section SqrtFactor

/-- If `0 ≤ A` and `A ≤ B`, then `‖A.posSqrt x‖ ≤ ‖B.posSqrt x‖` for every `x : H`. -/
theorem posSqrt_le_norm_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) (x : H) :
    ‖A.posSqrt x‖ ≤ ‖B.posSqrt x‖ := by
  have hB : 0 ≤ B := hA.trans hAB
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_posSqrt_apply_sq hA,
    norm_posSqrt_apply_sq hB]
  have hpos := (le_def.mp hAB).re_inner_nonneg_left x
  simp only [sub_apply, inner_sub_left, map_sub] at hpos
  linarith

/-- The canonical Douglas square-root factor `B.sqrtRangeClosure →L[𝕜] A.sqrtRangeClosure`,
constructed by factoring `A.sqrtRangeClosure.orthogonalProjectionOnto ∘L A.posSqrt` through
`B.posSqrt` and restricting to `B.sqrtRangeClosure`. When `0 ≤ A ≤ B`, this is a contraction
intertwining the square roots. -/
noncomputable def sqrtFactor (A B : H →L[𝕜] H) : B.sqrtRangeClosure →L[𝕜] A.sqrtRangeClosure :=
  haveI : CompleteSpace B.posSqrt.range.topologicalClosure :=
    B.posSqrt.range.isClosed_topologicalClosure.completeSpace_coe
  ((A.sqrtRangeClosure.orthogonalProjectionOnto ∘L A.posSqrt).factorThru B.posSqrt) ∘L
    B.sqrtRangeClosure.subtypeL

/-- When `0 ≤ A` and `A ≤ B`, `A.sqrtFactor B` is a contraction (`‖A.sqrtFactor B‖ ≤ 1`). -/
theorem norm_sqrtFactor_le_one {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ‖A.sqrtFactor B‖ ≤ 1 := by
  have hproj : B.posSqrt.range.topologicalClosure.HasOrthogonalProjection :=
    (inferInstance : B.sqrtRangeClosure.HasOrthogonalProjection)
  have hbound : ∀ x : H,
      ‖(A.sqrtRangeClosure.orthogonalProjectionOnto ∘L A.posSqrt) x‖ ≤ 1 * ‖B.posSqrt x‖ := by
    intro x
    rw [one_mul, comp_apply]
    exact (A.sqrtRangeClosure.norm_orthogonalProjectionOnto_apply_le _).trans
      (posSqrt_le_norm_of_le hA hAB x)
  have hfac := norm_factorThru_le zero_le_one hbound
  refine (opNorm_comp_le _ _).trans ?_
  calc
    ‖(A.sqrtRangeClosure.orthogonalProjectionOnto ∘L A.posSqrt).factorThru B.posSqrt‖ *
        ‖B.sqrtRangeClosure.subtypeL‖
      ≤ 1 * 1 := mul_le_mul hfac (Submodule.norm_subtypeL_le _) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- Factorization on `sqrtRangeClosure`: for `0 ≤ A ≤ B`,
`A.sqrtFactor B` carries `B.sqrtRangeClosure.orthogonalProjectionOnto (B.posSqrt x)` to
`A.sqrtRangeClosure.orthogonalProjectionOnto (A.posSqrt x)`. -/
theorem sqrtFactor_comp_orthogonalProjectionOnto_comp_posSqrt {A B : H →L[𝕜] H}
    (hA : 0 ≤ A) (hAB : A ≤ B) :
    A.sqrtFactor B ∘L B.sqrtRangeClosure.orthogonalProjectionOnto ∘L B.posSqrt =
      A.sqrtRangeClosure.orthogonalProjectionOnto ∘L A.posSqrt := by
  have hproj : B.posSqrt.range.topologicalClosure.HasOrthogonalProjection :=
    (inferInstance : B.sqrtRangeClosure.HasOrthogonalProjection)
  have hbound : ∃ C, ∀ x : H,
      ‖(A.sqrtRangeClosure.orthogonalProjectionOnto ∘L A.posSqrt) x‖ ≤ C * ‖B.posSqrt x‖ :=
    ⟨1, fun x ↦ by
      rw [one_mul, comp_apply]
      exact (A.sqrtRangeClosure.norm_orthogonalProjectionOnto_apply_le _).trans
        (posSqrt_le_norm_of_le hA hAB x)⟩
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [sqrtFactor, comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, starProjection_sqrtRangeClosure_posSqrt_apply]
  exact factorThru_apply_apply hbound x

/-- Embedding factorization equation: for `0 ≤ A ≤ B`,
`A.sqrtRangeClosure.subtypeL ∘L A.sqrtFactor B ∘L B.sqrtRangeClosure.orthogonalProjectionOnto ∘L
B.posSqrt = A.posSqrt`. -/
theorem subtypeL_comp_sqrtFactor_comp_orthogonalProjectionOnto_comp_posSqrt {A B : H →L[𝕜] H}
    (hA : 0 ≤ A) (hAB : A ≤ B) :
    A.sqrtRangeClosure.subtypeL ∘L A.sqrtFactor B ∘L
        B.sqrtRangeClosure.orthogonalProjectionOnto ∘L B.posSqrt = A.posSqrt := by
  rw [sqrtFactor_comp_orthogonalProjectionOnto_comp_posSqrt hA hAB]
  ext x
  simp

/-- Adjoint factorization equation: for `0 ≤ A ≤ B`,
`B.posSqrt ∘L B.sqrtRangeClosure.subtypeL ∘L (A.sqrtFactor B)† ∘L
A.sqrtRangeClosure.orthogonalProjectionOnto = A.posSqrt`. -/
theorem posSqrt_comp_subtypeL_comp_adjoint_sqrtFactor {A B : H →L[𝕜] H}
    (hA : 0 ≤ A) (hAB : A ≤ B) :
    B.posSqrt ∘L B.sqrtRangeClosure.subtypeL ∘L (A.sqrtFactor B)† ∘L
        A.sqrtRangeClosure.orthogonalProjectionOnto = A.posSqrt := by
  have h := congrArg adjoint
    (subtypeL_comp_sqrtFactor_comp_orthogonalProjectionOnto_comp_posSqrt hA hAB)
  simpa only [adjoint_comp, Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
    adjoint_posSqrt, comp_assoc] using h

/-- The Douglas square-root factor of `0` through any `B` is `0`. -/
@[simp]
theorem sqrtFactor_zero_left (B : H →L[𝕜] H) : (0 : H →L[𝕜] H).sqrtFactor B = 0 := by
  have hproj : B.posSqrt.range.topologicalClosure.HasOrthogonalProjection :=
    (inferInstance : B.sqrtRangeClosure.HasOrthogonalProjection)
  have hfac : ((0 : H →L[𝕜] H).sqrtRangeClosure.orthogonalProjectionOnto ∘L
      (0 : H →L[𝕜] H).posSqrt).factorThru B.posSqrt = 0 := by
    symm
    refine eq_factorThru ?_ fun y _ ↦ rfl
    simp
  rw [sqrtFactor, hfac, zero_comp]

/-- The Douglas square-root factor of `R₀` through itself is the identity on
`R₀.sqrtRangeClosure`. -/
@[simp]
theorem sqrtFactor_self (R₀ : H →L[𝕜] H) : R₀.sqrtFactor R₀ = 1 := by
  have hproj : R₀.posSqrt.range.topologicalClosure.HasOrthogonalProjection :=
    (inferInstance : R₀.sqrtRangeClosure.HasOrthogonalProjection)
  have hfac : (R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt).factorThru R₀.posSqrt =
      R₀.sqrtRangeClosure.orthogonalProjectionOnto := by
    symm
    refine eq_factorThru rfl fun y hy ↦ ?_
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    rwa [sqrtRangeClosure_def, Submodule.orthogonal_closure]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [sqrtFactor, hfac, comp_apply, Submodule.subtypeL_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
  rfl

/-- **Square-root range inclusion**: if `0 ≤ A` and `A ≤ B`, then
`A.posSqrt.range ≤ B.posSqrt.range`. -/
theorem range_posSqrt_le_of_nonneg_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    A.posSqrt.range ≤ B.posSqrt.range := by
  rintro _ ⟨x, rfl⟩
  have h := DFunLike.congr_fun (posSqrt_comp_subtypeL_comp_adjoint_sqrtFactor hA hAB) x
  exact ⟨_, h⟩

/-- If `0 ≤ A` and `A ≤ B`, then `A.sqrtRangeClosure ≤ B.sqrtRangeClosure`. -/
theorem sqrtRangeClosure_le_of_nonneg_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    A.sqrtRangeClosure ≤ B.sqrtRangeClosure :=
  Submodule.topologicalClosure_mono (range_posSqrt_le_of_nonneg_of_le hA hAB)

end SqrtFactor

section IntrinsicOpAndPull

omit [CompleteSpace H] in
private lemma orthogonalProjectionOnto_comp_subtypeL (U : Submodule 𝕜 H) [CompleteSpace U] :
    U.orthogonalProjectionOnto ∘L U.subtypeL = 1 := by
  ext u
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u)

/-- The adjoint of `R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL` is
`R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt`. -/
theorem adjoint_posSqrt_comp_subtypeL (R₀ : H →L[𝕜] H) :
    (R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL)† =
      R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt := by
  rw [adjoint_comp, Submodule.adjoint_subtypeL, adjoint_posSqrt]

/-- The adjoint of `R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt` is
`R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL`. -/
theorem adjoint_orthogonalProjectionOnto_comp_posSqrt (R₀ : H →L[𝕜] H) :
    (R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt)† =
      R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL := by
  rw [adjoint_comp, adjoint_posSqrt, Submodule.adjoint_orthogonalProjectionOnto]

/-- The **intrinsic operator pushforward** on `R₀.sqrtRangeClosure`: maps an operator
`T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure` to
`R₀.posSqrt ∘L (R₀.sqrtRangeClosure.subtypeL ∘L T ∘L
R₀.sqrtRangeClosure.orthogonalProjectionOnto) ∘L R₀.posSqrt`. -/
noncomputable def intrinsicOp (R₀ : H →L[𝕜] H)
    (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) : H →L[𝕜] H :=
  R₀.posSqrt ∘L
    (R₀.sqrtRangeClosure.subtypeL ∘L T ∘L R₀.sqrtRangeClosure.orthogonalProjectionOnto) ∘L
    R₀.posSqrt

/-- Unfolding characterization of `intrinsicOp`. -/
theorem intrinsicOp_def (R₀ : H →L[𝕜] H) (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) :
    R₀.intrinsicOp T =
      R₀.posSqrt ∘L
        (R₀.sqrtRangeClosure.subtypeL ∘L T ∘L R₀.sqrtRangeClosure.orthogonalProjectionOnto) ∘L
        R₀.posSqrt :=
  rfl

/-- Pointwise evaluation of `R₀.intrinsicOp T`. -/
theorem intrinsicOp_apply (R₀ : H →L[𝕜] H) (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure)
    (x : H) :
    R₀.intrinsicOp T x =
      R₀.posSqrt (T (R₀.sqrtRangeClosure.orthogonalProjectionOnto (R₀.posSqrt x))) :=
  rfl

/-- The intrinsic pushforward sends `0` to `0`. -/
@[simp]
theorem intrinsicOp_zero (R₀ : H →L[𝕜] H) : R₀.intrinsicOp 0 = 0 := by
  ext x
  simp [intrinsicOp]

/-- For `0 ≤ R₀`, the intrinsic pushforward sends `1` to `R₀`. -/
@[simp]
theorem intrinsicOp_one {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) : R₀.intrinsicOp 1 = R₀ := by
  ext x
  simp [intrinsicOp_apply, posSqrt_posSqrt_apply hR₀]

/-- The intrinsic pushforward preserves addition. -/
@[simp]
theorem intrinsicOp_add (R₀ : H →L[𝕜] H)
    (T₁ T₂ : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) :
    R₀.intrinsicOp (T₁ + T₂) = R₀.intrinsicOp T₁ + R₀.intrinsicOp T₂ := by
  ext x
  simp [intrinsicOp_apply]

/-- The intrinsic pushforward preserves subtraction. -/
@[simp]
theorem intrinsicOp_sub (R₀ : H →L[𝕜] H)
    (T₁ T₂ : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) :
    R₀.intrinsicOp (T₁ - T₂) = R₀.intrinsicOp T₁ - R₀.intrinsicOp T₂ := by
  ext x
  simp [intrinsicOp_apply]

/-- The intrinsic pushforward preserves negation. -/
@[simp]
theorem intrinsicOp_neg (R₀ : H →L[𝕜] H) (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) :
    R₀.intrinsicOp (-T) = -R₀.intrinsicOp T := by
  ext x
  simp [intrinsicOp_apply]

/-- The intrinsic pushforward preserves scalar multiplication. -/
@[simp]
theorem intrinsicOp_smul (R₀ : H →L[𝕜] H) (c : 𝕜)
    (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) :
    R₀.intrinsicOp (c • T) = c • R₀.intrinsicOp T := by
  ext x
  simp [intrinsicOp_apply]

/-- The intrinsic pushforward commutes with the adjoint. -/
@[simp]
theorem adjoint_intrinsicOp (R₀ : H →L[𝕜] H)
    (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) :
    (R₀.intrinsicOp T)† = R₀.intrinsicOp (T†) := by
  simp only [intrinsicOp_def, adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto, adjoint_posSqrt, comp_assoc]

/-- The intrinsic pushforward preserves self-adjointness. -/
theorem isSelfAdjoint_intrinsicOp {R₀ : H →L[𝕜] H}
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (R₀.intrinsicOp T) := by
  rw [isSelfAdjoint_iff, star_eq_adjoint, adjoint_intrinsicOp, ← star_eq_adjoint, hT.star_eq]

/-- The intrinsic pushforward preserves positivity in the Loewner order. -/
theorem intrinsicOp_nonneg {R₀ : H →L[𝕜] H}
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT : 0 ≤ T) :
    0 ≤ R₀.intrinsicOp T := by
  have hpos := (nonneg_iff_isPositive.mp hT).conj_adjoint
    (R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL)
  rw [nonneg_iff_isPositive]
  simpa only [intrinsicOp_def, adjoint_posSqrt_comp_subtypeL, comp_assoc] using hpos

/-- The intrinsic pushforward is monotone in the Loewner order. -/
theorem intrinsicOp_mono {R₀ : H →L[𝕜] H}
    {T₁ T₂ : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (h : T₁ ≤ T₂) :
    R₀.intrinsicOp T₁ ≤ R₀.intrinsicOp T₂ := by
  rw [← sub_nonneg, ← intrinsicOp_sub]
  exact intrinsicOp_nonneg (sub_nonneg.mpr h)

/-- If `0 ≤ R₀` and `T ≤ 1`, then `R₀.intrinsicOp T ≤ R₀`. -/
theorem intrinsicOp_le_self {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀)
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT : T ≤ 1) :
    R₀.intrinsicOp T ≤ R₀ :=
  calc
    R₀.intrinsicOp T ≤ R₀.intrinsicOp 1 := intrinsicOp_mono hT
    _ = R₀ := intrinsicOp_one hR₀

/-- `R₀.intrinsicOp` reflects and preserves the Loewner order:
`R₀.intrinsicOp T₁ ≤ R₀.intrinsicOp T₂ ↔ T₁ ≤ T₂`. -/
theorem intrinsicOp_le_intrinsicOp_iff {R₀ : H →L[𝕜] H}
    {T₁ T₂ : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} :
    R₀.intrinsicOp T₁ ≤ R₀.intrinsicOp T₂ ↔ T₁ ≤ T₂ := by
  refine ⟨fun h ↦ ?_, intrinsicOp_mono⟩
  set D := T₂ - T₁
  set π := R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt
  have hpos : (R₀.intrinsicOp D).IsPositive := by
    rw [intrinsicOp_sub]
    exact le_def.mp h
  have hdense : DenseRange π := denseRange_orthogonalProjectionOnto_comp_posSqrt R₀
  have hinner : ∀ x y : H, ⟪R₀.intrinsicOp D x, y⟫_𝕜 = ⟪D (π x), π y⟫_𝕜 := fun x y ↦ by
    change ⟪R₀.posSqrt (R₀.sqrtRangeClosure.subtypeL (D (π x))), y⟫_𝕜 = ⟪D (π x), π y⟫_𝕜
    rw [(isPositive_posSqrt R₀).inner_left_eq_inner_right, ← adjoint_inner_right,
      Submodule.adjoint_subtypeL]
    rfl
  have hinner_r : ∀ x y : H, ⟪x, R₀.intrinsicOp D y⟫_𝕜 = ⟪π x, D (π y)⟫_𝕜 := fun x y ↦ by
    rw [← inner_conj_symm x, hinner y x, inner_conj_symm]
  have hsymm_dense : ∀ x y : H, ⟪D (π x), π y⟫_𝕜 = ⟪π x, D (π y)⟫_𝕜 := fun x y ↦ by
    rw [← hinner, ← hinner_r]
    exact hpos.isSymmetric x y
  have hsymm : (D : R₀.sqrtRangeClosure →ₗ[𝕜] R₀.sqrtRangeClosure).IsSymmetric := by
    intro u v
    have hfix : ∀ x : H, ⟪D (π x), v⟫_𝕜 = ⟪π x, D v⟫_𝕜 := fun x ↦ by
      have hc1 : Continuous fun w : R₀.sqrtRangeClosure ↦ ⟪D (π x), w⟫_𝕜 :=
        continuous_const.inner continuous_id
      have hc2 : Continuous fun w : R₀.sqrtRangeClosure ↦ ⟪π x, D w⟫_𝕜 :=
        continuous_const.inner D.continuous
      exact congrFun (hdense.equalizer hc1 hc2 (funext (hsymm_dense x))) v
    have hc1 : Continuous fun w : R₀.sqrtRangeClosure ↦ ⟪D w, v⟫_𝕜 :=
      D.continuous.inner continuous_const
    have hc2 : Continuous fun w : R₀.sqrtRangeClosure ↦ ⟪w, D v⟫_𝕜 :=
      continuous_id.inner continuous_const
    exact congrFun (hdense.equalizer hc1 hc2 (funext hfix)) u
  have hre_nonneg : ∀ u : R₀.sqrtRangeClosure, 0 ≤ RCLike.re ⟪D u, u⟫_𝕜 := by
    have hclosed : IsClosed {w : R₀.sqrtRangeClosure | 0 ≤ RCLike.re ⟪D w, w⟫_𝕜} :=
      isClosed_le continuous_const
        (RCLike.reCLM.continuous.comp (D.continuous.inner continuous_id))
    have hsub : Set.range π ⊆ {w : R₀.sqrtRangeClosure | 0 ≤ RCLike.re ⟪D w, w⟫_𝕜} := by
      rintro _ ⟨x, rfl⟩
      change 0 ≤ RCLike.re ⟪D (π x), π x⟫_𝕜
      rw [← hinner]
      exact hpos.re_inner_nonneg_left x
    intro u
    exact (hdense.closure_range ▸ hclosed.closure_subset_iff.mpr hsub) (Set.mem_univ u)
  rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_def]
  exact ⟨hsymm, hre_nonneg⟩

/-- `R₀.intrinsicOp T₁ = R₀.intrinsicOp T₂ ↔ T₁ = T₂`. -/
theorem intrinsicOp_inj {R₀ : H →L[𝕜] H}
    {T₁ T₂ : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} :
    R₀.intrinsicOp T₁ = R₀.intrinsicOp T₂ ↔ T₁ = T₂ := by
  simp only [le_antisymm_iff, intrinsicOp_le_intrinsicOp_iff]

/-- `R₀.intrinsicOp` is injective on `R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure`. -/
theorem intrinsicOp_injective (R₀ : H →L[𝕜] H) :
    Function.Injective R₀.intrinsicOp :=
  fun _ _ h ↦ intrinsicOp_inj.mp h

/-- The **intrinsic operator pullback** of `R` to `R₀.sqrtRangeClosure`, defined explicitly as
`(R.sqrtFactor R₀)† ∘L R.sqrtFactor R₀`. When `0 ≤ R ≤ R₀`, this is the unique contraction
`0 ≤ T ≤ 1` on `R₀.sqrtRangeClosure` satisfying `R₀.intrinsicOp T = R`. -/
noncomputable def intrinsicPull (R₀ R : H →L[𝕜] H) :
    R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure :=
  (R.sqrtFactor R₀)† ∘L R.sqrtFactor R₀

/-- Unfolding characterization of `intrinsicPull`. -/
theorem intrinsicPull_def (R₀ R : H →L[𝕜] H) :
    R₀.intrinsicPull R = (R.sqrtFactor R₀)† ∘L R.sqrtFactor R₀ :=
  rfl

/-- Every intrinsic pullback is nonnegative in the Loewner order. -/
theorem intrinsicPull_nonneg (R₀ R : H →L[𝕜] H) : 0 ≤ R₀.intrinsicPull R :=
  nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self (R.sqrtFactor R₀))

/-- Every intrinsic pullback is self-adjoint. -/
theorem isSelfAdjoint_intrinsicPull (R₀ R : H →L[𝕜] H) : IsSelfAdjoint (R₀.intrinsicPull R) :=
  (nonneg_iff_isPositive.mp (intrinsicPull_nonneg R₀ R)).isSelfAdjoint

/-- Every intrinsic pullback equals its own adjoint. -/
@[simp]
theorem adjoint_intrinsicPull (R₀ R : H →L[𝕜] H) : (R₀.intrinsicPull R)† = R₀.intrinsicPull R :=
  (isSelfAdjoint_intrinsicPull R₀ R).adjoint_eq

/-- When `0 ≤ R` and `R ≤ R₀`, `‖R₀.intrinsicPull R‖ ≤ 1`. -/
theorem norm_intrinsicPull_le_one {R₀ R : H →L[𝕜] H} (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) :
    ‖R₀.intrinsicPull R‖ ≤ 1 := by
  have hfac := norm_sqrtFactor_le_one hR hRR₀
  refine (opNorm_comp_le _ _).trans ?_
  calc
    ‖(R.sqrtFactor R₀)†‖ * ‖R.sqrtFactor R₀‖
      = ‖R.sqrtFactor R₀‖ * ‖R.sqrtFactor R₀‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * 1 := mul_le_mul hfac hfac (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- When `0 ≤ R` and `R ≤ R₀`, `R₀.intrinsicPull R ≤ 1` in the Loewner order. -/
theorem intrinsicPull_le_one {R₀ R : H →L[𝕜] H} (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) :
    R₀.intrinsicPull R ≤ 1 :=
  (norm_le_one_iff_le_one_of_nonneg (intrinsicPull_nonneg R₀ R)).mp
    (norm_intrinsicPull_le_one hR hRR₀)

/-- Pushing forward `R₀.intrinsicPull R` recovers `R` whenever `0 ≤ R ≤ R₀`. -/
theorem intrinsicOp_intrinsicPull {R₀ R : H →L[𝕜] H} (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) :
    R₀.intrinsicOp (R₀.intrinsicPull R) = R := by
  set X := R.sqrtFactor R₀
  have hleft : R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL ∘L X† ∘L
      R.sqrtRangeClosure.orthogonalProjectionOnto = R.posSqrt :=
    posSqrt_comp_subtypeL_comp_adjoint_sqrtFactor hR hRR₀
  have hright : R.sqrtRangeClosure.subtypeL ∘L X ∘L
      R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt = R.posSqrt :=
    subtypeL_comp_sqrtFactor_comp_orthogonalProjectionOnto_comp_posSqrt hR hRR₀
  calc
    R₀.intrinsicOp (R₀.intrinsicPull R)
      = R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL ∘L X† ∘L
          (R.sqrtRangeClosure.orthogonalProjectionOnto ∘L R.sqrtRangeClosure.subtypeL) ∘L X ∘L
          R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt := by
          simp only [intrinsicOp_def, intrinsicPull_def, X,
            orthogonalProjectionOnto_comp_subtypeL, one_def, id_comp, comp_assoc]
    _ = (R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL ∘L X† ∘L
          R.sqrtRangeClosure.orthogonalProjectionOnto) ∘L
        (R.sqrtRangeClosure.subtypeL ∘L X ∘L
          R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt) := by
          simp only [comp_assoc]
    _ = R.posSqrt ∘L R.posSqrt := by rw [hleft, hright]
    _ = R := posSqrt_comp_posSqrt hR

/-- Pulling back `R₀.intrinsicOp T` recovers `T` whenever `0 ≤ R₀` and `0 ≤ T ≤ 1`. -/
theorem intrinsicPull_intrinsicOp {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀)
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    R₀.intrinsicPull (R₀.intrinsicOp T) = T :=
  intrinsicOp_injective R₀
    (intrinsicOp_intrinsicPull (intrinsicOp_nonneg hT0) (intrinsicOp_le_self hR₀ hT1))

/-- Monotonicity of `R₀.intrinsicPull` on the order interval `[0, R₀]`. -/
theorem intrinsicPull_mono {R₀ R₁ R₂ : H →L[𝕜] H} (hR₁ : 0 ≤ R₁)
    (hR₁₂ : R₁ ≤ R₂) (hR₂₀ : R₂ ≤ R₀) :
    R₀.intrinsicPull R₁ ≤ R₀.intrinsicPull R₂ := by
  rw [← intrinsicOp_le_intrinsicOp_iff, intrinsicOp_intrinsicPull hR₁ (hR₁₂.trans hR₂₀),
    intrinsicOp_intrinsicPull (hR₁.trans hR₁₂) hR₂₀]
  exact hR₁₂

/-- Pulling back `R₀` itself gives the identity on `R₀.sqrtRangeClosure`. -/
@[simp]
theorem intrinsicPull_self (R₀ : H →L[𝕜] H) : R₀.intrinsicPull R₀ = 1 := by
  rw [intrinsicPull_def, sqrtFactor_self, adjoint_one, one_def, id_comp]

/-- Pulling back `0` gives `0` on `R₀.sqrtRangeClosure`. -/
@[simp]
theorem intrinsicPull_zero (R₀ : H →L[𝕜] H) : R₀.intrinsicPull 0 = 0 := by
  simp [intrinsicPull_def]

/-- **Existence and uniqueness of intrinsic factorization**: for `0 ≤ R ≤ R₀`, there is a unique
operator `T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure` with `0 ≤ T`, `‖T‖ ≤ 1`, and
`R₀.intrinsicOp T = R` (namely `R₀.intrinsicPull R`, which also satisfies `T ≤ 1`). -/
theorem existsUnique_intrinsicOp_eq {R₀ R : H →L[𝕜] H}
    (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) :
    ∃! T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure,
      0 ≤ T ∧ ‖T‖ ≤ 1 ∧ R₀.intrinsicOp T = R :=
  ⟨R₀.intrinsicPull R,
    ⟨intrinsicPull_nonneg R₀ R, norm_intrinsicPull_le_one hR hRR₀,
      intrinsicOp_intrinsicPull hR hRR₀⟩,
    fun _ ⟨_, _, hTeq⟩ ↦
      intrinsicOp_injective R₀ (hTeq.trans (intrinsicOp_intrinsicPull hR hRR₀).symm)⟩

/-- Loewner-interval form of `existsUnique_intrinsicOp_eq`: for `0 ≤ R ≤ R₀`, there is a unique
operator `0 ≤ T ≤ 1` on `R₀.sqrtRangeClosure` with `R₀.intrinsicOp T = R`. -/
theorem existsUnique_intrinsicOp_eq_le_one {R₀ R : H →L[𝕜] H}
    (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) :
    ∃! T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure,
      0 ≤ T ∧ T ≤ 1 ∧ R₀.intrinsicOp T = R := by
  obtain ⟨T, ⟨hT0, hTn, hTeq⟩, huniq⟩ := existsUnique_intrinsicOp_eq hR hRR₀
  refine ⟨T, ⟨hT0, (norm_le_one_iff_le_one_of_nonneg hT0).mp hTn, hTeq⟩,
    fun S ⟨hS0, hS1, hSeq⟩ ↦ ?_⟩
  exact huniq S ⟨hS0, (norm_le_one_iff_le_one_of_nonneg hS0).mpr hS1, hSeq⟩

end IntrinsicOpAndPull

section Witnesses

private noncomputable def finTwoBasis (i : Fin 2) : EuclideanSpace 𝕜 (Fin 2) :=
  EuclideanSpace.single i 1

private noncomputable def finTwoRankOneProj (i : Fin 2) :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  InnerProductSpace.rankOne 𝕜 (finTwoBasis i) (finTwoBasis i)

private lemma finTwoRankOneProj_props :
    let P₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := finTwoRankOneProj 0
    let P₁ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := finTwoRankOneProj 1
    IsStarProjection P₀ ∧ IsStarProjection P₁ ∧ 0 ≤ P₀ ∧ 0 ≤ P₁ ∧ P₀ ≠ 0 ∧ P₁ ≠ 0 ∧
      P₀ ≠ 1 ∧ P₀ (finTwoBasis 0) = finTwoBasis 0 ∧ P₁ (finTwoBasis 0) = 0 ∧
      P₁ (finTwoBasis 1) = finTwoBasis 1 ∧ P₀ (finTwoBasis 1) = 0 := by
  dsimp only
  have horth := EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin 2)
  have hn0 : ‖finTwoBasis (𝕜 := 𝕜) 0‖ = 1 := horth.1 0
  have hn1 : ‖finTwoBasis (𝕜 := 𝕜) 1‖ = 1 := horth.1 1
  have h01 : ⟪finTwoBasis (𝕜 := 𝕜) 0, finTwoBasis 1⟫_𝕜 = 0 := horth.2 (by decide)
  have h10 : ⟪finTwoBasis (𝕜 := 𝕜) 1, finTwoBasis 0⟫_𝕜 = 0 := horth.2 (by decide)
  have h00 : ⟪finTwoBasis (𝕜 := 𝕜) 0, finTwoBasis 0⟫_𝕜 = 1 := by
    simp [inner_self_eq_norm_sq_to_K, hn0]
  have h11 : ⟪finTwoBasis (𝕜 := 𝕜) 1, finTwoBasis 1⟫_𝕜 = 1 := by
    simp [inner_self_eq_norm_sq_to_K, hn1]
  have hs0 : IsStarProjection (finTwoRankOneProj (𝕜 := 𝕜) 0) :=
    InnerProductSpace.isStarProjection_rankOne_self hn0
  have hs1 : IsStarProjection (finTwoRankOneProj (𝕜 := 𝕜) 1) :=
    InnerProductSpace.isStarProjection_rankOne_self hn1
  have hp0 : 0 ≤ finTwoRankOneProj (𝕜 := 𝕜) 0 :=
    nonneg_iff_isPositive.mpr (IsPositive.of_isStarProjection hs0)
  have hp1 : 0 ≤ finTwoRankOneProj (𝕜 := 𝕜) 1 :=
    nonneg_iff_isPositive.mpr (IsPositive.of_isStarProjection hs1)
  have ha00 : finTwoRankOneProj (𝕜 := 𝕜) 0 (finTwoBasis 0) = finTwoBasis 0 := by
    rw [finTwoRankOneProj, InnerProductSpace.rankOne_apply, h00, one_smul]
  have ha10 : finTwoRankOneProj (𝕜 := 𝕜) 1 (finTwoBasis 0) = 0 := by
    rw [finTwoRankOneProj, InnerProductSpace.rankOne_apply, h10, zero_smul]
  have ha11 : finTwoRankOneProj (𝕜 := 𝕜) 1 (finTwoBasis 1) = finTwoBasis 1 := by
    rw [finTwoRankOneProj, InnerProductSpace.rankOne_apply, h11, one_smul]
  have ha01 : finTwoRankOneProj (𝕜 := 𝕜) 0 (finTwoBasis 1) = 0 := by
    rw [finTwoRankOneProj, InnerProductSpace.rankOne_apply, h01, zero_smul]
  have hne0 : finTwoRankOneProj (𝕜 := 𝕜) 0 ≠ 0 := fun h ↦ by
    have hz : (finTwoBasis (𝕜 := 𝕜) 0) = 0 := by simpa [h] using ha00.symm
    have hnorm : ‖finTwoBasis (𝕜 := 𝕜) 0‖ = 0 := by rw [hz, norm_zero]
    linarith
  have hne1 : finTwoRankOneProj (𝕜 := 𝕜) 1 ≠ 0 := fun h ↦ by
    have hz : (finTwoBasis (𝕜 := 𝕜) 1) = 0 := by simpa [h] using ha11.symm
    have hnorm : ‖finTwoBasis (𝕜 := 𝕜) 1‖ = 0 := by rw [hz, norm_zero]
    linarith
  have hne_id : finTwoRankOneProj (𝕜 := 𝕜) 0 ≠ 1 := fun h ↦ by
    have hz : (finTwoBasis (𝕜 := 𝕜) 1) = 0 := by
      have := congrArg (fun f : _ →L[𝕜] _ ↦ f (finTwoBasis 1)) h
      simpa [ha01] using this.symm
    have hnorm : ‖finTwoBasis (𝕜 := 𝕜) 1‖ = 0 := by rw [hz, norm_zero]
    linarith
  exact ⟨hs0, hs1, hp0, hp1, hne0, hne1, hne_id, ha00, ha10, ha11, ha01⟩

/-- Concrete witness on `EuclideanSpace 𝕜 (Fin 2)` for `supportProj`: for `T = 2 • P₀` where `P₀`
is a rank-one orthogonal projection, `0 < T`, `T.supportProj = P₀`, and `P₀` is neither `0`, `1`,
nor `T`. -/
theorem exists_supportProj_rankOne_finTwo :
    ∃ T P : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      0 < T ∧ IsStarProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧ P ≠ T ∧ T.supportProj = P := by
  rcases finTwoRankOneProj_props (𝕜 := 𝕜) with
    ⟨hs0, -, hp0, -, hne0, -, hne_id, ha00, -, -, -⟩
  let P₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := finTwoRankOneProj 0
  let T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := ((2 : ℝ) : 𝕜) • P₀
  have hT_nonneg : 0 ≤ T := by
    rw [nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hp0).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := 𝕜)).mpr (by norm_num))
  have hT_ne : T ≠ 0 := fun h ↦ by
    have h2 : ((2 : ℝ) : 𝕜) ≠ 0 := by norm_num
    have h0 : P₀ (finTwoBasis 0) = 0 := by
      have := congrArg (fun f : _ →L[𝕜] _ ↦ f (finTwoBasis 0)) h
      simpa [T, smul_eq_zero, h2] using this
    rw [ha00] at h0
    have hnorm : ‖finTwoBasis (𝕜 := 𝕜) 0‖ = 0 := by rw [h0, norm_zero]
    have hn : ‖finTwoBasis (𝕜 := 𝕜) 0‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin 2)).1 0
    linarith
  have hP_ne_T : P₀ ≠ T := fun h ↦ by
    have h0 := congrArg (fun f : _ →L[𝕜] _ ↦ f (finTwoBasis 0)) h
    dsimp only [T] at h0
    rw [smul_apply, ha00] at h0
    have h12 : (1 : 𝕜) • finTwoBasis (𝕜 := 𝕜) 0 = ((2 : ℝ) : 𝕜) • finTwoBasis 0 := by
      simpa using h0
    have hsc : (1 : 𝕜) = ((2 : ℝ) : 𝕜) := smul_left_injective 𝕜 (fun hz ↦ by
      have hn : ‖finTwoBasis (𝕜 := 𝕜) 0‖ = 0 := by rw [hz, norm_zero]
      have hn1 : ‖finTwoBasis (𝕜 := 𝕜) 0‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin 2)).1 0
      linarith) h12
    rw [RCLike.ofReal_ofNat] at hsc
    norm_num at hsc
  have hP_eq : P₀ = P₀.range.starProjection := by
    obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp hs0
    exact h
  have hker_T : T.ker = P₀.ker := by
    ext x
    simp [T, LinearMap.mem_ker]
  have hker_P : P₀.ker = P₀.rangeᗮ := by
    have : P₀.range.HasOrthogonalProjection :=
      IsIdempotentElem.hasOrthogonalProjection_range hs0.isIdempotentElem
    conv_lhs => rw [hP_eq]
    exact Submodule.ker_starProjection P₀.range
  have hrange_eq : T.kerᗮ = P₀.range := by
    have : CompleteSpace P₀.range :=
      (IsIdempotentElem.isClosed_range hs0.isIdempotentElem).completeSpace_coe
    rw [hker_T, hker_P, P₀.range.orthogonal_orthogonal]
  have hsupp : T.supportProj = P₀ := by
    have : P₀.range.HasOrthogonalProjection :=
      IsIdempotentElem.hasOrthogonalProjection_range hs0.isIdempotentElem
    rw [supportProj_def, Submodule.starProjection_inj.mpr hrange_eq, ← hP_eq]
  exact ⟨T, P₀, lt_of_le_of_ne hT_nonneg hT_ne.symm, hs0, hne0, hne_id, hP_ne_T, hsupp⟩

/-- Concrete witness on `EuclideanSpace 𝕜 (Fin 2)` for `intrinsicOp` and `intrinsicPull`: with
`R₀ = 4 • P₀ + P₁` and `R = P₀`, one has `0 < R < R₀`, `0 < R₀.intrinsicPull R < 1`, and
`R₀.intrinsicOp (R₀.intrinsicPull R) = R`. -/
theorem exists_intrinsicPull_strict_finTwo :
    ∃ R₀ R : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      0 < R ∧ R < R₀ ∧ 0 < R₀.intrinsicPull R ∧ R₀.intrinsicPull R < 1 ∧
        R₀.intrinsicOp (R₀.intrinsicPull R) = R := by
  rcases finTwoRankOneProj_props (𝕜 := 𝕜) with
    ⟨-, -, hp0, hp1, hne0, -, -, -, -, ha11, ha01⟩
  let P₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := finTwoRankOneProj 0
  let P₁ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := finTwoRankOneProj 1
  let R₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := (4 : 𝕜) • P₀ + P₁
  let R : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := P₀
  have hR_pos : 0 < R := lt_of_le_of_ne hp0 hne0.symm
  have h3P0 : 0 ≤ ((3 : ℝ) : 𝕜) • P₀ := by
    rw [nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp hp0).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := 𝕜)).mpr (by norm_num))
  have hRR₀_le : R ≤ R₀ := by
    rw [← sub_nonneg]
    have hsub : R₀ - R = ((3 : ℝ) : 𝕜) • P₀ + P₁ := by
      simp only [R₀, R]
      rw [show (4 : 𝕜) • P₀ + P₁ - P₀ = ((4 : 𝕜) - 1) • P₀ + P₁ by rw [sub_smul, one_smul]; abel]
      rw [RCLike.ofReal_ofNat]
      norm_num
    rw [hsub]
    exact add_nonneg h3P0 hp1
  have hRR₀_ne : R ≠ R₀ := fun h ↦ by
    have h1 := congrArg (fun f : _ →L[𝕜] _ ↦ f (finTwoBasis 1)) h
    dsimp only [R, R₀] at h1
    rw [add_apply, smul_apply, ha01, ha11, smul_zero, zero_add] at h1
    have hn : ‖finTwoBasis (𝕜 := 𝕜) 1‖ = 0 := by rw [← h1, norm_zero]
    have hn1 : ‖finTwoBasis (𝕜 := 𝕜) 1‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin 2)).1 1
    linarith
  have hR₀_nonneg : 0 ≤ R₀ := hp0.trans hRR₀_le
  have hT_ne0 : R₀.intrinsicPull R ≠ 0 := fun h ↦ by
    have heq := intrinsicOp_intrinsicPull hp0 hRR₀_le
    rw [h, intrinsicOp_zero] at heq
    exact hne0 heq.symm
  have hT_ne1 : R₀.intrinsicPull R ≠ 1 := fun h ↦ by
    have heq := intrinsicOp_intrinsicPull hp0 hRR₀_le
    rw [h, intrinsicOp_one hR₀_nonneg] at heq
    exact hRR₀_ne heq.symm
  exact ⟨R₀, R, hR_pos, lt_of_le_of_ne hRR₀_le hRR₀_ne,
    lt_of_le_of_ne (intrinsicPull_nonneg R₀ R) hT_ne0.symm,
    lt_of_le_of_ne (intrinsicPull_le_one hp0 hRR₀_le) hT_ne1,
    intrinsicOp_intrinsicPull hp0 hRR₀_le⟩

/-- Non-inclusion witness on `EuclideanSpace 𝕜 (Fin 2)`: orthogonal rank-one projections `A = P₀`
and `B = P₁` satisfy `0 ≤ A`, `0 ≤ B`, `¬ A.posSqrt.range ≤ B.posSqrt.range`, and `¬ A ≤ B`. -/
theorem exists_not_range_posSqrt_le_finTwo :
    ∃ A B : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      0 ≤ A ∧ 0 ≤ B ∧ A ≠ 0 ∧ B ≠ 0 ∧ ¬ A.posSqrt.range ≤ B.posSqrt.range ∧ ¬ A ≤ B := by
  rcases finTwoRankOneProj_props (𝕜 := 𝕜) with
    ⟨hs0, hs1, hp0, hp1, hne0, hne1, -, ha00, ha10, -, -⟩
  let P₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := finTwoRankOneProj 0
  let P₁ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := finTwoRankOneProj 1
  have hnot_range : ¬ P₀.posSqrt.range ≤ P₁.posSqrt.range := by
    intro hle
    rw [posSqrt_of_isStarProjection hs0, posSqrt_of_isStarProjection hs1] at hle
    have hmem : finTwoBasis (𝕜 := 𝕜) 0 ∈ P₁.range := hle ⟨finTwoBasis 0, ha00⟩
    rcases hmem with ⟨y, hy⟩
    have hinner := congrArg (fun v ↦ ⟪finTwoBasis (𝕜 := 𝕜) 0, v⟫_𝕜) hy
    have h00 : ⟪finTwoBasis (𝕜 := 𝕜) 0, finTwoBasis 0⟫_𝕜 = 1 := by
      have hn : ‖finTwoBasis (𝕜 := 𝕜) 0‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin 2)).1 0
      simp [inner_self_eq_norm_sq_to_K, hn]
    have hP1_inner : ⟪finTwoBasis (𝕜 := 𝕜) 0, (P₁ : _ →ₗ[𝕜] _) y⟫_𝕜 = 0 := by
      rw [← (nonneg_iff_isPositive.mp hp1).isSymmetric (finTwoBasis 0) y]
      change ⟪P₁ (finTwoBasis 0), y⟫_𝕜 = 0
      rw [ha10, inner_zero_left]
    rw [hP1_inner, h00] at hinner
    exact zero_ne_one hinner
  exact ⟨P₀, P₁, hp0, hp1, hne0, hne1, hnot_range,
    fun hAB ↦ hnot_range (range_posSqrt_le_of_nonneg_of_le hp0 hAB)⟩

end Witnesses

end ContinuousLinearMap
