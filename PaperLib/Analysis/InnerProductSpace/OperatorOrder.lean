module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

/-!
# Star, Minus, and Sharp Partial Orders on Bounded Hilbert-Space Operators

This module develops three classical non-additive partial orders on bounded linear operators between
complete Hilbert spaces over `𝕜` (`[RCLike 𝕜]`):

* The **star order** `ContinuousLinearMap.StarOrder` ($S \overset{*}{\le} T$, Drazin 1978;
  Antezana–Cano–Mosconi–Stojanoff 2010), defined by orthogonal-projection left factorizations
  `S = P ∘L T` and `S.adjoint = Q ∘L T.adjoint`, equivalently Drazin's algebraic equations
  `S.adjoint ∘L S = S.adjoint ∘L T` and `S ∘L S.adjoint = T ∘L S.adjoint`, canonical projection
  onto range closures, or orthogonal range decompositions of `T` and `T.adjoint`. Under the star
  order, both the operator modulus `ContinuousLinearMap.modulus` and the polar partial isometry
  `ContinuousLinearMap.polarFactor` are star-order monotone.
* The **minus order** `ContinuousLinearMap.MinusOrder` ($S \overset{-}{\le} T$, Hartwig 1980;
  Djikić–Fongi–Maestripieri 2017), defined by bounded-idempotent factorizations `S = P ∘L T` and
  `S.adjoint = Q ∘L T.adjoint`, shown equivalent to canonical range-closure idempotents and to
  algebraic direct-sum range decompositions `T.range = S.range ⊔ (T - S).range` and
  `T.adjoint.range = S.adjoint.range ⊔ (T.adjoint - S.adjoint).range` via Douglas factorization.
* The **sharp order** `ContinuousLinearMap.SharpOrder` ($S \overset{\sharp}{\le} T$, Mitra 1987;
  Efimov 2013) on Hilbert-space endomorphisms `H →L[𝕜] H`, defined by `S = T` or commutation with a
  bounded idempotent sharing the range and kernel of `S`, together with its direct-sum range/kernel
  characterization whenever `IsCompl S.range S.ker`.

Finally, we construct explicit two-dimensional witnesses on `EuclideanSpace 𝕜 (Fin 2)` separating
the sharp order from the star order and separating the minus order from both the star and sharp
orders. All proofs rely only on standard Lean axioms.

## Main declarations

* `ContinuousLinearMap.StarOrder`, `ContinuousLinearMap.starOrder_iff_adjoint_comp_eq`,
  `ContinuousLinearMap.starOrder_iff_starProjection`,
  `ContinuousLinearMap.starOrder_iff_starProjection_orthogonal_ker`,
  `ContinuousLinearMap.starOrder_iff_starProjection_of_hasOrthogonalProjection`,
  `ContinuousLinearMap.starOrder_iff_orthogonal_range_decomp`: definition and algebraic,
  orthogonal-projection, and range-decomposition characterizations of the star order.
* `ContinuousLinearMap.StarOrder.antisymm`, `ContinuousLinearMap.StarOrder.trans`,
  `ContinuousLinearMap.StarOrder.modulus_eq`, `ContinuousLinearMap.StarOrder.modulus_starOrder`,
  `ContinuousLinearMap.StarOrder.polarFactor_eq`,
  `ContinuousLinearMap.StarOrder.polarFactor_starOrder`: partial-order laws and monotonicity of the
  modulus and polar factor under the star order.
* `ContinuousLinearMap.MinusOrder`, `ContinuousLinearMap.minusOrder_iff_exists_range_eq_closure`,
  `ContinuousLinearMap.MinusOrder.antisymm`, `ContinuousLinearMap.MinusOrder.trans`,
  `ContinuousLinearMap.minusOrder_of_range_decomp`,
  `ContinuousLinearMap.minusOrder_iff_range_decomp`: definition, partial-order laws, and
  Djikić–Fongi–Maestripieri range-additivity characterization of the minus order.
* `ContinuousLinearMap.SharpOrder`, `ContinuousLinearMap.SharpOrder.minusOrder`,
  `ContinuousLinearMap.SharpOrder.antisymm`, `ContinuousLinearMap.SharpOrder.trans`,
  `ContinuousLinearMap.sharpOrder_iff_range_decomp`: definition, partial-order laws, and
  group-invertible range-decomposition characterization of the sharp order.
* `ContinuousLinearMap.exists_sharpOrder_not_starOrder_euclideanSpace_fin_two`,
  `ContinuousLinearMap.exists_minusOrder_not_starOrder_not_sharpOrder_euclideanSpace_fin_two`:
  strict separation witnesses on `EuclideanSpace 𝕜 (Fin 2)`.

## References

* Guillermina Fongi, María Celeste Gonzalez, *Proper splittings of Hilbert space operators*,
  arXiv:2403.10247 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProduct InnerProductSpace

namespace ContinuousLinearMap

private theorem isIdempotentElem_apply_apply {𝕜 G : Type*} [RCLike 𝕜] [SeminormedAddCommGroup G]
    [NormedSpace 𝕜 G] {P : G →L[𝕜] G} (hP : IsIdempotentElem P) (x : G) :
    P (P x) = P x :=
  DFunLike.congr_fun hP x

private theorem isIdempotentElem_apply_of_mem_range {𝕜 G : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] {P : G →L[𝕜] G} (hP : IsIdempotentElem P)
    {y : G} (hy : y ∈ P.range) : P y = y := by
  rcases hy with ⟨z, rfl⟩
  exact isIdempotentElem_apply_apply hP z

private theorem isClosed_range_of_isIdempotentElem {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {P : G →L[𝕜] G} (hP : IsIdempotentElem P) :
    IsClosed (P.range : Set G) := by
  have heq : P.range = (1 - P).ker := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
    refine ⟨?_, fun hy ↦ ⟨y, ?_⟩⟩
    · rintro ⟨z, rfl⟩
      rw [sub_apply, one_def, id_apply, isIdempotentElem_apply_apply hP z, sub_self]
    · rw [sub_apply, one_def, id_apply, sub_eq_zero] at hy
      exact hy.symm
  rw [heq]
  exact (1 - P).isClosed_ker

/-! ### Star order (`StarOrder`) -/

section StarOrder

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The **star order** $S \overset{*}{\le} T$ on bounded operators between complete Hilbert spaces:
there exist orthogonal projections `P : F →L[𝕜] F` and `Q : E →L[𝕜] E` such that `S = P ∘L T` and
`S.adjoint = Q ∘L T.adjoint`. -/
def StarOrder (S T : E →L[𝕜] F) : Prop :=
  ∃ (P : F →L[𝕜] F) (Q : E →L[𝕜] E),
    IsStarProjection P ∧ IsStarProjection Q ∧ S = P ∘L T ∧ S.adjoint = Q ∘L T.adjoint

/-- Definitional unfolding of `ContinuousLinearMap.StarOrder`. -/
theorem starOrder_def :
    StarOrder (𝕜 := 𝕜) (E := E) (F := F) = fun S T ↦
      ∃ (P : F →L[𝕜] F) (Q : E →L[𝕜] E),
        IsStarProjection P ∧ IsStarProjection Q ∧ S = P ∘L T ∧ S.adjoint = Q ∘L T.adjoint := by
  ext S T
  rfl

/-- Definitional characterization of `ContinuousLinearMap.StarOrder`. -/
theorem starOrder_iff (S T : E →L[𝕜] F) :
    S.StarOrder T ↔
      ∃ (P : F →L[𝕜] F) (Q : E →L[𝕜] E),
        IsStarProjection P ∧ IsStarProjection Q ∧ S = P ∘L T ∧ S.adjoint = Q ∘L T.adjoint :=
  Iff.rfl

/-- The star order is reflexive on `E →L[𝕜] F`. -/
@[refl]
theorem starOrder_refl (T : E →L[𝕜] F) : T.StarOrder T :=
  ⟨1, 1, ⟨IsIdempotentElem.one, .one _⟩, ⟨IsIdempotentElem.one, .one _⟩,
    by rw [one_def, id_comp], by rw [one_def, id_comp]⟩

/-- The zero operator is below every operator in the star order. -/
theorem zero_starOrder (T : E →L[𝕜] F) : (0 : E →L[𝕜] F).StarOrder T :=
  ⟨0, 0, ⟨IsIdempotentElem.zero, .zero _⟩, ⟨IsIdempotentElem.zero, .zero _⟩,
    (zero_comp T).symm, by simp⟩

/-- An operator is star-below `0` if and only if it is `0`. -/
theorem starOrder_zero_iff (S : E →L[𝕜] F) : S.StarOrder 0 ↔ S = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, -, -, -, rfl, -⟩
    exact comp_zero P
  · rintro rfl
    exact starOrder_refl 0

/-- Taking Hilbert-space adjoints preserves and reflects the star order. -/
theorem starOrder_adjoint_iff (S T : E →L[𝕜] F) :
    S.adjoint.StarOrder T.adjoint ↔ S.StarOrder T := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, P, hQ, hP, h1, h2⟩
    rw [adjoint_adjoint, adjoint_adjoint] at h2
    exact ⟨P, Q, hP, hQ, h2, h1⟩
  · rintro ⟨P, Q, hP, hQ, h1, h2⟩
    refine ⟨Q, P, hQ, hP, h2, ?_⟩
    simpa only [adjoint_adjoint] using h1

/-- Forward adjoint preservation for `StarOrder`. -/
theorem StarOrder.adjoint {S T : E →L[𝕜] F} (h : S.StarOrder T) :
    S.adjoint.StarOrder T.adjoint :=
  (starOrder_adjoint_iff S T).mpr h

omit [CompleteSpace E] in
private theorem starProjection_closure_range_comp_self (S : E →L[𝕜] F) :
    S.range.topologicalClosure.starProjection ∘L S = S := by
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr (S.range.le_topologicalClosure ⟨x, rfl⟩)

private theorem starProjection_orthogonal_ker_eq_closure_range_adjoint (S : E →L[𝕜] F) :
    S.kerᗮ.starProjection = S.adjoint.range.topologicalClosure.starProjection := by
  rw [IsStarProjection.ext_iff isStarProjection_starProjection isStarProjection_starProjection,
    Submodule.range_starProjection, Submodule.range_starProjection, S.orthogonal_ker]

private theorem eq_starProjection_comp_of_adjoint_comp_eq {S T : E →L[𝕜] F}
    (h : S.adjoint ∘L S = S.adjoint ∘L T) :
    S = S.range.topologicalClosure.starProjection ∘L T := by
  have hcl : S.range.topologicalClosure = S.adjoint.kerᗮ := by
    simpa only [adjoint_adjoint] using S.adjoint.orthogonal_ker.symm
  have hzero : S.range.topologicalClosure.starProjection ∘L (T - S) = 0 := by
    ext x
    rw [comp_apply, zero_apply]
    have hker : (T - S) x ∈ S.adjoint.ker := by
      change S.adjoint ((T - S) x) = 0
      rw [sub_apply, map_sub, ← comp_apply, ← comp_apply, h, sub_self]
    have horth : (T - S) x ∈ (S.range.topologicalClosure)ᗮ := by
      rw [hcl]
      exact S.adjoint.ker.le_orthogonal_orthogonal hker
    rw [← Submodule.ker_starProjection] at horth
    exact horth
  have hsub : S.range.topologicalClosure.starProjection ∘L T -
      S.range.topologicalClosure.starProjection ∘L S = 0 := by rwa [← comp_sub]
  rw [sub_eq_zero, starProjection_closure_range_comp_self] at hsub
  exact hsub.symm

/-- **Drazin's algebraic characterization of the star order.** For bounded operators
`S T : E →L[𝕜] F`, `S.StarOrder T` holds if and only if `S.adjoint ∘L S = S.adjoint ∘L T` and
`S ∘L S.adjoint = T ∘L S.adjoint`. -/
theorem starOrder_iff_adjoint_comp_eq (S T : E →L[𝕜] F) :
    S.StarOrder T ↔
      S.adjoint ∘L S = S.adjoint ∘L T ∧ S ∘L S.adjoint = T ∘L S.adjoint := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rintro ⟨P, Q, hP, hQ, hST, hSTadj⟩
    have hP_adj : P.adjoint = P := hP.isSelfAdjoint.adjoint_eq
    have hQ_adj : Q.adjoint = Q := hQ.isSelfAdjoint.adjoint_eq
    have hP_idem : P ∘L P = P := mul_def P P ▸ hP.isIdempotentElem
    have hQ_idem : Q ∘L Q = Q := mul_def Q Q ▸ hQ.isIdempotentElem
    have hST' : S = T ∘L Q := by
      simpa only [adjoint_adjoint, adjoint_comp, hQ_adj] using
        congr_arg ContinuousLinearMap.adjoint hSTadj
    constructor
    · calc
        S.adjoint ∘L S = (T.adjoint ∘L P.adjoint) ∘L (P ∘L T) := by rw [hST, adjoint_comp]
        _ = T.adjoint ∘L (P ∘L P) ∘L T := by rw [hP_adj]; rfl
        _ = (T.adjoint ∘L P.adjoint) ∘L T := by rw [hP_idem, hP_adj]; rfl
        _ = S.adjoint ∘L T := by rw [← adjoint_comp, ← hST]
    · calc
        S ∘L S.adjoint = (T ∘L Q) ∘L (Q ∘L T.adjoint) := by rw [← hST', hSTadj]
        _ = T ∘L (Q ∘L Q) ∘L T.adjoint := rfl
        _ = T ∘L (Q ∘L T.adjoint) := by rw [hQ_idem]
        _ = T ∘L S.adjoint := by rw [← hSTadj]
  · have h2' : S.adjoint.adjoint ∘L S.adjoint = S.adjoint.adjoint ∘L T.adjoint := by
      simpa only [adjoint_comp, adjoint_adjoint] using congr_arg ContinuousLinearMap.adjoint h2
    exact ⟨_, _, isStarProjection_starProjection, isStarProjection_starProjection,
      eq_starProjection_comp_of_adjoint_comp_eq h1,
      eq_starProjection_comp_of_adjoint_comp_eq h2'⟩

/-- **Canonical orthogonal-projection characterization of the star order.** `S.StarOrder T` holds if
and only if `S` and `S.adjoint` are obtained from `T` and `T.adjoint` by left-composing with the
orthogonal projections onto `S.range.topologicalClosure` and
`S.adjoint.range.topologicalClosure`. -/
theorem starOrder_iff_starProjection (S T : E →L[𝕜] F) :
    S.StarOrder T ↔
      S = S.range.topologicalClosure.starProjection ∘L T ∧
        S.adjoint = S.adjoint.range.topologicalClosure.starProjection ∘L T.adjoint := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨_, _, isStarProjection_starProjection,
    isStarProjection_starProjection, h1, h2⟩⟩
  obtain ⟨h1, h2⟩ := (starOrder_iff_adjoint_comp_eq S T).mp h
  have h2' : S.adjoint.adjoint ∘L S.adjoint = S.adjoint.adjoint ∘L T.adjoint := by
    simpa only [adjoint_comp, adjoint_adjoint] using congr_arg ContinuousLinearMap.adjoint h2
  exact ⟨eq_starProjection_comp_of_adjoint_comp_eq h1,
    eq_starProjection_comp_of_adjoint_comp_eq h2'⟩

/-- Two-sided canonical orthogonal-projection characterization of `StarOrder` via
`S.range.topologicalClosure.starProjection` on the left and `S.kerᗮ.starProjection` on the right. -/
theorem starOrder_iff_starProjection_orthogonal_ker (S T : E →L[𝕜] F) :
    S.StarOrder T ↔
      S = S.range.topologicalClosure.starProjection ∘L T ∧
        S = T ∘L S.kerᗮ.starProjection := by
  rw [starOrder_iff_starProjection, ← starProjection_orthogonal_ker_eq_closure_range_adjoint]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [adjoint_adjoint, adjoint_comp,
      (isSelfAdjoint_starProjection _).adjoint_eq] using congr_arg ContinuousLinearMap.adjoint h
  · simpa only [adjoint_comp,
      (isSelfAdjoint_starProjection _).adjoint_eq] using congr_arg ContinuousLinearMap.adjoint h

/-- Closed-range specialization of `starOrder_iff_starProjection`: when `S.range` and
`S.adjoint.range` admit orthogonal projections (equivalently when `S.range` is closed),
`S.StarOrder T` holds if and only if `S = S.range.starProjection ∘L T` and
`S = T ∘L S.adjoint.range.starProjection`. -/
theorem starOrder_iff_starProjection_of_hasOrthogonalProjection (S T : E →L[𝕜] F)
    [S.range.HasOrthogonalProjection] [S.adjoint.range.HasOrthogonalProjection] :
    S.StarOrder T ↔
      S = S.range.starProjection ∘L T ∧ S = T ∘L S.adjoint.range.starProjection := by
  have hP : S.range.topologicalClosure.starProjection = S.range.starProjection := by
    rw [IsStarProjection.ext_iff isStarProjection_starProjection isStarProjection_starProjection,
      Submodule.range_starProjection, Submodule.range_starProjection]
    have hcl : IsClosed (S.range : Set F) := by
      rw [← Submodule.range_starProjection S.range]
      exact isClosed_range_of_isIdempotentElem
        (Submodule.isIdempotentElem_starProjection (K := S.range))
    exact hcl.submodule_topologicalClosure_eq
  have hQ : S.kerᗮ.starProjection = S.adjoint.range.starProjection := by
    rw [starProjection_orthogonal_ker_eq_closure_range_adjoint,
      IsStarProjection.ext_iff isStarProjection_starProjection isStarProjection_starProjection,
      Submodule.range_starProjection, Submodule.range_starProjection]
    have hcl : IsClosed (S.adjoint.range : Set E) := by
      rw [← Submodule.range_starProjection S.adjoint.range]
      exact isClosed_range_of_isIdempotentElem
        (Submodule.isIdempotentElem_starProjection (K := S.adjoint.range))
    exact hcl.submodule_topologicalClosure_eq
  rw [starOrder_iff_starProjection_orthogonal_ker, hP, hQ]

/-- If `S.StarOrder T`, then `S.range ≤ T.range`. -/
theorem StarOrder.range_le {S T : E →L[𝕜] F} (h : S.StarOrder T) : S.range ≤ T.range := by
  have h2 := ((starOrder_iff_starProjection_orthogonal_ker S T).mp h).2
  rintro _ ⟨x, rfl⟩
  change S x ∈ T.range
  rw [h2]
  exact ⟨S.kerᗮ.starProjection x, rfl⟩

/-- If `S.StarOrder T`, then `S.adjoint.range ≤ T.adjoint.range`. -/
theorem StarOrder.range_adjoint_le {S T : E →L[𝕜] F} (h : S.StarOrder T) :
    S.adjoint.range ≤ T.adjoint.range :=
  h.adjoint.range_le

/-- If `S.StarOrder T`, then `T.ker ≤ S.ker`. -/
theorem StarOrder.ker_le {S T : E →L[𝕜] F} (h : S.StarOrder T) : T.ker ≤ S.ker := by
  have h1 := ((starOrder_iff_starProjection S T).mp h).1
  intro x hx
  have hx0 : T x = 0 := hx
  change S x = 0
  rw [h1, comp_apply, hx0, map_zero]

/-- If `S.StarOrder T`, then `‖S‖ ≤ ‖T‖`. -/
theorem StarOrder.opNorm_le {S T : E →L[𝕜] F} (h : S.StarOrder T) : ‖S‖ ≤ ‖T‖ := by
  rw [((starOrder_iff_starProjection S T).mp h).1]
  calc
    ‖S.range.topologicalClosure.starProjection ∘L T‖ ≤
        ‖S.range.topologicalClosure.starProjection‖ * ‖T‖ := opNorm_comp_le _ _
    _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le _) (norm_nonneg T)
    _ = ‖T‖ := one_mul ‖T‖

/-- The star order is antisymmetric on `E →L[𝕜] F`. -/
theorem StarOrder.antisymm {S T : E →L[𝕜] F} (hST : S.StarOrder T) (hTS : T.StarOrder S) :
    S = T := by
  have h1 := ((starOrder_iff_adjoint_comp_eq S T).mp hST).1
  have h2 := ((starOrder_iff_adjoint_comp_eq T S).mp hTS).1
  have hcomp : (T - S).adjoint ∘L (T - S) = 0 := by
    calc
      (T - S).adjoint ∘L (T - S) =
          (T.adjoint ∘L T - T.adjoint ∘L S) - (S.adjoint ∘L T - S.adjoint ∘L S) := by
        rw [map_sub, sub_comp, comp_sub, comp_sub]
      _ = (T.adjoint ∘L S - T.adjoint ∘L S) - (S.adjoint ∘L S - S.adjoint ∘L S) := by
        rw [h2, ← h1]
      _ = 0 := by rw [sub_self, sub_self, sub_zero]
  ext x
  symm
  rw [← sub_eq_zero, ← sub_apply, ← norm_eq_zero]
  have hsq : ‖(T - S) x‖ ^ 2 = 0 := by
    rw [apply_norm_sq_eq_inner_adjoint_left]
    have hinner : ⟪((T - S).adjoint ∘L (T - S)) x, x⟫_𝕜 = 0 := by
      rw [hcomp, zero_apply, inner_zero_left]
    simpa only [comp_apply, RCLike.zero_re] using congrArg RCLike.re hinner
  exact sq_eq_zero_iff.mp hsq

/-- The star order is transitive on `E →L[𝕜] F`. -/
theorem StarOrder.trans {R S T : E →L[𝕜] F} (hRS : R.StarOrder S) (hST : S.StarOrder T) :
    R.StarOrder T := by
  have hle1 : R.range.topologicalClosure ≤ S.range.topologicalClosure :=
    Submodule.topologicalClosure_mono hRS.range_le
  have hle2 : R.adjoint.range.topologicalClosure ≤ S.adjoint.range.topologicalClosure :=
    Submodule.topologicalClosure_mono hRS.range_adjoint_le
  obtain ⟨hR1, hR2⟩ := (starOrder_iff_starProjection R S).mp hRS
  obtain ⟨hS1, hS2⟩ := (starOrder_iff_starProjection S T).mp hST
  refine (starOrder_iff_starProjection R T).mpr ⟨?_, ?_⟩
  · calc
      R = R.range.topologicalClosure.starProjection ∘L S := hR1
      _ = R.range.topologicalClosure.starProjection ∘L
          (S.range.topologicalClosure.starProjection ∘L T) := by rw [← hS1]
      _ = (R.range.topologicalClosure.starProjection ∘L
          S.range.topologicalClosure.starProjection) ∘L T := rfl
      _ = R.range.topologicalClosure.starProjection ∘L T := by
        rw [Submodule.starProjection_comp_starProjection_of_le hle1]
  · calc
      R.adjoint = R.adjoint.range.topologicalClosure.starProjection ∘L S.adjoint := hR2
      _ = R.adjoint.range.topologicalClosure.starProjection ∘L
          (S.adjoint.range.topologicalClosure.starProjection ∘L T.adjoint) := by rw [← hS2]
      _ = (R.adjoint.range.topologicalClosure.starProjection ∘L
          S.adjoint.range.topologicalClosure.starProjection) ∘L T.adjoint := rfl
      _ = R.adjoint.range.topologicalClosure.starProjection ∘L T.adjoint := by
        rw [Submodule.starProjection_comp_starProjection_of_le hle2]

private theorem isOrtho_range_sub_iff_adjoint_comp_eq (S T : E →L[𝕜] F) :
    S.range ⟂ (T - S).range ↔ S.adjoint ∘L S = S.adjoint ∘L T := by
  rw [Submodule.isOrtho_iff_inner_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext y
    apply ext_inner_left 𝕜
    intro x
    have h0 : ⟪S x, (T - S) y⟫_𝕜 = 0 := h (S x) ⟨x, rfl⟩ ((T - S) y) ⟨y, rfl⟩
    rw [← adjoint_inner_right, sub_apply, map_sub, inner_sub_right, sub_eq_zero] at h0
    simpa only [comp_apply] using h0.symm
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change ⟪S x, (T - S) y⟫_𝕜 = 0
    rw [← adjoint_inner_right, sub_apply, map_sub, ← comp_apply, ← comp_apply, h, sub_self,
      inner_zero_right]

/-- **Orthogonal range-decomposition characterization of the star order.** `S.StarOrder T` holds if
and only if `T.range` decomposes orthogonally as `S.range ⊔ (T - S).range` and `T.adjoint.range`
decomposes orthogonally as `S.adjoint.range ⊔ (T.adjoint - S.adjoint).range`. -/
theorem starOrder_iff_orthogonal_range_decomp (S T : E →L[𝕜] F) :
    S.StarOrder T ↔
      (S.range ⟂ (T - S).range ∧ T.range = S.range ⊔ (T - S).range) ∧
        (S.adjoint.range ⟂ (T.adjoint - S.adjoint).range ∧
          T.adjoint.range = S.adjoint.range ⊔ (T.adjoint - S.adjoint).range) := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨ho1, _⟩, ⟨ho2, _⟩⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := (starOrder_iff_adjoint_comp_eq S T).mp h
    have h2' : S.adjoint.adjoint ∘L S.adjoint = S.adjoint.adjoint ∘L T.adjoint := by
      simpa only [adjoint_comp, adjoint_adjoint] using congr_arg ContinuousLinearMap.adjoint h2
    refine ⟨⟨(isOrtho_range_sub_iff_adjoint_comp_eq S T).mpr h1, ?_⟩,
      ⟨(isOrtho_range_sub_iff_adjoint_comp_eq S.adjoint T.adjoint).mpr h2', ?_⟩⟩
    · refine le_antisymm ?_ (sup_le h.range_le ?_)
      · rintro _ ⟨x, rfl⟩
        have hsum : T x = S x + (T - S) x := by rw [sub_apply, add_sub_cancel]
        exact hsum ▸ Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
      · rintro _ ⟨x, rfl⟩
        exact T.range.sub_mem ⟨x, rfl⟩ (h.range_le ⟨x, rfl⟩)
    · refine le_antisymm ?_ (sup_le h.range_adjoint_le ?_)
      · rintro _ ⟨y, rfl⟩
        have hsum : T.adjoint y = S.adjoint y + (T.adjoint - S.adjoint) y := by
          rw [sub_apply, add_sub_cancel]
        exact hsum ▸ Submodule.add_mem_sup ⟨y, rfl⟩ ⟨y, rfl⟩
      · rintro _ ⟨y, rfl⟩
        exact T.adjoint.range.sub_mem ⟨y, rfl⟩ (h.range_adjoint_le ⟨y, rfl⟩)
  · rw [starOrder_iff_adjoint_comp_eq]
    have h1 := (isOrtho_range_sub_iff_adjoint_comp_eq S T).mp ho1
    have h2' := (isOrtho_range_sub_iff_adjoint_comp_eq S.adjoint T.adjoint).mp ho2
    refine ⟨h1, ?_⟩
    simpa only [adjoint_comp, adjoint_adjoint] using congr_arg ContinuousLinearMap.adjoint h2'

/-! ### Polar decomposition and modulus monotonicity under the star order -/

/-- Under `S.StarOrder T`, the orthogonal projection `S.kerᗮ.starProjection` commutes with
`T.modulus`. -/
theorem StarOrder.commute_starProjection_modulus {S T : E →L[𝕜] F} (h : S.StarOrder T) :
    Commute S.kerᗮ.starProjection T.modulus := by
  apply commute_modulus_of_commute
  have h1 := ((starOrder_iff_adjoint_comp_eq S T).mp h).1
  have h1' : S.adjoint ∘L S = T.adjoint ∘L S := by
    simpa only [adjoint_comp, adjoint_adjoint] using congr_arg ContinuousLinearMap.adjoint h1
  have hQ_right : S = T ∘L S.kerᗮ.starProjection :=
    ((starOrder_iff_starProjection_orthogonal_ker S T).mp h).2
  have hQ_left : S.adjoint = S.kerᗮ.starProjection ∘L T.adjoint := by
    rw [starProjection_orthogonal_ker_eq_closure_range_adjoint]
    exact ((starOrder_iff_starProjection S T).mp h).2
  change S.kerᗮ.starProjection ∘L (T.adjoint ∘L T) = (T.adjoint ∘L T) ∘L S.kerᗮ.starProjection
  calc
    S.kerᗮ.starProjection ∘L (T.adjoint ∘L T) =
        (S.kerᗮ.starProjection ∘L T.adjoint) ∘L T := rfl
    _ = S.adjoint ∘L T := by rw [← hQ_left]
    _ = S.adjoint ∘L S := h1.symm
    _ = T.adjoint ∘L S := h1'
    _ = T.adjoint ∘L (T ∘L S.kerᗮ.starProjection) := by rw [← hQ_right]
    _ = (T.adjoint ∘L T) ∘L S.kerᗮ.starProjection := rfl

/-- Under `S.StarOrder T`, `S.modulus = S.kerᗮ.starProjection ∘L T.modulus`. -/
theorem StarOrder.modulus_eq {S T : E →L[𝕜] F} (h : S.StarOrder T) :
    S.modulus = S.kerᗮ.starProjection ∘L T.modulus := by
  symm
  rw [eq_modulus_iff]
  let Q : E →L[𝕜] E := S.kerᗮ.starProjection
  have hcomm : Q ∘L T.modulus = T.modulus ∘L Q := h.commute_starProjection_modulus
  have hQ_idem : Q ∘L Q = Q :=
    mul_def Q Q ▸ Submodule.isIdempotentElem_starProjection (K := S.kerᗮ)
  have hQ_sa : IsSelfAdjoint Q := isSelfAdjoint_starProjection S.kerᗮ
  have hQ_left : S.adjoint = Q ∘L T.adjoint := by
    dsimp only [Q]
    rw [starProjection_orthogonal_ker_eq_closure_range_adjoint]
    exact ((starOrder_iff_starProjection S T).mp h).2
  have h1 := ((starOrder_iff_adjoint_comp_eq S T).mp h).1
  refine ⟨?_, ?_⟩
  · have hconj : Q ∘L T.modulus = Q.adjoint ∘L T.modulus ∘L Q := by
      calc
        Q ∘L T.modulus = (Q ∘L Q) ∘L T.modulus := by rw [hQ_idem]
        _ = Q ∘L (T.modulus ∘L Q) := by rw [comp_assoc, hcomm]
        _ = Q.adjoint ∘L T.modulus ∘L Q := by conv_rhs => rw [hQ_sa.adjoint_eq]
    rw [hconj, isPositive_def']
    refine ⟨(isSelfAdjoint_modulus T).adjoint_conj Q, fun x ↦ ?_⟩
    rw [reApplyInnerSelf, comp_apply, comp_apply, adjoint_inner_left]
    exact (isPositive_modulus T).re_inner_nonneg_left (Q x)
  · calc
      (Q ∘L T.modulus) ∘L (Q ∘L T.modulus) = Q ∘L (T.modulus ∘L Q) ∘L T.modulus := rfl
      _ = Q ∘L (Q ∘L T.modulus) ∘L T.modulus := by rw [← hcomm]
      _ = (Q ∘L Q) ∘L (T.modulus ∘L T.modulus) := rfl
      _ = (Q ∘L T.adjoint) ∘L T := by rw [hQ_idem, modulus_comp_modulus]; rfl
      _ = S.adjoint ∘L T := by rw [← hQ_left]
      _ = S.adjoint ∘L S := h1.symm

/-- Under `S.StarOrder T`, `S.modulus = T.modulus ∘L S.kerᗮ.starProjection`. -/
theorem StarOrder.modulus_eq_comp_starProjection {S T : E →L[𝕜] F} (h : S.StarOrder T) :
    S.modulus = T.modulus ∘L S.kerᗮ.starProjection :=
  h.modulus_eq.trans h.commute_starProjection_modulus

/-- **Modulus monotonicity under the star order** (Antezana–Cano–Mosconi–Stojanoff 2010):
if `S.StarOrder T`, then `S.modulus.StarOrder T.modulus`. -/
theorem StarOrder.modulus_starOrder {S T : E →L[𝕜] F} (h : S.StarOrder T) :
    S.modulus.StarOrder T.modulus := by
  refine ⟨S.kerᗮ.starProjection, S.kerᗮ.starProjection,
    isStarProjection_starProjection, isStarProjection_starProjection, h.modulus_eq, ?_⟩
  rw [adjoint_modulus, adjoint_modulus]
  exact h.modulus_eq

private theorem polarFactor_eq_comp_starProjection {S T : E →L[𝕜] F} (h : S.StarOrder T) :
    S.polarFactor = T.polarFactor ∘L S.kerᗮ.starProjection := by
  symm
  refine eq_polarFactor ?_ fun x hx ↦ ?_
  · let Q : E →L[𝕜] E := S.kerᗮ.starProjection
    have hQ_idem : Q ∘L Q = Q :=
      mul_def Q Q ▸ Submodule.isIdempotentElem_starProjection (K := S.kerᗮ)
    have hcomm : Q ∘L T.modulus = T.modulus ∘L Q := h.commute_starProjection_modulus
    have hQ_right : S = T ∘L Q :=
      ((starOrder_iff_starProjection_orthogonal_ker S T).mp h).2
    calc
      (T.polarFactor ∘L Q) ∘L S.modulus =
          (T.polarFactor ∘L Q) ∘L (T.modulus ∘L Q) := by rw [h.modulus_eq_comp_starProjection]
      _ = T.polarFactor ∘L (Q ∘L T.modulus) ∘L Q := rfl
      _ = T.polarFactor ∘L (T.modulus ∘L Q) ∘L Q := by rw [hcomm]
      _ = (T.polarFactor ∘L T.modulus) ∘L (Q ∘L Q) := rfl
      _ = T ∘L Q := by rw [polarFactor_comp_modulus, hQ_idem]
      _ = S := hQ_right.symm
  · have hx' : x ∈ (S.kerᗮ)ᗮ := S.ker.le_orthogonal_orthogonal hx
    rw [← Submodule.ker_starProjection] at hx'
    have hx0 : S.kerᗮ.starProjection x = 0 := hx'
    rw [comp_apply, hx0, map_zero]

/-- **Polar-factor projection identities under the star order**
(Antezana–Cano–Mosconi–Stojanoff 2010): if `S.StarOrder T`, then
`S.polarFactor = T.polarFactor ∘L S.kerᗮ.starProjection` and
`S.polarFactor = S.range.topologicalClosure.starProjection ∘L T.polarFactor`. -/
theorem StarOrder.polarFactor_eq {S T : E →L[𝕜] F} (h : S.StarOrder T) :
    S.polarFactor = T.polarFactor ∘L S.kerᗮ.starProjection ∧
      S.polarFactor = S.range.topologicalClosure.starProjection ∘L T.polarFactor := by
  refine ⟨polarFactor_eq_comp_starProjection h, ?_⟩
  have hadj := polarFactor_eq_comp_starProjection h.adjoint
  rw [polarFactor_adjoint, polarFactor_adjoint,
    starProjection_orthogonal_ker_eq_closure_range_adjoint, adjoint_adjoint] at hadj
  simpa only [adjoint_adjoint, adjoint_comp,
    (isSelfAdjoint_starProjection _).adjoint_eq] using congr_arg ContinuousLinearMap.adjoint hadj

/-- **Polar-factor monotonicity under the star order**
(Antezana–Cano–Mosconi–Stojanoff 2010): if `S.StarOrder T`, then
`S.polarFactor.StarOrder T.polarFactor`. -/
theorem StarOrder.polarFactor_starOrder {S T : E →L[𝕜] F} (h : S.StarOrder T) :
    S.polarFactor.StarOrder T.polarFactor := by
  obtain ⟨h1, h2⟩ := h.polarFactor_eq
  refine ⟨S.range.topologicalClosure.starProjection, S.kerᗮ.starProjection,
    isStarProjection_starProjection, isStarProjection_starProjection, h2, ?_⟩
  simpa only [adjoint_comp,
    (isSelfAdjoint_starProjection _).adjoint_eq] using congr_arg ContinuousLinearMap.adjoint h1

end StarOrder

/-! ### Minus order (`MinusOrder`) -/

section MinusOrder

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The **minus order** $S \overset{-}{\le} T$ on bounded operators between complete Hilbert spaces:
there exist bounded idempotents `P : F →L[𝕜] F` and `Q : E →L[𝕜] E` such that `S = P ∘L T` and
`S.adjoint = Q ∘L T.adjoint`. -/
def MinusOrder (S T : E →L[𝕜] F) : Prop :=
  ∃ (P : F →L[𝕜] F) (Q : E →L[𝕜] E),
    IsIdempotentElem P ∧ IsIdempotentElem Q ∧ S = P ∘L T ∧ S.adjoint = Q ∘L T.adjoint

/-- Definitional unfolding of `ContinuousLinearMap.MinusOrder`. -/
theorem minusOrder_def :
    MinusOrder (𝕜 := 𝕜) (E := E) (F := F) = fun S T ↦
      ∃ (P : F →L[𝕜] F) (Q : E →L[𝕜] E),
        IsIdempotentElem P ∧ IsIdempotentElem Q ∧ S = P ∘L T ∧ S.adjoint = Q ∘L T.adjoint := by
  ext S T
  rfl

/-- Definitional characterization of `ContinuousLinearMap.MinusOrder`. -/
theorem minusOrder_iff (S T : E →L[𝕜] F) :
    S.MinusOrder T ↔
      ∃ (P : F →L[𝕜] F) (Q : E →L[𝕜] E),
        IsIdempotentElem P ∧ IsIdempotentElem Q ∧ S = P ∘L T ∧ S.adjoint = Q ∘L T.adjoint :=
  Iff.rfl

/-- Every star-order relation implies the corresponding minus-order relation. -/
theorem StarOrder.minusOrder {S T : E →L[𝕜] F} (h : S.StarOrder T) : S.MinusOrder T := by
  rcases h with ⟨P, Q, hP, hQ, h1, h2⟩
  exact ⟨P, Q, hP.isIdempotentElem, hQ.isIdempotentElem, h1, h2⟩

/-- The minus order is reflexive on `E →L[𝕜] F`. -/
@[refl]
theorem minusOrder_refl (T : E →L[𝕜] F) : T.MinusOrder T :=
  (starOrder_refl T).minusOrder

/-- The zero operator is below every operator in the minus order. -/
theorem zero_minusOrder (T : E →L[𝕜] F) : (0 : E →L[𝕜] F).MinusOrder T :=
  (zero_starOrder T).minusOrder

/-- An operator is minus-below `0` if and only if it is `0`. -/
theorem minusOrder_zero_iff (S : E →L[𝕜] F) : S.MinusOrder 0 ↔ S = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, -, -, -, rfl, -⟩
    exact comp_zero P
  · rintro rfl
    exact minusOrder_refl 0

/-- Taking Hilbert-space adjoints preserves and reflects the minus order. -/
theorem minusOrder_adjoint_iff (S T : E →L[𝕜] F) :
    S.adjoint.MinusOrder T.adjoint ↔ S.MinusOrder T := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, P, hQ, hP, h1, h2⟩
    rw [adjoint_adjoint, adjoint_adjoint] at h2
    exact ⟨P, Q, hP, hQ, h2, h1⟩
  · rintro ⟨P, Q, hP, hQ, h1, h2⟩
    refine ⟨Q, P, hQ, hP, h2, ?_⟩
    simpa only [adjoint_adjoint] using h1

/-- Forward adjoint preservation for `MinusOrder`. -/
theorem MinusOrder.adjoint {S T : E →L[𝕜] F} (h : S.MinusOrder T) :
    S.adjoint.MinusOrder T.adjoint :=
  (minusOrder_adjoint_iff S T).mpr h

/-- If `S.MinusOrder T`, then `S.range ≤ T.range`. -/
theorem MinusOrder.range_le {S T : E →L[𝕜] F} (h : S.MinusOrder T) : S.range ≤ T.range := by
  rcases h with ⟨-, Q, -, -, -, hSTadj⟩
  have hST : S = T ∘L Q.adjoint := by
    simpa only [adjoint_adjoint, adjoint_comp] using congr_arg ContinuousLinearMap.adjoint hSTadj
  rintro _ ⟨x, rfl⟩
  change S x ∈ T.range
  rw [hST]
  exact ⟨Q.adjoint x, rfl⟩

/-- If `S.MinusOrder T`, then `S.adjoint.range ≤ T.adjoint.range`. -/
theorem MinusOrder.range_adjoint_le {S T : E →L[𝕜] F} (h : S.MinusOrder T) :
    S.adjoint.range ≤ T.adjoint.range :=
  h.adjoint.range_le

/-- If `S.MinusOrder T`, then `T.ker ≤ S.ker`. -/
theorem MinusOrder.ker_le {S T : E →L[𝕜] F} (h : S.MinusOrder T) : T.ker ≤ S.ker := by
  rcases h with ⟨P, -, -, -, hST, -⟩
  intro x hx
  have hx0 : T x = 0 := hx
  change S x = 0
  rw [hST, comp_apply, hx0, map_zero]

omit [CompleteSpace E] in
private theorem exists_idempotent_range_eq_closure {S T : E →L[𝕜] F} {P₀ : F →L[𝕜] F}
    (hP₀ : IsIdempotentElem P₀) (hST : S = P₀ ∘L T) :
    ∃ P : F →L[𝕜] F,
      IsIdempotentElem P ∧ P.range = S.range.topologicalClosure ∧ S = P ∘L T := by
  let M₁ : Submodule 𝕜 F := S.range.topologicalClosure
  have hS_le : S.range ≤ P₀.range := by
    rw [hST]
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, rfl⟩
  have hM₁_le : M₁ ≤ P₀.range := by
    rw [← (isClosed_range_of_isIdempotentElem hP₀).submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_mono hS_le
  let P₁ : F →L[𝕜] F := M₁.starProjection ∘L P₀
  have hP₁_fix : ∀ y ∈ M₁, P₁ y = y := fun y hy ↦ by
    change M₁.starProjection (P₀ y) = y
    rw [isIdempotentElem_apply_of_mem_range hP₀ (hM₁_le hy),
      Submodule.starProjection_eq_self_iff.mpr hy]
  have hP₁_mem : ∀ x : F, P₁ x ∈ M₁ := fun x ↦ Submodule.starProjection_apply_mem M₁ (P₀ x)
  refine ⟨P₁, ?_, ?_, ?_⟩
  · ext x
    exact hP₁_fix (P₁ x) (hP₁_mem x)
  · refine le_antisymm ?_ fun y hy ↦ ⟨y, hP₁_fix y hy⟩
    rintro _ ⟨x, rfl⟩
    exact hP₁_mem x
  · calc
      S = M₁.starProjection ∘L S := (starProjection_closure_range_comp_self S).symm
      _ = M₁.starProjection ∘L (P₀ ∘L T) := by rw [← hST]
      _ = P₁ ∘L T := rfl

/-- **Canonical range-fixing characterization of the minus order.** `S.MinusOrder T` holds if and
only if there exist bounded idempotents `P : F →L[𝕜] F` and `Q : E →L[𝕜] E` with ranges equal to
`S.range.topologicalClosure` and `S.adjoint.range.topologicalClosure` such that `S = P ∘L T` and
`S.adjoint = Q ∘L T.adjoint`. -/
theorem minusOrder_iff_exists_range_eq_closure (S T : E →L[𝕜] F) :
    S.MinusOrder T ↔
      ∃ (P : F →L[𝕜] F) (Q : E →L[𝕜] E),
        IsIdempotentElem P ∧ P.range = S.range.topologicalClosure ∧
          IsIdempotentElem Q ∧ Q.range = S.adjoint.range.topologicalClosure ∧
          S = P ∘L T ∧ S.adjoint = Q ∘L T.adjoint := by
  refine ⟨?_, fun ⟨P, Q, hP, _, hQ, _, h1, h2⟩ ↦ ⟨P, Q, hP, hQ, h1, h2⟩⟩
  rintro ⟨P₀, Q₀, hP₀, hQ₀, h1, h2⟩
  obtain ⟨P, hP, hPr, hPT⟩ := exists_idempotent_range_eq_closure hP₀ h1
  obtain ⟨Q, hQ, hQr, hQT⟩ := exists_idempotent_range_eq_closure hQ₀ h2
  exact ⟨P, Q, hP, hPr, hQ, hQr, hPT, hQT⟩

/-- The minus order is antisymmetric on `E →L[𝕜] F`. -/
theorem MinusOrder.antisymm {S T : E →L[𝕜] F} (hST : S.MinusOrder T) (hTS : T.MinusOrder S) :
    S = T := by
  have hT_le_S : T.range ≤ S.range := hTS.range_le
  rcases hST with ⟨P, -, hP, -, hSPT, -⟩
  have hS_le_P : S.range ≤ P.range := by
    rw [hSPT]
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, rfl⟩
  ext x
  rw [hSPT, comp_apply]
  exact isIdempotentElem_apply_of_mem_range hP (hS_le_P (hT_le_S ⟨x, rfl⟩))

/-- The minus order is transitive on `E →L[𝕜] F`. -/
theorem MinusOrder.trans {R S T : E →L[𝕜] F} (hRS : R.MinusOrder S) (hST : S.MinusOrder T) :
    R.MinusOrder T := by
  have hle1 : R.range.topologicalClosure ≤ S.range.topologicalClosure :=
    Submodule.topologicalClosure_mono hRS.range_le
  have hle2 : R.adjoint.range.topologicalClosure ≤ S.adjoint.range.topologicalClosure :=
    Submodule.topologicalClosure_mono hRS.range_adjoint_le
  obtain ⟨P₁, Q₁, hP₁, hP₁r, hQ₁, hQ₁r, hR1, hR2⟩ :=
    (minusOrder_iff_exists_range_eq_closure R S).mp hRS
  obtain ⟨P₂, Q₂, hP₂, hP₂r, hQ₂, hQ₂r, hS1, hS2⟩ :=
    (minusOrder_iff_exists_range_eq_closure S T).mp hST
  have hP₂P₁ : P₂ ∘L P₁ = P₁ := by
    ext y
    refine isIdempotentElem_apply_of_mem_range hP₂ ?_
    rw [hP₂r]
    exact hle1 (hP₁r ▸ ⟨y, rfl⟩)
  have hQ₂Q₁ : Q₂ ∘L Q₁ = Q₁ := by
    ext x
    refine isIdempotentElem_apply_of_mem_range hQ₂ ?_
    rw [hQ₂r]
    exact hle2 (hQ₁r ▸ ⟨x, rfl⟩)
  refine ⟨P₁ ∘L P₂, Q₁ ∘L Q₂, ?_, ?_, ?_, ?_⟩
  · change (P₁ ∘L P₂) ∘L (P₁ ∘L P₂) = P₁ ∘L P₂
    calc
      (P₁ ∘L P₂) ∘L (P₁ ∘L P₂) = P₁ ∘L (P₂ ∘L P₁) ∘L P₂ := rfl
      _ = (P₁ ∘L P₁) ∘L P₂ := by rw [hP₂P₁]; rfl
      _ = P₁ ∘L P₂ := by rw [show P₁ ∘L P₁ = P₁ from mul_def P₁ P₁ ▸ hP₁]
  · change (Q₁ ∘L Q₂) ∘L (Q₁ ∘L Q₂) = Q₁ ∘L Q₂
    calc
      (Q₁ ∘L Q₂) ∘L (Q₁ ∘L Q₂) = Q₁ ∘L (Q₂ ∘L Q₁) ∘L Q₂ := rfl
      _ = (Q₁ ∘L Q₁) ∘L Q₂ := by rw [hQ₂Q₁]; rfl
      _ = Q₁ ∘L Q₂ := by rw [show Q₁ ∘L Q₁ = Q₁ from mul_def Q₁ Q₁ ▸ hQ₁]
  · rw [comp_assoc, ← hS1, ← hR1]
  · rw [comp_assoc, ← hS2, ← hR2]

private theorem exists_idempotent_adjoint_comp_of_range_decomp {S T : E →L[𝕜] F}
    (h1 : Disjoint S.range (T - S).range)
    (h2 : T.range = S.range ⊔ (T - S).range)
    (h4 : T.adjoint.range = S.adjoint.range ⊔ (T.adjoint - S.adjoint).range) :
    ∃ Q : E →L[𝕜] E, IsIdempotentElem Q ∧ S.adjoint = Q ∘L T.adjoint := by
  have hS_le : S.range ≤ T.range := h2.symm ▸ le_sup_left
  let A₀ : E →L[𝕜] E := S.rightFactorThru T
  have hTA₀ : T ∘L A₀ = S := comp_rightFactorThru hS_le
  let R : E →L[𝕜] F := T - S
  have hSR : S + R = T := add_sub_cancel S T
  have hRA₀_SA₀ : ∀ x : E, R (A₀ x) = 0 ∧ S (A₀ x) = S x := by
    intro x
    have hsum : S (A₀ x) + R (A₀ x) = S x := by
      have h := DFunLike.congr_fun hTA₀ x
      rwa [← hSR, add_comp, add_apply] at h
    have hmem : R (A₀ x) ∈ S.range ⊓ R.range := by
      refine ⟨⟨x - A₀ x, ?_⟩, ⟨A₀ x, rfl⟩⟩
      change S (x - A₀ x) = R (A₀ x)
      rw [map_sub, ← hsum, add_sub_cancel_left]
    rw [h1.eq_bot, Submodule.mem_bot] at hmem
    refine ⟨hmem, ?_⟩
    rwa [hmem, add_zero] at hsum
  have hSA₀ : S ∘L A₀ = S := by ext x; exact (hRA₀_SA₀ x).2
  have hRA₀ : R ∘L A₀ = 0 := by ext x; exact (hRA₀_SA₀ x).1
  let Q : E →L[𝕜] E := A₀.adjoint
  have hQS : Q ∘L S.adjoint = S.adjoint := by
    simpa only [adjoint_comp] using congr_arg ContinuousLinearMap.adjoint hSA₀
  have hQR : Q ∘L R.adjoint = 0 := by
    simpa only [adjoint_comp, map_zero] using congr_arg ContinuousLinearMap.adjoint hRA₀
  have hQT : Q ∘L T.adjoint = S.adjoint := by
    have hTadj : T.adjoint = S.adjoint + R.adjoint := by rw [← map_add, hSR]
    rw [hTadj, comp_add, hQS, hQR, add_zero]
  refine ⟨Q, ?_, hQT.symm⟩
  let D : E →L[𝕜] E := Q ∘L Q - Q
  have hS_ker : S.adjoint.range ≤ D.ker := by
    rintro _ ⟨y, rfl⟩
    change (Q ∘L Q - Q) (S.adjoint y) = 0
    rw [sub_apply, comp_apply, ← comp_apply Q S.adjoint, hQS, ← comp_apply Q S.adjoint, hQS,
      sub_self]
  have hR_ker : R.adjoint.range ≤ D.ker := by
    rintro _ ⟨y, rfl⟩
    change (Q ∘L Q - Q) (R.adjoint y) = 0
    rw [sub_apply, comp_apply, ← comp_apply Q R.adjoint, hQR, zero_apply, map_zero, sub_self]
  have hTadj_ker : T.adjoint.range ≤ D.ker := by
    rw [h4]
    exact sup_le hS_ker (by simpa only [R, map_sub] using hR_ker)
  have horth_ker : T.kerᗮ ≤ D.ker := by
    rw [T.orthogonal_ker, ← D.isClosed_ker.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_mono hTadj_ker
  have hker_Q : T.ker ≤ Q.ker := by
    intro z hz
    change A₀.adjoint z = 0
    apply ext_inner_right 𝕜
    intro x
    rw [adjoint_inner_left, inner_zero_left]
    have hinner := (Submodule.mem_orthogonal' T.ker (A₀ x)).mp
      (range_rightFactorThru_le_orthogonal_ker S T ⟨x, rfl⟩) z hz
    exact inner_eq_zero_symm.mp hinner
  have hker_D : T.ker ≤ D.ker := by
    intro z hz
    have hQz : Q z = 0 := hker_Q hz
    change Q (Q z) - Q z = 0
    rw [hQz, map_zero, sub_self]
  have : CompleteSpace ↥T.ker := T.isClosed_ker.completeSpace_coe
  have htop : (⊤ : Submodule 𝕜 E) ≤ D.ker := by
    rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := T.ker)]
    exact sup_le hker_D horth_ker
  have hD0 : D = 0 := by
    ext x
    exact htop Submodule.mem_top
  exact sub_eq_zero.mp hD0

/-- **Djikić–Fongi–Maestripieri range-additivity criterion for the minus order.** If `T.range` is
the algebraic internal direct sum `S.range ⊔ (T - S).range` and `T.adjoint.range` is the algebraic
internal direct sum `S.adjoint.range ⊔ (T.adjoint - S.adjoint).range`, then `S.MinusOrder T`. -/
theorem minusOrder_of_range_decomp {S T : E →L[𝕜] F}
    (h1 : Disjoint S.range (T - S).range)
    (h2 : T.range = S.range ⊔ (T - S).range)
    (h3 : Disjoint S.adjoint.range (T.adjoint - S.adjoint).range)
    (h4 : T.adjoint.range = S.adjoint.range ⊔ (T.adjoint - S.adjoint).range) :
    S.MinusOrder T := by
  obtain ⟨Q, hQ, hQT⟩ := exists_idempotent_adjoint_comp_of_range_decomp h1 h2 h4
  have h4' : S.adjoint.adjoint.range ⊔ (T.adjoint.adjoint - S.adjoint.adjoint).range =
      T.adjoint.adjoint.range := by
    simpa only [adjoint_adjoint] using h2.symm
  obtain ⟨P, hP, hPT⟩ := exists_idempotent_adjoint_comp_of_range_decomp
    (S := S.adjoint) (T := T.adjoint) h3 h4 h4'.symm
  rw [adjoint_adjoint, adjoint_adjoint] at hPT
  exact ⟨P, Q, hP, hQ, hPT, hQT⟩

private theorem minusOrder_imp_range_decomp {S T : E →L[𝕜] F} (h : S.MinusOrder T) :
    Disjoint S.range (T - S).range ∧ T.range = S.range ⊔ (T - S).range := by
  have hle := h.range_le
  rcases h with ⟨P, -, hP, -, hSPT, -⟩
  refine ⟨Submodule.disjoint_def.mpr ?_, le_antisymm ?_ (sup_le hle ?_)⟩
  · rintro y ⟨x₁, rfl⟩ ⟨x₂, hy₂⟩
    have hy₂' : (T - S) x₂ = S x₁ := hy₂
    have hPy1 : P (S x₁) = S x₁ := by
      rw [hSPT, comp_apply]
      exact isIdempotentElem_apply_apply hP (T x₁)
    have hPy2 : P (S x₁) = 0 := by
      rw [← hy₂', sub_apply, hSPT, comp_apply, map_sub, isIdempotentElem_apply_apply hP (T x₂),
        sub_self]
    exact hPy1.symm.trans hPy2
  · rintro _ ⟨x, rfl⟩
    have hsum : T x = S x + (T - S) x := by rw [sub_apply, add_sub_cancel]
    exact hsum ▸ Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact T.range.sub_mem ⟨x, rfl⟩ (hle ⟨x, rfl⟩)

/-- **Full Djikić–Fongi–Maestripieri range-decomposition characterization of the minus order.**
`S.MinusOrder T` holds if and only if `T.range` decomposes as the disjoint supremum
`S.range ⊔ (T - S).range` and `T.adjoint.range` decomposes as the disjoint supremum
`S.adjoint.range ⊔ (T.adjoint - S.adjoint).range`. -/
theorem minusOrder_iff_range_decomp (S T : E →L[𝕜] F) :
    S.MinusOrder T ↔
      (Disjoint S.range (T - S).range ∧ T.range = S.range ⊔ (T - S).range) ∧
        (Disjoint S.adjoint.range (T.adjoint - S.adjoint).range ∧
          T.adjoint.range = S.adjoint.range ⊔ (T.adjoint - S.adjoint).range) :=
  ⟨fun h ↦ ⟨minusOrder_imp_range_decomp h, minusOrder_imp_range_decomp h.adjoint⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ minusOrder_of_range_decomp h1 h2 h3 h4⟩

end MinusOrder

/-! ### Sharp order (`SharpOrder`) -/

section SharpOrder

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The **sharp order** $S \overset{\sharp}{\le} T$ on Hilbert-space endomorphisms `H →L[𝕜] H`:
either `S = T` or there exists a bounded idempotent `Q : H →L[𝕜] H` with `Q.range = S.range` and
`Q.ker = S.ker` such that `S = Q ∘L T` and `S = T ∘L Q`. -/
def SharpOrder (S T : H →L[𝕜] H) : Prop :=
  S = T ∨ ∃ Q : H →L[𝕜] H,
    IsIdempotentElem Q ∧ Q.range = S.range ∧ Q.ker = S.ker ∧ S = Q ∘L T ∧ S = T ∘L Q

/-- Definitional unfolding of `ContinuousLinearMap.SharpOrder`. -/
theorem sharpOrder_def :
    SharpOrder (𝕜 := 𝕜) (H := H) = fun S T ↦
      S = T ∨ ∃ Q : H →L[𝕜] H,
        IsIdempotentElem Q ∧ Q.range = S.range ∧ Q.ker = S.ker ∧ S = Q ∘L T ∧ S = T ∘L Q := by
  ext S T
  rfl

/-- Definitional characterization of `ContinuousLinearMap.SharpOrder`. -/
theorem sharpOrder_iff (S T : H →L[𝕜] H) :
    S.SharpOrder T ↔
      S = T ∨ ∃ Q : H →L[𝕜] H,
        IsIdempotentElem Q ∧ Q.range = S.range ∧ Q.ker = S.ker ∧ S = Q ∘L T ∧ S = T ∘L Q :=
  Iff.rfl

/-- The sharp order is reflexive on `H →L[𝕜] H`. -/
@[refl]
theorem sharpOrder_refl (T : H →L[𝕜] H) : T.SharpOrder T :=
  Or.inl rfl

/-- The zero operator is below every endomorphism in the sharp order. -/
theorem zero_sharpOrder (T : H →L[𝕜] H) : (0 : H →L[𝕜] H).SharpOrder T :=
  Or.inr ⟨0, IsIdempotentElem.zero, rfl, rfl, (zero_comp T).symm, (comp_zero T).symm⟩

/-- An endomorphism is sharp-below `0` if and only if it is `0`. -/
theorem sharpOrder_zero_iff (S : H →L[𝕜] H) : S.SharpOrder 0 ↔ S = 0 := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨Q, -, -, -, rfl, -⟩)
    · rfl
    · exact comp_zero Q
  · rintro rfl
    exact sharpOrder_refl 0

/-- The sharp order is transitive on `H →L[𝕜] H`. -/
theorem SharpOrder.trans {R S T : H →L[𝕜] H} (hRS : R.SharpOrder S) (hST : S.SharpOrder T) :
    R.SharpOrder T := by
  rcases hRS with rfl | ⟨Q₁, hQ₁, hQ₁r, hQ₁k, hR_QS, hR_SQ⟩
  · exact hST
  · rcases hST with rfl | ⟨Q₂, hQ₂, hQ₂r, hQ₂k, hS_QT, hS_TQ⟩
    · exact Or.inr ⟨Q₁, hQ₁, hQ₁r, hQ₁k, hR_QS, hR_SQ⟩
    · have hQ₂Q₁ : Q₂ ∘L Q₁ = Q₁ := by
        ext x
        refine isIdempotentElem_apply_of_mem_range hQ₂ ?_
        rw [hQ₂r]
        have hx : Q₁ x ∈ R.range := hQ₁r ▸ ⟨x, rfl⟩
        rcases hx with ⟨z, hz⟩
        have hz' : R z = Q₁ x := hz
        change Q₁ x ∈ S.range
        rw [← hz', hR_SQ]
        exact ⟨Q₁ z, rfl⟩
      have hQ₁Q₂ : Q₁ ∘L Q₂ = Q₁ := by
        ext x
        have hmem : x - Q₂ x ∈ Q₁.ker := by
          rw [hQ₁k]
          have hS0 : S (x - Q₂ x) = 0 := by
            have hk : x - Q₂ x ∈ Q₂.ker := by
              change Q₂ (x - Q₂ x) = 0
              rw [map_sub, isIdempotentElem_apply_apply hQ₂ x, sub_self]
            rwa [hQ₂k] at hk
          change R (x - Q₂ x) = 0
          rw [hR_QS, comp_apply, hS0, map_zero]
        have h0 : Q₁ (x - Q₂ x) = 0 := hmem
        rw [map_sub, sub_eq_zero] at h0
        exact h0.symm
      refine Or.inr ⟨Q₁, hQ₁, hQ₁r, hQ₁k, ?_, ?_⟩
      · calc
          R = Q₁ ∘L S := hR_QS
          _ = Q₁ ∘L (Q₂ ∘L T) := by rw [← hS_QT]
          _ = (Q₁ ∘L Q₂) ∘L T := rfl
          _ = Q₁ ∘L T := by rw [hQ₁Q₂]
      · calc
          R = S ∘L Q₁ := hR_SQ
          _ = (T ∘L Q₂) ∘L Q₁ := by rw [← hS_TQ]
          _ = T ∘L (Q₂ ∘L Q₁) := rfl
          _ = T ∘L Q₁ := by rw [hQ₂Q₁]

variable [CompleteSpace H]

/-- Every sharp-order relation implies the corresponding minus-order relation. -/
theorem SharpOrder.minusOrder {S T : H →L[𝕜] H} (h : S.SharpOrder T) : S.MinusOrder T := by
  rcases h with rfl | ⟨Q, hQ, -, -, hQT, hTQ⟩
  · exact minusOrder_refl S
  · have hQadj : IsIdempotentElem Q.adjoint := by
      change Q.adjoint ∘L Q.adjoint = Q.adjoint
      rw [← adjoint_comp]
      exact congr_arg ContinuousLinearMap.adjoint hQ
    refine ⟨Q, Q.adjoint, hQ, hQadj, hQT, ?_⟩
    simpa only [adjoint_comp] using congr_arg ContinuousLinearMap.adjoint hTQ

/-- The sharp order is antisymmetric on `H →L[𝕜] H`. -/
theorem SharpOrder.antisymm {S T : H →L[𝕜] H} (hST : S.SharpOrder T) (hTS : T.SharpOrder S) :
    S = T :=
  hST.minusOrder.antisymm hTS.minusOrder

/-- Open Mapping construction of the bounded spectral idempotent `Q : H →L[𝕜] H` with
`Q.range = S.range` and `Q.ker = S.ker` when `IsCompl S.range S.ker`. -/
private theorem exists_idempotent_range_ker_of_isCompl {S : H →L[𝕜] H}
    (hS : IsCompl S.range S.ker) :
    ∃ Q : H →L[𝕜] H,
      IsIdempotentElem Q ∧ Q.range = S.range ∧ Q.ker = S.ker ∧
        Q ∘L S = S ∧ S ∘L Q = S := by
  have : CompleteSpace ↥S.ker := S.isClosed_ker.completeSpace_coe
  have : CompleteSpace ↥S.kerᗮ := S.ker.isClosed_orthogonal.completeSpace_coe
  let A : (↥S.kerᗮ × ↥S.ker) →L[𝕜] H := (S ∘L S.kerᗮ.subtypeL).coprod S.ker.subtypeL
  have hA_ker : A.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨u, v⟩ huv
    have h0 : S (u : H) + (v : H) = 0 := huv
    have hmem : S (u : H) ∈ S.range ⊓ S.ker := by
      refine ⟨⟨(u : H), rfl⟩, ?_⟩
      have hv : -((v : ↥S.ker) : H) ∈ S.ker := S.ker.neg_mem v.property
      rw [add_eq_zero_iff_eq_neg.mp h0]
      exact hv
    rw [hS.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hv0 : (v : H) = 0 := by simpa only [hmem, zero_add] using h0
    have hu_ker : (u : H) ∈ S.ker ⊓ S.kerᗮ := ⟨hmem, u.property⟩
    rw [S.ker.orthogonal_disjoint.eq_bot, Submodule.mem_bot] at hu_ker
    exact Prod.ext (Subtype.ext hu_ker) (Subtype.ext hv0)
  have hA_range : A.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x ∈ S.range ⊔ S.ker := hS.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨y, ⟨w, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    let w₁ : H := S.kerᗮ.starProjection w
    have hw_sub : w - w₁ ∈ S.ker := by
      have h1 : w - w₁ ∈ (S.kerᗮ)ᗮ := Submodule.sub_starProjection_mem_orthogonal w
      rwa [S.ker.orthogonal_orthogonal] at h1
    have hSw₁ : S w₁ = S w := by
      have h0 : S (w - w₁) = 0 := hw_sub
      rwa [map_sub, sub_eq_zero, eq_comm] at h0
    refine ⟨(⟨w₁, Submodule.starProjection_apply_mem _ w⟩, ⟨z, hz⟩), ?_⟩
    change S w₁ + z = S w + z
    rw [hSw₁]
  let e : (↥S.kerᗮ × ↥S.ker) ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective A hA_ker hA_range
  have he_apply (u : ↥S.kerᗮ) (v : ↥S.ker) : e (u, v) = S u + v :=
    DFunLike.congr_fun (ContinuousLinearEquiv.coe_ofBijective A hA_ker hA_range) (u, v)
  let Q : H →L[𝕜] H :=
    (S ∘L S.kerᗮ.subtypeL) ∘L ContinuousLinearMap.fst 𝕜 ↥S.kerᗮ ↥S.ker ∘L
      e.symm.toContinuousLinearMap
  have hQ_eval (u : ↥S.kerᗮ) (v : ↥S.ker) : Q (S u + v) = S u := by
    rw [← he_apply u v]
    change S (e.symm (e (u, v))).1 = S u
    rw [e.symm_apply_apply]
  have hQ_on_range : ∀ y ∈ S.range, Q y = y := by
    rintro _ ⟨w, rfl⟩
    let w₁ : H := S.kerᗮ.starProjection w
    have hw_sub : w - w₁ ∈ S.ker := by
      have h1 : w - w₁ ∈ (S.kerᗮ)ᗮ := Submodule.sub_starProjection_mem_orthogonal w
      rwa [S.ker.orthogonal_orthogonal] at h1
    have hSw₁ : S w₁ = S w := by
      have h0 : S (w - w₁) = 0 := hw_sub
      rwa [map_sub, sub_eq_zero, eq_comm] at h0
    change Q (S w) = S w
    rw [← hSw₁]
    simpa only [Submodule.coe_zero, add_zero] using
      hQ_eval ⟨w₁, Submodule.starProjection_apply_mem _ w⟩ 0
  have hQ_on_ker : ∀ z ∈ S.ker, Q z = 0 := by
    intro z hz
    simpa only [Submodule.coe_zero, map_zero, zero_add] using hQ_eval 0 ⟨z, hz⟩
  have hQ_range_le : Q.range ≤ S.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨((e.symm x).1 : H), rfl⟩
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    exact hQ_on_range (Q x) (hQ_range_le ⟨x, rfl⟩)
  · exact le_antisymm hQ_range_le fun y hy ↦ ⟨y, hQ_on_range y hy⟩
  · refine le_antisymm ?_ hQ_on_ker
    intro x hx
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    change Q (e (u, v)) = 0 at hx
    rw [he_apply] at hx ⊢
    have hSu : S u = 0 := by rwa [hQ_eval] at hx
    rw [hSu, zero_add]
    exact v.property
  · ext x
    exact hQ_on_range (S x) ⟨x, rfl⟩
  · ext x
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    rw [he_apply, comp_apply, hQ_eval, map_add, show S v = 0 from v.property, add_zero]

/-- **Range-decomposition characterization of the sharp order for group-invertible operators.**
When `IsCompl S.range S.ker`, `S.SharpOrder T` holds if and only if `S.range` and `(T - S).range`
are disjoint with supremum `T.range`, `(T - S).range ≤ S.ker`, and `S.range ≤ (T - S).ker`. -/
theorem sharpOrder_iff_range_decomp {S T : H →L[𝕜] H} (hS : IsCompl S.range S.ker) :
    S.SharpOrder T ↔
      Disjoint S.range (T - S).range ∧ T.range = S.range ⊔ (T - S).range ∧
        (T - S).range ≤ S.ker ∧ S.range ≤ (T - S).ker := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hR_ker, hS_ker⟩ ↦ ?_⟩
  · rcases h with rfl | ⟨Q, hQ, hQr, hQk, hQT, hTQ⟩
    · simp
    · have hsub_ker : (T - S).range ≤ S.ker := by
        rintro _ ⟨x, rfl⟩
        rw [← hQk]
        change Q ((T - S) x) = 0
        rw [sub_apply, hQT, comp_apply, map_sub, isIdempotentElem_apply_apply hQ (T x), sub_self]
      have hS_le_ker : S.range ≤ (T - S).ker := by
        rintro _ ⟨x, rfl⟩
        have hQS : Q (S x) = S x := isIdempotentElem_apply_of_mem_range hQ (hQr ▸ ⟨x, rfl⟩)
        change (T - S) (S x) = 0
        rw [sub_apply, ← hQS, ← comp_apply T Q, ← hTQ, hQS, sub_self]
      have hS_le_T : S.range ≤ T.range := by
        rintro _ ⟨x, rfl⟩
        change S x ∈ T.range
        rw [hTQ]
        exact ⟨Q x, rfl⟩
      refine ⟨hS.disjoint.mono_right hsub_ker, le_antisymm ?_ (sup_le hS_le_T ?_),
        hsub_ker, hS_le_ker⟩
      · rintro _ ⟨x, rfl⟩
        have hsum : T x = S x + (T - S) x := by rw [sub_apply, add_sub_cancel]
        exact hsum ▸ Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
      · rintro _ ⟨x, rfl⟩
        exact T.range.sub_mem ⟨x, rfl⟩ (hS_le_T ⟨x, rfl⟩)
  · obtain ⟨Q, hQ, hQr, hQk, hQS, hSQ⟩ := exists_idempotent_range_ker_of_isCompl hS
    refine Or.inr ⟨Q, hQ, hQr, hQk, ?_, ?_⟩
    · have hQsub : Q ∘L (T - S) = 0 := by
        ext x
        have hx : (T - S) x ∈ Q.ker := hQk ▸ hR_ker ⟨x, rfl⟩
        exact hx
      rw [comp_sub, hQS, sub_eq_zero] at hQsub
      exact hQsub.symm
    · have hsubQ : (T - S) ∘L Q = 0 := by
        ext x
        have hx : Q x ∈ (T - S).ker := hS_ker (hQr ▸ ⟨x, rfl⟩)
        exact hx
      rw [sub_comp, hSQ, sub_eq_zero] at hsubQ
      exact hsubQ.symm

end SharpOrder

/-! ### Strict separation witnesses on `EuclideanSpace 𝕜 (Fin 2)` -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem inner_single_fin_two {i j : Fin 2} (h : i ≠ j) :
    ⟪(EuclideanSpace.single i (1 : 𝕜) : EuclideanSpace 𝕜 (Fin 2)),
      EuclideanSpace.single j (1 : 𝕜)⟫_𝕜 = 0 := by
  rw [EuclideanSpace.inner_single_right, PiLp.ofLp_single, Pi.single_eq_of_ne h.symm, map_zero,
    mul_zero]

/-- Explicit witness on `EuclideanSpace 𝕜 (Fin 2)` separating `SharpOrder` from `StarOrder`:
an oblique rank-one idempotent is sharp-below `1` but not star-below `1`. -/
theorem exists_sharpOrder_not_starOrder_euclideanSpace_fin_two :
    ∃ S T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      S.SharpOrder T ∧ ¬ S.StarOrder T := by
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  have h00 : ⟪e₀, e₀⟫_𝕜 = 1 := by simp [e₀]
  have h11 : ⟪e₁, e₁⟫_𝕜 = 1 := by simp [e₁]
  have h01 : ⟪e₀, e₁⟫_𝕜 = 0 := inner_single_fin_two (by decide)
  have h10 : ⟪e₁, e₀⟫_𝕜 = 0 := inner_single_fin_two (by decide)
  let S : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    InnerProductSpace.rankOne 𝕜 e₀ (e₀ + e₁)
  have hSe₀ : S e₀ = e₀ := by
    simp only [S, InnerProductSpace.rankOne_apply, inner_add_left, h00, h10, add_zero, one_smul]
  have hSe₁ : S e₁ = e₀ := by
    simp only [S, InnerProductSpace.rankOne_apply, inner_add_left, h01, h11, zero_add, one_smul]
  have hS_idem : IsIdempotentElem S := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change S (S x) = S x
    rw [show S x = ⟪e₀ + e₁, x⟫_𝕜 • e₀ from rfl, map_smul, hSe₀]
  refine ⟨S, 1, Or.inr ⟨S, hS_idem, rfl, rfl, (comp_id S).symm, (id_comp S).symm⟩, ?_⟩
  intro hstar
  have hcomp := DFunLike.congr_fun (((starOrder_iff_adjoint_comp_eq S 1).mp hstar).1) e₁
  have hadj_e₀ : S.adjoint e₀ = e₀ + e₁ := by
    simp only [S, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply, h00,
      one_smul]
  have hadj_e₁ : S.adjoint e₁ = 0 := by
    simp only [S, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply, h01,
      zero_smul]
  rw [comp_apply, hSe₁, hadj_e₀, comp_apply, one_def, id_apply, hadj_e₁] at hcomp
  have hcoord := congr_arg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 0) hcomp
  simp [e₀, e₁] at hcoord

/-- Explicit witness on `EuclideanSpace 𝕜 (Fin 2)` separating `MinusOrder` from both `StarOrder`
and `SharpOrder`. -/
theorem exists_minusOrder_not_starOrder_not_sharpOrder_euclideanSpace_fin_two :
    ∃ S T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      S.MinusOrder T ∧ ¬ S.StarOrder T ∧ ¬ S.SharpOrder T := by
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  have h00 : ⟪e₀, e₀⟫_𝕜 = 1 := by simp [e₀]
  have h11 : ⟪e₁, e₁⟫_𝕜 = 1 := by simp [e₁]
  have h01 : ⟪e₀, e₁⟫_𝕜 = 0 := inner_single_fin_two (by decide)
  have h10 : ⟪e₁, e₀⟫_𝕜 = 0 := inner_single_fin_two (by decide)
  let S : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    InnerProductSpace.rankOne 𝕜 e₀ e₁
  let R : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    InnerProductSpace.rankOne 𝕜 (e₀ + e₁) e₀
  let T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := S + R
  let P : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    InnerProductSpace.rankOne 𝕜 e₀ (e₀ - e₁)
  let Q : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    InnerProductSpace.rankOne 𝕜 e₁ e₁
  have hPe₀ : P e₀ = e₀ := by
    simp only [P, InnerProductSpace.rankOne_apply, inner_sub_left, h00, h10, sub_zero, one_smul]
  have hP_sum : P (e₀ + e₁) = 0 := by
    change ⟪e₀ - e₁, e₀ + e₁⟫_𝕜 • e₀ = 0
    rw [inner_sub_left, inner_add_right, inner_add_right, h00, h01, h10, h11, add_zero, zero_add,
      sub_self, zero_smul]
  have hQe₁ : Q e₁ = e₁ := by
    simp only [Q, InnerProductSpace.rankOne_apply, h11, one_smul]
  have hQe₀ : Q e₀ = 0 := by
    simp only [Q, InnerProductSpace.rankOne_apply, h10, zero_smul]
  have hP_idem : IsIdempotentElem P := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change P (P x) = P x
    rw [show P x = ⟪e₀ - e₁, x⟫_𝕜 • e₀ from rfl, map_smul, hPe₀]
  have hQ_idem : IsIdempotentElem Q := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change Q (Q x) = Q x
    rw [show Q x = ⟪e₁, x⟫_𝕜 • e₁ from rfl, map_smul, hQe₁]
  have hPT : S = P ∘L T := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [comp_apply, show T x = S x + R x from rfl, map_add,
      show S x = ⟪e₁, x⟫_𝕜 • e₀ from rfl, show R x = ⟪e₀, x⟫_𝕜 • (e₀ + e₁) from rfl,
      map_smul, map_smul, hPe₀, hP_sum, smul_zero, add_zero]
  have hQT : S.adjoint = Q ∘L T.adjoint := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hSadj : S.adjoint x = ⟪e₀, x⟫_𝕜 • e₁ := by
      rw [show S.adjoint = InnerProductSpace.rankOne 𝕜 e₁ e₀ from
        InnerProductSpace.adjoint_rankOne e₀ e₁, InnerProductSpace.rankOne_apply]
    have hRadj : R.adjoint x = ⟪e₀ + e₁, x⟫_𝕜 • e₀ := by
      rw [show R.adjoint = InnerProductSpace.rankOne 𝕜 e₀ (e₀ + e₁) from
        InnerProductSpace.adjoint_rankOne (e₀ + e₁) e₀, InnerProductSpace.rankOne_apply]
    have hTadj : T.adjoint x = S.adjoint x + R.adjoint x := by
      rw [show T = S + R from rfl, map_add, add_apply]
    rw [comp_apply, hTadj, hSadj, hRadj, map_add, map_smul, map_smul, hQe₁, hQe₀, smul_zero,
      add_zero]
  have hSe₀ : S e₀ = 0 := by
    simp only [S, InnerProductSpace.rankOne_apply, h10, zero_smul]
  have hSe₁ : S e₁ = e₀ := by
    simp only [S, InnerProductSpace.rankOne_apply, h11, one_smul]
  have hTe₀ : T e₀ = e₀ + e₁ := by
    simp only [T, add_apply, S, R, InnerProductSpace.rankOne_apply, h10, h00, zero_smul, one_smul,
      zero_add]
  refine ⟨S, T, ⟨P, Q, hP_idem, hQ_idem, hPT, hQT⟩, ?_, ?_⟩
  · intro hstar
    have hev := DFunLike.congr_fun (((starOrder_iff_adjoint_comp_eq S T).mp hstar).1) e₀
    have hadj_sum : S.adjoint (e₀ + e₁) = e₁ := by
      simp only [S, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply,
        inner_add_right, h00, h01, add_zero, one_smul]
    rw [comp_apply, hSe₀, map_zero, comp_apply, hTe₀, hadj_sum] at hev
    have hcoord := congr_arg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 1) hev.symm
    simp [e₁] at hcoord
  · rintro (hST | ⟨Q₀, hQ₀, hQ₀r, hQ₀k, -, -⟩)
    · have hev := DFunLike.congr_fun hST e₀
      rw [hSe₀, hTe₀] at hev
      have hcoord := congr_arg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 0) hev.symm
      simp [e₀, e₁] at hcoord
    · have he₀_range : e₀ ∈ Q₀.range := by
        rw [hQ₀r]
        exact ⟨e₁, hSe₁⟩
      have he₀_ker : e₀ ∈ Q₀.ker := by
        rw [hQ₀k]
        exact hSe₀
      have hQ₀e₀ : Q₀ e₀ = e₀ := isIdempotentElem_apply_of_mem_range hQ₀ he₀_range
      have hQ₀e₀' : Q₀ e₀ = 0 := he₀_ker
      have he₀_zero : e₀ = 0 := hQ₀e₀.symm.trans hQ₀e₀'
      have hcoord := congr_arg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 0) he₀_zero
      simp [e₀] at hcoord

end Witnesses

end ContinuousLinearMap
