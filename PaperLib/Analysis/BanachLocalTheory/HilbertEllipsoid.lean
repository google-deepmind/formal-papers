module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Shrink
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Hilbert Ellipsoids and Non-Ellipsoidal Null Sequences in Banach Spaces

This module develops the theory of **Hilbert ellipsoids** (`NormedSpace.IsHilbertEllipsoid`) in real
normed spaces and proves the classical result of Fonf–Johnson–Plichko–Shevchyk (2006) that in
`ℓ¹(ℕ, ℝ)` there exists an injective null sequence converging to `0` that is not contained in any
Hilbert ellipsoid.

## Main declarations

- `NormedSpace.IsHilbertEllipsoid`: predicate asserting that `C : Set E` is the image
  `T '' Metric.closedBall x₀ r` of a closed ball in a real Hilbert space `H : Type u` under a
  continuous linear operator `T : H →L[ℝ] E`.
- `NormedSpace.isHilbertEllipsoid_def`, `NormedSpace.isHilbertEllipsoid_iff`,
  `NormedSpace.isHilbertEllipsoid_of_image_closedBall`,
  `NormedSpace.isHilbertEllipsoid_image_closedBall`: definitional API and universe-independent
  construction from any real Hilbert space `H : Type v` via the orthogonal complement
  `(LinearMap.ker T.toLinearMap)ᗮ` and `Shrink.{u}`.
- `NormedSpace.IsHilbertEllipsoid.isCompact_toWeakSpace`, `NormedSpace.IsHilbertEllipsoid.isClosed`,
  `NormedSpace.IsHilbertEllipsoid.isBounded`, `NormedSpace.IsHilbertEllipsoid.convex`,
  `NormedSpace.IsHilbertEllipsoid.subset_image_closedBall_zero_one`,
  `NormedSpace.IsHilbertEllipsoid.image`, `ContinuousLinearEquiv.isHilbertEllipsoid_image`:
  weak compactness, norm closedness, boundedness, convexity, centered unit-ball domination, and
  stability under continuous linear maps and topological linear equivalences.
- `NormedSpace.isHilbertEllipsoid_closedBall_of_innerProductSpace`,
  `NormedSpace.exists_isHilbertEllipsoid_superset_of_isBounded_innerProductSpace`,
  `NormedSpace.exists_isHilbertEllipsoid_superset_of_isCompact_innerProductSpace`:
  closed balls in Hilbert spaces are Hilbert ellipsoids, and every bounded or compact subset of a
  real Hilbert space is contained in a Hilbert ellipsoid.
- `NormedSpace.nonEllipsoidSeq`, `NormedSpace.nonEllipsoidSeq_def`,
  `NormedSpace.nonEllipsoidSeq_apply`, `NormedSpace.norm_nonEllipsoidSeq`,
  `NormedSpace.nonEllipsoidSeq_ne_zero`, `NormedSpace.nonEllipsoidSeq_injective`,
  `NormedSpace.tendsto_nonEllipsoidSeq_zero`,
  `NormedSpace.not_subset_isHilbertEllipsoid_nonEllipsoidSeq`,
  `NormedSpace.not_insert_zero_subset_isHilbertEllipsoid_nonEllipsoidSeq`,
  `NormedSpace.exists_banach_nullSequence_not_subset_isHilbertEllipsoid`:
  explicit injective null sequence `(n + 1)^(-1/4) • e_n` in `ℓ¹(ℕ, ℝ)` not contained in any
  Hilbert ellipsoid (via the Rademacher / parallelogram-law averaging identity).
- `lp.diagonalMulCLM`, `lp.diagonalMulCLM_def`, `lp.diagonalMulCLM_apply`,
  `lp.norm_diagonalMulCLM_le`, `NormedSpace.exists_isHilbertEllipsoid_superset_sq_inv_single`:
  bounded diagonal multiplier `ℓ²(ι, ℝ) →L[ℝ] ℓ¹(ι, ℝ)` and positive witness showing that
  `n ↦ ((n + 1 : ℝ) ^ 2)⁻¹ • e_n` is contained in a Hilbert ellipsoid in `ℓ¹(ℕ, ℝ)`.

## References

* Arkady Leiderman, Vladimir Uspenskij, *Is the free locally convex space $L(X)$ nuclear?*,
  arXiv:2106.13413 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal RealInnerProductSpace

universe u v

namespace NormedSpace

/-! ### Section 1: Hilbert ellipsoids and universe-independent orthogonal quotient reduction -/

section Definition

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `C` of a real normed space `E : Type u` is a **Hilbert ellipsoid** if it is the
image `T '' Metric.closedBall x₀ r` of a closed ball in some real Hilbert space `H : Type u` under a
continuous `ℝ`-linear map `T : H →L[ℝ] E`. (By `isHilbertEllipsoid_of_image_closedBall`, this is
equivalent to admitting such a representation from a real Hilbert space in any universe.) -/
def IsHilbertEllipsoid (C : Set E) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (T : H →L[ℝ] E) (x₀ : H) (r : ℝ), C = T '' Metric.closedBall x₀ r

/-- Defining formula for `NormedSpace.IsHilbertEllipsoid`. -/
theorem isHilbertEllipsoid_def (C : Set E) :
    IsHilbertEllipsoid C ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (T : H →L[ℝ] E) (x₀ : H) (r : ℝ), C = T '' Metric.closedBall x₀ r :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsHilbertEllipsoid`. -/
@[simp]
theorem isHilbertEllipsoid_iff {C : Set E} :
    IsHilbertEllipsoid C ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (T : H →L[ℝ] E) (x₀ : H) (r : ℝ), C = T '' Metric.closedBall x₀ r :=
  Iff.rfl

end Definition

section OrthogonalReduction

/-- **Universe-independent Hilbert ellipsoid construction.** Every image
`T '' Metric.closedBall x₀ r` under a continuous `ℝ`-linear operator `T : H →L[ℝ] E` from a real
Hilbert space `H : Type v` in any universe `v` is a `NormedSpace.IsHilbertEllipsoid` in
`E : Type u`, obtained by restricting `T` to `(LinearMap.ker T.toLinearMap)ᗮ` and shrinking to
`Type u`. -/
theorem isHilbertEllipsoid_of_image_closedBall
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (T : H →L[ℝ] E) (x₀ : H) (r : ℝ)
    (hC : C = T '' Metric.closedBall x₀ r) :
    IsHilbertEllipsoid C := by
  let kerT : Submodule ℝ H := LinearMap.ker T.toLinearMap
  have hker_closed : IsClosed (kerT : Set H) := T.isClosed_ker
  have hker_comp : CompleteSpace kerT := hker_closed.completeSpace_coe
  let K : Submodule ℝ H := kerTᗮ
  let T_K : K →L[ℝ] E := T.comp K.subtypeL
  have hTK_inj : Injective T_K := by
    intro k₁ k₂ hk
    have hdiff : (k₁ - k₂ : K).val ∈ kerT := by
      change T ((k₁ : H) - (k₂ : H)) = 0
      rw [map_sub, sub_eq_zero]
      exact hk
    have hbot : (k₁ - k₂ : K).val ∈ (⊥ : Submodule ℝ H) := by
      rw [← kerT.inf_orthogonal_eq_bot]
      exact ⟨hdiff, (k₁ - k₂).property⟩
    exact sub_eq_zero.1 (Subtype.ext ((Submodule.mem_bot ℝ).1 hbot))
  have hK_small : Small.{u} K := small_of_injective hTK_inj
  let H' : Type u := Shrink.{u} K
  let e : H' ≃ₗᵢ[ℝ] K :=
    { Shrink.linearEquiv ℝ K with
      norm_map' := fun _ ↦ rfl }
  have hH'_comp : CompleteSpace H' :=
    (e.isometry.isUniformInducing.completeSpace_congr e.surjective).2 inferInstance
  let instInner : Inner ℝ H' := ⟨fun x y ↦ ⟪e x, e y⟫⟩
  let instIPS : InnerProductSpace ℝ H' :=
    { toNormedSpace := inferInstance
      toInner := instInner
      norm_sq_eq_re_inner := fun x ↦ by
        change ‖x‖ ^ 2 = RCLike.re ⟪e x, e x⟫
        rw [← e.norm_map x]
        exact norm_sq_eq_re_inner (e x)
      conj_inner_symm := fun x y ↦ by
        change (starRingEnd ℝ) ⟪e y, e x⟫ = ⟪e x, e y⟫
        exact inner_conj_symm (e x) (e y)
      add_left := fun x y z ↦ by
        change ⟪e (x + y), e z⟫ = ⟪e x, e z⟫ + ⟪e y, e z⟫
        rw [map_add, inner_add_left]
      smul_left := fun x y c ↦ by
        change ⟪e (c • x), e y⟫ = (starRingEnd ℝ) c * ⟪e x, e y⟫
        rw [map_smul, inner_smul_left] }
  let T' : H' →L[ℝ] E := T_K.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let x₀' : H' := e.symm (K.orthogonalProjectionOnto x₀)
  refine ⟨H', inferInstance, instIPS, hH'_comp, T', x₀', r, ?_⟩
  rw [hC]
  have hproj_eq (x : H) : T (K.starProjection x) = T x := by
    have hk : kerT.starProjection x ∈ kerT := kerT.starProjection_apply_mem x
    have hTker : T (kerT.starProjection x) = 0 := hk
    rw [Submodule.starProjection_orthogonal_val, map_sub, hTker, sub_zero]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hx
    refine ⟨e.symm (K.orthogonalProjectionOnto x), ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, ← map_sub, e.symm.norm_map, ← map_sub]
      exact (K.norm_orthogonalProjectionOnto_apply_le (x - x₀)).trans hx
    · dsimp [T', T_K]
      rw [e.apply_symm_apply]
      exact hproj_eq x
  · rintro ⟨x', hx', rfl⟩
    let k : K := e x'
    let x : H := x₀ + ((k : H) - K.starProjection x₀)
    refine ⟨x, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hx' ⊢
      have hk_eq : k - K.orthogonalProjectionOnto x₀ = e (x' - x₀') := by
        simp [k, x₀', map_sub]
      rw [add_sub_cancel_left, ← Submodule.coe_orthogonalProjectionOnto_apply K x₀]
      change ‖k - K.orthogonalProjectionOnto x₀‖ ≤ r
      rw [hk_eq, e.norm_map]
      exact hx'
    · dsimp [x, T', T_K, k]
      rw [map_add, map_sub, hproj_eq x₀]
      exact add_sub_cancel _ _

/-- Any image `T '' Metric.closedBall x₀ r` of a closed ball in any real Hilbert space `H : Type v`
under a continuous `ℝ`-linear map `T : H →L[ℝ] E` is a `NormedSpace.IsHilbertEllipsoid` in `E`. -/
theorem isHilbertEllipsoid_image_closedBall
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : H →L[ℝ] E) (x₀ : H) (r : ℝ) :
    IsHilbertEllipsoid (T '' Metric.closedBall x₀ r) :=
  isHilbertEllipsoid_of_image_closedBall T x₀ r rfl

end OrthogonalReduction

section Properties

/-- Every real Hilbert space is reflexive (`Surjective (inclusionInDoubleDual ℝ H)`). -/
private lemma surjective_inclusionInDoubleDual_of_hilbertSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Surjective (inclusionInDoubleDual ℝ H) := by
  intro Φ
  let toDualLin : H →L[ℝ] StrongDual ℝ H :=
    { toFun := fun y ↦ InnerProductSpace.toDual ℝ H y
      map_add' := fun x y ↦ map_add (InnerProductSpace.toDual ℝ H) x y
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, map_smulₛₗ, starRingEnd_apply, star_trivial]
      cont := (InnerProductSpace.toDual ℝ H).continuous }
  let g : StrongDual ℝ H := Φ.comp toDualLin
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, ContinuousLinearMap.ext fun f ↦ ?_⟩
  let y : H := (InnerProductSpace.toDual ℝ H).symm f
  have hfy : f = InnerProductSpace.toDual ℝ H y :=
    ((InnerProductSpace.toDual ℝ H).apply_symm_apply f).symm
  rw [dual_def]
  conv_lhs => rw [hfy]
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  dsimp [g, toDualLin]
  rw [← hfy]

/-- **Weak compactness of Hilbert ellipsoids.** Every Hilbert ellipsoid in a real normed space `E`
is compact in the weak topology of `E`. -/
theorem IsHilbertEllipsoid.isCompact_toWeakSpace {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : IsHilbertEllipsoid C) :
    IsCompact (toWeakSpace ℝ E '' C) := by
  rcases hC with ⟨H, _, _, _, T, x₀, r, rfl⟩
  have hH_ball : IsCompact (toWeakSpace ℝ H '' Metric.closedBall x₀ r) :=
    TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_hilbertSpace x₀ r
  have himg : WeakSpace.map T '' (toWeakSpace ℝ H '' Metric.closedBall x₀ r) =
      toWeakSpace ℝ E '' (T '' Metric.closedBall x₀ r) := by
    rw [image_image, image_image]
    rfl
  rw [← himg]
  exact hH_ball.image (WeakSpace.map T).continuous

/-- **Norm closedness of Hilbert ellipsoids.** Every Hilbert ellipsoid in a real normed space `E` is
norm-closed in `E`. -/
theorem IsHilbertEllipsoid.isClosed {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsHilbertEllipsoid C) :
    IsClosed C := by
  have hweak_closed : IsClosed (toWeakSpace ℝ E '' C) := hC.isCompact_toWeakSpace.isClosed
  have hpre : (toWeakSpaceCLM ℝ E) ⁻¹' (toWeakSpace ℝ E '' C) = C := by
    ext x
    simp
  rw [← hpre]
  exact hweak_closed.preimage (toWeakSpaceCLM ℝ E).continuous

/-- **Boundedness of Hilbert ellipsoids.** Every Hilbert ellipsoid in a real normed space `E` is
norm-bounded. -/
theorem IsHilbertEllipsoid.isBounded {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsHilbertEllipsoid C) :
    IsBounded C := by
  rcases hC with ⟨H, _, _, _, T, x₀, r, rfl⟩
  exact T.lipschitzWith.isBounded_image isBounded_closedBall

/-- **Convexity of Hilbert ellipsoids.** Every Hilbert ellipsoid in a real normed space `E` is
convex. -/
theorem IsHilbertEllipsoid.convex {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsHilbertEllipsoid C) :
    Convex ℝ C := by
  rcases hC with ⟨H, _, _, _, T, x₀, r, rfl⟩
  exact (convex_closedBall x₀ r).linear_image T.toLinearMap

/-- **Centered unit-ball domination.** Every Hilbert ellipsoid `C` in a real normed space `E` is
contained in `T '' Metric.closedBall (0 : H) 1` for some real Hilbert space `H : Type u` and
continuous `ℝ`-linear operator `T : H →L[ℝ] E`. -/
theorem IsHilbertEllipsoid.subset_image_closedBall_zero_one {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : IsHilbertEllipsoid C) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (T : H →L[ℝ] E), C ⊆ T '' Metric.closedBall (0 : H) 1 := by
  rcases hC with ⟨H, _, _, _, T, x₀, r, rfl⟩
  let R : ℝ := max (r + ‖x₀‖) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨H, inferInstance, inferInstance, inferInstance, R • T, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_norm : ‖x‖ ≤ R := by
    have hdist : ‖x - x₀‖ ≤ r := mem_closedBall_iff_norm.1 hx
    calc
      ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ r + ‖x₀‖ := add_le_add hdist le_rfl
      _ ≤ R := le_max_left _ _
  refine ⟨R⁻¹ • x, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le)]
    calc
      R⁻¹ * ‖x‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hx_norm (inv_nonneg.2 hR_pos.le)
      _ = 1 := inv_mul_cancel₀ hR_pos.ne'
  · simp [hR_pos.ne']

/-- **Stability under continuous linear maps.** The image of a Hilbert ellipsoid under any
continuous `ℝ`-linear operator `S : E →L[ℝ] F` is a Hilbert ellipsoid in `F`. -/
theorem IsHilbertEllipsoid.image {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set E} (hC : IsHilbertEllipsoid C) (S : E →L[ℝ] F) :
    IsHilbertEllipsoid (S '' C) := by
  rcases hC with ⟨H, _, _, _, T, x₀, r, rfl⟩
  exact isHilbertEllipsoid_of_image_closedBall (S.comp T) x₀ r
    (by rw [ContinuousLinearMap.coe_comp, Set.image_comp])

/-- Closed balls in a real Hilbert space are Hilbert ellipsoids. -/
theorem isHilbertEllipsoid_closedBall_of_innerProductSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x₀ : H) (r : ℝ) :
    IsHilbertEllipsoid (Metric.closedBall x₀ r) :=
  isHilbertEllipsoid_of_image_closedBall (ContinuousLinearMap.id ℝ H) x₀ r (image_id _).symm

/-- Every norm-bounded subset of a real Hilbert space is contained in a Hilbert ellipsoid. -/
theorem exists_isHilbertEllipsoid_superset_of_isBounded_innerProductSpace {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Set H} (hs : IsBounded s) :
    ∃ C : Set H, IsHilbertEllipsoid C ∧ s ⊆ C := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).1 hs
  exact ⟨Metric.closedBall 0 r, isHilbertEllipsoid_closedBall_of_innerProductSpace 0 r, hr⟩

/-- Every compact subset of a real Hilbert space is contained in a Hilbert ellipsoid. -/
theorem exists_isHilbertEllipsoid_superset_of_isCompact_innerProductSpace {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hK : IsCompact K) :
    ∃ C : Set H, IsHilbertEllipsoid C ∧ K ⊆ C :=
  exists_isHilbertEllipsoid_superset_of_isBounded_innerProductSpace hK.isBounded

end Properties

end NormedSpace

namespace ContinuousLinearEquiv

/-- Topological `ℝ`-linear equivalences preserve Hilbert ellipsoids. -/
theorem isHilbertEllipsoid_image {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {C : Set E} :
    NormedSpace.IsHilbertEllipsoid (e '' C) ↔ NormedSpace.IsHilbertEllipsoid C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image (e : E →L[ℝ] F)⟩
  have hpre : (e.symm : F →L[ℝ] E) '' (e '' C) = C := by
    rw [Set.image_image]
    simp
  rw [← hpre]
  exact h.image (e.symm : F →L[ℝ] E)

end ContinuousLinearEquiv

namespace NormedSpace

/-! ### Section 2: Parallelogram averaging and non-ellipsoidal null sequences on `ℓ¹(ℕ, ℝ)` -/

section ParallelogramAveraging

/-- **Parallelogram averaging identity** in any real inner product space `H`: the sum over all
sign vectors `ε : Fin N → Bool` of `‖∑ i, (±1) • h i‖ ^ 2` equals `2 ^ N * ∑ i, ‖h i‖ ^ 2`. -/
theorem sum_bool_smul_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (h : Fin N → H) :
    ∑ ε : Fin N → Bool, ‖∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • h i‖ ^ 2 =
      (2 : ℝ) ^ N * ∑ i : Fin N, ‖h i‖ ^ 2 := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) := Fin.consEquiv fun _ ↦ Bool
    rw [← Fintype.sum_equiv e
      (fun p ↦ ‖∑ i : Fin (N + 1), (if e p i then (1 : ℝ) else -1) • h i‖ ^ 2)
      (fun ω ↦ ‖∑ i : Fin (N + 1), (if ω i then (1 : ℝ) else -1) • h i‖ ^ 2)
      fun _ ↦ rfl]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hsplit (b : Bool) (ε : Fin N → Bool) :
        ∑ i : Fin (N + 1), (if e (b, ε) i then (1 : ℝ) else -1) • h i =
          (∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • h i.succ) +
            (if b then (1 : ℝ) else -1) • h 0 := by
      rw [Fin.sum_univ_succ, add_comm]
      simp [e]
    have hsum :
        (∑ ε : Fin N → Bool,
            ‖∑ i : Fin (N + 1), (if e (true, ε) i then (1 : ℝ) else -1) • h i‖ ^ 2) +
          (∑ ε : Fin N → Bool,
            ‖∑ i : Fin (N + 1), (if e (false, ε) i then (1 : ℝ) else -1) • h i‖ ^ 2) =
          ∑ ε : Fin N → Bool,
            2 * (‖∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • h i.succ‖ ^ 2 + ‖h 0‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [hsplit true ε, hsplit false ε]
      simp only [↓reduceIte, one_smul, Bool.false_eq_true, neg_smul, ← sub_eq_add_neg]
      exact parallelogram_law_with_norm ℝ
        (∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • h i.succ) (h 0)
    rw [hsum]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih (fun i ↦ h i.succ)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Fin.sum_univ_succ]
    ring

private lemma exists_bool_smul_norm_le_sqrt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (h : Fin N → H) (hh : ∀ i, ‖h i‖ ≤ 1) :
    ∃ ε : Fin N → Bool, ‖∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • h i‖ ≤ Real.sqrt N := by
  have hsum_le :
      ∑ ε : Fin N → Bool, ‖∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • h i‖ ^ 2 ≤
        (2 : ℝ) ^ N * N := by
    rw [sum_bool_smul_norm_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ∑ i : Fin N, ‖h i‖ ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := hh i
        nlinarith [norm_nonneg (h i)]
      _ = N := by simp
  have hcard : ∑ _ε : Fin N → Bool, (N : ℝ) = (2 : ℝ) ^ N * N := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hex : ∃ ε : Fin N → Bool,
      ‖∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • h i‖ ^ 2 ≤ N := by
    by_contra! hgt
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ε _ ↦ hgt ε)
    linarith [hsum_le, hcard]
  obtain ⟨ε, hε⟩ := hex
  exact ⟨ε, Real.le_sqrt_of_sq_le hε⟩

end ParallelogramAveraging

section NonEllipsoidSeq

/-- The canonical slowly decaying coordinate null sequence `(n + 1)^(-1/4) • e_n` in `ℓ¹(ℕ, ℝ)`,
which cannot be contained in any Hilbert ellipsoid. -/
def nonEllipsoidSeq (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1

/-- Defining formula for `NormedSpace.nonEllipsoidSeq`. -/
theorem nonEllipsoidSeq_def (n : ℕ) :
    nonEllipsoidSeq n =
      (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 :=
  rfl

/-- Coordinatewise evaluation of `NormedSpace.nonEllipsoidSeq`. -/
@[simp, grind =]
theorem nonEllipsoidSeq_apply (n k : ℕ) :
    nonEllipsoidSeq n k =
      if k = n then (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ else 0 := by
  rw [nonEllipsoidSeq_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hkn : k = n
  · subst hkn
    simp [Pi.single_eq_same]
  · simp [hkn]

/-- Self-coordinate evaluation of `NormedSpace.nonEllipsoidSeq`. -/
theorem nonEllipsoidSeq_apply_self (n : ℕ) :
    nonEllipsoidSeq n n = (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ := by
  simp

/-- The `ℓ¹` norm of `NormedSpace.nonEllipsoidSeq n` is `(√(√(n + 1)))⁻¹`. -/
@[simp]
theorem norm_nonEllipsoidSeq (n : ℕ) :
    ‖nonEllipsoidSeq n‖ = (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ := by
  rw [nonEllipsoidSeq_def, lp.norm_const_smul (by norm_num : (1 : ℝ≥0∞) ≠ 0),
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one, mul_one, Real.norm_of_nonneg]
  positivity

/-- Every term of `NormedSpace.nonEllipsoidSeq` is nonzero. -/
theorem nonEllipsoidSeq_ne_zero (n : ℕ) : nonEllipsoidSeq n ≠ 0 := by
  intro h0
  have h := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ x n) h0
  simp only [nonEllipsoidSeq_apply_self, FunLike.coe_zero, Pi.zero_apply] at h
  have hpos : 0 < (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ := by positivity
  exact hpos.ne' h

/-- `NormedSpace.nonEllipsoidSeq` is injective. -/
theorem nonEllipsoidSeq_injective : Function.Injective nonEllipsoidSeq := by
  intro m n hmn
  have hm := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ x m) hmn
  by_contra hne
  simp only [nonEllipsoidSeq_apply, ↓reduceIte, hne] at hm
  have hpos : 0 < (Real.sqrt (Real.sqrt ((m : ℝ) + 1)))⁻¹ := by positivity
  exact hpos.ne' hm

/-- `NormedSpace.nonEllipsoidSeq` converges to `0` in `ℓ¹(ℕ, ℝ)`. -/
theorem tendsto_nonEllipsoidSeq_zero :
    Filter.Tendsto nonEllipsoidSeq Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_nonEllipsoidSeq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (ε⁻¹ ^ 4), fun n hn ↦ ?_⟩
  have hn' : ε⁻¹ ^ 4 < (n : ℝ) + 1 := by
    have hceil : ε⁻¹ ^ 4 ≤ (Nat.ceil (ε⁻¹ ^ 4) : ℝ) := Nat.le_ceil _
    have hnCast : (Nat.ceil (ε⁻¹ ^ 4) : ℝ) ≤ n := Nat.cast_le.2 hn
    linarith
  have h1 : ε⁻¹ ^ 2 < Real.sqrt ((n : ℝ) + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε⁻¹ ^ 2)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [show (ε⁻¹ ^ 2) ^ 2 = ε⁻¹ ^ 4 by ring]
    exact hn'
  have h2 : ε⁻¹ < Real.sqrt (Real.sqrt ((n : ℝ) + 1)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε⁻¹)]
    exact Real.sqrt_lt_sqrt (by positivity) h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc
    (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ < (ε⁻¹)⁻¹ :=
      inv_strictAnti₀ (by positivity) h2
    _ = ε := inv_inv ε

/-- **No Hilbert ellipsoid contains `NormedSpace.nonEllipsoidSeq`.** For every Hilbert ellipsoid `C`
in `ℓ¹(ℕ, ℝ)`, `Set.range nonEllipsoidSeq` is not contained in `C`. -/
theorem not_subset_isHilbertEllipsoid_nonEllipsoidSeq
    (C : Set (lp (fun _ : ℕ ↦ ℝ) 1)) (hC : IsHilbertEllipsoid C) :
    ¬ Set.range nonEllipsoidSeq ⊆ C := by
  intro hsub
  obtain ⟨H, _, _, _, T, hCT⟩ := hC.subset_image_closedBall_zero_one
  have hrange : Set.range nonEllipsoidSeq ⊆ T '' Metric.closedBall (0 : H) 1 := hsub.trans hCT
  have hex_h : ∀ n : ℕ, ∃ y ∈ Metric.closedBall (0 : H) 1, T y = nonEllipsoidSeq n := fun n ↦
    hrange ⟨n, rfl⟩
  choose h hh_mem hh_eq using hex_h
  let M : ℕ := Nat.floor ‖T‖ + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.succ_pos _)
  have hT_lt : ‖T‖ < (M : ℝ) := by
    dsimp [M]
    push_cast
    exact Nat.lt_floor_add_one ‖T‖
  let N : ℕ := M ^ 4
  have hh_norm : ∀ i : Fin N, ‖h i‖ ≤ 1 := fun i ↦ by
    simpa [mem_closedBall_zero_iff] using hh_mem i
  obtain ⟨ε, hε⟩ := exists_bool_smul_norm_le_sqrt (fun i : Fin N ↦ h i) hh_norm
  let v : H := ∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • h i
  have hTv_upper : ‖T v‖ ≤ ‖T‖ * (M : ℝ) ^ 2 := by
    have hN_sqrt : Real.sqrt (N : ℝ) = (M : ℝ) ^ 2 := by
      have hN_eq : (N : ℝ) = ((M : ℝ) ^ 2) ^ 2 := by
        dsimp [N]
        push_cast
        ring
      rw [hN_eq, Real.sqrt_sq (by positivity)]
    calc
      ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
      _ ≤ ‖T‖ * Real.sqrt N := mul_le_mul_of_nonneg_left hε (norm_nonneg T)
      _ = ‖T‖ * (M : ℝ) ^ 2 := by rw [hN_sqrt]
  have hTv_eq : T v = ∑ i : Fin N, (if ε i then (1 : ℝ) else -1) • nonEllipsoidSeq i := by
    dsimp [v]
    simp_rw [map_sum, map_smul, hh_eq]
  have hcoord_norm (j : Fin N) :
      ‖(T v) (j : ℕ)‖ = (Real.sqrt (Real.sqrt ((j : ℝ) + 1)))⁻¹ := by
    rw [hTv_eq]
    simp_rw [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      nonEllipsoidSeq_apply]
    have hterm :
        ∑ i : Fin N,
            (if ε i then (1 : ℝ) else -1) *
              (if (j : ℕ) = (i : ℕ) then (Real.sqrt (Real.sqrt ((i : ℝ) + 1)))⁻¹ else 0) =
          (if ε j then (1 : ℝ) else -1) * (Real.sqrt (Real.sqrt ((j : ℝ) + 1)))⁻¹ := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : (j : ℕ) ≠ (i : ℕ) := fun hval ↦ hij (Fin.ext hval.symm)
        simp [hne]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hterm, Real.norm_eq_abs, abs_mul]
    have hsign : |if ε j then (1 : ℝ) else -1| = 1 := by
      cases ε j <;> norm_num
    rw [hsign, one_mul, abs_of_nonneg (by positivity)]
  have hTv_lower : (M : ℝ) ^ 3 ≤ ‖T v‖ := by
    have h1_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    have hsum_le := lp.sum_rpow_le_norm_rpow h1_pos (T v)
      (Finset.image Fin.val (Finset.univ : Finset (Fin N)))
    simp only [ENNReal.toReal_one, Real.rpow_one] at hsum_le
    rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext hab)] at hsum_le
    have hterm_ge (j : Fin N) : (M : ℝ)⁻¹ ≤ ‖(T v) (j : ℕ)‖ := by
      rw [hcoord_norm j]
      have hj_le : (j : ℝ) + 1 ≤ (M : ℝ) ^ 4 := by
        have hj_lt : (j : ℕ) + 1 ≤ M ^ 4 := j.isLt
        exact_mod_cast hj_lt
      have hsqrt1 : Real.sqrt ((j : ℝ) + 1) ≤ (M : ℝ) ^ 2 := by
        have hsq : (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 := by ring
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (M : ℝ) ^ 2), ← hsq]
        exact Real.sqrt_le_sqrt hj_le
      have hsqrt2 : Real.sqrt (Real.sqrt ((j : ℝ) + 1)) ≤ M := by
        rw [← Real.sqrt_sq hM_pos.le]
        exact Real.sqrt_le_sqrt hsqrt1
      exact inv_anti₀ (by positivity) hsqrt2
    calc
      (M : ℝ) ^ 3 = (N : ℝ) * (M : ℝ)⁻¹ := by
        dsimp [N]
        push_cast
        field_simp [hM_pos.ne']
      _ = ∑ _j : Fin N, (M : ℝ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin N, ‖(T v) (j : ℕ)‖ := Finset.sum_le_sum fun j _ ↦ hterm_ge j
      _ ≤ ‖T v‖ := hsum_le
  have hM_le : (M : ℝ) ≤ ‖T‖ := by
    have hmul : (M : ℝ) * (M : ℝ) ^ 2 ≤ ‖T‖ * (M : ℝ) ^ 2 := by
      calc
        (M : ℝ) * (M : ℝ) ^ 2 = (M : ℝ) ^ 3 := by ring
        _ ≤ ‖T v‖ := hTv_lower
        _ ≤ ‖T‖ * (M : ℝ) ^ 2 := hTv_upper
    exact le_of_mul_le_mul_right hmul (by positivity)
  exact not_lt_of_ge hM_le hT_lt

/-- Neither `insert 0 (Set.range nonEllipsoidSeq)` is contained in any Hilbert ellipsoid in
`ℓ¹(ℕ, ℝ)`. -/
theorem not_insert_zero_subset_isHilbertEllipsoid_nonEllipsoidSeq
    (C : Set (lp (fun _ : ℕ ↦ ℝ) 1)) (hC : IsHilbertEllipsoid C) :
    ¬ insert 0 (Set.range nonEllipsoidSeq) ⊆ C :=
  fun h ↦ not_subset_isHilbertEllipsoid_nonEllipsoidSeq C hC ((Set.subset_insert _ _).trans h)

/-- **Non-ellipsoidal null sequence in a Banach space (Fonf–Johnson–Plichko–Shevchyk, 2006):**
there exist a real Banach space `E` and an injective sequence `x : ℕ → E` converging to `0` such
that neither `Set.range x` nor `insert 0 (Set.range x)` is contained in any Hilbert ellipsoid in
`E`. -/
theorem exists_banach_nullSequence_not_subset_isHilbertEllipsoid :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (x : ℕ → E),
      Function.Injective x ∧ Filter.Tendsto x Filter.atTop (𝓝 0) ∧
        ∀ C : Set E, IsHilbertEllipsoid C →
          ¬ Set.range x ⊆ C ∧ ¬ insert 0 (Set.range x) ⊆ C :=
  ⟨lp (fun _ : ℕ ↦ ℝ) 1, inferInstance, inferInstance, inferInstance, nonEllipsoidSeq,
    nonEllipsoidSeq_injective, tendsto_nonEllipsoidSeq_zero, fun C hC ↦
      ⟨not_subset_isHilbertEllipsoid_nonEllipsoidSeq C hC,
        not_insert_zero_subset_isHilbertEllipsoid_nonEllipsoidSeq C hC⟩⟩

end NonEllipsoidSeq

end NormedSpace

/-! ### Section 3: Positive witness via bounded diagonal multipliers `ℓ² → ℓ¹` -/

namespace lp

section DiagonalMultiplier

variable {ι : Type*}

/-- **Diagonal multiplier `ℓ²(ι, ℝ) →L[ℝ] ℓ¹(ι, ℝ)`:** multiplying coordinatewise by a fixed
`w : lp (fun _ : ι ↦ ℝ) 2` yields a bounded linear operator into `ℓ¹(ι, ℝ)` of norm at most `‖w‖`
by Cauchy–Schwarz (`lp.tsum_mul_le_mul_norm`). -/
def diagonalMulCLM (w : lp (fun _ : ι ↦ ℝ) 2) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun i ↦ w i * u i, by
          refine memℓp_gen (p := 1) ?_
          have hconj : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
            rw [Real.holderConjugate_iff]
            norm_num
          simpa using lp.summable_mul hconj w u⟩
      map_add' := fun u v ↦ by
        ext i
        change w i * (u + v) i = w i * u i + w i * v i
        rw [FunLike.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        ext i
        change w i * (c • u) i = c * (w i * u i)
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    ‖w‖
    (fun u ↦ by
      have hconj : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
        rw [Real.holderConjugate_iff]
        norm_num
      have htsum := lp.tsum_mul_le_mul_norm' hconj w u
      change ‖(⟨fun i ↦ w i * u i, _⟩ : lp (fun _ : ι ↦ ℝ) 1)‖ ≤ ‖w‖ * ‖u‖
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simpa [Real.norm_eq_abs, abs_mul] using htsum)

/-- Defining coordinate formula for `lp.diagonalMulCLM`. -/
theorem diagonalMulCLM_def (w u : lp (fun _ : ι ↦ ℝ) 2) (i : ι) :
    diagonalMulCLM w u i = w i * u i :=
  rfl

/-- Coordinatewise evaluation of `lp.diagonalMulCLM`. -/
@[simp, grind =]
theorem diagonalMulCLM_apply (w u : lp (fun _ : ι ↦ ℝ) 2) (i : ι) :
    diagonalMulCLM w u i = w i * u i :=
  rfl

/-- Operator norm bound `‖lp.diagonalMulCLM w‖ ≤ ‖w‖`. -/
theorem norm_diagonalMulCLM_le (w : lp (fun _ : ι ↦ ℝ) 2) :
    ‖diagonalMulCLM w‖ ≤ ‖w‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg w) _

end DiagonalMultiplier

end lp

namespace NormedSpace

/-- **Positive witness:** the rapidly decaying coordinate sequence
`n ↦ ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹ • lp.single 1 n 1` in `ℓ¹(ℕ, ℝ)` (together with `0`) IS contained
in a Hilbert ellipsoid, realized via the bounded diagonal operator `lp.diagonalMulCLM` with weight
`n ↦ ((n : ℝ) + 1)⁻¹ ∈ ℓ²(ℕ, ℝ)`. -/
theorem exists_isHilbertEllipsoid_superset_sq_inv_single :
    ∃ C : Set (lp (fun _ : ℕ ↦ ℝ) 1), IsHilbertEllipsoid C ∧
      Set.range (fun n : ℕ ↦
        ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) ⊆ C ∧
      insert 0 (Set.range (fun n : ℕ ↦
        ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1)) ⊆ C := by
  have hw_mem : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) 2 := by
    refine memℓp_gen (p := 2) ?_
    have hs : Summable (fun n : ℕ ↦ (((n : ℕ) : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.2 (by norm_num)
    have hshift : Summable (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
      (summable_nat_add_iff 1).2 hs
    refine hshift.congr fun n ↦ ?_
    push_cast
    simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), inv_pow]
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, hw_mem⟩
  let D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := lp.diagonalMulCLM w
  let C : Set (lp (fun _ : ℕ ↦ ℝ) 1) := D '' Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1
  have hC : IsHilbertEllipsoid C := isHilbertEllipsoid_image_closedBall D 0 1
  have hrange :
      Set.range (fun n : ℕ ↦
        ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) ⊆ C := by
    rintro _ ⟨n, rfl⟩
    let h : lp (fun _ : ℕ ↦ ℝ) 2 := ((n : ℝ) + 1)⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1
    refine ⟨h, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0),
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one,
        Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    · ext k
      rw [lp.diagonalMulCLM_apply]
      change w k * h k =
        (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) k
      dsimp [w, h]
      by_cases hkn : k = n
      · subst hkn
        simp [sq, mul_inv_rev]
      · simp [hkn]
  refine ⟨C, hC, hrange, Set.insert_subset_iff.2 ⟨?_, hrange⟩⟩
  exact ⟨0, mem_closedBall_self zero_le_one, map_zero D⟩

end NormedSpace
