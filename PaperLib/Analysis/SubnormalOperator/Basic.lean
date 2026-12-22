module

public import PaperLib.Analysis.NormaloidOperator.Basic

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Subnormal Operators, Minimal Normal Extensions, and Uniqueness

Foundational theory of subnormal bounded linear operators on complex Hilbert spaces:

- Normal extensions (`ContinuousLinearMap.IsNormalExtension`), minimal normal extensions
  (`ContinuousLinearMap.IsMinimalNormalExtension`), and subnormality
  (`ContinuousLinearMap.IsSubnormal`), together with `_def` and `@[simp, grind =] _iff` APIs.
- Closed reducing minimal restriction (`IsNormalExtension.exists_minimal_restriction`) onto the
  closed linear span of `{(N.adjoint ^ j * N ^ k) (ι h)}`, and its converse density theorem
  (`IsMinimalNormalExtension.span_adjoint_pow_dense`).
- Bram–Halmos universe-lowering construction (`IsNormalExtension.exists_minimal_type_u`,
  `IsSubnormal.of_isNormalExtension`, `IsSubnormal.exists_isMinimalNormalExtension`) realizing
  any normal extension on a space in an arbitrary universe `Type v` as a minimal normal extension
  in the base universe `Type u`.
- Operator hierarchy inclusions: normal implies subnormal (`IsStarNormal.isSubnormal`), and
  subnormal implies hyponormal (`IsSubnormal.isHyponormal`), paranormal
  (`IsSubnormal.isParanormal`), normaloid (`IsSubnormal.isNormaloid`), completely normaloid
  (`IsSubnormal.isCompletelyNormaloid`), and power-closed (`IsSubnormal.pow`).
- Uniqueness of minimal normal extensions up to intertwining unitary equivalence across arbitrary
  universes (`IsMinimalNormalExtension.exists_linearIsometryEquiv`).

## Main declarations

- `ContinuousLinearMap.IsNormalExtension`, `ContinuousLinearMap.isNormalExtension_def`,
  `ContinuousLinearMap.isNormalExtension_iff`, `ContinuousLinearMap.IsNormalExtension.pow`,
  `ContinuousLinearMap.IsNormalExtension.pow_extension`,
  `ContinuousLinearMap.IsNormalExtension.adjoint_eq`,
  `ContinuousLinearMap.IsNormalExtension.norm_le`.
- `ContinuousLinearMap.IsMinimalNormalExtension`,
  `ContinuousLinearMap.isMinimalNormalExtension_def`,
  `ContinuousLinearMap.isMinimalNormalExtension_iff`,
  `ContinuousLinearMap.IsMinimalNormalExtension.span_adjoint_pow_dense`,
  `ContinuousLinearMap.IsNormalExtension.exists_minimal_restriction`.
- `ContinuousLinearMap.IsSubnormal`, `ContinuousLinearMap.isSubnormal_def`,
  `ContinuousLinearMap.isSubnormal_iff`,
  `ContinuousLinearMap.IsNormalExtension.exists_minimal_type_u`,
  `ContinuousLinearMap.IsSubnormal.of_isNormalExtension`,
  `ContinuousLinearMap.IsSubnormal.exists_isMinimalNormalExtension`.
- `IsStarNormal.isMinimalNormalExtension_id`, `IsStarNormal.isSubnormal`,
  `ContinuousLinearMap.IsSubnormal.isHyponormal`,
  `ContinuousLinearMap.IsSubnormal.isParanormal`,
  `ContinuousLinearMap.IsSubnormal.isNormaloid`,
  `ContinuousLinearMap.IsSubnormal.isCompletelyNormaloid`,
  `ContinuousLinearMap.IsSubnormal.pow`.
- `ContinuousLinearMap.IsNormalExtension.inner_adjoint_pow_mul_pow`,
  `ContinuousLinearMap.IsMinimalNormalExtension.exists_linearIsometryEquiv`.

## References

* Zenon Jan Jablonski, Il Bong Jung, Jan Stochel, *Criteria for algebraic operators to be
  unitary*, arXiv:2404.08386 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace ContinuousLinearMap

universe u v v₁ v₂

/-! ### Section 1: Normal Extensions, Minimal Normal Extensions, and Subnormality -/

section Definitions

/-- An operator `N : K →L[ℂ] K` together with an isometric embedding `ι : H →ₗᵢ[ℂ] K` is a
*normal extension* of `S : H →L[ℂ] H` if `N` is normal and `N (ι h) = ι (S h)` for all
`h : H`. -/
def IsNormalExtension {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : H →L[ℂ] H) (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K) : Prop :=
  IsStarNormal N ∧ ∀ h : H, N (ι h) = ι (S h)

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Definitional unfolding of `ContinuousLinearMap.IsNormalExtension`. -/
theorem isNormalExtension_def (S : H →L[ℂ] H) (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K) :
    S.IsNormalExtension ι N = (IsStarNormal N ∧ ∀ h : H, N (ι h) = ι (S h)) :=
  rfl

/-- Characterization of `ContinuousLinearMap.IsNormalExtension`. -/
@[simp, grind =]
theorem isNormalExtension_iff (S : H →L[ℂ] H) (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K) :
    S.IsNormalExtension ι N ↔ IsStarNormal N ∧ ∀ h : H, N (ι h) = ι (S h) :=
  Iff.rfl

/-- A normal extension `N` of `S` is a normal operator. -/
theorem IsNormalExtension.isStarNormal {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) : IsStarNormal N :=
  hN.1

/-- A normal extension `N` intertwines `ι` with `S`. -/
theorem IsNormalExtension.apply_isometry {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) (h : H) : N (ι h) = ι (S h) :=
  hN.2 h

/-- Every power `N ^ n` of a normal extension `N` of `S` satisfies
`(N ^ n) (ι h) = ι ((S ^ n) h)`. -/
theorem IsNormalExtension.pow {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) :
    ∀ (n : ℕ) (h : H), (N ^ n) (ι h) = ι ((S ^ n) h)
  | 0, h => by simp
  | n + 1, h => by
      rw [pow_succ', pow_succ', mul_def, comp_apply, mul_def, comp_apply,
        IsNormalExtension.pow hN n h, hN.2]

/-- Every power `N ^ n` of a normal extension `N` of `S` is a normal extension of `S ^ n`. -/
theorem IsNormalExtension.pow_extension {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) (n : ℕ) : (S ^ n).IsNormalExtension ι (N ^ n) := by
  refine ⟨⟨?_⟩, fun h ↦ hN.pow n h⟩
  have hcomm : Commute (star N) N := hN.1.star_comm_self
  simpa [star_pow] using hcomm.pow_pow n n

/-- The adjoint of `S` is the compression `ι† ∘L N† ∘L ι` of the adjoint of any normal extension
`N`. -/
theorem IsNormalExtension.adjoint_eq [CompleteSpace H] {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K}
    {N : K →L[ℂ] K} (hN : S.IsNormalExtension ι N) :
    S.adjoint = ι.toContinuousLinearMap.adjoint ∘L N.adjoint ∘L ι.toContinuousLinearMap := by
  ext h₁
  refine ext_inner_left ℂ fun h₂ ↦ ?_
  rw [adjoint_inner_right, comp_apply, comp_apply, adjoint_inner_right, adjoint_inner_right]
  change ⟪S h₂, h₁⟫_ℂ = ⟪N (ι h₂), ι h₁⟫_ℂ
  rw [hN.2, ι.inner_map_map]

/-- The operator norm of `S` is bounded above by the operator norm of any normal extension `N`. -/
theorem IsNormalExtension.norm_le {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) : ‖S‖ ≤ ‖N‖ :=
  opNorm_le_bound S (norm_nonneg N) fun h ↦ by
    calc ‖S h‖ = ‖ι (S h)‖ := (ι.norm_map _).symm
      _ = ‖N (ι h)‖ := by rw [hN.2]
      _ ≤ ‖N‖ * ‖ι h‖ := N.le_opNorm _
      _ = ‖N‖ * ‖h‖ := by rw [ι.norm_map]

/-- A normal extension `(ι, N)` of `S` is *minimal* if `K` has no proper closed subspace
containing `LinearMap.range ι.toLinearMap` and reducing `N`. -/
def IsMinimalNormalExtension (S : H →L[ℂ] H) (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K) : Prop :=
  S.IsNormalExtension ι N ∧
    ∀ M : Submodule ℂ K, IsClosed (M : Set K) → LinearMap.range ι.toLinearMap ≤ M →
      M.IsReducing (N : Module.End ℂ K) → M = ⊤

/-- Definitional unfolding of `ContinuousLinearMap.IsMinimalNormalExtension`. -/
theorem isMinimalNormalExtension_def (S : H →L[ℂ] H) (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K) :
    S.IsMinimalNormalExtension ι N =
      (S.IsNormalExtension ι N ∧
        ∀ M : Submodule ℂ K, IsClosed (M : Set K) → LinearMap.range ι.toLinearMap ≤ M →
          M.IsReducing (N : Module.End ℂ K) → M = ⊤) :=
  rfl

/-- Characterization of `ContinuousLinearMap.IsMinimalNormalExtension`. -/
@[simp, grind =]
theorem isMinimalNormalExtension_iff (S : H →L[ℂ] H) (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K) :
    S.IsMinimalNormalExtension ι N ↔
      S.IsNormalExtension ι N ∧
        ∀ M : Submodule ℂ K, IsClosed (M : Set K) → LinearMap.range ι.toLinearMap ≤ M →
          M.IsReducing (N : Module.End ℂ K) → M = ⊤ :=
  Iff.rfl

/-- Extracting the underlying normal extension from a minimal normal extension. -/
theorem IsMinimalNormalExtension.isNormalExtension {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K}
    {N : K →L[ℂ] K} (hN : S.IsMinimalNormalExtension ι N) : S.IsNormalExtension ι N :=
  hN.1

/-- Extracting minimality of a minimal normal extension. -/
theorem IsMinimalNormalExtension.eq_top_of_isReducing {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K}
    {N : K →L[ℂ] K} (hN : S.IsMinimalNormalExtension ι N) {M : Submodule ℂ K}
    (hM_cl : IsClosed (M : Set K)) (hM_range : LinearMap.range ι.toLinearMap ≤ M)
    (hM_red : M.IsReducing (N : Module.End ℂ K)) : M = ⊤ :=
  hN.2 M hM_cl hM_range hM_red

end Definitions

section SubnormalDef

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator `S : H →L[ℂ] H` on a complex Hilbert space (`H : Type u`) is *subnormal* if it
admits a normal extension `(K : Type u, ι, N)`. -/
def IsSubnormal (S : H →L[ℂ] H) : Prop :=
  ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K), S.IsNormalExtension ι N

/-- Definitional unfolding of `ContinuousLinearMap.IsSubnormal`. -/
theorem isSubnormal_def (S : H →L[ℂ] H) :
    S.IsSubnormal =
      (∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K), S.IsNormalExtension ι N) :=
  rfl

/-- Characterization of `ContinuousLinearMap.IsSubnormal`. -/
@[simp, grind =]
theorem isSubnormal_iff (S : H →L[ℂ] H) :
    S.IsSubnormal ↔
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K), S.IsNormalExtension ι N :=
  Iff.rfl

end SubnormalDef

/-! ### Section 2: Minimal Restriction, Span Density, and Universe Lowering -/

section MinimalConstruction

private lemma isNormalExtension_adjoint_mul_comm {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N : K →L[ℂ] K} (hN : IsStarNormal N) (j : ℕ) :
    N * N.adjoint ^ j = N.adjoint ^ j * N := by
  have hcomm : Commute N N.adjoint := (hN.star_comm_self.symm).eq
  exact (hcomm.pow_right j).eq

private lemma minimalSpan_properties {H : Type u} {K : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) :
    let M : Submodule ℂ K := (Submodule.span ℂ
      { ((N.adjoint ^ j * N ^ k) (ι h)) | (j : ℕ) (k : ℕ) (h : H) }).topologicalClosure
    IsClosed (M : Set K) ∧ LinearMap.range ι.toLinearMap ≤ M ∧
      M.IsReducing (N : Module.End ℂ K) := by
  dsimp only
  set S₀ : Set K := { ((N.adjoint ^ j * N ^ k) (ι h)) | (j : ℕ) (k : ℕ) (h : H) }
  set M₀ : Submodule ℂ K := Submodule.span ℂ S₀
  set M : Submodule ℂ K := M₀.topologicalClosure
  have hM_cl : IsClosed (M : Set K) := M₀.isClosed_topologicalClosure
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have hM_range : LinearMap.range ι.toLinearMap ≤ M := by
    rintro _ ⟨h, rfl⟩
    exact Submodule.le_topologicalClosure M₀ (Submodule.subset_span ⟨0, 0, h, by simp⟩)
  have hM_N : M ∈ Module.End.invtSubmodule (N : Module.End ℂ K) := by
    refine Submodule.topologicalClosure_minimal (s := M₀) (t := M.comap (N : Module.End ℂ K))
      (Submodule.span_le.mpr ?_) (hM_cl.preimage N.continuous)
    rintro _ ⟨j, k, h, rfl⟩
    refine Submodule.le_topologicalClosure M₀ (Submodule.subset_span ⟨j, k + 1, h, ?_⟩)
    calc (N.adjoint ^ j * N ^ (k + 1)) (ι h)
        = (N.adjoint ^ j * (N * N ^ k)) (ι h) := by rw [pow_succ']
      _ = ((N.adjoint ^ j * N) * N ^ k) (ι h) := by rw [mul_assoc]
      _ = ((N * N.adjoint ^ j) * N ^ k) (ι h) := by rw [isNormalExtension_adjoint_mul_comm hN.1 j]
      _ = N ((N.adjoint ^ j * N ^ k) (ι h)) := by rw [mul_assoc]; rfl
  have hM_adj : M ∈ Module.End.invtSubmodule (N.adjoint : Module.End ℂ K) := by
    refine Submodule.topologicalClosure_minimal (s := M₀)
      (t := M.comap (N.adjoint : Module.End ℂ K))
      (Submodule.span_le.mpr ?_) (hM_cl.preimage N.adjoint.continuous)
    rintro _ ⟨j, k, h, rfl⟩
    refine Submodule.le_topologicalClosure M₀ (Submodule.subset_span ⟨j + 1, k, h, ?_⟩)
    change (N.adjoint ^ (j + 1) * N ^ k) (ι h) = N.adjoint ((N.adjoint ^ j * N ^ k) (ι h))
    rw [pow_succ', mul_assoc]
    rfl
  exact ⟨hM_cl, hM_range, isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hM_N, hM_adj⟩⟩

/-- If `(ι, N)` is a minimal normal extension of `S`, then the linear span of
`{(N.adjoint ^ j * N ^ k) (ι h) | (j k : ℕ) (h : H)}` is dense in `K`. -/
theorem IsMinimalNormalExtension.span_adjoint_pow_dense {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) :
    (Submodule.span ℂ
      { ((N.adjoint ^ j * N ^ k) (ι h)) | (j : ℕ) (k : ℕ) (h : H) }).topologicalClosure = ⊤ :=
  let ⟨hM_cl, hM_range, hM_red⟩ := minimalSpan_properties hN.1
  hN.2 _ hM_cl hM_range hM_red

/-- Restricting any normal extension `(ι, N)` of `S` to the closed span of
`{(N.adjoint ^ j * N ^ k) (ι h)}` produces a closed reducing subspace on which the restriction of
`N` is a minimal normal extension of `S`. -/
theorem IsNormalExtension.exists_minimal_restriction {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) :
    ∃ (M : Submodule ℂ K) (_ : IsClosed (M : Set K)) (_ : CompleteSpace M)
      (hM_red : M.IsReducing (N : Module.End ℂ K)) (ιM : H →ₗᵢ[ℂ] M),
      (∀ h : H, (ιM h : K) = ι h) ∧ S.IsMinimalNormalExtension ιM (N.restrict hM_red.mapsTo) := by
  let M : Submodule ℂ K := (Submodule.span ℂ
    { ((N.adjoint ^ j * N ^ k) (ι h)) | (j : ℕ) (k : ℕ) (h : H) }).topologicalClosure
  obtain ⟨hM_cl, hM_range, hM_red⟩ := minimalSpan_properties hN
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have hM_adj : ∀ x ∈ M, N.adjoint x ∈ M :=
    fun _ hx ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hM_red).2 hx
  let ιM : H →ₗᵢ[ℂ] M :=
    { toLinearMap := ι.toLinearMap.codRestrict M fun h ↦ hM_range ⟨h, rfl⟩
      norm_map' := fun h ↦ ι.norm_map h }
  refine ⟨M, hM_cl, inferInstance, hM_red, ιM, fun _ ↦ rfl,
    ⟨hN.1.restrict hM_red.mapsTo hM_adj, fun h ↦ Subtype.ext (hN.2 h)⟩,
    fun L hL_cl hL_range hL_red ↦ ?_⟩
  have : CompleteSpace L := hL_cl.completeSpace_coe
  have hL_N : ∀ x ∈ L, (N.restrict hM_red.mapsTo) x ∈ L := hL_red.mapsTo
  have hL_adj : ∀ x ∈ L, (N.restrict hM_red.mapsTo).adjoint x ∈ L :=
    fun _ hx ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hL_red).2 hx
  have hadj_res : (N.restrict hM_red.mapsTo).adjoint = N.adjoint.restrict hM_adj :=
    adjoint_restrict hM_red.mapsTo hM_adj
  have hL_map_cl : IsClosed ((L.map M.subtype : Submodule ℂ K) : Set K) :=
    hM_cl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hL_cl
  have hspan_le : Submodule.span ℂ
      { ((N.adjoint ^ j * N ^ k) (ι h)) | (j : ℕ) (k : ℕ) (h : H) } ≤ L.map M.subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, k, h, rfl⟩
    have hpow : ∀ m : ℕ, ∀ y : M, y ∈ L →
        (((N.restrict hM_red.mapsTo) ^ m) y : M) ∈ L := fun m y hy ↦
      mapsTo_pow_of_mapsTo hL_N m y hy
    have hpow_adj : ∀ m : ℕ, ∀ y : M, y ∈ L →
        (((N.restrict hM_red.mapsTo).adjoint ^ m) y : M) ∈ L := fun m y hy ↦
      mapsTo_pow_of_mapsTo hL_adj m y hy
    let y : M := (((N.restrict hM_red.mapsTo).adjoint ^ j *
      (N.restrict hM_red.mapsTo) ^ k) (ιM h))
    have hyL : y ∈ L :=
      hpow_adj j _ (hpow k (ιM h) (hL_range ⟨h, rfl⟩))
    have hy_coe : (y : K) = (N.adjoint ^ j * N ^ k) (ι h) := by
      change ((((N.restrict hM_red.mapsTo).adjoint ^ j)
        (((N.restrict hM_red.mapsTo) ^ k) (ιM h)) : M) : K) = _
      rw [hadj_res, ← restrict_pow hM_adj j, ← restrict_pow hM_red.mapsTo k]
      rfl
    exact ⟨y, hyL, hy_coe⟩
  have hM_le : M ≤ L.map M.subtype :=
    Submodule.topologicalClosure_minimal (s := Submodule.span ℂ _) (t := L.map M.subtype)
      hspan_le hL_map_cl
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨y, hyL, hyx⟩ := hM_le x.property
  rwa [show x = y from Subtype.ext hyx.symm]

/-- **Bram–Halmos universe-lowering theorem**: any normal extension `(ι', N')` of `S : H →L[ℂ] H`
on a Hilbert space `K' : Type v` induces a minimal normal extension `(ι, N)` on a Hilbert space
`K : Type u` in the same universe as `H`. -/
theorem IsNormalExtension.exists_minimal_type_u {H : Type u} {K' : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {S : H →L[ℂ] H} {ι' : H →ₗᵢ[ℂ] K'} {N' : K' →L[ℂ] K'} (hN' : S.IsNormalExtension ι' N') :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K), S.IsMinimalNormalExtension ι N := by
  let F := (ℕ × ℕ) →₀ H
  let Φ : F →ₗ[ℂ] K' := Finsupp.lsum ℂ fun p : ℕ × ℕ ↦
    (N'.adjoint ^ p.1 * N' ^ p.2).toLinearMap.comp ι'.toLinearMap
  have hΦ_single : ∀ (j k : ℕ) (h : H),
      Φ (Finsupp.single (j, k) h) = (N'.adjoint ^ j * N' ^ k) (ι' h) := fun j k h ↦ by
    dsimp only [Φ]; rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by simp)]; rfl
  let core : PreInnerProductSpace.Core ℂ F :=
    { inner := fun f g ↦ ⟪Φ f, Φ g⟫_ℂ
      conj_inner_symm := fun f g ↦ inner_conj_symm _ _
      re_inner_nonneg := fun f ↦ inner_self_nonneg
      add_left := fun f₁ f₂ g ↦ by rw [map_add, inner_add_left]
      smul_left := fun f g c ↦ by rw [map_smul, inner_smul_left] }
  let _ : SeminormedAddCommGroup F := InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore core
  let K : Type u := UniformSpace.Completion F
  have hnorm_Φ : ∀ f : F, ‖f‖ = ‖Φ f‖ := fun f ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ F, norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl)
  let ι₀ : H →ₗᵢ[ℂ] F :=
    { toLinearMap := Finsupp.lsingle (0, 0)
      norm_map' := fun h ↦ by
        rw [hnorm_Φ, Finsupp.lsingle_apply, hΦ_single]; simp [ι'.norm_map] }
  let ι : H →ₗᵢ[ℂ] K := UniformSpace.Completion.toComplₗᵢ.comp ι₀
  have hι_apply : ∀ h : H, ι h = ((Finsupp.single (0, 0) h : F) : K) := fun _ ↦ rfl
  let shiftN : F →ₗ[ℂ] F := Finsupp.lmapDomain H ℂ fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)
  let shiftAdj : F →ₗ[ℂ] F := Finsupp.lmapDomain H ℂ fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)
  have hΦ_shiftN : ∀ f : F, Φ (shiftN f) = N' (Φ f) := fun f ↦ by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂
    | single p h =>
      rcases p with ⟨j, k⟩
      change Φ (Finsupp.mapDomain (fun q : ℕ × ℕ ↦ (q.1, q.2 + 1))
        (Finsupp.single (j, k) h)) = _
      rw [Finsupp.mapDomain_single, hΦ_single, hΦ_single]
      calc (N'.adjoint ^ j * N' ^ (k + 1)) (ι' h)
          = (N'.adjoint ^ j * (N' * N' ^ k)) (ι' h) := by rw [pow_succ']
        _ = ((N'.adjoint ^ j * N') * N' ^ k) (ι' h) := by rw [mul_assoc]
        _ = ((N' * N'.adjoint ^ j) * N' ^ k) (ι' h) := by
            rw [isNormalExtension_adjoint_mul_comm hN'.1 j]
        _ = N' ((N'.adjoint ^ j * N' ^ k) (ι' h)) := by rw [mul_assoc]; rfl
  have hΦ_shiftAdj : ∀ f : F, Φ (shiftAdj f) = N'.adjoint (Φ f) := fun f ↦ by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂
    | single p h =>
      rcases p with ⟨j, k⟩
      change Φ (Finsupp.mapDomain (fun q : ℕ × ℕ ↦ (q.1 + 1, q.2))
        (Finsupp.single (j, k) h)) = _
      rw [Finsupp.mapDomain_single, hΦ_single, hΦ_single, pow_succ', mul_assoc]
      rfl
  let N₀ : F →L[ℂ] F := shiftN.mkContinuous ‖N'‖ fun f ↦ by
    rw [hnorm_Φ, hnorm_Φ, hΦ_shiftN]; exact N'.le_opNorm (Φ f)
  let A₀ : F →L[ℂ] F := shiftAdj.mkContinuous ‖N'‖ fun f ↦ by
    rw [hnorm_Φ, hnorm_Φ, hΦ_shiftAdj]
    exact (N'.adjoint.le_opNorm (Φ f)).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  let N : K →L[ℂ] K := N₀.completion
  let A : K →L[ℂ] K := A₀.completion
  have hN_adj : N.adjoint = A := Eq.symm <| (eq_adjoint_iff A N).mpr fun x y ↦
    UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq
        (continuous_inner.comp ((A.continuous.comp continuous_fst).prodMk continuous_snd))
        (continuous_inner.comp (continuous_fst.prodMk (N.continuous.comp continuous_snd))))
      fun f g ↦ by
        change ⟪A₀.completion (f : K), (g : K)⟫_ℂ = ⟪(f : K), N₀.completion (g : K)⟫_ℂ
        rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
          UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
        change ⟪Φ (shiftAdj f), Φ g⟫_ℂ = ⟪Φ f, Φ (shiftN g)⟫_ℂ
        rw [hΦ_shiftAdj, hΦ_shiftN, adjoint_inner_left]
  have hN_norm : IsStarNormal N := isStarNormal_iff_norm_eq_adjoint.mpr fun x ↦ by
    rw [hN_adj]
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (continuous_norm.comp N.continuous) (continuous_norm.comp A.continuous))
      fun f ↦ ?_
    change ‖N₀.completion (f : K)‖ = ‖A₀.completion (f : K)‖
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, hnorm_Φ, hnorm_Φ]
    change ‖Φ (shiftN f)‖ = ‖Φ (shiftAdj f)‖
    rw [hΦ_shiftN, hΦ_shiftAdj, isStarNormal_iff_norm_eq_adjoint.mp hN'.1 (Φ f)]
  have hcoe_eq : ∀ f₁ f₂ : F, Φ f₁ = Φ f₂ → (f₁ : K) = (f₂ : K) := fun f₁ f₂ hΦeq ↦
    sub_eq_zero.mp <| norm_eq_zero.mp <| by
      rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe, hnorm_Φ,
        map_sub, hΦeq, sub_self, norm_zero]
  have hN_ext : ∀ h : H, N (ι h) = ι (S h) := fun h ↦ by
    rw [hι_apply, hι_apply]
    change N₀.completion ((Finsupp.single (0, 0) h : F) : K) = _
    rw [ContinuousLinearMap.completion_apply_coe]
    refine hcoe_eq _ _ ?_
    change Φ (shiftN (Finsupp.single (0, 0) h)) = Φ (Finsupp.single (0, 0) (S h))
    rw [hΦ_shiftN, hΦ_single, hΦ_single]
    simp [hN'.2]
  have hN_single : ∀ (j k : ℕ) (h : H),
      (N.adjoint ^ j * N ^ k) (ι h) = ((Finsupp.single (j, k) h : F) : K) := fun j k h ↦ by
    have hk : ∀ m : ℕ, (N ^ m) (ι h) = ((Finsupp.single (0, m) h : F) : K) := by
      intro m; induction m with
      | zero => simp [hι_apply]
      | succ m ih =>
        rw [pow_succ', mul_def, comp_apply, ih]
        change N₀.completion ((Finsupp.single (0, m) h : F) : K) = _
        rw [ContinuousLinearMap.completion_apply_coe]
        refine hcoe_eq _ _ ?_
        change Φ (shiftN (Finsupp.single (0, m) h)) = Φ (Finsupp.single (0, m + 1) h)
        rw [hΦ_shiftN, hΦ_single, hΦ_single]
        simp only [pow_zero, one_mul, pow_succ']; rfl
    have hj : ∀ m : ℕ, (N.adjoint ^ m) (((Finsupp.single (0, k) h : F) : K)) =
        ((Finsupp.single (m, k) h : F) : K) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_def, comp_apply, ih, hN_adj]
        change A₀.completion ((Finsupp.single (m, k) h : F) : K) = _
        rw [ContinuousLinearMap.completion_apply_coe]
        refine hcoe_eq _ _ ?_
        change Φ (shiftAdj (Finsupp.single (m, k) h)) = Φ (Finsupp.single (m + 1, k) h)
        rw [hΦ_shiftAdj, hΦ_single, hΦ_single, pow_succ', mul_assoc]
        rfl
    rw [mul_def, comp_apply, hk k, hj j]
  refine ⟨K, inferInstance, inferInstance, inferInstance, ι, N, ⟨hN_norm, hN_ext⟩,
    fun M hM_cl hM_range hM_red ↦ ?_⟩
  have hM_adj : ∀ x ∈ M, N.adjoint x ∈ M := by
    have : CompleteSpace M := hM_cl.completeSpace_coe
    exact fun _ hx ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hM_red).2 hx
  have hF_mem : ∀ f : F, (f : K) ∈ M := fun f ↦ by
    induction f using Finsupp.induction_linear with
    | zero => exact M.zero_mem
    | add f₁ f₂ ih₁ ih₂ =>
      rw [UniformSpace.Completion.coe_add]; exact M.add_mem ih₁ ih₂
    | single p h =>
      rw [← hN_single p.1 p.2 h]
      exact mapsTo_pow_of_mapsTo hM_adj p.1 _
        (mapsTo_pow_of_mapsTo hM_red.mapsTo p.2 _ (hM_range ⟨h, rfl⟩))
  refine eq_top_iff.mpr fun x _ ↦ ?_
  exact UniformSpace.Completion.induction_on x hM_cl hF_mem

/-- An operator on `H : Type u` admitting a normal extension in any universe `Type v` is
subnormal (admits a normal extension in `Type u`). -/
theorem IsSubnormal.of_isNormalExtension {H : Type u} {K' : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {S : H →L[ℂ] H} {ι' : H →ₗᵢ[ℂ] K'} {N' : K' →L[ℂ] K'} (hN' : S.IsNormalExtension ι' N') :
    S.IsSubnormal :=
  let ⟨K, _, _, _, ι, N, hmin⟩ := hN'.exists_minimal_type_u
  ⟨K, inferInstance, inferInstance, inferInstance, ι, N, hmin.1⟩

/-- Every subnormal operator on `H : Type u` admits a minimal normal extension on a Hilbert space
`K : Type u`. -/
theorem IsSubnormal.exists_isMinimalNormalExtension {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H →L[ℂ] H} (hS : S.IsSubnormal) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K), S.IsMinimalNormalExtension ι N := by
  obtain ⟨K', _, _, _, ι', N', hN'⟩ := hS
  exact hN'.exists_minimal_type_u

end MinimalConstruction

/-! ### Section 3: Operator Hierarchy and Structural Closure -/

section Hierarchy

/-- Any normal operator is its own minimal normal extension via the identity isometry. -/
theorem _root_.IsStarNormal.isMinimalNormalExtension_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : IsStarNormal S) :
    S.IsMinimalNormalExtension LinearIsometry.id S :=
  ⟨⟨hS, fun _ ↦ rfl⟩, fun _ _ hM_range _ ↦ eq_top_iff.mpr fun x _ ↦ hM_range ⟨x, rfl⟩⟩

/-- Every normal operator is subnormal. -/
theorem _root_.IsStarNormal.isSubnormal {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : IsStarNormal S) :
    S.IsSubnormal :=
  ⟨H, inferInstance, inferInstance, inferInstance, LinearIsometry.id, S,
    hS.isMinimalNormalExtension_id.1⟩

/-- Every subnormal operator is hyponormal. -/
theorem IsSubnormal.isHyponormal {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : S.IsSubnormal) :
    S.IsHyponormal := by
  obtain ⟨K, _, _, _, ι, N, hN⟩ := hS
  rw [isHyponormal_iff_norm_adjoint_le]
  intro h
  have hadj : S.adjoint h = ι.toContinuousLinearMap.adjoint (N.adjoint (ι h)) := by
    rw [hN.adjoint_eq, comp_apply, comp_apply]; rfl
  have hι_norm : ‖ι.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact opNorm_le_bound _ zero_le_one fun x ↦ by simp [ι.norm_map]
  calc ‖S.adjoint h‖ = ‖ι.toContinuousLinearMap.adjoint (N.adjoint (ι h))‖ := by rw [hadj]
    _ ≤ ‖ι.toContinuousLinearMap.adjoint‖ * ‖N.adjoint (ι h)‖ :=
        ι.toContinuousLinearMap.adjoint.le_opNorm _
    _ ≤ 1 * ‖N.adjoint (ι h)‖ := mul_le_mul_of_nonneg_right hι_norm (norm_nonneg _)
    _ = ‖N (ι h)‖ := by rw [one_mul, ← isStarNormal_iff_norm_eq_adjoint.mp hN.1 (ι h)]
    _ = ‖S h‖ := by rw [hN.2, ι.norm_map]

/-- Every subnormal operator is paranormal. -/
theorem IsSubnormal.isParanormal {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : S.IsSubnormal) :
    S.IsParanormal :=
  hS.isHyponormal.isParanormal

/-- Every subnormal operator is normaloid. -/
theorem IsSubnormal.isNormaloid {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : S.IsSubnormal) :
    S.IsNormaloid :=
  (hS.isParanormal.isKParanormal le_rfl).isNormaloid

/-- Every subnormal operator is completely normaloid. -/
theorem IsSubnormal.isCompletelyNormaloid {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : S.IsSubnormal) :
    S.IsCompletelyNormaloid :=
  (hS.isParanormal.isKParanormal le_rfl).isHereditarilyNormaloid.isCompletelyNormaloid

/-- Every power `S ^ n` of a subnormal operator `S` is subnormal. -/
theorem IsSubnormal.pow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : H →L[ℂ] H} (hS : S.IsSubnormal) (n : ℕ) :
    (S ^ n).IsSubnormal := by
  obtain ⟨K, _, _, _, ι, N, hN⟩ := hS
  exact ⟨K, inferInstance, inferInstance, inferInstance, ι, N ^ n, hN.pow_extension n⟩

end Hierarchy

/-! ### Section 4: Uniqueness of Minimal Normal Extensions -/

section Uniqueness

/-- For any normal extension `(ι, N)` of `S`, inner products of mixed words
`(N.adjoint ^ j * N ^ k) (ι h)` depend only on `S`. -/
theorem IsNormalExtension.inner_adjoint_pow_mul_pow {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K} (hN : S.IsNormalExtension ι N)
    (j₁ k₁ j₂ k₂ : ℕ) (h₁ h₂ : H) :
    ⟪(N.adjoint ^ j₁ * N ^ k₁) (ι h₁), (N.adjoint ^ j₂ * N ^ k₂) (ι h₂)⟫_ℂ =
      ⟪(S ^ (j₂ + k₁)) h₁, (S ^ (j₁ + k₂)) h₂⟫_ℂ := by
  have hadj_pow : ∀ m : ℕ, (N.adjoint ^ m).adjoint = N ^ m := fun m ↦ by
    change star (star N ^ m) = N ^ m
    rw [star_pow, star_star]
  calc ⟪(N.adjoint ^ j₁ * N ^ k₁) (ι h₁), (N.adjoint ^ j₂ * N ^ k₂) (ι h₂)⟫_ℂ
      = ⟪(N.adjoint ^ j₁) ((N ^ k₁) (ι h₁)), (N.adjoint ^ j₂) ((N ^ k₂) (ι h₂))⟫_ℂ := rfl
    _ = ⟪(N ^ k₁) (ι h₁), (N ^ j₁) ((N.adjoint ^ j₂) ((N ^ k₂) (ι h₂)))⟫_ℂ := by
        rw [← adjoint_inner_right (N.adjoint ^ j₁), hadj_pow j₁]
    _ = ⟪(N ^ k₁) (ι h₁), (N.adjoint ^ j₂) ((N ^ j₁) ((N ^ k₂) (ι h₂)))⟫_ℂ := by
        have hcomm : Commute (N ^ j₁) (N.adjoint ^ j₂) :=
          (hN.1.star_comm_self.symm.pow_left j₁).pow_right j₂
        change ⟪(N ^ k₁) (ι h₁), (N ^ j₁ * N.adjoint ^ j₂) ((N ^ k₂) (ι h₂))⟫_ℂ = _
        rw [hcomm.eq]; rfl
    _ = ⟪(N ^ j₂) ((N ^ k₁) (ι h₁)), (N ^ j₁) ((N ^ k₂) (ι h₂))⟫_ℂ := by
        rw [← adjoint_inner_left, hadj_pow j₂]
    _ = ⟪(N ^ (j₂ + k₁)) (ι h₁), (N ^ (j₁ + k₂)) (ι h₂)⟫_ℂ := by
        change ⟪(N ^ j₂ * N ^ k₁) (ι h₁), (N ^ j₁ * N ^ k₂) (ι h₂)⟫_ℂ = _
        rw [← pow_add, ← pow_add]
    _ = ⟪ι ((S ^ (j₂ + k₁)) h₁), ι ((S ^ (j₁ + k₂)) h₂)⟫_ℂ := by
        rw [hN.pow, hN.pow]
    _ = ⟪(S ^ (j₂ + k₁)) h₁, (S ^ (j₁ + k₂)) h₂⟫_ℂ := ι.inner_map_map _ _

private lemma denseRange_wordEval_of_isMinimalNormalExtension {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) :
    DenseRange (Finsupp.lsum ℂ fun p : ℕ × ℕ ↦
      (N.adjoint ^ p.1 * N ^ p.2).toLinearMap.comp ι.toLinearMap) := by
  let Φ : ((ℕ × ℕ) →₀ H) →ₗ[ℂ] K := Finsupp.lsum ℂ fun p : ℕ × ℕ ↦
    (N.adjoint ^ p.1 * N ^ p.2).toLinearMap.comp ι.toLinearMap
  have hle : Submodule.span ℂ
      { ((N.adjoint ^ j * N ^ k) (ι h)) | (j : ℕ) (k : ℕ) (h : H) } ≤ LinearMap.range Φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, k, h, rfl⟩
    refine ⟨Finsupp.single (j, k) h, ?_⟩
    dsimp only [Φ]; rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by simp)]; rfl
  have hcl : (LinearMap.range Φ).topologicalClosure = ⊤ :=
    eq_top_iff.mpr <| hN.span_adjoint_pow_dense.symm.trans_le
      (Submodule.topologicalClosure_mono hle)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hcl

/-- **Uniqueness of minimal normal extensions**: any two minimal normal extensions `(K₁, ι₁, N₁)`
and `(K₂, ι₂, N₂)` of `S` are unitarily equivalent via a linear isometry equivalence
`U : K₁ ≃ₗᵢ[ℂ] K₂` intertwining the embeddings (`U ∘ ι₁ = ι₂`) and the normal operators
(`U ∘ N₁ = N₂ ∘ U`). -/
theorem IsMinimalNormalExtension.exists_linearIsometryEquiv {H : Type u} {K₁ : Type v₁}
    {K₂ : Type v₂} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {S : H →L[ℂ] H} {ι₁ : H →ₗᵢ[ℂ] K₁} {N₁ : K₁ →L[ℂ] K₁} {ι₂ : H →ₗᵢ[ℂ] K₂} {N₂ : K₂ →L[ℂ] K₂}
    (hN₁ : S.IsMinimalNormalExtension ι₁ N₁) (hN₂ : S.IsMinimalNormalExtension ι₂ N₂) :
    ∃ U : K₁ ≃ₗᵢ[ℂ] K₂, (∀ h : H, U (ι₁ h) = ι₂ h) ∧ (∀ x : K₁, U (N₁ x) = N₂ (U x)) := by
  let F := (ℕ × ℕ) →₀ H
  let Φ₁ : F →ₗ[ℂ] K₁ := Finsupp.lsum ℂ fun p : ℕ × ℕ ↦
    (N₁.adjoint ^ p.1 * N₁ ^ p.2).toLinearMap.comp ι₁.toLinearMap
  let Φ₂ : F →ₗ[ℂ] K₂ := Finsupp.lsum ℂ fun p : ℕ × ℕ ↦
    (N₂.adjoint ^ p.1 * N₂ ^ p.2).toLinearMap.comp ι₂.toLinearMap
  have hΦ₁_single : ∀ (j k : ℕ) (h : H),
      Φ₁ (Finsupp.single (j, k) h) = (N₁.adjoint ^ j * N₁ ^ k) (ι₁ h) := fun j k h ↦ by
    dsimp only [Φ₁]; rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by simp)]; rfl
  have hΦ₂_single : ∀ (j k : ℕ) (h : H),
      Φ₂ (Finsupp.single (j, k) h) = (N₂.adjoint ^ j * N₂ ^ k) (ι₂ h) := fun j k h ↦ by
    dsimp only [Φ₂]; rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by simp)]; rfl
  have hinner_eq : ∀ f g : F, ⟪Φ₁ f, Φ₁ g⟫_ℂ = ⟪Φ₂ f, Φ₂ g⟫_ℂ := fun f g ↦ by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => simp only [map_add, inner_add_left, ih₁, ih₂]
    | single p₁ h₁ =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => simp only [map_add, inner_add_right, ih₁, ih₂]
      | single p₂ h₂ =>
        rw [hΦ₁_single, hΦ₁_single, hΦ₂_single, hΦ₂_single,
          hN₁.1.inner_adjoint_pow_mul_pow p₁.1 p₁.2 p₂.1 p₂.2 h₁ h₂,
          hN₂.1.inner_adjoint_pow_mul_pow p₁.1 p₁.2 p₂.1 p₂.2 h₁ h₂]
  have hnorm_eq : ∀ f : F, ‖Φ₁ f‖ = ‖Φ₂ f‖ := fun f ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner_eq])
  have hd₁ : DenseRange Φ₁ := denseRange_wordEval_of_isMinimalNormalExtension hN₁
  have hd₂ : DenseRange Φ₂ := denseRange_wordEval_of_isMinimalNormalExtension hN₂
  let Ufwd : K₁ →ₗᵢ[ℂ] K₂ := Φ₂.extendOfIsometry hd₁ fun f ↦ (hnorm_eq f).symm
  let Ubwd : K₂ →ₗᵢ[ℂ] K₁ := Φ₁.extendOfIsometry hd₂ hnorm_eq
  have hleft : ∀ x : K₁, Ubwd (Ufwd x) = x := fun x ↦
    hd₁.induction (by rintro _ ⟨f, rfl⟩; simp [Ufwd, Ubwd])
      (isClosed_eq (Ubwd.continuous.comp Ufwd.continuous) continuous_id) x
  have hright : ∀ y : K₂, Ufwd (Ubwd y) = y := fun y ↦
    hd₂.induction (by rintro _ ⟨f, rfl⟩; simp [Ufwd, Ubwd])
      (isClosed_eq (Ufwd.continuous.comp Ubwd.continuous) continuous_id) y
  let U : K₁ ≃ₗᵢ[ℂ] K₂ :=
    { toLinearEquiv :=
        { toLinearMap := Ufwd.toLinearMap
          invFun := Ubwd
          left_inv := hleft
          right_inv := hright }
      norm_map' := Ufwd.norm_map }
  refine ⟨U, fun h ↦ ?_, fun x ↦ ?_⟩
  · have h0 : ι₁ h = Φ₁ (Finsupp.single (0, 0) h) := by rw [hΦ₁_single]; simp
    have h1 : ι₂ h = Φ₂ (Finsupp.single (0, 0) h) := by rw [hΦ₂_single]; simp
    change Ufwd (ι₁ h) = ι₂ h
    rw [h0, h1]
    exact LinearMap.extendOfIsometry_eq Φ₂ hd₁ _ _
  · refine hd₁.induction ?_ (isClosed_eq (U.continuous.comp N₁.continuous)
      (N₂.continuous.comp U.continuous)) x
    rintro _ ⟨f, rfl⟩
    change Ufwd (N₁ (Φ₁ f)) = N₂ (Ufwd (Φ₁ f))
    rw [show Ufwd (Φ₁ f) = Φ₂ f from LinearMap.extendOfIsometry_eq Φ₂ hd₁ _ f]
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | single p h =>
      rcases p with ⟨j, k⟩
      have hN₁Φ : N₁ (Φ₁ (Finsupp.single (j, k) h)) = Φ₁ (Finsupp.single (j, k + 1) h) := by
        rw [hΦ₁_single, hΦ₁_single]
        calc N₁ ((N₁.adjoint ^ j * N₁ ^ k) (ι₁ h))
            = ((N₁ * N₁.adjoint ^ j) * N₁ ^ k) (ι₁ h) := by rw [mul_assoc]; rfl
          _ = ((N₁.adjoint ^ j * N₁) * N₁ ^ k) (ι₁ h) := by
              rw [isNormalExtension_adjoint_mul_comm hN₁.1.1 j]
          _ = (N₁.adjoint ^ j * N₁ ^ (k + 1)) (ι₁ h) := by rw [mul_assoc, ← pow_succ']
      have hN₂Φ : N₂ (Φ₂ (Finsupp.single (j, k) h)) = Φ₂ (Finsupp.single (j, k + 1) h) := by
        rw [hΦ₂_single, hΦ₂_single]
        calc N₂ ((N₂.adjoint ^ j * N₂ ^ k) (ι₂ h))
            = ((N₂ * N₂.adjoint ^ j) * N₂ ^ k) (ι₂ h) := by rw [mul_assoc]; rfl
          _ = ((N₂.adjoint ^ j * N₂) * N₂ ^ k) (ι₂ h) := by
              rw [isNormalExtension_adjoint_mul_comm hN₂.1.1 j]
          _ = (N₂.adjoint ^ j * N₂ ^ (k + 1)) (ι₂ h) := by rw [mul_assoc, ← pow_succ']
      rw [hN₁Φ, hN₂Φ]
      exact LinearMap.extendOfIsometry_eq Φ₂ hd₁ _ _

end Uniqueness

end ContinuousLinearMap
