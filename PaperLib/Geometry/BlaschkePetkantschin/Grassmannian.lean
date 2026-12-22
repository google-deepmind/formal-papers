module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import TauCeti.RepresentationTheory.Compact.Haar

import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection

/-!
# Euclidean Linear Grassmannians and $\mathrm{SO}(n)$ Haar Invariance

This module develops the bundled Euclidean linear Grassmannian `EuclideanSpace.Grassmannian n q`
($G(n, q)$) of $q$-dimensional linear subspaces of `EuclideanSpace ℝ (Fin n)` together with its
$\mathrm{O}(n)$- and $\mathrm{SO}(n)$-invariant Haar probability theory and uniqueness ($2 \le n$).

## Main declarations

- `MeasureTheory.specialOrthogonalToOrthogonal`,
  `MeasureTheory.specialOrthogonalToLinearIsometryEquiv`
- `EuclideanSpace.Grassmannian`, `EuclideanSpace.Grassmannian.stdCoord`,
  `EuclideanSpace.Grassmannian.starProjection`,
  `EuclideanSpace.Grassmannian.toProjectionGrassmannian`,
  `EuclideanSpace.Grassmannian.equivProjectionGrassmannian`,
  `EuclideanSpace.Grassmannian.homeomorphProjectionGrassmannian`,
  `EuclideanSpace.Grassmannian.measurableEquivProjectionGrassmannian`
- `EuclideanSpace.Grassmannian.orthComplEquiv`,
  `EuclideanSpace.Grassmannian.mapLinearIsometryEquiv`,
  `EuclideanSpace.Grassmannian.orthAct`, `EuclideanSpace.Grassmannian.rotAct`,
  `EuclideanSpace.Grassmannian.exists_rotAct_eq`, `EuclideanSpace.Grassmannian.probMeasure`,
  `EuclideanSpace.Grassmannian.eq_probMeasure_of_orthInvariant`,
  `EuclideanSpace.Grassmannian.probMeasure_eq_map_haarProb`,
  `EuclideanSpace.Grassmannian.eq_probMeasure_of_rotInvariant`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module Topology MeasureTheory
open scoped InnerProductSpace ENNReal Matrix ProbabilityTheory

/-! ### 1. Borel Structure and Inclusion Maps on $\mathrm{SO}(n)$ -/

namespace MeasureTheory

section SpecialOrthogonalHaar
variable (n : ℕ)

/-- `Matrix.specialOrthogonalGroup (Fin n) ℝ` inherits second-countability from `Matrix`. -/
scoped instance instSecondCountableTopologySpecialOrthogonalGroup :
    SecondCountableTopology (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin n) (Fin n) ℝ) Subtype.val

/-- `Matrix.specialOrthogonalGroup (Fin n) ℝ` carries the subspace Borel `σ`-algebra. -/
scoped instance instBorelSpaceSpecialOrthogonalGroup :
    BorelSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) := Subtype.borelSpace _

/-- Multiplication on `Matrix.specialOrthogonalGroup (Fin n) ℝ` is jointly Borel measurable. -/
scoped instance instMeasurableMul₂SpecialOrthogonalGroup :
    MeasurableMul₂ (Matrix.specialOrthogonalGroup (Fin n) ℝ) := ContinuousMul.measurableMul₂

/-- Inversion on `Matrix.specialOrthogonalGroup (Fin n) ℝ` is Borel measurable. -/
scoped instance instMeasurableInvSpecialOrthogonalGroup :
    MeasurableInv (Matrix.specialOrthogonalGroup (Fin n) ℝ) := ⟨continuous_inv.measurable⟩

/-- Subgroup inclusion homomorphism $\mathrm{SO}(n) \to \mathrm{O}(n)$. -/
@[expose] def specialOrthogonalToOrthogonal :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →* Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨⟨fun g ↦ ⟨g.val, g.property.1⟩, rfl⟩, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `MeasureTheory.specialOrthogonalToOrthogonal`. -/
theorem specialOrthogonalToOrthogonal_def (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    specialOrthogonalToOrthogonal n g = ⟨g.val, g.property.1⟩ := rfl

@[simp, grind =] theorem coe_specialOrthogonalToOrthogonal
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ((specialOrthogonalToOrthogonal n g : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = g := rfl

/-- `specialOrthogonalToOrthogonal n` is injective. -/
theorem specialOrthogonalToOrthogonal_injective :
    Function.Injective (specialOrthogonalToOrthogonal n) := fun _ _ h ↦
  Subtype.ext (congrArg (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → _) h)

/-- `specialOrthogonalToOrthogonal n` is continuous. -/
@[continuity, fun_prop] theorem continuous_specialOrthogonalToOrthogonal :
    Continuous (specialOrthogonalToOrthogonal n) := continuous_induced_rng.2 continuous_subtypeVal

/-- `specialOrthogonalToOrthogonal n` is Borel measurable. -/
@[fun_prop] theorem measurable_specialOrthogonalToOrthogonal :
    Measurable (specialOrthogonalToOrthogonal n) :=
  (continuous_specialOrthogonalToOrthogonal n).measurable
end SpecialOrthogonalHaar

section SpecialOrthogonalLin
variable {n : ℕ}

/-- Canonical orientation-preserving linear isometry equivalence of `EuclideanSpace ℝ (Fin n)`
associated with `g ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ`. -/
@[expose] def specialOrthogonalToLinearIsometryEquiv :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →*
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  orthToLinearIsometryEquiv.comp (specialOrthogonalToOrthogonal n)

/-- Definitional unfolding of `MeasureTheory.specialOrthogonalToLinearIsometryEquiv`. -/
theorem specialOrthogonalToLinearIsometryEquiv_def (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    specialOrthogonalToLinearIsometryEquiv g =
      orthToLinearIsometryEquiv (specialOrthogonalToOrthogonal n g) := rfl

@[simp, grind =] theorem specialOrthogonalToLinearIsometryEquiv_apply
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    specialOrthogonalToLinearIsometryEquiv g x =
      WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) :=
  orthToLinearIsometryEquiv_apply (specialOrthogonalToOrthogonal n g) x

/-- Continuity of `g ↦ (specialOrthogonalToLinearIsometryEquiv g).toContinuousLinearMap`. -/
@[continuity, fun_prop] theorem continuous_specialOrthogonalToLinearIsometryEquiv (n : ℕ) :
    Continuous fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      (specialOrthogonalToLinearIsometryEquiv g).toContinuousLinearMap :=
  (continuous_orthToLinearIsometryEquiv n).comp (continuous_specialOrthogonalToOrthogonal n)
end SpecialOrthogonalLin
end MeasureTheory

/-! ### 2. Bundled Euclidean Linear Grassmannian `EuclideanSpace.Grassmannian` -/

namespace EuclideanSpace

open scoped MeasureTheory

/-- The Euclidean linear Grassmannian $G(n, q)$ of $q$-dimensional linear subspaces of
`EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure Grassmannian (n q : ℕ) where
  /-- Underlying $q$-dimensional linear subspace of `EuclideanSpace ℝ (Fin n)`. -/
  toSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin n))
  /-- Dimension witness `Module.finrank ℝ toSubmodule = q`. -/
  finrank_eq : Module.finrank ℝ toSubmodule = q

namespace Grassmannian

section Basic

variable {n q : ℕ}

/-- `Grassmannian.toSubmodule` is injective. -/
theorem toSubmodule_injective (n q : ℕ) :
    Function.Injective (toSubmodule : Grassmannian n q → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
  fun _ _ ↦ Grassmannian.ext

/-- `Grassmannian n q` is a `SetLike` family of subsets of `EuclideanSpace ℝ (Fin n)`. -/
instance instSetLike (n q : ℕ) : SetLike (Grassmannian n q) (EuclideanSpace ℝ (Fin n)) where
  coe L := (L.toSubmodule : Set (EuclideanSpace ℝ (Fin n)))
  coe_injective := fun _ _ h ↦ Grassmannian.ext (SetLike.coe_injective h)

@[simp, grind =] theorem mem_toSubmodule (L : Grassmannian n q) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ L.toSubmodule ↔ x ∈ L := Iff.rfl

@[simp, grind =] theorem coe_toSubmodule (L : Grassmannian n q) :
    (L.toSubmodule : Set (EuclideanSpace ℝ (Fin n))) = (L : Set (EuclideanSpace ℝ (Fin n))) := rfl

@[simp] theorem finrank_toSubmodule (L : Grassmannian n q) : Module.finrank ℝ L.toSubmodule = q :=
  L.finrank_eq

/-- Every $L \in G(n, q)$ satisfies $q \le n$. -/
theorem le_dim (L : Grassmannian n q) : q ≤ n := by
  have h := Submodule.finrank_le L.toSubmodule; rwa [L.finrank_eq, finrank_euclideanSpace_fin] at h

/-- Standard coordinate $q$-plane in `Grassmannian n q`. -/
@[expose] def stdCoord (n q : ℕ) (hq : q ≤ n) : Grassmannian n q :=
  ⟨MeasureTheory.stdCoordSubspace n q hq, MeasureTheory.finrank_stdCoordSubspace n q hq⟩

/-- Definitional unfolding of `Grassmannian.stdCoord`. -/
theorem stdCoord_def (n q : ℕ) (hq : q ≤ n) : stdCoord n q hq =
    ⟨MeasureTheory.stdCoordSubspace n q hq, MeasureTheory.finrank_stdCoordSubspace n q hq⟩ := rfl

@[simp, grind =] theorem toSubmodule_stdCoord (n q : ℕ) (hq : q ≤ n) :
    (stdCoord n q hq).toSubmodule = MeasureTheory.stdCoordSubspace n q hq := rfl

/-- `Grassmannian n q` is nonempty if and only if `q ≤ n`. -/
@[simp] theorem nonempty_iff : Nonempty (Grassmannian n q) ↔ q ≤ n :=
  ⟨fun ⟨L⟩ ↦ L.le_dim, fun hq ↦ ⟨stdCoord n q hq⟩⟩

/-- Rank-zero Grassmannian `Grassmannian n 0` is a subsingleton (`{⊥}`). -/
theorem subsingleton_zero (n : ℕ) : Subsingleton (Grassmannian n 0) :=
  ⟨fun L₁ L₂ ↦ Grassmannian.ext <|
    (Submodule.finrank_eq_zero.mp L₁.finrank_eq).trans
        (Submodule.finrank_eq_zero.mp L₂.finrank_eq).symm⟩

/-- Top-rank Grassmannian `Grassmannian n n` is a subsingleton (`{⊤}`). -/
theorem subsingleton_self (n : ℕ) : Subsingleton (Grassmannian n n) :=
  ⟨fun L₁ L₂ ↦ Grassmannian.ext <|
    (Submodule.eq_top_of_finrank_eq (by rw [L₁.finrank_eq, finrank_euclideanSpace_fin])).trans
      (Submodule.eq_top_of_finrank_eq (by rw [L₂.finrank_eq, finrank_euclideanSpace_fin])).symm⟩

end Basic

/-! ### Orthogonal Projection Representation and Topology -/

section Projection
variable {n q : ℕ}

/-- Orthogonal projection continuous linear operator onto `L.toSubmodule`. -/
@[expose] def starProjection (L : Grassmannian n q) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := L.toSubmodule.starProjection

/-- Definitional unfolding of `Grassmannian.starProjection`. -/
theorem starProjection_def (L : Grassmannian n q) :
    L.starProjection = L.toSubmodule.starProjection := rfl

@[simp] theorem range_starProjection (L : Grassmannian n q) :
    LinearMap.range L.starProjection.toLinearMap = L.toSubmodule :=
  Submodule.range_starProjection L.toSubmodule

/-- `L.starProjection` lies in `projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q`. -/
theorem starProjection_mem_projectionGrassmannian (L : Grassmannian n q) :
    L.starProjection ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q :=
  MeasureTheory.starProjection_mem_projectionGrassmannian_iff.mpr L.finrank_eq

/-- Bundled orthogonal projection of `L` in
`MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q`. -/
@[expose] def toProjectionGrassmannian (L : Grassmannian n q) :
    MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q :=
  ⟨L.starProjection, L.starProjection_mem_projectionGrassmannian⟩

/-- Definitional unfolding of `Grassmannian.toProjectionGrassmannian`. -/
theorem toProjectionGrassmannian_def (L : Grassmannian n q) : L.toProjectionGrassmannian =
    ⟨L.starProjection, L.starProjection_mem_projectionGrassmannian⟩ := rfl

@[simp, grind =] theorem coe_toProjectionGrassmannian (L : Grassmannian n q) :
    (L.toProjectionGrassmannian :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = L.starProjection := rfl

@[simp] theorem toProjectionGrassmannian_stdCoord (n q : ℕ) (hq : q ≤ n) :
    (stdCoord n q hq).toProjectionGrassmannian = MeasureTheory.stdCoordProj n q hq :=
  Subtype.ext (MeasureTheory.coe_stdCoordProj n q hq).symm
end Projection

section Topology
variable (n q : ℕ)

/-- Canonical bijection `Grassmannian n q ≃ projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q`. -/
@[expose] def equivProjectionGrassmannian :
    Grassmannian n q ≃ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q where
  toFun := toProjectionGrassmannian
  invFun P := ⟨LinearMap.range P.val.toLinearMap,
    MeasureTheory.finrank_range_of_mem_projectionGrassmannian P.property⟩
  left_inv L := Grassmannian.ext (Submodule.range_starProjection L.toSubmodule)
  right_inv P := Subtype.ext
    (MeasureTheory.starProjection_range_eq_self_of_mem_projectionGrassmannian P.property)

@[simp, grind =] theorem equivProjectionGrassmannian_apply (L : Grassmannian n q) :
    equivProjectionGrassmannian n q L = L.toProjectionGrassmannian := rfl

@[simp, grind =] theorem toSubmodule_equivProjectionGrassmannian_symm_apply
    (P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q) :
    ((equivProjectionGrassmannian n q).symm P).toSubmodule =
        LinearMap.range P.val.toLinearMap := rfl

/-- Operator-norm metric space structure on `Grassmannian n q`, induced via
`toProjectionGrassmannian`. -/
instance instMetricSpace : MetricSpace (Grassmannian n q) :=
  MetricSpace.induced toProjectionGrassmannian (equivProjectionGrassmannian n q).injective
    inferInstance

/-- Distance in `Grassmannian n q` is the operator-norm distance between orthogonal projections. -/
theorem dist_eq {n q : ℕ} (L₁ L₂ : Grassmannian n q) :
    dist L₁ L₂ = ‖L₁.starProjection - L₂.starProjection‖ :=
  dist_eq_norm L₁.starProjection L₂.starProjection

/-- `toProjectionGrassmannian` is continuous. -/
@[continuity, fun_prop] theorem continuous_toProjectionGrassmannian :
    Continuous (toProjectionGrassmannian :
      Grassmannian n q → MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q) :=
  continuous_induced_dom

/-- `starProjection` is continuous into bounded operators. -/
@[continuity, fun_prop] theorem continuous_starProjection :
    Continuous (starProjection :
      Grassmannian n q → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  continuous_subtypeVal.comp (continuous_toProjectionGrassmannian n q)

/-- Homeomorphism `Grassmannian n q ≃ₜ projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q`. -/
@[expose] def homeomorphProjectionGrassmannian :
    Grassmannian n q ≃ₜ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q where
  toEquiv := equivProjectionGrassmannian n q
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 <|
    continuous_id.congr fun P ↦ ((equivProjectionGrassmannian n q).apply_symm_apply P).symm

@[simp, grind =] theorem coe_homeomorphProjectionGrassmannian :
    ⇑(homeomorphProjectionGrassmannian n q) = toProjectionGrassmannian := rfl

/-- `Grassmannian n q` is compact. -/
instance instCompactSpace : CompactSpace (Grassmannian n q) :=
  have := isCompact_iff_compactSpace.mp
    (MeasureTheory.isCompact_projectionGrassmannian (E := EuclideanSpace ℝ (Fin n)) (k := q))
  (homeomorphProjectionGrassmannian n q).symm.compactSpace

/-- `Grassmannian n q` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology (Grassmannian n q) :=
  (homeomorphProjectionGrassmannian n q).secondCountableTopology

/-- Canonical Borel measurable space on `Grassmannian n q`. -/
instance instMeasurableSpace : MeasurableSpace (Grassmannian n q) := borel (Grassmannian n q)

/-- `Grassmannian n q` is a `BorelSpace`. -/
instance instBorelSpace : BorelSpace (Grassmannian n q) := ⟨rfl⟩

/-- Borel measurable equivalence between `Grassmannian n q` and
`MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q`. -/
@[expose] def measurableEquivProjectionGrassmannian :
    Grassmannian n q ≃ᵐ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q :=
  (homeomorphProjectionGrassmannian n q).toMeasurableEquiv

@[simp, grind =] theorem coe_measurableEquivProjectionGrassmannian :
    ⇑(measurableEquivProjectionGrassmannian n q) = toProjectionGrassmannian := rfl

/-- `toProjectionGrassmannian` is Borel measurable. -/
@[fun_prop] theorem measurable_toProjectionGrassmannian :
    Measurable (toProjectionGrassmannian :
      Grassmannian n q → MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q) :=
  (continuous_toProjectionGrassmannian n q).measurable

/-- `starProjection` is Borel measurable. -/
@[fun_prop] theorem measurable_starProjection :
    Measurable (starProjection :
      Grassmannian n q → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (continuous_starProjection n q).measurable

/-- Planar lines `Grassmannian 2 1` form a nontrivial Grassmannian. -/
instance instNontrivialTwoOne : Nontrivial (Grassmannian 2 1) :=
  have := MeasureTheory.nontrivial_projectionGrassmannian_fin_two_one
  (equivProjectionGrassmannian 2 1).symm.injective.nontrivial
end Topology

/-! ### Orthogonal Complementation and Group Actions -/

section Actions
private lemma starProjection_apply_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (x : E) : W.starProjection x ∈ W :=
  (Submodule.range_starProjection W).le (LinearMap.mem_range_self W.starProjection.toLinearMap x)

private lemma starProjection_map_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (φ : F →ₗᵢ[ℝ] E) (W : Submodule ℝ F) : (W.map φ.toLinearMap).starProjection =
      φ.toContinuousLinearMap.comp (W.starProjection.comp φ.toContinuousLinearMap.adjoint) := by
  let Φ : F →L[ℝ] E := φ.toContinuousLinearMap
  refine ContinuousLinearMap.ext fun x ↦ Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨W.starProjection (Φ.adjoint x), starProjection_apply_mem W _, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩; change ⟪x - Φ (W.starProjection (Φ.adjoint x)), Φ w⟫_ℝ = 0
  have hadj : ⟪x, Φ w⟫_ℝ = ⟪Φ.adjoint x, w⟫_ℝ := by
    rw [real_inner_comm, Φ.adjoint_inner_left w x, real_inner_comm]
  rw [inner_sub_left, hadj, show ⟪Φ (W.starProjection (Φ.adjoint x)), Φ w⟫_ℝ =
      ⟪W.starProjection (Φ.adjoint x), w⟫_ℝ from φ.inner_map_map _ _,
    ← inner_sub_left, real_inner_comm]
  exact (Submodule.mem_orthogonal W _).mp (Submodule.sub_starProjection_mem_orthogonal _) w hw

private lemma starProjection_map_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (U : F ≃ₗᵢ[ℝ] E) (W : Submodule ℝ F) : (W.map U.toLinearMap).starProjection =
      U.toContinuousLinearMap.comp (W.starProjection.comp U.symm.toContinuousLinearMap) := by
  have h := starProjection_map_linearIsometry U.toLinearIsometry W
  have hadj : U.toLinearIsometry.toContinuousLinearMap.adjoint = U.symm.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪x, U y⟫_ℝ = ⟪U.symm x, y⟫_ℝ
    rw [real_inner_comm, U.inner_map_eq_flip, real_inner_comm]
  rwa [hadj] at h

private lemma map_orthogonal_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (W : Submodule ℝ E) : (W.map U.toLinearMap)ᗮ = Wᗮ.map U.toLinearMap := by
  ext y; simp only [Submodule.mem_orthogonal, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨U.symm y, fun w hw ↦ ?_, U.apply_symm_apply y⟩, ?_⟩
  · rw [← U.inner_map_map w (U.symm y), U.apply_symm_apply]; exact hy (U w) ⟨w, hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩; change ⟪U w, U x⟫_ℝ = 0; rw [U.inner_map_map]; exact hx w hw

private lemma finrank_orthogonal_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ Wᗮ = n - Module.finrank ℝ W := by
  have h := Submodule.finrank_add_finrank_orthogonal W; rw [finrank_euclideanSpace_fin] at h; omega
variable {n q : ℕ}

/-- Orthogonal complement homeomorphism $G(n, q) \simeq_{\mathrm{top}} G(n, n - q)$ sending
$L \mapsto L^\perp$. -/
@[expose] def orthComplEquiv (hq : q ≤ n) : Grassmannian n q ≃ₜ Grassmannian n (n - q) where
  toFun L := ⟨L.toSubmoduleᗮ, by
    have h := Submodule.finrank_add_finrank_orthogonal L.toSubmodule
    rw [finrank_euclideanSpace_fin, L.finrank_eq] at h; omega⟩
  invFun L := ⟨L.toSubmoduleᗮ, by
    have h := Submodule.finrank_add_finrank_orthogonal L.toSubmodule
    rw [finrank_euclideanSpace_fin, L.finrank_eq] at h; omega⟩
  left_inv L := Grassmannian.ext (Submodule.orthogonal_orthogonal L.toSubmodule)
  right_inv L := Grassmannian.ext (Submodule.orthogonal_orthogonal L.toSubmodule)
  continuous_toFun := continuous_induced_rng.2 <| continuous_induced_rng.2 <|
    (continuous_const.sub (continuous_starProjection n q)).congr fun L ↦
      ContinuousLinearMap.starProjection_orthCompl L.toSubmodule
  continuous_invFun := continuous_induced_rng.2 <| continuous_induced_rng.2 <|
    (continuous_const.sub (continuous_starProjection n (n - q))).congr fun L ↦
      ContinuousLinearMap.starProjection_orthCompl L.toSubmodule

@[simp, grind =] theorem toSubmodule_orthComplEquiv (hq : q ≤ n) (L : Grassmannian n q) :
    (orthComplEquiv hq L).toSubmodule = L.toSubmoduleᗮ := rfl

@[simp] theorem starProjection_orthComplEquiv (hq : q ≤ n) (L : Grassmannian n q) :
    (orthComplEquiv hq L).starProjection = L.starProjection.orthCompl :=
  (ContinuousLinearMap.starProjection_orthCompl L.toSubmodule).symm

theorem toProjectionGrassmannian_orthComplEquiv (hq : q ≤ n) (L : Grassmannian n q) :
    (orthComplEquiv hq L).toProjectionGrassmannian =
      MeasureTheory.orthComplProjEquiv n q hq L.toProjectionGrassmannian :=
  Subtype.ext (starProjection_orthComplEquiv hq L)

/-- Homeomorphism of `Grassmannian n q` induced by a linear isometry equivalence `U`. -/
def mapLinearIsometryEquiv (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Grassmannian n q ≃ₜ Grassmannian n q where
  toFun L := ⟨L.toSubmodule.map U.toLinearMap,
    (LinearEquiv.finrank_map_eq U.toLinearEquiv L.toSubmodule).trans L.finrank_eq⟩
  invFun L := ⟨L.toSubmodule.map U.symm.toLinearMap,
    (LinearEquiv.finrank_map_eq U.symm.toLinearEquiv L.toSubmodule).trans L.finrank_eq⟩
  left_inv L := Grassmannian.ext <| by ext x; simp
  right_inv L := Grassmannian.ext <| by ext x; simp
  continuous_toFun := continuous_induced_rng.2 <| continuous_induced_rng.2 <|
    (continuous_const.mul ((continuous_starProjection n q).mul continuous_const)).congr fun L ↦
      (starProjection_map_linearIsometryEquiv U L.toSubmodule).symm
  continuous_invFun := continuous_induced_rng.2 <| continuous_induced_rng.2 <|
    (continuous_const.mul ((continuous_starProjection n q).mul continuous_const)).congr fun L ↦
      (starProjection_map_linearIsometryEquiv U.symm L.toSubmodule).symm

@[simp, grind =] theorem toSubmodule_mapLinearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (L : Grassmannian n q) :
    (mapLinearIsometryEquiv U L).toSubmodule = L.toSubmodule.map U.toLinearMap := rfl.symm

@[simp, grind =] theorem mapLinearIsometryEquiv_symm
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (mapLinearIsometryEquiv (q := q) U).symm = mapLinearIsometryEquiv U.symm := rfl.symm

/-- Canonical action of `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` on `Grassmannian n q`. -/
@[expose] def orthAct (Q : Matrix.orthogonalGroup (Fin n) ℝ) (L : Grassmannian n q) :
    Grassmannian n q := mapLinearIsometryEquiv (MeasureTheory.orthToLinearIsometryEquiv Q) L

/-- Definitional unfolding of `Grassmannian.orthAct`. -/
theorem orthAct_def (Q : Matrix.orthogonalGroup (Fin n) ℝ) (L : Grassmannian n q) :
    orthAct Q L = mapLinearIsometryEquiv (MeasureTheory.orthToLinearIsometryEquiv Q) L := rfl

@[simp, grind =] theorem toSubmodule_orthAct (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) : (orthAct Q L).toSubmodule =
      L.toSubmodule.map (MeasureTheory.orthToLinearIsometryEquiv Q).toLinearMap := rfl.symm

@[simp, grind =] theorem toProjectionGrassmannian_orthAct (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) : (orthAct Q L).toProjectionGrassmannian =
      MeasureTheory.orthConjProj Q L.toProjectionGrassmannian :=
  Subtype.ext (starProjection_map_linearIsometryEquiv _ L.toSubmodule)

@[simp, grind =] theorem orthAct_one (L : Grassmannian n q) :
    orthAct (1 : Matrix.orthogonalGroup (Fin n) ℝ) L = L :=
  (equivProjectionGrassmannian n q).injective (by simp)

@[simp, grind =] theorem orthAct_mul (Q₁ Q₂ : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) : orthAct (Q₁ * Q₂) L = orthAct Q₁ (orthAct Q₂ L) :=
  (equivProjectionGrassmannian n q).injective (by simp)

/-- `MulAction` of `Matrix.orthogonalGroup (Fin n) ℝ` on `Grassmannian n q`. -/
instance instMulActionOrthogonalGroup (n q : ℕ) :
    MulAction (Matrix.orthogonalGroup (Fin n) ℝ) (Grassmannian n q) :=
  { smul := orthAct, one_smul := orthAct_one, mul_smul := orthAct_mul }

/-- $\mathrm{O}(n)$-equivariance of `orthComplEquiv`. -/
theorem orthComplEquiv_orthAct (hq : q ≤ n) (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) : orthComplEquiv hq (orthAct Q L) = orthAct Q (orthComplEquiv hq L) :=
  Grassmannian.ext (map_orthogonal_linearIsometryEquiv _ L.toSubmodule)

/-- Joint continuity of `(Q, L) ↦ orthAct Q L`. -/
@[continuity, fun_prop] theorem continuous_orthAct (n q : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × Grassmannian n q ↦ orthAct p.1 p.2 :=
  continuous_induced_rng.2 <|
    ((MeasureTheory.continuous_orthConjProj n q).comp
      (continuous_fst.prodMk ((continuous_toProjectionGrassmannian n q).comp continuous_snd))).congr
      fun p ↦ (toProjectionGrassmannian_orthAct p.1 p.2).symm

/-- Joint Borel measurability of `(Q, L) ↦ orthAct Q L`. -/
@[fun_prop] theorem measurable_orthAct (n q : ℕ) :
    Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ × Grassmannian n q ↦ orthAct p.1 p.2 :=
  (continuous_orthAct n q).measurable

private lemma measurable_orthAct_right (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Measurable (orthAct Q : Grassmannian n q → Grassmannian n q) :=
  ((continuous_orthAct n q).comp (continuous_const.prodMk continuous_id)).measurable

private lemma measurable_orthAct_left (L : Grassmannian n q) :
    Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthAct Q L :=
  ((continuous_orthAct n q).comp (continuous_id.prodMk continuous_const)).measurable

/-- Transitivity of $\mathrm{O}(n)$ on `Grassmannian n q`. -/
theorem exists_orthAct_eq (L₁ L₂ : Grassmannian n q) :
    ∃ Q : Matrix.orthogonalGroup (Fin n) ℝ, orthAct Q L₁ = L₂ :=
  let ⟨Q, hQ⟩ :=
    MeasureTheory.exists_orthConjProj_eq L₁.toProjectionGrassmannian L₂.toProjectionGrassmannian
  ⟨Q, (equivProjectionGrassmannian n q).injective (by simpa using hQ)⟩

/-- Canonical rotation action of `g ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ` on
`Grassmannian n q`. -/
@[expose] def rotAct (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (L : Grassmannian n q) :
    Grassmannian n q := orthAct (MeasureTheory.specialOrthogonalToOrthogonal n g) L

/-- Definitional unfolding of `Grassmannian.rotAct`. -/
theorem rotAct_def (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (L : Grassmannian n q) :
    rotAct g L = orthAct (MeasureTheory.specialOrthogonalToOrthogonal n g) L := rfl

@[simp, grind =] theorem toSubmodule_rotAct (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) : (rotAct g L).toSubmodule =
      L.toSubmodule.map (MeasureTheory.specialOrthogonalToLinearIsometryEquiv g).toLinearMap :=
  rfl.symm

@[simp, grind =] theorem rotAct_one (L : Grassmannian n q) :
    rotAct (1 : Matrix.specialOrthogonalGroup (Fin n) ℝ) L = L := by
  rw [rotAct_def, map_one, orthAct_one]

@[simp, grind =] theorem rotAct_mul (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) : rotAct (g₁ * g₂) L = rotAct g₁ (rotAct g₂ L) := by
  rw [rotAct_def, map_mul, orthAct_mul]; rfl

/-- `MulAction` of `Matrix.specialOrthogonalGroup (Fin n) ℝ` on `Grassmannian n q`. -/
instance instMulActionSpecialOrthogonalGroup (n q : ℕ) :
    MulAction (Matrix.specialOrthogonalGroup (Fin n) ℝ) (Grassmannian n q) :=
  { smul := rotAct, one_smul := rotAct_one, mul_smul := rotAct_mul }

/-- $\mathrm{SO}(n)$-equivariance of `orthComplEquiv`. -/
theorem orthComplEquiv_rotAct (hq : q ≤ n) (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) : orthComplEquiv hq (rotAct g L) = rotAct g (orthComplEquiv hq L) :=
  orthComplEquiv_orthAct hq _ L

/-- Joint continuity of `(g, L) ↦ rotAct g L`. -/
@[continuity, fun_prop] theorem continuous_rotAct (n q : ℕ) :
    Continuous fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × Grassmannian n q ↦
      rotAct p.1 p.2 := (continuous_orthAct n q).comp
    (((MeasureTheory.continuous_specialOrthogonalToOrthogonal n).comp continuous_fst).prodMk
      continuous_snd)

/-- Joint Borel measurability of `(g, L) ↦ rotAct g L`. -/
@[fun_prop] theorem measurable_rotAct (n q : ℕ) :
    Measurable fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ × Grassmannian n q ↦
      rotAct p.1 p.2 := (continuous_rotAct n q).measurable

private lemma exists_reflection_fixing_of_unit (L : Grassmannian n q)
    {v : EuclideanSpace ℝ (Fin n)} (hv_norm : ‖v‖ = 1)
    (hv_mem : v ∈ L.toSubmodule ∨ v ∈ L.toSubmoduleᗮ) :
    ∃ R : Matrix.orthogonalGroup (Fin n) ℝ,
      (R : Matrix (Fin n) (Fin n) ℝ).det = -1 ∧ orthAct R L = L := by
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h := real_inner_self_eq_norm_sq v
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hv_norm, one_pow] at h
  have hc : (2 : ℝ) * (v.ofLp ⬝ᵥ v.ofLp) = 2 := by rw [hv_dot]; norm_num
  let R : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨TauCeti.reflectionMatrix v.ofLp 2, TauCeti.reflectionMatrix_mem_orthogonalGroup hc⟩
  refine ⟨R, TauCeti.det_reflectionMatrix hc, Grassmannian.ext ?_⟩
  change L.toSubmodule.map (MeasureTheory.orthToLinearIsometryEquiv R).toLinearMap = L.toSubmodule
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (LinearEquiv.finrank_map_eq (MeasureTheory.orthToLinearIsometryEquiv R).toLinearEquiv _)
  rintro _ ⟨x, hx, rfl⟩
  have hRx : MeasureTheory.orthToLinearIsometryEquiv R x = x - (2 * ⟪v, x⟫_ℝ) • v := by
    rw [MeasureTheory.orthToLinearIsometryEquiv_apply]; apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [TauCeti.reflectionMatrix_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
  change MeasureTheory.orthToLinearIsometryEquiv R x ∈ L.toSubmodule; rw [hRx]
  rcases hv_mem with hvL | hvO
  · exact L.toSubmodule.sub_mem hx (L.toSubmodule.smul_mem _ hvL)
  · have h0 : ⟪v, x⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal L.toSubmodule v).mp hvO x hx
    simpa [h0] using hx

/-- Transitivity of $\mathrm{SO}(n)$ on `Grassmannian n q` for $2 \le n$. -/
theorem exists_rotAct_eq (hn : 2 ≤ n) (L₁ L₂ : Grassmannian n q) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, rotAct g L₁ = L₂ := by
  obtain ⟨Q, hQ⟩ := exists_orthAct_eq L₁ L₂
  have hdet_sq : (Q : Matrix (Fin n) (Fin n) ℝ).det * (Q : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.property)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases mul_self_eq_one_iff.1 hdet_sq with hdet | hdet
  · exact ⟨⟨Q.val, Q.property, hdet⟩, hQ⟩
  · have hq : q ≤ n := L₁.le_dim
    have hv_exists : ∃ v : EuclideanSpace ℝ (Fin n),
        ‖v‖ = 1 ∧ (v ∈ L₁.toSubmodule ∨ v ∈ L₁.toSubmoduleᗮ) := by
      rcases (by omega : 1 ≤ q ∨ 1 ≤ n - q) with hq1 | hnq1
      · let b := stdOrthonormalBasis ℝ L₁.toSubmodule; have hdim := L₁.finrank_eq
        exact ⟨(b ⟨0, by omega⟩).val, b.orthonormal.1 _, Or.inl (b _).property⟩
      · let b := stdOrthonormalBasis ℝ L₁.toSubmoduleᗮ
        have horth : Module.finrank ℝ L₁.toSubmoduleᗮ = n - q := by
          rw [finrank_orthogonal_eq, L₁.finrank_eq]
        exact ⟨(b ⟨0, by omega⟩).val, b.orthonormal.1 _, Or.inr (b _).property⟩
    obtain ⟨v, hv_norm, hv_mem⟩ := hv_exists
    obtain ⟨R, hR_det, hR_fix⟩ := exists_reflection_fixing_of_unit L₁ hv_norm hv_mem
    have hQR_det : ((Q * R : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det =
        1 := by change (Q.val * R.val).det = 1; rw [Matrix.det_mul, hdet, hR_det]; norm_num
    exact ⟨⟨(Q * R).val, (Q * R).property, hQR_det⟩, by
      change orthAct (Q * R) L₁ = L₂
      rw [orthAct_mul, hR_fix, hQ]⟩
end Actions

/-! ### Canonical Invariant Probability Measure on `Grassmannian n q` -/

section Measure
variable {n q : ℕ}

/-- Canonical $\mathrm{O}(n)$-invariant Haar probability measure on `Grassmannian n q`. -/
@[expose] def probMeasure (n q : ℕ) (hq : q ≤ n) : Measure (Grassmannian n q) :=
  (MeasureTheory.grassmannianMeasure n q hq).map (measurableEquivProjectionGrassmannian n q).symm

/-- Definitional unfolding of `Grassmannian.probMeasure`. -/
theorem probMeasure_def (n q : ℕ) (hq : q ≤ n) : probMeasure n q hq =
    (MeasureTheory.grassmannianMeasure n q hq).map
      (measurableEquivProjectionGrassmannian n q).symm := rfl

/-- `probMeasure n q hq` is a probability measure. -/
instance instIsProbabilityMeasureProbMeasure (n q : ℕ) (hq : q ≤ n) :
    IsProbabilityMeasure (probMeasure n q hq) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- `probMeasure n q hq` equals the $\mathrm{O}(n)$-orbit pushforward of
`orthogonalHaarProbMeasure n` through any basepoint `L₀`. -/
theorem probMeasure_eq_map_orthogonalHaarProbMeasure (hq : q ≤ n) (L₀ : Grassmannian n q) :
    probMeasure n q hq =
      (MeasureTheory.orthogonalHaarProbMeasure n).map (fun Q ↦ orthAct Q L₀) := by
  obtain ⟨R, rfl⟩ := exists_orthAct_eq (stdCoord n q hq) L₀
  rw [probMeasure_def, MeasureTheory.grassmannianMeasure_def,
    Measure.map_map (by fun_prop) (MeasureTheory.measurable_orthConjProj_left _)]
  have hstd : (⇑(measurableEquivProjectionGrassmannian n q).symm ∘
      fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        MeasureTheory.orthConjProj Q (MeasureTheory.stdCoordProj n q hq)) =
      fun Q ↦ orthAct Q (stdCoord n q hq) := by
    funext Q; apply (measurableEquivProjectionGrassmannian n q).injective
    rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply,
      coe_measurableEquivProjectionGrassmannian, toProjectionGrassmannian_orthAct,
      toProjectionGrassmannian_stdCoord]
  rw [hstd, show (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      orthAct Q (orthAct R (stdCoord n q hq))) =
      (fun Q ↦ orthAct Q (stdCoord n q hq)) ∘ (· * R) from funext fun Q ↦ (orthAct_mul Q R _).symm,
    ← Measure.map_map (measurable_orthAct_left _) (measurable_mul_const R),
    MeasureTheory.map_mul_right_eq_self]

/-- `orthAct Q` preserves `probMeasure n q hq` for every `Q ∈ O(n)`. -/
theorem measurePreserving_orthAct (hq : q ≤ n) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (orthAct Q) (probMeasure n q hq) (probMeasure n q hq) where
  measurable := measurable_orthAct_right Q
  map_eq := by
    let L₀ := stdCoord n q hq
    rw [probMeasure_eq_map_orthogonalHaarProbMeasure hq L₀,
      Measure.map_map (measurable_orthAct_right Q) (measurable_orthAct_left L₀),
      show orthAct Q ∘ (fun R ↦ orthAct R L₀) = (fun R ↦ orthAct R L₀) ∘ (Q * ·) from
        funext fun R ↦ (orthAct_mul Q R L₀).symm,
      ← Measure.map_map (measurable_orthAct_left L₀) (measurable_const_mul Q),
      MeasureTheory.map_mul_left_eq_self]

/-- `rotAct g` preserves `probMeasure n q hq` for every `g ∈ SO(n)`. -/
theorem measurePreserving_rotAct (hq : q ≤ n) (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (rotAct g) (probMeasure n q hq) (probMeasure n q hq) :=
  measurePreserving_orthAct hq (MeasureTheory.specialOrthogonalToOrthogonal n g)

/-- Every linear isometry equivalence `U` of `EuclideanSpace ℝ (Fin n)` preserves
`probMeasure n q hq`. -/
theorem measurePreserving_mapLinearIsometryEquiv (hq : q ≤ n)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (mapLinearIsometryEquiv U) (probMeasure n q hq) (probMeasure n q hq) :=
  let ⟨Q, hQ⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective n U
  hQ ▸ measurePreserving_orthAct hq Q

/-- Orthogonal complementation `orthComplEquiv hq` preserves `probMeasure`. -/
theorem measurePreserving_orthComplEquiv (hq : q ≤ n) :
    MeasurePreserving (orthComplEquiv hq)
      (probMeasure n q hq) (probMeasure n (n - q) (Nat.sub_le n q)) where
  measurable := by fun_prop
  map_eq := by
    let e₁ := measurableEquivProjectionGrassmannian n q
    let e₂ := measurableEquivProjectionGrassmannian n (n - q)
    have hcomm : orthComplEquiv hq ∘ ⇑e₁.symm =
        ⇑e₂.symm ∘ MeasureTheory.orthComplProjEquiv n q hq := by
      funext P; apply e₂.injective
      rw [Function.comp_apply, Function.comp_apply, MeasurableEquiv.apply_symm_apply,
        coe_measurableEquivProjectionGrassmannian, toProjectionGrassmannian_orthComplEquiv,
        ← coe_measurableEquivProjectionGrassmannian, MeasurableEquiv.apply_symm_apply]
    rw [probMeasure_def, probMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), hcomm,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      (MeasureTheory.measurePreserving_orthComplProj n q hq).map_eq]

/-- Uniqueness under $\mathrm{O}(n)$: any $\mathrm{O}(n)$-invariant probability measure on
`Grassmannian n q` equals `probMeasure n q hq`. -/
theorem eq_probMeasure_of_orthInvariant (hq : q ≤ n)
    (μ : Measure (Grassmannian n q)) [IsProbabilityMeasure μ]
    (hinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, μ.map (orthAct Q) = μ) :
    μ = probMeasure n q hq := by
  let e := measurableEquivProjectionGrassmannian n q
  have : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have hmap : μ.map e = MeasureTheory.grassmannianMeasure n q hq := by
    refine MeasureTheory.eq_grassmannianMeasure_of_orthInvariant n q hq (μ.map e) fun Q ↦ ?_
    rw [Measure.map_map (MeasureTheory.measurable_orthConjProj_right Q) e.measurable,
      show MeasureTheory.orthConjProj Q ∘ ⇑e = ⇑e ∘ orthAct Q from
        funext fun L ↦ (toProjectionGrassmannian_orthAct Q L).symm,
      ← Measure.map_map e.measurable (measurable_orthAct_right Q), hinv Q]
  calc μ = (μ.map e).map e.symm := by rw [Measure.map_map (by fun_prop) (by fun_prop)]; simp
    _ = probMeasure n q hq := by rw [hmap, probMeasure_def]

private lemma eq_map_haarProb_of_rotInvariant
    (hn : 2 ≤ n) (L₀ : Grassmannian n q) (μ : Measure (Grassmannian n q)) [IsProbabilityMeasure μ]
    (hinv : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, μ.map (rotAct g) = μ) :
    μ = (TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)).map (fun g ↦ rotAct g L₀) := by
  let γ := TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)
  ext s hs; let ind : Grassmannian n q → ℝ≥0∞ := s.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hind : Measurable ind := measurable_const.indicator hs
  let F : Matrix.specialOrthogonalGroup (Fin n) ℝ × Grassmannian n q → ℝ≥0∞ :=
    fun p ↦ ind (rotAct p.1 p.2)
  have hF : Measurable F := hind.comp (measurable_rotAct n q)
  have hm_l : Measurable fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ rotAct g L₀ :=
    ((continuous_rotAct n q).comp (continuous_id.prodMk continuous_const)).measurable
  have hLHS : ∫⁻ g, ∫⁻ L, F (g, L) ∂μ ∂γ = μ s := by
    have hinner : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, ∫⁻ L, F (g, L) ∂μ = μ s :=
      fun g ↦ by
        have hmr : Measurable (rotAct g : Grassmannian n q → Grassmannian n q) :=
          ((continuous_rotAct n q).comp (continuous_const.prodMk continuous_id)).measurable
        change ∫⁻ L, ind (rotAct g L) ∂μ = μ s
        rw [← lintegral_map hind hmr, hinv g]; exact lintegral_indicator_one hs
    simp_rw [hinner]; simp [γ]
  have hRHS : ∫⁻ L, ∫⁻ g, F (g, L) ∂γ ∂μ = (γ.map (fun g ↦ rotAct g L₀)) s := by
    have hinner : ∀ L : Grassmannian n q,
        ∫⁻ g, F (g, L) ∂γ = (γ.map (fun g ↦ rotAct g L₀)) s := fun L ↦ by
      obtain ⟨r, rfl⟩ := exists_rotAct_eq hn L₀ L
      change ∫⁻ g, ind (rotAct g (rotAct r L₀)) ∂γ = _; simp_rw [← rotAct_mul]
      rw [MeasureTheory.lintegral_mul_right_eq_self (fun g ↦ ind (rotAct g L₀)) r,
        ← lintegral_map hind hm_l]; exact lintegral_indicator_one hs
    simp_rw [hinner]; simp
  have hfub := (lintegral_prod (μ := γ) (ν := μ) F hF.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := μ) F hF.aemeasurable)
  rw [hLHS, hRHS] at hfub; exact hfub

/-- For $2 \le n$ and $q \le n$, `probMeasure n q hq` coincides with the pushforward of
`TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)` along `g ↦ rotAct g L₀` for any
basepoint `L₀`. -/
theorem probMeasure_eq_map_haarProb
    (hn : 2 ≤ n) (hq : q ≤ n) (L₀ : Grassmannian n q) : probMeasure n q hq =
      (TauCeti.haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ)).map (fun g ↦ rotAct g L₀) :=
  eq_map_haarProb_of_rotInvariant hn L₀ (probMeasure n q hq)
    fun g ↦ (measurePreserving_rotAct hq g).map_eq

/-- Uniqueness under $\mathrm{SO}(n)$: for $2 \le n$ and $q \le n$, any $\mathrm{SO}(n)$-invariant
probability measure on `Grassmannian n q` equals `probMeasure n q hq`. -/
theorem eq_probMeasure_of_rotInvariant (hn : 2 ≤ n) (hq : q ≤ n)
    (μ : Measure (Grassmannian n q)) [IsProbabilityMeasure μ]
    (hinv : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, μ.map (rotAct g) = μ) :
    μ = probMeasure n q hq :=
  (eq_map_haarProb_of_rotInvariant hn (stdCoord n q hq) μ hinv).trans
    (probMeasure_eq_map_haarProb hn hq (stdCoord n q hq)).symm

end Measure

end Grassmannian

end EuclideanSpace

end
