module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.Topology.Algebra.GaloisActionSymplectic.Similitude

import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basis

/-!
# Conformal Bilinear Maps, Lagrangian Grassmannians, and Conformal Symplectic Bases

This module develops coordinate-free conformal linear maps between bilinear spaces, transverse pairs
of Lagrangian submodules, the bundled Lagrangian Grassmannian `LagrangianGrassmannian ω` with its
group actions and transitive symplectic symmetry over fields, and conformal symplectic bases adapted
to transverse Lagrangian decompositions, building directly on `CotangentLagrangian`, `Similitude`,
and `TauCeti.LinearAlgebra.BilinearForm.Isometry`.

## Main declarations

- `LinearMap.BilinForm.IsConformalMap`, `LinearMap.BilinForm.isConformalMap_self_iff`,
  `LinearMap.BilinForm.IsConformalMap.map_orthogonal`,
  `LinearMap.BilinForm.IsConformalMap.isLagrangian_map_iff`,
  `LinearMap.BilinForm.orthogonal_units_smul`: heterogeneous conformal linear maps, bridge to
  `IsSimilitudeWith`, multiplier uniqueness, and orthogonal/Lagrangian invariance.
- `LinearMap.BilinForm.AreTransverseLagrangians`,
  `LinearMap.BilinForm.areTransverseLagrangians_cotangent`,
  `LinearMap.BilinForm.areTransverseLagrangians_iff_disjoint`,
  `LinearMap.BilinForm.exists_areTransverseLagrangians`,
  `LinearMap.BilinForm.transversePairingEquiv`, `LinearMap.BilinForm.transverseCotangentEquiv`:
  transverse Lagrangians, cotangent splitting, complement existence, and `L₁ × L₁* ≃ₗ[F] V`.
- `LagrangianGrassmannian`, `LagrangianGrassmannian.conformalRescaleEquiv`,
  `LagrangianGrassmannian.conformalMapEquiv`, `LagrangianGrassmannian.cotangentZeroPoint`,
  `LagrangianGrassmannian.cotangentFiberPoint`,
  `LagrangianGrassmannian.exists_mem_isometryGroup_map_lagrangian_eq`,
  `LagrangianGrassmannian.isPretransitive_isometryGroup_lagrangianGrassmannian`,
  `LagrangianGrassmannian.isPretransitive_similitudeAutSubgroup_lagrangianGrassmannian`: bundled
  Lagrangian Grassmannian, conformal equivalences, group actions, basepoints, and transitivity.
- `LinearMap.BilinForm.IsConformalSymplecticBasis`,
  `LinearMap.BilinForm.isConformalSymplecticBasis_iff_toMatrix_eq`,
  `LinearMap.BilinForm.transverseCSBasis`,
  `LinearMap.BilinForm.exists_conformalSymplecticBasis_of_transverse`: conformal symplectic bases,
  Gram-matrix characterization via `Matrix.J`, adapted transverse basis construction, and witnesses.
-/

@[expose] public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open PaperLib.LinearMap.BilinForm
open PaperLib.LinearMap.BilinForm (IsIsotropic IsCoisotropic IsLagrangian
  isIsotropic_iff_le isCoisotropic_iff_le isLagrangian_iff_orthogonal_eq isIsotropic_span_iff
  cotangent cotangent_apply cotangentZeroSection cotangentZeroSection_def
  mem_cotangentZeroSection_iff isLagrangian_cotangentZeroSection
  cotangentFiber cotangentFiber_def mem_cotangentFiber_iff isLagrangian_cotangentFiber)

/-! ### 1. Heterogeneous Conformal Bilinear Maps and Unit Rescaling -/

section ConformalMapSemiring
variable {R V V₁ V₂ V₃ : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
  [AddCommMonoid V₃] [Module R V₃]
  {ω : BilinForm R V} {ω₁ : BilinForm R V₁} {ω₂ : BilinForm R V₂} {ω₃ : BilinForm R V₃}

/-- An `R`-linear map `f : V₁ →ₗ[R] V₂` is *conformal* from `ω₁` to `ω₂` with scalar multiplier
`c ∈ R` if `ω₂ (f u) (f v) = c * ω₁ u v` for all `u, v ∈ V₁`. -/
def IsConformalMap (ω₁ : BilinForm R V₁) (ω₂ : BilinForm R V₂) (c : R) (f : V₁ →ₗ[R] V₂) : Prop :=
  ∀ u v : V₁, ω₂ (f u) (f v) = c * ω₁ u v

lemma isConformalMap_def (ω₁ : BilinForm R V₁) (ω₂ : BilinForm R V₂) (c : R) (f : V₁ →ₗ[R] V₂) :
    IsConformalMap ω₁ ω₂ c f = ∀ u v : V₁, ω₂ (f u) (f v) = c * ω₁ u v := rfl

@[simp, grind =] lemma isConformalMap_iff {c : R} {f : V₁ →ₗ[R] V₂} :
    IsConformalMap ω₁ ω₂ c f ↔ ∀ u v : V₁, ω₂ (f u) (f v) = c * ω₁ u v := Iff.rfl

/-- On a single bilinear space `(V, ω)`, `IsConformalMap ω ω c f` agrees with
`IsSimilitudeWith ω c f`. -/
@[simp high, grind =] theorem isConformalMap_self_iff {c : R} {f : V →ₗ[R] V} :
    IsConformalMap ω ω c f ↔ IsSimilitudeWith ω c f := isSimilitudeWith_iff.symm

/-- A linear map `f` is conformal with multiplier `1` iff it preserves the bilinear forms. -/
@[grind =] theorem isConformalMap_one_iff {f : V₁ →ₗ[R] V₂} :
    IsConformalMap ω₁ ω₂ 1 f ↔ ∀ u v : V₁, ω₂ (f u) (f v) = ω₁ u v := by simp [isConformalMap_iff]

/-- Evaluating `ω₂` on images under a conformal map scales `ω₁ u v` by `c`. -/
@[grind =>] protected theorem IsConformalMap.apply {c : R} {f : V₁ →ₗ[R] V₂}
    (hf : IsConformalMap ω₁ ω₂ c f) (u v : V₁) : ω₂ (f u) (f v) = c * ω₁ u v := hf u v

/-- The identity linear map on `(V, ω)` is conformal with multiplier `1`. -/
theorem IsConformalMap.id (ω : BilinForm R V) : IsConformalMap ω ω 1 LinearMap.id :=
  fun u v ↦ (one_mul (ω u v)).symm

/-- Composing conformal linear maps multiplies their scalar multipliers. -/
theorem IsConformalMap.comp {c₁ c₂ : R} {f : V₁ →ₗ[R] V₂} {g : V₂ →ₗ[R] V₃}
    (hg : IsConformalMap ω₂ ω₃ c₂ g) (hf : IsConformalMap ω₁ ω₂ c₁ f) :
    IsConformalMap ω₁ ω₃ (c₂ * c₁) (g.comp f) :=
  fun u v ↦ by rw [LinearMap.comp_apply, LinearMap.comp_apply, hg.apply, hf.apply, mul_assoc]

/-- The inverse of a conformal linear equivalence with unit multiplier `u : Rˣ` has multiplier
`↑u⁻¹`. -/
theorem IsConformalMap.symm {u : Rˣ} {e : V₁ ≃ₗ[R] V₂}
    (he : IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap) :
    IsConformalMap ω₂ ω₁ (↑u⁻¹ : R) e.symm.toLinearMap := by
  intro x y
  have hxy := he.apply (e.symm x) (e.symm y)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hxy ⊢
  calc ω₁ (e.symm x) (e.symm y)
      = ((↑u⁻¹ : R) * (u : R)) * ω₁ (e.symm x) (e.symm y) := by rw [Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : R) * ((u : R) * ω₁ (e.symm x) (e.symm y)) := mul_assoc _ _ _
    _ = (↑u⁻¹ : R) * ω₂ x y := by rw [← hxy]

/-- If `ω₁ u v` is a unit in `R`, any conformal multiplier for `f` from `ω₁` to `ω₂` is unique. -/
theorem IsConformalMap.eq_of_isUnit {c₁ c₂ : R} {f : V₁ →ₗ[R] V₂}
    (hf₁ : IsConformalMap ω₁ ω₂ c₁ f) (hf₂ : IsConformalMap ω₁ ω₂ c₂ f) {u v : V₁}
    (huv : IsUnit (ω₁ u v)) : c₁ = c₂ := by
  obtain ⟨w, hw⟩ := huv
  calc c₁ = c₁ * (ω₁ u v * ↑w⁻¹) := by rw [← hw, Units.mul_inv, mul_one]
    _ = (c₁ * ω₁ u v) * ↑w⁻¹ := (mul_assoc _ _ _).symm
    _ = (c₂ * ω₁ u v) * ↑w⁻¹ := by rw [← hf₁.apply u v, hf₂.apply u v]
    _ = c₂ * (ω₁ u v * ↑w⁻¹) := mul_assoc _ _ _
    _ = c₂ := by rw [← hw, Units.mul_inv, mul_one]

/-- Any conformal linear map sends `ω₁.orthogonal W` into `ω₂.orthogonal (W.map f)`. -/
theorem IsConformalMap.map_orthogonal_le {c : R} {f : V₁ →ₗ[R] V₂}
    (hf : IsConformalMap ω₁ ω₂ c f) (W : Submodule R V₁) :
    (ω₁.orthogonal W).map f ≤ ω₂.orthogonal (W.map f) := by
  rintro - ⟨x, hx, rfl⟩
  rw [mem_orthogonal_iff]
  rintro - ⟨w, hw, rfl⟩
  rw [hf.apply, mem_orthogonal_iff.mp hx w hw, mul_zero]

/-- A conformal linear equivalence with unit multiplier intertwines right orthogonal complements. -/
theorem IsConformalMap.map_orthogonal {u : Rˣ} {e : V₁ ≃ₗ[R] V₂}
    (he : IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap) (W : Submodule R V₁) :
    ω₂.orthogonal (W.map e.toLinearMap) = (ω₁.orthogonal W).map e.toLinearMap := by
  refine le_antisymm ?_ (he.map_orthogonal_le W)
  calc ω₂.orthogonal (W.map e.toLinearMap)
      = ((ω₂.orthogonal (W.map e.toLinearMap)).map e.symm.toLinearMap).map e.toLinearMap := by
        rw [← Submodule.map_comp, e.comp_symm, Submodule.map_id]
    _ ≤ (ω₁.orthogonal ((W.map e.toLinearMap).map e.symm.toLinearMap)).map e.toLinearMap :=
        Submodule.map_mono (he.symm.map_orthogonal_le (W.map e.toLinearMap))
    _ = (ω₁.orthogonal W).map e.toLinearMap := by
        rw [← Submodule.map_comp, e.symm_comp, Submodule.map_id]

/-- A conformal linear equivalence with unit multiplier preserves and reflects isotropy. -/
theorem IsConformalMap.isIsotropic_map_iff {u : Rˣ} {e : V₁ ≃ₗ[R] V₂}
    (he : IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap) {W : Submodule R V₁} :
    IsIsotropic ω₂ (W.map e.toLinearMap) ↔ IsIsotropic ω₁ W := by
  rw [isIsotropic_iff_le, isIsotropic_iff_le, he.map_orthogonal,
    Submodule.map_le_map_iff_of_injective e.injective]

/-- A conformal linear equivalence with unit multiplier preserves and reflects coisotropy. -/
theorem IsConformalMap.isCoisotropic_map_iff {u : Rˣ} {e : V₁ ≃ₗ[R] V₂}
    (he : IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap) {W : Submodule R V₁} :
    IsCoisotropic ω₂ (W.map e.toLinearMap) ↔ IsCoisotropic ω₁ W := by
  rw [isCoisotropic_iff_le, isCoisotropic_iff_le, he.map_orthogonal,
    Submodule.map_le_map_iff_of_injective e.injective]

/-- A conformal linear equivalence with unit multiplier preserves and reflects Lagrangians. -/
theorem IsConformalMap.isLagrangian_map_iff {u : Rˣ} {e : V₁ ≃ₗ[R] V₂}
    (he : IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap) {W : Submodule R V₁} :
    IsLagrangian ω₂ (W.map e.toLinearMap) ↔ IsLagrangian ω₁ W := by
  rw [isLagrangian_iff_orthogonal_eq, isLagrangian_iff_orthogonal_eq, he.map_orthogonal,
    (Submodule.map_injective_of_injective e.injective).eq_iff]

/-- Rescaling `ω` by a unit `u : Rˣ` leaves right orthogonal complements unchanged. -/
@[simp, grind =] theorem orthogonal_units_smul (ω : BilinForm R V) (u : Rˣ) (W : Submodule R V) :
    (u • ω).orthogonal W = ω.orthogonal W := by
  ext x
  simp only [mem_orthogonal_iff, LinearMap.smul_apply]
  exact forall₂_congr fun w _ ↦
    ⟨fun h ↦ by simpa using congrArg (u⁻¹ • ·) h, fun h ↦ by simp [h]⟩

/-- Rescaling `ω` by a unit `u : Rˣ` preserves and reflects isotropic submodules. -/
@[simp high, grind =] theorem isIsotropic_units_smul_iff {u : Rˣ} {W : Submodule R V} :
    IsIsotropic (u • ω) W ↔ IsIsotropic ω W := by
  rw [isIsotropic_iff_le, isIsotropic_iff_le, orthogonal_units_smul]

/-- Rescaling `ω` by a unit `u : Rˣ` preserves and reflects coisotropic submodules. -/
@[simp high, grind =] theorem isCoisotropic_units_smul_iff {u : Rˣ} {W : Submodule R V} :
    IsCoisotropic (u • ω) W ↔ IsCoisotropic ω W := by
  rw [isCoisotropic_iff_le, isCoisotropic_iff_le, orthogonal_units_smul]

/-- Rescaling `ω` by a unit `u : Rˣ` preserves and reflects Lagrangian submodules. -/
@[simp high, grind =] theorem isLagrangian_units_smul_iff {u : Rˣ} {W : Submodule R V} :
    IsLagrangian (u • ω) W ↔ IsLagrangian ω W := by
  rw [isLagrangian_iff_orthogonal_eq, isLagrangian_iff_orthogonal_eq, orthogonal_units_smul]

/-- Every isometric automorphism of `ω` belongs to `similitudeAutSubgroup ω` with multiplier `1`. -/
theorem isometryGroup_le_similitudeAutSubgroup (ω : BilinForm R V) :
    ω.isometryGroup ≤ similitudeAutSubgroup ω :=
  fun _ he ↦ ⟨1, by rwa [Units.val_one, isSimilitudeWith_one_iff, ← mem_isometryGroup]⟩
end ConformalMapSemiring

section ConformalMapInjective
variable {R V₁ V₂ : Type*} [CommSemiring R] [AddCommGroup V₁] [Module R V₁]
  [AddCommGroup V₂] [Module R V₂] {ω₁ : BilinForm R V₁} {ω₂ : BilinForm R V₂}

/-- A conformal linear map out of a left-separating bilinear space `(V₁, ω₁)` whose multiplier `c`
is a non-zero-divisor in `R` is injective. -/
theorem IsConformalMap.injective_of_separatingLeft {c : R} {f : V₁ →ₗ[R] V₂}
    (hf : IsConformalMap ω₁ ω₂ c f) (hω₁ : ω₁.SeparatingLeft) (hc : c ∈ nonZeroDivisors R) :
    Function.Injective f := by
  intro x y hxy
  rw [← sub_eq_zero]
  refine hω₁ (x - y) fun z ↦ hc.1 (ω₁ (x - y) z) ?_
  rw [← hf.apply, map_sub, hxy, sub_self, zero_left]
end ConformalMapInjective

section ConformalMapCommRing
variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, if `ω₁ u v` is a non-zero-divisor in `R` for some pair `(u, v)`,
then the conformal multiplier of any linear map `f : V₁ →ₗ[R] V₂` is uniquely determined. -/
theorem IsConformalMap.eq_of_mem_nonZeroDivisors {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R V₁]
    [AddCommMonoid V₂] [Module R V₂] {ω₁ : BilinForm R V₁} {ω₂ : BilinForm R V₂} {c₁ c₂ : R}
    {f : V₁ →ₗ[R] V₂} (hf₁ : IsConformalMap ω₁ ω₂ c₁ f) (hf₂ : IsConformalMap ω₁ ω₂ c₂ f)
    {u v : V₁} (huv : ω₁ u v ∈ nonZeroDivisors R) : c₁ = c₂ :=
  (mul_cancel_right_mem_nonZeroDivisors huv).mp ((hf₁.apply u v).symm.trans (hf₂.apply u v))

/-- Over any nontrivial commutative ring `R`, there exists a nonzero heterogeneous conformal map
from `cotangent R R` to `cotangent R (Fin 2 → R)` with nontrivial unit multiplier `-1`. -/
theorem exists_isConformalMap_cotangent_ne_zero [Nontrivial R] :
    ∃ f : (R × Module.Dual R R) →ₗ[R] ((Fin 2 → R) × Module.Dual R (Fin 2 → R)),
      f ≠ 0 ∧ IsConformalMap (cotangent R R) (cotangent R (Fin 2 → R)) (-1) f := by
  let f : (R × Module.Dual R R) →ₗ[R] ((Fin 2 → R) × Module.Dual R (Fin 2 → R)) :=
    LinearMap.prodMap ((-1 : R) • LinearMap.single R (fun _ : Fin 2 ↦ R) 0)
      (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 0).dualMap
  refine ⟨f, fun h ↦ ?_, fun u v ↦ ?_⟩
  · have hval := congrArg (fun p ↦ p.1 0) (LinearMap.congr_fun h (1, 0))
    simp [f] at hval
  · simp only [f, cotangent_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
      LinearMap.single_apply, LinearMap.dualMap_apply, LinearMap.proj_apply, Pi.single_eq_same,
      map_smul, smul_eq_mul]
    ring

/-- Negative heterogeneous conformal witness: for every nonzero `c ∈ R`, `0` is not conformal from
`cotangent R R` to `cotangent R (Fin 2 → R)` with multiplier `c`. -/
theorem not_isConformalMap_cotangent_zero_of_ne_zero {c : R} (hc : c ≠ 0) :
    ¬ IsConformalMap (cotangent R R) (cotangent R (Fin 2 → R)) c 0 := by
  intro h
  have hval := h.apply (1, 0) (0, LinearMap.id)
  simp only [LinearMap.zero_apply, zero_left, cotangent_apply, LinearMap.id_apply, sub_zero,
    mul_one] at hval
  exact hc hval.symm

/-- Over any nontrivial commutative ring `R`, there exist a linear map and a unit multiplier `u`
failing `IsConformalMap` from `cotangent R R` to `cotangent R (Fin 2 → R)`. -/
theorem exists_not_isConformalMap_cotangent [Nontrivial R] :
    ∃ (f : (R × Module.Dual R R) →ₗ[R] ((Fin 2 → R) × Module.Dual R (Fin 2 → R))) (u : Rˣ),
      ¬ IsConformalMap (cotangent R R) (cotangent R (Fin 2 → R)) (u : R) f :=
  ⟨0, 1, not_isConformalMap_cotangent_zero_of_ne_zero one_ne_zero⟩
end ConformalMapCommRing

/-! ### 2. Transverse Lagrangian Pairs and Cotangent Splitting -/

section TransverseSemiring
variable {R V V₁ V₂ : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
  {ω : BilinForm R V} {ω₁ : BilinForm R V₁} {ω₂ : BilinForm R V₂}

/-- Two submodules `L₁, L₂ ≤ V` are *transverse Lagrangians* for `ω` if both are `ω`-Lagrangian and
`IsCompl L₁ L₂` holds. -/
def AreTransverseLagrangians (ω : BilinForm R V) (L₁ L₂ : Submodule R V) : Prop :=
  IsLagrangian ω L₁ ∧ IsLagrangian ω L₂ ∧ IsCompl L₁ L₂

lemma areTransverseLagrangians_def (ω : BilinForm R V) (L₁ L₂ : Submodule R V) :
    ω.AreTransverseLagrangians L₁ L₂ =
      (IsLagrangian ω L₁ ∧ IsLagrangian ω L₂ ∧ IsCompl L₁ L₂) := rfl

@[simp, grind =] lemma areTransverseLagrangians_iff {L₁ L₂ : Submodule R V} :
    ω.AreTransverseLagrangians L₁ L₂ ↔
      IsLagrangian ω L₁ ∧ IsLagrangian ω L₂ ∧ IsCompl L₁ L₂ := Iff.rfl

lemma areTransverseLagrangians_iff_orthogonal_eq {L₁ L₂ : Submodule R V} :
    ω.AreTransverseLagrangians L₁ L₂ ↔
      ω.orthogonal L₁ = L₁ ∧ ω.orthogonal L₂ = L₂ ∧ IsCompl L₁ L₂ := Iff.rfl

/-- The left submodule of a transverse Lagrangian pair is `ω`-Lagrangian. -/
lemma AreTransverseLagrangians.isLagrangian_left {L₁ L₂ : Submodule R V}
    (h : ω.AreTransverseLagrangians L₁ L₂) : IsLagrangian ω L₁ := h.1

/-- The right submodule of a transverse Lagrangian pair is `ω`-Lagrangian. -/
lemma AreTransverseLagrangians.isLagrangian_right {L₁ L₂ : Submodule R V}
    (h : ω.AreTransverseLagrangians L₁ L₂) : IsLagrangian ω L₂ := h.2.1

/-- The two submodules of a transverse Lagrangian pair are complementary. -/
lemma AreTransverseLagrangians.isCompl {L₁ L₂ : Submodule R V}
    (h : ω.AreTransverseLagrangians L₁ L₂) : IsCompl L₁ L₂ := h.2.2

/-- Symmetry of `LinearMap.BilinForm.AreTransverseLagrangians`. -/
theorem AreTransverseLagrangians.symm {L₁ L₂ : Submodule R V}
    (h : ω.AreTransverseLagrangians L₁ L₂) : ω.AreTransverseLagrangians L₂ L₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Rescaling `ω` by a unit `u : Rˣ` preserves and reflects transverse Lagrangian pairs. -/
@[simp high, grind =]
theorem areTransverseLagrangians_units_smul_iff {u : Rˣ} {L₁ L₂ : Submodule R V} :
    (u • ω).AreTransverseLagrangians L₁ L₂ ↔ ω.AreTransverseLagrangians L₁ L₂ := by
  rw [areTransverseLagrangians_iff, areTransverseLagrangians_iff, isLagrangian_units_smul_iff,
    isLagrangian_units_smul_iff]

/-- A conformal linear equivalence with unit multiplier preserves and reflects transverse
Lagrangian pairs. -/
theorem IsConformalMap.areTransverseLagrangians_map_iff {u : Rˣ} {e : V₁ ≃ₗ[R] V₂}
    (he : IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap) {L₁ L₂ : Submodule R V₁} :
    ω₂.AreTransverseLagrangians (L₁.map e.toLinearMap) (L₂.map e.toLinearMap) ↔
      ω₁.AreTransverseLagrangians L₁ L₂ := by
  have hcompl : IsCompl (L₁.map e.toLinearMap) (L₂.map e.toLinearMap) ↔ IsCompl L₁ L₂ :=
    ((Submodule.orderIsoMapComap e).isCompl_iff (x := L₁) (y := L₂)).symm
  rw [areTransverseLagrangians_iff, areTransverseLagrangians_iff, he.isLagrangian_map_iff,
    he.isLagrangian_map_iff, hcompl]

/-- On a nontrivial module `V`, no submodule is transverse Lagrangian to itself. -/
theorem not_areTransverseLagrangians_self_of_nontrivial [Nontrivial V] (L : Submodule R V) :
    ¬ ω.AreTransverseLagrangians L L := fun h ↦ bot_ne_top <|
  (show L = ⊥ by simpa using h.isCompl.inf_eq_bot).symm.trans
    (show L = ⊤ by simpa using h.isCompl.sup_eq_top)

end TransverseSemiring

/-- The zero section `M × {0}` and cotangent fiber `{0} × M*` are complementary submodules. -/
theorem isCompl_cotangentZeroSection_cotangentFiber (R M : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] : IsCompl (cotangentZeroSection R M) (cotangentFiber R M) := by
  rw [cotangentZeroSection_def, cotangentFiber_def]; exact LinearMap.isCompl_range_inl_inr

section TransverseCotangentRing
/-- For a projective `R`-module `M`, `cotangentZeroSection R M` and `cotangentFiber R M` form a
canonical pair of transverse Lagrangians for `cotangent R M`. -/
theorem areTransverseLagrangians_cotangent {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] :
    (cotangent R M).AreTransverseLagrangians (cotangentZeroSection R M) (cotangentFiber R M) :=
  ⟨isLagrangian_cotangentZeroSection, isLagrangian_cotangentFiber,
    isCompl_cotangentZeroSection_cotangentFiber R M⟩
end TransverseCotangentRing

section TransverseField
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {ω : BilinForm F V} {L₁ L₂ : Submodule F V}

/-- Over a finite-dimensional nondegenerate bilinear space, two subspaces `L₁, L₂ ≤ V` are
transverse Lagrangians if and only if both are Lagrangian and `Disjoint L₁ L₂`. -/
theorem areTransverseLagrangians_iff_disjoint (hnd : ω.Nondegenerate) :
    ω.AreTransverseLagrangians L₁ L₂ ↔
      IsLagrangian ω L₁ ∧ IsLagrangian ω L₂ ∧ Disjoint L₁ L₂ := by
  rw [areTransverseLagrangians_iff]
  refine and_congr_right fun hL₁ ↦ and_congr_right fun hL₂ ↦ ⟨IsCompl.disjoint, fun hdisj ↦ ?_⟩
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h1 := hL₁.two_mul_finrank hnd; have h2 := hL₂.two_mul_finrank hnd
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum; omega

/-- Every Lagrangian subspace `L` of a finite-dimensional nondegenerate alternating bilinear space
`(V, ω)` over any field `F` admits a transverse Lagrangian complement `L'`. -/
theorem exists_areTransverseLagrangians (hω : ω.IsAlt) (hnd : ω.Nondegenerate) {L : Submodule F V}
    (hL : IsLagrangian ω L) : ∃ L' : Submodule F V, ω.AreTransverseLagrangians L L' := by
  let e := Module.finBasis F L
  obtain ⟨b, hbJ, hbinl⟩ := hω.exists_basis_toMatrix_eq_J_inl_eq hnd e hL.orthogonal_eq.symm
  let L' : Submodule F V := Submodule.span F (Set.range fun j ↦ b (Sum.inr j))
  have hL'_iso : IsIsotropic ω L' := by
    rw [isIsotropic_span_iff]; rintro - ⟨i, rfl⟩ - ⟨j, rfl⟩
    simpa [BilinForm.toMatrix_apply, Matrix.J, Matrix.fromBlocks] using
      Matrix.ext_iff.mpr hbJ (Sum.inr i) (Sum.inr j)
  have hli : LinearIndependent F (fun j ↦ b (Sum.inr j)) :=
    b.linearIndependent.comp Sum.inr Sum.inr_injective
  have hL'_dim : 2 * Module.finrank F L' = Module.finrank F V := by
    dsimp only [L']; rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hL.two_mul_finrank hnd
  have hL'_lag : IsLagrangian ω L' := hL'_iso.isLagrangian_of_two_mul_finrank_eq hnd hL'_dim
  have hL_span : Submodule.span F (Set.range fun i ↦ b (Sum.inl i)) = L := by
    have hrng : (Set.range fun i ↦ b (Sum.inl i)) = L.subtype '' Set.range e := by
      ext v; simp [hbinl, Set.mem_range]
    rw [hrng, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hdisj : Disjoint L L' := by
    rw [Submodule.disjoint_def]; intro v hvL hvL'
    refine b.repr.injective (by
      rw [map_zero]; ext (i | j)
      · exact (Submodule.span_le.mpr (by rintro - ⟨k, rfl⟩; simp) :
          L' ≤ LinearMap.ker (b.coord (Sum.inl i))) hvL'
      · exact (Submodule.span_le.mpr (by rintro - ⟨k, rfl⟩; simp) :
          Submodule.span F (Set.range fun i ↦ b (Sum.inl i)) ≤
            LinearMap.ker (b.coord (Sum.inr j)))
          (hL_span.symm ▸ hvL))
  exact ⟨L', (ω.areTransverseLagrangians_iff_disjoint hnd).mpr ⟨hL, hL'_lag, hdisj⟩⟩

/-- Canonical `F`-linear isomorphism `L₂ ≃ₗ[F] Module.Dual F L₁` induced by a nondegenerate
bilinear form `ω` on transverse Lagrangians `(L₁, L₂)`, sending `y ↦ (x ↦ ω x.1 y.1)`. -/
noncomputable def transversePairingEquiv (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) : L₂ ≃ₗ[F] Module.Dual F L₁ :=
  LinearEquiv.ofBijective (ω.flip.compl₁₂ L₂.subtype L₁.subtype) <| by
    have hinj : Function.Injective (ω.flip.compl₁₂ L₂.subtype L₁.subtype) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]
      have hy_orth : y.val ∈ ω.orthogonal L₁ :=
        mem_orthogonal_iff.mpr fun x hx ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hy) ⟨x, hx⟩
      rw [htr.isLagrangian_left.orthogonal_eq] at hy_orth
      have hmem : y.val ∈ L₁ ⊓ L₂ := ⟨hy_orth, y.property⟩
      rw [htr.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
    have hdim : Module.finrank F L₂ = Module.finrank F (Module.Dual F L₁) := by
      have h1 := htr.isLagrangian_left.two_mul_finrank hnd
      have h2 := htr.isLagrangian_right.two_mul_finrank hnd
      rw [Subspace.dual_finrank_eq]; omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

@[simp, grind =] lemma transversePairingEquiv_apply (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) (y : L₂) (x : L₁) :
    ω.transversePairingEquiv hnd htr y x = ω x.val y.val := rfl

/-- Pairing `x ∈ L₁` on the left with `(ω.transversePairingEquiv hnd htr).symm α` recovers `α x`. -/
@[simp, grind =] theorem apply_transversePairingEquiv_symm (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) (x : L₁) (α : Module.Dual F L₁) :
    ω x.val ((ω.transversePairingEquiv hnd htr).symm α : V) = α x :=
  LinearMap.congr_fun ((ω.transversePairingEquiv hnd htr).apply_symm_apply α) x

/-- Direct-sum linear equivalence `(L₁ × Module.Dual F L₁) ≃ₗ[F] V` sending `(x, α)` to
`x.1 + ((ω.transversePairingEquiv hnd htr).symm α).1`. -/
noncomputable def transverseCotangentEquiv (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) : (L₁ × Module.Dual F L₁) ≃ₗ[F] V :=
  ((LinearEquiv.refl F L₁).prodCongr (ω.transversePairingEquiv hnd htr).symm).trans
    (Submodule.prodEquivOfIsCompl L₁ L₂ htr.isCompl)

lemma transverseCotangentEquiv_def (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) : ω.transverseCotangentEquiv hnd htr =
      ((LinearEquiv.refl F L₁).prodCongr (ω.transversePairingEquiv hnd htr).symm).trans
        (Submodule.prodEquivOfIsCompl L₁ L₂ htr.isCompl) := rfl

@[simp, grind =] lemma transverseCotangentEquiv_apply (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) (p : L₁ × Module.Dual F L₁) :
    ω.transverseCotangentEquiv hnd htr p =
      p.1.val + ((ω.transversePairingEquiv hnd htr).symm p.2 : V) := rfl

/-- For an alternating nondegenerate bilinear form `ω`, `transverseCotangentEquiv` is conformal
with multiplier `1` from `cotangent F L₁` to `ω`. -/
theorem isConformalMap_transverseCotangentEquiv (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) :
    IsConformalMap (cotangent F L₁) ω 1 (ω.transverseCotangentEquiv hnd htr).toLinearMap := by
  rw [isConformalMap_one_iff]; rintro ⟨x, α⟩ ⟨y, β⟩
  have hαy : ω ((ω.transversePairingEquiv hnd htr).symm α : V) y.val = -α y := by
    rw [← hω.neg_eq y.val, apply_transversePairingEquiv_symm]
  simp only [LinearEquiv.coe_toLinearMap, transverseCotangentEquiv_apply, map_add,
      LinearMap.add_apply,
    htr.isLagrangian_left.apply_eq_zero x.property y.property,
    htr.isLagrangian_right.apply_eq_zero ((ω.transversePairingEquiv hnd htr).symm α).property
      ((ω.transversePairingEquiv hnd htr).symm β).property,
    apply_transversePairingEquiv_symm, hαy, cotangent_apply]
  ring

/-- `transverseCotangentEquiv` carries `cotangentZeroSection F L₁` onto `L₁`. -/
@[simp] theorem map_cotangentZeroSection_transverseCotangentEquiv (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) :
    (cotangentZeroSection F L₁).map (ω.transverseCotangentEquiv hnd htr).toLinearMap = L₁ := by
  ext v
  simp only [Submodule.mem_map, Prod.exists, mem_cotangentZeroSection_iff,
      LinearEquiv.coe_toLinearMap,
    transverseCotangentEquiv_apply]
  refine ⟨?_, fun hv ↦ ⟨⟨v, hv⟩, 0, rfl, by simp⟩⟩
  rintro ⟨x, _, rfl, rfl⟩; simp

/-- `transverseCotangentEquiv` carries `cotangentFiber F L₁` onto `L₂`. -/
@[simp] theorem map_cotangentFiber_transverseCotangentEquiv (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) :
    (cotangentFiber F L₁).map (ω.transverseCotangentEquiv hnd htr).toLinearMap = L₂ := by
  ext v
  simp only [Submodule.mem_map, Prod.exists, mem_cotangentFiber_iff, LinearEquiv.coe_toLinearMap,
    transverseCotangentEquiv_apply]
  refine ⟨?_, fun hv ↦ ⟨0, ω.transversePairingEquiv hnd htr ⟨v, hv⟩, rfl, by simp⟩⟩
  rintro ⟨_, α, rfl, rfl⟩; simp
end TransverseField
end LinearMap.BilinForm

/-! ### 3. Bundled `LagrangianGrassmannian` and Transitive Group Actions -/

/-- The *Lagrangian Grassmannian* of a module `V` equipped with a bilinear form `ω` over a
commutative semiring `R`, defined as the subtype of `ω`-Lagrangian submodules `L ≤ V`. -/
def LagrangianGrassmannian {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (ω : LinearMap.BilinForm R V) : Type _ :=
  {L : Submodule R V // PaperLib.LinearMap.BilinForm.IsLagrangian ω L}

namespace LagrangianGrassmannian

open PaperLib.LinearMap.BilinForm

open LinearMap (BilinForm)
open PaperLib.LinearMap.BilinForm (IsIsotropic IsCoisotropic IsLagrangian)

section Semiring
variable {R V V₁ V₂ V₃ : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
  [AddCommMonoid V₃] [Module R V₃]
  {ω : BilinForm R V} {ω₁ : BilinForm R V₁} {ω₂ : BilinForm R V₂} {ω₃ : BilinForm R V₃}

/-- Canonical coercion from `LagrangianGrassmannian ω` to `Submodule R V`. -/
instance instCoeOutSubmodule (ω : BilinForm R V) :
    CoeOut (LagrangianGrassmannian ω) (Submodule R V) where coe L := L.val

/-- `SetLike` structure on `LagrangianGrassmannian ω` identifying points with subsets of `V`. -/
instance instSetLike (ω : BilinForm R V) : SetLike (LagrangianGrassmannian ω) V where
  coe L := (L.val : Set V)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

@[simp] lemma coe_mk (L : Submodule R V) (hL : IsLagrangian ω L) :
    ((⟨L, hL⟩ : LagrangianGrassmannian ω) : Submodule R V) = L := rfl

@[simp, grind =] lemma mem_coe {L : LagrangianGrassmannian ω} {x : V} :
    x ∈ (L : Submodule R V) ↔ x ∈ L := Iff.rfl

/-- Two points of `LagrangianGrassmannian ω` are equal if their underlying submodules coincide. -/
@[ext] theorem ext {L₁ L₂ : LagrangianGrassmannian ω}
    (h : (L₁ : Submodule R V) = (L₂ : Submodule R V)) : L₁ = L₂ := Subtype.ext h

/-- The right orthogonal complement of `(L : Submodule R V)` equals `(L : Submodule R V)`. -/
@[simp, grind =] theorem orthogonal_coe (L : LagrangianGrassmannian ω) :
    ω.orthogonal (L : Submodule R V) = (L : Submodule R V) := L.property.orthogonal_eq

/-- Every point of `LagrangianGrassmannian ω` is `ω`-Lagrangian. -/
theorem isLagrangian (L : LagrangianGrassmannian ω) : IsLagrangian ω (L : Submodule R V) :=
    L.property

/-- Every point of `LagrangianGrassmannian ω` is `ω`-isotropic. -/
theorem isIsotropic (L : LagrangianGrassmannian ω) :
    IsIsotropic ω (L : Submodule R V) := L.property.isIsotropic

/-- Every point of `LagrangianGrassmannian ω` is `ω`-coisotropic. -/
theorem isCoisotropic (L : LagrangianGrassmannian ω) :
    IsCoisotropic ω (L : Submodule R V) := L.property.isCoisotropic

/-- The bilinear form `ω` vanishes on pairs of elements in `L : LagrangianGrassmannian ω`. -/
theorem apply_eq_zero (L : LagrangianGrassmannian ω) {x y : V} (hx : x ∈ L) (hy : y ∈ L) :
    ω x y = 0 := L.property.apply_eq_zero hx hy

/-- Rescaling `ω` by a unit `u : Rˣ` induces the identity-on-submodules equivalence
`LagrangianGrassmannian (u • ω) ≃ LagrangianGrassmannian ω`. -/
def conformalRescaleEquiv (ω : BilinForm R V) (u : Rˣ) :
    LagrangianGrassmannian (u • ω) ≃ LagrangianGrassmannian ω where
  toFun L := ⟨L.val, LinearMap.BilinForm.isLagrangian_units_smul_iff.mp L.property⟩
  invFun L := ⟨L.val, LinearMap.BilinForm.isLagrangian_units_smul_iff.mpr L.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma conformalRescaleEquiv_def (ω : BilinForm R V) (u : Rˣ) (L : LagrangianGrassmannian (u • ω)) :
    conformalRescaleEquiv ω u L =
      ⟨L.val, LinearMap.BilinForm.isLagrangian_units_smul_iff.mp L.property⟩ := rfl

@[simp, grind =] lemma coe_conformalRescaleEquiv (ω : BilinForm R V) (u : Rˣ)
    (L : LagrangianGrassmannian (u • ω)) :
    (conformalRescaleEquiv ω u L : Submodule R V) = (L : Submodule R V) := rfl

@[simp, grind =] lemma coe_conformalRescaleEquiv_symm (ω : BilinForm R V) (u : Rˣ)
    (L : LagrangianGrassmannian ω) :
    ((conformalRescaleEquiv ω u).symm L : Submodule R V) = (L : Submodule R V) := rfl

private lemma coe_equiv_cast {ω' : BilinForm R V} (h : ω' = ω) (L : LagrangianGrassmannian ω') :
    (Equiv.cast (congrArg LagrangianGrassmannian h) L : Submodule R V) = (L : Submodule R V) := by
  cases h; rfl

/-- At `u = 1`, `conformalRescaleEquiv ω 1` agrees with `Equiv.cast` along `one_smul Rˣ ω`. -/
@[simp] theorem conformalRescaleEquiv_one (ω : BilinForm R V) :
    conformalRescaleEquiv ω 1 = Equiv.cast (congrArg LagrangianGrassmannian (one_smul Rˣ ω)) :=
  Equiv.ext fun L ↦ ext (coe_equiv_cast (one_smul Rˣ ω) L).symm

/-- Functorial equivalence `LagrangianGrassmannian ω₁ ≃ LagrangianGrassmannian ω₂` induced by a
conformal linear equivalence `e : V₁ ≃ₗ[R] V₂` with unit multiplier `u : Rˣ`. -/
def conformalMapEquiv {u : Rˣ} (e : V₁ ≃ₗ[R] V₂)
    (he : LinearMap.BilinForm.IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap) :
    LagrangianGrassmannian ω₁ ≃ LagrangianGrassmannian ω₂ where
  toFun L := ⟨(L : Submodule R V₁).map e.toLinearMap, he.isLagrangian_map_iff.mpr L.property⟩
  invFun L := ⟨(L : Submodule R V₂).map e.symm.toLinearMap, he.symm.isLagrangian_map_iff.mpr
      L.property⟩
  left_inv L := ext <| by
    rw [coe_mk, coe_mk, ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]
  right_inv L := ext <| by
    rw [coe_mk, coe_mk, ← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]

lemma conformalMapEquiv_def {u : Rˣ} (e : V₁ ≃ₗ[R] V₂)
    (he : LinearMap.BilinForm.IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap)
    (L : LagrangianGrassmannian ω₁) : conformalMapEquiv e he L =
      ⟨(L : Submodule R V₁).map e.toLinearMap, he.isLagrangian_map_iff.mpr L.property⟩ := rfl

@[simp, grind =] lemma coe_conformalMapEquiv {u : Rˣ} (e : V₁ ≃ₗ[R] V₂)
    (he : LinearMap.BilinForm.IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap)
    (L : LagrangianGrassmannian ω₁) :
    (conformalMapEquiv e he L : Submodule R V₂) = (L : Submodule R V₁).map e.toLinearMap := rfl

@[simp, grind =] lemma coe_conformalMapEquiv_symm {u : Rˣ} (e : V₁ ≃ₗ[R] V₂)
    (he : LinearMap.BilinForm.IsConformalMap ω₁ ω₂ (u : R) e.toLinearMap)
    (L : LagrangianGrassmannian ω₂) : ((conformalMapEquiv e he).symm L : Submodule R V₁) =
      (L : Submodule R V₂).map e.symm.toLinearMap := rfl

/-- `conformalMapEquiv` on `LinearEquiv.refl R V` is `Equiv.refl`. -/
@[simp] theorem conformalMapEquiv_refl {u : Rˣ}
    (he : LinearMap.BilinForm.IsConformalMap ω ω (u : R) (LinearEquiv.refl R V).toLinearMap) :
    conformalMapEquiv (LinearEquiv.refl R V) he = Equiv.refl (LagrangianGrassmannian ω) :=
  Equiv.ext fun L ↦ ext (Submodule.map_id (L : Submodule R V))

/-- Functoriality of `conformalMapEquiv` under `LinearEquiv.trans`. -/
theorem conformalMapEquiv_trans {u₁ u₂ : Rˣ} (e₁ : V₁ ≃ₗ[R] V₂) (e₂ : V₂ ≃ₗ[R] V₃)
    (he₁ : LinearMap.BilinForm.IsConformalMap ω₁ ω₂ (u₁ : R) e₁.toLinearMap)
    (he₂ : LinearMap.BilinForm.IsConformalMap ω₂ ω₃ (u₂ : R) e₂.toLinearMap) :
    (conformalMapEquiv e₁ he₁).trans (conformalMapEquiv e₂ he₂) =
      conformalMapEquiv (u := u₂ * u₁) (e₁.trans e₂)
        (fun x y ↦ by simpa [Units.val_mul] using (he₂.comp he₁).apply x y) :=
  Equiv.ext fun L ↦ ext (Submodule.map_comp e₁.toLinearMap e₂.toLinearMap (L : Submodule R V₁)).symm

/-- Left action of the bundled similitude group `similitudeGroup ω` on `LagrangianGrassmannian ω`.
-/
instance instSMulSimilitudeGroup (ω : BilinForm R V) :
    SMul (similitudeGroup ω) (LagrangianGrassmannian ω) where
  smul g L := ⟨(L : Submodule R V).map (g : (V ≃ₗ[R] V) × Rˣ).1.toLinearMap,
    (LinearMap.BilinForm.isConformalMap_self_iff.mpr
      (PaperLib.LinearMap.BilinForm.mem_similitudeGroup_iff.mp
          g.property)).isLagrangian_map_iff.mpr L.property⟩

@[simp, grind =] lemma coe_smul_similitudeGroup (g : similitudeGroup ω)
    (L : LagrangianGrassmannian ω) : ((g • L : LagrangianGrassmannian ω) : Submodule R V) =
      (L : Submodule R V).map (g : (V ≃ₗ[R] V) × Rˣ).1.toLinearMap := rfl

/-- Left `MulAction` of `similitudeGroup ω` on `LagrangianGrassmannian ω`. -/
instance instMulActionSimilitudeGroup (ω : BilinForm R V) :
    MulAction (similitudeGroup ω) (LagrangianGrassmannian ω) where
  one_smul _ := ext (Submodule.map_id _)
  mul_smul _ _ _ := ext <| by simp only [coe_smul_similitudeGroup, ← Submodule.map_comp]; rfl

/-- Left action of `similitudeAutSubgroup ω` on `LagrangianGrassmannian ω`. -/
instance instSMulSimilitudeAutSubgroup (ω : BilinForm R V) :
    SMul (similitudeAutSubgroup ω) (LagrangianGrassmannian ω) where
  smul g L := ⟨(L : Submodule R V).map (g : V ≃ₗ[R] V).toLinearMap, by
    obtain ⟨u, hu⟩ := PaperLib.LinearMap.BilinForm.mem_similitudeAutSubgroup_iff.mp g.property
    exact (LinearMap.BilinForm.isConformalMap_self_iff.mpr hu).isLagrangian_map_iff.mpr L.property⟩

@[simp, grind =] lemma coe_smul_similitudeAutSubgroup (g : similitudeAutSubgroup ω)
    (L : LagrangianGrassmannian ω) : ((g • L : LagrangianGrassmannian ω) : Submodule R V) =
      (L : Submodule R V).map (g : V ≃ₗ[R] V).toLinearMap := rfl

/-- Left `MulAction` of `similitudeAutSubgroup ω` on `LagrangianGrassmannian ω`. -/
instance instMulActionSimilitudeAutSubgroup (ω : BilinForm R V) :
    MulAction (similitudeAutSubgroup ω) (LagrangianGrassmannian ω) where
  one_smul _ := ext (Submodule.map_id _)
  mul_smul _ _ _ := ext <| by simp only [coe_smul_similitudeAutSubgroup, ← Submodule.map_comp]; rfl

/-- Left action of the isometry group `ω.isometryGroup` on `LagrangianGrassmannian ω`. -/
instance instSMulIsometryGroup (ω : BilinForm R V) :
    SMul ω.isometryGroup (LagrangianGrassmannian ω) where
  smul g L := (⟨g.val, LinearMap.BilinForm.isometryGroup_le_similitudeAutSubgroup ω g.property⟩ :
    similitudeAutSubgroup ω) • L

@[simp, grind =] lemma coe_smul_isometryGroup (g : ω.isometryGroup)
    (L : LagrangianGrassmannian ω) : ((g • L : LagrangianGrassmannian ω) : Submodule R V) =
      (L : Submodule R V).map (g : V ≃ₗ[R] V).toLinearMap := rfl

/-- Left `MulAction` of `ω.isometryGroup` on `LagrangianGrassmannian ω`. -/
instance instMulActionIsometryGroup (ω : BilinForm R V) :
    MulAction ω.isometryGroup (LagrangianGrassmannian ω) where
  one_smul _ := ext (Submodule.map_id _)
  mul_smul _ _ _ := ext <| by simp only [coe_smul_isometryGroup, ← Submodule.map_comp]; rfl
end Semiring

section CotangentBasepoints
/-- Zero-section basepoint `M × {0}` in `LagrangianGrassmannian (cotangent R M)`. -/
def cotangentZeroPoint (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    LagrangianGrassmannian (PaperLib.LinearMap.BilinForm.cotangent R M) :=
  ⟨PaperLib.LinearMap.BilinForm.cotangentZeroSection R M,
    PaperLib.LinearMap.BilinForm.isLagrangian_cotangentZeroSection⟩

lemma cotangentZeroPoint_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    cotangentZeroPoint R M = ⟨PaperLib.LinearMap.BilinForm.cotangentZeroSection R M,
      PaperLib.LinearMap.BilinForm.isLagrangian_cotangentZeroSection⟩ := rfl

@[simp, grind =] lemma coe_cotangentZeroPoint (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] : (cotangentZeroPoint R M : Submodule R (M × Module.Dual R M)) =
      PaperLib.LinearMap.BilinForm.cotangentZeroSection R M := rfl

/-- Cotangent-fiber basepoint `{0} × M*` in `LagrangianGrassmannian (cotangent R M)` for projective
`M`. -/
def cotangentFiberPoint (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] : LagrangianGrassmannian (PaperLib.LinearMap.BilinForm.cotangent R M) :=
  ⟨PaperLib.LinearMap.BilinForm.cotangentFiber R M,
    PaperLib.LinearMap.BilinForm.isLagrangian_cotangentFiber⟩

lemma cotangentFiberPoint_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] :
    cotangentFiberPoint R M = ⟨PaperLib.LinearMap.BilinForm.cotangentFiber R M,
      PaperLib.LinearMap.BilinForm.isLagrangian_cotangentFiber⟩ := rfl

@[simp, grind =] lemma coe_cotangentFiberPoint (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] :
    (cotangentFiberPoint R M : Submodule R (M × Module.Dual R M)) =
      PaperLib.LinearMap.BilinForm.cotangentFiber R M := rfl

/-- For any nontrivial projective `R`-module `M`, `cotangentZeroPoint R M` and
`cotangentFiberPoint R M` are distinct points of `LagrangianGrassmannian (cotangent R M)`. -/
theorem cotangentZeroPoint_ne_fiberPoint {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] [Nontrivial M] : cotangentZeroPoint R M ≠ cotangentFiberPoint R M := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M); intro h
  have hmem : (m, (0 : Module.Dual R M)) ∈ PaperLib.LinearMap.BilinForm.cotangentZeroSection R M :=
    PaperLib.LinearMap.BilinForm.mem_cotangentZeroSection_iff.mpr rfl
  rw [← coe_cotangentZeroPoint, h, coe_cotangentFiberPoint,
    PaperLib.LinearMap.BilinForm.mem_cotangentFiber_iff] at hmem
  exact hm hmem

/-- Nontriviality of `LagrangianGrassmannian (cotangent R M)` for any nontrivial projective `M`. -/
instance instNontrivialCotangent {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] [Nontrivial M] :
    Nontrivial (LagrangianGrassmannian (PaperLib.LinearMap.BilinForm.cotangent R M)) :=
  ⟨⟨cotangentZeroPoint R M, cotangentFiberPoint R M, cotangentZeroPoint_ne_fiberPoint⟩⟩
end CotangentBasepoints

section TransitivityField
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {ω : BilinForm F V}

/-- Transitive action of `ω.isometryGroup` on Lagrangian subspaces of a finite-dimensional
nondegenerate alternating bilinear space `(V, ω)` over any field `F`. -/
theorem exists_mem_isometryGroup_map_lagrangian_eq (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    {L₁ L₂ : Submodule F V} (hL₁ : IsLagrangian ω L₁) (hL₂ : IsLagrangian ω L₂) :
    ∃ g ∈ ω.isometryGroup, L₁.map g.toLinearMap = L₂ := by
  obtain ⟨L₁', htr₁⟩ := ω.exists_areTransverseLagrangians hω hnd hL₁
  obtain ⟨L₂', htr₂⟩ := ω.exists_areTransverseLagrangians hω hnd hL₂
  have hdimL : Module.finrank F L₁ = Module.finrank F L₂ := by
    have h1 := hL₁.two_mul_finrank hnd; have h2 := hL₂.two_mul_finrank hnd; omega
  let eL : L₁ ≃ₗ[F] L₂ := LinearEquiv.ofFinrankEq L₁ L₂ hdimL
  let eDual : (L₁ × Module.Dual F L₁) ≃ₗ[F] (L₂ × Module.Dual F L₂) :=
    eL.prodCongr eL.symm.dualMap
  have heDual : LinearMap.BilinForm.IsConformalMap (PaperLib.LinearMap.BilinForm.cotangent F L₁)
      (PaperLib.LinearMap.BilinForm.cotangent F L₂) ((1 : Fˣ) : F) eDual.toLinearMap := by
    rw [Units.val_one, LinearMap.BilinForm.isConformalMap_one_iff]
    rintro ⟨x, α⟩ ⟨y, β⟩; simp [eDual, PaperLib.LinearMap.BilinForm.cotangent_apply]
  have hmapZero : (PaperLib.LinearMap.BilinForm.cotangentZeroSection F L₁).map eDual.toLinearMap =
      PaperLib.LinearMap.BilinForm.cotangentZeroSection F L₂ := by
    ext ⟨y, β⟩
    simp only [Submodule.mem_map, Prod.exists,
      PaperLib.LinearMap.BilinForm.mem_cotangentZeroSection_iff,
      LinearEquiv.coe_toLinearMap, eDual, LinearEquiv.prodCongr_apply, Prod.mk.injEq]
    refine ⟨?_, fun hβ ↦ ⟨eL.symm y, 0, rfl, eL.apply_symm_apply y, hβ.symm ▸ map_zero _⟩⟩
    rintro ⟨_, _, rfl, rfl, hβ⟩; exact hβ.symm.trans (map_zero _)
  let Ψ₁ := ω.transverseCotangentEquiv hnd htr₁
  let Ψ₂ := ω.transverseCotangentEquiv hnd htr₂
  have hΨ₁ : LinearMap.BilinForm.IsConformalMap (PaperLib.LinearMap.BilinForm.cotangent F L₁) ω
      ((1 : Fˣ) : F) Ψ₁.toLinearMap := ω.isConformalMap_transverseCotangentEquiv hω hnd htr₁
  have hΨ₂ : LinearMap.BilinForm.IsConformalMap (PaperLib.LinearMap.BilinForm.cotangent F L₂) ω
      ((1 : Fˣ) : F) Ψ₂.toLinearMap := ω.isConformalMap_transverseCotangentEquiv hω hnd htr₂
  let g : V ≃ₗ[F] V := Ψ₁.symm.trans (eDual.trans Ψ₂)
  have hg_iso : g ∈ ω.isometryGroup := LinearMap.mem_isometryGroup_iff.mpr fun u v ↦ by
    simpa [g] using (hΨ₂.comp (heDual.comp hΨ₁.symm)).apply u v
  refine ⟨g, hg_iso, ?_⟩
  calc L₁.map g.toLinearMap
      = (((PaperLib.LinearMap.BilinForm.cotangentZeroSection F L₁).map Ψ₁.toLinearMap).map
          Ψ₁.symm.toLinearMap).map (eDual.trans Ψ₂).toLinearMap := by
        rw [ω.map_cotangentZeroSection_transverseCotangentEquiv hnd htr₁, ← Submodule.map_comp]; rfl
    _ = ((PaperLib.LinearMap.BilinForm.cotangentZeroSection F L₁).map eDual.toLinearMap).map
          Ψ₂.toLinearMap := by
        rw [← Submodule.map_comp Ψ₁.toLinearMap Ψ₁.symm.toLinearMap, LinearEquiv.symm_comp,
          Submodule.map_id, ← Submodule.map_comp]; rfl
    _ = L₂ := by rw [hmapZero, ω.map_cotangentZeroSection_transverseCotangentEquiv hnd htr₂]

/-- `ω.isometryGroup` acts pretransitively on `LagrangianGrassmannian ω` over any field `F`. -/
theorem isPretransitive_isometryGroup_lagrangianGrassmannian (hω : ω.IsAlt)
    (hnd : ω.Nondegenerate) : MulAction.IsPretransitive ω.isometryGroup (LagrangianGrassmannian ω)
    where
  exists_smul_eq L₁ L₂ := by
    obtain ⟨g, hg, hmap⟩ :=
        exists_mem_isometryGroup_map_lagrangian_eq hω hnd L₁.property L₂.property
    exact ⟨⟨g, hg⟩, ext hmap⟩

/-- `similitudeAutSubgroup ω` acts pretransitively on `LagrangianGrassmannian ω` over any field
`F`. -/
theorem isPretransitive_similitudeAutSubgroup_lagrangianGrassmannian (hω : ω.IsAlt)
    (hnd : ω.Nondegenerate) :
    MulAction.IsPretransitive (similitudeAutSubgroup ω) (LagrangianGrassmannian ω) where
  exists_smul_eq L₁ L₂ := by
    obtain ⟨g, hg, hmap⟩ :=
        exists_mem_isometryGroup_map_lagrangian_eq hω hnd L₁.property L₂.property
    exact ⟨⟨g, LinearMap.BilinForm.isometryGroup_le_similitudeAutSubgroup ω hg⟩, ext hmap⟩

/-- `similitudeGroup ω` acts pretransitively on `LagrangianGrassmannian ω` over any field `F`. -/
theorem isPretransitive_similitudeGroup_lagrangianGrassmannian (hω : ω.IsAlt)
    (hnd : ω.Nondegenerate) :
    MulAction.IsPretransitive (similitudeGroup ω) (LagrangianGrassmannian ω) where
  exists_smul_eq L₁ L₂ := by
    obtain ⟨g, hg, hmap⟩ :=
        exists_mem_isometryGroup_map_lagrangian_eq hω hnd L₁.property L₂.property
    refine ⟨((kerSimilitudeMultiplierEquivIsometryGroup ω).symm ⟨g, hg⟩).val, ext ?_⟩
    simpa [coe_smul_similitudeGroup] using hmap
end TransitivityField
end LagrangianGrassmannian

/-! ### 4. Conformal Symplectic Bases -/

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

section CSBasisCommRing
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A basis `b : Module.Basis (ι ⊕ ι) R V` is a *conformal symplectic basis* for `ω` with unit
factor `r : Rˣ` if both halves are isotropic and
`ω (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then (r : R) else 0`. -/
def IsConformalSymplecticBasis [DecidableEq ι] (ω : BilinForm R V) (r : Rˣ)
    (b : Module.Basis (ι ⊕ ι) R V) : Prop :=
  (∀ i j : ι, ω (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
  (∀ i j : ι, ω (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
  (∀ i j : ι, ω (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then (r : R) else 0)

lemma isConformalSymplecticBasis_def [DecidableEq ι] (ω : BilinForm R V) (r : Rˣ)
    (b : Module.Basis (ι ⊕ ι) R V) : ω.IsConformalSymplecticBasis r b =
      ((∀ i j : ι, ω (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
      (∀ i j : ι, ω (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
      (∀ i j : ι, ω (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then (r : R) else 0)) := rfl

@[simp, grind =] lemma isConformalSymplecticBasis_iff [DecidableEq ι] {ω : BilinForm R V} {r : Rˣ}
    {b : Module.Basis (ι ⊕ ι) R V} : ω.IsConformalSymplecticBasis r b ↔
      (∀ i j : ι, ω (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
      (∀ i j : ι, ω (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
      (∀ i j : ι, ω (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then (r : R) else 0) := Iff.rfl

/-- For an alternating bilinear form `ω` and finite basis `b`, `b` is a conformal symplectic basis
with factor `r : Rˣ` iff `BilinForm.toMatrix b ω = (-(r : R)) • Matrix.J ι R`. -/
theorem isConformalSymplecticBasis_iff_toMatrix_eq [Fintype ι] [DecidableEq ι]
    {ω : BilinForm R V} (hω : ω.IsAlt) {r : Rˣ} {b : Module.Basis (ι ⊕ ι) R V} :
    ω.IsConformalSymplecticBasis r b ↔ BilinForm.toMatrix b ω = (-(r : R)) • Matrix.J ι R := by
  constructor
  · rintro ⟨h11, h22, h12⟩
    ext (i | i) (j | j)
    · rw [BilinForm.toMatrix_apply, h11 i j]; simp [Matrix.J]
    · rw [BilinForm.toMatrix_apply, h12 i j]
      by_cases hij : i = j
      · subst hij; simp [Matrix.J]
      · simp [Matrix.J, hij]
    · rw [BilinForm.toMatrix_apply, ← hω.neg_eq (b (Sum.inl j)) (b (Sum.inr i)), h12 j i]
      by_cases hij : j = i
      · subst hij; simp [Matrix.J]
      · have hji : i ≠ j := fun h ↦ hij h.symm
        simp [Matrix.J, hij, hji]
    · rw [BilinForm.toMatrix_apply, h22 i j]; simp [Matrix.J]
  · intro hM
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa [BilinForm.toMatrix_apply, Matrix.J] using Matrix.ext_iff.mpr hM (Sum.inl i) (Sum.inl j)
    · simpa [BilinForm.toMatrix_apply, Matrix.J] using Matrix.ext_iff.mpr hM (Sum.inr i) (Sum.inr j)
    · have h := Matrix.ext_iff.mpr hM (Sum.inl i) (Sum.inr j)
      by_cases hij : i = j
      · subst hij; simpa [BilinForm.toMatrix_apply, Matrix.J] using h
      · simpa [BilinForm.toMatrix_apply, Matrix.J, hij] using h
end CSBasisCommRing

section TransverseCSBasisField
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {ω : BilinForm F V} {L₁ L₂ : Submodule F V}

/-- Conformal symplectic basis of `(V, ω)` adapted to transverse Lagrangians `(L₁, L₂)`, an
`F`-basis `b₁` of `L₁`, and a unit factor `r : Fˣ`. -/
noncomputable def transverseCSBasis [Fintype ι] [DecidableEq ι] (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) (b₁ : Module.Basis ι F L₁) (r : Fˣ) :
    Module.Basis (ι ⊕ ι) F V :=
  (b₁.prod ((b₁.dualBasis.map (DistribMulAction.toLinearEquiv F (Module.Dual F L₁) r)).map
    (ω.transversePairingEquiv hnd htr).symm)).map (Submodule.prodEquivOfIsCompl L₁ L₂ htr.isCompl)

lemma transverseCSBasis_def [Fintype ι] [DecidableEq ι] (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) (b₁ : Module.Basis ι F L₁) (r : Fˣ) :
    ω.transverseCSBasis hnd htr b₁ r =
      (b₁.prod ((b₁.dualBasis.map (DistribMulAction.toLinearEquiv F (Module.Dual F L₁) r)).map
        (ω.transversePairingEquiv hnd htr).symm)).map
        (Submodule.prodEquivOfIsCompl L₁ L₂ htr.isCompl) := rfl

@[simp, grind =] lemma transverseCSBasis_apply_inl [Fintype ι] [DecidableEq ι]
    (hnd : ω.Nondegenerate) (htr : ω.AreTransverseLagrangians L₁ L₂) (b₁ : Module.Basis ι F L₁)
    (r : Fˣ) (i : ι) : ω.transverseCSBasis hnd htr b₁ r (Sum.inl i) = (b₁ i : V) := by
  simp [transverseCSBasis]

@[simp, grind =] lemma transverseCSBasis_apply_inr [Fintype ι] [DecidableEq ι]
    (hnd : ω.Nondegenerate) (htr : ω.AreTransverseLagrangians L₁ L₂) (b₁ : Module.Basis ι F L₁)
    (r : Fˣ) (j : ι) : ω.transverseCSBasis hnd htr b₁ r (Sum.inr j) =
      ((ω.transversePairingEquiv hnd htr).symm (r • b₁.dualBasis j) : V) := by
  simp [transverseCSBasis]

/-- `ω.transverseCSBasis hnd htr b₁ r` is a conformal symplectic basis with factor `r : Fˣ`. -/
theorem isConformalSymplecticBasis_transverseCSBasis [Fintype ι] [DecidableEq ι]
    (hnd : ω.Nondegenerate) (htr : ω.AreTransverseLagrangians L₁ L₂) (b₁ : Module.Basis ι F L₁)
    (r : Fˣ) : ω.IsConformalSymplecticBasis r (ω.transverseCSBasis hnd htr b₁ r) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [transverseCSBasis_apply_inl, transverseCSBasis_apply_inl]
    exact htr.isLagrangian_left.apply_eq_zero (b₁ i).property (b₁ j).property
  · rw [transverseCSBasis_apply_inr, transverseCSBasis_apply_inr]
    exact htr.isLagrangian_right.apply_eq_zero ((ω.transversePairingEquiv hnd htr).symm _).property
      ((ω.transversePairingEquiv hnd htr).symm _).property
  · rw [transverseCSBasis_apply_inl, transverseCSBasis_apply_inr, apply_transversePairingEquiv_symm,
      LinearMap.smul_apply, b₁.dualBasis_apply_self, Units.smul_def, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- For alternating nondegenerate `ω`, the Gram matrix in `transverseCSBasis` is
`(-(r : F)) • Matrix.J ι F`. -/
theorem toMatrix_transverseCSBasis [Fintype ι] [DecidableEq ι] (hω : ω.IsAlt)
    (hnd : ω.Nondegenerate) (htr : ω.AreTransverseLagrangians L₁ L₂) (b₁ : Module.Basis ι F L₁)
    (r : Fˣ) :
    BilinForm.toMatrix (ω.transverseCSBasis hnd htr b₁ r) ω = (-(r : F)) • Matrix.J ι F :=
  (isConformalSymplecticBasis_iff_toMatrix_eq hω).mp
    (ω.isConformalSymplecticBasis_transverseCSBasis hnd htr b₁ r)

/-- The `Sum.inl`-indexed vectors of `transverseCSBasis` span `L₁`. -/
theorem span_transverseCSBasis_inl [Fintype ι] [DecidableEq ι] (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) (b₁ : Module.Basis ι F L₁) (r : Fˣ) :
    Submodule.span F (Set.range fun i : ι ↦ ω.transverseCSBasis hnd htr b₁ r (Sum.inl i)) = L₁ := by
  have hrng : (Set.range fun i : ι ↦ ω.transverseCSBasis hnd htr b₁ r (Sum.inl i)) =
      L₁.subtype '' Set.range b₁ := by ext v; simp [Set.mem_range]
  rw [hrng, Submodule.span_image, b₁.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The `Sum.inr`-indexed vectors of `transverseCSBasis` span `L₂`. -/
theorem span_transverseCSBasis_inr [Fintype ι] [DecidableEq ι] (hnd : ω.Nondegenerate)
    (htr : ω.AreTransverseLagrangians L₁ L₂) (b₁ : Module.Basis ι F L₁) (r : Fˣ) :
    Submodule.span F (Set.range fun j : ι ↦ ω.transverseCSBasis hnd htr b₁ r (Sum.inr j)) = L₂ := by
  let b₂ : Module.Basis ι F L₂ :=
    (b₁.dualBasis.map (DistribMulAction.toLinearEquiv F (Module.Dual F L₁) r)).map
      (ω.transversePairingEquiv hnd htr).symm
  have hrng : (Set.range fun j : ι ↦ ω.transverseCSBasis hnd htr b₁ r (Sum.inr j)) =
      L₂.subtype '' Set.range b₂ := by ext v; simp [b₂, Set.mem_range]
  rw [hrng, Submodule.span_image, b₂.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Every pair of transverse Lagrangians `(L₁, L₂)` of a `2n`-dimensional nondegenerate bilinear
space `(V, ω)` admits an adapted conformal symplectic basis with factor `r : Fˣ`. -/
theorem exists_conformalSymplecticBasis_of_transverse (hnd : ω.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank F V = 2 * n) (htr : ω.AreTransverseLagrangians L₁ L₂) (r : Fˣ) :
    ∃ b : Module.Basis (Fin n ⊕ Fin n) F V, ω.IsConformalSymplecticBasis r b ∧
      Submodule.span F (Set.range fun i : Fin n ↦ b (Sum.inl i)) = L₁ ∧
      Submodule.span F (Set.range fun j : Fin n ↦ b (Sum.inr j)) = L₂ := by
  have hdimL₁ : Module.finrank F L₁ = n := by
    have h2 := htr.isLagrangian_left.two_mul_finrank hnd; omega
  let b₁ : Module.Basis (Fin n) F L₁ := (Module.finBasis F L₁).reindex (finCongr hdimL₁)
  exact ⟨ω.transverseCSBasis hnd htr b₁ r,
    ω.isConformalSymplecticBasis_transverseCSBasis hnd htr b₁ r,
    ω.span_transverseCSBasis_inl hnd htr b₁ r, ω.span_transverseCSBasis_inr hnd htr b₁ r⟩
end TransverseCSBasisField

section CSBasisWitnesses
variable {R ι : Type*} [CommRing R]

/-- Standard alternating conformal symplectic bilinear form on `ι ⊕ ι → R` scaled by `r : Rˣ`. -/
def conformalSymplecticStdForm [Fintype ι] (r : Rˣ) : BilinForm R (ι ⊕ ι → R) :=
  ∑ i : ι, (r : R) •
    ((LinearMap.mul R R).compl₁₂ (LinearMap.proj (Sum.inl i)) (LinearMap.proj (Sum.inr i)) -
      (LinearMap.mul R R).compl₁₂ (LinearMap.proj (Sum.inr i)) (LinearMap.proj (Sum.inl i)))

@[simp, grind =] lemma conformalSymplecticStdForm_apply [Fintype ι] (r : Rˣ) (x y : ι ⊕ ι → R) :
    conformalSymplecticStdForm r x y =
      ∑ i : ι, (r : R) * (x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i)) := by
  simp [conformalSymplecticStdForm]

/-- `conformalSymplecticStdForm r` is alternating in every characteristic. -/
theorem isAlt_conformalSymplecticStdForm [Fintype ι] (r : Rˣ) :
    (conformalSymplecticStdForm (ι := ι) r).IsAlt := fun x ↦ by
  rw [conformalSymplecticStdForm_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- Positive witness: `Pi.basisFun R (ι ⊕ ι)` is a conformal symplectic basis for
`conformalSymplecticStdForm r` with unit factor `r`. -/
theorem isConformalSymplecticBasis_conformalSymplecticStdForm [Fintype ι] [DecidableEq ι] (r : Rˣ) :
    (conformalSymplecticStdForm (ι := ι) r).IsConformalSymplecticBasis r
      (Pi.basisFun R (ι ⊕ ι)) := by
  refine ⟨fun i j ↦ by simp [Pi.basisFun_apply], fun i j ↦ by simp [Pi.basisFun_apply],
    fun i j ↦ ?_⟩
  rw [conformalSymplecticStdForm_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp [Pi.basisFun_apply]
    · simp [Pi.basisFun_apply, hij]
  · intro k _ hk; simp [Pi.basisFun_apply, hk]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Negative `[Nontrivial R]` witness: no basis is conformal symplectic for the zero form. -/
theorem not_isConformalSymplecticBasis_zero [Nontrivial R] [Nonempty ι] [DecidableEq ι] (r : Rˣ)
    (b : Module.Basis (ι ⊕ ι) R (ι ⊕ ι → R)) :
    ¬ (0 : BilinForm R (ι ⊕ ι → R)).IsConformalSymplecticBasis r b := by
  obtain ⟨i⟩ := ‹Nonempty ι›; intro h
  have hi := h.2.2 i i; simp only [LinearMap.zero_apply, ↓reduceIte] at hi; exact r.ne_zero hi.symm
end CSBasisWitnesses

/-- Positive `[Nontrivial R]` witness on `Fin 2 ⊕ Fin 2 → R` for any unit `r : Rˣ`. -/
theorem exists_isConformalSymplecticBasis (R : Type*) [CommRing R] [Nontrivial R] (r : Rˣ) :
    ∃ (ω : BilinForm R (Fin 2 ⊕ Fin 2 → R))
      (b : Module.Basis (Fin 2 ⊕ Fin 2) R (Fin 2 ⊕ Fin 2 → R)),
      ω.IsAlt ∧ ω ≠ 0 ∧ ω.IsConformalSymplecticBasis r b := by
  refine ⟨conformalSymplecticStdForm r, Pi.basisFun R (Fin 2 ⊕ Fin 2),
    isAlt_conformalSymplecticStdForm r, fun h0 ↦ ?_,
    isConformalSymplecticBasis_conformalSymplecticStdForm r⟩
  have h1 := (isConformalSymplecticBasis_conformalSymplecticStdForm (ι := Fin 2) r).2.2 0 0
  rw [h0] at h1; simp only [LinearMap.zero_apply, ↓reduceIte] at h1; exact r.ne_zero h1.symm

/-- Basis-level negative `[Nontrivial R]` witness on `(Fin 2 ⊕ Fin 2 → R)`: swapping `Sum.inl 1`
and `Sum.inr 0` destroys isotropy of the `Sum.inl` block for every `r : Rˣ`. -/
theorem exists_not_isConformalSymplecticBasis (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ b : Module.Basis (Fin 2 ⊕ Fin 2) R (Fin 2 ⊕ Fin 2 → R),
      ∀ r : Rˣ, ¬ (conformalSymplecticStdForm (1 : Rˣ)).IsConformalSymplecticBasis r b := by
  let σ : Equiv.Perm (Fin 2 ⊕ Fin 2) := Equiv.swap (Sum.inl (1 : Fin 2)) (Sum.inr (0 : Fin 2))
  refine ⟨(Pi.basisFun R (Fin 2 ⊕ Fin 2)).reindex σ, fun r h ↦ ?_⟩
  have h01 := h.1 0 1
  have hσ0 : σ.symm (Sum.inl 0) = Sum.inl 0 := by decide
  have hσ1 : σ.symm (Sum.inl 1) = Sum.inr 0 := by decide
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, hσ0, hσ1] at h01
  have hstd := (isConformalSymplecticBasis_conformalSymplecticStdForm (ι := Fin 2) (1 : Rˣ)).2.2 0 0
  rw [h01] at hstd; simp at hstd
end LinearMap.BilinForm
