module

public import TauCeti.AlgebraicGeometry.Grassmannian.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Canonical Isomorphism Between Rank-One Grassmannians and `Proj (Sym_R M)`

Let `R` be an arbitrary commutative ring and let `M` be an arbitrary `R`-module. This module
establishes Grothendieck's unconditional rank-one Grassmannian identification
`Module.Grassmannian.scheme R M 1 ≅ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)`
over `Spec (.of R)`:

1. **Affine chart dehomogenization**: for every `x : M`, dehomogenization
   `ChartAlgebra.dehomogenize R x : SymmetricAlgebra R M →ₐ[R] ChartAlgebra R (fun _ : Fin 1 ↦ x)`
   maps `SymmetricAlgebra.ι R M x` to `1` and descends to the `R`-algebra isomorphism
   `ChartAlgebra.rankOneAwayAlgEquiv R x` from the degree-zero homogeneous localization away from
   `SymmetricAlgebra.ι R M x`.
2. **Glued scheme and slice isomorphisms**: gluing `rankOneAwayAlgEquiv` across singleton charts
   yields `rankOneToProj`, `projToRankOne`, `rankOneIsoProj`, and the slice isomorphism
   `rankOneOverIsoProj` in `Over (Spec (.of R))`.

## Main declarations

* `Module.Grassmannian.ChartAlgebra.dehomogenize`,
  `Module.Grassmannian.ChartAlgebra.rankOneAwayAlgEquiv`,
  `Module.Grassmannian.rankOneToProj`, `Module.Grassmannian.projToRankOne`,
  `Module.Grassmannian.rankOneIsoProj`, `Module.Grassmannian.rankOneOverIsoProj`,
  `Module.Grassmannian.nonempty_scheme_and_proj_int_fin_two_one`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

/-! ### 1. Affine chart dehomogenization and homogeneous localization equivalence -/

namespace ChartAlgebra

section RankOneAlg

universe u v
variable (R : Type u) [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Dehomogenization `R`-algebra homomorphism from `SymmetricAlgebra R M` to the singleton rank-`1`
chart coordinate algebra `ChartAlgebra R (fun _ : Fin 1 ↦ x)`, sending `SymmetricAlgebra.ι R M m`
to `universalLinearMap R (fun _ : Fin 1 ↦ x) m 0`. -/
noncomputable def dehomogenize (x : M) :
    SymmetricAlgebra R M →ₐ[R] ChartAlgebra R (fun _ : Fin 1 ↦ x) :=
  SymmetricAlgebra.lift (LinearMap.proj (0 : Fin 1) ∘ₗ universalLinearMap R (fun _ : Fin 1 ↦ x))

/-- Defining formula for `ChartAlgebra.dehomogenize`. -/
theorem dehomogenize_def (x : M) :
    dehomogenize R x = SymmetricAlgebra.lift
      (LinearMap.proj (0 : Fin 1) ∘ₗ universalLinearMap R (fun _ : Fin 1 ↦ x)) := (rfl)

/-- `ChartAlgebra.dehomogenize R x` sends `SymmetricAlgebra.ι R M m` to
`universalLinearMap R (fun _ : Fin 1 ↦ x) m 0`. -/
@[simp]
theorem dehomogenize_ι (x m : M) :
    dehomogenize R x (SymmetricAlgebra.ι R M m) =
      universalLinearMap R (fun _ : Fin 1 ↦ x) m 0 := by simp [dehomogenize_def]

/-- `ChartAlgebra.dehomogenize R x` sends `SymmetricAlgebra.ι R M x` to `1`. -/
theorem dehomogenize_ι_self (x : M) : dehomogenize R x (SymmetricAlgebra.ι R M x) = 1 :=
  (dehomogenize_ι R x x).trans (congrFun (universalLinearMap_apply_self R (fun _ : Fin 1 ↦ x) 0) 0)

private theorem isUnit_dehomogenize_ι_self (x : M) :
    IsUnit ((dehomogenize R x).toRingHom (SymmetricAlgebra.ι R M x)) := by
  change IsUnit (dehomogenize R x (SymmetricAlgebra.ι R M x))
  rw [dehomogenize_ι_self]; exact isUnit_one

private theorem unit_eq_one_of_val_eq_one {S : Type*} [Monoid S] {s : S} (hu : IsUnit s)
    (hs : s = 1) : hu.unit = 1 := Units.ext hs

private noncomputable def awayToRankOneAlgHom (x : M) :
    HomogeneousLocalization.Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (SymmetricAlgebra.ι R M x) →ₐ[R] ChartAlgebra R (fun _ : Fin 1 ↦ x) where
  toRingHom := HomogeneousLocalization.Away.lift
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
    (dehomogenize R x).toRingHom (isUnit_dehomogenize_ι_self R x)
  commutes' r := by
    rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
    change HomogeneousLocalization.Away.lift _ _ _ (algebraMap _ _ (algebraMap R _ r)) = _
    rw [HomogeneousLocalization.Away.lift_algebraMap]
    exact (dehomogenize R x).commutes r

private noncomputable def rankOneToAwayLinearMap (x : M) :
    M →ₗ[R] Fin 1 → HomogeneousLocalization.Away
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x) :=
  LinearMap.pi fun _ ↦
    HomogeneousLocalization.Away.mkLinearMap
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) 1 ∘ₗ
      (LinearEquiv.ofEq _ _ (congrArg (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
        (one_smul ℕ 1).symm)).toLinearMap ∘ₗ
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R M).symm.toLinearMap

private theorem rankOneToAwayLinearMap_apply (x m : M) (i : Fin 1) :
    rankOneToAwayLinearMap R x m i = HomogeneousLocalization.Away.mk
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) 1 (SymmetricAlgebra.ι R M m)
      (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) := by
  apply HomogeneousLocalization.val_injective
  simp [rankOneToAwayLinearMap, HomogeneousLocalization.Away.val_mk]

private theorem rankOneToAwayLinearMap_self (x : M) (i : Fin 1) :
    rankOneToAwayLinearMap R x x = Pi.single i 1 := by
  funext j; fin_cases i; fin_cases j
  rw [rankOneToAwayLinearMap_apply, Pi.single_eq_same]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one, ← Localization.mk_one,
    Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp)

private noncomputable def rankOneToAwayAlgHom (x : M) :
    ChartAlgebra R (fun _ : Fin 1 ↦ x) →ₐ[R] HomogeneousLocalization.Away
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x) :=
  (homEquiv R (fun _ : Fin 1 ↦ x)).symm
    ⟨rankOneToAwayLinearMap R x, rankOneToAwayLinearMap_self R x⟩

private theorem awayToRankOne_comp_rankOneToAway (x : M) :
    (awayToRankOneAlgHom R x).comp (rankOneToAwayAlgHom R x) =
      AlgHom.id R (ChartAlgebra R (fun _ : Fin 1 ↦ x)) :=
  hom_ext R (fun _ : Fin 1 ↦ x) fun m j ↦ by
    fin_cases j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, rankOneToAwayAlgHom,
      homEquiv_symm_apply_universalLinearMap, rankOneToAwayLinearMap_apply, awayToRankOneAlgHom,
      AlgHom.coe_mk, HomogeneousLocalization.Away.lift_mk,
      unit_eq_one_of_val_eq_one (isUnit_dehomogenize_ι_self R x) (dehomogenize_ι_self R x),
      one_pow, inv_one, Units.val_one, mul_one]
    exact dehomogenize_ι R x m

private theorem rankOneToAway_comp_awayToRankOne (x : M) :
    (rankOneToAwayAlgHom R x).comp (awayToRankOneAlgHom R x) = AlgHom.id R _ := by
  refine AlgHom.ext fun z ↦ ?_
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) z
  apply HomogeneousLocalization.val_injective
  simp only [AlgHom.comp_apply, AlgHom.id_apply, awayToRankOneAlgHom, AlgHom.coe_mk,
    HomogeneousLocalization.Away.lift_mk,
    unit_eq_one_of_val_eq_one (isUnit_dehomogenize_ι_self R x) (dehomogenize_ι_self R x),
    one_pow, inv_one, Units.val_one, mul_one]
  change (rankOneToAwayAlgHom R x (dehomogenize R x a)).val = _
  rw [HomogeneousLocalization.Away.val_mk]; rw [smul_eq_mul, mul_one] at ha
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp only [AlgHom.commutes, HomogeneousLocalization.val_algebraMap]
    rw [IsScalarTower.algebraMap_apply R (SymmetricAlgebra R M)
      (Localization.Away (SymmetricAlgebra.ι R M x)), ← Localization.mk_one_eq_algebraMap,
      Localization.mk_eq_mk_iff]
    exact Localization.r_of_eq (by simp)
  | add u v _ _ _ ihu ihv =>
    rw [map_add, map_add, HomogeneousLocalization.val_add, ihu, ihv, Localization.add_mk_self]
  | mem_mul b hb _ u _ ih =>
    obtain ⟨m, rfl⟩ := hb
    rw [map_mul, map_mul, HomogeneousLocalization.val_mul, ih, dehomogenize_ι, rankOneToAwayAlgHom,
      homEquiv_symm_apply_universalLinearMap, rankOneToAwayLinearMap_apply,
      HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
    congr 1; ext; simp [pow_succ, mul_comm]

/-- Canonical `R`-algebra isomorphism between the degree-zero homogeneous localization of
`SymmetricAlgebra R M` away from `SymmetricAlgebra.ι R M x` and `ChartAlgebra R (fun _ : Fin 1 ↦ x)`
sending `a / ι(x)^n` to `dehomogenize R x a`. -/
noncomputable def rankOneAwayAlgEquiv (x : M) :
    HomogeneousLocalization.Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (SymmetricAlgebra.ι R M x) ≃ₐ[R] ChartAlgebra R (fun _ : Fin 1 ↦ x) :=
  AlgEquiv.ofAlgHom (awayToRankOneAlgHom R x) (rankOneToAwayAlgHom R x)
    (awayToRankOne_comp_rankOneToAway R x) (rankOneToAway_comp_awayToRankOne R x)

/-- `rankOneAwayAlgEquiv R x` evaluates on `a / ι(x)^n` as `dehomogenize R x a`. -/
@[simp]
theorem rankOneAwayAlgEquiv_mk (x : M) (n : ℕ) (a : SymmetricAlgebra R M)
    (ha : a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M (n • 1)) :
    rankOneAwayAlgEquiv R x (HomogeneousLocalization.Away.mk
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) n a ha) =
      dehomogenize R x a := by
  change awayToRankOneAlgHom R x _ = _
  simp only [awayToRankOneAlgHom, AlgHom.coe_mk, HomogeneousLocalization.Away.lift_mk,
    unit_eq_one_of_val_eq_one (isUnit_dehomogenize_ι_self R x) (dehomogenize_ι_self R x),
    one_pow, inv_one, Units.val_one, mul_one]
  rfl

/-- `rankOneAwayAlgEquiv R x` maps `ι(m) / ι(x)` to
`universalLinearMap R (fun _ : Fin 1 ↦ x) m 0`. -/
theorem rankOneAwayAlgEquiv_ι_over_self (x m : M) :
    rankOneAwayAlgEquiv R x (HomogeneousLocalization.Away.mk
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) 1 (SymmetricAlgebra.ι R M m)
      (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m)) =
      universalLinearMap R (fun _ : Fin 1 ↦ x) m 0 := by
  rw [rankOneAwayAlgEquiv_mk, dehomogenize_ι]

/-- `(rankOneAwayAlgEquiv R x).symm` sends universal coordinate `(m, j)` to `ι(m) / ι(x)`. -/
@[simp]
theorem rankOneAwayAlgEquiv_symm_universalLinearMap (x m : M) (j : Fin 1) :
    (rankOneAwayAlgEquiv R x).symm (universalLinearMap R (fun _ : Fin 1 ↦ x) m j) =
      HomogeneousLocalization.Away.mk (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) 1 (SymmetricAlgebra.ι R M m)
        (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) := by
  change rankOneToAwayAlgHom R x _ = _
  rw [rankOneToAwayAlgHom, homEquiv_symm_apply_universalLinearMap, rankOneToAwayLinearMap_apply]

private noncomputable def tupleOneAlgEquiv {x : Fin 1 → M} :
    ChartAlgebra R (fun _ : Fin 1 ↦ x 0) ≃ₐ[R] ChartAlgebra R x :=
  AlgEquiv.ofAlgHom
    ((homEquiv R _).symm ⟨universalLinearMap R x,
      fun i ↦ by fin_cases i; exact universalLinearMap_apply_self R x 0⟩)
    ((homEquiv R x).symm ⟨universalLinearMap R (fun _ : Fin 1 ↦ x 0),
      fun i ↦ by fin_cases i; exact universalLinearMap_apply_self R (fun _ : Fin 1 ↦ x 0) 0⟩)
    (hom_ext R x fun m j ↦ by simp) (hom_ext R _ fun m j ↦ by simp)

@[simp]
private theorem tupleOneAlgEquiv_universalLinearMap {x : Fin 1 → M} (m : M) (j : Fin 1) :
    tupleOneAlgEquiv R (universalLinearMap R (fun _ : Fin 1 ↦ x 0) m j) =
      universalLinearMap R x m j := by simp [tupleOneAlgEquiv]

@[simp]
private theorem tupleOneAlgEquiv_const (x : M) :
    tupleOneAlgEquiv R (x := fun _ : Fin 1 ↦ x) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective <| hom_ext R _ fun m j ↦ by simp

end RankOneAlg

end ChartAlgebra

/-! ### 2. Glued rank-one isomorphism `scheme R M 1 ≅ Proj (Sym_R M)` -/

section RankOneScheme

universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

private noncomputable def rankOneChartToProj (x : Fin 1 → M) :
    Spec (.of (ChartAlgebra R x)) ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) :=
  Spec.map (CommRingCat.ofHom
    ((ChartAlgebra.rankOneAwayAlgEquiv R (x 0)).trans (ChartAlgebra.tupleOneAlgEquiv R) :
      _ →+* ChartAlgebra R x)) ≫
    Proj.awayι (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (x 0))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (x 0)) one_pos

private theorem lift_comp_tupleOne_rankOneAway_eq {B : Type u} [CommRing B] [Algebra R B]
    (y : Fin 1 → M) (f : ChartAlgebra R y →ₐ[R] B) (φ : SymmetricAlgebra R M →+* B)
    (hφ : φ = (f.comp ((ChartAlgebra.tupleOneAlgEquiv R (x := y)).toAlgHom.comp
      (ChartAlgebra.dehomogenize R (y 0)))).toRingHom)
    (hf : IsUnit (φ (SymmetricAlgebra.ι R M (y 0)))) :
    (f : ChartAlgebra R y →+* B).comp ((ChartAlgebra.rankOneAwayAlgEquiv R (y 0)).trans
        (ChartAlgebra.tupleOneAlgEquiv R (x := y)) : _ →+* ChartAlgebra R y) =
      HomogeneousLocalization.Away.lift (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
        φ hf := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (y 0)) z
  change f (ChartAlgebra.tupleOneAlgEquiv R (ChartAlgebra.rankOneAwayAlgEquiv R (y 0) _)) =
    HomogeneousLocalization.Away.lift _ _ hf _
  rw [ChartAlgebra.rankOneAwayAlgEquiv_mk, HomogeneousLocalization.Away.lift_mk]
  have hu : hf.unit = 1 := Units.ext <| by
    change φ (SymmetricAlgebra.ι R M (y 0)) = 1
    rw [hφ]
    change f (ChartAlgebra.tupleOneAlgEquiv R
      (ChartAlgebra.dehomogenize R (y 0) (SymmetricAlgebra.ι R M (y 0)))) = 1
    rw [ChartAlgebra.dehomogenize_ι, ChartAlgebra.tupleOneAlgEquiv_universalLinearMap,
      congrFun (ChartAlgebra.universalLinearMap_apply_self R y 0) 0, Pi.single_eq_same, map_one]
  rw [hu, one_pow, inv_one, Units.val_one, mul_one, hφ]; rfl

private theorem overlap_rankOneToProj_eq (x y : Fin 1 → M) :
    Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) ≫
        rankOneChartToProj R M x =
      (Spec.map (CommRingCat.ofHom (transitionAlgEquiv R x y : _ →+* OverlapAlgebra R x y)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)))) ≫
        rankOneChartToProj R M y := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  let f₁ : ChartAlgebra R x →ₐ[R] OverlapAlgebra R x y := IsScalarTower.toAlgHom R _ _
  let f₂ : ChartAlgebra R y →ₐ[R] OverlapAlgebra R x y :=
    (transitionAlgEquiv R x y : OverlapAlgebra R y x →ₐ[R] _).comp (IsScalarTower.toAlgHom R _ _)
  let φₐ := f₁.comp ((ChartAlgebra.tupleOneAlgEquiv R).toAlgHom.comp
    (ChartAlgebra.dehomogenize R (x 0)))
  let ψₐ := f₂.comp ((ChartAlgebra.tupleOneAlgEquiv R).toAlgHom.comp
    (ChartAlgebra.dehomogenize R (y 0)))
  have hφm (m : M) : φₐ (SymmetricAlgebra.ι R M m) =
      algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y)
        (ChartAlgebra.universalLinearMap R x m 0) := by simp [φₐ, f₁]
  have hψm (m : M) : ψₐ (SymmetricAlgebra.ι R M m) = transitionAlgEquiv R x y
      (algebraMap (ChartAlgebra R y) _ (ChartAlgebra.universalLinearMap R y m 0)) := by
    simp [ψₐ, f₂]
  have hx_unit : IsUnit (φₐ.toRingHom (SymmetricAlgebra.ι R M (x 0))) := by
    change IsUnit (φₐ (SymmetricAlgebra.ι R M (x 0)))
    rw [hφm, congrFun (ChartAlgebra.universalLinearMap_apply_self R x 0) 0, Pi.single_eq_same,
      map_one]; exact isUnit_one
  have hy_det : ChartAlgebra.transitionDet R x y = ChartAlgebra.universalLinearMap R x (y 0) 0 := by
    rw [ChartAlgebra.transitionDet_def, Matrix.det_fin_one, ChartAlgebra.transitionMatrix_apply]
  have hy_unit : IsUnit (φₐ.toRingHom (SymmetricAlgebra.ι R M (y 0))) := by
    change IsUnit (φₐ (SymmetricAlgebra.ι R M (y 0))); rw [hφm, ← hy_det]
    exact IsLocalization.Away.algebraMap_isUnit (ChartAlgebra.transitionDet R x y)
  have hψ_unit : IsUnit (ψₐ.toRingHom (SymmetricAlgebra.ι R M (y 0))) := by
    change IsUnit (ψₐ (SymmetricAlgebra.ι R M (y 0)))
    rw [hψm, congrFun (ChartAlgebra.universalLinearMap_apply_self R y 0) 0, Pi.single_eq_same,
      map_one, map_one]; exact isUnit_one
  have hlhs : Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R x) (OverlapAlgebra R x y))) ≫
      rankOneChartToProj R M x =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 φₐ.toRingHom hx_unit)) ≫
        Proj.awayι 𝒜 (SymmetricAlgebra.ι R M (x 0))
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (x 0)) one_pos := by
    rw [rankOneChartToProj, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h) ≫ _)
      (lift_comp_tupleOne_rankOneAway_eq R M x f₁ φₐ.toRingHom rfl hx_unit)
  have hrhs : (Spec.map (CommRingCat.ofHom (transitionAlgEquiv R x y : _ →+* _)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ChartAlgebra R y) (OverlapAlgebra R y x)))) ≫
        rankOneChartToProj R M y =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜 φₐ.toRingHom hy_unit)) ≫
        Proj.awayι 𝒜 (SymmetricAlgebra.ι R M (y 0))
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (y 0)) one_pos := by
    rw [rankOneChartToProj, Category.assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 3
    refine (lift_comp_tupleOne_rankOneAway_eq R M y f₂ ψₐ.toRingHom rfl hψ_unit).trans
      (HomogeneousLocalization.Away.lift_eq_of_forall_mem ψₐ.toRingHom φₐ.toRingHom hy_unit.unit
        (fun n a ha ↦ AlgHom.apply_eq_pow_mul_of_forall_ι_eq ψₐ φₐ
          (hy_unit.unit : OverlapAlgebra R x y) (fun m ↦ ?_) ha)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (y 0)) hy_unit hψ_unit).symm
    have htm := congrFun (transitionMatrix_mulVec_transitionAlgEquiv (R := R) x y m) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, RingHom.mapMatrix_apply,
      Matrix.map_apply, ChartAlgebra.transitionMatrix_apply] at htm
    rw [hφm, hψm, ← htm]; congr 1; exact ((IsUnit.unit_spec hy_unit).trans (hφm (y 0))).symm
  rw [hlhs, hrhs]
  exact Proj.SpecMap_awayLift_awayι_eq φₐ.toRingHom
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (x 0)) one_pos
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (y 0)) one_pos hx_unit hy_unit

/-- The canonical morphism of schemes from `scheme R M 1` to
`Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)`, glued from `rankOneAwayAlgEquiv`. -/
noncomputable def rankOneToProj :
    scheme R M 1 ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) :=
  (chartOpenCover R M 1).glueMorphisms (rankOneChartToProj R M) fun x y ↦ by
    have hpb := isPullback_chartι (R := R) x y
    rw [← hpb.isoPullback_inv_fst_assoc, ← hpb.isoPullback_inv_snd_assoc]
    exact congrArg (hpb.isoPullback.inv ≫ ·) (overlap_rankOneToProj_eq R M x y)

/-- `rankOneToProj R M` intertwines the singleton Grassmannian chart at `x` with `Proj.awayι` at
`SymmetricAlgebra.ι R M x` via `ChartAlgebra.rankOneAwayAlgEquiv R x`. -/
@[reassoc (attr := simp)]
theorem chartι_singleton_rankOneToProj (x : M) :
    chartι R (fun _ : Fin 1 ↦ x) ≫ rankOneToProj R M =
      Spec.map (CommRingCat.ofHom
        (ChartAlgebra.rankOneAwayAlgEquiv R x : _ →+* ChartAlgebra R (fun _ : Fin 1 ↦ x))) ≫
        Proj.awayι (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x)
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) one_pos := by
  have h : chartι R (fun _ : Fin 1 ↦ x) ≫ rankOneToProj R M =
      rankOneChartToProj R M (fun _ : Fin 1 ↦ x) :=
    (chartOpenCover R M 1).ι_glueMorphisms _ _ (fun _ : Fin 1 ↦ x)
  rw [h, rankOneChartToProj, ChartAlgebra.tupleOneAlgEquiv_const]; rfl

private theorem irrelevant_le_span_ι :
    (HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).toIdeal ≤
      Ideal.span (Set.range (SymmetricAlgebra.ι R M)) := by
  classical
  intro z hz
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  rw [← DirectSum.sum_support_decompose 𝒜 z]
  refine Ideal.sum_mem _ fun d _ ↦ ?_
  by_cases hd0 : d = 0
  · subst hd0
    have hz0 : (DirectSum.decompose 𝒜 z 0 : SymmetricAlgebra R M) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff 𝒜 z).mp hz
    rw [hz0]; exact Ideal.zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    have hle : (LinearMap.range (SymmetricAlgebra.ι R M) ^ (k + 1) :
        Submodule R (SymmetricAlgebra R M)) ≤
        (Ideal.span (Set.range (SymmetricAlgebra.ι R M))).restrictScalars R := by
      rw [pow_succ']
      exact fun _ hp ↦ Submodule.mul_induction_on hp
        (fun a ha b _ ↦ Ideal.mul_mem_right b _ (Ideal.subset_span ha)) (fun _ _ ↦ add_mem)
    exact hle (SetLike.coe_mem _)

private noncomputable def symProjAffineOpenCover :
    (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M) (fun _ ↦ one_pos)
    (irrelevant_le_span_ι R M)

private noncomputable def awayChartToRankOne (x : M) :
    Spec (.of (HomogeneousLocalization.Away
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x))) ⟶
      scheme R M 1 :=
  Spec.map (CommRingCat.ofHom (ChartAlgebra.rankOneAwayAlgEquiv R x).symm.toRingHom) ≫
    chartι R (fun _ : Fin 1 ↦ x)

private theorem awayChartToRankOne_comp_rankOneToProj (x : M) :
    awayChartToRankOne R M x ≫ rankOneToProj R M =
      Proj.awayι (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) one_pos := by
  rw [awayChartToRankOne, Category.assoc, chartι_singleton_rankOneToProj,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  have hid : (ChartAlgebra.rankOneAwayAlgEquiv R x).symm.toRingHom.comp
      (ChartAlgebra.rankOneAwayAlgEquiv R x : _ →+* _) = RingHom.id _ :=
    RingHom.ext fun z ↦ (ChartAlgebra.rankOneAwayAlgEquiv R x).symm_apply_apply z
  rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

private theorem awayChartToRankOne_glue (x y : (symProjAffineOpenCover R M).openCover.I₀) :
    pullback.fst ((symProjAffineOpenCover R M).openCover.f x)
          ((symProjAffineOpenCover R M).openCover.f y) ≫ awayChartToRankOne R M x =
      pullback.snd ((symProjAffineOpenCover R M).openCover.f x)
          ((symProjAffineOpenCover R M).openCover.f y) ≫ awayChartToRankOne R M y := by
  let x₀ : M := x; let y₀ : M := y
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  let hx := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x₀
  let hy := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M y₀
  let iso := Proj.pullbackAwayιIso 𝒜 hx one_pos hy one_pos
    (rfl : SymmetricAlgebra.ι R M x₀ * SymmetricAlgebra.ι R M y₀ = _)
  refine (cancel_epi iso.inv).mp ?_
  change (iso.inv ≫ pullback.fst (Proj.awayι 𝒜 _ hx one_pos) (Proj.awayι 𝒜 _ hy one_pos)) ≫
      awayChartToRankOne R M x₀ =
    (iso.inv ≫ pullback.snd (Proj.awayι 𝒜 _ hx one_pos) (Proj.awayι 𝒜 _ hy one_pos)) ≫
      awayChartToRankOne R M y₀
  rw [Proj.pullbackAwayιIso_inv_fst 𝒜 hx one_pos hy one_pos rfl,
    Proj.pullbackAwayιIso_inv_snd 𝒜 hx one_pos hy one_pos rfl, awayChartToRankOne,
    awayChartToRankOne, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  let A := HomogeneousLocalization.Away 𝒜 (SymmetricAlgebra.ι R M x₀ * SymmetricAlgebra.ι R M y₀)
  let g₁ : ChartAlgebra R (fun _ : Fin 1 ↦ x₀) →ₐ[R] A :=
    { toRingHom := (HomogeneousLocalization.awayMap 𝒜 hy rfl).comp
        (ChartAlgebra.rankOneAwayAlgEquiv R x₀).symm.toRingHom
      commutes' r := by
        change HomogeneousLocalization.awayMap 𝒜 hy rfl
          ((ChartAlgebra.rankOneAwayAlgEquiv R x₀).symm (algebraMap R _ r)) = algebraMap R A r
        rw [AlgEquiv.commutes, HomogeneousLocalization.awayMap_algebraMap] }
  let g₂ : ChartAlgebra R (fun _ : Fin 1 ↦ y₀) →ₐ[R] A :=
    { toRingHom := (HomogeneousLocalization.awayMap 𝒜 hx (mul_comm _ _)).comp
        (ChartAlgebra.rankOneAwayAlgEquiv R y₀).symm.toRingHom
      commutes' r := by
        change HomogeneousLocalization.awayMap 𝒜 hx (mul_comm _ _)
          ((ChartAlgebra.rankOneAwayAlgEquiv R y₀).symm (algebraMap R _ r)) = algebraMap R A r
        rw [AlgEquiv.commutes, HomogeneousLocalization.awayMap_algebraMap] }
  refine (specMap_comp_chartι_eq_iff (fun _ : Fin 1 ↦ x₀) (fun _ : Fin 1 ↦ y₀) g₁ g₂).2 ?_
  ext1; rw [toSubmodule_chartHomEquiv_apply, toSubmodule_chartHomEquiv_apply]
  have hrel (m : M) : g₁ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ x₀) m 0) =
      g₁ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ x₀) y₀ 0) *
        g₂ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ y₀) m 0) := by
    change HomogeneousLocalization.awayMap 𝒜 hy rfl
        ((ChartAlgebra.rankOneAwayAlgEquiv R x₀).symm _) =
      HomogeneousLocalization.awayMap 𝒜 hy rfl ((ChartAlgebra.rankOneAwayAlgEquiv R x₀).symm _) *
        HomogeneousLocalization.awayMap 𝒜 hx (mul_comm _ _)
          ((ChartAlgebra.rankOneAwayAlgEquiv R y₀).symm _)
    rw [ChartAlgebra.rankOneAwayAlgEquiv_symm_universalLinearMap,
      ChartAlgebra.rankOneAwayAlgEquiv_symm_universalLinearMap,
      ChartAlgebra.rankOneAwayAlgEquiv_symm_universalLinearMap,
      HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
      HomogeneousLocalization.awayMap_mk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, Localization.mk_eq_mk_iff]
    exact Localization.r_of_eq (by simp; ring)
  have hmul_one : g₁ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ x₀) y₀ 0) *
      g₂ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ y₀) x₀ 0) = 1 := by
    rw [← hrel x₀,
      congrFun (ChartAlgebra.universalLinearMap_apply_self R (fun _ : Fin 1 ↦ x₀) 0) 0,
      Pi.single_eq_same, map_one]
  let f₁ := (g₁.toLinearMap.compLeft (Fin 1) ∘ₗ
    ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ x₀)).liftBaseChange A
  let f₂ := (g₂.toLinearMap.compLeft (Fin 1) ∘ₗ
    ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ y₀)).liftBaseChange A
  have hf12 (v : A ⊗[R] M) : f₁ v 0 =
      g₁ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ x₀) y₀ 0) * f₂ v 0 := by
    induction v using TensorProduct.inductionOn with
    | tmul a m =>
      change a * g₁ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ x₀) m 0) =
        g₁ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ x₀) y₀ 0) *
          (a * g₂ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ y₀) m 0))
      rw [hrel m]; ring
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [map_add, Pi.add_apply] at hv₁ hv₂ ⊢; rw [hv₁, hv₂, mul_add]
  ext v; change f₁ v = 0 ↔ f₂ v = 0
  refine ⟨fun hv1 ↦ funext fun j ↦ ?_, fun hv2 ↦ funext fun j ↦ ?_⟩
  · fin_cases j
    have hv0 : f₁ v 0 = 0 := congrFun hv1 0
    have hcomm := (mul_comm _ _).trans hmul_one
    change f₂ v 0 = 0
    calc f₂ v 0 = 1 * f₂ v 0 := (one_mul _).symm
      _ = (g₂ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ y₀) x₀ 0) *
            g₁ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ x₀) y₀ 0)) * f₂ v 0 := by
          rw [hcomm]
      _ = g₂ (ChartAlgebra.universalLinearMap R (fun _ : Fin 1 ↦ y₀) x₀ 0) * f₁ v 0 := by
          rw [mul_assoc, ← hf12 v]
      _ = 0 := by rw [hv0, mul_zero]
  · fin_cases j
    have hv0 : f₂ v 0 = 0 := congrFun hv2 0
    change f₁ v 0 = 0; rw [hf12 v, hv0, mul_zero]

/-- The explicit inverse morphism from `Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)`
to `scheme R M 1`, glued across the degree-one standard opens `D₊(ι x)` (`x : M`). -/
noncomputable def projToRankOne :
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ⟶ scheme R M 1 :=
  (symProjAffineOpenCover R M).openCover.glueMorphisms
    (fun x ↦ awayChartToRankOne R M x) (awayChartToRankOne_glue R M)

/-- `projToRankOne R M` intertwines `Proj.awayι` at `SymmetricAlgebra.ι R M x` with the singleton
Grassmannian chart at `x` via `(ChartAlgebra.rankOneAwayAlgEquiv R x).symm`. -/
@[reassoc (attr := simp)]
theorem awayι_projToRankOne (x : M) :
    Proj.awayι (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) one_pos ≫
      projToRankOne R M =
      Spec.map (CommRingCat.ofHom ((ChartAlgebra.rankOneAwayAlgEquiv R x).symm : _ →+* _)) ≫
        chartι R (fun _ : Fin 1 ↦ x) :=
  (symProjAffineOpenCover R M).openCover.ι_glueMorphisms _ _ x

private theorem projToRankOne_rankOneToProj :
    projToRankOne R M ≫ rankOneToProj R M =
      𝟙 (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) :=
  (symProjAffineOpenCover R M).openCover.hom_ext _ _ fun x ↦ by
    rw [Category.comp_id, ← Category.assoc]
    exact (congrArg (· ≫ rankOneToProj R M) (awayι_projToRankOne R M x)).trans
      (awayChartToRankOne_comp_rankOneToProj R M x)

private theorem chartι_eq_tupleOneAlgEquiv_chartι (x : Fin 1 → M) :
    chartι R x = Spec.map (CommRingCat.ofHom
      ((ChartAlgebra.tupleOneAlgEquiv R (x := x)).toAlgHom : _ →+* ChartAlgebra R x)) ≫
        chartι R (fun _ : Fin 1 ↦ x 0) := by
  rw [← toSchemeHom_chartHomEquiv_id x,
    ← toSchemeHom_chartHomEquiv (fun _ : Fin 1 ↦ x 0)
      (ChartAlgebra.tupleOneAlgEquiv R (x := x)).toAlgHom]
  congr 1; ext1; rw [toSubmodule_chartHomEquiv_apply, toSubmodule_chartHomEquiv_apply]
  congr 2; ext m j; simp

private theorem rankOneToProj_projToRankOne :
    rankOneToProj R M ≫ projToRankOne R M = 𝟙 (scheme R M 1) := by
  refine scheme_hom_ext_of_chartι fun x ↦ ?_
  rw [Category.comp_id, chartι_eq_tupleOneAlgEquiv_chartι R M x, Category.assoc,
    ← Category.assoc (chartι R (fun _ : Fin 1 ↦ x 0)), chartι_singleton_rankOneToProj,
    Category.assoc, awayι_projToRankOne]
  congr 1
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  have hid : ((ChartAlgebra.rankOneAwayAlgEquiv R (x 0) :
      HomogeneousLocalization.Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
        (SymmetricAlgebra.ι R M (x 0)) →+* ChartAlgebra R (fun _ : Fin 1 ↦ x 0)).comp
      ((ChartAlgebra.rankOneAwayAlgEquiv R (x 0)).symm :
        ChartAlgebra R (fun _ : Fin 1 ↦ x 0) →+*
          HomogeneousLocalization.Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
            (SymmetricAlgebra.ι R M (x 0)))) = RingHom.id _ :=
    RingHom.ext fun z ↦ (ChartAlgebra.rankOneAwayAlgEquiv R (x 0)).apply_symm_apply z
  rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- Grothendieck's unconditional rank-`1` Grassmannian isomorphism: for any commutative ring `R`
and any `R`-module `M`, `scheme R M 1` is canonically isomorphic to
`Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)`. -/
noncomputable def rankOneIsoProj :
    scheme R M 1 ≅ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) where
  hom := rankOneToProj R M
  inv := projToRankOne R M
  hom_inv_id := rankOneToProj_projToRankOne R M
  inv_hom_id := projToRankOne_rankOneToProj R M

/-- Forward morphism of `rankOneIsoProj R M` is `rankOneToProj R M`. -/
@[simp]
theorem rankOneIsoProj_hom : (rankOneIsoProj R M).hom = rankOneToProj R M := (rfl)

/-- Inverse morphism of `rankOneIsoProj R M` is `projToRankOne R M`. -/
@[simp]
theorem rankOneIsoProj_inv : (rankOneIsoProj R M).inv = projToRankOne R M := (rfl)

/-- `(rankOneIsoProj R M).hom` intertwines the singleton Grassmannian chart at `x` with
`Proj.awayι` at `SymmetricAlgebra.ι R M x` via `ChartAlgebra.rankOneAwayAlgEquiv R x`. -/
@[reassoc]
theorem chartι_singleton_rankOneIsoProj (x : M) :
    chartι R (fun _ : Fin 1 ↦ x) ≫ (rankOneIsoProj R M).hom =
      Spec.map (CommRingCat.ofHom
        (ChartAlgebra.rankOneAwayAlgEquiv R x : _ →+* ChartAlgebra R (fun _ : Fin 1 ↦ x))) ≫
        Proj.awayι (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x)
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) one_pos :=
  chartι_singleton_rankOneToProj R M x

/-- `(rankOneIsoProj R M).inv` intertwines `Proj.awayι` at `SymmetricAlgebra.ι R M x` with the
singleton Grassmannian chart at `x` via `(ChartAlgebra.rankOneAwayAlgEquiv R x).symm`. -/
@[reassoc]
theorem awayι_rankOneIsoProj_inv (x : M) :
    Proj.awayι (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) (SymmetricAlgebra.ι R M x)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M x) one_pos ≫
      (rankOneIsoProj R M).inv =
      Spec.map (CommRingCat.ofHom ((ChartAlgebra.rankOneAwayAlgEquiv R x).symm : _ →+* _)) ≫
        chartι R (fun _ : Fin 1 ↦ x) :=
  awayι_projToRankOne R M x

/-- `rankOneToProj R M` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem rankOneToProj_projToSpec :
    rankOneToProj R M ≫ TauCeti.SymmetricAlgebra.projToSpec R M = toSpec R M 1 := by
  refine scheme_hom_ext_of_chartι fun x ↦ ?_
  rw [chartι_eq_tupleOneAlgEquiv_chartι R M x, Category.assoc,
    chartι_singleton_rankOneToProj_assoc, TauCeti.SymmetricAlgebra.awayι_projToSpec,
    Category.assoc, chartι_toSpec, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; ext r
  change ChartAlgebra.tupleOneAlgEquiv R
      (ChartAlgebra.rankOneAwayAlgEquiv R (x 0) (algebraMap R _ r)) =
    ChartAlgebra.tupleOneAlgEquiv R (algebraMap R _ r)
  rw [AlgEquiv.commutes]

/-- `(rankOneIsoProj R M).hom` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc]
theorem rankOneIsoProj_hom_projToSpec :
    (rankOneIsoProj R M).hom ≫ TauCeti.SymmetricAlgebra.projToSpec R M = toSpec R M 1 :=
  rankOneToProj_projToSpec R M

/-- `projToRankOne R M` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projToRankOne_toSpec :
    projToRankOne R M ≫ toSpec R M 1 = TauCeti.SymmetricAlgebra.projToSpec R M := by
  change (rankOneIsoProj R M).inv ≫ toSpec R M 1 = _
  rw [Iso.inv_comp_eq, rankOneIsoProj_hom_projToSpec]

/-- `(rankOneIsoProj R M).inv` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc]
theorem rankOneIsoProj_inv_toSpec :
    (rankOneIsoProj R M).inv ≫ toSpec R M 1 = TauCeti.SymmetricAlgebra.projToSpec R M :=
  projToRankOne_toSpec R M

/-- Canonical slice isomorphism `Over.mk (toSpec R M 1) ≅ Over.mk (projToSpec R M)` in
`Over (Spec (.of R))` for any commutative ring `R` and any `R`-module `M`. -/
noncomputable def rankOneOverIsoProj :
    Over.mk (toSpec R M 1) ≅ Over.mk (TauCeti.SymmetricAlgebra.projToSpec R M) :=
  Over.isoMk (rankOneIsoProj R M) (rankOneIsoProj_hom_projToSpec R M)

end RankOneScheme

/-! ### 3. Concrete `[Nontrivial]` witness over `ℤ` -/

section Witness

/-- Concrete nontrivial witness over `ℤ` for the rank-one Grassmannian identification on
`Fin 2 → ℤ`: both `scheme ℤ (Fin 2 → ℤ) 1` and
`Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℤ (Fin 2 → ℤ))` are nonempty, witnessed by
the coordinate `ℤ`-point on the chart `x _ := Pi.single 0 1` and its image under
`(rankOneIsoProj ℤ (Fin 2 → ℤ)).hom`. -/
theorem nonempty_scheme_and_proj_int_fin_two_one :
    Nonempty (scheme ℤ (Fin 2 → ℤ) 1) ∧
      Nonempty (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℤ (Fin 2 → ℤ))) := by
  let x : Fin 1 → (Fin 2 → ℤ) := fun _ ↦ Pi.single 0 1
  let ψ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) := LinearMap.pi fun _ ↦ LinearMap.proj 0
  have hψ : ∀ i : Fin 1, ψ (x i) = Pi.single i 1 := fun i ↦ by
    fin_cases i; ext j; fin_cases j; simp [ψ, x]
  let f : ChartAlgebra ℤ x →ₐ[ℤ] ℤ := (ChartAlgebra.homEquiv ℤ x).symm ⟨ψ, hψ⟩
  obtain ⟨p⟩ : Nonempty (Spec (.of ℤ)) := inferInstance
  let pt : scheme ℤ (Fin 2 → ℤ) 1 :=
    (Spec.map (CommRingCat.ofHom (f : ChartAlgebra ℤ x →+* ℤ)) ≫ chartι ℤ x) p
  exact ⟨⟨pt⟩, ⟨(rankOneIsoProj ℤ (Fin 2 → ℤ)).hom pt⟩⟩

end Witness

end Module.Grassmannian
