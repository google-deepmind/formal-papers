module

public import PaperLib.Algebra.NonAssociative.Biderivation.Basic
public import PaperLib.Algebra.NonAssociative.Biderivation.LocalDerivation

/-!
# Commuting Linear Maps, Brešar's Biderivation Bridge, and the Quasi-Centroid

Foundational theory of commuting linear maps, polarization identities, Brešar's biderivation
construction, the quasi-centroid filtration and unital associative collapse onto the centroid and
center, and concrete rational separation witnesses on $M_2(\mathbb{Q})$ and
$\mathbb{Q} \times \mathbb{Q}$, building on `PaperLib.Algebra.NonAssociative.Biderivation.Basic`
and `PaperLib.Algebra.NonAssociative.Biderivation.LocalDerivation`.

1. **Commuting linear maps and polarization**: `PaperLib.NonAssocRing.IsCommutingMap` and
   `PaperLib.NonAssocRing.commutingMapSubmodule R A` over arbitrary nonassociative algebras,
   equality with `⊤` on commutative algebras, polarization identities `IsCommutingMap.linearize`
   and `IsCommutingMap.sub_mul_eq`, and centrality of `φ 1 ∈ commCenter R A` on unital algebras.
2. **Brešar's commuting-map biderivation theorem**: over arbitrary (not necessarily unital)
   associative `R`-algebras, `PaperLib.NonAssocRing.commutingBideriv φ` sending
   `(x, y) ↦ φ x * y - y * φ x` is alternating and skew-symmetric whenever `φ` is commuting,
   bundling into the `R`-linear homomorphism
   `PaperLib.NonAssocRing.commutingBiderivHom R A : commutingMapSubmodule R A →ₗ[R]
   skewBiderivationSubmodule R A` with kernel `{φ | ∀ x, φ.1 x ∈ commCenter R A}` (and
   `Subalgebra.center R A` when unital).
3. **Quasi-centroid filtration and unital associative collapse**:
   `PaperLib.NonAssocRing.IsQuasiCentroidMap` and `PaperLib.NonAssocRing.quasiCentroidSubmodule`,
   submodule chain `centroidSubmodule R A ≤ quasiCentroidSubmodule R A ≤ commutingMapSubmodule R A`,
   unital identities `φ x = φ 1 * x = x * φ 1` and `φ 1 ∈ commCenter R A`, equality with the
   centroid on unital associative algebras, subalgebra
   `PaperLib.NonAssocRing.quasiCentroidSubalgebra R A`, and explicit evaluation equivalences
   `PaperLib.NonAssocRing.quasiCentroidAlgEquivCenter R A` and
   `PaperLib.NonAssocRing.quasiCentroidLinearEquivCenter R A` with `Subalgebra.center R A`.
4. **Concrete benchmark witnesses over `ℚ`**: on `Matrix (Fin 2) (Fin 2) ℚ`, non-vanishing of
   `commutatorBideriv`, strict separation `quasiCentroidSubmodule < commutingMapSubmodule < ⊤`
   via `matrixTraceScalarMap` and left multiplication by $E_{12}$, and failure of matrix
   multiplication to be a biderivation; on `ℚ × ℚ`, vanishing of `biderivationSubmodule`,
   symmetry and non-biderivation of ordinary multiplication, equality `commutingMapSubmodule = ⊤`,
   and coordinate-swap separation of `quasiCentroidSubmodule` from `commutingMapSubmodule`.

## Main definitions

- `PaperLib.NonAssocRing.IsCommutingMap`, `PaperLib.NonAssocRing.commutingMapSubmodule`
- `PaperLib.NonAssocRing.commutingBideriv`, `PaperLib.NonAssocRing.commutingBiderivHom`
- `PaperLib.NonAssocRing.IsQuasiCentroidMap`, `PaperLib.NonAssocRing.quasiCentroidSubmodule`,
  `PaperLib.NonAssocRing.quasiCentroidSubalgebra`,
  `PaperLib.NonAssocRing.quasiCentroidAlgEquivCenter`,
  `PaperLib.NonAssocRing.quasiCentroidLinearEquivCenter`
- `PaperLib.NonAssocRing.matrixTraceScalarMap`

## Main results

- `PaperLib.NonAssocRing.commutingMapSubmodule_of_commSemiring`,
  `PaperLib.NonAssocRing.IsCommutingMap.linearize`,
  `PaperLib.NonAssocRing.IsCommutingMap.sub_mul_eq`,
  `PaperLib.NonAssocRing.IsCommutingMap.map_one_mem_commCenter`
- `PaperLib.NonAssocRing.IsCommutingMap.commutingBideriv_self`,
  `PaperLib.NonAssocRing.IsCommutingMap.isSkewBiderivation_commutingBideriv`,
  `PaperLib.NonAssocRing.IsCommutingMap.isBiderivation_commutingBideriv`,
  `PaperLib.NonAssocRing.mem_ker_commutingBiderivHom_iff`,
  `PaperLib.NonAssocRing.mem_ker_commutingBiderivHom_iff_mem_center`
- `PaperLib.NonAssocRing.centroidSubmodule_le_quasiCentroidSubmodule`,
  `PaperLib.NonAssocRing.quasiCentroidSubmodule_le_commutingMapSubmodule`,
  `PaperLib.NonAssocRing.IsQuasiCentroidMap.map_one_mem_commCenter`,
  `PaperLib.NonAssocRing.isQuasiCentroidMap_iff_isCentroidMap`,
  `PaperLib.NonAssocRing.quasiCentroidSubmodule_eq_centroidSubmodule`,
  `PaperLib.NonAssocRing.quasiCentroidSubalgebra_eq_centroidSubalgebra`
- `PaperLib.NonAssocRing.commutatorBideriv_matrix_two_rat_ne_zero`,
  `PaperLib.NonAssocRing.quasiCentroidSubmodule_lt_commutingMapSubmodule_matrix_two_rat`,
  `PaperLib.NonAssocRing.not_isCommutingMap_mulLeft_e01_matrix_two_rat`,
  `PaperLib.NonAssocRing.not_isBiderivation_mul_matrix_two_rat`,
  `PaperLib.NonAssocRing.biderivationSubmodule_prod_self_eq_bot`,
  `PaperLib.NonAssocRing.isSymm_mul_rat_prod`,
  `PaperLib.NonAssocRing.not_isBiderivation_mul_rat_prod`,
  `PaperLib.NonAssocRing.commutingMapSubmodule_rat_prod_eq_top`,
  `PaperLib.NonAssocRing.prodComm_mem_commutingMapSubmodule_rat`,
  `PaperLib.NonAssocRing.prodComm_notMem_quasiCentroidSubmodule_rat`

## References

- M. Brešar, W. S. Martindale, and C. R. Miers, *Centralizing Maps in Prime Rings with Involution*,
  Journal of Algebra **161** (1993), 342–357, DOI: 10.1006/jabr.1993.1223.
- M. Brešar, *On Generalized Biderivations and Related Maps*, Journal of Algebra **172** (1995),
  764–786, DOI: 10.1006/jabr.1995.1069.
- W.-S. Cheung, *Commuting Maps of Triangular Algebras*, Journal of the London Mathematical
  Society **63** (2001), 117–127, DOI: 10.1112/s0024610700001642.
- M. Brešar, *Commuting maps: a survey*, Taiwanese Journal of Mathematics **8** (2004), 361–397,
  DOI: 10.11650/twjm/1500407660.
- M. Brešar, M. A. Chebotar, and W. S. Martindale, *Functional Identities*, Birkhäuser, Basel,
  2007, DOI: 10.1007/978-3-7643-7796-0.
- M. Brešar, *Introduction to Noncommutative Algebra*, Springer, Cham, 2014,
  DOI: 10.1007/978-3-319-08693-4.
* Hassan Oubba, *Local, 2-local derivations and biderivations on 3-parameter generalized
  quaternion*, arXiv:2511.18026 (2025) (source licensed under CC0 1.0).

## Tags

commuting map, biderivation, quasi-centroid, centroid, nonassociative algebra
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PaperLib.NonAssocRing

open _root_.NonAssocRing

/-! ### 1. Commuting linear maps and polarization -/

section CommutingMaps

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An `R`-linear endomorphism `φ : A →ₗ[R] A` of a nonassociative algebra `A` is a *commuting
linear map* if `φ x * x = x * φ x` for every `x : A`. -/
def IsCommutingMap (φ : A →ₗ[R] A) : Prop := ∀ x : A, φ x * x = x * φ x

/-- Propositional unfolding of `PaperLib.NonAssocRing.IsCommutingMap`. -/
theorem isCommutingMap_def (φ : A →ₗ[R] A) : IsCommutingMap φ = (∀ x : A, φ x * x = x * φ x) := by
  rfl

/-- Characterization of `PaperLib.NonAssocRing.IsCommutingMap`. -/
@[grind =]
theorem isCommutingMap_iff {φ : A →ₗ[R] A} : IsCommutingMap φ ↔ ∀ x : A, φ x * x = x * φ x :=
  Iff.rfl

/-- The zero endomorphism is a commuting linear map. -/
theorem isCommutingMap_zero : IsCommutingMap (0 : A →ₗ[R] A) := fun _ ↦ by simp

/-- The identity endomorphism is a commuting linear map. -/
theorem isCommutingMap_id : IsCommutingMap (LinearMap.id : A →ₗ[R] A) := fun _ ↦ rfl

/-- The sum of two commuting linear maps is a commuting linear map. -/
theorem IsCommutingMap.add {φ ψ : A →ₗ[R] A} (hφ : IsCommutingMap φ) (hψ : IsCommutingMap ψ) :
    IsCommutingMap (φ + ψ) := fun x ↦ by
  simp only [LinearMap.add_apply, add_mul, mul_add, hφ x, hψ x]

end CommutingMaps

section CommutingMapSubmoduleAndPolarization

/-- A scalar multiple of a commuting linear map is a commuting linear map. -/
theorem IsCommutingMap.smul {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (r : R) {φ : A →ₗ[R] A}
    (hφ : IsCommutingMap φ) : IsCommutingMap (r • φ) := fun x ↦ by
  simp only [LinearMap.smul_apply, smul_mul_assoc, hφ x, mul_smul_comm]

/-- The negation of a commuting linear map is a commuting linear map. -/
theorem IsCommutingMap.neg {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    {φ : A →ₗ[R] A} (hφ : IsCommutingMap φ) : IsCommutingMap (-φ) := fun x ↦ by
  simp only [LinearMap.neg_apply, neg_mul, mul_neg, hφ x]

/-- The difference of two commuting linear maps is a commuting linear map. -/
theorem IsCommutingMap.sub {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    {φ ψ : A →ₗ[R] A} (hφ : IsCommutingMap φ) (hψ : IsCommutingMap ψ) :
    IsCommutingMap (φ - ψ) := by rw [sub_eq_add_neg]; exact hφ.add hψ.neg

end CommutingMapSubmoduleAndPolarization

section CommutingMapSubmodule

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The `R`-submodule of all commuting linear maps of `A` inside `Module.End R A`. -/
def commutingMapSubmodule : Submodule R (Module.End R A) where
  carrier := {φ | IsCommutingMap φ}
  zero_mem' := isCommutingMap_zero
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.smul r

/-- Carrier set definition of `PaperLib.NonAssocRing.commutingMapSubmodule`. -/
theorem commutingMapSubmodule_def :
    (commutingMapSubmodule R A : Set (Module.End R A)) = {φ | IsCommutingMap φ} := by rfl

variable {R A} in
/-- Membership characterization for `PaperLib.NonAssocRing.commutingMapSubmodule`. -/
@[simp, grind =]
theorem mem_commutingMapSubmodule_iff {φ : Module.End R A} :
    φ ∈ commutingMapSubmodule R A ↔ IsCommutingMap φ := Iff.rfl

end CommutingMapSubmodule

section Polarization

/-- Over any commutative (not necessarily associative or unital) `R`-algebra `A`, every `R`-linear
endomorphism is a commuting map, so `commutingMapSubmodule R A = ⊤`. -/
theorem commutingMapSubmodule_of_commSemiring (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocCommSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    commutingMapSubmodule R A = ⊤ := eq_top_iff.mpr fun φ _ x ↦ mul_comm (φ x) x

/-- Linearization of the commuting identity (under additive cancellation on `A`): for every
commuting linear map `φ`, `φ x * y + φ y * x = x * φ y + y * φ x`. -/
theorem IsCommutingMap.linearize {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [IsCancelAdd A] [Module R A] {φ : A →ₗ[R] A} (hφ : IsCommutingMap φ) (x y : A) :
    φ x * y + φ y * x = x * φ y + y * φ x := by
  have h := hφ (x + y)
  simp only [map_add, add_mul, mul_add, hφ x, hφ y] at h
  have h' : x * φ x + y * φ y + (φ x * y + φ y * x) =
      x * φ x + y * φ y + (x * φ y + y * φ x) := by
    calc
      x * φ x + y * φ y + (φ x * y + φ y * x) =
          x * φ x + φ y * x + (φ x * y + y * φ y) := by ac_rfl
      _ = x * φ x + y * φ x + (x * φ y + y * φ y) := h
      _ = x * φ x + y * φ y + (x * φ y + y * φ x) := by ac_rfl
  exact add_left_cancel h'

/-- Subtracted form of the linearized commuting identity: on a nonassociative ring `A`, every
commuting linear map `φ` obeys `φ x * y - y * φ x = x * φ y - φ y * x`. -/
theorem IsCommutingMap.sub_mul_eq {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] {φ : A →ₗ[R] A} (hφ : IsCommutingMap φ) (x y : A) :
    φ x * y - y * φ x = x * φ y - φ y * x :=
  sub_eq_sub_iff_add_eq_add.mpr (hφ.linearize x y)

/-- In a unital nonassociative algebra with additive cancellation, `φ 1` belongs to
`commCenter R A` for every commuting linear map `φ`. -/
theorem IsCommutingMap.map_one_mem_commCenter {R A : Type*} [Semiring R] [NonAssocSemiring A]
    [IsCancelAdd A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {φ : A →ₗ[R] A} (hφ : IsCommutingMap φ) :
    φ 1 ∈ commCenter R A := by
  rw [mem_commCenter_iff]
  intro x
  have h := hφ.linearize x 1
  simp only [mul_one, one_mul] at h
  exact add_left_cancel (h.trans (add_comm (x * φ 1) (φ x)))

end Polarization

/-! ### 2. Brešar's commuting-map biderivation theorem -/

section BresarNonUnital

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Brešar's bilinear commutator map associated to an `R`-linear endomorphism `φ : Module.End R A`
of a (not necessarily unital) associative `R`-algebra `A`, defined by
`(x, y) ↦ φ x * y - y * φ x`. -/
def commutingBideriv (φ : Module.End R A) : A →ₗ[R] A →ₗ[R] A :=
  (commutatorBideriv R A).comp φ

/-- Unfolding definition of `PaperLib.NonAssocRing.commutingBideriv`. -/
theorem commutingBideriv_def (φ : Module.End R A) :
    commutingBideriv φ = (commutatorBideriv R A).comp φ := by rfl

/-- Pointwise evaluation of `PaperLib.NonAssocRing.commutingBideriv`. -/
@[simp, grind =]
theorem commutingBideriv_apply (φ : Module.End R A) (x y : A) :
    commutingBideriv φ x y = φ x * y - y * φ x := by
  rw [commutingBideriv_def, LinearMap.comp_apply, commutatorBideriv_apply]

/-- Characteristic-free alternating property: for any commuting linear map `φ` on a (not
necessarily unital) associative `R`-algebra `A`, `commutingBideriv φ x x = 0`. -/
theorem IsCommutingMap.commutingBideriv_self {φ : Module.End R A} (hφ : IsCommutingMap φ) (x : A) :
    commutingBideriv φ x x = 0 := by
  rw [commutingBideriv_apply]
  exact sub_eq_zero.mpr (hφ x)

/-- **Brešar's biderivation bridge**: if `φ` is a commuting linear map on a (not necessarily
unital) associative `R`-algebra `A`, then `(x, y) ↦ φ x * y - y * φ x` (`commutingBideriv φ`) is a
skew-symmetric biderivation of `A`. -/
theorem IsCommutingMap.isSkewBiderivation_commutingBideriv {φ : Module.End R A}
    (hφ : IsCommutingMap φ) : IsSkewBiderivation (commutingBideriv φ) := by
  rw [isSkewBiderivation_iff_mem_derivationLieAlgebra]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [commutingBideriv_apply, commutingBideriv_apply, hφ.sub_mul_eq x y, neg_sub]
  · rw [commutingBideriv_def, LinearMap.comp_apply]
    exact (isBiderivation_commutatorBideriv R A).apply_mem_derivationLieAlgebra (φ x)

/-- For any commuting linear map `φ` on a (not necessarily unital) associative `R`-algebra `A`,
`commutingBideriv φ` is a biderivation. -/
theorem IsCommutingMap.isBiderivation_commutingBideriv {φ : Module.End R A}
    (hφ : IsCommutingMap φ) : IsBiderivation (commutingBideriv φ) :=
  hφ.isSkewBiderivation_commutingBideriv.isBiderivation

/-- On a (not necessarily unital) associative `R`-algebra `A`, `commutingBideriv φ` vanishes if and
only if the image of `φ` lies in `commCenter R A`. -/
theorem commutingBideriv_eq_zero_iff_mem_commCenter {φ : Module.End R A} :
    commutingBideriv φ = 0 ↔ ∀ x : A, φ x ∈ commCenter R A := by
  simp only [LinearMap.ext_iff, commutingBideriv_apply, LinearMap.zero_apply, sub_eq_zero,
    mem_commCenter_iff]

variable (R A) in
/-- Bundled `R`-linear homomorphism `commutingMapSubmodule R A →ₗ[R] skewBiderivationSubmodule R A`
sending a commuting linear map `φ` on a (not necessarily unital) associative `R`-algebra `A` to
Brešar's skew-symmetric biderivation `commutingBideriv φ.1`. -/
def commutingBiderivHom :
    commutingMapSubmodule R A →ₗ[R] skewBiderivationSubmodule R A where
  toFun φ := ⟨commutingBideriv φ.val,
    mem_skewBiderivationSubmodule_iff.mpr
      (mem_commutingMapSubmodule_iff.mp φ.property).isSkewBiderivation_commutingBideriv⟩
  map_add' φ ψ := Subtype.ext <| LinearMap.ext₂ fun x y ↦ by
    simp only [commutingBideriv_apply, Submodule.coe_add, LinearMap.add_apply, add_mul, mul_add]
    abel
  map_smul' r φ := Subtype.ext <| LinearMap.ext₂ fun x y ↦ by
    simp only [commutingBideriv_apply, Submodule.coe_smul_of_tower, LinearMap.smul_apply,
      smul_mul_assoc, mul_smul_comm, smul_sub, RingHom.id_apply]

/-- Unfolding definition of `PaperLib.NonAssocRing.commutingBiderivHom`. -/
theorem commutingBiderivHom_def (φ : commutingMapSubmodule R A) :
    commutingBiderivHom R A φ =
      ⟨commutingBideriv φ.val,
        mem_skewBiderivationSubmodule_iff.mpr
          (mem_commutingMapSubmodule_iff.mp φ.property).isSkewBiderivation_commutingBideriv⟩ :=
  by rfl

/-- Coercion of `commutingBiderivHom R A φ` to `A →ₗ[R] A →ₗ[R] A`. -/
@[simp, grind =]
theorem coe_commutingBiderivHom_apply (φ : commutingMapSubmodule R A) :
    (commutingBiderivHom R A φ : A →ₗ[R] A →ₗ[R] A) = commutingBideriv (φ : Module.End R A) := by
  rfl

/-- Kernel characterization for `commutingBiderivHom`: a commuting linear map `φ` lies in the
kernel if and only if `φ.1 x ∈ commCenter R A` for every `x : A`. -/
theorem mem_ker_commutingBiderivHom_iff {φ : commutingMapSubmodule R A} :
    φ ∈ LinearMap.ker (commutingBiderivHom R A) ↔
      ∀ x : A, (φ : Module.End R A) x ∈ commCenter R A := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, coe_commutingBiderivHom_apply,
    commutingBideriv_eq_zero_iff_mem_commCenter]

end BresarNonUnital

section BresarUnital

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- On a unital associative `R`-algebra `A`, `commutingBideriv φ` vanishes if and only if the image
of `φ` lies in `Subalgebra.center R A`. -/
theorem commutingBideriv_eq_zero_iff {φ : Module.End R A} :
    commutingBideriv φ = 0 ↔ ∀ x : A, φ x ∈ Subalgebra.center R A := by
  simp only [LinearMap.ext_iff, commutingBideriv_apply, LinearMap.zero_apply, sub_eq_zero,
    Subalgebra.mem_center_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm

/-- On a unital associative `R`-algebra `A`, a commuting linear map `φ` lies in the kernel of
`commutingBiderivHom R A` if and only if `φ.1 x ∈ Subalgebra.center R A` for every `x : A`. -/
theorem mem_ker_commutingBiderivHom_iff_mem_center {φ : commutingMapSubmodule R A} :
    φ ∈ LinearMap.ker (commutingBiderivHom R A) ↔
      ∀ x : A, (φ : Module.End R A) x ∈ Subalgebra.center R A := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, coe_commutingBiderivHom_apply,
    commutingBideriv_eq_zero_iff]

end BresarUnital

/-! ### 3. Quasi-centroid filtration, unital collapse, and center isomorphism -/

section QuasiCentroid

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An `R`-linear endomorphism `φ : A →ₗ[R] A` is a *quasi-centroid map* if `φ x * y = x * φ y`
for all `x, y : A`. -/
def IsQuasiCentroidMap (φ : A →ₗ[R] A) : Prop := ∀ x y : A, φ x * y = x * φ y

/-- Propositional unfolding of `PaperLib.NonAssocRing.IsQuasiCentroidMap`. -/
theorem isQuasiCentroidMap_def (φ : A →ₗ[R] A) :
    IsQuasiCentroidMap φ = (∀ x y : A, φ x * y = x * φ y) := by rfl

/-- Characterization of `PaperLib.NonAssocRing.IsQuasiCentroidMap`. -/
@[grind =]
theorem isQuasiCentroidMap_iff {φ : A →ₗ[R] A} :
    IsQuasiCentroidMap φ ↔ ∀ x y : A, φ x * y = x * φ y := Iff.rfl

/-- Every centroid map is a quasi-centroid map. -/
theorem IsCentroidMap.isQuasiCentroidMap {φ : A →ₗ[R] A} (hφ : IsCentroidMap φ) :
    IsQuasiCentroidMap φ := fun x y ↦ (hφ.map_mul_right x y).symm.trans (hφ.map_mul_left x y)

/-- Every quasi-centroid map is a commuting linear map. -/
theorem IsQuasiCentroidMap.isCommutingMap {φ : A →ₗ[R] A} (hφ : IsQuasiCentroidMap φ) :
    IsCommutingMap φ := fun x ↦ hφ x x

/-- The zero endomorphism is a quasi-centroid map. -/
theorem isQuasiCentroidMap_zero : IsQuasiCentroidMap (0 : A →ₗ[R] A) :=
  IsCentroidMap.isQuasiCentroidMap isCentroidMap_zero

/-- The identity endomorphism is a quasi-centroid map. -/
theorem isQuasiCentroidMap_id : IsQuasiCentroidMap (LinearMap.id : A →ₗ[R] A) :=
  IsCentroidMap.isQuasiCentroidMap isCentroidMap_id

/-- The sum of two quasi-centroid maps is a quasi-centroid map. -/
theorem IsQuasiCentroidMap.add {φ ψ : A →ₗ[R] A}
    (hφ : IsQuasiCentroidMap φ) (hψ : IsQuasiCentroidMap ψ) :
    IsQuasiCentroidMap (φ + ψ) := fun x y ↦ by
  simp only [LinearMap.add_apply, add_mul, mul_add, hφ x y, hψ x y]

end QuasiCentroid

section QuasiCentroidSubmoduleAndCollapse

/-- A scalar multiple of a quasi-centroid map is a quasi-centroid map. -/
theorem IsQuasiCentroidMap.smul {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (r : R) {φ : A →ₗ[R] A}
    (hφ : IsQuasiCentroidMap φ) : IsQuasiCentroidMap (r • φ) := fun x y ↦ by
  simp only [LinearMap.smul_apply, smul_mul_assoc, hφ x y, mul_smul_comm]

/-- The negation of a quasi-centroid map is a quasi-centroid map. -/
theorem IsQuasiCentroidMap.neg {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    {φ : A →ₗ[R] A} (hφ : IsQuasiCentroidMap φ) : IsQuasiCentroidMap (-φ) := fun x y ↦ by
  simp only [LinearMap.neg_apply, neg_mul, mul_neg, hφ x y]

/-- The difference of two quasi-centroid maps is a quasi-centroid map. -/
theorem IsQuasiCentroidMap.sub {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    {φ ψ : A →ₗ[R] A} (hφ : IsQuasiCentroidMap φ) (hψ : IsQuasiCentroidMap ψ) :
    IsQuasiCentroidMap (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact hφ.add hψ.neg

end QuasiCentroidSubmoduleAndCollapse

section QuasiCentroidSubmodule

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The *quasi-centroid submodule* $Q\Gamma_R(A) \subseteq \mathrm{End}_R(A)$ of all `R`-linear
quasi-centroid maps of `A`. -/
def quasiCentroidSubmodule : Submodule R (Module.End R A) where
  carrier := {φ | IsQuasiCentroidMap φ}
  zero_mem' := isQuasiCentroidMap_zero
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.smul r

/-- Carrier set definition of `PaperLib.NonAssocRing.quasiCentroidSubmodule`. -/
theorem quasiCentroidSubmodule_def :
    (quasiCentroidSubmodule R A : Set (Module.End R A)) = {φ | IsQuasiCentroidMap φ} := by rfl

variable {R A} in
/-- Membership characterization for `PaperLib.NonAssocRing.quasiCentroidSubmodule`. -/
@[simp, grind =]
theorem mem_quasiCentroidSubmodule_iff {φ : Module.End R A} :
    φ ∈ quasiCentroidSubmodule R A ↔ IsQuasiCentroidMap φ := Iff.rfl

/-- The centroid submodule is contained in the quasi-centroid submodule. -/
theorem centroidSubmodule_le_quasiCentroidSubmodule :
    centroidSubmodule R A ≤ quasiCentroidSubmodule R A :=
  fun _ hφ ↦ IsCentroidMap.isQuasiCentroidMap (mem_centroidSubmodule_iff.mp hφ)

/-- The quasi-centroid submodule is contained in the commuting linear map submodule. -/
theorem quasiCentroidSubmodule_le_commutingMapSubmodule :
    quasiCentroidSubmodule R A ≤ commutingMapSubmodule R A :=
  fun _ hφ ↦ hφ.isCommutingMap

end QuasiCentroidSubmodule

section QuasiCentroidUnitalCollapse

/-- In a unital nonassociative semiring, a quasi-centroid map obeys `φ x = φ 1 * x`. -/
theorem IsQuasiCentroidMap.apply_eq_map_one_mul {R A : Type*} [Semiring R] [NonAssocSemiring A]
    [Module R A] {φ : A →ₗ[R] A} (hφ : IsQuasiCentroidMap φ) (x : A) :
    φ x = φ 1 * x := by
  simpa only [one_mul] using (hφ 1 x).symm

/-- In a unital nonassociative semiring, a quasi-centroid map obeys `φ x = x * φ 1`. -/
theorem IsQuasiCentroidMap.apply_eq_mul_map_one {R A : Type*} [Semiring R] [NonAssocSemiring A]
    [Module R A] {φ : A →ₗ[R] A} (hφ : IsQuasiCentroidMap φ) (x : A) :
    φ x = x * φ 1 := by
  simpa only [mul_one] using hφ x 1

/-- In a unital nonassociative algebra, every quasi-centroid map equals left multiplication by
`φ 1`. -/
theorem IsQuasiCentroidMap.eq_mulLeft_map_one {R A : Type*} [Semiring R] [NonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] {φ : A →ₗ[R] A} (hφ : IsQuasiCentroidMap φ) :
    φ = LinearMap.mulLeft R (φ 1) :=
  LinearMap.ext fun x ↦ hφ.apply_eq_map_one_mul x

/-- In a unital nonassociative algebra, every quasi-centroid map equals right multiplication by
`φ 1`. -/
theorem IsQuasiCentroidMap.eq_mulRight_map_one {R A : Type*} [Semiring R] [NonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] {φ : A →ₗ[R] A} (hφ : IsQuasiCentroidMap φ) :
    φ = LinearMap.mulRight R (φ 1) :=
  LinearMap.ext fun x ↦ hφ.apply_eq_mul_map_one x

/-- In a unital nonassociative algebra, `φ 1` lies in `commCenter R A` for every quasi-centroid map
`φ`. -/
theorem IsQuasiCentroidMap.map_one_mem_commCenter {R A : Type*} [Semiring R] [NonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {φ : A →ₗ[R] A}
    (hφ : IsQuasiCentroidMap φ) :
    φ 1 ∈ commCenter R A :=
  mem_commCenter_iff.mpr fun x ↦ (hφ.apply_eq_map_one_mul x).symm.trans (hφ.apply_eq_mul_map_one x)

/-- In any unital associative algebra (or `R`-module over a unital associative semiring `A`), an
`R`-linear map is a quasi-centroid map if and only if it is a centroid map. -/
theorem isQuasiCentroidMap_iff_isCentroidMap {R A : Type*} [Semiring R] [Semiring A]
    [Module R A] {φ : A →ₗ[R] A} :
    IsQuasiCentroidMap φ ↔ IsCentroidMap φ := by
  refine ⟨fun hφ ↦ isCentroidMap_iff.mpr fun x y ↦ ?_, IsCentroidMap.isQuasiCentroidMap⟩
  refine ⟨?_, ?_⟩
  · rw [hφ.apply_eq_map_one_mul (x * y), ← mul_assoc, ← hφ.apply_eq_map_one_mul x]
  · rw [hφ.apply_eq_mul_map_one (x * y), mul_assoc, ← hφ.apply_eq_mul_map_one y]

/-- In any unital associative `R`-algebra `A`, the quasi-centroid submodule coincides with the
centroid submodule. -/
theorem quasiCentroidSubmodule_eq_centroidSubmodule (R A : Type*) [CommSemiring R] [Semiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    quasiCentroidSubmodule R A = centroidSubmodule R A :=
  Submodule.ext fun _ ↦
    mem_quasiCentroidSubmodule_iff.trans
      (isQuasiCentroidMap_iff_isCentroidMap.trans mem_centroidSubmodule_iff.symm)

end QuasiCentroidUnitalCollapse

section QuasiCentroidSubalgebraAndCenter

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- On a unital associative `R`-algebra `A`, the *quasi-centroid subalgebra*
$Q\Gamma_R(A) \subseteq \mathrm{End}_R(A)$ of all `R`-linear quasi-centroid maps of `A`. -/
def quasiCentroidSubalgebra : Subalgebra R (Module.End R A) where
  carrier := {φ | IsQuasiCentroidMap φ}
  mul_mem' hφ hψ := isQuasiCentroidMap_iff_isCentroidMap.mpr <|
    (isQuasiCentroidMap_iff_isCentroidMap.mp hφ).comp (isQuasiCentroidMap_iff_isCentroidMap.mp hψ)
  one_mem' := isQuasiCentroidMap_id
  add_mem' hφ hψ := hφ.add hψ
  zero_mem' := isQuasiCentroidMap_zero
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isQuasiCentroidMap_id.smul r

/-- Carrier set definition of `PaperLib.NonAssocRing.quasiCentroidSubalgebra`. -/
theorem quasiCentroidSubalgebra_def :
    (quasiCentroidSubalgebra R A : Set (Module.End R A)) = {φ | IsQuasiCentroidMap φ} := by rfl

variable {R A} in
/-- Membership characterization for `PaperLib.NonAssocRing.quasiCentroidSubalgebra`. -/
@[simp, grind =]
theorem mem_quasiCentroidSubalgebra_iff {φ : Module.End R A} :
    φ ∈ quasiCentroidSubalgebra R A ↔ IsQuasiCentroidMap φ := Iff.rfl

/-- The underlying `R`-submodule of `quasiCentroidSubalgebra R A` is
`quasiCentroidSubmodule R A`. -/
theorem toSubmodule_quasiCentroidSubalgebra :
    (quasiCentroidSubalgebra R A).toSubmodule = quasiCentroidSubmodule R A :=
  Submodule.ext fun _ ↦ mem_quasiCentroidSubalgebra_iff.trans mem_quasiCentroidSubmodule_iff.symm

/-- On any unital associative `R`-algebra `A`, `quasiCentroidSubalgebra R A` coincides with
`centroidSubalgebra R A`. -/
theorem quasiCentroidSubalgebra_eq_centroidSubalgebra :
    quasiCentroidSubalgebra R A = centroidSubalgebra R A :=
  Subalgebra.ext fun _ ↦
    mem_quasiCentroidSubalgebra_iff.trans
      (isQuasiCentroidMap_iff_isCentroidMap.trans mem_centroidSubalgebra_iff.symm)

/-- Canonical `R`-algebra isomorphism $Q\Gamma_R(A) \simeq_R Z(A)$ for a unital associative
`R`-algebra `A`, sending `φ` to `φ 1` with inverse `z ↦ LinearMap.mulLeft R z`. -/
def quasiCentroidAlgEquivCenter :
    quasiCentroidSubalgebra R A ≃ₐ[R] Subalgebra.center R A where
  toFun φ := ⟨(φ : Module.End R A) 1, Subalgebra.mem_center_iff.mpr fun x ↦ by
    rw [← φ.property.apply_eq_mul_map_one x, φ.property.apply_eq_map_one_mul x]⟩
  invFun z := ⟨LinearMap.mulLeft R (z : A),
    mem_quasiCentroidSubalgebra_iff.mpr fun x y ↦ by
      have hz : ∀ u : A, u * (z : A) = (z : A) * u := Subalgebra.mem_center_iff.mp z.property
      simp only [LinearMap.mulLeft_apply]
      rw [← hz x, mul_assoc x (z : A) y]⟩
  left_inv φ := Subtype.ext φ.property.eq_mulLeft_map_one.symm
  right_inv z := Subtype.ext (mul_one (z : A))
  map_mul' φ ψ := Subtype.ext (φ.property.apply_eq_map_one_mul ((ψ : Module.End R A) 1))
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Canonical `R`-linear isomorphism $Q\Gamma_R(A) \simeq_R Z(A)$ for a unital associative
`R`-algebra `A`, sending `φ` to `φ 1` with inverse `z ↦ LinearMap.mulLeft R z`. -/
def quasiCentroidLinearEquivCenter :
    quasiCentroidSubmodule R A ≃ₗ[R] Subalgebra.center R A where
  toFun φ := ⟨(φ : Module.End R A) 1, Subalgebra.mem_center_iff.mpr fun x ↦ by
    rw [← φ.property.apply_eq_mul_map_one x, φ.property.apply_eq_map_one_mul x]⟩
  invFun z := ⟨LinearMap.mulLeft R (z : A),
    mem_quasiCentroidSubmodule_iff.mpr fun x y ↦ by
      have hz : ∀ u : A, u * (z : A) = (z : A) * u := Subalgebra.mem_center_iff.mp z.property
      simp only [LinearMap.mulLeft_apply]
      rw [← hz x, mul_assoc x (z : A) y]⟩
  left_inv φ := Subtype.ext φ.property.eq_mulLeft_map_one.symm
  right_inv z := Subtype.ext (mul_one (z : A))
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable {R A}

/-- Underlying central element of `quasiCentroidAlgEquivCenter R A φ`. -/
theorem quasiCentroidAlgEquivCenter_def (φ : quasiCentroidSubalgebra R A) :
    quasiCentroidAlgEquivCenter R A φ =
      ⟨(φ : Module.End R A) 1, Subalgebra.mem_center_iff.mpr fun x ↦ by
        rw [← φ.property.apply_eq_mul_map_one x, φ.property.apply_eq_map_one_mul x]⟩ := by rfl

/-- Forward evaluation of `quasiCentroidAlgEquivCenter R A` in `A`. -/
@[simp, grind =]
theorem quasiCentroidAlgEquivCenter_apply (φ : quasiCentroidSubalgebra R A) :
    (quasiCentroidAlgEquivCenter R A φ : A) = (φ : Module.End R A) 1 := by rfl

/-- Inverse evaluation of `quasiCentroidAlgEquivCenter R A` in `Module.End R A`. -/
@[simp, grind =]
theorem quasiCentroidAlgEquivCenter_symm_apply (z : Subalgebra.center R A) :
    ((quasiCentroidAlgEquivCenter R A).symm z : Module.End R A) = LinearMap.mulLeft R (z : A) := by
  rfl

/-- Pointwise evaluation of `(quasiCentroidAlgEquivCenter R A).symm z` on `x : A`. -/
theorem quasiCentroidAlgEquivCenter_symm_apply_apply (z : Subalgebra.center R A) (x : A) :
    ((quasiCentroidAlgEquivCenter R A).symm z : Module.End R A) x = (z : A) * x := by rfl

/-- Underlying central element of `quasiCentroidLinearEquivCenter R A φ`. -/
theorem quasiCentroidLinearEquivCenter_def (φ : quasiCentroidSubmodule R A) :
    quasiCentroidLinearEquivCenter R A φ =
      ⟨(φ : Module.End R A) 1, Subalgebra.mem_center_iff.mpr fun x ↦ by
        rw [← φ.property.apply_eq_mul_map_one x, φ.property.apply_eq_map_one_mul x]⟩ := by rfl

/-- Forward evaluation of `quasiCentroidLinearEquivCenter R A` in `A`. -/
@[simp, grind =]
theorem quasiCentroidLinearEquivCenter_apply (φ : quasiCentroidSubmodule R A) :
    (quasiCentroidLinearEquivCenter R A φ : A) = (φ : Module.End R A) 1 := by rfl

/-- Inverse evaluation of `quasiCentroidLinearEquivCenter R A` in `Module.End R A`. -/
@[simp, grind =]
theorem quasiCentroidLinearEquivCenter_symm_apply (z : Subalgebra.center R A) :
    ((quasiCentroidLinearEquivCenter R A).symm z : Module.End R A) = LinearMap.mulLeft R (z : A) :=
  by rfl

/-- Pointwise evaluation of `(quasiCentroidLinearEquivCenter R A).symm z` on `x : A`. -/
theorem quasiCentroidLinearEquivCenter_symm_apply_apply (z : Subalgebra.center R A) (x : A) :
    ((quasiCentroidLinearEquivCenter R A).symm z : Module.End R A) x = (z : A) * x := by rfl

end QuasiCentroidSubalgebraAndCenter

/-! ### 4. Concrete benchmark witnesses on `Matrix (Fin 2) (Fin 2) ℚ` and `ℚ × ℚ` -/

section MatrixBenchmarkWitnesses

/-- The `R`-linear endomorphism `M ↦ Matrix.trace M • 1` on `Matrix n n R`. -/
def matrixTraceScalarMap (R n : Type*) [CommSemiring R] [Fintype n] [DecidableEq n] :
    Module.End R (Matrix n n R) :=
  LinearMap.smulRight (Matrix.traceLinearMap n R R) (1 : Matrix n n R)

/-- Unfolding definition of `PaperLib.NonAssocRing.matrixTraceScalarMap`. -/
theorem matrixTraceScalarMap_def (R n : Type*) [CommSemiring R] [Fintype n] [DecidableEq n] :
    matrixTraceScalarMap R n =
      LinearMap.smulRight (Matrix.traceLinearMap n R R) (1 : Matrix n n R) := by rfl

/-- Pointwise evaluation of `PaperLib.NonAssocRing.matrixTraceScalarMap`. -/
@[simp, grind =]
theorem matrixTraceScalarMap_apply {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) :
    matrixTraceScalarMap R n M = Matrix.trace M • (1 : Matrix n n R) := by rfl

/-- On any square matrix algebra `Matrix n n R`, `M ↦ Matrix.trace M • 1` is a commuting linear
map. -/
theorem isCommutingMap_matrixTraceScalarMap (R n : Type*) [CommSemiring R] [Fintype n]
    [DecidableEq n] : IsCommutingMap (matrixTraceScalarMap R n) := fun M ↦ by
  simp only [matrixTraceScalarMap_apply, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Positive benchmark witness: the commutator biderivation on `Matrix (Fin 2) (Fin 2) ℚ` is a
nonzero skew-symmetric biderivation. -/
theorem commutatorBideriv_matrix_two_rat_ne_zero :
    commutatorBideriv ℚ (Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 := by
  intro h0
  let e00 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  have heval : commutatorBideriv ℚ (Matrix (Fin 2) (Fin 2) ℚ) e00 e01 0 1 = 0 := by rw [h0]; rfl
  simp only [commutatorBideriv_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, e00,
    e01, Matrix.single_apply] at heval
  norm_num at heval

/-- Separation witness: `M ↦ Matrix.trace M • 1` on `Matrix (Fin 2) (Fin 2) ℚ` is not a
quasi-centroid map. -/
theorem not_isQuasiCentroidMap_matrixTraceScalarMap_two_rat :
    ¬ IsQuasiCentroidMap (matrixTraceScalarMap ℚ (Fin 2)) := by
  intro hqc
  let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  have heval := congrFun (congrFun (hqc 1 e01) 0) 1
  simp only [matrixTraceScalarMap_apply, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, e01, Matrix.single_apply] at heval
  norm_num at heval

/-- Strict submodule separation over `ℚ`: on `Matrix (Fin 2) (Fin 2) ℚ`, the quasi-centroid
submodule is strictly contained in the commuting linear map submodule. -/
theorem quasiCentroidSubmodule_lt_commutingMapSubmodule_matrix_two_rat :
    quasiCentroidSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) <
      commutingMapSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  refine lt_of_le_of_ne
    (quasiCentroidSubmodule_le_commutingMapSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) fun h ↦ ?_
  have hmem : matrixTraceScalarMap ℚ (Fin 2) ∈
      commutingMapSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    mem_commutingMapSubmodule_iff.mpr (isCommutingMap_matrixTraceScalarMap ℚ (Fin 2))
  rw [← h, mem_quasiCentroidSubmodule_iff] at hmem
  exact not_isQuasiCentroidMap_matrixTraceScalarMap_two_rat hmem

/-- Negative benchmark witness: left multiplication by the matrix unit `Matrix.single 0 1 1` on
`Matrix (Fin 2) (Fin 2) ℚ` is not a commuting linear map (witnessed at `Matrix.single 1 0 1`). -/
theorem not_isCommutingMap_mulLeft_e01_matrix_two_rat :
    ¬ IsCommutingMap (LinearMap.mulLeft ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) := by
  intro hcomm
  let e10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  have heval := congrFun (congrFun (hcomm e10) 1) 0
  simp only [LinearMap.mulLeft_apply, Matrix.mul_apply, Fin.sum_univ_two, e10,
    Matrix.single_apply] at heval
  norm_num at heval

/-- Submodule non-membership form: left multiplication by `Matrix.single 0 1 1` does not belong to
`commutingMapSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)`. -/
theorem mulLeft_e01_notMem_commutingMapSubmodule_matrix_two_rat :
    LinearMap.mulLeft ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ∉
      commutingMapSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [mem_commutingMapSubmodule_iff]
  exact not_isCommutingMap_mulLeft_e01_matrix_two_rat

/-- Strict upper separation over `ℚ`: `commutingMapSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) < ⊤`. -/
theorem commutingMapSubmodule_lt_top_matrix_two_rat :
    commutingMapSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) < ⊤ := by
  refine lt_of_le_of_ne le_top fun h ↦
    mulLeft_e01_notMem_commutingMapSubmodule_matrix_two_rat ?_
  rw [h]
  exact Submodule.mem_top

/-- Negative benchmark witness: matrix multiplication on `Matrix (Fin 2) (Fin 2) ℚ` is not a
biderivation. -/
theorem not_isBiderivation_mul_matrix_two_rat :
    ¬ IsBiderivation (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro hbi
  have h1 := hbi.map_one_left (1 : Matrix (Fin 2) (Fin 2) ℚ)
  have h00 := congrFun (congrFun h1 0) 0
  simp only [LinearMap.mul_apply', one_mul, Matrix.one_apply_eq, Matrix.zero_apply] at h00
  exact one_ne_zero h00

end MatrixBenchmarkWitnesses

section ProdBenchmarkWitnesses

/-- Over every commutative ring `R`, the biderivation submodule of `R × R` is trivial. -/
theorem biderivationSubmodule_prod_self_eq_bot (R : Type*) [CommRing R] :
    biderivationSubmodule R (R × R) = ⊥ := by
  rw [eq_bot_iff]
  intro δ hδ
  rw [Submodule.mem_bot]
  refine LinearMap.ext fun u ↦ ?_
  have hu : δ u ∈ TauCeti.derivationLieAlgebra R (R × R) :=
    (mem_biderivationSubmodule_iff.mp hδ).apply_mem_derivationLieAlgebra u
  rw [derivationLieAlgebra_prod_self_eq_bot R, LieSubalgebra.mem_bot] at hu
  exact hu

/-- On `ℚ × ℚ`, every `ℚ`-biderivation vanishes (`biderivationSubmodule ℚ (ℚ × ℚ) = ⊥`). -/
theorem biderivationSubmodule_rat_prod_eq_bot :
    biderivationSubmodule ℚ (ℚ × ℚ) = ⊥ :=
  biderivationSubmodule_prod_self_eq_bot ℚ

/-- Ordinary multiplication on `ℚ × ℚ` is a symmetric `ℚ`-bilinear map. -/
theorem isSymm_mul_rat_prod (u v : ℚ × ℚ) :
    LinearMap.mul ℚ (ℚ × ℚ) u v = LinearMap.mul ℚ (ℚ × ℚ) v u :=
  mul_comm u v

/-- Negative benchmark witness: ordinary multiplication on `ℚ × ℚ` is not a biderivation. -/
theorem not_isBiderivation_mul_rat_prod :
    ¬ IsBiderivation (LinearMap.mul ℚ (ℚ × ℚ)) := by
  intro hbi
  have h1 := congrArg Prod.fst (hbi.map_one_left (1 : ℚ × ℚ))
  simp only [LinearMap.mul_apply', one_mul, Prod.fst_one, Prod.fst_zero] at h1
  exact one_ne_zero h1

/-- On the commutative product algebra `ℚ × ℚ`, every `ℚ`-linear endomorphism is a commuting map. -/
theorem commutingMapSubmodule_rat_prod_eq_top :
    commutingMapSubmodule ℚ (ℚ × ℚ) = ⊤ :=
  commutingMapSubmodule_of_commSemiring ℚ (ℚ × ℚ)

/-- The `ℚ`-linear coordinate swap `LinearEquiv.prodComm ℚ ℚ ℚ` on `ℚ × ℚ` belongs to
`commutingMapSubmodule ℚ (ℚ × ℚ)`. -/
theorem prodComm_mem_commutingMapSubmodule_rat :
    (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap ∈ commutingMapSubmodule ℚ (ℚ × ℚ) := by
  rw [commutingMapSubmodule_rat_prod_eq_top]
  exact Submodule.mem_top

/-- Separation witness: the coordinate swap `LinearEquiv.prodComm ℚ ℚ ℚ` on `ℚ × ℚ` does not belong
to `quasiCentroidSubmodule ℚ (ℚ × ℚ)` (witnessed at `e₁ = (1, 0)` and `e₂ = (0, 1)`). -/
theorem prodComm_notMem_quasiCentroidSubmodule_rat :
    (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap ∉ quasiCentroidSubmodule ℚ (ℚ × ℚ) := by
  rw [mem_quasiCentroidSubmodule_iff, isQuasiCentroidMap_iff]
  intro hqc
  have heval := congrArg Prod.fst (hqc (1, 0) (0, 1))
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
    Prod.mk_mul_mk, mul_zero, mul_one] at heval
  exact zero_ne_one heval

/-- Strict submodule separation on `ℚ × ℚ`: `quasiCentroidSubmodule ℚ (ℚ × ℚ) <
commutingMapSubmodule ℚ (ℚ × ℚ)`. -/
theorem quasiCentroidSubmodule_lt_commutingMapSubmodule_rat_prod :
    quasiCentroidSubmodule ℚ (ℚ × ℚ) < commutingMapSubmodule ℚ (ℚ × ℚ) :=
  lt_of_le_of_ne (quasiCentroidSubmodule_le_commutingMapSubmodule ℚ (ℚ × ℚ)) fun h ↦
    prodComm_notMem_quasiCentroidSubmodule_rat (h ▸ prodComm_mem_commutingMapSubmodule_rat)

end ProdBenchmarkWitnesses

end PaperLib.NonAssocRing

end
