module

public import PaperLib.RingTheory.MvPowerSeries.InverseFunction
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPowerSeries.Trunc

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Formal Coordinate Automorphism Group and Total-Degree Truncation Calculus

Building on `PaperLib.RingTheory.MvPowerSeries.InverseFunction`, this module formalizes the
group structure on multivariate formal coordinate automorphisms `MvPowerSeries.CoordAuto σ R` over a
commutative ring `R`, its canonical homomorphisms to `GL σ R`, `R`-algebra automorphisms of
`MvPowerSeries σ R`, and base-change rings, together with the total-degree truncation calculus and
sharpness counterexamples.

## Main declarations

- `MvPowerSeries.substComp_linearFamily_left`, `MvPowerSeries.isFormalCoordAuto_linearFamily`,
  `MvPowerSeries.formalCoordInv_linearFamily`, `MvPowerSeries.IsFormalCoordAuto.formalCoordInv`,
  `MvPowerSeries.formalCoordInv_formalCoordInv`, `MvPowerSeries.formalCoordInv_substComp`:
  raw-family algebraic laws for linear preconditioning and compositional inversion.
- `MvPowerSeries.CoordAuto`, `MvPowerSeries.CoordAuto.instGroup`: the bundled group of formal
  coordinate automorphisms under `substComp`, `X`, and compositional inversion (`[Finite σ]`).
- `MvPowerSeries.CoordAuto.jacobianHom`, `MvPowerSeries.CoordAuto.linearSection`: split surjective
  Jacobian homomorphism into `Matrix.GeneralLinearGroup σ R` and its linear section.
- `MvPowerSeries.CoordAuto.substAlgEquiv`, `MvPowerSeries.CoordAuto.algEquivHom`: contravariant
  substitution `R`-algebra equivalence and covariant injective group homomorphism.
- `MvPowerSeries.map_substComp`, `MvPowerSeries.CoordAuto.baseChangeHom`: functorial coefficientwise
  base change along ring homomorphisms `R →+* S` compatible with `jacobianHom`.
- `MvPowerSeries.truncTotalFamily`, `MvPowerSeries.homogCompFamily`, `MvPowerSeries.constFamily`:
  total-degree truncation `φ_{\le m}`, degree-`d` homogeneous part `φ_{[d]}`, and constant part.
- `MvPowerSeries.truncTotalFamily_eq_iff_le_order`, `MvPowerSeries.add_substComp`,
  `MvPowerSeries.isHomogeneous_one_substComp_add`,
  `MvPowerSeries.truncTotalFamily_homogCompFamily_substComp`,
  `MvPowerSeries.truncTotalFamily_substComp_eq_sum`,
  `MvPowerSeries.truncTotalFamily_substComp_eq_truncTotalFamily`,
  `MvPowerSeries.truncTotalFamily_substComp_succ`, `MvPowerSeries.homogCompFamily_succ_substComp`,
  `MvPowerSeries.truncTotalFamily_eq_truncTotalFamily_formalCoordInv`,
  `MvPowerSeries.truncTotalFamily_substComp_symm`,
  `MvPowerSeries.homogCompFamily_succ_substComp_comm`: truncation calculus and uniqueness.
- `MvPowerSeries.cutoff_sharpness_zero`, `MvPowerSeries.cutoff_sharpness_nonconstant`:
  sharpness witnesses at `k = 0` over nontrivial rings and for nilpotent constant terms.

## References

* Xue Zhang, *Periodic multivariate formal power series*, arXiv:2206.05525 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace MvPowerSeries

/-! ### Generic raw-family compositional and linear lemmas -/

section RawFamily

variable {σ τ υ R : Type*} [CommRing R]

/-- Left composition with `linearFamily A` evaluates as a matrix-vector linear combination. -/
theorem substComp_linearFamily_left [Fintype τ] (A : Matrix σ τ R)
    (g : τ → MvPowerSeries υ R) (i : σ) :
    substComp (linearFamily A) g i = ∑ j : τ, C (A i j) * g j := by
  have hcoe : linearFamily A i = ((∑ j : τ, MvPolynomial.C (A i j) * MvPolynomial.X j :
      MvPolynomial τ R) : MvPowerSeries τ R) := by
    rw [linearFamily_apply, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_mul,
      MvPolynomial.coe_C, MvPolynomial.coe_X]
  rw [substComp_apply, hcoe, subst_coe, map_sum]
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

private lemma cc_of_auto {f : σ → MvPowerSeries σ R} (hf : IsFormalCoordAuto f) (i : σ) :
    constantCoeff (f i) = 0 := (isFormalCoordAuto_iff.mp hf).1 i

end RawFamily

section RawAutoInv

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

private lemma det_of_auto {f : σ → MvPowerSeries σ R} (hf : IsFormalCoordAuto f) :
    IsUnit (originJacobian f).det := (isFormalCoordAuto_iff_isUnit_det.mp hf).2

/-- Every invertible matrix `P : Matrix.GeneralLinearGroup σ R` induces a formal coordinate
automorphism `linearFamily P.val`. -/
theorem isFormalCoordAuto_linearFamily (P : Matrix.GeneralLinearGroup σ R) :
    IsFormalCoordAuto (linearFamily P.val) :=
  isFormalCoordAuto_iff.mpr ⟨constantCoeff_linearFamily P.val, linearFamily P⁻¹.val,
    constantCoeff_linearFamily P⁻¹.val,
    by rw [substComp_linearFamily_linearFamily, Units.mul_inv, linearFamily_one],
    by rw [substComp_linearFamily_linearFamily, Units.inv_mul, linearFamily_one]⟩

/-- The formal coordinate inverse of `linearFamily P.val` is `linearFamily P⁻¹.val`. -/
@[simp] theorem formalCoordInv_linearFamily (P : Matrix.GeneralLinearGroup σ R) :
    formalCoordInv (linearFamily P.val) = linearFamily P⁻¹.val :=
  (eq_formalCoordInv_of_substComp_right (constantCoeff_linearFamily P.val)
    (constantCoeff_linearFamily P⁻¹.val)
    (by rw [substComp_linearFamily_linearFamily, Units.mul_inv, linearFamily_one])).symm

/-- `formalCoordInv f` of a formal coordinate automorphism `f` is again a formal coordinate
automorphism. -/
theorem IsFormalCoordAuto.formalCoordInv {f : σ → MvPowerSeries σ R} (hf : IsFormalCoordAuto f) :
    IsFormalCoordAuto (MvPowerSeries.formalCoordInv f) :=
  isFormalCoordAuto_iff.mpr ⟨constantCoeff_formalCoordInv (cc_of_auto hf) (det_of_auto hf), f,
    cc_of_auto hf, substComp_formalCoordInv_left (cc_of_auto hf) (det_of_auto hf),
    substComp_formalCoordInv_right (cc_of_auto hf) (det_of_auto hf)⟩

/-- Double compositional inversion of a formal coordinate automorphism recovers `f`. -/
@[simp] theorem formalCoordInv_formalCoordInv {f : σ → MvPowerSeries σ R}
    (hf : IsFormalCoordAuto f) : formalCoordInv (formalCoordInv f) = f :=
  (eq_formalCoordInv_of_substComp_right
    (constantCoeff_formalCoordInv (cc_of_auto hf) (det_of_auto hf)) (cc_of_auto hf)
    (substComp_formalCoordInv_left (cc_of_auto hf) (det_of_auto hf))).symm

/-- Formal coordinate inversion reverses formal composition. -/
theorem formalCoordInv_substComp {f g : σ → MvPowerSeries σ R}
    (hf : IsFormalCoordAuto f) (hg : IsFormalCoordAuto g) :
    formalCoordInv (substComp f g) = substComp (formalCoordInv g) (formalCoordInv f) := by
  have hf₀ := cc_of_auto hf; have hg₀ := cc_of_auto hg
  have hfi := constantCoeff_formalCoordInv hf₀ (det_of_auto hf)
  have hgi := constantCoeff_formalCoordInv hg₀ (det_of_auto hg)
  refine (eq_formalCoordInv_of_substComp_right
    (fun i ↦ by rw [constantCoeff_substComp f hg₀, hf₀])
    (fun i ↦ by rw [constantCoeff_substComp _ hfi, hgi]) ?_).symm
  rw [substComp_assoc f hg₀ (fun i ↦ by rw [constantCoeff_substComp _ hfi, hgi]),
    ← substComp_assoc g hgi hfi, substComp_formalCoordInv_right hg₀ (det_of_auto hg),
    X_substComp hfi, substComp_formalCoordInv_right hf₀ (det_of_auto hf)]

end RawAutoInv

/-! ### The group of formal coordinate automorphisms -/

/-- The bundled type of formal coordinate automorphisms `σ → MvPowerSeries σ R`. -/
@[ext]
structure CoordAuto (σ R : Type*) [CommRing R] where
  /-- The underlying formal power series family `σ → MvPowerSeries σ R`. -/
  toFun : σ → MvPowerSeries σ R
  /-- Proof that `toFun` is a formal coordinate automorphism. -/
  isFormalCoordAuto' : IsFormalCoordAuto toFun

namespace CoordAuto

section CoordAutoAPI

variable {σ R : Type*} [CommRing R]

/-- Function-like coercion viewing `φ : CoordAuto σ R` as a formal power series family
`σ → MvPowerSeries σ R`. -/
instance instFunLike : FunLike (CoordAuto σ R) σ (MvPowerSeries σ R) where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

/-- Definitional formula relating `DFunLike.coe` and `CoordAuto.toFun`. -/
theorem toFun_def (φ : CoordAuto σ R) : (φ : σ → MvPowerSeries σ R) = φ.toFun := by rfl

@[simp, grind =] theorem coe_mk (f : σ → MvPowerSeries σ R) (hf : IsFormalCoordAuto f) :
    ((⟨f, hf⟩ : CoordAuto σ R) : σ → MvPowerSeries σ R) = f := by rfl

/-- Componentwise evaluation of a `CoordAuto` constructed from `⟨f, hf⟩`. -/
theorem mk_apply (f : σ → MvPowerSeries σ R) (hf : IsFormalCoordAuto f) (i : σ) :
    (⟨f, hf⟩ : CoordAuto σ R) i = f i := by rfl

/-- Pointwise extensionality characterization of equality in `CoordAuto σ R`. -/
theorem coe_ext_iff {φ ψ : CoordAuto σ R} : φ = ψ ↔ ∀ i, φ i = ψ i := DFunLike.ext_iff

/-- Every `φ : CoordAuto σ R` satisfies `IsFormalCoordAuto`. -/
theorem isFormalCoordAuto (φ : CoordAuto σ R) :
    IsFormalCoordAuto (φ : σ → MvPowerSeries σ R) := φ.isFormalCoordAuto'

/-- Every component of `φ : CoordAuto σ R` has zero constant coefficient. -/
theorem constantCoeff_apply (φ : CoordAuto σ R) (i : σ) : constantCoeff (φ i) = 0 :=
  (isFormalCoordAuto_iff.mp φ.isFormalCoordAuto').1 i

/-- The origin Jacobian determinant of any `φ : CoordAuto σ R` is a unit in `R`. -/
theorem isUnit_det_originJacobian [Fintype σ] [DecidableEq σ] (φ : CoordAuto σ R) :
    IsUnit (originJacobian (φ : σ → MvPowerSeries σ R)).det :=
  (isFormalCoordAuto_iff_isUnit_det.mp φ.isFormalCoordAuto').2

/-- Canonical equivalence between `CoordAuto σ R` and `{f // IsFormalCoordAuto f}`. -/
def equivSubtype : CoordAuto σ R ≃ {f : σ → MvPowerSeries σ R // IsFormalCoordAuto f} where
  toFun φ := ⟨φ.toFun, φ.isFormalCoordAuto'⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_apply (φ : CoordAuto σ R) :
    equivSubtype φ = ⟨φ, φ.isFormalCoordAuto⟩ := by rfl

@[simp, grind =] theorem equivSubtype_symm_apply
    (f : {f : σ → MvPowerSeries σ R // IsFormalCoordAuto f}) :
    equivSubtype.symm f = ⟨f.val, f.property⟩ := by rfl

end CoordAutoAPI

section GroupStruct

variable {σ R : Type*} [CommRing R]

/-- For finite `σ`, `CoordAuto σ R` forms a group under formal composition `substComp`, identity
`X`, and compositional inversion. -/
noncomputable instance instGroup [Finite σ] : Group (CoordAuto σ R) where
  mul φ ψ := ⟨substComp φ ψ, φ.isFormalCoordAuto.substComp ψ.isFormalCoordAuto⟩
  one := ⟨X, isFormalCoordAuto_X⟩
  inv φ :=
    let h := (isFormalCoordAuto_iff.mp φ.isFormalCoordAuto').2
    ⟨h.choose, isFormalCoordAuto_iff.mpr
      ⟨h.choose_spec.1, φ, φ.constantCoeff_apply, h.choose_spec.2.2, h.choose_spec.2.1⟩⟩
  mul_assoc φ ψ χ := DFunLike.ext _ _ (fun i ↦
    congrFun (substComp_assoc φ ψ.constantCoeff_apply χ.constantCoeff_apply) i)
  one_mul φ := DFunLike.ext _ _ (fun i ↦ congrFun (X_substComp φ.constantCoeff_apply) i)
  mul_one φ := DFunLike.ext _ _ (fun i ↦ congrFun (substComp_X_right φ) i)
  inv_mul_cancel φ := DFunLike.ext _ _ (fun i ↦
    congrFun (isFormalCoordAuto_iff.mp φ.isFormalCoordAuto').2.choose_spec.2.2 i)

@[simp, grind =] theorem coe_one [Finite σ] :
    ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R) = X := by rfl

@[simp, grind =] theorem toFun_one [Finite σ] : (1 : CoordAuto σ R).toFun = X := by rfl

@[simp, grind =] theorem coe_mul [Finite σ] (φ ψ : CoordAuto σ R) :
    ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) = substComp φ ψ := by rfl

@[simp, grind =] theorem toFun_mul [Finite σ] (φ ψ : CoordAuto σ R) :
    (φ * ψ).toFun = substComp φ ψ := by rfl

@[simp, grind =] theorem constantCoeff_inv [Finite σ] (φ : CoordAuto σ R) (i : σ) :
    constantCoeff ((φ⁻¹ : CoordAuto σ R) i) = 0 := (φ⁻¹ : CoordAuto σ R).constantCoeff_apply i

@[simp, grind =] theorem substComp_coe_inv_right [Finite σ] (φ : CoordAuto σ R) :
    substComp (φ : σ → MvPowerSeries σ R) (φ⁻¹ : CoordAuto σ R) = X :=
  (isFormalCoordAuto_iff.mp φ.isFormalCoordAuto').2.choose_spec.2.1

@[simp, grind =] theorem substComp_coe_inv_left [Finite σ] (φ : CoordAuto σ R) :
    substComp ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) φ = X :=
  (isFormalCoordAuto_iff.mp φ.isFormalCoordAuto').2.choose_spec.2.2

@[simp, grind =] theorem coe_inv [Fintype σ] [DecidableEq σ] (φ : CoordAuto σ R) :
    ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) = formalCoordInv φ :=
  eq_formalCoordInv_of_substComp_right φ.constantCoeff_apply (constantCoeff_inv φ)
    (substComp_coe_inv_right φ)

@[simp, grind =] theorem toFun_inv [Fintype σ] [DecidableEq σ] (φ : CoordAuto σ R) :
    (φ⁻¹ : CoordAuto σ R).toFun = formalCoordInv φ := coe_inv φ

end GroupStruct

/-! ### Jacobian homomorphism, linear section, algebra automorphisms, and base change -/

section JacobianAndLinear

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The **Jacobian group homomorphism** `J : CoordAuto σ R →* Matrix.GeneralLinearGroup σ R`
sending `φ` to `originJacobian φ`. -/
noncomputable def jacobianHom : CoordAuto σ R →* Matrix.GeneralLinearGroup σ R where
  toFun φ := Matrix.GeneralLinearGroup.mk'' (originJacobian φ) φ.isUnit_det_originJacobian
  map_one' := Matrix.GeneralLinearGroup.ext fun i j ↦ by simp [coe_one]
  map_mul' φ ψ := Matrix.GeneralLinearGroup.ext fun i j ↦ by
    simp [coe_mul, originJacobian_substComp _ ψ.constantCoeff_apply]

/-- Definitional formula for `CoordAuto.jacobianHom`. -/
theorem jacobianHom_def (φ : CoordAuto σ R) :
    jacobianHom φ =
      Matrix.GeneralLinearGroup.mk'' (originJacobian φ) φ.isUnit_det_originJacobian := by rfl

@[simp, grind =] theorem jacobianHom_apply (φ : CoordAuto σ R) :
    (jacobianHom φ : Matrix σ σ R) = originJacobian φ := by rfl

/-- The origin Jacobian matrix of `φ : CoordAuto σ R` equals the matrix of `jacobianHom φ`. -/
theorem originJacobian_coe (φ : CoordAuto σ R) :
    originJacobian (φ : σ → MvPowerSeries σ R) = (jacobianHom φ : Matrix σ σ R) := by rfl

/-- Membership in `jacobianHom.ker` is equivalent to having identity origin Jacobian matrix `1`. -/
theorem mem_ker_jacobianHom_iff (φ : CoordAuto σ R) :
    φ ∈ (jacobianHom (σ := σ) (R := R)).ker ↔ originJacobian (φ : σ → MvPowerSeries σ R) = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]; rfl

/-- The **linear section** `L : Matrix.GeneralLinearGroup σ R →* CoordAuto σ R` sending `A` to
`linearFamily A.val`. -/
noncomputable def linearSection : Matrix.GeneralLinearGroup σ R →* CoordAuto σ R where
  toFun A := ⟨linearFamily A.val, isFormalCoordAuto_linearFamily A⟩
  map_one' := DFunLike.ext _ _ (by simp [coe_one])
  map_mul' A B := DFunLike.ext _ _ fun i ↦ by
    have h := (substComp_linearFamily_linearFamily A.val B.val).symm
    rw [← Units.val_mul] at h
    exact congrFun h i

/-- Definitional formula for `CoordAuto.linearSection`. -/
theorem linearSection_def (A : Matrix.GeneralLinearGroup σ R) :
    linearSection A = ⟨linearFamily A.val, isFormalCoordAuto_linearFamily A⟩ := by rfl

@[simp, grind =] theorem linearSection_apply (A : Matrix.GeneralLinearGroup σ R) :
    ((linearSection A : CoordAuto σ R) : σ → MvPowerSeries σ R) = linearFamily A.val := by rfl

/-- `jacobianHom` restricts to the identity on `linearSection A`. -/
@[simp] theorem jacobianHom_linearSection (A : Matrix.GeneralLinearGroup σ R) :
    jacobianHom (linearSection A) = A :=
  Matrix.GeneralLinearGroup.ext fun i j ↦ by
    rw [jacobianHom_apply, linearSection_apply, originJacobian_linearFamily]

/-- `linearSection` is a right inverse to `jacobianHom` as a group homomorphism. -/
theorem jacobianHom_comp_linearSection :
    (jacobianHom (σ := σ) (R := R)).comp linearSection = MonoidHom.id _ :=
  MonoidHom.ext jacobianHom_linearSection

/-- The linear section `CoordAuto.linearSection` is injective. -/
theorem linearSection_injective : Function.Injective (linearSection (σ := σ) (R := R)) :=
  fun _ _ h ↦ by simpa using congrArg jacobianHom h

/-- The Jacobian homomorphism `CoordAuto.jacobianHom` is surjective. -/
theorem jacobianHom_surjective : Function.Surjective (jacobianHom (σ := σ) (R := R)) :=
  fun A ↦ ⟨linearSection A, jacobianHom_linearSection A⟩

/-- Preconditioning `φ` on the right by `linearSection (jacobianHom φ)⁻¹` lies in `ker`. -/
theorem mul_linearSection_inv_mem_ker (φ : CoordAuto σ R) :
    φ * linearSection (jacobianHom φ)⁻¹ ∈ (jacobianHom (σ := σ) (R := R)).ker := by
  rw [MonoidHom.mem_ker, map_mul, jacobianHom_linearSection, mul_inv_cancel]

/-- Semidirect factorization of `φ : CoordAuto σ R` through `jacobianHom.ker` and
`linearSection`. -/
theorem eq_mul_linearSection (φ : CoordAuto σ R) :
    φ = (φ * linearSection (jacobianHom φ)⁻¹) * linearSection (jacobianHom φ) := by
  rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- Uniqueness of the semidirect factorization `φ = ψ * linearSection A` with `ψ ∈ jacobianHom.ker`
and `A : Matrix.GeneralLinearGroup σ R`. -/
theorem existsUnique_ker_mul_linearSection (φ : CoordAuto σ R) :
    ∃! p : (jacobianHom (σ := σ) (R := R)).ker × Matrix.GeneralLinearGroup σ R,
      φ = p.1.val * linearSection p.2 := by
  refine ⟨⟨⟨φ * linearSection (jacobianHom φ)⁻¹, mul_linearSection_inv_mem_ker φ⟩,
    jacobianHom φ⟩, eq_mul_linearSection φ, ?_⟩
  rintro ⟨⟨ψ, hψ⟩, A⟩ h
  have hA : A = jacobianHom φ := by
    have hj := congrArg jacobianHom h
    rw [map_mul, MonoidHom.mem_ker.mp hψ, one_mul, jacobianHom_linearSection] at hj
    exact hj.symm
  subst hA
  have hψ' : ψ = φ * linearSection (jacobianHom φ)⁻¹ := by
    rw [map_inv]; exact eq_mul_inv_of_mul_eq (by simpa using h.symm)
  exact Prod.ext (Subtype.ext hψ') rfl

end JacobianAndLinear

section AlgEquivSection

variable {σ R : Type*} [CommRing R] [Finite σ]

/-- The contravariant substitution `R`-algebra equivalence `h ↦ subst φ h`. -/
noncomputable def substAlgEquiv (φ : CoordAuto σ R) :
    MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R :=
  AlgEquiv.ofAlgHom
    (substAlgHom (hasSubst_of_constantCoeff_zero φ.constantCoeff_apply))
    (substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_inv φ)))
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_inv φ))
        (hasSubst_of_constantCoeff_zero φ.constantCoeff_apply)]
      have hcomp : (fun s ↦ subst (φ : σ → MvPowerSeries σ R) ((φ⁻¹ : CoordAuto σ R) s)) =
          substComp ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) φ :=
        funext fun s ↦ (substComp_apply _ _ s).symm
      rw [hcomp, substComp_coe_inv_left, subst_self, id_eq])
    (AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero φ.constantCoeff_apply)
        (hasSubst_of_constantCoeff_zero (constantCoeff_inv φ))]
      have hcomp : (fun s ↦ subst ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) (φ s)) =
          substComp (φ : σ → MvPowerSeries σ R) (φ⁻¹ : CoordAuto σ R) :=
        funext fun s ↦ (substComp_apply _ _ s).symm
      rw [hcomp, substComp_coe_inv_right, subst_self, id_eq])

@[simp] theorem substAlgEquiv_apply (φ : CoordAuto σ R) (h : MvPowerSeries σ R) :
    substAlgEquiv φ h = subst (φ : σ → MvPowerSeries σ R) h :=
  substAlgHom_apply (hasSubst_of_constantCoeff_zero φ.constantCoeff_apply) h

@[simp] theorem substAlgEquiv_symm_apply (φ : CoordAuto σ R) (h : MvPowerSeries σ R) :
    (substAlgEquiv φ).symm h = subst (φ⁻¹ : CoordAuto σ R) h :=
  substAlgHom_apply (hasSubst_of_constantCoeff_zero (constantCoeff_inv φ)) h

/-- The inverse equivalence `(substAlgEquiv φ).symm` equals `substAlgEquiv φ⁻¹`. -/
theorem substAlgEquiv_symm (φ : CoordAuto σ R) :
    (substAlgEquiv φ).symm = substAlgEquiv φ⁻¹ := AlgEquiv.ext fun h ↦ by simp

/-- The identity automorphism `1 : CoordAuto σ R` induces `AlgEquiv.refl`. -/
theorem substAlgEquiv_one : substAlgEquiv (1 : CoordAuto σ R) = AlgEquiv.refl :=
  AlgEquiv.ext fun h ↦ by simp [coe_one, subst_self]

/-- `substAlgEquiv` is contravariant:
`substAlgEquiv (φ * ψ) = substAlgEquiv ψ * substAlgEquiv φ`. -/
theorem substAlgEquiv_mul (φ ψ : CoordAuto σ R) :
    substAlgEquiv (φ * ψ) = substAlgEquiv ψ * substAlgEquiv φ :=
  AlgEquiv.ext fun h ↦ by
    simp only [substAlgEquiv_apply, coe_mul, AlgEquiv.mul_apply]
    have hcomp : (fun s ↦ subst (ψ : σ → MvPowerSeries σ R) (φ s)) = substComp φ ψ :=
      funext fun s ↦ (substComp_apply _ _ s).symm
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero φ.constantCoeff_apply)
      (hasSubst_of_constantCoeff_zero ψ.constantCoeff_apply), hcomp]

/-- The **covariant algebra-automorphism homomorphism**
`CoordAuto σ R →* (MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R)` sending
`φ ↦ (substAlgEquiv φ).symm`. -/
noncomputable def algEquivHom :
    CoordAuto σ R →* (MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R) where
  toFun φ := (substAlgEquiv φ).symm
  map_one' := by rw [substAlgEquiv_one]; rfl
  map_mul' φ ψ := by
    rw [substAlgEquiv_mul, ← AlgEquiv.aut_inv, mul_inv_rev, AlgEquiv.aut_inv, AlgEquiv.aut_inv]

/-- Definitional formula for `CoordAuto.algEquivHom`. -/
theorem algEquivHom_def (φ : CoordAuto σ R) : algEquivHom φ = (substAlgEquiv φ).symm := by rfl

@[simp, grind =] theorem algEquivHom_apply (φ : CoordAuto σ R) (h : MvPowerSeries σ R) :
    algEquivHom φ h = subst (φ⁻¹ : CoordAuto σ R) h := substAlgEquiv_symm_apply φ h

/-- Evaluating `algEquivHom φ` on the coordinate `X i` gives `(φ⁻¹) i`. -/
theorem algEquivHom_apply_X (φ : CoordAuto σ R) (i : σ) :
    algEquivHom φ (X i) = (φ⁻¹ : CoordAuto σ R) i := by
  rw [algEquivHom_apply, subst_X (hasSubst_of_constantCoeff_zero (constantCoeff_inv φ))]

/-- Evaluating `(algEquivHom φ).symm` on the coordinate `X i` gives `φ i`. -/
theorem algEquivHom_symm_apply_X (φ : CoordAuto σ R) (i : σ) :
    (algEquivHom φ).symm (X i) = φ i := by
  rw [algEquivHom_def, AlgEquiv.symm_symm, substAlgEquiv_apply,
    subst_X (hasSubst_of_constantCoeff_zero φ.constantCoeff_apply)]

/-- The covariant algebra-automorphism homomorphism `CoordAuto.algEquivHom` is injective. -/
theorem algEquivHom_injective : Function.Injective (algEquivHom (σ := σ) (R := R)) := by
  intro φ ψ h
  refine DFunLike.ext φ ψ fun i ↦ ?_
  rw [← algEquivHom_symm_apply_X φ i, ← algEquivHom_symm_apply_X ψ i, h]

end AlgEquivSection

end CoordAuto

section BaseChange

/-- Coefficientwise ring change `MvPowerSeries.map α` commutes with `substComp` for any
substitutable right family `g`. -/
theorem map_substComp {σ τ υ R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (f : σ → MvPowerSeries τ R) {g : τ → MvPowerSeries υ R} (hg : HasSubst g) :
    (fun i ↦ MvPowerSeries.map α (substComp f g i)) =
      substComp (fun i ↦ MvPowerSeries.map α (f i)) (fun k ↦ MvPowerSeries.map α (g k)) := by
  funext i; rw [substComp_apply, substComp_apply, map_subst hg]

/-- Over a finite index set `σ`, coefficientwise base change along `α : R →+* S` preserves
`IsFormalCoordAuto`. -/
theorem IsFormalCoordAuto.map {σ R S : Type*} [CommRing R] [CommRing S] [Finite σ]
    (α : R →+* S) {f : σ → MvPowerSeries σ R} (hf : IsFormalCoordAuto f) :
    IsFormalCoordAuto (fun i ↦ MvPowerSeries.map α (f i)) := by
  rcases isFormalCoordAuto_iff.mp hf with ⟨hf₀, g, hg₀, hfg, hgf⟩
  have hfs : HasSubst f := hasSubst_of_constantCoeff_zero hf₀
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg₀
  refine isFormalCoordAuto_iff.mpr ⟨fun i ↦ by simp [hf₀ i], fun i ↦ MvPowerSeries.map α (g i),
    fun i ↦ by simp [hg₀ i], ?_, ?_⟩
  · rw [← map_substComp α f hgs, hfg]; funext i; simp
  · rw [← map_substComp α g hfs, hgf]; funext i; simp

/-- Coefficientwise base change commutes with `originJacobian`. -/
theorem originJacobian_map {σ τ R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (f : σ → MvPowerSeries τ R) :
    originJacobian (fun i ↦ MvPowerSeries.map α (f i)) = (originJacobian f).map α := by
  ext i j
  rw [originJacobian_eq_coeff_single, Matrix.map_apply, originJacobian_eq_coeff_single, coeff_map]

namespace CoordAuto

/-- Functorial **base-change group homomorphism** `α_* : CoordAuto σ R →* CoordAuto σ S`
induced by `α : R →+* S`. -/
noncomputable def baseChangeHom {σ R S : Type*} [CommRing R] [CommRing S] [Finite σ]
    (α : R →+* S) : CoordAuto σ R →* CoordAuto σ S where
  toFun φ := ⟨fun i ↦ MvPowerSeries.map α (φ i), φ.isFormalCoordAuto.map α⟩
  map_one' := DFunLike.ext _ _ fun i ↦ by simp [coe_one]
  map_mul' φ ψ := DFunLike.ext _ _ fun i ↦ by
    have hψs : HasSubst (ψ : σ → MvPowerSeries σ R) :=
      hasSubst_of_constantCoeff_zero ψ.constantCoeff_apply
    simpa [coe_mul, substComp_apply] using map_subst hψs (φ i)

/-- Definitional formula for `CoordAuto.baseChangeHom`. -/
theorem baseChangeHom_def {σ R S : Type*} [CommRing R] [CommRing S] [Finite σ]
    (α : R →+* S) (φ : CoordAuto σ R) :
    baseChangeHom α φ = ⟨fun i ↦ MvPowerSeries.map α (φ i), φ.isFormalCoordAuto.map α⟩ := by rfl

@[simp, grind =] theorem baseChangeHom_apply {σ R S : Type*} [CommRing R] [CommRing S] [Finite σ]
    (α : R →+* S) (φ : CoordAuto σ R) (i : σ) :
    baseChangeHom α φ i = MvPowerSeries.map α (φ i) := by rfl

/-- Coefficients of `baseChangeHom α φ` are obtained by applying `α` to the coefficients of `φ`. -/
theorem coeff_baseChangeHom {σ R S : Type*} [CommRing R] [CommRing S] [Finite σ]
    (α : R →+* S) (φ : CoordAuto σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff d (baseChangeHom α φ i) = α (coeff d (φ i)) := by rw [baseChangeHom_apply, coeff_map]

/-- Base change along `RingHom.id R` is the identity group homomorphism on `CoordAuto σ R`. -/
theorem baseChangeHom_id {σ R : Type*} [CommRing R] [Finite σ] :
    baseChangeHom (σ := σ) (RingHom.id R) = MonoidHom.id (CoordAuto σ R) :=
  MonoidHom.ext fun φ ↦ DFunLike.ext _ _ fun i ↦ by simp

/-- Base change is functorial with respect to composition of ring homomorphisms. -/
theorem baseChangeHom_comp {σ R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Finite σ]
    (α : R →+* S) (β : S →+* T) :
    baseChangeHom (σ := σ) (β.comp α) = (baseChangeHom β).comp (baseChangeHom α) :=
  MonoidHom.ext fun φ ↦ DFunLike.ext _ _ fun i ↦ by simp [MvPowerSeries.map_map]

/-- Base change commutes with the Jacobian homomorphism into `Matrix.GeneralLinearGroup`. -/
theorem jacobianHom_baseChangeHom {σ R S : Type*} [CommRing R] [CommRing S] [Fintype σ]
    [DecidableEq σ] (α : R →+* S) (φ : CoordAuto σ R) :
    jacobianHom (baseChangeHom α φ) = Matrix.GeneralLinearGroup.map α (jacobianHom φ) := by
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_apply, jacobianHom_apply, jacobianHom_apply,
    originJacobian_eq_coeff_single, originJacobian_eq_coeff_single, coeff_baseChangeHom]

end CoordAuto

end BaseChange

/-! ### Total-degree truncation calculus and cutoff composition identities -/

section FamilyDefs

/-- Total-degree-`m` truncation `f_{\le m}` of a family `f : σ → MvPowerSeries τ R`, defined
componentwise via `MvPowerSeries.truncTotal (m + 1)`. -/
noncomputable def truncTotalFamily {σ τ R : Type*} [CommSemiring R] [Finite τ] (m : ℕ)
    (f : σ → MvPowerSeries τ R) : σ → MvPowerSeries τ R :=
  fun i ↦ ((f i).truncTotal (m + 1) : MvPowerSeries τ R)

/-- Definitional formula for `MvPowerSeries.truncTotalFamily`. -/
theorem truncTotalFamily_def {σ τ R : Type*} [CommSemiring R] [Finite τ] (m : ℕ)
    (f : σ → MvPowerSeries τ R) :
    truncTotalFamily m f = fun i ↦ ((f i).truncTotal (m + 1) : MvPowerSeries τ R) := by rfl

@[simp, grind =] theorem truncTotalFamily_apply {σ τ R : Type*} [CommSemiring R] [Finite τ]
    (m : ℕ) (f : σ → MvPowerSeries τ R) (i : σ) :
    truncTotalFamily m f i = ((f i).truncTotal (m + 1) : MvPowerSeries τ R) := by rfl

/-- Degree-`d` homogeneous component `f_{[d]}` of a family `f : σ → MvPowerSeries τ R`. -/
noncomputable def homogCompFamily {σ τ R : Type*} [Semiring R] (d : ℕ)
    (f : σ → MvPowerSeries τ R) : σ → MvPowerSeries τ R :=
  fun i ↦ homogeneousComponent d (f i)

/-- Definitional formula for `MvPowerSeries.homogCompFamily`. -/
theorem homogCompFamily_def {σ τ R : Type*} [Semiring R] (d : ℕ) (f : σ → MvPowerSeries τ R) :
    homogCompFamily d f = fun i ↦ homogeneousComponent d (f i) := by rfl

@[simp, grind =] theorem homogCompFamily_apply {σ τ R : Type*} [Semiring R] (d : ℕ)
    (f : σ → MvPowerSeries τ R) (i : σ) :
    homogCompFamily d f i = homogeneousComponent d (f i) := by rfl

/-- Constant-series family `i ↦ C (constantCoeff (f i))` associated to `f`. -/
noncomputable def constFamily {σ τ R : Type*} [Semiring R] (f : σ → MvPowerSeries τ R) :
    σ → MvPowerSeries τ R :=
  fun i ↦ C (constantCoeff (f i))

/-- Definitional formula for `MvPowerSeries.constFamily`. -/
theorem constFamily_def {σ τ R : Type*} [Semiring R] (f : σ → MvPowerSeries τ R) :
    constFamily f = fun i ↦ C (constantCoeff (f i)) := by rfl

@[simp, grind =] theorem constFamily_apply {σ τ R : Type*} [Semiring R]
    (f : σ → MvPowerSeries τ R) (i : σ) :
    constFamily f i = C (constantCoeff (f i)) := by rfl

end FamilyDefs

section FamilyAPI

section HomogAndConst

variable {σ τ R : Type*} [Semiring R]

/-- Coefficient formula for the degree-`d` homogeneous component `homogCompFamily d f`. -/
theorem coeff_homogCompFamily (d : ℕ) (f : σ → MvPowerSeries τ R) (i : σ) (e : τ →₀ ℕ) :
    coeff e (homogCompFamily d f i) = if e.degree = d then coeff e (f i) else 0 := by
  rw [homogCompFamily_apply, coeff_homogeneousComponent]

/-- Each component of `homogCompFamily d f` is homogeneous of total degree `d`. -/
theorem isHomogeneous_homogCompFamily (d : ℕ) (f : σ → MvPowerSeries τ R) (i : σ) :
    IsHomogeneous (homogCompFamily d f i) d := isHomogeneous_homogeneousComponent (f i) d

/-- Any homogeneous component of positive degree `d ≠ 0` has zero constant coefficient. -/
theorem constantCoeff_homogCompFamily {d : ℕ} (hd : d ≠ 0) (f : σ → MvPowerSeries τ R) (i : σ) :
    constantCoeff (homogCompFamily d f i) = 0 := constantCoeff_homogeneousComponent hd (f i)

@[simp] theorem homogCompFamily_zero_arg (d : ℕ) :
    homogCompFamily d (0 : σ → MvPowerSeries τ R) = 0 := by funext i; simp

@[simp] theorem homogCompFamily_add (d : ℕ) (f g : σ → MvPowerSeries τ R) :
    homogCompFamily d (f + g) = homogCompFamily d f + homogCompFamily d g := by funext i; simp

@[simp] theorem homogCompFamily_smul (d : ℕ) (r : R) (f : σ → MvPowerSeries τ R) :
    homogCompFamily d (r • f) = r • homogCompFamily d f := by funext i; simp

/-- The degree-`0` homogeneous component of `f` equals `constFamily f`. -/
theorem homogCompFamily_zero_eq_constFamily (f : σ → MvPowerSeries τ R) :
    homogCompFamily 0 f = constFamily f := by funext i; simp [homogeneousComponent_zero]

@[simp] theorem homogCompFamily_one_X :
    homogCompFamily 1 (X : σ → MvPowerSeries σ R) = X := by funext i; simp

/-- Every homogeneous component of `X` in degree `d ≠ 1` vanishes. -/
theorem homogCompFamily_X_of_ne {d : ℕ} (hd : d ≠ 1) :
    homogCompFamily d (X : σ → MvPowerSeries σ R) = 0 := by
  funext i; ext e; rw [coeff_homogCompFamily, Pi.zero_apply, coeff_zero]
  split_ifs with he
  · classical rw [coeff_X, ite_eq_right]; rintro rfl; simp at he; exact hd he.symm
  · rfl

/-- Idempotence and orthogonality of `homogCompFamily p` composed with `homogCompFamily q`. -/
theorem homogCompFamily_homogCompFamily (p q : ℕ) (f : σ → MvPowerSeries τ R) :
    homogCompFamily p (homogCompFamily q f) = if p = q then homogCompFamily p f else 0 := by
  funext i; ext e
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte, coeff_homogCompFamily]; split_ifs <;> rfl
  · simp only [coeff_homogCompFamily, ite_eq_right hpq, Pi.zero_apply, coeff_zero]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hpq
    · rfl
    · rfl

@[simp] theorem constFamily_zero_arg : constFamily (0 : σ → MvPowerSeries τ R) = 0 := by
  funext i; simp

@[simp] theorem constFamily_add (f g : σ → MvPowerSeries τ R) :
    constFamily (f + g) = constFamily f + constFamily g := by funext i; simp

end HomogAndConst

section HomogRing

variable {σ τ R : Type*} [Ring R]

@[simp] theorem homogCompFamily_neg (d : ℕ) (f : σ → MvPowerSeries τ R) :
    homogCompFamily d (-f) = -homogCompFamily d f := by funext i; simp

@[simp] theorem homogCompFamily_sub (d : ℕ) (f g : σ → MvPowerSeries τ R) :
    homogCompFamily d (f - g) = homogCompFamily d f - homogCompFamily d g := by funext i; simp

@[simp] theorem constFamily_neg (f : σ → MvPowerSeries τ R) :
    constFamily (-f) = -constFamily f := by funext i; simp

@[simp] theorem constFamily_sub (f g : σ → MvPowerSeries τ R) :
    constFamily (f - g) = constFamily f - constFamily g := by funext i; simp

end HomogRing

section TruncSemiring

variable {σ τ R : Type*} [CommSemiring R] [Finite τ]

/-- Coefficient formula for `truncTotalFamily m f`. -/
theorem coeff_truncTotalFamily (m : ℕ) (f : σ → MvPowerSeries τ R) (i : σ) (d : τ →₀ ℕ) :
    coeff d (truncTotalFamily m f i) = if d.degree ≤ m then coeff d (f i) else 0 := by
  rw [truncTotalFamily_apply, MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]
  simp only [Nat.lt_succ_iff]

/-- Every component of `truncTotalFamily m f` has the same constant coefficient as `f`. -/
theorem constantCoeff_truncTotalFamily (m : ℕ) (f : σ → MvPowerSeries τ R) (i : σ) :
    constantCoeff (truncTotalFamily m f i) = constantCoeff (f i) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_truncTotalFamily]; simp

/-- Expansion of `truncTotalFamily m f` as the sum of homogeneous components of degrees `0..m`. -/
theorem truncTotalFamily_eq_sum_homogCompFamily (m : ℕ) (f : σ → MvPowerSeries τ R) :
    truncTotalFamily m f = ∑ d ∈ Finset.range (m + 1), homogCompFamily d f := by
  funext i; rw [truncTotalFamily_apply, Finset.sum_apply, truncTotal_eq_sum]; rfl

@[simp] theorem truncTotalFamily_zero_arg (m : ℕ) :
    truncTotalFamily m (0 : σ → MvPowerSeries τ R) = 0 := by funext i; simp

@[simp] theorem truncTotalFamily_add (m : ℕ) (f g : σ → MvPowerSeries τ R) :
    truncTotalFamily m (f + g) = truncTotalFamily m f + truncTotalFamily m g := by funext i; simp

@[simp] theorem truncTotalFamily_smul (m : ℕ) (r : R) (f : σ → MvPowerSeries τ R) :
    truncTotalFamily m (r • f) = r • truncTotalFamily m f := by
  funext i; rw [truncTotalFamily_apply, Pi.smul_apply, Pi.smul_apply, truncTotalFamily_apply,
    map_smul, MvPolynomial.coe_smul]

/-- Truncating to degree `n ≤ m` after truncating to degree `m` equals truncating to `n`. -/
theorem truncTotalFamily_truncTotalFamily_of_le {n m : ℕ} (hnm : n ≤ m)
    (f : σ → MvPowerSeries τ R) :
    truncTotalFamily n (truncTotalFamily m f) = truncTotalFamily n f := by
  funext i; ext d
  rw [coeff_truncTotalFamily, coeff_truncTotalFamily, coeff_truncTotalFamily]
  split_ifs <;> first | rfl | omega

/-- Truncating to degree `m ≥ n` after truncating to degree `n` equals truncating to `n`. -/
theorem truncTotalFamily_truncTotalFamily_of_ge {n m : ℕ} (hnm : n ≤ m)
    (f : σ → MvPowerSeries τ R) :
    truncTotalFamily m (truncTotalFamily n f) = truncTotalFamily n f := by
  funext i; ext d
  simp_rw [coeff_truncTotalFamily]
  split_ifs <;> first | rfl | omega

@[simp] theorem truncTotalFamily_idem (m : ℕ) (f : σ → MvPowerSeries τ R) :
    truncTotalFamily m (truncTotalFamily m f) = truncTotalFamily m f :=
  truncTotalFamily_truncTotalFamily_of_le le_rfl f

/-- Extracting a homogeneous component of degree `d ≤ m` from `truncTotalFamily m f` recovers
`homogCompFamily d f`. -/
theorem homogCompFamily_truncTotalFamily_of_le {d m : ℕ} (hdm : d ≤ m)
    (f : σ → MvPowerSeries τ R) :
    homogCompFamily d (truncTotalFamily m f) = homogCompFamily d f := by
  funext i; ext e; rw [coeff_homogCompFamily, coeff_truncTotalFamily, coeff_homogCompFamily]
  split_ifs with h1 h2 <;> first | rfl | omega

/-- Extracting a homogeneous component of degree `d > m` from `truncTotalFamily m f` gives `0`. -/
theorem homogCompFamily_truncTotalFamily_of_lt {m d : ℕ} (hmd : m < d)
    (f : σ → MvPowerSeries τ R) :
    homogCompFamily d (truncTotalFamily m f) = 0 := by
  funext i; ext e
  rw [coeff_homogCompFamily, coeff_truncTotalFamily, Pi.zero_apply, coeff_zero]
  split_ifs with h1 h2 <;> first | rfl | omega

/-- Degree-`0` truncation equals the constant-coefficient family. -/
theorem truncTotalFamily_zero_eq_constFamily (f : σ → MvPowerSeries τ R) :
    truncTotalFamily 0 f = constFamily f := by
  rw [truncTotalFamily_eq_sum_homogCompFamily, Finset.sum_range_one,
    homogCompFamily_zero_eq_constFamily]

/-- `truncTotalFamily 0 X = 0`. -/
@[simp] theorem truncTotalFamily_X_zero [Finite σ] :
    truncTotalFamily 0 (X : σ → MvPowerSeries σ R) = 0 := by
  rw [truncTotalFamily_zero_eq_constFamily]; funext i; simp

/-- For every `m > 0`, `truncTotalFamily m X = X`. -/
@[simp] theorem truncTotalFamily_X_of_pos [Finite σ] {m : ℕ} (hm : 0 < m) :
    truncTotalFamily m (X : σ → MvPowerSeries σ R) = X := by
  funext i; ext d; rw [coeff_truncTotalFamily]
  classical
  split_ifs with h1
  · rfl
  · by_cases h2 : d = Finsupp.single i 1
    · subst h2; simp at h1; omega
    · rw [coeff_X, ite_eq_right h2]

end TruncSemiring

section TruncRing

variable {σ τ R : Type*} [CommRing R] [Finite τ]

@[simp] theorem truncTotalFamily_neg (m : ℕ) (f : σ → MvPowerSeries τ R) :
    truncTotalFamily m (-f) = -truncTotalFamily m f := by
  funext i; ext d; simp

@[simp] theorem truncTotalFamily_sub (m : ℕ) (f g : σ → MvPowerSeries τ R) :
    truncTotalFamily m (f - g) = truncTotalFamily m f - truncTotalFamily m g := by
  funext i; ext d; simp

/-- For `1 ≤ m`, truncating at degree `m` preserves the origin Jacobian matrix. -/
theorem originJacobian_truncTotalFamily {m : ℕ} (hm : 1 ≤ m) (f : σ → MvPowerSeries τ R) :
    originJacobian (truncTotalFamily m f) = originJacobian f := by
  ext i j
  rw [originJacobian_eq_coeff_single, coeff_truncTotalFamily, originJacobian_eq_coeff_single]
  simp [hm]

/-- Truncating at degree `m ≥ 1` preserves `IsFormalCoordAuto`. -/
theorem truncTotalFamily_isFormalCoordAuto_iff [Finite σ] {m : ℕ} (hm : 1 ≤ m)
    (f : σ → MvPowerSeries σ R) :
    IsFormalCoordAuto (truncTotalFamily m f) ↔ IsFormalCoordAuto f := by
  classical
  cases nonempty_fintype σ
  simp_rw [isFormalCoordAuto_iff_isUnit_det, constantCoeff_truncTotalFamily,
    originJacobian_truncTotalFamily hm f]

end TruncRing

end FamilyAPI

section HomogHelpers

private lemma isHomogeneous_sum {σ R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MvPowerSeries σ R) (n : ℕ) (hf : ∀ i ∈ s, IsHomogeneous (f i) n) :
    IsHomogeneous (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; intro d hd; simp at hd
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact IsHomogeneous.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isHomogeneous_C_self {σ R : Type*} [Semiring R] (r : R) :
    IsHomogeneous (C r : MvPowerSeries σ R) 0 := by
  intro d hd; classical rw [coeff_C] at hd
  split_ifs at hd with h
  · simp [h]
  · exact absurd rfl hd

private lemma isHomogeneous_one_self {σ R : Type*} [Semiring R] :
    IsHomogeneous (1 : MvPowerSeries σ R) 0 := by
  rw [← map_one (C (R := R) (σ := σ))]; exact isHomogeneous_C_self 1

private lemma isHomogeneous_pow {σ R : Type*} [Semiring R] {f : MvPowerSeries σ R} {p : ℕ}
    (hf : IsHomogeneous f p) (k : ℕ) : IsHomogeneous (f ^ k) (p * k) := by
  induction k with
  | zero => rw [pow_zero, mul_zero]; exact isHomogeneous_one_self
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact IsHomogeneous.mul ih hf

private lemma isHomogeneous_finsuppProd_pow {σ τ R : Type*} [CommRing R]
    {g : τ → MvPowerSeries σ R} {q : ℕ} (hg : ∀ j, IsHomogeneous (g j) q) (d : τ →₀ ℕ) :
    IsHomogeneous (d.prod fun j k ↦ g j ^ k) (q * d.degree) := by
  classical
  induction d using Finsupp.induction with
  | zero => rw [Finsupp.prod_zero_index, map_zero, mul_zero]; exact isHomogeneous_one_self
  | single_add a b f _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j k ↦ g j ^ k) (pow_zero _), map_add,
      Finsupp.degree_single, Nat.mul_add]
    exact IsHomogeneous.mul (isHomogeneous_pow (hg a) b) ih

end HomogHelpers

section TruncCalculus

variable {σ τ υ R : Type*} [CommRing R]

/-- **Order characterization of total-degree truncation**: `φ_{\le m} = ψ_{\le m}` iff
every component `φ i - ψ i` has order at least `m + 1`. -/
theorem truncTotalFamily_eq_iff_le_order [Finite τ] (φ ψ : σ → MvPowerSeries τ R) (m : ℕ) :
    truncTotalFamily m φ = truncTotalFamily m ψ ↔
      ∀ i : σ, ((m + 1 : ℕ) : ℕ∞) ≤ (φ i - ψ i).order := by
  constructor
  · intro h i; refine nat_le_order fun d hd ↦ ?_
    have hcoeff := congrArg (fun f : σ → MvPowerSeries τ R ↦ coeff d (f i)) h
    have hle : d.degree ≤ m := Nat.lt_add_one_iff.mp hd
    simp only [coeff_truncTotalFamily, hle, ↓reduceIte] at hcoeff
    rw [map_sub, hcoeff, sub_self]
  · intro h; funext i; ext d; rw [coeff_truncTotalFamily, coeff_truncTotalFamily]
    split_ifs with hd
    · have hzero := coeff_of_lt_order
        (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_of_le hd)) (h i))
      rwa [map_sub, sub_eq_zero] at hzero
    · rfl

/-- Left additivity of formal composition when the right family is constant-free. -/
theorem add_substComp [Finite τ] (φ₁ φ₂ : σ → MvPowerSeries τ R)
    {ψ : τ → MvPowerSeries υ R} (hψ : ∀ j, constantCoeff (ψ j) = 0) :
    substComp (φ₁ + φ₂) ψ = substComp φ₁ ψ + substComp φ₂ ψ := by
  funext i; rw [substComp_apply, Pi.add_apply, Pi.add_apply, substComp_apply, substComp_apply]
  exact subst_add (hasSubst_of_constantCoeff_zero hψ) (φ₁ i) (φ₂ i)

/-- Right additivity of formal composition with a family homogeneous of degree `1` on the left. -/
theorem isHomogeneous_one_substComp_add [Finite τ] {φ : σ → MvPowerSeries τ R}
    (hφ : ∀ i, IsHomogeneous (φ i) 1) (ψ₁ ψ₂ : τ → MvPowerSeries υ R) :
    substComp φ (ψ₁ + ψ₂) = substComp φ ψ₁ + substComp φ ψ₂ := by
  classical cases nonempty_fintype τ
  have hφ_eq : φ = linearFamily (originJacobian φ) := funext fun i ↦ by
    rw [isHomogeneous_iff_eq_homogeneousComponent.mp (hφ i),
      homogeneousComponent_one_eq_linearFamily]
  funext i; rw [hφ_eq, Pi.add_apply, substComp_linearFamily_left, substComp_linearFamily_left,
    substComp_linearFamily_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.add_apply, mul_add]

/-- Right additivity of formal composition with `homogCompFamily 1 φ`. -/
theorem homogCompFamily_one_substComp_add [Finite τ] (φ : σ → MvPowerSeries τ R)
    (ψ₁ ψ₂ : τ → MvPowerSeries υ R) :
    substComp (homogCompFamily 1 φ) (ψ₁ + ψ₂) =
      substComp (homogCompFamily 1 φ) ψ₁ + substComp (homogCompFamily 1 φ) ψ₂ :=
  isHomogeneous_one_substComp_add (isHomogeneous_homogCompFamily 1 φ) ψ₁ ψ₂

/-- **Degree cutoff formula (homogeneous piece)**: for `φ : σ → MvPowerSeries τ R` and
constant-free `ψ : τ → MvPowerSeries υ R`,
`(φ_{[k]} ∘_subst ψ)_{\le j} = (φ_{[k]} ∘_subst ψ_{\le j + 1 - k})_{\le j}`. -/
theorem truncTotalFamily_homogCompFamily_substComp [Finite τ] [Finite υ]
    (φ : σ → MvPowerSeries τ R) {ψ : τ → MvPowerSeries υ R}
    (hψ : ∀ j, constantCoeff (ψ j) = 0) (k j : ℕ) :
    truncTotalFamily j (substComp (homogCompFamily k φ) ψ) =
      truncTotalFamily j (substComp (homogCompFamily k φ)
        (truncTotalFamily (j + 1 - k) ψ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · congr 1; funext i
    rw [substComp_apply, substComp_apply, homogCompFamily_apply, homogeneousComponent_zero,
      subst_C, subst_C]
  · set r : ℕ := j + 1 - k
    set ψ' : τ → MvPowerSeries υ R := truncTotalFamily r ψ
    have hψ' : ∀ s, constantCoeff (ψ' s) = 0 := fun s ↦ by
      rw [constantCoeff_truncTotalFamily, hψ s]
    have hdiff : ∀ s, ((r + 1 : ℕ) : ℕ∞) ≤ (ψ s - ψ' s).order :=
      (truncTotalFamily_eq_iff_le_order ψ ψ' r).mp (truncTotalFamily_idem r ψ).symm
    rw [truncTotalFamily_eq_iff_le_order]; intro i
    have hH : (k : ℕ∞) ≤ (homogCompFamily k φ i).order :=
      nat_le_order fun d hd ↦ by rw [coeff_homogCompFamily, ite_eq_right (ne_of_lt hd)]
    have hlip := le_order_subst_sub_subst hH (hasSubst_of_constantCoeff_zero hψ)
      (hasSubst_of_constantCoeff_zero hψ') hψ hψ' hdiff
    rw [substComp_apply, substComp_apply]
    exact le_trans (Nat.cast_le.mpr (by omega : j + 1 ≤ r + 1 + k - 1)) hlip

/-- **Homogeneous component cutoff formula**:
`(φ_{[k]} ∘_subst ψ)_{[j]} = (φ_{[k]} ∘_subst ψ_{\le j + 1 - k})_{[j]}`. -/
theorem homogCompFamily_homogCompFamily_substComp [Finite τ] [Finite υ]
    (φ : σ → MvPowerSeries τ R) {ψ : τ → MvPowerSeries υ R}
    (hψ : ∀ j, constantCoeff (ψ j) = 0) (k j : ℕ) :
    homogCompFamily j (substComp (homogCompFamily k φ) ψ) =
      homogCompFamily j (substComp (homogCompFamily k φ)
        (truncTotalFamily (j + 1 - k) ψ)) := by
  have h := congrArg (homogCompFamily j)
    (truncTotalFamily_homogCompFamily_substComp φ hψ k j)
  rwa [homogCompFamily_truncTotalFamily_of_le le_rfl,
    homogCompFamily_truncTotalFamily_of_le le_rfl] at h

private lemma truncTotalFamily_substComp_eq_sum_aux [Finite τ] [Finite υ]
    (φ : σ → MvPowerSeries τ R) {ψ : τ → MvPowerSeries υ R}
    (hψ : ∀ j, constantCoeff (ψ j) = 0) (m : ℕ) :
    truncTotalFamily m (substComp φ ψ) =
      ∑ k ∈ Finset.Icc 1 m,
        truncTotalFamily m (substComp (homogCompFamily k φ) (truncTotalFamily (m + 1 - k) ψ)) +
      fun i ↦ C (constantCoeff (φ i)) := by
  have hψs : HasSubst ψ := hasSubst_of_constantCoeff_zero hψ
  have hsplit : truncTotalFamily m (substComp φ ψ) =
      ∑ k ∈ Finset.range (m + 1), truncTotalFamily m (substComp (homogCompFamily k φ) ψ) := by
    funext i; ext d
    rw [truncTotalFamily_apply, substComp_apply, truncTotal_subst_eq_truncTotal_sum_subst hψs hψ,
      map_sum, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
    simp only [Finset.sum_apply, map_sum, truncTotalFamily_apply, substComp_apply,
      homogCompFamily_apply, MvPolynomial.coeff_coe]
  rw [hsplit, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), add_comm]
  congr 1
  · rw [zero_add, show Finset.Ico 1 (m + 1) = Finset.Icc 1 m from Finset.Ico_succ_right_eq_Icc 1 m]
    exact Finset.sum_congr rfl fun k _ ↦ truncTotalFamily_homogCompFamily_substComp φ hψ k m
  · funext i; ext d
    rw [truncTotalFamily_apply, substComp_apply, homogCompFamily_apply, homogeneousComponent_zero,
      subst_C, ← truncTotalFamily_apply, coeff_truncTotalFamily]
    split_ifs with hd
    · rfl
    · exact (coeff_C_of_ne_zero (fun h0 ↦ hd (by simp [h0])) _).symm

/-- **Degree cutoff formula (full series)**: for `φ : σ → MvPowerSeries τ R` and constant-free
`ψ : τ → MvPowerSeries τ R`, `(φ ∘_subst ψ)_{\le m}` decomposes as
`∑ k ∈ Icc 1 m, (φ_{[k]} ∘_subst ψ_{\le m + 1 - k})_{\le m} + constFamily φ`. -/
theorem truncTotalFamily_substComp_eq_sum [Finite τ]
    (φ : σ → MvPowerSeries τ R) {ψ : τ → MvPowerSeries τ R}
    (hψ : ∀ j, constantCoeff (ψ j) = 0) (m : ℕ) :
    truncTotalFamily m (substComp φ ψ) =
      ∑ k ∈ Finset.Icc 1 m,
        truncTotalFamily m (substComp (homogCompFamily k φ) (truncTotalFamily (m + 1 - k) ψ)) +
      constFamily φ :=
  truncTotalFamily_substComp_eq_sum_aux φ hψ m

/-- **Double-truncation formula**: for arbitrary `φ` and constant-free `ψ`,
`(φ ∘_subst ψ)_{\le m} = (φ_{\le m} ∘_subst ψ_{\le m})_{\le m}`. -/
theorem truncTotalFamily_substComp_eq_truncTotalFamily [Finite τ] [Finite υ]
    (φ : σ → MvPowerSeries τ R) {ψ : τ → MvPowerSeries υ R}
    (hψ : ∀ j, constantCoeff (ψ j) = 0) (m : ℕ) :
    truncTotalFamily m (substComp φ ψ) =
      truncTotalFamily m (substComp (truncTotalFamily m φ) (truncTotalFamily m ψ)) := by
  funext i
  rw [truncTotalFamily_apply, substComp_apply, truncTotal_subst (k := m + 1) hψ,
    truncTotalFamily_apply, substComp_apply]
  rfl

/-- **Degree cutoff formula for constant-free families**: when both `φ` and `ψ` are constant-free,
`(φ ∘_subst ψ)_{\le m} = ∑ k ∈ Icc 1 m, (φ_{[k]} ∘_subst ψ_{\le m + 1 - k})_{\le m}`. -/
theorem truncTotalFamily_substComp [Finite τ] [Finite υ]
    {φ : σ → MvPowerSeries τ R} {ψ : τ → MvPowerSeries υ R}
    (hφ : ∀ i, constantCoeff (φ i) = 0) (hψ : ∀ j, constantCoeff (ψ j) = 0) (m : ℕ) :
    truncTotalFamily m (substComp φ ψ) =
      ∑ k ∈ Finset.Icc 1 m,
        truncTotalFamily m (substComp (homogCompFamily k φ) (truncTotalFamily (m + 1 - k) ψ)) := by
  rw [truncTotalFamily_substComp_eq_sum_aux φ hψ m]
  have hconst : (fun i : σ ↦ (C (constantCoeff (φ i)) : MvPowerSeries υ R)) = 0 := by
    funext i; simp [hφ i]
  rw [hconst, add_zero]

private lemma isHomogeneous_substComp_of_isHomogeneous [Finite τ]
    {f : σ → MvPowerSeries τ R} {g : τ → MvPowerSeries υ R} {p q : ℕ}
    (hf : ∀ i, IsHomogeneous (f i) p) (hg : ∀ j, IsHomogeneous (g j) q) (i : σ) :
    IsHomogeneous (substComp f g i) (q * p) := by
  classical
  cases nonempty_fintype τ
  have hcoe : f i = (homogeneousComponentPolynomial p (f i) : MvPowerSeries τ R) := by
    rw [coe_homogeneousComponentPolynomial,
      ← isHomogeneous_iff_eq_homogeneousComponent.mp (hf i)]
  have hpoly : (homogeneousComponentPolynomial p (f i)).IsHomogeneous p :=
    isHomogeneous_homogeneousComponentPolynomial p (f i)
  have hC : ∀ c : R, IsHomogeneous (C c : MvPowerSeries υ R) 0 := fun c {e} he ↦ by
    by_cases he0 : e = 0
    · simp [he0]
    · simp [coeff_C_of_ne_zero he0] at he
  have hone : IsHomogeneous (1 : MvPowerSeries υ R) 0 := by rw [← map_one C]; exact hC 1
  have hpow : ∀ (j : τ) (k : ℕ), IsHomogeneous (g j ^ k) (q * k) := fun j k ↦ by
    induction k with
    | zero => rw [pow_zero, mul_zero]; exact hone
    | succ k ih =>
      rw [pow_succ, mul_add, mul_one]
      exact ih.mul (hg j)
  rw [substComp_apply, hcoe, subst_coe, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq (algebraMap R (MvPowerSeries υ R)) g]
  intro e he
  rw [map_sum] at he
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hddeg : d.degree = p := by
    rw [Finsupp.degree_eq_weight_one]
    exact hpoly (MvPolynomial.mem_support_iff.mp hd)
  have hprod : IsHomogeneous (∏ j ∈ d.support, g j ^ d j) (q * d.degree) := by
    rw [Finsupp.degree_apply, Finset.mul_sum]
    induction d.support using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact hone
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact IsHomogeneous.mul (hpow j (d j)) ih
  have hterm : IsHomogeneous
      (algebraMap R (MvPowerSeries υ R) ((homogeneousComponentPolynomial p (f i)).coeff d) *
        ∏ j ∈ d.support, g j ^ d j) (q * p) := by
    change IsHomogeneous (C ((homogeneousComponentPolynomial p (f i)).coeff d) *
      ∏ j ∈ d.support, g j ^ d j) (q * p)
    rw [← zero_add (q * p), ← hddeg]
    exact IsHomogeneous.mul (hC _) hprod
  exact hterm hne

private lemma truncTotalFamily_of_isHomogeneous [Finite υ]
    {f : σ → MvPowerSeries υ R} {d m : ℕ} (hdm : d ≤ m)
    (hf : ∀ i, IsHomogeneous (f i) d) : truncTotalFamily m f = f := by
  funext i; ext e; rw [coeff_truncTotalFamily]
  split_ifs with he
  · rfl
  · exact (IsHomogeneous.coeff_eq_zero (hf i) fun hdeg ↦ he (hdeg ▸ hdm)).symm

/-- Homogeneity of `substComp (homogCompFamily 1 φ) (homogCompFamily d ψ)` at degree `d`. -/
theorem isHomogeneous_homogCompFamily_one_substComp_homogCompFamily [Finite τ]
    (φ : σ → MvPowerSeries τ R) (ψ : τ → MvPowerSeries υ R) (d : ℕ) (i : σ) :
    IsHomogeneous (substComp (homogCompFamily 1 φ) (homogCompFamily d ψ) i) d := by
  have h : IsHomogeneous (substComp (homogCompFamily 1 φ) (homogCompFamily d ψ) i) (d * 1) :=
    isHomogeneous_substComp_of_isHomogeneous
      (isHomogeneous_homogCompFamily 1 φ) (isHomogeneous_homogCompFamily d ψ) i
  rwa [mul_one] at h

/-- Homogeneity of `substComp (homogCompFamily d φ) (homogCompFamily 1 ψ)` at degree `d`. -/
theorem isHomogeneous_homogCompFamily_substComp_homogCompFamily_one [Finite τ]
    (φ : σ → MvPowerSeries τ R) (ψ : τ → MvPowerSeries υ R) (d : ℕ) (i : σ) :
    IsHomogeneous (substComp (homogCompFamily d φ) (homogCompFamily 1 ψ) i) d := by
  have h : IsHomogeneous (substComp (homogCompFamily d φ) (homogCompFamily 1 ψ) i) (1 * d) :=
    isHomogeneous_substComp_of_isHomogeneous
      (isHomogeneous_homogCompFamily d φ) (isHomogeneous_homogCompFamily 1 ψ) i
  rwa [one_mul] at h

/-- **Cutoff composition expansion**: for `k ≥ 1` and constant-free families `φ, ψ`,
`(φ ∘_subst ψ)_{\le k + 1} = (φ_{\le k} ∘_subst ψ_{\le k})_{\le k + 1}`
`+ φ_{[1]} ∘_subst ψ_{[k + 1]} + φ_{[k + 1]} ∘_subst ψ_{[1]}`. -/
theorem truncTotalFamily_substComp_succ [Finite τ] [Finite υ]
    {φ : σ → MvPowerSeries τ R} {ψ : τ → MvPowerSeries υ R}
    (hφ : ∀ i, constantCoeff (φ i) = 0) (hψ : ∀ j, constantCoeff (ψ j) = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    truncTotalFamily (k + 1) (substComp φ ψ) =
      truncTotalFamily (k + 1) (substComp (truncTotalFamily k φ) (truncTotalFamily k ψ)) +
        substComp (homogCompFamily 1 φ) (homogCompFamily (k + 1) ψ) +
        substComp (homogCompFamily (k + 1) φ) (homogCompFamily 1 ψ) := by
  have hk0 : ∀ i, constantCoeff (truncTotalFamily k φ i) = 0 := fun i ↦ by
    rw [constantCoeff_truncTotalFamily, hφ i]
  have hψk0 : ∀ j, constantCoeff (truncTotalFamily k ψ j) = 0 := fun j ↦ by
    rw [constantCoeff_truncTotalFamily, hψ j]
  have hψ1 : truncTotalFamily 1 ψ = homogCompFamily 1 ψ := by
    rw [truncTotalFamily_eq_sum_homogCompFamily, Finset.sum_range_succ, Finset.sum_range_one,
      homogCompFamily_zero_eq_constFamily]
    have hconst : constFamily ψ = 0 := by funext j; simp [hψ j]
    rw [hconst, zero_add]
  have hψk1 : truncTotalFamily (k + 1) ψ = truncTotalFamily k ψ + homogCompFamily (k + 1) ψ := by
    rw [truncTotalFamily_eq_sum_homogCompFamily, truncTotalFamily_eq_sum_homogCompFamily,
      Finset.sum_range_succ]
  have h1 : truncTotalFamily (k + 1)
        (substComp (homogCompFamily 1 φ) (truncTotalFamily (k + 1 + 1 - 1) ψ)) =
      truncTotalFamily (k + 1) (substComp (homogCompFamily 1 φ) (truncTotalFamily k ψ)) +
        substComp (homogCompFamily 1 φ) (homogCompFamily (k + 1) ψ) := by
    rw [show k + 1 + 1 - 1 = k + 1 by omega, hψk1, homogCompFamily_one_substComp_add φ,
      truncTotalFamily_add, truncTotalFamily_of_isHomogeneous le_rfl
        (isHomogeneous_homogCompFamily_one_substComp_homogCompFamily φ ψ (k + 1))]
  have hk1 : truncTotalFamily (k + 1)
        (substComp (homogCompFamily (k + 1) φ) (truncTotalFamily (k + 1 + 1 - (k + 1)) ψ)) =
      substComp (homogCompFamily (k + 1) φ) (homogCompFamily 1 ψ) := by
    rw [show k + 1 + 1 - (k + 1) = 1 by omega, hψ1, truncTotalFamily_of_isHomogeneous le_rfl
      (isHomogeneous_homogCompFamily_substComp_homogCompFamily_one φ ψ (k + 1))]
  have hzero : truncTotalFamily (k + 1) (substComp (0 : σ → MvPowerSeries τ R)
      (truncTotalFamily (k + 1 + 1 - (k + 1)) (truncTotalFamily k ψ))) = 0 := by
    have h0 : substComp (0 : σ → MvPowerSeries τ R)
        (truncTotalFamily (k + 1 + 1 - (k + 1)) (truncTotalFamily k ψ)) = 0 := by
      funext i; rw [substComp_apply]
      change subst _ 0 = 0
      rw [← map_zero (C (R := R) (σ := τ)), subst_C, map_zero]
    rw [h0, truncTotalFamily_zero_arg]
  have hsum_eq : ∑ j ∈ Finset.Ico 2 (k + 1),
      truncTotalFamily (k + 1)
        (substComp (homogCompFamily j φ) (truncTotalFamily (k + 1 + 1 - j) ψ)) =
      ∑ j ∈ Finset.Ico 2 (k + 1),
      truncTotalFamily (k + 1)
        (substComp (homogCompFamily j (truncTotalFamily k φ))
          (truncTotalFamily (k + 1 + 1 - j) (truncTotalFamily k ψ))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [homogCompFamily_truncTotalFamily_of_le (by omega),
      truncTotalFamily_truncTotalFamily_of_le (by omega)]
  rw [truncTotalFamily_substComp hφ hψ (k + 1), truncTotalFamily_substComp hk0 hψk0 (k + 1),
    ← Order.succ_eq_add_one (k + 1), ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1 + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1 + 1),
    Finset.sum_Ico_succ_top (by omega : 1 + 1 ≤ k + 1),
    Finset.sum_Ico_succ_top (by omega : 1 + 1 ≤ k + 1),
    h1, hk1, homogCompFamily_truncTotalFamily_of_le (by omega : 1 ≤ k),
    show k + 1 + 1 - 1 = k + 1 by omega,
    truncTotalFamily_truncTotalFamily_of_ge (by omega : k ≤ k + 1),
    homogCompFamily_truncTotalFamily_of_lt (by omega : k < k + 1), hzero, add_zero, hsum_eq]
  abel

/-- Homogeneous degree-`(k + 1)` component of `substComp φ ψ` for `k ≥ 1` and constant-free
`φ, ψ`. -/
theorem homogCompFamily_succ_substComp [Finite τ] [Finite υ]
    {φ : σ → MvPowerSeries τ R} {ψ : τ → MvPowerSeries υ R}
    (hφ : ∀ i, constantCoeff (φ i) = 0) (hψ : ∀ j, constantCoeff (ψ j) = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    homogCompFamily (k + 1) (substComp φ ψ) =
      homogCompFamily (k + 1) (substComp (truncTotalFamily k φ) (truncTotalFamily k ψ)) +
        substComp (homogCompFamily 1 φ) (homogCompFamily (k + 1) ψ) +
        substComp (homogCompFamily (k + 1) φ) (homogCompFamily 1 ψ) := by
  have h := congrArg (homogCompFamily (k + 1)) (truncTotalFamily_substComp_succ hφ hψ hk)
  rw [homogCompFamily_truncTotalFamily_of_le le_rfl, homogCompFamily_add, homogCompFamily_add,
    homogCompFamily_truncTotalFamily_of_le le_rfl] at h
  have hA : homogCompFamily (k + 1) (substComp (homogCompFamily 1 φ) (homogCompFamily (k + 1) ψ)) =
      substComp (homogCompFamily 1 φ) (homogCompFamily (k + 1) ψ) := by
    funext i; exact (isHomogeneous_iff_eq_homogeneousComponent.mp
      (isHomogeneous_homogCompFamily_one_substComp_homogCompFamily φ ψ (k + 1) i)).symm
  have hB : homogCompFamily (k + 1) (substComp (homogCompFamily (k + 1) φ) (homogCompFamily 1 ψ)) =
      substComp (homogCompFamily (k + 1) φ) (homogCompFamily 1 ψ) := by
    funext i; exact (isHomogeneous_iff_eq_homogeneousComponent.mp
      (isHomogeneous_homogCompFamily_substComp_homogCompFamily_one φ ψ (k + 1) i)).symm
  rwa [hA, hB] at h

/-- **Inverse truncation uniqueness**: if `φ, ψ` are formal coordinate automorphisms and
`(φ ∘_subst ψ)_{\le k} = X_{\le k}`, then `ψ_{\le k} = (formalCoordInv φ)_{\le k}`. -/
theorem truncTotalFamily_eq_truncTotalFamily_formalCoordInv [Fintype σ] [DecidableEq σ]
    {φ ψ : σ → MvPowerSeries σ R} (hφ : IsFormalCoordAuto φ) (hψ : IsFormalCoordAuto ψ)
    (k : ℕ) (h : truncTotalFamily k (substComp φ ψ) = truncTotalFamily k X) :
    truncTotalFamily k ψ = truncTotalFamily k (formalCoordInv φ) := by
  have hφ₀ := cc_of_auto hφ; have hψ₀ := cc_of_auto hψ; have hdet := det_of_auto hφ
  have hcomp₀ : ∀ i, constantCoeff (substComp φ ψ i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp φ hψ₀, hφ₀]
  have hleft : substComp (formalCoordInv φ) (substComp φ ψ) = ψ := by
    rw [← substComp_assoc _ hφ₀ hψ₀, substComp_formalCoordInv_left hφ₀ hdet, X_substComp hψ₀]
  calc truncTotalFamily k ψ
      = truncTotalFamily k (substComp (formalCoordInv φ) (substComp φ ψ)) := by rw [hleft]
    _ = truncTotalFamily k (substComp (truncTotalFamily k (formalCoordInv φ))
          (truncTotalFamily k (substComp φ ψ))) :=
        truncTotalFamily_substComp_eq_truncTotalFamily _ hcomp₀ k
    _ = truncTotalFamily k (substComp (truncTotalFamily k (formalCoordInv φ))
          (truncTotalFamily k X)) := by rw [h]
    _ = truncTotalFamily k (substComp (formalCoordInv φ) X) :=
        (truncTotalFamily_substComp_eq_truncTotalFamily _ constantCoeff_X k).symm
    _ = truncTotalFamily k (formalCoordInv φ) := by rw [substComp_X_right]

/-- **Truncated inverse symmetry**: if `φ, ψ` are formal coordinate automorphisms and
`(φ ∘_subst ψ)_{\le k} = X_{\le k}`, then `(ψ ∘_subst φ)_{\le k} = X_{\le k}`. -/
theorem truncTotalFamily_substComp_symm [Finite σ]
    {φ ψ : σ → MvPowerSeries σ R} (hφ : IsFormalCoordAuto φ) (hψ : IsFormalCoordAuto ψ)
    (k : ℕ) (h : truncTotalFamily k (substComp φ ψ) = truncTotalFamily k X) :
    truncTotalFamily k (substComp ψ φ) = truncTotalFamily k X := by
  classical
  cases nonempty_fintype σ
  have hφ₀ := cc_of_auto hφ; have hdet := det_of_auto hφ
  have htrunc := truncTotalFamily_eq_truncTotalFamily_formalCoordInv hφ hψ k h
  calc truncTotalFamily k (substComp ψ φ)
      = truncTotalFamily k (substComp (truncTotalFamily k ψ) (truncTotalFamily k φ)) :=
        truncTotalFamily_substComp_eq_truncTotalFamily _ hφ₀ k
    _ = truncTotalFamily k (substComp (truncTotalFamily k (formalCoordInv φ))
          (truncTotalFamily k φ)) := by rw [htrunc]
    _ = truncTotalFamily k (substComp (formalCoordInv φ) φ) :=
        (truncTotalFamily_substComp_eq_truncTotalFamily _ hφ₀ k).symm
    _ = truncTotalFamily k X := by rw [substComp_formalCoordInv_left hφ₀ hdet]

/-- **First-mismatch commutativity**: if `φ, ψ` are formal coordinate automorphisms satisfying
`(φ ∘_subst ψ)_{\le k} = X_{\le k}` for `k ≥ 1` and `φ_{[1]} = ψ_{[1]} = X`, then
`(φ ∘_subst ψ)_{[k + 1]} = (ψ ∘_subst φ)_{[k + 1]}`. -/
theorem homogCompFamily_succ_substComp_comm [Finite σ]
    {φ ψ : σ → MvPowerSeries σ R} (hφ : IsFormalCoordAuto φ) (hψ : IsFormalCoordAuto ψ)
    {k : ℕ} (hk : 1 ≤ k)
    (h : truncTotalFamily k (substComp φ ψ) = truncTotalFamily k X)
    (hφ₁ : homogCompFamily 1 φ = X) (hψ₁ : homogCompFamily 1 ψ = X) :
    homogCompFamily (k + 1) (substComp φ ψ) = homogCompFamily (k + 1) (substComp ψ φ) := by
  classical
  cases nonempty_fintype σ
  have hφ₀ := cc_of_auto hφ; have hψ₀ := cc_of_auto hψ; have hdet := det_of_auto hφ
  set ξ : σ → MvPowerSeries σ R := formalCoordInv φ
  have hξ₀ : ∀ i, constantCoeff (ξ i) = 0 := constantCoeff_formalCoordInv hφ₀ hdet
  have htrunc : truncTotalFamily k ψ = truncTotalFamily k ξ :=
    truncTotalFamily_eq_truncTotalFamily_formalCoordInv hφ hψ k h
  have hξ₁ : homogCompFamily 1 ξ = X := by
    rw [← homogCompFamily_truncTotalFamily_of_le hk ξ, ← htrunc,
      homogCompFamily_truncTotalFamily_of_le hk ψ, hψ₁]
  have hXsucc : homogCompFamily (k + 1) (X : σ → MvPowerSeries σ R) = 0 :=
    homogCompFamily_X_of_ne (by omega)
  have hexp (f g : σ → MvPowerSeries σ R) (hf₀ : ∀ i, constantCoeff (f i) = 0)
      (hg₀ : ∀ i, constantCoeff (g i) = 0) (hf₁ : homogCompFamily 1 f = X)
      (hg₁ : homogCompFamily 1 g = X) :
      homogCompFamily (k + 1) (substComp f g) =
        homogCompFamily (k + 1) (substComp (truncTotalFamily k f) (truncTotalFamily k g)) +
          homogCompFamily (k + 1) g + homogCompFamily (k + 1) f := by
    rw [homogCompFamily_succ_substComp hf₀ hg₀ hk, hf₁, hg₁,
      X_substComp (constantCoeff_homogCompFamily (by omega) g), substComp_X_right]
  have h1 := hexp φ ψ hφ₀ hψ₀ hφ₁ hψ₁
  have h2 := hexp ψ φ hψ₀ hφ₀ hψ₁ hφ₁
  have h3 := hexp φ ξ hφ₀ hξ₀ hφ₁ hξ₁
  have h4 := hexp ξ φ hξ₀ hφ₀ hξ₁ hφ₁
  rw [substComp_formalCoordInv_right hφ₀ hdet, hXsucc] at h3
  rw [substComp_formalCoordInv_left hφ₀ hdet, hXsucc] at h4
  have hcross : homogCompFamily (k + 1)
        (substComp (truncTotalFamily k φ) (truncTotalFamily k ψ)) =
      homogCompFamily (k + 1) (substComp (truncTotalFamily k ψ) (truncTotalFamily k φ)) := by
    rw [htrunc]
    have hL : homogCompFamily (k + 1) (substComp (truncTotalFamily k φ) (truncTotalFamily k ξ)) =
        -(homogCompFamily (k + 1) ξ + homogCompFamily (k + 1) φ) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc, ← h3])
    have hR : homogCompFamily (k + 1) (substComp (truncTotalFamily k ξ) (truncTotalFamily k φ)) =
        -(homogCompFamily (k + 1) φ + homogCompFamily (k + 1) ξ) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc, ← h4])
    rw [hL, hR, add_comm (homogCompFamily (k + 1) ξ)]
  rw [h1, h2, hcross, add_assoc, add_assoc, add_comm (homogCompFamily (k + 1) ψ)]

namespace CoordAuto

/-- Bundled `CoordAuto` form of inverse truncation uniqueness: if `(φ * ψ)_{\le k} = 1_{\le k}`,
then `ψ_{\le k} = (φ⁻¹)_{\le k}`. -/
theorem truncTotalFamily_eq_inv [Finite σ] {φ ψ : CoordAuto σ R} (k : ℕ)
    (h : truncTotalFamily k ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      truncTotalFamily k ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R)) :
    truncTotalFamily k (ψ : σ → MvPowerSeries σ R) =
      truncTotalFamily k ((φ⁻¹ : CoordAuto σ R) : σ → MvPowerSeries σ R) := by
  classical
  cases nonempty_fintype σ
  rw [coe_mul, coe_one] at h; rw [coe_inv]
  exact truncTotalFamily_eq_truncTotalFamily_formalCoordInv
    φ.isFormalCoordAuto ψ.isFormalCoordAuto k h

/-- Bundled `CoordAuto` form of truncated inverse symmetry: if `(φ * ψ)_{\le k} = 1_{\le k}`,
then `(ψ * φ)_{\le k} = 1_{\le k}`. -/
theorem truncTotalFamily_mul_symm [Finite σ] {φ ψ : CoordAuto σ R} (k : ℕ)
    (h : truncTotalFamily k ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      truncTotalFamily k ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R)) :
    truncTotalFamily k ((ψ * φ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      truncTotalFamily k ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R) := by
  rw [coe_mul, coe_one] at h ⊢
  exact truncTotalFamily_substComp_symm φ.isFormalCoordAuto ψ.isFormalCoordAuto k h

/-- Bundled `CoordAuto` form of first-mismatch commutativity: if `(φ * ψ)_{\le k} = 1_{\le k}`
for `k ≥ 1` and `φ_{[1]} = ψ_{[1]} = X`, then `(φ * ψ)_{[k + 1]} = (ψ * φ)_{[k + 1]}`. -/
theorem homogCompFamily_succ_mul_comm [Finite σ] {φ ψ : CoordAuto σ R} {k : ℕ} (hk : 1 ≤ k)
    (h : truncTotalFamily k ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      truncTotalFamily k ((1 : CoordAuto σ R) : σ → MvPowerSeries σ R))
    (hφ₁ : homogCompFamily 1 (φ : σ → MvPowerSeries σ R) = X)
    (hψ₁ : homogCompFamily 1 (ψ : σ → MvPowerSeries σ R) = X) :
    homogCompFamily (k + 1) ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      homogCompFamily (k + 1) ((ψ * φ : CoordAuto σ R) : σ → MvPowerSeries σ R) := by
  rw [coe_mul, coe_one] at h; rw [coe_mul, coe_mul]
  exact homogCompFamily_succ_substComp_comm φ.isFormalCoordAuto ψ.isFormalCoordAuto hk h hφ₁ hψ₁

end CoordAuto

end TruncCalculus

/-! ### Sharpness counterexamples for the cutoff expansion -/

section CutoffSharpness

/-- **Sharpness at `k = 0`**: over any nontrivial commutative ring `R` and any nonempty finite
index type `σ` (including characteristic `2`), the cutoff expansion identity fails at `k = 0` for
`φ = ψ = X`, because the right-hand side double-counts `X` into `X + X ≠ X`. -/
theorem cutoff_sharpness_zero {σ R : Type*} [CommRing R] [Nontrivial R] [Finite σ]
    [Nonempty σ] :
    truncTotalFamily (0 + 1) (substComp (X : σ → MvPowerSeries σ R) X) ≠
      truncTotalFamily (0 + 1) (substComp (truncTotalFamily 0 (X : σ → MvPowerSeries σ R))
        (truncTotalFamily 0 X)) +
      substComp (homogCompFamily 1 X) (homogCompFamily (0 + 1) X) +
      substComp (homogCompFamily (0 + 1) X) (homogCompFamily 1 X) := by
  intro heq
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have hlhs : truncTotalFamily (0 + 1) (substComp (X : σ → MvPowerSeries σ R) X) = X := by
    rw [substComp_X_right, truncTotalFamily_X_of_pos Nat.one_pos]
  have hrhs0 : truncTotalFamily (0 + 1) (substComp (truncTotalFamily 0 (X : σ → MvPowerSeries σ R))
      (truncTotalFamily 0 X)) = 0 := by
    rw [truncTotalFamily_X_zero]
    have h0 : substComp (0 : σ → MvPowerSeries σ R) (0 : σ → MvPowerSeries σ R) = 0 := by
      funext i; rw [substComp_apply, Pi.zero_apply, ← map_zero (C (R := R) (σ := σ)),
        subst_C, map_zero]
    rw [h0, truncTotalFamily_zero_arg]
  have hrhs1 : substComp (homogCompFamily 1 (X : σ → MvPowerSeries σ R))
      (homogCompFamily (0 + 1) X) = X := by
    rw [zero_add, homogCompFamily_one_X, substComp_X_right]
  rw [hlhs, hrhs0, hrhs1, zero_add] at heq
  have hcoeff := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff (Finsupp.single i₀ 1) (f i₀)) heq
  rw [Pi.add_apply, map_add, coeff_index_single_self_X] at hcoeff
  exact one_ne_zero (add_eq_left.mp hcoeff.symm)

/-- **Sharpness of constant-freeness**: over `DualNumber ℤ` in one variable `Unit`, taking
`φ = X^2` and the non-constant-free nilpotent family `ϕ = DualNumber.eps + X` at `k = 1`, the
left-hand side `(φ ∘_subst ϕ)_{\le 2} = 2 ε X + X^2` strictly differs from
`(φ_{\le 1} ∘_subst ϕ_{\le 1})_{\le 2} + φ_{[1]} ∘_subst ϕ_{[2]} + φ_{[2]} ∘_subst ϕ_{[1]}`. -/
theorem cutoff_sharpness_nonconstant :
    let φ : Unit → MvPowerSeries Unit (DualNumber ℤ) := fun _ ↦ X () ^ 2
    let ϕ : Unit → MvPowerSeries Unit (DualNumber ℤ) := fun _ ↦ C DualNumber.eps + X ()
    truncTotalFamily (1 + 1) (substComp φ ϕ) ≠
      truncTotalFamily (1 + 1) (substComp (truncTotalFamily 1 φ) (truncTotalFamily 1 ϕ)) +
        substComp (homogCompFamily 1 φ) (homogCompFamily (1 + 1) ϕ) +
        substComp (homogCompFamily (1 + 1) φ) (homogCompFamily 1 ϕ) := by
  intro φ ϕ heq
  have hϕs : HasSubst ϕ := hasSubst_of_constantCoeff_nilpotent fun _ ↦
    ⟨2, by simp [ϕ, DualNumber.eps_pow_two]⟩
  have hcomp : substComp φ ϕ () = 2 * (C DualNumber.eps * X ()) + X () ^ 2 := by
    rw [substComp_apply]; change subst ϕ (X () ^ 2) = _
    rw [← substAlgHom_apply hϕs, map_pow, substAlgHom_apply hϕs, subst_X hϕs]
    change (C DualNumber.eps + X ()) ^ 2 = _
    rw [add_sq, ← map_pow, DualNumber.eps_pow_two, map_zero, zero_add, two_mul, add_mul,
      two_mul (C DualNumber.eps * X ())]
  have hX2_1 : coeff (Finsupp.single () 1) (X () ^ 2 : MvPowerSeries Unit (DualNumber ℤ)) = 0 := by
    rw [X_pow_eq, coeff_monomial, ite_eq_right]
    intro h; have hval := congrArg (fun d : Unit →₀ ℕ ↦ d ()) h; simp at hval
  have hlhs_deg : coeff (Finsupp.single () 1) (truncTotalFamily (1 + 1) (substComp φ ϕ) ()) =
      2 * DualNumber.eps := by
    rw [coeff_truncTotalFamily]
    split_ifs with hdeg
    · rw [hcomp, map_add, two_mul (C DualNumber.eps * X ()), map_add, coeff_C_mul,
        coeff_index_single_self_X, mul_one, hX2_1, add_zero, ← two_mul]
    · simp at hdeg
  have hrhs1_zero : truncTotalFamily 1 φ = 0 := by
    funext _; apply MvPowerSeries.ext; intro d
    rw [coeff_truncTotalFamily, Pi.zero_apply, coeff_zero]
    split_ifs with hd
    · dsimp [φ]; rw [X_pow_eq, coeff_monomial, ite_eq_right]; rintro rfl; simp at hd
    · rfl
  have hrhs_mid_zero : homogCompFamily 1 φ = 0 := by
    funext _; apply MvPowerSeries.ext; intro d
    rw [coeff_homogCompFamily, Pi.zero_apply, coeff_zero]
    split_ifs with hd
    · dsimp [φ]; rw [X_pow_eq, coeff_monomial, ite_eq_right]; rintro rfl; simp at hd
    · rfl
  have hrhs_last_1 : homogCompFamily 1 ϕ = X := by
    funext _; apply MvPowerSeries.ext; intro d; rw [coeff_homogCompFamily]; dsimp [ϕ]; rw [map_add]
    split_ifs with hd
    · rw [coeff_C_of_ne_zero (fun h0 ↦ by simp [h0] at hd), zero_add]
    · rw [coeff_X, ite_eq_right]; rintro rfl; simp at hd
  have hrhs_last_2 : homogCompFamily (1 + 1) φ = φ := by
    funext _; apply MvPowerSeries.ext; intro d; rw [coeff_homogCompFamily]; dsimp [φ]
    split_ifs with hd
    · rfl
    · by_cases h2 : d = Finsupp.single () 2
      · subst h2; simp at hd
      · rw [X_pow_eq, coeff_monomial, ite_eq_right h2]
  have hzero_subst : ∀ g : Unit → MvPowerSeries Unit (DualNumber ℤ),
      substComp (0 : Unit → MvPowerSeries Unit (DualNumber ℤ)) g = 0 := fun g ↦ by
    funext _; rw [substComp_apply, Pi.zero_apply, ← map_zero (C (R := DualNumber ℤ) (σ := Unit)),
      subst_C, map_zero]
  have hrhs_eq : (truncTotalFamily (1 + 1)
        (substComp (truncTotalFamily 1 φ) (truncTotalFamily 1 ϕ)) +
      substComp (homogCompFamily 1 φ) (homogCompFamily (1 + 1) ϕ) +
      substComp (homogCompFamily (1 + 1) φ) (homogCompFamily 1 ϕ)) () = X () ^ 2 := by
    rw [hrhs1_zero, hrhs_mid_zero, hzero_subst, hzero_subst, truncTotalFamily_zero_arg,
      Pi.add_apply, Pi.add_apply, Pi.zero_apply, zero_add, zero_add, hrhs_last_2, hrhs_last_1,
      substComp_X_right]
  have hcoeff := congrArg (fun f : Unit → MvPowerSeries Unit (DualNumber ℤ) ↦
    coeff (Finsupp.single () 1) (f ())) heq
  rw [hlhs_deg, hrhs_eq, hX2_1] at hcoeff
  have hsnd : (2 : ℤ) = 0 := congrArg TrivSqZeroExt.snd hcoeff
  exact absurd hsnd (by decide)

end CutoffSharpness

end MvPowerSeries
