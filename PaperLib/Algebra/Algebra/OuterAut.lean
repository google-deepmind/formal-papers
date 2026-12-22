module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.Algebra.OuterAut
public import TauCeti.Algebra.Algebra.Subalgebra.Equalizer
public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.Algebra.Subalgebra.Center.DividedCommutator

import Mathlib.Data.Matrix.Basis

/-!
# Adjoint Conjugation, Outer Algebra Automorphisms, Center Actions, and Intertwining Subalgebras

This module develops the group-theoretic and subalgebra calculus of unit conjugation, inner and
outer algebra automorphisms, induced outer actions on the center, and intertwining subalgebras over
an arbitrary commutative semiring `R`, building directly on `TauCeti.Algebra.Algebra.OuterAut`,
`TauCeti.Algebra.Algebra.Subalgebra.Equalizer`, and `TauCeti.Algebra.Subalgebra.Center`:

1. **Adjoint conjugation homomorphism (`Algebra.conjAlgAut`)**: packages unit conjugation
   `u ↦ (x ↦ u * x * u⁻¹)` as a group homomorphism `Aˣ →* (A ≃ₐ[R] A)` whose range is
   `TauCeti.innerAlgAut R A`, together with inverse/symmetry formulas and automorphism-conjugation
   naturality `ψ * conjAlgAut R A u * ψ⁻¹ = conjAlgAut R A (Units.map ψ.toMonoidHom u)`.
2. **Canonical outer projection (`TauCeti.outerAlgAutMk`)**: packages the quotient homomorphism
   `(A ≃ₐ[R] A) →* TauCeti.OuterAlgAut R A`, its kernel `TauCeti.innerAlgAut R A`, surjectivity,
   and explicit coset-equality criteria via unit conjugation and intertwining equations.
3. **Exactness at central units and inner quotient (`Algebra.centerUnitsMulEquivKerConjAlgAut`,
   `Algebra.quotientKerConjAlgAutMulEquiv`, `TauCeti.outerAlgAutMulEquivOfComm`)**: identifies
   `(Algebra.conjAlgAut R A).ker` with central units `(Subalgebra.center R A)ˣ`, identifies
   `Aˣ ⧸ (Algebra.conjAlgAut R A).ker` with `TauCeti.innerAlgAut R A`, and proves that for
   commutative `R`-algebras `TauCeti.innerAlgAut R A = ⊥` and
   `TauCeti.OuterAlgAut R A ≃* (A ≃ₐ[R] A)`.
4. **Canonical action on the center (`TauCeti.centerCongrMonoidHom`,
   `TauCeti.outerAlgAutToCenterAut`)**: packages `Subalgebra.centerCongr` on automorphisms as a
   group homomorphism, shows inner automorphisms act trivially on `Subalgebra.center R A`, and
   descends uniquely to
   `TauCeti.OuterAlgAut R A →* (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R A)`.
5. **Intertwining subalgebra calculus and nontrivial witnesses (`TauCeti.intertwiningSubalgebra`)**:
   identifies specializations at `0` (`⊤`) and `AlgHom.id` (`Subalgebra.centralizer`) alongside
   upstream `AlgHom.intertwiningSubalgebra_one`, multiplicative composition and unit inversion laws,
   generator tests via `Algebra.adjoin`, inner-equivalence criteria, and concrete witnesses on
   `Matrix (Fin 2) (Fin 2) ℚ` and `ℚ × ℚ` (via `AlgEquiv.prodComm`).

## Main declarations

- `Algebra.conjAlgAut`, `Algebra.conjAlgAut_def`, `Algebra.conjAlgAut_apply`,
  `Algebra.conjAlgAut_symm_apply`, `Algebra.conjAlgAut_inv`, `Algebra.conjAlgAut_symm`,
  `Algebra.range_conjAlgAut`, `Algebra.conj_conjAlgAut`: unit conjugation homomorphism and its
  naturality.
- `TauCeti.outerAlgAutMk`, `TauCeti.outerAlgAutMk_def`, `TauCeti.outerAlgAutMk_apply`,
  `TauCeti.outerAlgAutMk_conjAlgAut`, `TauCeti.ker_outerAlgAutMk`,
  `TauCeti.outerAlgAutMk_surjective`: canonical quotient homomorphism onto `TauCeti.OuterAlgAut`.
- `Algebra.mem_ker_conjAlgAut_iff`, `Algebra.conjAlgAut_eq_one_iff`,
  `Subalgebra.inv_mem_center_of_mem_center`, `Algebra.centerUnitsMulEquivKerConjAlgAut`,
  `Algebra.quotientKerConjAlgAutMulEquiv`: exactness at central units and first isomorphism for
  inner automorphisms.
- `TauCeti.outerAlgAutMk_eq_iff`, `TauCeti.outerAlgAutMk_eq_iff_mul_eq`,
  `TauCeti.innerAlgAut_eq_bot_of_comm`, `TauCeti.outerAlgAutMulEquivOfComm`: coset criteria and
  commutative collapse of inner automorphisms.
- `TauCeti.centerCongrMonoidHom`, `TauCeti.centerCongr_conjAlgAut`,
  `TauCeti.innerAlgAut_le_ker_centerCongrMonoidHom`, `TauCeti.outerAlgAutToCenterAut`,
  `TauCeti.outerAlgAutToCenterAut_unique`: descended outer automorphism action on the center.
- `TauCeti.intertwiningSubalgebra_zero`,
  `TauCeti.intertwiningSubalgebra_id`, `TauCeti.intertwiningSubalgebra_inf_le_mul`,
  `TauCeti.intertwiningSubalgebra_units_inv`, `TauCeti.adjoin_le_intertwiningSubalgebra_iff`,
  `TauCeti.intertwiningSubalgebra_eq_top_of_adjoin_eq_top`,
  `TauCeti.forall_intertwining_iff_of_adjoin_eq_top`,
  `TauCeti.intertwiningSubalgebra_eq_top_iff_eq_conjAlgAut_mul`: calculus of intertwining
  subalgebras.
- `AlgEquiv.prodComm`, `TauCeti.exists_mem_innerAlgAut_ne_one_matrix_rat`,
  `TauCeti.prodComm_notMem_innerAlgAut_rat`: coordinate-swap `AlgEquiv` and concrete nontrivial
  inner and outer automorphism witnesses over `ℚ`.
-/

public section

/-! ### 1. Adjoint conjugation homomorphism and central-unit exactness -/

namespace Subalgebra

section InvMemCenter

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- If the underlying element of a unit `u : Aˣ` belongs to the center `Subalgebra.center R A`,
then the underlying element of its inverse `u⁻¹` also belongs to `Subalgebra.center R A`. -/
theorem inv_mem_center_of_mem_center {u : Aˣ} (hu : (u : A) ∈ Subalgebra.center R A) :
    (↑u⁻¹ : A) ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff] at hu ⊢
  intro x
  calc
    x * (↑u⁻¹ : A) = (↑u⁻¹ : A) * ((u : A) * x) * (↑u⁻¹ : A) := by
      rw [← mul_assoc (↑u⁻¹ : A) (u : A) x, Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : A) * (x * (u : A)) * (↑u⁻¹ : A) := by rw [hu x]
    _ = (↑u⁻¹ : A) * x := by
      rw [mul_assoc (↑u⁻¹ : A) (x * (u : A)), mul_assoc x (u : A), Units.mul_inv, mul_one]

/-- The inverse `u⁻¹` of a unit `u : Aˣ` lies in the center `Subalgebra.center R A` if and only
if `u` lies in `Subalgebra.center R A`. -/
@[simp, grind =]
theorem units_inv_mem_center_iff {u : Aˣ} :
    (↑u⁻¹ : A) ∈ Subalgebra.center R A ↔ (u : A) ∈ Subalgebra.center R A :=
  ⟨fun h ↦ by simpa using inv_mem_center_of_mem_center h, inv_mem_center_of_mem_center⟩

end InvMemCenter

end Subalgebra

namespace Algebra

section ConjAlgAut

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The group homomorphism `Aˣ →* (A ≃ₐ[R] A)` sending each unit `u` of an `R`-algebra `A` to the
inner `R`-algebra automorphism `x ↦ u * x * u⁻¹`. -/
def conjAlgAut : Aˣ →* (A ≃ₐ[R] A) :=
  (MulSemiringAction.toAlgAut (ConjAct Aˣ) R A).comp ConjAct.toConjAct.toMonoidHom

/-- Explicit composition formula for `Algebra.conjAlgAut`. -/
theorem conjAlgAut_def :
    conjAlgAut R A =
      (MulSemiringAction.toAlgAut (ConjAct Aˣ) R A).comp ConjAct.toConjAct.toMonoidHom := by
  rfl

variable {R A}

/-- Evaluating `Algebra.conjAlgAut R A u` at `x : A` conjugates `x` by `u`. -/
@[simp, grind =]
theorem conjAlgAut_apply (u : Aˣ) (x : A) :
    conjAlgAut R A u x = (u : A) * x * (↑u⁻¹ : A) := by
  simp [conjAlgAut_def, ConjAct.units_smul_def]

/-- Adjoint conjugation respects group inversion: `conjAlgAut R A u⁻¹ = (conjAlgAut R A u)⁻¹`. -/
theorem conjAlgAut_inv (u : Aˣ) :
    conjAlgAut R A u⁻¹ = (conjAlgAut R A u)⁻¹ :=
  map_inv (conjAlgAut R A) u

/-- The inverse equivalence `(conjAlgAut R A u).symm` agrees with conjugation by `u⁻¹`. -/
theorem conjAlgAut_symm (u : Aˣ) :
    (conjAlgAut R A u).symm = conjAlgAut R A u⁻¹ :=
  (map_inv (conjAlgAut R A) u).symm

/-- Evaluating `(Algebra.conjAlgAut R A u).symm` at `x : A` conjugates `x` by `u⁻¹`. -/
@[simp, grind =]
theorem conjAlgAut_symm_apply (u : Aˣ) (x : A) :
    (conjAlgAut R A u).symm x = (↑u⁻¹ : A) * x * (u : A) := by
  rw [conjAlgAut_symm, conjAlgAut_apply, inv_inv]

variable (R A) in
/-- The range of `Algebra.conjAlgAut R A` is the inner automorphism subgroup
`TauCeti.innerAlgAut R A`. -/
@[simp, grind =]
theorem range_conjAlgAut :
    (conjAlgAut R A).range = TauCeti.innerAlgAut R A := by
  ext φ
  rw [MonoidHom.mem_range, TauCeti.mem_innerAlgAut_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, fun x ↦ by rw [← hu, conjAlgAut_apply]⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
  ext x
  exact (conjAlgAut_apply u x).trans (hu x).symm

/-- Naturality of unit conjugation under conjugation in `A ≃ₐ[R] A`: for every `R`-algebra
automorphism `ψ` and unit `u : Aˣ`, `ψ * conjAlgAut R A u * ψ⁻¹` equals conjugation by the mapped
unit `Units.map ψ.toMonoidHom u`. -/
theorem conj_conjAlgAut (ψ : A ≃ₐ[R] A) (u : Aˣ) :
    ψ * conjAlgAut R A u * ψ⁻¹ = conjAlgAut R A (Units.map ψ.toMonoidHom u) := by
  ext x
  simp only [AlgEquiv.mul_apply, AlgEquiv.coe_inv, conjAlgAut_apply, map_mul,
    AlgEquiv.apply_symm_apply, ← map_inv, Units.coe_map]
  rfl

/-- Conjugation `Algebra.conjAlgAut R A u` equals the identity automorphism `1` if and only if
`u` belongs to the center `Subalgebra.center R A`. -/
@[simp, grind =]
theorem conjAlgAut_eq_one_iff {u : Aˣ} :
    conjAlgAut R A u = 1 ↔ (u : A) ∈ Subalgebra.center R A := by
  rw [AlgEquiv.ext_iff, Subalgebra.mem_center_iff]
  refine forall_congr' fun x ↦ ?_
  rw [conjAlgAut_apply, AlgEquiv.one_apply]
  constructor
  · intro h
    have hmul : (u : A) * x * (↑u⁻¹ : A) * (u : A) = x * (u : A) := congrArg (· * (u : A)) h
    rwa [mul_assoc ((u : A) * x), Units.inv_mul, mul_one, eq_comm] at hmul
  · intro h
    rw [← h, mul_assoc, Units.mul_inv, mul_one]

/-- A unit `u : Aˣ` lies in the kernel of `Algebra.conjAlgAut R A` if and only if its underlying
element belongs to the center `Subalgebra.center R A`. -/
@[simp high, grind =]
theorem mem_ker_conjAlgAut_iff {u : Aˣ} :
    u ∈ (conjAlgAut R A).ker ↔ (u : A) ∈ Subalgebra.center R A := by
  rw [MonoidHom.mem_ker, conjAlgAut_eq_one_iff]

variable (R A)

/-- The canonical multiplicative isomorphism `(Subalgebra.center R A)ˣ ≃* (conjAlgAut R A).ker`
induced by the inclusion `Subalgebra.center R A ↪ A`. -/
def centerUnitsMulEquivKerConjAlgAut :
    (Subalgebra.center R A)ˣ ≃* (conjAlgAut R A).ker where
  toFun z :=
    ⟨Units.map (Subalgebra.center R A).val.toMonoidHom z,
      mem_ker_conjAlgAut_iff.mpr (z : Subalgebra.center R A).property⟩
  invFun u :=
    ⟨⟨(u.val : A), mem_ker_conjAlgAut_iff.mp u.property⟩,
      ⟨(↑u.val⁻¹ : A),
        Subalgebra.inv_mem_center_of_mem_center (mem_ker_conjAlgAut_iff.mp u.property)⟩,
      Subtype.ext (Units.mul_inv u.val),
      Subtype.ext (Units.inv_mul u.val)⟩
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

variable {R A} in
/-- Explicit characterization of `Algebra.centerUnitsMulEquivKerConjAlgAut` on underlying units. -/
theorem centerUnitsMulEquivKerConjAlgAut_def (z : (Subalgebra.center R A)ˣ) :
    centerUnitsMulEquivKerConjAlgAut R A z =
      ⟨Units.map (Subalgebra.center R A).val.toMonoidHom z,
        mem_ker_conjAlgAut_iff.mpr (z : Subalgebra.center R A).property⟩ := by
  rfl

variable {R A} in
/-- The underlying unit in `Aˣ` of `Algebra.centerUnitsMulEquivKerConjAlgAut R A z` is the image
of `z` under `Units.map (Subalgebra.center R A).val.toMonoidHom`. -/
@[simp, grind =]
theorem centerUnitsMulEquivKerConjAlgAut_apply (z : (Subalgebra.center R A)ˣ) :
    (centerUnitsMulEquivKerConjAlgAut R A z : Aˣ) =
      Units.map (Subalgebra.center R A).val.toMonoidHom z := by
  rfl

variable {R A} in
/-- The underlying element in `A` of `(Algebra.centerUnitsMulEquivKerConjAlgAut R A).symm u`
agrees with the underlying element of `u`. -/
@[simp, grind =]
theorem centerUnitsMulEquivKerConjAlgAut_symm_apply (u : (conjAlgAut R A).ker) :
    (((centerUnitsMulEquivKerConjAlgAut R A).symm u : Subalgebra.center R A) : A) =
      ((u : Aˣ) : A) := by
  rfl

/-- The canonical group isomorphism `Aˣ ⧸ (conjAlgAut R A).ker ≃* TauCeti.innerAlgAut R A`
furnished by the first isomorphism theorem applied to `Algebra.conjAlgAut R A`. -/
noncomputable def quotientKerConjAlgAutMulEquiv :
    Aˣ ⧸ (conjAlgAut R A).ker ≃* TauCeti.innerAlgAut R A :=
  (QuotientGroup.quotientKerEquivRange (conjAlgAut R A)).trans
    (MulEquiv.subgroupCongr (range_conjAlgAut R A))

/-- Explicit definition of `Algebra.quotientKerConjAlgAutMulEquiv`. -/
theorem quotientKerConjAlgAutMulEquiv_def :
    quotientKerConjAlgAutMulEquiv R A =
      (QuotientGroup.quotientKerEquivRange (conjAlgAut R A)).trans
        (MulEquiv.subgroupCongr (range_conjAlgAut R A)) := by
  rfl

/-- Evaluating `Algebra.quotientKerConjAlgAutMulEquiv R A` on the quotient class of `u : Aˣ`
recovers `Algebra.conjAlgAut R A u`. -/
@[simp, grind =]
theorem quotientKerConjAlgAutMulEquiv_mk (u : Aˣ) :
    (quotientKerConjAlgAutMulEquiv R A (QuotientGroup.mk u) : A ≃ₐ[R] A) =
      conjAlgAut R A u := by
  rfl

end ConjAlgAut

end Algebra

/-! ### 2. Outer projection, coset criteria, commutative collapse, and center action -/

namespace TauCeti

section OuterAlgAutSemiring

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The canonical quotient group homomorphism `(A ≃ₐ[R] A) →* OuterAlgAut R A` modulo inner
automorphisms. -/
def outerAlgAutMk : (A ≃ₐ[R] A) →* OuterAlgAut R A :=
  QuotientGroup.mk' (innerAlgAut R A)

/-- Explicit definition of `TauCeti.outerAlgAutMk`. -/
theorem outerAlgAutMk_def :
    outerAlgAutMk R A = QuotientGroup.mk' (innerAlgAut R A) := by
  rfl

variable {R A} in
/-- `TauCeti.outerAlgAutMk R A` evaluates via `QuotientGroup.mk`. -/
theorem outerAlgAutMk_apply (φ : A ≃ₐ[R] A) :
    outerAlgAutMk R A φ = QuotientGroup.mk φ := by
  rfl

/-- The kernel of `TauCeti.outerAlgAutMk R A` is `TauCeti.innerAlgAut R A`. -/
@[simp, grind =]
theorem ker_outerAlgAutMk :
    (outerAlgAutMk R A).ker = innerAlgAut R A :=
  QuotientGroup.ker_mk' (innerAlgAut R A)

/-- The canonical projection `TauCeti.outerAlgAutMk R A` is surjective. -/
theorem outerAlgAutMk_surjective :
    Function.Surjective (outerAlgAutMk R A) :=
  QuotientGroup.mk'_surjective (innerAlgAut R A)

variable {R A}

/-- An `R`-algebra automorphism `φ` has trivial class under `TauCeti.outerAlgAutMk R A` if and
only if `φ` lies in `TauCeti.innerAlgAut R A`. -/
@[simp, grind =]
theorem outerAlgAutMk_eq_one_iff {φ : A ≃ₐ[R] A} :
    outerAlgAutMk R A φ = 1 ↔ φ ∈ innerAlgAut R A :=
  QuotientGroup.eq_one_iff φ

/-- Every inner conjugation automorphism maps to `1` in `TauCeti.OuterAlgAut R A`. -/
@[simp, grind =]
theorem outerAlgAutMk_conjAlgAut (u : Aˣ) :
    outerAlgAutMk R A (Algebra.conjAlgAut R A u) = 1 := by
  rw [outerAlgAutMk_eq_one_iff, ← Algebra.range_conjAlgAut]
  exact ⟨u, rfl⟩

/-- The quotient class in `TauCeti.OuterAlgAut R A` of `Algebra.conjAlgAut R A u` is `1`. -/
@[simp, grind =]
theorem mk_conjAlgAut_eq_one (u : Aˣ) :
    (QuotientGroup.mk (Algebra.conjAlgAut R A u) : OuterAlgAut R A) = 1 :=
  outerAlgAutMk_conjAlgAut u

/-- Two `R`-algebra automorphisms represent the same outer automorphism class if and only if they
are conjugate by a unit `u : Aˣ`. -/
theorem outerAlgAutMk_eq_iff {φ ψ : A ≃ₐ[R] A} :
    outerAlgAutMk R A φ = outerAlgAutMk R A ψ ↔
      ∃ u : Aˣ, ∀ x : A, φ x = (u : A) * ψ x * (↑u⁻¹ : A) := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, outerAlgAutMk_eq_one_iff, mem_innerAlgAut_iff]
  refine exists_congr fun u ↦ ⟨fun hu x ↦ ?_, fun hu y ↦ ?_⟩
  · simpa [AlgEquiv.mul_apply] using hu (ψ x)
  · simpa [AlgEquiv.mul_apply] using hu (ψ.symm y)

/-- Two `R`-algebra automorphisms represent the same outer automorphism class if and only if some
unit `u : Aˣ` intertwines them via `u * ψ x = φ x * u` for all `x : A`. -/
theorem outerAlgAutMk_eq_iff_mul_eq {φ ψ : A ≃ₐ[R] A} :
    outerAlgAutMk R A φ = outerAlgAutMk R A ψ ↔
      ∃ u : Aˣ, ∀ x : A, (u : A) * ψ x = φ x * (u : A) := by
  rw [outerAlgAutMk_eq_iff]
  refine exists_congr fun u ↦ forall_congr' fun x ↦ ?_
  constructor
  · intro h
    have hmul : φ x * (u : A) = (u : A) * ψ x * (↑u⁻¹ : A) * (u : A) := congrArg (· * (u : A)) h
    rwa [mul_assoc ((u : A) * ψ x), Units.inv_mul, mul_one, eq_comm] at hmul
  · intro h
    have hmul : (u : A) * ψ x * (↑u⁻¹ : A) = φ x * (u : A) * (↑u⁻¹ : A) :=
      congrArg (· * (↑u⁻¹ : A)) h
    rwa [mul_assoc (φ x), Units.mul_inv, mul_one, eq_comm] at hmul

variable (R A)

/-- Restriction of `R`-algebra automorphisms of `A` to the center `Subalgebra.center R A`,
packaged as a group homomorphism. -/
def centerCongrMonoidHom :
    (A ≃ₐ[R] A) →* (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R A) where
  toFun := Subalgebra.centerCongr
  map_one' := AlgEquiv.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ Subtype.ext rfl

/-- Explicit characterization of `TauCeti.centerCongrMonoidHom` on underlying maps. -/
theorem centerCongrMonoidHom_def :
    ⇑(centerCongrMonoidHom R A) = Subalgebra.centerCongr := by
  rfl

variable {R A} in
/-- Evaluating `TauCeti.centerCongrMonoidHom R A` on `φ` yields `Subalgebra.centerCongr φ`. -/
@[simp, grind =]
theorem centerCongrMonoidHom_apply (φ : A ≃ₐ[R] A) :
    centerCongrMonoidHom R A φ = Subalgebra.centerCongr φ := by
  rfl

variable {R A} in
/-- Every inner automorphism induced by `u : Aˣ` restricts to the identity on the center. -/
@[simp, grind =]
theorem centerCongr_conjAlgAut (u : Aˣ) :
    Subalgebra.centerCongr (Algebra.conjAlgAut R A u) = AlgEquiv.refl := by
  ext z
  change Algebra.conjAlgAut R A u z = z
  rw [Algebra.conjAlgAut_apply, Subalgebra.mem_center_iff.mp z.property (u : A), mul_assoc,
    Units.mul_inv, mul_one]

/-- Every inner `R`-algebra automorphism lies in the kernel of `TauCeti.centerCongrMonoidHom`. -/
theorem innerAlgAut_le_ker_centerCongrMonoidHom :
    innerAlgAut R A ≤ (centerCongrMonoidHom R A).ker := by
  rw [← Algebra.range_conjAlgAut]
  rintro φ ⟨u, rfl⟩
  rw [MonoidHom.mem_ker, centerCongrMonoidHom_apply, centerCongr_conjAlgAut]
  rfl

/-- The canonical action of the outer automorphism group `TauCeti.OuterAlgAut R A` on the center
`Subalgebra.center R A` obtained by descending `TauCeti.centerCongrMonoidHom`. -/
def outerAlgAutToCenterAut :
    OuterAlgAut R A →* (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R A) :=
  QuotientGroup.lift (innerAlgAut R A) (centerCongrMonoidHom R A)
    (innerAlgAut_le_ker_centerCongrMonoidHom R A)

/-- Explicit quotient-lift formula for `TauCeti.outerAlgAutToCenterAut`. -/
theorem outerAlgAutToCenterAut_def :
    outerAlgAutToCenterAut R A =
      QuotientGroup.lift (innerAlgAut R A) (centerCongrMonoidHom R A)
        (innerAlgAut_le_ker_centerCongrMonoidHom R A) := by
  rfl

variable {R A} in
/-- On a quotient class `QuotientGroup.mk φ`, `TauCeti.outerAlgAutToCenterAut` acts on the center
via `Subalgebra.centerCongr φ`. -/
@[simp, grind =]
theorem outerAlgAutToCenterAut_mk (φ : A ≃ₐ[R] A) :
    outerAlgAutToCenterAut R A (QuotientGroup.mk φ) = Subalgebra.centerCongr φ := by
  rfl

variable {R A} in
/-- On `TauCeti.outerAlgAutMk R A φ`, `TauCeti.outerAlgAutToCenterAut R A` acts as
`Subalgebra.centerCongr φ`. -/
@[simp, grind =]
theorem outerAlgAutToCenterAut_outerAlgAutMk (φ : A ≃ₐ[R] A) :
    outerAlgAutToCenterAut R A (outerAlgAutMk R A φ) = Subalgebra.centerCongr φ := by
  rfl

/-- Precomposing `TauCeti.outerAlgAutToCenterAut R A` with `TauCeti.outerAlgAutMk R A` recovers
`TauCeti.centerCongrMonoidHom R A`. -/
@[simp, grind =]
theorem outerAlgAutToCenterAut_comp_outerAlgAutMk :
    (outerAlgAutToCenterAut R A).comp (outerAlgAutMk R A) = centerCongrMonoidHom R A := by
  rfl

variable {R A} in
/-- Uniqueness of the descended homomorphism `TauCeti.outerAlgAutToCenterAut`: any group
homomorphism `OuterAlgAut R A →* (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R A)` factoring
`TauCeti.centerCongrMonoidHom R A` along `TauCeti.outerAlgAutMk R A` equals
`TauCeti.outerAlgAutToCenterAut R A`. -/
theorem outerAlgAutToCenterAut_unique
    (F : OuterAlgAut R A →* (Subalgebra.center R A ≃ₐ[R] Subalgebra.center R A))
    (hF : F.comp (outerAlgAutMk R A) = centerCongrMonoidHom R A) :
    F = outerAlgAutToCenterAut R A := by
  apply MonoidHom.ext
  exact (outerAlgAutMk_surjective R A).forall.mpr fun φ ↦ DFunLike.congr_fun hF φ

end OuterAlgAutSemiring

section OuterAlgAutCommSemiring

variable (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Over a commutative `R`-algebra `A`, every inner `R`-algebra automorphism is the identity, so
`TauCeti.innerAlgAut R A` is the trivial subgroup `⊥`. -/
@[simp, grind =]
theorem innerAlgAut_eq_bot_of_comm :
    innerAlgAut R A = ⊥ := by
  ext φ
  rw [Subgroup.mem_bot, ← Algebra.range_conjAlgAut, MonoidHom.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hφ ↦ ⟨1, by rw [map_one, hφ]⟩⟩
  ext x
  rw [← hu, Algebra.conjAlgAut_apply, mul_comm (u : A) x, mul_assoc, Units.mul_inv, mul_one,
    AlgEquiv.one_apply]

/-- When `A` is commutative, the quotient projection identifies `TauCeti.OuterAlgAut R A`
multiplicatively with the full automorphism group `A ≃ₐ[R] A`. -/
def outerAlgAutMulEquivOfComm :
    OuterAlgAut R A ≃* (A ≃ₐ[R] A) where
  toFun :=
    QuotientGroup.lift (innerAlgAut R A) (MonoidHom.id (A ≃ₐ[R] A)) (by
      intro φ hφ
      rw [innerAlgAut_eq_bot_of_comm, Subgroup.mem_bot] at hφ
      exact MonoidHom.mem_ker.mpr hφ)
  invFun := outerAlgAutMk R A
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' := map_mul _

/-- Explicit quotient-lift characterization of `TauCeti.outerAlgAutMulEquivOfComm`. -/
theorem outerAlgAutMulEquivOfComm_def :
    (outerAlgAutMulEquivOfComm R A : OuterAlgAut R A →* (A ≃ₐ[R] A)) =
      QuotientGroup.lift (innerAlgAut R A) (MonoidHom.id (A ≃ₐ[R] A)) (by
        intro φ hφ
        rw [innerAlgAut_eq_bot_of_comm, Subgroup.mem_bot] at hφ
        exact MonoidHom.mem_ker.mpr hφ) := by
  rfl

variable {R A}

/-- Over a commutative `R`-algebra `A`, `TauCeti.outerAlgAutMulEquivOfComm R A` sends
`QuotientGroup.mk φ` to `φ`. -/
@[simp, grind =]
theorem outerAlgAutMulEquivOfComm_mk (φ : A ≃ₐ[R] A) :
    outerAlgAutMulEquivOfComm R A (QuotientGroup.mk φ) = φ := by
  rfl

/-- Over a commutative `R`-algebra `A`, `TauCeti.outerAlgAutMulEquivOfComm R A` sends
`TauCeti.outerAlgAutMk R A φ` to `φ`. -/
@[simp, grind =]
theorem outerAlgAutMulEquivOfComm_outerAlgAutMk (φ : A ≃ₐ[R] A) :
    outerAlgAutMulEquivOfComm R A (outerAlgAutMk R A φ) = φ := by
  rfl

/-- Over a commutative `R`-algebra `A`, the inverse of `TauCeti.outerAlgAutMulEquivOfComm R A`
agrees with `TauCeti.outerAlgAutMk R A`. -/
@[simp, grind =]
theorem outerAlgAutMulEquivOfComm_symm_apply (φ : A ≃ₐ[R] A) :
    (outerAlgAutMulEquivOfComm R A).symm φ = outerAlgAutMk R A φ := by
  rfl

end OuterAlgAutCommSemiring

/-! ### 3. Algebraic calculus of intertwining subalgebras -/

section IntertwiningSubalgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Intertwining by `0 : B` is the whole algebra `⊤`. -/
@[simp, grind =]
theorem intertwiningSubalgebra_zero (f g : A →ₐ[R] B) :
    intertwiningSubalgebra (0 : B) f g = ⊤ := by
  ext x
  simp

/-- Intertwining `AlgHom.id R A` with itself by `P : A` recovers the singleton centralizer
`Subalgebra.centralizer R {P}`. -/
@[simp, grind =]
theorem intertwiningSubalgebra_id (P : A) :
    intertwiningSubalgebra P (AlgHom.id R A) (AlgHom.id R A) = Subalgebra.centralizer R {P} := by
  ext x
  simp [Subalgebra.mem_centralizer_iff]

/-- Multiplicative composition of intertwiners: elements simultaneously intertwined by `P`
(from `g` to `f`) and by `Q` (from `h` to `g`) are intertwined by `P * Q` (from `h` to `f`). -/
theorem intertwiningSubalgebra_inf_le_mul (P Q : B) (f g h : A →ₐ[R] B) :
    intertwiningSubalgebra P f g ⊓ intertwiningSubalgebra Q g h ≤
      intertwiningSubalgebra (P * Q) f h := by
  rintro x ⟨hxP, hxQ⟩
  rw [SetLike.mem_coe, mem_intertwiningSubalgebra] at hxP hxQ
  rw [mem_intertwiningSubalgebra, mul_assoc, hxQ, ← mul_assoc, hxP, mul_assoc]

/-- Intertwining by the inverse `u⁻¹` of a unit `u : Bˣ` from `f` to `g` coincides with
intertwining by `u` from `g` to `f`. -/
@[simp, grind =]
theorem intertwiningSubalgebra_units_inv (u : Bˣ) (f g : A →ₐ[R] B) :
    intertwiningSubalgebra (↑u⁻¹ : B) g f = intertwiningSubalgebra (u : B) f g := by
  ext x
  simp only [mem_intertwiningSubalgebra]
  constructor
  · intro h
    have hmul : (u : B) * ((↑u⁻¹ : B) * f x) * (u : B) =
        (u : B) * (g x * (↑u⁻¹ : B)) * (u : B) := by
      rw [h]
    rwa [← mul_assoc (u : B) (↑u⁻¹ : B) (f x), Units.mul_inv, one_mul,
      mul_assoc (u : B) (g x * (↑u⁻¹ : B)), mul_assoc (g x), Units.inv_mul, mul_one,
      eq_comm] at hmul
  · intro h
    have hmul : (↑u⁻¹ : B) * ((u : B) * g x) * (↑u⁻¹ : B) =
        (↑u⁻¹ : B) * (f x * (u : B)) * (↑u⁻¹ : B) := by
      rw [h]
    rwa [← mul_assoc (↑u⁻¹ : B) (u : B) (g x), Units.inv_mul, one_mul,
      mul_assoc (↑u⁻¹ : B) (f x * (u : B)), mul_assoc (f x), Units.mul_inv, mul_one,
      eq_comm] at hmul

/-- The `R`-subalgebra generated by a subset `S ⊆ A` is contained in `intertwiningSubalgebra P f g`
if and only if `P` intertwines `g` and `f` on every generator in `S`. -/
theorem adjoin_le_intertwiningSubalgebra_iff {S : Set A} {P : B} {f g : A →ₐ[R] B} :
    Algebra.adjoin R S ≤ intertwiningSubalgebra P f g ↔ ∀ s ∈ S, P * g s = f s * P := by
  rw [Algebra.adjoin_le_iff]
  exact ⟨fun h s hs ↦ mem_intertwiningSubalgebra.mp (h hs),
    fun h s hs ↦ mem_intertwiningSubalgebra.mpr (h s hs)⟩

/-- If `S` generates `A` as an `R`-algebra and `P` intertwines `g` and `f` on `S`, then
`intertwiningSubalgebra P f g = ⊤`. -/
theorem intertwiningSubalgebra_eq_top_of_adjoin_eq_top {S : Set A} (hS : Algebra.adjoin R S = ⊤)
    {P : B} {f g : A →ₐ[R] B} (h : ∀ s ∈ S, P * g s = f s * P) :
    intertwiningSubalgebra P f g = ⊤ :=
  top_unique <| hS ▸ adjoin_le_intertwiningSubalgebra_iff.mpr h

/-- When `S` generates `A` as an `R`-algebra, the intertwining identity `P * g x = f x * P` holds
for all `x : A` if and only if it holds on `S`. -/
theorem forall_intertwining_iff_of_adjoin_eq_top {S : Set A} (hS : Algebra.adjoin R S = ⊤)
    {P : B} {f g : A →ₐ[R] B} :
    (∀ x : A, P * g x = f x * P) ↔ ∀ s ∈ S, P * g s = f s * P :=
  ⟨fun hx s _ ↦ hx s, fun h x ↦
    mem_intertwiningSubalgebra.mp <|
      intertwiningSubalgebra_eq_top_of_adjoin_eq_top hS h ▸ (Algebra.mem_top (x := x))⟩

/-- For `u : Aˣ` and `φ ψ : A ≃ₐ[R] A`, the intertwining subalgebra of `(u : A)` for `φ` and `ψ`
is all of `A` if and only if `φ = Algebra.conjAlgAut R A u * ψ`. -/
theorem intertwiningSubalgebra_eq_top_iff_eq_conjAlgAut_mul (u : Aˣ) (φ ψ : A ≃ₐ[R] A) :
    intertwiningSubalgebra (u : A) (φ : A →ₐ[R] A) (ψ : A →ₐ[R] A) = ⊤ ↔
      φ = Algebra.conjAlgAut R A u * ψ := by
  rw [eq_top_iff, AlgEquiv.ext_iff]
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ ?_⟩
  · have hx : (u : A) * ψ x = φ x * (u : A) := mem_intertwiningSubalgebra.mp (h Algebra.mem_top)
    have hmul : (u : A) * ψ x * (↑u⁻¹ : A) = φ x * (u : A) * (↑u⁻¹ : A) :=
      congrArg (· * (↑u⁻¹ : A)) hx
    rw [mul_assoc (φ x), Units.mul_inv, mul_one] at hmul
    simpa [AlgEquiv.mul_apply] using hmul.symm
  · have hx := congrArg (· * (u : A)) (h x)
    rw [AlgEquiv.mul_apply, Algebra.conjAlgAut_apply, mul_assoc ((u : A) * ψ x), Units.inv_mul,
      mul_one] at hx
    exact mem_intertwiningSubalgebra.mpr hx.symm

end IntertwiningSubalgebra

end TauCeti

/-! ### 4. Coordinate-swap equivalence and concrete nontrivial witnesses -/

namespace AlgEquiv

section ProdComm

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- The `R`-algebra equivalence `(A × B) ≃ₐ[R] (B × A)` exchanging the two product factors. -/
def prodComm : (A × B) ≃ₐ[R] (B × A) :=
  ofCommutes (e := RingEquiv.prodComm) fun _ ↦ rfl

/-- Explicit `RingEquiv` characterization of `AlgEquiv.prodComm`. -/
theorem prodComm_def :
    (prodComm : (A × B) ≃ₐ[R] (B × A)).toRingEquiv = RingEquiv.prodComm := by
  rfl

/-- Evaluating `AlgEquiv.prodComm` on a pair `p : A × B` yields `p.swap`. -/
@[simp, grind =]
theorem prodComm_apply (p : A × B) :
    (prodComm : (A × B) ≃ₐ[R] (B × A)) p = p.swap := by
  rfl

/-- The inverse of `AlgEquiv.prodComm` is `AlgEquiv.prodComm` with swapped factors. -/
@[simp, grind =]
theorem prodComm_symm :
    (prodComm : (A × B) ≃ₐ[R] (B × A)).symm = prodComm := by
  rfl

end ProdComm

end AlgEquiv

namespace TauCeti

section Witnesses

/-- In `Matrix (Fin 2) (Fin 2) ℚ`, conjugation by the elementary unipotent shear
`1 + Matrix.single 0 1 1` defines a non-identity inner `ℚ`-algebra automorphism. -/
theorem exists_mem_innerAlgAut_ne_one_matrix_rat :
    ∃ φ : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      φ ∈ innerAlgAut ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧ φ ≠ 1 := by
  let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  have he01_sq : e01 * e01 = 0 := by simp [e01]
  let u : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
    { val := 1 + e01
      inv := 1 - e01
      val_inv := by
        rw [add_mul, one_mul, mul_sub, mul_one, he01_sq, sub_zero, sub_add_cancel]
      inv_val := by
        rw [sub_mul, one_mul, mul_add, mul_one, he01_sq, add_zero, add_sub_cancel_right] }
  refine ⟨Algebra.conjAlgAut ℚ (Matrix (Fin 2) (Fin 2) ℚ) u, ?_, ?_⟩
  · rw [← Algebra.range_conjAlgAut]
    exact ⟨u, rfl⟩
  · intro hφ
    have h00 :
        Algebra.conjAlgAut ℚ (Matrix (Fin 2) (Fin 2) ℚ) u (Matrix.single 0 0 1) =
          Matrix.single 0 0 1 := by
      simpa using DFunLike.congr_fun hφ (Matrix.single 0 0 1)
    have hmul1 : e01 * Matrix.single 0 0 (1 : ℚ) = 0 := by simp [e01]
    have hmul2 : Matrix.single 0 0 (1 : ℚ) * e01 = e01 := by simp [e01]
    have heval :
        (1 + e01) * Matrix.single 0 0 (1 : ℚ) * (1 - e01) = Matrix.single 0 0 1 - e01 := by
      rw [add_mul, one_mul, hmul1, add_zero, mul_sub, mul_one, hmul2]
    rw [Algebra.conjAlgAut_apply] at h00
    change (1 + e01) * Matrix.single 0 0 (1 : ℚ) * (1 - e01) = Matrix.single 0 0 1 at h00
    rw [heval] at h00
    have hentry := congrFun (congrFun h00 0) 1
    simp [e01] at hentry

/-- On the commutative product algebra `ℚ × ℚ`, the coordinate-swap automorphism
`AlgEquiv.prodComm` is not inner, defines a non-identity class in `OuterAlgAut ℚ (ℚ × ℚ)`, and
acts nontrivially on `Subalgebra.center ℚ (ℚ × ℚ)` by sending `(1, 0)` to `(0, 1)`. -/
theorem prodComm_notMem_innerAlgAut_rat :
    (AlgEquiv.prodComm : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)) ∉ innerAlgAut ℚ (ℚ × ℚ) ∧
      outerAlgAutMk ℚ (ℚ × ℚ) (AlgEquiv.prodComm : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)) ≠ 1 ∧
      ((outerAlgAutToCenterAut ℚ (ℚ × ℚ)
          (outerAlgAutMk ℚ (ℚ × ℚ) (AlgEquiv.prodComm : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)))
          ⟨((1 : ℚ), (0 : ℚ)), Subalgebra.mem_center_iff.mpr fun _ ↦ mul_comm _ _⟩ :
          Subalgebra.center ℚ (ℚ × ℚ)) : ℚ × ℚ) = ((0 : ℚ), (1 : ℚ)) := by
  have hne : (AlgEquiv.prodComm : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)) ≠ 1 := by
    intro h
    have h10 := DFunLike.congr_fun h ((1 : ℚ), (0 : ℚ))
    simp at h10
  refine ⟨?_, ?_, ?_⟩
  · rw [innerAlgAut_eq_bot_of_comm, Subgroup.mem_bot]
    exact hne
  · rw [ne_eq, outerAlgAutMk_eq_one_iff, innerAlgAut_eq_bot_of_comm, Subgroup.mem_bot]
    exact hne
  · rfl

end Witnesses

end TauCeti
