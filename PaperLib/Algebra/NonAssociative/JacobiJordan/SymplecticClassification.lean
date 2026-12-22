module

public import PaperLib.Algebra.NonAssociative.JacobiJordan.Symplectic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Symplectic Double Extensions of Jacobi–Jordan Algebras

This module formalizes Baklouti–Benayadi symplectic double extensions of Jacobi–Jordan algebras
over fields of characteristic different from `2` and `3`:

1. **Admissible pairs**: `JacobiJordan.IsAdmissiblePair` and its characterizations
   `JacobiJordan.isAdmissiblePair_def`, `JacobiJordan.isAdmissiblePair_iff`, and
   `JacobiJordan.isAdmissiblePair_iff_of_two_ne_zero`.
2. **Symplectic double extensions**: `JacobiJordan.SymplecticDoubleExt`, its canonical symplectic
   bilinear form `JacobiJordan.SymplecticDoubleExt.symplecticDoubleExtForm`, symplecticity
   (`JacobiJordan.SymplecticDoubleExt.isSymplectic_symplecticDoubleExtForm`), and the
   Jacobi–Jordan algebra characterization
   `JacobiJordan.SymplecticDoubleExt.isJacobiJordan_iff`.
3. **Symplectic double extension decomposition**:
   `JacobiJordan.exists_symplecticEquiv_symplecticDoubleExt` showing that every nontrivial
   finite-dimensional symplectic Jacobi–Jordan algebra over a field of characteristic not `2` or `3`
   is symplectically isomorphic to a symplectic double extension of a symplectic Jacobi–Jordan
   algebra of codimension `2`.

## Main declarations

- `JacobiJordan.IsAdmissiblePair`, `JacobiJordan.isAdmissiblePair_def`,
  `JacobiJordan.isAdmissiblePair_iff`, `JacobiJordan.isAdmissiblePair_iff_of_two_ne_zero`
- `JacobiJordan.SymplecticDoubleExt`,
  `JacobiJordan.SymplecticDoubleExt.symplecticDoubleExtForm`,
  `JacobiJordan.SymplecticDoubleExt.isSymplectic_symplecticDoubleExtForm`,
  `JacobiJordan.SymplecticDoubleExt.isJacobiJordan_iff`
- `JacobiJordan.exists_symplecticEquiv_symplecticDoubleExt`

## References

* S. El bourkadi, M. W. Mansouri, *Cosymplectic Jacobi-Jordan Algebras*, arXiv:2405.15785 (2024)
  (source licensed under CC0 1.0).
-/

public section

namespace JacobiJordan

open Module

/-! ### 1. Admissible pairs -/

section AdmissiblePair

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- A pair `(φ, a)` consisting of a linear endomorphism `φ : A →ₗ[R] A` and an element `a : A`
is an *admissible pair* of the Jacobi–Jordan `R`-algebra `A` if `φ` is an antiderivation of `A`,
`φ a = 0`, and `(2 : R) • φ (φ x) = -(a * x)` for all `x : A`. -/
def IsAdmissiblePair (φ : A →ₗ[R] A) (a : A) : Prop :=
  IsAntiderivation (adjointRep R A) φ ∧ φ a = 0 ∧ ∀ x : A, (2 : R) • φ (φ x) = -(a * x)

/-- Unfolding characterization of `JacobiJordan.IsAdmissiblePair`. -/
theorem isAdmissiblePair_def (φ : A →ₗ[R] A) (a : A) :
    IsAdmissiblePair φ a ↔
      IsAntiderivation (adjointRep R A) φ ∧ φ a = 0 ∧ ∀ x : A, (2 : R) • φ (φ x) = -(a * x) :=
  Iff.rfl

/-- Elementwise characterization of `JacobiJordan.IsAdmissiblePair`. -/
theorem isAdmissiblePair_iff (φ : A →ₗ[R] A) (a : A) :
    IsAdmissiblePair φ a ↔
      (∀ x y : A, φ (x * y) = -(φ x * y) - x * φ y) ∧
        φ a = 0 ∧ ∀ x : A, (2 : R) • φ (φ x) = -(a * x) := by
  rw [isAdmissiblePair_def, isAntiderivation_iff_zigzagD1_eq_zero]
  refine and_congr_left fun _ ↦ ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · have hxy := LinearMap.congr_fun₂ h x y
    simp only [zigzagD1_apply, adjointRep_apply, LinearMap.zero_apply] at hxy
    calc φ (x * y)
        = (x * φ y + y * φ x + φ (x * y)) - x * φ y - y * φ x := by abel
      _ = -(x * φ y) - y * φ x := by rw [hxy, zero_sub]
      _ = -(φ x * y) - x * φ y := by rw [mul_comm y (φ x), mul_comm x (φ y)]; abel
  · ext x y
    simp only [zigzagD1_apply, adjointRep_apply, LinearMap.zero_apply, h x y]
    rw [mul_comm x (φ y), mul_comm y (φ x), mul_comm (φ x) y]
    abel

/-- Field characterization of `JacobiJordan.IsAdmissiblePair` when `(2 : K) ≠ 0`, expressing
`φ (φ x) = -((2 : K)⁻¹ • (a * x))`. -/
theorem isAdmissiblePair_iff_of_two_ne_zero {K B : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [NonUnitalNonAssocCommRing B] [Module K B] [SMulCommClass K B B] [IsScalarTower K B B]
    (φ : B →ₗ[K] B) (a : B) :
    IsAdmissiblePair φ a ↔
      IsAntiderivation (adjointRep K B) φ ∧ φ a = 0 ∧
        ∀ x : B, φ (φ x) = -((2 : K)⁻¹ • (a * x)) := by
  rw [isAdmissiblePair_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ⟨fun h ↦ ?_,
    fun h ↦ ?_⟩
  · have := congrArg ((2 : K)⁻¹ • ·) h
    simpa [smul_smul, inv_mul_cancel₀ h2, smul_neg] using this
  · rw [h, smul_neg, smul_smul, mul_inv_cancel₀ h2, one_smul]

end AdmissiblePair

/-! ### 2. Symplectic double extensions -/

/-- Type synonym on `K × H × K` carrying the Baklouti–Benayadi symplectic double extension of
`(H, ω)` by `(φ, a)` over a field `K`. Coordinates `(c₁, x, c₂)` represent `c₁ d + x + c₂ e`. -/
@[expose] def SymplecticDoubleExt (K H : Type*) [Field K] [NonUnitalNonAssocCommRing H]
    [Module K H] (_ω : LinearMap.BilinForm K H) (_φ : H →ₗ[K] H) (_a : H) : Type _ :=
  K × H × K

namespace SymplecticDoubleExt

/-- Canonical equivalence between `K × H × K` and `SymplecticDoubleExt K H ω φ a`. -/
@[expose] def ofProd (K H : Type*) [Field K] [NonUnitalNonAssocCommRing H] [Module K H]
    (ω : LinearMap.BilinForm K H) (φ : H →ₗ[K] H) (a : H) :
    K × H × K ≃ SymplecticDoubleExt K H ω φ a :=
  Equiv.refl (K × H × K)

section Basic

variable {K H : Type*} [Field K] [NonUnitalNonAssocCommRing H] [Module K H]
  {ω : LinearMap.BilinForm K H} {φ : H →ₗ[K] H} {a : H}

/-- Unwrap `SymplecticDoubleExt K H ω φ a` to `K × H × K`. -/
@[expose] def toProd (u : SymplecticDoubleExt K H ω φ a) : K × H × K :=
  (ofProd K H ω φ a).symm u

@[simp, grind =]
theorem toProd_ofProd (p : K × H × K) : (ofProd K H ω φ a p).toProd = p :=
  rfl

@[simp, grind =]
theorem ofProd_toProd (u : SymplecticDoubleExt K H ω φ a) :
    ofProd K H ω φ a u.toProd = u :=
  rfl

instance instNonUnitalNonAssocCommRing :
    NonUnitalNonAssocCommRing (SymplecticDoubleExt K H ω φ a) where
  add u v := ofProd K H ω φ a (u.toProd + v.toProd)
  zero := ofProd K H ω φ a 0
  neg u := ofProd K H ω φ a (-u.toProd)
  sub u v := ofProd K H ω φ a (u.toProd - v.toProd)
  nsmul n u := ofProd K H ω φ a (n • u.toProd)
  zsmul z u := ofProd K H ω φ a (z • u.toProd)
  add_assoc u v w := (ofProd K H ω φ a).symm.injective (add_assoc u.toProd v.toProd w.toProd)
  zero_add u := (ofProd K H ω φ a).symm.injective (zero_add u.toProd)
  add_zero u := (ofProd K H ω φ a).symm.injective (add_zero u.toProd)
  neg_add_cancel u := (ofProd K H ω φ a).symm.injective (neg_add_cancel u.toProd)
  add_comm u v := (ofProd K H ω φ a).symm.injective (add_comm u.toProd v.toProd)
  nsmul_zero u := (ofProd K H ω φ a).symm.injective (zero_nsmul u.toProd)
  nsmul_succ n u := (ofProd K H ω φ a).symm.injective (succ_nsmul u.toProd n)
  zsmul_zero' u := (ofProd K H ω φ a).symm.injective
    ((inferInstance : AddCommGroup (K × H × K)).zsmul_zero' u.toProd)
  zsmul_succ' n u := (ofProd K H ω φ a).symm.injective
    ((inferInstance : AddCommGroup (K × H × K)).zsmul_succ' n u.toProd)
  zsmul_neg' n u := (ofProd K H ω φ a).symm.injective
    ((inferInstance : AddCommGroup (K × H × K)).zsmul_neg' n u.toProd)
  sub_eq_add_neg u v := (ofProd K H ω φ a).symm.injective (sub_eq_add_neg u.toProd v.toProd)
  mul u v :=
    let p := u.toProd
    let q := v.toProd
    ofProd K H ω φ a (0,
      p.2.1 * q.2.1 + p.1 • φ q.2.1 + q.1 • φ p.2.1 + (p.1 * q.1) • a,
      ω (φ p.2.1) q.2.1 + ω (φ q.2.1) p.2.1 +
        (2 : K)⁻¹ * (p.1 * ω a q.2.1 + q.1 * ω a p.2.1))
  left_distrib := fun u v w ↦ (ofProd K H ω φ a).symm.injective
    (Prod.ext (by change (0 : K) = 0 + 0; simp) (Prod.ext
      (by change u.toProd.2.1 * (v.toProd.2.1 + w.toProd.2.1) +
              u.toProd.1 • φ (v.toProd.2.1 + w.toProd.2.1) +
              (v.toProd.1 + w.toProd.1) • φ u.toProd.2.1 +
              (u.toProd.1 * (v.toProd.1 + w.toProd.1)) • a =
            (u.toProd.2.1 * v.toProd.2.1 + u.toProd.1 • φ v.toProd.2.1 +
              v.toProd.1 • φ u.toProd.2.1 + (u.toProd.1 * v.toProd.1) • a) +
            (u.toProd.2.1 * w.toProd.2.1 + u.toProd.1 • φ w.toProd.2.1 +
              w.toProd.1 • φ u.toProd.2.1 + (u.toProd.1 * w.toProd.1) • a)
          simp only [map_add, mul_add, smul_add, add_smul]; abel)
      (by change ω (φ u.toProd.2.1) (v.toProd.2.1 + w.toProd.2.1) +
              ω (φ (v.toProd.2.1 + w.toProd.2.1)) u.toProd.2.1 +
              (2 : K)⁻¹ * (u.toProd.1 * ω a (v.toProd.2.1 + w.toProd.2.1) +
                (v.toProd.1 + w.toProd.1) * ω a u.toProd.2.1) =
            (ω (φ u.toProd.2.1) v.toProd.2.1 + ω (φ v.toProd.2.1) u.toProd.2.1 +
              (2 : K)⁻¹ * (u.toProd.1 * ω a v.toProd.2.1 + v.toProd.1 * ω a u.toProd.2.1)) +
            (ω (φ u.toProd.2.1) w.toProd.2.1 + ω (φ w.toProd.2.1) u.toProd.2.1 +
              (2 : K)⁻¹ * (u.toProd.1 * ω a w.toProd.2.1 + w.toProd.1 * ω a u.toProd.2.1))
          simp only [map_add, LinearMap.add_apply]; ring)))
  right_distrib := fun u v w ↦ (ofProd K H ω φ a).symm.injective
    (Prod.ext (by change (0 : K) = 0 + 0; simp) (Prod.ext
      (by change (u.toProd.2.1 + v.toProd.2.1) * w.toProd.2.1 +
              (u.toProd.1 + v.toProd.1) • φ w.toProd.2.1 +
              w.toProd.1 • φ (u.toProd.2.1 + v.toProd.2.1) +
              ((u.toProd.1 + v.toProd.1) * w.toProd.1) • a =
            (u.toProd.2.1 * w.toProd.2.1 + u.toProd.1 • φ w.toProd.2.1 +
              w.toProd.1 • φ u.toProd.2.1 + (u.toProd.1 * w.toProd.1) • a) +
            (v.toProd.2.1 * w.toProd.2.1 + v.toProd.1 • φ w.toProd.2.1 +
              w.toProd.1 • φ v.toProd.2.1 + (v.toProd.1 * w.toProd.1) • a)
          simp only [map_add, add_mul, smul_add, add_smul]; abel)
      (by change ω (φ (u.toProd.2.1 + v.toProd.2.1)) w.toProd.2.1 +
              ω (φ w.toProd.2.1) (u.toProd.2.1 + v.toProd.2.1) +
              (2 : K)⁻¹ * ((u.toProd.1 + v.toProd.1) * ω a w.toProd.2.1 +
                w.toProd.1 * ω a (u.toProd.2.1 + v.toProd.2.1)) =
            (ω (φ u.toProd.2.1) w.toProd.2.1 + ω (φ w.toProd.2.1) u.toProd.2.1 +
              (2 : K)⁻¹ * (u.toProd.1 * ω a w.toProd.2.1 + w.toProd.1 * ω a u.toProd.2.1)) +
            (ω (φ v.toProd.2.1) w.toProd.2.1 + ω (φ w.toProd.2.1) v.toProd.2.1 +
              (2 : K)⁻¹ * (v.toProd.1 * ω a w.toProd.2.1 + w.toProd.1 * ω a v.toProd.2.1))
          simp only [map_add, LinearMap.add_apply]; ring)))
  zero_mul := fun u ↦ (ofProd K H ω φ a).symm.injective (Prod.ext rfl (Prod.ext
    (by change (0 : H) * u.toProd.2.1 + (0 : K) • φ u.toProd.2.1 +
          u.toProd.1 • φ 0 + ((0 : K) * u.toProd.1) • a = 0; simp)
    (by change ω (φ 0) u.toProd.2.1 + ω (φ u.toProd.2.1) 0 +
          (2 : K)⁻¹ * ((0 : K) * ω a u.toProd.2.1 + u.toProd.1 * ω a 0) = 0; simp)))
  mul_zero := fun u ↦ (ofProd K H ω φ a).symm.injective (Prod.ext rfl (Prod.ext
    (by change u.toProd.2.1 * (0 : H) + u.toProd.1 • φ 0 +
          (0 : K) • φ u.toProd.2.1 + (u.toProd.1 * (0 : K)) • a = 0; simp)
    (by change ω (φ u.toProd.2.1) 0 + ω (φ 0) u.toProd.2.1 +
          (2 : K)⁻¹ * (u.toProd.1 * ω a 0 + (0 : K) * ω a u.toProd.2.1) = 0; simp)))
  mul_comm := fun u v ↦ (ofProd K H ω φ a).symm.injective (Prod.ext rfl (Prod.ext
    (by change u.toProd.2.1 * v.toProd.2.1 + u.toProd.1 • φ v.toProd.2.1 +
            v.toProd.1 • φ u.toProd.2.1 + (u.toProd.1 * v.toProd.1) • a =
          v.toProd.2.1 * u.toProd.2.1 + v.toProd.1 • φ u.toProd.2.1 +
            u.toProd.1 • φ v.toProd.2.1 + (v.toProd.1 * u.toProd.1) • a
        rw [mul_comm u.toProd.2.1 v.toProd.2.1, mul_comm u.toProd.1 v.toProd.1]; abel)
    (by change ω (φ u.toProd.2.1) v.toProd.2.1 + ω (φ v.toProd.2.1) u.toProd.2.1 +
            (2 : K)⁻¹ * (u.toProd.1 * ω a v.toProd.2.1 + v.toProd.1 * ω a u.toProd.2.1) =
          ω (φ v.toProd.2.1) u.toProd.2.1 + ω (φ u.toProd.2.1) v.toProd.2.1 +
            (2 : K)⁻¹ * (v.toProd.1 * ω a u.toProd.2.1 + u.toProd.1 * ω a v.toProd.2.1)
        ring)))

instance instModule : Module K (SymplecticDoubleExt K H ω φ a) where
  smul r u := ofProd K H ω φ a (r • u.toProd)
  one_smul u := (ofProd K H ω φ a).symm.injective (one_smul K u.toProd)
  mul_smul r s u := (ofProd K H ω φ a).symm.injective (mul_smul r s u.toProd)
  smul_zero r := (ofProd K H ω φ a).symm.injective (smul_zero r)
  smul_add r u v := (ofProd K H ω φ a).symm.injective (smul_add r u.toProd v.toProd)
  add_smul r s u := (ofProd K H ω φ a).symm.injective (add_smul r s u.toProd)
  zero_smul u := (ofProd K H ω φ a).symm.injective (zero_smul K u.toProd)

@[simp, grind =]
theorem toProd_zero : (0 : SymplecticDoubleExt K H ω φ a).toProd = 0 := rfl

@[simp, grind =]
theorem toProd_neg (u : SymplecticDoubleExt K H ω φ a) : (-u).toProd = -u.toProd := rfl

@[simp, grind =]
theorem toProd_add (u v : SymplecticDoubleExt K H ω φ a) :
    (u + v).toProd = u.toProd + v.toProd := rfl

@[simp, grind =]
theorem toProd_sub (u v : SymplecticDoubleExt K H ω φ a) :
    (u - v).toProd = u.toProd - v.toProd := rfl

@[simp, grind =]
theorem toProd_smul (r : K) (u : SymplecticDoubleExt K H ω φ a) :
    (r • u).toProd = r • u.toProd := rfl

@[simp, grind =]
theorem toProd_mul (u v : SymplecticDoubleExt K H ω φ a) :
    (u * v).toProd = (0,
      u.toProd.2.1 * v.toProd.2.1 + u.toProd.1 • φ v.toProd.2.1 +
        v.toProd.1 • φ u.toProd.2.1 + (u.toProd.1 * v.toProd.1) • a,
      ω (φ u.toProd.2.1) v.toProd.2.1 + ω (φ v.toProd.2.1) u.toProd.2.1 +
        (2 : K)⁻¹ * (u.toProd.1 * ω a v.toProd.2.1 + v.toProd.1 * ω a u.toProd.2.1)) := rfl

@[ext]
theorem ext {u v : SymplecticDoubleExt K H ω φ a} (h : u.toProd = v.toProd) : u = v :=
  (ofProd K H ω φ a).symm.injective h

/-- Inclusion `H →ₗ[K] SymplecticDoubleExt K H ω φ a` sending `x ↦ (0, x, 0)`. -/
@[expose] def inl : H →ₗ[K] SymplecticDoubleExt K H ω φ a where
  toFun x := ofProd K H ω φ a (0, x, 0)
  map_add' _ _ := ext (by simp)
  map_smul' _ _ := ext (by simp)

@[simp, grind =]
theorem toProd_inl (x : H) : (inl x : SymplecticDoubleExt K H ω φ a).toProd = (0, x, 0) := rfl

/-- Distinguished `d` generator `(1, 0, 0)` of `SymplecticDoubleExt K H ω φ a`. -/
@[expose] def dVec : SymplecticDoubleExt K H ω φ a := ofProd K H ω φ a (1, 0, 0)

@[simp, grind =]
theorem toProd_dVec : (dVec : SymplecticDoubleExt K H ω φ a).toProd = (1, 0, 0) := rfl

/-- Central generator `e` (`(0, 0, 1)`) of `SymplecticDoubleExt K H ω φ a`. -/
@[expose] def eVec : SymplecticDoubleExt K H ω φ a := ofProd K H ω φ a (0, 0, 1)

@[simp, grind =]
theorem toProd_eVec : (eVec : SymplecticDoubleExt K H ω φ a).toProd = (0, 0, 1) := rfl

theorem decompose (u : SymplecticDoubleExt K H ω φ a) :
    u = u.toProd.1 • dVec + inl u.toProd.2.1 + u.toProd.2.2 • eVec := by ext <;> simp

section RingInstances

variable [IsScalarTower K H H] [SMulCommClass K H H]

instance instIsScalarTower :
    IsScalarTower K (SymplecticDoubleExt K H ω φ a) (SymplecticDoubleExt K H ω φ a) where
  smul_assoc r u v := by
    refine ext (Prod.ext (by simp) (Prod.ext ?_ ?_))
    · simp only [toProd_smul, toProd_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_add, smul_smul]
      rw [mul_assoc r u.toProd.1 v.toProd.1, mul_comm v.toProd.1 r]
    · simp only [toProd_smul, toProd_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        map_smul, LinearMap.smul_apply]; ring

instance instSMulCommClass :
    SMulCommClass K (SymplecticDoubleExt K H ω φ a) (SymplecticDoubleExt K H ω φ a) where
  smul_comm r u v := by
    refine ext (Prod.ext (by simp) (Prod.ext ?_ ?_))
    · simp only [toProd_smul, toProd_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        map_smul, LinearMap.smul_apply, mul_smul_comm, smul_add, smul_smul]
      rw [mul_left_comm u.toProd.1 r v.toProd.1, mul_comm u.toProd.1 r]
    · simp only [toProd_smul, toProd_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        map_smul, LinearMap.smul_apply]; ring

end RingInstances

@[simp, grind =]
theorem dVec_mul_dVec : (dVec : SymplecticDoubleExt K H ω φ a) * dVec = inl a := by ext <;> simp

@[simp, grind =]
theorem dVec_mul_inl (x : H) :
    (dVec : SymplecticDoubleExt K H ω φ a) * inl x =
      inl (φ x) + ((2 : K)⁻¹ * ω a x) • eVec := by ext <;> simp

@[simp, grind =]
theorem inl_mul_inl (x y : H) :
    (inl x : SymplecticDoubleExt K H ω φ a) * inl y =
      inl (x * y) + (ω (φ x) y + ω (φ y) x) • eVec := by ext <;> simp

@[simp, grind =]
theorem eVec_mul (u : SymplecticDoubleExt K H ω φ a) :
    (eVec : SymplecticDoubleExt K H ω φ a) * u = 0 := by ext <;> simp

@[simp, grind =]
theorem mul_eVec (u : SymplecticDoubleExt K H ω φ a) :
    u * (eVec : SymplecticDoubleExt K H ω φ a) = 0 := by ext <;> simp

/-- The canonical alternating bilinear form `ω̃((c₁, x, c₂), (d₁, y, d₂)) = ω x y + c₁ d₂ - d₁ c₂`
on `SymplecticDoubleExt K H ω φ a`. -/
def symplecticDoubleExtForm (ω : LinearMap.BilinForm K H) (φ : H →ₗ[K] H) (a : H) :
    LinearMap.BilinForm K (SymplecticDoubleExt K H ω φ a) :=
  LinearMap.mk₂ K
    (fun u v ↦ ω u.toProd.2.1 v.toProd.2.1 + u.toProd.1 * v.toProd.2.2 -
      v.toProd.1 * u.toProd.2.2)
    (fun u₁ u₂ v ↦ by
      simp only [toProd_add, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun r u v ↦ by
      simp only [toProd_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul,
        LinearMap.smul_apply]; ring)
    (fun u v₁ v₂ ↦ by simp only [toProd_add, Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun r u v ↦ by
      simp only [toProd_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul]; ring)

@[simp, grind =]
theorem symplecticDoubleExtForm_apply (u v : SymplecticDoubleExt K H ω φ a) :
    symplecticDoubleExtForm ω φ a u v =
      ω u.toProd.2.1 v.toProd.2.1 + u.toProd.1 * v.toProd.2.2 - v.toProd.1 * u.toProd.2.2 := by
  rfl

private lemma jacobi_triple_eq_zero_of_generators [IsScalarTower K H H] [SMulCommClass K H H]
    (hH : ∀ x y z : H, (x * y) * z + (y * z) * x + (z * x) * y = 0)
    (hader : ∀ x y : H, φ (x * y) = -(φ x * y) - x * φ y)
    (hφa : φ a = 0) (h2 : (2 : K) ≠ 0)
    (hφ2 : ∀ x : H, φ (φ x) = -((2 : K)⁻¹ • (a * x)))
    (hω : IsSymplectic ω) :
    (∀ x y z : H,
      ((inl x : SymplecticDoubleExt K H ω φ a) * inl y) * inl z +
        (inl y * inl z) * inl x + (inl z * inl x) * inl y = 0) ∧
    (∀ x y : H,
      ((dVec : SymplecticDoubleExt K H ω φ a) * inl x) * inl y +
        (inl x * inl y) * dVec + (inl y * dVec) * inl x = 0) ∧
    (∀ x : H,
      ((dVec : SymplecticDoubleExt K H ω φ a) * dVec) * inl x +
        (dVec * inl x) * dVec + (inl x * dVec) * dVec = 0) ∧
    (((dVec : SymplecticDoubleExt K H ω φ a) * dVec) * dVec +
      (dVec * dVec) * dVec + (dVec * dVec) * dVec = 0) := by
  have h2φ_eq : ∀ x : H, (2 : K) • φ (φ x) = -(a * x) := fun x ↦ by
    rw [hφ2 x, smul_neg, smul_smul, mul_inv_cancel₀ h2, one_smul]
  have hcyclic_om := hω.cyclic_mul
  have halt := hω.isAlt
  have hmul_inl_add : ∀ (x y : H) (c : K),
      ((inl x + c • eVec : SymplecticDoubleExt K H ω φ a) * inl y) =
        inl x * inl y := fun x y c ↦ by
    rw [add_mul, smul_mul_assoc, eVec_mul, smul_zero, add_zero]
  have j_inl : ∀ x y z : H,
      ((inl x : SymplecticDoubleExt K H ω φ a) * inl y) * inl z +
        (inl y * inl z) * inl x + (inl z * inl x) * inl y = 0 := by
    intro x y z
    rw [inl_mul_inl, inl_mul_inl, inl_mul_inl,
      hmul_inl_add (x * y) z _, hmul_inl_add (y * z) x _, hmul_inl_add (z * x) y _,
      inl_mul_inl, inl_mul_inl, inl_mul_inl]
    refine ext (Prod.ext (by simp) (Prod.ext ?_ ?_))
    · simp [hH x y z]
    · simp only [toProd_add, toProd_inl, Prod.snd_add, toProd_zero, Prod.snd_zero,
        toProd_smul, Prod.smul_snd, toProd_eVec, smul_eq_mul, mul_one, zero_add]
      have h1 := hcyclic_om (φ x) y z
      have h2' := hcyclic_om (φ y) z x
      have h3' := hcyclic_om (φ z) x y
      rw [hader x y, hader y z, hader z x]
      simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply]
      rw [← halt.neg_eq (x * y) (φ z), ← halt.neg_eq (y * z) (φ x), ← halt.neg_eq (z * x) (φ y),
        mul_comm x (φ y), mul_comm y (φ z), mul_comm z (φ x)]
      rw [mul_comm z (φ x)] at h1
      rw [mul_comm x (φ y)] at h2'
      rw [mul_comm y (φ z)] at h3'
      calc -(ω (φ x * y)) z - (ω (φ y * x)) z + -(ω (x * y)) (φ z) +
            (-(ω (φ y * z)) x - (ω (φ z * y)) x + -(ω (y * z)) (φ x)) +
            (-(ω (φ z * x)) y - (ω (φ x * z)) y + -(ω (z * x)) (φ y))
          = -((ω (φ x * y) z + ω (y * z) (φ x) + ω (φ x * z) y) +
              (ω (φ y * z) x + ω (z * x) (φ y) + ω (φ y * x) z) +
              (ω (φ z * x) y + ω (x * y) (φ z) + ω (φ z * y) x)) := by ring
        _ = 0 := by rw [h1, h2', h3', add_zero, add_zero, neg_zero]
  have j_dxy : ∀ x y : H,
      ((dVec : SymplecticDoubleExt K H ω φ a) * inl x) * inl y +
        (inl x * inl y) * dVec + (inl y * dVec) * inl x = 0 := by
    intro x y
    rw [mul_comm (inl y) dVec, mul_comm (inl x * inl y) dVec, dVec_mul_inl, inl_mul_inl,
      dVec_mul_inl, hmul_inl_add (φ x) y _, hmul_inl_add (φ y) x _,
      mul_add, mul_smul_comm, mul_eVec, smul_zero, add_zero, inl_mul_inl, dVec_mul_inl,
      inl_mul_inl]
    refine ext (Prod.ext (by simp) (Prod.ext ?_ ?_))
    · simp only [toProd_add, toProd_inl, Prod.fst_add, Prod.snd_add, toProd_zero, Prod.fst_zero,
        Prod.snd_zero, toProd_smul, Prod.smul_fst, Prod.smul_snd, toProd_eVec, smul_zero, add_zero]
      rw [hader x y, mul_comm (φ y) x]; abel
    · simp only [toProd_add, toProd_inl, Prod.snd_add, toProd_zero, Prod.snd_zero,
        toProd_smul, Prod.smul_snd, toProd_eVec, smul_eq_mul, mul_one, zero_add]
      have hcyc := hcyclic_om a x y
      rw [← halt.neg_eq a (x * y), mul_comm y a] at hcyc
      have h1 : ω (φ (φ x)) y = -(2 : K)⁻¹ * ω (a * x) y := by
        rw [hφ2 x, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      have h2' : ω (φ (φ y)) x = -(2 : K)⁻¹ * ω (a * y) x := by
        rw [hφ2 y, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      have hax : ω a (x * y) = ω (a * x) y + ω (a * y) x := by
        calc ω a (x * y)
            = ω (a * x) y + ω (a * y) x - (ω (a * x) y + -ω a (x * y) + ω (a * y) x) := by abel
          _ = ω (a * x) y + ω (a * y) x := by rw [hcyc, sub_zero]
      rw [h1, h2', hax, ← halt.neg_eq (φ x) (φ y)]; ring
  have j_ddx : ∀ x : H,
      ((dVec : SymplecticDoubleExt K H ω φ a) * dVec) * inl x +
        (dVec * inl x) * dVec + (inl x * dVec) * dVec = 0 := by
    intro x
    rw [mul_comm (inl x) dVec, dVec_mul_dVec, dVec_mul_inl, inl_mul_inl,
      add_mul, smul_mul_assoc, eVec_mul, smul_zero, add_zero, mul_comm (inl (φ x)) dVec,
      dVec_mul_inl]
    refine ext (Prod.ext (by simp) (Prod.ext ?_ ?_))
    · simp only [toProd_add, toProd_inl, Prod.fst_add, Prod.snd_add, toProd_zero, Prod.fst_zero,
        Prod.snd_zero, toProd_smul, Prod.smul_fst, Prod.smul_snd, toProd_eVec, smul_zero, add_zero]
      have htwo : φ (φ x) + φ (φ x) = (2 : K) • φ (φ x) := by
        rw [show (2 : K) = 1 + 1 by norm_num, add_smul, one_smul]
      rw [add_assoc, htwo, h2φ_eq x, add_neg_cancel]
    · simp only [toProd_add, toProd_inl, Prod.snd_add, toProd_zero, Prod.snd_zero,
        toProd_smul, Prod.smul_snd, toProd_eVec, smul_eq_mul, mul_one, zero_add]
      have ha_skew : ω (φ x) a + ω a (φ x) = 0 := by rw [← halt.neg_eq a (φ x)]; abel
      rw [hφa, map_zero, LinearMap.zero_apply, zero_add]
      have hhalf : (2 : K)⁻¹ * ω a (φ x) + (2 : K)⁻¹ * ω a (φ x) = ω a (φ x) := by
        field_simp [h2]; ring
      calc ω (φ x) a + (2 : K)⁻¹ * ω a (φ x) + (2 : K)⁻¹ * ω a (φ x)
          = ω (φ x) a + ((2 : K)⁻¹ * ω a (φ x) + (2 : K)⁻¹ * ω a (φ x)) := by ring
        _ = ω (φ x) a + ω a (φ x) := by rw [hhalf]
        _ = 0 := ha_skew
  have j_ddd :
      ((dVec : SymplecticDoubleExt K H ω φ a) * dVec) * dVec +
        (dVec * dVec) * dVec + (dVec * dVec) * dVec = 0 := by
    simp only [dVec_mul_dVec, mul_comm (inl a) dVec, dVec_mul_inl]
    refine ext (Prod.ext (by simp) (Prod.ext (by simp [hφa]) (by simp [halt.self_eq_zero])))
  exact ⟨j_inl, j_dxy, j_ddx, j_ddd⟩

/-- Characterization of when `SymplecticDoubleExt K H ω φ a` is a Jacobi–Jordan algebra (over a
field of characteristic not `2` and `3`, when `ω` is symplectic on `H`). -/
theorem isJacobiJordan_iff [IsScalarTower K H H] [SMulCommClass K H H]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hω : IsSymplectic ω) :
    IsJacobiJordan (SymplecticDoubleExt K H ω φ a) ↔
      IsJacobiJordan H ∧ IsAdmissiblePair φ a := by
  rw [_root_.isJacobiJordan_iff, _root_.isJacobiJordan_iff, isAdmissiblePair_iff_of_two_ne_zero h2]
  constructor
  · intro hJJ
    refine ⟨fun x y z ↦ ?_, ?_, ?_, fun x ↦ ?_⟩
    · have h := congrArg (fun u : SymplecticDoubleExt K H ω φ a ↦ u.toProd.2.1)
        (hJJ (inl x) (inl y) (inl z))
      simpa using h
    · rw [isAntiderivation_iff_zigzagD1_eq_zero]
      ext x y
      have h := congrArg (fun u : SymplecticDoubleExt K H ω φ a ↦ u.toProd.2.1)
        (hJJ dVec (inl x) (inl y))
      simp only [zigzagD1_apply, adjointRep_apply, LinearMap.zero_apply]
      have h' : y * φ x + φ (x * y) + x * φ y = 0 := by
        simpa [mul_comm (φ x) y, mul_comm (φ y) x] using h
      calc x * φ y + y * φ x + φ (x * y)
          = y * φ x + φ (x * y) + x * φ y := by abel
        _ = 0 := h'
    · have h := congrArg (fun u : SymplecticDoubleExt K H ω φ a ↦ u.toProd.2.1)
        (hJJ dVec dVec dVec)
      simp only [dVec_mul_dVec, toProd_add, toProd_mul, toProd_inl, toProd_dVec,
        mul_zero, zero_mul, add_zero, zero_add, zero_smul, one_smul, one_mul, map_zero,
        Prod.fst_add, Prod.snd_add, toProd_zero, Prod.fst_zero, Prod.snd_zero] at h
      have h3φ : (3 : K) • φ a = 0 := by
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]; exact h
      have := congrArg ((3 : K)⁻¹ • ·) h3φ
      simpa [smul_smul, inv_mul_cancel₀ h3] using this
    · have h := congrArg (fun u : SymplecticDoubleExt K H ω φ a ↦ u.toProd.2.1)
        (hJJ dVec dVec (inl x))
      simp only [dVec_mul_dVec, toProd_add, toProd_mul, toProd_inl, toProd_dVec,
        mul_zero, zero_mul, add_zero, zero_add, zero_smul, one_smul, one_mul, map_zero,
        Prod.fst_add, Prod.snd_add, toProd_zero, Prod.fst_zero, Prod.snd_zero] at h
      have h2φ : (2 : K) • φ (φ x) = -(a * x) := by
        have hsum : (2 : K) • φ (φ x) + a * x = 0 := by
          rw [show (2 : K) = 1 + 1 by norm_num, add_smul, one_smul]
          calc (φ (φ x) + φ (φ x)) + a * x = a * x + φ (φ x) + φ (φ x) := by abel
            _ = 0 := h
        exact eq_neg_of_add_eq_zero_left hsum
      have := congrArg ((2 : K)⁻¹ • ·) h2φ
      simpa [smul_smul, inv_mul_cancel₀ h2, smul_neg] using this
  · intro ⟨hH, hader, hφa, hφ2⟩
    have hader' : ∀ x y : H, φ (x * y) = -(φ x * y) - x * φ y := by
      have had := (isAntiderivation_iff_zigzagD1_eq_zero (ρ := adjointRep K H) φ).mp hader
      intro x y
      have hxy := LinearMap.congr_fun₂ had x y
      simp only [zigzagD1_apply, adjointRep_apply, LinearMap.zero_apply] at hxy
      calc φ (x * y)
          = (x * φ y + y * φ x + φ (x * y)) - x * φ y - y * φ x := by abel
        _ = -(x * φ y) - y * φ x := by rw [hxy, zero_sub]
        _ = -(φ x * y) - x * φ y := by rw [mul_comm y (φ x), mul_comm x (φ y)]; abel
    obtain ⟨j_inl, j_dxy, j_ddx, j_ddd⟩ :=
      jacobi_triple_eq_zero_of_generators hH hader' hφa h2 hφ2 hω
    let J (u v w : SymplecticDoubleExt K H ω φ a) : SymplecticDoubleExt K H ω φ a :=
      (u * v) * w + (v * w) * u + (w * u) * v
    have hJ_symm12 : ∀ u v w, J u v w = J v u w := fun u v w ↦ by
      dsimp only [J]; rw [mul_comm u v, mul_comm v w, mul_comm w u]; abel
    have hJ_cyc : ∀ u v w, J u v w = J v w u := fun u v w ↦ by dsimp only [J]; abel
    have hJ_add₁ : ∀ u₁ u₂ v w, J (u₁ + u₂) v w = J u₁ v w + J u₂ v w := fun u₁ u₂ v w ↦ by
      dsimp only [J]; simp only [add_mul, mul_add]; abel
    have hJ_smul₁ : ∀ (c : K) u v w, J (c • u) v w = c • J u v w := fun c u v w ↦ by
      dsimp only [J]; simp only [smul_mul_assoc, mul_smul_comm, smul_add]
    have hJ_add₂ : ∀ u v₁ v₂ w, J u (v₁ + v₂) w = J u v₁ w + J u v₂ w := fun u v₁ v₂ w ↦ by
      rw [hJ_symm12 u (v₁ + v₂) w, hJ_add₁, hJ_symm12 v₁ u w, hJ_symm12 v₂ u w]
    have hJ_smul₂ : ∀ (c : K) u v w, J u (c • v) w = c • J u v w := fun c u v w ↦ by
      dsimp only [J]; simp only [smul_mul_assoc, mul_smul_comm, smul_add]
    have hJ_add₃ : ∀ u v w₁ w₂, J u v (w₁ + w₂) = J u v w₁ + J u v w₂ := fun u v w₁ w₂ ↦ by
      rw [hJ_cyc u v (w₁ + w₂), hJ_cyc v (w₁ + w₂) u, hJ_add₁,
        ← hJ_cyc v w₁ u, ← hJ_cyc u v w₁, ← hJ_cyc v w₂ u, ← hJ_cyc u v w₂]
    have hJ_smul₃ : ∀ (c : K) u v w, J u v (c • w) = c • J u v w := fun c u v w ↦ by
      dsimp only [J]; simp only [smul_mul_assoc, mul_smul_comm, smul_add]
    have hJ_e₃ : ∀ u v, J u v eVec = 0 := fun u v ↦ by
      dsimp only [J]; simp only [mul_eVec, eVec_mul, zero_mul, add_zero]
    have hJ_gen : ∀ (p q r : SymplecticDoubleExt K H ω φ a),
        (p = dVec ∨ ∃ x : H, p = inl x) → (q = dVec ∨ ∃ y : H, q = inl y) →
        (r = dVec ∨ ∃ z : H, r = inl z) → J p q r = 0 := by
      intro p q r hp hq hr
      rcases hp with rfl | ⟨x, rfl⟩ <;> rcases hq with rfl | ⟨y, rfl⟩ <;>
        rcases hr with rfl | ⟨z, rfl⟩
      · exact j_ddd
      · exact j_ddx z
      · rw [hJ_cyc, hJ_cyc]; exact j_ddx y
      · exact j_dxy y z
      · rw [hJ_cyc]; exact j_ddx x
      · rw [hJ_symm12]; exact j_dxy x z
      · rw [hJ_cyc, hJ_cyc]; exact j_dxy x y
      · exact j_inl x y z
    have hJ_basis : ∀ u v w : SymplecticDoubleExt K H ω φ a,
        (u = dVec ∨ ∃ x : H, u = inl x) → (v = dVec ∨ ∃ y : H, v = inl y) → J u v w = 0 := by
      intro u v w hu hv
      conv_lhs => rw [decompose w]
      rw [hJ_add₃, hJ_add₃, hJ_smul₃, hJ_smul₃, hJ_e₃, smul_zero, add_zero,
        hJ_gen u v dVec hu hv (Or.inl rfl),
        hJ_gen u v (inl w.toProd.2.1) hu hv (Or.inr ⟨w.toProd.2.1, rfl⟩), smul_zero, add_zero]
    have hJ_left_gen : ∀ u v w : SymplecticDoubleExt K H ω φ a,
        (u = dVec ∨ ∃ x : H, u = inl x) → J u v w = 0 := by
      intro u v w hu
      conv_lhs => rw [decompose v]
      rw [hJ_add₂, hJ_add₂, hJ_smul₂, hJ_smul₂, show J u eVec w = 0 by
          rw [hJ_cyc, hJ_cyc]; exact hJ_e₃ w u,
        hJ_basis u dVec w hu (Or.inl rfl),
        hJ_basis u (inl v.toProd.2.1) w hu (Or.inr ⟨v.toProd.2.1, rfl⟩),
        smul_zero, add_zero, smul_zero, add_zero]
    intro u v w
    change J u v w = 0
    conv_lhs => rw [decompose u]
    rw [hJ_add₁, hJ_add₁, hJ_smul₁, hJ_smul₁, show J eVec v w = 0 by rw [hJ_cyc]; exact hJ_e₃ v w,
      hJ_left_gen dVec v w (Or.inl rfl),
      hJ_left_gen (inl u.toProd.2.1) v w (Or.inr ⟨u.toProd.2.1, rfl⟩),
      smul_zero, add_zero, smul_zero, add_zero]

/-- The canonical form `symplecticDoubleExtForm ω φ a` on `SymplecticDoubleExt K H ω φ a` is
symplectic whenever `ω` is symplectic on `H` and `(2 : K) ≠ 0`. -/
theorem isSymplectic_symplecticDoubleExtForm (h2 : (2 : K) ≠ 0) (hω : IsSymplectic ω) :
    IsSymplectic (symplecticDoubleExtForm ω φ a) := by
  refine ⟨fun u ↦ ?_, ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, fun u v w ↦ ?_⟩
  · simp [hω.isAlt u.toProd.2.1]
  · have hd : u.toProd.2.2 = 0 := by simpa using hu dVec
    have he : u.toProd.1 = 0 := by simpa using hu eVec
    have hx : u.toProd.2.1 = 0 :=
      hω.nondegenerate.1 u.toProd.2.1 fun y ↦ by simpa [he] using hu (inl y)
    ext <;> simp [he, hx, hd]
  · have hd : u.toProd.2.2 = 0 := by simpa using hu dVec
    have he : u.toProd.1 = 0 := by simpa using hu eVec
    have hx : u.toProd.2.1 = 0 :=
      hω.nondegenerate.2 u.toProd.2.1 fun y ↦ by simpa [he] using hu (inl y)
    ext <;> simp [he, hx, hd]
  · have hcyc := hω.cyclic_mul u.toProd.2.1 v.toProd.2.1 w.toProd.2.1
    have expand_single : ∀ p q r : SymplecticDoubleExt K H ω φ a,
        symplecticDoubleExtForm ω φ a (p * q) r =
          ω (p.toProd.2.1 * q.toProd.2.1) r.toProd.2.1 +
          p.toProd.1 * ω (φ q.toProd.2.1) r.toProd.2.1 +
          q.toProd.1 * ω (φ p.toProd.2.1) r.toProd.2.1 +
          (p.toProd.1 * q.toProd.1) * ω a r.toProd.2.1 -
          r.toProd.1 * (ω (φ p.toProd.2.1) q.toProd.2.1 + ω (φ q.toProd.2.1) p.toProd.2.1 +
            (2 : K)⁻¹ * (p.toProd.1 * ω a q.toProd.2.1 + q.toProd.1 * ω a p.toProd.2.1)) := by
      intro p q r
      simp only [symplecticDoubleExtForm_apply, toProd_mul, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, zero_mul]
      ring
    rw [expand_single u v w, expand_single v w u, expand_single w u v]
    trans ω (u.toProd.2.1 * v.toProd.2.1) w.toProd.2.1 +
        ω (v.toProd.2.1 * w.toProd.2.1) u.toProd.2.1 +
        ω (w.toProd.2.1 * u.toProd.2.1) v.toProd.2.1
    · field_simp [h2]; ring
    · exact hcyc

end Basic

end SymplecticDoubleExt

/-! ### 3. Symplectic double extension decomposition -/

section Decomposition

universe u

private structure OrthogonalCore {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) : Type u where
  val : ω.orthogonal (Submodule.span K {e, d})

private lemma OrthogonalCore.ext {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    {hω : IsSymplectic ω} {e d : A} {hde : ω d e = 1}
    {x y : OrthogonalCore hω hde} (h : (x.val : A) = (y.val : A)) : x = y := by
  cases x; cases y; congr; exact Subtype.ext h

private def orthProj {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) :
    A →ₗ[K] ω.orthogonal (Submodule.span K {e, d}) where
  toFun u := ⟨u - ω d u • e + ω e u • d,
    hω.isAlt.sub_smul_add_smul_mem_orthogonal_span_pair hde u⟩
  map_add' u v := Subtype.ext <| by simp only [map_add, add_smul, Submodule.coe_add]; module
  map_smul' r u := Subtype.ext <| by
    simp only [map_smul, smul_eq_mul, smul_sub, smul_add, mul_smul, Submodule.coe_smul,
      RingHom.id_apply]

private lemma orthProj_coe {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) (u : A) :
    (orthProj hω hde u : A) = u - ω d u • e + ω e u • d :=
  rfl

private lemma orthProj_mem {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) {x : A}
    (hx : x ∈ ω.orthogonal (Submodule.span K {e, d})) :
    (orthProj hω hde x : A) = x := by
  obtain ⟨he, hd⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp hx
  rw [orthProj_coe, he, hd, zero_smul, zero_smul, sub_zero, add_zero]

private lemma orthProj_e {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) :
    (orthProj hω hde e : A) = 0 := by
  rw [orthProj_coe, hde, hω.isAlt.self_eq_zero, one_smul, zero_smul, sub_self, add_zero]

private lemma orthProj_d {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) :
    (orthProj hω hde d : A) = 0 := by
  have hed : ω e d = -1 := by rw [← hω.isAlt.neg_eq, hde]
  rw [orthProj_coe, hω.isAlt.self_eq_zero, hed, zero_smul, sub_zero, neg_smul, one_smul,
    add_neg_cancel]

private lemma eq_decomp_orthProj {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) (u : A) :
    u = ω u e • d + (orthProj hω hde u : A) + ω d u • e := by
  have heu : ω e u = -ω u e := (hω.isAlt.neg_eq u e).symm
  rw [orthProj_coe, heu, neg_smul]; module

private instance instNonUnitalNonAssocCommRingCore {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) :
    NonUnitalNonAssocCommRing (OrthogonalCore hω hde) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := OrthogonalCore.ext (add_assoc (x.val : A) y.val z.val)
  zero_add x := OrthogonalCore.ext (zero_add (x.val : A))
  add_zero x := OrthogonalCore.ext (add_zero (x.val : A))
  neg_add_cancel x := OrthogonalCore.ext (neg_add_cancel (x.val : A))
  add_comm x y := OrthogonalCore.ext (add_comm (x.val : A) y.val)
  nsmul_zero x := OrthogonalCore.ext (zero_nsmul (x.val : A))
  nsmul_succ n x := OrthogonalCore.ext (succ_nsmul (x.val : A) n)
  zsmul_zero' x := OrthogonalCore.ext
    (congrArg Subtype.val ((inferInstance : AddCommGroup _).zsmul_zero' x.val))
  zsmul_succ' n x := OrthogonalCore.ext
    (congrArg Subtype.val ((inferInstance : AddCommGroup _).zsmul_succ' n x.val))
  zsmul_neg' n x := OrthogonalCore.ext
    (congrArg Subtype.val ((inferInstance : AddCommGroup _).zsmul_neg' n x.val))
  sub_eq_add_neg x y := OrthogonalCore.ext (sub_eq_add_neg (x.val : A) y.val)
  mul x y := ⟨orthProj hω hde (x.val.val * y.val.val)⟩
  left_distrib x y z := OrthogonalCore.ext <| by
    change (orthProj hω hde (x.val.val * (y.val.val + z.val.val)) : A) =
      (orthProj hω hde (x.val.val * y.val.val) : A) + (orthProj hω hde (x.val.val * z.val.val) : A)
    rw [mul_add, map_add, Submodule.coe_add]
  right_distrib x y z := OrthogonalCore.ext <| by
    change (orthProj hω hde ((x.val.val + y.val.val) * z.val.val) : A) =
      (orthProj hω hde (x.val.val * z.val.val) : A) + (orthProj hω hde (y.val.val * z.val.val) : A)
    rw [add_mul, map_add, Submodule.coe_add]
  zero_mul x := OrthogonalCore.ext <| by
    change (orthProj hω hde (0 * x.val.val) : A) = 0
    rw [zero_mul, map_zero, Submodule.coe_zero]
  mul_zero x := OrthogonalCore.ext <| by
    change (orthProj hω hde (x.val.val * 0) : A) = 0
    rw [mul_zero, map_zero, Submodule.coe_zero]
  mul_comm x y := OrthogonalCore.ext <| by
    change (orthProj hω hde (x.val.val * y.val.val) : A) =
        (orthProj hω hde (y.val.val * x.val.val) : A)
    rw [mul_comm x.val.val y.val.val]

private instance instModuleCore {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) :
    Module K (OrthogonalCore hω hde) where
  smul r x := ⟨r • x.val⟩
  one_smul x := OrthogonalCore.ext (one_smul K (x.val : A))
  mul_smul r s x := OrthogonalCore.ext (mul_smul r s (x.val : A))
  smul_zero r := OrthogonalCore.ext (smul_zero r)
  smul_add r x y := OrthogonalCore.ext (smul_add r (x.val : A) y.val)
  add_smul r s x := OrthogonalCore.ext (add_smul r s (x.val : A))
  zero_smul x := OrthogonalCore.ext (zero_smul K (x.val : A))

private lemma core_add_val {K : Type*} {A : Type u} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1)
    (x y : OrthogonalCore hω hde) : ((x + y).val : A) = (x.val : A) + (y.val : A) := rfl

private lemma core_smul_val {K : Type*} {A : Type u} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1)
    (r : K) (x : OrthogonalCore hω hde) : ((r • x).val : A) = r • (x.val : A) := rfl

private lemma core_mul_val {K : Type*} {A : Type u} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1)
    (x y : OrthogonalCore hω hde) :
    ((x * y).val : A) = (orthProj hω hde (x.val.val * y.val.val) : A) := rfl

private instance instIsScalarTowerCore {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) :
    IsScalarTower K (OrthogonalCore hω hde) (OrthogonalCore hω hde) where
  smul_assoc r x y := OrthogonalCore.ext <| by
    change (((r • x) * y).val : A) = ((r • (x * y)).val : A)
    rw [core_mul_val, core_smul_val, core_smul_val, core_mul_val, smul_mul_assoc, map_smul,
      Submodule.coe_smul]

private instance instSMulCommClassCore {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) :
    SMulCommClass K (OrthogonalCore hω hde) (OrthogonalCore hω hde) where
  smul_comm r x y := OrthogonalCore.ext <| by
    change ((r • (x * y)).val : A) = ((x * (r • y)).val : A)
    rw [core_smul_val, core_mul_val, core_mul_val, core_smul_val, mul_smul_comm, map_smul,
      Submodule.coe_smul]

private lemma apply_mul_annihilator_eq_zero {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e : A} (he : ∀ x : A, e * x = 0) (u v : A) :
    ω (u * v) e = 0 := by
  have hcyc := hω.cyclic_mul u v e
  have hve : v * e = 0 := by rw [mul_comm, he v]
  simpa [hve, he u] using hcyc

private lemma mul_eq_orthProj_add_smul {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (he : ∀ x : A, e * x = 0) (hde : ω d e = 1) (u v : A) :
    u * v = (orthProj hω hde (u * v) : A) + ω d (u * v) • e := by
  have h0 : ω (u * v) e = 0 := apply_mul_annihilator_eq_zero hω he u v
  have h1 : ω e (u * v) = 0 := by rw [← hω.isAlt.neg_eq, h0, neg_zero]
  rw [orthProj_coe, h1, zero_smul, add_zero, sub_add_cancel]

private lemma core_mul_val_mul {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) {e d : A}
    (he : ∀ x : A, e * x = 0) (hde : ω d e = 1) (x y z : OrthogonalCore hω hde) :
    (x * y).val.val * z.val.val = (x.val.val * y.val.val) * z.val.val := by
  have h0 := mul_eq_orthProj_add_smul hω he hde x.val.val y.val.val
  have hsub : (x * y).val.val = x.val.val * y.val.val - ω d (x.val.val * y.val.val) • e := by
    rw [core_mul_val]
    calc (orthProj hω hde (x.val.val * y.val.val) : A)
        = ((orthProj hω hde (x.val.val * y.val.val) : A) + ω d (x.val.val * y.val.val) • e) -
            ω d (x.val.val * y.val.val) • e := by module
      _ = x.val.val * y.val.val - ω d (x.val.val * y.val.val) • e := by rw [← h0]
  rw [hsub, sub_mul, smul_mul_assoc, he z.val.val, smul_zero, sub_zero]

private lemma isJacobiJordan_core {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [IsJacobiJordan A]
    {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) {e d : A}
    (he : ∀ x : A, e * x = 0) (hde : ω d e = 1) :
    IsJacobiJordan (OrthogonalCore hω hde) where
  jacobi x y z := OrthogonalCore.ext <| by
    have hmul : ∀ p q r : OrthogonalCore hω hde, (((p * q) * r).val : A) =
        (orthProj hω hde ((p.val.val * q.val.val) * r.val.val) : A) := fun p q r ↦ by
      rw [core_mul_val, core_mul_val_mul hω he hde]
    rw [core_add_val, core_add_val, hmul x y z, hmul y z x, hmul z x y,
      ← Submodule.coe_add, ← Submodule.coe_add, ← map_add, ← map_add,
      IsJacobiJordan.jacobi x.val.val y.val.val z.val.val, map_zero, Submodule.coe_zero]
    rfl

private def coreForm {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) :
    LinearMap.BilinForm K (OrthogonalCore hω hde) :=
  LinearMap.mk₂ K (fun x y ↦ ω x.val.val y.val.val)
    (fun x₁ x₂ y ↦ by rw [core_add_val, map_add, LinearMap.add_apply])
    (fun r x y ↦ by rw [core_smul_val, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun x y₁ y₂ ↦ by rw [core_add_val, map_add])
    (fun r x y ↦ by rw [core_smul_val, map_smul, smul_eq_mul])

private lemma coreForm_apply {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) (x y : OrthogonalCore hω hde) :
    coreForm hω hde x y = ω x.val.val y.val.val := rfl

private lemma isSymplectic_coreForm {K : Type*} {A : Type u} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) {e d : A} (hde : ω d e = 1) :
    IsSymplectic (coreForm hω hde) := by
  have hnd := hω.isAlt.restrict_nondegenerate_orthogonal_span_pair hde hω.nondegenerate
  refine ⟨fun x ↦ hω.isAlt x.val.val,
    ⟨fun x hx ↦ OrthogonalCore.ext (congrArg Subtype.val (hnd.1 x.val fun y ↦ hx ⟨y⟩)),
     fun x hx ↦ OrthogonalCore.ext (congrArg Subtype.val (hnd.2 x.val fun y ↦ hx ⟨y⟩))⟩,
    fun x y z ↦ ?_⟩
  have hpair : ∀ p q r : OrthogonalCore hω hde,
      coreForm hω hde (p * q) r = ω (p.val.val * q.val.val) r.val.val := by
    intro p q r
    obtain ⟨her, hdr⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp r.val.property
    rw [coreForm_apply, core_mul_val, orthProj_coe, map_add, map_sub, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, her, hdr, mul_zero, mul_zero, sub_zero, add_zero]
  rw [hpair x y z, hpair y z x, hpair z x y]
  exact hω.cyclic_mul x.val.val y.val.val z.val.val

/-- **Symplectic double extension decomposition (Baklouti–Benayadi Theorem 3.3)**: every
nontrivial finite-dimensional symplectic Jacobi–Jordan algebra `(A, ω)` over a field `K` of
characteristic different from `2` and `3` is symplectically isomorphic to a symplectic double
extension of a codimension-`2` symplectic Jacobi–Jordan algebra `(H, ω_H)` by an admissible pair
`(φ, a)`. -/
theorem exists_symplecticEquiv_symplecticDoubleExt {K : Type*} {A : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) [NonUnitalNonAssocCommRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [IsJacobiJordan A] [FiniteDimensional K A]
    [Nontrivial A] {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) :
    ∃ (H : Type u) (_ : NonUnitalNonAssocCommRing H) (_ : Module K H)
      (_ : IsScalarTower K H H) (_ : SMulCommClass K H H) (_ : IsJacobiJordan H)
      (_ : FiniteDimensional K H) (ω_H : LinearMap.BilinForm K H)
      (φ : H →ₗ[K] H) (a : H),
      IsSymplectic ω_H ∧ IsAdmissiblePair φ a ∧
        Module.finrank K H + 2 = Module.finrank K A ∧
        Nonempty (SymplecticEquiv ω (SymplecticDoubleExt.symplecticDoubleExtForm ω_H φ a)) := by
  obtain ⟨e, he0, he_ann⟩ := exists_ne_zero_mem_annihilator h2 h3 (K := K) (A := A)
  obtain ⟨w, hwe⟩ : ∃ w : A, ω w e ≠ 0 := by by_contra! h; exact he0 (hω.nondegenerate.2 e h)
  let d : A := (ω w e)⁻¹ • w
  have hde : ω d e = 1 := by
    change ω ((ω w e)⁻¹ • w) e = 1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hwe]
  have hed : ω e d = -1 := by rw [← hω.isAlt.neg_eq, hde]
  let H := OrthogonalCore hω hde
  have hJJ_H : IsJacobiJordan H := isJacobiJordan_core hω he_ann hde
  let eLin : H ≃ₗ[K] ω.orthogonal (Submodule.span K {e, d}) :=
    { toFun := fun x ↦ x.val, invFun := fun v ↦ ⟨v⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hFD_H : FiniteDimensional K H := eLin.symm.finiteDimensional
  have hdim : Module.finrank K H + 2 = Module.finrank K A := by
    rw [eLin.finrank_eq]
    exact hω.isAlt.finrank_orthogonal_span_pair_add_two
      (by rw [hed]; exact neg_ne_zero.mpr one_ne_zero)
  let ω_H : LinearMap.BilinForm K H := coreForm hω hde
  have hω_H : IsSymplectic ω_H := isSymplectic_coreForm hω hde
  let a : H := ⟨orthProj hω hde (d * d)⟩
  have hdd_e : ω (d * d) e = 0 := apply_mul_annihilator_eq_zero hω he_ann d d
  have hdd_d : ω (d * d) d = 0 := by
    have h3dd : (3 : K) • ω (d * d) d = 0 := by
      rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      exact hω.cyclic_mul d d d
    have := congrArg ((3 : K)⁻¹ • ·) h3dd
    rw [smul_smul, inv_mul_cancel₀ h3, one_smul, smul_zero] at this
    exact this
  have hdd_mem : d * d ∈ ω.orthogonal (Submodule.span K {e, d}) :=
    LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mpr
      ⟨by rw [← hω.isAlt.neg_eq, hdd_e, neg_zero], by rw [← hω.isAlt.neg_eq, hdd_d, neg_zero]⟩
  have ha_val : (a.val : A) = d * d := orthProj_mem hω hde hdd_mem
  let φ : H →ₗ[K] H :=
    { toFun := fun x ↦ ⟨orthProj hω hde (d * x.val.val)⟩
      map_add' := fun x y ↦ OrthogonalCore.ext <| by
        change (orthProj hω hde (d * (x + y).val.val) : A) = _
        rw [core_add_val, mul_add, map_add, Submodule.coe_add]; rfl
      map_smul' := fun r x ↦ OrthogonalCore.ext <| by
        change (orthProj hω hde (d * (r • x).val.val) : A) = _
        rw [core_smul_val, mul_smul_comm, map_smul, Submodule.coe_smul]; rfl }
  have hd_mul_x : ∀ x : H, d * x.val.val = (φ x).val.val + ((2 : K)⁻¹ * ω_H a x) • e := fun x ↦ by
    have h0 := mul_eq_orthProj_add_smul hω he_ann hde d x.val.val
    have hcyc := hω.cyclic_mul d d x.val.val
    have hdx_d : ω (d * x.val.val) d = -ω d (d * x.val.val) :=
        (hω.isAlt.neg_eq d (d * x.val.val)).symm
    rw [mul_comm x.val.val d, hdx_d] at hcyc
    have h2ω : (2 : K) * ω d (d * x.val.val) = ω_H a x := by
      rw [coreForm_apply, ha_val]
      calc (2 : K) * ω d (d * x.val.val)
          = ω (d * d) x.val.val -
              (ω (d * d) x.val.val + -ω d (d * x.val.val) + -ω d (d * x.val.val)) := by ring
        _ = ω (d * d) x.val.val := by rw [hcyc, sub_zero]
    have hω_eq : ω d (d * x.val.val) = (2 : K)⁻¹ * ω_H a x := by
      have := congrArg ((2 : K)⁻¹ * ·) h2ω
      simpa [← mul_assoc, inv_mul_cancel₀ h2] using this
    rw [hω_eq] at h0; exact h0
  have hx_mul_y : ∀ x y : H,
      x.val.val * y.val.val = (x * y).val.val + (ω_H (φ x) y + ω_H (φ y) x) • e := fun x y ↦ by
    have h0 := mul_eq_orthProj_add_smul hω he_ann hde x.val.val y.val.val
    have hcyc := hω.cyclic_mul x.val.val y.val.val d
    have hxy_d : ω (x.val.val * y.val.val) d = -ω d (x.val.val * y.val.val) :=
      (hω.isAlt.neg_eq d (x.val.val * y.val.val)).symm
    obtain ⟨hey, _⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp y.val.property
    obtain ⟨hex, _⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp x.val.property
    have h1 : ω (d * x.val.val) y.val.val = ω_H (φ x) y := by
      rw [hd_mul_x x, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        show ω e y.val.val = 0 from hey, mul_zero, add_zero, coreForm_apply]
    have h2' : ω (y.val.val * d) x.val.val = ω_H (φ y) x := by
      rw [mul_comm, hd_mul_x y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, show ω e x.val.val = 0 from hex, mul_zero, add_zero, coreForm_apply]
    rw [hxy_d, h1, h2'] at hcyc
    have hω_eq : ω d (x.val.val * y.val.val) = ω_H (φ x) y + ω_H (φ y) x := by
      calc ω d (x.val.val * y.val.val)
          = ω_H (φ y) x + ω_H (φ x) y -
              (-ω d (x.val.val * y.val.val) + ω_H (φ y) x + ω_H (φ x) y) := by ring
        _ = ω_H (φ x) y + ω_H (φ y) x := by rw [hcyc, sub_zero]; ring
    rw [hω_eq] at h0; exact h0
  let toExt : A → SymplecticDoubleExt K H ω_H φ a := fun u ↦
    SymplecticDoubleExt.ofProd K H ω_H φ a (ω u e, ⟨orthProj hω hde u⟩, ω d u)
  let ofExt : SymplecticDoubleExt K H ω_H φ a → A := fun p ↦
    p.toProd.1 • d + p.toProd.2.1.val.val + p.toProd.2.2 • e
  have hleft : ∀ u : A, ofExt (toExt u) = u := fun u ↦ by
    change ω u e • d + (orthProj hω hde u : A) + ω d u • e = u
    exact (eq_decomp_orthProj hω hde u).symm
  have hright : ∀ p : SymplecticDoubleExt K H ω_H φ a, toExt (ofExt p) = p := fun p ↦ by
    apply SymplecticDoubleExt.ext
    obtain ⟨hex, hdx⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp
      p.toProd.2.1.val.property
    have hxe : ω p.toProd.2.1.val.val e = 0 := by rw [← hω.isAlt.neg_eq, hex, neg_zero]
    have hdx' : ω d p.toProd.2.1.val.val = 0 := hdx
    have hp1 : ω (ofExt p) e = p.toProd.1 := by
      simp only [ofExt, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hde, hxe, hω.isAlt.self_eq_zero, mul_one, mul_zero, add_zero]
    have hp3 : ω d (ofExt p) = p.toProd.2.2 := by
      simp only [ofExt, map_add, map_smul, smul_eq_mul, hω.isAlt.self_eq_zero, hdx', hde,
        mul_zero, mul_one, zero_add]
    have hp2 : (⟨orthProj hω hde (ofExt p)⟩ : H) = p.toProd.2.1 := by
      apply OrthogonalCore.ext
      change (orthProj hω hde (p.toProd.1 • d + p.toProd.2.1.val.val + p.toProd.2.2 • e) : A) =
        p.toProd.2.1.val.val
      rw [map_add, map_add, map_smul (orthProj hω hde) p.toProd.1 d,
        map_smul (orthProj hω hde) p.toProd.2.2 e, Submodule.coe_add, Submodule.coe_add,
        Submodule.coe_smul, Submodule.coe_smul, orthProj_d, orthProj_e,
        orthProj_mem hω hde p.toProd.2.1.val.property, smul_zero, smul_zero, zero_add, add_zero]
    exact Prod.ext hp1 (Prod.ext hp2 hp3)
  let eqv : SymplecticEquiv ω (SymplecticDoubleExt.symplecticDoubleExtForm ω_H φ a) :=
    { toFun := toExt
      invFun := ofExt
      left_inv := hleft
      right_inv := hright
      map_add' := fun u v ↦ SymplecticDoubleExt.ext <| Prod.ext
        (by simp [toExt, map_add])
        (Prod.ext (OrthogonalCore.ext <| by
          change (orthProj hω hde (u + v) : A) = (orthProj hω hde u : A) + (orthProj hω hde v : A)
          rw [map_add, Submodule.coe_add]) (by simp [toExt, map_add]))
      map_smul' := fun r u ↦ SymplecticDoubleExt.ext <| Prod.ext
        (by simp [toExt, map_smul, smul_eq_mul])
        (Prod.ext (OrthogonalCore.ext <| by
          change (orthProj hω hde (r • u) : A) = r • (orthProj hω hde u : A)
          rw [map_smul, Submodule.coe_smul]) (by simp [toExt, map_smul, smul_eq_mul]))
      map_mul' := fun u v ↦ by
        rw [← hright (toExt u * toExt v)]
        apply congrArg toExt
        have hu := hleft u; have hv := hleft v
        set u₁ := (toExt u).toProd.1; set x : H := (toExt u).toProd.2.1
        set v₁ := (toExt v).toProd.1; set y : H := (toExt v).toProd.2.1
        have he_mul_r : ∀ z : A, z * e = 0 := fun z ↦ by rw [mul_comm, he_ann z]
        have huv_exp : u * v =
            (u₁ * v₁) • (d * d) + u₁ • (d * y.val.val) + v₁ • (d * x.val.val) +
              x.val.val * y.val.val := by
          conv_lhs => rw [← hu, ← hv]
          simp only [ofExt, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, he_ann, he_mul_r,
            smul_zero, add_zero]
          rw [mul_comm x.val.val d]; module
        rw [huv_exp, ← ha_val, hd_mul_x y, hd_mul_x x, hx_mul_y x y]
        have hrhs :
            ofExt (toExt u * toExt v) =
              (x * y).val.val + u₁ • (φ y).val.val + v₁ • (φ x).val.val + (u₁ * v₁) • a.val.val +
              (ω_H (φ x) y + ω_H (φ y) x +
                (2 : K)⁻¹ * (u₁ * ω_H a y + v₁ * ω_H a x)) • e := by
          dsimp only [ofExt, u₁, x, v₁, y]
          rw [SymplecticDoubleExt.toProd_mul, zero_smul, zero_add]; rfl
        have hcoef :
            u₁ * ((2 : K)⁻¹ * ω_H a y) + v₁ * ((2 : K)⁻¹ * ω_H a x) +
              (ω_H (φ x) y + ω_H (φ y) x) =
            ω_H (φ x) y + ω_H (φ y) x + (2 : K)⁻¹ * (u₁ * ω_H a y + v₁ * ω_H a x) := by ring
        rw [hrhs]; simp only [smul_add, smul_smul]; rw [← hcoef, add_smul, add_smul]; module
      map_bilin' := fun u v ↦ by
        have hu := hleft u; have hv := hleft v
        set p := toExt u; set q := toExt v
        obtain ⟨hex, hdx⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp
          p.toProd.2.1.val.property
        obtain ⟨hey, hdy⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp
          q.toProd.2.1.val.property
        have hxe : ω p.toProd.2.1.val.val e = 0 := by rw [← hω.isAlt.neg_eq, hex, neg_zero]
        have hxd : ω p.toProd.2.1.val.val d = 0 := by rw [← hω.isAlt.neg_eq, hdx, neg_zero]
        have hbil : ω (ofExt p) (ofExt q) =
            ω_H p.toProd.2.1 q.toProd.2.1 + p.toProd.1 * q.toProd.2.2 -
              q.toProd.1 * p.toProd.2.2 := by
          simp only [ofExt, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, hω.isAlt.self_eq_zero, hde, hed, hxe, hxd,
            show ω d q.toProd.2.1.val.val = 0 from hdy, show ω e q.toProd.2.1.val.val = 0 from hey,
            mul_zero, mul_one, add_zero, zero_add]
          dsimp only [ω_H]; rw [coreForm_apply]; ring
        rw [SymplecticDoubleExt.symplecticDoubleExtForm_apply, ← hbil, hu, hv] }
  have hJJ_ext : IsJacobiJordan (SymplecticDoubleExt K H ω_H φ a) := by
    rw [_root_.isJacobiJordan_iff]
    intro p q r
    rw [← eqv.apply_symm_apply p, ← eqv.apply_symm_apply q, ← eqv.apply_symm_apply r,
      ← map_mul eqv, ← map_mul eqv, ← map_mul eqv, ← map_mul eqv, ← map_mul eqv, ← map_mul eqv,
      ← map_add eqv, ← map_add eqv, IsJacobiJordan.jacobi, map_zero]
  have hadm : IsAdmissiblePair φ a :=
    ((SymplecticDoubleExt.isJacobiJordan_iff h2 h3 hω_H).mp hJJ_ext).2
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hJJ_H, hFD_H,
    ω_H, φ, a, hω_H, hadm, hdim, ⟨eqv⟩⟩

end Decomposition

end JacobiJordan
