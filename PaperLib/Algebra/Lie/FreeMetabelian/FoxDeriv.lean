module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import TauCeti.Algebra.Lie.Presentation.Basic

/-!
# Left Fox Derivatives and Fox Jacobian on Free Associative Algebras

This module develops left Fox derivatives on the free associative algebra `FreeAlgebra R X`,
together with the universal enveloping embedding `FreeLieAlgebra.toFreeAlgebra`:

* `FreeAlgebra.leftFoxDeriv`: the `R`-linear left Fox derivative `∂/∂xᵢ` satisfying
  `∂ᵢ(1) = 0` and `∂ᵢ(w · xⱼ) = δᵢⱼ w`.
* `FreeAlgebra.leftFoxDeriv_mul`: Leibniz rule `∂ᵢ(f g) = ∂ᵢ(f) ε(g) + f ∂ᵢ(g)`.
* `FreeAlgebra.eq_algebraMapInv_add_sum_leftFoxDeriv_mul` and
  `FreeAlgebra.sum_mul_iota_injective`: the fundamental Fox identity
  `f = ε(f) + ∑ i, ∂ᵢ(f) xᵢ` and uniqueness of right-generator sums.
* `FreeAlgebra.leftFoxDeriv_comp`, `FreeAlgebra.jacobian`, `FreeAlgebra.jacobian_comp`: chain rule
  and Fox Jacobian composition formula.
* `FreeLieAlgebra.toFreeAlgebra` and `FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_lie`.

## References

* Ualbai Umirbaev, *Erroneous proofs of the wildness of some automorphisms of free metabelian
  Lie algebras*, arXiv:2401.07182 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace FreeAlgebra

section LeftFoxDeriv

variable {R X : Type*} [CommSemiring R]

private noncomputable def freeWord (w : FreeMonoid X) : FreeAlgebra R X :=
  (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm (MonoidAlgebra.single w 1)

private lemma freeWord_one : freeWord (R := R) (1 : FreeMonoid X) = 1 :=
  map_one (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm

private lemma freeWord_mul_ι (w : FreeMonoid X) (j : X) :
    freeWord (R := R) w * ι R j = freeWord (R := R) (w * FreeMonoid.of j) := by
  apply equivMonoidAlgebraFreeMonoid.injective
  have hj : equivMonoidAlgebraFreeMonoid (R := R) (X := X) (ι R j) =
      MonoidAlgebra.single (FreeMonoid.of j) 1 := by
    simp [equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  simp only [freeWord, map_mul, AlgEquiv.apply_symm_apply, hj, MonoidAlgebra.single_mul_single,
    one_mul]

variable (R)

/-- The *left Fox derivative* `∂/∂xᵢ` on `FreeAlgebra R X`, mapping `1 ↦ 0` and
`w · ι R j ↦ if i = j then w else 0` (`R`-linearly). -/
noncomputable def leftFoxDeriv [DecidableEq X] (i : X) : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm.toLinearMap.comp
    ((Finsupp.linearCombination R fun w : FreeMonoid X ↦
      match (FreeMonoid.toList w).reverse with
      | [] => (0 : MonoidAlgebra R (FreeMonoid X))
      | j :: rest =>
        if i = j then MonoidAlgebra.single (FreeMonoid.ofList rest.reverse) 1 else 0).comp
      ((MonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp
        (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toLinearMap))

variable {R}

private lemma leftFoxDeriv_freeWord [DecidableEq X] (i : X) (w : FreeMonoid X) :
    leftFoxDeriv R i (freeWord w) =
      (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm
        (match (FreeMonoid.toList w).reverse with
         | [] => 0
         | j :: rest =>
           if i = j then MonoidAlgebra.single (FreeMonoid.ofList rest.reverse) 1 else 0) := by
  simp only [leftFoxDeriv, freeWord, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, LinearEquiv.coe_toLinearMap]
  have hc : (MonoidAlgebra.coeffLinearEquiv R) (MonoidAlgebra.single w (1 : R)) =
      Finsupp.single w (1 : R) := rfl
  rw [hc, Finsupp.linearCombination_single, one_smul]

@[simp] theorem leftFoxDeriv_one [DecidableEq X] (i : X) :
    leftFoxDeriv R i (1 : FreeAlgebra R X) = 0 := by
  rw [← freeWord_one, leftFoxDeriv_freeWord]; simp

@[simp] theorem leftFoxDeriv_algebraMap [DecidableEq X] (i : X) (r : R) :
    leftFoxDeriv R i (algebraMap R (FreeAlgebra R X) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, leftFoxDeriv_one, smul_zero]

@[simp] theorem leftFoxDeriv_mul_ι [DecidableEq X] (i j : X) (f : FreeAlgebra R X) :
    leftFoxDeriv R i (f * ι R j) = if i = j then f else 0 := by
  let g := equivMonoidAlgebraFreeMonoid (R := R) (X := X) f
  have hf : f = equivMonoidAlgebraFreeMonoid.symm g :=
    (equivMonoidAlgebraFreeMonoid.symm_apply_apply f).symm
  rw [hf]
  induction g using MonoidAlgebra.induction_on with
  | of w =>
    change leftFoxDeriv R i (freeWord w * ι R j) = if i = j then freeWord w else 0
    rw [freeWord_mul_ι, leftFoxDeriv_freeWord]
    change (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm
      (match ((FreeMonoid.toList w) ++ [j]).reverse with
        | [] => 0
        | k :: rest =>
          if i = k then MonoidAlgebra.single (FreeMonoid.ofList rest.reverse) 1 else 0) = _
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.reverse_reverse]
    split_ifs <;> simp [FreeMonoid.ofList_toList, freeWord]
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]; split_ifs <;> simp
  | smul r a ha =>
    simp only [map_smul, smul_mul_assoc, ha]
    split_ifs <;> simp

@[simp] theorem leftFoxDeriv_ι [DecidableEq X] (i j : X) :
    leftFoxDeriv R i (ι R j) = if i = j then 1 else 0 := by
  simpa using leftFoxDeriv_mul_ι i j (1 : FreeAlgebra R X)

private lemma algebraMapInv_ι (j : X) :
    algebraMapInv (ι R j) = (0 : R) := by
  simp [algebraMapInv]

/-- Leibniz rule for the left Fox derivative: `∂ᵢ(f g) = (∂ᵢ f) · ε(g) + f · (∂ᵢ g)`. -/
theorem leftFoxDeriv_mul [DecidableEq X] (i : X) (f g : FreeAlgebra R X) :
    leftFoxDeriv R i (f * g) =
      leftFoxDeriv R i f * algebraMap R (FreeAlgebra R X) (algebraMapInv g) +
        f * leftFoxDeriv R i g := by
  induction g using FreeAlgebra.induction generalizing f with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 j => simp [algebraMapInv_ι]
  | add a b ha hb => simp [mul_add, map_add, ha, hb, add_add_add_comm]
  | mul a b ha hb =>
    rw [← mul_assoc, hb (f * a), ha f, hb a, map_mul, mul_add, add_mul, map_mul]
    simp only [mul_assoc, add_assoc]

/-- **Fundamental identity of Fox calculus**: `f = algebraMap (ε f) + ∑ i, ∂ᵢf * ι R i`. -/
theorem eq_algebraMapInv_add_sum_leftFoxDeriv_mul [DecidableEq X] [Fintype X]
    (f : FreeAlgebra R X) :
    f = algebraMap R (FreeAlgebra R X) (algebraMapInv f) +
      ∑ i : X, leftFoxDeriv R i f * ι R i := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp [algebraMapInv_ι, Finset.sum_ite_eq']
  | add a b ha hb =>
    simp only [map_add, Finset.sum_add_distrib, add_mul]
    conv_lhs => rw [ha, hb]
    rw [add_add_add_comm]
  | mul a b ha hb =>
    simp only [map_mul, leftFoxDeriv_mul, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ i : X, leftFoxDeriv R i a * algebraMap R (FreeAlgebra R X) (algebraMapInv b) *
        ι R i) = (∑ i : X, leftFoxDeriv R i a * ι R i) *
        algebraMap R (FreeAlgebra R X) (algebraMapInv b) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, mul_assoc, Algebra.commutes]
    have h2 : (∑ i : X, a * leftFoxDeriv R i b * ι R i) =
        a * ∑ i : X, leftFoxDeriv R i b * ι R i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    rw [h1, h2]
    calc a * b = a * (algebraMap R _ (algebraMapInv b) + ∑ i : X, leftFoxDeriv R i b * ι R i) := by
            conv_lhs => rw [hb]
      _ = (algebraMap R _ (algebraMapInv a) + ∑ i : X, leftFoxDeriv R i a * ι R i) *
            algebraMap R _ (algebraMapInv b) + a * ∑ i : X, leftFoxDeriv R i b * ι R i := by
            rw [mul_add, ← ha]
      _ = _ := by rw [add_mul, add_assoc]

theorem eq_sum_leftFoxDeriv_mul_of_algebraMapInv_eq_zero [DecidableEq X] [Fintype X]
    {f : FreeAlgebra R X} (hf : algebraMapInv f = 0) :
    f = ∑ i : X, leftFoxDeriv R i f * ι R i := by
  simpa [hf] using eq_algebraMapInv_add_sum_leftFoxDeriv_mul f

/-- Uniqueness of right-generator decompositions `∑ i, g i * ι R i`. -/
theorem sum_mul_iota_injective [Fintype X] {g h : X → FreeAlgebra R X}
    (heq : ∑ i : X, g i * ι R i = ∑ i : X, h i * ι R i) : g = h := by
  classical
  ext1 j; have := congrArg (leftFoxDeriv R j) heq; simpa [map_sum] using this

/-- **Chain rule** for left Fox derivatives under augmentation-preserving `R`-algebra maps. -/
theorem leftFoxDeriv_comp [DecidableEq X] [Fintype X] {Y : Type*} [DecidableEq Y]
    (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y)
    (hφ : ∀ x : X, algebraMapInv (φ (ι R x)) = 0) (f : FreeAlgebra R X) (j : Y) :
    leftFoxDeriv R j (φ f) = ∑ i : X, φ (leftFoxDeriv R i f) * leftFoxDeriv R j (φ (ι R i)) := by
  conv_lhs => rw [eq_algebraMapInv_add_sum_leftFoxDeriv_mul f]
  simp only [map_add, AlgHom.commutes, map_sum, map_mul, leftFoxDeriv_algebraMap, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [leftFoxDeriv_mul, hφ i, map_zero, mul_zero, zero_add]

/-- The **Fox Jacobian matrix** of an endomorphism of `FreeAlgebra R X`. -/
noncomputable def jacobian [DecidableEq X] (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R X) :
    Matrix X X (FreeAlgebra R X) :=
  Matrix.of fun i j ↦ leftFoxDeriv R j (φ (ι R i))

@[simp] theorem jacobian_apply [DecidableEq X] (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R X)
    (i j : X) : jacobian φ i j = leftFoxDeriv R j (φ (ι R i)) := rfl

theorem jacobian_comp [DecidableEq X] [Fintype X] (φ ψ : FreeAlgebra R X →ₐ[R] FreeAlgebra R X)
    (hφ : ∀ x : X, algebraMapInv (φ (ι R x)) = 0) :
    jacobian (φ.comp ψ) = φ.mapMatrix (jacobian ψ) * jacobian φ := by
  ext i j
  simp only [jacobian_apply, AlgHom.comp_apply, Matrix.mul_apply, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  exact leftFoxDeriv_comp φ hφ (ψ (ι R i)) j

end LeftFoxDeriv

end FreeAlgebra

namespace FreeLieAlgebra

section ToFreeAlgebra

variable (R : Type*) (X : Type*) [CommRing R]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Canonical Lie algebra embedding `FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X`. -/
noncomputable def toFreeAlgebra : FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X :=
  FreeLieAlgebra.lift R (FreeAlgebra.ι R)

variable {R X}

@[simp] theorem toFreeAlgebra_of (x : X) : toFreeAlgebra R X (of R x) = FreeAlgebra.ι R x :=
  FreeLieAlgebra.lift_of_apply _ x

theorem toFreeAlgebra_lie (u v : FreeLieAlgebra R X) :
    toFreeAlgebra R X ⁅u, v⁆ =
      toFreeAlgebra R X u * toFreeAlgebra R X v - toFreeAlgebra R X v * toFreeAlgebra R X u :=
  LieHom.map_lie _ u v

theorem toFreeAlgebra_eq_universalEnvelopingEquivFreeAlgebra_comp_ι :
    toFreeAlgebra R X =
      (universalEnvelopingEquivFreeAlgebra R X).toAlgHom.toLieHom.comp
        (UniversalEnvelopingAlgebra.ι R) := by
  apply hom_ext; intro x; simp

@[simp] theorem algebraMapInv_toFreeAlgebra (u : FreeLieAlgebra R X) :
    FreeAlgebra.algebraMapInv (toFreeAlgebra R X u) = 0 := by
  have hcomp : FreeAlgebra.algebraMapInv.toLieHom.comp (toFreeAlgebra R X) = 0 := by
    apply hom_ext; intro x; simp [FreeAlgebra.algebraMapInv_ι]
  exact DFunLike.congr_fun hcomp u

theorem toFreeAlgebra_eq_sum_leftFoxDeriv_mul [DecidableEq X] [Fintype X]
    (u : FreeLieAlgebra R X) :
    toFreeAlgebra R X u =
      ∑ i : X, FreeAlgebra.leftFoxDeriv R i (toFreeAlgebra R X u) * FreeAlgebra.ι R i :=
  FreeAlgebra.eq_sum_leftFoxDeriv_mul_of_algebraMapInv_eq_zero (algebraMapInv_toFreeAlgebra u)

theorem leftFoxDeriv_toFreeAlgebra_lie [DecidableEq X] (i : X) (u v : FreeLieAlgebra R X) :
    FreeAlgebra.leftFoxDeriv R i (toFreeAlgebra R X ⁅u, v⁆) =
      toFreeAlgebra R X u * FreeAlgebra.leftFoxDeriv R i (toFreeAlgebra R X v) -
        toFreeAlgebra R X v * FreeAlgebra.leftFoxDeriv R i (toFreeAlgebra R X u) := by
  rw [toFreeAlgebra_lie, map_sub, FreeAlgebra.leftFoxDeriv_mul, FreeAlgebra.leftFoxDeriv_mul]
  simp [algebraMapInv_toFreeAlgebra]

end ToFreeAlgebra

end FreeLieAlgebra
