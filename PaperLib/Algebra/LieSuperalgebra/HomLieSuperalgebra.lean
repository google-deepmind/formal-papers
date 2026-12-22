module

public import PaperLib.Algebra.Superalgebra.Basic
public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.HomAlgebra.Basic

/-!
# Hom-Superalgebras, Hom-Lie Superalgebras, and Hom-Malcev Superalgebras

Foundational theory of multiplicative Hom-superalgebras, Hom-Lie superalgebras (Ammar and
Makhlouf, 2010), and Hom-Malcev superalgebras (Abdaoui, Ammar, and Makhlouf; Nan, Wang, and
Zhang, 2014) over commutative rings, built on internally `ZMod 2`-graded modules (superspaces)
and multiplicative Hom-algebras:

1. **Hom-superalgebras and super anticommutativity**: `HomSuperalgebra` equipping an internally
   `ZMod 2`-graded `R`-module `(M, ℳ)` with an even `R`-bilinear multiplication `mul` and an even
   multiplicative `R`-linear twisting map `twist` (bridging to `HomAlgebra` via
   `HomSuperalgebra.toHomAlgebra`), together with graded skew-symmetry `IsSuperAnticommutative`.
2. **The Hom-super-Jacobian**: `Superalgebra.homSuperJacobian`, its grading closure, twist
   commutation, `R`-multilinearity, and graded skew-symmetry under `IsSuperAnticommutative`.
3. **Hom-Lie and Hom-Malcev superalgebras**: `HomLieSuperalgebra`, `HomMalcevSuperalgebra`,
   canonical embeddings `LieSuperalgebra.toHomLieSuperalgebra` and
   `HomLieSuperalgebra.toHomMalcevSuperalgebra`, and the alternative Hom-Malcev super-identity
   `Superalgebra.SatisfiesHomMalcevAltIdentity`.
4. **Affine `(1 | 1)`-dimensional example**: an explicit non-abelian `(1 | 1)`-dimensional Hom-Lie
   and Hom-Malcev superalgebra on `R × R` with nonzero even and odd sectors and a non-identity
   twisting map.

## Main declarations

- `HomSuperalgebra`, `HomSuperalgebra.toHomAlgebra`, `Superalgebra.IsSuperAnticommutative`
- `Superalgebra.homSuperJacobian`, `Superalgebra.homSuperJacobian_mem`,
  `Superalgebra.map_twist_homSuperJacobian`, `Superalgebra.homSuperJacobian_skew_left`,
  `Superalgebra.homSuperJacobian_skew_right`, `Superalgebra.homSuperJacobian_cycle_left`
- `HomLieSuperalgebra`, `HomMalcevSuperalgebra`, `LieSuperalgebra.toHomLieSuperalgebra`,
  `HomLieSuperalgebra.toHomMalcevSuperalgebra`
- `Superalgebra.SatisfiesHomMalcevAltIdentity`
- `Superalgebra.affineHomSuperalgebra`, `Superalgebra.affineHomLieSuperalgebra`,
  `Superalgebra.affineHomMalcevSuperalgebra`

## References

* Sylvain Attan, Donatien Gaparayi, A. Nourou Issa, *Another super-identity equivalent to the
  Hom-Malcev super-identity*, arXiv:1708.03349 (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### 1. Multiplicative Hom-Superalgebras and Super Anticommutativity -/

/-- A *multiplicative Hom-superalgebra* over a commutative ring `R` on an internally `ZMod 2`-graded
`R`-module `(M, ℳ)` consists of an even `R`-bilinear multiplication `mul : M →ₗ[R] M →ₗ[R] M` and
an even `R`-linear twisting endomorphism `twist : M →ₗ[R] M` satisfying multiplicativity
`twist (mul x y) = mul (twist x) (twist y)`. -/
class HomSuperalgebra (R : Type u) {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] where
  /-- The `R`-bilinear multiplication `μ : M →ₗ[R] M →ₗ[R] M`. -/
  mul : M →ₗ[R] M →ₗ[R] M
  /-- Multiplication is even: `mul (ℳ i) (ℳ j) ⊆ ℳ (i + j)`. -/
  mul_mem_grading : ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → mul x y ∈ ℳ (i + j)
  /-- The twisting `R`-linear endomorphism `α : M →ₗ[R] M`. -/
  twist : M →ₗ[R] M
  /-- The twisting map is even: `twist (ℳ i) ⊆ ℳ i`. -/
  twist_mem_grading : ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → twist x ∈ ℳ i
  /-- Multiplicativity of the twisting map: `α (x * y) = α x * α y`. -/
  map_mul : ∀ x y : M, twist (mul x y) = mul (twist x) (twist y)

namespace HomSuperalgebra

section Basic
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]

/-- Forget the `ZMod 2`-grading to obtain the underlying multiplicative `HomAlgebra R M`. -/
def toHomAlgebra : HomAlgebra R M where
  twist := twist ℳ
  mul := mul ℳ
  map_mul' := map_mul

/-- Definitional unfolding of `(HomSuperalgebra.toHomAlgebra ℳ).twist`. -/
@[simp, grind =]
theorem toHomAlgebra_twist : (toHomAlgebra ℳ).twist = twist ℳ := rfl

/-- Definitional unfolding of `(HomSuperalgebra.toHomAlgebra ℳ).mul`. -/
@[simp, grind =]
theorem toHomAlgebra_mul : (toHomAlgebra ℳ).mul = mul ℳ := rfl

/-- Multiplication in a `HomSuperalgebra` is an even (`0`-homogeneous) bilinear map. -/
theorem isHomogeneousBilinearMap_mul : Superalgebra.IsHomogeneousBilinearMap ℳ 0 (mul ℳ) := by
  intro i j x y hx hy
  rw [add_zero]
  exact mul_mem_grading hx hy

/-- The twisting endomorphism of a `HomSuperalgebra` is an even (`0`-homogeneous) linear map. -/
theorem isHomogeneous_twist : LinearMap.IsHomogeneous (twist ℳ) ℳ ℳ 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero]
    exact twist_mem_grading hx

/-- Applying `twist` twice preserves every homogeneous submodule `ℳ i`. -/
theorem twist_twist_mem {i : ZMod 2} {x : M} (hx : x ∈ ℳ i) :
    twist ℳ (twist ℳ x) ∈ ℳ i :=
  twist_mem_grading (twist_mem_grading hx)

/-- The second iterate `α²` of the twisting map is multiplicative. -/
theorem map_twist_twist_mul (x y : M) :
    twist ℳ (twist ℳ (mul ℳ x y)) = mul ℳ (twist ℳ (twist ℳ x)) (twist ℳ (twist ℳ y)) := by
  rw [map_mul, map_mul]

end Basic

end HomSuperalgebra

namespace Superalgebra

/-- A multiplicative Hom-superalgebra `(M, ℳ)` is *super anticommutative* (graded skew-symmetric)
if `mul x y = -(koszulSign i j • mul y x)` for all `x ∈ ℳ i` and `y ∈ ℳ j`. -/
class IsSuperAnticommutative (R : Type u) {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ] : Prop where
  /-- Graded skew-symmetry: `x * y = -((-1) ^ (i * j) • (y * x))` for `x ∈ ℳ i`, `y ∈ ℳ j`. -/
  mul_skew : ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j →
    HomSuperalgebra.mul ℳ x y = -(koszulSign i j • HomSuperalgebra.mul ℳ y x)

section SuperAnticommutative
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]
variable [IsSuperAnticommutative R ℳ]

/-- Swapping arguments in `HomSuperalgebra.mul` and scaling by `koszulSign i j` negates the
product. -/
theorem IsSuperAnticommutative.mul_swap {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    koszulSign i j • HomSuperalgebra.mul ℳ y x = -HomSuperalgebra.mul ℳ x y := by
  rw [IsSuperAnticommutative.mul_skew hx hy, neg_neg]

/-- An even element `x ∈ ℳ 0` anticommutes with every element `y : M`. -/
theorem IsSuperAnticommutative.mul_skew_of_mem_zero_left {x : M} (hx : x ∈ ℳ 0) (y : M) :
    HomSuperalgebra.mul ℳ x y = -HomSuperalgebra.mul ℳ y x := by
  have hhom : ∀ {j : ZMod 2} {z : M}, z ∈ ℳ j →
      HomSuperalgebra.mul ℳ x z = -HomSuperalgebra.mul ℳ z x := fun hz ↦ by
    rw [IsSuperAnticommutative.mul_skew hx hz, koszulSign_zero_left, one_smul]
  rw [← proj_zero_add_proj_one ℳ y, map_add, map_add, LinearMap.add_apply,
    hhom (proj_mem ℳ 0 y), hhom (proj_mem ℳ 1 y), neg_add]

/-- Every element `x : M` anticommutes with an even element `y ∈ ℳ 0`. -/
theorem IsSuperAnticommutative.mul_skew_of_mem_zero_right (x : M) {y : M} (hy : y ∈ ℳ 0) :
    HomSuperalgebra.mul ℳ x y = -HomSuperalgebra.mul ℳ y x := by
  rw [IsSuperAnticommutative.mul_skew_of_mem_zero_left ℳ hy x, neg_neg]

end SuperAnticommutative

/-! ### 2. The Hom-Super-Jacobian and Its Algebraic Properties -/

section HomSuperJacobian
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]

/-- The *Hom-super-Jacobian* `J̃_M(x, y, z)` of elements `x, y, z` of parities `i, j, k : ZMod 2`:
`J̃_M(x, y, z) = (x * y) * α(z) + (-1) ^ (i * (j + k)) • ((y * z) * α(x)) +
(-1) ^ (k * (i + j)) • ((z * x) * α(y))`. -/
def homSuperJacobian (i j k : ZMod 2) (x y z : M) : M :=
  HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) +
    koszulSign i (j + k) •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ x) +
    koszulSign k (i + j) •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ z x) (HomSuperalgebra.twist ℳ y)

/-- Definitional unfolding of `homSuperJacobian`. -/
theorem homSuperJacobian_def (i j k : ZMod 2) (x y z : M) :
    homSuperJacobian ℳ i j k x y z =
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) +
        koszulSign i (j + k) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ x) +
        koszulSign k (i + j) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ z x) (HomSuperalgebra.twist ℳ y) := rfl

/-- Evaluation formula for `homSuperJacobian`. -/
theorem homSuperJacobian_apply (i j k : ZMod 2) (x y z : M) :
    homSuperJacobian ℳ i j k x y z =
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) +
        koszulSign i (j + k) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ x) +
        koszulSign k (i + j) •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ z x) (HomSuperalgebra.twist ℳ y) := rfl

omit [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ] in
private lemma units_smul_mem_submodule {i : ZMod 2} (u : ℤˣ) {v : M} (hv : v ∈ ℳ i) :
    u • v ∈ ℳ i := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hv, neg_mem hv]

/-- On homogeneous elements `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`, `homSuperJacobian ℳ i j k x y z`
belongs to `ℳ (i + j + k)`. -/
theorem homSuperJacobian_mem {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ i j k x y z ∈ ℳ (i + j + k) := by
  rw [homSuperJacobian_apply]
  have h1 : HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) ∈
      ℳ (i + j + k) :=
    HomSuperalgebra.mul_mem_grading (HomSuperalgebra.mul_mem_grading hx hy)
      (HomSuperalgebra.twist_mem_grading hz)
  have h2 : koszulSign i (j + k) •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ x) ∈
      ℳ (i + j + k) := by
    have hm : HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ x) ∈
        ℳ (j + k + i) :=
      HomSuperalgebra.mul_mem_grading (HomSuperalgebra.mul_mem_grading hy hz)
        (HomSuperalgebra.twist_mem_grading hx)
    rw [show j + k + i = i + j + k by ring] at hm
    exact units_smul_mem_submodule ℳ _ hm
  have h3 : koszulSign k (i + j) •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ z x) (HomSuperalgebra.twist ℳ y) ∈
      ℳ (i + j + k) := by
    have hm : HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ z x) (HomSuperalgebra.twist ℳ y) ∈
        ℳ (k + i + j) :=
      HomSuperalgebra.mul_mem_grading (HomSuperalgebra.mul_mem_grading hz hx)
        (HomSuperalgebra.twist_mem_grading hy)
    rw [show k + i + j = i + j + k by ring] at hm
    exact units_smul_mem_submodule ℳ _ hm
  exact add_mem (add_mem h1 h2) h3

private lemma map_units_smul_hom {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The twisting map commutes with `homSuperJacobian`. -/
theorem map_twist_homSuperJacobian (i j k : ZMod 2) (x y z : M) :
    HomSuperalgebra.twist ℳ (homSuperJacobian ℳ i j k x y z) =
      homSuperJacobian ℳ i j k (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ y)
        (HomSuperalgebra.twist ℳ z) := by
  simp only [homSuperJacobian_apply, map_add, map_units_smul_hom, HomSuperalgebra.map_mul]

/-- Left additivity of `homSuperJacobian` for fixed parities `i, j, k`. -/
theorem homSuperJacobian_add_left (i j k : ZMod 2) (x₁ x₂ y z : M) :
    homSuperJacobian ℳ i j k (x₁ + x₂) y z =
      homSuperJacobian ℳ i j k x₁ y z + homSuperJacobian ℳ i j k x₂ y z := by
  simp only [homSuperJacobian_apply, map_add, LinearMap.add_apply, smul_add]
  abel

/-- Middle additivity of `homSuperJacobian` for fixed parities `i, j, k`. -/
theorem homSuperJacobian_add_mid (i j k : ZMod 2) (x y₁ y₂ z : M) :
    homSuperJacobian ℳ i j k x (y₁ + y₂) z =
      homSuperJacobian ℳ i j k x y₁ z + homSuperJacobian ℳ i j k x y₂ z := by
  simp only [homSuperJacobian_apply, map_add, LinearMap.add_apply, smul_add]
  abel

/-- Right additivity of `homSuperJacobian` for fixed parities `i, j, k`. -/
theorem homSuperJacobian_add_right (i j k : ZMod 2) (x y z₁ z₂ : M) :
    homSuperJacobian ℳ i j k x y (z₁ + z₂) =
      homSuperJacobian ℳ i j k x y z₁ + homSuperJacobian ℳ i j k x y z₂ := by
  simp only [homSuperJacobian_apply, map_add, LinearMap.add_apply, smul_add]
  abel

/-- Vanishing of `homSuperJacobian` when the first argument is `0`. -/
theorem homSuperJacobian_zero_left (i j k : ZMod 2) (y z : M) :
    homSuperJacobian ℳ i j k 0 y z = 0 := by
  simp [homSuperJacobian_apply]

/-- Vanishing of `homSuperJacobian` when the second argument is `0`. -/
theorem homSuperJacobian_zero_mid (i j k : ZMod 2) (x z : M) :
    homSuperJacobian ℳ i j k x 0 z = 0 := by
  simp [homSuperJacobian_apply]

/-- Vanishing of `homSuperJacobian` when the third argument is `0`. -/
theorem homSuperJacobian_zero_right (i j k : ZMod 2) (x y : M) :
    homSuperJacobian ℳ i j k x y 0 = 0 := by
  simp [homSuperJacobian_apply]

/-- Left negation law for `homSuperJacobian`. -/
theorem homSuperJacobian_neg_left (i j k : ZMod 2) (x y z : M) :
    homSuperJacobian ℳ i j k (-x) y z = -homSuperJacobian ℳ i j k x y z := by
  simp only [homSuperJacobian_apply, map_neg, LinearMap.neg_apply, smul_neg]
  abel

/-- Middle negation law for `homSuperJacobian`. -/
theorem homSuperJacobian_neg_mid (i j k : ZMod 2) (x y z : M) :
    homSuperJacobian ℳ i j k x (-y) z = -homSuperJacobian ℳ i j k x y z := by
  simp only [homSuperJacobian_apply, map_neg, LinearMap.neg_apply, smul_neg]
  abel

/-- Right negation law for `homSuperJacobian`. -/
theorem homSuperJacobian_neg_right (i j k : ZMod 2) (x y z : M) :
    homSuperJacobian ℳ i j k x y (-z) = -homSuperJacobian ℳ i j k x y z := by
  simp only [homSuperJacobian_apply, map_neg, LinearMap.neg_apply, smul_neg]
  abel

/-- Left `R`-linearity of `homSuperJacobian`. -/
theorem homSuperJacobian_smul_left (i j k : ZMod 2) (r : R) (x y z : M) :
    homSuperJacobian ℳ i j k (r • x) y z = r • homSuperJacobian ℳ i j k x y z := by
  simp only [homSuperJacobian_apply, map_smul, LinearMap.smul_apply, smul_add,
    smul_comm (_ : ℤˣ) r]

/-- Middle `R`-linearity of `homSuperJacobian`. -/
theorem homSuperJacobian_smul_mid (i j k : ZMod 2) (r : R) (x y z : M) :
    homSuperJacobian ℳ i j k x (r • y) z = r • homSuperJacobian ℳ i j k x y z := by
  simp only [homSuperJacobian_apply, map_smul, LinearMap.smul_apply, smul_add,
    smul_comm (_ : ℤˣ) r]

/-- Right `R`-linearity of `homSuperJacobian`. -/
theorem homSuperJacobian_smul_right (i j k : ZMod 2) (r : R) (x y z : M) :
    homSuperJacobian ℳ i j k x y (r • z) = r • homSuperJacobian ℳ i j k x y z := by
  simp only [homSuperJacobian_apply, map_smul, LinearMap.smul_apply, smul_add,
    smul_comm (_ : ℤˣ) r]

end HomSuperJacobian

private lemma koszulSign_skew_aux1 (i j k : ZMod 2) :
    koszulSign i (j + k) * koszulSign j k = koszulSign i j * koszulSign k (j + i) := by
  revert i j k; decide

private lemma koszulSign_skew_aux2 (i j k : ZMod 2) :
    koszulSign k (i + j) * koszulSign k i = koszulSign i j * koszulSign j (i + k) := by
  revert i j k; decide

private lemma koszulSign_skew_right_aux1 (i j k : ZMod 2) :
    koszulSign i j = koszulSign j k * koszulSign j (i + k) := by
  revert i j k; decide

private lemma koszulSign_skew_right_aux2 (i j k : ZMod 2) :
    koszulSign i (j + k) * koszulSign j k = koszulSign j k * koszulSign i (k + j) := by
  revert i j k; decide

private lemma koszulSign_skew_right_aux3 (i j k : ZMod 2) :
    koszulSign k (i + j) * koszulSign k i = koszulSign j k := by
  revert i j k; decide

private lemma koszulSign_jacobi_aux1 (i j k : ZMod 2) :
    koszulSign i k * (koszulSign j i * koszulSign j (k + i)) = koszulSign k (i + j) := by
  revert i j k; decide

private lemma koszulSign_jacobi_aux2 (i j k : ZMod 2) :
    koszulSign i k * (koszulSign k j * koszulSign k (i + j)) = 1 := by
  revert i j k; decide

section HomSuperJacobianSkew
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]
variable [IsSuperAnticommutative R ℳ]

/-- Graded skew-symmetry of `homSuperJacobian` in its first two arguments:
`J̃(x, y, z) = -((-1) ^ (i * j) • J̃(y, x, z))` for `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
theorem homSuperJacobian_skew_left {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ i j k x y z =
      -(koszulSign i j • homSuperJacobian ℳ j i k y x z) := by
  rw [homSuperJacobian_apply, homSuperJacobian_apply, smul_add, smul_add, smul_smul, smul_smul,
    neg_add, neg_add]
  have h1 : HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) =
      -(koszulSign i j •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ y x) (HomSuperalgebra.twist ℳ z)) := by
    rw [IsSuperAnticommutative.mul_skew hx hy, map_neg, LinearMap.neg_apply,
      map_units_smul_hom, LinearMap.smul_apply]
  have h2 : koszulSign i (j + k) •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ x) =
      -((koszulSign i j * koszulSign k (j + i)) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ z y) (HomSuperalgebra.twist ℳ x)) := by
    rw [IsSuperAnticommutative.mul_skew hy hz, map_neg, LinearMap.neg_apply,
      map_units_smul_hom, LinearMap.smul_apply, smul_neg, smul_smul, koszulSign_skew_aux1]
  have h3 : koszulSign k (i + j) •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ z x) (HomSuperalgebra.twist ℳ y) =
      -((koszulSign i j * koszulSign j (i + k)) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ x z) (HomSuperalgebra.twist ℳ y)) := by
    rw [IsSuperAnticommutative.mul_skew hz hx, map_neg, LinearMap.neg_apply,
      map_units_smul_hom, LinearMap.smul_apply, smul_neg, smul_smul, koszulSign_skew_aux2]
  rw [h1, h2, h3]
  abel

/-- Graded skew-symmetry of `homSuperJacobian` in its last two arguments:
`J̃(x, y, z) = -((-1) ^ (j * k) • J̃(x, z, y))` for `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
theorem homSuperJacobian_skew_right {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ i j k x y z =
      -(koszulSign j k • homSuperJacobian ℳ i k j x z y) := by
  rw [homSuperJacobian_apply, homSuperJacobian_apply, smul_add, smul_add, smul_smul, smul_smul,
    neg_add, neg_add]
  have h1 : HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) =
      -((koszulSign j k * koszulSign j (i + k)) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ y x) (HomSuperalgebra.twist ℳ z)) := by
    rw [IsSuperAnticommutative.mul_skew hx hy, map_neg, LinearMap.neg_apply,
      map_units_smul_hom, LinearMap.smul_apply, koszulSign_skew_right_aux1]
  have h2 : koszulSign i (j + k) •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ x) =
      -((koszulSign j k * koszulSign i (k + j)) •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ z y) (HomSuperalgebra.twist ℳ x)) := by
    rw [IsSuperAnticommutative.mul_skew hy hz, map_neg, LinearMap.neg_apply,
      map_units_smul_hom, LinearMap.smul_apply, smul_neg, smul_smul, koszulSign_skew_right_aux2]
  have h3 : koszulSign k (i + j) •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ z x) (HomSuperalgebra.twist ℳ y) =
      -(koszulSign j k •
        HomSuperalgebra.mul ℳ (HomSuperalgebra.mul ℳ x z) (HomSuperalgebra.twist ℳ y)) := by
    rw [IsSuperAnticommutative.mul_skew hz hx, map_neg, LinearMap.neg_apply,
      map_units_smul_hom, LinearMap.smul_apply, smul_neg, smul_smul, koszulSign_skew_right_aux3]
  rw [h1, h2, h3]
  abel

/-- Left cyclic shift law for `homSuperJacobian`:
`J̃(x, y, z) = (-1) ^ (i * (j + k)) • J̃(y, z, x)` for `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
theorem homSuperJacobian_cycle_left {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ i j k x y z =
      koszulSign i (j + k) • homSuperJacobian ℳ j k i y z x := by
  rw [homSuperJacobian_skew_left ℳ hx hy hz, homSuperJacobian_skew_right ℳ hy hx hz,
    smul_neg, neg_neg, smul_smul, ← koszulSign_add_right]

/-- Right cyclic shift law for `homSuperJacobian`:
`J̃(x, y, z) = (-1) ^ (k * (i + j)) • J̃(z, x, y)` for `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
theorem homSuperJacobian_cycle_right {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ i j k x y z =
      koszulSign k (i + j) • homSuperJacobian ℳ k i j z x y := by
  have h := homSuperJacobian_cycle_left ℳ hz hx hy
  have h' := congrArg (fun v ↦ koszulSign k (i + j) • v) h
  simpa only [smul_smul, koszulSign_mul_self, one_smul] using h'.symm

/-- Graded skew-symmetry of `homSuperJacobian` swapping its outer arguments:
`J̃(x, y, z) = -(((-1) ^ (i * (j + k)) * (-1) ^ (j * k)) • J̃(z, y, x))`. -/
theorem homSuperJacobian_skew_outer {i j k : ZMod 2} {x y z : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    homSuperJacobian ℳ i j k x y z =
      -((koszulSign i (j + k) * koszulSign j k) • homSuperJacobian ℳ k j i z y x) := by
  rw [homSuperJacobian_cycle_left ℳ hx hy hz, homSuperJacobian_skew_left ℳ hy hz hx,
    smul_neg, smul_smul]

end HomSuperJacobianSkew

end Superalgebra

/-! ### 3. Hom-Lie Superalgebras and Hom-Malcev Superalgebras -/

/-- A *Hom-Lie superalgebra* over a commutative ring `R` on an internally `ZMod 2`-graded
`R`-module `(M, ℳ)` is a super anticommutative multiplicative Hom-superalgebra whose
Hom-super-Jacobian vanishes on all homogeneous triples. -/
class HomLieSuperalgebra (R : Type u) {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    extends HomSuperalgebra R ℳ, Superalgebra.IsSuperAnticommutative R ℳ where
  /-- The Hom-super-Jacobi identity: `J̃_M(x, y, z) = 0` for `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
  hom_jacobi : ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄,
    x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k → Superalgebra.homSuperJacobian ℳ i j k x y z = 0

/-- A *Hom-Malcev superalgebra* over a commutative ring `R` on an internally `ZMod 2`-graded
`R`-module `(M, ℳ)` is a super anticommutative multiplicative Hom-superalgebra satisfying the
Hom-Malcev super-identity
`2 • α²(t) * J̃(x, y, z) = J̃(α(t), α(x), y * z) + (-1) ^ (i * (j + k)) • J̃(α(t), α(y), z * x) +
(-1) ^ (k * (i + j)) • J̃(α(t), α(z), x * y)`
for all homogeneous elements `t ∈ ℳ l`, `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
class HomMalcevSuperalgebra (R : Type u) {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    extends HomSuperalgebra R ℳ, Superalgebra.IsSuperAnticommutative R ℳ where
  /-- The Hom-Malcev super-identity on homogeneous elements `t, x, y, z`. -/
  hom_malcev : ∀ ⦃l i j k : ZMod 2⦄ ⦃t x y z : M⦄,
    t ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      (2 : R) • HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ t))
          (Superalgebra.homSuperJacobian ℳ i j k x y z) =
        Superalgebra.homSuperJacobian ℳ l i (j + k)
            (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ y z) +
          Superalgebra.koszulSign i (j + k) •
            Superalgebra.homSuperJacobian ℳ l j (k + i)
              (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.mul ℳ z x) +
          Superalgebra.koszulSign k (i + j) •
            Superalgebra.homSuperJacobian ℳ l k (i + j)
              (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ x y)

/-- Every ordinary `LieSuperalgebra` is canonically a `HomLieSuperalgebra` with identity twist
`LinearMap.id`. -/
@[instance_reducible]
def LieSuperalgebra.toHomLieSuperalgebra {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] : HomLieSuperalgebra R ℒ where
  mul := LieSuperalgebra.bracket ℒ
  mul_mem_grading := LieSuperalgebra.bracket_mem_grading
  twist := LinearMap.id
  twist_mem_grading _ _ hx := hx
  map_mul _ _ := rfl
  mul_skew := LieSuperalgebra.bracket_skew
  hom_jacobi {i j k x y z} hx hy hz := by
    rw [Superalgebra.homSuperJacobian_apply]
    simp only [LinearMap.id_apply]
    have h1 := LieSuperalgebra.bracket_jacobi_cyclic ℒ hx hy hz
    have h2 := congrArg (fun v ↦ Superalgebra.koszulSign i k • v) h1
    simp only [smul_add, smul_zero, smul_smul, Superalgebra.koszulSign_mul_self, one_smul] at h2
    have s1 := LieSuperalgebra.bracket_skew hx (LieSuperalgebra.bracket_mem_grading hy hz)
    have s2 := LieSuperalgebra.bracket_skew hy (LieSuperalgebra.bracket_mem_grading hz hx)
    have s3 := LieSuperalgebra.bracket_skew hz (LieSuperalgebra.bracket_mem_grading hx hy)
    rw [s1, s2, s3] at h2
    simp only [smul_neg, smul_smul, mul_assoc, Superalgebra.koszulSign_jacobi_aux1,
      Superalgebra.koszulSign_jacobi_aux2, one_smul] at h2
    exact neg_eq_zero.mp (by
      simpa only [← neg_add, add_assoc, add_comm, add_left_comm] using h2)

/-- Every `HomLieSuperalgebra` is a `HomMalcevSuperalgebra` since its Hom-super-Jacobian
vanishes identically on homogeneous elements. -/
@[instance_reducible]
def HomLieSuperalgebra.toHomMalcevSuperalgebra {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    [HomLieSuperalgebra R ℳ] : HomMalcevSuperalgebra R ℳ where
  hom_malcev {l i j k t x y z} ht hx hy hz := by
    rw [HomLieSuperalgebra.hom_jacobi hx hy hz,
      HomLieSuperalgebra.hom_jacobi (HomSuperalgebra.twist_mem_grading ht)
        (HomSuperalgebra.twist_mem_grading hx) (HomSuperalgebra.mul_mem_grading hy hz),
      HomLieSuperalgebra.hom_jacobi (HomSuperalgebra.twist_mem_grading ht)
        (HomSuperalgebra.twist_mem_grading hy) (HomSuperalgebra.mul_mem_grading hz hx),
      HomLieSuperalgebra.hom_jacobi (HomSuperalgebra.twist_mem_grading ht)
        (HomSuperalgebra.twist_mem_grading hz) (HomSuperalgebra.mul_mem_grading hx hy)]
    simp

namespace Superalgebra

/-! ### 4. Alternative Hom-Malcev Super-Identity -/

section AltIdentity
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]

/-- Predicate asserting that a multiplicative Hom-superalgebra satisfies the alternative
Hom-Malcev super-identity of Abdaoui, Ammar, and Makhlouf:
`J̃(α(y), α(z), w * x) + (-1) ^ (j * k + l * (j + k)) • J̃(α(w), α(z), y * x) =
(-1) ^ (l * i) • (J̃(y, z, x) * α²(w)) + (-1) ^ (j * (k + l + i) + k * l) • (J̃(w, z, x) * α²(y))`
for all homogeneous `w ∈ ℳ l`, `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
def SatisfiesHomMalcevAltIdentity : Prop :=
  ∀ ⦃l i j k : ZMod 2⦄ ⦃w x y z : M⦄,
    w ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      homSuperJacobian ℳ j k (l + i)
          (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
        (koszulSign j k * koszulSign l (j + k)) •
          homSuperJacobian ℳ l k (j + i)
            (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ y x) =
      koszulSign l i •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k i y z x)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
        (koszulSign j (k + l + i) * koszulSign k l) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l k i w z x)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y))

/-- Definitional unfolding of `SatisfiesHomMalcevAltIdentity`. -/
theorem satisfiesHomMalcevAltIdentity_def :
    SatisfiesHomMalcevAltIdentity ℳ =
      ∀ ⦃l i j k : ZMod 2⦄ ⦃w x y z : M⦄,
        w ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          homSuperJacobian ℳ j k (l + i)
              (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
            (koszulSign j k * koszulSign l (j + k)) •
              homSuperJacobian ℳ l k (j + i)
                (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z)
                (HomSuperalgebra.mul ℳ y x) =
          koszulSign l i •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k i y z x)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
            (koszulSign j (k + l + i) * koszulSign k l) •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l k i w z x)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y)) := rfl

/-- Characterization of `SatisfiesHomMalcevAltIdentity`. -/
theorem satisfiesHomMalcevAltIdentity_iff :
    SatisfiesHomMalcevAltIdentity ℳ ↔
      ∀ (l i j k : ZMod 2) (w x y z : M),
        w ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          homSuperJacobian ℳ j k (l + i)
              (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ w x) +
            (koszulSign j k * koszulSign l (j + k)) •
              homSuperJacobian ℳ l k (j + i)
                (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ z)
                (HomSuperalgebra.mul ℳ y x) =
          koszulSign l i •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ j k i y z x)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
            (koszulSign j (k + l + i) * koszulSign k l) •
              HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l k i w z x)
                (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ y)) :=
  ⟨fun h _ _ _ _ _ _ _ _ hw hx hy hz ↦ h hw hx hy hz,
   fun h _ _ _ _ _ _ _ _ hw hx hy hz ↦ h _ _ _ _ _ _ _ _ hw hx hy hz⟩

end AltIdentity

end Superalgebra

/-! ### 5. A `(1 | 1)`-Dimensional Affine Hom-Lie and Hom-Malcev Superalgebra -/

namespace Superalgebra

section AffineExample
variable (R : Type u) [CommRing R]

/-- Even-odd action multiplication on `R × R`: `(a, b) * (c, d) = (0, a * d - b * c)`. -/
def affineSuperMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (0, x.1 * y.2 - x.2 * y.1))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul, sub_add_sub_comm])
    (fun r x y ↦ by ext <;> simp [mul_assoc, mul_sub])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add, sub_add_sub_comm])
    (fun r x y ↦ by ext <;> simp [mul_left_comm, mul_sub])

/-- Pointwise evaluation of `affineSuperMul`. -/
@[simp, grind =]
theorem affineSuperMul_apply (x y : R × R) :
    affineSuperMul R x y = (0, x.1 * y.2 - x.2 * y.1) := rfl

/-- Twisting map on `R × R` scaling the odd coordinate by `c : R`: `α(a, b) = (a, c * b)`. -/
def affineSuperTwist (c : R) : (R × R) →ₗ[R] (R × R) where
  toFun x := (x.1, c * x.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' r x := by ext <;> simp [mul_left_comm]

/-- Pointwise evaluation of `affineSuperTwist`. -/
@[simp, grind =]
theorem affineSuperTwist_apply (c : R) (x : R × R) :
    affineSuperTwist R c x = (x.1, c * x.2) := rfl

/-- Multiplicative Hom-superalgebra structure on `R × R` with `prodGrading R R R` and twist
`affineSuperTwist R c`. -/
@[instance_reducible]
def affineHomSuperalgebra (c : R) : HomSuperalgebra R (prodGrading R R R) where
  mul := affineSuperMul R
  mul_mem_grading {i j x y} hx hy := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all [mem_prodGrading_zero_iff, mem_prodGrading_one_iff]
  twist := affineSuperTwist R c
  twist_mem_grading {i x} hx := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      simp_all [mem_prodGrading_zero_iff, mem_prodGrading_one_iff]
  map_mul x y := by
    ext <;> simp [mul_sub, mul_left_comm, mul_assoc]

/-- `affineHomSuperalgebra R c` is a `HomLieSuperalgebra`. -/
@[instance_reducible]
def affineHomLieSuperalgebra (c : R) :
    @HomLieSuperalgebra R (R × R) _ _ _ (prodGrading R R R) _ where
  toHomSuperalgebra := affineHomSuperalgebra R c
  mul_skew {i j x y} hx hy := by
    change affineSuperMul R x y = -(koszulSign i j • affineSuperMul R y x)
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all [mem_prodGrading_zero_iff, mem_prodGrading_one_iff, Prod.ext_iff] <;>
      ring
  hom_jacobi {i j k x y z} hx hy hz := by
    rw [homSuperJacobian_apply]
    change affineSuperMul R (affineSuperMul R x y) (affineSuperTwist R c z) +
      koszulSign i (j + k) • affineSuperMul R (affineSuperMul R y z) (affineSuperTwist R c x) +
      koszulSign k (i + j) • affineSuperMul R (affineSuperMul R z x) (affineSuperTwist R c y) = 0
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      simp_all [mem_prodGrading_zero_iff, mem_prodGrading_one_iff, Prod.ext_iff] <;>
      ring

/-- `affineHomSuperalgebra R c` is a `HomMalcevSuperalgebra`. -/
@[instance_reducible]
def affineHomMalcevSuperalgebra (c : R) :
    @HomMalcevSuperalgebra R (R × R) _ _ _ (prodGrading R R R) _ :=
  @HomLieSuperalgebra.toHomMalcevSuperalgebra R (R × R) _ _ _ (prodGrading R R R) _
    (affineHomLieSuperalgebra R c)

/-- Over any nontrivial commutative ring `R`, `affineHomSuperalgebra R c` has a nonzero product
between its even generator `(1, 0)` and odd generator `(0, 1)`. -/
theorem affineSuperMul_even_odd_ne_zero [Nontrivial R] :
    affineSuperMul R (1, 0) (0, 1) ≠ 0 := by
  simp [Prod.ext_iff]

/-- Over a characteristic-zero ring `R`, `affineSuperTwist R 2` is not the identity map. -/
theorem affineSuperTwist_two_ne_id [CharZero R] :
    affineSuperTwist R 2 ≠ LinearMap.id := by
  intro h
  have h1 := LinearMap.congr_fun h (0, 1)
  simp [Prod.ext_iff] at h1

end AffineExample

end Superalgebra
