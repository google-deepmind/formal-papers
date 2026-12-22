module

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod

/-!
# Bihyperbolic Algebras, Standard Units, Conjugations, and Idempotent Splitting

Commutative $4$-dimensional bihyperbolic algebra `Bihyperbolic R := SplitComplex (SplitComplex R)`
with canonical $R$-basis `(1, j₁, j₂, j₃)` ($j₁^2 = j₂^2 = j₃^2 = 1$, $j₁ j₂ = j₃$), three
principal $R$-algebra involutions (`conj₁`, `conj₂`, `conj₃`), degree-$4$ algebraic norm
`algNorm`, null-coordinate splitting `toNullCoordsAlgEquiv` and primitive orthogonal idempotents
when `2` is invertible, base-ring/algebra functoriality (`mapRingHom`, `mapAlgHom`), and
witnesses over `ℝ`, `ℤ`, and `ZMod 2`.

## Main declarations

- `Bihyperbolic`, `mk₄`, `j₁..j₃`, `coord₀..coord₃`, `ext₄`, `mk₄_mul`,
  `eq_add_smul_j₁_add_smul_j₂_add_smul_j₃`, `mk₄_eq_algebraMap_add`, `mk₄_eq_smul_add`,
  `j₁_notMem_range_algebraMap..j₃_notMem_range_algebraMap`, `basis`, `finrank_eq_four`,
  `conj₁..conj₃`, `algNorm`, `algebraMap_algNorm_eq_mul_conj`, `isUnit_iff_algNorm_isUnit`,
  `isUnit_iff_nullCoords`, `mem_nonZeroDivisors_iff_algNorm`, `toNullCoordsAlgHom`,
  `toNullCoordsAlgEquiv`, `unitsEquivProd`, `e₀..e₃`,
  `pow_eq_smul_e₀_add_smul_e₁_add_smul_e₂_add_smul_e₃`, `mapRingHom`, `mapAlgHom`,
  `isUnit_int_iff`, `bihyperbolic_real_witness`, `bihyperbolic_int_witness`,
  `bihyperbolic_zmod_two_witness`.

## References

* Gamaliel Cerda-Morales, *On Generalized Bihyperbolic Third-order Jacobsthal Polynomials*,
  arXiv:2404.05738 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section BihyperbolicDefs
/-- The commutative $4$-dimensional bihyperbolic algebra over $R$, realized as the iterated
split-complex quadratic algebra `SplitComplex (SplitComplex R)`. -/
abbrev Bihyperbolic (R : Type*) [Zero R] [One R] : Type _ := SplitComplex (SplitComplex R)
end BihyperbolicDefs

namespace Bihyperbolic

/-! ### 1. Constructors, canonical generators, and coordinate API -/

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Four-coordinate constructor `a₀ + a₁ j₁ + a₂ j₂ + a₃ j₃` in `Bihyperbolic R`. -/
def mk₄ (a₀ a₁ a₂ a₃ : R) : Bihyperbolic R := ⟨⟨a₀, a₁⟩, ⟨a₂, a₃⟩⟩

private lemma mk₄_def (a₀ a₁ a₂ a₃ : R) : mk₄ a₀ a₁ a₂ a₃ = ⟨⟨a₀, a₁⟩, ⟨a₂, a₃⟩⟩ := rfl

/-- First canonical hyperbolic unit `j₁ = ⟨ω, 0⟩` in `Bihyperbolic R`. -/
def j₁ : Bihyperbolic R := ⟨QuadraticAlgebra.omega, 0⟩

/-- Second canonical hyperbolic unit `j₂ = ⟨0, 1⟩` in `Bihyperbolic R`. -/
def j₂ : Bihyperbolic R := ⟨0, 1⟩

/-- Third canonical hyperbolic unit `j₃ = ⟨0, ω⟩` in `Bihyperbolic R`. -/
def j₃ : Bihyperbolic R := ⟨0, QuadraticAlgebra.omega⟩

lemma j₁_eq_mk₄ : (j₁ : Bihyperbolic R) = mk₄ 0 1 0 0 := rfl

lemma j₂_eq_mk₄ : (j₂ : Bihyperbolic R) = mk₄ 0 0 1 0 := rfl

lemma j₃_eq_mk₄ : (j₃ : Bihyperbolic R) = mk₄ 0 0 0 1 := rfl

@[simp, grind =] lemma mk₄_zero : (mk₄ 0 0 0 0 : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma mk₄_one : (mk₄ 1 0 0 0 : Bihyperbolic R) = 1 := rfl

/-- Zeroth $R$-linear coordinate projection `coord₀ (a₀ + a₁ j₁ + a₂ j₂ + a₃ j₃) = a₀`. -/
def coord₀ : Bihyperbolic R →ₗ[R] R where
  toFun z := z.re.re; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- First $R$-linear coordinate projection `coord₁ (a₀ + a₁ j₁ + a₂ j₂ + a₃ j₃) = a₁`. -/
def coord₁ : Bihyperbolic R →ₗ[R] R where
  toFun z := z.re.im; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Second $R$-linear coordinate projection `coord₂ (a₀ + a₁ j₁ + a₂ j₂ + a₃ j₃) = a₂`. -/
def coord₂ : Bihyperbolic R →ₗ[R] R where
  toFun z := z.im.re; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Third $R$-linear coordinate projection `coord₃ (a₀ + a₁ j₁ + a₂ j₂ + a₃ j₃) = a₃`. -/
def coord₃ : Bihyperbolic R →ₗ[R] R where
  toFun z := z.im.im; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma coord₀_def (z : Bihyperbolic R) : coord₀ z = z.re.re := rfl

private lemma coord₁_def (z : Bihyperbolic R) : coord₁ z = z.re.im := rfl

private lemma coord₂_def (z : Bihyperbolic R) : coord₂ z = z.im.re := rfl

private lemma coord₃_def (z : Bihyperbolic R) : coord₃ z = z.im.im := rfl

@[simp, grind =] lemma coord₀_mk₄ (a₀ a₁ a₂ a₃ : R) : coord₀ (mk₄ a₀ a₁ a₂ a₃) = a₀ := rfl

@[simp, grind =] lemma coord₁_mk₄ (a₀ a₁ a₂ a₃ : R) : coord₁ (mk₄ a₀ a₁ a₂ a₃) = a₁ := rfl

@[simp, grind =] lemma coord₂_mk₄ (a₀ a₁ a₂ a₃ : R) : coord₂ (mk₄ a₀ a₁ a₂ a₃) = a₂ := rfl

@[simp, grind =] lemma coord₃_mk₄ (a₀ a₁ a₂ a₃ : R) : coord₃ (mk₄ a₀ a₁ a₂ a₃) = a₃ := rfl

@[simp, grind =] lemma coord₀_one : coord₀ (1 : Bihyperbolic R) = 1 := rfl

@[simp, grind =] lemma coord₁_one : coord₁ (1 : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₂_one : coord₂ (1 : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₃_one : coord₃ (1 : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₀_j₁ : coord₀ (j₁ : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₁_j₁ : coord₁ (j₁ : Bihyperbolic R) = 1 := rfl

@[simp, grind =] lemma coord₂_j₁ : coord₂ (j₁ : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₃_j₁ : coord₃ (j₁ : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₀_j₂ : coord₀ (j₂ : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₁_j₂ : coord₁ (j₂ : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₂_j₂ : coord₂ (j₂ : Bihyperbolic R) = 1 := rfl

@[simp, grind =] lemma coord₃_j₂ : coord₃ (j₂ : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₀_j₃ : coord₀ (j₃ : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₁_j₃ : coord₁ (j₃ : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₂_j₃ : coord₂ (j₃ : Bihyperbolic R) = 0 := rfl

@[simp, grind =] lemma coord₃_j₃ : coord₃ (j₃ : Bihyperbolic R) = 1 := rfl

@[simp, grind =] lemma coord₀_algebraMap (r : R) :
    coord₀ (algebraMap R (Bihyperbolic R) r) = r := rfl

@[simp, grind =] lemma coord₁_algebraMap (r : R) :
    coord₁ (algebraMap R (Bihyperbolic R) r) = 0 := rfl

@[simp, grind =] lemma coord₂_algebraMap (r : R) :
    coord₂ (algebraMap R (Bihyperbolic R) r) = 0 := rfl

@[simp, grind =] lemma coord₃_algebraMap (r : R) :
    coord₃ (algebraMap R (Bihyperbolic R) r) = 0 := rfl

lemma algebraMap_eq_mk₄ (r : R) : algebraMap R (Bihyperbolic R) r = mk₄ r 0 0 0 := rfl

@[simp] lemma mk₄_eta (z : Bihyperbolic R) :
    mk₄ (coord₀ z) (coord₁ z) (coord₂ z) (coord₃ z) = z := rfl

/-- Four-coordinate extensionality for `Bihyperbolic R`. -/
@[ext] theorem ext₄ {z w : Bihyperbolic R} (h₀ : coord₀ z = coord₀ w) (h₁ : coord₁ z = coord₁ w)
    (h₂ : coord₂ z = coord₂ w) (h₃ : coord₃ z = coord₃ w) : z = w :=
  QuadraticAlgebra.ext (QuadraticAlgebra.ext h₀ h₁) (QuadraticAlgebra.ext h₂ h₃)

@[simp, grind =] lemma mk₄_add (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R) :
    mk₄ a₀ a₁ a₂ a₃ + mk₄ b₀ b₁ b₂ b₃ = mk₄ (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := rfl

@[simp, grind =] lemma mk₄_smul (r a₀ a₁ a₂ a₃ : R) :
    r • mk₄ a₀ a₁ a₂ a₃ = mk₄ (r * a₀) (r * a₁) (r * a₂) (r * a₃) := rfl

@[simp, grind =] lemma mk₄_mul (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R) :
    mk₄ a₀ a₁ a₂ a₃ * mk₄ b₀ b₁ b₂ b₃ =
      mk₄ (a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃) (a₀ * b₁ + a₁ * b₀ + a₂ * b₃ + a₃ * b₂)
        (a₀ * b₂ + a₁ * b₃ + a₂ * b₀ + a₃ * b₁) (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀) := by
  apply ext₄ <;> simp [coord₀_def, coord₁_def, coord₂_def, coord₃_def, mk₄_def] <;> ring

@[simp, grind =] lemma coord₀_mul (z w : Bihyperbolic R) : coord₀ (z * w) =
    coord₀ z * coord₀ w + coord₁ z * coord₁ w + coord₂ z * coord₂ w + coord₃ z * coord₃ w := by
  conv_lhs => rw [← mk₄_eta z, ← mk₄_eta w, mk₄_mul, coord₀_mk₄]

@[simp, grind =] lemma coord₁_mul (z w : Bihyperbolic R) : coord₁ (z * w) =
    coord₀ z * coord₁ w + coord₁ z * coord₀ w + coord₂ z * coord₃ w + coord₃ z * coord₂ w := by
  conv_lhs => rw [← mk₄_eta z, ← mk₄_eta w, mk₄_mul, coord₁_mk₄]

@[simp, grind =] lemma coord₂_mul (z w : Bihyperbolic R) : coord₂ (z * w) =
    coord₀ z * coord₂ w + coord₁ z * coord₃ w + coord₂ z * coord₀ w + coord₃ z * coord₁ w := by
  conv_lhs => rw [← mk₄_eta z, ← mk₄_eta w, mk₄_mul, coord₂_mk₄]

@[simp, grind =] lemma coord₃_mul (z w : Bihyperbolic R) : coord₃ (z * w) =
    coord₀ z * coord₃ w + coord₁ z * coord₂ w + coord₂ z * coord₁ w + coord₃ z * coord₀ w := by
  conv_lhs => rw [← mk₄_eta z, ← mk₄_eta w, mk₄_mul, coord₃_mk₄]

/-! ### 2. Basis decompositions, multiplication table, non-scalarity, and 4-element basis -/

/-- Canonical $R$-linear basis decomposition of `z : Bihyperbolic R`. -/
theorem eq_add_smul_j₁_add_smul_j₂_add_smul_j₃ (z : Bihyperbolic R) :
    z = coord₀ z • 1 + coord₁ z • j₁ + coord₂ z • j₂ + coord₃ z • j₃ := by ext <;> simp

/-- Presentation of `mk₄ a₀ a₁ a₂ a₃` via `algebraMap R (Bihyperbolic R)` and `j₁, j₂, j₃`. -/
theorem mk₄_eq_algebraMap_add (a₀ a₁ a₂ a₃ : R) :
    mk₄ a₀ a₁ a₂ a₃ = algebraMap R (Bihyperbolic R) a₀ + algebraMap R (Bihyperbolic R) a₁ * j₁ +
      algebraMap R (Bihyperbolic R) a₂ * j₂ + algebraMap R (Bihyperbolic R) a₃ * j₃ := by
  ext <;> simp

/-- Presentation of `mk₄ a₀ a₁ a₂ a₃` as an $R$-linear combination of `(1, j₁, j₂, j₃)`. -/
theorem mk₄_eq_smul_add (a₀ a₁ a₂ a₃ : R) :
    mk₄ a₀ a₁ a₂ a₃ = a₀ • 1 + a₁ • j₁ + a₂ • j₂ + a₃ • j₃ := by ext <;> simp

@[simp, grind =] lemma j₁_mul_j₁ : (j₁ : Bihyperbolic R) * j₁ = 1 := by ext <;> simp

@[simp, grind =] lemma j₁_sq : (j₁ : Bihyperbolic R) ^ 2 = 1 := by rw [sq, j₁_mul_j₁]

@[simp, grind =] lemma j₂_mul_j₂ : (j₂ : Bihyperbolic R) * j₂ = 1 := by ext <;> simp

@[simp, grind =] lemma j₂_sq : (j₂ : Bihyperbolic R) ^ 2 = 1 := by rw [sq, j₂_mul_j₂]

@[simp, grind =] lemma j₃_mul_j₃ : (j₃ : Bihyperbolic R) * j₃ = 1 := by ext <;> simp

@[simp, grind =] lemma j₃_sq : (j₃ : Bihyperbolic R) ^ 2 = 1 := by rw [sq, j₃_mul_j₃]

@[simp, grind =] lemma j₁_mul_j₂ : (j₁ : Bihyperbolic R) * j₂ = j₃ := by ext <;> simp

@[simp, grind =] lemma j₂_mul_j₁ : (j₂ : Bihyperbolic R) * j₁ = j₃ := by ext <;> simp

@[simp, grind =] lemma j₁_mul_j₃ : (j₁ : Bihyperbolic R) * j₃ = j₂ := by ext <;> simp

@[simp, grind =] lemma j₃_mul_j₁ : (j₃ : Bihyperbolic R) * j₁ = j₂ := by ext <;> simp

@[simp, grind =] lemma j₂_mul_j₃ : (j₂ : Bihyperbolic R) * j₃ = j₁ := by ext <;> simp

@[simp, grind =] lemma j₃_mul_j₂ : (j₃ : Bihyperbolic R) * j₂ = j₁ := by ext <;> simp

/-- The scalar map `algebraMap R (Bihyperbolic R)` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (Bihyperbolic R)) :=
  fun _ _ h ↦ by simpa using congrArg coord₀ h

/-- Over a nontrivial commutative semiring $R$, `j₁` does not lie in the image of $R$. -/
theorem j₁_notMem_range_algebraMap [Nontrivial R] :
    (j₁ : Bihyperbolic R) ∉ Set.range (algebraMap R (Bihyperbolic R)) := by
  rintro ⟨r, hr⟩; have h := congrArg coord₁ hr; simp at h

/-- Over a nontrivial commutative semiring $R$, `j₂` does not lie in the image of $R$. -/
theorem j₂_notMem_range_algebraMap [Nontrivial R] :
    (j₂ : Bihyperbolic R) ∉ Set.range (algebraMap R (Bihyperbolic R)) := by
  rintro ⟨r, hr⟩; have h := congrArg coord₂ hr; simp at h

/-- Over a nontrivial commutative semiring $R$, `j₃` does not lie in the image of $R$. -/
theorem j₃_notMem_range_algebraMap [Nontrivial R] :
    (j₃ : Bihyperbolic R) ∉ Set.range (algebraMap R (Bihyperbolic R)) := by
  rintro ⟨r, hr⟩; have h := congrArg coord₃ hr; simp at h

/-- Canonical $R$-linear equivalence between `Bihyperbolic R` and `Fin 4 → R`. -/
def linearEquivTuple : Bihyperbolic R ≃ₗ[R] (Fin 4 → R) where
  toFun z := ![coord₀ z, coord₁ z, coord₂ z, coord₃ z]
  invFun x := mk₄ (x 0) (x 1) (x 2) (x 3)
  left_inv _ := rfl
  right_inv x := by ext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_add' z w := by ext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_smul' r z := by ext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

@[simp] lemma linearEquivTuple_symm_apply (x : Fin 4 → R) :
    linearEquivTuple.symm x = mk₄ (x 0) (x 1) (x 2) (x 3) := rfl

/-- Standard four-element $R$-basis `(1, j₁, j₂, j₃)` of `Bihyperbolic R`. -/
noncomputable def basis : Module.Basis (Fin 4) R (Bihyperbolic R) := .ofEquivFun linearEquivTuple

@[simp] theorem basis_repr_apply (z : Bihyperbolic R) :
    (basis (R := R)).repr z = ![coord₀ z, coord₁ z, coord₂ z, coord₃ z] := rfl

@[simp] theorem basis_apply_zero : (basis (R := R)) 0 = 1 := by ext <;> simp [basis]

@[simp] theorem basis_apply_one : (basis (R := R)) 1 = j₁ := by ext <;> simp [basis]

@[simp] theorem basis_apply_two : (basis (R := R)) 2 = j₂ := by ext <;> simp [basis]

@[simp] theorem basis_apply_three : (basis (R := R)) 3 = j₃ := by ext <;> simp [basis]

instance : Module.Finite R (Bihyperbolic R) := .of_basis basis

instance : Module.Free R (Bihyperbolic R) := .of_basis basis

/-- The $R$-rank of `Bihyperbolic R` is `4`. -/
theorem rank_eq_four [StrongRankCondition R] :
    Module.rank R (Bihyperbolic R) = 4 := by simp [rank_eq_card_basis (basis (R := R))]

/-- The $R$-finrank of `Bihyperbolic R` is `4`. -/
theorem finrank_eq_four [StrongRankCondition R] :
    Module.finrank R (Bihyperbolic R) = 4 := by simp [Module.finrank, rank_eq_four]
end CommSemiring

/-! ### 3. Principal involutions, algebraic norm, and unit characterization over a ring -/

section CommRing
variable {R : Type*} [CommRing R]

@[simp, grind =] lemma mk₄_neg (a₀ a₁ a₂ a₃ : R) :
    -mk₄ a₀ a₁ a₂ a₃ = mk₄ (-a₀) (-a₁) (-a₂) (-a₃) := rfl

@[simp, grind =] lemma mk₄_sub (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R) :
    mk₄ a₀ a₁ a₂ a₃ - mk₄ b₀ b₁ b₂ b₃ = mk₄ (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) := rfl

/-- First principal bihyperbolic involution, negating `j₁` and `j₃`. -/
def conj₁ : Bihyperbolic R ≃ₐ[R] Bihyperbolic R where
  toFun z := mk₄ (coord₀ z) (-coord₁ z) (coord₂ z) (-coord₃ z)
  invFun z := mk₄ (coord₀ z) (-coord₁ z) (coord₂ z) (-coord₃ z)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp

/-- Second principal bihyperbolic involution, negating `j₂` and `j₃`. -/
def conj₂ : Bihyperbolic R ≃ₐ[R] Bihyperbolic R where
  toFun z := mk₄ (coord₀ z) (coord₁ z) (-coord₂ z) (-coord₃ z)
  invFun z := mk₄ (coord₀ z) (coord₁ z) (-coord₂ z) (-coord₃ z)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp

/-- Third principal bihyperbolic involution `conj₃ = conj₁.trans conj₂`, negating `j₁` and `j₂`. -/
def conj₃ : Bihyperbolic R ≃ₐ[R] Bihyperbolic R := conj₁.trans conj₂

lemma conj₃_def : (conj₃ : Bihyperbolic R ≃ₐ[R] Bihyperbolic R) = conj₁.trans conj₂ := rfl

@[simp, grind =] lemma coord₀_conj₁ (z : Bihyperbolic R) : coord₀ (conj₁ z) = coord₀ z := rfl

@[simp, grind =] lemma coord₁_conj₁ (z : Bihyperbolic R) : coord₁ (conj₁ z) = -coord₁ z := rfl

@[simp, grind =] lemma coord₂_conj₁ (z : Bihyperbolic R) : coord₂ (conj₁ z) = coord₂ z := rfl

@[simp, grind =] lemma coord₃_conj₁ (z : Bihyperbolic R) : coord₃ (conj₁ z) = -coord₃ z := rfl

@[simp, grind =] lemma coord₀_conj₂ (z : Bihyperbolic R) : coord₀ (conj₂ z) = coord₀ z := rfl

@[simp, grind =] lemma coord₁_conj₂ (z : Bihyperbolic R) : coord₁ (conj₂ z) = coord₁ z := rfl

@[simp, grind =] lemma coord₂_conj₂ (z : Bihyperbolic R) : coord₂ (conj₂ z) = -coord₂ z := rfl

@[simp, grind =] lemma coord₃_conj₂ (z : Bihyperbolic R) : coord₃ (conj₂ z) = -coord₃ z := rfl

@[simp, grind =] lemma coord₀_conj₃ (z : Bihyperbolic R) : coord₀ (conj₃ z) = coord₀ z := rfl

@[simp, grind =] lemma coord₁_conj₃ (z : Bihyperbolic R) : coord₁ (conj₃ z) = -coord₁ z := rfl

@[simp, grind =] lemma coord₂_conj₃ (z : Bihyperbolic R) : coord₂ (conj₃ z) = -coord₂ z := rfl

@[simp, grind =] lemma coord₃_conj₃ (z : Bihyperbolic R) :
    coord₃ (conj₃ z) = coord₃ z := by simp [conj₃_def]

@[simp, grind =] lemma conj₁_mk₄ (a₀ a₁ a₂ a₃ : R) :
    conj₁ (mk₄ a₀ a₁ a₂ a₃) = mk₄ a₀ (-a₁) a₂ (-a₃) := rfl

@[simp, grind =] lemma conj₂_mk₄ (a₀ a₁ a₂ a₃ : R) :
    conj₂ (mk₄ a₀ a₁ a₂ a₃) = mk₄ a₀ a₁ (-a₂) (-a₃) := rfl

@[simp, grind =] lemma conj₃_mk₄ (a₀ a₁ a₂ a₃ : R) :
    conj₃ (mk₄ a₀ a₁ a₂ a₃) = mk₄ a₀ (-a₁) (-a₂) a₃ := by ext <;> simp

@[simp] lemma conj₁_j₁ : conj₁ (j₁ : Bihyperbolic R) = -j₁ := by ext <;> simp

@[simp] lemma conj₁_j₂ : conj₁ (j₂ : Bihyperbolic R) = j₂ := by ext <;> simp

@[simp] lemma conj₁_j₃ : conj₁ (j₃ : Bihyperbolic R) = -j₃ := by ext <;> simp

@[simp] lemma conj₂_j₁ : conj₂ (j₁ : Bihyperbolic R) = j₁ := by ext <;> simp

@[simp] lemma conj₂_j₂ : conj₂ (j₂ : Bihyperbolic R) = -j₂ := by ext <;> simp

@[simp] lemma conj₂_j₃ : conj₂ (j₃ : Bihyperbolic R) = -j₃ := by ext <;> simp

@[simp] lemma conj₃_j₁ : conj₃ (j₁ : Bihyperbolic R) = -j₁ := by ext <;> simp

@[simp] lemma conj₃_j₂ : conj₃ (j₂ : Bihyperbolic R) = -j₂ := by ext <;> simp

@[simp] lemma conj₃_j₃ : conj₃ (j₃ : Bihyperbolic R) = j₃ := by ext <;> simp

@[simp] lemma conj₁_conj₁ (z : Bihyperbolic R) : conj₁ (conj₁ z) = z := by ext <;> simp

@[simp] lemma conj₂_conj₂ (z : Bihyperbolic R) : conj₂ (conj₂ z) = z := by ext <;> simp

@[simp] lemma conj₃_conj₃ (z : Bihyperbolic R) : conj₃ (conj₃ z) = z := by ext <;> simp

lemma conj₂_trans_conj₁ : (conj₂ (R := R)).trans conj₁ = conj₃ := by ext z <;> simp

/-- Degree-$4$ algebraic norm `N(z) = N_{S/R}(N_{B/S}(z))` on `Bihyperbolic R`. -/
def algNorm (z : Bihyperbolic R) : R := QuadraticAlgebra.norm (QuadraticAlgebra.norm z)

private lemma algNorm_def (z : Bihyperbolic R) :
    algNorm z = QuadraticAlgebra.norm (QuadraticAlgebra.norm z) := rfl

/-- Explicit polynomial formula for `algNorm` in the four coordinates. -/
@[simp, grind =] theorem algNorm_mk₄ (a₀ a₁ a₂ a₃ : R) : algNorm (mk₄ a₀ a₁ a₂ a₃) =
    (a₀ ^ 2 + a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) ^ 2 - 4 * (a₀ * a₁ - a₂ * a₃) ^ 2 := by
  rw [algNorm_def, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def]
  simp only [mk₄_def, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.im_mul, one_mul, zero_mul, add_zero]; ring

/-- Complete linear factorization of `algNorm z` into the four null-coordinate linear forms. -/
theorem algNorm_eq_factor (z : Bihyperbolic R) :
    algNorm z = (coord₀ z - coord₁ z - coord₂ z + coord₃ z) *
      (coord₀ z + coord₁ z - coord₂ z - coord₃ z) * (coord₀ z - coord₁ z + coord₂ z - coord₃ z) *
      (coord₀ z + coord₁ z + coord₂ z + coord₃ z) := by
  (conv_lhs => rw [← mk₄_eta z, algNorm_mk₄]); ring

/-- Galois-norm identity: `algebraMap R (Bihyperbolic R) (algNorm z)` equals the product over
the Klein-four group `{1, conj₁, conj₂, conj₃}`. -/
theorem algebraMap_algNorm_eq_mul_conj (z : Bihyperbolic R) :
    algebraMap R (Bihyperbolic R) (algNorm z) = z * conj₁ z * conj₂ z * conj₃ z := by
  (conv_lhs => rw [← mk₄_eta z, algNorm_mk₄, algebraMap_eq_mk₄]); ext <;> simp <;> ring

@[simp] theorem algNorm_zero :
    algNorm (0 : Bihyperbolic R) = 0 := by rw [← mk₄_zero, algNorm_mk₄]; ring

@[simp] theorem algNorm_one :
    algNorm (1 : Bihyperbolic R) = 1 := by rw [← mk₄_one, algNorm_mk₄]; ring

@[simp] theorem algNorm_mul (z w : Bihyperbolic R) :
    algNorm (z * w) = algNorm z * algNorm w := by simp only [algNorm_def, map_mul]

@[simp] theorem algNorm_pow (z : Bihyperbolic R) (n : ℕ) :
    algNorm (z ^ n) = algNorm z ^ n := by simp only [algNorm_def, map_pow]

@[simp] theorem algNorm_neg (z : Bihyperbolic R) :
    algNorm (-z) = algNorm z := by simp only [algNorm_def, QuadraticAlgebra.norm_neg]

@[simp] theorem algNorm_conj₁ (z : Bihyperbolic R) : algNorm (conj₁ z) = algNorm z := by
  rw [← mk₄_eta z, conj₁_mk₄]; simp only [algNorm_mk₄]; ring

@[simp] theorem algNorm_conj₂ (z : Bihyperbolic R) : algNorm (conj₂ z) = algNorm z := by
  rw [← mk₄_eta z, conj₂_mk₄]; simp only [algNorm_mk₄]; ring

@[simp] theorem algNorm_conj₃ (z : Bihyperbolic R) : algNorm (conj₃ z) = algNorm z := by
  rw [conj₃_def, AlgEquiv.trans_apply, algNorm_conj₂, algNorm_conj₁]

@[simp] theorem algNorm_algebraMap (r : R) : algNorm (algebraMap R (Bihyperbolic R) r) = r ^ 4 := by
  rw [algebraMap_eq_mk₄, algNorm_mk₄]; ring

@[simp] theorem algNorm_smul (r : R) (z : Bihyperbolic R) :
    algNorm (r • z) = r ^ 4 * algNorm z := by rw [Algebra.smul_def, algNorm_mul, algNorm_algebraMap]

@[simp] theorem algNorm_j₁ : algNorm (j₁ : Bihyperbolic R) = 1 := by rw [j₁_eq_mk₄]; simp

@[simp] theorem algNorm_j₂ : algNorm (j₂ : Bihyperbolic R) = 1 := by rw [j₂_eq_mk₄]; simp

@[simp] theorem algNorm_j₃ : algNorm (j₃ : Bihyperbolic R) = 1 := by rw [j₃_eq_mk₄]; simp

/-- An element `z : Bihyperbolic R` is a unit iff `algNorm z` is a unit in `R`. -/
theorem isUnit_iff_algNorm_isUnit (z : Bihyperbolic R) : IsUnit z ↔ IsUnit (algNorm z) := by
  rw [algNorm_def, ← QuadraticAlgebra.isUnit_iff_norm_isUnit,
    ← QuadraticAlgebra.isUnit_iff_norm_isUnit]

/-- An element `z : Bihyperbolic R` is a unit iff all four null coordinates are units in `R`. -/
theorem isUnit_iff_nullCoords (z : Bihyperbolic R) :
    IsUnit z ↔ IsUnit (coord₀ z - coord₁ z - coord₂ z + coord₃ z) ∧
      IsUnit (coord₀ z + coord₁ z - coord₂ z - coord₃ z) ∧
      IsUnit (coord₀ z - coord₁ z + coord₂ z - coord₃ z) ∧
      IsUnit (coord₀ z + coord₁ z + coord₂ z + coord₃ z) := by
  rw [isUnit_iff_algNorm_isUnit, algNorm_eq_factor]; simp only [IsUnit.mul_iff, and_assoc]

/-- An element `z : Bihyperbolic R` is a non-zero-divisor iff `algNorm z` is a non-zero-divisor
in `R`. -/
theorem mem_nonZeroDivisors_iff_algNorm (z : Bihyperbolic R) :
    z ∈ nonZeroDivisors (Bihyperbolic R) ↔ algNorm z ∈ nonZeroDivisors R := by
  rw [algNorm_def, ← QuadraticAlgebra.norm_mem_nonZeroDivisors_iff,
    ← QuadraticAlgebra.norm_mem_nonZeroDivisors_iff]

/-! ### 4. Null-coordinate splitting and primitive orthogonal idempotents -/

/-- Null-coordinate $R$-algebra homomorphism `Bihyperbolic R →ₐ[R] R × R × R × R`. -/
def toNullCoordsAlgHom : Bihyperbolic R →ₐ[R] R × R × R × R where
  toFun z := (coord₀ z - coord₁ z - coord₂ z + coord₃ z, coord₀ z + coord₁ z - coord₂ z - coord₃ z,
    coord₀ z - coord₁ z + coord₂ z - coord₃ z, coord₀ z + coord₁ z + coord₂ z + coord₃ z)
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp <;> ring
  commutes' _ := by ext <;> simp

@[simp, grind =] lemma toNullCoordsAlgHom_apply (z : Bihyperbolic R) : toNullCoordsAlgHom z =
    (coord₀ z - coord₁ z - coord₂ z + coord₃ z, coord₀ z + coord₁ z - coord₂ z - coord₃ z,
      coord₀ z - coord₁ z + coord₂ z - coord₃ z, coord₀ z + coord₁ z + coord₂ z + coord₃ z) := rfl

/-- The algebraic norm is the product of the four null coordinates. -/
theorem algNorm_eq_mul_toNullCoordsAlgHom (z : Bihyperbolic R) :
    algNorm z = (toNullCoordsAlgHom z).1 * (toNullCoordsAlgHom z).2.1 *
      (toNullCoordsAlgHom z).2.2.1 * (toNullCoordsAlgHom z).2.2.2 := algNorm_eq_factor z

/-- `toNullCoordsAlgHom` is injective iff `2` is regular in `R`. -/
theorem toNullCoordsAlgHom_injective_iff :
    Function.Injective (toNullCoordsAlgHom (R := R)) ↔ IsRegular (2 : R) := by
  refine ⟨fun hinj ↦ ?_, fun h2 z w hzw ↦ ?_⟩
  · have hl : IsLeftRegular (2 : R) := fun a b hab ↦ by
      have heq : toNullCoordsAlgHom (mk₄ a a a a) = toNullCoordsAlgHom (mk₄ b b b b) := by
        ext <;> simp; linear_combination 2 * hab
      exact congrArg coord₀ (hinj heq)
    exact ⟨hl, fun a b hab ↦ hl (by simpa [mul_comm] using hab)⟩
  · have h₀ := congrArg Prod.fst hzw; have h₁ := congrArg (fun p ↦ p.2.1) hzw
    have h₂ := congrArg (fun p ↦ p.2.2.1) hzw; have h₃ := congrArg (fun p ↦ p.2.2.2) hzw
    simp only [toNullCoordsAlgHom_apply] at h₀ h₁ h₂ h₃
    have h4 : IsRegular (4 : R) := by rw [show (4 : R) = 2 * 2 by norm_num]; exact h2.mul h2
    ext
    · exact h4.left (by linear_combination h₀ + h₁ + h₂ + h₃)
    · exact h4.left (by linear_combination -h₀ + h₁ - h₂ + h₃)
    · exact h4.left (by linear_combination -h₀ - h₁ + h₂ + h₃)
    · exact h4.left (by linear_combination h₀ - h₁ - h₂ + h₃)

/-- `toNullCoordsAlgHom` is surjective iff `2` is a unit in `R`. -/
theorem toNullCoordsAlgHom_surjective_iff :
    Function.Surjective (toNullCoordsAlgHom (R := R)) ↔ IsUnit (2 : R) := by
  refine ⟨fun hsurj ↦ ?_, fun h2 c ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hsurj (1, 0, 0, 0)
    have h0 := congrArg Prod.fst hz; have h1 := congrArg (fun p ↦ p.2.1) hz
    simp only [toNullCoordsAlgHom_apply] at h0 h1
    exact isUnit_iff_exists_inv.mpr ⟨coord₀ z - coord₂ z, by linear_combination h0 + h1⟩
  · rcases h2.exists_right_inv with ⟨u, hu⟩; let q := u * u
    refine ⟨mk₄ (q * (c.1 + c.2.1 + c.2.2.1 + c.2.2.2))
      (q * (-c.1 + c.2.1 - c.2.2.1 + c.2.2.2)) (q * (-c.1 - c.2.1 + c.2.2.1 + c.2.2.2))
      (q * (c.1 - c.2.1 - c.2.2.1 + c.2.2.2)), ?_⟩
    ext <;> simp only [toNullCoordsAlgHom_apply, coord₀_mk₄, coord₁_mk₄, coord₂_mk₄, coord₃_mk₄]
    · linear_combination c.1 * (2 * u + 1) * hu
    · linear_combination c.2.1 * (2 * u + 1) * hu
    · linear_combination c.2.2.1 * (2 * u + 1) * hu
    · linear_combination c.2.2.2 * (2 * u + 1) * hu

/-- `toNullCoordsAlgHom` is bijective iff `2` is a unit in `R`. -/
theorem toNullCoordsAlgHom_bijective_iff :
    Function.Bijective (toNullCoordsAlgHom (R := R)) ↔ IsUnit (2 : R) :=
  ⟨fun h ↦ toNullCoordsAlgHom_surjective_iff.mp h.2,
    fun h2 ↦ ⟨toNullCoordsAlgHom_injective_iff.mpr h2.isRegular,
      toNullCoordsAlgHom_surjective_iff.mpr h2⟩⟩
end CommRing

section InvertibleTwo
variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Over a commutative ring $R$ with `2` invertible, `toNullCoordsAlgEquiv` is an $R$-algebra
isomorphism `Bihyperbolic R ≃ₐ[R] R × R × R × R`. -/
def toNullCoordsAlgEquiv : Bihyperbolic R ≃ₐ[R] R × R × R × R where
  __ := toNullCoordsAlgHom
  invFun c := let q := ⅟(2 : R) * ⅟(2 : R)
    mk₄ (q * (c.1 + c.2.1 + c.2.2.1 + c.2.2.2)) (q * (-c.1 + c.2.1 - c.2.2.1 + c.2.2.2))
      (q * (-c.1 - c.2.1 + c.2.2.1 + c.2.2.2)) (q * (c.1 - c.2.1 - c.2.2.1 + c.2.2.2))
  left_inv z := by
    ext <;> dsimp [toNullCoordsAlgHom]
    · linear_combination (coord₀ z) * (2 * ⅟(2 : R) + 1) * invOf_mul_self (2 : R)
    · linear_combination (coord₁ z) * (2 * ⅟(2 : R) + 1) * invOf_mul_self (2 : R)
    · linear_combination (coord₂ z) * (2 * ⅟(2 : R) + 1) * invOf_mul_self (2 : R)
    · linear_combination (coord₃ z) * (2 * ⅟(2 : R) + 1) * invOf_mul_self (2 : R)
  right_inv := fun ⟨c₀, c₁, c₂, c₃⟩ ↦ by
    ext <;> dsimp [toNullCoordsAlgHom]
    · linear_combination c₀ * (2 * ⅟(2 : R) + 1) * invOf_mul_self (2 : R)
    · linear_combination c₁ * (2 * ⅟(2 : R) + 1) * invOf_mul_self (2 : R)
    · linear_combination c₂ * (2 * ⅟(2 : R) + 1) * invOf_mul_self (2 : R)
    · linear_combination c₃ * (2 * ⅟(2 : R) + 1) * invOf_mul_self (2 : R)

@[simp, grind =] lemma toNullCoordsAlgEquiv_apply (z : Bihyperbolic R) : toNullCoordsAlgEquiv z =
    (coord₀ z - coord₁ z - coord₂ z + coord₃ z, coord₀ z + coord₁ z - coord₂ z - coord₃ z,
      coord₀ z - coord₁ z + coord₂ z - coord₃ z, coord₀ z + coord₁ z + coord₂ z + coord₃ z) := rfl

@[simp, grind =] lemma toNullCoordsAlgEquiv_symm_apply (c : R × R × R × R) :
    toNullCoordsAlgEquiv.symm c = mk₄ ((⅟(2 : R) * ⅟(2 : R)) * (c.1 + c.2.1 + c.2.2.1 + c.2.2.2))
      ((⅟(2 : R) * ⅟(2 : R)) * (-c.1 + c.2.1 - c.2.2.1 + c.2.2.2))
      ((⅟(2 : R) * ⅟(2 : R)) * (-c.1 - c.2.1 + c.2.2.1 + c.2.2.2))
      ((⅟(2 : R) * ⅟(2 : R)) * (c.1 - c.2.1 - c.2.2.1 + c.2.2.2)) := rfl

/-- Iterated split-complex null-coordinate factorization of `toNullCoordsAlgEquiv`. -/
theorem toNullCoordsAlgEquiv_eq_splitComplex (z : Bihyperbolic R) : toNullCoordsAlgEquiv z =
    ((SplitComplex.toNullCoordsAlgHom (SplitComplex.toNullCoordsAlgHom z).1).1,
      (SplitComplex.toNullCoordsAlgHom (SplitComplex.toNullCoordsAlgHom z).1).2,
      (SplitComplex.toNullCoordsAlgHom (SplitComplex.toNullCoordsAlgHom z).2).1,
      (SplitComplex.toNullCoordsAlgHom (SplitComplex.toNullCoordsAlgHom z).2).2) := by
  rcases z with ⟨⟨a₀, a₁⟩, ⟨a₂, a₃⟩⟩
  simp only [toNullCoordsAlgEquiv_apply, SplitComplex.toNullCoordsAlgHom_apply,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, coord₀_def, coord₁_def, coord₂_def, coord₃_def]
  ext <;> ring

/-- Unit-group splitting `(Bihyperbolic R)ˣ ≃* Rˣ × Rˣ × Rˣ × Rˣ` when `2` is invertible. -/
def unitsEquivProd : (Bihyperbolic R)ˣ ≃* Rˣ × Rˣ × Rˣ × Rˣ :=
  (Units.mapEquiv toNullCoordsAlgEquiv.toMulEquiv).trans
    (MulEquiv.prodUnits.trans
      (MulEquiv.prodCongr (MulEquiv.refl Rˣ)
        (MulEquiv.prodUnits.trans (MulEquiv.prodCongr (MulEquiv.refl Rˣ) MulEquiv.prodUnits))))

/-- Primitive orthogonal idempotents `e₀, e₁, e₂, e₃` when `2` is invertible. -/
def e₀ : Bihyperbolic R := toNullCoordsAlgEquiv.symm (1, 0, 0, 0)

/-- Second primitive orthogonal idempotent `e₁ = 4⁻¹ (1 + j₁ - j₂ - j₃)`. -/
def e₁ : Bihyperbolic R := toNullCoordsAlgEquiv.symm (0, 1, 0, 0)

/-- Third primitive orthogonal idempotent `e₂ = 4⁻¹ (1 - j₁ + j₂ - j₃)`. -/
def e₂ : Bihyperbolic R := toNullCoordsAlgEquiv.symm (0, 0, 1, 0)

/-- Fourth primitive orthogonal idempotent `e₃ = 4⁻¹ (1 + j₁ + j₂ + j₃)`. -/
def e₃ : Bihyperbolic R := toNullCoordsAlgEquiv.symm (0, 0, 0, 1)

lemma toNullCoordsAlgEquiv_e₀ : toNullCoordsAlgEquiv (e₀ : Bihyperbolic R) = (1, 0, 0, 0) :=
  toNullCoordsAlgEquiv.apply_symm_apply _

lemma toNullCoordsAlgEquiv_e₁ : toNullCoordsAlgEquiv (e₁ : Bihyperbolic R) = (0, 1, 0, 0) :=
  toNullCoordsAlgEquiv.apply_symm_apply _

lemma toNullCoordsAlgEquiv_e₂ : toNullCoordsAlgEquiv (e₂ : Bihyperbolic R) = (0, 0, 1, 0) :=
  toNullCoordsAlgEquiv.apply_symm_apply _

lemma toNullCoordsAlgEquiv_e₃ : toNullCoordsAlgEquiv (e₃ : Bihyperbolic R) = (0, 0, 0, 1) :=
  toNullCoordsAlgEquiv.apply_symm_apply _

private abbrev n₀ := @toNullCoordsAlgEquiv_e₀

private abbrev n₁ := @toNullCoordsAlgEquiv_e₁

private abbrev n₂ := @toNullCoordsAlgEquiv_e₂

private abbrev n₃ := @toNullCoordsAlgEquiv_e₃

private lemma idem {x : Bihyperbolic R} {u : R × R × R × R}
    (hx : toNullCoordsAlgEquiv x = u) (hu : u * u = u) : IsIdempotentElem x :=
  toNullCoordsAlgEquiv.injective (by rw [map_mul, hx, hu])

private lemma nz {x y : Bihyperbolic R} {u v : R × R × R × R} (hx : toNullCoordsAlgEquiv x = u)
    (hy : toNullCoordsAlgEquiv y = v) (huv : u * v = 0) : x * y = 0 :=
  toNullCoordsAlgEquiv.injective (by rw [map_mul, map_zero, hx, hy, huv])

lemma isIdempotentElem_e₀ : IsIdempotentElem (e₀ : Bihyperbolic R) := idem n₀ (by ext <;> simp)

lemma isIdempotentElem_e₁ : IsIdempotentElem (e₁ : Bihyperbolic R) := idem n₁ (by ext <;> simp)

lemma isIdempotentElem_e₂ : IsIdempotentElem (e₂ : Bihyperbolic R) := idem n₂ (by ext <;> simp)

lemma isIdempotentElem_e₃ : IsIdempotentElem (e₃ : Bihyperbolic R) := idem n₃ (by ext <;> simp)

lemma e₀_add_e₁_add_e₂_add_e₃ : (e₀ : Bihyperbolic R) + e₁ + e₂ + e₃ = 1 :=
  toNullCoordsAlgEquiv.injective
    (by rw [map_add, map_add, map_add, map_one, n₀, n₁, n₂, n₃]; ext <;> simp)

lemma e₀_mul_e₁ : (e₀ : Bihyperbolic R) * e₁ = 0 := nz n₀ n₁ (by ext <;> simp)

lemma e₀_mul_e₂ : (e₀ : Bihyperbolic R) * e₂ = 0 := nz n₀ n₂ (by ext <;> simp)

lemma e₀_mul_e₃ : (e₀ : Bihyperbolic R) * e₃ = 0 := nz n₀ n₃ (by ext <;> simp)

lemma e₁_mul_e₂ : (e₁ : Bihyperbolic R) * e₂ = 0 := nz n₁ n₂ (by ext <;> simp)

lemma e₁_mul_e₃ : (e₁ : Bihyperbolic R) * e₃ = 0 := nz n₁ n₃ (by ext <;> simp)

lemma e₂_mul_e₃ : (e₂ : Bihyperbolic R) * e₃ = 0 := nz n₂ n₃ (by ext <;> simp)

private lemma toNullCoords_comb (u₀ u₁ u₂ u₃ : R) :
    toNullCoordsAlgEquiv (u₀ • (e₀ : Bihyperbolic R) + u₁ • e₁ + u₂ • e₂ + u₃ • e₃) =
      (u₀, u₁, u₂, u₃) := by
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, n₀, n₁, n₂, n₃]
  ext <;> simp

/-- Orthogonal Peirce decomposition of `z : Bihyperbolic R` along `(e₀, e₁, e₂, e₃)`. -/
theorem eq_smul_e₀_add_smul_e₁_add_smul_e₂_add_smul_e₃ (z : Bihyperbolic R) :
    z = (coord₀ z - coord₁ z - coord₂ z + coord₃ z) • e₀ +
      (coord₀ z + coord₁ z - coord₂ z - coord₃ z) • e₁ +
      (coord₀ z - coord₁ z + coord₂ z - coord₃ z) • e₂ +
      (coord₀ z + coord₁ z + coord₂ z + coord₃ z) • e₃ :=
  toNullCoordsAlgEquiv.injective (by rw [toNullCoords_comb]; rfl)

/-- Explicit power formula in `Bihyperbolic R` via the primitive orthogonal idempotents. -/
theorem pow_eq_smul_e₀_add_smul_e₁_add_smul_e₂_add_smul_e₃ (z : Bihyperbolic R) (n : ℕ) :
    z ^ n = (coord₀ z - coord₁ z - coord₂ z + coord₃ z) ^ n • e₀ +
      (coord₀ z + coord₁ z - coord₂ z - coord₃ z) ^ n • e₁ +
      (coord₀ z - coord₁ z + coord₂ z - coord₃ z) ^ n • e₂ +
      (coord₀ z + coord₁ z + coord₂ z + coord₃ z) ^ n • e₃ :=
  toNullCoordsAlgEquiv.injective (by rw [map_pow, toNullCoords_comb]; ext <;> simp)
end InvertibleTwo

/-! ### 5. Functoriality (`mapRingHom` and `mapAlgHom`) -/

section Functoriality
/-- Ring homomorphism `Bihyperbolic R →+* Bihyperbolic S` induced coordinatewise by
`f : R →+* S`. -/
def mapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Bihyperbolic R →+* Bihyperbolic S where
  toFun z := mk₄ (f (coord₀ z)) (f (coord₁ z)) (f (coord₂ z)) (f (coord₃ z))
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
section
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
@[simp, grind =] theorem mapRingHom_mk₄ (a₀ a₁ a₂ a₃ : R) :
    mapRingHom f (mk₄ a₀ a₁ a₂ a₃) = mk₄ (f a₀) (f a₁) (f a₂) (f a₃) := rfl

@[simp, grind =] theorem coord₀_mapRingHom (z : Bihyperbolic R) :
    coord₀ (mapRingHom f z) = f (coord₀ z) := rfl

@[simp, grind =] theorem coord₁_mapRingHom (z : Bihyperbolic R) :
    coord₁ (mapRingHom f z) = f (coord₁ z) := rfl

@[simp, grind =] theorem coord₂_mapRingHom (z : Bihyperbolic R) :
    coord₂ (mapRingHom f z) = f (coord₂ z) := rfl

@[simp, grind =] theorem coord₃_mapRingHom (z : Bihyperbolic R) :
    coord₃ (mapRingHom f z) = f (coord₃ z) := rfl

@[simp] theorem mapRingHom_j₁ : mapRingHom f (j₁ : Bihyperbolic R) = j₁ := by ext <;> simp

@[simp] theorem mapRingHom_j₂ : mapRingHom f (j₂ : Bihyperbolic R) = j₂ := by ext <;> simp

@[simp] theorem mapRingHom_j₃ : mapRingHom f (j₃ : Bihyperbolic R) = j₃ := by ext <;> simp

@[simp] theorem algNorm_mapRingHom (z : Bihyperbolic R) :
    algNorm (mapRingHom f z) = f (algNorm z) := by
  rw [← mk₄_eta z, mapRingHom_mk₄, algNorm_mk₄, algNorm_mk₄]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
end
@[simp] theorem mapRingHom_id (R : Type*) [CommRing R] :
    mapRingHom (RingHom.id R) = RingHom.id (Bihyperbolic R) := rfl

theorem mapRingHom_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) : (mapRingHom g).comp (mapRingHom f) = mapRingHom (g.comp f) := rfl

/-- $R$-algebra homomorphism `Bihyperbolic A →ₐ[R] Bihyperbolic B` induced coordinatewise by
an $R$-algebra homomorphism `f : A →ₐ[R] B`. -/
def mapAlgHom {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    Bihyperbolic A →ₐ[R] Bihyperbolic B where
  __ := mapRingHom (f : A →+* B)
  commutes' r := by apply ext₄ <;> first | exact f.commutes r | exact map_zero f
section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
@[simp] theorem coe_mapAlgHom :
    (mapAlgHom f : Bihyperbolic A →+* Bihyperbolic B) = mapRingHom (f : A →+* B) := rfl

@[simp, grind =] theorem mapAlgHom_mk₄ (a₀ a₁ a₂ a₃ : A) :
    mapAlgHom f (mk₄ a₀ a₁ a₂ a₃) = mk₄ (f a₀) (f a₁) (f a₂) (f a₃) := rfl

@[simp, grind =] theorem coord₀_mapAlgHom (z : Bihyperbolic A) :
    coord₀ (mapAlgHom f z) = f (coord₀ z) := rfl

@[simp, grind =] theorem coord₁_mapAlgHom (z : Bihyperbolic A) :
    coord₁ (mapAlgHom f z) = f (coord₁ z) := rfl

@[simp, grind =] theorem coord₂_mapAlgHom (z : Bihyperbolic A) :
    coord₂ (mapAlgHom f z) = f (coord₂ z) := rfl

@[simp, grind =] theorem coord₃_mapAlgHom (z : Bihyperbolic A) :
    coord₃ (mapAlgHom f z) = f (coord₃ z) := rfl

@[simp] theorem mapAlgHom_j₁ : mapAlgHom f (j₁ : Bihyperbolic A) = j₁ := by ext <;> simp

@[simp] theorem mapAlgHom_j₂ : mapAlgHom f (j₂ : Bihyperbolic A) = j₂ := by ext <;> simp

@[simp] theorem mapAlgHom_j₃ : mapAlgHom f (j₃ : Bihyperbolic A) = j₃ := by ext <;> simp

@[simp] theorem algNorm_mapAlgHom (z : Bihyperbolic A) :
    algNorm (mapAlgHom f z) = f (algNorm z) := algNorm_mapRingHom (f : A →+* B) z
end
@[simp] theorem mapAlgHom_id (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    mapAlgHom (AlgHom.id R A) = AlgHom.id R (Bihyperbolic A) := rfl

theorem mapAlgHom_comp {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    (mapAlgHom g).comp (mapAlgHom f) = mapAlgHom (g.comp f) := rfl
end Functoriality

/-! ### 6. Integral units and concrete witnesses over `ℝ`, `ℤ`, and `ZMod 2` -/

section Witnesses
/-- The units of `Bihyperbolic ℤ` are precisely the eight elements `±1, ±j₁, ±j₂, ±j₃`. -/
theorem isUnit_int_iff (z : Bihyperbolic ℤ) :
    IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = j₁ ∨ z = -j₁ ∨ z = j₂ ∨ z = -j₂ ∨ z = j₃ ∨ z = -j₃ := by
  constructor
  · rcases z with ⟨⟨a₀, a₁⟩, ⟨a₂, a₃⟩⟩; change IsUnit (mk₄ a₀ a₁ a₂ a₃) → _
    rw [isUnit_iff_nullCoords]
    simp only [coord₀_mk₄, coord₁_mk₄, coord₂_mk₄, coord₃_mk₄, Int.isUnit_iff]
    rintro ⟨h0, h1, h2, h3⟩
    have h : (a₀ = 1 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∨ (a₀ = -1 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∨
        (a₀ = 0 ∧ a₁ = 1 ∧ a₂ = 0 ∧ a₃ = 0) ∨ (a₀ = 0 ∧ a₁ = -1 ∧ a₂ = 0 ∧ a₃ = 0) ∨
        (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1 ∧ a₃ = 0) ∨ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = -1 ∧ a₃ = 0) ∨
        (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 1) ∨ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = -1) := by
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [isUnit_iff_algNorm_isUnit] <;> simp

/-- Every unit of `Bihyperbolic ℤ` has algebraic norm `1`. -/
theorem algNorm_eq_one_of_isUnit_int {z : Bihyperbolic ℤ} (hz : IsUnit z) : algNorm z = 1 := by
  rcases (isUnit_int_iff z).mp hz with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Concrete non-degenerate witness over `ℝ`: dimension `4`, non-scalarity of `j₁, j₂, j₃`,
and coexistence of nontrivial units (`mk₄ 2 1 0 0` of norm `9`) and zero divisors (`1 + j₁`). -/
theorem bihyperbolic_real_witness : Module.finrank ℝ (Bihyperbolic ℝ) = 4 ∧
    (j₁ : Bihyperbolic ℝ) ∉ Set.range (algebraMap ℝ (Bihyperbolic ℝ)) ∧
    (j₂ : Bihyperbolic ℝ) ∉ Set.range (algebraMap ℝ (Bihyperbolic ℝ)) ∧
    (j₃ : Bihyperbolic ℝ) ∉ Set.range (algebraMap ℝ (Bihyperbolic ℝ)) ∧
    algNorm (mk₄ (2 : ℝ) 1 0 0) = 9 ∧ IsUnit (mk₄ (2 : ℝ) 1 0 0) ∧
    (1 + (j₁ : Bihyperbolic ℝ)) ≠ 0 ∧ (1 - (j₁ : Bihyperbolic ℝ)) ≠ 0 ∧
    (1 + (j₁ : Bihyperbolic ℝ)) * (1 - (j₁ : Bihyperbolic ℝ)) = 0 :=
  ⟨finrank_eq_four, j₁_notMem_range_algebraMap, j₂_notMem_range_algebraMap,
    j₃_notMem_range_algebraMap, by rw [algNorm_mk₄]; norm_num,
    by rw [isUnit_iff_algNorm_isUnit, algNorm_mk₄]; norm_num,
    fun h ↦ by have h1 := congrArg coord₁ h; simp at h1,
    fun h ↦ by have h1 := congrArg coord₁ h; simp at h1, by ext <;> simp⟩

/-- Concrete non-degenerate witness over `ℤ`: `toNullCoordsAlgHom` is injective but not
surjective (missing `(1, 0, 0, 0)`), `mk₄ 1 1 0 0` is not a unit, and `j₃` has norm `1`. -/
theorem bihyperbolic_int_witness : Module.finrank ℤ (Bihyperbolic ℤ) = 4 ∧
    Function.Injective (toNullCoordsAlgHom (R := ℤ)) ∧
    ¬ Function.Surjective (toNullCoordsAlgHom (R := ℤ)) ∧
    ((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) ∉ (toNullCoordsAlgHom (R := ℤ)).range ∧
    ¬ IsUnit (mk₄ (1 : ℤ) 1 0 0) ∧ algNorm (j₃ : Bihyperbolic ℤ) = 1 :=
  ⟨finrank_eq_four, toNullCoordsAlgHom_injective_iff.mpr (IsRegular.of_ne_zero (by norm_num)),
    fun h ↦ (by rw [Int.isUnit_iff]; norm_num : ¬ IsUnit (2 : ℤ))
      (toNullCoordsAlgHom_surjective_iff.mp h),
    fun ⟨z, hz⟩ ↦ by
      have h0 := congrArg Prod.fst hz; have h1 := congrArg (fun p ↦ p.2.1) hz
      dsimp [toNullCoordsAlgHom] at h0 h1; omega,
    by rw [isUnit_iff_algNorm_isUnit, algNorm_mk₄]; norm_num, algNorm_j₃⟩

/-- Concrete non-degenerate witness over `ZMod 2`: `Bihyperbolic (ZMod 2)` has rank `4`,
`j₁, j₂, j₃` are pairwise distinct and distinct from `1`, `1 + j₁` is a nonzero nilpotent
squaring to `0`, and `mk₄ 1 1 1 0` is a unit. -/
theorem bihyperbolic_zmod_two_witness : Module.finrank (ZMod 2) (Bihyperbolic (ZMod 2)) = 4 ∧
    (j₁ : Bihyperbolic (ZMod 2)) ≠ 1 ∧ (j₂ : Bihyperbolic (ZMod 2)) ≠ 1 ∧
    (j₃ : Bihyperbolic (ZMod 2)) ≠ 1 ∧ (j₁ : Bihyperbolic (ZMod 2)) ≠ j₂ ∧
    (1 + (j₁ : Bihyperbolic (ZMod 2))) ≠ 0 ∧ (1 + (j₁ : Bihyperbolic (ZMod 2))) ^ 2 = 0 ∧
    IsUnit (mk₄ (1 : ZMod 2) 1 1 0) :=
  ⟨finrank_eq_four,
    fun h ↦ by have h1 := congrArg coord₁ h; simp at h1,
    fun h ↦ by have h2 := congrArg coord₂ h; simp at h2,
    fun h ↦ by have h3 := congrArg coord₃ h; simp at h3,
    fun h ↦ by have h1 := congrArg coord₁ h; simp at h1,
    fun h ↦ by have h1 := congrArg coord₁ h; simp at h1,
    by ext <;> decide, by rw [isUnit_iff_algNorm_isUnit, algNorm_mk₄]; decide⟩
end Witnesses

end Bihyperbolic
