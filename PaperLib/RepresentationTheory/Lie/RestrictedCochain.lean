module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.Restricted.Jacobson

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Order.WithBot
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Evaluation

/-!
# Low-Degree Restricted Chevalley--Eilenberg Cochains with Trivial Coefficients

Over a commutative ring `R` of prime characteristic `p`, this module develops low-degree ordinary
scalar Chevalley--Eilenberg cochains, Frobenius-semilinear functionals, iterated brackets and word
expansions of Jacobson's commutator sum, `φ`-compatibility and restricted `2`-cochains
`C^2_*(L; R)`, and PBW existence and uniqueness of normalized `φ`-compatible maps for ordinary
`2`-cocycles (following Hochschild and Evans--Fuchs).

## Main declarations

* `LieAlgebra.RestrictedCohomology.ScalarOneCochain`,
  `LieAlgebra.RestrictedCohomology.ScalarTwoCochain`,
  `LieAlgebra.RestrictedCohomology.ScalarTwoCocycle`,
  `LieAlgebra.RestrictedCohomology.ScalarThreeCochain`,
  `LieAlgebra.RestrictedCohomology.toDual`,
  `LieAlgebra.RestrictedCohomology.eval₂`,
  `LieAlgebra.RestrictedCohomology.twoCochainEquiv`,
  `LieAlgebra.RestrictedCohomology.d₁Pos`, `LieAlgebra.RestrictedCohomology.d₂Pos`:
  scalar low-degree ordinary cochains and positive-sign differentials.
* `LieAlgebra.RestrictedCohomology.FrobeniusHom`,
  `LieAlgebra.RestrictedCohomology.frobeniusDualBasis`:
  Frobenius-semilinear maps `L →ₛₗ[frobenius R p] M` and the Frobenius dual basis.
* `LieAlgebra.RestrictedCohomology.iterRightBracket`,
  `LieAlgebra.RestrictedCohomology.wordBracket`,
  `LieAlgebra.RestrictedCohomology.phiCompatWord`,
  `LieAlgebra.RestrictedCohomology.phiCompatSum`,
  `LieAlgebra.RestrictedCohomology.jacobson_eq_sum_wordBracket`,
  `LieAlgebra.RestrictedCohomology.phiCompatSum_eq_snd_jacobson`,
  `LieAlgebra.RestrictedCohomology.IsPhiCompatible`,
  `LieAlgebra.RestrictedCohomology.TwoCochain`:
  `φ`-compatibility sums, Jacobson commutator comparison in central extensions, and restricted
  `2`-cochains `C^2_*(L; R)`.
* `LieAlgebra.RestrictedCohomology.tildeMap`,
  `LieAlgebra.RestrictedCohomology.isPhiCompatible_tildeMap`,
  `LieAlgebra.RestrictedCohomology.tildeMap_unique`,
  `LieAlgebra.RestrictedCohomology.exists_isPhiCompatible_of_mem_twoCocycle`:
  PBW existence and uniqueness of normalized `φ`-compatible maps for ordinary `2`-cocycles.

## References

* Tyler J. Evans, Alice Fialowski, Yong Yang, *On the cohomology of restricted Heisenberg Lie
  algebras*, arXiv:2402.14249 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace LieAlgebra.RestrictedCohomology

/-! ### Scalar Cochains and Positive-Sign Differentials -/

section ScalarCochains

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Scalar `1`-cochains of `L` with trivial coefficients `TrivialLieModule R L R`. -/
abbrev ScalarOneCochain := LieModule.Cohomology.oneCochain R L (TrivialLieModule R L R)

/-- Scalar `2`-cochains of `L` with trivial coefficients `TrivialLieModule R L R`. -/
abbrev ScalarTwoCochain := LieModule.Cohomology.twoCochain R L (TrivialLieModule R L R)

/-- Scalar `2`-cocycles of `L` with trivial coefficients `TrivialLieModule R L R`. -/
abbrev ScalarTwoCocycle := LieModule.Cohomology.twoCocycle R L (TrivialLieModule R L R)

/-- Alternating scalar `3`-cochains of `L` over `R`. -/
abbrev ScalarThreeCochain := L [⋀^Fin 3]→ₗ[R] R

/-- Canonical identification of `ScalarOneCochain R L` with the dual module `Module.Dual R L`. -/
def toDual : ScalarOneCochain R L ≃ₗ[R] Module.Dual R L where
  toFun ψ := (TrivialLieModule.equiv R L R).toLinearMap.comp ψ
  invFun f := (TrivialLieModule.equiv R L R).symm.toLinearMap.comp f
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  left_inv ψ := by ext x; simp
  right_inv f := by ext x; simp

@[simp]
theorem toDual_apply (ψ : ScalarOneCochain R L) (x : L) :
    toDual R L ψ x = TrivialLieModule.equiv R L R (ψ x) := (rfl)

@[simp]
theorem toDual_symm_apply (f : Module.Dual R L) (x : L) :
    TrivialLieModule.equiv R L R ((toDual R L).symm f x) = f x :=
  (TrivialLieModule.equiv R L R).apply_symm_apply (f x)

variable {R L}

/-- Evaluation of a scalar `2`-cochain `φ` on `(x, y)` in the base ring `R`. -/
def eval₂ (φ : ScalarTwoCochain R L) (x y : L) : R :=
  TrivialLieModule.equiv R L R (φ x y)

/-- Explicit definition of `eval₂`. -/
theorem eval₂_def (φ : ScalarTwoCochain R L) (x y : L) :
    eval₂ φ x y = TrivialLieModule.equiv R L R (φ x y) := (rfl)

@[simp]
theorem eval₂_zero (x y : L) : eval₂ (0 : ScalarTwoCochain R L) x y = 0 := by
  simp [eval₂_def, ← LieModule.Cohomology.twoCochain_val_apply]

@[simp]
theorem eval₂_add (φ₁ φ₂ : ScalarTwoCochain R L) (x y : L) :
    eval₂ (φ₁ + φ₂) x y = eval₂ φ₁ x y + eval₂ φ₂ x y := by
  simp [eval₂_def]

@[simp]
theorem eval₂_neg (φ : ScalarTwoCochain R L) (x y : L) :
    eval₂ (-φ) x y = -eval₂ φ x y := by
  simp [eval₂_def, ← LieModule.Cohomology.twoCochain_val_apply]

@[simp]
theorem eval₂_sub (φ₁ φ₂ : ScalarTwoCochain R L) (x y : L) :
    eval₂ (φ₁ - φ₂) x y = eval₂ φ₁ x y - eval₂ φ₂ x y := by
  simp [eval₂_def, ← LieModule.Cohomology.twoCochain_val_apply]

@[simp]
theorem eval₂_smul (a : R) (φ : ScalarTwoCochain R L) (x y : L) :
    eval₂ (a • φ) x y = a * eval₂ φ x y := by
  simp [eval₂_def]

@[simp]
theorem eval₂_self (φ : ScalarTwoCochain R L) (x : L) : eval₂ φ x x = 0 := by
  simp [eval₂_def]

/-- Skew-symmetry of `eval₂`: `eval₂ φ y x = -eval₂ φ x y`. -/
theorem eval₂_skew (φ : ScalarTwoCochain R L) (x y : L) :
    eval₂ φ y x = -eval₂ φ x y := by
  rw [eval₂_def, eval₂_def, ← LieModule.Cohomology.twoCochain_skew, map_neg]

@[simp]
theorem eval₂_zero_left (φ : ScalarTwoCochain R L) (y : L) : eval₂ φ 0 y = 0 := by
  simp [eval₂_def]

@[simp]
theorem eval₂_zero_right (φ : ScalarTwoCochain R L) (x : L) : eval₂ φ x 0 = 0 := by
  simp [eval₂_def]

/-- Additivity of `eval₂` in the first slot. -/
theorem eval₂_add_left (φ : ScalarTwoCochain R L) (x₁ x₂ y : L) :
    eval₂ φ (x₁ + x₂) y = eval₂ φ x₁ y + eval₂ φ x₂ y := by
  simp [eval₂_def]

/-- Additivity of `eval₂` in the second slot. -/
theorem eval₂_add_right (φ : ScalarTwoCochain R L) (x y₁ y₂ : L) :
    eval₂ φ x (y₁ + y₂) = eval₂ φ x y₁ + eval₂ φ x y₂ := by
  simp [eval₂_def]

/-- Homogeneity of `eval₂` in the first slot. -/
theorem eval₂_smul_left (φ : ScalarTwoCochain R L) (a : R) (x y : L) :
    eval₂ φ (a • x) y = a * eval₂ φ x y := by
  simp [eval₂_def]

/-- Homogeneity of `eval₂` in the second slot. -/
theorem eval₂_smul_right (φ : ScalarTwoCochain R L) (a : R) (x y : L) :
    eval₂ φ x (a • y) = a * eval₂ φ x y := by
  simp [eval₂_def]

/-- Negation of `eval₂` in the first slot. -/
theorem eval₂_neg_left (φ : ScalarTwoCochain R L) (x y : L) :
    eval₂ φ (-x) y = -eval₂ φ x y := by
  simp [eval₂_def]

/-- Negation of `eval₂` in the second slot. -/
theorem eval₂_neg_right (φ : ScalarTwoCochain R L) (x y : L) :
    eval₂ φ x (-y) = -eval₂ φ x y := by
  simp [eval₂_def]

/-- Subtraction of `eval₂` in the first slot. -/
theorem eval₂_sub_left (φ : ScalarTwoCochain R L) (x₁ x₂ y : L) :
    eval₂ φ (x₁ - x₂) y = eval₂ φ x₁ y - eval₂ φ x₂ y := by
  simp [eval₂_def]

/-- Subtraction of `eval₂` in the second slot. -/
theorem eval₂_sub_right (φ : ScalarTwoCochain R L) (x y₁ y₂ : L) :
    eval₂ φ x (y₁ - y₂) = eval₂ φ x y₁ - eval₂ φ x y₂ := by
  simp [eval₂_def]

/-- Extensionality for scalar `2`-cochains in terms of `eval₂`. -/
theorem scalarTwoCochain_ext {φ₁ φ₂ : ScalarTwoCochain R L}
    (h : ∀ x y : L, eval₂ φ₁ x y = eval₂ φ₂ x y) : φ₁ = φ₂ := by
  apply Subtype.ext
  ext x y
  exact (TrivialLieModule.equiv R L R).injective (h x y)

variable (R L)

/-- Canonical equivalence between alternating `2`-cochains `L [⋀^Fin 2]→ₗ[R] R` and
`ScalarTwoCochain R L`. -/
def twoCochainEquiv : (L [⋀^Fin 2]→ₗ[R] R) ≃ₗ[R] ScalarTwoCochain R L :=
  ({ toFun ω := (TrivialLieModule.equiv R L R).symm.toLinearMap.compAlternatingMap ω
     invFun ω := (TrivialLieModule.equiv R L R).toLinearMap.compAlternatingMap ω
     map_add' _ _ := by ext v; simp
     map_smul' _ _ := by ext v; simp
     left_inv ω := by ext v; simp
     right_inv ω := by ext v; simp } :
      (L [⋀^Fin 2]→ₗ[R] R) ≃ₗ[R] (L [⋀^Fin 2]→ₗ[R] TrivialLieModule R L R)).trans
    (TauCeti.LieModule.Cohomology.twoCochainEquiv R L (TrivialLieModule R L R))

@[simp]
theorem eval₂_twoCochainEquiv (ω : L [⋀^Fin 2]→ₗ[R] R) (x y : L) :
    eval₂ (twoCochainEquiv R L ω) x y = ω ![x, y] := by
  simp [twoCochainEquiv, eval₂_def, TauCeti.LieModule.Cohomology.twoCochainEquiv_apply]

@[simp]
theorem twoCochainEquiv_symm_apply (φ : ScalarTwoCochain R L) (x y : L) :
    (twoCochainEquiv R L).symm φ ![x, y] = eval₂ φ x y := by
  simp [twoCochainEquiv, eval₂_def, TauCeti.LieModule.Cohomology.twoCochainEquiv_symm_apply]

/-- Positive-sign degree-`1` differential `d^1 : C^1(L; R) → C^2(L; R)`, sending `ψ` to
`(x, y) ↦ ψ([x, y])`. -/
def d₁Pos : ScalarOneCochain R L →ₗ[R] ScalarTwoCochain R L :=
  -LieModule.Cohomology.d₁₂ R L (TrivialLieModule R L R)

/-- Explicit definition of `d₁Pos`. -/
theorem d₁Pos_def :
    d₁Pos R L = -LieModule.Cohomology.d₁₂ R L (TrivialLieModule R L R) := (rfl)

@[simp]
theorem eval₂_d₁Pos (ψ : ScalarOneCochain R L) (x y : L) :
    eval₂ (d₁Pos R L ψ) x y = toDual R L ψ ⁅x, y⁆ := by
  rw [d₁Pos_def, LinearMap.neg_apply, eval₂_neg, eval₂_def,
    LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, map_neg, neg_neg, toDual_apply]

/-- Positive-sign degree-`2` differential `d^2 : C^2(L; R) → C^3(L; R)`, sending `φ` to
`(x, y, z) ↦ φ([x, y], z) - φ([x, z], y) + φ([y, z], x)`. -/
def d₂Pos : ScalarTwoCochain R L →ₗ[R] ScalarThreeCochain R L :=
  ({ toFun ω := (TrivialLieModule.equiv R L R).toLinearMap.compAlternatingMap ω
     map_add' _ _ := by ext v; simp
     map_smul' _ _ := by ext v; simp } :
      (L [⋀^Fin 3]→ₗ[R] TrivialLieModule R L R) →ₗ[R] ScalarThreeCochain R L) ∘ₗ
    (-TauCeti.LieModule.Cohomology.d R L (TrivialLieModule R L R) 2) ∘ₗ
    (TauCeti.LieModule.Cohomology.twoCochainEquiv R L (TrivialLieModule R L R)).symm.toLinearMap

/-- Explicit evaluation of `d₂Pos` in terms of `TauCeti.LieModule.Cohomology.d`. -/
theorem d₂Pos_def (φ : ScalarTwoCochain R L) (v : Fin 3 → L) :
    d₂Pos R L φ v =
      -TrivialLieModule.equiv R L R
        (TauCeti.LieModule.Cohomology.d R L (TrivialLieModule R L R) 2
          ((TauCeti.LieModule.Cohomology.twoCochainEquiv R L (TrivialLieModule R L R)).symm φ)
          v) := by
  simp [d₂Pos]

@[simp]
theorem d₂Pos_apply (φ : ScalarTwoCochain R L) (x y z : L) :
    d₂Pos R L φ ![x, y, z] =
      eval₂ φ ⁅x, y⁆ z - eval₂ φ ⁅x, z⁆ y + eval₂ φ ⁅y, z⁆ x := by
  have hd :
      TauCeti.LieModule.Cohomology.d R L (TrivialLieModule R L R) 2
          ((TauCeti.LieModule.Cohomology.twoCochainEquiv R L (TrivialLieModule R L R)).symm φ)
          ![x, y, z] =
        LieModule.Cohomology.d₂₃ R L (TrivialLieModule R L R) φ x y z := by
    have h := TauCeti.LieModule.Cohomology.d₂₃_twoCochainEquiv
      ((TauCeti.LieModule.Cohomology.twoCochainEquiv R L (TrivialLieModule R L R)).symm φ) x y z
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [d₂Pos_def, hd, LieModule.Cohomology.d₂₃_apply]
  simp only [trivial_lie_zero, map_sub, map_add, map_zero, ← eval₂_def]
  abel

@[simp]
theorem d₂Pos_d₁Pos (ψ : ScalarOneCochain R L) : d₂Pos R L (d₁Pos R L ψ) = 0 := by
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, d₂Pos_apply, zero_apply]
  simp only [eval₂_d₁Pos, ← map_sub, ← map_add]
  have hjac : ⁅⁅v 0, v 1⁆, v 2⁆ - ⁅⁅v 0, v 2⁆, v 1⁆ + ⁅⁅v 1, v 2⁆, v 0⁆ = 0 := by
    have h := leibniz_lie (v 0) (v 1) (v 2)
    rw [← lie_skew (v 0) ⁅v 1, v 2⁆, ← lie_skew (v 1) ⁅v 0, v 2⁆] at h
    have h0 := sub_eq_zero.mpr h
    calc
      ⁅⁅v 0, v 1⁆, v 2⁆ - ⁅⁅v 0, v 2⁆, v 1⁆ + ⁅⁅v 1, v 2⁆, v 0⁆
          = -(-⁅⁅v 1, v 2⁆, v 0⁆ - (⁅⁅v 0, v 1⁆, v 2⁆ + -⁅⁅v 0, v 2⁆, v 1⁆)) := by abel
      _ = 0 := by rw [h0, neg_zero]
  rw [hjac, map_zero]

/-- Composition of the positive-sign degree-`1` and degree-`2` differentials vanishes. -/
theorem d₂Pos_comp_d₁Pos : (d₂Pos R L).comp (d₁Pos R L) = 0 :=
  LinearMap.ext (d₂Pos_d₁Pos R L)

/-- A scalar `2`-cochain is a `2`-cocycle iff it lies in the kernel of `d₂Pos`. -/
theorem mem_scalarTwoCocycle_iff_d₂Pos_eq_zero (φ : ScalarTwoCochain R L) :
    φ ∈ ScalarTwoCocycle R L ↔ d₂Pos R L φ = 0 := by
  rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]
  constructor
  · intro h
    ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, d₂Pos_apply, zero_apply]
    have h' := congrArg (TrivialLieModule.equiv R L R) (h (v 0) (v 1) (v 2))
    simp only [map_add, ← eval₂_def] at h'
    rw [eval₂_skew φ ⁅v 0, v 2⁆ (v 1), eval₂_skew φ ⁅v 1, v 2⁆ (v 0)] at h'
    have h0 := sub_eq_zero.mpr h'.symm
    calc
      eval₂ φ ⁅v 0, v 1⁆ (v 2) - eval₂ φ ⁅v 0, v 2⁆ (v 1) + eval₂ φ ⁅v 1, v 2⁆ (v 0)
          = eval₂ φ ⁅v 0, v 1⁆ (v 2) + -eval₂ φ ⁅v 0, v 2⁆ (v 1) -
              -eval₂ φ ⁅v 1, v 2⁆ (v 0) := by abel
      _ = 0 := h0
  · intro h x y z
    apply (TrivialLieModule.equiv R L R).injective
    have hz : d₂Pos R L φ ![x, y, z] = 0 := by rw [h]; rfl
    rw [d₂Pos_apply] at hz
    simp only [map_add, ← eval₂_def]
    rw [eval₂_skew φ ⁅y, z⁆ x, eval₂_skew φ ⁅x, z⁆ y]
    have h1 := eq_neg_of_add_eq_zero_left hz
    rw [sub_eq_add_neg] at h1
    exact h1.symm

end ScalarCochains

/-! ### Frobenius-Semilinear Homomorphisms -/

section FrobeniusHom

variable (p : ℕ) (R : Type u) [Fact p.Prime] [CommRing R] [CharP R p]

/-- Frobenius-semilinear maps `f : L →ₛₗ[frobenius R p] M` satisfying `f(a • x) = a^p • f(x)`. -/
abbrev FrobeniusHom (L : Type v) [AddCommGroup L] [Module R L]
    (M : Type w) [AddCommGroup M] [Module R M] :=
  L →ₛₗ[frobenius R p] M

variable {p R}

/-- Additivity of a Frobenius-semilinear homomorphism. -/
theorem frobeniusHom_add {L : Type v} [AddCommGroup L] [Module R L]
    {M : Type w} [AddCommGroup M] [Module R M]
    (f : FrobeniusHom p R L M) (x y : L) : f (x + y) = f x + f y :=
  map_add f x y

/-- `p`-semilinearity of a Frobenius-semilinear homomorphism. -/
theorem frobeniusHom_smul {L : Type v} [AddCommGroup L] [Module R L]
    {M : Type w} [AddCommGroup M] [Module R M]
    (f : FrobeniusHom p R L M) (a : R) (x : L) : f (a • x) = (a ^ p) • f x := by
  simp [frobenius_def]

/-- `p`-semilinearity of a scalar-valued Frobenius-semilinear functional. -/
theorem frobeniusHom_smul_scalar {L : Type v} [AddCommGroup L] [Module R L]
    (f : FrobeniusHom p R L R) (a : R) (x : L) : f (a • x) = a ^ p * f x :=
  frobeniusHom_smul f a x

variable (p R)

private def frobeniusCoord {L : Type v} [AddCommGroup L] [Module R L] {ι : Type w}
    (b : Module.Basis ι R L) (i : ι) : FrobeniusHom p R L R where
  toFun x := (b.repr x i) ^ p
  map_add' x y := by
    simp [add_pow_char]
  map_smul' a x := by
    simp [mul_pow, frobenius_def]

private lemma frobeniusCoord_apply {L : Type v} [AddCommGroup L] [Module R L] {ι : Type w}
    (b : Module.Basis ι R L) (i : ι) (x : L) :
    frobeniusCoord p R b i x = (b.repr x i) ^ p := rfl

private noncomputable def frobeniusEquivFun {L : Type v} [AddCommGroup L] [Module R L] {ι : Type w}
    [Fintype ι] (b : Module.Basis ι R L) : FrobeniusHom p R L R ≃ₗ[R] (ι → R) where
  toFun f i := f (b i)
  invFun c := ∑ i : ι, c i • frobeniusCoord p R b i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext x
    conv_rhs => rw [← b.sum_repr x]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      frobeniusCoord_apply, map_sum, frobeniusHom_smul_scalar]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  right_inv c := by
    classical
    ext j
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      frobeniusCoord_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : (0 : R) ^ p = 0 := zero_pow (Fact.out : p.Prime).ne_zero
      simp [hij, hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The Frobenius dual basis of `FrobeniusHom p R L R` associated to a finite basis `b` of `L`,
sending `i` to the Frobenius-semilinear functional `x ↦ (b.repr x i)^p`. -/
noncomputable def frobeniusDualBasis {L : Type v} [AddCommGroup L] [Module R L] {ι : Type w}
    [Fintype ι] (b : Module.Basis ι R L) : Module.Basis ι R (FrobeniusHom p R L R) :=
  Module.Basis.ofEquivFun (frobeniusEquivFun p R b)

@[simp]
theorem frobeniusDualBasis_apply {L : Type v} [AddCommGroup L] [Module R L] {ι : Type w}
    [Fintype ι] (b : Module.Basis ι R L) (i : ι) (x : L) :
    frobeniusDualBasis p R b i x = (b.repr x i) ^ p := by
  classical
  rw [frobeniusDualBasis, Module.Basis.coe_ofEquivFun]
  simp only [frobeniusEquivFun, LinearEquiv.coe_symm_mk, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

@[simp]
theorem frobeniusDualBasis_repr_apply {L : Type v} [AddCommGroup L] [Module R L] {ι : Type w}
    [Fintype ι] (b : Module.Basis ι R L) (f : FrobeniusHom p R L R) (i : ι) :
    (frobeniusDualBasis p R b).repr f i = f (b i) := by
  rw [frobeniusDualBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

end FrobeniusHom

/-! ### Private Arithmetic Helper in Prime Characteristic -/

section PrimeCharHelpers

private lemma neg_one_pow_pred_prime {p : ℕ} [Fact p.Prime] (R : Type u) [CommRing R]
    [CharP R p] : (-1 : R) ^ (p - 1) = 1 :=
  (Fact.out : p.Prime).eq_two_or_odd'.elim
    (fun h2 ↦ by subst h2; exact (pow_one (-1 : R)).trans (CharTwo.neg_eq (1 : R)))
    fun hodd ↦ Even.neg_one_pow (Nat.Odd.sub_odd hodd odd_one)

end PrimeCharHelpers

/-! ### Iterated Brackets, `φ`-Compatibility, and Restricted `2`-Cochains -/

section IteratedBrackets

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

/-- Left-nested iterated bracket `[g, h, ..., h]` with `k` copies of `h`. -/
def iterRightBracket (g h : L) : ℕ → L
  | 0 => g
  | k + 1 => ⁅iterRightBracket g h k, h⁆

@[simp]
theorem iterRightBracket_zero (g h : L) : iterRightBracket g h 0 = g := (rfl)

@[simp]
theorem iterRightBracket_succ (g h : L) (k : ℕ) :
    iterRightBracket g h (k + 1) = ⁅iterRightBracket g h k, h⁆ := (rfl)

/-- Additivity of `iterRightBracket` in its first argument. -/
theorem iterRightBracket_add_left (g₁ g₂ h : L) (k : ℕ) :
    iterRightBracket (g₁ + g₂) h k = iterRightBracket g₁ h k + iterRightBracket g₂ h k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterRightBracket_succ, ih, add_lie]; rfl

/-- Homogeneity of `iterRightBracket` in its first argument. -/
theorem iterRightBracket_smul_left (a : R) (g h : L) (k : ℕ) :
    iterRightBracket (a • g) h k = a • iterRightBracket g h k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterRightBracket_succ, ih, smul_lie]; rfl

/-- Homogeneity of degree `k` of `iterRightBracket` in its second argument. -/
theorem iterRightBracket_smul_right (a : R) (g h : L) (k : ℕ) :
    iterRightBracket g (a • h) k = (a ^ k) • iterRightBracket g h k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterRightBracket_succ, ih, smul_lie, lie_smul, smul_smul, pow_succ, iterRightBracket_succ]

variable (R)

/-- Relation between `iterRightBracket` and powers of the adjoint operator `ad`. -/
theorem iterRightBracket_eq_neg_one_pow_ad_pow (g h : L) (k : ℕ) :
    iterRightBracket g h k = ((-1 : R) ^ k) • ((LieAlgebra.ad R L h) ^ k) g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterRightBracket_succ, ih, smul_lie, ← lie_skew, smul_neg, ← neg_smul,
      ← mul_neg_one ((-1 : R) ^ k), ← pow_succ, pow_succ' (LieAlgebra.ad R L h) k,
      mul_apply_eq_comp, LieAlgebra.ad_apply]

variable {R}

/-- Naturality of `iterRightBracket` under any Lie algebra homomorphism. -/
theorem map_iterRightBracket {L' : Type w} [LieRing L'] [LieAlgebra R L']
    (f : L →ₗ⁅R⁆ L') (g h : L) (k : ℕ) :
    f (iterRightBracket g h k) = iterRightBracket (f g) (f h) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterRightBracket_succ, f.map_lie, ih, iterRightBracket_succ]

/-- Left-nested bracket starting at `⁅g, h⁆` and folding a word of choices `true ↦ g`,
`false ↦ h`. -/
def wordBracket (g h : L) (l : List Bool) : L :=
  l.foldl (fun acc b ↦ ⁅acc, if b then g else h⁆) ⁅g, h⁆

@[simp]
theorem wordBracket_nil (g h : L) : wordBracket g h [] = ⁅g, h⁆ := (rfl)

/-- Appending one letter to `wordBracket` applies one outer right bracket. -/
theorem wordBracket_concat (g h : L) (l : List Bool) (b : Bool) :
    wordBracket g h (l ++ [b]) = ⁅wordBracket g h l, if b then g else h⁆ := by
  simp [wordBracket, List.foldl_append]

/-- Naturality of `wordBracket` under any Lie algebra homomorphism. -/
theorem map_wordBracket {L' : Type w} [LieRing L'] [LieAlgebra R L']
    (f : L →ₗ⁅R⁆ L') (g h : L) (l : List Bool) :
    f (wordBracket g h l) = wordBracket (f g) (f h) l := by
  induction l using List.reverseRecOn with
  | nil => exact f.map_lie g h
  | append_singleton l b ih =>
    rw [wordBracket_concat, f.map_lie, ih, wordBracket_concat]
    cases b <;> rfl

end IteratedBrackets

section PhiCompat

private def rightWordBracket {L : Type v} [LieRing L] (x y : L) (l : List Bool) : L :=
  l.foldl (fun acc b ↦ ⁅if b then x else y, acc⁆) ⁅y, x⁆

private lemma rightWordBracket_nil {L : Type v} [LieRing L] (x y : L) :
    rightWordBracket x y [] = ⁅y, x⁆ := (rfl)

private lemma rightWordBracket_concat {L : Type v} [LieRing L] (x y : L) (l : List Bool)
    (b : Bool) :
    rightWordBracket x y (l ++ [b]) = ⁅if b then x else y, rightWordBracket x y l⁆ := by
  simp [rightWordBracket, List.foldl_append]

private lemma rightWordBracket_eq_neg_one_pow_wordBracket {R : Type u} [CommRing R]
    {L : Type v} [LieRing L] [LieAlgebra R L] (x y : L) (l : List Bool) :
    rightWordBracket x y l = ((-1 : R) ^ (l.length + 1)) • wordBracket x y l := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [rightWordBracket_nil, wordBracket_nil, ← lie_skew x y]
    simp
  | append_singleton l b ih =>
    rw [rightWordBracket_concat, wordBracket_concat, ih, lie_smul, ← lie_skew, smul_neg,
      ← neg_smul, ← mul_neg_one ((-1 : R) ^ (l.length + 1)), ← pow_succ, List.length_append,
      List.length_singleton, Nat.add_right_comm]

private lemma jacobsonCoeff_succ_eq_sum_rightWordBracket {L : Type v} [LieRing L] (x y : L) :
    ∀ (r k : ℕ), TauCeti.LieAlgebra.jacobsonCoeff x y (r + 1) k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin r → Bool ↦
        (Finset.univ.filter fun j ↦ w j = true).card = k),
        rightWordBracket x y (List.ofFn w) := by
  intro r
  induction r with
  | zero =>
    intro k
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext w
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ ↦ Finset.mem_univ _⟩
    cases k with
    | zero =>
      rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_zero,
        TauCeti.LieAlgebra.jacobsonCoeff_zero_zero, huniv]
      simp [rightWordBracket_nil]
    | succ k =>
      rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_succ, huniv]
      cases k with
      | zero =>
        rw [TauCeti.LieAlgebra.jacobsonCoeff_zero_zero,
          TauCeti.LieAlgebra.jacobsonCoeff_zero_succ]
        simp
      | succ k =>
        rw [TauCeti.LieAlgebra.jacobsonCoeff_zero_succ,
          TauCeti.LieAlgebra.jacobsonCoeff_zero_succ]
        simp
  | succ r ih =>
    intro k
    let e : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
      { toFun w := (Fin.init w, w (Fin.last r))
        invFun p := Fin.snoc p.1 p.2
        left_inv w := Fin.snoc_init_self w
        right_inv p := Prod.ext (by simp) (by simp) }
    have hcard : ∀ w : Fin (r + 1) → Bool,
        (Finset.univ.filter fun j : Fin (r + 1) ↦ w j = true).card =
          (Finset.univ.filter fun j : Fin r ↦ Fin.init w j = true).card +
            if w (Fin.last r) = true then 1 else 0 := by
      intro w
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      rfl
    have hofFn : ∀ w : Fin (r + 1) → Bool,
        List.ofFn w = List.ofFn (Fin.init w) ++ [w (Fin.last r)] := by
      intro w
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hsum_split :
        ∑ w ∈ Finset.univ.filter (fun w : Fin (r + 1) → Bool ↦
            (Finset.univ.filter fun j ↦ w j = true).card = k),
          rightWordBracket x y (List.ofFn w) =
        (∑ w' ∈ Finset.univ.filter (fun w' : Fin r → Bool ↦
            (Finset.univ.filter fun j ↦ w' j = true).card + 1 = k),
          ⁅x, rightWordBracket x y (List.ofFn w')⁆) +
        (∑ w' ∈ Finset.univ.filter (fun w' : Fin r → Bool ↦
            (Finset.univ.filter fun j ↦ w' j = true).card = k),
          ⁅y, rightWordBracket x y (List.ofFn w')⁆) := by
      rw [Finset.sum_filter]
      have hre := Equiv.sum_comp e.symm (fun w : Fin (r + 1) → Bool ↦
        if (Finset.univ.filter fun j ↦ w j = true).card = k then
          rightWordBracket x y (List.ofFn w)
        else 0)
      rw [← hre, Fintype.sum_prod_type_right, Fintype.sum_bool]
      congr 1
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        have h1 : (e.symm (w', true)) = Fin.snoc w' true := rfl
        rw [h1, hcard, Fin.init_snoc, Fin.snoc_last]
        simp only [↓reduceIte, hofFn, Fin.init_snoc, Fin.snoc_last, rightWordBracket_concat]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        have h1 : (e.symm (w', false)) = Fin.snoc w' false := rfl
        rw [h1, hcard, Fin.init_snoc, Fin.snoc_last]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hofFn, Fin.init_snoc, Fin.snoc_last,
          rightWordBracket_concat]
    rw [hsum_split]
    cases k with
    | zero =>
      rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_zero, ih 0, lie_sum]
      have h0 : ∑ w' ∈ Finset.univ.filter (fun w' : Fin r → Bool ↦
          (Finset.univ.filter fun j ↦ w' j = true).card + 1 = 0),
          ⁅x, rightWordBracket x y (List.ofFn w')⁆ = 0 := by
        apply Finset.sum_eq_zero
        intro w' hw'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
        omega
      rw [h0, zero_add]
    | succ k =>
      rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_succ, ih k, ih (k + 1), lie_sum, lie_sum]
      congr 1

/-- **Word expansion of Jacobson's commutator sum**: in any Lie algebra over `R` of prime
characteristic `p`, `TauCeti.LieAlgebra.jacobson p x y` expands as the sum over all words
`w : Fin (p - 2) → Bool` of `(#g)⁻¹ • [x, y, g_3, ..., g_p]`. -/
theorem jacobson_eq_sum_wordBracket (p : ℕ) (R : Type u) [Fact p.Prime] [CommRing R]
    [CharP R p] {L : Type v} [LieRing L] [LieAlgebra R L] (x y : L) :
    TauCeti.LieAlgebra.jacobson p x y =
      ∑ w : Fin (p - 2) → Bool,
        (((1 + (Finset.univ.filter fun j ↦ w j = true).card : ZMod p)⁻¹.val : ℕ) : R) •
          wordBracket x y (List.ofFn w) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hsub : p - 1 = (p - 2) + 1 := by omega
  rw [TauCeti.LieAlgebra.jacobson_def]
  have hterm : ∀ j ∈ Finset.range (p - 1),
      ((j : ZMod p) + 1)⁻¹.val • TauCeti.LieAlgebra.jacobsonCoeff x y (p - 1) j =
        ∑ w ∈ Finset.univ.filter (fun w : Fin (p - 2) → Bool ↦
          (Finset.univ.filter fun k ↦ w k = true).card = j),
          (((1 + (Finset.univ.filter fun k ↦ w k = true).card : ZMod p)⁻¹.val : ℕ) : R) •
            wordBracket x y (List.ofFn w) := by
    intro j _
    rw [hsub, jacobsonCoeff_succ_eq_sum_rightWordBracket, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [hw, add_comm (j : ZMod p) 1, ← Nat.cast_smul_eq_nsmul R,
      rightWordBracket_eq_neg_one_pow_wordBracket (R := R), List.length_ofFn, ← hsub,
      neg_one_pow_pred_prime (p := p) R, one_smul]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (p - 1))
    (g := fun w : Fin (p - 2) → Bool ↦ (Finset.univ.filter fun j ↦ w j = true).card)]
  intro w _
  rw [Finset.mem_range]
  have hle : (Finset.univ.filter fun j : Fin (p - 2) ↦ w j = true).card ≤ p - 2 := by
    calc
      (Finset.univ.filter fun j : Fin (p - 2) ↦ w j = true).card ≤
          (Finset.univ : Finset (Fin (p - 2))).card := Finset.card_filter_le _ _
      _ = p - 2 := Fintype.card_fin (p - 2)
  omega

variable (p : ℕ) (R : Type u) [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

/-- Single word summand of the `φ`-compatibility sum attached to `w : Fin (p - 2) → Bool`. -/
def phiCompatWord (φ : ScalarTwoCochain R L) (g h : L) (w : Fin (p - 2) → Bool) : R :=
  if h3 : 3 ≤ p then
    let cnt := 1 + (Finset.univ.filter fun j : Fin (p - 2) ↦ w j = true).card
    let pref := List.ofFn (fun j : Fin (p - 3) ↦ w ⟨j.val, by omega⟩)
    let last := if w ⟨p - 3, by omega⟩ then g else h
    (((cnt : ZMod p)⁻¹.val : ℕ) : R) * eval₂ φ (wordBracket g h pref) last
  else
    eval₂ φ g h

/-- Explicit definition of `phiCompatWord`. -/
theorem phiCompatWord_def (φ : ScalarTwoCochain R L) (g h : L) (w : Fin (p - 2) → Bool) :
    phiCompatWord p R φ g h w =
      if h3 : 3 ≤ p then
        let cnt := 1 + (Finset.univ.filter fun j : Fin (p - 2) ↦ w j = true).card
        let pref := List.ofFn (fun j : Fin (p - 3) ↦ w ⟨j.val, by omega⟩)
        let last := if w ⟨p - 3, by omega⟩ then g else h
        (((cnt : ZMod p)⁻¹.val : ℕ) : R) * eval₂ φ (wordBracket g h pref) last
      else
        eval₂ φ g h := (rfl)

/-- The `φ`-compatibility defect `∑_{w : Fin (p - 2) → Bool} phiCompatWord p R φ g h w`. -/
def phiCompatSum (φ : ScalarTwoCochain R L) (g h : L) : R :=
  ∑ w : Fin (p - 2) → Bool, phiCompatWord p R φ g h w

/-- Explicit definition of `phiCompatSum`. -/
theorem phiCompatSum_def (φ : ScalarTwoCochain R L) (g h : L) :
    phiCompatSum p R φ g h = ∑ w : Fin (p - 2) → Bool, phiCompatWord p R φ g h w := (rfl)

@[simp]
theorem phiCompatSum_zero (g h : L) : phiCompatSum p R (0 : ScalarTwoCochain R L) g h = 0 := by
  rw [phiCompatSum_def]
  apply Finset.sum_eq_zero
  intro w _
  rw [phiCompatWord_def]
  by_cases h3 : 3 ≤ p <;> simp [h3]

/-- Additivity of `phiCompatSum` in `φ`. -/
theorem phiCompatSum_add (φ₁ φ₂ : ScalarTwoCochain R L) (g h : L) :
    phiCompatSum p R (φ₁ + φ₂) g h = phiCompatSum p R φ₁ g h + phiCompatSum p R φ₂ g h := by
  simp only [phiCompatSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [phiCompatWord_def, phiCompatWord_def, phiCompatWord_def]
  by_cases h3 : 3 ≤ p <;> simp [h3, mul_add]

/-- Homogeneity of `phiCompatSum` in `φ`. -/
theorem phiCompatSum_smul (a : R) (φ : ScalarTwoCochain R L) (g h : L) :
    phiCompatSum p R (a • φ) g h = a * phiCompatSum p R φ g h := by
  simp only [phiCompatSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [phiCompatWord_def, phiCompatWord_def]
  by_cases h3 : 3 ≤ p
  · simp only [h3, ↓reduceDIte, eval₂_smul]; ring
  · simp only [h3, ↓reduceDIte, eval₂_smul]

/-- Negation of `phiCompatSum` in `φ`. -/
theorem phiCompatSum_neg (φ : ScalarTwoCochain R L) (g h : L) :
    phiCompatSum p R (-φ) g h = -phiCompatSum p R φ g h := by
  simpa using phiCompatSum_smul p R (-1 : R) φ g h

/-- Subtraction of `phiCompatSum` in `φ`. -/
theorem phiCompatSum_sub (φ₁ φ₂ : ScalarTwoCochain R L) (g h : L) :
    phiCompatSum p R (φ₁ - φ₂) g h = phiCompatSum p R φ₁ g h - phiCompatSum p R φ₂ g h := by
  rw [sub_eq_add_neg, phiCompatSum_add, phiCompatSum_neg, sub_eq_add_neg]

/-- If `p ≥ 3` and `φ` vanishes on `[L, L] × L`, then `phiCompatSum p R φ g h = 0`. -/
theorem phiCompatSum_eq_zero_of_eval₂_lie_eq_zero (hp3 : 3 ≤ p) (φ : ScalarTwoCochain R L)
    (hφ : ∀ x y z : L, eval₂ φ ⁅x, y⁆ z = 0) (g h : L) :
    phiCompatSum p R φ g h = 0 := by
  have hwb : ∀ l : List Bool, ∃ a b : L, wordBracket g h l = ⁅a, b⁆ := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨g, h, rfl⟩
    | append_singleton l b _ =>
      exact ⟨wordBracket g h l, if b then g else h, wordBracket_concat g h l b⟩
  rw [phiCompatSum_def]
  apply Finset.sum_eq_zero
  intro w _
  rw [phiCompatWord_def]
  simp only [hp3, ↓reduceDIte]
  obtain ⟨a, b, hab⟩ := hwb _
  rw [hab, hφ, mul_zero]

/-- A map `ω : L → R` is **`φ`-compatible** if it is `p`-homogeneous and satisfies
`ω(g + h) = ω(g) + ω(h) + phiCompatSum p R φ g h`. -/
def IsPhiCompatible (φ : ScalarTwoCochain R L) (ω : L → R) : Prop :=
  (∀ (a : R) (g : L), ω (a • g) = a ^ p * ω g) ∧
    (∀ g h : L, ω (g + h) = ω g + ω h + phiCompatSum p R φ g h)

@[simp]
theorem isPhiCompatible_iff (φ : ScalarTwoCochain R L) (ω : L → R) :
    IsPhiCompatible p R φ ω ↔
      (∀ (a : R) (g : L), ω (a • g) = a ^ p * ω g) ∧
        (∀ g h : L, ω (g + h) = ω g + ω h + phiCompatSum p R φ g h) := Iff.rfl

/-- Sum of compatible maps is compatible with the sum of cochains. -/
theorem IsPhiCompatible.add {φ₁ φ₂ : ScalarTwoCochain R L} {ω₁ ω₂ : L → R}
    (h₁ : IsPhiCompatible p R φ₁ ω₁) (h₂ : IsPhiCompatible p R φ₂ ω₂) :
    IsPhiCompatible p R (φ₁ + φ₂) (ω₁ + ω₂) := by
  refine ⟨fun a g ↦ ?_, fun g h ↦ ?_⟩
  · simp only [Pi.add_apply, h₁.1, h₂.1]; ring
  · simp only [Pi.add_apply, h₁.2, h₂.2, phiCompatSum_add]; ring

/-- Scalar multiple of a compatible map is compatible with the scaled cochain. -/
theorem IsPhiCompatible.smul (a : R) {φ : ScalarTwoCochain R L} {ω : L → R}
    (hω : IsPhiCompatible p R φ ω) :
    IsPhiCompatible p R (a • φ) (a • ω) := by
  refine ⟨fun c g ↦ ?_, fun g h ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, hω.1]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, hω.2, phiCompatSum_smul]; ring

/-- Negation of a compatible map is compatible with the negated cochain. -/
theorem IsPhiCompatible.neg {φ : ScalarTwoCochain R L} {ω : L → R}
    (hω : IsPhiCompatible p R φ ω) :
    IsPhiCompatible p R (-φ) (-ω) := by
  simpa using hω.smul p R (-1 : R)

/-- Every `φ`-compatible map vanishes at `0` when `p` is prime. -/
theorem IsPhiCompatible.map_zero [Fact p.Prime] {φ : ScalarTwoCochain R L} {ω : L → R}
    (hω : IsPhiCompatible p R φ ω) : ω 0 = 0 := by
  simpa [zero_pow (Fact.out : p.Prime).ne_zero] using hω.1 0 0

end PhiCompat

section PhiCompatSmallPrimes

variable (R : Type u) [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

/-- Evaluation of `phiCompatSum` at `p = 2`: `phiCompatSum 2 R φ g h = eval₂ φ g h`. -/
theorem phiCompatSum_two (φ : ScalarTwoCochain R L) (g h : L) :
    phiCompatSum 2 R φ g h = eval₂ φ g h := by
  have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext w
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ ↦ Finset.mem_univ _⟩
  rw [phiCompatSum_def, huniv, Finset.sum_singleton, phiCompatWord_def]
  simp

/-- Evaluation of `phiCompatSum` at `p = 3`:
`phiCompatSum 3 R φ g h = (2⁻¹) * eval₂ φ ⁅g, h⁆ g + eval₂ φ ⁅g, h⁆ h`. -/
theorem phiCompatSum_three [CharP R 3] (φ : ScalarTwoCochain R L) (g h : L) :
    phiCompatSum 3 R φ g h =
      (((2 : ZMod 3)⁻¹.val : ℕ) : R) * eval₂ φ ⁅g, h⁆ g + eval₂ φ ⁅g, h⁆ h := by
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [phiCompatSum_def, ← Equiv.sum_comp e.symm, Fintype.sum_bool]
  have ht : phiCompatWord 3 R φ g h (e.symm true) =
      (((2 : ZMod 3)⁻¹.val : ℕ) : R) * eval₂ φ ⁅g, h⁆ g := by
    rw [phiCompatWord_def]
    simp [e]
  have hf : phiCompatWord 3 R φ g h (e.symm false) = eval₂ φ ⁅g, h⁆ h := by
    rw [phiCompatWord_def]
    simp [e]
  rw [ht, hf]

/-- Simplified form of `phiCompatSum` at `p = 3`: `-eval₂ φ ⁅g, h⁆ g + eval₂ φ ⁅g, h⁆ h`. -/
theorem phiCompatSum_three_eq_sub [CharP R 3] (φ : ScalarTwoCochain R L) (g h : L) :
    phiCompatSum 3 R φ g h = -eval₂ φ ⁅g, h⁆ g + eval₂ φ ⁅g, h⁆ h := by
  rw [phiCompatSum_three]
  have h2 : (((2 : ZMod 3)⁻¹.val : ℕ) : R) = -1 := by
    have hinv : (2 : ZMod 3)⁻¹ = 2 := by
      have hmul : (2 : ZMod 3) * 2 = 1 := by decide
      calc
        (2 : ZMod 3)⁻¹ = (2 : ZMod 3)⁻¹ * ((2 : ZMod 3) * 2) := by rw [hmul, mul_one]
        _ = ((2 : ZMod 3)⁻¹ * 2) * 2 := by rw [mul_assoc]
        _ = 1 * 2 := by rw [ZMod.inv_mul_of_unit (2 : ZMod 3) ⟨⟨2, 2, hmul, hmul⟩, rfl⟩]
        _ = 2 := one_mul _
    rw [hinv]
    have hval : ((2 : ZMod 3).val : ℕ) = 2 := rfl
    rw [hval]
    have h3 : ((2 : ℕ) : R) + 1 = 0 := by
      rw [show ((2 : ℕ) : R) + 1 = ((3 : ℕ) : R) by norm_num]
      exact CharP.cast_eq_zero R 3
    exact eq_neg_of_add_eq_zero_left h3
  rw [h2, neg_one_mul]

end PhiCompatSmallPrimes

section PhiCompatPrime

variable (p : ℕ) (R : Type u) [Fact p.Prime] [CommRing R] [CharP R p]
  {L : Type v} [LieRing L] [LieAlgebra R L]

private lemma ofTwoCocycle_bracket_eq {c : ScalarTwoCocycle R L}
    (x₁ y₁ : L) (x₂ y₂ : TrivialLieModule R L R) :
    ⁅LieAlgebra.ofProd c (x₁, x₂), LieAlgebra.ofProd c (y₁, y₂)⁆ =
      LieAlgebra.ofProd c (⁅x₁, y₁⁆, c.val x₁ y₁) := by
  rw [LieAlgebra.bracket_ofTwoCocycle]
  simp [trivial_lie_zero]

private lemma ofTwoCocycle_wordBracket_fst {c : ScalarTwoCocycle R L} (g h : L) (l : List Bool) :
    ((LieAlgebra.ofProd c).symm
      (wordBracket (LieAlgebra.ofProd c (g, 0)) (LieAlgebra.ofProd c (h, 0)) l)).1 =
      wordBracket g h l := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [wordBracket_nil, wordBracket_nil, ofTwoCocycle_bracket_eq]
    simp
  | append_singleton l b ih =>
    rw [wordBracket_concat, wordBracket_concat]
    set z := wordBracket (LieAlgebra.ofProd c (g, 0)) (LieAlgebra.ofProd c (h, 0)) l
    have hz : z = LieAlgebra.ofProd c (((LieAlgebra.ofProd c).symm z).1,
        ((LieAlgebra.ofProd c).symm z).2) := by
      simp
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      conv_lhs => rw [hz]
      rw [ofTwoCocycle_bracket_eq]
      simpa using congrArg (⁅·, h⁆) ih
    · simp only [↓reduceIte]
      conv_lhs => rw [hz]
      rw [ofTwoCocycle_bracket_eq]
      simpa using congrArg (⁅·, g⁆) ih

private lemma ofTwoCocycle_wordBracket_snd (c : ScalarTwoCocycle R L) (g h : L)
    (w : Fin (p - 2) → Bool) :
    TrivialLieModule.equiv R L R
      (((LieAlgebra.ofProd c).symm
        (wordBracket (LieAlgebra.ofProd c (g, 0)) (LieAlgebra.ofProd c (h, 0))
          (List.ofFn w))).2) *
      (((1 + (Finset.univ.filter fun j ↦ w j = true).card : ZMod p)⁻¹.val : ℕ) : R) =
      phiCompatWord p R c.val g h w := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases h3 : 3 ≤ p
  · rw [phiCompatWord_def]
    simp only [h3, ↓reduceDIte]
    have hsplit : List.ofFn w =
        List.ofFn (fun j : Fin (p - 3) ↦ w ⟨j.val, by omega⟩) ++ [w ⟨p - 3, by omega⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro n hn1 hn2
        by_cases hlt : n < p - 3
        · rw [List.getElem_append_left (by simpa using hlt)]
          simp
        · have heq : n = p - 3 := by simp at hn1; omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp
    rw [hsplit, wordBracket_concat]
    set z := wordBracket (LieAlgebra.ofProd c (g, 0)) (LieAlgebra.ofProd c (h, 0))
      (List.ofFn fun j : Fin (p - 3) ↦ w ⟨j.val, by omega⟩)
    have hz : z = LieAlgebra.ofProd c (((LieAlgebra.ofProd c).symm z).1,
        ((LieAlgebra.ofProd c).symm z).2) := by
      simp
    have hfst : ((LieAlgebra.ofProd c).symm z).1 =
        wordBracket g h (List.ofFn fun j : Fin (p - 3) ↦ w ⟨j.val, by omega⟩) :=
      ofTwoCocycle_wordBracket_fst R g h _
    have hcnt :
        (1 + (Finset.univ.filter fun j ↦ w j = true).card : ZMod p) =
          (((1 + (Finset.univ.filter fun j ↦ w j = true).card : ℕ) : ZMod p)) := by
      push_cast; rfl
    cases hw : w ⟨p - 3, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      conv_lhs => rw [hz]
      rw [ofTwoCocycle_bracket_eq]
      simp only [Equiv.symm_apply_apply, hfst, ← eval₂_def, hcnt, mul_comm]
    · simp only [↓reduceIte]
      conv_lhs => rw [hz]
      rw [ofTwoCocycle_bracket_eq]
      simp only [Equiv.symm_apply_apply, hfst, ← eval₂_def, hcnt, mul_comm]
  · have hp_eq : p = 2 := by omega
    subst hp_eq
    rw [phiCompatWord_def]
    simp only [show ¬ (3 ≤ 2) by omega, ↓reduceDIte]
    have hnil : List.ofFn w = [] := by
      apply List.eq_nil_of_length_eq_zero; simp
    have hcard : (Finset.univ.filter fun j : Fin 0 ↦ w j = true).card = 0 := by simp
    rw [hnil, hcard, wordBracket_nil, ofTwoCocycle_bracket_eq]
    simp [eval₂_def]

/-- In the central extension `LieAlgebra.ofTwoCocycle c`, the second coordinate of the Jacobson
sum `TauCeti.LieAlgebra.jacobson p (g, 0) (h, 0)` equals `phiCompatSum p R c.1 g h`. -/
theorem phiCompatSum_eq_snd_jacobson (c : ScalarTwoCocycle R L) (g h : L) :
    TrivialLieModule.equiv R L R
      (((LieAlgebra.ofProd c).symm
        (TauCeti.LieAlgebra.jacobson p
          (LieAlgebra.ofProd c (g, 0)) (LieAlgebra.ofProd c (h, 0)))).2) =
      phiCompatSum p R c.val g h := by
  let proj₂ : LieAlgebra.ofTwoCocycle c →ₗ[R] R :=
    { toFun x := TrivialLieModule.equiv R L R ((LieAlgebra.ofProd c).symm x).2
      map_add' x y := by simp
      map_smul' a x := by simp }
  change proj₂ (TauCeti.LieAlgebra.jacobson p
      (LieAlgebra.ofProd c (g, 0)) (LieAlgebra.ofProd c (h, 0))) = _
  rw [jacobson_eq_sum_wordBracket p R, map_sum, phiCompatSum_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  exact ofTwoCocycle_wordBracket_snd p R c g h w

/-- On an exact `2`-cochain `d₁Pos R L ψ`, `phiCompatSum` recovers `ψ` applied to the Jacobson
commutator sum `TauCeti.LieAlgebra.jacobson p g h`. -/
theorem phiCompatSum_d₁Pos (ψ : ScalarOneCochain R L) (g h : L) :
    phiCompatSum p R (d₁Pos R L ψ) g h =
      toDual R L ψ (TauCeti.LieAlgebra.jacobson p g h) := by
  rw [jacobson_eq_sum_wordBracket p R, map_sum, phiCompatSum_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases h3 : 3 ≤ p
  · rw [phiCompatWord_def]
    simp only [h3, ↓reduceDIte]
    have hsplit : List.ofFn w =
        List.ofFn (fun j : Fin (p - 3) ↦ w ⟨j.val, by omega⟩) ++ [w ⟨p - 3, by omega⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro n hn1 _
        by_cases hlt : n < p - 3
        · rw [List.getElem_append_left (by simpa using hlt)]; simp
        · have heq : n = p - 3 := by simp at hn1; omega
          subst heq
          rw [List.getElem_append_right (by simp)]; simp
    rw [hsplit, wordBracket_concat, eval₂_d₁Pos]
    have hcnt :
        (((1 + (Finset.univ.filter fun j ↦ w j = true).card : ℕ) : ZMod p)) =
          (1 + (Finset.univ.filter fun j ↦ w j = true).card : ZMod p) := by
      push_cast; rfl
    rw [hcnt]
  · have hp_eq : p = 2 := by omega
    subst hp_eq
    rw [phiCompatWord_def]
    simp only [show ¬ (3 ≤ 2) by omega, ↓reduceDIte]
    have hnil : List.ofFn w = [] := by
      apply List.eq_nil_of_length_eq_zero; simp
    have hcard : (Finset.univ.filter fun j : Fin 0 ↦ w j = true).card = 0 := by simp
    rw [hnil, hcard, wordBracket_nil, eval₂_d₁Pos]
    simp

/-- A map `ω : L → R` is `0`-compatible iff it is a Frobenius-semilinear functional. -/
theorem isPhiCompatible_zero_iff (ω : L → R) :
    IsPhiCompatible p R (0 : ScalarTwoCochain R L) ω ↔ ∃ f : FrobeniusHom p R L R, ⇑f = ω := by
  constructor
  · rintro ⟨hsmul, hadd⟩
    refine ⟨{ toFun := ω
              map_add' := fun x y ↦ by simpa using hadd x y
              map_smul' := fun a x ↦ by simpa [frobenius_def] using hsmul a x }, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun a g ↦ frobeniusHom_smul_scalar f a g, fun g h ↦ by simp⟩

/-- Difference of two `φ`-compatible maps is a Frobenius-semilinear functional. -/
theorem IsPhiCompatible.sub_mem_frobeniusHom {φ : ScalarTwoCochain R L} {ω₁ ω₂ : L → R}
    (h₁ : IsPhiCompatible p R φ ω₁) (h₂ : IsPhiCompatible p R φ ω₂) :
    ∃ f : FrobeniusHom p R L R, ⇑f = ω₁ - ω₂ := by
  rw [← isPhiCompatible_zero_iff (p := p) (R := R)]
  have h := h₁.add p R (h₂.neg p R)
  simpa [sub_eq_add_neg] using h

end PhiCompatPrime

section TwoCochainSection

variable (p : ℕ) (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Restricted `2`-cochains `C^2_*(L; R)`: pairs `(φ, ω)` where `φ` is a scalar `2`-cochain and
`ω : L → R` is `φ`-compatible. -/
@[ext]
structure TwoCochain where
  /-- The underlying ordinary scalar `2`-cochain `φ`. -/
  cochain : ScalarTwoCochain R L
  /-- The companion `φ`-compatible map `ω : L → R`. -/
  map : L → R
  /-- Compatibility condition relating `cochain` and `map`. -/
  compat : IsPhiCompatible p R cochain map

instance instZeroTwoCochain : Zero (TwoCochain p R L) :=
  ⟨⟨0, 0, by simp [IsPhiCompatible]⟩⟩

instance instAddTwoCochain : Add (TwoCochain p R L) :=
  ⟨fun x y ↦ ⟨x.cochain + y.cochain, x.map + y.map, x.compat.add p R y.compat⟩⟩

instance instNegTwoCochain : Neg (TwoCochain p R L) :=
  ⟨fun x ↦ ⟨-x.cochain, -x.map, x.compat.neg p R⟩⟩

instance instSubTwoCochain : Sub (TwoCochain p R L) :=
  ⟨fun x y ↦ ⟨x.cochain - y.cochain, x.map - y.map, by
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact x.compat.add p R (y.compat.neg p R)⟩⟩

instance instSMulTwoCochain : SMul R (TwoCochain p R L) :=
  ⟨fun a x ↦ ⟨a • x.cochain, a • x.map, x.compat.smul p R a⟩⟩

instance instAddCommGroupTwoCochain : AddCommGroup (TwoCochain p R L) where
  add_assoc a b c :=
    TwoCochain.ext (add_assoc a.cochain b.cochain c.cochain) (add_assoc a.map b.map c.map)
  zero_add a := TwoCochain.ext (zero_add a.cochain) (zero_add a.map)
  add_zero a := TwoCochain.ext (add_zero a.cochain) (add_zero a.map)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := TwoCochain.ext (add_comm a.cochain b.cochain) (add_comm a.map b.map)
  neg_add_cancel a := TwoCochain.ext (neg_add_cancel a.cochain) (neg_add_cancel a.map)
  sub_eq_add_neg a b :=
    TwoCochain.ext (sub_eq_add_neg a.cochain b.cochain) (sub_eq_add_neg a.map b.map)

instance instModuleTwoCochain : Module R (TwoCochain p R L) where
  one_smul x := TwoCochain.ext (one_smul R x.cochain) (one_smul R x.map)
  mul_smul a b x := TwoCochain.ext (mul_smul a b x.cochain) (mul_smul a b x.map)
  smul_zero a := TwoCochain.ext (smul_zero a) (smul_zero a)
  smul_add a x y := TwoCochain.ext (smul_add a x.cochain y.cochain) (smul_add a x.map y.map)
  add_smul a b x := TwoCochain.ext (add_smul a b x.cochain) (add_smul a b x.map)
  zero_smul x := TwoCochain.ext (zero_smul R x.cochain) (zero_smul R x.map)

variable {p R L}

@[simp] theorem TwoCochain.zero_cochain : (0 : TwoCochain p R L).cochain = 0 := (rfl)

@[simp] theorem TwoCochain.zero_map : (0 : TwoCochain p R L).map = 0 := (rfl)

@[simp] theorem TwoCochain.add_cochain (x y : TwoCochain p R L) :
    (x + y).cochain = x.cochain + y.cochain := (rfl)

@[simp] theorem TwoCochain.add_map (x y : TwoCochain p R L) :
    (x + y).map = x.map + y.map := (rfl)

@[simp] theorem TwoCochain.neg_cochain (x : TwoCochain p R L) : (-x).cochain = -x.cochain := (rfl)

@[simp] theorem TwoCochain.neg_map (x : TwoCochain p R L) : (-x).map = -x.map := (rfl)

@[simp] theorem TwoCochain.sub_cochain (x y : TwoCochain p R L) :
    (x - y).cochain = x.cochain - y.cochain := (rfl)

@[simp] theorem TwoCochain.sub_map (x y : TwoCochain p R L) :
    (x - y).map = x.map - y.map := (rfl)

@[simp] theorem TwoCochain.smul_cochain (a : R) (x : TwoCochain p R L) :
    (a • x).cochain = a • x.cochain := (rfl)

@[simp] theorem TwoCochain.smul_map (a : R) (x : TwoCochain p R L) :
    (a • x).map = a • x.map := (rfl)

variable (p R L)

/-- Forgetful projection `C^2_*(L; R) → C^2(L; R)` sending `(φ, ω) ↦ φ`. -/
def TwoCochain.fst : TwoCochain p R L →ₗ[R] ScalarTwoCochain R L where
  toFun x := x.cochain
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem TwoCochain.fst_apply (x : TwoCochain p R L) : TwoCochain.fst p R L x = x.cochain := (rfl)

/-- Inclusion `FrobeniusHom p R L R → C^2_*(L; R)` sending `f ↦ (0, f)`. -/
def TwoCochain.ofFrobeniusHom [Fact p.Prime] [CharP R p] :
    FrobeniusHom p R L R →ₗ[R] TwoCochain p R L where
  toFun f := ⟨0, f, (isPhiCompatible_zero_iff (p := p) (R := R) f).mpr ⟨f, rfl⟩⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp]
theorem TwoCochain.ofFrobeniusHom_cochain [Fact p.Prime] [CharP R p] (f : FrobeniusHom p R L R) :
    (TwoCochain.ofFrobeniusHom p R L f).cochain = 0 := (rfl)

@[simp]
theorem TwoCochain.ofFrobeniusHom_map [Fact p.Prime] [CharP R p] (f : FrobeniusHom p R L R) :
    (TwoCochain.ofFrobeniusHom p R L f).map = ⇑f := (rfl)

end TwoCochainSection

/-! ### PBW Existence and Uniqueness of `φ`-Compatible Maps -/

section PBWExistence

attribute [local instance 100] LieRing.ofAssociativeRing

private def centralExtLinearEquiv {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] (c : ScalarTwoCocycle R L) :
    LieAlgebra.ofTwoCocycle c ≃ₗ[R] L × R where
  toFun x := (((LieAlgebra.ofProd c).symm x).1,
    TrivialLieModule.equiv R L R ((LieAlgebra.ofProd c).symm x).2)
  invFun y := LieAlgebra.ofProd c (y.1, (TrivialLieModule.equiv R L R).symm y.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv x := by
    have hx : x = LieAlgebra.ofProd c (((LieAlgebra.ofProd c).symm x).1,
        ((LieAlgebra.ofProd c).symm x).2) := by simp
    conv_rhs => rw [hx]
    simp
  right_inv y := by simp

private def sumPUnitEquivWithBot (ι : Type w) : ι ⊕ PUnit.{w + 1} ≃ WithBot ι where
  toFun
    | Sum.inl i => (i : WithBot ι)
    | Sum.inr _ => ⊥
  invFun
    | Option.some i => Sum.inl i
    | Option.none => Sum.inr PUnit.unit
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr PUnit.unit => rfl
  right_inv
    | Option.some _ => rfl
    | Option.none => rfl

private noncomputable def centralExtBasis {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) : Module.Basis (WithBot ι) R (LieAlgebra.ofTwoCocycle c) :=
  ((b.prod (Module.Basis.singleton PUnit.{w + 1} R)).map (centralExtLinearEquiv c).symm).reindex
    (sumPUnitEquivWithBot ι)

private lemma centralExtBasis_some {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) (i : ι) :
    centralExtBasis b c (i : WithBot ι) = LieAlgebra.ofProd c (b i, 0) := by
  simp [centralExtBasis, sumPUnitEquivWithBot, centralExtLinearEquiv]

private lemma centralExtBasis_repr_bot {R : Type u} [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) (x : LieAlgebra.ofTwoCocycle c) :
    (centralExtBasis b c).repr x ⊥ =
      TrivialLieModule.equiv R L R ((LieAlgebra.ofProd c).symm x).2 := by
  simp [centralExtBasis, sumPUnitEquivWithBot, centralExtLinearEquiv]

variable (p : ℕ) (R : Type u) [Fact p.Prime] [CommRing R] [CharP R p]
  {L : Type v} [LieRing L] [LieAlgebra R L]

private noncomputable def tildeMapOfOrder {ι : Type w} [LinearOrder ι] (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) (g : L) : R :=
  ((centralExtBasis b c).pbwEval
    (_root_.UniversalEnvelopingAlgebra.ι R (LieAlgebra.ofProd c (g, 0)) ^ p)).coeff
    (Finsupp.single (⊥ : WithBot ι) 1)

private lemma coeff_bot_pbwEval_ι {ι : Type w} [LinearOrder ι] (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) (x : LieAlgebra.ofTwoCocycle c) :
    ((centralExtBasis b c).pbwEval (_root_.UniversalEnvelopingAlgebra.ι R x)).coeff
      (Finsupp.single (⊥ : WithBot ι) 1) =
      TrivialLieModule.equiv R L R ((LieAlgebra.ofProd c).symm x).2 := by
  set bE := centralExtBasis b c
  have hsingle : ∀ k : WithBot ι,
      bE.pbwEval (_root_.UniversalEnvelopingAlgebra.ι R (bE k)) =
        MvPolynomial.monomial (Finsupp.single k 1) 1 := by
    intro k
    have hm : _root_.UniversalEnvelopingAlgebra.ι R (bE k) =
        TauCeti.UniversalEnvelopingAlgebra.pbwMonomial R (LieAlgebra.ofTwoCocycle c) bE [k] := by
      simp [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_cons,
        TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil]
    rw [hm, bE.pbwEval_pbwMonomial (List.pairwise_singleton _ _)]
    simp [Multiset.toFinsupp_singleton]
  have hx : x = ∑ k ∈ (bE.repr x).support, bE.repr x k • bE k := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (bE.linearCombination_repr x).symm
  conv_lhs => rw [hx]
  rw [map_sum, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ (bE.repr x).support,
      (bE.pbwEval (_root_.UniversalEnvelopingAlgebra.ι R (bE.repr x k • bE k))).coeff
        (Finsupp.single (⊥ : WithBot ι) 1) =
        if k = ⊥ then bE.repr x k else 0 := by
    intro k _
    rw [map_smul, map_smul, hsingle k, AddMonoidAlgebra.coeff_smul_apply,
      MvPolynomial.coeff_monomial]
    by_cases hk : k = ⊥
    · subst hk; simp
    · have hne : Finsupp.single k 1 ≠ Finsupp.single (⊥ : WithBot ι) 1 :=
        fun heq ↦ hk ((Finsupp.single_left_inj one_ne_zero).mp heq)
      simp [hk, hne.symm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : (⊥ : WithBot ι) ∈ (bE.repr x).support
  · simp [hmem, bE, centralExtBasis_repr_bot]
  · simp only [hmem, ↓reduceIte]
    rw [Finsupp.notMem_support_iff] at hmem
    rw [← centralExtBasis_repr_bot b c x]
    exact hmem.symm

private lemma isPhiCompatible_tildeMapOfOrder {ι : Type w} [LinearOrder ι]
    (b : Module.Basis ι R L) (c : ScalarTwoCocycle R L) :
    IsPhiCompatible p R c.val (tildeMapOfOrder p R b c) := by
  set bE := centralExtBasis b c
  let ev : _root_.UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c) →ₗ[R] R :=
    (MvPolynomial.lcoeff R (Finsupp.single (⊥ : WithBot ι) 1)).comp bE.pbwEval
  have hev : ∀ u, ev u = (bE.pbwEval u).coeff (Finsupp.single (⊥ : WithBot ι) 1) :=
    fun _ ↦ rfl
  have hcharU : CharP (_root_.UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c)) p :=
    ⟨fun n ↦ by
      rw [← CharP.cast_eq_zero_iff R p n]
      constructor
      · intro h
        have hn : (n : _root_.UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c)) =
            (n : R) • (1 : _root_.UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c)) := by
          rw [← map_natCast (algebraMap R _), Algebra.algebraMap_eq_smul_one]
        have h1 := congrArg (fun u ↦ (MvPolynomial.lcoeff R 0) (bE.pbwEval u)) (hn.symm.trans h)
        rw [map_smul, map_smul, bE.pbwEval_one, map_zero, map_zero, MvPolynomial.lcoeff_apply,
          MvPolynomial.coeff_one] at h1
        simp only [↓reduceIte, smul_eq_mul, mul_one] at h1
        exact h1
      · intro h
        rw [← map_natCast (algebraMap R _), h, map_zero]⟩
  have _ : ExpChar (_root_.UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c)) p :=
    ExpChar.prime Fact.out
  refine ⟨fun a g ↦ ?_, fun g h ↦ ?_⟩
  · change ev (_root_.UniversalEnvelopingAlgebra.ι R (LieAlgebra.ofProd c (a • g, 0)) ^ p) =
      a ^ p * ev (_root_.UniversalEnvelopingAlgebra.ι R (LieAlgebra.ofProd c (g, 0)) ^ p)
    have hsm : LieAlgebra.ofProd c (a • g, (0 : TrivialLieModule R L R)) =
        a • LieAlgebra.ofProd c (g, 0) := by
      rw [← LieAlgebra.of_smul]; simp
    rw [hsm, map_smul, smul_pow, map_smul, smul_eq_mul]
  · set x := LieAlgebra.ofProd c (g, (0 : TrivialLieModule R L R))
    set y := LieAlgebra.ofProd c (h, (0 : TrivialLieModule R L R))
    have hxy : LieAlgebra.ofProd c (g + h, (0 : TrivialLieModule R L R)) = x + y := by
      rw [← LieAlgebra.of_add]; simp
    change ev (_root_.UniversalEnvelopingAlgebra.ι R (LieAlgebra.ofProd c (g + h, 0)) ^ p) =
      ev (_root_.UniversalEnvelopingAlgebra.ι R x ^ p) +
        ev (_root_.UniversalEnvelopingAlgebra.ι R y ^ p) + phiCompatSum p R c.val g h
    rw [hxy, map_add, TauCeti.LieAlgebra.add_pow_eq_jacobson p, map_add, map_add]
    congr 1
    rw [← LieHom.map_jacobson (_root_.UniversalEnvelopingAlgebra.ι R) p x y, hev,
      coeff_bot_pbwEval_ι R b c]
    exact phiCompatSum_eq_snd_jacobson p R c g h

omit [Fact p.Prime] [CharP R p] in
private lemma tildeMapOfOrder_basis_eq_zero {ι : Type w} [LinearOrder ι]
    (b : Module.Basis ι R L) (c : ScalarTwoCocycle R L) (i : ι) :
    tildeMapOfOrder p R b c (b i) = 0 := by
  set bE := centralExtBasis b c
  rw [tildeMapOfOrder, ← centralExtBasis_some b c i]
  have hpow : _root_.UniversalEnvelopingAlgebra.ι R (bE (i : WithBot ι)) ^ p =
      TauCeti.UniversalEnvelopingAlgebra.pbwMonomial R (LieAlgebra.ofTwoCocycle c) bE
        (List.replicate p (i : WithBot ι)) := by
    induction p with
    | zero => simp [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil]
    | succ k ih =>
      rw [pow_succ', List.replicate_succ, TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_cons, ih]
  rw [hpow, bE.pbwEval_pbwMonomial (List.pairwise_replicate.mpr (Or.inr le_rfl)),
    MvPolynomial.coeff_monomial]
  have hne : Multiset.toFinsupp ((List.replicate p (i : WithBot ι) : List (WithBot ι)) :
      Multiset (WithBot ι)) ≠ Finsupp.single (⊥ : WithBot ι) 1 := by
    intro heq
    have hval := DFunLike.congr_fun heq ⊥
    simp [Multiset.toFinsupp_apply] at hval
  simp [hne.symm]

/-- The unique `c.1`-compatible map `L → R` attached to a `2`-cocycle `c : ScalarTwoCocycle R L`
and a basis `b : Module.Basis ι R L` that vanishes on every basis vector `b i`. -/
noncomputable def tildeMap {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) : L → R :=
  let : DecidableRel (WellOrderingRel : ι → ι → Prop) := Classical.decRel _
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  tildeMapOfOrder p R b c

/-- `tildeMap p R b c` is `c.1`-compatible. -/
theorem isPhiCompatible_tildeMap {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) :
    IsPhiCompatible p R c.val (tildeMap p R b c) := by
  let : DecidableRel (WellOrderingRel : ι → ι → Prop) := Classical.decRel _
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact isPhiCompatible_tildeMapOfOrder p R b c

omit [Fact p.Prime] [CharP R p] in
@[simp]
theorem tildeMap_basis_eq_zero {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) (i : ι) :
    tildeMap p R b c (b i) = 0 := by
  let : DecidableRel (WellOrderingRel : ι → ι → Prop) := Classical.decRel _
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact tildeMapOfOrder_basis_eq_zero p R b c i

/-- **Uniqueness of `tildeMap`**: any `c.1`-compatible map `ω : L → R` that vanishes on every
basis vector `b i` equals `tildeMap p R b c`. -/
theorem tildeMap_unique {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) {ω : L → R} (hω : IsPhiCompatible p R c.val ω)
    (hvan : ∀ i : ι, ω (b i) = 0) :
    ω = tildeMap p R b c := by
  obtain ⟨f, hf⟩ := hω.sub_mem_frobeniusHom p R (isPhiCompatible_tildeMap p R b c)
  funext x
  have hsub : f x = ω x - tildeMap p R b c x := congrFun hf x
  have hf0 : f x = 0 := by
    have hx : x = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
    rw [hx, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [frobeniusHom_smul_scalar]
    have hfi : f (b i) = 0 := by
      rw [congrFun hf (b i), Pi.sub_apply, hvan i, tildeMap_basis_eq_zero, sub_self]
    rw [hfi, mul_zero]
  exact sub_eq_zero.mp (hsub.symm.trans hf0)

@[simp]
theorem tildeMap_zero {ι : Type w} (b : Module.Basis ι R L) :
    tildeMap p R b (0 : ScalarTwoCocycle R L) = 0 :=
  (tildeMap_unique p R b 0 (by simp [IsPhiCompatible]) (fun _ ↦ rfl)).symm

/-- Additivity of `tildeMap` in the `2`-cocycle `c`. -/
theorem tildeMap_add {ι : Type w} (b : Module.Basis ι R L)
    (c₁ c₂ : ScalarTwoCocycle R L) :
    tildeMap p R b (c₁ + c₂) = tildeMap p R b c₁ + tildeMap p R b c₂ :=
  (tildeMap_unique p R b (c₁ + c₂)
    ((isPhiCompatible_tildeMap p R b c₁).add p R (isPhiCompatible_tildeMap p R b c₂))
    (fun i ↦ by simp [tildeMap_basis_eq_zero])).symm

/-- Homogeneity of `tildeMap` in the `2`-cocycle `c`. -/
theorem tildeMap_smul {ι : Type w} (b : Module.Basis ι R L)
    (a : R) (c : ScalarTwoCocycle R L) :
    tildeMap p R b (a • c) = a • tildeMap p R b c :=
  (tildeMap_unique p R b (a • c)
    ((isPhiCompatible_tildeMap p R b c).smul p R a)
    (fun i ↦ by simp [tildeMap_basis_eq_zero])).symm

/-- If `phiCompatSum p R c.1` vanishes identically, then `tildeMap p R b c = 0`. -/
theorem tildeMap_eq_zero_of_phiCompatSum_eq_zero {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) (hzero : ∀ g h : L, phiCompatSum p R c.val g h = 0) :
    tildeMap p R b c = 0 :=
  (tildeMap_unique p R b c ⟨fun _ _ ↦ by simp, fun g h ↦ by simp [hzero g h]⟩
    (fun _ ↦ rfl)).symm

/-- For `p ≥ 3`, if a `2`-cocycle `c` vanishes on `[L, L] × L`, then `tildeMap p R b c = 0`. -/
theorem tildeMap_eq_zero_of_eval₂_lie_eq_zero (hp3 : 3 ≤ p) {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) (hc : ∀ x y z : L, eval₂ c.val ⁅x, y⁆ z = 0) :
    tildeMap p R b c = 0 :=
  tildeMap_eq_zero_of_phiCompatSum_eq_zero p R b c
    (phiCompatSum_eq_zero_of_eval₂_lie_eq_zero p R hp3 c.val hc)

/-- Existence of a `c.1`-compatible map for any `2`-cocycle on a Lie algebra admitting a basis. -/
theorem exists_isPhiCompatible_of_basis {ι : Type w} (b : Module.Basis ι R L)
    (c : ScalarTwoCocycle R L) :
    ∃ ω : L → R, IsPhiCompatible p R c.val ω :=
  ⟨tildeMap p R b c, isPhiCompatible_tildeMap p R b c⟩

/-- **PBW existence of `φ`-compatible maps**: for any free `R`-Lie algebra (in particular any Lie
algebra over a field of prime characteristic `p`) and any `2`-cocycle `c`, there exists a
`c.1`-compatible map `ω : L → R`. -/
theorem exists_isPhiCompatible_of_mem_twoCocycle [Module.Free R L] (c : ScalarTwoCocycle R L) :
    ∃ ω : L → R, IsPhiCompatible p R c.val ω :=
  exists_isPhiCompatible_of_basis p R (Module.Free.chooseBasis R L) c

end PBWExistence

end LieAlgebra.RestrictedCohomology
