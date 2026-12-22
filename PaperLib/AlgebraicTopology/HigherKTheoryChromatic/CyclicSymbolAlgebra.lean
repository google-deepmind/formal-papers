module

public import PaperLib.Algebra.BrauerGroup.Torsion
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import TauCeti.Algebra.BrauerGroup.Real
public import TauCeti.Algebra.Quaternion.BrauerClass

import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.AdjoinRoot

/-!
# Degree-$m$ Cyclic Symbol Central Simple Algebras and Brauer $m$-Torsion Classes

For a field $F$, an integer $m \ge 1$ invertible in $F$, a primitive $m$-th root of unity
$\zeta \in \mu_m(F)$, and units $a, b \in F^\times$, this module constructs the degree-$m$
**cyclic symbol algebra**
$$
  (a, b)_\zeta \;=\; F\langle X, Y \rangle \big/ (X^m - a,\; Y^m - b,\; Y X - \zeta X Y)
$$
on canonical `FreeAlgebra`, `RingQuot`, `CSA`, `BrauerGroup`, `TauCeti.BrauerGroup.torsion`, and
`QuaternionAlgebra` carriers:

1. **Presentation and universal property**: `Algebra.CyclicSymbolRel`,
   `Algebra.CyclicSymbolAlgebra`, `genX`, `genY`, `cyclicLift`, `algHom_ext`, `unitX`, `unitY`.
2. **Monomial basis and dimension**: spanning of $\{X^i Y^j : 0 \le i, j < m\}$, clock-and-shift
   representation `cyclicEndoLift` over a stem factor of $T^m - a$, linear independence,
   `cyclicBasis`, and $\dim_F (a, b)_\zeta = m^2$ (`finrank_eq`).
3. **Central simplicity**: discrete Fourier projections `fourierProj` isolating monomial
   coordinates, proving `isCentral` and `isSimpleRing`.
4. **Brauer classes and $m$-torsion**: `cyclicSymbolCSA`, `cyclicSymbolBrauer`, matrix splitting
   $(1, b)_\zeta \simeq_F M_m(F)$ (`cyclicOneLeftAlgEquivMatrix`), right-slot tensor isomorphism
   and multiplicativity (`cyclicMulRightTensorAlgEquiv`, `cyclicSymbolBrauer_mul_right`), and
   $m$-torsion membership in `TauCeti.BrauerGroup.torsion F m` (`cyclicSymbolBrauerTorsion`).
5. **Quaternion bridge and real witnesses**: $(a, b)_{-1} \simeq_F \mathbb{H}[F, a, b]$
   (`cyclicTwoAlgEquivQuaternion`), identification with `TauCeti.BrauerGroup.quaternionClass`, and
   nontrivial separation witnesses over $\mathbb{R}$.

## Main declarations

- `Algebra.CyclicSymbolRel`, `Algebra.CyclicSymbolAlgebra`, `Algebra.CyclicSymbolAlgebra.genX`,
  `Algebra.CyclicSymbolAlgebra.genY`, `Algebra.CyclicSymbolAlgebra.cyclicLift`,
  `Algebra.CyclicSymbolAlgebra.algHom_ext`, `Algebra.CyclicSymbolAlgebra.unitX`,
  `Algebra.CyclicSymbolAlgebra.unitY`.
- `Algebra.CyclicSymbolAlgebra.cyclicMonomial`, `Algebra.CyclicSymbolAlgebra.cyclicDiagEndo`,
  `Algebra.CyclicSymbolAlgebra.cyclicShiftEndo`, `Algebra.CyclicSymbolAlgebra.cyclicEndoLift`,
  `Algebra.CyclicSymbolAlgebra.span_cyclicMonomials_eq_top`,
  `Algebra.CyclicSymbolAlgebra.linearIndependent_cyclicMonomial`,
  `Algebra.CyclicSymbolAlgebra.cyclicBasis`, `Algebra.CyclicSymbolAlgebra.finrank_eq`.
- `Algebra.CyclicSymbolAlgebra.fourierProj`, `Algebra.CyclicSymbolAlgebra.isCentral`,
  `Algebra.CyclicSymbolAlgebra.isSimpleRing`.
- `Algebra.cyclicSymbolCSA`, `Algebra.cyclicSymbolBrauer`,
  `Algebra.cyclicOneLeftAlgEquivMatrix`, `Algebra.cyclicSymbolBrauer_one_left`,
  `Algebra.cyclicMulRightTensorAlgEquiv`, `Algebra.cyclicSymbolBrauer_mul_right`,
  `Algebra.cyclicSymbolBrauer_one_right`, `Algebra.pow_cyclicSymbolBrauer_eq_one`,
  `Algebra.cyclicSymbolBrauer_mem_torsion`, `Algebra.cyclicSymbolBrauerTorsion`.
- `Algebra.cyclicTwoAlgEquivQuaternion`, `Algebra.cyclicSymbolBrauer_two_eq_quaternionClass`,
  `Algebra.cyclicSymbolBrauer_real_neg_one_ne_one`, `Algebra.cyclicSymbolBrauer_real_one_neg_one`,
  `Algebra.brauerGroupMulEquiv_cyclicSymbolBrauer_real`,
  `Algebra.cyclicSymbolBrauer_real_separates`.
-/

public section

open scoped Quaternion TensorProduct

universe u

namespace Algebra

/-! ### 1. Presentation and universal property -/

section Presentation

/-- Defining relations $X^m = a$, $Y^m = b$, and $Y X = \zeta X Y$ on `FreeAlgebra F (Fin 2)` for
the degree-$m$ cyclic symbol algebra $(a, b)_\zeta$. -/
inductive CyclicSymbolRel {F : Type u} [Field F] (m : ℕ) (a b : Fˣ) (ζ : F) :
    FreeAlgebra F (Fin 2) → FreeAlgebra F (Fin 2) → Prop
  /-- First power relation $X^m = a$. -/
  | powX : CyclicSymbolRel m a b ζ (FreeAlgebra.ι F 0 ^ m) (algebraMap F _ (a : F))
  /-- Second power relation $Y^m = b$. -/
  | powY : CyclicSymbolRel m a b ζ (FreeAlgebra.ι F 1 ^ m) (algebraMap F _ (b : F))
  /-- Skew-commutation relation $Y X = \zeta X Y$. -/
  | commYX : CyclicSymbolRel m a b ζ (FreeAlgebra.ι F 1 * FreeAlgebra.ι F 0)
      (algebraMap F _ ζ * (FreeAlgebra.ι F 0 * FreeAlgebra.ι F 1))

/-- The degree-$m$ cyclic symbol $F$-algebra
$(a, b)_\zeta = F\langle X, Y \rangle / (X^m - a, Y^m - b, Y X - \zeta X Y)$. -/
@[ext]
structure CyclicSymbolAlgebra {F : Type u} [Field F] (m : ℕ) (a b : Fˣ) (ζ : F) : Type u where
  /-- Underlying `RingQuot` element representing a class in $(a, b)_\zeta$. -/
  toRingQuot : RingQuot (CyclicSymbolRel m a b ζ)

namespace CyclicSymbolAlgebra

variable {F : Type u} [Field F] {m : ℕ} {a b : Fˣ} {ζ : F}

/-- Structural equivalence between `CyclicSymbolAlgebra m a b ζ` and its underlying `RingQuot`. -/
@[expose] def toRingQuotEquiv (m : ℕ) (a b : Fˣ) (ζ : F) :
    CyclicSymbolAlgebra m a b ζ ≃ RingQuot (CyclicSymbolRel m a b ζ) where
  toFun := toRingQuot
  invFun := mk
  left_inv | ⟨_⟩ => rfl
  right_inv _ := rfl

/-- Evaluating `toRingQuotEquiv` returns the underlying `RingQuot` element. -/
@[simp, grind =]
theorem toRingQuotEquiv_apply (x : CyclicSymbolAlgebra m a b ζ) :
    toRingQuotEquiv m a b ζ x = x.toRingQuot := (rfl)

/-- Evaluating `(toRingQuotEquiv m a b ζ).symm` wraps a `RingQuot` element via `mk`. -/
@[simp, grind =]
theorem toRingQuotEquiv_symm_apply (y : RingQuot (CyclicSymbolRel m a b ζ)) :
    (toRingQuotEquiv m a b ζ).symm y = ⟨y⟩ := (rfl)

/-- Ring structure on `CyclicSymbolAlgebra m a b ζ` transported from `RingQuot`. -/
noncomputable instance instRing : Ring (CyclicSymbolAlgebra m a b ζ) :=
  (toRingQuotEquiv m a b ζ).ring

/-- $F$-algebra structure on `CyclicSymbolAlgebra m a b ζ` transported from `RingQuot`. -/
noncomputable instance instAlgebra : Algebra F (CyclicSymbolAlgebra m a b ζ) :=
  (toRingQuotEquiv m a b ζ).algebra F

/-- $F$-algebra equivalence between `CyclicSymbolAlgebra m a b ζ` and `RingQuot`. -/
noncomputable def toRingQuotAlgEquiv (m : ℕ) (a b : Fˣ) (ζ : F) :
    CyclicSymbolAlgebra m a b ζ ≃ₐ[F] RingQuot (CyclicSymbolRel m a b ζ) where
  toFun := toRingQuot
  invFun := mk
  left_inv | ⟨_⟩ => rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `toRingQuotAlgEquiv` returns the underlying `RingQuot` element. -/
@[simp, grind =]
theorem toRingQuotAlgEquiv_apply (x : CyclicSymbolAlgebra m a b ζ) :
    toRingQuotAlgEquiv m a b ζ x = x.toRingQuot := (rfl)

/-- Evaluating `(toRingQuotAlgEquiv m a b ζ).symm` wraps a `RingQuot` element via `mk`. -/
@[simp, grind =]
theorem toRingQuotAlgEquiv_symm_apply (y : RingQuot (CyclicSymbolRel m a b ζ)) :
    (toRingQuotAlgEquiv m a b ζ).symm y = ⟨y⟩ := (rfl)

/-- Quotient $F$-algebra map `FreeAlgebra F (Fin 2) →ₐ[F] CyclicSymbolAlgebra m a b ζ`. -/
noncomputable def mkAlgHom (m : ℕ) (a b : Fˣ) (ζ : F) :
    FreeAlgebra F (Fin 2) →ₐ[F] CyclicSymbolAlgebra m a b ζ :=
  (toRingQuotAlgEquiv m a b ζ).symm.toAlgHom.comp (RingQuot.mkAlgHom F (CyclicSymbolRel m a b ζ))

/-- Definitional unfolding of `mkAlgHom`. -/
theorem mkAlgHom_def (m : ℕ) (a b : Fˣ) (ζ : F) :
    mkAlgHom (F := F) m a b ζ = (toRingQuotAlgEquiv m a b ζ).symm.toAlgHom.comp
      (RingQuot.mkAlgHom F (CyclicSymbolRel m a b ζ)) := (rfl)

/-- The quotient algebra homomorphism `mkAlgHom` is surjective. -/
theorem mkAlgHom_surjective (m : ℕ) (a b : Fˣ) (ζ : F) :
    Function.Surjective (mkAlgHom (F := F) m a b ζ) :=
  (toRingQuotAlgEquiv m a b ζ).symm.surjective.comp
    (RingQuot.mkAlgHom_surjective F (CyclicSymbolRel m a b ζ))

/-- First canonical generator $X \in (a, b)_\zeta$. -/
noncomputable def genX (m : ℕ) (a b : Fˣ) (ζ : F) : CyclicSymbolAlgebra m a b ζ :=
  mkAlgHom m a b ζ (FreeAlgebra.ι F 0)

/-- Second canonical generator $Y \in (a, b)_\zeta$. -/
noncomputable def genY (m : ℕ) (a b : Fˣ) (ζ : F) : CyclicSymbolAlgebra m a b ζ :=
  mkAlgHom m a b ζ (FreeAlgebra.ι F 1)

/-- Definitional unfolding of `genX`. -/
theorem genX_def (m : ℕ) (a b : Fˣ) (ζ : F) :
    genX m a b ζ = mkAlgHom m a b ζ (FreeAlgebra.ι F 0) := (rfl)

/-- Definitional unfolding of `genY`. -/
theorem genY_def (m : ℕ) (a b : Fˣ) (ζ : F) :
    genY m a b ζ = mkAlgHom m a b ζ (FreeAlgebra.ι F 1) := (rfl)

/-- First defining power relation $X^m = a$ in $(a, b)_\zeta$. -/
@[simp, grind =]
theorem genX_pow : genX m a b ζ ^ m = algebraMap F _ (a : F) := by
  rw [genX_def, ← map_pow, mkAlgHom_def, AlgHom.comp_apply,
    RingQuot.mkAlgHom_rel F CyclicSymbolRel.powX, AlgHom.commutes, AlgHom.commutes]

/-- Second defining power relation $Y^m = b$ in $(a, b)_\zeta$. -/
@[simp, grind =]
theorem genY_pow : genY m a b ζ ^ m = algebraMap F _ (b : F) := by
  rw [genY_def, ← map_pow, mkAlgHom_def, AlgHom.comp_apply,
    RingQuot.mkAlgHom_rel F CyclicSymbolRel.powY, AlgHom.commutes, AlgHom.commutes]

/-- Skew-commutation relation $Y X = \zeta X Y$ in $(a, b)_\zeta$. -/
theorem genY_mul_genX :
    genY m a b ζ * genX m a b ζ = algebraMap F _ ζ * (genX m a b ζ * genY m a b ζ) := by
  rw [genX, genY, ← map_mul, ← map_mul, mkAlgHom, AlgHom.comp_apply, AlgHom.comp_apply,
    RingQuot.mkAlgHom_rel F CyclicSymbolRel.commYX, map_mul, map_mul,
    AlgHom.commutes, AlgHom.commutes]

/-- Iterated skew-commutation $Y X^i = \zeta^i X^i Y$. -/
theorem genY_mul_genX_pow (i : ℕ) :
    genY m a b ζ * genX m a b ζ ^ i =
      algebraMap F _ (ζ ^ i) * (genX m a b ζ ^ i * genY m a b ζ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← mul_assoc, genY_mul_genX, ← Algebra.smul_def, smul_mul_assoc,
      mul_assoc (genX m a b ζ), ih, ← Algebra.smul_def, mul_smul_comm, smul_smul, ← pow_succ',
      Algebra.smul_def, mul_assoc]

/-- Doubly iterated skew-commutation $Y^j X^i = \zeta^{i j} X^i Y^j$. -/
theorem genY_pow_mul_genX_pow (j i : ℕ) :
    genY m a b ζ ^ j * genX m a b ζ ^ i =
      algebraMap F _ (ζ ^ (i * j)) * (genX m a b ζ ^ i * genY m a b ζ ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, genY_mul_genX_pow, ← Algebra.smul_def, mul_smul_comm, ← mul_assoc,
      ih, ← Algebra.smul_def, smul_mul_assoc, smul_smul, ← pow_add, add_comm i, ← mul_add_one,
      Algebra.smul_def, mul_assoc]

/-- Universal property of `CyclicSymbolAlgebra`: any pair $(x, y)$ in an $F$-algebra $A$
satisfying $x^m = a$, $y^m = b$, and $y x = \zeta x y$ induces $(a, b)_\zeta \to_F A$. -/
noncomputable def cyclicLift {A : Type*} [Ring A] [Algebra F A] (x y : A)
    (hx : x ^ m = algebraMap F A (a : F)) (hy : y ^ m = algebraMap F A (b : F))
    (hcomm : y * x = algebraMap F A ζ * (x * y)) :
    CyclicSymbolAlgebra m a b ζ →ₐ[F] A :=
  (RingQuot.liftAlgHom F
    ⟨FreeAlgebra.lift F (fun i : Fin 2 ↦ if i = 0 then x else y), by
      intro _ _ huv; cases huv <;> simpa using ‹_›⟩).comp (toRingQuotAlgEquiv m a b ζ).toAlgHom

/-- Definitional unfolding of `cyclicLift`. -/
theorem cyclicLift_def {A : Type*} [Ring A] [Algebra F A] (x y : A)
    (hx : x ^ m = algebraMap F A (a : F)) (hy : y ^ m = algebraMap F A (b : F))
    (hcomm : y * x = algebraMap F A ζ * (x * y)) :
    cyclicLift (m := m) (a := a) (b := b) (ζ := ζ) x y hx hy hcomm =
      (RingQuot.liftAlgHom F
        ⟨FreeAlgebra.lift F (fun i : Fin 2 ↦ if i = 0 then x else y), by
          intro _ _ huv; cases huv <;> simpa using ‹_›⟩).comp
        (toRingQuotAlgEquiv m a b ζ).toAlgHom := (rfl)

/-- The universal algebra homomorphism `cyclicLift` sends `genX` to $x$. -/
@[simp, grind =]
theorem cyclicLift_genX {A : Type*} [Ring A] [Algebra F A] (x y : A)
    (hx : x ^ m = algebraMap F A (a : F)) (hy : y ^ m = algebraMap F A (b : F))
    (hcomm : y * x = algebraMap F A ζ * (x * y)) :
    cyclicLift (m := m) (a := a) (b := b) (ζ := ζ) x y hx hy hcomm (genX m a b ζ) = x := by
  rw [cyclicLift_def, genX_def, mkAlgHom_def]
  simp

/-- The universal algebra homomorphism `cyclicLift` sends `genY` to $y$. -/
@[simp, grind =]
theorem cyclicLift_genY {A : Type*} [Ring A] [Algebra F A] (x y : A)
    (hx : x ^ m = algebraMap F A (a : F)) (hy : y ^ m = algebraMap F A (b : F))
    (hcomm : y * x = algebraMap F A ζ * (x * y)) :
    cyclicLift (m := m) (a := a) (b := b) (ζ := ζ) x y hx hy hcomm (genY m a b ζ) = y := by
  rw [cyclicLift_def, genY_def, mkAlgHom_def]
  simp

/-- Two $F$-algebra homomorphisms out of `CyclicSymbolAlgebra m a b ζ` agree if and only if they
agree on `genX` and `genY`. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra F A]
    {f g : CyclicSymbolAlgebra m a b ζ →ₐ[F] A}
    (hX : f (genX m a b ζ) = g (genX m a b ζ)) (hY : f (genY m a b ζ) = g (genY m a b ζ)) :
    f = g := by
  apply AlgHom.ext; intro z
  obtain ⟨w, rfl⟩ := mkAlgHom_surjective m a b ζ z
  exact DFunLike.congr_fun (FreeAlgebra.hom_ext (f := f.comp (mkAlgHom m a b ζ))
    (g := g.comp (mkAlgHom m a b ζ)) (funext fun i ↦ by fin_cases i; exacts [hX, hY])) w

/-- Invertible unit $X \in (a, b)_\zeta^\times$ when $1 \le m$. -/
noncomputable def unitX (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) : (CyclicSymbolAlgebra m a b ζ)ˣ where
  val := genX m a b ζ
  inv := algebraMap F _ ((a⁻¹ : Fˣ) : F) * genX m a b ζ ^ (m - 1)
  val_inv := by
    rw [← Algebra.smul_def, mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hm, genX_pow,
      Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]
  inv_val := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, genX_pow, ← map_mul, Units.inv_mul, map_one]

/-- Invertible unit $Y \in (a, b)_\zeta^\times$ when $1 \le m$. -/
noncomputable def unitY (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) : (CyclicSymbolAlgebra m a b ζ)ˣ where
  val := genY m a b ζ
  inv := algebraMap F _ ((b⁻¹ : Fˣ) : F) * genY m a b ζ ^ (m - 1)
  val_inv := by
    rw [← Algebra.smul_def, mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hm, genY_pow,
      Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]
  inv_val := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, genY_pow, ← map_mul, Units.inv_mul, map_one]

/-- The underlying algebra element of `unitX` is `genX`. -/
@[simp, grind =]
theorem val_unitX (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) :
    ((unitX hm a b ζ : _) : CyclicSymbolAlgebra m a b ζ) = genX m a b ζ := (rfl)

/-- The underlying algebra element of `unitY` is `genY`. -/
@[simp, grind =]
theorem val_unitY (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) :
    ((unitY hm a b ζ : _) : CyclicSymbolAlgebra m a b ζ) = genY m a b ζ := (rfl)

/-- Explicit inverse formula for `unitX`. -/
theorem val_unitX_inv (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) :
    (((unitX hm a b ζ)⁻¹ : _) : CyclicSymbolAlgebra m a b ζ) =
      algebraMap F _ ((a⁻¹ : Fˣ) : F) * genX m a b ζ ^ (m - 1) := (rfl)

/-- Explicit inverse formula for `unitY`. -/
theorem val_unitY_inv (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) :
    (((unitY hm a b ζ)⁻¹ : _) : CyclicSymbolAlgebra m a b ζ) =
      algebraMap F _ ((b⁻¹ : Fˣ) : F) * genY m a b ζ ^ (m - 1) := (rfl)

end CyclicSymbolAlgebra

end Presentation

/-! ### 2. Monomial basis and dimension -/

section MonomialBasis

namespace CyclicSymbolAlgebra

variable {F : Type u} [Field F] {m : ℕ} {a b : Fˣ} {ζ : F}

/-- Standard monomial $X^i Y^j \in (a, b)_\zeta$ indexed by $(i, j) \in \mathrm{Fin}\,m \times
\mathrm{Fin}\,m$. -/
noncomputable def cyclicMonomial (m : ℕ) (a b : Fˣ) (ζ : F) (ij : Fin m × Fin m) :
    CyclicSymbolAlgebra m a b ζ :=
  genX m a b ζ ^ ij.1.val * genY m a b ζ ^ ij.2.val

/-- Definitional unfolding of `cyclicMonomial`. -/
theorem cyclicMonomial_def (m : ℕ) (a b : Fˣ) (ζ : F) (ij : Fin m × Fin m) :
    cyclicMonomial m a b ζ ij = genX m a b ζ ^ ij.1.val * genY m a b ζ ^ ij.2.val := (rfl)

private lemma genX_mul_cyclicMonomial (hm : 1 ≤ m) (ij : Fin m × Fin m) :
    genX m a b ζ * cyclicMonomial m a b ζ ij ∈
      Submodule.span F (Set.range (cyclicMonomial (F := F) m a b ζ)) := by
  rw [cyclicMonomial, ← mul_assoc, ← pow_succ']
  by_cases hi : ij.1.val + 1 < m
  · exact Submodule.subset_span ⟨(⟨ij.1.val + 1, hi⟩, ij.2), rfl⟩
  · rw [show ij.1.val + 1 = m by omega, genX_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (a : F)
      (Submodule.subset_span ⟨(⟨0, by omega⟩, ij.2), by simp [cyclicMonomial]⟩)

private lemma genY_mul_cyclicMonomial (hm : 1 ≤ m) (ij : Fin m × Fin m) :
    genY m a b ζ * cyclicMonomial m a b ζ ij ∈
      Submodule.span F (Set.range (cyclicMonomial (F := F) m a b ζ)) := by
  rw [cyclicMonomial, ← mul_assoc, genY_mul_genX_pow, ← Algebra.smul_def, smul_mul_assoc,
    mul_assoc, ← pow_succ']
  refine Submodule.smul_mem _ (ζ ^ ij.1.val) ?_
  by_cases hj : ij.2.val + 1 < m
  · exact Submodule.subset_span ⟨(ij.1, ⟨ij.2.val + 1, hj⟩), rfl⟩
  · rw [show ij.2.val + 1 = m by omega, genY_pow, ← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (b : F)
      (Submodule.subset_span ⟨(ij.1, ⟨0, by omega⟩), by simp [cyclicMonomial]⟩)

/-- When $1 \le m$, the $m^2$ monomials $\{X^i Y^j : 0 \le i, j < m\}$ span $(a, b)_\zeta$ over
$F$. -/
theorem span_cyclicMonomials_eq_top (hm : 1 ≤ m) :
    Submodule.span F (Set.range (cyclicMonomial (F := F) m a b ζ)) = ⊤ := by
  set S := Submodule.span F (Set.range (cyclicMonomial (F := F) m a b ζ))
  have h1 : (1 : CyclicSymbolAlgebra m a b ζ) ∈ S :=
    Submodule.subset_span ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp [cyclicMonomial]⟩
  have hmul (g : CyclicSymbolAlgebra m a b ζ)
      (hg : ∀ ij, g * cyclicMonomial m a b ζ ij ∈ S) : ∀ s ∈ S, g * s ∈ S := fun s hs ↦
    Submodule.span_induction (fun _ ⟨ij, hij⟩ ↦ hij ▸ hg ij)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact S.add_mem hx hy)
      (fun r _ _ hx ↦ by rw [mul_smul_comm]; exact S.smul_mem r hx) hs
  let T : Subalgebra F (CyclicSymbolAlgebra m a b ζ) :=
    { carrier := { u | ∀ s ∈ S, u * s ∈ S }
      mul_mem' := fun hu hv s hs ↦ by rw [mul_assoc]; exact hu _ (hv s hs)
      one_mem' := fun s hs ↦ by simpa using hs
      add_mem' := fun hu hv s hs ↦ by rw [add_mul]; exact S.add_mem (hu s hs) (hv s hs)
      zero_mem' := fun _ _ ↦ by simp
      algebraMap_mem' := fun r s hs ↦ by rw [← Algebra.smul_def]; exact S.smul_mem r hs }
  rw [Submodule.eq_top_iff']; intro z
  obtain ⟨w, rfl⟩ := mkAlgHom_surjective m a b ζ z
  have hw : mkAlgHom m a b ζ w ∈ T := FreeAlgebra.induction F _
    (fun r ↦ by rw [AlgHom.commutes]; exact T.algebraMap_mem r)
    (fun i ↦ by
      fin_cases i
      · exact hmul _ (genX_mul_cyclicMonomial hm)
      · exact hmul _ (genY_mul_cyclicMonomial hm))
    (fun _ _ hu hv ↦ by rw [map_mul]; exact T.mul_mem hu hv)
    (fun _ _ hu hv ↦ by rw [map_add]; exact T.add_mem hu hv) w
  simpa using hw 1 h1

/-- Diagonal clock endomorphism on $K^m$ sending $v \mapsto (r \mapsto \alpha \zeta^r v_r)$. -/
def cyclicDiagEndo {K : Type*} [CommRing K] (m : ℕ) (α ζ : K) : Module.End K (Fin m → K) where
  toFun v r := α * ζ ^ r.val * v r
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]

/-- Coordinate evaluation of the clock endomorphism `cyclicDiagEndo`. -/
@[simp, grind =]
theorem cyclicDiagEndo_apply {K : Type*} [CommRing K] (m : ℕ) (α ζ : K)
    (v : Fin m → K) (r : Fin m) : cyclicDiagEndo m α ζ v r = α * ζ ^ r.val * v r := (rfl)

/-- Cyclic shift endomorphism on $K^m$ with wrap-around scalar $b$ at index $m - 1$. -/
def cyclicShiftEndo {K : Type*} [CommRing K] (m : ℕ) (b : K) : Module.End K (Fin m → K) where
  toFun v r := if h : r.val + 1 < m then v ⟨r.val + 1, h⟩
    else if hm : 0 < m then b * v ⟨0, hm⟩ else 0
  map_add' _ _ := funext fun r ↦ by
    by_cases h : r.val + 1 < m
    · simp [h]
    · by_cases hm : 0 < m <;> simp [h, hm, mul_add]
  map_smul' _ _ := funext fun r ↦ by
    by_cases h : r.val + 1 < m
    · simp [h]
    · by_cases hm : 0 < m <;> simp [h, hm, mul_left_comm]

/-- Coordinate evaluation of the cyclic shift endomorphism `cyclicShiftEndo`. -/
@[simp, grind =]
theorem cyclicShiftEndo_apply {K : Type*} [CommRing K] (m : ℕ) (b : K)
    (v : Fin m → K) (r : Fin m) :
    cyclicShiftEndo m b v r =
      if h : r.val + 1 < m then v ⟨r.val + 1, h⟩
      else if hm : 0 < m then b * v ⟨0, hm⟩ else 0 := (rfl)

private lemma cyclicDiagEndo_pow_apply {K : Type*} [CommRing K] (m : ℕ) (α ζ : K) (k : ℕ)
    (v : Fin m → K) (r : Fin m) :
    ((cyclicDiagEndo m α ζ ^ k) v) r = (α * ζ ^ r.val) ^ k * v r := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, cyclicDiagEndo_apply, ih, pow_succ']; ring

private lemma cyclicShiftEndo_pow_apply {K : Type*} [CommRing K] {m : ℕ} (hm : 1 ≤ m) (b : K)
    (j : ℕ) (hj : j ≤ m) (v : Fin m → K) (r : Fin m) :
    ((cyclicShiftEndo m b ^ j) v) r =
      if h : r.val + j < m then v ⟨r.val + j, h⟩ else b * v ⟨r.val + j - m, by omega⟩ := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, cyclicShiftEndo_apply]
    have hm0 : 0 < m := by omega
    by_cases hr1 : r.val + 1 < m
    · simp only [hr1, ↓reduceDIte, ih (by omega) ⟨r.val + 1, hr1⟩]
      by_cases hrj : r.val + 1 + j < m
      · simp only [hrj, show r.val + (j + 1) < m by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [hrj, show ¬ (r.val + (j + 1) < m) by omega, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
    · simp only [hr1, hm0, ↓reduceDIte, ih (by omega) ⟨0, hm0⟩, show 0 + j < m by omega,
        show ¬ (r.val + (j + 1) < m) by omega]
      congr 2; exact Fin.ext (by dsimp; omega)

private lemma cyclicShiftEndo_pow_self {K : Type*} [CommRing K] {m : ℕ} (hm : 1 ≤ m) (b : K) :
    cyclicShiftEndo m b ^ m = algebraMap K (Module.End K (Fin m → K)) b := by
  apply LinearMap.ext; intro v; funext r
  rw [cyclicShiftEndo_pow_apply hm b m le_rfl v r]
  simp [show ¬ (r.val + m < m) by omega]

private lemma cyclicShiftEndo_mul_diag {K : Type*} [CommRing K] {m : ℕ} (hm : 1 ≤ m) (α b ζ : K)
    (hζ : ζ ^ m = 1) :
    cyclicShiftEndo m b * cyclicDiagEndo m α ζ =
      algebraMap K (Module.End K (Fin m → K)) ζ *
        (cyclicDiagEndo m α ζ * cyclicShiftEndo m b) := by
  apply LinearMap.ext; intro v; funext r
  have hm0 : 0 < m := by omega
  by_cases hr1 : r.val + 1 < m
  · simp [hr1, pow_succ]; ring
  · have hrm : r.val + 1 = m := by omega
    simp only [mul_apply_eq_comp, Module.algebraMap_end_apply, cyclicDiagEndo_apply,
      cyclicShiftEndo_apply, hr1, hm0, ↓reduceDIte, pow_zero, Pi.smul_apply, smul_eq_mul]
    calc b * (α * 1 * v ⟨0, hm0⟩) = α * ζ ^ (r.val + 1) * (b * v ⟨0, hm0⟩) := by rw [hrm, hζ]; ring
      _ = ζ * (α * ζ ^ r.val * (b * v ⟨0, hm0⟩)) := by rw [pow_succ]; ring

private lemma primitiveRoot_char_sum {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (r r₀ : Fin m) :
    ∑ k : Fin m, ((ζ ^ r₀.val)⁻¹ * ζ ^ r.val) ^ k.val = if r = r₀ then (m : K) else 0 := by
  classical
  have hpow1 : ((ζ ^ r₀.val)⁻¹ * ζ ^ r.val) ^ m = 1 := by
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm r₀.val, mul_comm r.val, pow_mul, pow_mul,
      hζ.pow_eq_one, one_pow, one_pow, inv_one, one_mul]
  split_ifs with hrr
  · subst hrr; simp [inv_mul_cancel₀ (pow_ne_zero _ (hζ.ne_zero (by omega)))]
  · have hne : (ζ ^ r₀.val)⁻¹ * ζ ^ r.val ≠ 1 := fun h1 ↦ hrr (Fin.ext (hζ.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr r.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr r₀.isLt))
      ((inv_mul_eq_one₀ (pow_ne_zero _ (hζ.ne_zero (by omega)))).mp h1).symm))
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((ζ ^ r₀.val)⁻¹ * ζ ^ r.val) ^ k)]
    exact mul_right_cancel₀ (sub_ne_zero.mpr hne) (by rw [geom_sum_mul, hpow1, sub_self, zero_mul])

private lemma single_comp_proj_mem_span_cyclicEndo {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (m : K)) (α b : Kˣ) {ζ : K} (hζ : IsPrimitiveRoot ζ m) (r₀ s₀ : Fin m) :
    (LinearMap.single K (fun _ : Fin m ↦ K) r₀).comp (LinearMap.proj s₀) ∈
      Submodule.span K (Set.range fun ij : Fin m × Fin m ↦
        cyclicDiagEndo m (α : K) ζ ^ ij.1.val * cyclicShiftEndo m (b : K) ^ ij.2.val) := by
  classical
  set S := Submodule.span K (Set.range fun ij : Fin m × Fin m ↦
    cyclicDiagEndo m (α : K) ζ ^ ij.1.val * cyclicShiftEndo m (b : K) ^ ij.2.val)
  set j : ℕ := if r₀.val ≤ s₀.val then s₀.val - r₀.val else m + s₀.val - r₀.val
  have hj_lt : j < m := by dsimp [j]; split_ifs <;> omega
  set c : K := if r₀.val ≤ s₀.val then 1 else ((b⁻¹ : Kˣ) : K)
  have hsum_mem : (m : K)⁻¹ • c • ∑ i : Fin m, ((α : K) ^ i.val * ζ ^ (r₀.val * i.val))⁻¹ •
      (cyclicDiagEndo m (α : K) ζ ^ i.val * cyclicShiftEndo m (b : K) ^ j) ∈ S :=
    S.smul_mem _ (S.smul_mem _ (Submodule.sum_mem _ fun i _ ↦
      S.smul_mem _ (Submodule.subset_span ⟨(i, ⟨j, hj_lt⟩), rfl⟩)))
  convert hsum_mem using 1
  apply LinearMap.ext; intro v; funext r
  have hcancel (i : Fin m) (y : K) :
      ((α : K) ^ i.val * ζ ^ (r₀.val * i.val))⁻¹ * (((α : K) * ζ ^ r.val) ^ i.val * y) =
        ((ζ ^ r₀.val)⁻¹ * ζ ^ r.val) ^ i.val * y := by
    have hαi : (α : K) ^ i.val ≠ 0 := pow_ne_zero _ α.ne_zero
    rw [mul_inv, mul_pow, pow_mul, ← inv_pow, mul_pow]
    linear_combination (ζ ^ r₀.val)⁻¹ ^ i.val * (ζ ^ r.val) ^ i.val * y * inv_mul_cancel₀ hαi
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, mul_apply_eq_comp,
    cyclicDiagEndo_pow_apply, smul_eq_mul, hcancel, ← Finset.sum_mul,
    primitiveRoot_char_sum hm hζ r r₀]
  by_cases hrr : r = r₀
  · subst hrr
    simp only [↓reduceIte, Pi.single_eq_same, cyclicShiftEndo_pow_apply hm _ j hj_lt.le]
    dsimp [c, j]
    split_ifs with hrs hlt₁ hlt₂
    · rw [show (⟨r.val + (s₀.val - r.val), hlt₁⟩ : Fin m) = s₀ from Fin.ext (by dsimp; omega),
        one_mul, inv_mul_cancel_left₀ hunit.ne_zero]
    · omega
    · omega
    · rw [show (⟨r.val + (m + s₀.val - r.val) - m, by omega⟩ : Fin m) = s₀ from
        Fin.ext (by dsimp; omega), ← mul_assoc, mul_comm (m : K)⁻¹, mul_assoc ((b⁻¹ : Kˣ) : K),
        inv_mul_cancel_left₀ hunit.ne_zero, Units.inv_mul_cancel_left]
  · simp [hrr]

private lemma span_cyclicEndo_eq_top {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (m : K)) (α b : Kˣ) {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    Submodule.span K (Set.range fun ij : Fin m × Fin m ↦
      cyclicDiagEndo m (α : K) ζ ^ ij.1.val * cyclicShiftEndo m (b : K) ^ ij.2.val) = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']; intro f
  have hf : f = ∑ r₀ : Fin m, ∑ s₀ : Fin m, f (Pi.single s₀ 1) r₀ •
      ((LinearMap.single K (fun _ : Fin m ↦ K) r₀).comp (LinearMap.proj s₀)) := by
    apply LinearMap.ext; intro v; funext r
    have hv : v = ∑ s₀ : Fin m, v s₀ • Pi.single s₀ (1 : K) := by funext s; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, map_smul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [hf]
  exact Submodule.sum_mem _ fun r₀ _ ↦ Submodule.sum_mem _ fun s₀ _ ↦
    Submodule.smul_mem _ _ (single_comp_proj_mem_span_cyclicEndo hm hunit α b hζ r₀ s₀)

/-- Canonical clock-and-shift representation $(a, b)_\zeta \to_F \mathrm{End}_K(K^m)$ attached to a
root $\alpha \in K^\times$ of $\alpha^m = a$. -/
noncomputable def cyclicEndoLift {K : Type*} [Field K] [Algebra F K] {m : ℕ} (hm : 1 ≤ m)
    {a : Fˣ} (b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (α : Kˣ)
    (hα : (α : K) ^ m = algebraMap F K (a : F)) :
    CyclicSymbolAlgebra m a b ζ →ₐ[F] Module.End K (Fin m → K) :=
  cyclicLift (cyclicDiagEndo m (α : K) (algebraMap F K ζ))
    (cyclicShiftEndo m (algebraMap F K (b : F)))
    (by
      apply LinearMap.ext; intro v; funext r
      have hζK := (hζ.map_of_injective (algebraMap F K).injective).pow_eq_one
      rw [cyclicDiagEndo_pow_apply, mul_pow, ← pow_mul, mul_comm r.val, pow_mul, hζK, one_pow,
        mul_one, hα, IsScalarTower.algebraMap_apply F K (Module.End K (Fin m → K))]; rfl)
    ((cyclicShiftEndo_pow_self hm (algebraMap F K (b : F))).trans
      (IsScalarTower.algebraMap_apply F K (Module.End K (Fin m → K)) (b : F)).symm)
    ((cyclicShiftEndo_mul_diag hm (α : K) (algebraMap F K (b : F)) (algebraMap F K ζ)
      (hζ.map_of_injective (algebraMap F K).injective).pow_eq_one).trans
        (by rw [← IsScalarTower.algebraMap_apply F K (Module.End K (Fin m → K)) ζ]))

/-- The clock-and-shift representation `cyclicEndoLift` maps `genX` to `cyclicDiagEndo`. -/
@[simp, grind =]
theorem cyclicEndoLift_genX {K : Type*} [Field K] [Algebra F K] {m : ℕ} (hm : 1 ≤ m)
    {a : Fˣ} (b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (α : Kˣ)
    (hα : (α : K) ^ m = algebraMap F K (a : F)) :
    cyclicEndoLift hm b hζ α hα (genX m a b ζ) =
      cyclicDiagEndo m (α : K) (algebraMap F K ζ) := by simp [cyclicEndoLift]

/-- The clock-and-shift representation `cyclicEndoLift` maps `genY` to `cyclicShiftEndo`. -/
@[simp, grind =]
theorem cyclicEndoLift_genY {K : Type*} [Field K] [Algebra F K] {m : ℕ} (hm : 1 ≤ m)
    {a : Fˣ} (b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (α : Kˣ)
    (hα : (α : K) ^ m = algebraMap F K (a : F)) :
    cyclicEndoLift hm b hζ α hα (genY m a b ζ) =
      cyclicShiftEndo m (algebraMap F K (b : F)) := by simp [cyclicEndoLift]

/-- Over a field $F$ in which $m \ge 1$ is invertible and $\zeta \in \mu_m(F)$ is primitive, the
$m^2$ monomials `cyclicMonomial m a b ζ` are linearly independent over $F$. -/
theorem linearIndependent_cyclicMonomial {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    LinearIndependent F (cyclicMonomial (F := F) m a b ζ) := by
  classical
  set P : Polynomial F := Polynomial.X ^ m - Polynomial.C (a : F)
  obtain ⟨g, hg_irr, ⟨q, hq⟩⟩ := Polynomial.exists_irreducible_of_natDegree_pos
    (by rw [Polynomial.natDegree_X_pow_sub_C]; omega : 0 < P.natDegree)
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  have hroot_pow : (AdjoinRoot.root g) ^ m = algebraMap F (AdjoinRoot g) (a : F) := by
    have h0 : Polynomial.aeval (AdjoinRoot.root g) P = 0 := by
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [P, sub_eq_zero] using h0
  have hr0 : AdjoinRoot.root g ≠ 0 := fun hr ↦ a.ne_zero
    ((injective_iff_map_eq_zero _).mp (algebraMap F (AdjoinRoot g)).injective _
      (by rw [← hroot_pow, hr, zero_pow (by omega)]))
  let αK : (AdjoinRoot g)ˣ := Units.mk0 (AdjoinRoot.root g) hr0
  let ρ := cyclicEndoLift hm b hζ αK hroot_pow
  have himg : (ρ ∘ cyclicMonomial m a b ζ) = fun ij : Fin m × Fin m ↦
      cyclicDiagEndo m (αK : AdjoinRoot g) (algebraMap F (AdjoinRoot g) ζ) ^ ij.1.val *
        cyclicShiftEndo m (algebraMap F (AdjoinRoot g) (b : F)) ^ ij.2.val := funext fun ij ↦ by
    simp only [Function.comp_apply, cyclicMonomial, map_mul, map_pow, ρ, cyclicEndoLift,
      cyclicLift_genX, cyclicLift_genY]
  have hliK : LinearIndependent (AdjoinRoot g) (ρ ∘ cyclicMonomial m a b ζ) := by
    rw [himg]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank
      (span_cyclicEndo_eq_top hm (by simpa using hunit.map (algebraMap F (AdjoinRoot g)))
        αK (Units.map (algebraMap F (AdjoinRoot g) : F →* AdjoinRoot g) b)
        (hζ.map_of_injective (algebraMap F (AdjoinRoot g)).injective)).ge
      (by rw [Fintype.card_prod, Fintype.card_fin, Module.finrank_linearMap,
        Module.finrank_fin_fun])
  exact LinearIndependent.of_comp ρ.toLinearMap (hliK.restrict_scalars' F)

/-- Canonical $m^2$-element $F$-basis $\{X^i Y^j : 0 \le i, j < m\}$ of
`CyclicSymbolAlgebra m a b ζ`. -/
noncomputable def cyclicBasis {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    Module.Basis (Fin m × Fin m) F (CyclicSymbolAlgebra m a b ζ) :=
  Module.Basis.mk (linearIndependent_cyclicMonomial hm hunit a b hζ)
    (span_cyclicMonomials_eq_top hm).ge

/-- The $(i, j)$-th vector of `cyclicBasis` is the standard monomial `cyclicMonomial m a b ζ`. -/
@[simp, grind =]
theorem cyclicBasis_apply {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (ij : Fin m × Fin m) :
    cyclicBasis hm hunit a b hζ ij = cyclicMonomial m a b ζ ij := Module.Basis.mk_apply _ _ ij

/-- Dimension formula $\dim_F (a, b)_\zeta = m^2$ when $m \ge 1$ is invertible in $F$ and
$\zeta \in \mu_m(F)$ is primitive. -/
theorem finrank_eq {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    Module.finrank F (CyclicSymbolAlgebra m a b ζ) = m ^ 2 := by
  rw [Module.finrank_eq_card_basis (cyclicBasis hm hunit a b hζ), Fintype.card_prod,
    Fintype.card_fin, sq]

/-- Finite-dimensionality of $(a, b)_\zeta$ over $F$ when $m \ge 1$ is invertible and $\zeta$ is
primitive. -/
theorem finiteDimensional_of_isPrimitiveRoot {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    FiniteDimensional F (CyclicSymbolAlgebra m a b ζ) :=
  Module.Finite.of_basis (cyclicBasis hm hunit a b hζ)

/-- Nontriviality of $(a, b)_\zeta$ when $m \ge 1$ is invertible in $F$ and $\zeta$ is primitive. -/
theorem nontrivial_of_isPrimitiveRoot {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    (a b : Fˣ) {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    Nontrivial (CyclicSymbolAlgebra m a b ζ) := by
  have := finiteDimensional_of_isPrimitiveRoot hm hunit a b hζ
  exact Module.nontrivial_of_finrank_pos (R := F) (by rw [finrank_eq hm hunit a b hζ]; positivity)

end CyclicSymbolAlgebra

end MonomialBasis

/-! ### 3. Central simplicity via discrete Fourier projections -/

section CentralSimpleStructure

namespace CyclicSymbolAlgebra

variable {F : Type u} [Field F]

private lemma unitY_conj_monomial {m : ℕ} (hm : 1 ≤ m) {a b : Fˣ} {ζ : F} (k : ℕ)
    (ij : Fin m × Fin m) :
    ((unitY hm a b ζ ^ k : _) : CyclicSymbolAlgebra m a b ζ) * cyclicMonomial m a b ζ ij *
      (((unitY hm a b ζ)⁻¹ ^ k : _) : CyclicSymbolAlgebra m a b ζ) =
      ((ζ ^ ij.1.val) ^ k) • cyclicMonomial m a b ζ ij := by
  let uY := unitY hm a b ζ
  have hinv : (uY : CyclicSymbolAlgebra m a b ζ) ^ k *
      (↑uY⁻¹ : CyclicSymbolAlgebra m a b ζ) ^ k = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      mul_inv_cancel, Units.val_one]
  simp only [Units.val_pow_eq_pow_val, val_unitY, cyclicMonomial]
  rw [← mul_assoc (genY m a b ζ ^ k), genY_pow_mul_genX_pow, ← Algebra.smul_def,
    smul_mul_assoc, smul_mul_assoc, pow_mul]
  congr 1
  rw [mul_assoc (genX m a b ζ ^ ij.1.val),
    show genY m a b ζ ^ k * genY m a b ζ ^ ij.2.val = genY m a b ζ ^ ij.2.val * genY m a b ζ ^ k by
      rw [← pow_add, add_comm, pow_add],
    mul_assoc (genX m a b ζ ^ ij.1.val), mul_assoc (genY m a b ζ ^ ij.2.val)]
  change genX m a b ζ ^ ij.1.val * (genY m a b ζ ^ ij.2.val *
    ((uY : CyclicSymbolAlgebra m a b ζ) ^ k * (↑uY⁻¹ : CyclicSymbolAlgebra m a b ζ) ^ k)) = _
  rw [hinv, mul_one]

private lemma unitX_conj_monomial {m : ℕ} (hm : 1 ≤ m) {a b : Fˣ} {ζ : F} (l : ℕ)
    (ij : Fin m × Fin m) :
    (((unitX hm a b ζ)⁻¹ ^ l : _) : CyclicSymbolAlgebra m a b ζ) * cyclicMonomial m a b ζ ij *
      ((unitX hm a b ζ ^ l : _) : CyclicSymbolAlgebra m a b ζ) =
      ((ζ ^ ij.2.val) ^ l) • cyclicMonomial m a b ζ ij := by
  let uX := unitX hm a b ζ
  have hinv : (↑uX⁻¹ : CyclicSymbolAlgebra m a b ζ) ^ l *
      (uX : CyclicSymbolAlgebra m a b ζ) ^ l = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      inv_mul_cancel, Units.val_one]
  simp only [Units.val_pow_eq_pow_val, val_unitX, cyclicMonomial]
  rw [← mul_assoc ((↑uX⁻¹ : CyclicSymbolAlgebra m a b ζ) ^ l),
    mul_assoc ((↑uX⁻¹ : CyclicSymbolAlgebra m a b ζ) ^ l * genX m a b ζ ^ ij.1.val),
    genY_pow_mul_genX_pow, ← Algebra.smul_def, mul_smul_comm, mul_comm l, pow_mul]
  congr 1
  rw [← mul_assoc ((↑uX⁻¹ : CyclicSymbolAlgebra m a b ζ) ^ l * genX m a b ζ ^ ij.1.val),
    mul_assoc ((↑uX⁻¹ : CyclicSymbolAlgebra m a b ζ) ^ l),
    show genX m a b ζ ^ ij.1.val * genX m a b ζ ^ l = genX m a b ζ ^ l * genX m a b ζ ^ ij.1.val by
      rw [← pow_add, add_comm, pow_add],
    ← mul_assoc ((↑uX⁻¹ : CyclicSymbolAlgebra m a b ζ) ^ l)]
  change ((↑uX⁻¹ : CyclicSymbolAlgebra m a b ζ) ^ l * (uX : CyclicSymbolAlgebra m a b ζ) ^ l) *
    genX m a b ζ ^ ij.1.val * genY m a b ζ ^ ij.2.val = _
  rw [hinv, one_mul]

private noncomputable def conjEndo {m : ℕ} (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) (k l : ℕ) :
    CyclicSymbolAlgebra m a b ζ →ₗ[F] CyclicSymbolAlgebra m a b ζ where
  toFun z := (unitY hm a b ζ ^ k : _) * (((unitX hm a b ζ)⁻¹ ^ l : _) * z *
    (unitX hm a b ζ ^ l : _)) * ((unitY hm a b ζ)⁻¹ ^ k : _)
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

private lemma conjEndo_monomial {m : ℕ} (hm : 1 ≤ m) {a b : Fˣ} {ζ : F} (k l : ℕ)
    (ij : Fin m × Fin m) :
    conjEndo hm a b ζ k l (cyclicMonomial m a b ζ ij) =
      ((ζ ^ ij.1.val) ^ k * (ζ ^ ij.2.val) ^ l) • cyclicMonomial m a b ζ ij := by
  simp only [conjEndo, LinearMap.coe_mk, AddHom.coe_mk, unitX_conj_monomial,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, unitY_conj_monomial, smul_smul, mul_comm]

/-- Spectral Fourier projection isolating the $(i_0, j_0)$-monomial component of $z \in
(a, b)_\zeta$. -/
noncomputable def fourierProj {m : ℕ} (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) (ij₀ : Fin m × Fin m) :
    CyclicSymbolAlgebra m a b ζ →ₗ[F] CyclicSymbolAlgebra m a b ζ :=
  (m : F)⁻¹ ^ 2 • ∑ k : Fin m, ∑ l : Fin m,
    (((ζ ^ ij₀.1.val)⁻¹ ^ k.val) * ((ζ ^ ij₀.2.val)⁻¹ ^ l.val)) • conjEndo hm a b ζ k.val l.val

/-- Elementwise unfolding of `fourierProj`. -/
theorem fourierProj_def {m : ℕ} (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) (ij₀ : Fin m × Fin m)
    (z : CyclicSymbolAlgebra m a b ζ) :
    fourierProj hm a b ζ ij₀ z =
      (m : F)⁻¹ ^ 2 • ∑ k : Fin m, ∑ l : Fin m,
        (((ζ ^ ij₀.1.val)⁻¹ ^ k.val) * ((ζ ^ ij₀.2.val)⁻¹ ^ l.val)) •
          ((unitY hm a b ζ ^ k.val : _) * (((unitX hm a b ζ)⁻¹ ^ l.val : _) * z *
            (unitX hm a b ζ ^ l.val : _)) * ((unitY hm a b ζ)⁻¹ ^ k.val : _)) := by
  simp only [fourierProj, LinearMap.smul_apply, LinearMap.sum_apply, conjEndo, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- `fourierProj` acts as the Kronecker delta on standard monomials $X^i Y^j$. -/
theorem fourierProj_monomial {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) {a b : Fˣ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (ij₀ ij : Fin m × Fin m) :
    fourierProj hm a b ζ ij₀ (cyclicMonomial m a b ζ ij) =
      if ij = ij₀ then cyclicMonomial m a b ζ ij₀ else 0 := by
  classical
  simp only [fourierProj, LinearMap.smul_apply, LinearMap.sum_apply, conjEndo_monomial, smul_smul,
    ← Finset.sum_smul]
  have hprod : (∑ k : Fin m, ∑ l : Fin m,
      ((ζ ^ ij₀.1.val)⁻¹ ^ k.val * (ζ ^ ij₀.2.val)⁻¹ ^ l.val) *
        ((ζ ^ ij.1.val) ^ k.val * (ζ ^ ij.2.val) ^ l.val)) =
      (∑ k : Fin m, ((ζ ^ ij₀.1.val)⁻¹ * ζ ^ ij.1.val) ^ k.val) *
        (∑ l : Fin m, ((ζ ^ ij₀.2.val)⁻¹ * ζ ^ ij.2.val) ^ l.val) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_pow, mul_pow]; ring
  rw [hprod, primitiveRoot_char_sum hm hζ ij.1 ij₀.1, primitiveRoot_char_sum hm hζ ij.2 ij₀.2]
  by_cases h1 : ij.1 = ij₀.1 <;> by_cases h2 : ij.2 = ij₀.2
  · obtain rfl : ij = ij₀ := Prod.ext h1 h2
    simp [show ((m : F) ^ 2)⁻¹ * ((m : F) * (m : F)) = 1 by
      rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 hunit.ne_zero)]]
  · simp [h1, h2, show ij ≠ ij₀ from fun h ↦ h2 (congrArg Prod.snd h)]
  · simp [h1, h2, show ij ≠ ij₀ from fun h ↦ h1 (congrArg Prod.fst h)]
  · simp [h1, h2, show ij ≠ ij₀ from fun h ↦ h1 (congrArg Prod.fst h)]

/-- `fourierProj` extracts the $(i_0, j_0)$-coordinate of any element in `cyclicBasis`. -/
theorem fourierProj_eq_repr_smul {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) (a b : Fˣ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (ij₀ : Fin m × Fin m) (z : CyclicSymbolAlgebra m a b ζ) :
    fourierProj hm a b ζ ij₀ z =
      ((cyclicBasis hm hunit a b hζ).repr z ij₀) • cyclicMonomial m a b ζ ij₀ := by
  classical
  let B := cyclicBasis hm hunit a b hζ
  conv_lhs => rw [← B.sum_repr z, map_sum]
  rw [Fintype.sum_eq_single ij₀]
  · simp [B, fourierProj_monomial hm hunit hζ]
  · intro ij hij; simp [B, fourierProj_monomial hm hunit hζ, hij]

/-- When $m \ge 1$ is invertible in $F$ and $\zeta \in \mu_m(F)$ is primitive, $(a, b)_\zeta$ is a
central $F$-algebra. -/
theorem isCentral {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) (a b : Fˣ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) : Algebra.IsCentral F (CyclicSymbolAlgebra m a b ζ) where
  out z hz := by
    classical
    let B := cyclicBasis hm hunit a b hζ
    let ij00 : Fin m × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have h00 : cyclicMonomial m a b ζ ij00 = 1 := by simp [cyclicMonomial, ij00]
    have hconj (k l : ℕ) : conjEndo hm a b ζ k l z =
        z * conjEndo hm a b ζ k l (cyclicMonomial m a b ζ ij00) := by
      rw [Subalgebra.mem_center_iff] at hz
      simp only [conjEndo, LinearMap.coe_mk, AddHom.coe_mk, h00, mul_one]
      rw [hz ((unitX hm a b ζ)⁻¹ ^ l : _), mul_assoc z, ← Units.val_mul, inv_pow,
        inv_mul_cancel, Units.val_one, mul_one, hz (unitY hm a b ζ ^ k : _), mul_assoc z,
        ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, mul_one, mul_assoc, one_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have hrepr (ij : Fin m × Fin m) (hij : ij ≠ ij00) : B.repr z ij = 0 := by
      have hfp : fourierProj hm a b ζ ij z =
          z * fourierProj hm a b ζ ij (cyclicMonomial m a b ζ ij00) := by
        simp only [fourierProj, LinearMap.smul_apply, LinearMap.sum_apply, hconj,
          Algebra.mul_smul_comm, Finset.mul_sum]
      rw [fourierProj_monomial hm hunit hζ, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij),
        mul_zero, fourierProj_eq_repr_smul hm hunit a b hζ] at hfp
      exact (smul_eq_zero.mp hfp).resolve_right
        (by rw [← cyclicBasis_apply hm hunit a b hζ]; exact B.ne_zero ij)
    have hsum := B.sum_repr z
    rw [Fintype.sum_eq_single ij00 (fun ij hij ↦ by rw [hrepr ij hij, zero_smul]),
      cyclicBasis_apply, h00, Algebra.smul_def, mul_one] at hsum
    rw [← hsum]; exact Subalgebra.algebraMap_mem ⊥ _

/-- When $m \ge 1$ is invertible in $F$ and $\zeta \in \mu_m(F)$ is primitive, $(a, b)_\zeta$ is a
simple ring. -/
theorem isSimpleRing {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) (a b : Fˣ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) : IsSimpleRing (CyclicSymbolAlgebra m a b ζ) := by
  classical
  have := nontrivial_of_isPrimitiveRoot hm hunit a b hζ
  refine ⟨⟨fun I ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_⟩⟩
  let B := cyclicBasis hm hunit a b hζ
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra! hall
    exact hne (le_bot_iff.mp fun x hx ↦ by rw [hall x hx]; exact (⊥ : TwoSidedIdeal _).zero_mem)
  obtain ⟨ij, hij_ne⟩ : ∃ ij : Fin m × Fin m, B.repr z ij ≠ 0 := by
    by_contra! hall; exact hz0 (B.repr.injective (by ext ij; simp [hall ij]))
  have hsmul (r : F) {w : CyclicSymbolAlgebra m a b ζ} (hw : w ∈ I) : r • w ∈ I := by
    rw [Algebra.smul_def]; exact I.mul_mem_left _ _ hw
  have hfp_mem : fourierProj hm a b ζ ij z ∈ I := by
    simp only [fourierProj, LinearMap.smul_apply, LinearMap.sum_apply]
    exact hsmul _ (sum_mem fun k _ ↦ sum_mem fun l _ ↦ hsmul _
      (I.mul_mem_right _ _ (I.mul_mem_left _ _ (I.mul_mem_right _ _ (I.mul_mem_left _ _ hzI)))))
  rw [fourierProj_eq_repr_smul hm hunit a b hζ] at hfp_mem
  have hmon_mem : cyclicMonomial m a b ζ ij ∈ I := by
    have hmul := hsmul (B.repr z ij)⁻¹ hfp_mem
    rwa [smul_smul, inv_mul_cancel₀ hij_ne, one_smul] at hmul
  let u : (CyclicSymbolAlgebra m a b ζ)ˣ := unitX hm a b ζ ^ ij.1.val * unitY hm a b ζ ^ ij.2.val
  refine TwoSidedIdeal.eq_top I ?_
  rw [← Units.mul_inv u, show (u : CyclicSymbolAlgebra m a b ζ) = cyclicMonomial m a b ζ ij by
    simp [u, cyclicMonomial]]
  exact I.mul_mem_right _ _ hmon_mem

end CyclicSymbolAlgebra

end CentralSimpleStructure

/-! ### 4. Brauer classes, matrix splitting, right-slot multiplicativity, and $m$-torsion -/

section BrauerTorsionClasses

open CyclicSymbolAlgebra

variable {F : Type u} [Field F]

/-- Degree-$m$ cyclic symbol algebra $(a, b)_\zeta$ bundled in `CSA.{u, u} F` when $m \ge 1$ is
invertible in $F$ and $\zeta \in \mu_m(F)$ is primitive. -/
noncomputable def cyclicSymbolCSA {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) (a b : Fˣ) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) : CSA.{u, u} F :=
  have := finiteDimensional_of_isPrimitiveRoot hm hunit a b hζ
  have := isCentral hm hunit a b hζ; have := isSimpleRing hm hunit a b hζ
  TauCeti.CSA.of F (CyclicSymbolAlgebra m a b ζ)

/-- The underlying carrier type of `cyclicSymbolCSA` is `CyclicSymbolAlgebra m a b ζ`. -/
@[simp, grind =]
theorem coe_cyclicSymbolCSA {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F)) (a b : Fˣ)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    (cyclicSymbolCSA hm hunit a b hζ : Type u) = CyclicSymbolAlgebra m a b ζ := (rfl)

/-- Brauer class $[(a, b)_\zeta] \in \mathrm{Br}(F)$ of the degree-$m$ cyclic symbol algebra. -/
noncomputable def cyclicSymbolBrauer {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) : BrauerGroup.{u, u} F :=
  TauCeti.BrauerGroup.mk (cyclicSymbolCSA hm hunit a b hζ)

/-- Definitional unfolding of `cyclicSymbolBrauer`. -/
theorem cyclicSymbolBrauer_def {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) :
    cyclicSymbolBrauer hm hunit hζ a b =
      TauCeti.BrauerGroup.mk (cyclicSymbolCSA hm hunit a b hζ) := (rfl)

/-- Isomorphic cyclic symbol algebras have the same Brauer class. -/
theorem cyclicSymbolBrauer_eq_of_algEquiv {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) {a₁ b₁ a₂ b₂ : Fˣ}
    (e : CyclicSymbolAlgebra m a₁ b₁ ζ ≃ₐ[F] CyclicSymbolAlgebra m a₂ b₂ ζ) :
    cyclicSymbolBrauer hm hunit hζ a₁ b₁ = cyclicSymbolBrauer hm hunit hζ a₂ b₂ :=
  TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
    (A := cyclicSymbolCSA hm hunit a₁ b₁ hζ) (B := cyclicSymbolCSA hm hunit a₂ b₂ hζ) e

/-- Canonical matrix splitting $(1, b)_\zeta \simeq_F M_m(F)$ induced by the regular clock-and-shift
representation on $F^m$. -/
noncomputable def cyclicOneLeftAlgEquivMatrix {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (b : Fˣ) :
    CyclicSymbolAlgebra m 1 b ζ ≃ₐ[F] Matrix (Fin m) (Fin m) F :=
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have := isSimpleRing hm hunit 1 b hζ
  have := finiteDimensional_of_isPrimitiveRoot hm hunit 1 b hζ
  let f := cyclicEndoLift (a := 1) hm b hζ (1 : Fˣ) (by simp)
  have hinj : Function.Injective f.toLinearMap := f.toRingHom.injective
  have hdim : Module.finrank F (CyclicSymbolAlgebra m 1 b ζ) =
      Module.finrank F (Module.End F (Fin m → F)) := by
    rw [finrank_eq hm hunit 1 b hζ, Module.finrank_linearMap, Module.finrank_fin_fun, sq]
  (AlgEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩).trans
    (algEquivMatrix (Pi.basisFun F (Fin m)))

/-- Action of `cyclicOneLeftAlgEquivMatrix` via `algEquivMatrix` and `cyclicEndoLift`. -/
@[simp, grind =]
theorem cyclicOneLeftAlgEquivMatrix_apply {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (b : Fˣ) (z : CyclicSymbolAlgebra m 1 b ζ) :
    cyclicOneLeftAlgEquivMatrix hm hunit hζ b z =
      algEquivMatrix (Pi.basisFun F (Fin m))
        (cyclicEndoLift (a := 1) hm b hζ (1 : Fˣ) (by simp) z) := (rfl)

/-- The cyclic symbol Brauer class $[(1, b)_\zeta]$ is trivial in $\mathrm{Br}(F)$. -/
@[simp, grind =]
theorem cyclicSymbolBrauer_one_left {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (b : Fˣ) :
    cyclicSymbolBrauer hm hunit hζ 1 b = 1 := by
  have : NeZero m := ⟨by omega⟩
  exact (TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv (A := cyclicSymbolCSA hm hunit 1 b hζ)
    (B := TauCeti.CSA.of F (Matrix (Fin m) (Fin m) F))
    (cyclicOneLeftAlgEquivMatrix hm hunit hζ b)).trans
    (TauCeti.BrauerGroup.mk_eq_one_iff.mpr (TauCeti.isBrauerTrivial_matrix F m))

private lemma commute_of_commute_gen {A : Type*} [Ring A] [Algebra F A]
    {m₁ m₂ : ℕ} {a₁ b₁ a₂ b₂ : Fˣ} {ζ₁ ζ₂ : F}
    (f : CyclicSymbolAlgebra m₁ a₁ b₁ ζ₁ →ₐ[F] A) (g : CyclicSymbolAlgebra m₂ a₂ b₂ ζ₂ →ₐ[F] A)
    (hxx : Commute (f (genX m₁ a₁ b₁ ζ₁)) (g (genX m₂ a₂ b₂ ζ₂)))
    (hxy : Commute (f (genX m₁ a₁ b₁ ζ₁)) (g (genY m₂ a₂ b₂ ζ₂)))
    (hyx : Commute (f (genY m₁ a₁ b₁ ζ₁)) (g (genX m₂ a₂ b₂ ζ₂)))
    (hyy : Commute (f (genY m₁ a₁ b₁ ζ₁)) (g (genY m₂ a₂ b₂ ζ₂)))
    (u : CyclicSymbolAlgebra m₁ a₁ b₁ ζ₁) (v : CyclicSymbolAlgebra m₂ a₂ b₂ ζ₂) :
    Commute (f u) (g v) := by
  have hleft (z : A) (hxz : Commute (f (genX m₁ a₁ b₁ ζ₁)) z)
      (hyz : Commute (f (genY m₁ a₁ b₁ ζ₁)) z) : Commute (f u) z := by
    obtain ⟨w, rfl⟩ := mkAlgHom_surjective m₁ a₁ b₁ ζ₁ u
    exact FreeAlgebra.induction F _
      (fun r ↦ by rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commute_algebraMap_left r z)
      (fun i ↦ by fin_cases i; exacts [hxz, hyz])
      (fun _ _ hp hq ↦ by simp only [map_mul]; exact hp.mul_left hq)
      (fun _ _ hp hq ↦ by simp only [map_add]; exact hp.add_left hq) w
  obtain ⟨w, rfl⟩ := mkAlgHom_surjective m₂ a₂ b₂ ζ₂ v
  exact FreeAlgebra.induction F _
    (fun r ↦ by rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _)
    (fun i ↦ by fin_cases i; exacts [hleft _ hxx hyx, hleft _ hxy hyy])
    (fun _ _ hp hq ↦ by simp only [map_mul]; exact hp.mul_right hq)
    (fun _ _ hp hq ↦ by simp only [map_add]; exact hp.add_right hq) w

private lemma unitX_inv_pow {m : ℕ} (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) :
    (((unitX hm a b ζ)⁻¹ : _) : CyclicSymbolAlgebra m a b ζ) ^ m =
      algebraMap F _ ((a⁻¹ : Fˣ) : F) := by
  have h := congrArg Units.val (inv_mul_cancel (unitX hm a b ζ ^ m))
  simp only [← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, val_unitX, genX_pow,
    Units.val_one] at h
  calc (((unitX hm a b ζ)⁻¹ : _) : CyclicSymbolAlgebra m a b ζ) ^ m
    _ = (((unitX hm a b ζ)⁻¹ : _) : _) ^ m *
        (algebraMap F _ (a : F) * algebraMap F _ ((a⁻¹ : Fˣ) : F)) := by
      rw [← map_mul, Units.mul_inv, map_one, mul_one]
    _ = algebraMap F _ ((a⁻¹ : Fˣ) : F) := by rw [← mul_assoc, h, one_mul]

private lemma smul_genY_mul_unitX_inv {m : ℕ} (hm : 1 ≤ m) (a b : Fˣ) (ζ : F) :
    ζ • (genY m a b ζ * ((unitX hm a b ζ)⁻¹ : _)) =
      ((unitX hm a b ζ)⁻¹ : _) * genY m a b ζ := by
  let X := genX m a b ζ; let Y := genY m a b ζ
  let Xinv : CyclicSymbolAlgebra m a b ζ := ((unitX hm a b ζ)⁻¹ : _)
  have hL : Xinv * X = 1 := Units.inv_mul (unitX hm a b ζ)
  have hR : X * Xinv = 1 := Units.mul_inv (unitX hm a b ζ)
  calc ζ • (Y * Xinv) = (Xinv * X) * (ζ • (Y * Xinv)) := by rw [hL, one_mul]
    _ = Xinv * ((ζ • (X * Y)) * Xinv) := by
      rw [mul_assoc, Algebra.mul_smul_comm ζ X, ← mul_assoc X, Algebra.smul_mul_assoc]
    _ = Xinv * ((Y * X) * Xinv) := by rw [Algebra.smul_def, ← genY_mul_genX]
    _ = Xinv * Y := by rw [mul_assoc Y, hR, mul_one]

private lemma algebraMap_tmul_algebraMap {A B : Type*} [Ring A] [Algebra F A] [Ring B]
    [Algebra F B] (r₁ r₂ : F) :
    algebraMap F A r₁ ⊗ₜ[F] algebraMap F B r₂ = algebraMap F (A ⊗[F] B) (r₁ * r₂) := by
  rw [Algebra.algebraMap_eq_smul_one (R := F) (A := B) r₂, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, ← map_mul, mul_comm r₂,
    Algebra.TensorProduct.algebraMap_apply]

private noncomputable def cyclicMulRightLeftHom (m : ℕ) (a b₁ b₂ : Fˣ) (ζ : F) :
    CyclicSymbolAlgebra m a (b₁ * b₂) ζ →ₐ[F]
      CyclicSymbolAlgebra m a b₁ ζ ⊗[F] CyclicSymbolAlgebra m a b₂ ζ :=
  cyclicLift (genX m a b₁ ζ ⊗ₜ[F] 1) (genY m a b₁ ζ ⊗ₜ[F] genY m a b₂ ζ)
    (by rw [Algebra.TensorProduct.tmul_pow, one_pow, genX_pow,
      Algebra.TensorProduct.algebraMap_apply])
    (by rw [Algebra.TensorProduct.tmul_pow, genY_pow, genY_pow, algebraMap_tmul_algebraMap,
      Units.val_mul])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, genY_mul_genX, ← Algebra.smul_def, ← TensorProduct.smul_tmul', Algebra.smul_def])

private noncomputable def cyclicMulRightRightHom {m : ℕ} (hm : 1 ≤ m) (a b₁ b₂ : Fˣ) (ζ : F) :
    CyclicSymbolAlgebra m 1 b₂ ζ →ₐ[F]
      CyclicSymbolAlgebra m a b₁ ζ ⊗[F] CyclicSymbolAlgebra m a b₂ ζ :=
  cyclicLift (((unitX hm a b₁ ζ)⁻¹ : _) ⊗ₜ[F] genX m a b₂ ζ) (1 ⊗ₜ[F] genY m a b₂ ζ)
    (by rw [Algebra.TensorProduct.tmul_pow, unitX_inv_pow, genX_pow, algebraMap_tmul_algebraMap,
      ← Units.val_mul, inv_mul_cancel])
    (by rw [Algebra.TensorProduct.tmul_pow, one_pow, ← map_one (algebraMap F _), genY_pow,
      algebraMap_tmul_algebraMap, one_mul])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, genY_mul_genX, ← Algebra.smul_def, TensorProduct.tmul_smul, Algebra.smul_def])

/-- Right-slot tensor homomorphism
$(a, b_1 b_2)_\zeta \otimes_F (1, b_2)_\zeta \to_F (a, b_1)_\zeta \otimes_F (a, b_2)_\zeta$. -/
noncomputable def cyclicMulRightTensorHom {m : ℕ} (hm : 1 ≤ m) (a b₁ b₂ : Fˣ) (ζ : F) :
    CyclicSymbolAlgebra m a (b₁ * b₂) ζ ⊗[F] CyclicSymbolAlgebra m 1 b₂ ζ →ₐ[F]
      CyclicSymbolAlgebra m a b₁ ζ ⊗[F] CyclicSymbolAlgebra m a b₂ ζ :=
  Algebra.TensorProduct.lift (cyclicMulRightLeftHom m a b₁ b₂ ζ)
    (cyclicMulRightRightHom hm a b₁ b₂ ζ) fun u v ↦ by
      refine commute_of_commute_gen _ _ ?_ ?_ ?_ ?_ u v <;>
        dsimp only [cyclicMulRightLeftHom, cyclicMulRightRightHom] <;>
        rw [commute_iff_eq]
      · rw [cyclicLift_genX, cyclicLift_genX, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, ← val_unitX hm, Units.mul_inv, Units.inv_mul,
          one_mul, mul_one]
      · rw [cyclicLift_genX, cyclicLift_genY, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
      · rw [cyclicLift_genY, cyclicLift_genX, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, genY_mul_genX, ← Algebra.smul_def,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_genY_mul_unitX_inv]
      · rw [cyclicLift_genY, cyclicLift_genY, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- Canonical right-slot tensor isomorphism
$(a, b_1 b_2)_\zeta \otimes_F (1, b_2)_\zeta \simeq_F (a, b_1)_\zeta \otimes_F (a, b_2)_\zeta$. -/
noncomputable def cyclicMulRightTensorAlgEquiv {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b₁ b₂ : Fˣ) :
    CyclicSymbolAlgebra m a (b₁ * b₂) ζ ⊗[F] CyclicSymbolAlgebra m 1 b₂ ζ ≃ₐ[F]
      CyclicSymbolAlgebra m a b₁ ζ ⊗[F] CyclicSymbolAlgebra m a b₂ ζ :=
  have := isCentral hm hunit a (b₁ * b₂) hζ; have := isSimpleRing hm hunit a (b₁ * b₂) hζ
  have := isSimpleRing hm hunit 1 b₂ hζ; have := isCentral hm hunit a b₁ hζ
  have := isSimpleRing hm hunit a b₁ hζ; have := isSimpleRing hm hunit a b₂ hζ
  have := finiteDimensional_of_isPrimitiveRoot hm hunit a (b₁ * b₂) hζ
  have := finiteDimensional_of_isPrimitiveRoot hm hunit 1 b₂ hζ
  have := finiteDimensional_of_isPrimitiveRoot hm hunit a b₁ hζ
  have := finiteDimensional_of_isPrimitiveRoot hm hunit a b₂ hζ
  let f := cyclicMulRightTensorHom hm a b₁ b₂ ζ
  have hinj : Function.Injective f.toLinearMap := f.toRingHom.injective
  have hdim : Module.finrank F
      (CyclicSymbolAlgebra m a (b₁ * b₂) ζ ⊗[F] CyclicSymbolAlgebra m 1 b₂ ζ) =
      Module.finrank F (CyclicSymbolAlgebra m a b₁ ζ ⊗[F] CyclicSymbolAlgebra m a b₂ ζ) := by
    simp [Module.finrank_tensorProduct, finrank_eq hm hunit _ _ hζ]
  AlgEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- The underlying map of `cyclicMulRightTensorAlgEquiv` is `cyclicMulRightTensorHom`. -/
@[simp, grind =]
theorem cyclicMulRightTensorAlgEquiv_apply {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b₁ b₂ : Fˣ)
    (z : CyclicSymbolAlgebra m a (b₁ * b₂) ζ ⊗[F] CyclicSymbolAlgebra m 1 b₂ ζ) :
    cyclicMulRightTensorAlgEquiv hm hunit hζ a b₁ b₂ z =
      cyclicMulRightTensorHom hm a b₁ b₂ ζ z := (rfl)

/-- Right-slot multiplicativity of cyclic symbol Brauer classes:
$[(a, b_1 b_2)_\zeta] = [(a, b_1)_\zeta] \cdot [(a, b_2)_\zeta]$. -/
theorem cyclicSymbolBrauer_mul_right {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b₁ b₂ : Fˣ) :
    cyclicSymbolBrauer hm hunit hζ a (b₁ * b₂) =
      cyclicSymbolBrauer hm hunit hζ a b₁ * cyclicSymbolBrauer hm hunit hζ a b₂ := by
  have heq : cyclicSymbolBrauer hm hunit hζ a (b₁ * b₂) *
      cyclicSymbolBrauer hm hunit hζ 1 b₂ =
      cyclicSymbolBrauer hm hunit hζ a b₁ * cyclicSymbolBrauer hm hunit hζ a b₂ := by
    simpa only [cyclicSymbolBrauer, ← TauCeti.BrauerGroup.mk_tensorProduct] using
      TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
        (A := TauCeti.CSA.tensorProduct (cyclicSymbolCSA hm hunit a (b₁ * b₂) hζ)
          (cyclicSymbolCSA hm hunit 1 b₂ hζ))
        (B := TauCeti.CSA.tensorProduct (cyclicSymbolCSA hm hunit a b₁ hζ)
          (cyclicSymbolCSA hm hunit a b₂ hζ))
        (cyclicMulRightTensorAlgEquiv hm hunit hζ a b₁ b₂)
  rwa [cyclicSymbolBrauer_one_left, mul_one] at heq

/-- The cyclic symbol Brauer class $[(a, 1)_\zeta]$ is trivial in $\mathrm{Br}(F)$. -/
@[simp, grind =]
theorem cyclicSymbolBrauer_one_right {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a : Fˣ) :
    cyclicSymbolBrauer hm hunit hζ a 1 = 1 := by
  have h := cyclicSymbolBrauer_mul_right hm hunit hζ a 1 1
  rw [mul_one] at h; exact mul_eq_left.mp h.symm

/-- Right-slot power compatibility $[(a, b^k)_\zeta] = [(a, b)_\zeta]^k$. -/
theorem cyclicSymbolBrauer_pow_right {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) (k : ℕ) :
    cyclicSymbolBrauer hm hunit hζ a (b ^ k) = cyclicSymbolBrauer hm hunit hζ a b ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', cyclicSymbolBrauer_mul_right, ih, pow_succ']

/-- Scaling $Y \mapsto b Y$ yields $(a, b^m)_\zeta \simeq_F (a, 1)_\zeta$. -/
noncomputable def cyclicPowRightAlgEquiv {m : ℕ} (a b : Fˣ) (ζ : F) :
    CyclicSymbolAlgebra m a (b ^ m) ζ ≃ₐ[F] CyclicSymbolAlgebra m a 1 ζ :=
  have hcomm (c : F) (d : Fˣ) : (c • genY m a d ζ) * genX m a d ζ =
      algebraMap F _ ζ * (genX m a d ζ * (c • genY m a d ζ)) := by
    rw [Algebra.smul_mul_assoc, genY_mul_genX, ← Algebra.smul_def, smul_comm,
      Algebra.smul_def, ← Algebra.mul_smul_comm]
  AlgEquiv.ofAlgHom
    (cyclicLift (genX m a 1 ζ) ((b : F) • genY m a 1 ζ) genX_pow
      (by rw [smul_pow, genY_pow, Units.val_one, map_one, Algebra.smul_def, mul_one,
        Units.val_pow_eq_pow_val]) (hcomm _ _))
    (cyclicLift (genX m a (b ^ m) ζ) (((b⁻¹ : Fˣ) : F) • genY m a (b ^ m) ζ) genX_pow
      (by rw [smul_pow, genY_pow, Units.val_pow_eq_pow_val, Algebra.smul_def, ← map_mul,
        ← mul_pow, Units.inv_mul, one_pow, Units.val_one]) (hcomm _ _))
    (by ext <;> simp [smul_smul]) (by ext <;> simp [smul_smul])

/-- The isomorphism `cyclicPowRightAlgEquiv` fixes the first generator $X$. -/
@[simp, grind =]
theorem cyclicPowRightAlgEquiv_genX {m : ℕ} (a b : Fˣ) (ζ : F) :
    cyclicPowRightAlgEquiv a b ζ (genX m a (b ^ m) ζ) = genX m a 1 ζ := by
  simp [cyclicPowRightAlgEquiv]

/-- The isomorphism `cyclicPowRightAlgEquiv` scales the second generator $Y$ by $b$. -/
@[simp, grind =]
theorem cyclicPowRightAlgEquiv_genY {m : ℕ} (a b : Fˣ) (ζ : F) :
    cyclicPowRightAlgEquiv a b ζ (genY m a (b ^ m) ζ) = (b : F) • genY m a 1 ζ := by
  simp [cyclicPowRightAlgEquiv]

/-- Every degree-$m$ cyclic symbol Brauer class $[(a, b)_\zeta]$ is $m$-torsion in
$\mathrm{Br}(F)$. -/
theorem pow_cyclicSymbolBrauer_eq_one {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) :
    cyclicSymbolBrauer hm hunit hζ a b ^ m = 1 := by
  rw [← cyclicSymbolBrauer_pow_right hm hunit hζ a b m,
    cyclicSymbolBrauer_eq_of_algEquiv hm hunit hζ (cyclicPowRightAlgEquiv a b ζ),
    cyclicSymbolBrauer_one_right]

/-- Every degree-$m$ cyclic symbol Brauer class lies in `TauCeti.BrauerGroup.torsion F m`. -/
theorem cyclicSymbolBrauer_mem_torsion {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) :
    cyclicSymbolBrauer hm hunit hζ a b ∈ TauCeti.BrauerGroup.torsion F m :=
  TauCeti.BrauerGroup.mem_torsion_iff.mpr (pow_cyclicSymbolBrauer_eq_one hm hunit hζ a b)

/-- Degree-$m$ cyclic symbol Brauer class bundled in `TauCeti.BrauerGroup.torsion F m`. -/
noncomputable def cyclicSymbolBrauerTorsion {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) : TauCeti.BrauerGroup.torsion F m :=
  ⟨cyclicSymbolBrauer hm hunit hζ a b, cyclicSymbolBrauer_mem_torsion hm hunit hζ a b⟩

/-- Coercing `cyclicSymbolBrauerTorsion` to `BrauerGroup F` recovers `cyclicSymbolBrauer`. -/
@[simp, grind =]
theorem coe_cyclicSymbolBrauerTorsion {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) :
    (cyclicSymbolBrauerTorsion hm hunit hζ a b : BrauerGroup.{u, u} F) =
      cyclicSymbolBrauer hm hunit hζ a b := (rfl)

/-- The torsion class $[(1, b)_\zeta]$ is trivial in `TauCeti.BrauerGroup.torsion F m`. -/
@[simp, grind =]
theorem cyclicSymbolBrauerTorsion_one_left {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (b : Fˣ) :
    cyclicSymbolBrauerTorsion hm hunit hζ 1 b = 1 :=
  Subtype.ext (cyclicSymbolBrauer_one_left hm hunit hζ b)

/-- The torsion class $[(a, 1)_\zeta]$ is trivial in `TauCeti.BrauerGroup.torsion F m`. -/
@[simp, grind =]
theorem cyclicSymbolBrauerTorsion_one_right {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a : Fˣ) :
    cyclicSymbolBrauerTorsion hm hunit hζ a 1 = 1 :=
  Subtype.ext (cyclicSymbolBrauer_one_right hm hunit hζ a)

/-- Right-slot multiplicativity of cyclic symbol classes in `TauCeti.BrauerGroup.torsion F m`. -/
theorem cyclicSymbolBrauerTorsion_mul_right {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b₁ b₂ : Fˣ) :
    cyclicSymbolBrauerTorsion hm hunit hζ a (b₁ * b₂) =
      cyclicSymbolBrauerTorsion hm hunit hζ a b₁ * cyclicSymbolBrauerTorsion hm hunit hζ a b₂ :=
  Subtype.ext (cyclicSymbolBrauer_mul_right hm hunit hζ a b₁ b₂)

/-! ### 5. Quaternion bridge at $m = 2$ and real separation witnesses -/

/-- At $m = 2$ and $\zeta = -1$, $(a, b)_{-1} \simeq_F \mathbb{H}[F, a, b]$. -/
noncomputable def cyclicTwoAlgEquivQuaternion (a b : Fˣ) :
    CyclicSymbolAlgebra 2 a b (-1) ≃ₐ[F] ℍ[F,(a : F),(b : F)] :=
  let B : QuaternionAlgebra.Basis (CyclicSymbolAlgebra 2 a b (-1)) (a : F) 0 (b : F) :=
    { i := genX 2 a b (-1), j := genY 2 a b (-1), k := genX 2 a b (-1) * genY 2 a b (-1)
      i_mul_i := by rw [← sq, genX_pow, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]
      j_mul_j := by rw [← sq, genY_pow, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [genY_mul_genX, map_neg, map_one, neg_one_mul, zero_smul, zero_sub] }
  AlgEquiv.ofAlgHom
    (cyclicLift ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
      (by ext <;> simp [sq]) (by ext <;> simp [sq]) (by ext <;> simp))
    B.liftHom
    (by apply AlgHom.ext; intro q
        ext <;> simp [B, QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift])
    (by ext <;> simp [B, QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift])

/-- The isomorphism `cyclicTwoAlgEquivQuaternion` maps `genX` to the quaternion unit $i$. -/
@[simp, grind =]
theorem cyclicTwoAlgEquivQuaternion_genX (a b : Fˣ) :
    cyclicTwoAlgEquivQuaternion a b (genX 2 a b (-1)) = ⟨0, 1, 0, 0⟩ := by
  simp [cyclicTwoAlgEquivQuaternion]

/-- The isomorphism `cyclicTwoAlgEquivQuaternion` maps `genY` to the quaternion unit $j$. -/
@[simp, grind =]
theorem cyclicTwoAlgEquivQuaternion_genY (a b : Fˣ) :
    cyclicTwoAlgEquivQuaternion a b (genY 2 a b (-1)) = ⟨0, 0, 1, 0⟩ := by
  simp [cyclicTwoAlgEquivQuaternion]

/-- Explicit evaluation of `(cyclicTwoAlgEquivQuaternion a b).symm` on a quaternion. -/
@[simp, grind =]
theorem cyclicTwoAlgEquivQuaternion_symm_apply (a b : Fˣ) (q : ℍ[F,(a : F),(b : F)]) :
    (cyclicTwoAlgEquivQuaternion a b).symm q =
      algebraMap F _ q.re + q.imI • genX 2 a b (-1) + q.imJ • genY 2 a b (-1) +
        q.imK • (genX 2 a b (-1) * genY 2 a b (-1)) := by
  simp only [cyclicTwoAlgEquivQuaternion, AlgEquiv.ofAlgHom_symm_apply,
    QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift]

/-- When $2$ is invertible in $F$, the Brauer class of $(a, b)_{-1}$ equals
`TauCeti.BrauerGroup.quaternionClass a b`. -/
theorem cyclicSymbolBrauer_two_eq_quaternionClass [Invertible (2 : F)]
    (hm : 1 ≤ 2) (hunit : IsUnit ((2 : ℕ) : F)) (hζ : IsPrimitiveRoot (-1 : F) 2) (a b : Fˣ) :
    cyclicSymbolBrauer hm hunit hζ a b = TauCeti.BrauerGroup.quaternionClass a b := by
  rw [TauCeti.BrauerGroup.quaternionClass_def]
  exact TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv (A := cyclicSymbolCSA hm hunit a b hζ)
    (B := TauCeti.CSA.of F ℍ[F,(a : F),(b : F)]) (cyclicTwoAlgEquivQuaternion a b)

end BrauerTorsionClasses

section RealWitnesses

/-- Over $\mathbb{R}$, the cyclic symbol Brauer class $[(-1, -1)_{-1}]$ is nontrivial, agreeing
with the Hamilton quaternion class $[\mathbb{H}] \ne 1$. -/
theorem cyclicSymbolBrauer_real_neg_one_ne_one
    (hm : 1 ≤ 2) (hunit : IsUnit ((2 : ℕ) : ℝ)) (hζ : IsPrimitiveRoot (-1 : ℝ) 2) :
    cyclicSymbolBrauer hm hunit hζ (-1 : ℝˣ) (-1 : ℝˣ) ≠ 1 := by
  rw [cyclicSymbolBrauer_two_eq_quaternionClass hm hunit hζ,
    TauCeti.BrauerGroup.quaternionClass_def]
  simpa using TauCeti.Quaternion.mk_ne_one

/-- Over $\mathbb{R}$, the cyclic symbol Brauer class $[(1, -1)_{-1}]$ is trivial. -/
theorem cyclicSymbolBrauer_real_one_neg_one
    (hm : 1 ≤ 2) (hunit : IsUnit ((2 : ℕ) : ℝ)) (hζ : IsPrimitiveRoot (-1 : ℝ) 2) :
    cyclicSymbolBrauer hm hunit hζ (1 : ℝˣ) (-1 : ℝˣ) = 1 :=
  cyclicSymbolBrauer_one_left hm hunit hζ (-1)

/-- Under $\mathrm{Br}(\mathbb{R}) \simeq \mathbb{Z}/2\mathbb{Z}$, $[(-1, -1)_{-1}]$ maps to the
unique nontrivial element. -/
theorem brauerGroupMulEquiv_cyclicSymbolBrauer_real
    (hm : 1 ≤ 2) (hunit : IsUnit ((2 : ℕ) : ℝ)) (hζ : IsPrimitiveRoot (-1 : ℝ) 2) :
    TauCeti.Quaternion.brauerGroupMulEquiv
      (cyclicSymbolBrauer hm hunit hζ (-1 : ℝˣ) (-1 : ℝˣ)) = Multiplicative.ofAdd 1 := by
  rw [cyclicSymbolBrauer_two_eq_quaternionClass hm hunit hζ,
    TauCeti.BrauerGroup.quaternionClass_def]
  simp

/-- Explicit separation witness in $\mathrm{Br}(\mathbb{R})$: $[(-1, -1)_{-1}] \ne 1$ while
$[(1, -1)_{-1}] = 1$. -/
theorem cyclicSymbolBrauer_real_separates :
    ∃ (hm : 1 ≤ 2) (hunit : IsUnit ((2 : ℕ) : ℝ)) (hζ : IsPrimitiveRoot (-1 : ℝ) 2),
      cyclicSymbolBrauer hm hunit hζ (-1 : ℝˣ) (-1 : ℝˣ) ≠ 1 ∧
        cyclicSymbolBrauer hm hunit hζ (1 : ℝˣ) (-1 : ℝˣ) = 1 :=
  ⟨by decide, by norm_num, IsPrimitiveRoot.neg_one 0 (by decide),
    cyclicSymbolBrauer_real_neg_one_ne_one _ _ _,
    cyclicSymbolBrauer_real_one_neg_one _ _ _⟩

/-- The $2$-torsion Brauer subgroup $\mathrm{Br}(\mathbb{R})[2]$ is nontrivial, witnessed by
`cyclicSymbolBrauerTorsion` at $(-1, -1)_{-1}$. -/
theorem nontrivial_brauerGroup_torsion_real_two :
    Nontrivial (TauCeti.BrauerGroup.torsion ℝ 2) := by
  obtain ⟨hm, hunit, hζ, hne, _⟩ := cyclicSymbolBrauer_real_separates
  exact ⟨⟨cyclicSymbolBrauerTorsion hm hunit hζ (-1 : ℝˣ) (-1 : ℝˣ), 1,
    fun h ↦ hne (congrArg Subtype.val h)⟩⟩

end RealWitnesses

end Algebra
