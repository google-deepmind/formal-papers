module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
public import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.AffineClassNumber
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Quadratic Function Fields: Integral Closure, Splitting at Infinity, Ideal Norms, and Class Numbers

Foundational arithmetic of quadratic extensions $K / \mathbb{F}_q(X)$ in odd characteristic:

1. **Canonical integral ring model and Galois structure**: for squarefree nonconstant
   $D \in F_q[X]$ and $K = F_q(X, y)$ with $y^2 = D$ ($2 \ne 0$), the integral closure
   $\mathcal{O}_K$ of $A = F_q[x]$ in $K$ is a Dedekind domain with fraction field $K$, equals
   $A + A y$, carries the $F_q(X)$-involution $a + b y \mapsto a - b y$, and satisfies
   $\mathrm{Norm}(a + b y) = a^2 - b^2 D$.
2. **Splitting at infinity and genus**: real ($\deg D$ even, $\mathrm{lc}(D)$ square: two
   degree-$1$ places, $2 g + 2 = \deg D$), inert ($\deg D$ even, $\mathrm{lc}(D)$ non-square:
   unique degree-$2$ place, $2 g + 2 = \deg D$), and ramified ($\deg D$ odd: unique degree-$1$
   place, $2 g + 1 = \deg D$) regimes above $P_\infty$.
3. **Ideal and fractional ideal norms**: `Ring.HasFiniteQuotients` for $F_q[X]$ and $\mathcal{O}_K$,
   $|\mathcal{O}_K / (c)| = q^{\deg \mathrm{Norm}(c)}$, and `fracIdealNorm`.
4. **Two class numbers**: bridge relating $\mathrm{Cl}^0(F)$ and $\mathrm{Cl}(R)$, yielding
   $h_K = \tilde{h}_K$ (ramified), $h_K = 2 \tilde{h}_K$ (inert), and
   $\tilde{h}_K = \mathrm{ord}([\infty_1] - [\infty_2]) \cdot h_K$ (real).
-/

@[expose] public section

open IsDedekindDomain Polynomial UniqueFactorizationMonoid
open scoped IntermediateField nonZeroDivisors

namespace TauCeti

/-! ### 1. Canonical integral ring model, coordinates, Galois involution, and norm -/

private theorem ratFunc_num_eq_mul_denom {Fq : Type*} [Field Fq] (r : RatFunc Fq) :
    algebraMap Fq[X] (RatFunc Fq) r.num = r * algebraMap Fq[X] (RatFunc Fq) r.denom := by
  have h := congrArg (· * algebraMap Fq[X] (RatFunc Fq) r.denom) (RatFunc.num_div_denom r)
  rw [div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero r.denom_ne_zero)] at h
  exact h

section QuadConj

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra (RatFunc Fq) K]

/-- The generator `y` of `y ^ 2 = D` does not lie in the base rational function field `Fq(X)`. -/
theorem notMem_range_algebraMap_of_sq_eq {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    y ∉ Set.range (algebraMap (RatFunc Fq) K) := by
  rintro ⟨r, hr⟩
  have hrank := finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy
  have hbot : (RatFunc Fq)⟮y⟯ = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨r, hr⟩
  have h1 : Module.finrank (RatFunc Fq) K = 1 := by
    rw [← IntermediateField.finrank_top', ← hgen, hbot, IntermediateField.finrank_bot]
  omega

/-- Every element of `K = Fq(X, y)` has a unique form `a + b * y` with `a, b ∈ Fq(X)`. -/
theorem existsUnique_eq_add_mul_of_sq_eq {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) (z : K) :
    ∃! p : RatFunc Fq × RatFunc Fq,
      z = algebraMap (RatFunc Fq) K p.1 + algebraMap (RatFunc Fq) K p.2 * y := by
  have hy_not := notMem_range_algebraMap_of_sq_eq hD hdeg hgen hy
  have _ : Algebra.IsQuadraticExtension (RatFunc Fq) K :=
    ⟨finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy⟩
  obtain ⟨b, a, rfl⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul (RatFunc Fq) K hy_not z
  refine ⟨(a, b), rfl, fun ⟨a', b'⟩ h ↦ ?_⟩
  have hlin := Fintype.linearIndependent_iff.mp
    ((linearIndependent_one_iff_notMem_range_algebraMap (RatFunc Fq) K).mpr hy_not)
    ![a - a', b - b'] (by
      simpa [Fin.sum_univ_two, Algebra.smul_def, map_sub] using show
        (algebraMap (RatFunc Fq) K a - algebraMap (RatFunc Fq) K a') +
          (algebraMap (RatFunc Fq) K b - algebraMap (RatFunc Fq) K b') * y = 0 by
        linear_combination h)
  exact Prod.ext (sub_eq_zero.mp (hlin 0)).symm (sub_eq_zero.mp (hlin 1)).symm

/-- Uniqueness of coordinates in the `Fq(X)`-basis `(1, y)` of `K`. -/
theorem eq_of_add_mul_eq_add_mul_of_sq_eq {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    {a₁ b₁ a₂ b₂ : RatFunc Fq}
    (h : algebraMap (RatFunc Fq) K a₁ + algebraMap (RatFunc Fq) K b₁ * y =
      algebraMap (RatFunc Fq) K a₂ + algebraMap (RatFunc Fq) K b₂ * y) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  Prod.mk.inj ((existsUnique_eq_add_mul_of_sq_eq hD hdeg hgen hy
    (algebraMap (RatFunc Fq) K a₁ + algebraMap (RatFunc Fq) K b₁ * y)).unique
      (y₁ := (a₁, b₁)) (y₂ := (a₂, b₂)) rfl h)

/-- The explicit Galois conjugation `a + b * y ↦ a - b * y` on `K = Fq(X, y)` over `Fq(X)`. -/
noncomputable def quadConj {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    K ≃ₐ[RatFunc Fq] K :=
  let b := quadraticExtensionBasis (RatFunc Fq) K
    (notMem_range_algebraMap_of_sq_eq hD hdeg hgen hy)
    (finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy)
  let f : K → K := fun z ↦
    algebraMap (RatFunc Fq) K (b.repr z 0) - algebraMap (RatFunc Fq) K (b.repr z 1) * y
  have hf_pair : ∀ a c : RatFunc Fq,
      f (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K c * y) =
        algebraMap (RatFunc Fq) K a - algebraMap (RatFunc Fq) K c * y := fun a c ↦ by
    have hrepr : b.repr (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K c * y) =
        Finsupp.single 0 a + Finsupp.single 1 c :=
      b.repr.symm.injective (by simp [b, Algebra.smul_def])
    simp [f, hrepr]
  have hz_eq : ∀ z : K,
      z = algebraMap (RatFunc Fq) K (b.repr z 0) + algebraMap (RatFunc Fq) K (b.repr z 1) * y :=
    fun z ↦ by conv_lhs => rw [← b.sum_repr z]; simp [b, Fin.sum_univ_two, Algebra.smul_def]
  have hinv : ∀ z : K, f (f z) = z := fun z ↦ by
    rw [show f z = algebraMap (RatFunc Fq) K (b.repr z 0) +
        algebraMap (RatFunc Fq) K (-b.repr z 1) * y by simp [f, sub_eq_add_neg],
      hf_pair, map_neg, neg_mul, sub_neg_eq_add, ← hz_eq z]
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv
    map_add' := fun z₁ z₂ ↦ by simp only [f, map_add, FunLike.coe_add, Pi.add_apply]; ring
    map_mul' := fun z₁ z₂ ↦ by
      set a₁ := b.repr z₁ 0; set c₁ := b.repr z₁ 1
      set a₂ := b.repr z₂ 0; set c₂ := b.repr z₂ 1
      have h1 := hz_eq z₁; have h2' := hz_eq z₂
      have hprod : z₁ * z₂ =
          algebraMap (RatFunc Fq) K (a₁ * a₂ + c₁ * c₂ * algebraMap Fq[X] (RatFunc Fq) D) +
            algebraMap (RatFunc Fq) K (a₁ * c₂ + c₁ * a₂) * y := by
        rw [h1, h2']; simp only [map_add, map_mul]
        linear_combination (algebraMap (RatFunc Fq) K c₁ * algebraMap (RatFunc Fq) K c₂) * hy
      rw [hprod, hf_pair, h1, h2', hf_pair, hf_pair]; simp only [map_add, map_mul]
      linear_combination -(algebraMap (RatFunc Fq) K c₁ * algebraMap (RatFunc Fq) K c₂) * hy
    map_smul' := fun r z ↦ by
      simp only [f, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [Algebra.smul_def]
      ring }

theorem quadConj_def {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) (z : K) :
    let b := quadraticExtensionBasis (RatFunc Fq) K
      (notMem_range_algebraMap_of_sq_eq hD hdeg hgen hy)
      (finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy)
    quadConj hD hdeg hgen hy z =
      algebraMap (RatFunc Fq) K (b.repr z 0) - algebraMap (RatFunc Fq) K (b.repr z 1) * y := rfl

@[simp]
theorem quadConj_apply_add_mul {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (a b : RatFunc Fq) :
    quadConj hD hdeg hgen hy (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K b * y) =
      algebraMap (RatFunc Fq) K a - algebraMap (RatFunc Fq) K b * y := by
  let bs := quadraticExtensionBasis (RatFunc Fq) K
    (notMem_range_algebraMap_of_sq_eq hD hdeg hgen hy)
    (finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy)
  have hrepr : bs.repr (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K b * y) =
      Finsupp.single 0 a + Finsupp.single 1 b :=
    bs.repr.symm.injective (by simp [bs, Algebra.smul_def])
  rw [quadConj_def]; simp only [bs] at hrepr; simp [hrepr]

@[simp] theorem quadConj_apply_gen {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    quadConj hD hdeg hgen hy y = -y := by simpa using quadConj_apply_add_mul hD hdeg hgen hy 0 1

@[simp] theorem quadConj_symm {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    (quadConj hD hdeg hgen hy).symm = quadConj hD hdeg hgen hy := AlgEquiv.ext fun _ ↦ rfl

@[simp] theorem quadConj_quadConj {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) (z : K) :
    quadConj hD hdeg hgen hy (quadConj hD hdeg hgen hy z) = z := by
  have h := (quadConj hD hdeg hgen hy).symm_apply_apply z; rwa [quadConj_symm] at h

/-- The field norm of `a + b * y` in `K = Fq(X, y)` over `Fq(X)` is `a ^ 2 - b ^ 2 * D`. -/
theorem norm_add_mul_of_sq_eq {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) (a b : RatFunc Fq) :
    Algebra.norm (RatFunc Fq) (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K b * y) =
      a ^ 2 - b ^ 2 * algebraMap Fq[X] (RatFunc Fq) D := by
  have _ : Algebra.IsQuadraticExtension (RatFunc Fq) K :=
    ⟨finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy⟩
  exact Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq
    (notMem_range_algebraMap_of_sq_eq hD hdeg hgen hy) hy b a

/-- The field trace of `a + b * y` in `K = Fq(X, y)` over `Fq(X)` is `2 * a`. -/
theorem trace_add_mul_of_sq_eq {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) (a b : RatFunc Fq) :
    Algebra.trace (RatFunc Fq) K (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K b * y) =
      2 * a := by
  have _ : Algebra.IsQuadraticExtension (RatFunc Fq) K :=
    ⟨finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy⟩
  exact Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul_of_sq_eq
    (notMem_range_algebraMap_of_sq_eq hD hdeg hgen hy) hy b a

theorem quadConj_ne_one [Algebra Fq K] (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    quadConj hD hdeg hgen hy ≠ 1 := by
  intro h
  have hy' := DFunLike.congr_fun h y
  rw [quadConj_apply_gen, AlgEquiv.one_apply] at hy'
  have h2y : algebraMap Fq K (2 : Fq) * y = 0 := by rw [map_ofNat]; linear_combination -hy'
  have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left
    (mt (map_eq_zero_iff (algebraMap Fq K) (algebraMap Fq K).injective).mp h2)
  exact notMem_range_algebraMap_of_sq_eq hD hdeg hgen hy ⟨0, by rw [map_zero, hy0]⟩

/-- The norm of `z ∈ K` equals `z * quadConj z` inside `K`. -/
theorem algebraMap_norm_eq_mul_quadConj [Algebra Fq K] (h2 : (2 : Fq) ≠ 0) {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) (z : K) :
    algebraMap (RatFunc Fq) K (Algebra.norm (RatFunc Fq) z) = z * quadConj hD hdeg hgen hy z := by
  have _ : Algebra.IsQuadraticExtension (RatFunc Fq) K :=
    ⟨finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy⟩
  exact Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul (RatFunc Fq) K
    (quadConj_ne_one h2 hD hdeg hgen hy) z

end QuadConj
section QuadraticAlgebra

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K]

variable (Fq K) in
/-- The image of `RatFunc.X` in any field extension `K / RatFunc Fq` is transcendental over `Fq`. -/
theorem transcendental_algebraMap_ratFunc_X :
    Transcendental Fq (algebraMap (RatFunc Fq) K RatFunc.X) :=
  (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective (RatFunc Fq) K)).mpr
    RatFunc.transcendental_X

variable (Fq K) in
/-- Canonical `Fq`-algebra isomorphism `Algebra.adjoin Fq {x} ≃ₐ[Fq] Fq[X]`. -/
noncomputable def polySubalgebraEquiv :
    Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X} ≃ₐ[Fq] Fq[X] :=
  (Polynomial.algEquivOfTranscendental Fq (algebraMap (RatFunc Fq) K RatFunc.X)
    (transcendental_algebraMap_ratFunc_X Fq K)).symm

theorem polySubalgebraEquiv_def :
    polySubalgebraEquiv Fq K =
      (Polynomial.algEquivOfTranscendental Fq (algebraMap (RatFunc Fq) K RatFunc.X)
        (transcendental_algebraMap_ratFunc_X Fq K)).symm := rfl

@[simp]
theorem coe_polySubalgebraEquiv_symm_apply (p : Fq[X]) :
    ((polySubalgebraEquiv Fq K).symm p : K) =
      algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) p) := by
  rw [polySubalgebraEquiv_def, AlgEquiv.symm_symm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
  | monomial n c =>
    have hx : ((Polynomial.algEquivOfTranscendental Fq (algebraMap (RatFunc Fq) K RatFunc.X)
        (transcendental_algebraMap_ratFunc_X Fq K)) Polynomial.X : K) =
        algebraMap (RatFunc Fq) K RatFunc.X := by simp [Polynomial.algEquivOfTranscendental]
    have hC : ((Polynomial.algEquivOfTranscendental Fq (algebraMap (RatFunc Fq) K RatFunc.X)
        (transcendental_algebraMap_ratFunc_X Fq K)) (C c) : K) = algebraMap Fq K c := by
      rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
      hx, hC, map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply Fq (RatFunc Fq) K]

@[simp]
theorem polySubalgebraEquiv_apply_X :
    polySubalgebraEquiv Fq K
      ⟨algebraMap (RatFunc Fq) K RatFunc.X, Algebra.self_mem_adjoin_singleton Fq _⟩ = X := by
  apply (polySubalgebraEquiv Fq K).symm.injective; ext; simp [RatFunc.algebraMap_X]

/-- Every polynomial image in `K` lies in the polynomial subalgebra `Fq[x]`. -/
theorem algebraMap_polynomial_mem_adjoin (p : Fq[X]) :
    algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) p) ∈
      Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X} := by
  rw [← coe_polySubalgebraEquiv_symm_apply]; exact ((polySubalgebraEquiv Fq K).symm p).property

/-- A quadratic extension `K = Fq(X, y)` (`y ^ 2 = D`, `D` squarefree nonconstant, `2 ≠ 0`) is an
algebraic function field over `Fq`. -/
theorem isFunctionField_of_sq_eq (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    IsFunctionField Fq K := by
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  exact isFunctionField_iff_functionField.mpr inferInstance

/-- The integral closure of `Fq[x]` in `K = Fq(X, y)` is a Dedekind domain. -/
theorem isDedekindDomain_integralClosure_of_sq_eq (h2 : (2 : Fq) ≠ 0) {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    IsDedekindDomain
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) :=
  isDedekindDomain_integralClosure_adjoin (isFunctionField_of_sq_eq h2 hD hdeg hgen hy)
    (algebraMap (RatFunc Fq) K RatFunc.X)

/-- `K` is the field of fractions of the integral closure of `Fq[x]` in `K = Fq(X, y)`. -/
theorem isFractionRing_integralClosure_of_sq_eq (h2 : (2 : Fq) ≠ 0) {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    IsFractionRing
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) K :=
  isFractionRing_integralClosure_adjoin (isFunctionField_of_sq_eq h2 hD hdeg hgen hy)
    (transcendental_algebraMap_ratFunc_X Fq K)

theorem coe_adjoin_eq_algebraMap_polySubalgebraEquiv
    (a : Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) :
    (a : K) =
      algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) (polySubalgebraEquiv Fq K a)) := by
  rw [← coe_polySubalgebraEquiv_symm_apply]
  exact (congrArg Subtype.val ((polySubalgebraEquiv Fq K).symm_apply_apply a)).symm

private theorem algebraMap_mem_integralClosure_iff {r : RatFunc Fq} :
    algebraMap (RatFunc Fq) K r ∈
        integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K ↔
      ∃ p : Fq[X], algebraMap Fq[X] (RatFunc Fq) p = r := by
  set A := Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}
  refine ⟨fun hr ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ (integralClosure A K).algebraMap_mem
    ⟨_, algebraMap_polynomial_mem_adjoin p⟩⟩
  obtain ⟨f, hf_monic, hf_eval⟩ := (mem_integralClosure_iff A K).mp hr
  let φ : A →+* Fq[X] := (polySubalgebraEquiv Fq K).toRingHom
  have hcomp : ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq))).comp φ =
      algebraMap A K := RingHom.ext fun a ↦ (coe_adjoin_eq_algebraMap_polySubalgebraEquiv a).symm
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨f.map φ, hf_monic.map φ,
    (algebraMap (RatFunc Fq) K).injective ?_⟩
  rw [map_zero, ← hf_eval, Polynomial.hom_eval₂, Polynomial.eval₂_map]; congr 1

/-- `quadConj` preserves the integral closure of `Fq[x]` in `K`. -/
theorem quadConj_mem_integralClosure {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) {z : K}
    (hz : z ∈ integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) :
    quadConj hD hdeg hgen hy z ∈
      integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K := by
  set A := Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}
  obtain ⟨f, hf_monic, hf_eval⟩ := (mem_integralClosure_iff A K).mp hz
  refine (mem_integralClosure_iff A K).mpr ⟨f, hf_monic, ?_⟩
  have hcomp : (quadConj hD hdeg hgen hy).toRingHom.comp (algebraMap A K) = algebraMap A K :=
    RingHom.ext fun a ↦ by
      change quadConj hD hdeg hgen hy (a : K) = (a : K)
      rw [coe_adjoin_eq_algebraMap_polySubalgebraEquiv a, AlgEquiv.commutes]
  have hmap := congrArg (quadConj hD hdeg hgen hy).toRingHom hf_eval
  rwa [map_zero, Polynomial.hom_eval₂, hcomp] at hmap

/-- **Characterization of the integral closure $\mathcal{O}_K = A + A y$**: in odd characteristic,
for squarefree nonconstant $D \in F_q[X]$ and $K = F_q(X, y)$ with $y^2 = D$, an element of $K$ is
integral over $A = F_q[x]$ if and only if it has the form $a + b y$ with $a, b \in F_q[X]$. -/
theorem mem_integralClosure_iff_exists_eq_add_mul (h2 : (2 : Fq) ≠ 0) {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) {z : K} :
    z ∈ integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K ↔
      ∃ a b : Fq[X],
        z = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) a) +
          algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) b) * y := by
  set A := Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}
  have hy_mem : y ∈ integralClosure A K :=
    (mem_integralClosure_iff A K).mpr ⟨X ^ 2 - C ⟨_, algebraMap_polynomial_mem_adjoin D⟩,
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hy]⟩
  refine ⟨fun hz ↦ ?_, fun ⟨a, b, hab⟩ ↦ hab ▸ add_mem
    ((integralClosure A K).algebraMap_mem ⟨_, algebraMap_polynomial_mem_adjoin a⟩)
    (mul_mem ((integralClosure A K).algebraMap_mem
      ⟨_, algebraMap_polynomial_mem_adjoin b⟩) hy_mem)⟩
  obtain ⟨⟨a, b⟩, rfl, -⟩ := existsUnique_eq_add_mul_of_sq_eq hD hdeg hgen hy z
  have hconj := quadConj_mem_integralClosure hD hdeg hgen hy hz
  have hsum : algebraMap (RatFunc Fq) K (2 * a) ∈ integralClosure A K := by
    rw [show algebraMap (RatFunc Fq) K (2 * a) =
        (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K b * y) +
          quadConj hD hdeg hgen hy (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K b * y)
      by rw [quadConj_apply_add_mul, map_mul, map_ofNat]; ring]
    exact add_mem hz hconj
  obtain ⟨a2, ha2⟩ := algebraMap_mem_integralClosure_iff.mp hsum
  set a₀ : Fq[X] := C (2 : Fq)⁻¹ * a2
  have ha_eq : algebraMap Fq[X] (RatFunc Fq) a₀ = a := by
    rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ha2, map_inv₀, map_ofNat,
      ← mul_assoc, inv_mul_cancel₀ (by rwa [← map_ofNat (algebraMap Fq (RatFunc Fq)), ne_eq,
        map_eq_zero]), one_mul]
  have hprod : algebraMap (RatFunc Fq) K (a ^ 2 - b ^ 2 * algebraMap Fq[X] (RatFunc Fq) D) ∈
      integralClosure A K := by
    rw [show algebraMap (RatFunc Fq) K (a ^ 2 - b ^ 2 * algebraMap Fq[X] (RatFunc Fq) D) =
        (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K b * y) *
          quadConj hD hdeg hgen hy (algebraMap (RatFunc Fq) K a + algebraMap (RatFunc Fq) K b * y)
      by rw [quadConj_apply_add_mul, map_sub, map_pow, map_mul, map_pow]
         linear_combination (algebraMap (RatFunc Fq) K b ^ 2) * hy]
    exact mul_mem hz hconj
  obtain ⟨n₀, hn₀⟩ := algebraMap_mem_integralClosure_iff.mp hprod
  have hb2D : algebraMap Fq[X] (RatFunc Fq) (a₀ ^ 2 - n₀) =
      b ^ 2 * algebraMap Fq[X] (RatFunc Fq) D := by rw [map_sub, map_pow, ha_eq, hn₀]; ring
  have hnum_denom : b.num ^ 2 * D = b.denom ^ 2 * (a₀ ^ 2 - n₀) :=
    FaithfulSMul.algebraMap_injective Fq[X] (RatFunc Fq) <| by
      simp only [map_mul, map_pow, hb2D, ratFunc_num_eq_mul_denom b]; ring
  have hdvd : b.denom ^ 2 ∣ D :=
    (RatFunc.isCoprime_num_denom b).pow.symm.dvd_of_dvd_mul_left ⟨a₀ ^ 2 - n₀, hnum_denom⟩
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp (hD b.denom (by simpa only [sq] using hdvd))
  refine ⟨a₀, C c⁻¹ * b.num, ?_⟩
  have hb_eq : algebraMap Fq[X] (RatFunc Fq) (C c⁻¹ * b.num) = b := by
    have hnd : algebraMap Fq[X] (RatFunc Fq) b.num / algebraMap Fq (RatFunc Fq) c = b := by
      simpa only [← hc, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C] using
        RatFunc.num_div_denom b
    rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_inv₀,
      ← div_eq_inv_mul, hnd]
  rw [ha_eq, hb_eq]

/-- Restriction of the Galois involution `quadConj` to a ring automorphism of `O_K`. -/
noncomputable def quadConjInt {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K ≃+*
      integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K where
  toFun z := ⟨quadConj hD hdeg hgen hy z.val, quadConj_mem_integralClosure hD hdeg hgen hy
      z.property⟩
  invFun z := ⟨quadConj hD hdeg hgen hy z.val, quadConj_mem_integralClosure hD hdeg hgen hy
      z.property⟩
  left_inv z := Subtype.ext (quadConj_quadConj hD hdeg hgen hy z.val)
  right_inv z := Subtype.ext (quadConj_quadConj hD hdeg hgen hy z.val)
  map_mul' z₁ z₂ := Subtype.ext (map_mul _ z₁.val z₂.val)
  map_add' z₁ z₂ := Subtype.ext (map_add _ z₁.val z₂.val)

@[simp]
theorem coe_quadConjInt {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (z : integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) :
    (quadConjInt hD hdeg hgen hy z : K) = quadConj hD hdeg hgen hy z.val := rfl

end QuadraticAlgebra

/-! ### 2. Splitting of the place at infinity, genus, and exact constants -/

private theorem irreducible_X_sq_sub_C_of_not_isSquare {L : Type*} [Field L] {c : L}
    (hc : ¬ IsSquare c) : Irreducible (X ^ 2 - C c : L[X]) := by
  have hdeg : (X ^ 2 - C c : L[X]).natDegree = 2 := Polynomial.natDegree_X_pow_sub_C c
  have hne : (X ^ 2 - C c : L[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl))
  by_cases hb : b.natDegree = 0
  · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl))
  exfalso
  have ha1 : a.natDegree = 1 := by omega
  have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
  have ha_eq : a = C a.leadingCoeff * X + C (a.coeff 0) := by
    simpa only [← ha1, Polynomial.coeff_natDegree] using
      Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
  set r : L := -a.coeff 0 / a.leadingCoeff
  have hroot : Polynomial.eval r a = 0 := by rw [ha_eq]; simp [r]; field_simp [hlc]; ring
  have hroot' : Polynomial.eval r (X ^ 2 - C c) = 0 := by
    rw [hab, Polynomial.eval_mul, hroot, zero_mul]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hroot'
  exact hc ⟨r, by simpa only [sq] using hroot'.symm⟩

namespace Place

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K]

/-- A place of `Fq(X)` is `Place.infty Fq` if and only if `RatFunc.X` has a pole there. -/
theorem eq_infty_iff_ratFunc_X_notMem_integers (P : Place Fq (RatFunc Fq)) :
    P = Place.infty Fq ↔ RatFunc.X ∉ P.integers := by
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · simp only [true_iff, Place.mem_integers_iff_ord_nonneg, Place.ord_infty, RatFunc.intDegree_X]
    omega
  · simp only [Place.adicOfIrreducible_ne_infty hq, false_iff, not_not,
      Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_X]
    split_ifs <;> omega

/-- The places of `K` infinite on `O_K` are precisely the places lying over `Place.infty Fq`. -/
theorem setOf_exists_notMem_integers_integralClosure_eq_restrict_infty
    [Algebra.IsIntegral (RatFunc Fq) K] :
    {P : Place Fq K |
        ∃ r : integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K,
          algebraMap _ K r ∉ P.integers} =
      {P : Place Fq K | P.restrict Fq (RatFunc Fq) = Place.infty Fq} := by
  ext P; simp only [Set.mem_ofPred_eq, Subalgebra.algebraMap_apply]
  have h1 : (∃ r : integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K,
      (r : K) ∉ P.integers) ↔ algebraMap (RatFunc Fq) K RatFunc.X ∉ P.integers := by
    rw [← not_forall, not_iff_not]
    simpa only [Place.mem_integers_iff, Subtype.forall] using
      Place.forall_algebraMap_mem_integers_integralClosure_adjoin_iff P
        (x := algebraMap (RatFunc Fq) K RatFunc.X)
  rw [h1, eq_infty_iff_ratFunc_X_notMem_integers, Place.mem_integers_restrict_iff]

omit [Algebra Fq K] [IsScalarTower Fq (RatFunc Fq) K] in
private theorem even_sq_eq_infty_setup {D : Fq[X]} (hD : Squarefree D) (hdeg_pos : 0 < D.natDegree)
    {m : ℕ} (hdeg : D.natDegree = 2 * m) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    let u : RatFunc Fq := algebraMap Fq[X] (RatFunc Fq) D / RatFunc.X ^ (2 * m)
    let z : K := y / algebraMap (RatFunc Fq) K (RatFunc.X ^ m)
    ∃ hu : u ∈ (Place.infty Fq).integers,
      IsLocalRing.residue (Place.infty Fq).integers ⟨u, hu⟩ =
        algebraMap Fq (Place.infty Fq).ResidueField D.leadingCoeff ∧
      (RatFunc Fq)⟮z⟯ = ⊤ ∧
      (X ^ 2 - C ⟨u, hu⟩ : (Place.infty Fq).integers[X]).map
        (algebraMap (Place.infty Fq).integers (RatFunc Fq)) = minpoly (RatFunc Fq) z := by
  intro u z
  have hX0 : (RatFunc.X : RatFunc Fq) ≠ 0 := RatFunc.X_ne_zero
  have hD_rf : algebraMap Fq[X] (RatFunc Fq) D ≠ 0 := RatFunc.algebraMap_ne_zero hD.ne_zero
  have hX_eq : (RatFunc.X : RatFunc Fq) ^ (2 * m) =
      algebraMap Fq[X] (RatFunc Fq) (X ^ (2 * m)) := by rw [map_pow, RatFunc.algebraMap_X]
  have hX_rf : (RatFunc.X : RatFunc Fq) ^ (2 * m) ≠ 0 := pow_ne_zero _ hX0
  have hu : u ∈ (Place.infty Fq).integers := by
    rw [Place.mem_integers_iff_ord_nonneg, Place.ord_infty, RatFunc.intDegree_div hD_rf hX_rf,
      hX_eq, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow,
      hdeg, sub_self, neg_zero]
  have hres : IsLocalRing.residue (Place.infty Fq).integers ⟨u, hu⟩ =
      algebraMap Fq (Place.infty Fq).ResidueField D.leadingCoeff := by
    have hc_alg : algebraMap Fq (Place.infty Fq).ResidueField D.leadingCoeff =
        IsLocalRing.residue (Place.infty Fq).integers
          (algebraMap Fq (Place.infty Fq).integers D.leadingCoeff) := by
      rw [IsScalarTower.algebraMap_apply Fq (Place.infty Fq).integers (Place.infty Fq).ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq]
    rw [hc_alg, ← sub_eq_zero, ← map_sub, Place.residue_eq_zero_iff_valuation_lt_one]
    change (Place.infty Fq).valuation (u - algebraMap Fq (RatFunc Fq) D.leadingCoeff) < 1
    set S : Fq[X] := D - C D.leadingCoeff * X ^ (2 * m)
    rw [show u - algebraMap Fq (RatFunc Fq) D.leadingCoeff =
        algebraMap Fq[X] (RatFunc Fq) S / RatFunc.X ^ (2 * m) by
      simp only [u, S, map_sub, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        ← RatFunc.algebraMap_eq_C]; field_simp [hX_rf]]
    rcases eq_or_ne S 0 with hS0 | hS0; · simp [hS0]
    have hS_rf : algebraMap Fq[X] (RatFunc Fq) S ≠ 0 := RatFunc.algebraMap_ne_zero hS0
    rw [Place.valuation_infty_lt_one_iff (div_ne_zero hS_rf hX_rf),
      RatFunc.intDegree_div hS_rf hX_rf, hX_eq, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow]
    have hS_lt : S.natDegree < 2 * m := by
      rw [← hdeg]
      refine Polynomial.natDegree_lt_natDegree hS0 (Polynomial.degree_sub_lt_left ?_ hD.ne_zero ?_)
      · rw [Polynomial.degree_C_mul_X_pow (2 * m) (Polynomial.leadingCoeff_ne_zero.mpr hD.ne_zero),
          Polynomial.degree_eq_natDegree hD.ne_zero, hdeg]
      · rw [Polynomial.leadingCoeff_C_mul_X_pow]
    omega
  have hXmK0 : algebraMap (RatFunc Fq) K (RatFunc.X ^ m) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap (RatFunc Fq) K)).mpr (pow_ne_zero m hX0)
  have hz_gen : (RatFunc Fq)⟮z⟯ = ⊤ := eq_top_iff.mpr <| by
    rw [← hgen, IntermediateField.adjoin_simple_le_iff,
      show y = algebraMap (RatFunc Fq) K (RatFunc.X ^ m) * z by
        dsimp only [z]; rw [mul_div_cancel₀ _ hXmK0]]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ _)
  have hz_sq : z ^ 2 = algebraMap (RatFunc Fq) K u := by
    simp only [z, u, div_pow, hy, map_div₀, map_pow, ← pow_mul, mul_comm m 2]
  have hrank := finrank_ratFunc_eq_two_of_sq_eq hD hdeg_pos hgen hy
  have _ : FiniteDimensional (RatFunc Fq) K := Module.finite_of_finrank_pos (by omega)
  have hmin_deg : (minpoly (RatFunc Fq) z).natDegree = 2 := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite (RatFunc Fq) z), hz_gen,
      IntermediateField.finrank_top', hrank]
  have hmin_z : minpoly (RatFunc Fq) z = X ^ 2 - C u :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite _ z))
      (Polynomial.monic_X_pow_sub_C u two_ne_zero) (minpoly.dvd (RatFunc Fq) z (by simp [hz_sq]))
      (by rw [Polynomial.natDegree_X_pow_sub_C, hmin_deg])).symm
  exact ⟨hu, hres, hz_gen, by rw [hmin_z]; simp [ValuationSubring.algebraMap_apply]⟩

/-- **Real quadratic splitting at infinity**: when `D` has even degree and square leading
coefficient, `Place.infty Fq` splits in `K = Fq(X, y)` into two distinct places of degree one. -/
theorem exists_two_restrict_eq_infty_of_real_sq_eq [Algebra.IsIntegral (RatFunc Fq) K]
    (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    (heven : Even D.natDegree) (hsq : IsSquare D.leadingCoeff) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    ∃ P₁ P₂ : Place Fq K, P₁ ≠ P₂ ∧ P₁.degree = 1 ∧ P₂.degree = 1 ∧
      {P : Place Fq K | P.restrict Fq (RatFunc Fq) = Place.infty Fq} = {P₁, P₂} := by
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  obtain ⟨m, hm⟩ := heven; have hm2 : D.natDegree = 2 * m := by omega
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := fun h ↦ Polynomial.leadingCoeff_ne_zero.mpr hD.ne_zero (by simp [hr, h])
  have hr_ne : r ≠ -r := fun h ↦
    (mul_eq_zero.mp (show (2 : Fq) * r = 0 by linear_combination h)).elim h2 hr0
  obtain ⟨hu, hres_u, hz_gen, hφ_min⟩ := even_sq_eq_infty_setup hD hdeg hm2 hgen hy
  set r' : (Place.infty Fq).ResidueField := algebraMap Fq (Place.infty Fq).ResidueField r
  have hr'_ne : r' ≠ -r' := fun h ↦
    hr_ne ((algebraMap Fq (Place.infty Fq).ResidueField).injective (by rw [map_neg]; exact h))
  let γ : Bool → (Place.infty Fq).ResidueField[X] :=
    fun b ↦ if b then X - C r' else X - C (-r')
  have hinj : Function.Injective γ := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (hr'_ne (by simpa [γ] using congrArg (fun p ↦ p.coeff 0) h))
    · exact False.elim (hr'_ne (by simpa [γ] using (congrArg (fun p ↦ p.coeff 0) h).symm))
    · rfl
  have hprod : ∏ b : Bool, γ b =
      (X ^ 2 - C ⟨_, hu⟩ : (Place.infty Fq).integers[X]).map
        (IsLocalRing.residue (Place.infty Fq).integers) := by
    rw [Fintype.prod_bool]
    simp only [γ, ite_true, Bool.false_eq_true, ite_false, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, hres_u, hr, map_mul, r', map_neg]; ring
  obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := Fq)
    (IsFunctionField.ratFunc Fq) (Place.infty Fq) hz_gen hφ_min
    (fun b ↦ by cases b <;> exact Polynomial.monic_X_sub_C _)
    (fun b ↦ by cases b <;> exact Polynomial.irreducible_X_sub_C _) hinj hprod
  refine ⟨(e true).val, (e false).val,
    fun h ↦ Bool.noConfusion (e.injective (Subtype.ext h)), ?_, ?_, ?_⟩
  · rw [Place.degree_eq_degree_restrict_mul_relativeDegree Fq (RatFunc Fq), (e true).property,
      Place.degree_infty, he true]; simp [γ]
  · rw [Place.degree_eq_degree_restrict_mul_relativeDegree Fq (RatFunc Fq), (e false).property,
      Place.degree_infty, he false]; simp [γ]
  · ext P; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hP ↦ ?_,
      fun h ↦ h.elim (fun h ↦ h ▸ (e true).property) (fun h ↦ h ▸ (e false).property)⟩
    have hmem := e.apply_symm_apply ⟨P, hP⟩
    cases hb : e.symm ⟨P, hP⟩ <;> [right; left] <;>
      · rw [hb] at hmem; exact (congrArg Subtype.val hmem).symm

/-- **Inert quadratic behavior at infinity**: when `D` has even degree and non-square leading
coefficient, there is a unique place of `K = Fq(X, y)` above `Place.infty Fq`, of degree two. -/
theorem existsUnique_restrict_eq_infty_of_inert_sq_eq [Algebra.IsIntegral (RatFunc Fq) K]
    (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    (heven : Even D.natDegree) (hnsq : ¬ IsSquare D.leadingCoeff) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    ∃ P : Place Fq K, P.restrict Fq (RatFunc Fq) = Place.infty Fq ∧ P.degree = 2 ∧
      ∀ Q : Place Fq K, Q.restrict Fq (RatFunc Fq) = Place.infty Fq → Q = P := by
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  obtain ⟨m, hm⟩ := heven; have hm2 : D.natDegree = 2 * m := by omega
  obtain ⟨hu, hres_u, hz_gen, hφ_min⟩ := even_sq_eq_infty_setup hD hdeg hm2 hgen hy
  set c' : (Place.infty Fq).ResidueField :=
    algebraMap Fq (Place.infty Fq).ResidueField D.leadingCoeff
  have hnsq' : ¬ IsSquare c' := fun ⟨s, hs⟩ ↦
    hnsq ⟨(Place.inftyResidueFieldEquiv Fq).symm s,
      (Place.inftyResidueFieldEquiv Fq).injective (by
        rw [map_mul, (Place.inftyResidueFieldEquiv Fq).apply_symm_apply,
          Place.inftyResidueFieldEquiv_apply]; exact hs)⟩
  let γ : Unit → (Place.infty Fq).ResidueField[X] := fun _ ↦ X ^ 2 - C c'
  have hprod : ∏ i : Unit, γ i =
      (X ^ 2 - C ⟨_, hu⟩ : (Place.infty Fq).integers[X]).map
        (IsLocalRing.residue (Place.infty Fq).integers) := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton, γ,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hres_u, c']
  obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := Fq)
    (IsFunctionField.ratFunc Fq) (Place.infty Fq) hz_gen hφ_min
    (fun _ ↦ Polynomial.monic_X_pow_sub_C c' two_ne_zero)
    (fun _ ↦ irreducible_X_sq_sub_C_of_not_isSquare hnsq') (fun _ _ _ ↦ rfl) hprod
  refine ⟨(e ()).val, (e ()).property, ?_, fun Q hQ ↦ ?_⟩
  · rw [Place.degree_eq_degree_restrict_mul_relativeDegree Fq (RatFunc Fq), (e ()).property,
      Place.degree_infty, he ()]; simp
  · have hmem := e.apply_symm_apply ⟨Q, hQ⟩
    rw [show e.symm ⟨Q, hQ⟩ = () from rfl] at hmem; exact (congrArg Subtype.val hmem).symm

/-- **Ramified quadratic behavior at infinity**: when `D` has odd degree, there is a unique place
of `K = Fq(X, y)` above `Place.infty Fq`, and it has degree one. -/
theorem existsUnique_restrict_eq_infty_of_ramified_sq_eq [Algebra.IsIntegral (RatFunc Fq) K]
    {D : Fq[X]} (hodd : Odd D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    ∃ P : Place Fq K, P.restrict Fq (RatFunc Fq) = Place.infty Fq ∧ P.degree = 1 ∧
      ∀ Q : Place Fq K, Q.restrict Fq (RatFunc Fq) = Place.infty Fq → Q = P :=
  Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd hodd hgen hy

end Place

section Genus

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K]

/-- **Even-degree genus relation**: for squarefree `D` of even positive degree in odd
characteristic, `2 * genus Fq K + 2 = D.natDegree`. -/
theorem two_mul_genus_add_two_eq_of_even_sq_eq (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) (heven : Even D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    2 * genus Fq K + 2 = D.natDegree := by
  rw [genus_eq_of_sq_eq h2 hD hdeg hgen hy]
  obtain ⟨m, hm⟩ := heven
  omega

/-- **Odd-degree genus relation**: for squarefree `D` of odd degree in odd characteristic,
`2 * genus Fq K + 1 = D.natDegree`. -/
theorem two_mul_genus_add_one_eq_of_odd_sq_eq (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D)
    (hodd : Odd D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    2 * genus Fq K + 1 = D.natDegree := by
  have hdeg : 0 < D.natDegree := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hodd)
  rw [genus_eq_of_sq_eq h2 hD hdeg hgen hy]
  obtain ⟨m, hm⟩ := hodd
  omega

end Genus

/-! ### 3. Ideal and fractional ideal norms -/

section IdealNorms

/-- `Ring.HasFiniteQuotients` transfers along a ring isomorphism. -/
theorem hasFiniteQuotients_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [Ring.HasFiniteQuotients R] (e : R ≃+* S) : Ring.HasFiniteQuotients S where
  finiteQuotient {I} hI := by
    let J : Ideal R := I.comap e.toRingHom
    have hJ : J ≠ ⊥ := fun hbot ↦ hI (eq_bot_iff.mpr fun s hs ↦ by
      have hm : e.symm s ∈ J := by rw [Ideal.mem_comap]; simpa using hs
      rw [hbot, Submodule.mem_bot] at hm; simpa using congrArg e hm)
    have _ : Finite (R ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
    exact Finite.of_equiv (R ⧸ J)
      (Ideal.quotientEquiv J I e (Ideal.map_comap_of_surjective _ e.surjective I).symm).toEquiv

/-- The quotient `Fq[X] ⧸ (p)` for nonzero `p : Fq[X]` has cardinality `|Fq| ^ p.natDegree`. -/
theorem natCard_quotient_span_polynomial {Fq : Type*} [Field Fq]
    {p : Fq[X]} (hp : p ≠ 0) :
    Nat.card (Fq[X] ⧸ Ideal.span {p}) = Nat.card Fq ^ p.natDegree := by
  change Nat.card (AdjoinRoot p) = _
  rw [Nat.card_congr (AdjoinRoot.powerBasis hp).basis.equivFun.toEquiv, Nat.card_fun,
    Nat.card_fin, AdjoinRoot.powerBasis_dim hp]

/-- The polynomial ring `Fq[X]` over a finite field has finite quotients. -/
theorem hasFiniteQuotients_polynomial (Fq : Type*) [Field Fq] [Finite Fq] :
    Ring.HasFiniteQuotients Fq[X] where
  finiteQuotient {I} hI := by
    obtain ⟨p, rfl⟩ := Submodule.IsPrincipal.principal I
    have hp : p ≠ 0 := by simpa [Ideal.span_singleton_eq_bot] using hI
    change Finite (AdjoinRoot p)
    exact Finite.of_equiv _ (AdjoinRoot.powerBasis hp).basis.equivFun.toEquiv.symm

private theorem natCard_quotient_span_of_equiv_prod {A O : Type*}
    [CommRing A] [CommRing O] [Module A O] (e : (A × A) ≃ₗ[A] O)
    {d : A} {dO : O} (hdO : ∀ w : O, dO * w = d • w) :
    Nat.card (O ⧸ Ideal.span {dO}) = Nat.card (A ⧸ Ideal.span {d}) ^ 2 := by
  let π : O →+ (A ⧸ Ideal.span {d}) × (A ⧸ Ideal.span {d}) :=
    { toFun := fun z ↦ (Ideal.Quotient.mk _ (e.symm z).1, Ideal.Quotient.mk _ (e.symm z).2)
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  have hπ_surj : Function.Surjective π := fun ⟨q₁, q₂⟩ ↦ by
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    exact ⟨e (r₁, r₂), by simp [π]⟩
  have hπ_ker : π.ker = (Ideal.span {dO}).toAddSubgroup := by
    ext z
    simp only [AddMonoidHom.mem_ker, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Submodule.mem_toAddSubgroup]
    refine ⟨fun ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ ↦ ⟨e (r₁, r₂), ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    · rw [← e.apply_symm_apply z, show e.symm z = d • (r₁, r₂) from Prod.ext hr₁ hr₂,
        map_smul, ← hdO]
    · rw [hw, hdO, map_smul]
      exact ⟨⟨(e.symm w).1, rfl⟩, ⟨(e.symm w).2, rfl⟩⟩
  have h1 : O ⧸ (Ideal.span {dO}).toAddSubgroup ≃+
      (A ⧸ Ideal.span {d}) × (A ⧸ Ideal.span {d}) :=
    (QuotientAddGroup.quotientAddEquivOfEq hπ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj)
  rw [show Nat.card (O ⧸ Ideal.span {dO}) =
    Nat.card (O ⧸ (Ideal.span {dO}).toAddSubgroup) from rfl,
    Nat.card_congr h1.toEquiv, Nat.card_prod, sq]

section QuadraticNorm

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K]

/-- Explicit `A`-linear isomorphism `A × A ≃ₗ[A] O_K` witnessing the `A`-basis `(1, y)`. -/
noncomputable def integralClosureEquivProd (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X} ×
      Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) ≃ₗ[
        Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}]
      integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K := by
  let A := Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}
  let yO : integralClosure A K :=
    ⟨y, (mem_integralClosure_iff_exists_eq_add_mul h2 hD hdeg hgen hy).mpr ⟨0, 1, by simp⟩⟩
  let f : (A × A) →ₗ[A] integralClosure A K :=
    { toFun := fun p ↦ algebraMap A _ p.1 + algebraMap A _ p.2 * yO
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun r ⟨p₁, p₂⟩ ↦ by
        change algebraMap A _ (r * p₁) + algebraMap A _ (r * p₂) * yO =
          algebraMap A _ r * (algebraMap A _ p₁ + algebraMap A _ p₂ * yO)
        simp only [map_mul]; ring }
  refine LinearEquiv.ofBijective f ⟨fun p q hpq ↦ ?_, fun z ↦ ?_⟩
  · have hK : (p.1 : K) + (p.2 : K) * y = (q.1 : K) + (q.2 : K) * y := congrArg Subtype.val hpq
    rw [coe_adjoin_eq_algebraMap_polySubalgebraEquiv p.1,
      coe_adjoin_eq_algebraMap_polySubalgebraEquiv p.2,
      coe_adjoin_eq_algebraMap_polySubalgebraEquiv q.1,
      coe_adjoin_eq_algebraMap_polySubalgebraEquiv q.2] at hK
    obtain ⟨h1, h2'⟩ := eq_of_add_mul_eq_add_mul_of_sq_eq hD hdeg hgen hy hK
    have hinj := FaithfulSMul.algebraMap_injective Fq[X] (RatFunc Fq)
    exact Prod.ext ((polySubalgebraEquiv Fq K).injective (hinj h1))
      ((polySubalgebraEquiv Fq K).injective (hinj h2'))
  · obtain ⟨a, b, hab⟩ :=
      (mem_integralClosure_iff_exists_eq_add_mul h2 hD hdeg hgen hy).mp z.property
    refine ⟨((polySubalgebraEquiv Fq K).symm a, (polySubalgebraEquiv Fq K).symm b),
      Subtype.ext ?_⟩
    change ((polySubalgebraEquiv Fq K).symm a : K) + ((polySubalgebraEquiv Fq K).symm b : K) * y = z
    rw [coe_polySubalgebraEquiv_symm_apply, coe_polySubalgebraEquiv_symm_apply, hab]

/-- The integral closure `O_K` of `Fq[x]` in `K = Fq(X, y)` has finite quotients when `Fq` is
finite. -/
theorem hasFiniteQuotients_integralClosure_of_sq_eq [Finite Fq] (h2 : (2 : Fq) ≠ 0) {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    Ring.HasFiniteQuotients
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) := by
  let A := Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}
  have _ : Ring.HasFiniteQuotients Fq[X] := hasFiniteQuotients_polynomial Fq
  have _ : Ring.HasFiniteQuotients A :=
    hasFiniteQuotients_of_ringEquiv (polySubalgebraEquiv Fq K).symm.toRingEquiv
  have _ : Module.Finite A (integralClosure A K) :=
    Module.Finite.equiv (integralClosureEquivProd h2 hD hdeg hgen hy)
  exact Ring.HasFiniteQuotients.of_module_finite A (integralClosure A K)

/-- The integral closure `O_K` of `Fq[x]` in `K` is infinite. -/
theorem infinite_integralClosure_adjoin_ratFunc_X :
    Infinite (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) := by
  let A := Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}
  have _ : Infinite A := Infinite.of_injective _ (polySubalgebraEquiv Fq K).symm.injective
  exact Infinite.of_injective (algebraMap A (integralClosure A K)) fun a b h ↦ by
    have hK : ((algebraMap A (integralClosure A K) a : integralClosure A K) : K) =
        ((algebraMap A (integralClosure A K) b : integralClosure A K) : K) :=
      congrArg Subtype.val h
    exact Subtype.ext hK

private theorem absNorm_span_map_ringEquiv {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Infinite R] (σ : R ≃+* R) (c : R) :
    Ideal.absNorm (Ideal.span {σ c}) = Ideal.absNorm (Ideal.span {c}) := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact (Nat.card_congr (Ideal.quotientEquiv (Ideal.span {c}) (Ideal.span {σ c}) σ
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)).toEquiv).symm

private theorem absNorm_span_sq_eq_natCard_of_mul_conj {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Infinite R] (σ : R ≃+* R) {c dO : R} (hprod : c * σ c = dO) :
    Ideal.absNorm (Ideal.span {c}) ^ 2 = Nat.card (R ⧸ Ideal.span {dO}) := by
  have hσ := absNorm_span_map_ringEquiv σ c
  calc Ideal.absNorm (Ideal.span {c}) ^ 2
      = Ideal.absNorm (Ideal.span {c}) * Ideal.absNorm (Ideal.span {σ c}) := by rw [sq, hσ]
    _ = Ideal.absNorm (Ideal.span {dO}) := by
        rw [← map_mul, Ideal.span_singleton_mul_span_singleton, hprod]
    _ = Nat.card (R ⧸ Ideal.span {dO}) := Ideal.absNorm_eq_natCard _

private theorem absNorm_span_eq_of_sq_eq_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Infinite R] (σ : R ≃+* R) {c dO : R} (hprod : c * σ c = dO) {q n : ℕ}
    (hcard : Nat.card (R ⧸ Ideal.span {dO}) = (q ^ n) ^ 2) :
    Ideal.absNorm (Ideal.span {c}) = q ^ n :=
  Nat.pow_left_injective two_ne_zero <| by
    dsimp only; rw [absNorm_span_sq_eq_natCard_of_mul_conj σ hprod, hcard]

/-- **Principal ideal norm in a quadratic function field**: for any nonzero `c ∈ O_K`,
`Ideal.absNorm (Ideal.span {c}) = |Fq| ^ deg(Norm_{K/Fq(X)}(c))`. -/
theorem absNorm_span_singleton_of_sq_eq
    [IsDedekindDomain
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)]
    (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (c : integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)
    (hc : c ≠ 0) :
    Ideal.absNorm (Ideal.span {c}) =
      Nat.card Fq ^ (Algebra.norm (RatFunc Fq) (c : K)).intDegree.natAbs := by
  let A := Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}
  have _ : Infinite (integralClosure A K) := infinite_integralClosure_adjoin_ratFunc_X
  let σ := quadConjInt hD hdeg hgen hy
  obtain ⟨a, b, hab⟩ := (mem_integralClosure_iff_exists_eq_add_mul h2 hD hdeg hgen hy).mp c.property
  set d : Fq[X] := a ^ 2 - b ^ 2 * D
  have hnorm_c : Algebra.norm (RatFunc Fq) (c : K) = algebraMap Fq[X] (RatFunc Fq) d := by
    rw [hab, norm_add_mul_of_sq_eq hD hdeg hgen hy]; simp only [d, map_sub, map_pow, map_mul]
  have hd0 : d ≠ 0 := fun hd ↦ by
    have h0 : (c : K) * quadConj hD hdeg hgen hy (c : K) = 0 := by
      rw [← algebraMap_norm_eq_mul_quadConj h2 hD hdeg hgen hy, hnorm_c, hd, map_zero, map_zero]
    rcases mul_eq_zero.mp h0 with hc0 | hsc0
    · exact hc (Subtype.ext hc0)
    · exact hc (Subtype.ext (by simpa using congrArg (quadConj hD hdeg hgen hy) hsc0))
  let dA := (polySubalgebraEquiv Fq K).symm d
  let dO := algebraMap A (integralClosure A K) dA
  have hprod : c * σ c = dO := Subtype.ext <| by
    change (c : K) * quadConj hD hdeg hgen hy (c : K) = (dA : K)
    rw [← algebraMap_norm_eq_mul_quadConj h2 hD hdeg hgen hy, hnorm_c,
      coe_polySubalgebraEquiv_symm_apply]
  have hA_card : Nat.card (A ⧸ Ideal.span {dA}) = Nat.card Fq ^ d.natDegree := by
    have heq := Ideal.quotientEquiv (Ideal.span {dA}) (Ideal.span {d})
      (polySubalgebraEquiv Fq K).toRingEquiv
      (by rw [Ideal.map_span, Set.image_singleton]; simp [dA])
    rw [Nat.card_congr heq.toEquiv, natCard_quotient_span_polynomial hd0]
  have hO_card : Nat.card (integralClosure A K ⧸ Ideal.span {dO}) =
      (Nat.card Fq ^ d.natDegree) ^ 2 :=
    (natCard_quotient_span_of_equiv_prod (integralClosureEquivProd h2 hD hdeg hgen hy)
      (fun _ ↦ Subtype.ext rfl)).trans (congrArg (· ^ 2) hA_card)
  rw [hnorm_c, RatFunc.intDegree_polynomial, Int.natAbs_natCast]
  exact absNorm_span_eq_of_sq_eq_pow σ hprod hO_card

end QuadraticNorm

section FractionalNorm

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]

private theorem absNorm_span_den_ne_zero (d : R⁰) :
    (Ideal.absNorm (Ideal.span {(d : R)}) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp
    (by rw [Ideal.span_singleton_eq_bot]; exact nonZeroDivisors.ne_zero d.property))

omit [IsDedekindDomain R] [Ring.HasFiniteQuotients R] in
private theorem fractionalIdeal_num_zero_eq_bot :
    (0 : FractionalIdeal R⁰ K).num = ⊥ := by
  have h := FractionalIdeal.den_mul_self_eq_num' R⁰ K (0 : FractionalIdeal R⁰ K)
  rw [mul_zero] at h
  exact FractionalIdeal.coeIdeal_injective (R := R) (K := K)
    (by dsimp only; rw [FractionalIdeal.coeIdeal_bot]; exact h.symm)

/-- The multiplicative norm of a fractional ideal `I` of a Dedekind domain `R` with finite
quotients, defined by `|R / I.num| / |R / (I.den)|` (taking `0` at `I = 0`). -/
noncomputable def fracIdealNorm : FractionalIdeal R⁰ K →*₀ ℚ where
  toFun I := (Ideal.absNorm I.num : ℚ) / (Ideal.absNorm (Ideal.span {(I.den : R)}) : ℚ)
  map_zero' := by simp [fractionalIdeal_num_zero_eq_bot]
  map_one' := by
    have h := FractionalIdeal.den_mul_self_eq_num' R⁰ K (1 : FractionalIdeal R⁰ K)
    rw [mul_one, ← FractionalIdeal.coeIdeal_span_singleton] at h
    have hnum : (1 : FractionalIdeal R⁰ K).num =
        Ideal.span {((1 : FractionalIdeal R⁰ K).den : R)} :=
      FractionalIdeal.coeIdeal_injective h.symm
    rw [hnum, div_self (absNorm_span_den_ne_zero _)]
  map_mul' I J := by
    have heq_id : (I * J).num * (Ideal.span {(I.den : R)} * Ideal.span {(J.den : R)}) =
        Ideal.span {((I * J).den : R)} * (I.num * J.num) := by
      apply FractionalIdeal.coeIdeal_injective (R := R) (K := K)
      simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
      rw [← FractionalIdeal.den_mul_self_eq_num' R⁰ K I,
        ← FractionalIdeal.den_mul_self_eq_num' R⁰ K J,
        ← FractionalIdeal.den_mul_self_eq_num' R⁰ K (I * J)]; ring
    have hcast : ((Ideal.absNorm (I * J).num : ℚ) *
        ((Ideal.absNorm (Ideal.span {(I.den : R)}) : ℚ) *
          (Ideal.absNorm (Ideal.span {(J.den : R)}) : ℚ))) =
        (Ideal.absNorm (Ideal.span {((I * J).den : R)}) : ℚ) *
        ((Ideal.absNorm I.num : ℚ) * (Ideal.absNorm J.num : ℚ)) := by
      exact_mod_cast (by simpa [map_mul] using congrArg Ideal.absNorm heq_id)
    rw [div_mul_div_comm, div_eq_div_iff (absNorm_span_den_ne_zero _)
      (mul_ne_zero (absNorm_span_den_ne_zero _) (absNorm_span_den_ne_zero _))]
    linarith

theorem fracIdealNorm_def (I : FractionalIdeal R⁰ K) :
    fracIdealNorm I =
      (Ideal.absNorm I.num : ℚ) / (Ideal.absNorm (Ideal.span {(I.den : R)}) : ℚ) := rfl

/-- Characterization of `fracIdealNorm` from `(J : FractionalIdeal R⁰ K) * I = L`. -/
theorem fracIdealNorm_eq_div_of_mul_eq {I : FractionalIdeal R⁰ K} {J L : Ideal R} (hJ : J ≠ ⊥)
    (h : (J : FractionalIdeal R⁰ K) * I = (L : FractionalIdeal R⁰ K)) :
    fracIdealNorm I = (Ideal.absNorm L : ℚ) / (Ideal.absNorm J : ℚ) := by
  have heq : I.num * J = Ideal.span {(I.den : R)} * L := by
    apply FractionalIdeal.coeIdeal_injective (R := R) (K := K)
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
    rw [← FractionalIdeal.den_mul_self_eq_num' R⁰ K I, ← h]; ring
  have hnorm : (Ideal.absNorm I.num : ℚ) * (Ideal.absNorm J : ℚ) =
      (Ideal.absNorm (Ideal.span {(I.den : R)}) : ℚ) * (Ideal.absNorm L : ℚ) := by
    exact_mod_cast (by simpa [map_mul] using congrArg Ideal.absNorm heq)
  rw [fracIdealNorm_def, div_eq_div_iff (absNorm_span_den_ne_zero _)
    (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hJ))]
  linarith

@[simp] theorem fracIdealNorm_coeIdeal (L : Ideal R) :
    fracIdealNorm (L : FractionalIdeal R⁰ K) = (Ideal.absNorm L : ℚ) := by
  rw [fracIdealNorm_eq_div_of_mul_eq (J := ⊤) (L := L) top_ne_bot (by simp)]; simp

@[simp] theorem fracIdealNorm_spanSingleton_algebraMap (r : R) :
    fracIdealNorm (FractionalIdeal.spanSingleton R⁰ (algebraMap R K r)) =
      (Ideal.absNorm (Ideal.span {r}) : ℚ) := by
  rw [← FractionalIdeal.coeIdeal_span_singleton, fracIdealNorm_coeIdeal]

theorem fracIdealNorm_nonneg (I : FractionalIdeal R⁰ K) : 0 ≤ fracIdealNorm I :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fracIdealNorm_eq_zero_iff (I : FractionalIdeal R⁰ K) : fracIdealNorm I = 0 ↔ I = 0 := by
  rw [fracIdealNorm_def, div_eq_zero_iff, or_iff_left (absNorm_span_den_ne_zero _),
    Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff]
  refine ⟨fun hbot ↦ ?_, fun h0 ↦ h0 ▸ fractionalIdeal_num_zero_eq_bot⟩
  have h := FractionalIdeal.den_mul_self_eq_num' R⁰ K I
  rw [hbot, FractionalIdeal.coeIdeal_bot] at h
  exact (mul_eq_zero.mp h).resolve_left fun hs0 ↦ by
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_eq_zero,
      Ideal.span_singleton_eq_bot] at hs0
    exact nonZeroDivisors.ne_zero I.den.property hs0

theorem fracIdealNorm_pos_of_ne_zero {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    0 < fracIdealNorm I :=
  lt_of_le_of_ne (fracIdealNorm_nonneg I) (Ne.symm (mt (fracIdealNorm_eq_zero_iff I).mp hI))
end FractionalNorm

/-- **Principal fractional ideal norm in a quadratic function field**: for any nonzero `z ∈ K`,
`fracIdealNorm (z O_K) = |Fq| ^ (Norm_{K/Fq(X)}(z)).intDegree`. -/
theorem fracIdealNorm_spanSingleton_of_sq_eq {Fq K : Type*} [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K]
    [IsDedekindDomain
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)]
    [Ring.HasFiniteQuotients
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)]
    [IsFractionRing
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) K]
    (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    {z : K} (hz : z ≠ 0) :
    fracIdealNorm
        (FractionalIdeal.spanSingleton
          (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)⁰ z) =
      (Nat.card Fq : ℚ) ^ (Algebra.norm (RatFunc Fq) z).intDegree := by
  have _ : Module.Finite (RatFunc Fq) K :=
    (finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy).1
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective
    (A := integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have ha0 : a ≠ 0 := fun h ↦ hz (by simpa [h] using hab.symm)
  have hbK : algebraMap _ K b ≠ 0 := by simpa [map_eq_zero] using hb0
  have hmul :
      (Ideal.span {b} :
        FractionalIdeal
          (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)⁰ K) *
      FractionalIdeal.spanSingleton _ z = (Ideal.span {a} : FractionalIdeal _ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul, ← hab, mul_div_cancel₀ _ hbK]
  rw [fracIdealNorm_eq_div_of_mul_eq (by simpa [Ideal.span_singleton_eq_bot] using hb0) hmul,
    absNorm_span_singleton_of_sq_eq h2 hD hdeg hgen hy a ha0,
    absNorm_span_singleton_of_sq_eq h2 hD hdeg hgen hy b hb0]
  have hnonneg :
      ∀ w : integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K,
        0 ≤ (Algebra.norm (RatFunc Fq) (w : K)).intDegree := fun w ↦ by
    obtain ⟨p, q, hpq⟩ :=
        (mem_integralClosure_iff_exists_eq_add_mul h2 hD hdeg hgen hy).mp w.property
    rw [hpq, norm_add_mul_of_sq_eq hD hdeg hgen hy,
      show algebraMap Fq[X] (RatFunc Fq) p ^ 2 -
        algebraMap Fq[X] (RatFunc Fq) q ^ 2 * algebraMap Fq[X] (RatFunc Fq) D =
        algebraMap Fq[X] (RatFunc Fq) (p ^ 2 - q ^ 2 * D) by simp,
      RatFunc.intDegree_polynomial]
    exact Nat.cast_nonneg _
  have hna0 : Algebra.norm (RatFunc Fq) (a : K) ≠ 0 := by
    rw [ne_eq, Algebra.norm_eq_zero_iff]; exact fun h ↦ ha0 (Subtype.ext h)
  have hnb0 : Algebra.norm (RatFunc Fq) (b : K) ≠ 0 := by
    rw [ne_eq, Algebra.norm_eq_zero_iff]; exact fun h ↦ hb0 (Subtype.ext h)
  have hnorm_div : Algebra.norm (RatFunc Fq) z =
      Algebra.norm (RatFunc Fq) (a : K) / Algebra.norm (RatFunc Fq) (b : K) :=
    eq_div_of_mul_eq hnb0 (by rw [← map_mul, ← hab]; exact congrArg _ (div_mul_cancel₀ _ hbK))
  rw [hnorm_div, RatFunc.intDegree_div hna0 hnb0,
    zpow_sub₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, Int.natAbs_of_nonneg (hnonneg a),
    Int.natAbs_of_nonneg (hnonneg b)]

end IdealNorms

/-! ### 4. Two class numbers: general bridge and quadratic function fields -/

namespace Divisor

open _root_.TauCeti.AlgebraicGeometry

section ClassNumberBridge

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]

variable (R) in
/-- Restriction of `Divisor.classGroupHom R hF` to the degree-zero class group `Cl⁰(F)`. -/
noncomputable def degreeZeroToClassGroupHom (hF : IsFunctionField k F) :
    (degreeClass hF).ker →+ Additive (ClassGroup R) :=
  (classGroupHom R hF).comp (degreeClass hF).ker.subtype

theorem degreeZeroToClassGroupHom_def (hF : IsFunctionField k F) :
    degreeZeroToClassGroupHom R hF = (classGroupHom R hF).comp (degreeClass hF).ker.subtype := rfl

@[simp]
theorem degreeZeroToClassGroupHom_apply (hF : IsFunctionField k F) (c : (degreeClass hF).ker) :
    degreeZeroToClassGroupHom R hF c = classGroupHom R hF c.val := rfl

/-- **Single infinite place class-number formula**: if `R` has a unique infinite place `P` and `F`
admits a divisor of degree `1`, then `#ClassGroup R = P.degree * classNumber hF`. -/
theorem card_classGroup_eq_degree_mul_classNumber (hF : IsFunctionField k F) {P : Place k F}
    (hP : {Q : Place k F | ∃ r : R, algebraMap R F r ∉ Q.integers} = {P})
    (hD₁ : ∃ D₁ : Divisor k F, degree D₁ = 1) [Finite (degreeClass hF).ker] :
    Nat.card (ClassGroup R) = P.degree * classNumber hF := by
  have hd_pos : 0 < P.degree := P.one_le_degree_of_isFunctionField hF
  have _ : NeZero P.degree := ⟨hd_pos.ne'⟩
  have _ : Finite (ClassGroup R) := finite_classGroup R hF inferInstance
  let φ : (Place.orderSystem hF).ClassGroup →+ ZMod P.degree :=
    (Int.castAddHom (ZMod P.degree)).comp (degreeClass hF)
  have hker_le : (classGroupHom R hF).ker ≤ φ.ker := by
    rw [ker_classGroupHom_of_eq_singleton R hF hP, AddSubgroup.closure_le, Set.singleton_subset_iff]
    change (degreeClass hF ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)) :
      ZMod P.degree) = 0
    rw [degreeClass_divisorClass, degree_ofPoint, Int.cast_natCast, ZMod.natCast_self]
  let eQ := QuotientAddGroup.quotientKerEquivOfSurjective (classGroupHom R hF)
    (classGroupHom_surjective (R := R) hF)
  let ψ : Additive (ClassGroup R) →+ ZMod P.degree :=
    (QuotientAddGroup.lift _ φ hker_le).comp eQ.symm.toAddMonoidHom
  have hψ_apply : ∀ c, ψ (classGroupHom R hF c) = (degreeClass hF c : ZMod P.degree) := fun c ↦
    by
      have hq : eQ.symm (classGroupHom R hF c) = QuotientAddGroup.mk c :=
        eQ.injective (by rw [eQ.apply_symm_apply]; rfl)
      change QuotientAddGroup.lift _ φ hker_le (eQ.symm (classGroupHom R hF c)) = _
      rw [hq]; rfl
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨D₁, hD₁⟩ := hD₁
    refine ⟨classGroupHom R hF (z.val • (Place.orderSystem hF).divisorClass D₁), ?_⟩
    rw [hψ_apply, map_nsmul, degreeClass_divisorClass, hD₁, nsmul_eq_mul, mul_one,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have hψ_ker : ψ.ker = (degreeZeroToClassGroupHom R hF).range := by
    ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    obtain ⟨c, rfl⟩ := classGroupHom_surjective (R := R) hF x
    rw [hψ_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨⟨c₀, hc₀⟩, hEq⟩ ↦ ?_⟩
    · refine ⟨⟨c - m • (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P), ?_⟩,
        ?_⟩
      · rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, degreeClass_divisorClass, degree_ofPoint,
          hm, smul_eq_mul, mul_comm, sub_self]
      · simp only [degreeZeroToClassGroupHom_apply, map_sub, map_zsmul,
          classGroupHom_divisorClass_ofPoint_of_eq_singleton R hF hP, smul_zero, sub_zero]
    · rw [degreeZeroToClassGroupHom_apply] at hEq
      have hsub : c - c₀ ∈ (classGroupHom R hF).ker := by
        rw [AddMonoidHom.mem_ker, map_sub, ← hEq, sub_self]
      obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.mp
        ((ker_classGroupHom_of_eq_singleton R hF hP) ▸ hsub)
      refine ⟨n, ?_⟩
      have hdeg := congrArg (degreeClass hF) hn
      rw [map_zsmul, map_sub, AddMonoidHom.mem_ker.mp hc₀, sub_zero, degreeClass_divisorClass,
        degree_ofPoint, smul_eq_mul] at hdeg
      linarith
  have hinj : Function.Injective (degreeZeroToClassGroupHom R hF) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, hc⟩ h0
    obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.mp
      ((ker_classGroupHom_of_eq_singleton R hF hP) ▸
        (show c ∈ (classGroupHom R hF).ker from h0))
    have hdeg := congrArg (degreeClass hF) hn
    rw [map_zsmul, degreeClass_divisorClass, degree_ofPoint, smul_eq_mul,
      AddMonoidHom.mem_ker.mp hc] at hdeg
    have hn0 : n = 0 := (mul_eq_zero.mp hdeg).resolve_right (by omega)
    exact Subtype.ext (show c = 0 by rw [← hn, hn0, zero_zsmul])
  have hker_card : Nat.card ψ.ker = classNumber hF := by
    rw [hψ_ker, classNumber_def]
    exact (Nat.card_congr (AddEquiv.ofBijective _ ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      (degreeZeroToClassGroupHom R hF).rangeRestrict_surjective⟩).toEquiv).symm
  have hquot_card : Nat.card (Additive (ClassGroup R) ⧸ ψ.ker) = P.degree := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      Nat.card_zmod]
  rw [Nat.card_congr (Additive.ofMul (α := ClassGroup R)),
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker, hquot_card, hker_card]

/-- **Two rational infinite places kernel**: when `R` has exactly two infinite places `P₁, P₂`
of degree `1`, the kernel of `Cl⁰(F) → ClassGroup R` is generated by `[P₁] - [P₂]`. -/
theorem ker_degreeZeroToClassGroupHom_of_two_infinite_places (hF : IsFunctionField k F)
    {P₁ P₂ : Place k F}
    (hP : {Q : Place k F | ∃ r : R, algebraMap R F r ∉ Q.integers} = {P₁, P₂})
    (h1 : P₁.degree = 1) (h2 : P₂.degree = 1) :
    let δ : (degreeClass hF).ker :=
      ⟨(Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P₁) -
        (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P₂), by
        rw [AddMonoidHom.mem_ker, map_sub, degreeClass_divisorClass, degreeClass_divisorClass,
          degree_ofPoint, degree_ofPoint, h1, h2, sub_self]⟩
    (degreeZeroToClassGroupHom R hF).ker = AddSubgroup.closure {δ} := by
  intro δ
  have hP₁ : ∃ r : R, algebraMap R F r ∉ P₁.integers := by
    have : P₁ ∈ {P₁, P₂} := Set.mem_insert P₁ {P₂}; rwa [← hP] at this
  have hP₂ : ∃ r : R, algebraMap R F r ∉ P₂.integers := by
    have : P₂ ∈ {P₁, P₂} := Set.mem_insert_of_mem P₁ rfl; rwa [← hP] at this
  refine le_antisymm ?_ ?_
  · rintro ⟨c, hc⟩ h0
    have hmem : c ∈ AddSubgroup.closure
        {(Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P₁),
          (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P₂)} := by
      have hk := ker_classGroupHom R hF
      rw [hP, Set.image_pair, Set.image_pair] at hk
      exact hk ▸ (show c ∈ (classGroupHom R hF).ker from h0)
    obtain ⟨a, b, hab⟩ := AddSubgroup.mem_closure_pair.mp hmem
    have hdeg := congrArg (degreeClass hF) hab
    rw [map_add, map_zsmul, map_zsmul, degreeClass_divisorClass, degreeClass_divisorClass,
      degree_ofPoint, degree_ofPoint, h1, h2, Nat.cast_one, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, AddMonoidHom.mem_ker.mp hc] at hdeg
    refine AddSubgroup.mem_closure_singleton.mpr ⟨a, Subtype.ext ?_⟩
    change a • ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P₁) -
      (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P₂)) = c
    rw [zsmul_sub, sub_eq_add_neg, ← neg_zsmul, show -a = b by linarith, hab]
  · rw [AddSubgroup.closure_le, Set.singleton_subset_iff]
    change degreeZeroToClassGroupHom R hF δ = 0
    simp only [degreeZeroToClassGroupHom_apply, δ, map_sub,
      classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers hF hP₁,
      classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers hF hP₂, sub_self]

/-- **Real-type class-number identity**: with two rational infinite places `P₁, P₂`,
`classNumber hF = addOrderOf ([P₁] - [P₂]) * Nat.card (ClassGroup R)`. -/
theorem classNumber_eq_addOrderOf_mul_card_classGroup_of_two_infinite_places
    (hF : IsFunctionField k F) {P₁ P₂ : Place k F}
    (hP : {Q : Place k F | ∃ r : R, algebraMap R F r ∉ Q.integers} = {P₁, P₂})
    (h1 : P₁.degree = 1) (h2 : P₂.degree = 1) :
    let δ : (degreeClass hF).ker :=
      ⟨(Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P₁) -
        (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P₂), by
        rw [AddMonoidHom.mem_ker, map_sub, degreeClass_divisorClass, degreeClass_divisorClass,
          degree_ofPoint, degree_ofPoint, h1, h2, sub_self]⟩
    classNumber hF = addOrderOf δ * Nat.card (ClassGroup R) := by
  intro δ
  have hP₁ : ∃ r : R, algebraMap R F r ∉ P₁.integers := by
    have : P₁ ∈ {P₁, P₂} := Set.mem_insert P₁ {P₂}; rwa [← hP] at this
  have hsurj := classGroupHom_comp_subtype_surjective R hF hP₁ h1
  have hker := ker_degreeZeroToClassGroupHom_of_two_infinite_places hF hP h1 h2
  rw [classNumber_def, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (degreeZeroToClassGroupHom R hF).ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      (degreeZeroToClassGroupHom R hF) hsurj).toEquiv,
    ← Nat.card_congr (Additive.ofMul (α := ClassGroup R)), hker,
    ← AddSubgroup.zmultiples_eq_closure, Nat.card_zmultiples, mul_comm]

end ClassNumberBridge
section QuadraticClassNumbers
variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K]

private theorem card_classGroup_eq_degree_mul_classNumber_of_unique_infty_sq_eq
    [IsDedekindDomain
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)]
    [IsFractionRing
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) K]
    [Algebra.IsIntegral (RatFunc Fq) K] (hK : IsFunctionField Fq K)
    {P : Place Fq K} (hP_inf : P.restrict Fq (RatFunc Fq) = Place.infty Fq)
    (hP_uniq : ∀ Q : Place Fq K, Q.restrict Fq (RatFunc Fq) = Place.infty Fq → Q = P)
    (hD₁ : ∃ D₁ : Divisor Fq K, degree D₁ = 1) :
    Nat.card (ClassGroup
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) =
      P.degree * classNumber hK := by
  have _ : Finite (degreeClass hK).ker := finite_ker_degreeClass hK
  exact card_classGroup_eq_degree_mul_classNumber hK (by
    rw [Place.setOf_exists_notMem_integers_integralClosure_eq_restrict_infty]
    ext Q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨hP_uniq Q, fun h ↦ h ▸ hP_inf⟩) hD₁

/-- **Ramified quadratic class number**: when `D` has odd degree,
`#ClassGroup O_K = classNumber hK`. -/
theorem card_classGroup_eq_classNumber_of_ramified_sq_eq
    [IsDedekindDomain
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)]
    [IsFractionRing
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) K]
    (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    (hodd : Odd D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (hK : IsFunctionField Fq K) :
    Nat.card (ClassGroup
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) =
      classNumber hK := by
  have _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy).1
  have _ : Algebra.IsIntegral (RatFunc Fq) K := Algebra.IsIntegral.of_finite (RatFunc Fq) K
  obtain ⟨P, hP_inf, hP_deg, hP_uniq⟩ :=
    Place.existsUnique_restrict_eq_infty_of_ramified_sq_eq hodd hgen hy
  simpa [hP_deg] using card_classGroup_eq_degree_mul_classNumber_of_unique_infty_sq_eq hK hP_inf
    hP_uniq ⟨WeilDivisor.ofPoint P, by rw [degree_ofPoint, hP_deg, Nat.cast_one]⟩

/-- **Inert quadratic class number**: when `D` has even degree and
non-square leading coefficient, `#ClassGroup O_K = 2 * classNumber hK`. -/
theorem card_classGroup_eq_two_mul_classNumber_of_inert_sq_eq
    [IsDedekindDomain
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)]
    [IsFractionRing
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K) K]
    (h2 : (2 : Fq) ≠ 0) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    (heven : Even D.natDegree) (hnsq : ¬ IsSquare D.leadingCoeff) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    (hK : IsFunctionField Fq K) :
    Nat.card (ClassGroup
      (integralClosure (Algebra.adjoin Fq {algebraMap (RatFunc Fq) K RatFunc.X}) K)) =
      2 * classNumber hK := by
  have _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy).1
  have _ : Algebra.IsIntegral (RatFunc Fq) K := Algebra.IsIntegral.of_finite (RatFunc Fq) K
  obtain ⟨P, hP_inf, hP_deg, hP_uniq⟩ :=
    Place.existsUnique_restrict_eq_infty_of_inert_sq_eq h2 hD hdeg heven hnsq hgen hy
  simpa [hP_deg] using card_classGroup_eq_degree_mul_classNumber_of_unique_infty_sq_eq hK hP_inf
    hP_uniq (exists_divisor_degree_eq_one hK (isIntegrallyClosedIn_of_sq_eq h2 hD hdeg hgen hy))

end QuadraticClassNumbers
end Divisor

/-! ### 5. Concrete witnesses over `ZMod 3` (real, inert, and ramified) -/

section Witnesses

/-- For squarefree nonconstant `D ∈ Fq[X]`, `X ^ 2 - D` is irreducible over `Fq(X)`. -/
theorem irreducible_X_sq_sub_C_algebraMap_of_squarefree {Fq : Type*} [Field Fq] {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) :
    Irreducible (X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D) : (RatFunc Fq)[X]) := by
  refine irreducible_X_sq_sub_C_of_not_isSquare fun ⟨r, hr⟩ ↦ ?_
  have heq : D * r.denom ^ 2 = r.num ^ 2 :=
    FaithfulSMul.algebraMap_injective Fq[X] (RatFunc Fq) <| by
      simp only [map_mul, map_pow, ratFunc_num_eq_mul_denom r, hr]; ring
  have h1 : r.denom ^ 2 ∣ 1 :=
    (RatFunc.isCoprime_num_denom r).pow.symm.dvd_of_dvd_mul_left
      ⟨D, by rw [mul_one, mul_comm]; exact heq.symm⟩
  obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mpr ((dvd_pow_self r.denom two_ne_zero).trans h1)
  have hD_eq : D = r.num ^ 2 * (u⁻¹ : Fq[X]ˣ) ^ 2 := by
    rw [← heq, mul_assoc, ← hu, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  have hnum_unit : IsUnit r.num :=
    hD r.num ⟨(u⁻¹ : Fq[X]ˣ) ^ 2, by rw [← sq]; exact hD_eq⟩
  exact hdeg.ne' (Polynomial.natDegree_eq_zero_of_isUnit
    (hD_eq ▸ (hnum_unit.pow 2).mul ((u⁻¹).isUnit.pow 2)))

private theorem exists_quadratic_extension_of_squarefree {Fq : Type} [Field Fq] {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra Fq K) (_ : Algebra (RatFunc Fq) K)
      (_ : IsScalarTower Fq (RatFunc Fq) K) (y : K),
      (RatFunc Fq)⟮y⟯ = ⊤ ∧
        y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D) := by
  let f : (RatFunc Fq)[X] := X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D)
  have _ : Fact (Irreducible f) := ⟨irreducible_X_sq_sub_C_algebraMap_of_squarefree hD hdeg⟩
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, inferInstance,
    AdjoinRoot.root f, eq_top_iff.mpr fun z _ ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    exact IntermediateField.algebra_adjoin_le_adjoin (RatFunc Fq) {AdjoinRoot.root f}
      (Polynomial.aeval_mem_adjoin_singleton (RatFunc Fq) (AdjoinRoot.root f))
  · have hroot := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      sub_eq_zero] at hroot
    exact hroot

private theorem squarefree_X_sq_sub_one_zmod3 : Squarefree (X ^ 2 - 1 : (ZMod 3)[X]) := by
  rw [show (X ^ 2 - 1 : (ZMod 3)[X]) = (X - 1) * (X + 1) by ring]
  have hcop : IsCoprime (X - 1 : (ZMod 3)[X]) (X + 1) :=
    ⟨C (1 : ZMod 3), C (2 : ZMod 3), by
      calc C 1 * (X - 1) + C 2 * (X + 1) = C (1 + 2 : ZMod 3) * X + C (2 - 1 : ZMod 3) := by
            simp only [map_add, map_sub]; ring
        _ = 1 := by
            simp [show (1 + 2 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide]⟩
  exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime,
    (Polynomial.irreducible_X_sub_C (1 : ZMod 3)).squarefree,
    (show Irreducible (X + 1 : (ZMod 3)[X]) by
      simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : ZMod 3)).squarefree⟩

/-- Non-vacuity witness over `ZMod 3`: real quadratic (`D = X ^ 2 - 1`), inert quadratic
(`D = 2 * (X ^ 2 - 1)`), and ramified quadratic (`D = X`) extensions all exist and satisfy their
respective splitting-at-infinity theorems. -/
theorem exists_real_inert_ramified_witnesses_zmod3 :
    (∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 3) K) (_ : Algebra (RatFunc (ZMod 3)) K)
        (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) K)
        (_ : Algebra.IsIntegral (RatFunc (ZMod 3)) K),
        ∃ P₁ P₂ : Place (ZMod 3) K, P₁ ≠ P₂ ∧ P₁.degree = 1 ∧ P₂.degree = 1 ∧
          {P : Place (ZMod 3) K | P.restrict (ZMod 3) (RatFunc (ZMod 3)) = Place.infty (ZMod 3)} =
            {P₁, P₂}) ∧
    (∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 3) K) (_ : Algebra (RatFunc (ZMod 3)) K)
        (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) K)
        (_ : Algebra.IsIntegral (RatFunc (ZMod 3)) K),
        ∃ P : Place (ZMod 3) K, P.restrict (ZMod 3) (RatFunc (ZMod 3)) = Place.infty (ZMod 3) ∧
          P.degree = 2 ∧
          ∀ Q : Place (ZMod 3) K,
            Q.restrict (ZMod 3) (RatFunc (ZMod 3)) = Place.infty (ZMod 3) → Q = P) ∧
    (∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 3) K) (_ : Algebra (RatFunc (ZMod 3)) K)
        (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) K)
        (_ : Algebra.IsIntegral (RatFunc (ZMod 3)) K),
        ∃ P : Place (ZMod 3) K, P.restrict (ZMod 3) (RatFunc (ZMod 3)) = Place.infty (ZMod 3) ∧
          P.degree = 1 ∧
          ∀ Q : Place (ZMod 3) K,
            Q.restrict (ZMod 3) (RatFunc (ZMod 3)) = Place.infty (ZMod 3) → Q = P) := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hD_real := squarefree_X_sq_sub_one_zmod3
  have hdeg_real : (X ^ 2 - 1 : (ZMod 3)[X]).natDegree = 2 := by
    rw [← map_one C]; exact Polynomial.natDegree_X_pow_sub_C (1 : ZMod 3)
  have hlc_real : (X ^ 2 - 1 : (ZMod 3)[X]).leadingCoeff = 1 :=
    (Polynomial.monic_X_pow_sub_C (1 : ZMod 3) two_ne_zero).leadingCoeff
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K, _, _, _, _, y, hgen, hy⟩ :=
      exists_quadratic_extension_of_squarefree hD_real (by omega)
    have _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hD_real (by omega) hgen hy).1
    exact ⟨K, _, _, _, _, Algebra.IsIntegral.of_finite _ K,
      Place.exists_two_restrict_eq_infty_of_real_sq_eq h2 hD_real (by omega)
        (by rw [hdeg_real]; exact even_two) (by rw [hlc_real]; exact IsSquare.one) hgen hy⟩
  · set D_in : (ZMod 3)[X] := C (2 : ZMod 3) * (X ^ 2 - 1)
    have hD_in : Squarefree D_in := fun r hr ↦
      hD_real r ((Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2)).dvd_mul_left.mp hr)
    have hdeg_in : D_in.natDegree = 2 := by rw [Polynomial.natDegree_C_mul h2, hdeg_real]
    have hlc_in : D_in.leadingCoeff = 2 := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc_real, mul_one]
    obtain ⟨K, _, _, _, _, y, hgen, hy⟩ :=
      exists_quadratic_extension_of_squarefree hD_in (by omega)
    have _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hD_in (by omega) hgen hy).1
    exact ⟨K, _, _, _, _, Algebra.IsIntegral.of_finite _ K,
      Place.existsUnique_restrict_eq_infty_of_inert_sq_eq h2 hD_in (by omega)
        (by rw [hdeg_in]; exact even_two) (by rw [hlc_in]; decide) hgen hy⟩
  · have hD_ram : Squarefree (X : (ZMod 3)[X]) := Polynomial.irreducible_X.squarefree
    have hdeg_ram : (X : (ZMod 3)[X]).natDegree = 1 := Polynomial.natDegree_X
    obtain ⟨K, _, _, _, _, y, hgen, hy⟩ :=
      exists_quadratic_extension_of_squarefree hD_ram (by omega)
    have _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hD_ram (by omega) hgen hy).1
    exact ⟨K, _, _, _, _, Algebra.IsIntegral.of_finite _ K,
      Place.existsUnique_restrict_eq_infty_of_ramified_sq_eq (by rw [hdeg_ram]; exact odd_one)
        hgen hy⟩

end Witnesses
end TauCeti
