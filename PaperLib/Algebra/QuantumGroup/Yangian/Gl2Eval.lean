/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Gl2
public import PaperLib.Algebra.QuantumGroup.Yangian.Laurent
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Evaluation Representations and Tensor Products for $Y(\mathfrak{gl}_2)$

This file constructs evaluation representations of `YangianGl2` (including fundamental
2-dimensional modules and $\mathfrak{gl}_2$-Verma modules on `Polynomial ℂ`), proves the
multiplicative rule for primitive vectors in tensor products, deduces the existence of
finite-dimensional highest-weight $Y(\mathfrak{sl}_2)$-modules for every monic Drinfeld
polynomial, and proves unconditional nontriviality of the $Y(\mathfrak{sl}_2)$ Verma left ideal
for every weight sequence.

## Main declarations

* `Yangian.evalGl2`, `Yangian.evalFundGl2`, `Yangian.evalVermaGl2`,
  `Yangian.instNontrivialYangianGl2`: $\mathfrak{gl}_2$-evaluation homomorphisms, fundamental
  2-dimensional modules, and Verma evaluation modules.
* `Yangian.tensorRep`, `Yangian.IsGl2PrimVector`, `Yangian.gl2PrimWeight`,
  `Yangian.isGl2PrimVector_embedSl2`, `Yangian.isGl2PrimVector_tensorRep`,
  `Yangian.hasDrinfeldPoly_tensorRep`, `Yangian.isGl2PrimVector_evalFundGl2`,
  `Yangian.not_isGl2PrimVector_evalFundGl2_lower`,
  `Yangian.exists_finite_module_primitive_of_hasDrinfeldPoly`,
  `Yangian.isGl2PrimVector_evalVermaGl2`, `Yangian.one_notMem_sl2VermaIdeal`: tensor products of
  $Y(\mathfrak{gl}_2)$-representations, multiplicativity of Drinfeld polynomials on primitive
  vectors, sufficiency of Drinfeld polynomials for finite-dimensional
  $Y(\mathfrak{sl}_2)$-modules, and nontriviality of the $Y(\mathfrak{sl}_2)$ Verma ideal for
  arbitrary weights.

## References

* Mikhail Gradov, Aleksei Ilin, *Finite-dimensional irreducible representations of Yangians*,
  arXiv:2610.39589 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Yangian

open scoped TensorProduct

/-! ### Evaluation Representations of `YangianGl2` -/

section Evaluation

private lemma evalGl2_rtt {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (hE : ∀ i j k l, E i j * E k l - E k l * E i j =
      (if j = k then E i l else 0) - (if i = l then E k j else 0)) (a : ℂ) :
    ∀ i j k l r s,
      (coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) i j (r + 1) *
          coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) k l s -
        coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) k l s *
          coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) i j (r + 1)) -
      (coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) i j r *
          coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) k l (s + 1) -
        coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) k l (s + 1) *
          coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) i j r) =
      coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) k j s *
          coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) i l r -
        coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) k j r *
          coeffOfGen (fun p q t ↦ (-a ^ t) • E p q) i l s := fun i j k l r s ↦ by
  cases r with
  | zero =>
    cases s with
    | zero => simp only [coeffOfGen_zero, coeffOfGen_succ]; split_ifs <;> simp
    | succ s =>
      simp only [coeffOfGen_zero, coeffOfGen_succ, pow_zero, neg_smul, one_smul]
      have hL : -E i j * -(a ^ s • E k l) - -(a ^ s • E k l) * -E i j =
          (a ^ s) • (E i j * E k l - E k l * E i j) := by
        simp only [neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_neg, smul_sub]
      rw [hL, hE, show (if i = j then (1 : B) else 0) * -(a ^ (s + 1) • E k l) -
          -(a ^ (s + 1) • E k l) * (if i = j then (1 : B) else 0) = 0 by split_ifs <;> simp,
        sub_zero]
      by_cases hjk : j = k <;> by_cases hil : i = l <;>
        simp [hjk, hil, smul_sub, eq_comm (a := k) (b := j)]
      abel
  | succ r =>
    cases s with
    | zero =>
      simp only [coeffOfGen_zero, coeffOfGen_succ, pow_zero, neg_smul, one_smul]
      have hL : -(-(a ^ r • E i j) * -E k l - -E k l * -(a ^ r • E i j)) =
          -(a ^ r • (E i j * E k l - E k l * E i j)) := by
        simp only [neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_neg, smul_sub]
      rw [show -(a ^ (r + 1) • E i j) * (if k = l then (1 : B) else 0) -
          (if k = l then (1 : B) else 0) * -(a ^ (r + 1) • E i j) = 0 by split_ifs <;> simp,
        zero_sub, hL, hE]
      by_cases hjk : j = k <;> by_cases hil : i = l <;>
        simp [hjk, hil, smul_sub, eq_comm (a := k) (b := j)]
      abel
    | succ s =>
      have hsm : ∀ (c₁ c₂ : ℂ) (x y : B), (-c₁) • x * (-c₂) • y = (c₁ * c₂) • (x * y) :=
        fun c₁ c₂ x y ↦ by rw [smul_mul_smul_comm, neg_mul_neg]
      simp only [coeffOfGen_succ, hsm,
        show a ^ (r + 1) * a ^ s = a ^ r * a ^ (s + 1) by ring,
        show a ^ s * a ^ (r + 1) = a ^ (s + 1) * a ^ r by ring,
        show a ^ s * a ^ r = a ^ r * a ^ s by ring, sub_self]

/-- Evaluation homomorphism `YangianGl2 →ₐ[ℂ] B` induced by a $\mathfrak{gl}_2$-representation
`E : Fin 2 → Fin 2 → B` and spectral parameter `a : ℂ`, sending `tGen i j r ↦ (-a ^ r) • E i j`. -/
def evalGl2 {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (hE : ∀ i j k l, E i j * E k l - E k l * E i j =
      (if j = k then E i l else 0) - (if i = l then E k j else 0)) (a : ℂ) :
    YangianGl2 →ₐ[ℂ] B :=
  liftGl2 (fun i j r ↦ (-a ^ r) • E i j) (evalGl2_rtt E hE a)

@[simp] theorem evalGl2_tGen {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (hE) (a : ℂ) (i j : Fin 2) (r : ℕ) : evalGl2 E hE a (tGen i j r) = (-a ^ r) • E i j :=
  liftGl2_tGen ..

theorem evalGl2_tCoeff {B : Type*} [Ring B] [Algebra ℂ B] (E : Fin 2 → Fin 2 → B)
    (hE) (a : ℂ) (i j : Fin 2) (m : ℕ) :
    evalGl2 E hE a (tCoeff i j m) =
      match m with | 0 => (if i = j then 1 else 0) | r + 1 => (-a ^ r) • E i j := by
  cases m with
  | zero => simp only [tCoeff_zero]; split_ifs <;> simp
  | succ r => rw [tCoeff_succ]; exact evalGl2_tGen E hE a i j r

private lemma matUnit_gl2_rel (i j k l : Fin 2) :
    Matrix.toLin' (Matrix.single i j (1 : ℂ)) * Matrix.toLin' (Matrix.single k l (1 : ℂ)) -
      Matrix.toLin' (Matrix.single k l (1 : ℂ)) * Matrix.toLin' (Matrix.single i j (1 : ℂ)) =
    (if j = k then Matrix.toLin' (Matrix.single i l (1 : ℂ)) else 0) -
      (if i = l then Matrix.toLin' (Matrix.single k j (1 : ℂ)) else 0) := by
  ext m n
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    simp [Matrix.mulVec, dotProduct, Matrix.single, Function.swap]

/-- Fundamental 2-dimensional evaluation representation `ℂ²(a)` of `YangianGl2`, normalized so
that its highest-weight vector has $Y(\mathfrak{sl}_2)$ Drinfeld polynomial `X - C a`. -/
noncomputable def evalFundGl2 (a : ℂ) : YangianGl2 →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  evalGl2 (fun i j ↦ Matrix.toLin' (Matrix.single i j (1 : ℂ))) matUnit_gl2_rel (a - 1)

/-- `YangianGl2` is nontrivial, witnessed by the fundamental evaluation representation. -/
instance instNontrivialYangianGl2 : Nontrivial YangianGl2 :=
  ⟨⟨1, 0, fun h ↦ by simpa using congrArg (fun x ↦ evalFundGl2 0 x (Pi.single 0 1) 0) h⟩⟩

private noncomputable def vermaE (b : ℂ) (i j : Fin 2) : Module.End ℂ (Polynomial ℂ) :=
  let D : Module.End ℂ (Polynomial ℂ) :=
    (LinearMap.mulLeft ℂ Polynomial.X).comp Polynomial.derivative
  match i, j with
  | 0, 0 => -D
  | 0, 1 => Polynomial.derivative
  | 1, 0 => (LinearMap.mulLeft ℂ Polynomial.X).comp (b • LinearMap.id - D)
  | 1, 1 => D - b • LinearMap.id

private lemma vermaE_X_pow (b : ℂ) (i j : Fin 2) (n : ℕ) :
    vermaE b i j (Polynomial.X ^ n) =
      match i, j with
      | 0, 0 => -(n : ℂ) • Polynomial.X ^ n
      | 0, 1 => (n : ℂ) • Polynomial.X ^ (n - 1)
      | 1, 0 => (b - (n : ℂ)) • Polynomial.X ^ (n + 1)
      | 1, 1 => ((n : ℂ) - b) • Polynomial.X ^ n := by
  have hderiv : Polynomial.derivative (Polynomial.X ^ n : Polynomial ℂ) =
      (n : ℂ) • Polynomial.X ^ (n - 1) := by
    rw [Polynomial.derivative_X_pow, Polynomial.C_mul']
  have hD : Polynomial.X * Polynomial.derivative (Polynomial.X ^ n : Polynomial ℂ) =
      (n : ℂ) • Polynomial.X ^ n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [hderiv, mul_smul_comm, Nat.add_sub_cancel, ← pow_succ']
  fin_cases i <;> fin_cases j <;> simp only [vermaE, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.mulLeft_apply]
  · rw [hD, neg_smul]
  · exact hderiv
  · rw [hD, mul_sub, mul_smul_comm, mul_smul_comm, ← pow_succ', sub_smul]
  · rw [hD, sub_smul]

private lemma vermaE_gl2_rel (b : ℂ) (i j k l : Fin 2) :
    vermaE b i j * vermaE b k l - vermaE b k l * vermaE b i j =
      (if j = k then vermaE b i l else 0) - (if i = l then vermaE b k j else 0) := by
  apply Polynomial.lhom_ext'; intro n
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Polynomial.monomial_one_right_eq_X_pow]
  change (vermaE b i j) ((vermaE b k l) (Polynomial.X ^ n)) -
    (vermaE b k l) ((vermaE b i j) (Polynomial.X ^ n)) =
    ((if j = k then vermaE b i l else 0) - (if i = l then vermaE b k j else 0)) (Polynomial.X ^ n)
  rw [← sub_eq_zero]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.mk.injEq, zero_ne_one, one_ne_zero, ↓reduceIte, LinearMap.sub_apply,
      LinearMap.zero_apply, vermaE_X_pow, map_smul, smul_smul]
  all_goals cases n
  all_goals simp only [Nat.cast_zero, zero_sub, zero_add, Nat.sub_self, Nat.zero_sub,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, neg_zero, zero_mul, mul_zero, zero_smul,
    sub_zero, ← neg_smul, sub_neg_eq_add, ← sub_smul]
  all_goals exact smul_eq_zero.mpr (Or.inl (by ring))

/-- Infinite-dimensional $\mathfrak{gl}_2$-Verma evaluation representation on `Polynomial ℂ`
whose highest-weight vector `1` has $t_{00}(u) \mapsto 1$ and $t_{11}(u) \mapsto 1 + b u^{-1}$. -/
noncomputable def evalVermaGl2 (b : ℂ) : YangianGl2 →ₐ[ℂ] Module.End ℂ (Polynomial ℂ) :=
  evalGl2 (vermaE b) (vermaE_gl2_rel b) 0

end Evaluation

/-! ### Tensor Products, Primitive Vectors, and $Y(\mathfrak{sl}_2)$ Applications -/

section TensorModules

private noncomputable def rTensorEndHom (M₁ M₂ : Type*) [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] : Module.End ℂ M₁ →ₐ[ℂ] Module.End ℂ (M₁ ⊗[ℂ] M₂) where
  toFun f := LinearMap.rTensor M₂ f
  map_one' := by ext v w; rfl
  map_mul' f g := by ext v w; rfl
  map_zero' := by ext v w; simp
  map_add' f g := by ext v w; simp
  commutes' c := by ext v w; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']

private noncomputable def lTensorEndHom (M₁ M₂ : Type*) [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] : Module.End ℂ M₂ →ₐ[ℂ] Module.End ℂ (M₁ ⊗[ℂ] M₂) where
  toFun g := LinearMap.lTensor M₁ g
  map_one' := by ext v w; rfl
  map_mul' f g := by ext v w; rfl
  map_zero' := by ext v w; simp
  map_add' f g := by ext v w; simp
  commutes' c := by ext v w; simp [Algebra.algebraMap_eq_smul_one]

/-- Tensor product of two `YangianGl2`-representations via `comulGl2`. -/
noncomputable def tensorRep {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂]
    (ρ₁ : YangianGl2 →ₐ[ℂ] Module.End ℂ M₁) (ρ₂ : YangianGl2 →ₐ[ℂ] Module.End ℂ M₂) :
    YangianGl2 →ₐ[ℂ] Module.End ℂ (M₁ ⊗[ℂ] M₂) :=
  (Algebra.TensorProduct.lift ((rTensorEndHom M₁ M₂).comp ρ₁) ((lTensorEndHom M₁ M₂).comp ρ₂)
    fun _ _ ↦ by ext v w; rfl).comp comulGl2

theorem tensorRep_tCoeff_tmul {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂]
    (ρ₁ : YangianGl2 →ₐ[ℂ] Module.End ℂ M₁) (ρ₂ : YangianGl2 →ₐ[ℂ] Module.End ℂ M₂)
    (i j : Fin 2) (m : ℕ) (v : M₁) (w : M₂) :
    tensorRep ρ₁ ρ₂ (tCoeff i j m) (v ⊗ₜ[ℂ] w) =
      ∑ k : Fin 2, ∑ s ∈ Finset.range (m + 1),
        (ρ₁ (tCoeff i k s) v) ⊗ₜ[ℂ] (ρ₂ (tCoeff k j (m - s)) w) := by
  rw [tensorRep, AlgHom.comp_apply, comulGl2_tCoeff, map_sum]
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum]; rfl

/-- Predicate asserting that `v` is a primitive (highest-weight) vector of a `YangianGl2`-module
`ρ` with diagonal weight series `α` for `t₀₀(u)` and `β` for `t₁₁(u)`. -/
def IsGl2PrimVector {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : YangianGl2 →ₐ[ℂ] Module.End ℂ M) (α β : ℕ → ℂ) (v : M) : Prop :=
  v ≠ 0 ∧ α 0 = 1 ∧ β 0 = 1 ∧ (∀ r, ρ (tGen 0 1 r) v = 0) ∧
    (∀ m, ρ (tCoeff 0 0 m) v = α m • v) ∧ (∀ m, ρ (tCoeff 1 1 m) v = β m • v)

theorem isGl2PrimVector_def {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : YangianGl2 →ₐ[ℂ] Module.End ℂ M) (α β : ℕ → ℂ) (v : M) :
    IsGl2PrimVector ρ α β v ↔ v ≠ 0 ∧ α 0 = 1 ∧ β 0 = 1 ∧ (∀ r, ρ (tGen 0 1 r) v = 0) ∧
      (∀ m, ρ (tCoeff 0 0 m) v = α m • v) ∧ (∀ m, ρ (tCoeff 1 1 m) v = β m • v) := Iff.rfl

/-- The induced $Y(\mathfrak{sl}_2)$ highest-weight sequence extracted from the ratio
`α(T)⁻¹ * β(T)` of `YangianGl2` diagonal eigenvalues. -/
noncomputable def gl2PrimWeight (α β : ℕ → ℂ) (r : ℕ) : ℂ :=
  ((PowerSeries.mk α)⁻¹ * PowerSeries.mk β).coeff (r + 1)

theorem gl2PrimWeight_def (α β : ℕ → ℂ) (r : ℕ) :
    gl2PrimWeight α β r = ((PowerSeries.mk α)⁻¹ * PowerSeries.mk β).coeff (r + 1) := by
  rfl

private lemma cauchyMul_mk (f g : ℕ → ℂ) :
    PowerSeries.mk (fun m ↦ ∑ s ∈ Finset.range (m + 1), f s * g (m - s)) =
      PowerSeries.mk f * PowerSeries.mk g := by
  ext m; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (PowerSeries.mk f).coeff a * (PowerSeries.mk g).coeff b)]
  simp only [PowerSeries.coeff_mk]

private lemma powerSeries_mk_delta :
    PowerSeries.mk (fun m ↦ if m = 0 then (1 : ℂ) else 0) = 1 := by
  ext m; simp [PowerSeries.coeff_one]

private lemma inv_mk_coeff_zero {α : ℕ → ℂ} (hα0 : α 0 = 1) :
    ((PowerSeries.mk α)⁻¹).coeff 0 = 1 := by
  simp [hα0]

private lemma inv_mk_coeff_succ {α : ℕ → ℂ} (hα0 : α 0 = 1) (k : ℕ) :
    ((PowerSeries.mk α)⁻¹).coeff (k + 1) =
      -∑ r ∈ Finset.range (k + 1), ((PowerSeries.mk α)⁻¹).coeff r * α (k + 1 - r) := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.mk α) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hα0]; exact one_ne_zero
  have hk := congrArg (PowerSeries.coeff (k + 1))
    (PowerSeries.inv_mul_cancel (PowerSeries.mk α) hconst)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ((PowerSeries.mk α)⁻¹).coeff i * (PowerSeries.mk α).coeff j),
    Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_mk, hα0, mul_one,
    PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at hk
  simp only [PowerSeries.coeff_mk] at hk
  exact eq_neg_of_add_eq_zero_right hk

/-- Restriction of a `YangianGl2` primitive vector along `embedSl2ToGl2` gives a `YangianSl2`
primitive vector of weight `gl2PrimWeight α β`, whose `weightSeries` equals `α(T)⁻¹ * β(T)`. -/
theorem isGl2PrimVector_embedSl2 {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : YangianGl2 →ₐ[ℂ] Module.End ℂ M} {α β : ℕ → ℂ} {v : M}
    (hv : IsGl2PrimVector ρ α β v) :
    (∀ r, ρ (embedSl2ToGl2 (sl2E r)) v = 0) ∧
    (∀ r, ρ (embedSl2ToGl2 (sl2H r)) v = gl2PrimWeight α β r • v) ∧
    weightSeries (gl2PrimWeight α β) =
      HahnSeries.ofPowerSeries ℤ ℂ ((PowerSeries.mk α)⁻¹ * PowerSeries.mk β) := by
  rcases hv with ⟨_, hα0, hβ0, h01, h00, h11⟩
  have hd1 : ∀ m, ρ (d1Inv m) v = ((PowerSeries.mk α)⁻¹).coeff m • v := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      cases m with
      | zero =>
        rw [d1Inv_zero, map_one, one_apply_eq_self, inv_mk_coeff_zero hα0, one_smul]
      | succ k =>
        rw [d1Inv_succ, map_neg, map_sum, LinearMap.neg_apply, LinearMap.coe_sum, Finset.sum_apply]
        have hterm : ∀ r ∈ Finset.range (k + 1),
            ρ (d1Inv r * tCoeff 0 0 (k + 1 - r)) v =
              (((PowerSeries.mk α)⁻¹).coeff r * α (k + 1 - r)) • v := fun r hr ↦ by
          rw [map_mul, mul_apply_eq_comp, h00, map_smul, ih r (Finset.mem_range.mp hr),
            smul_smul, mul_comm]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← neg_smul, inv_mk_coeff_succ hα0 k]
  have hE : ∀ r, ρ (gaussE r) v = 0 := fun r ↦ by
    rw [gaussE_eq_sum, map_neg, map_sum, LinearMap.neg_apply, LinearMap.coe_sum, Finset.sum_apply,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [map_mul, mul_apply_eq_comp]
    rcases Nat.eq_zero_or_pos (r + 1 - s) with h0 | hpos
    · rw [h0, tCoeff_zero]; simp
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      rw [ht, tCoeff_succ, h01 t, map_zero]
  have hD2 : ∀ m, ρ (gaussD2 m) v = β m • v := fun m ↦ by
    rw [gaussD2_eq_sum, map_add, map_sum, LinearMap.add_apply, LinearMap.coe_sum, Finset.sum_apply,
      h11, Finset.sum_eq_zero fun a _ ↦ by rw [map_mul, mul_apply_eq_comp, hE, map_zero],
      add_zero]
  refine ⟨fun r ↦ by rw [embedSl2ToGl2_sl2E, hE], fun r ↦ ?_, ?_⟩
  · rw [embedSl2ToGl2_sl2H, gaussH_eq_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply,
      gl2PrimWeight_def, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ ((PowerSeries.mk α)⁻¹).coeff a * (PowerSeries.mk β).coeff b), Finset.sum_smul]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [map_mul, mul_apply_eq_comp, hD2, map_smul, hd1, smul_smul, mul_comm,
        PowerSeries.coeff_mk]
  · rw [weightSeries_def]; congr 1; ext k
    cases k with
    | zero =>
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, inv_mk_coeff_zero hα0, PowerSeries.coeff_mk, hβ0, one_mul]
    | succ r => exact (PowerSeries.coeff_mk (r + 1) _).trans (gl2PrimWeight_def α β r)

private lemma exists_linear_ne_zero {N : Type*} [AddCommGroup N] [Module ℂ N] {u : N} (hu : u ≠ 0) :
    ∃ f : N →ₗ[ℂ] ℂ, f u ≠ 0 := by
  let b := Module.Basis.ofVectorSpace ℂ N
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (fun h ↦ hu (b.repr.injective (h.trans (map_zero _).symm)))
  exact ⟨b.coord i, hi⟩

private lemma tmul_ne_zero_of_ne_zero {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] {v : M₁} {w : M₂} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[ℂ] w ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linear_ne_zero hv
  obtain ⟨g, hg⟩ := exists_linear_ne_zero hw
  intro h0
  have h1 := congrArg (TensorProduct.lift ((LinearMap.lsmul ℂ ℂ).comp f |>.flip.comp g |>.flip)) h0
  simp only [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.comp_apply,
    LinearMap.lsmul_apply, smul_eq_mul, map_zero] at h1
  exact mul_ne_zero hf hg h1

private lemma tCoeff_01_zero {N : Type*} [AddCommGroup N] [Module ℂ N]
    (ρ : YangianGl2 →ₐ[ℂ] Module.End ℂ N) {u : N} (hu : ∀ r, ρ (tGen 0 1 r) u = 0) (m : ℕ) :
    ρ (tCoeff 0 1 m) u = 0 := by
  cases m with | zero => simp [tCoeff_zero] | succ r => rw [tCoeff_succ]; exact hu r

/-- Tensor product of `YangianGl2` primitive vectors is primitive, and its $Y(\mathfrak{sl}_2)$
highest-weight sequence multiplies via `weightMul`. -/
theorem isGl2PrimVector_tensorRep {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂]
    {ρ₁ : YangianGl2 →ₐ[ℂ] Module.End ℂ M₁} {ρ₂ : YangianGl2 →ₐ[ℂ] Module.End ℂ M₂}
    {α₁ β₁ α₂ β₂ : ℕ → ℂ} {v : M₁} {w : M₂}
    (hv : IsGl2PrimVector ρ₁ α₁ β₁ v) (hw : IsGl2PrimVector ρ₂ α₂ β₂ w) :
    IsGl2PrimVector (tensorRep ρ₁ ρ₂)
      (fun m ↦ ∑ s ∈ Finset.range (m + 1), α₁ s * α₂ (m - s))
      (fun m ↦ ∑ s ∈ Finset.range (m + 1), β₁ s * β₂ (m - s)) (v ⊗ₜ[ℂ] w) ∧
    gl2PrimWeight (fun m ↦ ∑ s ∈ Finset.range (m + 1), α₁ s * α₂ (m - s))
      (fun m ↦ ∑ s ∈ Finset.range (m + 1), β₁ s * β₂ (m - s)) =
      weightMul (gl2PrimWeight α₁ β₁) (gl2PrimWeight α₂ β₂) := by
  rcases hv with ⟨hv0, hα1, hβ1, h01₁, h00₁, h11₁⟩
  rcases hw with ⟨hw0, hα2, hβ2, h01₂, h00₂, h11₂⟩
  have hprim : IsGl2PrimVector (tensorRep ρ₁ ρ₂)
      (fun m ↦ ∑ s ∈ Finset.range (m + 1), α₁ s * α₂ (m - s))
      (fun m ↦ ∑ s ∈ Finset.range (m + 1), β₁ s * β₂ (m - s)) (v ⊗ₜ[ℂ] w) := by
    refine ⟨tmul_ne_zero_of_ne_zero hv0 hw0, by simp [hα1, hα2], by simp [hβ1, hβ2], ?_, ?_, ?_⟩
    · intro r; rw [← tCoeff_succ, tensorRep_tCoeff_tmul, Fin.sum_univ_two]
      simp [tCoeff_01_zero ρ₁ h01₁, tCoeff_01_zero ρ₂ h01₂]
    · intro m; rw [tensorRep_tCoeff_tmul, Fin.sum_univ_two]
      simp only [tCoeff_01_zero ρ₁ h01₁, TensorProduct.zero_tmul, Finset.sum_const_zero, add_zero,
        h00₁, h00₂, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]
    · intro m; rw [tensorRep_tCoeff_tmul, Fin.sum_univ_two]
      simp only [tCoeff_01_zero ρ₂ h01₂, TensorProduct.tmul_zero, Finset.sum_const_zero, zero_add,
        h11₁, h11₂, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]
  refine ⟨hprim, ?_⟩
  have hS := (isGl2PrimVector_embedSl2 hprim).2.2
  have hS1 := (isGl2PrimVector_embedSl2 ⟨hv0, hα1, hβ1, h01₁, h00₁, h11₁⟩).2.2
  have hS2 := (isGl2PrimVector_embedSl2 ⟨hw0, hα2, hβ2, h01₂, h00₂, h11₂⟩).2.2
  have hprod :
      ((PowerSeries.mk α₁ * PowerSeries.mk α₂)⁻¹) * (PowerSeries.mk β₁ * PowerSeries.mk β₂) =
      ((PowerSeries.mk α₁)⁻¹ * PowerSeries.mk β₁) *
        ((PowerSeries.mk α₂)⁻¹ * PowerSeries.mk β₂) := by
    have hinv : (PowerSeries.mk α₁ * PowerSeries.mk α₂)⁻¹ =
        (PowerSeries.mk α₁)⁻¹ * (PowerSeries.mk α₂)⁻¹ := by
      have ha1 : PowerSeries.constantCoeff (PowerSeries.mk α₁) ≠ 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hα1]
        exact one_ne_zero
      have ha2 : PowerSeries.constantCoeff (PowerSeries.mk α₂) ≠ 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hα2]
        exact one_ne_zero
      have ha12 : PowerSeries.constantCoeff (PowerSeries.mk α₁ * PowerSeries.mk α₂) ≠ 0 := by
        rw [map_mul]; exact mul_ne_zero ha1 ha2
      symm; rw [PowerSeries.eq_inv_iff_mul_eq_one ha12]
      calc ((PowerSeries.mk α₁)⁻¹ * (PowerSeries.mk α₂)⁻¹) *
            (PowerSeries.mk α₁ * PowerSeries.mk α₂)
          = ((PowerSeries.mk α₁)⁻¹ * PowerSeries.mk α₁) *
              ((PowerSeries.mk α₂)⁻¹ * PowerSeries.mk α₂) := by ring
        _ = 1 := by
          rw [PowerSeries.inv_mul_cancel _ ha1, PowerSeries.inv_mul_cancel _ ha2, one_mul]
    rw [hinv]; ring
  have hW : weightSeries (gl2PrimWeight (fun m ↦ ∑ s ∈ Finset.range (m + 1), α₁ s * α₂ (m - s))
      (fun m ↦ ∑ s ∈ Finset.range (m + 1), β₁ s * β₂ (m - s))) =
      weightSeries (weightMul (gl2PrimWeight α₁ β₁) (gl2PrimWeight α₂ β₂)) := by
    rw [hS, cauchyMul_mk, cauchyMul_mk, hprod, map_mul, ← hS1, ← hS2, weightSeries_weightMul]
  funext r
  simpa only [weightSeries_coeff_succ] using
    congrArg (fun F : LaurentSeries ℂ ↦ F.coeff ((r + 1 : ℕ) : ℤ)) hW

/-- Drinfeld polynomials multiply on tensor products of `YangianGl2` primitive vectors. -/
theorem hasDrinfeldPoly_tensorRep {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂]
    {ρ₁ : YangianGl2 →ₐ[ℂ] Module.End ℂ M₁} {ρ₂ : YangianGl2 →ₐ[ℂ] Module.End ℂ M₂}
    {α₁ β₁ α₂ β₂ : ℕ → ℂ} {v : M₁} {w : M₂} {P₁ P₂ : Polynomial ℂ}
    (hv : IsGl2PrimVector ρ₁ α₁ β₁ v) (hw : IsGl2PrimVector ρ₂ α₂ β₂ w)
    (hP₁ : HasDrinfeldPoly 1 (gl2PrimWeight α₁ β₁) P₁)
    (hP₂ : HasDrinfeldPoly 1 (gl2PrimWeight α₂ β₂) P₂) :
    HasDrinfeldPoly 1
      (gl2PrimWeight (fun m ↦ ∑ s ∈ Finset.range (m + 1), α₁ s * α₂ (m - s))
        (fun m ↦ ∑ s ∈ Finset.range (m + 1), β₁ s * β₂ (m - s)))
      (P₁ * P₂) := by
  rw [(isGl2PrimVector_tensorRep hv hw).2]; exact hasDrinfeldPoly_mul hP₁ hP₂

/-- The basis vector `Pi.single 0 1` in `evalFundGl2 a` is primitive with weight `r ↦ a ^ r`
and Drinfeld polynomial `X - C a`. -/
theorem isGl2PrimVector_evalFundGl2 (a : ℂ) :
    let α : ℕ → ℂ := fun m ↦ match m with | 0 => 1 | r + 1 => -(a - 1) ^ r
    let β : ℕ → ℂ := fun m ↦ if m = 0 then 1 else 0
    IsGl2PrimVector (evalFundGl2 a) α β (Pi.single 0 1) ∧
    gl2PrimWeight α β = (fun r ↦ a ^ r) ∧
    HasDrinfeldPoly 1 (gl2PrimWeight α β) (Polynomial.X - Polynomial.C a) := by
  intro α β
  have hE : ∀ i j : Fin 2, (Matrix.single i j (1 : ℂ)).col 0 =
      if j = 0 then Pi.single i 1 else 0 := fun i j ↦ by
    ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Matrix.single]
  have hprim : IsGl2PrimVector (evalFundGl2 a) α β (Pi.single 0 1) := by
    refine ⟨by intro h; simpa using congrFun h 0, rfl, rfl, fun r ↦ by simp [evalFundGl2, hE],
      fun m ↦ by cases m <;> simp [evalFundGl2, hE, α],
      fun m ↦ by cases m <;> simp [evalFundGl2, hE, β]⟩
  have hmul : PowerSeries.mk α * PowerSeries.mk (fun m ↦ match m with | 0 => 1 | r + 1 => a ^ r) =
      1 := by
    ext n; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (PowerSeries.mk α).coeff i *
        (PowerSeries.mk (fun m ↦ match m with | 0 => 1 | r + 1 => a ^ r)).coeff j),
      PowerSeries.coeff_one]
    cases n with
    | zero => simp [α]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), Finset.sum_range_succ', Nat.sub_zero]
      simp only [PowerSeries.coeff_mk, α, one_mul, Finset.sum_range_succ, Nat.sub_self, mul_one,
        neg_mul]
      have hgeom : ∑ x ∈ Finset.range m, -((a - 1) ^ x * a ^ (m - 1 - x)) =
          (a - 1) ^ m - a ^ m := by
        rw [Finset.sum_neg_distrib, neg_eq_iff_eq_neg, neg_sub]
        have hg := geom_sum₂_mul a (a - 1) m
        rw [show a - (a - 1) = 1 by ring, mul_one] at hg
        rw [← hg, ← Finset.sum_range_reflect (fun x ↦ a ^ x * (a - 1) ^ (m - 1 - x)) m]
        exact Finset.sum_congr rfl fun x hx ↦ by
          have := Finset.mem_range.mp hx
          rw [show m - 1 - (m - 1 - x) = x by omega, mul_comm]
      have hidx : ∑ x ∈ Finset.range m, -((a - 1) ^ x *
          match m + 1 - (x + 1) with | 0 => (1 : ℂ) | r + 1 => a ^ r) =
          ∑ x ∈ Finset.range m, -((a - 1) ^ x * a ^ (m - 1 - x)) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have := Finset.mem_range.mp hx; rw [show m + 1 - (x + 1) = (m - 1 - x) + 1 by omega]
      rw [hidx, hgeom]; ring
  have hwt : gl2PrimWeight α β = fun r ↦ a ^ r := by
    have hα0 : PowerSeries.constantCoeff (PowerSeries.mk α) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; exact one_ne_zero
    have hinv : (PowerSeries.mk α)⁻¹ =
        PowerSeries.mk (fun m ↦ match m with | 0 => 1 | r + 1 => a ^ r) := by
      symm; rw [PowerSeries.eq_inv_iff_mul_eq_one hα0, mul_comm]; exact hmul
    funext r; rw [gl2PrimWeight_def, hinv, powerSeries_mk_delta, mul_one, PowerSeries.coeff_mk]
  exact ⟨hprim, hwt, hwt ▸ hasDrinfeldPoly_linear a⟩

/-- The lower basis vector `Pi.single 1 1` is not a primitive vector in `evalFundGl2 1`. -/
theorem not_isGl2PrimVector_evalFundGl2_lower (α β : ℕ → ℂ) :
    ¬ IsGl2PrimVector (evalFundGl2 1) α β (Pi.single 1 1) := by
  rintro ⟨_, _, _, h01, _, _⟩
  have h := congrFun (h01 0) 0
  simp [evalFundGl2, Matrix.single] at h

private def trivialGl2Rep : YangianGl2 →ₐ[ℂ] Module.End ℂ ℂ :=
  evalGl2 (fun _ _ ↦ (0 : Module.End ℂ ℂ)) (by intro i j k l; simp) 0

private lemma trivialGl2_prim :
    IsGl2PrimVector trivialGl2Rep
      (fun m ↦ if m = 0 then 1 else 0) (fun m ↦ if m = 0 then 1 else 0) (1 : ℂ) :=
  ⟨one_ne_zero, rfl, rfl, fun _ ↦ by simp [trivialGl2Rep],
    fun m ↦ by cases m <;> simp [trivialGl2Rep], fun m ↦ by cases m <;> simp [trivialGl2Rep]⟩

private lemma finite_fin2_complex : Module.Finite ℂ (Fin 2 → ℂ) :=
  ⟨⟨{Pi.single 0 1, Pi.single 1 1}, eq_top_iff.mpr fun x _ ↦ by
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩⟩

private lemma tensor_fund_step {M₁ : Type} [AddCommGroup M₁] [Module ℂ M₁] [Module.Finite ℂ M₁]
    {ρ₁ : YangianGl2 →ₐ[ℂ] Module.End ℂ M₁} {α₁ β₁ : ℕ → ℂ} {v₁ : M₁} {R : Polynomial ℂ} (a : ℂ)
    (hv₁ : IsGl2PrimVector ρ₁ α₁ β₁ v₁) (hR₁ : HasDrinfeldPoly 1 (gl2PrimWeight α₁ β₁) R) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : Module.Finite ℂ M)
      (ρ : YangianGl2 →ₐ[ℂ] Module.End ℂ M) (α β : ℕ → ℂ) (v : M),
      IsGl2PrimVector ρ α β v ∧
      HasDrinfeldPoly 1 (gl2PrimWeight α β) ((Polynomial.X - Polynomial.C a) * R) := by
  let α₂ : ℕ → ℂ := fun m ↦ match m with | 0 => 1 | r + 1 => -(a - 1) ^ r
  let β₂ : ℕ → ℂ := fun m ↦ if m = 0 then 1 else 0
  obtain ⟨hv₂, _, hlin⟩ := isGl2PrimVector_evalFundGl2 a
  have hfin : Module.Finite ℂ (M₁ ⊗[ℂ] (Fin 2 → ℂ)) :=
    @Module.Finite.tensorProduct ℂ M₁ (Fin 2 → ℂ) _ _ _ _ _ ‹_› finite_fin2_complex
  refine ⟨M₁ ⊗[ℂ] (Fin 2 → ℂ), inferInstance, inferInstance, hfin,
    tensorRep ρ₁ (evalFundGl2 a),
    fun m ↦ ∑ s ∈ Finset.range (m + 1), α₁ s * α₂ (m - s),
    fun m ↦ ∑ s ∈ Finset.range (m + 1), β₁ s * β₂ (m - s),
    v₁ ⊗ₜ[ℂ] Pi.single 0 1,
    (isGl2PrimVector_tensorRep hv₁ hv₂).1, ?_⟩
  rw [mul_comm]; exact hasDrinfeldPoly_tensorRep hv₁ hv₂ hR₁ hlin

/-- Sufficiency of monic Drinfeld polynomials: if `HasDrinfeldPoly 1 μ P`, then there exists a
finite-dimensional `ℂ`-vector space equipped with a `YangianSl2`-module structure containing a
nonzero primitive vector of weight `μ`. -/
theorem exists_finite_module_primitive_of_hasDrinfeldPoly {μ : ℕ → ℂ} {P : Polynomial ℂ}
    (hP : HasDrinfeldPoly 1 μ P) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : Module.Finite ℂ M)
      (ρ : YangianSl2 →ₐ[ℂ] Module.End ℂ M) (v : M),
      v ≠ 0 ∧ (∀ r, ρ (sl2E r) v = 0) ∧ (∀ r, ρ (sl2H r) v = μ r • v) := by
  have hgl2 : ∀ n (Q : Polynomial ℂ), Q.natDegree = n → Q.Monic →
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (_ : Module.Finite ℂ M)
        (ρ : YangianGl2 →ₐ[ℂ] Module.End ℂ M) (α β : ℕ → ℂ) (v : M),
        IsGl2PrimVector ρ α β v ∧ HasDrinfeldPoly 1 (gl2PrimWeight α β) Q := by
    intro n; induction n with
    | zero =>
      intro Q hdeg hmon
      refine ⟨ℂ, inferInstance, inferInstance, inferInstance, trivialGl2Rep,
        fun m ↦ if m = 0 then 1 else 0, fun m ↦ if m = 0 then 1 else 0, 1, trivialGl2_prim, ?_⟩
      have hwt : gl2PrimWeight (fun m ↦ if m = 0 then 1 else 0)
          (fun m ↦ if m = 0 then 1 else 0) = fun _ ↦ 0 := by
        funext r; rw [gl2PrimWeight_def, powerSeries_mk_delta, inv_one, one_mul,
          PowerSeries.coeff_one]; simp
      rw [Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg, hwt]; exact hasDrinfeldPoly_one 1
    | succ d ih =>
      intro Q hdeg hmon
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Q (by
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast Nat.succ_ne_zero d)
      obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr ha
      have hRmon : R.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hQR
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_sub_C a).leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hRdeg : R.natDegree = d := by
        have hd := congrArg Polynomial.natDegree hQR
        rw [hdeg, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hRmon.ne_zero,
          Polynomial.natDegree_X_sub_C] at hd; omega
      obtain ⟨M₁, _, _, _, ρ₁, α₁, β₁, v₁, hv₁, hR₁⟩ := ih R hRdeg hRmon
      rw [hQR]; exact tensor_fund_step a hv₁ hR₁
  obtain ⟨M, _, _, hfin, ρ, α, β, v, hv, hP'⟩ := hgl2 P.natDegree P rfl hP.1
  have hμ : gl2PrimWeight α β = μ := by
    have hW : weightSeries (gl2PrimWeight α β) = weightSeries μ := hP'.2.trans hP.2.symm
    funext r
    simpa only [weightSeries_coeff_succ] using
      congrArg (fun F : LaurentSeries ℂ ↦ F.coeff ((r + 1 : ℕ) : ℤ)) hW
  obtain ⟨hE, hH, _⟩ := isGl2PrimVector_embedSl2 hv
  exact ⟨M, inferInstance, inferInstance, hfin, ρ.comp embedSl2ToGl2, v, hv.1,
    fun r ↦ hE r, fun r ↦ by rw [AlgHom.comp_apply, hH r, hμ]⟩

/-- The constant polynomial `1` in `evalVermaGl2 b` is a primitive vector with `α = (1, 0, …)`
and `β = (1, b, 0, …)`. -/
theorem isGl2PrimVector_evalVermaGl2 (b : ℂ) :
    IsGl2PrimVector (evalVermaGl2 b)
      (fun m ↦ if m = 0 then 1 else 0) (fun m ↦ if m = 0 then 1 else if m = 1 then b else 0)
      (1 : Polynomial ℂ) := by
  have hv0 : ∀ i j : Fin 2, vermaE b i j 1 =
      match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => b • Polynomial.X | 1, 1 => (-b) • 1 := by
    intro i j; have h := vermaE_X_pow b i j 0
    fin_cases i <;> fin_cases j <;> simpa using h
  refine ⟨one_ne_zero, rfl, rfl, ?_, ?_, ?_⟩
  · intro r; simp only [evalVermaGl2, evalGl2_tGen, LinearMap.smul_apply, hv0, smul_zero]
  · intro m; cases m with
    | zero => simp
    | succ r => simp only [tCoeff_succ, evalVermaGl2, evalGl2_tGen, LinearMap.smul_apply, hv0,
        smul_zero, Nat.succ_ne_zero, ↓reduceIte, zero_smul]
  · intro m; cases m with
    | zero => simp
    | succ r =>
      cases r with
      | zero => simp [evalVermaGl2, hv0]
      | succ k => simp [evalVermaGl2, zero_pow (Nat.succ_ne_zero k)]

/-- Unconditional nontriviality of the $Y(\mathfrak{sl}_2)$ Verma left ideal: for every weight
sequence `μ : ℕ → ℂ`, `1` does not lie in the left ideal generated by `{e_r}` and `{h_r - μ_r}`. -/
theorem one_notMem_sl2VermaIdeal (μ : ℕ → ℂ) :
    (1 : YangianSl2) ∉ Submodule.span YangianSl2
      (Set.range sl2E ∪ Set.range (fun r ↦ sl2H r - algebraMap ℂ YangianSl2 (μ r))) := by
  have hpoly : ∀ n (P : Polynomial ℂ), P.natDegree = n → P.coeff 0 = 1 →
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (ρ : YangianGl2 →ₐ[ℂ] Module.End ℂ M)
        (v : M), IsGl2PrimVector ρ (fun m ↦ if m = 0 then 1 else 0) (fun m ↦ P.coeff m) v := by
    intro n; induction n with
    | zero =>
      intro P hdeg h0
      have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_one]
      have hpc : (fun m ↦ P.coeff m) = fun m ↦ if m = 0 then 1 else 0 := by
        funext m; rw [hP1, Polynomial.coeff_one]
      rw [hpc]; exact ⟨ℂ, inferInstance, inferInstance, trivialGl2Rep, 1, trivialGl2_prim⟩
    | succ d ih =>
      intro P hdeg h0
      have hPne : P ≠ 0 := fun h ↦ by simp [h] at h0
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (by
        rw [Polynomial.degree_eq_natDegree hPne, hdeg]; exact_mod_cast Nat.succ_ne_zero d)
      have hc0 : c ≠ 0 := fun h ↦ by
        rw [Polynomial.IsRoot, h, ← Polynomial.coeff_zero_eq_eval_zero, h0] at hc
        exact one_ne_zero hc
      obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      let Q' := Polynomial.C (-c) * Q
      have hlin : Polynomial.X - Polynomial.C c =
          Polynomial.C (-c) * (1 - Polynomial.C c⁻¹ * Polynomial.X) := by
        rw [mul_sub, mul_one, ← mul_assoc, ← map_mul]; simp [hc0]; ring
      have hfac : P = Q' * (1 - Polynomial.C c⁻¹ * Polynomial.X) := by
        rw [hPQ, hlin]; simp only [Q']; ring
      have hQ0 : Q'.coeff 0 = 1 := by
        have h := congrArg (fun F : Polynomial ℂ ↦ F.coeff 0) hfac; simpa [h0] using h.symm
      have hQdeg : Q'.natDegree = d := by
        have h1 : (1 - Polynomial.C c⁻¹ * Polynomial.X).natDegree = 1 := by
          rw [show (1 : Polynomial ℂ) - Polynomial.C c⁻¹ * Polynomial.X =
            Polynomial.C (-c⁻¹) * Polynomial.X + Polynomial.C 1 by rw [map_neg, map_one]; ring,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_C_mul_X (-c⁻¹) (neg_ne_zero.mpr (inv_ne_zero hc0))
          · rw [Polynomial.natDegree_C_mul_X (-c⁻¹) (neg_ne_zero.mpr (inv_ne_zero hc0)),
              Polynomial.natDegree_C]; exact Nat.zero_lt_one
        have hQne : Q' ≠ 0 := fun h ↦ by simp [h] at hQ0
        have hLne : (1 : Polynomial ℂ) - Polynomial.C c⁻¹ * Polynomial.X ≠ 0 := fun h ↦ by
          have := congrArg Polynomial.natDegree h; rw [h1, Polynomial.natDegree_zero] at this
          exact one_ne_zero this
        have hd := congrArg Polynomial.natDegree hfac
        rw [hdeg, Polynomial.natDegree_mul hQne hLne, h1] at hd; omega
      obtain ⟨M₁, _, _, ρ₁, v₁, hv₁⟩ := ih Q' hQdeg hQ0
      have ht := (isGl2PrimVector_tensorRep hv₁ (isGl2PrimVector_evalVermaGl2 (-c⁻¹))).1
      have hαeq : (fun m ↦ ∑ s ∈ Finset.range (m + 1), (if s = 0 then (1 : ℂ) else 0) *
          (if m - s = 0 then 1 else 0)) = fun m ↦ if m = 0 then 1 else 0 := by
        funext m; cases m with | zero => simp | succ k => rw [Finset.sum_range_succ']; simp
      have hβeq : (fun m ↦ ∑ s ∈ Finset.range (m + 1), Q'.coeff s *
          (if m - s = 0 then 1 else if m - s = 1 then -c⁻¹ else 0)) = fun m ↦ P.coeff m := by
        funext m
        have hpm := congrArg (PowerSeries.coeff m) (show (P : PowerSeries ℂ) =
          (Q' : PowerSeries ℂ) * ((1 - Polynomial.C c⁻¹ * Polynomial.X : Polynomial ℂ) :
            PowerSeries ℂ) by rw [← Polynomial.coe_mul, hfac])
        rw [Polynomial.coeff_coe, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ (Q' : PowerSeries ℂ).coeff a *
            ((1 - Polynomial.C c⁻¹ * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ).coeff b)] at hpm
        rw [hpm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Polynomial.coeff_coe, Polynomial.coeff_coe]; congr 1; generalize m - s = t
        cases t with
        | zero => simp
        | succ j => cases j with
          | zero => simp [Polynomial.coeff_one]
          | succ u => simp [Polynomial.coeff_one]
      rw [hαeq, hβeq] at ht
      exact ⟨M₁ ⊗[ℂ] Polynomial ℂ, inferInstance, inferInstance,
        tensorRep ρ₁ (evalVermaGl2 (-c⁻¹)), v₁ ⊗ₜ[ℂ] 1, ht⟩
  intro hmem
  rw [Submodule.mem_span_iff_exists_finset_subset] at hmem
  obtain ⟨c, F, hFsub, _, hsum⟩ := hmem
  have hN : ∃ N : ℕ, ∀ x ∈ F, (∃ r, x = sl2E r) ∨
      (∃ r < N, x = sl2H r - algebraMap ℂ YangianSl2 (μ r)) := by
    have hfin : ∀ x ∈ F, ∃ k : ℕ, (∃ r, x = sl2E r) ∨
        (∃ r < k, x = sl2H r - algebraMap ℂ YangianSl2 (μ r)) := fun x hx ↦ by
      rcases hFsub hx with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨0, Or.inl ⟨r, rfl⟩⟩
      · exact ⟨r + 1, Or.inr ⟨r, Nat.lt_succ_self r, rfl⟩⟩
    choose k hk using hfin
    refine ⟨F.attach.sup (fun x ↦ k x.val x.property), fun x hx ↦ ?_⟩
    rcases hk x hx with hE | ⟨r, hr, hH⟩
    · exact Or.inl hE
    · exact Or.inr ⟨r, lt_of_lt_of_le hr
        (Finset.le_sup (f := fun y : {y // y ∈ F} ↦ k y.val y.property)
          (Finset.mem_attach F ⟨x, hx⟩)), hH⟩
  obtain ⟨N, hN⟩ := hN
  let P : Polynomial ℂ := 1 + ∑ r ∈ Finset.range N, Polynomial.C (μ r) * Polynomial.X ^ (r + 1)
  have hP0 : P.coeff 0 = 1 := by simp [P]
  have hPr : ∀ r < N, P.coeff (r + 1) = μ r := fun r hr ↦ by
    have hsum_coeff : (∑ b ∈ Finset.range N, Polynomial.C (μ b) * Polynomial.X ^ (b + 1)).coeff
        (r + 1) = ∑ b ∈ Finset.range N, (Polynomial.C (μ b) * Polynomial.X ^ (b + 1)).coeff
          (r + 1) := by
      exact map_sum (Polynomial.lcoeff ℂ (r + 1)) _ _
    rw [show P.coeff (r + 1) = (1 : Polynomial ℂ).coeff (r + 1) +
        (∑ b ∈ Finset.range N, Polynomial.C (μ b) * Polynomial.X ^ (b + 1)).coeff (r + 1) from
      Polynomial.coeff_add .., Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero r), zero_add,
      hsum_coeff]
    rw [Finset.sum_eq_single r (fun b _ hb ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero])
      (fun h ↦ absurd (Finset.mem_range.mpr hr) h)]
    simp
  obtain ⟨M, _, _, ρ, v, hv⟩ := hpoly P.natDegree P rfl hP0
  obtain ⟨hE, hH, _⟩ := isGl2PrimVector_embedSl2 hv
  have hwt : ∀ r < N, gl2PrimWeight (fun m ↦ if m = 0 then 1 else 0) (fun m ↦ P.coeff m) r = μ r :=
    fun r hr ↦ by
      rw [gl2PrimWeight_def, powerSeries_mk_delta, inv_one, one_mul, PowerSeries.coeff_mk, hPr r hr]
  have hzero := congrArg (fun a : YangianSl2 ↦ ρ (embedSl2ToGl2 a) v) hsum
  rw [map_one, map_one, one_apply_eq_self, map_sum, map_sum, LinearMap.coe_sum,
    Finset.sum_apply] at hzero
  have h0 : ∑ x ∈ F, ρ (embedSl2ToGl2 (c x • x)) v = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    change ρ (embedSl2ToGl2 (c x * x)) v = 0
    rw [map_mul, map_mul, mul_apply_eq_comp]
    rcases hN x hx with ⟨r, rfl⟩ | ⟨r, hr, rfl⟩
    · rw [hE r, map_zero]
    · rw [map_sub, map_sub, LinearMap.sub_apply, hH r, hwt r hr, AlgHom.commutes, AlgHom.commutes,
        Module.algebraMap_end_apply, sub_self, map_zero]
  exact hv.1 (hzero.symm.trans h0)

end TensorModules

end Yangian
