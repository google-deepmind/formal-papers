/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PartialDedekindZeta.Defs
public import PaperLib.NumberTheory.ZetaValue.WeightFourCocycle

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Ideal-Basis Quadratic Forms and Slope Fundamental Domains for Real Quadratic Fields

This module establishes the algebraic and geometric setup connecting ideals in a real quadratic
number field $K$ to sign quadrants in $\mathbb{R}^2$ via a real embedding
$\iota : K \hookrightarrow \mathbb{R}$ and its quadratic conjugate
$\iota_2 = \iota \circ (\cdot)'$.

## Main definitions

- `PaperLib.NumberTheory.basisTransform`: $\mathrm{GL}_2(R)$ change of basis of a rank-$2$
  $R$-module in row convention.
- `PaperLib.NumberTheory.unitBasisGL`: the unit-multiplication matrix of
  $\varepsilon \in \mathcal{O}_K^\times$ bundled in `GL (Fin 2) ℤ`.
- `PaperLib.NumberTheory.quadraticTraceConjAlgEquiv`: intrinsic quadratic conjugation as a
  $\mathbb{Q}$-algebra automorphism $K \simeq_{\mathrm{alg}[\mathbb{Q}]} K$.
- `PaperLib.NumberTheory.conjEmb`: conjugate embedding $\iota \circ (\cdot)' : K \to+* R$ into an
  arbitrary semiring `R`.
- `PaperLib.NumberTheory.idealBasisForm`: rational binary quadratic form
  $Q_b(x, y) = N_{K/\mathbb{Q}}(x r_1 + y r_2) / \mathrm{Nm}(\mathfrak{a})$ in
  `PaperLib.NumberTheory.BinaryQuadForm ℚ`.
- `PaperLib.NumberTheory.posFundUnit`: totally positive fundamental unit $\varepsilon_+$
  ($\varepsilon$ if $N(\varepsilon) = 1$, $\varepsilon^2$ if $N(\varepsilon) = -1$).
- `PaperLib.NumberTheory.inQuad`, `PaperLib.NumberTheory.quadSlope`,
  `PaperLib.NumberTheory.quadFDSet`, `PaperLib.NumberTheory.quadFD`: sign-quadrant membership,
  slope, and fundamental domain for $\langle \varepsilon_+ \rangle$ parameterized by
  $\sigma_2 \in \mathbb{Z}^\times$.

## Main results

- `PaperLib.NumberTheory.quadFormAct_unitBasisGL`: eigenform identity
  $M_\varepsilon(b) \cdot Q_b = N_{\mathcal{O}_K/\mathbb{Z}}(\varepsilon)\, Q_b$.
- `PaperLib.NumberTheory.idealFiberEquivNegNorm`,
  `PaperLib.NumberTheory.idealFiberEquivPosNorm`: norm-preserving bijections between ideal fibers
  in an ideal class $A$ and fundamental-domain lattice points, together with their `*_apply` and
  `*_symm_*` characterization lemmas.

## References

- H. Lang, *Über eine Gattung elementar-arithmetischer Klasseninvarianten reell-quadratischer
  Zahlkörper*, Journal für die reine und angewandte Mathematik **233** (1968), 123–175,
  DOI: `10.1515/crll.1968.233.123`.
- D. Zagier, *A Kronecker limit formula for real quadratic fields*, Mathematische Annalen
  **213** (1975), 153–184, DOI: `10.1007/bf01343950`.
- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, DOI: `10.5169/seals-48175`,
  zbMATH: `0334.12021`.
- T. Shintani, *On evaluation of zeta functions of totally real algebraic number fields at
  non-positive integers*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. **23** (1976), 393–417,
  DOI: `10.15083/00039702`, zbMATH: `0349.12007`.
-/

public section

open NumberField
open scoped nonZeroDivisors NumberField

namespace PaperLib.NumberTheory

attribute [local instance] Classical.propDecidable

/-! ### 1. $\mathrm{GL}_2(R)$ Basis Changes, Conjugate Embeddings, and Ideal-Basis Forms -/

section BasisTransform

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Change of basis of a rank-$2$ `R`-module by $P \in \mathrm{GL}_2(R)$ in row convention:
$(P \cdot b)_i = P_{i, 0} b_0 + P_{i, 1} b_1$. -/
noncomputable def basisTransform (b : Module.Basis (Fin 2) R M) (P : GL (Fin 2) R) :
    Module.Basis (Fin 2) R M :=
  let Pt : GL (Fin 2) R :=
    { val := Matrix.transpose (P : Matrix (Fin 2) (Fin 2) R)
      inv := Matrix.transpose ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      val_inv := by rw [← Matrix.transpose_mul, ← Matrix.GeneralLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, ← Matrix.GeneralLinearGroup.coe_mul,
        mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.transpose_one] }
  b.map (Matrix.GeneralLinearGroup.toLin' b Pt).toLinearEquiv

@[simp, grind =] lemma basisTransform_apply (b : Module.Basis (Fin 2) R M) (P : GL (Fin 2) R)
    (i : Fin 2) :
    basisTransform b P i = P i 0 • b 0 + P i 1 • b 1 := by
  simp only [basisTransform, Module.Basis.map_apply, Matrix.GeneralLinearGroup.toLin'_apply,
    Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, b.repr_self, Finsupp.single_apply]
  fin_cases i <;> simp

@[simp, grind =] lemma basisTransform_one (b : Module.Basis (Fin 2) R M) :
    basisTransform b 1 = b := by
  apply DFunLike.coe_injective
  funext i
  fin_cases i <;> simp [basisTransform_apply]

lemma basisTransform_mul (b : Module.Basis (Fin 2) R M) (P Q : GL (Fin 2) R) :
    basisTransform (basisTransform b P) Q = basisTransform b (Q * P) := by
  apply DFunLike.coe_injective
  funext i
  rw [basisTransform_apply, basisTransform_apply, basisTransform_apply, basisTransform_apply]
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  module

lemma basisTransform_eq_of_apply (b₁ b₂ : Module.Basis (Fin 2) R M) (P : GL (Fin 2) R)
    (h0 : b₂ 0 = P 0 0 • b₁ 0 + P 0 1 • b₁ 1) (h1 : b₂ 1 = P 1 0 • b₁ 0 + P 1 1 • b₁ 1) :
    b₂ = basisTransform b₁ P := by
  apply DFunLike.coe_injective
  funext i
  fin_cases i
  · rw [basisTransform_apply]; exact h0
  · rw [basisTransform_apply]; exact h1

end BasisTransform

section UnitBasisMatrixGL

variable {K : Type*} [Field K]

/-- Multiplication matrix of a unit $\varepsilon \in \mathcal{O}_K^\times$ on a $\mathbb{Z}$-basis
$b$ of an ideal $\mathfrak{a}$, bundled as an element of `GL (Fin 2) ℤ`. -/
noncomputable def unitBasisGL [NumberField K] {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (ε : (𝓞 K)ˣ) : GL (Fin 2) ℤ :=
  Matrix.GeneralLinearGroup.mk'' (unitBasisMatrix b (ε : 𝓞 K)) <| by
    rw [det_unitBasisMatrix_eq_norm b (ε : 𝓞 K)]
    exact ε.isUnit.map (Algebra.norm ℤ)

@[simp, grind =] lemma val_unitBasisGL [NumberField K] {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) (ε : (𝓞 K)ˣ) :
    (unitBasisGL b ε : Matrix (Fin 2) (Fin 2) ℤ) = unitBasisMatrix b (ε : 𝓞 K) := by
  simp [unitBasisGL]

@[grind =] lemma det_unitBasisGL [NumberField K] {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) (ε : (𝓞 K)ˣ) :
    ((unitBasisGL b ε).det : ℤ) = Algebra.norm ℤ (ε : 𝓞 K) := by
  change (unitBasisGL b ε : Matrix (Fin 2) (Fin 2) ℤ).det = _
  rw [val_unitBasisGL, det_unitBasisMatrix_eq_norm]

lemma unitBasisMatrix_basisTransform {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞)
    (P : GL (Fin 2) ℤ) (ε : 𝓞 K) :
    unitBasisMatrix (basisTransform b P) ε =
      (P : Matrix (Fin 2) (Fin 2) ℤ) * unitBasisMatrix b ε *
        ((P⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hcheck : ∀ i : Fin 2,
      (⟨ε * ((basisTransform b P i : 𝔞) : 𝓞 K),
          Ideal.mul_mem_left 𝔞 ε (basisTransform b P i).property⟩ : 𝔞) =
        ((P : Matrix (Fin 2) (Fin 2) ℤ) * unitBasisMatrix b ε *
            ((P⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) i 0 • basisTransform b P 0 +
          ((P : Matrix (Fin 2) (Fin 2) ℤ) * unitBasisMatrix b ε *
            ((P⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) i 1 • basisTransform b P 1 := by
    intro i
    apply Subtype.ext
    have hlhs : ((⟨ε * ((basisTransform b P i : 𝔞) : 𝓞 K),
          Ideal.mul_mem_left 𝔞 ε (basisTransform b P i).property⟩ : 𝔞) : 𝓞 K) =
        ((P : Matrix (Fin 2) (Fin 2) ℤ) * unitBasisMatrix b ε) i 0 • ((b 0 : 𝔞) : 𝓞 K) +
          ((P : Matrix (Fin 2) (Fin 2) ℤ) * unitBasisMatrix b ε) i 1 • ((b 1 : 𝔞) : 𝓞 K) := by
      rw [basisTransform_apply]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, mul_add, mul_smul_comm,
        mul_basis_zero_eq_unitBasisMatrix, mul_basis_one_eq_unitBasisMatrix,
        Matrix.mul_apply, Fin.sum_univ_two]
      module
    have hrhs : ((((P : Matrix (Fin 2) (Fin 2) ℤ) * unitBasisMatrix b ε *
            ((P⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) i 0 • basisTransform b P 0 +
          ((P : Matrix (Fin 2) (Fin 2) ℤ) * unitBasisMatrix b ε *
            ((P⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) i 1 •
            basisTransform b P 1 : 𝔞) : 𝓞 K) =
        (((P : Matrix (Fin 2) (Fin 2) ℤ) * unitBasisMatrix b ε *
            ((P⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) *
          (P : Matrix (Fin 2) (Fin 2) ℤ)) i 0 • ((b 0 : 𝔞) : 𝓞 K) +
        (((P : Matrix (Fin 2) (Fin 2) ℤ) * unitBasisMatrix b ε *
            ((P⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) *
          (P : Matrix (Fin 2) (Fin 2) ℤ)) i 1 • ((b 1 : 𝔞) : 𝓞 K) := by
      rw [basisTransform_apply, basisTransform_apply]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.mul_apply,
        Fin.sum_univ_two]
      module
    have hcancel : (((P⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        (P : Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [hlhs, hrhs, Matrix.mul_assoc, hcancel, Matrix.mul_one]
  ext i j
  rw [unitBasisMatrix_apply, hcheck i]
  simp only [map_add, map_smul, Module.Basis.repr_self, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  fin_cases j <;> simp

lemma unitBasisGL_basisTransform [NumberField K] {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) (P : GL (Fin 2) ℤ) (ε : (𝓞 K)ˣ) :
    unitBasisGL (basisTransform b P) ε = P * unitBasisGL b ε * P⁻¹ := by
  apply Units.ext
  simpa only [Matrix.GeneralLinearGroup.coe_mul, val_unitBasisGL] using
    unitBasisMatrix_basisTransform b P (ε : 𝓞 K)

lemma unitBasisGL_mul [NumberField K] {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) (ε₁ ε₂ : (𝓞 K)ˣ) :
    unitBasisGL b (ε₁ * ε₂) = unitBasisGL b ε₁ * unitBasisGL b ε₂ := by
  apply Units.ext
  simp only [val_unitBasisGL, Units.val_mul]
  exact unitBasisMatrix_mul b (ε₁ : 𝓞 K) (ε₂ : 𝓞 K)

lemma unitBasisGL_neg [NumberField K] {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) (ε : (𝓞 K)ˣ) :
    unitBasisGL b (-ε) = -unitBasisGL b ε := by
  apply Units.ext
  change (unitBasisGL b (-ε) : Matrix (Fin 2) (Fin 2) ℤ) =
    -(unitBasisGL b ε : Matrix (Fin 2) (Fin 2) ℤ)
  rw [val_unitBasisGL, val_unitBasisGL, Units.val_neg]
  exact unitBasisMatrix_neg b (ε : 𝓞 K)

end UnitBasisMatrixGL

section IdealBasisForm

variable {K : Type*} [Field K] [NumberField K]

/-- Intrinsic quadratic conjugation bundled as a $\mathbb{Q}$-algebra automorphism
$K \simeq_{\mathrm{alg}[\mathbb{Q}]} K$. -/
noncomputable def quadraticTraceConjAlgEquiv (hK : Module.finrank ℚ K = 2) : K ≃ₐ[ℚ] K where
  toFun := quadraticTraceConj K
  invFun := quadraticTraceConj K
  left_inv := quadraticTraceConj_involutive hK
  right_inv := quadraticTraceConj_involutive hK
  map_mul' := quadraticTraceConj_mul hK
  map_add' := quadraticTraceConj_add
  map_smul' r x := by
    rw [Algebra.smul_def, Algebra.smul_def, quadraticTraceConj_mul hK,
      quadraticTraceConj_algebraMap hK]

@[simp, grind =] lemma quadraticTraceConjAlgEquiv_apply (hK : Module.finrank ℚ K = 2) (x : K) :
    quadraticTraceConjAlgEquiv hK x = quadraticTraceConj K x := by
  rfl

@[simp, grind =] lemma quadraticTraceConjAlgEquiv_symm (hK : Module.finrank ℚ K = 2) :
    (quadraticTraceConjAlgEquiv hK).symm = quadraticTraceConjAlgEquiv hK := by
  rfl

/-- Conjugate homomorphism $\iota \circ (\cdot)' : K \to+* R$ into an arbitrary semiring `R`. -/
noncomputable def conjEmb {R : Type*} [Semiring R] (hK : Module.finrank ℚ K = 2)
    (ι : K →+* R) : K →+* R :=
  ι.comp (quadraticTraceConjAlgEquiv hK).toRingHom

@[simp, grind =] lemma conjEmb_apply {R : Type*} [Semiring R] (hK : Module.finrank ℚ K = 2)
    (ι : K →+* R) (x : K) :
    conjEmb hK ι x = ι (quadraticTraceConj K x) := by
  rfl

lemma emb_mul_conjEmb {R : Type*} [CommRing R] (hK : Module.finrank ℚ K = 2)
    (ι : K →+* R) (x : K) :
    ι x * conjEmb hK ι x = ι (algebraMap ℚ K (Algebra.norm ℚ x)) := by
  rw [conjEmb_apply, ← map_mul, mul_quadraticTraceConj hK x]

lemma emb_add_conjEmb {R : Type*} [CommRing R] (hK : Module.finrank ℚ K = 2)
    (ι : K →+* R) (x : K) :
    ι x + conjEmb hK ι x = ι (algebraMap ℚ K (Algebra.trace ℚ K x)) := by
  rw [conjEmb_apply, ← map_add, add_quadraticTraceConj x]

lemma emb_mul_conjEmb_ratCast {R : Type*} [DivisionRing R]
    (hK : Module.finrank ℚ K = 2) (ι : K →+* R) (x : K) :
    ι x * conjEmb hK ι x = (Algebra.norm ℚ x : R) := by
  rw [conjEmb_apply, ← map_mul, mul_quadraticTraceConj hK x]
  simp

lemma emb_add_conjEmb_ratCast {R : Type*} [DivisionRing R]
    (hK : Module.finrank ℚ K = 2) (ι : K →+* R) (x : K) :
    ι x + conjEmb hK ι x = (Algebra.trace ℚ K x : R) := by
  rw [conjEmb_apply, ← map_add, add_quadraticTraceConj x]
  simp

variable (K) in
/-- Rational binary quadratic form attached to a $\mathbb{Z}$-basis $b = (r_1, r_2)$ of a nonzero
integral ideal $\mathfrak{a} \subseteq \mathcal{O}_K$:
$Q_b(x, y) = N_{K/\mathbb{Q}}(x r_1 + y r_2) / \mathrm{Nm}(\mathfrak{a})$. -/
noncomputable def idealBasisForm (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) : BinaryQuadForm ℚ :=
  let r₀ : K := (((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  let r₁ : K := (((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  let N : ℚ := (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ)
  ⟨Algebra.norm ℚ r₀ / N,
   Algebra.trace ℚ K (r₀ * quadraticTraceConj K r₁) / N,
   Algebra.norm ℚ r₁ / N⟩

lemma idealBasisForm_a (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    (idealBasisForm K 𝔞 b).a =
      Algebra.norm ℚ ((((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) := by
  rfl

lemma idealBasisForm_b (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    (idealBasisForm K 𝔞 b).b =
      Algebra.trace ℚ K ((((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) *
        quadraticTraceConj K ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K))) /
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) := by
  rfl

lemma idealBasisForm_c (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    (idealBasisForm K 𝔞 b).c =
      Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) := by
  rfl

private lemma ideal_absNorm_pos (𝔞 : (Ideal (𝓞 K))⁰) :
    0 < Ideal.absNorm (𝔞 : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.property))

lemma idealBasisForm_eval (hK : Module.finrank ℚ K = 2) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (x y : ℤ) :
    let Q := idealBasisForm K 𝔞 b
    let α : 𝓞 K := x • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
      y • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)
    Algebra.norm ℚ (α : K) / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) =
      Q.a * (x : ℚ) ^ 2 + Q.b * (x : ℚ) * (y : ℚ) + Q.c * (y : ℚ) ^ 2 := by
  dsimp only
  rw [idealBasisForm_a, idealBasisForm_b, idealBasisForm_c]
  set r₀ : K := (((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set r₁ : K := (((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)
  set N : ℚ := (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (ideal_absNorm_pos 𝔞).ne'
  have hα : ((x • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
      y • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : 𝓞 K) : K) = (x : K) * r₀ + (y : K) * r₁ := by
    simp [r₀, r₁, zsmul_eq_mul]
  have hnorm : Algebra.norm ℚ ((x : K) * r₀ + (y : K) * r₁) =
      Algebra.norm ℚ r₀ * (x : ℚ) ^ 2 +
        Algebra.trace ℚ K (r₀ * quadraticTraceConj K r₁) * (x : ℚ) * (y : ℚ) +
        Algebra.norm ℚ r₁ * (y : ℚ) ^ 2 := by
    apply (algebraMap ℚ K).injective
    rw [← mul_quadraticTraceConj hK]
    have hx' : quadraticTraceConj K (x : K) = (x : K) := by
      simpa using quadraticTraceConj_algebraMap hK (x : ℚ)
    have hy' : quadraticTraceConj K (y : K) = (y : K) := by
      simpa using quadraticTraceConj_algebraMap hK (y : ℚ)
    have hconj : quadraticTraceConj K ((x : K) * r₀ + (y : K) * r₁) =
        (x : K) * quadraticTraceConj K r₀ + (y : K) * quadraticTraceConj K r₁ := by
      rw [quadraticTraceConj_add, quadraticTraceConj_mul hK, quadraticTraceConj_mul hK, hx', hy']
    have htr : r₀ * quadraticTraceConj K r₁ + quadraticTraceConj K r₀ * r₁ =
        algebraMap ℚ K (Algebra.trace ℚ K (r₀ * quadraticTraceConj K r₁)) := by
      rw [← add_quadraticTraceConj, quadraticTraceConj_mul hK, quadraticTraceConj_involutive hK]
    rw [hconj, RingHom.map_add, RingHom.map_add, RingHom.map_mul, RingHom.map_mul,
      RingHom.map_mul, RingHom.map_mul,
      ← mul_quadraticTraceConj hK r₀, ← mul_quadraticTraceConj hK r₁, ← htr]
    simp only [eq_ratCast, Rat.cast_pow, Rat.cast_intCast]
    ring
  rw [hα, hnorm]
  field_simp [hN]

lemma idealBasisForm_basisTransform (hK : Module.finrank ℚ K = 2) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (P : GL (Fin 2) ℤ) :
    idealBasisForm K 𝔞 (basisTransform b P) = P • idealBasisForm K 𝔞 b := by
  have h0 := idealBasisForm_eval hK 𝔞 b (P 0 0) (P 0 1)
  have h1 := idealBasisForm_eval hK 𝔞 b (P 1 0) (P 1 1)
  have h01 := idealBasisForm_eval hK 𝔞 b (P 0 0 + P 1 0) (P 0 1 + P 1 1)
  have hb0 : ((basisTransform b P 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) =
      P 0 0 • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
        P 0 1 • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
    rw [basisTransform_apply]; rfl
  have hb1 : ((basisTransform b P 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) =
      P 1 0 • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
        P 1 1 • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
    rw [basisTransform_apply]; rfl
  have hsum := idealBasisForm_eval hK 𝔞 (basisTransform b P) 1 1
  have hsum_eq : (1 : ℤ) • ((basisTransform b P 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
      (1 : ℤ) • ((basisTransform b P 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) =
      (P 0 0 + P 1 0) • ((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) +
        (P 0 1 + P 1 1) • ((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) := by
    rw [one_zsmul, one_zsmul, hb0, hb1]; module
  rw [hsum_eq] at hsum
  dsimp only at h0 h1 h01 hsum
  apply BinaryQuadForm.ext
  · rw [idealBasisForm_a, BinaryQuadForm.gl_smul_def, quadFormAct_a, hb0]
    linarith
  · rw [BinaryQuadForm.gl_smul_def, quadFormAct_b]
    simp only [Int.cast_one, one_pow, mul_one, Int.cast_add] at hsum h01
    rw [idealBasisForm_a, idealBasisForm_c, hb0, hb1] at hsum
    linear_combination h01 - hsum - h0 - h1
  · rw [idealBasisForm_c, BinaryQuadForm.gl_smul_def, quadFormAct_c, hb1]
    linarith

lemma quadraticBasisDelta_basisTransform (hK : Module.finrank ℚ K = 2) {𝔞 : Ideal (𝓞 K)}
    (b : Module.Basis (Fin 2) ℤ 𝔞) (P : GL (Fin 2) ℤ) :
    quadraticBasisDelta K (basisTransform b P) = ((P.det : ℤ) : K) * quadraticBasisDelta K b := by
  have h0 : (((basisTransform b P 0 : 𝔞) : 𝓞 K) : K) =
      (P 0 0 : K) * (((b 0 : 𝔞) : 𝓞 K) : K) + (P 0 1 : K) * (((b 1 : 𝔞) : 𝓞 K) : K) := by
    rw [basisTransform_apply]; simp [zsmul_eq_mul]
  have h1 : (((basisTransform b P 1 : 𝔞) : 𝓞 K) : K) =
      (P 1 0 : K) * (((b 0 : 𝔞) : 𝓞 K) : K) + (P 1 1 : K) * (((b 1 : 𝔞) : 𝓞 K) : K) := by
    rw [basisTransform_apply]; simp [zsmul_eq_mul]
  have hconjZ : ∀ n : ℤ, quadraticTraceConj K (n : K) = (n : K) := fun n ↦ by
    simpa using quadraticTraceConj_algebraMap hK (n : ℚ)
  have hdet : (P.det : ℤ) = P 0 0 * P 1 1 - P 0 1 * P 1 0 := Matrix.det_fin_two P.val
  rw [quadraticBasisDelta_def, quadraticBasisDelta_def, h0, h1, hdet]
  simp only [quadraticTraceConj_add, quadraticTraceConj_mul hK, hconjZ, Int.cast_sub, Int.cast_mul]
  ring

/-- Eigenform identity for the ideal-basis quadratic form under multiplication by any unit
$\varepsilon \in \mathcal{O}_K^\times$:
$M_\varepsilon(b) \cdot Q_b = N_{\mathcal{O}_K/\mathbb{Z}}(\varepsilon)\,Q_b$. -/
theorem quadFormAct_unitBasisGL (hK : Module.finrank ℚ K = 2) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) (ε : (𝓞 K)ˣ) :
    unitBasisGL b ε • idealBasisForm K 𝔞 b =
      (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) • idealBasisForm K 𝔞 b := by
  rw [← idealBasisForm_basisTransform hK 𝔞 b (unitBasisGL b ε)]
  have hb0 : (((basisTransform b (unitBasisGL b ε) 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
      ((ε : 𝓞 K) : K) * (((b 0 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    rw [basisTransform_apply]
    have h := mul_basis_zero_eq_unitBasisMatrix b (ε : 𝓞 K)
    simpa [Submodule.coe_add, Submodule.coe_smul_of_tower, val_unitBasisGL] using
      congrArg (algebraMap (𝓞 K) K) h.symm
  have hb1 : (((basisTransform b (unitBasisGL b ε) 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) =
      ((ε : 𝓞 K) : K) * (((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K) := by
    rw [basisTransform_apply]
    have h := mul_basis_one_eq_unitBasisMatrix b (ε : 𝓞 K)
    simpa [Submodule.coe_add, Submodule.coe_smul_of_tower, val_unitBasisGL] using
      congrArg (algebraMap (𝓞 K) K) h.symm
  have hnorm_coe : Algebra.norm ℚ ((ε : 𝓞 K) : K) = (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) :=
    (Algebra.coe_norm_int (ε : 𝓞 K)).symm
  have htr_mul : ∀ x y : K,
      Algebra.trace ℚ K (((ε : 𝓞 K) : K) * x * quadraticTraceConj K (((ε : 𝓞 K) : K) * y)) =
        (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) * Algebra.trace ℚ K (x * quadraticTraceConj K y) := by
    intro x y
    rw [quadraticTraceConj_mul hK]
    have hre : ((ε : 𝓞 K) : K) * x * (quadraticTraceConj K ((ε : 𝓞 K) : K) *
        quadraticTraceConj K y) =
        ((Algebra.norm ℤ (ε : 𝓞 K) : ℚ) • (x * quadraticTraceConj K y)) := by
      rw [Algebra.smul_def, ← hnorm_coe, ← mul_quadraticTraceConj hK]
      ring
    rw [hre, LinearMap.map_smul, smul_eq_mul]
  apply BinaryQuadForm.ext
  · rw [idealBasisForm_a, BinaryQuadForm.smul_a, idealBasisForm_a, hb0, MonoidHom.map_mul,
      hnorm_coe]
    ring
  · rw [idealBasisForm_b, BinaryQuadForm.smul_b, idealBasisForm_b, hb0, hb1, htr_mul]
    ring
  · rw [idealBasisForm_c, BinaryQuadForm.smul_c, idealBasisForm_c, hb1, MonoidHom.map_mul,
      hnorm_coe]
    ring

end IdealBasisForm

/-! ### 2. Unit Group Structure, Slope Fundamental Domain, and Ideal-to-Quadrant Bijection -/

section UnitHelpers

variable {K : Type*} [Field K]

private lemma coe_unit_zpow (u : (𝓞 K)ˣ) (k : ℤ) :
    (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : 𝓞 K) : K) ^ k := by
  have h : ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) (u ^ k) : Kˣ) : K) =
      ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u : Kˣ) : K) ^ k := by
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
  exact h

/-- Totally positive fundamental unit $\varepsilon_+ \in \mathcal{O}_K^\times$: $\varepsilon$ when
$N(\varepsilon) = 1$, and $\varepsilon^2$ when $N(\varepsilon) = -1$. -/
noncomputable def posFundUnit (ε : (𝓞 K)ˣ) : (𝓞 K)ˣ :=
  if Algebra.norm ℤ (ε : 𝓞 K) = 1 then ε else ε * ε

lemma posFundUnit_of_norm_eq_one {ε : (𝓞 K)ˣ} (h : Algebra.norm ℤ (ε : 𝓞 K) = 1) :
    posFundUnit ε = ε := by
  simp [posFundUnit, h]

lemma posFundUnit_of_norm_eq_neg_one {ε : (𝓞 K)ˣ} (h : Algebra.norm ℤ (ε : 𝓞 K) = -1) :
    posFundUnit ε = ε * ε := by
  simp [posFundUnit, h]

@[simp, grind =] lemma norm_posFundUnit (ε : (𝓞 K)ˣ) :
    Algebra.norm ℤ ((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
  unfold posFundUnit
  rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h
  · simp [h]
  · simp [h]

lemma emb_posFundUnit_gt_one (ι : K →+* ℝ) {ε : (𝓞 K)ˣ}
    (hε : 1 < ι ((ε : 𝓞 K) : K)) :
    1 < ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) := by
  unfold posFundUnit
  split_ifs
  · exact hε
  · simp only [Units.val_mul, map_mul]
    nlinarith

@[simp, grind =] lemma posFundUnit_inv (ε : (𝓞 K)ˣ) : posFundUnit ε⁻¹ = (posFundUnit ε)⁻¹ := by
  have hnorm_inv : Algebra.norm ℤ ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = Algebra.norm ℤ (ε : 𝓞 K) := by
    have hmul : Algebra.norm ℤ (ε : 𝓞 K) * Algebra.norm ℤ ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h <;>
      rw [h] at hmul ⊢ <;> linarith
  unfold posFundUnit
  rw [hnorm_inv]
  split_ifs
  · rfl
  · simp [mul_inv_rev]

end UnitHelpers

section UnitGroupAndFD

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_unit_zpow (u : (𝓞 K)ˣ) (k : ℤ) :
    (Algebra.norm ℤ ((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : ℚ) =
      (Algebra.norm ℤ (u : 𝓞 K) : ℚ) ^ k := by
  have h : ((Units.map (Algebra.norm ℚ : K →* ℚ)
      (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) (u ^ k)) : ℚˣ) : ℚ) =
      ((Units.map (Algebra.norm ℚ : K →* ℚ)
        (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u) : ℚˣ) : ℚ) ^ k := by
    rw [map_zpow, map_zpow, Units.val_zpow_eq_zpow_val]
  simpa only [Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.coe_norm_int] using h

private lemma torsion_eq_one_or_neg_one (ι : K →+* ℝ) {u : (𝓞 K)ˣ}
    (hu : u ∈ NumberField.Units.torsion K) : u = 1 ∨ u = -1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion u).mp hu)
  have hreal : (ι ((u : 𝓞 K) : K)) ^ n = 1 := by
    have h1 : (((u ^ n : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by simp [hpow]
    simpa [map_pow] using congrArg ι h1
  have habs : |ι ((u : 𝓞 K) : K)| ^ n = 1 := by rw [← abs_pow, hreal, abs_one]
  have habs1 : |ι ((u : 𝓞 K) : K)| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn.ne').mp habs
  rcases eq_or_eq_neg_of_abs_eq habs1 with h | h
  · left
    exact Units.ext (RingOfIntegers.coe_injective (ι.injective (by simpa using h)))
  · right
    exact Units.ext (RingOfIntegers.coe_injective (ι.injective (by simpa using h)))

private lemma unit_eq_pm_zpow (ι : K →+* ℝ) {ε : (𝓞 K)ˣ}
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤) (u : (𝓞 K)ˣ) :
    ∃ k : ℤ, u = ε ^ k ∨ u = -(ε ^ k) := by
  have hmem : u ∈ Subgroup.closure {ε} ⊔ NumberField.Units.torsion K := by rw [hε]; trivial
  obtain ⟨a, ha, t, ht, rfl⟩ := Subgroup.mem_sup.mp hmem
  obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp ha
  rcases torsion_eq_one_or_neg_one ι ht with rfl | rfl
  · exact ⟨k, Or.inl (mul_one _)⟩
  · exact ⟨k, Or.inr (mul_neg_one _)⟩

private lemma existsUnique_zpow_le_lt {lam x : ℝ} (hlam : 1 < lam) (hx : 0 < x) :
    ∃! k : ℤ, lam ^ k ≤ x ∧ x < lam ^ (k + 1) := by
  have hlam0 : 0 < lam := by linarith
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  let k₀ : ℤ := ⌊Real.log x / Real.log lam⌋
  refine ⟨k₀, ⟨?_, ?_⟩, ?_⟩
  · have hle : (k₀ : ℝ) * Real.log lam ≤ Real.log x :=
      (le_div_iff₀ hlog).mp (Int.floor_le _)
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log hx, ← Real.log_zpow, Real.exp_log (zpow_pos hlam0 _)] at hexp
  · have hlt : Real.log x < ((k₀ + 1 : ℤ) : ℝ) * Real.log lam := by
      push_cast
      exact (div_lt_iff₀ hlog).mp (Int.lt_floor_add_one _)
    have hexp := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_log hx, ← Real.log_zpow, Real.exp_log (zpow_pos hlam0 _)] at hexp
  · intro k ⟨h1, h2⟩
    have hlog1 : (k : ℝ) * Real.log lam ≤ Real.log x := by
      have := Real.log_le_log (zpow_pos hlam0 k) h1
      rwa [Real.log_zpow] at this
    have hlog2 : Real.log x < ((k + 1 : ℤ) : ℝ) * Real.log lam := by
      have := Real.log_lt_log hx h2
      rwa [Real.log_zpow] at this
    have hdiv1 : (k : ℝ) ≤ Real.log x / Real.log lam := (le_div_iff₀ hlog).mpr hlog1
    have hdiv2 : Real.log x / Real.log lam < (k : ℝ) + 1 := by
      rw [div_lt_iff₀ hlog]; simpa using hlog2
    exact (Int.floor_eq_iff.mpr ⟨hdiv1, hdiv2⟩).symm

lemma conjEmb_posFundUnit_pos (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) {ε : (𝓞 K)ˣ}
    (hε : 1 < ι ((ε : 𝓞 K) : K)) :
    0 < conjEmb hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) := by
  have hmul := emb_mul_conjEmb_ratCast hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K)
  have hnorm : Algebra.norm ℚ (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← Algebra.coe_norm_int, norm_posFundUnit, Int.cast_one]
  rw [hnorm, Rat.cast_one] at hmul
  have hpos := emb_posFundUnit_gt_one ι hε
  nlinarith

/-- Sign-quadrant membership predicate for $\sigma_2 \in \mathbb{Z}^\times$:
$\iota(x) > 0$ and $\sigma_2 \iota_2(x) > 0$. -/
def inQuad (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (σ₂ : ℤˣ) (x : K) : Prop :=
  0 < ι x ∧ 0 < ((σ₂ : ℤ) : ℝ) * conjEmb hK ι x

lemma inQuad_iff (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (σ₂ : ℤˣ) (x : K) :
    inQuad hK ι σ₂ x ↔ 0 < ι x ∧ 0 < ((σ₂ : ℤ) : ℝ) * conjEmb hK ι x :=
  Iff.rfl

lemma inQuad.emb_pos {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {σ₂ : ℤˣ} {x : K}
    (hx : inQuad hK ι σ₂ x) : 0 < ι x :=
  hx.1

lemma inQuad.conjEmb_mul_pos {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {σ₂ : ℤˣ} {x : K}
    (hx : inQuad hK ι σ₂ x) : 0 < ((σ₂ : ℤ) : ℝ) * conjEmb hK ι x :=
  hx.2

/-- Quadrant slope $s_{\sigma_2}(x) = \sigma_2 \iota_2(x) / \iota(x) > 0$. -/
noncomputable def quadSlope (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (σ₂ : ℤˣ)
    (x : K) : ℝ :=
  (((σ₂ : ℤ) : ℝ) * conjEmb hK ι x) / ι x

lemma quadSlope_def (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (σ₂ : ℤˣ) (x : K) :
    quadSlope hK ι σ₂ x = (((σ₂ : ℤ) : ℝ) * conjEmb hK ι x) / ι x := by
  rfl

lemma quadSlope_pos {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {σ₂ : ℤˣ} {x : K}
    (hx : inQuad hK ι σ₂ x) : 0 < quadSlope hK ι σ₂ x :=
  div_pos hx.2 hx.1

lemma inQuad_mul_posFundUnit_zpow (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : 1 < ι ((ε : 𝓞 K) : K)) {σ₂ : ℤˣ} {x : K} (hx : inQuad hK ι σ₂ x)
    (k : ℤ) :
    inQuad hK ι σ₂ ((((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) * x) := by
  have h1 : 0 < ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) := by
    linarith [emb_posFundUnit_gt_one ι hε]
  have h2 : 0 < conjEmb hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) :=
    conjEmb_posFundUnit_pos hK ι hε
  rw [coe_unit_zpow, inQuad_iff]
  refine ⟨?_, ?_⟩
  · rw [map_mul, map_zpow₀]; exact mul_pos (zpow_pos h1 k) hx.1
  · rw [map_mul, map_zpow₀, ← mul_assoc, mul_comm ((σ₂ : ℤ) : ℝ), mul_assoc]
    exact mul_pos (zpow_pos h2 k) hx.2

lemma quadSlope_mul_posFundUnit_zpow (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : 1 < ι ((ε : 𝓞 K) : K)) (σ₂ : ℤˣ) (x : K) (k : ℤ) :
    quadSlope hK ι σ₂ ((((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) * x) =
      (ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) ^ (-k) * quadSlope hK ι σ₂ x := by
  set e : ℝ := ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K)
  have he_pos : 0 < e := by linarith [emb_posFundUnit_gt_one ι hε]
  have he2 : conjEmb hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) = e⁻¹ := by
    have hmul := emb_mul_conjEmb_ratCast hK ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K)
    have hnorm : Algebra.norm ℚ (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      rw [← Algebra.coe_norm_int, norm_posFundUnit, Int.cast_one]
    rw [hnorm, Rat.cast_one] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rw [quadSlope_def, quadSlope_def, coe_unit_zpow, map_mul, map_mul, map_zpow₀, map_zpow₀, he2,
    inv_zpow, zpow_neg, show ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) = e from rfl,
    show (e ^ 2) ^ k = (e ^ k) ^ 2 by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]]
  have hek : e ^ k ≠ 0 := (zpow_pos he_pos k).ne'
  field_simp [hek]

/-- Fundamental domain set in quadrant $\sigma_2 \in \mathbb{Z}^\times$ anchored at $w_0$:
$\{\alpha \in \mathfrak{a} \cap Q_{\sigma_2} : s(w_0) \le s(\alpha) < s(\varepsilon_+^{-1} w_0)\}$.
-/
def quadFDSet (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (𝔞 : Ideal (𝓞 K)) (σ₂ : ℤˣ) (w₀ : 𝔞) : Set 𝔞 :=
  {x : 𝔞 | inQuad hK ι σ₂ ((x : 𝓞 K) : K) ∧
    quadSlope hK ι σ₂ ((w₀ : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) ∧
    quadSlope hK ι σ₂ ((x : 𝓞 K) : K) <
      quadSlope hK ι σ₂ ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((w₀ : 𝓞 K) : K))}

lemma mem_quadFDSet_iff (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (𝔞 : Ideal (𝓞 K)) (σ₂ : ℤˣ) (w₀ x : 𝔞) :
    x ∈ quadFDSet hK ι ε 𝔞 σ₂ w₀ ↔
      inQuad hK ι σ₂ ((x : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((w₀ : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((x : 𝓞 K) : K) ∧
        quadSlope hK ι σ₂ ((x : 𝓞 K) : K) <
          quadSlope hK ι σ₂ ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((w₀ : 𝓞 K) : K)) :=
  Iff.rfl

/-- Subtype of lattice points in the slope fundamental domain `PaperLib.NumberTheory.quadFDSet`. -/
abbrev quadFD (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (𝔞 : Ideal (𝓞 K)) (σ₂ : ℤˣ) (w₀ : 𝔞) : Type _ :=
  quadFDSet hK ι ε 𝔞 σ₂ w₀

lemma quadFD.inQuad {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {ε : (𝓞 K)ˣ}
    {𝔞 : Ideal (𝓞 K)} {σ₂ : ℤˣ} {w₀ : 𝔞} (x : quadFD hK ι ε 𝔞 σ₂ w₀) :
    inQuad hK ι σ₂ ((x.val : 𝓞 K) : K) :=
  ((mem_quadFDSet_iff hK ι ε 𝔞 σ₂ w₀ x.val).mp x.property).1

lemma quadFD.slope_le {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {ε : (𝓞 K)ˣ}
    {𝔞 : Ideal (𝓞 K)} {σ₂ : ℤˣ} {w₀ : 𝔞} (x : quadFD hK ι ε 𝔞 σ₂ w₀) :
    quadSlope hK ι σ₂ ((w₀ : 𝓞 K) : K) ≤ quadSlope hK ι σ₂ ((x.val : 𝓞 K) : K) :=
  ((mem_quadFDSet_iff hK ι ε 𝔞 σ₂ w₀ x.val).mp x.property).2.1

lemma quadFD.slope_lt {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ} {ε : (𝓞 K)ˣ}
    {𝔞 : Ideal (𝓞 K)} {σ₂ : ℤˣ} {w₀ : 𝔞} (x : quadFD hK ι ε 𝔞 σ₂ w₀) :
    quadSlope hK ι σ₂ ((x.val : 𝓞 K) : K) <
      quadSlope hK ι σ₂ ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((w₀ : 𝓞 K) : K)) :=
  ((mem_quadFDSet_iff hK ι ε 𝔞 σ₂ w₀ x.val).mp x.property).2.2

lemma existsUnique_posFundUnit_mem_quadFD (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : 1 < ι ((ε : 𝓞 K) : K)) {𝔞 : Ideal (𝓞 K)} {σ₂ : ℤˣ} {w₀ : 𝔞}
    (hw₀ : inQuad hK ι σ₂ ((w₀ : 𝓞 K) : K)) {x : 𝔞} (hx : inQuad hK ι σ₂ ((x : 𝓞 K) : K)) :
    ∃! k : ℤ,
      (⟨((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) * (x : 𝓞 K),
        Ideal.mul_mem_left 𝔞 _ x.property⟩ : 𝔞) ∈ quadFDSet hK ι ε 𝔞 σ₂ w₀ := by
  set lam : ℝ := ι (((posFundUnit ε : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2
  have hlam : 1 < lam := by
    have := emb_posFundUnit_gt_one ι hε; dsimp only [lam]; nlinarith
  have hs0 : 0 < quadSlope hK ι σ₂ ((w₀ : 𝓞 K) : K) := quadSlope_pos hw₀
  have hsx : 0 < quadSlope hK ι σ₂ ((x : 𝓞 K) : K) := quadSlope_pos hx
  have htop : quadSlope hK ι σ₂
      ((((posFundUnit ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((w₀ : 𝓞 K) : K)) =
      lam * quadSlope hK ι σ₂ ((w₀ : 𝓞 K) : K) := by
    rw [posFundUnit_inv, ← zpow_neg_one, quadSlope_mul_posFundUnit_zpow hK ι hε]
    simp [lam]
  obtain ⟨m, ⟨hm1, hm2⟩, hm_uniq⟩ := existsUnique_zpow_le_lt hlam (div_pos hsx hs0)
  refine ⟨m, (mem_quadFDSet_iff hK ι ε 𝔞 σ₂ w₀ _).mpr
    ⟨inQuad_mul_posFundUnit_zpow hK ι hε hx m, ?_, ?_⟩, ?_⟩
  · simp only [map_mul, quadSlope_mul_posFundUnit_zpow hK ι hε, zpow_neg]
    have hpos : 0 < lam ^ m := zpow_pos (by linarith) m
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    exact (le_div_iff₀ hs0).mp hm1 |> fun h ↦ by linarith
  · simp only [map_mul, quadSlope_mul_posFundUnit_zpow hK ι hε, zpow_neg, htop]
    have hpos : 0 < lam ^ m := zpow_pos (by linarith) m
    rw [← div_eq_inv_mul, div_lt_iff₀ hpos]
    have hlt := (div_lt_iff₀ hs0).mp hm2
    have hpow : lam ^ (m + 1) = lam * lam ^ m := by rw [zpow_add_one₀ (by linarith), mul_comm]
    rw [hpow] at hlt; linarith
  · intro k hk
    obtain ⟨_, hk1, hk2⟩ := (mem_quadFDSet_iff hK ι ε 𝔞 σ₂ w₀ _).mp hk
    simp only [map_mul, quadSlope_mul_posFundUnit_zpow hK ι hε, zpow_neg, htop] at hk1 hk2
    have hpos : 0 < lam ^ k := zpow_pos (by linarith) k
    rw [← div_eq_inv_mul, le_div_iff₀ hpos] at hk1
    rw [← div_eq_inv_mul, div_lt_iff₀ hpos] at hk2
    have hpow : lam ^ (k + 1) = lam * lam ^ k := by rw [zpow_add_one₀ (by linarith), mul_comm]
    exact hm_uniq k ⟨(le_div_iff₀ hs0).mpr (by linarith),
      (div_lt_iff₀ hs0).mpr (by rw [hpow]; linarith)⟩

private lemma ideal_div_principal (𝔞 : (Ideal (𝓞 K))⁰) {α : (𝔞 : Ideal (𝓞 K))}
    (hα : (α : 𝓞 K) ≠ 0) :
    ∃! I : (Ideal (𝓞 K))⁰, (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(α : 𝓞 K)} := by
  have hle : Ideal.span {(α : 𝓞 K)} ≤ (𝔞 : Ideal (𝓞 K)) :=
    Submodule.span_singleton_le_iff_mem _ _ |>.mpr α.property
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ_ne : J ≠ ⊥ := by
    intro hbot; rw [hbot, Submodule.mul_bot] at hJ
    exact hα (Ideal.span_singleton_eq_bot.mp hJ)
  refine ⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ_ne⟩, ?_, ?_⟩
  · dsimp only; rw [mul_comm, ← hJ]
  · intro I' hI'
    apply Subtype.ext
    have hmul : (𝔞 : Ideal (𝓞 K)) * (I' : Ideal (𝓞 K)) = (𝔞 : Ideal (𝓞 K)) * J := by
      rw [mul_comm, hI', ← hJ]
    have h𝔞_ne : (𝔞 : Ideal (𝓞 K)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.property
    exact mul_left_cancel₀ h𝔞_ne hmul

private lemma ideal_absNorm_of_mul_eq_span (𝔞 I : (Ideal (𝓞 K))⁰) {α : 𝓞 K}
    (hmul : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {α}) :
    Ideal.absNorm (I : Ideal (𝓞 K)) * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) =
      (Algebra.norm ℤ α).natAbs := by
  rw [← map_mul, hmul, Ideal.absNorm_span_singleton]

private lemma classGroup_mk0_of_mul_eq_span {A : ClassGroup (𝓞 K)} (𝔞 I : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹) {α : 𝓞 K}
    (hmul : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {α}) :
    ClassGroup.mk0 I = A := by
  have hprod : ClassGroup.mk0 (I * 𝔞) = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨α, by simpa using hmul⟩⟩
  rw [map_mul, h𝔞] at hprod
  exact eq_of_mul_inv_eq_one hprod

private lemma exists_pos_gen_in_ideal_of_mk0_eq (ι : K →+* ℝ) {A : ClassGroup (𝓞 K)}
    (𝔞 I : (Ideal (𝓞 K))⁰) (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹) (hI : ClassGroup.mk0 I = A) :
    ∃ β : (𝔞 : Ideal (𝓞 K)), 0 < ι ((β : 𝓞 K) : K) ∧
      (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(β : 𝓞 K)} := by
  have hprod : ClassGroup.mk0 (I * 𝔞) = 1 := by rw [map_mul, hI, h𝔞, mul_inv_cancel]
  obtain ⟨⟨α, hα⟩⟩ := (ClassGroup.mk0_eq_one_iff _).mp hprod
  have hspan : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {α} := by
    simpa [Submodule.span_singleton_eq_span_singleton] using hα
  have hle : Ideal.span {α} ≤ (𝔞 : Ideal (𝓞 K)) := by
    have hmul : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) ≤ (𝔞 : Ideal (𝓞 K)) := Ideal.mul_le_right
    rwa [hspan] at hmul
  have hα_mem : α ∈ (𝔞 : Ideal (𝓞 K)) := hle (Ideal.subset_span (Set.mem_singleton α))
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hspan
    exact mem_nonZeroDivisors_iff_ne_zero.mp (I * 𝔞).property hspan
  have hα_emb_ne : ι (α : K) ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hα_ne)
  rcases lt_or_gt_of_ne hα_emb_ne with hlt | hgt
  · refine ⟨⟨-α, (𝔞 : Ideal (𝓞 K)).neg_mem hα_mem⟩, by simp [hlt], ?_⟩
    simpa [Ideal.span_singleton_neg] using hspan
  · exact ⟨⟨α, hα_mem⟩, hgt, hspan⟩

private noncomputable def quadFDToIdeal {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} (𝔞 : (Ideal (𝓞 K))⁰) {σ₂ : ℤˣ} {u₀ : (𝔞 : Ideal (𝓞 K))}
    (x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀) : (Ideal (𝓞 K))⁰ :=
  Classical.choose (ideal_div_principal 𝔞 (α := x.val) (fun h0 ↦ by
    have := x.inQuad.emb_pos; simp [h0] at this))

private lemma quadFDToIdeal_spec {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} (𝔞 : (Ideal (𝓞 K))⁰) {σ₂ : ℤˣ} {u₀ : (𝔞 : Ideal (𝓞 K))}
    (x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀) :
    (quadFDToIdeal 𝔞 x : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(x.val : 𝓞 K)} :=
  (Classical.choose_spec (ideal_div_principal 𝔞 (α := x.val) (fun h0 ↦ by
    have := x.inQuad.emb_pos; simp [h0] at this))).1

private lemma quadFDToIdeal_eq_of_mul_eq_span {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} (𝔞 : (Ideal (𝓞 K))⁰) {σ₂ : ℤˣ} {u₀ : (𝔞 : Ideal (𝓞 K))}
    (x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀) (I : (Ideal (𝓞 K))⁰)
    (hspan : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(x.val : 𝓞 K)}) :
    quadFDToIdeal 𝔞 x = I :=
  ((Classical.choose_spec (ideal_div_principal 𝔞 (α := x.val) (fun h0 ↦ by
    have := x.inQuad.emb_pos; simp [h0] at this))).2 I hspan).symm

private lemma quadFD_eq_of_mul_posFundUnit_zpow {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) {𝔞 : Ideal (𝓞 K)} {σ₂ : ℤˣ} {u₀ : 𝔞}
    (hu₀ : inQuad hK ι σ₂ ((u₀ : 𝓞 K) : K)) {x₁ x₂ : quadFD hK ι ε 𝔞 σ₂ u₀}
    {u : (𝓞 K)ˣ} (hu : (x₁.val : 𝓞 K) * (u : 𝓞 K) = (x₂.val : 𝓞 K)) {m : ℤ}
    (hu_eq : u = posFundUnit ε ^ m) : x₁ = x₂ := by
  obtain ⟨k₀, _, huniq⟩ := existsUnique_posFundUnit_mem_quadFD hK ι hε_pos hu₀ x₁.inQuad
  have hm0 : m = 0 := by
    have h1 : m = k₀ := huniq m <| by
      have hy : ((posFundUnit ε ^ m : (𝓞 K)ˣ) : 𝓞 K) * (x₁.val : 𝓞 K) = (x₂.val : 𝓞 K) := by
        rw [← hu_eq, mul_comm]; exact hu
      simpa only [hy] using x₂.property
    have h0 : 0 = k₀ := huniq 0 <| by
      have hy : ((posFundUnit ε ^ (0 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) * (x₁.val : 𝓞 K) = (x₁.val : 𝓞 K) := by
        simp
      simpa only [hy] using x₁.property
    exact h1.trans h0.symm
  rw [hm0, zpow_zero] at hu_eq
  apply Subtype.ext; apply Subtype.ext
  simpa [hu_eq] using hu

private lemma not_unit_neg_zpow_of_inQuad {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) {𝔞 : Ideal (𝓞 K)} {σ₂ : ℤˣ} {u₀ : 𝔞}
    {x₁ x₂ : quadFD hK ι ε 𝔞 σ₂ u₀} {u : (𝓞 K)ˣ}
    (hu : (x₁.val : 𝓞 K) * (u : 𝓞 K) = (x₂.val : 𝓞 K)) {k : ℤ} (hk : u = -(ε ^ k)) : False := by
  have h1 := x₁.inQuad.emb_pos
  have h2 := x₂.inQuad.emb_pos
  have hmul : ι ((x₁.val : 𝓞 K) : K) * ι ((u : 𝓞 K) : K) = ι ((x₂.val : 𝓞 K) : K) := by
    simpa [map_mul] using congrArg (fun z : 𝓞 K ↦ ι (z : K)) hu
  have hu_neg : ι ((u : 𝓞 K) : K) < 0 := by
    rw [hk]
    have hcoe : (((-(ε ^ k) : (𝓞 K)ˣ) : 𝓞 K) : K) = -(((ε : 𝓞 K) : K) ^ k) := by
      rw [← coe_unit_zpow]; push_cast; rfl
    rw [hcoe, map_neg, map_zpow₀]
    have hpos : 0 < ι ((ε : 𝓞 K) : K) ^ k := zpow_pos (by linarith) k
    linarith
  nlinarith

private lemma lift_to_quadFD_of_inQuad {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (𝔞 I : (Ideal (𝓞 K))⁰)
    {n : ℕ} (hIn : Ideal.absNorm (I : Ideal (𝓞 K)) = n) {σ₂ : ℤˣ}
    {u₀ : (𝔞 : Ideal (𝓞 K))} (hu₀ : inQuad hK ι σ₂ ((u₀ : 𝓞 K) : K))
    {γ : (𝔞 : Ideal (𝓞 K))} (hγ_quad : inQuad hK ι σ₂ ((γ : 𝓞 K) : K))
    (hγ_span : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(γ : 𝓞 K)}) :
    ∃ x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀,
      (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) ∧
        quadFDToIdeal 𝔞 x = I := by
  obtain ⟨k, hk, _⟩ := existsUnique_posFundUnit_mem_quadFD hK ι hε_pos hu₀ hγ_quad
  let x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀ :=
    ⟨⟨((posFundUnit ε ^ k : (𝓞 K)ˣ) : 𝓞 K) * (γ : 𝓞 K), Ideal.mul_mem_left _ _ γ.property⟩, hk⟩
  have hx_span : (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(x.val : 𝓞 K)} := by
    rw [hγ_span]
    exact (Ideal.span_singleton_mul_left_unit (posFundUnit ε ^ k).isUnit (γ : 𝓞 K)).symm
  have hx_norm : (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
      n * Ideal.absNorm (𝔞 : Ideal (𝓞 K)) := by
    rw [← hIn, ← ideal_absNorm_of_mul_eq_span 𝔞 I hx_span]
  exact ⟨x, hx_norm, quadFDToIdeal_eq_of_mul_eq_span 𝔞 x I hx_span⟩

private noncomputable def quadFDToFiber {hK : Module.finrank ℚ K = 2} {ι : K →+* ℝ}
    {ε : (𝓞 K)ˣ} {A : ClassGroup (𝓞 K)} (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹) {σ₂ : ℤˣ} {u₀ : (𝔞 : Ideal (𝓞 K))} {n : ℕ}
    (x : {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀ //
      (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
        n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))}) :
    {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = n} :=
  ⟨quadFDToIdeal 𝔞 x.val,
    classGroup_mk0_of_mul_eq_span 𝔞 (quadFDToIdeal 𝔞 x.val) h𝔞 (quadFDToIdeal_spec 𝔞 x.val),
    Nat.eq_of_mul_eq_mul_right (ideal_absNorm_pos 𝔞)
      ((ideal_absNorm_of_mul_eq_span 𝔞 (quadFDToIdeal 𝔞 x.val)
        (quadFDToIdeal_spec 𝔞 x.val)).trans x.property)⟩

private lemma quadFDToIdeal_inj_negNorm (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = -1)
    (𝔞 : (Ideal (𝓞 K))⁰) {w₀ : (𝔞 : Ideal (𝓞 K))}
    (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K))
    (x₁ x₂ : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀)
    (hI : quadFDToIdeal 𝔞 x₁ = quadFDToIdeal 𝔞 x₂) : x₁ = x₂ := by
  have hpos_unit : posFundUnit ε = ε * ε := posFundUnit_of_norm_eq_neg_one hNε
  have hspan : Ideal.span {(x₁.val : 𝓞 K)} = Ideal.span {(x₂.val : 𝓞 K)} := by
    rw [← quadFDToIdeal_spec 𝔞 x₁, ← quadFDToIdeal_spec 𝔞 x₂, hI]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  obtain ⟨k, hk | hk⟩ := unit_eq_pm_zpow ι hε u
  · have hsign1 : 0 < ι ((u : 𝓞 K) : K) := by
      have h1 := x₁.inQuad.emb_pos; have h2 := x₂.inQuad.emb_pos
      have hmul : ι ((x₁.val : 𝓞 K) : K) * ι ((u : 𝓞 K) : K) = ι ((x₂.val : 𝓞 K) : K) := by
        simpa [map_mul] using congrArg (fun z : 𝓞 K ↦ ι (z : K)) hu
      nlinarith
    have hsign2 : 0 < conjEmb hK ι ((u : 𝓞 K) : K) := by
      have h1 : 0 < conjEmb hK ι ((x₁.val : 𝓞 K) : K) := by
        simpa using x₁.inQuad.conjEmb_mul_pos
      have h2 : 0 < conjEmb hK ι ((x₂.val : 𝓞 K) : K) := by
        simpa using x₂.inQuad.conjEmb_mul_pos
      have hmul : conjEmb hK ι ((x₁.val : 𝓞 K) : K) * conjEmb hK ι ((u : 𝓞 K) : K) =
          conjEmb hK ι ((x₂.val : 𝓞 K) : K) := by
        simpa [map_mul] using congrArg (fun z : 𝓞 K ↦ conjEmb hK ι (z : K)) hu
      nlinarith
    have hnorm_u : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
      have hpos : (0 : ℝ) < (Algebra.norm ℚ ((u : 𝓞 K) : K) : ℝ) := by
        rw [← emb_mul_conjEmb_ratCast hK ι]; exact mul_pos hsign1 hsign2
      have hposZ : (0 : ℤ) < Algebra.norm ℤ (u : 𝓞 K) := by
        rw [← Algebra.coe_norm_int, Rat.cast_intCast] at hpos; exact_mod_cast hpos
      rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h | h <;> omega
    have heven : ∃ m : ℤ, k = 2 * m := by
      have hpow : ((-1 : ℚ) ^ k) = 1 := by
        have h1 := norm_unit_zpow ε k
        rw [← hk, hnorm_u, hNε] at h1
        simpa using h1.symm
      have hpowZ : ((-1 : ℤ) ^ k.natAbs) = 1 := by
        have h2 : ((-1 : ℚ) ^ k.natAbs) = 1 := by
          rcases Int.natAbs_eq k with h | h
          · rw [h, zpow_natCast] at hpow; exact hpow
          · rw [h, zpow_neg, zpow_natCast] at hpow; exact inv_eq_one.mp hpow
        exact_mod_cast h2
      rcases Nat.even_or_odd k.natAbs with he | ho
      · obtain ⟨r, hr⟩ := he
        rcases Int.natAbs_eq k with h | h
        · exact ⟨r, by omega⟩
        · exact ⟨-r, by omega⟩
      · rw [ho.neg_one_pow] at hpowZ; omega
    obtain ⟨m, hm⟩ := heven
    have hu_eq : u = posFundUnit ε ^ m := by
      rw [hk, hm, hpos_unit, ← sq, ← zpow_natCast, ← zpow_mul]; rfl
    exact quadFD_eq_of_mul_posFundUnit_zpow hε_pos hw₀ hu hu_eq
  · exact absurd hk (fun h ↦ not_unit_neg_zpow_of_inQuad hε_pos hu h)

private lemma quadFDToIdeal_inj_posNorm (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = 1)
    (𝔞 : (Ideal (𝓞 K))⁰) {σ₂ : ℤˣ} {u₀ : (𝔞 : Ideal (𝓞 K))}
    (hu₀ : inQuad hK ι σ₂ ((u₀ : 𝓞 K) : K))
    (x₁ x₂ : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) σ₂ u₀)
    (hI : quadFDToIdeal 𝔞 x₁ = quadFDToIdeal 𝔞 x₂) : x₁ = x₂ := by
  have hpos_unit : posFundUnit ε = ε := posFundUnit_of_norm_eq_one hNε
  have hspan : Ideal.span {(x₁.val : 𝓞 K)} = Ideal.span {(x₂.val : 𝓞 K)} := by
    rw [← quadFDToIdeal_spec 𝔞 x₁, ← quadFDToIdeal_spec 𝔞 x₂, hI]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  obtain ⟨k, hk | hk⟩ := unit_eq_pm_zpow ι hε u
  · exact quadFD_eq_of_mul_posFundUnit_zpow hε_pos hu₀ hu (by rw [hk, hpos_unit])
  · exact absurd hk (fun h ↦ not_unit_neg_zpow_of_inQuad hε_pos hu h)

private lemma quadFDToIdeal_disj_posNorm (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hNε : Algebra.norm ℤ (ε : 𝓞 K) = 1) (𝔞 : (Ideal (𝓞 K))⁰)
    {w₀ v₀ : (𝔞 : Ideal (𝓞 K))}
    (x₁ : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀)
    (x₂ : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) (-1) v₀) :
    quadFDToIdeal 𝔞 x₁ ≠ quadFDToIdeal 𝔞 x₂ := by
  intro hI
  have hspan : Ideal.span {(x₁.val : 𝓞 K)} = Ideal.span {(x₂.val : 𝓞 K)} := by
    rw [← quadFDToIdeal_spec 𝔞 x₁, ← quadFDToIdeal_spec 𝔞 x₂, hI]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hnorm_u : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
    obtain ⟨k, hk | hk⟩ := unit_eq_pm_zpow ι hε u
    · rw [hk]
      have h1 : (Algebra.norm ℤ ((ε ^ k : (𝓞 K)ˣ) : 𝓞 K) : ℚ) = 1 := by
        rw [norm_unit_zpow, hNε, Int.cast_one, one_zpow]
      exact_mod_cast h1
    · rw [hk]
      have hneg_norm : Algebra.norm ℤ ((-1 : 𝓞 K)) = 1 := by
        have hmul := emb_mul_conjEmb_ratCast hK ι (((-1 : 𝓞 K) : K))
        rw [← Algebra.coe_norm_int, Rat.cast_intCast] at hmul
        simp only [map_neg, map_one, neg_mul_neg, one_mul] at hmul
        exact_mod_cast hmul.symm
      have h1 : ((-(ε ^ k) : (𝓞 K)ˣ) : 𝓞 K) = (-1 : 𝓞 K) * ((ε ^ k : (𝓞 K)ˣ) : 𝓞 K) := by
        simp
      rw [h1, map_mul, hneg_norm, one_mul]
      have h2 : (Algebra.norm ℤ ((ε ^ k : (𝓞 K)ˣ) : 𝓞 K) : ℚ) = 1 := by
        rw [norm_unit_zpow, hNε, Int.cast_one, one_zpow]
      exact_mod_cast h2
  have hN1 : 0 < (Algebra.norm ℚ ((x₁.val : 𝓞 K) : K) : ℝ) := by
    rw [← emb_mul_conjEmb_ratCast hK ι]
    have h2 : 0 < conjEmb hK ι ((x₁.val : 𝓞 K) : K) := by simpa using x₁.inQuad.conjEmb_mul_pos
    exact mul_pos x₁.inQuad.emb_pos h2
  have hN2 : (Algebra.norm ℚ ((x₂.val : 𝓞 K) : K) : ℝ) < 0 := by
    rw [← emb_mul_conjEmb_ratCast hK ι]
    have h1 := x₂.inQuad.emb_pos
    have h2 : conjEmb hK ι ((x₂.val : 𝓞 K) : K) < 0 := by
      have := x₂.inQuad.conjEmb_mul_pos
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at this
      linarith
    nlinarith
  have hNeq : Algebra.norm ℚ ((x₁.val : 𝓞 K) : K) = Algebra.norm ℚ ((x₂.val : 𝓞 K) : K) := by
    have := congrArg (fun z : 𝓞 K ↦ Algebra.norm ℤ z) hu
    rw [map_mul, hnorm_u, mul_one] at this
    rw [← Algebra.coe_norm_int, ← Algebra.coe_norm_int, this]
  rw [hNeq] at hN1; linarith

/-- Norm-fiber ideal bijection when $N(\varepsilon) = -1$: ideals in class $A$ of norm $n$
biject with elements of the $(+, +)$-quadrant fundamental domain of norm
$n \cdot \mathrm{Nm}(\mathfrak{a})$. -/
noncomputable def idealFiberEquivNegNorm (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = -1)
    {A : ClassGroup (𝓞 K)} {𝔞 : (Ideal (𝓞 K))⁰} (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    {w₀ : (𝔞 : Ideal (𝓞 K))} (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K)) (n : ℕ) :
    {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
      {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ //
        (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} := by
  have hε₂_neg : conjEmb hK ι ((ε : 𝓞 K) : K) < 0 := by
    have hmul := emb_mul_conjEmb_ratCast hK ι ((ε : 𝓞 K) : K)
    rw [← Algebra.coe_norm_int, hNε] at hmul
    simp only [Int.cast_neg, Int.cast_one, Rat.cast_neg, Rat.cast_one] at hmul
    nlinarith
  refine (Equiv.ofBijective (quadFDToFiber 𝔞 h𝔞) ⟨?_, ?_⟩).symm
  · intro x₁ x₂ heq
    exact Subtype.ext
      (quadFDToIdeal_inj_negNorm hK ι hε hε_pos hNε 𝔞 hw₀ x₁.val x₂.val (Subtype.ext_iff.mp heq))
  · intro ⟨I, hIA, hIn⟩
    obtain ⟨β, hβ_pos, hβ_span⟩ := exists_pos_gen_in_ideal_of_mk0_eq ι 𝔞 I h𝔞 hIA
    have hβ₂_ne : conjEmb hK ι ((β : 𝓞 K) : K) ≠ 0 :=
      (map_ne_zero_iff (conjEmb hK ι) (conjEmb hK ι).injective).mpr
        (RingOfIntegers.coe_ne_zero_iff.mpr fun h0 ↦ by simp [h0] at hβ_pos)
    obtain ⟨γ, hγ_quad, hγ_span⟩ : ∃ γ : (𝔞 : Ideal (𝓞 K)),
        inQuad hK ι 1 ((γ : 𝓞 K) : K) ∧
          (I : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) = Ideal.span {(γ : 𝓞 K)} := by
      rcases lt_or_gt_of_ne hβ₂_ne with hlt | hgt
      · refine ⟨⟨(ε : 𝓞 K) * (β : 𝓞 K), Ideal.mul_mem_left _ _ β.property⟩,
          (inQuad_iff hK ι 1 _).mpr ⟨?_, ?_⟩, ?_⟩
        · simp only [map_mul]; exact mul_pos (by linarith) hβ_pos
        · simp only [Units.val_one, Int.cast_one, one_mul, map_mul]; nlinarith
        · rw [hβ_span]
          exact (Ideal.span_singleton_mul_left_unit ε.isUnit (β : 𝓞 K)).symm
      · exact ⟨β, (inQuad_iff hK ι 1 _).mpr ⟨hβ_pos, by simpa using hgt⟩, hβ_span⟩
    obtain ⟨x, hx_norm, hx_ideal⟩ :=
      lift_to_quadFD_of_inQuad hε_pos 𝔞 I hIn hw₀ hγ_quad hγ_span
    exact ⟨⟨x, hx_norm⟩, Subtype.ext hx_ideal⟩

lemma idealFiberEquivNegNorm_symm_mul_eq_span (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = -1)
    {A : ClassGroup (𝓞 K)} {𝔞 : (Ideal (𝓞 K))⁰} (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    {w₀ : (𝔞 : Ideal (𝓞 K))} (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K)) (n : ℕ)
    (x : {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ //
      (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
        n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))}) :
    (((idealFiberEquivNegNorm hK ι hε hε_pos hNε h𝔞 hw₀ n).symm x).val : Ideal (𝓞 K)) *
        (𝔞 : Ideal (𝓞 K)) =
      Ideal.span {((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)} :=
  quadFDToIdeal_spec 𝔞 x.val

lemma idealFiberEquivNegNorm_apply_mul_eq_span (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = -1)
    {A : ClassGroup (𝓞 K)} {𝔞 : (Ideal (𝓞 K))⁰} (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    {w₀ : (𝔞 : Ideal (𝓞 K))} (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K)) (n : ℕ)
    (I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = n}) :
    (I.val : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) =
      Ideal.span {((((idealFiberEquivNegNorm hK ι hε hε_pos hNε h𝔞 hw₀ n I).val :
        (𝔞 : Ideal (𝓞 K))) : 𝓞 K))} := by
  have h := idealFiberEquivNegNorm_symm_mul_eq_span hK ι hε hε_pos hNε h𝔞 hw₀ n
    (idealFiberEquivNegNorm hK ι hε hε_pos hNε h𝔞 hw₀ n I)
  rwa [Equiv.symm_apply_apply] at h

/-- Norm-fiber ideal bijection when $N(\varepsilon) = +1$: ideals in class $A$ of norm $n$ biject
with the disjoint union of the $(+, +)$ and $(+, -)$ fundamental-domain norm fibers. -/
noncomputable def idealFiberEquivPosNorm (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = 1)
    {A : ClassGroup (𝓞 K)} {𝔞 : (Ideal (𝓞 K))⁰} (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    {w₀ v₀ : (𝔞 : Ideal (𝓞 K))} (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K))
    (hv₀ : inQuad hK ι (-1) ((v₀ : 𝓞 K) : K)) (n : ℕ) :
    {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
      {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ //
        (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} ⊕
      {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) (-1) v₀ //
        (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
          n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} := by
  refine (Equiv.ofBijective (Sum.elim (quadFDToFiber 𝔞 h𝔞) (quadFDToFiber 𝔞 h𝔞)) ⟨?_, ?_⟩).symm
  · intro s₁ s₂ heq
    rcases s₁ with x₁ | x₁ <;> rcases s₂ with x₂ | x₂
    · exact congrArg Sum.inl (Subtype.ext
        (quadFDToIdeal_inj_posNorm hK ι hε hε_pos hNε 𝔞 hw₀ x₁.val x₂.val (Subtype.ext_iff.mp heq)))
    · exact absurd (Subtype.ext_iff.mp heq) (quadFDToIdeal_disj_posNorm hK ι hε hNε 𝔞 x₁.val x₂.val)
    · exact absurd (Subtype.ext_iff.mp heq).symm
        (quadFDToIdeal_disj_posNorm hK ι hε hNε 𝔞 x₂.val x₁.val)
    · exact congrArg Sum.inr (Subtype.ext
        (quadFDToIdeal_inj_posNorm hK ι hε hε_pos hNε 𝔞 hv₀ x₁.val x₂.val (Subtype.ext_iff.mp heq)))
  · intro ⟨I, hIA, hIn⟩
    obtain ⟨β, hβ_pos, hβ_span⟩ := exists_pos_gen_in_ideal_of_mk0_eq ι 𝔞 I h𝔞 hIA
    have hβ₂_ne : conjEmb hK ι ((β : 𝓞 K) : K) ≠ 0 :=
      (map_ne_zero_iff (conjEmb hK ι) (conjEmb hK ι).injective).mpr
        (RingOfIntegers.coe_ne_zero_iff.mpr fun h0 ↦ by simp [h0] at hβ_pos)
    rcases lt_or_gt_of_ne hβ₂_ne with hlt | hgt
    · have hquad : inQuad hK ι (-1) ((β : 𝓞 K) : K) :=
        (inQuad_iff hK ι (-1) _).mpr ⟨hβ_pos, by
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
          linarith⟩
      obtain ⟨x, hx_norm, hx_ideal⟩ :=
        lift_to_quadFD_of_inQuad hε_pos 𝔞 I hIn hv₀ hquad hβ_span
      exact ⟨Sum.inr ⟨x, hx_norm⟩, Subtype.ext hx_ideal⟩
    · have hquad : inQuad hK ι 1 ((β : 𝓞 K) : K) :=
        (inQuad_iff hK ι 1 _).mpr ⟨hβ_pos, by
          simp only [Units.val_one, Int.cast_one, one_mul]; exact hgt⟩
      obtain ⟨x, hx_norm, hx_ideal⟩ :=
        lift_to_quadFD_of_inQuad hε_pos 𝔞 I hIn hw₀ hquad hβ_span
      exact ⟨Sum.inl ⟨x, hx_norm⟩, Subtype.ext hx_ideal⟩

lemma idealFiberEquivPosNorm_symm_inl_mul_eq_span (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = 1)
    {A : ClassGroup (𝓞 K)} {𝔞 : (Ideal (𝓞 K))⁰} (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    {w₀ v₀ : (𝔞 : Ideal (𝓞 K))} (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K))
    (hv₀ : inQuad hK ι (-1) ((v₀ : 𝓞 K) : K)) (n : ℕ)
    (x : {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) 1 w₀ //
      (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
        n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))}) :
    (((idealFiberEquivPosNorm hK ι hε hε_pos hNε h𝔞 hw₀ hv₀ n).symm (Sum.inl x)).val :
        Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) =
      Ideal.span {((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)} :=
  quadFDToIdeal_spec 𝔞 x.val

lemma idealFiberEquivPosNorm_symm_inr_mul_eq_span (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = 1)
    {A : ClassGroup (𝓞 K)} {𝔞 : (Ideal (𝓞 K))⁰} (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    {w₀ v₀ : (𝔞 : Ideal (𝓞 K))} (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K))
    (hv₀ : inQuad hK ι (-1) ((v₀ : 𝓞 K) : K)) (n : ℕ)
    (x : {x : quadFD hK ι ε (𝔞 : Ideal (𝓞 K)) (-1) v₀ //
      (Algebra.norm ℤ ((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)).natAbs =
        n * Ideal.absNorm (𝔞 : Ideal (𝓞 K))}) :
    (((idealFiberEquivPosNorm hK ι hε hε_pos hNε h𝔞 hw₀ hv₀ n).symm (Sum.inr x)).val :
        Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) =
      Ideal.span {((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)} :=
  quadFDToIdeal_spec 𝔞 x.val

lemma idealFiberEquivPosNorm_apply_mul_eq_span (hK : Module.finrank ℚ K = 2) (ι : K →+* ℝ)
    {ε : (𝓞 K)ˣ} (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_pos : 1 < ι ((ε : 𝓞 K) : K)) (hNε : Algebra.norm ℤ (ε : 𝓞 K) = 1)
    {A : ClassGroup (𝓞 K)} {𝔞 : (Ideal (𝓞 K))⁰} (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    {w₀ v₀ : (𝔞 : Ideal (𝓞 K))} (hw₀ : inQuad hK ι 1 ((w₀ : 𝓞 K) : K))
    (hv₀ : inQuad hK ι (-1) ((v₀ : 𝓞 K) : K)) (n : ℕ)
    (I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = A ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = n}) :
    (I.val : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)) =
      match idealFiberEquivPosNorm hK ι hε hε_pos hNε h𝔞 hw₀ hv₀ n I with
      | Sum.inl x => Ideal.span {((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)}
      | Sum.inr x => Ideal.span {((x.val : (𝔞 : Ideal (𝓞 K))) : 𝓞 K)} := by
  cases h : idealFiberEquivPosNorm hK ι hε hε_pos hNε h𝔞 hw₀ hv₀ n I with
  | inl x =>
    have hsymm := idealFiberEquivPosNorm_symm_inl_mul_eq_span hK ι hε hε_pos hNε h𝔞 hw₀ hv₀ n x
    rw [← h, Equiv.symm_apply_apply] at hsymm
    exact hsymm
  | inr x =>
    have hsymm := idealFiberEquivPosNorm_symm_inr_mul_eq_span hK ι hε hε_pos hNε h𝔞 hw₀ hv₀ n x
    rw [← h, Equiv.symm_apply_apply] at hsymm
    exact hsymm

end UnitGroupAndFD

end PaperLib.NumberTheory
