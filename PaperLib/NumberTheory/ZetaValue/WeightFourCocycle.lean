/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.NumberTheory.GaussSum.HigherDedekindSum

import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
import PaperLib.NumberTheory.GaussSum.WeightFourReciprocity
import PaperLib.NumberTheory.ZetaValue.ShintaniConeZeta

/-!
# The Weight-$4$ Eisenstein $\mathrm{GL}_2(\mathbb{Z})$ $1$-Cocycle and Telescoping Identity

This module introduces the type `PaperLib.NumberTheory.BinaryQuadForm R` of binary quadratic forms
$A x^2 + B x y + C y^2$ equipped with its `AddCommGroup`, `Module R`, and left
`DistribMulAction (GL (Fin 2) ℤ)` structure, constructs the explicit rational weight-$4$
Eisenstein $1$-cocycle $\psi_{\mathrm{GL}_2}(M, Q) \in \mathbb{Q}$ on
$\mathrm{GL}_2(\mathbb{Z}) \times \mathrm{BinaryQuadForm}(\mathbb{Q})$, and establishes its
closed-cycle telescoping identity into Shintani $s = -1$ cone values.

## Main definitions

- `PaperLib.NumberTheory.BinaryQuadForm`: binary quadratic form $A x^2 + B x y + C y^2$ over a
  ring `R`, with `AddCommGroup`, `Module R`, and left `DistribMulAction (GL (Fin 2) ℤ)` instances.
- `PaperLib.NumberTheory.matT`, `PaperLib.NumberTheory.matS`, `PaperLib.NumberTheory.matJ`,
  `PaperLib.NumberTheory.matE`, `PaperLib.NumberTheory.listProdMatE`: standard generators and
  cone-step matrix products in `GL (Fin 2) ℤ`.
- `PaperLib.NumberTheory.quadFormAct`: left action of `GL (Fin 2) ℤ` on `BinaryQuadForm R`.
- `PaperLib.NumberTheory.weightFourCocycle`: closed-form weight-$4$ Eisenstein $1$-cocycle
  $\psi_{\mathrm{GL}_2}(M, Q) \in \mathbb{Q}$.
- `PaperLib.NumberTheory.BinaryQuadForm.shintaniNegOne`: Shintani cone special value at $s = -1$
  attached to a rational binary quadratic form.
- `PaperLib.NumberTheory.coboundaryH`: rational coboundary potential telescoping the cone steps.

## Main results

- `PaperLib.NumberTheory.weightFourCocycle_mul`: full $\mathrm{GL}_2(\mathbb{Z})$ $1$-cocycle law
  $\psi_{\mathrm{GL}_2}(M_1 M_2, Q) = \psi_{\mathrm{GL}_2}(M_1, M_2 \cdot Q) +
    (\det M_1)\,\psi_{\mathrm{GL}_2}(M_2, Q)$.
- `PaperLib.NumberTheory.weightFourCocycle_conj_of_eigen`: basis-change conjugation invariance on
  eigenforms.
- `PaperLib.NumberTheory.weightFourCocycle_sq_of_det_neg_one`: squaring identity for norm-$-1$
  units.
- `PaperLib.NumberTheory.weightFourCocycle_eigen_collapse`: algebraic collapse of
  $\psi_{\mathrm{GL}_2}(M, Q)$ on eigenforms into H. Lang's Dedekind-sum bracket.
- `PaperLib.NumberTheory.weightFourCocycle_listProdMatE_closed`: telescoping evaluation of
  $\psi_{\mathrm{GL}_2}(\prod_i E_{n_i}, Q_0) = -120 \sum_i Q_i.\mathrm{shintaniNegOne}$ along
  any closed unimodular cone chain.

## References

- H. Lang, *Über eine Gattung elementar-arithmetischer Klasseninvarianten reell-quadratischer
  Zahlkörper*, Journal für die reine und angewandte Mathematik **233** (1968), 123–175,
  DOI: `10.1515/crll.1968.233.123`.
- T. Shintani, *On evaluation of zeta functions of totally real algebraic number fields at
  non-positive integers*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. **23** (1976), 393–417,
  DOI: `10.15083/00039702`, zbMATH: `0349.12007`.
- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, DOI: `10.5169/seals-48175`,
  zbMATH: `0334.12021`.
- R. Sczech, *Eisenstein cocycles for $\mathrm{GL}_2(\mathbb{Q})$ and values of $L$-functions in
  real quadratic fields*, Commentarii Mathematici Helvetici **67** (1992), no. 3, 363–382,
  DOI: `10.1007/bf02566508`.
-/

public section

namespace PaperLib.NumberTheory

/-! ### 1. Binary Quadratic Forms, $\mathrm{GL}_2(\mathbb{Z})$ Generators, and Left Action -/

section BinaryQuadFormSection

/-- A binary quadratic form $a x^2 + b x y + c y^2$ over a ring `R`. -/
@[ext]
structure BinaryQuadForm (R : Type*) where
  /-- Leading coefficient ($x^2$). -/
  a : R
  /-- Cross coefficient ($x y$). -/
  b : R
  /-- Trailing coefficient ($y^2$). -/
  c : R

namespace BinaryQuadForm

section AddCommGroup

variable {R : Type*} [AddCommGroup R]

instance : Zero (BinaryQuadForm R) := ⟨⟨0, 0, 0⟩⟩
instance : Add (BinaryQuadForm R) := ⟨fun Q₁ Q₂ ↦ ⟨Q₁.a + Q₂.a, Q₁.b + Q₂.b, Q₁.c + Q₂.c⟩⟩
instance : Neg (BinaryQuadForm R) := ⟨fun Q ↦ ⟨-Q.a, -Q.b, -Q.c⟩⟩
instance : Sub (BinaryQuadForm R) := ⟨fun Q₁ Q₂ ↦ ⟨Q₁.a - Q₂.a, Q₁.b - Q₂.b, Q₁.c - Q₂.c⟩⟩

@[simp, grind =] lemma zero_a : (0 : BinaryQuadForm R).a = 0 := rfl
@[simp, grind =] lemma zero_b : (0 : BinaryQuadForm R).b = 0 := rfl
@[simp, grind =] lemma zero_c : (0 : BinaryQuadForm R).c = 0 := rfl
@[simp, grind =] lemma add_a (Q₁ Q₂ : BinaryQuadForm R) : (Q₁ + Q₂).a = Q₁.a + Q₂.a := rfl
@[simp, grind =] lemma add_b (Q₁ Q₂ : BinaryQuadForm R) : (Q₁ + Q₂).b = Q₁.b + Q₂.b := rfl
@[simp, grind =] lemma add_c (Q₁ Q₂ : BinaryQuadForm R) : (Q₁ + Q₂).c = Q₁.c + Q₂.c := rfl
@[simp, grind =] lemma neg_a (Q : BinaryQuadForm R) : (-Q).a = -Q.a := rfl
@[simp, grind =] lemma neg_b (Q : BinaryQuadForm R) : (-Q).b = -Q.b := rfl
@[simp, grind =] lemma neg_c (Q : BinaryQuadForm R) : (-Q).c = -Q.c := rfl
@[simp, grind =] lemma sub_a (Q₁ Q₂ : BinaryQuadForm R) : (Q₁ - Q₂).a = Q₁.a - Q₂.a := rfl
@[simp, grind =] lemma sub_b (Q₁ Q₂ : BinaryQuadForm R) : (Q₁ - Q₂).b = Q₁.b - Q₂.b := rfl
@[simp, grind =] lemma sub_c (Q₁ Q₂ : BinaryQuadForm R) : (Q₁ - Q₂).c = Q₁.c - Q₂.c := rfl

instance : AddCommGroup (BinaryQuadForm R) where
  add_assoc Q₁ Q₂ Q₃ := by ext <;> exact add_assoc _ _ _
  zero_add Q := by ext <;> exact zero_add _
  add_zero Q := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel Q := by ext <;> exact neg_add_cancel _
  add_comm Q₁ Q₂ := by ext <;> exact add_comm _ _
  sub_eq_add_neg Q₁ Q₂ := by ext <;> exact sub_eq_add_neg _ _

end AddCommGroup

section Module

variable {R : Type*} [CommRing R]

instance : SMul R (BinaryQuadForm R) := ⟨fun t Q ↦ ⟨t * Q.a, t * Q.b, t * Q.c⟩⟩

@[simp, grind =] lemma smul_a (t : R) (Q : BinaryQuadForm R) : (t • Q).a = t * Q.a := rfl
@[simp, grind =] lemma smul_b (t : R) (Q : BinaryQuadForm R) : (t • Q).b = t * Q.b := rfl
@[simp, grind =] lemma smul_c (t : R) (Q : BinaryQuadForm R) : (t • Q).c = t * Q.c := rfl

instance : Module R (BinaryQuadForm R) where
  one_smul Q := by ext <;> exact one_mul _
  mul_smul s t Q := by ext <;> exact mul_assoc _ _ _
  smul_zero t := by ext <;> exact mul_zero _
  smul_add t Q₁ Q₂ := by ext <;> exact mul_add _ _ _
  add_smul s t Q := by ext <;> exact add_mul _ _ _
  zero_smul Q := by ext <;> exact zero_mul _

end Module

end BinaryQuadForm

private lemma matMul_fin2 (A B : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gl_mul_apply (A B : GL (Fin 2) ℤ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j :=
  matMul_fin2 A.1 B.1 i j

private lemma gl_neg_apply (M : GL (Fin 2) ℤ) (i j : Fin 2) :
    (-M) i j = -M i j :=
  rfl

private lemma gl_det_val (M : GL (Fin 2) ℤ) :
    (M.det : ℤ) = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M.1

private lemma gl_det_neg (M : GL (Fin 2) ℤ) : (-M).det = M.det := by
  apply Units.ext
  rw [gl_det_val, gl_det_val]
  simp only [gl_neg_apply]
  ring

private lemma fin2_mul_eq_one {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = 1) (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = 0)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = 0) (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = 1) :
    A * B = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simpa

/-- Generator $T^k = \begin{pmatrix} 1 & k \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z})$. -/
def matT (k : ℤ) : GL (Fin 2) ℤ where
  val := ![![1, k], ![0, 1]]
  inv := ![![1, -k], ![0, 1]]
  val_inv := fin2_mul_eq_one (by simp) (by simp) (by simp) (by simp)
  inv_val := fin2_mul_eq_one (by simp) (by simp) (by simp) (by simp)

/-- Generator $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z})$. -/
def matS : GL (Fin 2) ℤ where
  val := ![![0, -1], ![1, 0]]
  inv := ![![0, 1], ![-1, 0]]
  val_inv := fin2_mul_eq_one (by simp) (by simp) (by simp) (by simp)
  inv_val := fin2_mul_eq_one (by simp) (by simp) (by simp) (by simp)

/-- Reflection generator
$J = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z})$. -/
def matJ : GL (Fin 2) ℤ where
  val := ![![1, 0], ![0, -1]]
  inv := ![![1, 0], ![0, -1]]
  val_inv := fin2_mul_eq_one (by simp) (by simp) (by simp) (by simp)
  inv_val := fin2_mul_eq_one (by simp) (by simp) (by simp) (by simp)

/-- Cone-step matrix
$E_n = \begin{pmatrix} n & -1 \\ 1 & 0 \end{pmatrix} = T^n S \in \mathrm{GL}_2(\mathbb{Z})$. -/
def matE (n : ℤ) : GL (Fin 2) ℤ where
  val := ![![n, -1], ![1, 0]]
  inv := ![![0, 1], ![-1, n]]
  val_inv := fin2_mul_eq_one (by simp) (by simp) (by simp) (by simp)
  inv_val := fin2_mul_eq_one (by simp) (by simp) (by simp) (by simp)

@[simp, grind =] lemma val_matT (k : ℤ) :
    (matT k : Matrix (Fin 2) (Fin 2) ℤ) = ![![1, k], ![0, 1]] := by
  rfl

@[simp, grind =] lemma val_matS :
    (matS : Matrix (Fin 2) (Fin 2) ℤ) = ![![0, -1], ![1, 0]] := by
  rfl

@[simp, grind =] lemma val_matJ :
    (matJ : Matrix (Fin 2) (Fin 2) ℤ) = ![![1, 0], ![0, -1]] := by
  rfl

@[simp, grind =] lemma val_matE (n : ℤ) :
    (matE n : Matrix (Fin 2) (Fin 2) ℤ) = ![![n, -1], ![1, 0]] := by
  rfl

lemma val_matE_inv (n : ℤ) :
    (((matE n)⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = ![![0, 1], ![-1, n]] := by
  rfl

@[simp, grind =] lemma det_matT (k : ℤ) : (matT k).det = 1 := by
  apply Units.ext; rw [gl_det_val]; simp [matT]

@[simp, grind =] lemma det_matS : matS.det = 1 := by
  apply Units.ext; rw [gl_det_val]; simp [matS]

@[simp, grind =] lemma det_matJ : matJ.det = -1 := by
  apply Units.ext; rw [gl_det_val]; simp [matJ]

@[simp, grind =] lemma det_matE (n : ℤ) : (matE n).det = 1 := by
  apply Units.ext; rw [gl_det_val]; simp [matE]

lemma matE_eq_matT_mul_matS (n : ℤ) : matE n = matT n * matS := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [gl_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [matE, matT, matS]

/-- Product of a finite list of cone-step matrices $E_{n_i}$ in `GL (Fin 2) ℤ`. -/
def listProdMatE (ns : List ℤ) : GL (Fin 2) ℤ :=
  (ns.map matE).prod

@[simp, grind =] lemma listProdMatE_nil : listProdMatE [] = 1 := by
  rfl

@[simp, grind =] lemma listProdMatE_cons (n : ℤ) (ns : List ℤ) :
    listProdMatE (n :: ns) = matE n * listProdMatE ns := by
  rfl

@[grind =] lemma listProdMatE_singleton (n : ℤ) :
    listProdMatE [n] = matE n := by
  simp [listProdMatE]

@[simp, grind =] lemma listProdMatE_append (ns₁ ns₂ : List ℤ) :
    listProdMatE (ns₁ ++ ns₂) = listProdMatE ns₁ * listProdMatE ns₂ := by
  simp [listProdMatE, List.map_append, List.prod_append]

@[simp, grind =] lemma det_listProdMatE (ns : List ℤ) : (listProdMatE ns).det = 1 := by
  induction ns with
  | nil => simp
  | cons n rest ih => simp [ih]

/-- Left action of `GL (Fin 2) ℤ` on binary quadratic forms over any commutative ring `R`:
$$M \cdot (A, B, C) = \bigl(A a^2 + B a b + C b^2,\; 2 A a c + B(a d + b c) + 2 C b d,\;
  A c^2 + B c d + C d^2\bigr).$$ -/
def quadFormAct {R : Type*} [CommRing R] (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm R) :
    BinaryQuadForm R :=
  let a : R := (M 0 0 : R)
  let b : R := (M 0 1 : R)
  let c : R := (M 1 0 : R)
  let d : R := (M 1 1 : R)
  ⟨Q.a * a ^ 2 + Q.b * a * b + Q.c * b ^ 2,
   2 * Q.a * a * c + Q.b * (a * d + b * c) + 2 * Q.c * b * d,
   Q.a * c ^ 2 + Q.b * c * d + Q.c * d ^ 2⟩

section QuadFormActLemmas

variable {R : Type*} [CommRing R]

lemma quadFormAct_a (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm R) :
    (quadFormAct M Q).a =
      Q.a * (M 0 0 : R) ^ 2 + Q.b * (M 0 0 : R) * (M 0 1 : R) + Q.c * (M 0 1 : R) ^ 2 := by
  rfl

lemma quadFormAct_b (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm R) :
    (quadFormAct M Q).b =
      2 * Q.a * (M 0 0 : R) * (M 1 0 : R) +
        Q.b * ((M 0 0 : R) * (M 1 1 : R) + (M 0 1 : R) * (M 1 0 : R)) +
        2 * Q.c * (M 0 1 : R) * (M 1 1 : R) := by
  rfl

lemma quadFormAct_c (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm R) :
    (quadFormAct M Q).c =
      Q.a * (M 1 0 : R) ^ 2 + Q.b * (M 1 0 : R) * (M 1 1 : R) + Q.c * (M 1 1 : R) ^ 2 := by
  rfl

@[simp, grind =] lemma quadFormAct_one (Q : BinaryQuadForm R) : quadFormAct 1 Q = Q := by
  ext <;> simp [quadFormAct_a, quadFormAct_b, quadFormAct_c]

lemma quadFormAct_mul (M₁ M₂ : GL (Fin 2) ℤ) (Q : BinaryQuadForm R) :
    quadFormAct (M₁ * M₂) Q = quadFormAct M₁ (quadFormAct M₂ Q) := by
  ext <;>
    simp only [quadFormAct_a, quadFormAct_b, quadFormAct_c, gl_mul_apply, Int.cast_add,
      Int.cast_mul] <;>
    ring

@[simp, grind =] lemma quadFormAct_neg_mat (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm R) :
    quadFormAct (-M) Q = quadFormAct M Q := by
  ext <;> simp only [quadFormAct_a, quadFormAct_b, quadFormAct_c, gl_neg_apply, Int.cast_neg] <;>
    ring

lemma quadFormAct_smul (M : GL (Fin 2) ℤ) (t : R) (Q : BinaryQuadForm R) :
    quadFormAct M (t • Q) = t • quadFormAct M Q := by
  ext <;> simp only [quadFormAct_a, quadFormAct_b, quadFormAct_c, BinaryQuadForm.smul_a,
    BinaryQuadForm.smul_b, BinaryQuadForm.smul_c] <;> ring

instance BinaryQuadForm.instDistribMulActionGL :
    DistribMulAction (GL (Fin 2) ℤ) (BinaryQuadForm R) where
  smul := quadFormAct
  one_smul := quadFormAct_one
  mul_smul := quadFormAct_mul
  smul_zero M := by
    change quadFormAct M 0 = 0
    ext <;> simp [quadFormAct_a, quadFormAct_b, quadFormAct_c]
  smul_add M Q₁ Q₂ := by
    change quadFormAct M (Q₁ + Q₂) = quadFormAct M Q₁ + quadFormAct M Q₂
    ext <;> simp only [quadFormAct_a, quadFormAct_b, quadFormAct_c, BinaryQuadForm.add_a,
      BinaryQuadForm.add_b, BinaryQuadForm.add_c] <;> ring

lemma BinaryQuadForm.gl_smul_def (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm R) :
    M • Q = quadFormAct M Q := by
  rfl

instance BinaryQuadForm.instSMulCommClassGL :
    SMulCommClass (GL (Fin 2) ℤ) R (BinaryQuadForm R) where
  smul_comm M t Q := quadFormAct_smul M t Q

@[simp, grind =] lemma BinaryQuadForm.gl_neg_smul (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm R) :
    (-M) • Q = M • Q :=
  quadFormAct_neg_mat M Q

end QuadFormActLemmas

end BinaryQuadFormSection

/-! ### 2. The Weight-$4$ Eisenstein $1$-Cocycle Definition and Elementary Symmetries -/

section CocycleDef

open _root_.GaussSum

/-- Closed-form weight-$4$ Eisenstein $1$-cocycle $\psi_{\mathrm{GL}_2}(M, Q) \in \mathbb{Q}$ on
`GL (Fin 2) ℤ × BinaryQuadForm ℚ`. -/
noncomputable def weightFourCocycle (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm ℚ) : ℚ :=
  if M 1 0 = 0 then
    ((M.det : ℤ) : ℚ) *
      (((M 0 1 : ℚ) / (M 0 0 : ℚ)) * Q.a +
        ((M 0 1 : ℚ) / (M 0 0 : ℚ)) ^ 2 / 2 * Q.b +
        ((M 0 1 : ℚ) / (M 0 0 : ℚ)) ^ 3 / 3 * Q.c)
  else
    let a : ℤ := M 0 0
    let b : ℤ := M 0 1
    let c : ℤ := M 1 0
    let d : ℤ := M 1 1
    let det : ℚ := ((M.det : ℤ) : ℚ)
    let sc : ℚ := (c.sign : ℚ)
    let u2 : ℚ := Q.a * (c : ℚ) ^ 2 + Q.b * (c : ℚ) * (d : ℚ) + Q.c * (d : ℚ) ^ 2
    let uv : ℚ := Q.b * (c : ℚ) + 2 * Q.c * (d : ℚ)
    let v2 : ℚ := Q.c
    (a : ℚ) ^ 3 / (3 * (c : ℚ) ^ 3) * u2 +
      det * ((d : ℚ) ^ 3 / (3 * (c : ℚ) ^ 3)) * v2 +
      det / (2 * (c : ℚ) ^ 2) *
        (2 * Q.a * (c : ℚ) * (d : ℚ) + Q.b * (d : ℚ) ^ 2 - Q.b * (a : ℚ) ^ 2 -
          2 * Q.c * (a : ℚ) * (b : ℚ)) +
      40 * sc * u2 * apostolCarlitzDedekindSum 1 3 a c -
      30 * det * sc * uv * apostolCarlitzDedekindSum 2 2 a c +
      40 * det * sc * v2 * apostolCarlitzDedekindSum 1 3 d c

lemma weightFourCocycle_linear (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle M Q =
      Q.a * weightFourCocycle M ⟨1, 0, 0⟩ + Q.b * weightFourCocycle M ⟨0, 1, 0⟩ +
        Q.c * weightFourCocycle M ⟨0, 0, 1⟩ := by
  unfold weightFourCocycle
  split_ifs <;> dsimp only <;> ring

lemma weightFourCocycle_add (M : GL (Fin 2) ℤ) (Q₁ Q₂ : BinaryQuadForm ℚ) :
    weightFourCocycle M (Q₁ + Q₂) = weightFourCocycle M Q₁ + weightFourCocycle M Q₂ := by
  rw [weightFourCocycle_linear M (Q₁ + Q₂), weightFourCocycle_linear M Q₁,
    weightFourCocycle_linear M Q₂]
  simp only [BinaryQuadForm.add_a, BinaryQuadForm.add_b, BinaryQuadForm.add_c]
  ring

lemma weightFourCocycle_smul (M : GL (Fin 2) ℤ) (t : ℚ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle M (t • Q) = t * weightFourCocycle M Q := by
  rw [weightFourCocycle_linear M (t • Q), weightFourCocycle_linear M Q]
  simp only [BinaryQuadForm.smul_a, BinaryQuadForm.smul_b, BinaryQuadForm.smul_c]
  ring

@[simp, grind =] lemma weightFourCocycle_neg_form (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle M (-Q) = -weightFourCocycle M Q := by
  have h := weightFourCocycle_smul M (-1) Q
  simpa using h

private lemma apostol_one_three_one_mod (a : ℤ) :
    apostolCarlitzDedekindSum 1 3 a 1 = 0 := by
  simp [apostolCarlitzDedekindSum_def]

private lemma apostol_two_two_one_mod (a : ℤ) :
    apostolCarlitzDedekindSum 2 2 a 1 = 1 / 36 := by
  simp [apostolCarlitzDedekindSum_def, Rat.periodicBernoulli_eval_zero, bernoulli_two]
  norm_num

@[simp, grind =] lemma weightFourCocycle_one (Q : BinaryQuadForm ℚ) :
    weightFourCocycle 1 Q = 0 := by
  simp [weightFourCocycle]

lemma weightFourCocycle_matT (k : ℤ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle (matT k) Q =
      (k : ℚ) * Q.a + (k : ℚ) ^ 2 / 2 * Q.b + (k : ℚ) ^ 3 / 3 * Q.c := by
  unfold weightFourCocycle
  rw [det_matT]
  simp [matT]

@[simp, grind =] lemma weightFourCocycle_matJ (Q : BinaryQuadForm ℚ) :
    weightFourCocycle matJ Q = 0 := by
  unfold weightFourCocycle
  rw [det_matJ]
  simp [matJ]

lemma weightFourCocycle_matS (Q : BinaryQuadForm ℚ) :
    weightFourCocycle matS Q = -(5 / 6 : ℚ) * Q.b := by
  unfold weightFourCocycle
  rw [det_matS]
  have h00 : matS 0 0 = 0 := rfl
  have h01 : matS 0 1 = -1 := rfl
  have h10 : matS 1 0 = 1 := rfl
  have h11 : matS 1 1 = 0 := rfl
  simp only [h00, h01, h10, h11, one_ne_zero, ↓reduceIte, Units.val_one, Int.cast_zero,
    Int.cast_neg, Int.cast_one, Int.sign_one, apostol_one_three_one_mod, apostol_two_two_one_mod]
  ring

@[simp, grind =] lemma weightFourCocycle_neg_mat (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle (-M) Q = weightFourCocycle M Q := by
  have hdet : (-M).det = M.det := gl_det_neg M
  unfold weightFourCocycle
  simp only [gl_neg_apply, hdet, neg_eq_zero]
  split_ifs with hc
  · simp only [Int.cast_neg, neg_div_neg_eq]
  · simp only [Int.cast_neg, Int.sign_neg, apostolCarlitzDedekindSum_neg_right,
      apostolCarlitzDedekindSum_neg_left]
    ring

lemma weightFourCocycle_matJ_mul (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle (matJ * M) Q = -weightFourCocycle M Q := by
  have hdet : ((matJ * M).det : ℤ) = -(M.det : ℤ) := by
    rw [map_mul, det_matJ, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]
  have h00 : (matJ * M) 0 0 = M 0 0 := by rw [gl_mul_apply]; simp [matJ]
  have h01 : (matJ * M) 0 1 = M 0 1 := by rw [gl_mul_apply]; simp [matJ]
  have h10 : (matJ * M) 1 0 = -M 1 0 := by rw [gl_mul_apply]; simp [matJ]
  have h11 : (matJ * M) 1 1 = -M 1 1 := by rw [gl_mul_apply]; simp [matJ]
  unfold weightFourCocycle
  simp only [h00, h01, h10, h11, hdet, neg_eq_zero]
  split_ifs with hc
  · simp only [Int.cast_neg]; ring
  · simp only [Int.cast_neg, Int.sign_neg, apostolCarlitzDedekindSum_neg_right,
      apostolCarlitzDedekindSum_neg_left]
    ring

lemma weightFourCocycle_matT_mul (k : ℤ) (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle (matT k * M) Q =
      weightFourCocycle (matT k) (M • Q) + weightFourCocycle M Q := by
  have hdet : ((matT k * M).det : ℤ) = (M.det : ℤ) := by rw [map_mul, det_matT, one_mul]
  have h00 : (matT k * M) 0 0 = M 0 0 + k * M 1 0 := by rw [gl_mul_apply]; simp [matT]
  have h01 : (matT k * M) 0 1 = M 0 1 + k * M 1 1 := by rw [gl_mul_apply]; simp [matT]
  have h10 : (matT k * M) 1 0 = M 1 0 := by rw [gl_mul_apply]; simp [matT]
  have h11 : (matT k * M) 1 1 = M 1 1 := by rw [gl_mul_apply]; simp [matT]
  have hdetM : (M.det : ℤ) = M 0 0 * M 1 1 - M 0 1 * M 1 0 := gl_det_val M
  rw [weightFourCocycle_matT, BinaryQuadForm.gl_smul_def]
  unfold weightFourCocycle quadFormAct
  simp only [h00, h01, h10, h11, hdet]
  split_ifs with hc
  · have hdet' : M 0 0 * M 1 1 = (M.det : ℤ) := by rw [hc] at hdetM; linarith
    have hM_unit : (M.det : ℤ) = 1 ∨ (M.det : ℤ) = -1 := by
      rcases Int.units_eq_one_or M.det with h | h <;> simp [h]
    have ha_unit : M 0 0 = 1 ∨ M 0 0 = -1 := by
      rcases hM_unit with h | h <;> rw [h] at hdet'
      · exact Int.eq_one_or_neg_one_of_mul_eq_one hdet'
      · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one hdet'
    rcases hM_unit with hdet1 | hdet1 <;> rcases ha_unit with ha1 | ha1
    · have hd1 : M 1 1 = 1 := by rw [hdet1, ha1] at hdet'; linarith
      simp only [hc, hdet1, ha1, hd1, Int.cast_zero, Int.cast_one, Int.cast_add, Int.cast_mul]; ring
    · have hd1 : M 1 1 = -1 := by rw [hdet1, ha1] at hdet'; linarith
      simp only [hc, hdet1, ha1, hd1, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add,
        Int.cast_mul]; ring
    · have hd1 : M 1 1 = -1 := by rw [hdet1, ha1] at hdet'; linarith
      simp only [hc, hdet1, ha1, hd1, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add,
        Int.cast_mul]; ring
    · have hd1 : M 1 1 = 1 := by rw [hdet1, ha1] at hdet'; linarith
      simp only [hc, hdet1, ha1, hd1, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add,
        Int.cast_mul]; ring
  · have hcQ : (M 1 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hdetQ : ((M.det : ℤ) : ℚ) = (M 0 0 : ℚ) * (M 1 1 : ℚ) - (M 0 1 : ℚ) * (M 1 0 : ℚ) := by
      exact_mod_cast hdetM
    rw [apostolCarlitzDedekindSum_add_mul, apostolCarlitzDedekindSum_add_mul]
    simp only [Int.cast_add, Int.cast_mul, hdetQ]
    field_simp [hcQ]
    ring

end CocycleDef

/-! ### 3. The $S$-Cocycle Law from Weight-$4$ Reciprocity and Full $\mathrm{GL}_2(\mathbb{Z})$ -/

section SCocycleAndFull

open _root_.GaussSum PaperLib.NumberTheory.GaussSum

private lemma weightFourCocycle_matS_mul_of_pos_det_one {M : GL (Fin 2) ℤ}
    (hdet : M.det = 1) (ha : 0 < M 0 0) (hc : 0 < M 1 0) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle (matS * M) Q =
      weightFourCocycle matS (M • Q) + weightFourCocycle M Q := by
  have hbase : ∀ q : BinaryQuadForm ℚ,
      q = ⟨1, 0, 0⟩ ∨ q = ⟨0, 1, 0⟩ ∨ q = ⟨0, 0, 1⟩ →
      weightFourCocycle (matS * M) q =
        weightFourCocycle matS (M • q) + weightFourCocycle M q := by
    set a := M 0 0
    set b := M 0 1
    set c := M 1 0
    set d := M 1 1
    have hdetZ : a * d - b * c = 1 := by
      have h := gl_det_val M
      rw [hdet, Units.val_one] at h
      exact h.symm
    have haN : 0 < a.natAbs := Int.natAbs_pos.mpr ha.ne'
    have hcN : 0 < c.natAbs := Int.natAbs_pos.mpr hc.ne'
    have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha.le
    have hc_eq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc.le
    have hcop : Nat.Coprime a.natAbs c.natAbs := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hiscop : IsCoprime a c := ⟨d, -b, by linarith⟩
      simpa [Int.gcd] using Int.isCoprime_iff_gcd_eq_one.mp hiscop
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
    have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
    have hbQ : (b : ℚ) = ((a : ℚ) * (d : ℚ) - 1) / (c : ℚ) := by
      have hdetQ : (a : ℚ) * (d : ℚ) - (b : ℚ) * (c : ℚ) = 1 := by exact_mod_cast hdetZ
      field_simp [hcQ]; linarith
    have hSM_det : (matS * M).det = 1 := by rw [map_mul, det_matS, hdet, one_mul]
    have h00 : (matS * M) 0 0 = -c := by rw [gl_mul_apply]; simp [matS, c]
    have h01 : (matS * M) 0 1 = -d := by rw [gl_mul_apply]; simp [matS, d]
    have h10 : (matS * M) 1 0 = a := by rw [gl_mul_apply]; simp [matS, a]
    have h11 : (matS * M) 1 1 = b := by rw [gl_mul_apply]; simp [matS, b]
    have hsc : c.sign = 1 := Int.sign_eq_one_of_pos hc
    have hsa : a.sign = 1 := Int.sign_eq_one_of_pos ha
    have hs13_neg : apostolCarlitzDedekindSum 1 3 (-c) a = -apostolCarlitzDedekindSum 1 3 c a := by
      rw [apostolCarlitzDedekindSum_neg_left]; norm_num
    have hs22_neg : apostolCarlitzDedekindSum 2 2 (-c) a = apostolCarlitzDedekindSum 2 2 c a := by
      rw [apostolCarlitzDedekindSum_neg_left]; norm_num
    have hs13_dc : apostolCarlitzDedekindSum 1 3 d c = apostolCarlitzDedekindSum 3 1 a c := by
      have had : a * d ≡ 1 [ZMOD (c.natAbs : ℤ)] := by
        rw [hc_eq, Int.modEq_iff_dvd]; exact ⟨-b, by linarith⟩
      rw [← hc_eq, (apostolCarlitzDedekindSum_swap_of_mul_modEq_one had).symm]
    have hs13_ba : apostolCarlitzDedekindSum 1 3 b a = -apostolCarlitzDedekindSum 3 1 c a := by
      have hcb : c * b ≡ -1 [ZMOD (a.natAbs : ℤ)] := by
        rw [ha_eq, Int.modEq_iff_dvd]; exact ⟨-d, by linarith⟩
      have hswap :=
        apostolCarlitzDedekindSum_swap_of_mul_modEq_neg_one (i := 3) (j := 1) hcb
      norm_num at hswap
      rw [abs_of_pos ha] at hswap
      linarith
    have haR : ((a.natAbs : ℕ) : ℚ) = (a : ℚ) := by rw [← Int.cast_natCast, ha_eq]
    have hcR : ((c.natAbs : ℕ) : ℚ) = (c : ℚ) := by rw [← Int.cast_natCast, hc_eq]
    have hs13_ac : apostolCarlitzDedekindSum 1 3 a c =
        (5 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2 - (a : ℚ) ^ 4 - (c : ℚ) ^ 4 - 3) /
            (120 * (a : ℚ) * (c : ℚ) ^ 3) -
          ((a : ℚ) ^ 2 / (c : ℚ) ^ 2) * apostolCarlitzDedekindSum 1 3 c a := by
      have h := apostolCarlitzDedekindSum_one_three_reciprocity haN hcN hcop
      simp only [ha_eq, hc_eq, haR, hcR] at h
      field_simp [haQ, hcQ]; linarith
    have hs22_ac : apostolCarlitzDedekindSum 2 2 a c =
        ((a : ℚ) / (c : ℚ)) * apostolCarlitzDedekindSum 2 2 c a -
          (4 * (a : ℚ) / (3 * (c : ℚ) ^ 2)) * apostolCarlitzDedekindSum 1 3 c a +
          ((c : ℚ) ^ 2 / (6 * (a : ℚ) ^ 2) - (a : ℚ) ^ 2 / (2 * (c : ℚ) ^ 2) -
            1 / (2 * (a : ℚ) ^ 2 * (c : ℚ) ^ 2) + 5 / 6) / (30 * (c : ℚ)) := by
      have h := apostolCarlitzDedekindSum_two_two_reciprocity haN hcN hcop
      simp only [ha_eq, hc_eq, haR, hcR] at h
      field_simp [haQ, hcQ] at h ⊢; linarith
    have hs31_ac : apostolCarlitzDedekindSum 3 1 a c =
        -apostolCarlitzDedekindSum 3 1 c a -
          (1 / (c : ℚ) ^ 2) * apostolCarlitzDedekindSum 1 3 c a +
          (3 / (2 * (c : ℚ))) * apostolCarlitzDedekindSum 2 2 c a -
          (1 / (3 * (a : ℚ) ^ 3 * (c : ℚ) ^ 3) + (a : ℚ) / (c : ℚ) ^ 3 +
            (c : ℚ) / (3 * (a : ℚ) ^ 3)) / 40 := by
      have h := apostolCarlitzDedekindSum_three_one_reciprocity haN hcN hcop
      simp only [ha_eq, hc_eq, haR, hcR] at h
      field_simp [haQ, hcQ] at h ⊢; linarith
    have hM00 : M 0 0 = a := rfl
    have hM01 : M 0 1 = b := rfl
    have hM10 : M 1 0 = c := rfl
    have hM11 : M 1 1 = d := rfl
    intro q hq
    rcases hq with rfl | rfl | rfl
    · rw [weightFourCocycle_matS, BinaryQuadForm.gl_smul_def]
      unfold weightFourCocycle quadFormAct
      simp only [h00, h01, h10, h11, hM00, hM01, hM10, hM11, hSM_det, hdet, Units.val_one,
        ha.ne', hc.ne', ↓reduceIte, hsa, hsc, hs13_neg, Int.cast_one, Int.cast_neg]
      rw [hs13_ac, hbQ]
      field_simp [haQ, hcQ]; ring
    · rw [weightFourCocycle_matS, BinaryQuadForm.gl_smul_def]
      unfold weightFourCocycle quadFormAct
      simp only [h00, h01, h10, h11, hM00, hM01, hM10, hM11, hSM_det, hdet, Units.val_one,
        ha.ne', hc.ne', ↓reduceIte, hsa, hsc, hs13_neg, hs22_neg, Int.cast_one, Int.cast_neg]
      rw [hs13_ac, hs22_ac, hbQ]
      field_simp [haQ, hcQ]; ring
    · rw [weightFourCocycle_matS, BinaryQuadForm.gl_smul_def]
      unfold weightFourCocycle quadFormAct
      simp only [h00, h01, h10, h11, hM00, hM01, hM10, hM11, hSM_det, hdet, Units.val_one,
        ha.ne', hc.ne', ↓reduceIte, hsa, hsc, hs13_neg, hs22_neg, hs13_dc, hs13_ba, Int.cast_one,
        Int.cast_neg]
      rw [hs13_ac, hs22_ac, hs31_ac, hbQ]
      field_simp [haQ, hcQ]; ring
  rw [weightFourCocycle_linear (matS * M) Q, weightFourCocycle_linear M Q,
    hbase ⟨1, 0, 0⟩ (Or.inl rfl), hbase ⟨0, 1, 0⟩ (Or.inr (Or.inl rfl)),
    hbase ⟨0, 0, 1⟩ (Or.inr (Or.inr rfl)), weightFourCocycle_matS, weightFourCocycle_matS,
    weightFourCocycle_matS, weightFourCocycle_matS]
  simp only [BinaryQuadForm.gl_smul_def, quadFormAct_b]
  ring

private lemma weightFourCocycle_matS_mul_of_det_one {M : GL (Fin 2) ℤ}
    (hdet : M.det = 1) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle (matS * M) Q =
      weightFourCocycle matS (M • Q) + weightFourCocycle M Q := by
  have hdetZ : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := gl_det_val M; rw [hdet, Units.val_one] at h; exact h.symm
  by_cases hc0 : M 1 0 = 0
  · have ha_d : M 0 0 * M 1 1 = 1 := by rw [hc0] at hdetZ; linarith
    have ha_unit : M 0 0 = 1 ∨ M 0 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one ha_d
    have hSM_det : (matS * M).det = 1 := by rw [map_mul, det_matS, hdet, one_mul]
    have h00 : (matS * M) 0 0 = 0 := by rw [gl_mul_apply]; simp [matS, hc0]
    have h01 : (matS * M) 0 1 = -M 1 1 := by rw [gl_mul_apply]; simp [matS]
    have h10 : (matS * M) 1 0 = M 0 0 := by rw [gl_mul_apply]; simp [matS]
    have h11 : (matS * M) 1 1 = M 0 1 := by rw [gl_mul_apply]; simp [matS]
    rw [weightFourCocycle_matS, BinaryQuadForm.gl_smul_def]
    unfold weightFourCocycle quadFormAct
    simp only [h00, h01, h10, h11, hSM_det, hdet, Units.val_one, hc0, ↓reduceIte]
    rcases ha_unit with ha | ha
    · have hd : M 1 1 = 1 := by rw [ha] at ha_d; linarith
      simp only [ha, hd, one_ne_zero, ↓reduceIte, Int.cast_one, Int.cast_zero, Int.cast_neg,
        Int.sign_one, apostol_one_three_one_mod, apostol_two_two_one_mod]
      ring
    · have hd : M 1 1 = -1 := by rw [ha] at ha_d; linarith
      simp only [ha, hd, neg_eq_zero, one_ne_zero, ↓reduceIte, Int.cast_one, Int.cast_zero,
        Int.cast_neg, Int.sign_neg, Int.sign_one, apostolCarlitzDedekindSum_neg_right,
        apostol_one_three_one_mod, apostol_two_two_one_mod]
      ring
  · by_cases ha0 : M 0 0 = 0
    · have hbc : M 1 0 * M 0 1 = -1 := by rw [ha0] at hdetZ; linarith
      have hc_unit : M 1 0 = 1 ∨ M 1 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_neg_one hbc
      have hSM_det : (matS * M).det = 1 := by rw [map_mul, det_matS, hdet, one_mul]
      have h00 : (matS * M) 0 0 = -M 1 0 := by rw [gl_mul_apply]; simp [matS]
      have h01 : (matS * M) 0 1 = -M 1 1 := by rw [gl_mul_apply]; simp [matS]
      have h10 : (matS * M) 1 0 = 0 := by rw [gl_mul_apply]; simp [matS, ha0]
      rw [weightFourCocycle_matS, BinaryQuadForm.gl_smul_def]
      unfold weightFourCocycle quadFormAct
      simp only [h00, h01, h10, hSM_det, hdet, Units.val_one, ha0, hc0, ↓reduceIte]
      rcases hc_unit with hc | hc
      · have hb : M 0 1 = -1 := by rw [hc] at hbc; linarith
        simp only [hc, hb, Int.cast_one, Int.cast_zero, Int.cast_neg, Int.sign_one,
          apostol_one_three_one_mod, apostol_two_two_one_mod]
        ring
      · have hb : M 0 1 = 1 := by rw [hc] at hbc; linarith
        simp only [hc, hb, Int.cast_one, Int.cast_zero, Int.cast_neg, Int.sign_neg, Int.sign_one,
          apostolCarlitzDedekindSum_neg_right, apostol_one_three_one_mod, apostol_two_two_one_mod]
        ring
    · rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
      · have hneg_det : (-M).det = 1 := by rw [gl_det_neg, hdet]
        rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
        · have h := weightFourCocycle_matS_mul_of_pos_det_one hneg_det
            (by simp only [gl_neg_apply]; omega : 0 < (-M) 0 0)
            (by simp only [gl_neg_apply]; omega : 0 < (-M) 1 0) Q
          rw [mul_neg, weightFourCocycle_neg_mat, BinaryQuadForm.gl_neg_smul,
            weightFourCocycle_neg_mat] at h
          exact h
        · let M' := matS * M
          have hM'_det : M'.det = 1 := by rw [map_mul, det_matS, hdet, one_mul]
          have hM'00 : 0 < M' 0 0 := by dsimp only [M']; rw [gl_mul_apply]; simp [matS]; omega
          have hM'10 : 0 < M' 1 0 := by dsimp only [M']; rw [gl_mul_apply]; simp [matS]; omega
          have h := weightFourCocycle_matS_mul_of_pos_det_one hM'_det hM'00 hM'10 Q
          have hSS : matS * M' = -M := by
            apply Matrix.GeneralLinearGroup.ext
            intro i j
            dsimp only [M']; rw [gl_mul_apply, gl_mul_apply, gl_mul_apply, gl_neg_apply]
            fin_cases i <;> fin_cases j <;> simp [matS]
          have hS_act : weightFourCocycle matS (M' • Q) = -weightFourCocycle matS (M • Q) := by
            rw [weightFourCocycle_matS, weightFourCocycle_matS]
            dsimp only [M']
            rw [mul_smul, BinaryQuadForm.gl_smul_def, quadFormAct_b]
            have h00 : matS 0 0 = 0 := rfl
            have h01 : matS 0 1 = -1 := rfl
            have h10 : matS 1 0 = 1 := rfl
            have h11 : matS 1 1 = 0 := rfl
            simp only [h00, h01, h10, h11, Int.cast_zero, Int.cast_neg, Int.cast_one]
            ring
          rw [hSS, weightFourCocycle_neg_mat, hS_act] at h
          linarith
      · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
        · let M' := -(matS * M)
          have hM'_det : M'.det = 1 := by
            dsimp only [M']; rw [gl_det_neg, map_mul, det_matS, hdet, one_mul]
          have hM'00 : 0 < M' 0 0 := by
            dsimp only [M']; rw [gl_neg_apply, gl_mul_apply]; simp [matS]; omega
          have hM'10 : 0 < M' 1 0 := by
            dsimp only [M']; rw [gl_neg_apply, gl_mul_apply]; simp [matS]; omega
          have h := weightFourCocycle_matS_mul_of_pos_det_one hM'_det hM'00 hM'10 Q
          have hSS : matS * M' = M := by
            apply Matrix.GeneralLinearGroup.ext
            intro i j
            dsimp only [M']; rw [gl_mul_apply, gl_neg_apply, gl_neg_apply, gl_mul_apply,
              gl_mul_apply]
            fin_cases i <;> fin_cases j <;> simp [matS]
          have hS_act : weightFourCocycle matS (M' • Q) = -weightFourCocycle matS (M • Q) := by
            rw [weightFourCocycle_matS, weightFourCocycle_matS]
            dsimp only [M']
            rw [BinaryQuadForm.gl_neg_smul, mul_smul, BinaryQuadForm.gl_smul_def, quadFormAct_b]
            have h00 : matS 0 0 = 0 := rfl
            have h01 : matS 0 1 = -1 := rfl
            have h10 : matS 1 0 = 1 := rfl
            have h11 : matS 1 1 = 0 := rfl
            simp only [h00, h01, h10, h11, Int.cast_zero, Int.cast_neg, Int.cast_one]
            ring
          rw [hSS, hS_act, weightFourCocycle_neg_mat] at h
          linarith
        · exact weightFourCocycle_matS_mul_of_pos_det_one hdet ha_pos hc_pos Q

lemma weightFourCocycle_matS_mul (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle (matS * M) Q =
      weightFourCocycle matS (M • Q) + weightFourCocycle M Q := by
  rcases Int.units_eq_one_or M.det with hdet | hdet
  · exact weightFourCocycle_matS_mul_of_det_one hdet Q
  · have hJM_det : (matJ * M).det = 1 := by rw [map_mul, det_matJ, hdet]; norm_num
    have h := weightFourCocycle_matS_mul_of_det_one hJM_det Q
    have hcomm : matS * (matJ * M) = -(matJ * (matS * M)) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      rw [gl_neg_apply, gl_mul_apply, gl_mul_apply, gl_mul_apply, gl_mul_apply, gl_mul_apply,
        gl_mul_apply]
      fin_cases i <;> fin_cases j <;> simp [matS, matJ]
    have hS_act : weightFourCocycle matS ((matJ * M) • Q) =
        -weightFourCocycle matS (M • Q) := by
      rw [weightFourCocycle_matS, weightFourCocycle_matS, mul_smul, BinaryQuadForm.gl_smul_def,
        quadFormAct_b]
      have h00 : matJ 0 0 = 1 := rfl
      have h01 : matJ 0 1 = 0 := rfl
      have h10 : matJ 1 0 = 0 := rfl
      have h11 : matJ 1 1 = -1 := rfl
      simp only [h00, h01, h10, h11, Int.cast_zero, Int.cast_neg, Int.cast_one]
      ring
    rw [hcomm, weightFourCocycle_neg_mat, weightFourCocycle_matJ_mul, hS_act,
      weightFourCocycle_matJ_mul] at h
    linarith

private lemma weightFourCocycle_mul_of_c_zero {M₁ : GL (Fin 2) ℤ} (M₂ : GL (Fin 2) ℤ)
    (hc : M₁ 1 0 = 0) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle (M₁ * M₂) Q =
      weightFourCocycle M₁ (M₂ • Q) + ((M₁.det : ℤ) : ℚ) * weightFourCocycle M₂ Q := by
  have hdet1 : M₁ 0 0 * M₁ 1 1 = (M₁.det : ℤ) := by
    have := gl_det_val M₁; rw [hc] at this; linarith
  have hM1_unit : (M₁.det : ℤ) = 1 ∨ (M₁.det : ℤ) = -1 := by
    rcases Int.units_eq_one_or M₁.det with h | h <;> simp [h]
  have ha_unit : M₁ 0 0 = 1 ∨ M₁ 0 0 = -1 := by
    rcases hM1_unit with h | h <;> rw [h] at hdet1
    · exact Int.eq_one_or_neg_one_of_mul_eq_one hdet1
    · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one hdet1
  have hd_unit : M₁ 1 1 = 1 ∨ M₁ 1 1 = -1 := by
    have hdet1' : M₁ 1 1 * M₁ 0 0 = (M₁.det : ℤ) := by linarith
    rcases hM1_unit with h | h <;> rw [h] at hdet1'
    · exact Int.eq_one_or_neg_one_of_mul_eq_one hdet1'
    · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one hdet1'
  rcases ha_unit with ha | ha <;> rcases hd_unit with hd | hd
  · have hM1 : M₁ = matT (M₁ 0 1) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j; fin_cases i <;> fin_cases j <;> simp [matT, ha, hd, hc]
    rw [hM1, det_matT, Units.val_one, Int.cast_one, one_mul]
    exact weightFourCocycle_matT_mul (M₁ 0 1) M₂ Q
  · have hM1 : M₁ = matT (-M₁ 0 1) * matJ := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j; rw [gl_mul_apply]; fin_cases i <;> fin_cases j <;> simp [matT, matJ, ha, hd, hc]
    have hdet : (M₁.det : ℤ) = -1 := by
      rw [hM1, map_mul, det_matT, det_matJ]; norm_num
    rw [hdet, hM1, mul_assoc, weightFourCocycle_matT_mul, weightFourCocycle_matJ_mul,
      weightFourCocycle_matT_mul, weightFourCocycle_matJ, add_zero, mul_smul]
    norm_num
  · have hM1 : M₁ = -(matT (M₁ 0 1) * matJ) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j; rw [gl_neg_apply, gl_mul_apply]
      fin_cases i <;> fin_cases j <;> simp [matT, matJ, ha, hd, hc]
    have hdet : (M₁.det : ℤ) = -1 := by rw [gl_det_val, ha, hd, hc]; norm_num
    rw [hdet, hM1, neg_mul, weightFourCocycle_neg_mat, weightFourCocycle_neg_mat, mul_assoc,
      weightFourCocycle_matT_mul, weightFourCocycle_matJ_mul, weightFourCocycle_matT_mul,
      weightFourCocycle_matJ, add_zero, mul_smul]
    norm_num
  · have hM1 : M₁ = -matT (-M₁ 0 1) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j; rw [gl_neg_apply]; fin_cases i <;> fin_cases j <;> simp [matT, ha, hd, hc]
    have hdet : (M₁.det : ℤ) = 1 := by rw [gl_det_val, ha, hd, hc]; norm_num
    rw [hdet, hM1, neg_mul, weightFourCocycle_neg_mat, weightFourCocycle_neg_mat,
      weightFourCocycle_matT_mul]
    norm_num

/-- **Full $\mathrm{GL}_2(\mathbb{Z})$ $1$-cocycle law** for
`PaperLib.NumberTheory.weightFourCocycle`: for all $M_1, M_2 \in \mathrm{GL}_2(\mathbb{Z})$ and
$Q \in \mathrm{BinaryQuadForm}(\mathbb{Q})$,
$\psi_{\mathrm{GL}_2}(M_1 M_2, Q) = \psi_{\mathrm{GL}_2}(M_1, M_2 \cdot Q) +
  (\det M_1)\,\psi_{\mathrm{GL}_2}(M_2, Q)$. -/
theorem weightFourCocycle_mul (M₁ M₂ : GL (Fin 2) ℤ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle (M₁ * M₂) Q =
      weightFourCocycle M₁ (M₂ • Q) + ((M₁.det : ℤ) : ℚ) * weightFourCocycle M₂ Q := by
  suffices h : ∀ n : ℕ, ∀ M₁ : GL (Fin 2) ℤ, (M₁ 1 0).natAbs = n →
      weightFourCocycle (M₁ * M₂) Q =
        weightFourCocycle M₁ (M₂ • Q) + ((M₁.det : ℤ) : ℚ) * weightFourCocycle M₂ Q by
    exact h (M₁ 1 0).natAbs M₁ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M₁ hn
    by_cases hc0 : M₁ 1 0 = 0
    · exact weightFourCocycle_mul_of_c_zero M₂ hc0 Q
    · let q : ℤ := M₁ 0 0 / M₁ 1 0
      let M' : GL (Fin 2) ℤ := matS * (matT (-q) * M₁)
      have hM'_det : M'.det = M₁.det := by
        simp [M', map_mul, det_matS, det_matT]
      have hM'10 : M' 1 0 = M₁ 0 0 % M₁ 1 0 := by
        have hmul : (matT (-q) * M₁) 0 0 = M₁ 0 0 - q * M₁ 1 0 := by
          rw [gl_mul_apply]; simp [matT]; ring
        have hrem : M₁ 0 0 - q * M₁ 1 0 = M₁ 0 0 % M₁ 1 0 := by
          have := Int.mul_ediv_add_emod (M₁ 0 0) (M₁ 1 0)
          dsimp only [q]; linarith
        dsimp only [M']; rw [gl_mul_apply]; simp [matS, hmul, hrem]
      have hlt : (M' 1 0).natAbs < n := by
        rw [hM'10, ← hn]
        have hmod_lt : M₁ 0 0 % M₁ 1 0 < (M₁ 1 0).natAbs := Int.emod_lt (M₁ 0 0) hc0
        have hmod_nn : 0 ≤ M₁ 0 0 % M₁ 1 0 := Int.emod_nonneg (M₁ 0 0) hc0
        omega
      have hrec : M₁ = -(matT q * (matS * M')) := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        dsimp only [M']
        rw [gl_neg_apply, gl_mul_apply, gl_mul_apply, gl_mul_apply, gl_mul_apply, gl_mul_apply,
          gl_mul_apply, gl_mul_apply, gl_mul_apply, gl_mul_apply, gl_mul_apply, gl_mul_apply,
          gl_mul_apply, gl_mul_apply, gl_mul_apply]
        fin_cases i <;> fin_cases j <;> simp [matS, matT]
      have hih := ih (M' 1 0).natAbs hlt M' rfl
      have hL : weightFourCocycle (M₁ * M₂) Q =
          weightFourCocycle (matT q) ((matS * M') • (M₂ • Q)) +
            weightFourCocycle matS (M' • (M₂ • Q)) +
            weightFourCocycle (M' * M₂) Q := by
        rw [hrec, neg_mul, weightFourCocycle_neg_mat, mul_assoc, mul_assoc,
          weightFourCocycle_matT_mul, weightFourCocycle_matS_mul, ← mul_assoc matS M' M₂,
          mul_smul (matS * M') M₂ Q, mul_smul M' M₂ Q]
        ring
      have hR : weightFourCocycle M₁ (M₂ • Q) =
          weightFourCocycle (matT q) ((matS * M') • (M₂ • Q)) +
            weightFourCocycle matS (M' • (M₂ • Q)) +
            weightFourCocycle M' (M₂ • Q) := by
        rw [hrec, weightFourCocycle_neg_mat, weightFourCocycle_matT_mul,
          weightFourCocycle_matS_mul]
        ring
      rw [hL, hR, hih, hM'_det]
      ring

end SCocycleAndFull

/-! ### 4. Eigenform Conjugation, Norm-$-1$ Squaring, Lang Collapse, and Telescoping -/

section EigenformsAndTelescoping

open _root_.GaussSum PaperLib.NumberTheory.GaussSum

lemma weightFourCocycle_inv (M : GL (Fin 2) ℤ) (Q : BinaryQuadForm ℚ) :
    weightFourCocycle M⁻¹ (M • Q) = -((M.det : ℤ) : ℚ) * weightFourCocycle M Q := by
  have h := weightFourCocycle_mul M⁻¹ M Q
  rw [inv_mul_cancel, weightFourCocycle_one, map_inv] at h
  have hdet_inv : ((M.det⁻¹ : ℤˣ) : ℤ) = (M.det : ℤ) := by
    rcases Int.units_eq_one_or M.det with h1 | h1 <;> simp [h1]
  rw [hdet_inv] at h
  linarith

/-- Conjugation / basis-change invariance of `PaperLib.NumberTheory.weightFourCocycle` on
eigenforms: if $M \cdot Q = (\det M) Q$ and $P \in \mathrm{GL}_2(\mathbb{Z})$, then
$\psi_{\mathrm{GL}_2}(P M P^{-1}, P \cdot Q) = (\det P)\,\psi_{\mathrm{GL}_2}(M, Q)$. -/
theorem weightFourCocycle_conj_of_eigen (M P : GL (Fin 2) ℤ) {Q : BinaryQuadForm ℚ}
    (heig : M • Q = ((M.det : ℤ) : ℚ) • Q) :
    weightFourCocycle (P * M * P⁻¹) (P • Q) = ((P.det : ℤ) : ℚ) * weightFourCocycle M Q := by
  have h1 := weightFourCocycle_mul (P * M) P⁻¹ (P • Q)
  have h2 := weightFourCocycle_mul P M (P⁻¹ • (P • Q))
  rw [inv_smul_smul] at h1 h2
  rw [h2, heig, weightFourCocycle_smul, map_mul, Units.val_mul, Int.cast_mul,
    weightFourCocycle_inv P Q] at h1
  rw [h1]
  rcases Int.units_eq_one_or P.det with h | h <;> simp [h]

/-- Norm-$-1$ squaring identity: if $\det M = -1$ and $M \cdot Q = -Q$, then
$\psi_{\mathrm{GL}_2}(M^2, Q) = -2\,\psi_{\mathrm{GL}_2}(M, Q)$. -/
theorem weightFourCocycle_sq_of_det_neg_one {M : GL (Fin 2) ℤ}
    (hdet : M.det = -1) {Q : BinaryQuadForm ℚ} (heig : M • Q = -Q) :
    weightFourCocycle (M * M) Q = -2 * weightFourCocycle M Q := by
  rw [weightFourCocycle_mul, heig, weightFourCocycle_neg_form, hdet]
  norm_num; ring

/-- Algebraic collapse of `PaperLib.NumberTheory.weightFourCocycle M Q` on any eigenform
$M \cdot Q = (\det M) Q$ with $M_{1,0} \ne 0$ into H. Lang's Dedekind-sum bracket. -/
theorem weightFourCocycle_eigen_collapse {M : GL (Fin 2) ℤ}
    (hc : M 1 0 ≠ 0) {Q : BinaryQuadForm ℚ}
    (heig : M • Q = ((M.det : ℤ) : ℚ) • Q) :
    let a := M 0 0
    let c := M 1 0
    let d := M 1 1
    weightFourCocycle M Q =
      -60 * ((M.det : ℤ) : ℚ) * (Q.c / (360 * (c : ℚ) ^ 3)) *
        (((a : ℚ) + (d : ℚ)) ^ 3 - 6 * ((a : ℚ) + (d : ℚ)) * ((M.det : ℤ) : ℚ) -
          240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * apostolCarlitzDedekindSum 1 3 a c +
          180 * (a : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * apostolCarlitzDedekindSum 2 2 a c -
          240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * apostolCarlitzDedekindSum 1 3 d c +
          180 * (d : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * apostolCarlitzDedekindSum 2 2 d c) := by
  dsimp only
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  rcases Q with ⟨A, B, C⟩
  have hdetQ : (a : ℚ) * (d : ℚ) - (b : ℚ) * (c : ℚ) = ((M.det : ℤ) : ℚ) := by
    exact_mod_cast (gl_det_val M).symm
  have hdet_ne : ((M.det : ℤ) : ℚ) ≠ 0 := by
    rcases Int.units_eq_one_or M.det with h | h <;> simp [h]
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hM00 : M 0 0 = a := rfl
  have hM01 : M 0 1 = b := rfl
  have hM10 : M 1 0 = c := rfl
  have hM11 : M 1 1 = d := rfl
  have h2 : 2 * A * (a : ℚ) * (c : ℚ) + B * ((a : ℚ) * (d : ℚ) + (b : ℚ) * (c : ℚ)) +
      2 * C * (b : ℚ) * (d : ℚ) = ((M.det : ℤ) : ℚ) * B := by
    have := congrArg BinaryQuadForm.b heig
    simpa [BinaryQuadForm.gl_smul_def, quadFormAct_b, hM00, hM01, hM10, hM11] using this
  have h3 : A * (c : ℚ) ^ 2 + B * (c : ℚ) * (d : ℚ) + C * (d : ℚ) ^ 2 =
      ((M.det : ℤ) : ℚ) * C := by
    have := congrArg BinaryQuadForm.c heig
    simpa [BinaryQuadForm.gl_smul_def, quadFormAct_c, hM00, hM01, hM10, hM11] using this
  have hBc : B * (c : ℚ) = C * ((a : ℚ) - (d : ℚ)) := by
    have hcomb : ((M.det : ℤ) : ℚ) * (B * (c : ℚ) - C * ((a : ℚ) - (d : ℚ))) = 0 := by
      linear_combination (a : ℚ) * h3 - ((c : ℚ) / 2) * h2 -
        (B * (c : ℚ) / 2 + C * (d : ℚ)) * hdetQ
    have := (mul_eq_zero.mp hcomb).resolve_left hdet_ne
    linarith
  have hAc : A * (c : ℚ) = -C * (b : ℚ) := by
    have hcomb : (c : ℚ) * (A * (c : ℚ) + C * (b : ℚ)) = 0 := by
      linear_combination h3 - (d : ℚ) * hBc - C * hdetQ
    have := (mul_eq_zero.mp hcomb).resolve_left hcQ
    linarith
  have hA_eq : A = -C * (b : ℚ) / (c : ℚ) := by field_simp [hcQ]; linarith [hAc]
  have hB_eq : B = C * ((a : ℚ) - (d : ℚ)) / (c : ℚ) := by field_simp [hcQ]; linarith [hBc]
  have hs22_swap : apostolCarlitzDedekindSum 2 2 d c = apostolCarlitzDedekindSum 2 2 a c := by
    have habs : (c.natAbs : ℤ) ∣ c := by
      rcases Int.natAbs_eq c with h | h
      · exact ⟨1, by linarith⟩
      · exact ⟨-1, by linarith⟩
    have hmod : a * d ≡ (M.det : ℤ) [ZMOD (c.natAbs : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨u, hu⟩ := habs
      have hdetM : (M.det : ℤ) = a * d - b * c := gl_det_val M
      refine ⟨-b * u, ?_⟩
      linear_combination hdetM - b * hu
    have hcn : apostolCarlitzDedekindSum 2 2 d c =
        apostolCarlitzDedekindSum 2 2 d (c.natAbs : ℤ) := by
      rcases Int.natAbs_eq c with h | h
      · conv_lhs => rw [h]
      · conv_lhs => rw [h]
        rw [apostolCarlitzDedekindSum_neg_right]
    have hcn2 : apostolCarlitzDedekindSum 2 2 a c =
        apostolCarlitzDedekindSum 2 2 a (c.natAbs : ℤ) := by
      rcases Int.natAbs_eq c with h | h
      · conv_lhs => rw [h]
      · conv_lhs => rw [h]
        rw [apostolCarlitzDedekindSum_neg_right]
    rw [hcn, hcn2]
    rcases Int.units_eq_one_or M.det with h | h <;> rw [h] at hmod
    · simp only [Units.val_one] at hmod
      exact (apostolCarlitzDedekindSum_swap_of_mul_modEq_one hmod).symm
    · simp only [Units.val_neg, Units.val_one] at hmod
      have := apostolCarlitzDedekindSum_swap_of_mul_modEq_neg_one (i := 2) (j := 2) hmod
      simpa using this.symm
  unfold weightFourCocycle
  simp only [hM00, hM01, hM10, hM11, hc, ↓reduceIte, hs22_swap]
  rw [hA_eq, hB_eq, ← hdetQ]
  field_simp [hcQ]
  ring

/-- Shintani cone special value at $s = -1$ attached to a rational binary quadratic form. -/
def BinaryQuadForm.shintaniNegOne (Q : BinaryQuadForm ℚ) : ℚ :=
  PaperLib.NumberTheory.shintaniNegOne Q.a Q.b Q.c

/-- Definitional unfolding of `PaperLib.NumberTheory.BinaryQuadForm.shintaniNegOne`. -/
theorem BinaryQuadForm.shintaniNegOne_def (Q : BinaryQuadForm ℚ) :
    Q.shintaniNegOne =
      (Q.b ^ 3 - 6 * Q.a * Q.b * Q.c) / (1440 * Q.a ^ 2) +
        (Q.b ^ 3 - 6 * Q.a * Q.b * Q.c) / (1440 * Q.c ^ 2) + Q.b / 144 :=
  PaperLib.NumberTheory.shintaniNegOne_def Q.a Q.b Q.c

/-- Coboundary potential $H(Q) = -(b^3 - 6 a b c) / (12 c^2)$ telescoping the cone steps. -/
def coboundaryH (Q : BinaryQuadForm ℚ) : ℚ :=
  -(Q.b ^ 3 - 6 * Q.a * Q.b * Q.c) / (12 * Q.c ^ 2)

/-- Definitional unfolding of `PaperLib.NumberTheory.coboundaryH`. -/
theorem coboundaryH_def (Q : BinaryQuadForm ℚ) :
    coboundaryH Q = -(Q.b ^ 3 - 6 * Q.a * Q.b * Q.c) / (12 * Q.c ^ 2) := by
  rfl

/-- Single-step telescoping identity for $E_n = \begin{pmatrix} n & -1 \\ 1 & 0 \end{pmatrix}$:
holds for all $n \in \mathbb{Z}$ and all `Q : BinaryQuadForm ℚ` with `Q.a ≠ 0` and `Q.c ≠ 0`. -/
theorem weightFourCocycle_matE_eq_shintani (n : ℤ) {Q : BinaryQuadForm ℚ}
    (hA : Q.a ≠ 0) (hC : Q.c ≠ 0) :
    weightFourCocycle (matE n) Q =
      -120 * Q.shintaniNegOne + coboundaryH (matE n • Q) - coboundaryH Q := by
  rcases Q with ⟨A, B, C⟩
  rw [BinaryQuadForm.shintaniNegOne_def, coboundaryH_def, coboundaryH_def,
    BinaryQuadForm.gl_smul_def]
  unfold weightFourCocycle quadFormAct
  rw [det_matE]
  have h00 : matE n 0 0 = n := rfl
  have h01 : matE n 0 1 = -1 := rfl
  have h10 : matE n 1 0 = 1 := rfl
  have h11 : matE n 1 1 = 0 := rfl
  simp only [h00, h01, h10, h11, one_ne_zero, ↓reduceIte, Units.val_one, Int.cast_one,
    Int.cast_zero, Int.cast_neg, Int.sign_one, apostol_one_three_one_mod, apostol_two_two_one_mod]
  field_simp [hA, hC]
  ring

/-- Recursive telescoping sum along any chain of cone-step matrices $E_{n_0}, \dots, E_{n_{L-1}}$
acting on forms $Q_L, Q_{L-1}, \dots, Q_0$ with $Q_i = E_{n_i} \cdot Q_{i+1}$. -/
lemma weightFourCocycle_listProdMatE_chain :
    ∀ (ns : List ℤ) (Qend : BinaryQuadForm ℚ),
      (∀ i : Fin ns.length,
        let Qi := listProdMatE (ns.drop (i.1 + 1)) • Qend
        Qi.a ≠ 0 ∧ Qi.c ≠ 0) →
      weightFourCocycle (listProdMatE ns) Qend =
        -120 * ((List.finRange ns.length).map fun i ↦
            (listProdMatE (ns.drop (i.1 + 1)) • Qend).shintaniNegOne).sum +
          coboundaryH (listProdMatE ns • Qend) - coboundaryH Qend
  | [], Qend, _ => by
    simp
  | n :: rest, Qend, hAC => by
    have hAC_rest : ∀ i : Fin rest.length,
        let Qi := listProdMatE (rest.drop (i.1 + 1)) • Qend
        Qi.a ≠ 0 ∧ Qi.c ≠ 0 := fun i ↦ by
      simpa using hAC i.succ
    have hih := weightFourCocycle_listProdMatE_chain rest Qend hAC_rest
    have hQ1 := hAC ⟨0, Nat.succ_pos _⟩
    simp only [Nat.zero_add, List.drop_succ_cons, List.drop_zero] at hQ1
    rw [listProdMatE_cons, weightFourCocycle_mul, det_matE, Units.val_one, Int.cast_one, one_mul,
      weightFourCocycle_matE_eq_shintani n hQ1.1 hQ1.2, hih, ← mul_smul]
    have hsum :
        ((List.finRange (n :: rest).length).map fun i ↦
            (listProdMatE ((n :: rest).drop (i.1 + 1)) • Qend).shintaniNegOne).sum =
          (listProdMatE rest • Qend).shintaniNegOne +
            ((List.finRange rest.length).map fun i ↦
              (listProdMatE (rest.drop (i.1 + 1)) • Qend).shintaniNegOne).sum := by
      rw [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      rfl
    rw [hsum]
    ring

/-- **Closed-cycle telescoping theorem**: along any closed unimodular cone chain
$M_+ = E_{n_0} \cdots E_{n_{L-1}}$ fixing $Q_0$ ($M_+ \cdot Q_0 = Q_0$) with all intermediate
forms having nonzero outer coefficients,
$\psi_{\mathrm{GL}_2}(M_+, Q_0) = -120 \sum_{i=0}^{L-1} Q_{i+1}.\mathrm{shintaniNegOne}$. -/
theorem weightFourCocycle_listProdMatE_closed (ns : List ℤ) (Q₀ : BinaryQuadForm ℚ)
    (hfix : listProdMatE ns • Q₀ = Q₀)
    (hAC : ∀ k < ns.length,
      let Qk := listProdMatE (ns.drop k) • Q₀
      Qk.a ≠ 0 ∧ Qk.c ≠ 0) :
    weightFourCocycle (listProdMatE ns) Q₀ =
      -120 * ((List.finRange ns.length).map fun i ↦
          (listProdMatE (ns.drop (i.1 + 1)) • Q₀).shintaniNegOne).sum := by
  have hAC' : ∀ i : Fin ns.length,
      let Qi := listProdMatE (ns.drop (i.1 + 1)) • Q₀
      Qi.a ≠ 0 ∧ Qi.c ≠ 0 := fun i ↦ by
    by_cases hlt : i.1 + 1 < ns.length
    · exact hAC (i.1 + 1) hlt
    · have heq : ns.drop (i.1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have h0 := hAC 0 (Nat.zero_lt_of_lt i.2)
      simp only [List.drop_zero, hfix] at h0
      simpa only [heq, listProdMatE_nil, one_smul] using h0
  have h := weightFourCocycle_listProdMatE_chain ns Q₀ hAC'
  rw [hfix, add_sub_cancel_right] at h
  exact h

end EigenformsAndTelescoping

end PaperLib.NumberTheory
