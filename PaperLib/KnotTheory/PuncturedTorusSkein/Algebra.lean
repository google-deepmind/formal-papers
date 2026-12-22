module

public import PaperLib.KnotTheory.TorusSkein.Algebra
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Once-Punctured Torus Skein Algebra and Puncture Filling

This module formalizes the Kauffman bracket skein algebra $K_A(\Sigma_{1,1})$ of the
once-punctured torus over an arbitrary commutative ring $R$ with unit parameter $A \in R^\times$
(`KnotTheory.PuncturedTorusSkein R A`), its universal properties, centrality of the Casimir element
$w$ and $\eta = \partial + A^2 + A^{-2}$, and the puncture-filling homomorphism onto the
Frohman--Gelca closed-torus skein algebra $K_A(T^2)$.

## Main declarations

* `KnotTheory.PuncturedTorusSkein.qCommutator`, `KnotTheory.PuncturedTorusSkein.qDiffSq`,
  `KnotTheory.PuncturedTorusSkein.casimirExpr`: $A$-commutator $[u, v]_A = A u v - A^{-1} v u$,
  quantum difference $A^2 - A^{-2}$, and Casimir polynomial.
* `KnotTheory.PuncturedTorusSkein`, `KnotTheory.PuncturedTorusSkein.Generator`,
  `KnotTheory.PuncturedTorusSkein.Rel`: Bullock--Przytycki seven-generator presentation of
  $K_A(\Sigma_{1,1})$.
* `KnotTheory.PuncturedTorusSkein.x`, `KnotTheory.PuncturedTorusSkein.y`,
  `KnotTheory.PuncturedTorusSkein.z`, `KnotTheory.PuncturedTorusSkein.zAlt`,
  `KnotTheory.PuncturedTorusSkein.yAlt`, `KnotTheory.PuncturedTorusSkein.xAlt`,
  `KnotTheory.PuncturedTorusSkein.boundaryLoop`, `KnotTheory.PuncturedTorusSkein.w`,
  `KnotTheory.PuncturedTorusSkein.eta`: curve generators, Casimir element $w$, and shifted
  peripheral element $\eta = \partial + A^2 + A^{-2}$.
* `KnotTheory.PuncturedTorusSkein.lift`, `KnotTheory.PuncturedTorusSkein.liftOfTriple`,
  `KnotTheory.PuncturedTorusSkein.liftSemilinear`, `KnotTheory.PuncturedTorusSkein.hom_ext`,
  `KnotTheory.PuncturedTorusSkein.algEquiv_ext`, `KnotTheory.PuncturedTorusSkein.ringHom_ext`,
  `KnotTheory.PuncturedTorusSkein.induction`: universal properties, semilinear lifts,
  extensionality, and structural induction.
* `KnotTheory.PuncturedTorusSkein.commute_w`, `KnotTheory.PuncturedTorusSkein.w_mem_center`,
  `KnotTheory.PuncturedTorusSkein.commute_boundaryLoop`,
  `KnotTheory.PuncturedTorusSkein.boundaryLoop_mem_center`,
  `KnotTheory.PuncturedTorusSkein.commute_eta`, `KnotTheory.PuncturedTorusSkein.eta_mem_center`:
  centrality of $w$, $\partial$, and $\eta$.
* `KnotTheory.PuncturedTorusSkein.fillPunctureAlgHom`: canonical puncture-filling homomorphism
  $\iota \colon K_A(\Sigma_{1,1}) \toₐ[R] K_A(T^2)$ killing $\eta$.

## References

* Siki Wang, Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole
  Torus*, arXiv:2405.20159 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

namespace PuncturedTorusSkein

section AlgebraicHelpers

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

private lemma val_zpow_neg_two (A : Rˣ) : (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) ^ 2 := by
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma a_inv_mul_sq (A : Rˣ) : (↑A⁻¹ : R) * (A ^ 2 : Rˣ).val = A.val := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

private lemma a_mul_zpow_neg_two (A : Rˣ) : A.val * (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) := by
  rw [← Units.val_mul]; exact congr_arg Units.val (by group)

/-- The $A$-commutator $[u, v]_A := A u v - A^{-1} v u$ in an $R$-algebra $B$. -/
@[expose] def qCommutator (A : Rˣ) (u v : B) : B := A.val • (u * v) - (↑A⁻¹ : R) • (v * u)

/-- Definitional formula for `PuncturedTorusSkein.qCommutator`. -/
theorem qCommutator_def (A : Rˣ) (u v : B) :
    qCommutator A u v = A.val • (u * v) - (↑A⁻¹ : R) • (v * u) := rfl

/-- Evaluation of `qCommutator` under an $R$-algebra homomorphism. -/
@[simp]
theorem map_qCommutator {C : Type*} [Ring C] [Algebra R C] (f : B →ₐ[R] C) (A : Rˣ) (u v : B) :
    f (qCommutator A u v) = qCommutator A (f u) (f v) := by
  simp [qCommutator_def]

/-- The scalar factor $A^2 - A^{-2} \in R$. -/
@[expose] def qDiffSq (A : Rˣ) : R := (A ^ 2 : Rˣ).val - (A ^ (-2 : ℤ) : Rˣ).val

/-- Definitional formula for `PuncturedTorusSkein.qDiffSq`. -/
theorem qDiffSq_def (A : Rˣ) : qDiffSq A = (A ^ 2 : Rˣ).val - (A ^ (-2 : ℤ) : Rˣ).val := rfl

/-- The Bullock--Przytycki Casimir polynomial $A^2 a^2 + A^{-2} b^2 + A^2 c^2 - A a b c$. -/
@[expose] def casimirExpr (A : Rˣ) (a b c : B) : B :=
  (A ^ 2 : Rˣ).val • a ^ 2 + (A ^ (-2 : ℤ) : Rˣ).val • b ^ 2 + (A ^ 2 : Rˣ).val • c ^ 2 -
    A.val • (a * b * c)

/-- Definitional formula for `PuncturedTorusSkein.casimirExpr`. -/
theorem casimirExpr_def (A : Rˣ) (a b c : B) :
    casimirExpr A a b c =
      (A ^ 2 : Rˣ).val • a ^ 2 + (A ^ (-2 : ℤ) : Rˣ).val • b ^ 2 + (A ^ 2 : Rˣ).val • c ^ 2 -
        A.val • (a * b * c) := rfl

/-- Evaluation of `casimirExpr` under an $R$-algebra homomorphism. -/
@[simp]
theorem map_casimirExpr {C : Type*} [Ring C] [Algebra R C] (f : B →ₐ[R] C) (A : Rˣ)
    (a b c : B) : f (casimirExpr A a b c) = casimirExpr A (f a) (f b) (f c) := by
  simp [casimirExpr_def]

private lemma alt_eq_of_skein_resolution {A : Rˣ} {u v c cAlt : B}
    (huv : u * v = A.val • c + (↑A⁻¹ : R) • cAlt) :
    cAlt = A.val • (u * v) - (A ^ 2 : Rˣ).val • c := by
  have h := congr_arg (A.val • ·) huv
  simp only [smul_add, smul_smul, Units.mul_inv, one_smul, ← sq,
    ← Units.val_pow_eq_pow_val] at h
  exact eq_sub_of_add_eq' h.symm

private lemma qCommutator_of_skein_resolutions {A : Rˣ} {u v c cAlt : B}
    (huv : u * v = A.val • c + (↑A⁻¹ : R) • cAlt)
    (hvu : v * u = A.val • cAlt + (↑A⁻¹ : R) • c) :
    qCommutator A u v = qDiffSq A • c := by
  rw [qCommutator_def, huv, hvu, qDiffSq_def, Units.val_pow_eq_pow_val, val_zpow_neg_two]
  simp only [smul_add, smul_smul, Units.mul_inv, Units.inv_mul, one_smul, ← sq, sub_smul]
  abel

private lemma skein_resolution_fwd (A : Rˣ) (u v c : B) :
    u * v = A.val • c + (↑A⁻¹ : R) • (A.val • (u * v) - (A ^ 2 : Rˣ).val • c) := by
  simp only [smul_sub, smul_smul, Units.inv_mul, one_smul, a_inv_mul_sq]
  abel

private lemma skein_resolution_rev {A : Rˣ} {u v c : B}
    (h : qCommutator A u v = qDiffSq A • c) :
    v * u = A.val • (A.val • (u * v) - (A ^ 2 : Rˣ).val • c) + (↑A⁻¹ : R) • c := by
  rw [qCommutator_def, qDiffSq_def, sub_smul] at h
  have h1 : A.val • (u * v) - (A ^ 2 : Rˣ).val • c =
      (↑A⁻¹ : R) • (v * u) - (A ^ (-2 : ℤ) : Rˣ).val • c := by
    rw [sub_eq_iff_eq_add] at h ⊢
    rw [h]
    abel
  have h2 := congr_arg (A.val • ·) h1
  conv at h2 =>
    rhs
    simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, a_mul_zpow_neg_two]
  rw [h2, sub_add_cancel]

private lemma a_sq_mul_left_sq_sub {A : Rˣ} {a b c : B} {r : R}
    (h : qCommutator A a b = r • c) :
    (A ^ 2 : Rˣ).val • (a ^ 2 * b) - (A ^ (-2 : ℤ) : Rˣ).val • (b * a ^ 2) =
      r • (A.val • (a * c) + (↑A⁻¹ : R) • (c * a)) := by
  have hsum := congr_arg₂ (· + ·) (congr_arg (fun t ↦ A.val • (a * t)) h)
    (congr_arg (fun t ↦ (↑A⁻¹ : R) • (t * a)) h)
  simp only [qCommutator_def, mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc,
    smul_smul, Units.mul_inv, Units.inv_mul, one_smul, ← sq, mul_assoc] at hsum
  simp only [Units.val_pow_eq_pow_val, val_zpow_neg_two, smul_add, smul_smul, mul_comm r]
  rw [← hsum]
  simp only [sq, mul_assoc]
  abel

private lemma a_sq_mul_right_sq_sub {A : Rˣ} {a b c : B} {r : R}
    (h : qCommutator A a b = r • c) :
    (A ^ 2 : Rˣ).val • (a * b ^ 2) - (A ^ (-2 : ℤ) : Rˣ).val • (b ^ 2 * a) =
      r • (A.val • (c * b) + (↑A⁻¹ : R) • (b * c)) := by
  have hop := a_sq_mul_left_sq_sub (A := A) (a := MulOpposite.op b) (b := MulOpposite.op a)
    (c := MulOpposite.op c) (by
      rw [qCommutator_def, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul,
        ← MulOpposite.op_smul, ← MulOpposite.op_sub]
      change MulOpposite.op (qCommutator A a b) = MulOpposite.op (r • c)
      rw [h])
  simpa [qCommutator_def, sq, ← MulOpposite.op_mul, ← MulOpposite.op_smul, ← MulOpposite.op_sub,
    ← MulOpposite.op_add] using congr_arg MulOpposite.unop hop

private lemma casimirExpr_cyclic {A : Rˣ} {a b c : B}
    (hab : qCommutator A a b = qDiffSq A • c)
    (hca : qCommutator A c a = qDiffSq A • b) :
    casimirExpr A a b c = casimirExpr A b c a := by
  have h1 := congr_arg (· * c) hab
  have h2 := congr_arg (b * ·) hca
  simp only [qCommutator_def, qDiffSq_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    sub_smul, ← sq, mul_assoc] at h1 h2
  rw [sub_eq_iff_eq_add] at h1 h2
  simp only [casimirExpr_def, mul_assoc, h1, h2]
  abel

private lemma casimirExpr_comm_fst {A : Rˣ} {a b c : B}
    (hab : qCommutator A a b = qDiffSq A • c)
    (hca : qCommutator A c a = qDiffSq A • b) :
    casimirExpr A a b c * a = a * casimirExpr A a b c := by
  have h12 :
      (A ^ 2 : Rˣ).val • (c ^ 2 * a) - (A ^ (-2 : ℤ) : Rˣ).val • (a * c ^ 2) =
        (A ^ 2 : Rˣ).val • (a * b ^ 2) - (A ^ (-2 : ℤ) : Rˣ).val • (b ^ 2 * a) :=
    (a_sq_mul_left_sq_sub hca).trans (a_sq_mul_right_sq_sub hab).symm
  rw [sub_eq_iff_eq_add] at h12
  conv_rhs => rw [casimirExpr_cyclic hab hca]
  simp only [casimirExpr_def, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
    ← pow_succ', ← pow_succ, mul_assoc, h12]
  abel

end AlgebraicHelpers

/-! ### 1. Presentation and Universal Property of $K_A(\Sigma_{1,1})$ -/

/-- The seven Bullock--Przytycki generators of $K_A(\Sigma_{1,1})$: the simple closed curves
$x, y, z$, their opposite smoothings $z'', y'', x''$, and the boundary-parallel loop $\partial$. -/
inductive Generator : Type
  | x | y | z | zAlt | yAlt | xAlt | boundaryLoop
  deriving DecidableEq, Repr

/-- The six Kauffman crossing resolution relations and the boundary-loop relation presenting
$K_A(\Sigma_{1,1})$ on `FreeAlgebra R Generator`. -/
inductive Rel {R : Type*} [CommRing R] (A : Rˣ) :
    FreeAlgebra R Generator → FreeAlgebra R Generator → Prop
  | xy : Rel A (FreeAlgebra.ι R .x * FreeAlgebra.ι R .y)
      (A.val • FreeAlgebra.ι R .z + (↑A⁻¹ : R) • FreeAlgebra.ι R .zAlt)
  | yx : Rel A (FreeAlgebra.ι R .y * FreeAlgebra.ι R .x)
      (A.val • FreeAlgebra.ι R .zAlt + (↑A⁻¹ : R) • FreeAlgebra.ι R .z)
  | zx : Rel A (FreeAlgebra.ι R .z * FreeAlgebra.ι R .x)
      (A.val • FreeAlgebra.ι R .y + (↑A⁻¹ : R) • FreeAlgebra.ι R .yAlt)
  | xz : Rel A (FreeAlgebra.ι R .x * FreeAlgebra.ι R .z)
      (A.val • FreeAlgebra.ι R .yAlt + (↑A⁻¹ : R) • FreeAlgebra.ι R .y)
  | yz : Rel A (FreeAlgebra.ι R .y * FreeAlgebra.ι R .z)
      (A.val • FreeAlgebra.ι R .x + (↑A⁻¹ : R) • FreeAlgebra.ι R .xAlt)
  | zy : Rel A (FreeAlgebra.ι R .z * FreeAlgebra.ι R .y)
      (A.val • FreeAlgebra.ι R .xAlt + (↑A⁻¹ : R) • FreeAlgebra.ι R .x)
  | boundary : Rel A (FreeAlgebra.ι R .boundaryLoop)
      (((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1 -
        casimirExpr A (FreeAlgebra.ι R .x) (FreeAlgebra.ι R .y) (FreeAlgebra.ι R .z))

end PuncturedTorusSkein

/-- The Kauffman bracket skein algebra $K_A(\Sigma_{1,1})$ of the once-punctured torus over a
commutative ring $R$ with unit parameter $A \in R^\times$. -/
abbrev PuncturedTorusSkein (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  RingQuot (PuncturedTorusSkein.Rel (R := R) A)

namespace PuncturedTorusSkein

section Presentation

variable {R : Type*} [CommRing R]

/-- The canonical quotient homomorphism `FreeAlgebra R Generator →ₐ[R] PuncturedTorusSkein R A`. -/
@[expose] def ofFreeAlgebra (A : Rˣ) : FreeAlgebra R Generator →ₐ[R] PuncturedTorusSkein R A :=
  RingQuot.mkAlgHom R (Rel A)

/-- Definitional formula for `ofFreeAlgebra`. -/
theorem ofFreeAlgebra_def (A : Rˣ) :
    ofFreeAlgebra (R := R) A = RingQuot.mkAlgHom R (Rel A) := rfl

/-- The meridian curve generator $x = (1, 0)_T \in K_A(\Sigma_{1,1})$. -/
@[expose] def x (A : Rˣ) : PuncturedTorusSkein R A := ofFreeAlgebra A (FreeAlgebra.ι R .x)

/-- The longitude curve generator $y = (0, 1)_T \in K_A(\Sigma_{1,1})$. -/
@[expose] def y (A : Rˣ) : PuncturedTorusSkein R A := ofFreeAlgebra A (FreeAlgebra.ι R .y)

/-- The $(1, 1)$ curve generator $z = (1, 1)_T \in K_A(\Sigma_{1,1})$. -/
@[expose] def z (A : Rˣ) : PuncturedTorusSkein R A := ofFreeAlgebra A (FreeAlgebra.ι R .z)

/-- The opposite-smoothing curve $z'' = (1, -1)_T \in K_A(\Sigma_{1,1})$. -/
@[expose] def zAlt (A : Rˣ) : PuncturedTorusSkein R A := ofFreeAlgebra A (FreeAlgebra.ι R .zAlt)

/-- The opposite-smoothing curve $y'' = (2, 1)_T \in K_A(\Sigma_{1,1})$. -/
@[expose] def yAlt (A : Rˣ) : PuncturedTorusSkein R A := ofFreeAlgebra A (FreeAlgebra.ι R .yAlt)

/-- The opposite-smoothing curve $x'' = (1, 2)_T \in K_A(\Sigma_{1,1})$. -/
@[expose] def xAlt (A : Rˣ) : PuncturedTorusSkein R A := ofFreeAlgebra A (FreeAlgebra.ι R .xAlt)

/-- The boundary-parallel peripheral loop $\partial \in K_A(\Sigma_{1,1})$. -/
@[expose] def boundaryLoop (A : Rˣ) : PuncturedTorusSkein R A :=
  ofFreeAlgebra A (FreeAlgebra.ι R .boundaryLoop)

/-- The Casimir element $w = A^2 x^2 + A^{-2} y^2 + A^2 z^2 - A x y z \in K_A(\Sigma_{1,1})$. -/
@[expose] def w (A : Rˣ) : PuncturedTorusSkein R A := casimirExpr A (x A) (y A) (z A)

/-- The shifted central element $\eta = \partial + (A^2 + A^{-2}) \cdot 1 \in K_A(\Sigma_{1,1})$. -/
@[expose] def eta (A : Rˣ) : PuncturedTorusSkein R A :=
  boundaryLoop A + ((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1

/-- Definitional formula for `w`. -/
theorem w_def (A : Rˣ) : w (R := R) A = casimirExpr A (x A) (y A) (z A) := rfl

/-- Definitional formula for `eta`. -/
theorem eta_def (A : Rˣ) :
    eta (R := R) A = boundaryLoop A + ((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1 := rfl

/-- Crossing resolution $x y = A z + A^{-1} z''$ in $K_A(\Sigma_{1,1})$. -/
theorem x_mul_y (A : Rˣ) : x (R := R) A * y A = A.val • z A + (↑A⁻¹ : R) • zAlt A := by
  simpa [x, y, z, zAlt, ofFreeAlgebra] using RingQuot.mkAlgHom_rel R (Rel.xy (R := R) (A := A))

/-- Crossing resolution $y x = A z'' + A^{-1} z$ in $K_A(\Sigma_{1,1})$. -/
theorem y_mul_x (A : Rˣ) : y (R := R) A * x A = A.val • zAlt A + (↑A⁻¹ : R) • z A := by
  simpa [x, y, z, zAlt, ofFreeAlgebra] using RingQuot.mkAlgHom_rel R (Rel.yx (R := R) (A := A))

/-- Crossing resolution $z x = A y + A^{-1} y''$ in $K_A(\Sigma_{1,1})$. -/
theorem z_mul_x (A : Rˣ) : z (R := R) A * x A = A.val • y A + (↑A⁻¹ : R) • yAlt A := by
  simpa [x, y, z, yAlt, ofFreeAlgebra] using RingQuot.mkAlgHom_rel R (Rel.zx (R := R) (A := A))

/-- Crossing resolution $x z = A y'' + A^{-1} y$ in $K_A(\Sigma_{1,1})$. -/
theorem x_mul_z (A : Rˣ) : x (R := R) A * z A = A.val • yAlt A + (↑A⁻¹ : R) • y A := by
  simpa [x, y, z, yAlt, ofFreeAlgebra] using RingQuot.mkAlgHom_rel R (Rel.xz (R := R) (A := A))

/-- Crossing resolution $y z = A x + A^{-1} x''$ in $K_A(\Sigma_{1,1})$. -/
theorem y_mul_z (A : Rˣ) : y (R := R) A * z A = A.val • x A + (↑A⁻¹ : R) • xAlt A := by
  simpa [x, y, z, xAlt, ofFreeAlgebra] using RingQuot.mkAlgHom_rel R (Rel.yz (R := R) (A := A))

/-- Crossing resolution $z y = A x'' + A^{-1} x$ in $K_A(\Sigma_{1,1})$. -/
theorem z_mul_y (A : Rˣ) : z (R := R) A * y A = A.val • xAlt A + (↑A⁻¹ : R) • x A := by
  simpa [x, y, z, xAlt, ofFreeAlgebra] using RingQuot.mkAlgHom_rel R (Rel.zy (R := R) (A := A))

/-- Boundary-loop relation $\partial = (A^2 + A^{-2}) \cdot 1 - w$ in $K_A(\Sigma_{1,1})$. -/
theorem boundaryLoop_eq (A : Rˣ) :
    boundaryLoop (R := R) A = ((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1 - w A := by
  simpa [boundaryLoop, w, x, y, z, ofFreeAlgebra] using
    RingQuot.mkAlgHom_rel R (Rel.boundary (R := R) (A := A))

/-- Expression of $\eta$ via the Casimir element: $\eta = 2(A^2 + A^{-2}) \cdot 1 - w$. -/
theorem eta_eq_sub_w (A : Rˣ) :
    eta (R := R) A =
      (2 : R) • (((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1) - w A := by
  rw [eta_def, boundaryLoop_eq, two_smul]
  abel

/-- Opposite smoothing $z'' = A x y - A^2 z$. -/
theorem zAlt_eq (A : Rˣ) : zAlt (R := R) A = A.val • (x A * y A) - (A ^ 2 : Rˣ).val • z A :=
  alt_eq_of_skein_resolution (x_mul_y A)

/-- Opposite smoothing $y'' = A z x - A^2 y$. -/
theorem yAlt_eq (A : Rˣ) : yAlt (R := R) A = A.val • (z A * x A) - (A ^ 2 : Rˣ).val • y A :=
  alt_eq_of_skein_resolution (z_mul_x A)

/-- Opposite smoothing $x'' = A y z - A^2 x$. -/
theorem xAlt_eq (A : Rˣ) : xAlt (R := R) A = A.val • (y A * z A) - (A ^ 2 : Rˣ).val • x A :=
  alt_eq_of_skein_resolution (y_mul_z A)

/-- Cyclic $A$-commutator relation $[x, y]_A = (A^2 - A^{-2}) z$. -/
@[simp]
theorem qCommutator_x_y (A : Rˣ) : qCommutator A (x (R := R) A) (y A) = qDiffSq A • z A :=
  qCommutator_of_skein_resolutions (x_mul_y A) (y_mul_x A)

/-- Cyclic $A$-commutator relation $[z, x]_A = (A^2 - A^{-2}) y$. -/
@[simp]
theorem qCommutator_z_x (A : Rˣ) : qCommutator A (z (R := R) A) (x A) = qDiffSq A • y A :=
  qCommutator_of_skein_resolutions (z_mul_x A) (x_mul_z A)

/-- Cyclic $A$-commutator relation $[y, z]_A = (A^2 - A^{-2}) x$. -/
@[simp]
theorem qCommutator_y_z (A : Rˣ) : qCommutator A (y (R := R) A) (z A) = qDiffSq A • x A :=
  qCommutator_of_skein_resolutions (y_mul_z A) (z_mul_y A)

section Universal

variable {B : Type*} [Ring B] [Algebra R B]

/-- Universal property of `PuncturedTorusSkein R A`: any seven-tuple satisfying the Kauffman
crossing and boundary-loop relations induces an $R$-algebra homomorphism. -/
def lift (A : Rˣ) (x' y' z' zAlt' yAlt' xAlt' d' : B)
    (hxy : x' * y' = A.val • z' + (↑A⁻¹ : R) • zAlt')
    (hyx : y' * x' = A.val • zAlt' + (↑A⁻¹ : R) • z')
    (hzx : z' * x' = A.val • y' + (↑A⁻¹ : R) • yAlt')
    (hxz : x' * z' = A.val • yAlt' + (↑A⁻¹ : R) • y')
    (hyz : y' * z' = A.val • x' + (↑A⁻¹ : R) • xAlt')
    (hzy : z' * y' = A.val • xAlt' + (↑A⁻¹ : R) • x')
    (hb : d' = ((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1 - casimirExpr A x' y' z') :
    PuncturedTorusSkein R A →ₐ[R] B :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun g ↦ match g with
      | .x => x' | .y => y' | .z => z'
      | .zAlt => zAlt' | .yAlt => yAlt' | .xAlt => xAlt' | .boundaryLoop => d'), by
      rintro _ _ (_ | _ | _ | _ | _ | _ | _) <;> simpa using ‹_›⟩

section LiftSimp

variable {A : Rˣ} {x' y' z' zAlt' yAlt' xAlt' d' : B}
variable {hxy : x' * y' = A.val • z' + (↑A⁻¹ : R) • zAlt'}
  {hyx : y' * x' = A.val • zAlt' + (↑A⁻¹ : R) • z'}
  {hzx : z' * x' = A.val • y' + (↑A⁻¹ : R) • yAlt'}
  {hxz : x' * z' = A.val • yAlt' + (↑A⁻¹ : R) • y'}
  {hyz : y' * z' = A.val • x' + (↑A⁻¹ : R) • xAlt'}
  {hzy : z' * y' = A.val • xAlt' + (↑A⁻¹ : R) • x'}
  {hb : d' = ((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1 - casimirExpr A x' y' z'}

@[simp]
theorem lift_x :
    lift A x' y' z' zAlt' yAlt' xAlt' d' hxy hyx hzx hxz hyz hzy hb (x A) = x' := by
  simp [lift, x, ofFreeAlgebra]

@[simp]
theorem lift_y :
    lift A x' y' z' zAlt' yAlt' xAlt' d' hxy hyx hzx hxz hyz hzy hb (y A) = y' := by
  simp [lift, y, ofFreeAlgebra]

@[simp]
theorem lift_z :
    lift A x' y' z' zAlt' yAlt' xAlt' d' hxy hyx hzx hxz hyz hzy hb (z A) = z' := by
  simp [lift, z, ofFreeAlgebra]

@[simp]
theorem lift_zAlt :
    lift A x' y' z' zAlt' yAlt' xAlt' d' hxy hyx hzx hxz hyz hzy hb (zAlt A) = zAlt' := by
  simp [lift, zAlt, ofFreeAlgebra]

@[simp]
theorem lift_yAlt :
    lift A x' y' z' zAlt' yAlt' xAlt' d' hxy hyx hzx hxz hyz hzy hb (yAlt A) = yAlt' := by
  simp [lift, yAlt, ofFreeAlgebra]

@[simp]
theorem lift_xAlt :
    lift A x' y' z' zAlt' yAlt' xAlt' d' hxy hyx hzx hxz hyz hzy hb (xAlt A) = xAlt' := by
  simp [lift, xAlt, ofFreeAlgebra]

@[simp]
theorem lift_boundaryLoop :
    lift A x' y' z' zAlt' yAlt' xAlt' d' hxy hyx hzx hxz hyz hzy hb (boundaryLoop A) = d' := by
  simp [lift, boundaryLoop, ofFreeAlgebra]

end LiftSimp

/-- Three-generator universal property of `PuncturedTorusSkein R A`: any triple $(x', y', z')$
in an $R$-algebra $B$ satisfying the three cyclic $A$-commutator relations induces an $R$-algebra
homomorphism $K_A(\Sigma_{1,1}) \toₐ[R] B$. -/
def liftOfTriple (A : Rˣ) (x' y' z' : B)
    (hxy : qCommutator A x' y' = qDiffSq A • z')
    (hzx : qCommutator A z' x' = qDiffSq A • y')
    (hyz : qCommutator A y' z' = qDiffSq A • x') :
    PuncturedTorusSkein R A →ₐ[R] B :=
  lift A x' y' z'
    (A.val • (x' * y') - (A ^ 2 : Rˣ).val • z')
    (A.val • (z' * x') - (A ^ 2 : Rˣ).val • y')
    (A.val • (y' * z') - (A ^ 2 : Rˣ).val • x')
    (((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • 1 - casimirExpr A x' y' z')
    (skein_resolution_fwd A x' y' z') (skein_resolution_rev hxy)
    (skein_resolution_fwd A z' x' y') (skein_resolution_rev hzx)
    (skein_resolution_fwd A y' z' x') (skein_resolution_rev hyz) rfl

@[simp]
theorem liftOfTriple_x {A : Rˣ} {x' y' z' : B} {hxy hzx hyz} :
    liftOfTriple A x' y' z' hxy hzx hyz (x A) = x' := by
  simp [liftOfTriple]

@[simp]
theorem liftOfTriple_y {A : Rˣ} {x' y' z' : B} {hxy hzx hyz} :
    liftOfTriple A x' y' z' hxy hzx hyz (y A) = y' := by
  simp [liftOfTriple]

@[simp]
theorem liftOfTriple_z {A : Rˣ} {x' y' z' : B} {hxy hzx hyz} :
    liftOfTriple A x' y' z' hxy hzx hyz (z A) = z' := by
  simp [liftOfTriple]

/-- Extensionality for $R$-algebra homomorphisms out of `PuncturedTorusSkein R A`. -/
@[ext]
theorem hom_ext {A : Rˣ} {f g : PuncturedTorusSkein R A →ₐ[R] B}
    (hx : f (x A) = g (x A)) (hy : f (y A) = g (y A)) (hz : f (z A) = g (z A)) : f = g := by
  have hzAlt : f (zAlt A) = g (zAlt A) := by simp [zAlt_eq, hx, hy, hz]
  have hyAlt : f (yAlt A) = g (yAlt A) := by simp [yAlt_eq, hx, hy, hz]
  have hxAlt : f (xAlt A) = g (xAlt A) := by simp [xAlt_eq, hx, hy, hz]
  have hw : f (w A) = g (w A) := by rw [w_def, map_casimirExpr, hx, hy, hz, ← map_casimirExpr]
  have hb : f (boundaryLoop A) = g (boundaryLoop A) := by simp [boundaryLoop_eq, hw]
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext g
  cases g <;> assumption

/-- Structural induction principle for `PuncturedTorusSkein R A`. -/
theorem induction {A : Rˣ} {motive : PuncturedTorusSkein R A → Prop}
    (grade0 : ∀ r : R, motive (algebraMap R (PuncturedTorusSkein R A) r))
    (hx : motive (x A)) (hy : motive (y A)) (hz : motive (z A))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (a : PuncturedTorusSkein R A) : motive a := by
  let S : Subalgebra R (PuncturedTorusSkein R A) :=
    Algebra.adjoin R ({x A, y A, z A} : Set (PuncturedTorusSkein R A))
  have hmem : ∀ u, u ∈ S → motive u := by
    intro u hu
    induction hu using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with rfl | rfl | rfl
      exacts [hx, hy, hz]
    | algebraMap r => exact grade0 r
    | add _ _ _ _ ha hb => exact add _ _ ha hb
    | mul _ _ _ _ ha hb => exact mul _ _ ha hb
  have hxS : x A ∈ S := Algebra.subset_adjoin (by simp)
  have hyS : y A ∈ S := Algebra.subset_adjoin (by simp)
  have hzS : z A ∈ S := Algebra.subset_adjoin (by simp)
  let proj : PuncturedTorusSkein R A →ₐ[R] S :=
    liftOfTriple (R := R) A ⟨x A, hxS⟩ ⟨y A, hyS⟩ ⟨z A, hzS⟩
      (Subtype.ext (qCommutator_x_y A))
      (Subtype.ext (qCommutator_z_x A))
      (Subtype.ext (qCommutator_y_z A))
  have hid : S.val.comp proj = AlgHom.id R (PuncturedTorusSkein R A) := by
    apply hom_ext <;> simp [proj]
  have ha : (proj a).val = a := DFunLike.congr_fun hid a
  rw [← ha]
  exact hmem _ (proj a).property

end Universal

/-- Extensionality for $R$-algebra automorphisms of `PuncturedTorusSkein R A`. -/
@[ext]
theorem algEquiv_ext {A : Rˣ}
    {e₁ e₂ : PuncturedTorusSkein R A ≃ₐ[R] PuncturedTorusSkein R A}
    (hx : e₁ (x A) = e₂ (x A)) (hy : e₁ (y A) = e₂ (y A)) (hz : e₁ (z A) = e₂ (z A)) :
    e₁ = e₂ :=
  AlgEquiv.coe_toAlgHom_injective (hom_ext hx hy hz)

section SemilinearLift

private structure SemilinearTarget {R' : Type*} [CommRing R']
    (σ : R →+* R') (B : Type*) where
  val : B

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [Zero B] :
    Zero (SemilinearTarget σ B) := ⟨⟨0⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [Add B] :
    Add (SemilinearTarget σ B) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [Neg B] :
    Neg (SemilinearTarget σ B) := ⟨fun a ↦ ⟨-a.val⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [Sub B] :
    Sub (SemilinearTarget σ B) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [One B] :
    One (SemilinearTarget σ B) := ⟨⟨1⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [Mul B] :
    Mul (SemilinearTarget σ B) := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [AddCommGroup B] :
    SMul ℕ (SemilinearTarget σ B) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [AddCommGroup B] :
    SMul ℤ (SemilinearTarget σ B) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [Ring B] :
    NatCast (SemilinearTarget σ B) := ⟨fun n ↦ ⟨n⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [Ring B] :
    IntCast (SemilinearTarget σ B) := ⟨fun n ↦ ⟨n⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [Ring B] :
    Pow (SemilinearTarget σ B) ℕ := ⟨fun a n ↦ ⟨a.val ^ n⟩⟩

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [AddCommGroup B] :
    AddCommGroup (SemilinearTarget σ B) :=
  Function.Injective.addCommGroup SemilinearTarget.val
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SemilinearTarget.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance {R' : Type*} [CommRing R'] (σ : R →+* R') (B : Type*) [Ring B] :
    Ring (SemilinearTarget σ B) :=
  { (inferInstance : AddCommGroup (SemilinearTarget σ B)) with
    mul := (· * ·)
    one := 1
    zero_mul := fun a ↦ congrArg SemilinearTarget.mk (zero_mul a.val)
    mul_zero := fun a ↦ congrArg SemilinearTarget.mk (mul_zero a.val)
    one_mul := fun a ↦ congrArg SemilinearTarget.mk (one_mul a.val)
    mul_one := fun a ↦ congrArg SemilinearTarget.mk (mul_one a.val)
    mul_assoc := fun a b c ↦ congrArg SemilinearTarget.mk (mul_assoc a.val b.val c.val)
    left_distrib := fun a b c ↦ congrArg SemilinearTarget.mk (left_distrib a.val b.val c.val)
    right_distrib := fun a b c ↦ congrArg SemilinearTarget.mk (right_distrib a.val b.val c.val)
    npow := fun n a ↦ ⟨a.val ^ n⟩
    npow_zero := fun a ↦ congrArg SemilinearTarget.mk (pow_zero a.val)
    npow_succ := fun n a ↦ congrArg SemilinearTarget.mk (pow_succ a.val n)
    natCast := fun n ↦ ⟨n⟩
    natCast_zero := congrArg SemilinearTarget.mk Nat.cast_zero
    natCast_succ := fun n ↦ congrArg SemilinearTarget.mk (Nat.cast_succ n)
    intCast := fun n ↦ ⟨n⟩
    intCast_ofNat := fun n ↦ congrArg SemilinearTarget.mk (Int.cast_natCast n)
    intCast_negSucc := fun n ↦ congrArg SemilinearTarget.mk (Int.cast_negSucc n) }

private instance {R' : Type*} [CommRing R'] (σ : R →+* R')
    (B : Type*) [Ring B] [Algebra R' B] : Algebra R (SemilinearTarget σ B) where
  smul r a := ⟨σ r • a.val⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R' B (σ r)⟩
      map_one' := congrArg SemilinearTarget.mk (by simp)
      map_mul' := fun r s ↦ congrArg SemilinearTarget.mk (by simp)
      map_zero' := congrArg SemilinearTarget.mk (by simp)
      map_add' := fun r s ↦ congrArg SemilinearTarget.mk (by simp) }
  commutes' r a := congrArg SemilinearTarget.mk (Algebra.commutes (σ r) a.val)
  smul_def' r a := congrArg SemilinearTarget.mk (Algebra.smul_def (σ r) a.val)

private lemma qCommutator_semilinearTarget {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B]
    (σ : R →+* R') {A : Rˣ} {A' : R'ˣ} (hσA : σ A.val = A'.val) (u v c : B)
    (h : qCommutator A' u v = qDiffSq A' • c) :
    qCommutator A (⟨u⟩ : SemilinearTarget σ B) ⟨v⟩ = qDiffSq A • ⟨c⟩ := by
  have hunit : Units.map σ.toMonoidHom A = A' := Units.ext hσA
  have hσInv : σ (↑A⁻¹ : R) = (↑A'⁻¹ : R') := by
    rw [← hunit]
    simp [Units.coe_map_inv]
  have hσSq : σ (A ^ 2 : Rˣ).val = (A' ^ 2 : R'ˣ).val := by
    simp only [Units.val_pow_eq_pow_val, map_pow, hσA]
  have hσNegSq : σ (A ^ (-2 : ℤ) : Rˣ).val = (A' ^ (-2 : ℤ) : R'ˣ).val := by
    simp only [val_zpow_neg_two, map_pow, hσInv]
  rw [qCommutator_def]
  apply congrArg SemilinearTarget.mk
  change σ A.val • (u * v) - σ (↑A⁻¹ : R) • (v * u) = σ (qDiffSq A) • c
  rw [hσA, hσInv, qDiffSq_def, map_sub, hσSq, hσNegSq]
  simpa [qCommutator_def, qDiffSq_def] using h

/-- Universal $\sigma$-semilinear ring homomorphism out of `PuncturedTorusSkein R A` into an
$R'$-algebra $B$ along a ring homomorphism $\sigma \colon R \to+* R'$ carrying $A$ to $A'$. -/
def liftSemilinear {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B]
    (σ : R →+* R') (A : Rˣ) (A' : R'ˣ) (hσA : σ A.val = A'.val)
    (x' y' z' : B)
    (hxy : qCommutator A' x' y' = qDiffSq A' • z')
    (hzx : qCommutator A' z' x' = qDiffSq A' • y')
    (hyz : qCommutator A' y' z' = qDiffSq A' • x') :
    PuncturedTorusSkein R A →+* B :=
  let f : PuncturedTorusSkein R A →ₐ[R] SemilinearTarget σ B :=
    liftOfTriple A ⟨x'⟩ ⟨y'⟩ ⟨z'⟩
      (qCommutator_semilinearTarget σ hσA x' y' z' hxy)
      (qCommutator_semilinearTarget σ hσA z' x' y' hzx)
      (qCommutator_semilinearTarget σ hσA y' z' x' hyz)
  { toFun := fun u ↦ (f u).val
    map_one' := congrArg SemilinearTarget.val f.map_one
    map_mul' := fun a b ↦ congrArg SemilinearTarget.val (f.map_mul a b)
    map_zero' := congrArg SemilinearTarget.val f.map_zero
    map_add' := fun a b ↦ congrArg SemilinearTarget.val (f.map_add a b) }

@[simp]
theorem liftSemilinear_x {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B]
    {σ : R →+* R'} {A : Rˣ} {A' : R'ˣ} {hσA : σ A.val = A'.val}
    {x' y' z' : B} {hxy hzx hyz} :
    liftSemilinear σ A A' hσA x' y' z' hxy hzx hyz (x A) = x' := by
  dsimp [liftSemilinear]
  rw [liftOfTriple_x]

@[simp]
theorem liftSemilinear_y {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B]
    {σ : R →+* R'} {A : Rˣ} {A' : R'ˣ} {hσA : σ A.val = A'.val}
    {x' y' z' : B} {hxy hzx hyz} :
    liftSemilinear σ A A' hσA x' y' z' hxy hzx hyz (y A) = y' := by
  dsimp [liftSemilinear]
  rw [liftOfTriple_y]

@[simp]
theorem liftSemilinear_z {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B]
    {σ : R →+* R'} {A : Rˣ} {A' : R'ˣ} {hσA : σ A.val = A'.val}
    {x' y' z' : B} {hxy hzx hyz} :
    liftSemilinear σ A A' hσA x' y' z' hxy hzx hyz (z A) = z' := by
  dsimp [liftSemilinear]
  rw [liftOfTriple_z]

@[simp]
theorem liftSemilinear_smul {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B]
    {σ : R →+* R'} {A : Rˣ} {A' : R'ˣ} {hσA : σ A.val = A'.val}
    {x' y' z' : B} {hxy hzx hyz} (r : R) (a : PuncturedTorusSkein R A) :
    liftSemilinear σ A A' hσA x' y' z' hxy hzx hyz (r • a) =
      σ r • liftSemilinear σ A A' hσA x' y' z' hxy hzx hyz a := by
  dsimp [liftSemilinear]
  rw [map_smul]
  rfl

/-- Extensionality for $\sigma$-semilinear ring homomorphisms out of `PuncturedTorusSkein R A`. -/
theorem ringHom_ext {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B]
    (σ : R →+* R') {A : Rˣ} {f g : PuncturedTorusSkein R A →+* B}
    (hf : ∀ r a, f (r • a) = σ r • f a) (hg : ∀ r a, g (r • a) = σ r • g a)
    (hx : f (x A) = g (x A)) (hy : f (y A) = g (y A)) (hz : f (z A) = g (z A)) : f = g := by
  refine RingHom.ext fun a ↦ ?_
  induction a using induction with
  | grade0 r => rw [Algebra.algebraMap_eq_smul_one, hf, hg, map_one, map_one]
  | hx => exact hx
  | hy => exact hy
  | hz => exact hz
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul _ _ ha hb => rw [map_mul, map_mul, ha, hb]

end SemilinearLift

section Centrality

/-- The Casimir element $w$ commutes with every element of $K_A(\Sigma_{1,1})$. -/
theorem commute_w (A : Rˣ) (a : PuncturedTorusSkein R A) : Commute (w A) a := by
  change w A * a = a * w A
  induction a using induction with
  | grade0 r => exact (Algebra.commutes r (w A)).symm
  | hx => rw [w_def]; exact casimirExpr_comm_fst (qCommutator_x_y A) (qCommutator_z_x A)
  | hy =>
    rw [w_def, casimirExpr_cyclic (qCommutator_x_y A) (qCommutator_z_x A)]
    exact casimirExpr_comm_fst (qCommutator_y_z A) (qCommutator_x_y A)
  | hz =>
    rw [w_def, casimirExpr_cyclic (qCommutator_x_y A) (qCommutator_z_x A),
      casimirExpr_cyclic (qCommutator_y_z A) (qCommutator_x_y A)]
    exact casimirExpr_comm_fst (qCommutator_z_x A) (qCommutator_y_z A)
  | add _ _ ha hb => rw [mul_add, add_mul, ha, hb]
  | mul _ _ ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

/-- The Casimir element $w$ lies in the center of $K_A(\Sigma_{1,1})$. -/
theorem w_mem_center (A : Rˣ) : w A ∈ Subalgebra.center R (PuncturedTorusSkein R A) :=
  Subalgebra.mem_center_iff.mpr fun a ↦ (commute_w A a).symm

/-- The boundary-parallel loop $\partial$ commutes with every element of $K_A(\Sigma_{1,1})$. -/
theorem commute_boundaryLoop (A : Rˣ) (a : PuncturedTorusSkein R A) :
    Commute (boundaryLoop A) a := by
  rw [boundaryLoop_eq]
  exact ((Commute.one_left a).smul_left _).sub_left (commute_w A a)

/-- The boundary-parallel loop $\partial$ lies in the center of $K_A(\Sigma_{1,1})$. -/
theorem boundaryLoop_mem_center (A : Rˣ) :
    boundaryLoop A ∈ Subalgebra.center R (PuncturedTorusSkein R A) :=
  Subalgebra.mem_center_iff.mpr fun a ↦ (commute_boundaryLoop A a).symm

/-- The shifted peripheral element $\eta$ commutes with every element of $K_A(\Sigma_{1,1})$. -/
theorem commute_eta (A : Rˣ) (a : PuncturedTorusSkein R A) : Commute (eta A) a := by
  rw [eta_def]
  exact (commute_boundaryLoop A a).add_left ((Commute.one_left a).smul_left _)

/-- The shifted peripheral element $\eta$ lies in the center of $K_A(\Sigma_{1,1})$. -/
theorem eta_mem_center (A : Rˣ) : eta A ∈ Subalgebra.center R (PuncturedTorusSkein R A) :=
  Subalgebra.mem_center_iff.mpr fun a ↦ (commute_eta A a).symm

end Centrality

/-! ### 2. Puncture-Filling Homomorphism onto $K_A(T^2)$ -/

section FillPuncture

/-- The canonical puncture-filling $R$-algebra homomorphism
$\iota \colon K_A(\Sigma_{1,1}) \toₐ[R] K_A(T^2)$ into the Frohman--Gelca torus skein algebra. -/
noncomputable def fillPunctureAlgHom (A : Rˣ) :
    PuncturedTorusSkein R A →ₐ[R] TorusSkein R A :=
  lift A (TorusSkein.curve R A 1 0) (TorusSkein.curve R A 0 1) (TorusSkein.curve R A 1 1)
    (TorusSkein.curve R A 1 (-1)) (TorusSkein.curve R A 2 1) (TorusSkein.curve R A 1 2)
    (-(((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • (1 : TorusSkein R A)))
    (by
      rw [TorusSkein.curve_mul_curve]
      simp [Units.smul_def])
    (by
      rw [TorusSkein.curve_mul_curve]
      have hneg : TorusSkein.curve R A (-1) 1 = TorusSkein.curve R A 1 (-1) := by
        rw [← TorusSkein.curve_neg]; simp
      simp [hneg, Units.smul_def, add_comm])
    (by
      rw [TorusSkein.curve_mul_curve]
      simp [Units.smul_def, add_comm])
    (by
      rw [TorusSkein.curve_mul_curve]
      have hneg : TorusSkein.curve R A 0 (-1) = TorusSkein.curve R A 0 1 := by
        rw [← TorusSkein.curve_neg]; simp
      simp [hneg, Units.smul_def])
    (by
      rw [TorusSkein.curve_mul_curve]
      have hneg : TorusSkein.curve R A (-1) 0 = TorusSkein.curve R A 1 0 := by
        rw [← TorusSkein.curve_neg]; simp
      simp [hneg, Units.smul_def, add_comm])
    (by
      rw [TorusSkein.curve_mul_curve]
      simp [Units.smul_def])
    (by
      have h21 : (2 : R) • (1 : TorusSkein R A) = 1 + 1 := by
        rw [← one_add_one_eq_two, add_smul, one_smul]
      have hsq1 : TorusSkein.curve R A 1 0 ^ 2 = TorusSkein.curve R A 2 0 + (1 + 1) := by
        rw [sq, TorusSkein.curve_mul_curve]
        simp [TorusSkein.emptyLink_eq_one, ← h21]
      have hsq2 : TorusSkein.curve R A 0 1 ^ 2 = TorusSkein.curve R A 0 2 + (1 + 1) := by
        rw [sq, TorusSkein.curve_mul_curve]
        simp [TorusSkein.emptyLink_eq_one, ← h21]
      have hsq3 : TorusSkein.curve R A 1 1 ^ 2 = TorusSkein.curve R A 2 2 + (1 + 1) := by
        rw [sq, TorusSkein.curve_mul_curve]
        simp [TorusSkein.emptyLink_eq_one, ← h21]
      have hm1 : A.val • TorusSkein.curve R A 1 1 * TorusSkein.curve R A 1 1 =
          A.val • (TorusSkein.curve R A 2 2 + (1 + 1)) := by
        rw [smul_mul_assoc, TorusSkein.curve_mul_curve]
        simp [TorusSkein.emptyLink_eq_one, ← h21]
      have hm2 : (↑A⁻¹ : R) • TorusSkein.curve R A 1 (-1) * TorusSkein.curve R A 1 1 =
          A.val • TorusSkein.curve R A 2 0 +
            (A ^ (-3 : ℤ) : Rˣ).val • TorusSkein.curve R A 0 2 := by
        rw [smul_mul_assoc, TorusSkein.curve_mul_curve, smul_add,
          show (1 : ℤ) * 1 - 1 * (-1) = 2 by decide,
          show (1 : ℤ) + 1 = 2 by decide, show (-1 : ℤ) + 1 = 0 by decide,
          show (1 : ℤ) - 1 = 0 by decide, show (-1 : ℤ) - 1 = -2 by decide]
        have hc : TorusSkein.curve R A 0 (-2) = TorusSkein.curve R A 0 2 := by
          rw [← TorusSkein.curve_neg]; simp
        rw [hc]
        simp only [Units.smul_def, smul_smul, ← Units.val_mul]
        rw [show A⁻¹ * A ^ (2 : ℤ) = A by group,
          show A⁻¹ * A ^ (-(2 : ℤ)) = A ^ (-3 : ℤ) by group]
      have hxyz : TorusSkein.curve R A 1 0 * TorusSkein.curve R A 0 1 *
          TorusSkein.curve R A 1 1 =
          A.val • (TorusSkein.curve R A 2 2 + (1 + 1)) +
            (A.val • TorusSkein.curve R A 2 0 +
              (A ^ (-3 : ℤ) : Rˣ).val • TorusSkein.curve R A 0 2) := by
        rw [TorusSkein.curve_mul_curve, add_mul,
          show (1 : ℤ) * 1 - 0 * 0 = 1 by decide, zpow_one,
          show -(1 : ℤ) = (-1 : ℤ) from rfl,
          show 1 + 0 = (1 : ℤ) by decide, show 0 + 1 = (1 : ℤ) by decide,
          show (1 : ℤ) - 0 = 1 by decide, show (0 : ℤ) - 1 = -1 by decide,
          show (A ^ (-1 : ℤ) : Rˣ) = A⁻¹ by group, Units.smul_def, Units.smul_def, hm1, hm2]
      rw [casimirExpr_def, hsq1, hsq2, hsq3, hxyz]
      simp only [smul_add, smul_smul, ← Units.val_mul]
      have h1 : A * A ^ (-3 : ℤ) = A ^ (-2 : ℤ) := by group
      have h2 : A * A = A ^ 2 := (sq A).symm
      rw [h1, h2, add_smul]
      abel)

@[simp]
theorem fillPunctureAlgHom_x (A : Rˣ) :
    fillPunctureAlgHom (R := R) A (x A) = TorusSkein.curve R A 1 0 := by
  simp [fillPunctureAlgHom]

@[simp]
theorem fillPunctureAlgHom_y (A : Rˣ) :
    fillPunctureAlgHom (R := R) A (y A) = TorusSkein.curve R A 0 1 := by
  simp [fillPunctureAlgHom]

@[simp]
theorem fillPunctureAlgHom_z (A : Rˣ) :
    fillPunctureAlgHom (R := R) A (z A) = TorusSkein.curve R A 1 1 := by
  simp [fillPunctureAlgHom]

@[simp]
theorem fillPunctureAlgHom_zAlt (A : Rˣ) :
    fillPunctureAlgHom (R := R) A (zAlt A) = TorusSkein.curve R A 1 (-1) := by
  simp [fillPunctureAlgHom]

@[simp]
theorem fillPunctureAlgHom_yAlt (A : Rˣ) :
    fillPunctureAlgHom (R := R) A (yAlt A) = TorusSkein.curve R A 2 1 := by
  simp [fillPunctureAlgHom]

@[simp]
theorem fillPunctureAlgHom_xAlt (A : Rˣ) :
    fillPunctureAlgHom (R := R) A (xAlt A) = TorusSkein.curve R A 1 2 := by
  simp [fillPunctureAlgHom]

@[simp]
theorem fillPunctureAlgHom_boundaryLoop (A : Rˣ) :
    fillPunctureAlgHom (R := R) A (boundaryLoop A) =
      -(((A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) • (1 : TorusSkein R A)) := by
  simp [fillPunctureAlgHom]

/-- Puncture filling maps $\eta = \partial + (A^2 + A^{-2}) \cdot 1$ to $0 \in K_A(T^2)$. -/
@[simp]
theorem fillPunctureAlgHom_eta (A : Rˣ) : fillPunctureAlgHom (R := R) A (eta A) = 0 := by
  rw [eta_def, map_add, map_smul, map_one, fillPunctureAlgHom_boundaryLoop, neg_add_cancel]

end FillPuncture

end Presentation

end PuncturedTorusSkein

end KnotTheory
