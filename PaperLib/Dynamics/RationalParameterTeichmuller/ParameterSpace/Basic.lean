module

public import PaperLib.Dynamics.Polynomial.RationalIterate
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.RingTheory.Polynomial.Resultant.Basic

import PaperLib.Dynamics.Polynomial.HomogeneousResultant

/-!
# Projective Line Möbius Actions, Matrix Polynomial Actions, and Resultant Transformations

This module develops the algebraic and projective-line foundation for degree-$d$ rational map
parameter spaces: `P1.equivOnePoint` and `DecidableEq`-free $\mathrm{GL}_2(K)$/$\mathrm{PGL}_2(K)$
Möbius actions on `P1 K`; fractional linear polynomials (`mobiusNum`, `mobiusDen`) and degree-$d$
matrix actions (`pairLeftAct`, `pairRightComp`, `pairAdjConj`, `pairMobiusConj`) with degree
bounds, action laws, and iterate commutation (`iteratePair_pairMobiusConj`); and universal
commutative-ring Sylvester resultant transformation laws under left action, right precomposition,
adjugate conjugation, and $\mathrm{GL}_2(R)$ Möbius conjugation.

## Main declarations
- `P1.equivOnePoint`, `P1.equivProjectivization_equivOnePoint`, `P1.instMulActionGL`,
  `P1.instMulActionPGL`, `P1.smul_infty`, `P1.smul_finite`, `P1.equivOnePoint_smul`.
- `Polynomial.mobiusNum`, `Polynomial.mobiusDen`, `Polynomial.pairLeftAct`,
  `Polynomial.pairRightComp`, `Polynomial.pairAdjConj`, `Polynomial.pairMobiusConj`,
  `Polynomial.pairAdjConj_coe_gl`, `Polynomial.pairMobiusConj_scalar`,
  `Polynomial.iteratePair_pairMobiusConj`.
- `Polynomial.resultant_mobiusNum_mobiusDen`, `Polynomial.resultant_pairLeftAct`,
  `Polynomial.resultant_pairRightComp`, `Polynomial.resultant_pairAdjConj`,
  `Polynomial.resultant_pairMobiusConj`.
-/

@[expose] public section

open scoped Matrix MatrixGroups OnePoint Polynomial

namespace P1

section EquivOnePoint
variable {K : Type*}

/-- Explicit bijection between $\mathbb{P}^1(K) = K \sqcup \{\infty\}$ and `OnePoint K`. -/
def equivOnePoint : P1 K ≃ OnePoint K where
  toFun | finite x => (x : OnePoint K) | infty => ∞
  invFun := OnePoint.rec P1.infty P1.finite
  left_inv z := by cases z <;> rfl
  right_inv p := by induction p using OnePoint.rec <;> rfl

/-- Definitional unfolding of `P1.equivOnePoint`. -/
lemma equivOnePoint_def (z : P1 K) :
    equivOnePoint z = match z with | finite x => (x : OnePoint K) | infty => ∞ := rfl

/-- Evaluation of `P1.equivOnePoint` on affine points `P1.finite x`. -/
@[simp, grind =] lemma equivOnePoint_apply_finite (x : K) :
    equivOnePoint (P1.finite x) = (x : OnePoint K) := rfl

/-- Evaluation of `P1.equivOnePoint` at `P1.infty`. -/
@[simp, grind =] lemma equivOnePoint_apply_infty :
    equivOnePoint (P1.infty : P1 K) = (∞ : OnePoint K) := rfl

/-- Inverse evaluation of `P1.equivOnePoint` on coerced affine points `(x : OnePoint K)`. -/
@[simp, grind =] lemma equivOnePoint_symm_apply_coe (x : K) :
    equivOnePoint.symm (x : OnePoint K) = P1.finite x := rfl

/-- Inverse evaluation of `P1.equivOnePoint` at `(∞ : OnePoint K)`. -/
@[simp, grind =] lemma equivOnePoint_symm_apply_infty :
    equivOnePoint.symm (∞ : OnePoint K) = P1.infty := rfl

/-- Compatibility of `P1.equivOnePoint` with the canonical equivalences onto $\mathbb{P}(K^2)$. -/
lemma equivProjectivization_equivOnePoint [Field K] [DecidableEq K] (z : P1 K) :
    OnePoint.equivProjectivization K (equivOnePoint z) = equivProjectivization K z := by
  cases z <;> simp

end EquivOnePoint

section MobiusAction
variable {K : Type*} [Field K]

/-- Fractional linear Möbius action of $\mathrm{GL}_2(K)$ on $\mathbb{P}^1(K)$. -/
noncomputable instance instMulActionGL : MulAction (GL (Fin 2) K) (P1 K) :=
  (equivProjectivization K).mulAction (GL (Fin 2) K)

/-- Fractional linear Möbius action of $\mathrm{PGL}_2(K)$ on $\mathbb{P}^1(K)$. -/
noncomputable instance instMulActionPGL : MulAction PGL(2, K) (P1 K) :=
  (equivProjectivization K).mulAction PGL(2, K)

/-- `P1.equivProjectivization` is $\mathrm{GL}_2(K)$-equivariant. -/
lemma equivProjectivization_smul_gl (g : GL (Fin 2) K) (z : P1 K) :
    equivProjectivization K (g • z) = g • equivProjectivization K z :=
  Equiv.apply_symm_apply _ _

/-- `P1.equivProjectivization` is $\mathrm{PGL}_2(K)$-equivariant. -/
lemma equivProjectivization_smul_pgl (γ : PGL(2, K)) (z : P1 K) :
    equivProjectivization K (γ • z) = γ • equivProjectivization K z :=
  Equiv.apply_symm_apply _ _

/-- Action of `[g] ∈ PGL(2, K)` on `z ∈ P1 K` reduces to `g • z`. -/
@[simp] lemma mk_pgl_smul (g : GL (Fin 2) K) (z : P1 K) :
    (Matrix.ProjGenLinGroup.mk g : PGL(2, K)) • z = g • z :=
  (equivProjectivization K).injective (by rw [equivProjectivization_smul_pgl,
    equivProjectivization_smul_gl, equivProjectivization_apply, Projectivization.PGL.mk_smul_mk,
    Projectivization.smul_mk])

/-- Homogeneous-coordinate formula for the $\mathrm{GL}_2(K)$ action on $\mathbb{P}^1(K)$. -/
lemma smul_eq_mkHom (g : GL (Fin 2) K) (z : P1 K) :
    g • z = P1.mkHom (g 0 0 * z.toVec 0 + g 0 1 * z.toVec 1)
      (g 1 0 * z.toVec 0 + g 1 1 * z.toVec 1) := by
  rw [Equiv.smul_def, equivProjectivization_apply, Projectivization.smul_mk,
    equivProjectivization_symm_mk]; simp [Matrix.GeneralLinearGroup.fin_two_smul]

/-- When $g_{10} = 0$, $g \in \mathrm{GL}_2(K)$ fixes $\infty \in \mathbb{P}^1(K)$. -/
lemma smul_infty_of_eq_zero {g : GL (Fin 2) K} (hc : g 1 0 = 0) :
    g • (P1.infty : P1 K) = P1.infty := by simp [smul_eq_mkHom, hc]

/-- When $g_{10} \neq 0$, $g \in \mathrm{GL}_2(K)$ sends $\infty$ to `P1.finite (g 0 0 / g 1 0)`. -/
lemma smul_infty_of_ne_zero {g : GL (Fin 2) K} (hc : g 1 0 ≠ 0) :
    g • (P1.infty : P1 K) = P1.finite (g 0 0 / g 1 0) := by simp [smul_eq_mkHom, hc]

/-- Explicit piecewise formula for $g \cdot \infty$ on $\mathbb{P}^1(K)$. -/
lemma smul_infty (g : GL (Fin 2) K) [Decidable (g 1 0 = 0)] :
    g • (P1.infty : P1 K) = if g 1 0 = 0 then P1.infty else P1.finite (g 0 0 / g 1 0) := by
  split_ifs with hc <;> simp [smul_infty_of_eq_zero, smul_infty_of_ne_zero, hc]

/-- When $g_{10} x + g_{11} = 0$, $g \in \mathrm{GL}_2(K)$ sends `P1.finite x` to $\infty$. -/
lemma smul_finite_of_eq_zero {g : GL (Fin 2) K} {x : K} (h : g 1 0 * x + g 1 1 = 0) :
    g • P1.finite x = P1.infty := by simp [smul_eq_mkHom, h]

/-- When $g_{10} x + g_{11} \neq 0$, $g$ sends `P1.finite x` to `(g 0 0 * x + g 0 1) / (g 1 0 * x +
g 1 1)`. -/
lemma smul_finite_of_ne_zero {g : GL (Fin 2) K} {x : K} (h : g 1 0 * x + g 1 1 ≠ 0) :
    g • P1.finite x = P1.finite ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)) := by
  simp [smul_eq_mkHom, h]

/-- Explicit piecewise formula for $g \cdot x$ on affine points of $\mathbb{P}^1(K)$. -/
lemma smul_finite (g : GL (Fin 2) K) (x : K) [Decidable (g 1 0 * x + g 1 1 = 0)] :
    g • P1.finite x = if g 1 0 * x + g 1 1 = 0 then P1.infty
      else P1.finite ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)) := by
  split_ifs with h <;> simp [smul_finite_of_eq_zero, smul_finite_of_ne_zero, h]

/-- `P1.equivOnePoint` is equivariant with respect to the $\mathrm{GL}_2(K)$ Möbius actions. -/
lemma equivOnePoint_smul [DecidableEq K] (g : GL (Fin 2) K) (z : P1 K) :
    equivOnePoint (g • z) = g • equivOnePoint z :=
  (OnePoint.equivProjectivization K).injective (by rw [OnePoint.equivProjectivization_smul,
    equivProjectivization_equivOnePoint, equivProjectivization_equivOnePoint,
    equivProjectivization_smul_gl])

end MobiusAction
end P1

namespace Polynomial

section MatrixActions
variable {R : Type*} [CommRing R]

/-- Fractional linear numerator polynomial $L_M(X) := m_{00} X + m_{01} \in R[X]$. -/
noncomputable def mobiusNum (M : Matrix (Fin 2) (Fin 2) R) : R[X] := C (M 0 0) * X + C (M 0 1)

/-- Definitional unfolding of `Polynomial.mobiusNum`. -/
lemma mobiusNum_def (M : Matrix (Fin 2) (Fin 2) R) : mobiusNum M = C (M 0 0) * X + C (M 0 1) := rfl

/-- Fractional linear denominator polynomial $D_M(X) := m_{10} X + m_{11} \in R[X]$. -/
noncomputable def mobiusDen (M : Matrix (Fin 2) (Fin 2) R) : R[X] := C (M 1 0) * X + C (M 1 1)

/-- Definitional unfolding of `Polynomial.mobiusDen`. -/
lemma mobiusDen_def (M : Matrix (Fin 2) (Fin 2) R) : mobiusDen M = C (M 1 0) * X + C (M 1 1) := rfl

/-- The numerator polynomial of the identity matrix $I_2$ is $X$. -/
@[simp, grind =] lemma mobiusNum_one : mobiusNum (1 : Matrix (Fin 2) (Fin 2) R) = X := by
  simp [mobiusNum]

/-- The denominator polynomial of the identity matrix $I_2$ is $1$. -/
@[simp, grind =] lemma mobiusDen_one : mobiusDen (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  simp [mobiusDen]

/-- Scalar multiplication linearity $L_{c M}(X) = c L_M(X)$. -/
@[simp] lemma mobiusNum_smul (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    mobiusNum (c • M) = C c * mobiusNum M := by
  simp only [mobiusNum, Matrix.smul_apply, smul_eq_mul, C_mul]; ring

/-- Scalar multiplication linearity $D_{c M}(X) = c D_M(X)$. -/
@[simp] lemma mobiusDen_smul (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    mobiusDen (c • M) = C c * mobiusDen M := by
  simp only [mobiusDen, Matrix.smul_apply, smul_eq_mul, C_mul]; ring

/-- The numerator polynomial of a scalar matrix $c I_2$ is $c X$. -/
lemma mobiusNum_scalar (c : R) : mobiusNum (Matrix.scalar (Fin 2) c) = C c * X := by
  simp [mobiusNum]

/-- The denominator polynomial of a scalar matrix $c I_2$ is the constant $c$. -/
lemma mobiusDen_scalar (c : R) : mobiusDen (Matrix.scalar (Fin 2) c) = C c := by
  simp [mobiusDen]

/-- For every $M \in \mathrm{M}_2(R)$, $\deg L_M \le 1$. -/
lemma natDegree_mobiusNum_le (M : Matrix (Fin 2) (Fin 2) R) : (mobiusNum M).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    ((natDegree_C _).le.trans (Nat.zero_le 1)))

/-- For every $M \in \mathrm{M}_2(R)$, $\deg D_M \le 1$. -/
lemma natDegree_mobiusDen_le (M : Matrix (Fin 2) (Fin 2) R) : (mobiusDen M).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    ((natDegree_C _).le.trans (Nat.zero_le 1)))

/-- Base change of `Polynomial.mobiusNum` along a commutative ring homomorphism $\varphi$. -/
lemma map_mobiusNum {S : Type*} [CommRing S] (φ : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (mobiusNum M).map φ = mobiusNum (φ.mapMatrix M) := by simp [mobiusNum]

/-- Base change of `Polynomial.mobiusDen` along a commutative ring homomorphism $\varphi$. -/
lemma map_mobiusDen {S : Type*} [CommRing S] (φ : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (mobiusDen M).map φ = mobiusDen (φ.mapMatrix M) := by simp [mobiusDen]

/-- Degree-$1$ homogenized composition of `mobiusNum M` with $(A, B)$ is $m_{00} A + m_{01} B$. -/
lemma homComp_one_mobiusNum (M : Matrix (Fin 2) (Fin 2) R) (A B : R[X]) :
    homComp 1 (mobiusNum M) A B = C (M 0 0) * A + C (M 0 1) * B := by
  rw [mobiusNum, homComp_add, homComp_C_mul, homComp_one_X, homComp_C, pow_one]

/-- Degree-$1$ homogenized composition of `mobiusDen M` with $(A, B)$ is $m_{10} A + m_{11} B$. -/
lemma homComp_one_mobiusDen (M : Matrix (Fin 2) (Fin 2) R) (A B : R[X]) :
    homComp 1 (mobiusDen M) A B = C (M 1 0) * A + C (M 1 1) * B := by
  rw [mobiusDen, homComp_add, homComp_C_mul, homComp_one_X, homComp_C, pow_one]

/-- Composing `mobiusNum M` with `(mobiusNum N, mobiusDen N)` yields `mobiusNum (M * N)`. -/
lemma homComp_one_mobiusNum_mobius (M N : Matrix (Fin 2) (Fin 2) R) :
    homComp 1 (mobiusNum M) (mobiusNum N) (mobiusDen N) = mobiusNum (M * N) := by
  rw [homComp_one_mobiusNum]
  simp only [mobiusNum, mobiusDen, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, C_add, C_mul]
  ring

/-- Composing `mobiusDen M` with `(mobiusNum N, mobiusDen N)` yields `mobiusDen (M * N)`. -/
lemma homComp_one_mobiusDen_mobius (M N : Matrix (Fin 2) (Fin 2) R) :
    homComp 1 (mobiusDen M) (mobiusNum N) (mobiusDen N) = mobiusDen (M * N) := by
  rw [homComp_one_mobiusDen]
  simp only [mobiusNum, mobiusDen, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, C_add, C_mul]
  ring

/-- Left linear post-composition action $M \bullet (p, q) := (m_{00} p + m_{01} q, m_{10} p +
m_{11} q)$. -/
noncomputable def pairLeftAct (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) : R[X] × R[X] :=
  (C (M 0 0) * pq.1 + C (M 0 1) * pq.2, C (M 1 0) * pq.1 + C (M 1 1) * pq.2)

/-- Definitional unfolding of `Polynomial.pairLeftAct`. -/
lemma pairLeftAct_def (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    pairLeftAct M pq =
      (C (M 0 0) * pq.1 + C (M 0 1) * pq.2, C (M 1 0) * pq.1 + C (M 1 1) * pq.2) := rfl

/-- First component of `Polynomial.pairLeftAct M pq`. -/
@[simp, grind =] lemma pairLeftAct_fst (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    (pairLeftAct M pq).1 = C (M 0 0) * pq.1 + C (M 0 1) * pq.2 := rfl

/-- Second component of `Polynomial.pairLeftAct M pq`. -/
@[simp, grind =] lemma pairLeftAct_snd (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    (pairLeftAct M pq).2 = C (M 1 0) * pq.1 + C (M 1 1) * pq.2 := rfl

/-- Characterization of `Polynomial.pairLeftAct` via degree-$1$ homogenized composition. -/
lemma pairLeftAct_eq_homComp (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    pairLeftAct M pq = (homComp 1 (mobiusNum M) pq.1 pq.2, homComp 1 (mobiusDen M) pq.1 pq.2) := by
  rw [homComp_one_mobiusNum, homComp_one_mobiusDen]; rfl

/-- Degree-$d$ right precomposition $(p, q) \circ_d M := (\Phi_d(p; L_M, D_M),
\Phi_d(q; L_M, D_M))$. -/
noncomputable def pairRightComp (d : ℕ) (pq : R[X] × R[X]) (M : Matrix (Fin 2) (Fin 2) R) :
    R[X] × R[X] :=
  (homComp d pq.1 (mobiusNum M) (mobiusDen M), homComp d pq.2 (mobiusNum M) (mobiusDen M))

/-- Definitional unfolding of `Polynomial.pairRightComp`. -/
lemma pairRightComp_def (d : ℕ) (pq : R[X] × R[X]) (M : Matrix (Fin 2) (Fin 2) R) :
    pairRightComp d pq M =
      (homComp d pq.1 (mobiusNum M) (mobiusDen M), homComp d pq.2 (mobiusNum M) (mobiusDen M)) :=
  rfl

/-- First component of `Polynomial.pairRightComp d pq M`. -/
@[simp, grind =] lemma pairRightComp_fst (d : ℕ) (pq : R[X] × R[X])
    (M : Matrix (Fin 2) (Fin 2) R) :
    (pairRightComp d pq M).1 = homComp d pq.1 (mobiusNum M) (mobiusDen M) := rfl

/-- Second component of `Polynomial.pairRightComp d pq M`. -/
@[simp, grind =] lemma pairRightComp_snd (d : ℕ) (pq : R[X] × R[X])
    (M : Matrix (Fin 2) (Fin 2) R) :
    (pairRightComp d pq M).2 = homComp d pq.2 (mobiusNum M) (mobiusDen M) := rfl

/-- Adjugate conjugation $\widetilde{\mathcal{C}}_d(M, (p, q)) := M \bullet ((p, q) \circ_d
M^{\mathrm{adj}})$. -/
noncomputable def pairAdjConj (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    R[X] × R[X] := pairLeftAct M (pairRightComp d pq M.adjugate)

/-- Definitional unfolding of `Polynomial.pairAdjConj`. -/
lemma pairAdjConj_def (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    pairAdjConj d M pq = pairLeftAct M (pairRightComp d pq M.adjugate) := rfl

/-- First component of `Polynomial.pairAdjConj d M pq`. -/
@[simp, grind =] lemma pairAdjConj_fst (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    (pairAdjConj d M pq).1 =
      C (M 0 0) * homComp d pq.1 (mobiusNum M.adjugate) (mobiusDen M.adjugate) +
        C (M 0 1) * homComp d pq.2 (mobiusNum M.adjugate) (mobiusDen M.adjugate) := rfl

/-- Second component of `Polynomial.pairAdjConj d M pq`. -/
@[simp, grind =] lemma pairAdjConj_snd (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    (pairAdjConj d M pq).2 =
      C (M 1 0) * homComp d pq.1 (mobiusNum M.adjugate) (mobiusDen M.adjugate) +
        C (M 1 1) * homComp d pq.2 (mobiusNum M.adjugate) (mobiusDen M.adjugate) := rfl

/-- Degree-$d$ Möbius conjugation $\mathcal{C}_d(g, (p, q)) := g \bullet ((p, q) \circ_d
g^{-1})$. -/
noncomputable def pairMobiusConj (d : ℕ) (g : GL (Fin 2) R) (pq : R[X] × R[X]) : R[X] × R[X] :=
  pairLeftAct (g : Matrix (Fin 2) (Fin 2) R) (pairRightComp d pq (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))

/-- Definitional unfolding of `Polynomial.pairMobiusConj`. -/
lemma pairMobiusConj_def (d : ℕ) (g : GL (Fin 2) R) (pq : R[X] × R[X]) :
    pairMobiusConj d g pq = pairLeftAct (g : Matrix (Fin 2) (Fin 2) R)
      (pairRightComp d pq (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)) := rfl

/-- First component of `Polynomial.pairMobiusConj d g pq`. -/
@[simp, grind =] lemma pairMobiusConj_fst (d : ℕ) (g : GL (Fin 2) R) (pq : R[X] × R[X]) :
    (pairMobiusConj d g pq).1 =
      C (g 0 0) * homComp d pq.1 (mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))
          (mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)) +
        C (g 0 1) * homComp d pq.2 (mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))
          (mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)) := rfl

/-- Second component of `Polynomial.pairMobiusConj d g pq`. -/
@[simp, grind =] lemma pairMobiusConj_snd (d : ℕ) (g : GL (Fin 2) R) (pq : R[X] × R[X]) :
    (pairMobiusConj d g pq).2 =
      C (g 1 0) * homComp d pq.1 (mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))
          (mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)) +
        C (g 1 1) * homComp d pq.2 (mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))
          (mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)) := rfl

/-- First component of `Polynomial.pairLeftAct M pq` has degree at most $d$. -/
lemma natDegree_pairLeftAct_fst_le (M : Matrix (Fin 2) (Fin 2) R) {d : ℕ} {pq : R[X] × R[X]}
    (hp : pq.1.natDegree ≤ d) (hq : pq.2.natDegree ≤ d) : (pairLeftAct M pq).1.natDegree ≤ d :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hp)
    ((natDegree_C_mul_le _ _).trans hq))

/-- Second component of `Polynomial.pairLeftAct M pq` has degree at most $d$. -/
lemma natDegree_pairLeftAct_snd_le (M : Matrix (Fin 2) (Fin 2) R) {d : ℕ} {pq : R[X] × R[X]}
    (hp : pq.1.natDegree ≤ d) (hq : pq.2.natDegree ≤ d) : (pairLeftAct M pq).2.natDegree ≤ d :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hp)
    ((natDegree_C_mul_le _ _).trans hq))

/-- First component of `Polynomial.pairRightComp d pq M` has degree at most $d$. -/
lemma natDegree_pairRightComp_fst_le (d : ℕ) (pq : R[X] × R[X]) (M : Matrix (Fin 2) (Fin 2) R) :
    (pairRightComp d pq M).1.natDegree ≤ d := by
  simpa using natDegree_homComp_le d pq.1 (natDegree_mobiusNum_le M) (natDegree_mobiusDen_le M)

/-- Second component of `Polynomial.pairRightComp d pq M` has degree at most $d$. -/
lemma natDegree_pairRightComp_snd_le (d : ℕ) (pq : R[X] × R[X]) (M : Matrix (Fin 2) (Fin 2) R) :
    (pairRightComp d pq M).2.natDegree ≤ d := by
  simpa using natDegree_homComp_le d pq.2 (natDegree_mobiusNum_le M) (natDegree_mobiusDen_le M)

/-- First component of `Polynomial.pairAdjConj d M pq` has degree at most $d$. -/
lemma natDegree_pairAdjConj_fst_le (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    (pairAdjConj d M pq).1.natDegree ≤ d :=
  natDegree_pairLeftAct_fst_le M (natDegree_pairRightComp_fst_le d pq M.adjugate)
    (natDegree_pairRightComp_snd_le d pq M.adjugate)

/-- Second component of `Polynomial.pairAdjConj d M pq` has degree at most $d$. -/
lemma natDegree_pairAdjConj_snd_le (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    (pairAdjConj d M pq).2.natDegree ≤ d :=
  natDegree_pairLeftAct_snd_le M (natDegree_pairRightComp_fst_le d pq M.adjugate)
    (natDegree_pairRightComp_snd_le d pq M.adjugate)

/-- First component of `Polynomial.pairMobiusConj d g pq` has degree at most $d$. -/
lemma natDegree_pairMobiusConj_fst_le (d : ℕ) (g : GL (Fin 2) R) (pq : R[X] × R[X]) :
    (pairMobiusConj d g pq).1.natDegree ≤ d :=
  natDegree_pairLeftAct_fst_le _ (natDegree_pairRightComp_fst_le d pq _)
    (natDegree_pairRightComp_snd_le d pq _)

/-- Second component of `Polynomial.pairMobiusConj d g pq` has degree at most $d$. -/
lemma natDegree_pairMobiusConj_snd_le (d : ℕ) (g : GL (Fin 2) R) (pq : R[X] × R[X]) :
    (pairMobiusConj d g pq).2.natDegree ≤ d :=
  natDegree_pairLeftAct_snd_le _ (natDegree_pairRightComp_fst_le d pq _)
    (natDegree_pairRightComp_snd_le d pq _)

/-- Left identity law $I_2 \bullet (p, q) = (p, q)$ for `Polynomial.pairLeftAct`. -/
@[simp, grind =] lemma pairLeftAct_one (pq : R[X] × R[X]) :
    pairLeftAct (1 : Matrix (Fin 2) (Fin 2) R) pq = pq := by ext <;> simp

/-- Left associativity $(M N) \bullet (p, q) = M \bullet (N \bullet (p, q))$. -/
lemma pairLeftAct_mul (M N : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    pairLeftAct (M * N) pq = pairLeftAct M (pairLeftAct N pq) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [pairLeftAct_fst, pairLeftAct_snd, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      C_add, C_mul]; ring

/-- Scaling the matrix by $c \in R$ scales both components of `pairLeftAct M pq` by $c$. -/
lemma pairLeftAct_smul (c : R) (M : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    pairLeftAct (c • M) pq = (C c * (pairLeftAct M pq).1, C c * (pairLeftAct M pq).2) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [pairLeftAct_fst, pairLeftAct_snd, Matrix.smul_apply, smul_eq_mul, C_mul]; ring

/-- Scaling both entries of $(p, q)$ by $c \in R$ commutes with `Polynomial.pairLeftAct M`. -/
lemma pairLeftAct_C_mul (M : Matrix (Fin 2) (Fin 2) R) (c : R) (pq : R[X] × R[X]) :
    pairLeftAct M (C c * pq.1, C c * pq.2) =
      (C c * (pairLeftAct M pq).1, C c * (pairLeftAct M pq).2) := by
  refine Prod.ext ?_ ?_ <;> · simp only [pairLeftAct_fst, pairLeftAct_snd]; ring

/-- Right identity law $(p, q) \circ_d I_2 = (p, q)$ when $\deg p \le d$ and $\deg q \le d$. -/
lemma pairRightComp_one {d : ℕ} {pq : R[X] × R[X]}
    (hp : pq.1.natDegree ≤ d) (hq : pq.2.natDegree ≤ d) :
    pairRightComp d pq (1 : Matrix (Fin 2) (Fin 2) R) = pq :=
  Prod.ext (by simp [homComp_X_one hp]) (by simp [homComp_X_one hq])

/-- Right associativity $(p, q) \circ_d (M N) = ((p, q) \circ_d M) \circ_d N$. -/
lemma pairRightComp_mul (d : ℕ) (pq : R[X] × R[X]) (M N : Matrix (Fin 2) (Fin 2) R) :
    pairRightComp d pq (M * N) = pairRightComp d (pairRightComp d pq M) N :=
  Prod.ext
    (by simp only [pairRightComp_fst]; rw [← homComp_one_mobiusNum_mobius,
      ← homComp_one_mobiusDen_mobius, ← homComp_assoc d 1 pq.1 (natDegree_mobiusNum_le M)
        (natDegree_mobiusDen_le M), mul_one])
    (by simp only [pairRightComp_snd]; rw [← homComp_one_mobiusNum_mobius,
      ← homComp_one_mobiusDen_mobius, ← homComp_assoc d 1 pq.2 (natDegree_mobiusNum_le M)
        (natDegree_mobiusDen_le M), mul_one])

/-- Bimodule compatibility $(M \bullet (p, q)) \circ_d N = M \bullet ((p, q) \circ_d N)$. -/
lemma pairRightComp_pairLeftAct (d : ℕ) (M N : Matrix (Fin 2) (Fin 2) R) (pq : R[X] × R[X]) :
    pairRightComp d (pairLeftAct M pq) N = pairLeftAct M (pairRightComp d pq N) :=
  Prod.ext (by simp [homComp_add, homComp_C_mul]) (by simp [homComp_add, homComp_C_mul])

/-- Scaling $(p, q)$ by $c \in R$ commutes with degree-$d$ right precomposition. -/
lemma pairRightComp_C_mul_left (d : ℕ) (c : R) (pq : R[X] × R[X]) (M : Matrix (Fin 2) (Fin 2) R) :
    pairRightComp d (C c * pq.1, C c * pq.2) M =
      (C c * (pairRightComp d pq M).1, C c * (pairRightComp d pq M).2) :=
  Prod.ext (by simp [homComp_C_mul]) (by simp [homComp_C_mul])

/-- Scaling the matrix by $c \in R$ multiplies `pairRightComp d pq M` by $c^d$. -/
lemma pairRightComp_smul (d : ℕ) (pq : R[X] × R[X]) (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    pairRightComp d pq (c • M) =
      (C (c ^ d) * (pairRightComp d pq M).1, C (c ^ d) * (pairRightComp d pq M).2) :=
  Prod.ext (by simp [homComp_C_mul_right]) (by simp [homComp_C_mul_right])

/-- Identity law $\mathcal{C}_d(1, (p, q)) = (p, q)$ when $\deg p \le d$ and $\deg q \le d$. -/
lemma pairMobiusConj_one {d : ℕ} {pq : R[X] × R[X]}
    (hp : pq.1.natDegree ≤ d) (hq : pq.2.natDegree ≤ d) :
    pairMobiusConj d (1 : GL (Fin 2) R) pq = pq := by
  rw [pairMobiusConj_def, inv_one, Units.val_one, pairRightComp_one hp hq, pairLeftAct_one]

/-- Group action law $\mathcal{C}_d(g_1 g_2, (p, q)) = \mathcal{C}_d(g_1, \mathcal{C}_d(g_2,
(p, q)))$. -/
lemma pairMobiusConj_mul (d : ℕ) (g₁ g₂ : GL (Fin 2) R) (pq : R[X] × R[X]) :
    pairMobiusConj d (g₁ * g₂) pq = pairMobiusConj d g₁ (pairMobiusConj d g₂ pq) := by
  rw [pairMobiusConj_def, pairMobiusConj_def, pairMobiusConj_def, pairRightComp_pairLeftAct,
    ← pairLeftAct_mul, ← Units.val_mul, ← pairRightComp_mul, ← Units.val_mul, mul_inv_rev]

/-- Scaling $(p, q)$ by $c \in R$ commutes with degree-$d$ Möbius conjugation. -/
lemma pairMobiusConj_C_mul (d : ℕ) (g : GL (Fin 2) R) (c : R) (pq : R[X] × R[X]) :
    pairMobiusConj d g (C c * pq.1, C c * pq.2) =
      (C c * (pairMobiusConj d g pq).1, C c * (pairMobiusConj d g pq).2) := by
  rw [pairMobiusConj_def, pairRightComp_C_mul_left, pairLeftAct_C_mul, ← pairMobiusConj_def]

/-- Relation $\widetilde{\mathcal{C}}_d(g, (p, q)) = (\det g)^d \mathcal{C}_d(g, (p, q))$. -/
lemma pairAdjConj_coe_gl (d : ℕ) (g : GL (Fin 2) R) (pq : R[X] × R[X]) :
    pairAdjConj d (g : Matrix (Fin 2) (Fin 2) R) pq =
      (C ((g.det : R) ^ d) * (pairMobiusConj d g pq).1,
        C ((g.det : R) ^ d) * (pairMobiusConj d g pq).2) := by
  have hadj : (g : Matrix (Fin 2) (Fin 2) R).adjugate =
      (g.det : R) • (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R) := by
    simpa [← Matrix.mul_assoc, Matrix.mul_smul] using
      congrArg ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) R) * ·)
        (Matrix.mul_adjugate (g : Matrix (Fin 2) (Fin 2) R))
  rw [pairAdjConj_def, hadj, pairRightComp_smul, pairLeftAct_C_mul, ← pairMobiusConj_def]

/-- Action of a central scalar matrix $u I_2 \in \mathrm{GL}_2(R)$ under `pairMobiusConj`. -/
lemma pairMobiusConj_scalar {d : ℕ} (u : Rˣ) {pq : R[X] × R[X]}
    (hp : pq.1.natDegree ≤ d) (hq : pq.2.natDegree ≤ d) :
    pairMobiusConj d (Matrix.GeneralLinearGroup.scalar (Fin 2) u) pq =
      (C ((u : R) * ((u⁻¹ : Rˣ) : R) ^ d) * pq.1,
        C ((u : R) * ((u⁻¹ : Rˣ) : R) ^ d) * pq.2) := by
  have hsc (v : Rˣ) : ((Matrix.GeneralLinearGroup.scalar (Fin 2) v : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = (v : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [pairMobiusConj_def, hsc u, ← map_inv, hsc u⁻¹, pairRightComp_smul, pairRightComp_one hp hq,
    pairLeftAct_smul, pairLeftAct_one]
  exact Prod.ext (by simp [C_mul, mul_assoc]) (by simp [C_mul, mul_assoc])

private lemma homComp_pairLeftAct_right (d : ℕ) (f : R[X]) (M : Matrix (Fin 2) (Fin 2) R)
    (A B : R[X]) : homComp d f (pairLeftAct M (A, B)).1 (pairLeftAct M (A, B)).2 =
      homComp d (homComp d f (mobiusNum M) (mobiusDen M)) A B := by
  rw [pairLeftAct_fst, pairLeftAct_snd, ← homComp_one_mobiusNum, ← homComp_one_mobiusDen,
    ← homComp_assoc d 1 f (natDegree_mobiusNum_le M) (natDegree_mobiusDen_le M), mul_one]

/-- Pair-level commutation of $\mathrm{GL}_2(R)$ Möbius conjugation with `iteratePair`. -/
theorem iteratePair_pairMobiusConj {d : ℕ} (g : GL (Fin 2) R) {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (n : ℕ) :
    iteratePair d (pairMobiusConj d g (p, q)).1 (pairMobiusConj d g (p, q)).2 n =
      pairMobiusConj (d ^ n) g (iteratePair d p q n) := by
  induction n with
  | zero =>
    rw [pow_zero, iteratePair_zero, iteratePair_zero, pairMobiusConj_def, pairRightComp_def,
      homComp_one_X, homComp_one, pow_one]
    have h1 := homComp_one_mobiusNum_mobius (g : Matrix (Fin 2) (Fin 2) R)
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)
    have h2 := homComp_one_mobiusDen_mobius (g : Matrix (Fin 2) (Fin 2) R)
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mobiusNum_one, homComp_one_mobiusNum] at h1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mobiusDen_one, homComp_one_mobiusDen] at h2
    exact Prod.ext h1.symm h2.symm
  | succ n ih =>
    rw [iteratePair_succ, ih]
    have hrc : pairRightComp d (pairRightComp d (p, q) (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))
        (g : Matrix (Fin 2) (Fin 2) R) = (p, q) := by
      rw [← pairRightComp_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        pairRightComp_one (pq := (p, q)) hp hq]
    have hstep (r : R[X]) (hr : homComp d (homComp d r
        (mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))
        (mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)))
        (mobiusNum (g : Matrix (Fin 2) (Fin 2) R))
        (mobiusDen (g : Matrix (Fin 2) (Fin 2) R)) = r) :
        homComp d (homComp d r (mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))
            (mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)))
          (pairMobiusConj (d ^ n) g (iteratePair d p q n)).1
          (pairMobiusConj (d ^ n) g (iteratePair d p q n)).2 =
        homComp (d ^ (n + 1)) (homComp d r (iterateP d p q n) (iterateQ d p q n))
          (mobiusNum (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R))
          (mobiusDen (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R)) := by
      rw [pairMobiusConj_def, homComp_pairLeftAct_right, hr, pairRightComp_fst, pairRightComp_snd,
        ← iterateP_def, ← iterateQ_def, ← homComp_assoc d (d ^ n) r
          (natDegree_iterateP_le d p q n) (natDegree_iterateQ_le d p q n), ← pow_succ']
    refine Prod.ext ?_ ?_
    · change homComp d (pairMobiusConj d g (p, q)).1
          (pairMobiusConj (d ^ n) g (iteratePair d p q n)).1
          (pairMobiusConj (d ^ n) g (iteratePair d p q n)).2 = _
      rw [pairMobiusConj_fst d g (p, q), homComp_add, homComp_C_mul, homComp_C_mul,
        hstep p (congrArg Prod.fst hrc), hstep q (congrArg Prod.snd hrc)]; rfl
    · change homComp d (pairMobiusConj d g (p, q)).2
          (pairMobiusConj (d ^ n) g (iteratePair d p q n)).1
          (pairMobiusConj (d ^ n) g (iteratePair d p q n)).2 = _
      rw [pairMobiusConj_snd d g (p, q), homComp_add, homComp_C_mul, homComp_C_mul,
        hstep p (congrArg Prod.fst hrc), hstep q (congrArg Prod.snd hrc)]; rfl

end MatrixActions

section ResultantTransformations
variable {R : Type*} [CommRing R]

/-- The $(1, 1)$ Sylvester resultant $\mathrm{Res}_{1, 1}(L_M, D_M)$ equals $\det M$. -/
lemma resultant_mobiusNum_mobiusDen (M : Matrix (Fin 2) (Fin 2) R) :
    resultant (mobiusNum M) (mobiusDen M) 1 1 = M.det := by
  have h00 : sylvester (mobiusNum M) (mobiusDen M) 1 1 0 0 = M 1 1 := by
    rw [sylvester_apply_of_lt _ _ 0 0 (by decide)]; simp [mobiusDen]
  have h01 : sylvester (mobiusNum M) (mobiusDen M) 1 1 0 1 = M 0 1 := by
    rw [sylvester_apply_of_le _ _ 0 1 (by decide)]; simp [mobiusNum]
  have h10 : sylvester (mobiusNum M) (mobiusDen M) 1 1 1 0 = M 1 0 := by
    rw [sylvester_apply_of_lt _ _ 1 0 (by decide)]; simp [mobiusDen]
  have h11 : sylvester (mobiusNum M) (mobiusDen M) 1 1 1 1 = M 0 0 := by
    rw [sylvester_apply_of_le _ _ 1 1 (by decide)]; simp [mobiusNum]
  rw [resultant, Matrix.det_fin_two, Matrix.det_fin_two, h00, h01, h10, h11]; ring

private noncomputable def leftBlockEnd (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    R[X]_d × R[X]_d →ₗ[R] R[X]_d × R[X]_d where
  toFun fg := (M 1 1 • fg.1 + M 0 1 • fg.2, M 1 0 • fg.1 + M 0 0 • fg.2)
  map_add' x y := by ext <;> simp <;> module
  map_smul' r x := by ext <;> simp [smul_smul, mul_comm, mul_assoc]

private def sumTwoEquiv (d : ℕ) : Fin d ⊕ Fin d ≃ Fin 2 × Fin d where
  toFun | Sum.inl i => (0, i) | Sum.inr i => (1, i)
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> rfl

private lemma toMatrix_leftBlockEnd_reindex (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    ((leftBlockEnd d M).toMatrix ((degreeLT.basis R d).prod (degreeLT.basis R d))
      ((degreeLT.basis R d).prod (degreeLT.basis R d))).reindex (sumTwoEquiv d) (sumTwoEquiv d) =
      Matrix.kroneckerMap (· * ·) (Matrix.of ![![M 1 1, M 0 1], ![M 1 0, M 0 0]])
        (1 : Matrix (Fin d) (Fin d) R) := by
  ext ⟨r, i⟩ ⟨s, j⟩; fin_cases r <;> fin_cases s <;>
    simp [sumTwoEquiv, leftBlockEnd, LinearMap.toMatrix_apply, Matrix.one_apply,
      Finsupp.single_apply, eq_comm]

/-- Universal left-action transformation law for the Sylvester resultant over any commutative ring:
$\mathrm{Res}_{d, d}(M \bullet (p, q)) = (\det M)^d \mathrm{Res}_{d, d}(p, q)$ when $\deg p,
\deg q \le d$. -/
theorem resultant_pairLeftAct (M : Matrix (Fin 2) (Fin 2) R) {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (pairLeftAct M (p, q)).1 (pairLeftAct M (p, q)).2 d d =
      M.det ^ d * resultant p q d d := by
  have hp' := natDegree_pairLeftAct_fst_le M (pq := (p, q)) hp hq
  have hq' := natDegree_pairLeftAct_snd_le M (pq := (p, q)) hp hq
  have hcomp : sylvesterMap (pairLeftAct M (p, q)).1 (pairLeftAct M (p, q)).2 hp' hq' =
      (sylvesterMap p q hp hq).comp (leftBlockEnd d M) := LinearMap.ext fun fg ↦ Subtype.ext (by
    change (pairLeftAct M (p, q)).1 * fg.2.val + (pairLeftAct M (p, q)).2 * fg.1.val =
      p * (M 1 0 • fg.1.val + M 0 0 • fg.2.val) + q * (M 1 1 • fg.1.val + M 0 1 • fg.2.val)
    simp only [pairLeftAct_fst, pairLeftAct_snd, Algebra.smul_def, C_eq_algebraMap]; ring)
  let b₁' := (degreeLT.basis R d).prod (degreeLT.basis R d)
  let b₁ := b₁'.reindex finSumFinEquiv
  have hmat := congrArg (fun L ↦ L.toMatrix b₁ (degreeLT.basis R (d + d))) hcomp
  rw [toMatrix_sylvesterMap', LinearMap.toMatrix_comp b₁ b₁ _, toMatrix_sylvesterMap'] at hmat
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, ← resultant, ← resultant] at hdet
  have hre : (leftBlockEnd d M).toMatrix b₁ b₁ =
      ((leftBlockEnd d M).toMatrix b₁' b₁').reindex finSumFinEquiv finSumFinEquiv := by
    ext i j; obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j; simp [b₁, LinearMap.toMatrix_apply]
  have hdet_end : ((leftBlockEnd d M).toMatrix b₁ b₁).det = M.det ^ d := by
    rw [hre, Matrix.det_reindex_self, ← Matrix.det_reindex_self (sumTwoEquiv d),
      toMatrix_leftBlockEnd_reindex, Matrix.det_kronecker]
    simp only [Fintype.card_fin, Matrix.det_one, one_pow, mul_one, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; ring
  rw [hdet, hdet_end, mul_comm]

private abbrev UnivIdx (d : ℕ) := Fin (d + 1) ⊕ Fin (d + 1) ⊕ Fin 2 × Fin 2

private noncomputable def univPolyP (d : ℕ) : (MvPolynomial (UnivIdx d) ℤ)[X] :=
  ∑ i : Fin (d + 1), C (MvPolynomial.X (Sum.inl i)) * X ^ (i : ℕ)

private noncomputable def univPolyQ (d : ℕ) : (MvPolynomial (UnivIdx d) ℤ)[X] :=
  ∑ i : Fin (d + 1), C (MvPolynomial.X (Sum.inr (Sum.inl i))) * X ^ (i : ℕ)

private noncomputable def univMat (d : ℕ) : Matrix (Fin 2) (Fin 2) (MvPolynomial (UnivIdx d) ℤ) :=
  Matrix.of fun r s ↦ MvPolynomial.X (Sum.inr (Sum.inr (r, s)))

/-- Universal right-precomposition transformation law for the Sylvester resultant over any
commutative ring: $\mathrm{Res}_{d, d}((p, q) \circ_d M) = (\det M)^{d^2}
\mathrm{Res}_{d, d}(p, q)$ when $\deg p, \deg q \le d$. -/
theorem resultant_pairRightComp (M : Matrix (Fin 2) (Fin 2) R) {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (pairRightComp d (p, q) M).1 (pairRightComp d (p, q) M).2 d d =
      M.det ^ (d ^ 2) * resultant p q d d := by
  let S := MvPolynomial (UnivIdx d) ℤ
  let ι : S →+* FractionRing S := algebraMap S (FractionRing S)
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective S (FractionRing S)
  let evalFn : UnivIdx d → R := fun
    | Sum.inl i => p.coeff i.val | Sum.inr (Sum.inl i) => q.coeff i.val
    | Sum.inr (Sum.inr (r, s)) => M r s
  let φ : S →+* R := (MvPolynomial.aeval evalFn).toRingHom
  have hφ_X (idx : UnivIdx d) : φ (MvPolynomial.X idx) = evalFn idx :=
    MvPolynomial.aeval_X evalFn idx
  have hp_map : (univPolyP d).map φ = p := by
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range]
    rw [univPolyP, Polynomial.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.map_mul, Polynomial.map_pow, map_C,
      map_X, hφ_X]
  have hq_map : (univPolyQ d).map φ = q := by
    conv_rhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq), ← Fin.sum_univ_eq_sum_range]
    rw [univPolyQ, Polynomial.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.map_mul, Polynomial.map_pow, map_C,
      map_X, hφ_X]
  have hM_map : φ.mapMatrix (univMat d) = M :=
    Matrix.ext fun r s ↦ hφ_X (Sum.inr (Sum.inr (r, s)))
  have hp_deg_S : (univPolyP d).natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
  have hq_deg_S : (univPolyQ d).natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
  have hp_deg : ((univPolyP d).map ι).natDegree = d := by
    refine le_antisymm (natDegree_map_le.trans hp_deg_S) (le_natDegree_of_ne_zero ?_)
    rw [coeff_map, univPolyP, finsetSum_coeff, Finset.sum_eq_single (Fin.last d)]
    · simp only [Fin.val_last, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
      exact (map_ne_zero_iff ι hι).mpr (MvPolynomial.X_ne_zero _)
    · intro i _ hid
      simp [coeff_C_mul, coeff_X_pow, show d ≠ (i : ℕ) from fun h ↦ hid (Fin.ext h.symm)]
    · exact fun hd ↦ absurd (Finset.mem_univ _) hd
  have hS_id : resultant
      (homComp d (univPolyP d) (mobiusNum (univMat d)) (mobiusDen (univMat d)))
      (homComp d (univPolyQ d) (mobiusNum (univMat d)) (mobiusDen (univMat d))) d d =
      (univMat d).det ^ (d ^ 2) * resultant (univPolyP d) (univPolyQ d) d d := by
    apply hι
    rw [← resultant_map_map, map_homComp, map_homComp, map_mobiusNum, map_mobiusDen,
      map_mul, map_pow, RingHom.map_det, ← resultant_map_map]
    have hq_deg : ((univPolyQ d).map ι).natDegree ≤ d := natDegree_map_le.trans hq_deg_S
    have h1 := resultant_homComp_homComp ((univPolyP d).map ι) hq_deg
      (natDegree_mobiusNum_le (ι.mapMatrix (univMat d)))
      (natDegree_mobiusDen_le (ι.mapMatrix (univMat d)))
    rw [hp_deg] at h1; simp only [mul_one, pow_one, resultant_mobiusNum_mobiusDen] at h1
    rw [h1, ← sq, mul_comm]
  have hR := congrArg φ hS_id
  rwa [← resultant_map_map, map_homComp, map_homComp, map_mobiusNum, map_mobiusDen,
    hp_map, hq_map, hM_map, map_mul, map_pow, RingHom.map_det, hM_map, ← resultant_map_map,
    hp_map, hq_map] at hR

/-- Universal adjugate-conjugation resultant identity:
$\mathrm{Res}_{d, d}(\widetilde{\mathcal{C}}_d(M, (p, q))) = (\det M)^{d^2 + d}
\mathrm{Res}_{d, d}(p, q)$. -/
theorem resultant_pairAdjConj (M : Matrix (Fin 2) (Fin 2) R) {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (pairAdjConj d M (p, q)).1 (pairAdjConj d M (p, q)).2 d d =
      M.det ^ (d ^ 2 + d) * resultant p q d d := by
  have hadj_det : M.adjugate.det = M.det := by simpa using Matrix.det_adjugate M
  rw [pairAdjConj_def, resultant_pairLeftAct M (natDegree_pairRightComp_fst_le d (p, q) M.adjugate)
    (natDegree_pairRightComp_snd_le d (p, q) M.adjugate),
    resultant_pairRightComp M.adjugate hp hq, hadj_det, ← mul_assoc, ← pow_add, add_comm]

/-- Universal $\mathrm{GL}_2(R)$ Möbius-conjugation resultant identity:
$\mathrm{Res}_{d, d}(\mathcal{C}_d(g, (p, q))) = (\det g)^d (\det g^{-1})^{d^2}
\mathrm{Res}_{d, d}(p, q)$. -/
theorem resultant_pairMobiusConj (g : GL (Fin 2) R) {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (pairMobiusConj d g (p, q)).1 (pairMobiusConj d g (p, q)).2 d d =
      (g.det : R) ^ d * ((g⁻¹).det : R) ^ (d ^ 2) * resultant p q d d := by
  rw [pairMobiusConj_def, resultant_pairLeftAct _ (natDegree_pairRightComp_fst_le d (p, q) _)
    (natDegree_pairRightComp_snd_le d (p, q) _), resultant_pairRightComp _ hp hq]
  simp only [Matrix.GeneralLinearGroup.val_det_apply, mul_assoc]

end ResultantTransformations

end Polynomial
