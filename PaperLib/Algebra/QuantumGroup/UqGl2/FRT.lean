/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqGl2.Hopf
public import PaperLib.Algebra.QuantumGroup.UqGl2.Tensor
public import Mathlib.RingTheory.Bialgebra.Equiv

import Mathlib.Tactic

/-!
# Faddeev--Reshetikhin--Takhtajan Presentation of $U_q(\mathfrak{gl}_2)$

This file develops the Faddeev--Reshetikhin--Takhtajan (FRT) presentation `UqGl2.Frt 𝕜 q` of
$U_q(\mathfrak{gl}_2)$ over an arbitrary field `𝕜`, the algebra and Hopf isomorphism
`UqGl2.Frt 𝕜 q ≃ₐc[𝕜] UqGl2 𝕜 q` for `q ≠ 0` and `q - q⁻¹ ≠ 0`, inverse $\mathcal{L}$-operators,
and the FRT Hopf algebra structure. Quantum determinants and the central FRT quotient are
developed in `PaperLib.Algebra.QuantumGroup.UqGl2.FrtQuot`.

## Main declarations

All declarations below live in `namespace QuantumGroup.UqGl2`:

* `FrtGen`, `FrtRel`, `Frt`, `lPlusMat`, `lMinusMat`,
  `frtLift`, `frt_hom_ext`, `frt_induction`: FRT presentation, upper/lower
  triangular $\mathcal{L}$-matrices, RTT relations, universal property, and induction.
* `frtPsiLPlus`, `frtPsiLMinus`, `frtToUqGl2`, `uqGl2ToFrt`,
  `frtEquivUqGl2`: explicit $\mathcal{L}$-matrix realization in `UqGl2 𝕜 q` and the
  algebra isomorphism `Frt 𝕜 q ≃ₐ[𝕜] UqGl2 𝕜 q` when `q ≠ 0` and `q - q⁻¹ ≠ 0`.
* `lPlusMatInv`, `lMinusMatInv`: explicit inverses of `lPlusMat` and `lMinusMat` and
  their inverse RTT relations with `rMatrix21` and `rMatrix21⁻¹`.
* `frtComul`, `frtCounit`, `instBialgebraFrt`, `frtAntipodeOp`,
  `instHopfAlgebraFrt`, `frtToUqGl2BialgHom`, `frtBialgEquivUqGl2`,
  `instNontrivialFrt`: Hopf algebra structure on `Frt 𝕜 q`, Hopf algebra isomorphism with
  `UqGl2 𝕜 q`, and nontriviality.

## References

* Pascal Baseilhac, *Freidel-Maillet type presentations of $U_q(sl_2)$*, arXiv:2106.11715 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct Matrix

namespace QuantumGroup

namespace UqGl2

/-! ### 1. FRT presentation, RTT equations, and scalar equivalence -/

section FrtPresentation

/-- The six generator labels of `UqGl2.Frt 𝕜 q`: upper-triangular `l11p`, `l12p`, `l22p` of
$\mathcal{L}^+$ and lower-triangular `l11m`, `l21m`, `l22m` of $\mathcal{L}^-$. -/
inductive FrtGen
  | l11p | l12p | l22p | l11m | l21m | l22m
  deriving DecidableEq

/-- Upper-triangular $2 \times 2$ matrix with entries `a`, `b`, `0`, `d`. -/
def triUpperMat {A : Type*} [Zero A] (a b d : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => 0 | 1, 1 => d

/-- Lower-triangular $2 \times 2$ matrix with entries `a`, `0`, `c`, `d`. -/
def triLowerMat {A : Type*} [Zero A] (a c d : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => 0 | 1, 0 => c | 1, 1 => d

@[simp] theorem triUpperMat_00 {A : Type*} [Zero A] (a b d : A) : triUpperMat a b d 0 0 = a := rfl
@[simp] theorem triUpperMat_01 {A : Type*} [Zero A] (a b d : A) : triUpperMat a b d 0 1 = b := rfl
@[simp] theorem triUpperMat_10 {A : Type*} [Zero A] (a b d : A) : triUpperMat a b d 1 0 = 0 := rfl
@[simp] theorem triUpperMat_11 {A : Type*} [Zero A] (a b d : A) : triUpperMat a b d 1 1 = d := rfl
@[simp] theorem triLowerMat_00 {A : Type*} [Zero A] (a c d : A) : triLowerMat a c d 0 0 = a := rfl
@[simp] theorem triLowerMat_01 {A : Type*} [Zero A] (a c d : A) : triLowerMat a c d 0 1 = 0 := rfl
@[simp] theorem triLowerMat_10 {A : Type*} [Zero A] (a c d : A) : triLowerMat a c d 1 0 = c := rfl
@[simp] theorem triLowerMat_11 {A : Type*} [Zero A] (a c d : A) : triLowerMat a c d 1 1 = d := rfl

/-- The free upper-triangular matrix $\mathcal{L}^+$ over `FreeAlgebra 𝕜 FrtGen`. -/
def freeLPlus (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 FrtGen) :=
  triUpperMat (FreeAlgebra.ι 𝕜 .l11p) (FreeAlgebra.ι 𝕜 .l12p) (FreeAlgebra.ι 𝕜 .l22p)

/-- The free lower-triangular matrix $\mathcal{L}^-$ over `FreeAlgebra 𝕜 FrtGen`. -/
def freeLMinus (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 FrtGen) :=
  triLowerMat (FreeAlgebra.ι 𝕜 .l11m) (FreeAlgebra.ι 𝕜 .l21m) (FreeAlgebra.ι 𝕜 .l22m)

/-- The defining relations of `UqGl2.Frt 𝕜 q` on the free `𝕜`-algebra on `FrtGen`. -/
inductive FrtRel {𝕜 : Type*} [Field 𝕜] (q : 𝕜) :
    FreeAlgebra 𝕜 FrtGen → FreeAlgebra 𝕜 FrtGen → Prop
  | l11p_mul_l11m : FrtRel q (FreeAlgebra.ι 𝕜 .l11p * FreeAlgebra.ι 𝕜 .l11m) 1
  | l11m_mul_l11p : FrtRel q (FreeAlgebra.ι 𝕜 .l11m * FreeAlgebra.ι 𝕜 .l11p) 1
  | l22p_mul_l22m : FrtRel q (FreeAlgebra.ι 𝕜 .l22p * FreeAlgebra.ι 𝕜 .l22m) 1
  | l22m_mul_l22p : FrtRel q (FreeAlgebra.ι 𝕜 .l22m * FreeAlgebra.ι 𝕜 .l22p) 1
  | rtt_pp (p r : Fin 2 × Fin 2) :
      FrtRel q
        (((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q) *
          leg1 (freeLPlus 𝕜) * leg2 (freeLPlus 𝕜)) p r)
        ((leg2 (freeLPlus 𝕜) * leg1 (freeLPlus 𝕜) *
          (algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q)) p r)
  | rtt_mm (p r : Fin 2 × Fin 2) :
      FrtRel q
        (((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q) *
          leg1 (freeLMinus 𝕜) * leg2 (freeLMinus 𝕜)) p r)
        ((leg2 (freeLMinus 𝕜) * leg1 (freeLMinus 𝕜) *
          (algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q)) p r)
  | rtt_pm (p r : Fin 2 × Fin 2) :
      FrtRel q
        (((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q) *
          leg1 (freeLPlus 𝕜) * leg2 (freeLMinus 𝕜)) p r)
        ((leg2 (freeLMinus 𝕜) * leg1 (freeLPlus 𝕜) *
          (algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q)) p r)

/-- The Faddeev--Reshetikhin--Takhtajan algebra $U_q^{\mathrm{FRT}}(\mathfrak{gl}_2)$ over a
field `𝕜` with parameter `q : 𝕜`. -/
def Frt (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ :=
  RingQuot (FrtRel (𝕜 := 𝕜) q)

/-- Ring structure on `Frt 𝕜 q` inherited from `RingQuot`. -/
instance instRingFrt (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Ring (Frt 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (FrtRel (𝕜 := 𝕜) q)))

/-- `𝕜`-algebra structure on `Frt 𝕜 q` inherited from `RingQuot`. -/
instance instAlgebraFrt (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Algebra 𝕜 (Frt 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (FrtRel (𝕜 := 𝕜) q)))

section GeneratorsAndRTT

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

/-- The canonical quotient `𝕜`-algebra homomorphism from the free algebra to `Frt 𝕜 q`. -/
def frtMkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 FrtGen →ₐ[𝕜] Frt 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (FrtRel (𝕜 := 𝕜) q)

/-- The image of a generator label in `Frt 𝕜 q`. -/
def frtGenerator (q : 𝕜) (g : FrtGen) : Frt 𝕜 q := frtMkAlgHom q (FreeAlgebra.ι 𝕜 g)

@[simp] theorem frtMkAlgHom_ι (q : 𝕜) (g : FrtGen) :
    frtMkAlgHom q (FreeAlgebra.ι 𝕜 g) = frtGenerator q g := rfl

/-- The $(0, 0)$-entry $\mathcal{L}^+_{11}$ of `lPlusMat`. -/
abbrev l11p (q : 𝕜) : Frt 𝕜 q := frtGenerator q .l11p
/-- The $(0, 1)$-entry $\mathcal{L}^+_{12}$ of `lPlusMat`. -/
abbrev l12p (q : 𝕜) : Frt 𝕜 q := frtGenerator q .l12p
/-- The $(1, 1)$-entry $\mathcal{L}^+_{22}$ of `lPlusMat`. -/
abbrev l22p (q : 𝕜) : Frt 𝕜 q := frtGenerator q .l22p
/-- The $(0, 0)$-entry $\mathcal{L}^-_{11}$ of `lMinusMat`. -/
abbrev l11m (q : 𝕜) : Frt 𝕜 q := frtGenerator q .l11m
/-- The $(1, 0)$-entry $\mathcal{L}^-_{21}$ of `lMinusMat`. -/
abbrev l21m (q : 𝕜) : Frt 𝕜 q := frtGenerator q .l21m
/-- The $(1, 1)$-entry $\mathcal{L}^-_{22}$ of `lMinusMat`. -/
abbrev l22m (q : 𝕜) : Frt 𝕜 q := frtGenerator q .l22m

private theorem frtMkAlgHom_rel {x y : FreeAlgebra 𝕜 FrtGen} (h : FrtRel (𝕜 := 𝕜) q x y) :
    frtMkAlgHom q x = frtMkAlgHom q y := RingQuot.mkAlgHom_rel 𝕜 h

@[simp] theorem l11p_mul_l11m : l11p q * l11m q = 1 := by
  simpa only [map_mul, map_one, frtMkAlgHom_ι] using
    frtMkAlgHom_rel (FrtRel.l11p_mul_l11m (𝕜 := 𝕜) (q := q))
@[simp] theorem l11m_mul_l11p : l11m q * l11p q = 1 := by
  simpa only [map_mul, map_one, frtMkAlgHom_ι] using
    frtMkAlgHom_rel (FrtRel.l11m_mul_l11p (𝕜 := 𝕜) (q := q))
@[simp] theorem l22p_mul_l22m : l22p q * l22m q = 1 := by
  simpa only [map_mul, map_one, frtMkAlgHom_ι] using
    frtMkAlgHom_rel (FrtRel.l22p_mul_l22m (𝕜 := 𝕜) (q := q))
@[simp] theorem l22m_mul_l22p : l22m q * l22p q = 1 := by
  simpa only [map_mul, map_one, frtMkAlgHom_ι] using
    frtMkAlgHom_rel (FrtRel.l22m_mul_l22p (𝕜 := 𝕜) (q := q))

/-- The $(0, 0)$-diagonal generator $\mathcal{L}^+_{11}$ as a unit with inverse `l11m q`. -/
def l11pUnit (q : 𝕜) : (Frt 𝕜 q)ˣ := ⟨l11p q, l11m q, l11p_mul_l11m, l11m_mul_l11p⟩
/-- The $(1, 1)$-diagonal generator $\mathcal{L}^+_{22}$ as a unit with inverse `l22m q`. -/
def l22pUnit (q : 𝕜) : (Frt 𝕜 q)ˣ := ⟨l22p q, l22m q, l22p_mul_l22m, l22m_mul_l22p⟩

@[simp] theorem l11pUnit_val : (l11pUnit q : Frt 𝕜 q) = l11p q := rfl
@[simp] theorem l11pUnit_inv : ↑(l11pUnit q)⁻¹ = l11m q := rfl
@[simp] theorem l22pUnit_val : (l22pUnit q : Frt 𝕜 q) = l22p q := rfl
@[simp] theorem l22pUnit_inv : ↑(l22pUnit q)⁻¹ = l22m q := rfl

@[simp] theorem l11p_mul_l11m_mul (x : Frt 𝕜 q) : l11p q * (l11m q * x) = x :=
  Units.mul_inv_cancel_left (l11pUnit q) x
@[simp] theorem l11m_mul_l11p_mul (x : Frt 𝕜 q) : l11m q * (l11p q * x) = x :=
  Units.inv_mul_cancel_left (l11pUnit q) x
@[simp] theorem mul_l11p_mul_l11m (x : Frt 𝕜 q) : x * l11p q * l11m q = x :=
  Units.mul_inv_cancel_right x (l11pUnit q)
@[simp] theorem mul_l11m_mul_l11p (x : Frt 𝕜 q) : x * l11m q * l11p q = x :=
  Units.inv_mul_cancel_right x (l11pUnit q)
@[simp] theorem l22p_mul_l22m_mul (x : Frt 𝕜 q) : l22p q * (l22m q * x) = x :=
  Units.mul_inv_cancel_left (l22pUnit q) x
@[simp] theorem l22m_mul_l22p_mul (x : Frt 𝕜 q) : l22m q * (l22p q * x) = x :=
  Units.inv_mul_cancel_left (l22pUnit q) x
@[simp] theorem mul_l22p_mul_l22m (x : Frt 𝕜 q) : x * l22p q * l22m q = x :=
  Units.mul_inv_cancel_right x (l22pUnit q)
@[simp] theorem mul_l22m_mul_l22p (x : Frt 𝕜 q) : x * l22m q * l22p q = x :=
  Units.inv_mul_cancel_right x (l22pUnit q)

/-- The upper-triangular generating matrix
$\mathcal{L}^+ \in M_2(U_q^{\mathrm{FRT}}(\mathfrak{gl}_2))$. -/
def lPlusMat (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Frt 𝕜 q) :=
  triUpperMat (l11p q) (l12p q) (l22p q)

theorem lPlusMat_def (q : 𝕜) : lPlusMat q = triUpperMat (l11p q) (l12p q) (l22p q) := rfl
@[simp] theorem lPlusMat_00 : lPlusMat q 0 0 = l11p q := rfl
@[simp] theorem lPlusMat_01 : lPlusMat q 0 1 = l12p q := rfl
@[simp] theorem lPlusMat_10 : lPlusMat q 1 0 = 0 := rfl
@[simp] theorem lPlusMat_11 : lPlusMat q 1 1 = l22p q := rfl

/-- The lower-triangular generating matrix
$\mathcal{L}^- \in M_2(U_q^{\mathrm{FRT}}(\mathfrak{gl}_2))$. -/
def lMinusMat (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Frt 𝕜 q) :=
  triLowerMat (l11m q) (l21m q) (l22m q)

theorem lMinusMat_def (q : 𝕜) : lMinusMat q = triLowerMat (l11m q) (l21m q) (l22m q) := rfl
@[simp] theorem lMinusMat_00 : lMinusMat q 0 0 = l11m q := rfl
@[simp] theorem lMinusMat_01 : lMinusMat q 0 1 = 0 := rfl
@[simp] theorem lMinusMat_10 : lMinusMat q 1 0 = l21m q := rfl
@[simp] theorem lMinusMat_11 : lMinusMat q 1 1 = l22m q := rfl

private lemma frtMkAlgHom_mapMatrix_freeLPlus :
    (frtMkAlgHom q).mapMatrix (freeLPlus 𝕜) = lPlusMat q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [freeLPlus, lPlusMat]

private lemma frtMkAlgHom_mapMatrix_freeLMinus :
    (frtMkAlgHom q).mapMatrix (freeLMinus 𝕜) = lMinusMat q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [freeLMinus, lMinusMat]

private lemma mapMatrix_algebraMap_frtMkAlgHom (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
    (frtMkAlgHom q).toRingHom.mapMatrix ((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix M) =
      (algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix M := by
  ext p r; exact (frtMkAlgHom q).commutes (M p r)

private lemma isRTTPair_of_frtRel {A B : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 FrtGen)}
    {A' B' : Matrix (Fin 2) (Fin 2) (Frt 𝕜 q)}
    (hA : (frtMkAlgHom q).mapMatrix A = A') (hB : (frtMkAlgHom q).mapMatrix B = B')
    (hrel : ∀ p r,
      FrtRel q
        (((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q) * leg1 A * leg2 B) p r)
        ((leg2 B * leg1 A *
          (algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q)) p r)) :
    IsRTTPair ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (rMatrix q)) A' B' := by
  rw [isRTTPair_iff]
  have hl1 : (frtMkAlgHom q).toRingHom.mapMatrix (leg1 A) = leg1 A' := by
    rw [RingHom.mapMatrix_apply, ← leg1_map A _ (map_zero _), ← RingHom.mapMatrix_apply]
    exact congrArg leg1 hA
  have hl2 : (frtMkAlgHom q).toRingHom.mapMatrix (leg2 B) = leg2 B' := by
    rw [RingHom.mapMatrix_apply, ← leg2_map B _ (map_zero _), ← RingHom.mapMatrix_apply]
    exact congrArg leg2 hB
  have hmat :
      (frtMkAlgHom q).toRingHom.mapMatrix
          ((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q) * leg1 A * leg2 B) =
        (frtMkAlgHom q).toRingHom.mapMatrix
          (leg2 B * leg1 A * (algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q)) := by
    ext x y; exact frtMkAlgHom_rel (hrel x y)
  simpa only [map_mul, mapMatrix_algebraMap_frtMkAlgHom, hl1, hl2] using hmat

/-- Defining RTT relation $R \mathcal{L}^+_1 \mathcal{L}^+_2 = \mathcal{L}^+_2 \mathcal{L}^+_1 R$
in `Frt 𝕜 q`. -/
theorem isRTTPair_lPlusMat :
    IsRTTPair ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (rMatrix q)) (lPlusMat q) (lPlusMat q) :=
  isRTTPair_of_frtRel frtMkAlgHom_mapMatrix_freeLPlus frtMkAlgHom_mapMatrix_freeLPlus FrtRel.rtt_pp

/-- Defining RTT relation $R \mathcal{L}^-_1 \mathcal{L}^-_2 = \mathcal{L}^-_2 \mathcal{L}^-_1 R$
in `Frt 𝕜 q`. -/
theorem isRTTPair_lMinusMat :
    IsRTTPair ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (rMatrix q)) (lMinusMat q) (lMinusMat q) :=
  isRTTPair_of_frtRel frtMkAlgHom_mapMatrix_freeLMinus frtMkAlgHom_mapMatrix_freeLMinus
    FrtRel.rtt_mm

/-- Defining RTT relation $R \mathcal{L}^+_1 \mathcal{L}^-_2 = \mathcal{L}^-_2 \mathcal{L}^+_1 R$
in `Frt 𝕜 q`. -/
theorem isRTTPair_lPlusMat_lMinusMat :
    IsRTTPair ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (rMatrix q)) (lPlusMat q) (lMinusMat q) :=
  isRTTPair_of_frtRel frtMkAlgHom_mapMatrix_freeLPlus frtMkAlgHom_mapMatrix_freeLMinus
    FrtRel.rtt_pm

private lemma freeAlgLift_rtt_entry {B : Type*} [Ring B] [Algebra 𝕜 B]
    (q : 𝕜) (φ : FreeAlgebra 𝕜 FrtGen →ₐ[𝕜] B)
    {X Y : Matrix (Fin 2) (Fin 2) (FreeAlgebra 𝕜 FrtGen)} {X' Y' : Matrix (Fin 2) (Fin 2) B}
    (hX : φ.mapMatrix X = X') (hY : φ.mapMatrix Y = Y')
    (hXY : IsRTTPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q)) X' Y') (p r : Fin 2 × Fin 2) :
    φ (((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q) * leg1 X * leg2 Y) p r) =
      φ ((leg2 Y * leg1 X *
        (algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q)) p r) := by
  have hφR : φ.toRingHom.mapMatrix ((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q)) =
      (algebraMap 𝕜 B).mapMatrix (rMatrix q) := by
    ext x y; exact φ.commutes (rMatrix q x y)
  have hl1 : φ.toRingHom.mapMatrix (leg1 X) = leg1 X' := by
    rw [RingHom.mapMatrix_apply, ← leg1_map X _ (map_zero _), ← RingHom.mapMatrix_apply]
    exact congrArg leg1 hX
  have hl2 : φ.toRingHom.mapMatrix (leg2 Y) = leg2 Y' := by
    rw [RingHom.mapMatrix_apply, ← leg2_map Y _ (map_zero _), ← RingHom.mapMatrix_apply]
    exact congrArg leg2 hY
  have hML : φ.toRingHom.mapMatrix ((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q) *
      leg1 X * leg2 Y) = (algebraMap 𝕜 B).mapMatrix (rMatrix q) * leg1 X' * leg2 Y' := by
    simp only [map_mul, hφR, hl1, hl2]
  have hMR : φ.toRingHom.mapMatrix (leg2 Y * leg1 X *
      (algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q)) =
      leg2 Y' * leg1 X' * (algebraMap 𝕜 B).mapMatrix (rMatrix q) := by
    simp only [map_mul, hφR, hl1, hl2]
  rw [isRTTPair_iff] at hXY
  have hL : φ (((algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q) *
      leg1 X * leg2 Y) p r) = ((algebraMap 𝕜 B).mapMatrix (rMatrix q) * leg1 X' * leg2 Y') p r :=
    congrFun (congrFun hML p) r
  have hR : φ ((leg2 Y * leg1 X *
      (algebraMap 𝕜 (FreeAlgebra 𝕜 FrtGen)).mapMatrix (rMatrix q)) p r) =
      (leg2 Y' * leg1 X' * (algebraMap 𝕜 B).mapMatrix (rMatrix q)) p r :=
    congrFun (congrFun hMR p) r
  rw [hL, hR]; exact congrFun (congrFun hXY p) r

/-- Universal property of `Frt 𝕜 q`: six elements in a `𝕜`-algebra `B` satisfying diagonal
invertibility and the three matrix RTT relations induce a `𝕜`-algebra homomorphism
`Frt 𝕜 q →ₐ[𝕜] B`. -/
def frtLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜)
    (v11p v12p v22p v11m v21m v22m : B)
    (h11 : v11p * v11m = 1) (h11' : v11m * v11p = 1)
    (h22 : v22p * v22m = 1) (h22' : v22m * v22p = 1)
    (hpp : IsRTTPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      (triUpperMat v11p v12p v22p) (triUpperMat v11p v12p v22p))
    (hmm : IsRTTPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      (triLowerMat v11m v21m v22m) (triLowerMat v11m v21m v22m))
    (hpm : IsRTTPair ((algebraMap 𝕜 B).mapMatrix (rMatrix q))
      (triUpperMat v11p v12p v22p) (triLowerMat v11m v21m v22m)) :
    Frt 𝕜 q →ₐ[𝕜] B :=
  let φ : FreeAlgebra 𝕜 FrtGen →ₐ[𝕜] B :=
    FreeAlgebra.lift 𝕜
      (fun | .l11p => v11p | .l12p => v12p | .l22p => v22p
           | .l11m => v11m | .l21m => v21m | .l22m => v22m)
  have hφp : φ.mapMatrix (freeLPlus 𝕜) = triUpperMat v11p v12p v22p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, freeLPlus]
  have hφm : φ.mapMatrix (freeLMinus 𝕜) = triLowerMat v11m v21m v22m := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, freeLMinus]
  RingQuot.liftAlgHom 𝕜 ⟨φ, by
    rintro _ _ h
    cases h with
    | l11p_mul_l11m => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using h11
    | l11m_mul_l11p => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using h11'
    | l22p_mul_l22m => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using h22
    | l22m_mul_l22p => simpa only [map_mul, map_one, φ, FreeAlgebra.lift_ι_apply] using h22'
    | rtt_pp p r => exact freeAlgLift_rtt_entry q φ hφp hφp hpp p r
    | rtt_mm p r => exact freeAlgLift_rtt_entry q φ hφm hφm hmm p r
    | rtt_pm p r => exact freeAlgLift_rtt_entry q φ hφp hφm hpm p r⟩

section LiftEval

variable {B : Type*} [Ring B] [Algebra 𝕜 B]

@[simp] theorem frtLift_l11p (q : 𝕜) (v11p v12p v22p v11m v21m v22m : B)
    (h11 h11' h22 h22' hpp hmm hpm) :
    frtLift q v11p v12p v22p v11m v21m v22m h11 h11' h22 h22' hpp hmm hpm (l11p q) = v11p :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem frtLift_l12p (q : 𝕜) (v11p v12p v22p v11m v21m v22m : B)
    (h11 h11' h22 h22' hpp hmm hpm) :
    frtLift q v11p v12p v22p v11m v21m v22m h11 h11' h22 h22' hpp hmm hpm (l12p q) = v12p :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem frtLift_l22p (q : 𝕜) (v11p v12p v22p v11m v21m v22m : B)
    (h11 h11' h22 h22' hpp hmm hpm) :
    frtLift q v11p v12p v22p v11m v21m v22m h11 h11' h22 h22' hpp hmm hpm (l22p q) = v22p :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem frtLift_l11m (q : 𝕜) (v11p v12p v22p v11m v21m v22m : B)
    (h11 h11' h22 h22' hpp hmm hpm) :
    frtLift q v11p v12p v22p v11m v21m v22m h11 h11' h22 h22' hpp hmm hpm (l11m q) = v11m :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem frtLift_l21m (q : 𝕜) (v11p v12p v22p v11m v21m v22m : B)
    (h11 h11' h22 h22' hpp hmm hpm) :
    frtLift q v11p v12p v22p v11m v21m v22m h11 h11' h22 h22' hpp hmm hpm (l21m q) = v21m :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
@[simp] theorem frtLift_l22m (q : 𝕜) (v11p v12p v22p v11m v21m v22m : B)
    (h11 h11' h22 h22' hpp hmm hpm) :
    frtLift q v11p v12p v22p v11m v21m v22m h11 h11' h22 h22' hpp hmm hpm (l22m q) = v22m :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two `𝕜`-algebra homomorphisms out of `Frt 𝕜 q` agreeing on `l11p`, `l12p`, `l22p`, and
`l21m` are equal; agreement on `l11m` and `l22m` is automatic by invertibility. -/
@[ext high]
theorem frt_hom_ext {F G : Frt 𝕜 q →ₐ[𝕜] B}
    (h11p : F (l11p q) = G (l11p q)) (h12p : F (l12p q) = G (l12p q))
    (h22p : F (l22p q) = G (l22p q)) (h21m : F (l21m q) = G (l21m q)) : F = G := by
  have h11m : F (l11m q) = G (l11m q) :=
    left_inv_eq_right_inv (a := G (l11p q))
      (by rw [← h11p, ← map_mul, l11m_mul_l11p, map_one])
      (by rw [← map_mul, l11p_mul_l11m, map_one])
  have h22m : F (l22m q) = G (l22m q) :=
    left_inv_eq_right_inv (a := G (l22p q))
      (by rw [← h22p, ← map_mul, l22m_mul_l22p, map_one])
      (by rw [← map_mul, l22p_mul_l22m, map_one])
  apply RingQuot.ringQuot_ext' 𝕜 F G
  apply FreeAlgebra.hom_ext
  funext g; cases g <;> assumption

end LiftEval

/-- The six presentation generators generate `Frt 𝕜 q` as a `𝕜`-algebra. -/
theorem adjoin_range_frtGenerator (q : 𝕜) :
    Algebra.adjoin 𝕜 (Set.range (frtGenerator q)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift 𝕜 (frtGenerator q) = frtMkAlgHom q := by
    apply FreeAlgebra.hom_ext; funext g; simp
  rw [h, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective 𝕜 (FrtRel (𝕜 := 𝕜) q)

/-- Algebraic induction principle for `Frt 𝕜 q`: a property holding on scalars and the six
generators, and closed under multiplication and addition, holds everywhere. -/
@[elab_as_elim]
theorem frt_induction {C : Frt 𝕜 q → Prop}
    (algebraMap : ∀ c, C (algebraMap 𝕜 (Frt 𝕜 q) c))
    (generator : ∀ g, C (frtGenerator q g))
    (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : Frt 𝕜 q) : C a := by
  have ha : a ∈ Algebra.adjoin 𝕜 (Set.range (frtGenerator q)) := by
    rw [adjoin_range_frtGenerator]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact generator g
  | algebraMap c => exact algebraMap c
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

end GeneratorsAndRTT

section ScalarRTT

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

private lemma scalarMat_mul_leg1_mul_leg2_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
    (X Y : Matrix (Fin 2) (Fin 2) A) (p r : Fin 2 × Fin 2) :
    ((algebraMap 𝕜 A).mapMatrix M * leg1 X * leg2 Y) p r =
      ∑ a : Fin 2, ∑ b : Fin 2, M p (a, b) • (X a r.1 * Y b r.2) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, leg1_mul_leg2_apply, ← Algebra.smul_def]

private lemma leg2_mul_leg1_mul_scalarMat_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
    (X Y : Matrix (Fin 2) (Fin 2) A) (p r : Fin 2 × Fin 2) :
    (leg2 Y * leg1 X * (algebraMap 𝕜 A).mapMatrix M) p r =
      ∑ a : Fin 2, ∑ b : Fin 2, M (a, b) r • (Y p.2 b * X p.1 a) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [leg2_mul_leg1_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← Algebra.commutes,
    ← Algebra.smul_def]

private lemma rtt_entry_eq {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}
    {X Y : Matrix (Fin 2) (Fin 2) A}
    (h : IsRTTPair ((algebraMap 𝕜 A).mapMatrix M) X Y) (p r : Fin 2 × Fin 2) :
    ∑ a : Fin 2, ∑ b : Fin 2, M p (a, b) • (X a r.1 * Y b r.2) =
      ∑ a : Fin 2, ∑ b : Fin 2, M (a, b) r • (Y p.2 b * X p.1 a) := by
  rw [isRTTPair_iff] at h
  have e := congrFun (congrFun h p) r
  rwa [scalarMat_mul_leg1_mul_leg2_apply, leg2_mul_leg1_mul_scalarMat_apply] at e

private lemma rMatrix_left_00 (q : 𝕜) (f : Fin 2 → Fin 2 → A) :
    ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (0, 0) (a, b) • f a b = q • f 0 0 := by
  simp [Fin.sum_univ_two]

private lemma rMatrix_left_01 (q : 𝕜) (f : Fin 2 → Fin 2 → A) :
    ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (0, 1) (a, b) • f a b = f 0 1 + (q - q⁻¹) • f 1 0 := by
  simp [Fin.sum_univ_two]

private lemma rMatrix_left_10 (q : 𝕜) (f : Fin 2 → Fin 2 → A) :
    ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (1, 0) (a, b) • f a b = f 1 0 := by
  simp [Fin.sum_univ_two]

private lemma rMatrix_left_11 (q : 𝕜) (f : Fin 2 → Fin 2 → A) :
    ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (1, 1) (a, b) • f a b = q • f 1 1 := by
  simp [Fin.sum_univ_two]

private lemma rMatrix_right_00 (q : 𝕜) (g : Fin 2 → Fin 2 → A) :
    ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (a, b) (0, 0) • g a b = q • g 0 0 := by
  simp [Fin.sum_univ_two]

private lemma rMatrix_right_01 (q : 𝕜) (g : Fin 2 → Fin 2 → A) :
    ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (a, b) (0, 1) • g a b = g 0 1 := by
  simp [Fin.sum_univ_two]

private lemma rMatrix_right_10 (q : 𝕜) (g : Fin 2 → Fin 2 → A) :
    ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (a, b) (1, 0) • g a b = (q - q⁻¹) • g 0 1 + g 1 0 := by
  simp [Fin.sum_univ_two]

private lemma rMatrix_right_11 (q : 𝕜) (g : Fin 2 → Fin 2 → A) :
    ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (a, b) (1, 1) • g a b = q • g 1 1 := by
  simp [Fin.sum_univ_two]

private lemma smul_sub_add_cancel {x y : A} {q : 𝕜} (hq : q ≠ 0)
    (h : q • x = y) : (q - q⁻¹) • y + x = q • y := by
  have hx : x = q⁻¹ • y := by rw [← h, smul_smul, inv_mul_cancel₀ hq, one_smul]
  rw [hx]; match_scalars; ring

private lemma smul_add_sub_cancel {x y : A} {q : 𝕜} (hq : q ≠ 0)
    (h : y = q • x) : x + (q - q⁻¹) • y = q • y := by
  have hx : x = q⁻¹ • y := by rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]
  rw [hx]; match_scalars; ring

private lemma fin_two_eq (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Scalar characterization of the `(+, +)` RTT relation over any `𝕜`-algebra `A` when `q ≠ 0`. -/
theorem isRTTPair_rMatrix_pp_iff {q : 𝕜} (hq : q ≠ 0) (a b d : A) :
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        (triUpperMat a b d) (triUpperMat a b d) ↔
      a * d = d * a ∧ q • (a * b) = b * a ∧ d * b = q • (b * d) := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨had, hab, hdb⟩ ↦ ?_⟩
  · have e := rtt_entry_eq h (0, 1) (0, 1); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (0, 0) (0, 1); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (1, 0) (1, 1); simpa [Fin.sum_univ_two] using e
  · rw [isRTTPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [scalarMat_mul_leg1_mul_leg2_apply, leg2_mul_leg1_mul_scalarMat_apply]
    rcases fin_two_eq i₁ with rfl | rfl <;> rcases fin_two_eq i₂ with rfl | rfl <;>
      (first
      | rw [rMatrix_left_00] | rw [rMatrix_left_01]
      | rw [rMatrix_left_10] | rw [rMatrix_left_11]) <;>
      rcases fin_two_eq j₁ with rfl | rfl <;> rcases fin_two_eq j₂ with rfl | rfl <;>
      (first
      | rw [rMatrix_right_00] | rw [rMatrix_right_01]
      | rw [rMatrix_right_10] | rw [rMatrix_right_11]) <;>
      dsimp only [triUpperMat_00, triUpperMat_01, triUpperMat_10, triUpperMat_11] <;>
      (try simp only [mul_zero, zero_mul, smul_zero, add_zero, zero_add]) <;>
      (first
        | exact had | exact had.symm | exact hab | exact hdb
        | exact (smul_sub_add_cancel hq hab).symm
        | exact smul_add_sub_cancel hq hdb)

/-- Scalar characterization of the `(-, -)` RTT relation over any `𝕜`-algebra `A` when `q ≠ 0`. -/
theorem isRTTPair_rMatrix_mm_iff {q : 𝕜} (hq : q ≠ 0) (a' c' d' : A) :
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        (triLowerMat a' c' d') (triLowerMat a' c' d') ↔
      a' * d' = d' * a' ∧ c' * a' = q • (a' * c') ∧ q • (c' * d') = d' * c' := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨had, hca, hcd⟩ ↦ ?_⟩
  · have e := rtt_entry_eq h (0, 1) (0, 1); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (1, 0) (0, 0); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (1, 1) (0, 1); simpa [Fin.sum_univ_two] using e
  · rw [isRTTPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [scalarMat_mul_leg1_mul_leg2_apply, leg2_mul_leg1_mul_scalarMat_apply]
    rcases fin_two_eq i₁ with rfl | rfl <;> rcases fin_two_eq i₂ with rfl | rfl <;>
      (first
      | rw [rMatrix_left_00] | rw [rMatrix_left_01]
      | rw [rMatrix_left_10] | rw [rMatrix_left_11]) <;>
      rcases fin_two_eq j₁ with rfl | rfl <;> rcases fin_two_eq j₂ with rfl | rfl <;>
      (first
      | rw [rMatrix_right_00] | rw [rMatrix_right_01]
      | rw [rMatrix_right_10] | rw [rMatrix_right_11]) <;>
      dsimp only [triLowerMat_00, triLowerMat_01, triLowerMat_10, triLowerMat_11] <;>
      (try simp only [mul_zero, zero_mul, smul_zero, add_zero, zero_add]) <;>
      (first
        | exact had | exact had.symm | exact hca | exact hcd
        | exact smul_add_sub_cancel hq hca
        | exact (smul_sub_add_cancel hq hcd).symm)

/-- Scalar characterization of the `(+, -)` RTT relation over any `𝕜`-algebra `A` when `q ≠ 0`. -/
theorem isRTTPair_rMatrix_pm_iff {q : 𝕜} (hq : q ≠ 0) (a b d a' c' d' : A) :
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q))
        (triUpperMat a b d) (triLowerMat a' c' d') ↔
      a * a' = a' * a ∧ a * d' = d' * a ∧ d * a' = a' * d ∧ d * d' = d' * d ∧
      q • (b * a') = a' * b ∧ a * c' = q • (c' * a) ∧
      b * d' = q • (d' * b) ∧ q • (d * c') = c' * d ∧
      b * c' - c' * b = (q - q⁻¹) • (d' * a - d * a') := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun ⟨haa', had', hda', hdd', hba', hac', hbd', hdc', hbc⟩ ↦ ?_⟩
  · have e := rtt_entry_eq h (0, 0) (0, 0)
    rw [rMatrix_left_00, rMatrix_right_00] at e
    exact (smul_right_inj hq).mp e
  · have e := rtt_entry_eq h (0, 1) (0, 1); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (1, 0) (1, 0); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (1, 1) (1, 1)
    rw [rMatrix_left_11, rMatrix_right_11] at e
    exact (smul_right_inj hq).mp e
  · have e := rtt_entry_eq h (0, 0) (1, 0); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (0, 1) (0, 0); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (0, 1) (1, 1); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (1, 1) (1, 0); simpa [Fin.sum_univ_two] using e
  · have e := rtt_entry_eq h (0, 1) (1, 0)
    rw [rMatrix_left_01, rMatrix_right_10] at e
    rw [smul_sub, sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using e
  · rw [isRTTPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [scalarMat_mul_leg1_mul_leg2_apply, leg2_mul_leg1_mul_scalarMat_apply]
    rcases fin_two_eq i₁ with rfl | rfl <;> rcases fin_two_eq i₂ with rfl | rfl <;>
      (first
      | rw [rMatrix_left_00] | rw [rMatrix_left_01]
      | rw [rMatrix_left_10] | rw [rMatrix_left_11]) <;>
      rcases fin_two_eq j₁ with rfl | rfl <;> rcases fin_two_eq j₂ with rfl | rfl <;>
      (first
      | rw [rMatrix_right_00] | rw [rMatrix_right_01]
      | rw [rMatrix_right_10] | rw [rMatrix_right_11]) <;>
      dsimp only [triUpperMat_00, triUpperMat_01, triUpperMat_10, triUpperMat_11,
        triLowerMat_00, triLowerMat_01, triLowerMat_10, triLowerMat_11] <;>
      (try simp only [mul_zero, zero_mul, smul_zero, add_zero, zero_add]) <;>
      (first
        | exact congrArg (q • ·) haa' | exact had' | exact hda'
        | exact congrArg (q • ·) hdd' | exact hba' | exact hac' | exact hbd' | exact hdc'
        | (rw [smul_sub, sub_eq_sub_iff_add_eq_add] at hbc
           simpa [add_comm] using hbc))

end ScalarRTT

section FrtScalarRelations

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

private lemma inv_smul_of_smul_eq {x y : Frt 𝕜 q} (h0 : q = 0 → x = 0 ∧ y = 0)
    (h : q • x = y) : x = q⁻¹ • y := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [h0 rfl]
  · rw [← h, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Scalar FRT relation $\mathcal{L}^+_{11} \mathcal{L}^+_{22} =
\mathcal{L}^+_{22} \mathcal{L}^+_{11}$. -/
theorem l11p_mul_l22p : l11p q * l22p q = l22p q * l11p q := by
  simpa [Fin.sum_univ_two, lPlusMat_def] using
    rtt_entry_eq (isRTTPair_lPlusMat (q := q)) (0, 1) (0, 1)

/-- Scalar FRT relation $q \mathcal{L}^+_{11} \mathcal{L}^+_{12} =
\mathcal{L}^+_{12} \mathcal{L}^+_{11}$. -/
theorem q_smul_l11p_mul_l12p : q • (l11p q * l12p q) = l12p q * l11p q := by
  simpa [Fin.sum_univ_two, lPlusMat_def] using
    rtt_entry_eq (isRTTPair_lPlusMat (q := q)) (0, 0) (0, 1)

/-- Scalar FRT relation $\mathcal{L}^+_{22} \mathcal{L}^+_{12} =
q \mathcal{L}^+_{12} \mathcal{L}^+_{22}$. -/
theorem l22p_mul_l12p : l22p q * l12p q = q • (l12p q * l22p q) := by
  simpa [Fin.sum_univ_two, lPlusMat_def] using
    rtt_entry_eq (isRTTPair_lPlusMat (q := q)) (1, 0) (1, 1)

/-- Scalar FRT relation $\mathcal{L}^-_{11} \mathcal{L}^-_{22} =
\mathcal{L}^-_{22} \mathcal{L}^-_{11}$. -/
theorem l11m_mul_l22m : l11m q * l22m q = l22m q * l11m q := by
  simpa [Fin.sum_univ_two, lMinusMat_def] using
    rtt_entry_eq (isRTTPair_lMinusMat (q := q)) (0, 1) (0, 1)

/-- Scalar FRT relation $\mathcal{L}^-_{21} \mathcal{L}^-_{11} =
q \mathcal{L}^-_{11} \mathcal{L}^-_{21}$. -/
theorem l21m_mul_l11m : l21m q * l11m q = q • (l11m q * l21m q) := by
  simpa [Fin.sum_univ_two, lMinusMat_def] using
    rtt_entry_eq (isRTTPair_lMinusMat (q := q)) (1, 0) (0, 0)

/-- Scalar FRT relation $q \mathcal{L}^-_{21} \mathcal{L}^-_{22} =
\mathcal{L}^-_{22} \mathcal{L}^-_{21}$. -/
theorem q_smul_l21m_mul_l22m : q • (l21m q * l22m q) = l22m q * l21m q := by
  simpa [Fin.sum_univ_two, lMinusMat_def] using
    rtt_entry_eq (isRTTPair_lMinusMat (q := q)) (1, 1) (0, 1)

/-- Scalar FRT relation $\mathcal{L}^+_{11} \mathcal{L}^-_{22} =
\mathcal{L}^-_{22} \mathcal{L}^+_{11}$. -/
theorem l11p_mul_l22m : l11p q * l22m q = l22m q * l11p q := by
  simpa [Fin.sum_univ_two, lPlusMat_def, lMinusMat_def] using
    rtt_entry_eq (isRTTPair_lPlusMat_lMinusMat (q := q)) (0, 1) (0, 1)

/-- Scalar FRT relation $\mathcal{L}^+_{22} \mathcal{L}^-_{11} =
\mathcal{L}^-_{11} \mathcal{L}^+_{22}$. -/
theorem l22p_mul_l11m : l22p q * l11m q = l11m q * l22p q := by
  simpa [Fin.sum_univ_two, lPlusMat_def, lMinusMat_def] using
    rtt_entry_eq (isRTTPair_lPlusMat_lMinusMat (q := q)) (1, 0) (1, 0)

/-- Scalar FRT relation $q \mathcal{L}^+_{12} \mathcal{L}^-_{11} =
\mathcal{L}^-_{11} \mathcal{L}^+_{12}$. -/
theorem q_smul_l12p_mul_l11m : q • (l12p q * l11m q) = l11m q * l12p q := by
  simpa [Fin.sum_univ_two, lPlusMat_def, lMinusMat_def] using
    rtt_entry_eq (isRTTPair_lPlusMat_lMinusMat (q := q)) (0, 0) (1, 0)

/-- Scalar FRT relation $\mathcal{L}^+_{11} \mathcal{L}^-_{21} =
q \mathcal{L}^-_{21} \mathcal{L}^+_{11}$. -/
theorem l11p_mul_l21m : l11p q * l21m q = q • (l21m q * l11p q) := by
  simpa [Fin.sum_univ_two, lPlusMat_def, lMinusMat_def] using
    rtt_entry_eq (isRTTPair_lPlusMat_lMinusMat (q := q)) (0, 1) (0, 0)

/-- Scalar FRT relation $\mathcal{L}^+_{12} \mathcal{L}^-_{22} =
q \mathcal{L}^-_{22} \mathcal{L}^+_{12}$. -/
theorem l12p_mul_l22m : l12p q * l22m q = q • (l22m q * l12p q) := by
  simpa [Fin.sum_univ_two, lPlusMat_def, lMinusMat_def] using
    rtt_entry_eq (isRTTPair_lPlusMat_lMinusMat (q := q)) (0, 1) (1, 1)

/-- Scalar FRT relation $q \mathcal{L}^+_{22} \mathcal{L}^-_{21} =
\mathcal{L}^-_{21} \mathcal{L}^+_{22}$. -/
theorem q_smul_l22p_mul_l21m : q • (l22p q * l21m q) = l21m q * l22p q := by
  simpa [Fin.sum_univ_two, lPlusMat_def, lMinusMat_def] using
    rtt_entry_eq (isRTTPair_lPlusMat_lMinusMat (q := q)) (1, 1) (1, 0)

/-- Scalar FRT commutator relation
$\mathcal{L}^+_{12} \mathcal{L}^-_{21} - \mathcal{L}^-_{21} \mathcal{L}^+_{12} =
(q - q^{-1})(\mathcal{L}^-_{22} \mathcal{L}^+_{11} - \mathcal{L}^+_{22} \mathcal{L}^-_{11})$. -/
theorem l12p_mul_l21m_sub_l21m_mul_l12p :
    l12p q * l21m q - l21m q * l12p q =
      (q - q⁻¹) • (l22m q * l11p q - l22p q * l11m q) := by
  have e := rtt_entry_eq (isRTTPair_lPlusMat_lMinusMat (q := q)) (0, 1) (1, 0)
  simp [Fin.sum_univ_two, lPlusMat_def, lMinusMat_def] at e
  rw [smul_sub, sub_eq_sub_iff_add_eq_add]
  simpa [add_comm] using e

@[simp] theorem l12p_zero : l12p (0 : 𝕜) = 0 := by
  have e := q_smul_l11p_mul_l12p (q := (0 : 𝕜))
  simp only [zero_smul] at e
  calc l12p (0 : 𝕜) = (l12p (0 : 𝕜) * l11p (0 : 𝕜)) * l11m (0 : 𝕜) :=
        (mul_l11p_mul_l11m (l12p (0 : 𝕜))).symm
    _ = 0 := by rw [← e, zero_mul]

@[simp] theorem l21m_zero : l21m (0 : 𝕜) = 0 := by
  have e := l11p_mul_l21m (q := (0 : 𝕜))
  simp only [zero_smul] at e
  calc l21m (0 : 𝕜) = l11m (0 : 𝕜) * (l11p (0 : 𝕜) * l21m (0 : 𝕜)) :=
        (l11m_mul_l11p_mul (l21m (0 : 𝕜))).symm
    _ = 0 := by rw [e, mul_zero]

/-- Derived commutation $\mathcal{L}^+_{11} \mathcal{L}^+_{12} =
q^{-1} \mathcal{L}^+_{12} \mathcal{L}^+_{11}$. -/
theorem l11p_mul_l12p : l11p q * l12p q = q⁻¹ • (l12p q * l11p q) :=
  inv_smul_of_smul_eq (fun h ↦ by subst h; simp) q_smul_l11p_mul_l12p

/-- Derived commutation $\mathcal{L}^+_{12} \mathcal{L}^+_{22} =
q^{-1} \mathcal{L}^+_{22} \mathcal{L}^+_{12}$. -/
theorem l12p_mul_l22p : l12p q * l22p q = q⁻¹ • (l22p q * l12p q) :=
  inv_smul_of_smul_eq (fun h ↦ by subst h; simp) l22p_mul_l12p.symm

/-- Derived commutation $\mathcal{L}^-_{11} \mathcal{L}^-_{21} =
q^{-1} \mathcal{L}^-_{21} \mathcal{L}^-_{11}$. -/
theorem l11m_mul_l21m : l11m q * l21m q = q⁻¹ • (l21m q * l11m q) :=
  inv_smul_of_smul_eq (fun h ↦ by subst h; simp) l21m_mul_l11m.symm

/-- Derived commutation $\mathcal{L}^-_{21} \mathcal{L}^-_{22} =
q^{-1} \mathcal{L}^-_{22} \mathcal{L}^-_{21}$. -/
theorem l21m_mul_l22m : l21m q * l22m q = q⁻¹ • (l22m q * l21m q) :=
  inv_smul_of_smul_eq (fun h ↦ by subst h; simp) q_smul_l21m_mul_l22m

/-- Derived commutation $\mathcal{L}^+_{12} \mathcal{L}^-_{11} =
q^{-1} \mathcal{L}^-_{11} \mathcal{L}^+_{12}$. -/
theorem l12p_mul_l11m : l12p q * l11m q = q⁻¹ • (l11m q * l12p q) :=
  inv_smul_of_smul_eq (fun h ↦ by subst h; simp) q_smul_l12p_mul_l11m

/-- Derived commutation $\mathcal{L}^-_{21} \mathcal{L}^+_{11} =
q^{-1} \mathcal{L}^+_{11} \mathcal{L}^-_{21}$. -/
theorem l21m_mul_l11p : l21m q * l11p q = q⁻¹ • (l11p q * l21m q) :=
  inv_smul_of_smul_eq (fun h ↦ by subst h; simp) l11p_mul_l21m.symm

/-- Derived commutation $\mathcal{L}^-_{22} \mathcal{L}^+_{12} =
q^{-1} \mathcal{L}^+_{12} \mathcal{L}^-_{22}$. -/
theorem l22m_mul_l12p : l22m q * l12p q = q⁻¹ • (l12p q * l22m q) :=
  inv_smul_of_smul_eq (fun h ↦ by subst h; simp) l12p_mul_l22m.symm

/-- Derived commutation $\mathcal{L}^+_{22} \mathcal{L}^-_{21} =
q^{-1} \mathcal{L}^-_{21} \mathcal{L}^+_{22}$. -/
theorem l22p_mul_l21m : l22p q * l21m q = q⁻¹ • (l21m q * l22p q) :=
  inv_smul_of_smul_eq (fun h ↦ by subst h; simp) q_smul_l22p_mul_l21m

end FrtScalarRelations

end FrtPresentation

/-! ### 2. Isomorphism $U_q^{\mathrm{FRT}}(\mathfrak{gl}_2) \simeq U_q(\mathfrak{gl}_2)$ -/

section FrtIso

variable {𝕜 : Type*} [Field 𝕜]

/-- The image $\Psi(\mathcal{L}^+) \in M_2(U_q(\mathfrak{gl}_2))$ given by
$\begin{pmatrix} K_1 & (q - q^{-1}) K_1 F \\ 0 & K_2 \end{pmatrix}$. -/
def frtPsiLPlus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q) :=
  triUpperMat (k₁ q) ((q - q⁻¹) • (k₁ q * f q)) (k₂ q)

theorem frtPsiLPlus_def (q : 𝕜) :
    frtPsiLPlus q = triUpperMat (k₁ q) ((q - q⁻¹) • (k₁ q * f q)) (k₂ q) := rfl
@[simp] theorem frtPsiLPlus_00 (q : 𝕜) : frtPsiLPlus q 0 0 = k₁ q := rfl
@[simp] theorem frtPsiLPlus_01 (q : 𝕜) : frtPsiLPlus q 0 1 = (q - q⁻¹) • (k₁ q * f q) := rfl
@[simp] theorem frtPsiLPlus_10 (q : 𝕜) : frtPsiLPlus q 1 0 = 0 := rfl
@[simp] theorem frtPsiLPlus_11 (q : 𝕜) : frtPsiLPlus q 1 1 = k₂ q := rfl

/-- The image $\Psi(\mathcal{L}^-) \in M_2(U_q(\mathfrak{gl}_2))$ given by
$\begin{pmatrix} K_1^{-1} & 0 \\ -(q - q^{-1}) E K_1^{-1} & K_2^{-1} \end{pmatrix}$. -/
def frtPsiLMinus (q : 𝕜) : Matrix (Fin 2) (Fin 2) (UqGl2 𝕜 q) :=
  triLowerMat (k₁Inv q) (-(q - q⁻¹) • (e q * k₁Inv q)) (k₂Inv q)

theorem frtPsiLMinus_def (q : 𝕜) :
    frtPsiLMinus q = triLowerMat (k₁Inv q) (-(q - q⁻¹) • (e q * k₁Inv q)) (k₂Inv q) := rfl
@[simp] theorem frtPsiLMinus_00 (q : 𝕜) : frtPsiLMinus q 0 0 = k₁Inv q := rfl
@[simp] theorem frtPsiLMinus_01 (q : 𝕜) : frtPsiLMinus q 0 1 = 0 := rfl
@[simp] theorem frtPsiLMinus_10 (q : 𝕜) :
    frtPsiLMinus q 1 0 = -(q - q⁻¹) • (e q * k₁Inv q) := rfl
@[simp] theorem frtPsiLMinus_11 (q : 𝕜) : frtPsiLMinus q 1 1 = k₂Inv q := rfl

private lemma isRTTPair_diag_zero {A : Type*} [Ring A] [Algebra 𝕜 A]
    {a₁ d₁ a₂ d₂ : A} (h2 : a₁ * d₂ = d₂ * a₁) (h3 : d₁ * a₂ = a₂ * d₁) :
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix (0 : 𝕜)))
      (triUpperMat a₁ 0 d₁) (triUpperMat a₂ 0 d₂) := by
  rw [isRTTPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [scalarMat_mul_leg1_mul_leg2_apply, leg2_mul_leg1_mul_scalarMat_apply]
  rcases fin_two_eq i₁ with rfl | rfl <;> rcases fin_two_eq i₂ with rfl | rfl <;>
    (first
    | rw [rMatrix_left_00] | rw [rMatrix_left_01]
    | rw [rMatrix_left_10] | rw [rMatrix_left_11]) <;>
    rcases fin_two_eq j₁ with rfl | rfl <;> rcases fin_two_eq j₂ with rfl | rfl <;>
    (first
    | rw [rMatrix_right_00] | rw [rMatrix_right_01]
    | rw [rMatrix_right_10] | rw [rMatrix_right_11]) <;>
    dsimp only [triUpperMat_00, triUpperMat_01, triUpperMat_10, triUpperMat_11] <;>
    simp only [mul_zero, zero_mul, zero_smul, smul_zero, add_zero, zero_add, sub_zero,
      inv_zero] <;>
    (first | exact h2 | exact h3)

/-- The matrix `frtPsiLPlus q` satisfies the `(+, +)` RTT relation in `UqGl2 𝕜 q`. -/
theorem isRTTPair_frtPsiLPlus (q : 𝕜) :
    IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rMatrix q))
      (frtPsiLPlus q) (frtPsiLPlus q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [frtPsiLPlus_def] using isRTTPair_diag_zero k₁_mul_k₂ k₁_mul_k₂.symm
  · rw [frtPsiLPlus_def, isRTTPair_rMatrix_pp_iff hq]
    refine ⟨k₁_mul_k₂, ?_, ?_⟩
    · simp only [mul_smul_comm, smul_mul_assoc, mul_assoc (k₁ q), f_mul_k₁, smul_comm q]
    · simp only [mul_smul_comm, smul_mul_assoc]
      rw [← mul_assoc (k₂ q), ← k₁_mul_k₂, mul_assoc (k₁ q), k₂_mul_f, mul_smul_comm,
        ← mul_assoc (k₁ q), smul_comm q]

/-- The matrix `frtPsiLMinus q` satisfies the `(-, -)` RTT relation in `UqGl2 𝕜 q`. -/
theorem isRTTPair_frtPsiLMinus (q : 𝕜) :
    IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rMatrix q))
      (frtPsiLMinus q) (frtPsiLMinus q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [frtPsiLMinus_def, triUpperMat, triLowerMat] using
      isRTTPair_diag_zero k₁Inv_mul_k₂Inv k₁Inv_mul_k₂Inv.symm
  · rw [frtPsiLMinus_def, isRTTPair_rMatrix_mm_iff hq]
    refine ⟨k₁Inv_mul_k₂Inv, ?_, ?_⟩
    · simp only [neg_smul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
      rw [show e q * k₁Inv q * k₁Inv q = (e q * k₁Inv q) * k₁Inv q from rfl]
      nth_rw 1 [e_mul_k₁Inv]
      rw [smul_mul_assoc, smul_neg, smul_comm, mul_assoc]
    · simp only [neg_smul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
      rw [mul_assoc (e q), k₁Inv_mul_k₂Inv, ← mul_assoc (e q), e_mul_k₂Inv, smul_mul_assoc,
        smul_neg, smul_comm q, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hq, mul_one,
        mul_assoc]

/-- The pair `(frtPsiLPlus q, frtPsiLMinus q)` satisfies the `(+, -)` RTT relation in `UqGl2 𝕜 q`.
-/
theorem isRTTPair_frtPsiLPlus_frtPsiLMinus (q : 𝕜) :
    IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (rMatrix q))
      (frtPsiLPlus q) (frtPsiLMinus q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [frtPsiLPlus_def, frtPsiLMinus_def, triUpperMat, triLowerMat] using
      isRTTPair_diag_zero k₁_mul_k₂Inv k₂_mul_k₁Inv
  · rw [frtPsiLPlus_def, frtPsiLMinus_def, isRTTPair_rMatrix_pm_iff hq]
    refine ⟨by simp, k₁_mul_k₂Inv, k₂_mul_k₁Inv, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [smul_mul_assoc, mul_smul_comm, mul_assoc (k₁ q), f_mul_k₁Inv]
      rw [k₁_mul_k₁Inv_mul, k₁Inv_mul_k₁_mul, smul_comm q, smul_smul, smul_smul, mul_assoc,
        mul_inv_cancel₀ hq, mul_one]
    · simp only [neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
      rw [← mul_assoc (k₁ q), k₁_mul_e, smul_mul_assoc, mul_assoc (e q), k₁_mul_k₁Inv, mul_one,
        mul_assoc (e q), k₁Inv_mul_k₁, mul_one, smul_neg, smul_comm]
    · simp only [smul_mul_assoc, mul_smul_comm]
      rw [mul_assoc (k₁ q), f_mul_k₂Inv, mul_smul_comm, ← mul_assoc, k₁_mul_k₂Inv, mul_assoc,
        ← mul_assoc (k₂Inv q), smul_comm]
    · simp only [neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
      rw [← mul_assoc (k₂ q), k₂_mul_e, smul_mul_assoc, smul_neg, smul_comm q (q - q⁻¹),
        smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hq, mul_one, mul_assoc (e q),
        k₂_mul_k₁Inv, ← mul_assoc]
    · have hfe1 : (k₁ q * f q) * (e q * k₁Inv q) = f q * e q := by
        rw [k₁_mul_f, e_mul_k₁Inv, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hq,
          one_smul, mul_assoc (f q), ← mul_assoc (k₁ q), k₁_mul_k₁Inv, one_mul]
      have hef1 : (e q * k₁Inv q) * (k₁ q * f q) = e q * f q := by
        rw [mul_assoc (e q), ← mul_assoc (k₁Inv q), k₁Inv_mul_k₁, one_mul]
      simp only [neg_smul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, hfe1, hef1]
      rw [smul_neg, sub_neg_eq_add, neg_add_eq_sub, ← smul_sub, ← smul_sub, e_mul_f_sub_f_mul_e]
      rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
      · simp [hd]
      · rw [smul_smul (q - q⁻¹) (q - q⁻¹)⁻¹, mul_inv_cancel₀ hd, one_smul,
          k₁_mul_k₂Inv, k₁Inv_mul_k₂]

/-- The canonical `𝕜`-algebra homomorphism $\Psi \colon U_q^{\mathrm{FRT}}(\mathfrak{gl}_2) \to
U_q(\mathfrak{gl}_2)$, valid for every `q : 𝕜`. -/
def frtToUqGl2 (q : 𝕜) : Frt 𝕜 q →ₐ[𝕜] UqGl2 𝕜 q :=
  frtLift q (k₁ q) ((q - q⁻¹) • (k₁ q * f q)) (k₂ q)
    (k₁Inv q) (-(q - q⁻¹) • (e q * k₁Inv q)) (k₂Inv q)
    k₁_mul_k₁Inv k₁Inv_mul_k₁ k₂_mul_k₂Inv k₂Inv_mul_k₂
    (isRTTPair_frtPsiLPlus q) (isRTTPair_frtPsiLMinus q) (isRTTPair_frtPsiLPlus_frtPsiLMinus q)

@[simp] theorem frtToUqGl2_l11p (q : 𝕜) : frtToUqGl2 q (l11p q) = k₁ q := frtLift_l11p ..
@[simp] theorem frtToUqGl2_l12p (q : 𝕜) :
    frtToUqGl2 q (l12p q) = (q - q⁻¹) • (k₁ q * f q) := frtLift_l12p ..
@[simp] theorem frtToUqGl2_l22p (q : 𝕜) : frtToUqGl2 q (l22p q) = k₂ q := frtLift_l22p ..
@[simp] theorem frtToUqGl2_l11m (q : 𝕜) : frtToUqGl2 q (l11m q) = k₁Inv q := frtLift_l11m ..
@[simp] theorem frtToUqGl2_l21m (q : 𝕜) :
    frtToUqGl2 q (l21m q) = -(q - q⁻¹) • (e q * k₁Inv q) := frtLift_l21m ..
@[simp] theorem frtToUqGl2_l22m (q : 𝕜) : frtToUqGl2 q (l22m q) = k₂Inv q := frtLift_l22m ..

/-- Entrywise action of `frtToUqGl2 q` on `lPlusMat q` produces `frtPsiLPlus q`. -/
theorem frtToUqGl2_mapMatrix_lPlusMat (q : 𝕜) :
    (frtToUqGl2 q).mapMatrix (lPlusMat q) = frtPsiLPlus q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lPlusMat, frtPsiLPlus]

/-- Entrywise action of `frtToUqGl2 q` on `lMinusMat q` produces `frtPsiLMinus q`. -/
theorem frtToUqGl2_mapMatrix_lMinusMat (q : 𝕜) :
    (frtToUqGl2 q).mapMatrix (lMinusMat q) = frtPsiLMinus q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lMinusMat, frtPsiLMinus]

/-- The inverse `𝕜`-algebra homomorphism $\Phi \colon U_q(\mathfrak{gl}_2) \to
U_q^{\mathrm{FRT}}(\mathfrak{gl}_2)$ when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
def uqGl2ToFrt (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) : UqGl2 𝕜 q →ₐ[𝕜] Frt 𝕜 q :=
  lift q
    (-((q - q⁻¹)⁻¹ • (l21m q * l11p q))) ((q - q⁻¹)⁻¹ • (l11m q * l12p q))
    (l11p q) (l11m q) (l22p q) (l22m q)
    l11p_mul_l11m l11m_mul_l11p l22p_mul_l22m l22m_mul_l22p l11p_mul_l22p
    (by
      simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc (l11p q)]
      rw [l11p_mul_l21m, smul_mul_assoc, smul_neg, smul_comm])
    (by
      simp only [mul_smul_comm, smul_mul_assoc, l11p_mul_l11m_mul]
      rw [mul_assoc (l11m q), ← q_smul_l11p_mul_l12p, mul_smul_comm, ← mul_assoc (l11m q),
        l11m_mul_l11p, one_mul, smul_comm q⁻¹, smul_smul, smul_smul, mul_assoc,
        inv_mul_cancel₀ hq, mul_one])
    (by
      simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
      rw [← mul_assoc (l22p q), l22p_mul_l21m, smul_mul_assoc, smul_neg, smul_comm,
        mul_assoc (l21m q), ← l11p_mul_l22p, ← mul_assoc])
    (by
      simp only [mul_smul_comm, smul_mul_assoc]
      rw [← mul_assoc (l22p q), l22p_mul_l11m, mul_assoc (l11m q), l22p_mul_l12p, mul_smul_comm,
        ← mul_assoc (l11m q), smul_comm])
    (by
      have h1 : (-((q - q⁻¹)⁻¹ • (l21m q * l11p q))) * ((q - q⁻¹)⁻¹ • (l11m q * l12p q)) =
          -(((q - q⁻¹)⁻¹ * (q - q⁻¹)⁻¹) • (l21m q * l12p q)) := by
        simp only [neg_mul, mul_smul_comm, smul_mul_assoc, smul_neg]
        rw [smul_smul, mul_assoc (l21m q), l11p_mul_l11m_mul]
      have h2 : ((q - q⁻¹)⁻¹ • (l11m q * l12p q)) * (-((q - q⁻¹)⁻¹ • (l21m q * l11p q))) =
          -(((q - q⁻¹)⁻¹ * (q - q⁻¹)⁻¹) • (l12p q * l21m q)) := by
        simp only [mul_neg, mul_smul_comm, smul_mul_assoc]
        rw [smul_smul, ← q_smul_l12p_mul_l11m, smul_mul_assoc, l21m_mul_l11p, mul_smul_comm,
          smul_smul, smul_smul, mul_assoc ((q - q⁻¹)⁻¹ * (q - q⁻¹)⁻¹), mul_inv_cancel₀ hq,
          mul_one, mul_assoc (l12p q), l11m_mul_l11p_mul]
      rw [h1, h2, sub_neg_eq_add, neg_add_eq_sub, ← smul_sub, l12p_mul_l21m_sub_l21m_mul_l12p,
        smul_smul, mul_assoc, inv_mul_cancel₀ hqd, mul_one, l11p_mul_l22m, l22p_mul_l11m])

@[simp] theorem uqGl2ToFrt_e (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    uqGl2ToFrt q hq hqd (e q) = -((q - q⁻¹)⁻¹ • (l21m q * l11p q)) := lift_e ..
@[simp] theorem uqGl2ToFrt_f (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    uqGl2ToFrt q hq hqd (f q) = (q - q⁻¹)⁻¹ • (l11m q * l12p q) := lift_f ..
@[simp] theorem uqGl2ToFrt_k₁ (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    uqGl2ToFrt q hq hqd (k₁ q) = l11p q := lift_k₁ ..
@[simp] theorem uqGl2ToFrt_k₁Inv (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    uqGl2ToFrt q hq hqd (k₁Inv q) = l11m q := lift_k₁Inv ..
@[simp] theorem uqGl2ToFrt_k₂ (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    uqGl2ToFrt q hq hqd (k₂ q) = l22p q := lift_k₂ ..
@[simp] theorem uqGl2ToFrt_k₂Inv (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    uqGl2ToFrt q hq hqd (k₂Inv q) = l22m q := lift_k₂Inv ..

/-- The `𝕜`-algebra isomorphism `Frt 𝕜 q ≃ₐ[𝕜] UqGl2 𝕜 q` when `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
def frtEquivUqGl2 (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) : Frt 𝕜 q ≃ₐ[𝕜] UqGl2 𝕜 q :=
  AlgEquiv.ofAlgHom (frtToUqGl2 q) (uqGl2ToFrt q hq hqd)
    (by
      apply hom_ext
      · simp only [AlgHom.coe_comp, Function.comp_apply, uqGl2ToFrt_e, map_neg, map_smul, map_mul,
          frtToUqGl2_l21m, frtToUqGl2_l11p, neg_smul, neg_mul, smul_mul_assoc, mul_k₁Inv_mul_k₁,
          smul_neg, smul_smul, inv_mul_cancel₀ hqd, one_smul, neg_neg, AlgHom.coe_id, id_eq]
      · simp [smul_smul, hqd]
      · simp
      · simp)
    (by
      apply frt_hom_ext
      · simp
      · simp [smul_smul, hqd]
      · simp
      · simp only [AlgHom.coe_comp, Function.comp_apply, frtToUqGl2_l21m, neg_smul, map_neg,
          map_smul, map_mul, uqGl2ToFrt_e, uqGl2ToFrt_k₁Inv, neg_mul, smul_mul_assoc,
          mul_l11p_mul_l11m, smul_neg, smul_smul, mul_inv_cancel₀ hqd, one_smul, neg_neg,
          AlgHom.coe_id, id_eq])

@[simp] theorem frtEquivUqGl2_toAlgHom (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (frtEquivUqGl2 q hq hqd : Frt 𝕜 q →ₐ[𝕜] UqGl2 𝕜 q) = frtToUqGl2 q := rfl
@[simp] theorem frtEquivUqGl2_apply (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (x : Frt 𝕜 q) :
    frtEquivUqGl2 q hq hqd x = frtToUqGl2 q x := rfl
@[simp] theorem frtEquivUqGl2_symm_apply (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (y : UqGl2 𝕜 q) :
    (frtEquivUqGl2 q hq hqd).symm y = uqGl2ToFrt q hq hqd y := rfl

end FrtIso

/-! ### 3. Inverse $\mathcal{L}$-operators and inverse RTT relations -/

section InverseLOperators

variable {𝕜 : Type*} [Field 𝕜]

/-- Explicit matrix inverse $(\mathcal{L}^+)^{-1} \in
M_2(U_q^{\mathrm{FRT}}(\mathfrak{gl}_2))$. -/
def lPlusMatInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Frt 𝕜 q) :=
  triUpperMat (l11m q) (-(l11m q * l12p q * l22m q)) (l22m q)

/-- Explicit matrix inverse $(\mathcal{L}^-)^{-1} \in
M_2(U_q^{\mathrm{FRT}}(\mathfrak{gl}_2))$. -/
def lMinusMatInv (q : 𝕜) : Matrix (Fin 2) (Fin 2) (Frt 𝕜 q) :=
  triLowerMat (l11p q) (-(l22p q * l21m q * l11p q)) (l22p q)

@[simp] theorem lPlusMat_mul_lPlusMatInv (q : 𝕜) : lPlusMat q * lPlusMatInv q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, lPlusMat, lPlusMatInv, mul_assoc]

@[simp] theorem lPlusMatInv_mul_lPlusMat (q : 𝕜) : lPlusMatInv q * lPlusMat q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, lPlusMat, lPlusMatInv, mul_assoc]

@[simp] theorem lMinusMat_mul_lMinusMatInv (q : 𝕜) : lMinusMat q * lMinusMatInv q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, lMinusMat, lMinusMatInv, mul_assoc]

@[simp] theorem lMinusMatInv_mul_lMinusMat (q : 𝕜) : lMinusMatInv q * lMinusMat q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, lMinusMat, lMinusMatInv, mul_assoc]

/-- Image of `lPlusMatInv q` under `frtToUqGl2 q`. -/
theorem frtToUqGl2_mapMatrix_lPlusMatInv (q : 𝕜) :
    (frtToUqGl2 q).mapMatrix (lPlusMatInv q) =
      triUpperMat (k₁Inv q) (-(q - q⁻¹) • (f q * k₂Inv q)) (k₂Inv q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lPlusMatInv, mul_assoc, ← neg_smul]

/-- Image of `lMinusMatInv q` under `frtToUqGl2 q`. -/
theorem frtToUqGl2_mapMatrix_lMinusMatInv (q : 𝕜) :
    (frtToUqGl2 q).mapMatrix (lMinusMatInv q) =
      triLowerMat (k₁ q) ((q - q⁻¹) • (k₂ q * e q)) (k₂ q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lMinusMatInv, mul_assoc, ← neg_smul]

/-- Opposite-ordered inverse RTT identity $X^{-1}_1 Y^{-1}_2 R = R Y^{-1}_2 X^{-1}_1$ from
$R X_1 Y_2 = Y_2 X_1 R$. -/
theorem isRTTPair_inv_aux {A : Type*} [Ring A]
    {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A}
    {X XInv Y YInv : Matrix (Fin 2) (Fin 2) A}
    (h : IsRTTPair R X Y) (hX : X * XInv = 1) (hX' : XInv * X = 1)
    (hY : Y * YInv = 1) (hY' : YInv * Y = 1) :
    leg1 XInv * leg2 YInv * R = R * leg2 YInv * leg1 XInv := by
  have hx1 : leg1 X * leg1 XInv = 1 := by rw [← leg1_mul, hX, leg1_one]
  have hx1' : leg1 XInv * leg1 X = 1 := by rw [← leg1_mul, hX', leg1_one]
  have hy2 : leg2 Y * leg2 YInv = 1 := by rw [← leg2_mul, hY, leg2_one]
  have hy2' : leg2 YInv * leg2 Y = 1 := by rw [← leg2_mul, hY', leg2_one]
  rw [isRTTPair_iff] at h
  calc
    leg1 XInv * leg2 YInv * R
      = leg1 XInv * leg2 YInv * R * (leg1 X * (leg2 Y * leg2 YInv) * leg1 XInv) := by
        rw [hy2, Matrix.mul_one, hx1, Matrix.mul_one]
    _ = leg1 XInv * leg2 YInv * (R * leg1 X * leg2 Y) * leg2 YInv * leg1 XInv := by
        simp only [Matrix.mul_assoc]
    _ = leg1 XInv * (leg2 YInv * leg2 Y) * leg1 X * R * leg2 YInv * leg1 XInv := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = (leg1 XInv * leg1 X) * R * leg2 YInv * leg1 XInv := by rw [hy2', Matrix.mul_one]
    _ = R * leg2 YInv * leg1 XInv := by rw [hx1', Matrix.one_mul]

/-- Inverse RTT relation for swapped $R$-matrix `swapLeg R`:
$R_{21} Y^{-1}_1 X^{-1}_2 = X^{-1}_2 Y^{-1}_1 R_{21}$. -/
theorem isRTTPair_swapLeg_inv_of_isRTTPair {A : Type*} [Ring A]
    {R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A}
    {X XInv Y YInv : Matrix (Fin 2) (Fin 2) A}
    (h : IsRTTPair R X Y) (hX : X * XInv = 1) (hX' : XInv * X = 1)
    (hY : Y * YInv = 1) (hY' : YInv * Y = 1) :
    IsRTTPair (swapLeg R) YInv XInv := by
  have hinv := isRTTPair_inv_aux h hX hX' hY hY'
  have hswap := congrArg swapLeg hinv
  simp only [swapLeg_mul, swapLeg_leg1, swapLeg_leg2] at hswap
  rw [isRTTPair_iff]
  exact hswap.symm

/-- Inverse RTT relation $R_{21} (\mathcal{L}^+)^{-1}_1 (\mathcal{L}^+)^{-1}_2 =
(\mathcal{L}^+)^{-1}_2 (\mathcal{L}^+)^{-1}_1 R_{21}$. -/
theorem isRTTPair_rMatrix21_lPlusMatInv (q : 𝕜) :
    IsRTTPair ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (rMatrix21 q))
      (lPlusMatInv q) (lPlusMatInv q) := by
  have h := isRTTPair_swapLeg_inv_of_isRTTPair (isRTTPair_lPlusMat (q := q))
    (lPlusMat_mul_lPlusMatInv q) (lPlusMatInv_mul_lPlusMat q)
    (lPlusMat_mul_lPlusMatInv q) (lPlusMatInv_mul_lPlusMat q)
  rw [RingHom.mapMatrix_apply, swapLeg_map, ← RingHom.mapMatrix_apply] at h
  exact h

/-- Inverse RTT relation $R_{21} (\mathcal{L}^-)^{-1}_1 (\mathcal{L}^-)^{-1}_2 =
(\mathcal{L}^-)^{-1}_2 (\mathcal{L}^-)^{-1}_1 R_{21}$. -/
theorem isRTTPair_rMatrix21_lMinusMatInv (q : 𝕜) :
    IsRTTPair ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (rMatrix21 q))
      (lMinusMatInv q) (lMinusMatInv q) := by
  have h := isRTTPair_swapLeg_inv_of_isRTTPair (isRTTPair_lMinusMat (q := q))
    (lMinusMat_mul_lMinusMatInv q) (lMinusMatInv_mul_lMinusMat q)
    (lMinusMat_mul_lMinusMatInv q) (lMinusMatInv_mul_lMinusMat q)
  rw [RingHom.mapMatrix_apply, swapLeg_map, ← RingHom.mapMatrix_apply] at h
  exact h

/-- Inverse RTT relation $R_{21} (\mathcal{L}^-)^{-1}_1 (\mathcal{L}^+)^{-1}_2 =
(\mathcal{L}^+)^{-1}_2 (\mathcal{L}^-)^{-1}_1 R_{21}$. -/
theorem isRTTPair_rMatrix21_lMinusMatInv_lPlusMatInv (q : 𝕜) :
    IsRTTPair ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (rMatrix21 q))
      (lMinusMatInv q) (lPlusMatInv q) := by
  have h := isRTTPair_swapLeg_inv_of_isRTTPair (isRTTPair_lPlusMat_lMinusMat (q := q))
    (lPlusMat_mul_lPlusMatInv q) (lPlusMatInv_mul_lPlusMat q)
    (lMinusMat_mul_lMinusMatInv q) (lMinusMatInv_mul_lMinusMat q)
  rw [RingHom.mapMatrix_apply, swapLeg_map, ← RingHom.mapMatrix_apply] at h
  exact h

/-- Conjugating and inverting `rMatrix q` transforms `IsRTTPair R X Y` into
`IsRTTPair R₂₁⁻¹ Y X` when `q ≠ 0`. -/
theorem isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q : 𝕜} (hq : q ≠ 0) {X Y : Matrix (Fin 2) (Fin 2) A}
    (h : IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) X Y) :
    IsRTTPair ((algebraMap 𝕜 A).mapMatrix (permMatrix * rMatrixInv q * permMatrix)) Y X := by
  let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A := (algebraMap 𝕜 A).mapMatrix (rMatrix q)
  let RInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
    (algebraMap 𝕜 A).mapMatrix (rMatrixInv q)
  have hRR : R * RInv = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, rMatrix_mul_rMatrixInv q hq, map_one]
  have hRR' : RInv * R = 1 := by
    rw [← (algebraMap 𝕜 A).mapMatrix.map_mul, rMatrixInv_mul_rMatrix q hq, map_one]
  rw [isRTTPair_iff] at h
  have h1 : leg1 X * leg2 Y * RInv = RInv * leg2 Y * leg1 X := by
    calc
      leg1 X * leg2 Y * RInv
        = RInv * (R * leg1 X * leg2 Y) * RInv := by
          simp only [← Matrix.mul_assoc, hRR', Matrix.one_mul]
      _ = RInv * (leg2 Y * leg1 X * R) * RInv := by rw [h]
      _ = RInv * leg2 Y * leg1 X := by simp only [Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hswap := congrArg swapLeg h1
  simp only [swapLeg_mul, swapLeg_leg1, swapLeg_leg2] at hswap
  have hR21Inv : swapLeg RInv =
      (algebraMap 𝕜 A).mapMatrix (permMatrix * rMatrixInv q * permMatrix) := by
    dsimp only [RInv]
    rw [RingHom.mapMatrix_apply, swapLeg_map, ← swapLeg_eq_permMatrix_mul]
    rfl
  rw [isRTTPair_iff, ← hR21Inv]
  exact hswap.symm

/-- Swapped-inverse RTT relation $R_{21}^{-1} \mathcal{L}^-_1 \mathcal{L}^+_2 =
\mathcal{L}^+_2 \mathcal{L}^-_1 R_{21}^{-1}$ in `Frt 𝕜 q` when `q ≠ 0`. -/
theorem isRTTPair_rMatrix21Inv_lMinusMat_lPlusMat {q : 𝕜} (hq : q ≠ 0) :
    IsRTTPair ((algebraMap 𝕜 (Frt 𝕜 q)).mapMatrix (permMatrix * rMatrixInv q * permMatrix))
      (lMinusMat q) (lPlusMat q) :=
  isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix hq isRTTPair_lPlusMat_lMinusMat

/-- Swapped-inverse RTT relation $R_{21}^{-1} \Psi(\mathcal{L}^-)_1 \Psi(\mathcal{L}^+)_2 =
\Psi(\mathcal{L}^+)_2 \Psi(\mathcal{L}^-)_1 R_{21}^{-1}$ in `UqGl2 𝕜 q` when `q ≠ 0`. -/
theorem isRTTPair_rMatrix21Inv_frtPsiLMinus_frtPsiLPlus {q : 𝕜} (hq : q ≠ 0) :
    IsRTTPair ((algebraMap 𝕜 (UqGl2 𝕜 q)).mapMatrix (permMatrix * rMatrixInv q * permMatrix))
      (frtPsiLMinus q) (frtPsiLPlus q) :=
  isRTTPair_rMatrix21Inv_of_isRTTPair_rMatrix hq (isRTTPair_frtPsiLPlus_frtPsiLMinus q)

end InverseLOperators

/-! ### 4. Hopf algebra structure on `Frt 𝕜 q` and Hopf isomorphism -/

section FrtHopf

variable {𝕜 : Type*} [Field 𝕜] (q : 𝕜)

private lemma matMulTensor12_lPlusMat_eq :
    (matMulTensor12 (lPlusMat q) (lPlusMat q) : Matrix (Fin 2) (Fin 2) (Frt 𝕜 q ⊗[𝕜] Frt 𝕜 q)) =
      triUpperMat (l11p q ⊗ₜ[𝕜] l11p q)
        (l11p q ⊗ₜ[𝕜] l12p q + l12p q ⊗ₜ[𝕜] l22p q) (l22p q ⊗ₜ[𝕜] l22p q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, lPlusMat_def]

private lemma matMulTensor12_lMinusMat_eq :
    (matMulTensor12 (lMinusMat q) (lMinusMat q) : Matrix (Fin 2) (Fin 2) (Frt 𝕜 q ⊗[𝕜] Frt 𝕜 q)) =
      triLowerMat (l11m q ⊗ₜ[𝕜] l11m q)
        (l21m q ⊗ₜ[𝕜] l11m q + l22m q ⊗ₜ[𝕜] l21m q) (l22m q ⊗ₜ[𝕜] l22m q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, lMinusMat_def]

/-- The comultiplication `𝕜`-algebra homomorphism $\Delta_{\mathrm{FRT}}$ on `Frt 𝕜 q`, sending
$\mathcal{L}^\pm \mapsto \mathcal{L}^\pm_{[1]} \mathcal{L}^\pm_{[2]}$. -/
noncomputable def frtComul : Frt 𝕜 q →ₐ[𝕜] Frt 𝕜 q ⊗[𝕜] Frt 𝕜 q :=
  frtLift q
    (l11p q ⊗ₜ[𝕜] l11p q) (l11p q ⊗ₜ[𝕜] l12p q + l12p q ⊗ₜ[𝕜] l22p q) (l22p q ⊗ₜ[𝕜] l22p q)
    (l11m q ⊗ₜ[𝕜] l11m q) (l21m q ⊗ₜ[𝕜] l11m q + l22m q ⊗ₜ[𝕜] l21m q) (l22m q ⊗ₜ[𝕜] l22m q)
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by rw [← matMulTensor12_lPlusMat_eq]; exact isRTTPair_lPlusMat.tensor_mul isRTTPair_lPlusMat)
    (by
      rw [← matMulTensor12_lMinusMat_eq]
      exact isRTTPair_lMinusMat.tensor_mul isRTTPair_lMinusMat)
    (by
      rw [← matMulTensor12_lPlusMat_eq, ← matMulTensor12_lMinusMat_eq]
      exact isRTTPair_lPlusMat_lMinusMat.tensor_mul isRTTPair_lPlusMat_lMinusMat)

private theorem frtComul_l11pAux : frtComul q (l11p q) = l11p q ⊗ₜ[𝕜] l11p q := frtLift_l11p ..
private theorem frtComul_l12pAux :
    frtComul q (l12p q) = l11p q ⊗ₜ[𝕜] l12p q + l12p q ⊗ₜ[𝕜] l22p q := frtLift_l12p ..
private theorem frtComul_l22pAux : frtComul q (l22p q) = l22p q ⊗ₜ[𝕜] l22p q := frtLift_l22p ..
private theorem frtComul_l11mAux : frtComul q (l11m q) = l11m q ⊗ₜ[𝕜] l11m q := frtLift_l11m ..
private theorem frtComul_l21mAux :
    frtComul q (l21m q) = l21m q ⊗ₜ[𝕜] l11m q + l22m q ⊗ₜ[𝕜] l21m q := frtLift_l21m ..
private theorem frtComul_l22mAux : frtComul q (l22m q) = l22m q ⊗ₜ[𝕜] l22m q := frtLift_l22m ..

/-- The counit `𝕜`-algebra homomorphism $\varepsilon_{\mathrm{FRT}}$ on `Frt 𝕜 q`, sending
$\mathcal{L}^\pm \mapsto I_2$. -/
def frtCounit : Frt 𝕜 q →ₐ[𝕜] 𝕜 :=
  frtLift q 1 0 1 1 0 1 (by simp) (by simp) (by simp) (by simp)
    (by
      have h1 : triUpperMat (1 : 𝕜) 0 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [h1, isRTTPair_iff]; simp)
    (by
      have h1 : triLowerMat (1 : 𝕜) 0 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [h1, isRTTPair_iff]; simp)
    (by
      have h1 : triUpperMat (1 : 𝕜) 0 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      have h2 : triLowerMat (1 : 𝕜) 0 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [h1, h2, isRTTPair_iff]; simp)

private theorem frtCounit_l11pAux : frtCounit q (l11p q) = 1 := frtLift_l11p ..
private theorem frtCounit_l12pAux : frtCounit q (l12p q) = 0 := frtLift_l12p ..
private theorem frtCounit_l22pAux : frtCounit q (l22p q) = 1 := frtLift_l22p ..
private theorem frtCounit_l11mAux : frtCounit q (l11m q) = 1 := frtLift_l11m ..
private theorem frtCounit_l21mAux : frtCounit q (l21m q) = 0 := frtLift_l21m ..
private theorem frtCounit_l22mAux : frtCounit q (l22m q) = 1 := frtLift_l22m ..

/-- Bialgebra structure on `Frt 𝕜 q` induced by `frtComul` and `frtCounit`. -/
noncomputable instance instBialgebraFrt : Bialgebra 𝕜 (Frt 𝕜 q) :=
  Bialgebra.ofAlgHom (frtComul q) (frtCounit q)
    (by
      apply frt_hom_ext <;>
        simp [frtComul_l11pAux, frtComul_l12pAux, frtComul_l22pAux, frtComul_l11mAux,
          frtComul_l21mAux, frtComul_l22mAux, TensorProduct.tmul_add, TensorProduct.add_tmul,
          add_assoc])
    (by
      apply frt_hom_ext <;>
        simp [frtComul_l11pAux, frtComul_l12pAux, frtComul_l22pAux, frtComul_l21mAux,
          frtCounit_l11pAux, frtCounit_l12pAux, frtCounit_l22pAux, frtCounit_l21mAux,
          frtCounit_l22mAux])
    (by
      apply frt_hom_ext <;>
        simp [frtComul_l11pAux, frtComul_l12pAux, frtComul_l22pAux, frtComul_l21mAux,
          frtCounit_l11pAux, frtCounit_l12pAux, frtCounit_l22pAux, frtCounit_l11mAux,
          frtCounit_l21mAux])

private lemma isRTTPair_op_of_inv {A : Type*} [Ring A] [Algebra 𝕜 A]
    {X XInv Y YInv : Matrix (Fin 2) (Fin 2) A}
    (h : IsRTTPair ((algebraMap 𝕜 A).mapMatrix (rMatrix q)) X Y)
    (hX : X * XInv = 1) (hX' : XInv * X = 1) (hY : Y * YInv = 1) (hY' : YInv * Y = 1) :
    IsRTTPair ((algebraMap 𝕜 Aᵐᵒᵖ).mapMatrix (rMatrix q))
      (XInv.map MulOpposite.op) (YInv.map MulOpposite.op) := by
  have hinv := isRTTPair_inv_aux h hX hX' hY hY'
  rw [isRTTPair_iff]
  ext p r
  rw [scalarMat_mul_leg1_mul_leg2_apply, leg2_mul_leg1_mul_scalarMat_apply]
  apply MulOpposite.unop_injective
  simp only [Fin.sum_univ_two, MulOpposite.unop_add, MulOpposite.unop_smul,
    MulOpposite.unop_mul, Matrix.map_apply, MulOpposite.unop_op]
  have e := congrFun (congrFun hinv p) r
  have hL : (leg1 XInv * leg2 YInv * (algebraMap 𝕜 A).mapMatrix (rMatrix q)) p r =
      ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q (a, b) r • (XInv p.1 a * YInv p.2 b) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [leg1_mul_leg2_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← Algebra.commutes,
      ← Algebra.smul_def]
  have hR : ((algebraMap 𝕜 A).mapMatrix (rMatrix q) * leg2 YInv * leg1 XInv) p r =
      ∑ a : Fin 2, ∑ b : Fin 2, rMatrix q p (a, b) • (YInv b r.2 * XInv a r.1) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, leg2_mul_leg1_apply, ← Algebra.smul_def]
  rw [hL, hR] at e
  simpa only [Fin.sum_univ_two] using e.symm

/-- Opposite-valued antipode `𝕜`-algebra homomorphism $S_{\mathrm{FRT}}$ on `Frt 𝕜 q`, sending
$\mathcal{L}^\pm \mapsto (\mathcal{L}^\pm)^{-1}$. -/
def frtAntipodeOp : Frt 𝕜 q →ₐ[𝕜] (Frt 𝕜 q)ᵐᵒᵖ :=
  frtLift q
    (MulOpposite.op (l11m q)) (MulOpposite.op (-(l11m q * l12p q * l22m q)))
    (MulOpposite.op (l22m q))
    (MulOpposite.op (l11p q)) (MulOpposite.op (-(l22p q * l21m q * l11p q)))
    (MulOpposite.op (l22p q))
    (by apply MulOpposite.unop_injective; simp)
    (by apply MulOpposite.unop_injective; simp)
    (by apply MulOpposite.unop_injective; simp)
    (by apply MulOpposite.unop_injective; simp)
    (by
      have hp : (lPlusMatInv q).map MulOpposite.op =
          triUpperMat (MulOpposite.op (l11m q)) (MulOpposite.op (-(l11m q * l12p q * l22m q)))
            (MulOpposite.op (l22m q)) := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [← hp]
      exact isRTTPair_op_of_inv q isRTTPair_lPlusMat
        (lPlusMat_mul_lPlusMatInv q) (lPlusMatInv_mul_lPlusMat q)
        (lPlusMat_mul_lPlusMatInv q) (lPlusMatInv_mul_lPlusMat q))
    (by
      have hm : (lMinusMatInv q).map MulOpposite.op =
          triLowerMat (MulOpposite.op (l11p q)) (MulOpposite.op (-(l22p q * l21m q * l11p q)))
            (MulOpposite.op (l22p q)) := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [← hm]
      exact isRTTPair_op_of_inv q isRTTPair_lMinusMat
        (lMinusMat_mul_lMinusMatInv q) (lMinusMatInv_mul_lMinusMat q)
        (lMinusMat_mul_lMinusMatInv q) (lMinusMatInv_mul_lMinusMat q))
    (by
      have hp : (lPlusMatInv q).map MulOpposite.op =
          triUpperMat (MulOpposite.op (l11m q)) (MulOpposite.op (-(l11m q * l12p q * l22m q)))
            (MulOpposite.op (l22m q)) := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hm : (lMinusMatInv q).map MulOpposite.op =
          triLowerMat (MulOpposite.op (l11p q)) (MulOpposite.op (-(l22p q * l21m q * l11p q)))
            (MulOpposite.op (l22p q)) := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [← hp, ← hm]
      exact isRTTPair_op_of_inv q isRTTPair_lPlusMat_lMinusMat
        (lPlusMat_mul_lPlusMatInv q) (lPlusMatInv_mul_lPlusMat q)
        (lMinusMat_mul_lMinusMatInv q) (lMinusMatInv_mul_lMinusMat q))

private theorem frtAntipodeOp_l11pAux :
    frtAntipodeOp q (l11p q) = MulOpposite.op (l11m q) := frtLift_l11p ..
private theorem frtAntipodeOp_l12pAux :
    frtAntipodeOp q (l12p q) = MulOpposite.op (-(l11m q * l12p q * l22m q)) := frtLift_l12p ..
private theorem frtAntipodeOp_l22pAux :
    frtAntipodeOp q (l22p q) = MulOpposite.op (l22m q) := frtLift_l22p ..
private theorem frtAntipodeOp_l11mAux :
    frtAntipodeOp q (l11m q) = MulOpposite.op (l11p q) := frtLift_l11m ..
private theorem frtAntipodeOp_l21mAux :
    frtAntipodeOp q (l21m q) = MulOpposite.op (-(l22p q * l21m q * l11p q)) := frtLift_l21m ..
private theorem frtAntipodeOp_l22mAux :
    frtAntipodeOp q (l22m q) = MulOpposite.op (l22p q) := frtLift_l22m ..

/-- Hopf algebra structure on `Frt 𝕜 q`, valid unconditionally for every `q : 𝕜`. -/
noncomputable instance instHopfAlgebraFrt : HopfAlgebra 𝕜 (Frt 𝕜 q) :=
  HopfAlgebra.ofAntipodeOfAdjoin (frtAntipodeOp q) (adjoin_range_frtGenerator q)
    (by
      rintro _ ⟨g, rfl⟩
      cases g <;>
        simp [Coalgebra.comul, Coalgebra.counit, frtComul_l11pAux, frtComul_l12pAux,
          frtComul_l22pAux, frtComul_l11mAux, frtComul_l21mAux, frtComul_l22mAux,
          frtCounit_l11pAux, frtCounit_l12pAux, frtCounit_l22pAux, frtCounit_l11mAux,
          frtCounit_l21mAux, frtCounit_l22mAux, frtAntipodeOp_l11pAux, frtAntipodeOp_l12pAux,
          frtAntipodeOp_l22pAux, frtAntipodeOp_l11mAux, frtAntipodeOp_l21mAux,
          frtAntipodeOp_l22mAux, mul_assoc])
    (by
      rintro _ ⟨g, rfl⟩
      cases g <;>
        simp [Coalgebra.comul, Coalgebra.counit, frtComul_l11pAux, frtComul_l12pAux,
          frtComul_l22pAux, frtComul_l11mAux, frtComul_l21mAux, frtComul_l22mAux,
          frtCounit_l11pAux, frtCounit_l12pAux, frtCounit_l22pAux, frtCounit_l11mAux,
          frtCounit_l21mAux, frtCounit_l22mAux, frtAntipodeOp_l11pAux, frtAntipodeOp_l12pAux,
          frtAntipodeOp_l22pAux, frtAntipodeOp_l11mAux, frtAntipodeOp_l21mAux,
          frtAntipodeOp_l22mAux, mul_assoc])

@[simp] theorem comul_l11p : Coalgebra.comul (R := 𝕜) (l11p q) = l11p q ⊗ₜ[𝕜] l11p q :=
  frtComul_l11pAux q
@[simp] theorem comul_l12p :
    Coalgebra.comul (R := 𝕜) (l12p q) = l11p q ⊗ₜ[𝕜] l12p q + l12p q ⊗ₜ[𝕜] l22p q :=
  frtComul_l12pAux q
@[simp] theorem comul_l22p : Coalgebra.comul (R := 𝕜) (l22p q) = l22p q ⊗ₜ[𝕜] l22p q :=
  frtComul_l22pAux q
@[simp] theorem comul_l11m : Coalgebra.comul (R := 𝕜) (l11m q) = l11m q ⊗ₜ[𝕜] l11m q :=
  frtComul_l11mAux q
@[simp] theorem comul_l21m :
    Coalgebra.comul (R := 𝕜) (l21m q) = l21m q ⊗ₜ[𝕜] l11m q + l22m q ⊗ₜ[𝕜] l21m q :=
  frtComul_l21mAux q
@[simp] theorem comul_l22m : Coalgebra.comul (R := 𝕜) (l22m q) = l22m q ⊗ₜ[𝕜] l22m q :=
  frtComul_l22mAux q

@[simp] theorem counit_l11p : Coalgebra.counit (R := 𝕜) (l11p q) = 1 := frtCounit_l11pAux q
@[simp] theorem counit_l12p : Coalgebra.counit (R := 𝕜) (l12p q) = 0 := frtCounit_l12pAux q
@[simp] theorem counit_l22p : Coalgebra.counit (R := 𝕜) (l22p q) = 1 := frtCounit_l22pAux q
@[simp] theorem counit_l11m : Coalgebra.counit (R := 𝕜) (l11m q) = 1 := frtCounit_l11mAux q
@[simp] theorem counit_l21m : Coalgebra.counit (R := 𝕜) (l21m q) = 0 := frtCounit_l21mAux q
@[simp] theorem counit_l22m : Coalgebra.counit (R := 𝕜) (l22m q) = 1 := frtCounit_l22mAux q

@[simp] theorem antipode_l11p : HopfAlgebra.antipode 𝕜 (l11p q) = l11m q := by
  simp [HopfAlgebra.antipode, frtAntipodeOp_l11pAux]
@[simp] theorem antipode_l12p :
    HopfAlgebra.antipode 𝕜 (l12p q) = -(l11m q * l12p q * l22m q) := by
  simp [HopfAlgebra.antipode, frtAntipodeOp_l12pAux]
@[simp] theorem antipode_l22p : HopfAlgebra.antipode 𝕜 (l22p q) = l22m q := by
  simp [HopfAlgebra.antipode, frtAntipodeOp_l22pAux]
@[simp] theorem antipode_l11m : HopfAlgebra.antipode 𝕜 (l11m q) = l11p q := by
  simp [HopfAlgebra.antipode, frtAntipodeOp_l11mAux]
@[simp] theorem antipode_l21m :
    HopfAlgebra.antipode 𝕜 (l21m q) = -(l22p q * l21m q * l11p q) := by
  simp [HopfAlgebra.antipode, frtAntipodeOp_l21mAux]
@[simp] theorem antipode_l22m : HopfAlgebra.antipode 𝕜 (l22m q) = l22p q := by
  simp [HopfAlgebra.antipode, frtAntipodeOp_l22mAux]

@[simp] theorem frtComul_apply (x : Frt 𝕜 q) : frtComul q x = Coalgebra.comul x := rfl
@[simp] theorem frtCounit_apply (x : Frt 𝕜 q) : frtCounit q x = Coalgebra.counit x := rfl
@[simp] theorem frtAntipodeOp_apply (x : Frt 𝕜 q) :
    frtAntipodeOp q x = MulOpposite.op (HopfAlgebra.antipode 𝕜 x) := rfl

/-- Matrix coproduct identity $\Delta_{\mathrm{FRT}}(\mathcal{L}^+) =
\mathcal{L}^+_{[1]} \mathcal{L}^+_{[2]}$. -/
theorem comul_mapMatrix_lPlusMat :
    (Bialgebra.comulAlgHom 𝕜 (Frt 𝕜 q)).mapMatrix (lPlusMat q) =
      matMulTensor12 (lPlusMat q) (lPlusMat q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, lPlusMat_def]

/-- Matrix coproduct identity $\Delta_{\mathrm{FRT}}(\mathcal{L}^-) =
\mathcal{L}^-_{[1]} \mathcal{L}^-_{[2]}$. -/
theorem comul_mapMatrix_lMinusMat :
    (Bialgebra.comulAlgHom 𝕜 (Frt 𝕜 q)).mapMatrix (lMinusMat q) =
      matMulTensor12 (lMinusMat q) (lMinusMat q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, lMinusMat_def]

/-- Matrix counit identity $\varepsilon_{\mathrm{FRT}}(\mathcal{L}^+) = I_2$. -/
theorem counit_mapMatrix_lPlusMat :
    (Bialgebra.counitAlgHom 𝕜 (Frt 𝕜 q)).mapMatrix (lPlusMat q) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix counit identity $\varepsilon_{\mathrm{FRT}}(\mathcal{L}^-) = I_2$. -/
theorem counit_mapMatrix_lMinusMat :
    (Bialgebra.counitAlgHom 𝕜 (Frt 𝕜 q)).mapMatrix (lMinusMat q) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix antipode identity $S_{\mathrm{FRT}}(\mathcal{L}^+) = (\mathcal{L}^+)^{-1}$. -/
theorem antipode_mapMatrix_lPlusMat :
    (HopfAlgebra.antipode 𝕜).mapMatrix (lPlusMat q) = lPlusMatInv q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lPlusMatInv]

/-- Matrix antipode identity $S_{\mathrm{FRT}}(\mathcal{L}^-) = (\mathcal{L}^-)^{-1}$. -/
theorem antipode_mapMatrix_lMinusMat :
    (HopfAlgebra.antipode 𝕜).mapMatrix (lMinusMat q) = lMinusMatInv q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lMinusMatInv]

/-- The canonical morphism `frtToUqGl2 q`, bundled as a bialgebra (hence Hopf algebra)
homomorphism for every `q : 𝕜`. -/
noncomputable def frtToUqGl2BialgHom : Frt 𝕜 q →ₐc[𝕜] UqGl2 𝕜 q :=
  BialgHom.ofAlgHom (frtToUqGl2 q)
    (by apply frt_hom_ext <;> simp)
    (by
      apply frt_hom_ext
      · simp
      · simp only [AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply, comul_l12p,
          map_add, Algebra.TensorProduct.map_tmul, frtToUqGl2_l11p, frtToUqGl2_l12p,
          frtToUqGl2_l22p, map_smul, Bialgebra.comul_mul, comul_k₁, comul_f, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_add]
        rw [k₁_mul_k₁Inv_mul, add_comm]
      · simp
      · simp only [AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply, comul_l21m,
          map_add, Algebra.TensorProduct.map_tmul, frtToUqGl2_l21m, frtToUqGl2_l11m,
          frtToUqGl2_l22m, neg_smul, map_neg, map_smul, Bialgebra.comul_mul, comul_e,
          comul_k₁Inv, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          TensorProduct.neg_tmul, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_add, neg_add_rev]
        rw [mul_assoc (k₁ q), ← k₁Inv_mul_k₂Inv, ← mul_assoc (k₁ q), k₁_mul_k₁Inv, one_mul]
        abel)

@[simp] theorem frtToUqGl2BialgHom_apply (x : Frt 𝕜 q) :
    frtToUqGl2BialgHom q x = frtToUqGl2 q x := rfl
@[simp] theorem frtToUqGl2BialgHom_toAlgHom :
    (frtToUqGl2BialgHom q : Frt 𝕜 q →ₐ[𝕜] UqGl2 𝕜 q) = frtToUqGl2 q := rfl

/-- `frtToUqGl2 q` intertwines antipodes for every `q : 𝕜`. -/
theorem frtToUqGl2_antipode (x : Frt 𝕜 q) :
    frtToUqGl2 q (HopfAlgebra.antipode 𝕜 x) = HopfAlgebra.antipode 𝕜 (frtToUqGl2 q x) := by
  induction x using frt_induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one, map_one]
  | generator g =>
    cases g <;>
      simp [HopfAlgebra.antipode_mul_antidistrib, ← k₁Inv_mul_k₂Inv, mul_assoc, ← neg_smul]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [HopfAlgebra.antipode_mul_antidistrib, map_mul, ha, hb]

/-- The Hopf (bialgebra) isomorphism `Frt 𝕜 q ≃ₐc[𝕜] UqGl2 𝕜 q` when `q ≠ 0` and
`q - q⁻¹ ≠ 0`. -/
noncomputable def frtBialgEquivUqGl2 {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Frt 𝕜 q ≃ₐc[𝕜] UqGl2 𝕜 q :=
  BialgEquiv.ofBijective (frtToUqGl2BialgHom q) (frtEquivUqGl2 q hq hqd).bijective

@[simp] theorem frtBialgEquivUqGl2_apply {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (x : Frt 𝕜 q) :
    frtBialgEquivUqGl2 hq hqd x = frtToUqGl2 q x := rfl

@[simp] theorem frtBialgEquivUqGl2_symm_apply {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (y : UqGl2 𝕜 q) :
    (frtBialgEquivUqGl2 hq hqd).symm y = uqGl2ToFrt q hq hqd y := by
  apply (frtEquivUqGl2 q hq hqd).injective
  have hL : frtEquivUqGl2 q hq hqd ((frtBialgEquivUqGl2 hq hqd).symm y) = y :=
    (frtBialgEquivUqGl2 hq hqd).apply_symm_apply y
  have hR : frtEquivUqGl2 q hq hqd (uqGl2ToFrt q hq hqd y) = y :=
    (frtEquivUqGl2 q hq hqd).apply_symm_apply y
  exact hL.trans hR.symm

/-- `Frt 𝕜 q` is nontrivial for every field `𝕜` and every parameter `q : 𝕜`. -/
instance instNontrivialFrt : Nontrivial (Frt 𝕜 q) :=
  (frtCounit q).toRingHom.domain_nontrivial

end FrtHopf

end UqGl2

end QuantumGroup
