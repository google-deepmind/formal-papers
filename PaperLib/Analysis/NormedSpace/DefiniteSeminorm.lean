/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.SubmultiplicativeRay
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Real Vector Spaces Equipped with Definite Seminorms

Defines `NormedSpace.IsDefiniteSeminorm` for point-separating seminorms (via `Seminorm.IsDefinite`)
and the type synonym `NormedSpace.WithNorm E ν` equipping a real vector space `E` with a prescribed
seminorm `ν`. When `[IsDefiniteSeminorm ν]` holds, `WithNorm E ν` carries canonical
`NormedAddCommGroup`, `NormedSpace ℝ`, `FiniteDimensional ℝ`, `MeasurableSpace`, `BorelSpace`,
`MeasureSpace`, and `Measure.IsAddHaarMeasure` instances together with the continuous linear
equivalence `WithNorm.equivCLE : WithNorm E ν ≃L[ℝ] E`.

## Main declarations

* `NormedSpace.IsDefiniteSeminorm`: typeclass wrapping `Seminorm.IsDefinite ν` (`ν x = 0 → x = 0`).
* `NormedSpace.WithNorm`: type synonym equipping `E` with the norm induced by `ν : Seminorm ℝ E`.
* `NormedSpace.WithNorm.linearEquiv`, `NormedSpace.WithNorm.norm_eq`,
  `NormedSpace.WithNorm.dist_eq`, `NormedSpace.WithNorm.equivCLE`.
* `NormedSpace.weightedSumFinTwoSeminorm`,
  `NormedSpace.weightedSumFinTwoSeminorm_apply`,
  `NormedSpace.instIsDefiniteSeminormWeightedSumFinTwo`,
  `NormedSpace.weightedSumFinTwoSeminorm_diag_one`: explicit definite seminorm
  `ν(v) = |v 0 - v 1| + (1 / 10) * |v 0 + v 1|` on `Fin 2 → ℝ` with `ν ![1, 1] = 1 / 5`.

## References

* Emiliano Dall'Anese, *Local Safety Filters for Networked Systems via Two-Time-Scale Design*,
  arXiv:2603.03632 (2026) (source licensed under CC BY 4.0).
-/

open MeasureTheory

public section

namespace NormedSpace

/-- Typeclass asserting that a seminorm `ν` separates points (`Seminorm.IsDefinite ν`). -/
class IsDefiniteSeminorm {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [SMul 𝕜 E]
    (ν : Seminorm 𝕜 E) : Prop where
  /-- Point separation: `ν.IsDefinite` (`ν x = 0 → x = 0`). -/
  eq_zero_of_map_zero : ν.IsDefinite

/-- Type synonym equipping a real vector space `E` with a prescribed seminorm `ν : Seminorm ℝ E`.
When `[IsDefiniteSeminorm ν]` holds, `WithNorm E ν` carries canonical `NormedAddCommGroup`,
`NormedSpace ℝ`, `FiniteDimensional ℝ`, `MeasurableSpace`, `BorelSpace`, `MeasureSpace`, and
`Measure.IsAddHaarMeasure` instances. -/
@[ext]
structure WithNorm (E : Type*) [AddCommGroup E] [Module ℝ E] (ν : Seminorm ℝ E) where
  /-- Underlying vector in `E`. -/
  val : E

namespace WithNorm

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ν : Seminorm ℝ E}

instance : Zero (WithNorm E ν) := ⟨⟨0⟩⟩

instance : Add (WithNorm E ν) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (WithNorm E ν) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (WithNorm E ν) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : SMul ℝ (WithNorm E ν) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

@[simp] theorem val_zero : (0 : WithNorm E ν).val = 0 := rfl

@[simp] theorem val_add (x y : WithNorm E ν) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : WithNorm E ν) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : WithNorm E ν) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_smul (c : ℝ) (x : WithNorm E ν) : (c • x).val = c • x.val := rfl

instance : AddCommGroup (WithNorm E ν) where
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul := nsmulRec
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  zsmul := zsmulRec

instance : Module ℝ (WithNorm E ν) where
  one_smul x := by ext; exact one_smul _ _
  mul_smul a b x := by ext; exact mul_smul _ _ _
  smul_zero a := by ext; exact smul_zero _
  smul_add a x y := by ext; exact smul_add _ _ _
  add_smul a b x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

end Algebraic

/-- Linear equivalence between `WithNorm E ν` and `E`. -/
@[expose] def linearEquiv (E : Type*) [AddCommGroup E] [Module ℝ E] (ν : Seminorm ℝ E) :
    WithNorm E ν ≃ₗ[ℝ] E where
  toFun := WithNorm.val
  invFun := WithNorm.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Normed

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ν : Seminorm ℝ E}

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (WithNorm E ν) :=
  (linearEquiv E ν).symm.finiteDimensional

instance : Norm (WithNorm E ν) := ⟨fun x ↦ ν x.val⟩

instance : PseudoMetricSpace (WithNorm E ν) where
  dist x y := ν (x.val - y.val)
  dist_self x := by simp
  dist_comm x y := by rw [← neg_sub, map_neg_eq_map]
  dist_triangle x y z := by
    have hsub : x.val - z.val = (x.val - y.val) + (y.val - z.val) := by abel
    rw [hsub]
    exact map_add_le_add ν _ _

instance : SeminormedAddCommGroup (WithNorm E ν) where
  dist_eq x y := by
    change ν (x.val - y.val) = ν (-x.val + y.val)
    rw [← neg_sub, map_neg_eq_map, sub_eq_neg_add]

instance [IsDefiniteSeminorm ν] : NormedAddCommGroup (WithNorm E ν) :=
  NormedAddCommGroup.ofSeparation fun x hx ↦ by
    ext
    exact IsDefiniteSeminorm.eq_zero_of_map_zero _ hx

instance : NormedSpace ℝ (WithNorm E ν) where
  norm_smul_le c x := by
    change ν (c • x.val) ≤ ‖c‖ * ν x.val
    rw [map_smul_eq_mul, Real.norm_eq_abs]

/-- Norm evaluation lemma for `NormedSpace.WithNorm`. -/
@[simp, grind =]
theorem norm_eq (x : WithNorm E ν) : ‖x‖ = ν x.val := rfl

/-- Distance evaluation lemma for `NormedSpace.WithNorm`. -/
@[simp, grind =]
theorem dist_eq (x y : WithNorm E ν) : dist x y = ν (x.val - y.val) := rfl

noncomputable instance : MeasurableSpace (WithNorm E ν) :=
  borel (WithNorm E ν)

instance : BorelSpace (WithNorm E ν) := ⟨rfl⟩

noncomputable instance [IsDefiniteSeminorm ν] [FiniteDimensional ℝ E] :
    MeasureSpace (WithNorm E ν) :=
  ⟨(Module.finBasis ℝ (WithNorm E ν)).addHaar⟩

instance [IsDefiniteSeminorm ν] [FiniteDimensional ℝ E] :
    Measure.IsAddHaarMeasure (volume : Measure (WithNorm E ν)) :=
  isAddHaarMeasure_basis_addHaar _

end Normed

/-- Continuous linear equivalence between `WithNorm E ν` and `E` when both carry finite-dimensional
normed structures. -/
@[expose] noncomputable def equivCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ν : Seminorm ℝ E) [IsDefiniteSeminorm ν] :
    WithNorm E ν ≃L[ℝ] E where
  toLinearEquiv := linearEquiv E ν
  continuous_toFun := (linearEquiv E ν).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (linearEquiv E ν).symm.toLinearMap.continuous_of_finiteDimensional

@[simp] theorem equivCLE_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ν : Seminorm ℝ E) [IsDefiniteSeminorm ν] (x : WithNorm E ν) :
    equivCLE E ν x = x.val := rfl

@[simp] theorem equivCLE_symm_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ν : Seminorm ℝ E) [IsDefiniteSeminorm ν] (x : E) :
    (equivCLE E ν).symm x = ⟨x⟩ := rfl

end WithNorm

/-- Explicit non-diagonal seminorm `ν(v) = |v 0 - v 1| + (1 / 10) * |v 0 + v 1|` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def weightedSumFinTwoSeminorm : Seminorm ℝ (Fin 2 → ℝ) where
  toFun v := |v 0 - v 1| + (1 / 10 : ℝ) * |v 0 + v 1|
  map_zero' := by simp
  add_le' u v := by
    have h1 : |(u + v) 0 - (u + v) 1| ≤ |u 0 - u 1| + |v 0 - v 1| := by
      simpa [sub_add_sub_comm] using abs_add_le (u 0 - u 1) (v 0 - v 1)
    have h2 : |(u + v) 0 + (u + v) 1| ≤ |u 0 + u 1| + |v 0 + v 1| := by
      simpa [add_add_add_comm] using abs_add_le (u 0 + u 1) (v 0 + v 1)
    linarith
  neg' v := by
    have h1 : |-v 0 - -v 1| = |v 0 - v 1| := by
      rw [show -v 0 - -v 1 = -(v 0 - v 1) by ring, abs_neg]
    have h2 : |-v 0 + -v 1| = |v 0 + v 1| := by
      rw [show -v 0 + -v 1 = -(v 0 + v 1) by ring, abs_neg]
    simp only [Pi.neg_apply, h1, h2]
  smul' c v := by
    have h1 : |c • v 0 - c • v 1| = |c| * |v 0 - v 1| := by
      rw [smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
    have h2 : |c • v 0 + c • v 1| = |c| * |v 0 + v 1| := by
      rw [smul_eq_mul, smul_eq_mul, ← mul_add, abs_mul]
    simp only [Pi.smul_apply, h1, h2, Real.norm_eq_abs]
    ring

/-- Definitional expansion of `weightedSumFinTwoSeminorm`. -/
theorem weightedSumFinTwoSeminorm_def (v : Fin 2 → ℝ) :
    weightedSumFinTwoSeminorm v = |v 0 - v 1| + (1 / 10 : ℝ) * |v 0 + v 1| := rfl

/-- Evaluation formula for `weightedSumFinTwoSeminorm`. -/
@[simp, grind =]
theorem weightedSumFinTwoSeminorm_apply (v : Fin 2 → ℝ) :
    weightedSumFinTwoSeminorm v = |v 0 - v 1| + (1 / 10 : ℝ) * |v 0 + v 1| := rfl

instance instIsDefiniteSeminormWeightedSumFinTwo :
    IsDefiniteSeminorm weightedSumFinTwoSeminorm where
  eq_zero_of_map_zero v hv := by
    rw [weightedSumFinTwoSeminorm_apply] at hv
    have hsub : |v 0 - v 1| = 0 := by
      linarith [abs_nonneg (v 0 - v 1), abs_nonneg (v 0 + v 1)]
    have hadd : |v 0 + v 1| = 0 := by
      linarith [abs_nonneg (v 0 - v 1), abs_nonneg (v 0 + v 1)]
    have hv01 : v 0 - v 1 = 0 := abs_eq_zero.mp hsub
    have hv02 : v 0 + v 1 = 0 := abs_eq_zero.mp hadd
    ext i
    fin_cases i <;> simp <;> linarith

/-- Evaluation `weightedSumFinTwoSeminorm ![1, 1] = 1 / 5`. -/
theorem weightedSumFinTwoSeminorm_diag_one :
    weightedSumFinTwoSeminorm ![1, 1] = 1 / 5 := by
  rw [weightedSumFinTwoSeminorm_apply]
  norm_num

end NormedSpace
