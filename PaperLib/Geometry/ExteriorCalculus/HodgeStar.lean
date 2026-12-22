/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Hodge Star, $L^2$-Projectors, and Riesz Wedge Duality

Euclidean exterior calculus pairings on an oriented finite-dimensional real inner product space
`V`, built on `Orientation.formHodgeStar` and `TauCeti.alternatingFormInner`.

## Main declarations

* `ExteriorCalculus.DiffForm`, `invFormHodgeStar`, `topFormCoeff`, `topFormCoeffL`,
  `topFormCoeffCLM`.
* `ExteriorCalculus.DiffForm.wedge`, `hodgeStar`, `invHodgeStar`, `hodgeStarL`, `invHodgeStarL`.
* `ExteriorCalculus.formIntegral`, `formL2Inner`, `IsL2Admissible`, `formL2Gram`, `formL2Riesz`,
  `formL2Proj`, `formIntegral_invHodgeStar_formL2Proj_wedge`, `rieszWedgeSolve`, `stdOrientation`.

## References

* Francesco Bonaldi, Daniele A. Di Pietro, Jerome Droniou, Kaibo Hu, *An exterior calculus
  framework for polytopal methods*, arXiv:2303.11093 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module MeasureTheory TauCeti
open scoped RealInnerProductSpace

namespace ExteriorCalculus

/-- Differential `k`-forms on a real normed space `V`. -/
abbrev DiffForm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :=
  V → V [⋀^Fin k]→L[ℝ] ℝ

/-! ### Section 1: Inverse Hodge star and top-form coefficient -/

section PointwiseHodge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d)] (o : Orientation ℝ V (Fin d)) {k l m : ℕ}

/-- The inverse Hodge star mapping `l`-forms to `k`-forms when `k + l = finrank ℝ V`. -/
def invFormHodgeStar (hkl : k + l = Module.finrank ℝ V) :
    (V [⋀^Fin l]→L[ℝ] ℝ) ≃ₗ[ℝ] V [⋀^Fin k]→L[ℝ] ℝ := (o.formHodgeStar hkl).symm

theorem invFormHodgeStar_def (hkl : k + l = Module.finrank ℝ V) :
    invFormHodgeStar o hkl = (o.formHodgeStar hkl).symm := (rfl)

@[simp] theorem invFormHodgeStar_formHodgeStar (hkl : k + l = Module.finrank ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) : invFormHodgeStar o hkl (o.formHodgeStar hkl α) = α :=
  (o.formHodgeStar hkl).symm_apply_apply α

@[simp] theorem formHodgeStar_invFormHodgeStar (hkl : k + l = Module.finrank ℝ V)
    (β : V [⋀^Fin l]→L[ℝ] ℝ) : o.formHodgeStar hkl (invFormHodgeStar o hkl β) = β :=
  (o.formHodgeStar hkl).apply_symm_apply β

@[simp] theorem invFormHodgeStar_symm (hkl : k + l = Module.finrank ℝ V) :
    (invFormHodgeStar o hkl).symm = o.formHodgeStar hkl := (rfl)

/-- Explicit sign formula for the inverse Hodge star: `⋆⁻¹ β = (-1)^(k * l) • ⋆β`. -/
theorem invFormHodgeStar_eq_smul_formHodgeStar (hkl : k + l = Module.finrank ℝ V)
    (β : V [⋀^Fin l]→L[ℝ] ℝ) :
    invFormHodgeStar o hkl β =
      (-1 : ℝ) ^ (k * l) • o.formHodgeStar (show l + k = Module.finrank ℝ V by omega) β := by
  apply (o.formHodgeStar hkl).injective
  rw [formHodgeStar_invFormHodgeStar, map_smul,
    o.formHodgeStar_formHodgeStar (show l + k = Module.finrank ℝ V by omega) hkl,
    smul_smul, Nat.mul_comm l k, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

@[simp] theorem alternatingFormInner_invFormHodgeStar (hkl : k + l = Module.finrank ℝ V)
    (α β : V [⋀^Fin l]→L[ℝ] ℝ) :
    alternatingFormInner V k (invFormHodgeStar o hkl α) (invFormHodgeStar o hkl β) =
      alternatingFormInner V l α β := by
  have h := o.alternatingFormInner_formHodgeStar hkl
    (invFormHodgeStar o hkl α) (invFormHodgeStar o hkl β)
  simpa only [formHodgeStar_invFormHodgeStar] using h.symm

@[simp] theorem invFormHodgeStar_neg_orientation (hkl : k + l = Module.finrank ℝ V)
    (β : V [⋀^Fin l]→L[ℝ] ℝ) : invFormHodgeStar (-o) hkl β = -invFormHodgeStar o hkl β := by
  rw [invFormHodgeStar_eq_smul_formHodgeStar, invFormHodgeStar_eq_smul_formHodgeStar,
    Orientation.formHodgeStar_neg_orientation, smul_neg]

/-- Scalar coefficient of a top-degree alternating form relative to the oriented volume form. -/
def topFormCoeff (hm : m = Module.finrank ℝ V) (α : V [⋀^Fin m]→L[ℝ] ℝ) : ℝ :=
  o.formHodgeStar (show m + 0 = Module.finrank ℝ V by omega) α Fin.elim0

theorem topFormCoeff_def (hm : m = Module.finrank ℝ V) (α : V [⋀^Fin m]→L[ℝ] ℝ) :
    topFormCoeff o hm α =
      o.formHodgeStar (show m + 0 = Module.finrank ℝ V by omega) α Fin.elim0 := (rfl)

@[simp] theorem topFormCoeff_zero (hm : m = Module.finrank ℝ V) : topFormCoeff o hm 0 = 0 := by
  simp [topFormCoeff]

@[simp] theorem topFormCoeff_add (hm : m = Module.finrank ℝ V) (α β : V [⋀^Fin m]→L[ℝ] ℝ) :
    topFormCoeff o hm (α + β) = topFormCoeff o hm α + topFormCoeff o hm β := by simp [topFormCoeff]

@[simp] theorem topFormCoeff_smul (hm : m = Module.finrank ℝ V) (c : ℝ)
    (α : V [⋀^Fin m]→L[ℝ] ℝ) : topFormCoeff o hm (c • α) = c * topFormCoeff o hm α := by
  simp [topFormCoeff]

@[simp] theorem topFormCoeff_neg (hm : m = Module.finrank ℝ V) (α : V [⋀^Fin m]→L[ℝ] ℝ) :
    topFormCoeff o hm (-α) = -topFormCoeff o hm α := by simp [topFormCoeff]

@[simp] theorem topFormCoeff_sub (hm : m = Module.finrank ℝ V) (α β : V [⋀^Fin m]→L[ℝ] ℝ) :
    topFormCoeff o hm (α - β) = topFormCoeff o hm α - topFormCoeff o hm β := by simp [topFormCoeff]

@[simp] theorem topFormCoeff_neg_orientation (hm : m = Module.finrank ℝ V)
    (α : V [⋀^Fin m]→L[ℝ] ℝ) : topFormCoeff (-o) hm α = -topFormCoeff o hm α := by
  simp [topFormCoeff]

/-- Every top-degree alternating form equals `topFormCoeff o hm α` times `o.volumeForm`. -/
theorem apply_eq_topFormCoeff_mul_volumeForm (hm : m = Module.finrank ℝ V)
    (α : V [⋀^Fin m]→L[ℝ] ℝ) (v : Fin m → V) :
    α v = topFormCoeff o hm α * o.volumeForm (v ∘ finCongr (hm.trans Fact.out).symm) := by
  have hd : m = d := hm.trans Fact.out; subst hd
  have h0 : o.formHodgeStar (show m + 0 = Module.finrank ℝ V by omega)
      (topFormCoeff o hm α • o.volumeFormL) =
      o.formHodgeStar (show m + 0 = Module.finrank ℝ V by omega) α := by
    rw [map_smul, o.formHodgeStar_volumeFormL]; ext w
    rw [smul_apply, ContinuousAlternatingMap.constOfIsEmpty_apply,
      smul_eq_mul, mul_one, Subsingleton.elim w Fin.elim0, topFormCoeff]
  have hα : α = topFormCoeff o hm α • o.volumeFormL :=
    ((o.formHodgeStar (show m + 0 = Module.finrank ℝ V by omega)).injective h0).symm
  conv_lhs => rw [hα]
  simp only [smul_apply, Orientation.volumeFormL_apply, smul_eq_mul]; rfl

/-- If a top form equals `c` times `o.volumeForm`, then its `topFormCoeff` is `c`. -/
theorem topFormCoeff_eq_of_eq_mul_volumeForm (hm : m = Module.finrank ℝ V)
    (α : V [⋀^Fin m]→L[ℝ] ℝ) (c : ℝ)
    (hα : ∀ v : Fin m → V, α v = c * o.volumeForm (v ∘ finCongr (hm.trans Fact.out).symm)) :
    topFormCoeff o hm α = c := by
  have hd : m = d := hm.trans Fact.out; subst hd
  have hα' : α = c • o.volumeFormL := by
    ext v; simpa only [smul_apply, Orientation.volumeFormL_apply,
      smul_eq_mul, finCongr_refl, Equiv.coe_refl, Function.comp_id] using hα v
  rw [hα', topFormCoeff_smul, topFormCoeff, o.formHodgeStar_volumeFormL,
    ContinuousAlternatingMap.constOfIsEmpty_apply, mul_one]

/-- `topFormCoeff` evaluates `α` on any positively oriented orthonormal basis. -/
theorem topFormCoeff_apply_orthonormal (hm : m = Module.finrank ℝ V) (α : V [⋀^Fin m]→L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin d) ℝ V) (hb : b.toBasis.orientation = o) :
    topFormCoeff o hm α = α (b ∘ Fin.cast (hm.trans Fact.out)) := by
  rw [apply_eq_topFormCoeff_mul_volumeForm o hm α (b ∘ Fin.cast (hm.trans Fact.out))]
  have hcomp : (b ∘ Fin.cast (hm.trans Fact.out)) ∘ finCongr (hm.trans Fact.out).symm = b := by
    ext i; simp
  rw [hcomp, ← Orientation.volumeFormL_apply, o.volumeFormL_apply_orthonormal b hb, mul_one]

/-- In dimension zero with the canonical positive orientation, `topFormCoeff` is `α Fin.elim0`. -/
theorem topFormCoeff_zero_dim {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Fact (Module.finrank ℝ W = 0)]
    (hm : 0 = Module.finrank ℝ W) (α : W [⋀^Fin 0]→L[ℝ] ℝ) :
    topFormCoeff (positiveOrientation : Orientation ℝ W (Fin 0)) hm α = α Fin.elim0 := by
  have h := apply_eq_topFormCoeff_mul_volumeForm
    (positiveOrientation : Orientation ℝ W (Fin 0)) hm α Fin.elim0
  rw [h, Orientation.volumeForm_zero_pos]; simp

/-- The top-form coefficient is bounded by the operator norm of the alternating form. -/
theorem norm_topFormCoeff_le (hm : m = Module.finrank ℝ V) (α : V [⋀^Fin m]→L[ℝ] ℝ) :
    ‖topFormCoeff o hm α‖ ≤ ‖α‖ := by
  let b : OrthonormalBasis (Fin d) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr Fact.out)
  have habs : |topFormCoeff o hm α| = |α (b ∘ Fin.cast (hm.trans Fact.out))| := by
    by_cases h : b.toBasis.orientation = o
    · rw [topFormCoeff_apply_orthonormal o hm α b h]
    · have hb' : b.toBasis.orientation = -o := by
        rw [(b.toBasis.orientation_ne_iff_eq_neg o).1 (Ne.symm h), neg_neg]
      have h' := topFormCoeff_apply_orthonormal (-o) hm α b hb'
      rw [topFormCoeff_neg_orientation] at h'; rw [← abs_neg, h']
  rw [Real.norm_eq_abs, habs, ← Real.norm_eq_abs]
  calc ‖α (b ∘ Fin.cast (hm.trans Fact.out))‖
      ≤ ‖α‖ * ∏ i : Fin m, ‖(b ∘ Fin.cast (hm.trans Fact.out)) i‖ := α.le_opNorm _
    _ = ‖α‖ := by simp [b.orthonormal.1]

/-- The top-form coefficient bundled as a linear functional. -/
def topFormCoeffL (hm : m = Module.finrank ℝ V) : (V [⋀^Fin m]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun := topFormCoeff o hm; map_add' := topFormCoeff_add o hm; map_smul' c α := by simp

@[simp] theorem topFormCoeffL_apply (hm : m = Module.finrank ℝ V) (α : V [⋀^Fin m]→L[ℝ] ℝ) :
    topFormCoeffL o hm α = topFormCoeff o hm α := (rfl)

/-- The top-form coefficient bundled as a continuous linear functional of norm at most `1`. -/
def topFormCoeffCLM (hm : m = Module.finrank ℝ V) : (V [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  (topFormCoeffL o hm).mkContinuous 1 fun α ↦ by
    simpa only [topFormCoeffL_apply, one_mul] using norm_topFormCoeff_le o hm α

@[simp] theorem topFormCoeffCLM_apply (hm : m = Module.finrank ℝ V) (α : V [⋀^Fin m]→L[ℝ] ℝ) :
    topFormCoeffCLM o hm α = topFormCoeff o hm α := (rfl)

/-- The top-form coefficient of `α ∧ ⋆β` is the pointwise Gram inner product `⟨α, β⟩`. -/
theorem topFormCoeff_wedge_formHodgeStar (hkl : k + l = Module.finrank ℝ V)
    (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    topFormCoeff o hkl (α.wedge (o.formHodgeStar hkl β)) = alternatingFormInner V k α β :=
  topFormCoeff_eq_of_eq_mul_volumeForm o hkl _ _ (o.wedge_formHodgeStar_apply hkl α β)

/-- Pointwise wedge-Hodge symmetry: `α ∧ ⋆β = β ∧ ⋆α`. -/
theorem wedge_formHodgeStar_comm (hkl : k + l = Module.finrank ℝ V) (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    α.wedge (o.formHodgeStar hkl β) = β.wedge (o.formHodgeStar hkl α) := by
  ext v; rw [o.wedge_formHodgeStar_apply, o.wedge_formHodgeStar_apply, alternatingFormInner_comm]

/-- Top-form coefficient symmetry for `α ∧ ⋆β`. -/
theorem topFormCoeff_wedge_formHodgeStar_comm (hkl : k + l = Module.finrank ℝ V)
    (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    topFormCoeff o hkl (α.wedge (o.formHodgeStar hkl β)) =
      topFormCoeff o hkl (β.wedge (o.formHodgeStar hkl α)) := by rw [wedge_formHodgeStar_comm]

/-- The top-form coefficient of `(⋆⁻¹ α) ∧ β` is the pointwise Gram inner product `⟨α, β⟩`. -/
theorem topFormCoeff_invFormHodgeStar_wedge_eq_inner (hkl : k + l = Module.finrank ℝ V)
    (α β : V [⋀^Fin l]→L[ℝ] ℝ) :
    topFormCoeff o hkl ((invFormHodgeStar o hkl α).wedge β) = alternatingFormInner V l α β := by
  conv_lhs => rw [← formHodgeStar_invFormHodgeStar o hkl β]
  rw [topFormCoeff_wedge_formHodgeStar, alternatingFormInner_invFormHodgeStar]

/-- Pointwise wedge-Hodge transposition: `topFormCoeff ((⋆⁻¹ α) ∧ β) = topFormCoeff (β ∧ ⋆α)`. -/
theorem topFormCoeff_invFormHodgeStar_wedge (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V) (α β : V [⋀^Fin l]→L[ℝ] ℝ) :
    topFormCoeff o hkl ((invFormHodgeStar o hkl α).wedge β) =
      topFormCoeff o hlk (β.wedge (o.formHodgeStar hlk α)) := by
  rw [topFormCoeff_invFormHodgeStar_wedge_eq_inner, topFormCoeff_wedge_formHodgeStar,
    alternatingFormInner_comm]

/-- The top-form coefficient of `α ∧ β` equals the Gram inner product `⟨⋆α, β⟩`. -/
theorem topFormCoeff_wedge_eq_inner_formHodgeStar (hkl : k + l = Module.finrank ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) :
    topFormCoeff o hkl (α.wedge β) = alternatingFormInner V l (o.formHodgeStar hkl α) β := by
  conv_lhs => rw [← invFormHodgeStar_formHodgeStar o hkl α]
  exact topFormCoeff_invFormHodgeStar_wedge_eq_inner o hkl (o.formHodgeStar hkl α) β

/-- Graded commutativity of top-form coefficients under wedge product. -/
theorem topFormCoeff_wedge_comm (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) :
    topFormCoeff o hkl (α.wedge β) = (-1 : ℝ) ^ (k * l) * topFormCoeff o hlk (β.wedge α) := by
  refine topFormCoeff_eq_of_eq_mul_volumeForm o hkl (α.wedge β) _ fun v ↦ ?_
  rw [ContinuousAlternatingMap.wedge_comm, smul_eq_mul,
    apply_eq_topFormCoeff_mul_volumeForm o hlk (β.wedge α), ← mul_assoc]; congr 2

end PointwiseHodge

/-! ### Section 2: Differential form operations, integration, and $L^2$ inner product -/

namespace DiffForm

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l : ℕ}

/-- Pointwise wedge product of differential forms. -/
def wedge (ω : DiffForm V k) (μ : DiffForm V l) : DiffForm V (k + l) := fun x ↦ (ω x).wedge (μ x)

theorem wedge_def (ω : DiffForm V k) (μ : DiffForm V l) :
    DiffForm.wedge ω μ = fun x ↦ (ω x).wedge (μ x) := (rfl)

@[simp] theorem wedge_apply (ω : DiffForm V k) (μ : DiffForm V l) (x : V) :
    DiffForm.wedge ω μ x = (ω x).wedge (μ x) := (rfl)

@[simp] theorem wedge_add_left (ω₁ ω₂ : DiffForm V k) (μ : DiffForm V l) :
    DiffForm.wedge (ω₁ + ω₂) μ = DiffForm.wedge ω₁ μ + DiffForm.wedge ω₂ μ := by ext x v; simp

@[simp] theorem wedge_add_right (ω : DiffForm V k) (μ₁ μ₂ : DiffForm V l) :
    DiffForm.wedge ω (μ₁ + μ₂) = DiffForm.wedge ω μ₁ + DiffForm.wedge ω μ₂ := by ext x v; simp

@[simp] theorem wedge_smul_left (c : ℝ) (ω : DiffForm V k) (μ : DiffForm V l) :
    DiffForm.wedge (c • ω) μ = c • DiffForm.wedge ω μ := by ext x v; simp

@[simp] theorem wedge_smul_right (c : ℝ) (ω : DiffForm V k) (μ : DiffForm V l) :
    DiffForm.wedge ω (c • μ) = c • DiffForm.wedge ω μ := by ext x v; simp

@[simp] theorem wedge_zero_left (μ : DiffForm V l) : DiffForm.wedge (0 : DiffForm V k) μ = 0 := by
  simpa only [zero_smul] using wedge_smul_left (0 : ℝ) (0 : DiffForm V k) μ

@[simp] theorem wedge_zero_right (ω : DiffForm V k) : DiffForm.wedge ω (0 : DiffForm V l) = 0 := by
  simpa only [zero_smul] using wedge_smul_right (0 : ℝ) ω (0 : DiffForm V l)

end Algebra

section Hodge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d)] (o : Orientation ℝ V (Fin d)) {k l : ℕ}

/-- Pointwise Hodge star of a differential `k`-form. -/
def hodgeStar (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V k) : DiffForm V l :=
  fun x ↦ o.formHodgeStar hkl (ω x)

/-- Pointwise inverse Hodge star of a differential `l`-form. -/
def invHodgeStar (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V l) : DiffForm V k :=
  fun x ↦ invFormHodgeStar o hkl (ω x)

theorem hodgeStar_def (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V k) :
    DiffForm.hodgeStar o hkl ω = fun x ↦ o.formHodgeStar hkl (ω x) := (rfl)

theorem invHodgeStar_def (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V l) :
    DiffForm.invHodgeStar o hkl ω = fun x ↦ invFormHodgeStar o hkl (ω x) := (rfl)

@[simp] theorem hodgeStar_apply (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V k) (x : V) :
    DiffForm.hodgeStar o hkl ω x = o.formHodgeStar hkl (ω x) := (rfl)

@[simp] theorem invHodgeStar_apply (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V l) (x : V) :
    DiffForm.invHodgeStar o hkl ω x = invFormHodgeStar o hkl (ω x) := (rfl)

@[simp] theorem invHodgeStar_hodgeStar (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V k) :
    DiffForm.invHodgeStar o hkl (DiffForm.hodgeStar o hkl ω) = ω := by ext x v; simp

@[simp] theorem hodgeStar_invHodgeStar (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V l) :
    DiffForm.hodgeStar o hkl (DiffForm.invHodgeStar o hkl ω) = ω := by ext x v; simp

@[simp] theorem hodgeStar_neg_orientation (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V k) :
    DiffForm.hodgeStar (-o) hkl ω = -DiffForm.hodgeStar o hkl ω := by funext x; simp

@[simp] theorem invHodgeStar_neg_orientation (hkl : k + l = Module.finrank ℝ V)
    (ω : DiffForm V l) : DiffForm.invHodgeStar (-o) hkl ω = -DiffForm.invHodgeStar o hkl ω := by
  funext x; simp

/-- Explicit sign relation between pointwise `invHodgeStar` and `hodgeStar`. -/
theorem invHodgeStar_eq_smul_hodgeStar (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V l) :
    DiffForm.invHodgeStar o hkl ω =
      (-1 : ℝ) ^ (k * l) • DiffForm.hodgeStar o (show l + k = Module.finrank ℝ V by omega) ω := by
  funext x; exact invFormHodgeStar_eq_smul_formHodgeStar o hkl (ω x)

/-- Pointwise Hodge star bundled as a linear equivalence of differential forms. -/
def hodgeStarL (hkl : k + l = Module.finrank ℝ V) : DiffForm V k ≃ₗ[ℝ] DiffForm V l where
  toFun := DiffForm.hodgeStar o hkl; invFun := DiffForm.invHodgeStar o hkl
  left_inv := invHodgeStar_hodgeStar o hkl; right_inv := hodgeStar_invHodgeStar o hkl
  map_add' _ _ := by funext x; simp
  map_smul' _ _ := by funext x; simp

/-- Pointwise inverse Hodge star bundled as a linear equivalence of differential forms. -/
def invHodgeStarL (hkl : k + l = Module.finrank ℝ V) : DiffForm V l ≃ₗ[ℝ] DiffForm V k :=
  (DiffForm.hodgeStarL o hkl).symm

@[simp] theorem hodgeStarL_apply (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V k) :
    DiffForm.hodgeStarL o hkl ω = DiffForm.hodgeStar o hkl ω := (rfl)

@[simp] theorem invHodgeStarL_apply (hkl : k + l = Module.finrank ℝ V) (ω : DiffForm V l) :
    DiffForm.invHodgeStarL o hkl ω = DiffForm.invHodgeStar o hkl ω := (rfl)

@[simp] theorem hodgeStarL_symm (hkl : k + l = Module.finrank ℝ V) :
    (DiffForm.hodgeStarL o hkl).symm = DiffForm.invHodgeStarL o hkl := (rfl)

@[simp] theorem invHodgeStarL_symm (hkl : k + l = Module.finrank ℝ V) :
    (DiffForm.invHodgeStarL o hkl).symm = DiffForm.hodgeStarL o hkl := (rfl)

end Hodge

end DiffForm

section Integration

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section L2Inner

variable (U : Set V)

/-- The $L^2$ inner product of two differential `k`-forms over `U` for Lebesgue measure `volume`. -/
def formL2Inner (k : ℕ) (ω μ : DiffForm V k) : ℝ :=
  ∫ x in U, alternatingFormInner V k (ω x) (μ x) ∂volume

theorem formL2Inner_def (k : ℕ) (ω μ : DiffForm V k) :
    formL2Inner U k ω μ = ∫ x in U, alternatingFormInner V k (ω x) (μ x) ∂volume := (rfl)

@[simp] theorem formL2Inner_zero_left (k : ℕ) (μ : DiffForm V k) : formL2Inner U k 0 μ = 0 := by
  simp [formL2Inner]

@[simp] theorem formL2Inner_zero_right (k : ℕ) (ω : DiffForm V k) : formL2Inner U k ω 0 = 0 := by
  simp [formL2Inner]

@[simp] theorem formL2Inner_smul_left (k : ℕ) (c : ℝ) (ω μ : DiffForm V k) :
    formL2Inner U k (c • ω) μ = c * formL2Inner U k ω μ := by
  simp [formL2Inner, integral_const_mul]

@[simp] theorem formL2Inner_smul_right (k : ℕ) (c : ℝ) (ω μ : DiffForm V k) :
    formL2Inner U k ω (c • μ) = c * formL2Inner U k ω μ := by
  simp [formL2Inner, integral_const_mul]

@[simp] theorem formL2Inner_neg_left (k : ℕ) (ω μ : DiffForm V k) :
    formL2Inner U k (-ω) μ = -formL2Inner U k ω μ := by simp [formL2Inner, integral_neg]

@[simp] theorem formL2Inner_neg_right (k : ℕ) (ω μ : DiffForm V k) :
    formL2Inner U k ω (-μ) = -formL2Inner U k ω μ := by simp [formL2Inner, integral_neg]

/-- Symmetry of the $L^2$ inner product of differential forms. -/
theorem formL2Inner_symm (k : ℕ) (ω μ : DiffForm V k) :
    formL2Inner U k ω μ = formL2Inner U k μ ω := by
  simp only [formL2Inner, alternatingFormInner_comm]

/-- Nonnegativity of the $L^2$ self-pairing of a differential form. -/
theorem formL2Inner_self_nonneg (k : ℕ) (ω : DiffForm V k) : 0 ≤ formL2Inner U k ω ω :=
  integral_nonneg fun x ↦ alternatingFormInner_self_nonneg (ω x)

/-- Left additivity of `formL2Inner` under integrability on `U`. -/
theorem formL2Inner_add_left {k : ℕ} {ω₁ ω₂ μ : DiffForm V k}
    (h₁ : IntegrableOn (fun x ↦ alternatingFormInner V k (ω₁ x) (μ x)) U volume)
    (h₂ : IntegrableOn (fun x ↦ alternatingFormInner V k (ω₂ x) (μ x)) U volume) :
    formL2Inner U k (ω₁ + ω₂) μ = formL2Inner U k ω₁ μ + formL2Inner U k ω₂ μ := by
  simpa only [formL2Inner, Pi.add_apply, map_add, LinearMap.add_apply] using integral_add h₁ h₂

/-- Right additivity of `formL2Inner` under integrability on `U`. -/
theorem formL2Inner_add_right {k : ℕ} {ω μ₁ μ₂ : DiffForm V k}
    (h₁ : IntegrableOn (fun x ↦ alternatingFormInner V k (ω x) (μ₁ x)) U volume)
    (h₂ : IntegrableOn (fun x ↦ alternatingFormInner V k (ω x) (μ₂ x)) U volume) :
    formL2Inner U k ω (μ₁ + μ₂) = formL2Inner U k ω μ₁ + formL2Inner U k ω μ₂ := by
  simpa only [formL2Inner, Pi.add_apply, map_add] using integral_add h₁ h₂

end L2Inner

section OrientedIntegral

variable {d : ℕ} [Fact (Module.finrank ℝ V = d)] (o : Orientation ℝ V (Fin d)) (U : Set V)
  {k l m : ℕ}

/-- Integral of a top-degree differential form over `U` for orientation `o` and `volume`. -/
def formIntegral (hm : m = Module.finrank ℝ V) (α : DiffForm V m) : ℝ :=
  ∫ x in U, topFormCoeff o hm (α x) ∂volume

theorem formIntegral_def (hm : m = Module.finrank ℝ V) (α : DiffForm V m) :
    formIntegral o U hm α = ∫ x in U, topFormCoeff o hm (α x) ∂volume := (rfl)

@[simp] theorem formIntegral_zero (hm : m = Module.finrank ℝ V) : formIntegral o U hm 0 = 0 := by
  simp [formIntegral]

@[simp] theorem formIntegral_smul (hm : m = Module.finrank ℝ V) (c : ℝ) (α : DiffForm V m) :
    formIntegral o U hm (c • α) = c * formIntegral o U hm α := by
  simp [formIntegral, integral_const_mul]

@[simp] theorem formIntegral_neg (hm : m = Module.finrank ℝ V) (α : DiffForm V m) :
    formIntegral o U hm (-α) = -formIntegral o U hm α := by simp [formIntegral, integral_neg]

@[simp] theorem formIntegral_neg_orientation (hm : m = Module.finrank ℝ V) (α : DiffForm V m) :
    formIntegral (-o) U hm α = -formIntegral o U hm α := by simp [formIntegral, integral_neg]

@[simp] theorem formL2Inner_hodgeStar (hkl : k + l = Module.finrank ℝ V) (ω μ : DiffForm V k) :
    formL2Inner U l (DiffForm.hodgeStar o hkl ω) (DiffForm.hodgeStar o hkl μ) =
      formL2Inner U k ω μ := by
  simp only [formL2Inner, DiffForm.hodgeStar_apply, Orientation.alternatingFormInner_formHodgeStar]

@[simp] theorem formL2Inner_invHodgeStar (hkl : k + l = Module.finrank ℝ V) (ω μ : DiffForm V l) :
    formL2Inner U k (DiffForm.invHodgeStar o hkl ω) (DiffForm.invHodgeStar o hkl μ) =
      formL2Inner U l ω μ := by
  simp only [formL2Inner, DiffForm.invHodgeStar_apply, alternatingFormInner_invFormHodgeStar]

/-- Additivity of `formIntegral` under integrability on `U`. -/
theorem formIntegral_add (hm : m = Module.finrank ℝ V) {α β : DiffForm V m}
    (hα : IntegrableOn (fun x ↦ topFormCoeff o hm (α x)) U volume)
    (hβ : IntegrableOn (fun x ↦ topFormCoeff o hm (β x)) U volume) :
    formIntegral o U hm (α + β) = formIntegral o U hm α + formIntegral o U hm β := by
  simpa only [formIntegral, Pi.add_apply, topFormCoeff_add] using integral_add hα hβ

/-- Fundamental Hodge pairing identity: `∫_U ω ∧ ⋆μ = ⟨ω, μ⟩_{L²(U)}`. -/
theorem formIntegral_wedge_hodgeStar (hkl : k + l = Module.finrank ℝ V) (ω μ : DiffForm V k) :
    formIntegral o U hkl (DiffForm.wedge ω (DiffForm.hodgeStar o hkl μ)) =
      formL2Inner U k ω μ := by
  simp only [formIntegral, formL2Inner, DiffForm.wedge_apply, DiffForm.hodgeStar_apply,
    topFormCoeff_wedge_formHodgeStar]

/-- Inverse Hodge pairing identity: `∫_U (⋆⁻¹ ω) ∧ μ = ⟨ω, μ⟩_{L²(U)}`. -/
theorem formIntegral_invHodgeStar_wedge_eq_inner (hkl : k + l = Module.finrank ℝ V)
    (ω μ : DiffForm V l) :
    formIntegral o U hkl (DiffForm.wedge (DiffForm.invHodgeStar o hkl ω) μ) =
      formL2Inner U l ω μ := by
  simp only [formIntegral, formL2Inner, DiffForm.wedge_apply, DiffForm.invHodgeStar_apply,
    topFormCoeff_invFormHodgeStar_wedge_eq_inner]

/-- Integral Hodge transposition: `∫_U (⋆⁻¹ ω) ∧ μ = ∫_U μ ∧ ⋆ω`. -/
theorem formIntegral_invHodgeStar_wedge (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V) (ω μ : DiffForm V l) :
    formIntegral o U hkl (DiffForm.wedge (DiffForm.invHodgeStar o hkl ω) μ) =
      formIntegral o U hlk (DiffForm.wedge μ (DiffForm.hodgeStar o hlk ω)) := by
  rw [formIntegral_invHodgeStar_wedge_eq_inner, formIntegral_wedge_hodgeStar, formL2Inner_symm]

/-- Converting a wedge integral into an $L^2$ inner product: `∫_U ω ∧ μ = ⟨⋆ω, μ⟩_{L²(U)}`. -/
theorem formIntegral_wedge_eq_formL2Inner_hodgeStar (hkl : k + l = Module.finrank ℝ V)
    (ω : DiffForm V k) (μ : DiffForm V l) :
    formIntegral o U hkl (DiffForm.wedge ω μ) =
      formL2Inner U l (DiffForm.hodgeStar o hkl ω) μ := by
  simp only [formIntegral, formL2Inner, DiffForm.wedge_apply, DiffForm.hodgeStar_apply,
    topFormCoeff_wedge_eq_inner_formHodgeStar]

/-- Graded commutativity of top-form wedge integrals. -/
theorem formIntegral_wedge_comm (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Module.finrank ℝ V) (ω : DiffForm V k) (μ : DiffForm V l) :
    formIntegral o U hkl (DiffForm.wedge ω μ) =
      (-1 : ℝ) ^ (k * l) * formIntegral o U hlk (DiffForm.wedge μ ω) := by
  simp only [formIntegral, DiffForm.wedge_apply, topFormCoeff_wedge_comm o hkl hlk]
  exact integral_const_mul _ _

end OrientedIntegral

/-! ### Section 3: $L^2$-orthogonal projection, Projector Removal, and Riesz Wedge Duality -/

/-- A subspace `X` of differential `l`-forms is `$L^2$-admissible` on `U` if it is
finite-dimensional, pairwise integrable on `U`, and $L^2$-definite on `U`. -/
structure IsL2Admissible (U : Set V) {l : ℕ} (X : Submodule ℝ (DiffForm V l)) : Prop where
  /-- The subspace `X` is finite-dimensional over `ℝ`. -/
  finiteDimensional : FiniteDimensional ℝ X
  /-- Pointwise Gram inner products of forms in `X` are integrable on `U`. -/
  integrableOn :
    ∀ ω ∈ X, ∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V l (ω x) (μ x)) U volume
  /-- The $L^2$ pairing on `X` is definite. -/
  eq_zero_of_inner_self_eq_zero : ∀ ω ∈ X, formL2Inner U l ω ω = 0 → ω = 0

theorem isL2Admissible_iff (U : Set V) {l : ℕ} (X : Submodule ℝ (DiffForm V l)) :
    IsL2Admissible U X ↔
      FiniteDimensional ℝ X ∧
      (∀ ω ∈ X, ∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V l (ω x) (μ x)) U volume) ∧
      (∀ ω ∈ X, formL2Inner U l ω ω = 0 → ω = 0) :=
  ⟨fun h ↦ ⟨h.finiteDimensional, h.integrableOn, h.eq_zero_of_inner_self_eq_zero⟩, fun ⟨h1, h2,
    h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Any subspace of an $L^2$-admissible subspace is $L^2$-admissible. -/
theorem IsL2Admissible.mono {U : Set V} {l : ℕ} {X Y : Submodule ℝ (DiffForm V l)}
    (hX : IsL2Admissible U X) (hYX : Y ≤ X) : IsL2Admissible U Y where
  finiteDimensional :=
    have := hX.finiteDimensional
    FiniteDimensional.of_injective (Submodule.inclusion hYX) (Submodule.inclusion_injective _)
  integrableOn ω hω μ hμ := hX.integrableOn ω (hYX hω) μ (hYX hμ)
  eq_zero_of_inner_self_eq_zero ω hω h0 := hX.eq_zero_of_inner_self_eq_zero ω (hYX hω) h0

private theorem isL2Admissible_map_equiv {U : Set V} {k l : ℕ} (e : DiffForm V k ≃ₗ[ℝ] DiffForm V l)
    (he : ∀ ω μ x, alternatingFormInner V l (e ω x) (e μ x) = alternatingFormInner V k (ω x) (μ x))
    {X : Submodule ℝ (DiffForm V k)} (hX : IsL2Admissible U X) :
    IsL2Admissible U (X.map e.toLinearMap) where
  finiteDimensional := have := hX.finiteDimensional; (e.submoduleMap X).finiteDimensional
  integrableOn := by
    rintro _ ⟨ω, hω, rfl⟩ _ ⟨μ, hμ, rfl⟩
    simpa only [LinearEquiv.coe_toLinearMap, he] using hX.integrableOn ω hω μ hμ
  eq_zero_of_inner_self_eq_zero := by
    rintro _ ⟨ω, hω, rfl⟩ h0
    simp only [LinearEquiv.coe_toLinearMap, formL2Inner_def, he] at h0
    rw [hX.eq_zero_of_inner_self_eq_zero ω hω h0]; exact e.map_zero

/-- $L^2$-admissibility is preserved under the pointwise Hodge star. -/
theorem IsL2Admissible.map_hodgeStar {d : ℕ} [Fact (Module.finrank ℝ V = d)]
    (o : Orientation ℝ V (Fin d)) {U : Set V} {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    {X : Submodule ℝ (DiffForm V k)} (hX : IsL2Admissible U X) :
    IsL2Admissible U (X.map (DiffForm.hodgeStarL o hkl).toLinearMap) :=
  isL2Admissible_map_equiv (DiffForm.hodgeStarL o hkl) (fun _ _ _ ↦ by simp) hX

/-- $L^2$-admissibility is preserved under the pointwise inverse Hodge star. -/
theorem IsL2Admissible.map_invHodgeStar {d : ℕ} [Fact (Module.finrank ℝ V = d)]
    (o : Orientation ℝ V (Fin d)) {U : Set V} {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    {Y : Submodule ℝ (DiffForm V l)} (hY : IsL2Admissible U Y) :
    IsL2Admissible U (Y.map (DiffForm.invHodgeStarL o hkl).toLinearMap) :=
  isL2Admissible_map_equiv (DiffForm.invHodgeStarL o hkl) (fun _ _ _ ↦ by simp) hY

section L2Projection

variable (U : Set V) {l : ℕ} {X : Submodule ℝ (DiffForm V l)}

/-- The Gram map `X →ₗ[ℝ] (X →ₗ[ℝ] ℝ)` sending `ω ∈ X` to `μ ↦ formL2Inner U l ω μ`. -/
def formL2Gram (hX : IsL2Admissible U X) : X →ₗ[ℝ] (X →ₗ[ℝ] ℝ) where
  toFun ω :=
    { toFun := fun μ ↦ formL2Inner U l ω.val μ.val
      map_add' := fun μ₁ μ₂ ↦ formL2Inner_add_right U
        (hX.integrableOn ω.val ω.property μ₁.val μ₁.property)
          (hX.integrableOn ω.val ω.property μ₂.val μ₂.property)
      map_smul' := fun c μ ↦ formL2Inner_smul_right U l c ω.val μ.val }
  map_add' ω₁ ω₂ := by
    ext μ; exact formL2Inner_add_left U
      (hX.integrableOn ω₁.val ω₁.property μ.val μ.property)
        (hX.integrableOn ω₂.val ω₂.property μ.val μ.property)
  map_smul' c ω := by ext μ; exact formL2Inner_smul_left U l c ω.val μ.val

@[simp] theorem formL2Gram_apply (hX : IsL2Admissible U X) (ω μ : X) :
    formL2Gram U hX ω μ = formL2Inner U l ω.val μ.val := (rfl)

/-- On an $L^2$-admissible subspace, the Gram map `X →ₗ[ℝ] (X →ₗ[ℝ] ℝ)` is bijective. -/
theorem formL2Gram_bijective (hX : IsL2Admissible U X) : Function.Bijective (formL2Gram U hX) := by
  have := hX.finiteDimensional
  have hinj : Function.Injective (formL2Gram U hX) := by
    rw [injective_iff_map_eq_zero]; intro ω hω
    exact Subtype.ext (hX.eq_zero_of_inner_self_eq_zero ω.val ω.property
      (by simpa only [formL2Gram_apply, LinearMap.zero_apply] using LinearMap.congr_fun hω ω))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := X)).symm).1 hinj⟩

/-- Finite-dimensional $L^2$ Riesz isomorphism `(X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] X`. -/
def formL2Riesz (hX : IsL2Admissible U X) : (X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] X :=
  (LinearEquiv.ofBijective (formL2Gram U hX) (formL2Gram_bijective U hX)).symm

theorem formL2Riesz_def (hX : IsL2Admissible U X) :
    formL2Riesz U hX =
      (LinearEquiv.ofBijective (formL2Gram U hX) (formL2Gram_bijective U hX)).symm := (rfl)

@[simp] theorem formL2Riesz_symm_apply (hX : IsL2Admissible U X) (ω μ : X) :
    (formL2Riesz U hX).symm ω μ = formL2Inner U l ω.val μ.val := (rfl)

@[simp] theorem formL2Inner_formL2Riesz (hX : IsL2Admissible U X) (L : X →ₗ[ℝ] ℝ) (μ : X) :
    formL2Inner U l (formL2Riesz U hX L : DiffForm V l) μ.val = L μ :=
  LinearMap.congr_fun
    ((LinearEquiv.ofBijective (formL2Gram U hX) (formL2Gram_bijective U hX)).apply_symm_apply L) μ

/-- Uniqueness of the $L^2$ Riesz representative in `X`. -/
theorem eq_formL2Riesz_of_forall_formL2Inner (hX : IsL2Admissible U X) (L : X →ₗ[ℝ] ℝ) {ω : X}
    (hω : ∀ μ : X, formL2Inner U l ω.val μ.val = L μ) : ω = formL2Riesz U hX L := by
  apply (formL2Gram_bijective U hX).1
  ext μ; simpa only [formL2Gram_apply, formL2Inner_formL2Riesz] using hω μ

/-- $L^2$-orthogonal projection onto an $L^2$-admissible subspace `X`. -/
def formL2Proj (hX : IsL2Admissible U X) (ω : DiffForm V l) : X :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : ∀ μ ∈ X,
        IntegrableOn (fun x ↦ alternatingFormInner V l (ω x) (μ x)) U volume ↦
      formL2Riesz U hX
        { toFun := fun μ ↦ formL2Inner U l ω μ.val
          map_add' := fun μ₁ μ₂ ↦ formL2Inner_add_right U (h μ₁.val μ₁.property)
            (h μ₂.val μ₂.property)
          map_smul' := fun c μ ↦ formL2Inner_smul_right U l c ω μ.val })
    (fun _ ↦ 0)

/-- Orthogonality property of `formL2Proj` for forms pairing integrably with `X`. -/
theorem formL2Inner_formL2Proj (hX : IsL2Admissible U X) {ω : DiffForm V l}
    (hω : ∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V l (ω x) (μ x)) U volume)
    {μ : DiffForm V l} (hμ : μ ∈ X) :
    formL2Inner U l (formL2Proj U hX ω : DiffForm V l) μ = formL2Inner U l ω μ := by
  rw [formL2Proj, dite_eq_left hω]; exact formL2Inner_formL2Riesz U hX _ ⟨μ, hμ⟩

/-- Uniqueness characterization of `formL2Proj`. -/
theorem eq_formL2Proj_of_forall_formL2Inner (hX : IsL2Admissible U X) {ω : DiffForm V l}
    (hω : ∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V l (ω x) (μ x)) U volume)
    {η : X} (hη : ∀ μ ∈ X, formL2Inner U l η.val μ = formL2Inner U l ω μ) :
    η = formL2Proj U hX ω := by
  apply (formL2Gram_bijective U hX).1
  ext μ; simp only [formL2Gram_apply, hη μ.val μ.property,
    formL2Inner_formL2Proj U hX hω μ.property]

/-- `formL2Proj` fixes every element of `X`. -/
theorem formL2Proj_eq_self_of_mem (hX : IsL2Admissible U X) {ω : DiffForm V l} (hω : ω ∈ X) :
    (formL2Proj U hX ω : DiffForm V l) = ω :=
  congrArg Subtype.val (eq_formL2Proj_of_forall_formL2Inner U hX (η := ⟨ω, hω⟩)
    (hX.integrableOn ω hω) fun _ _ ↦ rfl).symm

@[simp] theorem formL2Proj_idempotent (hX : IsL2Admissible U X) (ω : DiffForm V l) :
    formL2Proj U hX (formL2Proj U hX ω : DiffForm V l) = formL2Proj U hX ω :=
  Subtype.ext (formL2Proj_eq_self_of_mem U hX (formL2Proj U hX ω).property)

@[simp] theorem formL2Proj_zero (hX : IsL2Admissible U X) : formL2Proj U hX 0 = 0 :=
  Subtype.ext (formL2Proj_eq_self_of_mem U hX X.zero_mem)

/-- Additivity of `formL2Proj` on forms pairing integrably with `X`. -/
theorem formL2Proj_add (hX : IsL2Admissible U X) {ω₁ ω₂ : DiffForm V l}
    (h₁ : ∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V l (ω₁ x) (μ x)) U volume)
    (h₂ : ∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V l (ω₂ x) (μ x)) U volume) :
    formL2Proj U hX (ω₁ + ω₂) = formL2Proj U hX ω₁ + formL2Proj U hX ω₂ := by
  have h12 : ∀ μ ∈ X,
      IntegrableOn (fun x ↦ alternatingFormInner V l ((ω₁ + ω₂) x) (μ x)) U volume := fun μ hμ ↦ by
    have heq : (fun x ↦ alternatingFormInner V l ((ω₁ + ω₂) x) (μ x)) =
        (fun x ↦ alternatingFormInner V l (ω₁ x) (μ x)) +
          fun x ↦ alternatingFormInner V l (ω₂ x) (μ x) := by ext x; simp
    rw [heq]; exact (h₁ μ hμ).add (h₂ μ hμ)
  symm; refine eq_formL2Proj_of_forall_formL2Inner U hX h12 fun μ hμ ↦ ?_
  rw [Submodule.coe_add,
    formL2Inner_add_left U (hX.integrableOn _ (formL2Proj U hX ω₁).property μ hμ)
    (hX.integrableOn _ (formL2Proj U hX ω₂).property μ hμ), formL2Inner_formL2Proj U hX h₁ hμ,
    formL2Inner_formL2Proj U hX h₂ hμ, formL2Inner_add_left U (h₁ μ hμ) (h₂ μ hμ)]

/-- Scalar linearity of `formL2Proj` on forms pairing integrably with `X`. -/
theorem formL2Proj_smul (hX : IsL2Admissible U X) (c : ℝ) {ω : DiffForm V l}
    (hω : ∀ μ ∈ X, IntegrableOn (fun x ↦ alternatingFormInner V l (ω x) (μ x)) U volume) :
    formL2Proj U hX (c • ω) = c • formL2Proj U hX ω := by
  have hcω : ∀ μ ∈ X,
      IntegrableOn (fun x ↦ alternatingFormInner V l ((c • ω) x) (μ x)) U volume := fun μ hμ ↦ by
    have heq : (fun x ↦ alternatingFormInner V l ((c • ω) x) (μ x)) =
        fun x ↦ c * alternatingFormInner V l (ω x) (μ x) := by ext x; simp
    rw [heq]; exact (hω μ hμ).const_mul c
  symm; refine eq_formL2Proj_of_forall_formL2Inner U hX hcω fun μ hμ ↦ ?_
  rw [SetLike.val_smul, formL2Inner_smul_left, formL2Inner_formL2Proj U hX hω hμ,
    formL2Inner_smul_left]

end L2Projection

section ProjectorAndDuality

variable {d : ℕ} [Fact (Module.finrank ℝ V = d)] (o : Orientation ℝ V (Fin d)) (U : Set V)
  {k l : ℕ} {X Y : Submodule ℝ (DiffForm V l)}

/-- First half of the Projector Removal Lemma: Hodge transposition inside `∫_U (·) ∧ μ`. -/
theorem formIntegral_invHodgeStar_formL2Proj_wedge_eq_wedge_hodgeStar
    (hkl : k + l = Module.finrank ℝ V) (hlk : l + k = Module.finrank ℝ V)
    (hX : IsL2Admissible U X) (ω : DiffForm V k) (μ : DiffForm V l) :
    formIntegral o U hkl (DiffForm.wedge
        (DiffForm.invHodgeStar o hkl (formL2Proj U hX (DiffForm.hodgeStar o hkl ω)).val) μ) =
      formIntegral o U hlk (DiffForm.wedge μ
          (DiffForm.hodgeStar o hlk (formL2Proj U hX (DiffForm.hodgeStar o hkl ω)).val)) :=
  formIntegral_invHodgeStar_wedge o U hkl hlk _ μ

/-- Second half of the Projector Removal Lemma: testing against `μ ∈ X` removes `⋆⁻¹ ∘ P_X ∘ ⋆`. -/
theorem formIntegral_invHodgeStar_formL2Proj_wedge_eq_wedge
    (hkl : k + l = Module.finrank ℝ V) (hX : IsL2Admissible U X) {ω : DiffForm V k}
    (hω : ∀ ν ∈ X, IntegrableOn (fun x ↦ topFormCoeff o hkl (DiffForm.wedge ω ν x)) U volume)
    {μ : DiffForm V l} (hμ : μ ∈ X) :
    formIntegral o U hkl (DiffForm.wedge
        (DiffForm.invHodgeStar o hkl (formL2Proj U hX (DiffForm.hodgeStar o hkl ω)).val) μ) =
      formIntegral o U hkl (DiffForm.wedge ω μ) := by
  have hω' : ∀ ν ∈ X,
      IntegrableOn
        (fun x ↦ alternatingFormInner V l (DiffForm.hodgeStar o hkl ω x) (ν x)) U volume :=
    fun ν hν ↦ by
      have heq : (fun x ↦ alternatingFormInner V l (DiffForm.hodgeStar o hkl ω x) (ν x)) =
          fun x ↦ topFormCoeff o hkl (DiffForm.wedge ω ν x) := by
        ext x; simp [topFormCoeff_wedge_eq_inner_formHodgeStar]
      rw [heq]; exact hω ν hν
  rw [formIntegral_invHodgeStar_wedge_eq_inner, formL2Inner_formL2Proj U hX hω' hμ,
    ← formIntegral_wedge_eq_formL2Inner_hodgeStar]

/-- **Projector Removal Lemma**: for an $L^2$-admissible subspace `X` of `l`-forms, a `k`-form
`ω` pairing integrably with `X`, and `μ ∈ X`, `⋆⁻¹(P_X(⋆ω))` satisfies both Hodge transposition
and projector removal inside `∫_U (·) ∧ μ`. -/
theorem formIntegral_invHodgeStar_formL2Proj_wedge
    (hkl : k + l = Module.finrank ℝ V) (hlk : l + k = Module.finrank ℝ V)
    (hX : IsL2Admissible U X) {ω : DiffForm V k}
    (hω : ∀ ν ∈ X, IntegrableOn (fun x ↦ topFormCoeff o hkl (DiffForm.wedge ω ν x)) U volume)
    {μ : DiffForm V l} (hμ : μ ∈ X) :
    formIntegral o U hkl (DiffForm.wedge
          (DiffForm.invHodgeStar o hkl (formL2Proj U hX (DiffForm.hodgeStar o hkl ω)).val) μ) =
        formIntegral o U hlk (DiffForm.wedge μ
            (DiffForm.hodgeStar o hlk (formL2Proj U hX (DiffForm.hodgeStar o hkl ω)).val)) ∧
      formIntegral o U hkl (DiffForm.wedge
          (DiffForm.invHodgeStar o hkl (formL2Proj U hX (DiffForm.hodgeStar o hkl ω)).val) μ) =
        formIntegral o U hkl (DiffForm.wedge ω μ) :=
  ⟨formIntegral_invHodgeStar_formL2Proj_wedge_eq_wedge_hodgeStar o U hkl hlk hX ω μ,
    formIntegral_invHodgeStar_formL2Proj_wedge_eq_wedge o U hkl hX hω hμ⟩

/-- **Riesz Wedge Duality**: for an $L^2$-admissible subspace `Y` of `l`-forms, every functional
`L : Y →ₗ[ℝ] ℝ` is uniquely represented as `μ ↦ ∫_U ω ∧ μ` by `ω ∈ ⋆⁻¹(Y)`. -/
def rieszWedgeSolve (hkl : k + l = Module.finrank ℝ V) (hY : IsL2Admissible U Y) :
    (Y →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Y.map (DiffForm.invHodgeStarL o hkl).toLinearMap :=
  (formL2Riesz U hY).trans ((DiffForm.invHodgeStarL o hkl).submoduleMap Y)

theorem rieszWedgeSolve_def (hkl : k + l = Module.finrank ℝ V) (hY : IsL2Admissible U Y) :
    rieszWedgeSolve o U hkl hY =
      (formL2Riesz U hY).trans ((DiffForm.invHodgeStarL o hkl).submoduleMap Y) := (rfl)

theorem coe_rieszWedgeSolve (hkl : k + l = Module.finrank ℝ V)
    (hY : IsL2Admissible U Y) (L : Y →ₗ[ℝ] ℝ) :
    ((rieszWedgeSolve o U hkl hY L : Y.map (DiffForm.invHodgeStarL o hkl).toLinearMap) :
        DiffForm V k) =
      DiffForm.invHodgeStar o hkl (formL2Riesz U hY L : DiffForm V l) := (rfl)

@[simp] theorem formIntegral_rieszWedgeSolve_wedge (hkl : k + l = Module.finrank ℝ V)
    (hY : IsL2Admissible U Y) (L : Y →ₗ[ℝ] ℝ) (μ : Y) :
    formIntegral o U hkl (DiffForm.wedge (rieszWedgeSolve o U hkl hY L).val μ.val) = L μ := by
  rw [coe_rieszWedgeSolve, formIntegral_invHodgeStar_wedge_eq_inner, formL2Inner_formL2Riesz]

@[simp] theorem rieszWedgeSolve_symm_apply (hkl : k + l = Module.finrank ℝ V)
    (hY : IsL2Admissible U Y) (ω : Y.map (DiffForm.invHodgeStarL o hkl).toLinearMap) (μ : Y) :
    (rieszWedgeSolve o U hkl hY).symm ω μ = formIntegral o U hkl (DiffForm.wedge ω.val μ.val) := by
  have hω : ω.val =
      DiffForm.invHodgeStar o hkl (((DiffForm.invHodgeStarL o hkl).submoduleMap Y).symm ω).val :=
    (congrArg Subtype.val
      (LinearEquiv.apply_symm_apply ((DiffForm.invHodgeStarL o hkl).submoduleMap Y) ω)).symm
  rw [rieszWedgeSolve_def, LinearEquiv.symm_trans_apply, formL2Riesz_symm_apply]
  conv_rhs => rw [hω]
  rw [formIntegral_invHodgeStar_wedge_eq_inner]

/-- Uniqueness of the Riesz wedge duality solution in `⋆⁻¹(Y)`. -/
theorem eq_rieszWedgeSolve_of_forall_wedge (hkl : k + l = Module.finrank ℝ V)
    (hY : IsL2Admissible U Y) (L : Y →ₗ[ℝ] ℝ)
    {ω : Y.map (DiffForm.invHodgeStarL o hkl).toLinearMap}
    (hω : ∀ μ : Y, formIntegral o U hkl (DiffForm.wedge ω.val μ.val) = L μ) :
    ω = rieszWedgeSolve o U hkl hY L := by
  apply (rieszWedgeSolve o U hkl hY).symm.injective
  rw [LinearEquiv.symm_apply_apply]; ext μ; rw [rieszWedgeSolve_symm_apply, hω μ]

end ProjectorAndDuality

end Integration

/-! ### Section 4: 2D and 3D Euclidean Hodge star formulas and non-vacuity witnesses -/

section EuclideanExamples

open scoped EuclideanSpace

/-- The standard orientation on `EuclideanSpace ℝ (Fin d)`. -/
def stdOrientation (d : ℕ) : Orientation ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation

theorem stdOrientation_def (d : ℕ) :
    stdOrientation d = (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation := (rfl)

private theorem stdOrientation_volumeForm_apply {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    (stdOrientation d).volumeForm v = (Matrix.of fun i j : Fin d ↦ (v j) i).det := by
  rw [(stdOrientation d).volumeForm_robust (EuclideanSpace.basisFun (Fin d) ℝ) rfl,
    Module.Basis.det_apply]; congr 1

private theorem map_basis_sum_one {d : ℕ} (α : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    α ![v] = ∑ i : Fin d, v i * α ![EuclideanSpace.basisFun (Fin d) ℝ i] := by
  have hv : (![v] : Fin 1 → _) = Function.update ![v] 0
      (∑ i : Fin d, v i • EuclideanSpace.basisFun (Fin d) ℝ i) := by
    funext j; rw [Subsingleton.elim j 0, Function.update_self, Matrix.cons_val_zero]
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_lhs => rw [hv]
  change α.toContinuousMultilinearMap.toMultilinearMap _ = _
  rw [MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MultilinearMap.map_update_smul, smul_eq_mul]
  have hu : Function.update ![v] 0 (EuclideanSpace.basisFun (Fin d) ℝ i) =
      ![EuclideanSpace.basisFun (Fin d) ℝ i] := by funext j; rw [Subsingleton.elim j 0]; simp
  change v i * α _ = _; rw [hu]

private theorem alternatingForm_one_eq_sum {d : ℕ}
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) :
    α = ∑ i : Fin d, α ![EuclideanSpace.basisFun (Fin d) ℝ i] •
      alternatingFormEquiv (EuclideanSpace ℝ (Fin d)) 1
        (exteriorPower.ιMulti ℝ 1 ![EuclideanSpace.basisFun (Fin d) ℝ i]) := by
  ext v; have hv : v = ![v 0] := by funext j; rw [Subsingleton.elim j 0]; rfl
  rw [hv, map_basis_sum_one, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, alternatingFormEquiv_ιMulti_apply,
    Matrix.det_unique, Matrix.of_apply, smul_eq_mul, Subsingleton.elim (default : Fin 1) 0,
    Matrix.cons_val_zero, Matrix.cons_val_zero, EuclideanSpace.basisFun_inner, mul_comm]

/-- Explicit 2D Hodge star on `1`-forms: `(⋆α)(v) = α(e₀) v₁ - α(e₁) v₀`. -/
theorem formHodgeStar_euclideanTwo_apply
    (h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    (α : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (stdOrientation 2).formHodgeStar h11 α ![v] =
      α ![EuclideanSpace.basisFun (Fin 2) ℝ 0] * v 1 -
        α ![EuclideanSpace.basisFun (Fin 2) ℝ 1] * v 0 := by
  have happ : ∀ a : EuclideanSpace ℝ (Fin 2), Fin.append ![a] ![v] = ![a, v] := fun a ↦ by
    funext i; fin_cases i <;> rfl
  conv_lhs => rw [alternatingForm_one_eq_sum α]
  rw [map_sum, sum_apply, Fin.sum_univ_two]
  simp only [map_smul, smul_apply, smul_eq_mul,
    Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, stdOrientation_volumeForm_apply,
    Matrix.det_fin_two, Matrix.of_apply, Function.comp_apply, Fin.cast_refl, id_eq, happ,
    EuclideanSpace.basisFun_apply]
  simp; ring

/-- Explicit 2D inverse Hodge star on `1`-forms: `(⋆⁻¹ α)(v) = α(e₁) v₀ - α(e₀) v₁`. -/
theorem invFormHodgeStar_euclideanTwo_apply
    (h11 : 1 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    (α : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    invFormHodgeStar (stdOrientation 2) h11 α ![v] =
      α ![EuclideanSpace.basisFun (Fin 2) ℝ 1] * v 0 -
        α ![EuclideanSpace.basisFun (Fin 2) ℝ 0] * v 1 := by
  rw [invFormHodgeStar_eq_smul_formHodgeStar, smul_apply,
    formHodgeStar_euclideanTwo_apply h11 α v]; simp [smul_eq_mul]

/-- Explicit 3D Hodge star on `1`-forms (vector-proxy flux pairing `⟨a, u × v⟩`). -/
theorem formHodgeStar_euclideanThree_one_apply
    (h12 : 1 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    (stdOrientation 3).formHodgeStar h12 α ![u, v] =
      α ![EuclideanSpace.basisFun (Fin 3) ℝ 0] * (u 1 * v 2 - u 2 * v 1) +
      α ![EuclideanSpace.basisFun (Fin 3) ℝ 1] * (u 2 * v 0 - u 0 * v 2) +
      α ![EuclideanSpace.basisFun (Fin 3) ℝ 2] * (u 0 * v 1 - u 1 * v 0) := by
  have happ : ∀ a : EuclideanSpace ℝ (Fin 3), Fin.append ![a] ![u, v] = ![a, u, v] := fun a ↦ by
    funext i; fin_cases i <;> rfl
  conv_lhs => rw [alternatingForm_one_eq_sum α]
  rw [map_sum, sum_apply, Fin.sum_univ_three]
  simp only [map_smul, smul_apply, smul_eq_mul,
    Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, stdOrientation_volumeForm_apply,
    Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, Fin.cast_refl, id_eq, happ,
    EuclideanSpace.basisFun_apply]
  simp; ring

/-- Explicit 3D Hodge star on `2`-forms:
`(⋆β)(v) = β(e₁, e₂) v₀ + β(e₂, e₀) v₁ + β(e₀, e₁) v₂`. -/
theorem formHodgeStar_euclideanThree_two_apply
    (h21 : 2 + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    (β : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (stdOrientation 3).formHodgeStar h21 β ![v] =
      β ![EuclideanSpace.basisFun (Fin 3) ℝ 1, EuclideanSpace.basisFun (Fin 3) ℝ 2] * v 0 +
      β ![EuclideanSpace.basisFun (Fin 3) ℝ 2, EuclideanSpace.basisFun (Fin 3) ℝ 0] * v 1 +
      β ![EuclideanSpace.basisFun (Fin 3) ℝ 0, EuclideanSpace.basisFun (Fin 3) ℝ 1] * v 2 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have h12 : 1 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by omega
  have hcoord : ∀ (i j k : Fin 3),
      (∀ u w : EuclideanSpace ℝ (Fin 3),
        (stdOrientation 3).volumeForm ![e i, u, w] = u j * w k - u k * w j) →
      (stdOrientation 3).formHodgeStar h21 β ![e i] = β ![e j, e k] := fun i j k hvol ↦ by
    have hstar : (stdOrientation 3).formHodgeStar h12
        (alternatingFormEquiv (EuclideanSpace ℝ (Fin 3)) 1 (exteriorPower.ιMulti ℝ 1 ![e i])) =
        alternatingFormEquiv (EuclideanSpace ℝ (Fin 3)) 2
          (exteriorPower.ιMulti ℝ 2 ![e j, e k]) := by
      ext x
      have hx : x = ![x 0, x 1] := by funext t; fin_cases t <;> rfl
      have happ : Fin.append ![e i] ![x 0, x 1] = ![e i, x 0, x 1] := by
        funext t; fin_cases t <;> rfl
      rw [hx, Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply,
        alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two]
      simp only [Fin.cast_refl, happ, Function.comp_id, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, e, EuclideanSpace.basisFun_inner]
      exact hvol (x 0) (x 1)
    have h1 : (stdOrientation 3).formHodgeStar h21 β ![e i] =
        alternatingFormInner (EuclideanSpace ℝ (Fin 3)) 1 ((stdOrientation 3).formHodgeStar h21 β)
          (alternatingFormEquiv (EuclideanSpace ℝ (Fin 3)) 1
            (exteriorPower.ιMulti ℝ 1 ![e i])) := by
      rw [alternatingFormInner_apply, LinearEquiv.symm_apply_apply,
        inner_alternatingFormEquiv_symm_ιMulti]
    rw [h1, ← (stdOrientation 3).alternatingFormInner_formHodgeStar h12,
      (stdOrientation 3).formHodgeStar_formHodgeStar h21 h12, hstar]
    simp [alternatingFormInner_apply]
  have h0 : (stdOrientation 3).formHodgeStar h21 β ![e 0] = β ![e 1, e 2] :=
    hcoord 0 1 2 fun u w ↦ by
      simp [stdOrientation_volumeForm_apply, Matrix.det_fin_three, e, EuclideanSpace.basisFun_apply]
      ring
  have h1 : (stdOrientation 3).formHodgeStar h21 β ![e 1] = β ![e 2, e 0] :=
    hcoord 1 2 0 fun u w ↦ by
      simp [stdOrientation_volumeForm_apply, Matrix.det_fin_three, e, EuclideanSpace.basisFun_apply]
      ring
  have h2 : (stdOrientation 3).formHodgeStar h21 β ![e 2] = β ![e 0, e 1] :=
    hcoord 2 0 1 fun u w ↦ by
      simp [stdOrientation_volumeForm_apply, Matrix.det_fin_three, e, EuclideanSpace.basisFun_apply]
      ring
  rw [map_basis_sum_one, Fin.sum_univ_three]
  dsimp only [e] at h0 h1 h2; rw [h0, h1, h2]; ring

end EuclideanExamples

section Witnesses

private def unitConstZeroForm : DiffForm ℝ 0 :=
  fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) 1

private theorem unitConstZeroForm_ne_zero : unitConstZeroForm ≠ 0 := fun h ↦ by
  have h1 : (1 : ℝ) = 0 := by
    simpa [unitConstZeroForm] using congrArg (fun f : DiffForm ℝ 0 ↦ f 0 Fin.elim0) h
  norm_num at h1

private theorem alternatingFormInner_smul_unitConstZeroForm (a b x : ℝ) :
    alternatingFormInner ℝ 0 ((a • unitConstZeroForm) x) ((b • unitConstZeroForm) x) = a * b := by
  have h1 : ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) 1 =
      alternatingFormEquiv ℝ 0 (exteriorPower.ιMulti ℝ 0 Fin.elim0) := by
    ext; simp [exteriorPower.inner_ιMulti_ιMulti]
  simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, unitConstZeroForm, h1,
    alternatingFormInner_alternatingFormEquiv, exteriorPower.inner_ιMulti_ιMulti]
  simp [mul_comm]

private theorem formL2Inner_smul_unitConstZeroForm (a b : ℝ) :
    formL2Inner (Set.Ioo (0 : ℝ) 1) 0 (a • unitConstZeroForm) (b • unitConstZeroForm) = a * b := by
  simp_rw [formL2Inner_def, alternatingFormInner_smul_unitConstZeroForm, setIntegral_const]
  simp [Measure.real]

private theorem isL2Admissible_unitConstZeroForm :
    IsL2Admissible (Set.Ioo (0 : ℝ) 1) (ℝ ∙ unitConstZeroForm) where
  finiteDimensional := inferInstance
  integrableOn := by
    rintro ω hω μ hμ
    rcases Submodule.mem_span_singleton.1 hω with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.1 hμ with ⟨b, rfl⟩
    simp_rw [alternatingFormInner_smul_unitConstZeroForm]; exact integrableOn_const (by simp)
  eq_zero_of_inner_self_eq_zero := by
    rintro ω hω h0; rcases Submodule.mem_span_singleton.1 hω with ⟨a, rfl⟩
    rw [formL2Inner_smul_unitConstZeroForm] at h0; rw [mul_self_eq_zero.1 h0, zero_smul]

/-- Non-vacuity witness: the nontrivial `1`-dimensional subspace of constant `0`-forms on `ℝ`
is $L^2$-admissible on `(0, 1)`. -/
theorem exists_nontrivial_isL2Admissible :
    ∃ X : Submodule ℝ (DiffForm ℝ 0), Nontrivial X ∧ IsL2Admissible (Set.Ioo (0 : ℝ) 1) X :=
  ⟨ℝ ∙ unitConstZeroForm,
    ⟨⟨0, Submodule.zero_mem _⟩, ⟨unitConstZeroForm, Submodule.subset_span rfl⟩,
      fun h ↦ unitConstZeroForm_ne_zero (congrArg Subtype.val h).symm⟩,
    isL2Admissible_unitConstZeroForm⟩

/-- Non-tautology witness: a `1`-dimensional subspace supported at `{0}` is not $L^2$-admissible
on `(0, 1)`. -/
theorem exists_not_isL2Admissible :
    ∃ X : Submodule ℝ (DiffForm ℝ 0), ¬ IsL2Admissible (Set.Ioo (0 : ℝ) 1) X := by
  let ω₀ : DiffForm ℝ 0 :=
    Set.indicator ({0} : Set ℝ) (fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) 1)
  refine ⟨ℝ ∙ ω₀, fun hX ↦ ?_⟩
  have hzero : formL2Inner (Set.Ioo (0 : ℝ) 1) 0 ω₀ ω₀ = 0 := by
    rw [formL2Inner_def]; refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [ω₀, Pi.single_eq_of_ne (ne_of_gt hx.1)]
  have h1 : (1 : ℝ) = 0 := by
    simpa [ω₀] using congrArg (fun f : DiffForm ℝ 0 ↦ f 0 Fin.elim0)
      (hX.eq_zero_of_inner_self_eq_zero ω₀ (Submodule.subset_span rfl) hzero)
  norm_num at h1

/-- Active witness exercising both `formL2Proj` and `rieszWedgeSolve` nontrivially on `(0, 1)`. -/
theorem exists_nontrivial_formL2Proj_and_rieszWedgeSolve :
    have : Fact (Module.finrank ℝ ℝ = 1) := ⟨Module.finrank_self ℝ⟩
    ∃ (X : Submodule ℝ (DiffForm ℝ 0)) (hX : IsL2Admissible (Set.Ioo (0 : ℝ) 1) X)
      (ω : DiffForm ℝ 0) (L : X →ₗ[ℝ] ℝ) (o : Orientation ℝ ℝ (Fin 1))
      (h10 : 1 + 0 = Module.finrank ℝ ℝ),
      (formL2Proj (Set.Ioo (0 : ℝ) 1) hX ω : DiffForm ℝ 0) ≠ 0 ∧
      (rieszWedgeSolve o (Set.Ioo (0 : ℝ) 1) h10 hX L : DiffForm ℝ 1) ≠ 0 := by
  have : Fact (Module.finrank ℝ ℝ = 1) := ⟨Module.finrank_self ℝ⟩
  have hmem : unitConstZeroForm ∈ (ℝ ∙ unitConstZeroForm) := Submodule.subset_span rfl
  let u : (ℝ ∙ unitConstZeroForm) := ⟨unitConstZeroForm, hmem⟩
  let L := formL2Gram (Set.Ioo (0 : ℝ) 1) isL2Admissible_unitConstZeroForm u
  let o : Orientation ℝ ℝ (Fin 1) := (Module.Basis.singleton (Fin 1) ℝ).orientation
  have h10 : 1 + 0 = Module.finrank ℝ ℝ := by simp
  refine ⟨ℝ ∙ unitConstZeroForm, isL2Admissible_unitConstZeroForm, unitConstZeroForm, L, o, h10,
    ?_, ?_⟩
  · rw [formL2Proj_eq_self_of_mem (Set.Ioo (0 : ℝ) 1) isL2Admissible_unitConstZeroForm hmem]
    exact unitConstZeroForm_ne_zero
  · intro h0
    have hpair := formIntegral_rieszWedgeSolve_wedge o (Set.Ioo (0 : ℝ) 1) h10
      isL2Admissible_unitConstZeroForm L u
    rw [h0, DiffForm.wedge_zero_left, formIntegral_zero] at hpair
    have hLu : L u = 1 := by
      simpa only [L, u, formL2Gram_apply, one_smul, mul_one] using
        formL2Inner_smul_unitConstZeroForm 1 1
    rw [hLu] at hpair; norm_num at hpair

end Witnesses

end ExteriorCalculus
