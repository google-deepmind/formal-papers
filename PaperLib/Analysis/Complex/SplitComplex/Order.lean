/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SplitComplex.Basic
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Order, Dedekind Completeness, Hyperbolic Modulus, and Series on Real Split-Complex Numbers

This module equips the real split-complex algebra `SplitComplex ℝ := QuadraticAlgebra ℝ 1 0` with
its canonical idempotent-cone order structure and Dedekind-complete lattice calculus:

1. **Idempotent coordinates (`idempPlus`, `idempMinus`, `idempEquiv`)**: ordered with the
   `ePlus = (1 + ω)/2` coordinate first and `eMinus = (1 - ω)/2` second, matching
   `PaperLib.SplitComplex.eq_idempPlus_smul_ePlus_add_idempMinus_smul_eMinus`, together with the
   idempotent supremum norm `idempMaxNorm` and Euclidean norm comparisons.
2. **Scoped partial order, lattice, and cones (`scoped[PaperLib.SplitComplexOrder]`)**: because
   `SplitComplex` is an `abbrev` for `QuadraticAlgebra`, order and lattice instances are strictly
   scoped inside `PaperLib.SplitComplexOrder` (`PartialOrder`, `Lattice`, `IsOrderedAddMonoid`,
   `IsOrderedRing`, and strict componentwise dominance `≺`), avoiding orphan global instances on
   `QuadraticAlgebra`.
3. **Hyperbolic modulus (`habs`) and $\mathbb{D}$-boundedness (`IsDBounded`)**: lattice modulus
   `|α|_k = α ⊔ (-α)`, norm preservation `‖habs α‖ = ‖α‖`, and characterization of
   $\mathbb{D}$-bounded sets.
4. **Topological closure, Dedekind completeness (`hSup`, `hInf`), and series**: order-closedness,
   positive scaling of suprema and infima, antitone `Ring.inverse` on strictly positive scalars,
   coordinatewise convergence, dyadic geometric summation, and zero-divisor-safe `pseudoInv`.

## Main declarations

* `PaperLib.SplitComplex.idempPlus`, `PaperLib.SplitComplex.idempMinus`,
  `PaperLib.SplitComplex.idempEquiv`, `PaperLib.SplitComplex.idempEquivCLE`,
  `PaperLib.SplitComplex.idempMaxNorm`: idempotent coordinates and sup-norm.
* `PaperLib.SplitComplex.instPartialOrderReal`, `PaperLib.SplitComplex.instLatticeReal`,
  `PaperLib.SplitComplex.instIsOrderedAddMonoidReal`,
  `PaperLib.SplitComplex.instIsOrderedRingReal`, `PaperLib.SplitComplex.strictLt`,
  `PaperLib.SplitComplex.strictLt_iff_sub_strictPos`, `PaperLib.SplitComplex.strictPos_smul_iff`,
  `PaperLib.SplitComplex.not_strictPos_ePlus`, `PaperLib.SplitComplex.not_strictPos_eMinus`:
  scoped componentwise order, lattice, and strict dominance `≺`.
* `PaperLib.SplitComplex.habs`, `PaperLib.SplitComplex.IsDBoundedAbove`,
  `PaperLib.SplitComplex.IsDBoundedBelow`, `PaperLib.SplitComplex.IsDBounded`: hyperbolic modulus
  and $\mathbb{D}$-boundedness.
* `PaperLib.SplitComplex.hSup`, `PaperLib.SplitComplex.hInf`,
  `PaperLib.SplitComplex.ringInverse_eq_of_isUnit`, `PaperLib.SplitComplex.strictPos_ringInverse`,
  `PaperLib.SplitComplex.ringInverse_anti_of_strictPos`: Dedekind suprema/infima and antitone
  inversion on the strictly positive cone.
* `PaperLib.SplitComplex.hasSum_iff_idemp`, `PaperLib.SplitComplex.summable_iff_idemp`,
  `PaperLib.SplitComplex.hasSum_dyadic`, `PaperLib.SplitComplex.pseudoInv`: series comparison,
  dyadic series, and zero-divisor-safe idempotent pseudoinverse.

## References

* Akshay S. Rane, Mandar Thatte, *Zabreiko's Lemma with Bicomplex and hyperbolic scalars and its
  applications*, arXiv:2402.06631 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.SplitComplex

open _root_.SplitComplex
open Filter Topology
open scoped QuadraticAlgebra

/-! ### 1. Idempotent coordinates and maximum norm -/

/-- First (positive-idempotent `ePlus`) coordinate `α.re + α.im` of `α : SplitComplex ℝ`. -/
def idempPlus (α : SplitComplex ℝ) : ℝ := α.re + α.im

/-- Second (negative-idempotent `eMinus`) coordinate `α.re - α.im` of `α : SplitComplex ℝ`. -/
def idempMinus (α : SplitComplex ℝ) : ℝ := α.re - α.im

lemma idempPlus_def (α : SplitComplex ℝ) : idempPlus α = α.re + α.im := by rfl

lemma idempMinus_def (α : SplitComplex ℝ) : idempMinus α = α.re - α.im := by rfl

@[simp, grind =] lemma idempPlus_mk (x y : ℝ) :
    idempPlus (⟨x, y⟩ : SplitComplex ℝ) = x + y := by rfl

@[simp, grind =] lemma idempMinus_mk (x y : ℝ) :
    idempMinus (⟨x, y⟩ : SplitComplex ℝ) = x - y := by rfl

@[simp] lemma idempPlus_zero : idempPlus (0 : SplitComplex ℝ) = 0 := by simp [idempPlus_def]

@[simp] lemma idempMinus_zero : idempMinus (0 : SplitComplex ℝ) = 0 := by simp [idempMinus_def]

@[simp] lemma idempPlus_one : idempPlus (1 : SplitComplex ℝ) = 1 := by simp [idempPlus_def]

@[simp] lemma idempMinus_one : idempMinus (1 : SplitComplex ℝ) = 1 := by simp [idempMinus_def]

@[simp] lemma idempPlus_add (a b : SplitComplex ℝ) :
    idempPlus (a + b) = idempPlus a + idempPlus b := by simp [idempPlus_def]; ring

@[simp] lemma idempMinus_add (a b : SplitComplex ℝ) :
    idempMinus (a + b) = idempMinus a + idempMinus b := by simp [idempMinus_def]; ring

@[simp] lemma idempPlus_neg (a : SplitComplex ℝ) : idempPlus (-a) = -idempPlus a := by
  simp [idempPlus_def]; ring

@[simp] lemma idempMinus_neg (a : SplitComplex ℝ) : idempMinus (-a) = -idempMinus a := by
  simp [idempMinus_def]; ring

@[simp] lemma idempPlus_sub (a b : SplitComplex ℝ) :
    idempPlus (a - b) = idempPlus a - idempPlus b := by simp [idempPlus_def]; ring

@[simp] lemma idempMinus_sub (a b : SplitComplex ℝ) :
    idempMinus (a - b) = idempMinus a - idempMinus b := by simp [idempMinus_def]; ring

@[simp] lemma idempPlus_mul (a b : SplitComplex ℝ) :
    idempPlus (a * b) = idempPlus a * idempPlus b := by simp [idempPlus_def]; ring

@[simp] lemma idempMinus_mul (a b : SplitComplex ℝ) :
    idempMinus (a * b) = idempMinus a * idempMinus b := by simp [idempMinus_def]; ring

@[simp] lemma idempPlus_pow (a : SplitComplex ℝ) (n : ℕ) :
    idempPlus (a ^ n) = idempPlus a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp] lemma idempMinus_pow (a : SplitComplex ℝ) (n : ℕ) :
    idempMinus (a ^ n) = idempMinus a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp] lemma idempPlus_smul (r : ℝ) (a : SplitComplex ℝ) :
    idempPlus (r • a) = r * idempPlus a := by simp [idempPlus_def]; ring

@[simp] lemma idempMinus_smul (r : ℝ) (a : SplitComplex ℝ) :
    idempMinus (r • a) = r * idempMinus a := by simp [idempMinus_def]; ring

@[simp] lemma idempPlus_algebraMap (r : ℝ) :
    idempPlus (algebraMap ℝ (SplitComplex ℝ) r) = r := by simp [idempPlus_def]

@[simp] lemma idempMinus_algebraMap (r : ℝ) :
    idempMinus (algebraMap ℝ (SplitComplex ℝ) r) = r := by simp [idempMinus_def]

@[simp] lemma idempPlus_natCast (n : ℕ) : idempPlus (n : SplitComplex ℝ) = n := by
  simpa using idempPlus_algebraMap (n : ℝ)

@[simp] lemma idempMinus_natCast (n : ℕ) : idempMinus (n : SplitComplex ℝ) = n := by
  simpa using idempMinus_algebraMap (n : ℝ)

@[simp] lemma idempPlus_intCast (n : ℤ) : idempPlus (n : SplitComplex ℝ) = n := by
  simpa using idempPlus_algebraMap (n : ℝ)

@[simp] lemma idempMinus_intCast (n : ℤ) : idempMinus (n : SplitComplex ℝ) = n := by
  simpa using idempMinus_algebraMap (n : ℝ)

@[simp] lemma idempPlus_star (a : SplitComplex ℝ) : idempPlus (star a) = idempMinus a := by
  simp [idempPlus_def, idempMinus_def]; ring

@[simp] lemma idempMinus_star (a : SplitComplex ℝ) : idempMinus (star a) = idempPlus a := by
  simp [idempPlus_def, idempMinus_def]

@[simp] lemma idempPlus_ePlus : idempPlus (ePlus : SplitComplex ℝ) = 1 := by
  simp [idempPlus_def]; norm_num

@[simp] lemma idempMinus_ePlus : idempMinus (ePlus : SplitComplex ℝ) = 0 := by
  simp [idempMinus_def]

@[simp] lemma idempPlus_eMinus : idempPlus (eMinus : SplitComplex ℝ) = 0 := by
  simp [idempPlus_def]

@[simp] lemma idempMinus_eMinus : idempMinus (eMinus : SplitComplex ℝ) = 1 := by
  simp [idempMinus_def]; norm_num

@[simp] lemma idempPlus_omega :
    idempPlus (QuadraticAlgebra.omega : SplitComplex ℝ) = 1 := by
  rw [idempPlus_def]; simp

@[simp] lemma idempMinus_omega :
    idempMinus (QuadraticAlgebra.omega : SplitComplex ℝ) = -1 := by
  rw [idempMinus_def]; simp

/-- `ℝ`-algebra isomorphism `SplitComplex ℝ ≃ₐ[ℝ] ℝ × ℝ` sending `α ↦ (idempPlus α, idempMinus α)`
with `ePlus ↦ (1, 0)` and `eMinus ↦ (0, 1)`. -/
def idempEquiv : SplitComplex ℝ ≃ₐ[ℝ] ℝ × ℝ where
  toFun α := (idempPlus α, idempMinus α)
  invFun p := ⟨(p.1 + p.2) / 2, (p.1 - p.2) / 2⟩
  left_inv α := by ext <;> simp [idempPlus_def, idempMinus_def]
  right_inv p := by ext <;> simp [idempPlus_def, idempMinus_def] <;> ring
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] lemma idempEquiv_apply (α : SplitComplex ℝ) :
    idempEquiv α = (idempPlus α, idempMinus α) := by rfl

@[simp, grind =] lemma idempEquiv_symm_apply (p : ℝ × ℝ) :
    idempEquiv.symm p = ⟨(p.1 + p.2) / 2, (p.1 - p.2) / 2⟩ := by rfl

/-- Continuous `ℝ`-linear equivalence `SplitComplex ℝ ≃L[ℝ] ℝ × ℝ` via `idempEquiv`. -/
def idempEquivCLE : SplitComplex ℝ ≃L[ℝ] ℝ × ℝ :=
  toNullCoordsCLE.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

lemma idempEquivCLE_def :
    idempEquivCLE = toNullCoordsCLE.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) := by rfl

@[simp, grind =] lemma idempEquivCLE_apply (α : SplitComplex ℝ) :
    idempEquivCLE α = (idempPlus α, idempMinus α) := by rfl

@[simp, grind =] lemma idempEquivCLE_symm_apply (p : ℝ × ℝ) :
    idempEquivCLE.symm p = ⟨(p.1 + p.2) / 2, (p.1 - p.2) / 2⟩ := by
  ext <;> simp [idempEquivCLE_def]

@[continuity, fun_prop]
lemma continuous_idempPlus : Continuous idempPlus :=
  continuous_fst.comp idempEquivCLE.continuous

@[continuity, fun_prop]
lemma continuous_idempMinus : Continuous idempMinus :=
  continuous_snd.comp idempEquivCLE.continuous

/-- Idempotent coordinate extensionality for `SplitComplex ℝ`. -/
theorem ext_idempotent {α γ : SplitComplex ℝ} (h₁ : idempPlus α = idempPlus γ)
    (h₂ : idempMinus α = idempMinus γ) : α = γ :=
  idempEquiv.injective (Prod.ext (by simpa using h₁) (by simpa using h₂))

lemma ePlus_ne_zero : (ePlus : SplitComplex ℝ) ≠ 0 := fun h ↦ by
  have h0 := congrArg idempPlus h
  simp at h0

lemma eMinus_ne_zero : (eMinus : SplitComplex ℝ) ≠ 0 := fun h ↦ by
  have h0 := congrArg idempMinus h
  simp at h0

/-- Peirce expansion of `α : SplitComplex ℝ` with `ePlus` first:
`α = idempPlus α • ePlus + idempMinus α • eMinus`. -/
theorem eq_idempPlus_smul_ePlus_add_idempMinus_smul_eMinus (α : SplitComplex ℝ) :
    α = idempPlus α • ePlus + idempMinus α • eMinus :=
  ext_idempotent (by simp) (by simp)

/-- Unique idempotent expansion in `SplitComplex ℝ`. -/
theorem exists_unique_idempotent (α : SplitComplex ℝ) :
    ∃! p : ℝ × ℝ, α = p.1 • ePlus + p.2 • eMinus := by
  refine ⟨(idempPlus α, idempMinus α), eq_idempPlus_smul_ePlus_add_idempMinus_smul_eMinus α, ?_⟩
  rintro ⟨a, b⟩ h
  exact Prod.ext (by simpa using congrArg idempPlus h.symm)
    (by simpa using congrArg idempMinus h.symm)

/-- Unit criterion in `SplitComplex ℝ`: `IsUnit α ↔ idempPlus α ≠ 0 ∧ idempMinus α ≠ 0`. -/
theorem isUnit_iff_idemp (α : SplitComplex ℝ) :
    IsUnit α ↔ idempPlus α ≠ 0 ∧ idempMinus α ≠ 0 := by
  rw [isUnit_iff_sub_and_add_isUnit, isUnit_iff_ne_zero, isUnit_iff_ne_zero, and_comm]
  rfl

/-- Non-invertible elements of `SplitComplex ℝ` form the null lines `ℝ • ePlus ∪ ℝ • eMinus`. -/
theorem non_isUnit_iff_null_lines (α : SplitComplex ℝ) :
    ¬IsUnit α ↔ (∃ r : ℝ, α = r • ePlus) ∨ (∃ r : ℝ, α = r • eMinus) := by
  rw [isUnit_iff_idemp, not_and_or, not_ne_iff, not_ne_iff]
  constructor
  · rintro (h₁ | h₂)
    · exact Or.inr ⟨idempMinus α, ext_idempotent (by simp [h₁]) (by simp)⟩
    · exact Or.inl ⟨idempPlus α, ext_idempotent (by simp) (by simp [h₂])⟩
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)

/-- Every nonzero non-unit in `SplitComplex ℝ` is a zero divisor. -/
theorem exists_mul_eq_zero_of_ne_zero_of_not_isUnit {α : SplitComplex ℝ}
    (hne : α ≠ 0) (hnu : ¬IsUnit α) : ∃ γ : SplitComplex ℝ, γ ≠ 0 ∧ α * γ = 0 := by
  have _ := hne
  rcases (non_isUnit_iff_null_lines α).mp hnu with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨eMinus, eMinus_ne_zero, ext_idempotent (by simp) (by simp)⟩
  · exact ⟨ePlus, ePlus_ne_zero, ext_idempotent (by simp) (by simp)⟩

/-- Idempotent supremum norm `max |idempPlus α| |idempMinus α|` on `SplitComplex ℝ`. -/
def idempMaxNorm (α : SplitComplex ℝ) : ℝ :=
  max |idempPlus α| |idempMinus α|

lemma idempMaxNorm_def (α : SplitComplex ℝ) :
    idempMaxNorm α = max |idempPlus α| |idempMinus α| := by rfl

@[simp] lemma idempMaxNorm_nonneg (α : SplitComplex ℝ) : 0 ≤ idempMaxNorm α :=
  le_max_of_le_left (abs_nonneg _)

@[simp] lemma idempMaxNorm_zero : idempMaxNorm 0 = 0 := by simp [idempMaxNorm_def]

@[simp] lemma idempMaxNorm_one : idempMaxNorm 1 = 1 := by simp [idempMaxNorm_def]

@[simp] lemma idempMaxNorm_neg (α : SplitComplex ℝ) : idempMaxNorm (-α) = idempMaxNorm α := by
  simp [idempMaxNorm_def]

@[simp] lemma idempMaxNorm_algebraMap (r : ℝ) :
    idempMaxNorm (algebraMap ℝ (SplitComplex ℝ) r) = |r| := by
  simp [idempMaxNorm_def]

@[simp] lemma idempMaxNorm_smul (r : ℝ) (α : SplitComplex ℝ) :
    idempMaxNorm (r • α) = |r| * idempMaxNorm α := by
  simp [idempMaxNorm_def, abs_mul, mul_max_of_nonneg]

lemma idempMaxNorm_eq_zero_iff {α : SplitComplex ℝ} : idempMaxNorm α = 0 ↔ α = 0 := by
  constructor
  · intro h
    have hle : idempMaxNorm α ≤ 0 := h.le
    rw [idempMaxNorm_def, max_le_iff] at hle
    exact ext_idempotent (by simpa using abs_nonpos_iff.mp hle.1)
      (by simpa using abs_nonpos_iff.mp hle.2)
  · rintro rfl; simp

lemma idempMaxNorm_mul_le (α γ : SplitComplex ℝ) :
    idempMaxNorm (α * γ) ≤ idempMaxNorm α * idempMaxNorm γ := by
  simp only [idempMaxNorm_def, idempPlus_mul, idempMinus_mul, abs_mul, max_le_iff]
  exact ⟨mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) (by positivity),
    mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)⟩

/-- Euclidean norm squared in idempotent coordinates:
`‖α‖ ^ 2 = (idempPlus α ^ 2 + idempMinus α ^ 2) / 2`. -/
theorem norm_sq_eq_idemp (α : SplitComplex ℝ) :
    ‖α‖ ^ 2 = (idempPlus α ^ 2 + idempMinus α ^ 2) / 2 := by
  rw [norm_sq_eq, idempPlus_def, idempMinus_def]
  ring

/-- Euclidean norm formula in idempotent coordinates:
`‖α‖ = √((idempPlus α ^ 2 + idempMinus α ^ 2) / 2)`. -/
theorem norm_eq_idemp (α : SplitComplex ℝ) :
    ‖α‖ = √((idempPlus α ^ 2 + idempMinus α ^ 2) / 2) := by
  rw [← norm_sq_eq_idemp, Real.sqrt_sq (norm_nonneg α)]

/-- Lower norm comparison: `‖α‖ ≤ idempMaxNorm α`. -/
theorem norm_le_idempMaxNorm (α : SplitComplex ℝ) : ‖α‖ ≤ idempMaxNorm α := by
  rw [norm_eq_idemp, idempMaxNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨le_max_of_le_left (abs_nonneg _), ?_⟩
  have h1 : idempPlus α ^ 2 ≤ (max |idempPlus α| |idempMinus α|) ^ 2 := by
    rw [← sq_abs (idempPlus α)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h2 : idempMinus α ^ 2 ≤ (max |idempPlus α| |idempMinus α|) ^ 2 := by
    rw [← sq_abs (idempMinus α)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  linarith

/-- Upper norm comparison: `idempMaxNorm α ≤ √2 * ‖α‖`. -/
theorem idempMaxNorm_le_sqrt_two_mul_norm (α : SplitComplex ℝ) : idempMaxNorm α ≤ √2 * ‖α‖ := by
  rw [idempMaxNorm_def, norm_eq_idemp, ← Real.sqrt_mul (by norm_num)]
  refine max_le ?_ ?_
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (idempMinus α)])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (idempPlus α)])

theorem abs_idempPlus_le_sqrt_two_mul_norm (α : SplitComplex ℝ) : |idempPlus α| ≤ √2 * ‖α‖ :=
  (le_max_left _ _).trans (idempMaxNorm_le_sqrt_two_mul_norm α)

theorem abs_idempMinus_le_sqrt_two_mul_norm (α : SplitComplex ℝ) : |idempMinus α| ≤ √2 * ‖α‖ :=
  (le_max_right _ _).trans (idempMaxNorm_le_sqrt_two_mul_norm α)

/-! ### 2. Scoped componentwise partial order, lattice, and cones -/

/-- Scoped componentwise `PartialOrder` on `SplitComplex ℝ` induced by `idempEquiv`. -/
@[expose, instance_reducible]
def instPartialOrderReal : PartialOrder (SplitComplex ℝ) :=
  PartialOrder.lift idempEquiv idempEquiv.injective

scoped[PaperLib.SplitComplexOrder] attribute [instance] PaperLib.SplitComplex.instPartialOrderReal
open scoped PaperLib.SplitComplexOrder

theorem le_def {α γ : SplitComplex ℝ} :
    α ≤ γ ↔ idempPlus α ≤ idempPlus γ ∧ idempMinus α ≤ idempMinus γ := by
  change idempEquiv α ≤ idempEquiv γ ↔ _
  simp [Prod.le_def]

@[grind =] theorem le_iff_idemp {α γ : SplitComplex ℝ} :
    α ≤ γ ↔ idempPlus α ≤ idempPlus γ ∧ idempMinus α ≤ idempMinus γ :=
  le_def

theorem lt_def {α γ : SplitComplex ℝ} : α < γ ↔ α ≤ γ ∧ ¬(γ ≤ α) :=
  lt_iff_le_not_ge

/-- Scoped componentwise `Lattice` structure on `SplitComplex ℝ`. -/
@[expose, instance_reducible]
def instLatticeReal : Lattice (SplitComplex ℝ) where
  sup α γ :=
    (max (idempPlus α) (idempPlus γ)) • ePlus + (max (idempMinus α) (idempMinus γ)) • eMinus
  inf α γ :=
    (min (idempPlus α) (idempPlus γ)) • ePlus + (min (idempMinus α) (idempMinus γ)) • eMinus
  le_sup_left _ _ := le_def.mpr ⟨by simp, by simp⟩
  le_sup_right _ _ := le_def.mpr ⟨by simp, by simp⟩
  sup_le _ _ _ hα hγ := by
    rw [le_def] at hα hγ ⊢
    exact ⟨by simp [max_le hα.1 hγ.1], by simp [max_le hα.2 hγ.2]⟩
  inf_le_left _ _ := le_def.mpr ⟨by simp, by simp⟩
  inf_le_right _ _ := le_def.mpr ⟨by simp, by simp⟩
  le_inf _ _ _ hγ hδ := by
    rw [le_def] at hγ hδ ⊢
    exact ⟨by simp [le_min hγ.1 hδ.1], by simp [le_min hγ.2 hδ.2]⟩

/-- Scoped `IsOrderedAddMonoid` instance on `SplitComplex ℝ`. -/
theorem instIsOrderedAddMonoidReal : IsOrderedAddMonoid (SplitComplex ℝ) where
  add_le_add_left _ _ hab c := by
    rw [le_def] at hab ⊢
    exact ⟨by simpa using add_le_add_right hab.1 (idempPlus c),
      by simpa using add_le_add_right hab.2 (idempMinus c)⟩

/-- Scoped `IsOrderedRing` instance on `SplitComplex ℝ`. -/
theorem instIsOrderedRingReal : IsOrderedRing (SplitComplex ℝ) where
  add_le_add_left := instIsOrderedAddMonoidReal.add_le_add_left
  zero_le_one := by rw [le_def]; simp
  mul_le_mul_of_nonneg_left _ ha _ _ hbc := by
    rw [le_def] at ha hbc ⊢
    simp only [idempPlus_zero, idempMinus_zero] at ha
    exact ⟨by simpa using mul_le_mul_of_nonneg_left hbc.1 ha.1,
      by simpa using mul_le_mul_of_nonneg_left hbc.2 ha.2⟩
  mul_le_mul_of_nonneg_right _ ha _ _ hbc := by
    rw [le_def] at ha hbc ⊢
    simp only [idempPlus_zero, idempMinus_zero] at ha
    exact ⟨by simpa using mul_le_mul_of_nonneg_right hbc.1 ha.1,
      by simpa using mul_le_mul_of_nonneg_right hbc.2 ha.2⟩

scoped[PaperLib.SplitComplexOrder] attribute [instance]
  PaperLib.SplitComplex.instLatticeReal
  PaperLib.SplitComplex.instIsOrderedAddMonoidReal
  PaperLib.SplitComplex.instIsOrderedRingReal

@[simp] lemma idempPlus_sup (α γ : SplitComplex ℝ) :
    idempPlus (α ⊔ γ) = max (idempPlus α) (idempPlus γ) := by
  change idempPlus ((max (idempPlus α) (idempPlus γ)) • ePlus +
    (max (idempMinus α) (idempMinus γ)) • eMinus) = _
  simp

@[simp] lemma idempMinus_sup (α γ : SplitComplex ℝ) :
    idempMinus (α ⊔ γ) = max (idempMinus α) (idempMinus γ) := by
  change idempMinus ((max (idempPlus α) (idempPlus γ)) • ePlus +
    (max (idempMinus α) (idempMinus γ)) • eMinus) = _
  simp

@[simp] lemma idempPlus_inf (α γ : SplitComplex ℝ) :
    idempPlus (α ⊓ γ) = min (idempPlus α) (idempPlus γ) := by
  change idempPlus ((min (idempPlus α) (idempPlus γ)) • ePlus +
    (min (idempMinus α) (idempMinus γ)) • eMinus) = _
  simp

@[simp] lemma idempMinus_inf (α γ : SplitComplex ℝ) :
    idempMinus (α ⊓ γ) = min (idempMinus α) (idempMinus γ) := by
  change idempMinus ((min (idempPlus α) (idempPlus γ)) • ePlus +
    (min (idempMinus α) (idempMinus γ)) • eMinus) = _
  simp

/-- The partial order on `SplitComplex ℝ` is not total: `ePlus` and `eMinus` are incomparable. -/
theorem incomparable_ePlus_eMinus :
    ¬((ePlus : SplitComplex ℝ) ≤ eMinus) ∧ ¬((eMinus : SplitComplex ℝ) ≤ ePlus) := by
  rw [le_def, le_def]
  simp

@[grind =] theorem nonneg_iff {α : SplitComplex ℝ} :
    0 ≤ α ↔ 0 ≤ idempPlus α ∧ 0 ≤ idempMinus α := by
  rw [le_def]; simp

/-- Light-cone characterization of positive hyperbolic numbers: `0 ≤ α ↔ |α.im| ≤ α.re`. -/
theorem nonneg_iff_abs_im_le_re {α : SplitComplex ℝ} : 0 ≤ α ↔ |α.im| ≤ α.re := by
  rw [nonneg_iff, idempPlus_def, idempMinus_def, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

@[simp] lemma ePlus_nonneg : (0 : SplitComplex ℝ) ≤ ePlus := by simp [nonneg_iff]

@[simp] lemma eMinus_nonneg : (0 : SplitComplex ℝ) ≤ eMinus := by simp [nonneg_iff]

@[simp] lemma algebraMap_nonneg_iff {r : ℝ} :
    0 ≤ algebraMap ℝ (SplitComplex ℝ) r ↔ 0 ≤ r := by
  simp [nonneg_iff]

@[simp] lemma algebraMap_le_algebraMap_iff {r s : ℝ} :
    algebraMap ℝ (SplitComplex ℝ) r ≤ algebraMap ℝ (SplitComplex ℝ) s ↔ r ≤ s := by
  simp [le_def]

/-- Real scalar embedding preserves order on `SplitComplex ℝ`. -/
theorem algebraMap_mono : Monotone (algebraMap ℝ (SplitComplex ℝ)) :=
  fun _ _ h ↦ algebraMap_le_algebraMap_iff.mpr h

/-- Strict hyperbolic dominance
`α ≺ γ ↔ idempPlus α < idempPlus γ ∧ idempMinus α < idempMinus γ`. -/
def strictLt (α γ : SplitComplex ℝ) : Prop :=
  idempPlus α < idempPlus γ ∧ idempMinus α < idempMinus γ

@[inherit_doc] scoped[PaperLib.SplitComplexOrder] infixl:50 " ≺ " =>
  PaperLib.SplitComplex.strictLt

lemma strictLt_def (α γ : SplitComplex ℝ) :
    α ≺ γ ↔ idempPlus α < idempPlus γ ∧ idempMinus α < idempMinus γ := Iff.rfl

@[grind =] lemma strictLt_iff {α γ : SplitComplex ℝ} :
    α ≺ γ ↔ idempPlus α < idempPlus γ ∧ idempMinus α < idempMinus γ := Iff.rfl

/-- Light-cone characterization of strictly positive hyperbolic numbers: `0 ≺ α ↔ |α.im| < α.re`.
-/
theorem strictPos_iff_abs_im_lt_re {α : SplitComplex ℝ} :
    (0 : SplitComplex ℝ) ≺ α ↔ |α.im| < α.re := by
  rw [strictLt_iff, idempPlus_zero, idempMinus_zero, idempPlus_def, idempMinus_def, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma strictLt_iff_sub_strictPos {α γ : SplitComplex ℝ} :
    α ≺ γ ↔ (0 : SplitComplex ℝ) ≺ γ - α := by
  simp [strictLt_iff, sub_pos]

/-- Strict dominance implies hyperbolic inequality `α ≤ γ`. -/
theorem le_of_strictLt {α γ : SplitComplex ℝ} (h : α ≺ γ) : α ≤ γ :=
  le_def.mpr ⟨h.1.le, h.2.le⟩

theorem strictLt.lt {α γ : SplitComplex ℝ} (h : α ≺ γ) : α < γ :=
  lt_def.mpr ⟨le_of_strictLt h, fun hle ↦ (le_def.mp hle).1.not_gt h.1⟩

theorem strictLt_of_le_of_strictLt {a b c : SplitComplex ℝ} (h₁ : a ≤ b) (h₂ : b ≺ c) :
    a ≺ c :=
  ⟨lt_of_le_of_lt (le_def.mp h₁).1 h₂.1, lt_of_le_of_lt (le_def.mp h₁).2 h₂.2⟩

theorem strictLt_of_strictLt_of_le {a b c : SplitComplex ℝ} (h₁ : a ≺ b) (h₂ : b ≤ c) :
    a ≺ c :=
  ⟨lt_of_lt_of_le h₁.1 (le_def.mp h₂).1, lt_of_lt_of_le h₁.2 (le_def.mp h₂).2⟩

theorem strictLt_add_strictLt {a b c d : SplitComplex ℝ} (h₁ : a ≺ b) (h₂ : c ≺ d) :
    a + c ≺ b + d := by
  rw [strictLt_iff] at h₁ h₂ ⊢
  exact ⟨by simpa using add_lt_add h₁.1 h₂.1, by simpa using add_lt_add h₁.2 h₂.2⟩

theorem mul_strictPos {a b : SplitComplex ℝ} (ha : (0 : SplitComplex ℝ) ≺ a)
    (hb : (0 : SplitComplex ℝ) ≺ b) : (0 : SplitComplex ℝ) ≺ a * b := by
  rw [strictLt_iff, idempPlus_zero, idempMinus_zero] at ha hb
  rw [strictLt_iff, idempPlus_zero, idempMinus_zero, idempPlus_mul, idempMinus_mul]
  exact ⟨mul_pos ha.1 hb.1, mul_pos ha.2 hb.2⟩

@[simp] lemma strictPos_algebraMap_iff {r : ℝ} :
    (0 : SplitComplex ℝ) ≺ algebraMap ℝ (SplitComplex ℝ) r ↔ 0 < r := by
  simp [strictLt_iff]

lemma strictPos_smul_iff {r : ℝ} (hr : 0 < r) {a : SplitComplex ℝ} :
    (0 : SplitComplex ℝ) ≺ r • a ↔ (0 : SplitComplex ℝ) ≺ a := by
  simp [strictLt_iff, mul_pos_iff_of_pos_left hr]

lemma not_strictPos_ePlus : ¬((0 : SplitComplex ℝ) ≺ ePlus) := by simp [strictLt_iff]

lemma not_strictPos_eMinus : ¬((0 : SplitComplex ℝ) ≺ eMinus) := by simp [strictLt_iff]

/-- Hyperbolically bounded above subsets of `SplitComplex ℝ`. -/
def IsDBoundedAbove (A : Set (SplitComplex ℝ)) : Prop := BddAbove A

/-- Hyperbolically bounded below subsets of `SplitComplex ℝ`. -/
def IsDBoundedBelow (A : Set (SplitComplex ℝ)) : Prop := BddBelow A

lemma isDBoundedAbove_def (A : Set (SplitComplex ℝ)) : IsDBoundedAbove A ↔ BddAbove A := Iff.rfl

lemma isDBoundedBelow_def (A : Set (SplitComplex ℝ)) : IsDBoundedBelow A ↔ BddBelow A := Iff.rfl

/-! ### 3. Hyperbolic modulus `habs`, `IsDBounded`, and Euclidean monotonicity -/

/-- The hyperbolic modulus `|α|_k = |idempPlus α| ePlus + |idempMinus α| eMinus`. -/
def habs (α : SplitComplex ℝ) : SplitComplex ℝ :=
  |idempPlus α| • ePlus + |idempMinus α| • eMinus

lemma habs_def (α : SplitComplex ℝ) :
    habs α = |idempPlus α| • ePlus + |idempMinus α| • eMinus := by rfl

@[simp, grind =] lemma idempPlus_habs (α : SplitComplex ℝ) :
    idempPlus (habs α) = |idempPlus α| := by simp [habs_def]

@[simp, grind =] lemma idempMinus_habs (α : SplitComplex ℝ) :
    idempMinus (habs α) = |idempMinus α| := by simp [habs_def]

@[simp] lemma habs_nonneg (α : SplitComplex ℝ) : 0 ≤ habs α := by simp [nonneg_iff]

/-- Lattice characterization `|α|_k = α ⊔ (-α)`. -/
theorem habs_eq_sup_neg (α : SplitComplex ℝ) : habs α = α ⊔ (-α) :=
  ext_idempotent (by simp [abs_eq_max_neg]) (by simp [abs_eq_max_neg])

@[simp] lemma habs_zero : habs 0 = 0 := ext_idempotent (by simp) (by simp)

@[simp] lemma habs_one : habs 1 = 1 := ext_idempotent (by simp) (by simp)

@[simp] lemma habs_neg (α : SplitComplex ℝ) : habs (-α) = habs α :=
  ext_idempotent (by simp [abs_neg]) (by simp [abs_neg])

@[simp] lemma habs_eq_zero_iff {α : SplitComplex ℝ} : habs α = 0 ↔ α = 0 := by
  constructor
  · intro h
    exact ext_idempotent (by simpa using congrArg idempPlus h)
      (by simpa using congrArg idempMinus h)
  · rintro rfl; exact habs_zero

lemma habs_eq_self_iff {α : SplitComplex ℝ} : habs α = α ↔ 0 ≤ α := by
  constructor
  · intro h; rw [← h]; exact habs_nonneg α
  · intro h
    rw [nonneg_iff] at h
    exact ext_idempotent (by simp [abs_of_nonneg h.1]) (by simp [abs_of_nonneg h.2])

lemma habs_of_nonneg {α : SplitComplex ℝ} (h : 0 ≤ α) : habs α = α :=
  habs_eq_self_iff.mpr h

theorem habs_mul (α γ : SplitComplex ℝ) : habs (α * γ) = habs α * habs γ :=
  ext_idempotent (by simp [abs_mul]) (by simp [abs_mul])

theorem habs_smul (r : ℝ) (α : SplitComplex ℝ) : habs (r • α) = |r| • habs α :=
  ext_idempotent (by simp [abs_mul]) (by simp [abs_mul])

theorem habs_add_le (α γ : SplitComplex ℝ) : habs (α + γ) ≤ habs α + habs γ :=
  le_def.mpr ⟨by simpa using abs_add_le (idempPlus α) (idempPlus γ),
    by simpa using abs_add_le (idempMinus α) (idempMinus γ)⟩

theorem habs_le_iff {α γ : SplitComplex ℝ} : habs α ≤ γ ↔ -γ ≤ α ∧ α ≤ γ := by
  simp only [le_def, idempPlus_habs, idempMinus_habs, idempPlus_neg, idempMinus_neg, abs_le]
  tauto

lemma le_habs_self (α : SplitComplex ℝ) : α ≤ habs α :=
  le_def.mpr ⟨by simpa using le_abs_self (idempPlus α), by simpa using le_abs_self (idempMinus α)⟩

lemma neg_le_habs_self (α : SplitComplex ℝ) : -α ≤ habs α :=
  le_def.mpr
    ⟨by simpa using neg_le_abs (idempPlus α), by simpa using neg_le_abs (idempMinus α)⟩

theorem habs_habs_sub_habs_le (α γ : SplitComplex ℝ) :
    habs (habs α - habs γ) ≤ habs (α - γ) :=
  le_def.mpr ⟨by simpa using abs_abs_sub_abs_le_abs_sub (idempPlus α) (idempPlus γ),
    by simpa using abs_abs_sub_abs_le_abs_sub (idempMinus α) (idempMinus γ)⟩

/-- A subset `A ⊆ SplitComplex ℝ` is `ℝ × ℝ`-hyperbolically bounded if `∃ M ≥ 0` with
`habs α ≤ M` for all `α ∈ A`. -/
def IsDBounded (A : Set (SplitComplex ℝ)) : Prop :=
  ∃ M : SplitComplex ℝ, 0 ≤ M ∧ ∀ α ∈ A, habs α ≤ M

lemma isDBounded_def (A : Set (SplitComplex ℝ)) :
    IsDBounded A ↔ ∃ M : SplitComplex ℝ, 0 ≤ M ∧ ∀ α ∈ A, habs α ≤ M := Iff.rfl

/-- `IsDBounded A ↔ BddAbove A ∧ BddBelow A` in the componentwise partial order. -/
theorem isDBounded_iff_bddAbove_and_bddBelow {A : Set (SplitComplex ℝ)} :
    IsDBounded A ↔ BddAbove A ∧ BddBelow A := by
  constructor
  · rintro ⟨M, _, hM⟩
    refine ⟨⟨M, fun α hα ↦ (habs_le_iff.mp (hM α hα)).2⟩,
      ⟨-M, fun α hα ↦ (habs_le_iff.mp (hM α hα)).1⟩⟩
  · rintro ⟨⟨U, hU⟩, ⟨L, hL⟩⟩
    refine ⟨0 ⊔ (U ⊔ (-L)), le_sup_left, fun α hα ↦ ?_⟩
    rw [habs_eq_sup_neg]
    exact sup_le (le_trans (hU hα) (le_trans le_sup_left le_sup_right))
      (le_trans (neg_le_neg (hL hα)) (le_trans le_sup_right le_sup_right))

@[simp] lemma norm_habs (α : SplitComplex ℝ) : ‖habs α‖ = ‖α‖ := by
  rw [norm_eq_idemp, norm_eq_idemp, idempPlus_habs, idempMinus_habs, sq_abs, sq_abs]

@[simp] lemma idempMaxNorm_habs (α : SplitComplex ℝ) : idempMaxNorm (habs α) = idempMaxNorm α := by
  simp [idempMaxNorm_def]

/-- Monotonicity of the Euclidean norm on the positive cone: `0 ≤ α ≤ γ → ‖α‖ ≤ ‖γ‖`. -/
theorem norm_le_norm_of_nonneg_of_le {α γ : SplitComplex ℝ} (hα : 0 ≤ α) (hle : α ≤ γ) :
    ‖α‖ ≤ ‖γ‖ := by
  rw [nonneg_iff] at hα
  rw [le_def] at hle
  rw [norm_eq_idemp, norm_eq_idemp]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact add_le_add (pow_le_pow_left₀ hα.1 hle.1 2) (pow_le_pow_left₀ hα.2 hle.2 2)

/-- `|α|_k ≤ idempMaxNorm α` in `SplitComplex ℝ`. -/
theorem le_algebraMap_idempMaxNorm (α : SplitComplex ℝ) :
    habs α ≤ algebraMap ℝ (SplitComplex ℝ) (idempMaxNorm α) := by
  rw [le_def, idempMaxNorm_def]
  simp

/-- `|α|_k ≤ √2 * ‖α‖` in `SplitComplex ℝ`. -/
theorem habs_le_algebraMap_sqrt_two_mul_norm (α : SplitComplex ℝ) :
    habs α ≤ algebraMap ℝ (SplitComplex ℝ) (√2 * ‖α‖) :=
  (le_algebraMap_idempMaxNorm α).trans (algebraMap_mono (idempMaxNorm_le_sqrt_two_mul_norm α))

/-! ### 4. Convergence, cone closure, and infinitesimal margin principle -/

theorem tendsto_iff_idemp {ι : Type*} {F : Filter ι} {u : ι → SplitComplex ℝ}
    {α : SplitComplex ℝ} :
    Tendsto u F (𝓝 α) ↔
      Tendsto (fun n ↦ idempPlus (u n)) F (𝓝 (idempPlus α)) ∧
        Tendsto (fun n ↦ idempMinus (u n)) F (𝓝 (idempMinus α)) := by
  have hemb : Topology.IsEmbedding idempEquivCLE := idempEquivCLE.toHomeomorph.isEmbedding
  rw [hemb.tendsto_nhds_iff, Prod.tendsto_iff]
  simp only [Function.comp_def, idempEquivCLE_apply]

theorem isClosed_nonneg : IsClosed {α : SplitComplex ℝ | 0 ≤ α} := by
  have hpre : {α : SplitComplex ℝ | 0 ≤ α} =
      idempEquivCLE ⁻¹' (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
    ext α; simp [nonneg_iff]
  rw [hpre]
  exact (isClosed_Ici.prod isClosed_Ici).preimage idempEquivCLE.continuous

theorem isOpen_strictPos : IsOpen {α : SplitComplex ℝ | (0 : SplitComplex ℝ) ≺ α} := by
  have hpre : {α : SplitComplex ℝ | (0 : SplitComplex ℝ) ≺ α} =
      idempEquivCLE ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    ext α; simp [strictLt_iff]
  rw [hpre]
  exact (isOpen_Ioi.prod isOpen_Ioi).preimage idempEquivCLE.continuous

theorem closure_strictPos :
    closure {α : SplitComplex ℝ | (0 : SplitComplex ℝ) ≺ α} = {α | 0 ≤ α} := by
  have hpre1 : {α : SplitComplex ℝ | (0 : SplitComplex ℝ) ≺ α} =
      idempEquivCLE.toHomeomorph ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    ext α; simp [strictLt_iff]
  have hpre2 : {α : SplitComplex ℝ | 0 ≤ α} =
      idempEquivCLE.toHomeomorph ⁻¹' (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
    ext α; simp [nonneg_iff]
  rw [hpre1, hpre2, ← idempEquivCLE.toHomeomorph.preimage_closure, closure_prod_eq, closure_Ioi]

theorem le_of_tendsto_le {ι : Type*} {F : Filter ι} [NeBot F] {u v : ι → SplitComplex ℝ}
    {α γ : SplitComplex ℝ} (hu : Tendsto u F (𝓝 α)) (hv : Tendsto v F (𝓝 γ))
    (hle : ∀ᶠ i in F, u i ≤ v i) : α ≤ γ := by
  rw [← sub_nonneg]
  exact isClosed_nonneg.mem_of_tendsto (hv.sub hu) (hle.mono fun _ hi ↦ sub_nonneg.mpr hi)

theorem le_of_forall_strictPos_add_le {α γ : SplitComplex ℝ}
    (h : ∀ ε : SplitComplex ℝ, (0 : SplitComplex ℝ) ≺ ε → α ≤ γ + ε) : α ≤ γ := by
  have ht : Tendsto (fun n : ℕ ↦ γ + algebraMap ℝ (SplitComplex ℝ) ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 γ) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hadd
    have h1 : Tendsto (fun n : ℕ ↦ algebraMap ℝ (SplitComplex ℝ) ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      by
        simpa only [Function.comp_def, map_zero] using
          (continuous_algebraMap ℝ (SplitComplex ℝ)).continuousAt.tendsto.comp h0
    simpa only [add_zero] using tendsto_const_nhds.add h1
  exact le_of_tendsto_le tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ h _ (strictPos_algebraMap_iff.mpr (by positivity)))

/-! ### 5. Dedekind completeness (`hSup`, `hInf`) and antitone `Ring.inverse` -/

/-- Componentwise hyperbolic supremum `sup A = (sSup (idempPlus '' A)) • ePlus + ...`. -/
def hSup (A : Set (SplitComplex ℝ)) : SplitComplex ℝ :=
  sSup (idempPlus '' A) • ePlus + sSup (idempMinus '' A) • eMinus

/-- Componentwise hyperbolic infimum `inf B = (sInf (idempPlus '' B)) • ePlus + ...`. -/
def hInf (B : Set (SplitComplex ℝ)) : SplitComplex ℝ :=
  sInf (idempPlus '' B) • ePlus + sInf (idempMinus '' B) • eMinus

lemma hSup_def (A : Set (SplitComplex ℝ)) :
    hSup A = sSup (idempPlus '' A) • ePlus + sSup (idempMinus '' A) • eMinus := by rfl

lemma hInf_def (B : Set (SplitComplex ℝ)) :
    hInf B = sInf (idempPlus '' B) • ePlus + sInf (idempMinus '' B) • eMinus := by rfl

@[simp] lemma idempPlus_hSup (A : Set (SplitComplex ℝ)) :
    idempPlus (hSup A) = sSup (idempPlus '' A) := by simp [hSup_def]

@[simp] lemma idempMinus_hSup (A : Set (SplitComplex ℝ)) :
    idempMinus (hSup A) = sSup (idempMinus '' A) := by simp [hSup_def]

@[simp] lemma idempPlus_hInf (B : Set (SplitComplex ℝ)) :
    idempPlus (hInf B) = sInf (idempPlus '' B) := by simp [hInf_def]

@[simp] lemma idempMinus_hInf (B : Set (SplitComplex ℝ)) :
    idempMinus (hInf B) = sInf (idempMinus '' B) := by simp [hInf_def]

private lemma bddAbove_idempPlus_image {A : Set (SplitComplex ℝ)} (hb : BddAbove A) :
    BddAbove (idempPlus '' A) :=
  let ⟨M, hM⟩ := hb; ⟨idempPlus M, by rintro _ ⟨a, ha, rfl⟩; exact (le_def.mp (hM ha)).1⟩

private lemma bddAbove_idempMinus_image {A : Set (SplitComplex ℝ)} (hb : BddAbove A) :
    BddAbove (idempMinus '' A) :=
  let ⟨M, hM⟩ := hb; ⟨idempMinus M, by rintro _ ⟨a, ha, rfl⟩; exact (le_def.mp (hM ha)).2⟩

private lemma bddBelow_idempPlus_image {B : Set (SplitComplex ℝ)} (hb : BddBelow B) :
    BddBelow (idempPlus '' B) :=
  let ⟨m, hm⟩ := hb; ⟨idempPlus m, by rintro _ ⟨b, hb', rfl⟩; exact (le_def.mp (hm hb')).1⟩

private lemma bddBelow_idempMinus_image {B : Set (SplitComplex ℝ)} (hb : BddBelow B) :
    BddBelow (idempMinus '' B) :=
  let ⟨m, hm⟩ := hb; ⟨idempMinus m, by rintro _ ⟨b, hb', rfl⟩; exact (le_def.mp (hm hb')).2⟩

theorem isLUB_hSup {A : Set (SplitComplex ℝ)} (hne : A.Nonempty) (hb : BddAbove A) :
    IsLUB A (hSup A) := by
  refine ⟨fun a ha ↦ le_def.mpr ⟨?_, ?_⟩, fun u hu ↦ le_def.mpr ⟨?_, ?_⟩⟩
  · simpa using le_csSup (bddAbove_idempPlus_image hb) ⟨a, ha, rfl⟩
  · simpa using le_csSup (bddAbove_idempMinus_image hb) ⟨a, ha, rfl⟩
  · simpa using csSup_le (hne.image idempPlus)
      (by rintro _ ⟨a, ha, rfl⟩; exact (le_def.mp (hu ha)).1)
  · simpa using csSup_le (hne.image idempMinus)
      (by rintro _ ⟨a, ha, rfl⟩; exact (le_def.mp (hu ha)).2)

theorem isGLB_hInf {B : Set (SplitComplex ℝ)} (hne : B.Nonempty) (hb : BddBelow B) :
    IsGLB B (hInf B) := by
  refine ⟨fun b hb' ↦ le_def.mpr ⟨?_, ?_⟩, fun l hl ↦ le_def.mpr ⟨?_, ?_⟩⟩
  · simpa using csInf_le (bddBelow_idempPlus_image hb) ⟨b, hb', rfl⟩
  · simpa using csInf_le (bddBelow_idempMinus_image hb) ⟨b, hb', rfl⟩
  · simpa using le_csInf (hne.image idempPlus)
      (by rintro _ ⟨b, hb', rfl⟩; exact (le_def.mp (hl hb')).1)
  · simpa using le_csInf (hne.image idempMinus)
      (by rintro _ ⟨b, hb', rfl⟩; exact (le_def.mp (hl hb')).2)

lemma le_hSup {A : Set (SplitComplex ℝ)} (hb : BddAbove A) {α : SplitComplex ℝ} (hα : α ∈ A) :
    α ≤ hSup A := (isLUB_hSup ⟨α, hα⟩ hb).1 hα

lemma hSup_le {A : Set (SplitComplex ℝ)} (hne : A.Nonempty) {u : SplitComplex ℝ}
    (hu : ∀ α ∈ A, α ≤ u) : hSup A ≤ u := (isLUB_hSup hne ⟨u, hu⟩).2 hu

lemma hInf_le {B : Set (SplitComplex ℝ)} (hb : BddBelow B) {β : SplitComplex ℝ} (hβ : β ∈ B) :
    hInf B ≤ β := (isGLB_hInf ⟨β, hβ⟩ hb).1 hβ

lemma le_hInf {B : Set (SplitComplex ℝ)} (hne : B.Nonempty) {l : SplitComplex ℝ}
    (hl : ∀ β ∈ B, l ≤ β) : l ≤ hInf B := (isGLB_hInf hne ⟨l, hl⟩).2 hl

lemma hSup_nonneg {A : Set (SplitComplex ℝ)} (hne : A.Nonempty) (hb : BddAbove A)
    (hpos : ∀ α ∈ A, 0 ≤ α) : 0 ≤ hSup A :=
  let ⟨α, hα⟩ := hne; (hpos α hα).trans (le_hSup hb hα)

lemma hInf_nonneg {B : Set (SplitComplex ℝ)} (hne : B.Nonempty) (hpos : ∀ β ∈ B, 0 ≤ β) :
    0 ≤ hInf B := le_hInf hne hpos

private lemma real_sSup_mul_of_nonneg {r : ℝ} (hr : 0 ≤ r) {S : Set ℝ} (hne : S.Nonempty)
    (hb : BddAbove S) : sSup ((fun t ↦ r * t) '' S) = r * sSup S := by
  rcases hr.eq_or_lt with rfl | hpos
  · have himg : (fun t : ℝ ↦ (0 : ℝ) * t) '' S = {0} := by
      ext y; simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hne.some, hne.some_mem, hy.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · have hb_img : BddAbove ((fun t ↦ r * t) '' S) :=
      let ⟨M, hM⟩ := hb
      ⟨r * M, by rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ht) hr⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hb ht) hr
    · rw [← le_div_iff₀' hpos]
      refine csSup_le hne fun t ht ↦ ?_
      rw [le_div_iff₀' hpos]; exact le_csSup hb_img ⟨t, ht, rfl⟩

open scoped Pointwise in
private lemma real_sInf_mul_of_nonneg {r : ℝ} (hr : 0 ≤ r) {S : Set ℝ} (hne : S.Nonempty)
    (hb : BddBelow S) : sInf ((fun t ↦ r * t) '' S) = r * sInf S := by
  have hb_neg : BddAbove (Neg.neg '' S) :=
    let ⟨m, hm⟩ := hb; ⟨-m, by rintro _ ⟨t, ht, rfl⟩; exact neg_le_neg (hm ht)⟩
  have heq : (fun t ↦ r * t) '' S = Neg.neg '' ((fun t ↦ r * t) '' (Neg.neg '' S)) := by
    ext y; simp only [Set.mem_image, exists_exists_and_eq_and, mul_neg, neg_neg]
  have hsneg : -sInf S = sSup (Neg.neg '' S) := by
    rw [Real.sInf_def, neg_neg]; congr 1; ext x; simp [Set.mem_neg]
  have hneg2 : -((Neg.neg '' ((fun t ↦ r * t) '' (Neg.neg '' S))) : Set ℝ) =
      (fun t ↦ r * t) '' (Neg.neg '' S) := by ext x; simp [Set.mem_neg]
  rw [heq, Real.sInf_def, hneg2, real_sSup_mul_of_nonneg hr (hne.image _) hb_neg, ← hsneg]
  ring

theorem hSup_smul_of_nonneg {c : SplitComplex ℝ} (hc : 0 ≤ c) {A : Set (SplitComplex ℝ)}
    (hne : A.Nonempty) (hb : BddAbove A) : hSup ((fun α ↦ c * α) '' A) = c * hSup A := by
  rw [nonneg_iff] at hc
  refine ext_idempotent ?_ ?_
  · simp only [idempPlus_hSup, idempPlus_mul]
    have himg : idempPlus '' ((fun α ↦ c * α) '' A) = (fun t ↦ idempPlus c * t) ''
        (idempPlus '' A) := by ext y; simp [Set.mem_image]
    rw [himg]
    exact real_sSup_mul_of_nonneg hc.1 (hne.image idempPlus) (bddAbove_idempPlus_image hb)
  · simp only [idempMinus_hSup, idempMinus_mul]
    have himg : idempMinus '' ((fun α ↦ c * α) '' A) = (fun t ↦ idempMinus c * t) ''
        (idempMinus '' A) := by ext y; simp [Set.mem_image]
    rw [himg]
    exact real_sSup_mul_of_nonneg hc.2 (hne.image idempMinus) (bddAbove_idempMinus_image hb)

theorem hInf_smul_of_nonneg {c : SplitComplex ℝ} (hc : 0 ≤ c) {B : Set (SplitComplex ℝ)}
    (hne : B.Nonempty) (hb : BddBelow B) : hInf ((fun β ↦ c * β) '' B) = c * hInf B := by
  rw [nonneg_iff] at hc
  refine ext_idempotent ?_ ?_
  · simp only [idempPlus_hInf, idempPlus_mul]
    have himg : idempPlus '' ((fun β ↦ c * β) '' B) = (fun t ↦ idempPlus c * t) ''
        (idempPlus '' B) := by ext y; simp [Set.mem_image]
    rw [himg]
    exact real_sInf_mul_of_nonneg hc.1 (hne.image idempPlus) (bddBelow_idempPlus_image hb)
  · simp only [idempMinus_hInf, idempMinus_mul]
    have himg : idempMinus '' ((fun β ↦ c * β) '' B) = (fun t ↦ idempMinus c * t) ''
        (idempMinus '' B) := by ext y; simp [Set.mem_image]
    rw [himg]
    exact real_sInf_mul_of_nonneg hc.2 (hne.image idempMinus) (bddBelow_idempMinus_image hb)

/-- Explicit idempotent formula for `Ring.inverse α` on units `α : SplitComplex ℝ`. -/
theorem ringInverse_eq_of_isUnit {α : SplitComplex ℝ} (hα : IsUnit α) :
    Ring.inverse α = (idempPlus α)⁻¹ • ePlus + (idempMinus α)⁻¹ • eMinus := by
  obtain ⟨h₁, h₂⟩ := (isUnit_iff_idemp α).mp hα
  let inv₀ : SplitComplex ℝ := (idempPlus α)⁻¹ • ePlus + (idempMinus α)⁻¹ • eMinus
  have hmul : inv₀ * α = 1 :=
    ext_idempotent (by simp [inv₀, inv_mul_cancel₀ h₁]) (by simp [inv₀, inv_mul_cancel₀ h₂])
  have hmul' : α * inv₀ = 1 := by rw [mul_comm, hmul]
  let u : (SplitComplex ℝ)ˣ := ⟨α, inv₀, hmul', hmul⟩
  simpa [u] using Ring.inverse_unit u

lemma isUnit_iff_strictPos_of_nonneg {α : SplitComplex ℝ} (hα : 0 ≤ α) :
    IsUnit α ↔ (0 : SplitComplex ℝ) ≺ α := by
  rw [isUnit_iff_idemp, strictLt_iff, idempPlus_zero, idempMinus_zero]
  rw [nonneg_iff] at hα
  exact ⟨fun h ↦ ⟨lt_of_le_of_ne hα.1 h.1.symm, lt_of_le_of_ne hα.2 h.2.symm⟩,
    fun h ↦ ⟨h.1.ne', h.2.ne'⟩⟩

theorem strictPos_ringInverse {α : SplitComplex ℝ} (hα : (0 : SplitComplex ℝ) ≺ α) :
    (0 : SplitComplex ℝ) ≺ Ring.inverse α := by
  have hu := (isUnit_iff_strictPos_of_nonneg (le_of_strictLt hα)).mpr hα
  rw [ringInverse_eq_of_isUnit hu, strictLt_iff, idempPlus_zero, idempMinus_zero]
  rw [strictLt_iff, idempPlus_zero, idempMinus_zero] at hα
  exact ⟨by simpa using inv_pos.mpr hα.1, by simpa using inv_pos.mpr hα.2⟩

theorem ringInverse_anti_of_strictPos {α γ : SplitComplex ℝ}
    (hα : (0 : SplitComplex ℝ) ≺ α) (hle : α ≤ γ) :
    (0 : SplitComplex ℝ) ≺ Ring.inverse γ ∧ Ring.inverse γ ≤ Ring.inverse α := by
  have hγ : (0 : SplitComplex ℝ) ≺ γ := strictLt_of_strictLt_of_le hα hle
  have huα := (isUnit_iff_strictPos_of_nonneg (le_of_strictLt hα)).mpr hα
  have huγ := (isUnit_iff_strictPos_of_nonneg (le_of_strictLt hγ)).mpr hγ
  rw [strictLt_iff, idempPlus_zero, idempMinus_zero] at hα
  rw [le_def] at hle
  refine ⟨strictPos_ringInverse hγ, le_def.mpr ?_⟩
  rw [ringInverse_eq_of_isUnit huα, ringInverse_eq_of_isUnit huγ]
  exact ⟨by simpa using inv_anti₀ hα.1 hle.1, by simpa using inv_anti₀ hα.2 hle.2⟩

/-! ### 6. Series comparison, dyadic geometric series, and idempotent pseudoinverse -/

theorem hasSum_iff_idemp {u : ℕ → SplitComplex ℝ} {s : SplitComplex ℝ} :
    HasSum u s ↔
      HasSum (fun n ↦ idempPlus (u n)) (idempPlus s) ∧
        HasSum (fun n ↦ idempMinus (u n)) (idempMinus s) := by
  simp only [HasSum, tendsto_iff_idemp]
  have h1 : ∀ N : Finset ℕ, idempPlus (∑ n ∈ N, u n) = ∑ n ∈ N, idempPlus (u n) := by
    intro N; induction N using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have h2 : ∀ N : Finset ℕ, idempMinus (∑ n ∈ N, u n) = ∑ n ∈ N, idempMinus (u n) := by
    intro N; induction N using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [h1, h2]

theorem summable_iff_idemp {u : ℕ → SplitComplex ℝ} :
    Summable u ↔ Summable (fun n ↦ idempPlus (u n)) ∧ Summable (fun n ↦ idempMinus (u n)) := by
  constructor
  · rintro ⟨s, hs⟩
    have h := hasSum_iff_idemp.mp hs
    exact ⟨⟨idempPlus s, h.1⟩, ⟨idempMinus s, h.2⟩⟩
  · rintro ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩
    exact ⟨s₁ • ePlus + s₂ • eMinus, hasSum_iff_idemp.mpr ⟨by simpa using h₁, by simpa using h₂⟩⟩

lemma idempPlus_tsum {u : ℕ → SplitComplex ℝ} (hu : Summable u) :
    idempPlus (∑' n, u n) = ∑' n, idempPlus (u n) :=
  (hasSum_iff_idemp.mp hu.hasSum).1.tsum_eq.symm

lemma idempMinus_tsum {u : ℕ → SplitComplex ℝ} (hu : Summable u) :
    idempMinus (∑' n, u n) = ∑' n, idempMinus (u n) :=
  (hasSum_iff_idemp.mp hu.hasSum).2.tsum_eq.symm

private lemma sum_idempPlus_eq (u : ℕ → SplitComplex ℝ) (N : ℕ) :
    idempPlus (∑ n ∈ Finset.range N, u n) = ∑ n ∈ Finset.range N, idempPlus (u n) := by
  induction N with
  | zero => simp
  | succ N ih => simp [Finset.sum_range_succ, ih]

private lemma sum_idempMinus_eq (u : ℕ → SplitComplex ℝ) (N : ℕ) :
    idempMinus (∑ n ∈ Finset.range N, u n) = ∑ n ∈ Finset.range N, idempMinus (u n) := by
  induction N with
  | zero => simp
  | succ N ih => simp [Finset.sum_range_succ, ih]

theorem summable_iff_bddAbove_partialSums {u : ℕ → SplitComplex ℝ} (hpos : ∀ n, 0 ≤ u n) :
    Summable u ↔ BddAbove (Set.range fun N ↦ ∑ n ∈ Finset.range N, u n) := by
  rw [summable_iff_idemp]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(∑' n, idempPlus (u n)) • ePlus + (∑' n, idempMinus (u n)) • eMinus, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [le_def, sum_idempPlus_eq, sum_idempMinus_eq]
    have hb₁ := h₁.sum_le_tsum (Finset.range N) fun n _ ↦ (nonneg_iff.mp (hpos n)).1
    have hb₂ := h₂.sum_le_tsum (Finset.range N) fun n _ ↦ (nonneg_iff.mp (hpos n)).2
    exact ⟨by simpa using hb₁, by simpa using hb₂⟩
  · rintro ⟨M, hM⟩
    refine ⟨summable_of_sum_range_le (c := idempPlus M) (fun n ↦ (nonneg_iff.mp (hpos n)).1)
        fun N ↦ by simpa [sum_idempPlus_eq] using (le_def.mp (hM ⟨N, rfl⟩)).1,
      summable_of_sum_range_le (c := idempMinus M) (fun n ↦ (nonneg_iff.mp (hpos n)).2)
        fun N ↦ by simpa [sum_idempMinus_eq] using (le_def.mp (hM ⟨N, rfl⟩)).2⟩

theorem summable_of_le_of_nonneg {u v : ℕ → SplitComplex ℝ} (hpos : ∀ n, 0 ≤ u n)
    (hle : ∀ n, u n ≤ v n) (hv : Summable v) : Summable u := by
  rw [summable_iff_idemp] at hv ⊢
  exact ⟨Summable.of_nonneg_of_le (fun n ↦ (nonneg_iff.mp (hpos n)).1)
      (fun n ↦ (le_def.mp (hle n)).1) hv.1,
    Summable.of_nonneg_of_le (fun n ↦ (nonneg_iff.mp (hpos n)).2)
      (fun n ↦ (le_def.mp (hle n)).2) hv.2⟩

theorem tsum_le_tsum_of_nonneg {u v : ℕ → SplitComplex ℝ} (hpos : ∀ n, 0 ≤ u n)
    (hle : ∀ n, u n ≤ v n) (hv : Summable v) : ∑' n, u n ≤ ∑' n, v n := by
  have hu := summable_of_le_of_nonneg hpos hle hv
  rw [le_def, idempPlus_tsum hu, idempMinus_tsum hu, idempPlus_tsum hv, idempMinus_tsum hv]
  exact ⟨(summable_iff_idemp.mp hu).1.tsum_le_tsum (fun n ↦ (le_def.mp (hle n)).1)
      (summable_iff_idemp.mp hv).1,
    (summable_iff_idemp.mp hu).2.tsum_le_tsum (fun n ↦ (le_def.mp (hle n)).2)
      (summable_iff_idemp.mp hv).2⟩

theorem hasSum_dyadic (ε : SplitComplex ℝ) :
    HasSum (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ (n + 1)) • ε) ε := by
  have hreal : HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) 1 := by
    have h0 : HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) 2 := by
      have hg := hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      rwa [show (1 - (2 : ℝ)⁻¹)⁻¹ = (2 : ℝ) by norm_num] at hg
    simpa [pow_succ'] using h0.mul_left (2 : ℝ)⁻¹
  rw [hasSum_iff_idemp]
  exact ⟨by simpa using hreal.mul_right (idempPlus ε),
    by simpa using hreal.mul_right (idempMinus ε)⟩

lemma summable_dyadic (ε : SplitComplex ℝ) :
    Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ (n + 1)) • ε) := ⟨ε, hasSum_dyadic ε⟩

lemma tsum_dyadic (ε : SplitComplex ℝ) :
    ∑' n : ℕ, ((2 : ℝ)⁻¹ ^ (n + 1)) • ε = ε := (hasSum_dyadic ε).tsum_eq

lemma strictPos_dyadic_term {ε : SplitComplex ℝ} (hε : (0 : SplitComplex ℝ) ≺ ε) (n : ℕ) :
    (0 : SplitComplex ℝ) ≺ ((2 : ℝ)⁻¹ ^ (n + 1)) • ε :=
  (strictPos_smul_iff (by positivity)).mpr hε

/-- Componentwise pseudoinverse on `SplitComplex ℝ`, inverting positive idempotent coordinates
and zeroing non-positive coordinates (safe on zero divisors). -/
def pseudoInv (α : SplitComplex ℝ) : SplitComplex ℝ :=
  (if 0 < idempPlus α then (idempPlus α)⁻¹ else 0) • ePlus +
    (if 0 < idempMinus α then (idempMinus α)⁻¹ else 0) • eMinus

lemma pseudoInv_def (α : SplitComplex ℝ) :
    pseudoInv α =
      (if 0 < idempPlus α then (idempPlus α)⁻¹ else 0) • ePlus +
        (if 0 < idempMinus α then (idempMinus α)⁻¹ else 0) • eMinus := by rfl

@[simp] lemma idempPlus_pseudoInv (α : SplitComplex ℝ) :
    idempPlus (pseudoInv α) = if 0 < idempPlus α then (idempPlus α)⁻¹ else 0 := by
  rw [pseudoInv_def]; split_ifs <;> simp

@[simp] lemma idempMinus_pseudoInv (α : SplitComplex ℝ) :
    idempMinus (pseudoInv α) = if 0 < idempMinus α then (idempMinus α)⁻¹ else 0 := by
  rw [pseudoInv_def]; split_ifs <;> simp

@[simp] lemma pseudoInv_nonneg (α : SplitComplex ℝ) : 0 ≤ pseudoInv α := by
  rw [nonneg_iff, idempPlus_pseudoInv, idempMinus_pseudoInv]
  exact ⟨by split_ifs <;> positivity, by split_ifs <;> positivity⟩

theorem pseudoInv_mul_le_one {α : SplitComplex ℝ} (hα : 0 ≤ α) : pseudoInv α * α ≤ 1 := by
  rw [nonneg_iff] at hα
  rw [le_def, idempPlus_mul, idempMinus_mul, idempPlus_pseudoInv, idempMinus_pseudoInv,
    idempPlus_one, idempMinus_one]
  refine ⟨?_, ?_⟩
  · split_ifs with h₁
    · rw [inv_mul_cancel₀ h₁.ne']
    · have : idempPlus α = 0 := le_antisymm (not_lt.mp h₁) hα.1
      simp [this]
  · split_ifs with h₂
    · rw [inv_mul_cancel₀ h₂.ne']
    · have : idempMinus α = 0 := le_antisymm (not_lt.mp h₂) hα.2
      simp [this]

lemma idempPlus_pseudoInv_mul_of_pos {α : SplitComplex ℝ} (h : 0 < idempPlus α) :
    idempPlus (pseudoInv α * α) = 1 := by simp [h, inv_mul_cancel₀ h.ne']

lemma idempMinus_pseudoInv_mul_of_pos {α : SplitComplex ℝ} (h : 0 < idempMinus α) :
    idempMinus (pseudoInv α * α) = 1 := by simp [h, inv_mul_cancel₀ h.ne']

lemma pseudoInv_eq_ringInverse_of_strictPos {α : SplitComplex ℝ} (hα : (0 : SplitComplex ℝ) ≺ α) :
    pseudoInv α = Ring.inverse α := by
  have hu := (isUnit_iff_strictPos_of_nonneg (le_of_strictLt hα)).mpr hα
  rw [ringInverse_eq_of_isUnit hu]
  rw [strictLt_iff, idempPlus_zero, idempMinus_zero] at hα
  exact ext_idempotent (by simp [hα.1]) (by simp [hα.2])

end PaperLib.SplitComplex

end
