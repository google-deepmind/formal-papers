/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuadraticAlgebra.Bicomplex.Real
public import PaperLib.Analysis.Complex.SplitComplex.Order

import Mathlib.Tactic.Positivity

/-!
# Real Bicomplex Idempotent Modulus and Hyperbolic Embedding

This module bridges `PaperLib.Bicomplex ℝ`
(`PaperLib.Algebra.QuadraticAlgebra.Bicomplex.Real`) and `SplitComplex ℝ`
(`PaperLib.Analysis.Complex.SplitComplex.Order`), developing:

1. **Complex Peirce coordinates (`peircePlus`, `peirceMinus`)**: first and second `ℂ` components
   under `peirceComplexAlgEquiv`, idempotent expansion in terms of `ofComplexIReal` and
   `ePlus`, `eMinus`, $\mathbb{C}(i)$-linear independence of $\{e_+, e_-\}$, and characterization
   of units and the null cone of zero divisors.
2. **Isometric hyperbolic embedding (`coeHyperbolic`)**: canonical `ℝ`-algebra embedding
   `SplitComplex ℝ →ₐ[ℝ] Bicomplex ℝ` sending `ω ↦ ij` and `ePlus ↦ ePlus`, `eMinus ↦ eMinus`,
   preserving the Euclidean norm identically (`‖coeHyperbolic α‖ = ‖α‖`), and characterizing
   its range via the total conjugation `conjIJ Z = Z`.
3. **Hyperbolic modulus (`hmod`)**: multiplicative $\mathbb{D}^+$-valued modulus
   `|Z|_k = ‖Z.peircePlus‖ • ePlus + ‖Z.peirceMinus‖ • eMinus`, satisfying
   `Z * conjIJ Z = coeHyperbolic (hmod Z ^ 2)`, `hmod (Ring.inverse Z) = Ring.inverse (hmod Z)`,
   exact Euclidean norm preservation `‖hmod Z‖ = ‖Z‖`, `1`-Lipschitz continuity
   (`lipschitz_hmod`), the idempotent parallelogram law, and equality
   `peirceSpectralNorm Z = PaperLib.SplitComplex.idempMaxNorm (hmod Z)`.

## Main declarations

* `PaperLib.Bicomplex.peircePlus`, `PaperLib.Bicomplex.peirceMinus`,
  `PaperLib.Bicomplex.ext_peirce`,
  `PaperLib.Bicomplex.eq_peircePlus_mul_ePlus_add_peirceMinus_mul_eMinus`,
  `PaperLib.Bicomplex.exists_unique_peirce_idempotent`,
  `PaperLib.Bicomplex.peirce_linear_independent`,
  `PaperLib.Bicomplex.isUnit_iff_peirce`, `PaperLib.Bicomplex.non_isUnit_iff_null_cone`.
* `PaperLib.Bicomplex.coeHyperbolic`, `PaperLib.Bicomplex.coeHyperbolic_injective`,
  `PaperLib.Bicomplex.norm_coeHyperbolic`, `PaperLib.Bicomplex.isometry_coeHyperbolic`,
  `PaperLib.Bicomplex.mem_range_coeHyperbolic_iff`,
  `PaperLib.Bicomplex.mem_range_coeHyperbolic_nonneg_iff`.
* `PaperLib.Bicomplex.hmod`, `PaperLib.Bicomplex.hmod_nonneg`,
  `PaperLib.Bicomplex.hmod_eq_zero_iff`, `PaperLib.Bicomplex.isUnit_iff_strictPos_hmod`,
  `PaperLib.Bicomplex.mul_conjIJ_eq_coeHyperbolic_hmod_sq`, `PaperLib.Bicomplex.hmod_mul`,
  `PaperLib.Bicomplex.hmod_ringInverse`, `PaperLib.Bicomplex.hmod_coeHyperbolic`,
  `PaperLib.Bicomplex.hmod_coeHyperbolic_of_nonneg`, `PaperLib.Bicomplex.hmod_add_le`,
  `PaperLib.Bicomplex.habs_hmod_sub_hmod_le`, `PaperLib.Bicomplex.idempotent_parallelogram`,
  `PaperLib.Bicomplex.norm_hmod`, `PaperLib.Bicomplex.peirceSpectralNorm_eq_idempMaxNorm_hmod`,
  `PaperLib.Bicomplex.lipschitz_hmod`, `PaperLib.Bicomplex.continuous_hmod`.

## References

* Akshay S. Rane, Mandar Thatte, *Zabreiko's Lemma with Bicomplex and hyperbolic scalars and its
  applications*, arXiv:2402.06631 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped PaperLib.SplitComplexOrder

namespace PaperLib.Bicomplex

/-! ### 1. Complex Peirce coordinates and idempotent splitting -/

/-- First (positive-idempotent `ePlus`) complex coordinate `(peirceComplexAlgEquiv Z).1` of
`Z : Bicomplex ℝ`. -/
def peircePlus (Z : Bicomplex ℝ) : ℂ :=
  (peirceComplexAlgEquiv Z).1

/-- Second (negative-idempotent `eMinus`) complex coordinate `(peirceComplexAlgEquiv Z).2` of
`Z : Bicomplex ℝ`. -/
def peirceMinus (Z : Bicomplex ℝ) : ℂ :=
  (peirceComplexAlgEquiv Z).2

lemma peircePlus_def (Z : Bicomplex ℝ) :
    Z.peircePlus = ⟨Z.re + Z.imIJ, Z.imI - Z.imJ⟩ := by rfl

lemma peirceMinus_def (Z : Bicomplex ℝ) :
    Z.peirceMinus = ⟨Z.re - Z.imIJ, Z.imI + Z.imJ⟩ := by rfl

@[simp, grind =] lemma peircePlus_mk (a b c d : ℝ) :
    (⟨a, b, c, d⟩ : Bicomplex ℝ).peircePlus = ⟨a + d, b - c⟩ := by rfl

@[simp, grind =] lemma peirceMinus_mk (a b c d : ℝ) :
    (⟨a, b, c, d⟩ : Bicomplex ℝ).peirceMinus = ⟨a - d, b + c⟩ := by rfl

@[simp] lemma peircePlus_zero : (0 : Bicomplex ℝ).peircePlus = 0 := by
  apply Complex.ext <;> simp [peircePlus_def]

@[simp] lemma peirceMinus_zero : (0 : Bicomplex ℝ).peirceMinus = 0 := by
  apply Complex.ext <;> simp [peirceMinus_def]

@[simp] lemma peircePlus_one : (1 : Bicomplex ℝ).peircePlus = 1 := by
  apply Complex.ext <;> simp [peircePlus_def]

@[simp] lemma peirceMinus_one : (1 : Bicomplex ℝ).peirceMinus = 1 := by
  apply Complex.ext <;> simp [peirceMinus_def]

@[simp] lemma peircePlus_add (Z W : Bicomplex ℝ) :
    (Z + W).peircePlus = Z.peircePlus + W.peircePlus := by
  apply Complex.ext <;> simp [peircePlus_def] <;> ring

@[simp] lemma peirceMinus_add (Z W : Bicomplex ℝ) :
    (Z + W).peirceMinus = Z.peirceMinus + W.peirceMinus := by
  apply Complex.ext <;> simp [peirceMinus_def] <;> ring

@[simp] lemma peircePlus_neg (Z : Bicomplex ℝ) : (-Z).peircePlus = -Z.peircePlus := by
  apply Complex.ext <;> simp [peircePlus_def] <;> ring

@[simp] lemma peirceMinus_neg (Z : Bicomplex ℝ) : (-Z).peirceMinus = -Z.peirceMinus := by
  apply Complex.ext <;> simp [peirceMinus_def] <;> ring

@[simp] lemma peircePlus_sub (Z W : Bicomplex ℝ) :
    (Z - W).peircePlus = Z.peircePlus - W.peircePlus := by
  apply Complex.ext <;> simp [peircePlus_def] <;> ring

@[simp] lemma peirceMinus_sub (Z W : Bicomplex ℝ) :
    (Z - W).peirceMinus = Z.peirceMinus - W.peirceMinus := by
  apply Complex.ext <;> simp [peirceMinus_def] <;> ring

@[simp] lemma peircePlus_mul (Z W : Bicomplex ℝ) :
    (Z * W).peircePlus = Z.peircePlus * W.peircePlus := by
  apply Complex.ext <;> simp [peircePlus_def] <;> ring

@[simp] lemma peirceMinus_mul (Z W : Bicomplex ℝ) :
    (Z * W).peirceMinus = Z.peirceMinus * W.peirceMinus := by
  apply Complex.ext <;> simp [peirceMinus_def] <;> ring

@[simp] lemma peircePlus_pow (Z : Bicomplex ℝ) (n : ℕ) :
    (Z ^ n).peircePlus = Z.peircePlus ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp] lemma peirceMinus_pow (Z : Bicomplex ℝ) (n : ℕ) :
    (Z ^ n).peirceMinus = Z.peirceMinus ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp] lemma peircePlus_smul (r : ℝ) (Z : Bicomplex ℝ) :
    (r • Z).peircePlus = (r : ℂ) * Z.peircePlus := by
  apply Complex.ext <;> simp [peircePlus_def] <;> ring

@[simp] lemma peirceMinus_smul (r : ℝ) (Z : Bicomplex ℝ) :
    (r • Z).peirceMinus = (r : ℂ) * Z.peirceMinus := by
  apply Complex.ext <;> simp [peirceMinus_def] <;> ring

@[simp] lemma peircePlus_coe (r : ℝ) : (r : Bicomplex ℝ).peircePlus = r := by
  apply Complex.ext <;> simp [peircePlus_def]

@[simp] lemma peirceMinus_coe (r : ℝ) : (r : Bicomplex ℝ).peirceMinus = r := by
  apply Complex.ext <;> simp [peirceMinus_def]

lemma peircePlus_algebraMap (r : ℝ) : (algebraMap ℝ (Bicomplex ℝ) r).peircePlus = r := by
  simp

lemma peirceMinus_algebraMap (r : ℝ) : (algebraMap ℝ (Bicomplex ℝ) r).peirceMinus = r := by
  simp

@[simp] lemma peircePlus_i : (i : Bicomplex ℝ).peircePlus = Complex.I := by
  apply Complex.ext <;> simp [peircePlus_def]

@[simp] lemma peirceMinus_i : (i : Bicomplex ℝ).peirceMinus = Complex.I := by
  apply Complex.ext <;> simp [peirceMinus_def]

@[simp] lemma peircePlus_j : (j : Bicomplex ℝ).peircePlus = -Complex.I := by
  apply Complex.ext <;> simp [peircePlus_def]

@[simp] lemma peirceMinus_j : (j : Bicomplex ℝ).peirceMinus = Complex.I := by
  apply Complex.ext <;> simp [peirceMinus_def]

@[simp] lemma peircePlus_ij : (ij : Bicomplex ℝ).peircePlus = 1 := by
  apply Complex.ext <;> simp [peircePlus_def]

@[simp] lemma peirceMinus_ij : (ij : Bicomplex ℝ).peirceMinus = -1 := by
  apply Complex.ext <;> simp [peirceMinus_def]

@[simp] lemma peircePlus_ePlus : (ePlus : Bicomplex ℝ).peircePlus = 1 := by
  apply Complex.ext <;> simp [peircePlus_def, invOf_eq_inv]; norm_num

@[simp] lemma peirceMinus_ePlus : (ePlus : Bicomplex ℝ).peirceMinus = 0 := by
  apply Complex.ext <;> simp [peirceMinus_def]

@[simp] lemma peircePlus_eMinus : (eMinus : Bicomplex ℝ).peircePlus = 0 := by
  apply Complex.ext <;> simp [peircePlus_def]

@[simp] lemma peirceMinus_eMinus : (eMinus : Bicomplex ℝ).peirceMinus = 1 := by
  apply Complex.ext <;> simp [peirceMinus_def, invOf_eq_inv]; norm_num

lemma peircePlus_ofComplexIReal (c : ℂ) : (ofComplexIReal c).peircePlus = c := by
  apply Complex.ext <;> simp [peircePlus_def]

lemma peirceMinus_ofComplexIReal (c : ℂ) : (ofComplexIReal c).peirceMinus = c := by
  apply Complex.ext <;> simp [peirceMinus_def]

@[simp] lemma peircePlus_conjIJ (Z : Bicomplex ℝ) :
    (conjIJ Z).peircePlus = star Z.peircePlus := by
  apply Complex.ext <;> simp [peircePlus_def]; ring

@[simp] lemma peirceMinus_conjIJ (Z : Bicomplex ℝ) :
    (conjIJ Z).peirceMinus = star Z.peirceMinus := by
  apply Complex.ext <;> simp [peirceMinus_def]; ring

@[simp] lemma peircePlus_conjI (Z : Bicomplex ℝ) :
    (conjI Z).peircePlus = star Z.peirceMinus := by
  apply Complex.ext <;> simp [peircePlus_def, peirceMinus_def] <;> ring

@[simp] lemma peirceMinus_conjI (Z : Bicomplex ℝ) :
    (conjI Z).peirceMinus = star Z.peircePlus := by
  apply Complex.ext <;> simp [peircePlus_def, peirceMinus_def]; ring

@[simp] lemma peircePlus_conjJ (Z : Bicomplex ℝ) :
    (conjJ Z).peircePlus = Z.peirceMinus := by
  apply Complex.ext <;> simp [peircePlus_def, peirceMinus_def]; ring

@[simp] lemma peirceMinus_conjJ (Z : Bicomplex ℝ) :
    (conjJ Z).peirceMinus = Z.peircePlus := by
  apply Complex.ext <;> simp [peircePlus_def, peirceMinus_def]; ring

@[continuity, fun_prop]
lemma continuous_peircePlus : Continuous peircePlus := by
  rw [show peircePlus = fun Z : Bicomplex ℝ ↦
      Complex.equivRealProdCLM.symm (Z.re + Z.imIJ, Z.imI - Z.imJ) from
    funext peircePlus_def]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_re.add continuous_imIJ).prodMk (continuous_imI.sub continuous_imJ))

@[continuity, fun_prop]
lemma continuous_peirceMinus : Continuous peirceMinus := by
  rw [show peirceMinus = fun Z : Bicomplex ℝ ↦
      Complex.equivRealProdCLM.symm (Z.re - Z.imIJ, Z.imI + Z.imJ) from
    funext peirceMinus_def]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_re.sub continuous_imIJ).prodMk (continuous_imI.add continuous_imJ))

/-- Extensionality for `Bicomplex ℝ` in complex Peirce coordinates. -/
theorem ext_peirce {Z W : Bicomplex ℝ} (h₁ : Z.peircePlus = W.peircePlus)
    (h₂ : Z.peirceMinus = W.peirceMinus) : Z = W := by
  apply peirceComplexAlgEquiv.injective
  exact Prod.ext (by simpa [peircePlus] using h₁) (by simpa [peirceMinus] using h₂)

lemma ePlus_sq_real : (ePlus : Bicomplex ℝ) ^ 2 = ePlus := by
  rw [sq]; exact isIdempotentElem_ePlus.eq

lemma eMinus_sq_real : (eMinus : Bicomplex ℝ) ^ 2 = eMinus := by
  rw [sq]; exact isIdempotentElem_eMinus.eq

lemma j_mul_ePlus_real : (j : Bicomplex ℝ) * ePlus = -i * ePlus :=
  ext_peirce (by simp) (by simp)

lemma j_mul_eMinus_real : (j : Bicomplex ℝ) * eMinus = i * eMinus :=
  ext_peirce (by simp) (by simp)

/-- Peirce idempotent decomposition of `Z : Bicomplex ℝ`:
`Z = ofComplexIReal Z.peircePlus * ePlus + ofComplexIReal Z.peirceMinus * eMinus`. -/
theorem eq_peircePlus_mul_ePlus_add_peirceMinus_mul_eMinus (Z : Bicomplex ℝ) :
    Z = ofComplexIReal Z.peircePlus * ePlus + ofComplexIReal Z.peirceMinus * eMinus :=
  ext_peirce (by simp) (by simp)

/-- Uniqueness and existence of the complex Peirce idempotent decomposition in `Bicomplex ℝ`. -/
theorem exists_unique_peirce_idempotent (Z : Bicomplex ℝ) :
    ∃! p : ℂ × ℂ, Z = ofComplexIReal p.1 * ePlus + ofComplexIReal p.2 * eMinus := by
  refine ⟨(Z.peircePlus, Z.peirceMinus),
    eq_peircePlus_mul_ePlus_add_peirceMinus_mul_eMinus Z, ?_⟩
  rintro ⟨c₁, c₂⟩ h
  exact Prod.ext (by simpa using congrArg peircePlus h.symm)
    (by simpa using congrArg peirceMinus h.symm)

/-- The idempotents `ePlus` and `eMinus` are `ℂ`-linearly independent over `ofComplexIReal`. -/
theorem peirce_linear_independent {c₁ c₂ : ℂ}
    (h : ofComplexIReal c₁ * ePlus + ofComplexIReal c₂ * eMinus = 0) :
    c₁ = 0 ∧ c₂ = 0 :=
  ⟨by simpa using congrArg peircePlus h, by simpa using congrArg peirceMinus h⟩

/-- Unit characterization in `Bicomplex ℝ` via complex Peirce coordinates. -/
theorem isUnit_iff_peirce (Z : Bicomplex ℝ) :
    IsUnit Z ↔ Z.peircePlus ≠ 0 ∧ Z.peirceMinus ≠ 0 := by
  simpa [peircePlus, peirceMinus] using (isUnit_iff_peirce_ne_zero (x := Z))

/-- Non-invertible elements of `Bicomplex ℝ` lie on the complex null cone
`ℂ ePlus ∪ ℂ eMinus`. -/
theorem non_isUnit_iff_null_cone (Z : Bicomplex ℝ) :
    ¬IsUnit Z ↔
      (∃ c : ℂ, Z = ofComplexIReal c * ePlus) ∨ (∃ c : ℂ, Z = ofComplexIReal c * eMinus) := by
  rw [isUnit_iff_peirce, not_and_or, not_ne_iff, not_ne_iff]
  constructor
  · rintro (h₁ | h₂)
    · exact Or.inr ⟨Z.peirceMinus, ext_peirce (by simp [h₁]) (by simp)⟩
    · exact Or.inl ⟨Z.peircePlus, ext_peirce (by simp) (by simp [h₂])⟩
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)

/-! ### 2. Isometric hyperbolic embedding `coeHyperbolic` -/

/-- Canonical `ℝ`-algebra embedding `SplitComplex ℝ →ₐ[ℝ] Bicomplex ℝ` sending
`β₁ + ω β₂ ↦ β₁ + ij β₂`. -/
def coeHyperbolic : SplitComplex ℝ →ₐ[ℝ] Bicomplex ℝ where
  toFun α := ⟨α.re, 0, 0, α.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' α γ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' α γ := by ext <;> simp
  commutes' r := by ext <;> simp

lemma coeHyperbolic_def (α : SplitComplex ℝ) :
    coeHyperbolic α = ⟨α.re, 0, 0, α.im⟩ := by rfl

@[simp, grind =] lemma re_coeHyperbolic (α : SplitComplex ℝ) :
    (coeHyperbolic α).re = α.re := by rfl

@[simp, grind =] lemma imI_coeHyperbolic (α : SplitComplex ℝ) :
    (coeHyperbolic α).imI = 0 := by rfl

@[simp, grind =] lemma imJ_coeHyperbolic (α : SplitComplex ℝ) :
    (coeHyperbolic α).imJ = 0 := by rfl

@[simp, grind =] lemma imIJ_coeHyperbolic (α : SplitComplex ℝ) :
    (coeHyperbolic α).imIJ = α.im := by rfl

@[simp] lemma coeHyperbolic_omega :
    coeHyperbolic (QuadraticAlgebra.omega : SplitComplex ℝ) = ij := by
  ext <;> simp

@[simp] lemma coeHyperbolic_ePlus :
    coeHyperbolic SplitComplex.ePlus = (ePlus : Bicomplex ℝ) := by
  ext <;> simp [coeHyperbolic_def, invOf_eq_inv]

@[simp] lemma coeHyperbolic_eMinus :
    coeHyperbolic SplitComplex.eMinus = (eMinus : Bicomplex ℝ) := by
  ext <;> simp [coeHyperbolic_def, invOf_eq_inv]

lemma coeHyperbolic_algebraMap (r : ℝ) :
    coeHyperbolic (algebraMap ℝ (SplitComplex ℝ) r) = (r : Bicomplex ℝ) := by
  ext <;> simp

@[simp] lemma peircePlus_coeHyperbolic (α : SplitComplex ℝ) :
    (coeHyperbolic α).peircePlus = SplitComplex.idempPlus α := by
  apply Complex.ext <;> simp [peircePlus_def, SplitComplex.idempPlus_def]

@[simp] lemma peirceMinus_coeHyperbolic (α : SplitComplex ℝ) :
    (coeHyperbolic α).peirceMinus = SplitComplex.idempMinus α := by
  apply Complex.ext <;> simp [peirceMinus_def, SplitComplex.idempMinus_def]

@[simp] lemma conjIJ_coeHyperbolic (α : SplitComplex ℝ) :
    conjIJ (coeHyperbolic α) = coeHyperbolic α := by
  ext <;> simp

@[simp] lemma conjI_coeHyperbolic (α : SplitComplex ℝ) :
    conjI (coeHyperbolic α) = coeHyperbolic (star α) := by
  ext <;> simp

@[simp] lemma conjJ_coeHyperbolic (α : SplitComplex ℝ) :
    conjJ (coeHyperbolic α) = coeHyperbolic (star α) := by
  ext <;> simp

theorem coeHyperbolic_injective : Function.Injective coeHyperbolic := by
  intro α γ h
  exact QuadraticAlgebra.ext (congrArg re h) (congrArg imIJ h)

/-- `coeHyperbolic` preserves the Euclidean norm identically: `‖coeHyperbolic α‖ = ‖α‖`. -/
@[simp] lemma norm_coeHyperbolic (α : SplitComplex ℝ) : ‖coeHyperbolic α‖ = ‖α‖ := by
  rw [norm_def, SplitComplex.norm_def]
  simp

theorem isometry_coeHyperbolic : Isometry coeHyperbolic :=
  isometry_iff_dist_eq.mpr fun α γ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_coeHyperbolic]

@[continuity, fun_prop]
lemma continuous_coeHyperbolic : Continuous coeHyperbolic :=
  isometry_coeHyperbolic.continuous

/-- Characterization of the hyperbolic subalgebra inside `Bicomplex ℝ`:
`Z ∈ Set.range coeHyperbolic ↔ conjIJ Z = Z`. -/
theorem mem_range_coeHyperbolic_iff (Z : Bicomplex ℝ) :
    Z ∈ Set.range coeHyperbolic ↔ conjIJ Z = Z := by
  constructor
  · rintro ⟨α, rfl⟩; simp
  · intro h
    have hi : Z.imI = 0 := by
      have := congrArg imI h
      simp at this
      linarith
    have hj : Z.imJ = 0 := by
      have := congrArg imJ h
      simp at this
      linarith
    refine ⟨⟨Z.re, Z.imIJ⟩, ?_⟩
    ext <;> simp [coeHyperbolic_def, hi, hj]

theorem mem_range_coeHyperbolic_iff_im (Z : Bicomplex ℝ) :
    Z ∈ Set.range coeHyperbolic ↔ Z.imI = 0 ∧ Z.imJ = 0 := by
  rw [mem_range_coeHyperbolic_iff]
  constructor
  · intro h
    have hi : Z.imI = 0 := by have := congrArg imI h; simp at this; linarith
    have hj : Z.imJ = 0 := by have := congrArg imJ h; simp at this; linarith
    exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩
    ext <;> simp [hi, hj]

/-- Characterization of the positive hyperbolic cone `coeHyperbolic '' {α | 0 ≤ α}` inside
`Bicomplex ℝ`. -/
theorem mem_range_coeHyperbolic_nonneg_iff (Z : Bicomplex ℝ) :
    (∃ α : SplitComplex ℝ, 0 ≤ α ∧ coeHyperbolic α = Z) ↔
      conjIJ Z = Z ∧ 0 ≤ Z.peircePlus.re ∧ 0 ≤ Z.peirceMinus.re := by
  constructor
  · rintro ⟨α, hα, rfl⟩
    rw [SplitComplex.nonneg_iff] at hα
    exact ⟨conjIJ_coeHyperbolic α, by simpa using hα.1, by simpa using hα.2⟩
  · rintro ⟨hconj, hp, hm⟩
    obtain ⟨α, rfl⟩ := (mem_range_coeHyperbolic_iff Z).mpr hconj
    refine ⟨α, SplitComplex.nonneg_iff.mpr ⟨?_, ?_⟩, rfl⟩
    · simpa using hp
    · simpa using hm

/-! ### 3. Hyperbolic modulus `hmod`, norm preservation, and Lipschitz continuity -/

/-- The $\mathbb{D}^+$-valued hyperbolic modulus
`|Z|_k = ‖Z.peircePlus‖ • SplitComplex.ePlus + ‖Z.peirceMinus‖ • SplitComplex.eMinus` on
`Bicomplex ℝ`. -/
def hmod (Z : Bicomplex ℝ) : SplitComplex ℝ :=
  ‖Z.peircePlus‖ • SplitComplex.ePlus + ‖Z.peirceMinus‖ • SplitComplex.eMinus

lemma hmod_def (Z : Bicomplex ℝ) :
    Z.hmod = ‖Z.peircePlus‖ • SplitComplex.ePlus + ‖Z.peirceMinus‖ • SplitComplex.eMinus := by rfl

@[simp, grind =] lemma idempPlus_hmod (Z : Bicomplex ℝ) :
    SplitComplex.idempPlus Z.hmod = ‖Z.peircePlus‖ := by
  rw [hmod_def]; simp

@[simp, grind =] lemma idempMinus_hmod (Z : Bicomplex ℝ) :
    SplitComplex.idempMinus Z.hmod = ‖Z.peirceMinus‖ := by
  rw [hmod_def]; simp

@[simp] lemma hmod_nonneg (Z : Bicomplex ℝ) : 0 ≤ Z.hmod := by
  rw [SplitComplex.nonneg_iff]
  simp [norm_nonneg]

@[simp] lemma hmod_zero : hmod 0 = 0 :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_one : hmod 1 = 1 :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_i : hmod i = 1 :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_j : hmod j = 1 :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_ij : hmod ij = 1 :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_ePlus : hmod (ePlus : Bicomplex ℝ) = SplitComplex.ePlus :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_eMinus : hmod (eMinus : Bicomplex ℝ) = SplitComplex.eMinus :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_neg (Z : Bicomplex ℝ) : hmod (-Z) = hmod Z :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_conjIJ (Z : Bicomplex ℝ) : hmod (conjIJ Z) = hmod Z :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_conjI (Z : Bicomplex ℝ) : hmod (conjI Z) = star (hmod Z) :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_conjJ (Z : Bicomplex ℝ) : hmod (conjJ Z) = star (hmod Z) :=
  SplitComplex.ext_idempotent (by simp) (by simp)

@[simp] lemma hmod_eq_zero_iff {Z : Bicomplex ℝ} : Z.hmod = 0 ↔ Z = 0 := by
  constructor
  · intro h
    have h1 : ‖Z.peircePlus‖ = 0 := by simpa using congrArg SplitComplex.idempPlus h
    have h2 : ‖Z.peirceMinus‖ = 0 := by simpa using congrArg SplitComplex.idempMinus h
    exact ext_peirce ((norm_eq_zero.mp h1).trans peircePlus_zero.symm)
      ((norm_eq_zero.mp h2).trans peirceMinus_zero.symm)
  · rintro rfl; exact hmod_zero

/-- Unit criterion via strict positivity of `hmod`: `IsUnit Z ↔ 0 ≺ Z.hmod`. -/
theorem isUnit_iff_strictPos_hmod {Z : Bicomplex ℝ} :
    IsUnit Z ↔ (0 : SplitComplex ℝ) ≺ Z.hmod := by
  rw [isUnit_iff_peirce, SplitComplex.strictLt_iff]
  simp [norm_pos_iff]

/-- Algebraic modulus identity `Z * conjIJ Z = coeHyperbolic (Z.hmod ^ 2)`. -/
theorem mul_conjIJ_eq_coeHyperbolic_hmod_sq (Z : Bicomplex ℝ) :
    Z * conjIJ Z = coeHyperbolic (Z.hmod ^ 2) := by
  apply ext_peirce
  · simp only [peircePlus_mul, peircePlus_conjIJ, peircePlus_coeHyperbolic,
      SplitComplex.idempPlus_pow, idempPlus_hmod, Complex.star_def, Complex.mul_conj']
    norm_cast
  · simp only [peirceMinus_mul, peirceMinus_conjIJ, peirceMinus_coeHyperbolic,
      SplitComplex.idempMinus_pow, idempMinus_hmod, Complex.star_def, Complex.mul_conj']
    norm_cast

@[simp] lemma hmod_mul (Z W : Bicomplex ℝ) : hmod (Z * W) = hmod Z * hmod W :=
  SplitComplex.ext_idempotent (by simp) (by simp)

lemma hmod_pow (Z : Bicomplex ℝ) (n : ℕ) : hmod (Z ^ n) = hmod Z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- Inversion compatibility: `hmod (Ring.inverse Z) = Ring.inverse (hmod Z)` for every
`Z : Bicomplex ℝ`. -/
theorem hmod_ringInverse (Z : Bicomplex ℝ) : hmod (Ring.inverse Z) = Ring.inverse (hmod Z) := by
  by_cases hZ : IsUnit Z
  · have hmod_unit : IsUnit Z.hmod := by
      rw [SplitComplex.isUnit_iff_idemp]
      obtain ⟨h1, h2⟩ := (isUnit_iff_peirce Z).mp hZ
      exact ⟨by simpa using h1, by simpa using h2⟩
    have hinv_plus : (Ring.inverse Z).peircePlus = Z.peircePlus⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← peircePlus_mul, Ring.inverse_mul_cancel Z hZ, peircePlus_one]
    have hinv_minus : (Ring.inverse Z).peirceMinus = Z.peirceMinus⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← peirceMinus_mul, Ring.inverse_mul_cancel Z hZ, peirceMinus_one]
    rw [SplitComplex.ringInverse_eq_of_isUnit hmod_unit]
    exact SplitComplex.ext_idempotent (by simp [hinv_plus]) (by simp [hinv_minus])
  · have hmod_not_unit : ¬IsUnit Z.hmod := by
      rw [SplitComplex.isUnit_iff_idemp]
      intro ⟨h1, h2⟩
      exact hZ ((isUnit_iff_peirce Z).mpr ⟨by simpa using h1, by simpa using h2⟩)
    rw [Ring.inverse_non_unit Z hZ, Ring.inverse_non_unit Z.hmod hmod_not_unit, hmod_zero]

@[simp] lemma hmod_coe (r : ℝ) :
    hmod (r : Bicomplex ℝ) = algebraMap ℝ (SplitComplex ℝ) |r| :=
  SplitComplex.ext_idempotent (by simp [Real.norm_eq_abs]) (by simp [Real.norm_eq_abs])

lemma hmod_algebraMap_real (r : ℝ) :
    hmod (algebraMap ℝ (Bicomplex ℝ) r) = algebraMap ℝ (SplitComplex ℝ) |r| := by
  simp

@[simp] lemma hmod_smul_real (r : ℝ) (Z : Bicomplex ℝ) : hmod (r • Z) = |r| • hmod Z :=
  SplitComplex.ext_idempotent (by simp) (by simp)

lemma hmod_ofComplexIReal (c : ℂ) :
    hmod (ofComplexIReal c) = algebraMap ℝ (SplitComplex ℝ) ‖c‖ :=
  SplitComplex.ext_idempotent (by simp) (by simp)

theorem hmod_coeHyperbolic (α : SplitComplex ℝ) :
    hmod (coeHyperbolic α) = SplitComplex.habs α :=
  SplitComplex.ext_idempotent (by simp [Real.norm_eq_abs]) (by simp [Real.norm_eq_abs])

lemma hmod_coeHyperbolic_of_nonneg {α : SplitComplex ℝ} (hα : 0 ≤ α) :
    hmod (coeHyperbolic α) = α := by
  rw [hmod_coeHyperbolic, SplitComplex.habs_of_nonneg hα]

theorem hmod_add_le (Z W : Bicomplex ℝ) : hmod (Z + W) ≤ hmod Z + hmod W :=
  SplitComplex.le_def.mpr
    ⟨by simpa using norm_add_le Z.peircePlus W.peircePlus,
     by simpa using norm_add_le Z.peirceMinus W.peirceMinus⟩

theorem habs_hmod_sub_hmod_le (Z W : Bicomplex ℝ) :
    SplitComplex.habs (hmod Z - hmod W) ≤ hmod (Z - W) :=
  SplitComplex.le_def.mpr
    ⟨by simpa using abs_norm_sub_norm_le Z.peircePlus W.peircePlus,
     by simpa using abs_norm_sub_norm_le Z.peirceMinus W.peirceMinus⟩

/-- Idempotent parallelogram identity for `hmod`:
`|Z + W|_k^2 + |Z - W|_k^2 = 2 (|Z|_k^2 + |W|_k^2)`. -/
theorem idempotent_parallelogram (Z W : Bicomplex ℝ) :
    hmod (Z + W) ^ 2 + hmod (Z - W) ^ 2 = 2 • (hmod Z ^ 2 + hmod W ^ 2) := by
  refine SplitComplex.ext_idempotent ?_ ?_
  · simp only [two_smul, SplitComplex.idempPlus_add, SplitComplex.idempPlus_pow, idempPlus_hmod,
      peircePlus_add, peircePlus_sub]
    linarith [parallelogram_law_with_norm ℂ Z.peircePlus W.peircePlus]
  · simp only [two_smul, SplitComplex.idempMinus_add, SplitComplex.idempMinus_pow, idempMinus_hmod,
      peirceMinus_add, peirceMinus_sub]
    linarith [parallelogram_law_with_norm ℂ Z.peirceMinus W.peirceMinus]

/-- Exact Euclidean norm preservation: `‖Z.hmod‖ = ‖Z‖` for every `Z : Bicomplex ℝ`. -/
@[simp] theorem norm_hmod (Z : Bicomplex ℝ) : ‖Z.hmod‖ = ‖Z‖ := by
  have hsq : ‖Z.hmod‖ ^ 2 = ‖Z‖ ^ 2 := by
    rw [SplitComplex.norm_sq_eq_idemp, norm_sq_eq_peirce]
    simp [peircePlus_def, peirceMinus_def, peirceComplexAlgEquiv_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `peirceSpectralNorm Z` equals `SplitComplex.idempMaxNorm (Z.hmod)`. -/
theorem peirceSpectralNorm_eq_idempMaxNorm_hmod (Z : Bicomplex ℝ) :
    peirceSpectralNorm Z = SplitComplex.idempMaxNorm Z.hmod := by
  rw [peirceSpectralNorm_def, SplitComplex.idempMaxNorm_def, idempPlus_hmod, idempMinus_hmod]
  simp only [abs_norm]
  rfl

/-- `Z.hmod ≤ algebraMap ℝ (SplitComplex ℝ) (peirceSpectralNorm Z)`. -/
theorem hmod_le_algebraMap_peirceSpectralNorm (Z : Bicomplex ℝ) :
    Z.hmod ≤ algebraMap ℝ (SplitComplex ℝ) (peirceSpectralNorm Z) := by
  rw [peirceSpectralNorm_eq_idempMaxNorm_hmod]
  have h := SplitComplex.le_algebraMap_idempMaxNorm Z.hmod
  rwa [SplitComplex.habs_of_nonneg (hmod_nonneg Z)] at h

/-- `Z.hmod ≤ algebraMap ℝ (SplitComplex ℝ) (√2 * ‖Z‖)`. -/
theorem hmod_le_algebraMap_sqrt_two_mul_norm (Z : Bicomplex ℝ) :
    Z.hmod ≤ algebraMap ℝ (SplitComplex ℝ) (√2 * ‖Z‖) := by
  rw [← norm_hmod Z]
  have h := SplitComplex.habs_le_algebraMap_sqrt_two_mul_norm Z.hmod
  rwa [SplitComplex.habs_of_nonneg (hmod_nonneg Z)] at h

/-- `hmod : Bicomplex ℝ → SplitComplex ℝ` is `1`-Lipschitz under the Euclidean norms. -/
theorem lipschitz_hmod : LipschitzWith 1 (hmod : Bicomplex ℝ → SplitComplex ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun Z W ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← SplitComplex.norm_habs (Z.hmod - W.hmod), ← norm_hmod (Z - W)]
  exact SplitComplex.norm_le_norm_of_nonneg_of_le (SplitComplex.habs_nonneg _)
    (habs_hmod_sub_hmod_le Z W)

@[continuity, fun_prop]
lemma continuous_hmod : Continuous (hmod : Bicomplex ℝ → SplitComplex ℝ) :=
  lipschitz_hmod.continuous

end PaperLib.Bicomplex

end
