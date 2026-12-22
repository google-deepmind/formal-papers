module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.Matrix.Cayley

import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Accretive Boundary Impedances, Cayley Scattering Duality, and the Optical Theorem

This module develops the operator-theoretic boundary scattering calculus on real and complex inner
product and Hilbert spaces, connecting passive and dissipative boundary impedances to contractive
and unitary scattering operators and to the generalized and unitary optical theorems:

1. **Accretive and uniformly accretive operators**: `IsAccretive` and `IsUniformlyAccretive`,
   closure under `0`, `1`, addition, nonnegative real scaling, positivity, and linear isometric
   conjugation, numerical-range and adjoint characterizations, and Lax–Milgram invertibility of
   `1 + Z` with resolvent bound `‖Ring.inverse (1 + Z)‖ ≤ 1`.
2. **Impedance–scattering Cayley duality**: `impedanceToScattering` $\mathcal{C}(Z) = (Z - I)(I +
   Z)^{-1}$ and `scatteringToImpedance` $\mathcal{C}^{-1}(S) = (I + S)(I - S)^{-1}$, resolvent
   identities, mutual inversion, adjoint naturality, and the bundled equivalence
   `cayleyImpedanceEquiv`.
3. **Boundary power balance, passivity, unitarity, strict absorption, and Hermitian Cayley bridge**:
   `‖x‖ ^ 2 - ‖impedanceToScattering Z x‖ ^ 2 = 4 * re ⟪(1 + Z)⁻¹ x, Z ((1 + Z)⁻¹ x)⟫`,
   passivity `‖impedanceToScattering Z‖ ≤ 1 ↔ IsAccretive Z`, unitarity over `ℂ` iff
   `Z.adjoint = -Z`, quantitative strict contraction under uniform accretivity, and the reactive
   Hermitian matrix specialization bridging `-i K` to `-K.cayley` (`Matrix.cayley`).
4. **Forward transition operator and generalized/unitary optical theorems**:
   `scatteringTransition` $T(S) = -i(S - I)$, the operator optical identity
   `1 - S.adjoint * S = i • (T.adjoint - T) - T.adjoint * T`, the vector extinction–scattering–
   absorption balance, passive extinction characterization, the unitary optical theorem
   (`optical_theorem_tfae`), and explicit lossless, absorptive, and amplifying gain impedance
   witnesses on nontrivial complex Hilbert spaces.

## Main declarations

- `PaperLib.ContinuousLinearMap.IsAccretive`, `PaperLib.ContinuousLinearMap.IsUniformlyAccretive`
- `PaperLib.ContinuousLinearMap.impedanceToScattering`,
  `PaperLib.ContinuousLinearMap.scatteringToImpedance`,
  `PaperLib.ContinuousLinearMap.cayleyImpedanceEquiv`,
  `PaperLib.ContinuousLinearMap.scatteringTransition`
- `PaperLib.ContinuousLinearMap.IsAccretive.isUnit_one_add`,
  `PaperLib.ContinuousLinearMap.IsAccretive.opNorm_inverse_one_add_le_one`
- `PaperLib.ContinuousLinearMap.norm_sq_sub_norm_impedanceToScattering_sq`,
  `PaperLib.ContinuousLinearMap.opNorm_impedanceToScattering_le_one_iff`,
  `PaperLib.ContinuousLinearMap.impedanceToScattering_mem_unitary_iff`,
  `PaperLib.ContinuousLinearMap.IsUniformlyAccretive.opNorm_impedanceToScattering_sq_le`,
  `PaperLib.ContinuousLinearMap.IsUniformlyAccretive.opNorm_impedanceToScattering_lt_one`
- `PaperLib.Matrix.neg_I_smul_sub_one_mul_inv_one_add_neg_I_smul`,
  `PaperLib.ContinuousLinearMap.impedanceToScattering_neg_I_smul_toEuclideanLin`,
  `PaperLib.ContinuousLinearMap.impedanceToScattering_neg_I_smul_toEuclideanLin_mem_unitary`
- `PaperLib.ContinuousLinearMap.one_sub_adjoint_mul_self_eq_scatteringTransition`,
  `PaperLib.ContinuousLinearMap.two_mul_im_inner_scatteringTransition`,
  `PaperLib.ContinuousLinearMap.opNorm_le_one_iff_norm_scatteringTransition_sq_le`,
  `PaperLib.ContinuousLinearMap.optical_theorem_tfae`,
  `PaperLib.ContinuousLinearMap.exists_lossless_absorptive_gain_impedances`

## References

* Petr N. Vabishchevich, *Splitting Schemes for Some Second-Order Evolution Equations*,
  arXiv:2011.08585 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Accretive Impedance Operators, Cayley Transforms, and Transition Operator -/

section AccretiveDefs

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A bounded linear operator `Z : H →L[𝕜] H` on a real or complex inner product space is
*accretive* (or *passive*) if `0 ≤ RCLike.re ⟪x, Z x⟫_𝕜` for every `x : H`. -/
def IsAccretive (Z : H →L[𝕜] H) : Prop := ∀ x : H, 0 ≤ RCLike.re ⟪x, Z x⟫_𝕜

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsAccretive`. -/
theorem isAccretive_def (Z : H →L[𝕜] H) :
    IsAccretive Z = ∀ x : H, 0 ≤ RCLike.re ⟪x, Z x⟫_𝕜 := by rfl

/-- Equivalence characterization of `PaperLib.ContinuousLinearMap.IsAccretive`. -/
@[grind =]
theorem isAccretive_iff {Z : H →L[𝕜] H} :
    IsAccretive Z ↔ ∀ x : H, 0 ≤ RCLike.re ⟪x, Z x⟫_𝕜 := by exact Iff.rfl

/-- The zero operator is accretive. -/
theorem isAccretive_zero : IsAccretive (0 : H →L[𝕜] H) := fun x ↦ by simp

/-- The identity operator `1 : H →L[𝕜] H` is accretive. -/
theorem isAccretive_one : IsAccretive (1 : H →L[𝕜] H) := fun x ↦ by
  rw [one_apply_eq_self, inner_self_eq_norm_sq]; exact sq_nonneg ‖x‖

/-- The sum of two accretive operators is accretive. -/
theorem IsAccretive.add {Z W : H →L[𝕜] H} (hZ : IsAccretive Z) (hW : IsAccretive W) :
    IsAccretive (Z + W) := fun x ↦ by
  rw [add_apply, inner_add_right, map_add]; exact add_nonneg (hZ x) (hW x)

/-- Scaling an accretive operator by `(c : 𝕜)` for `0 ≤ c` preserves accretivity. -/
theorem IsAccretive.ofReal_smul_of_nonneg {Z : H →L[𝕜] H} (hZ : IsAccretive Z) {c : ℝ}
    (hc : 0 ≤ c) : IsAccretive ((c : 𝕜) • Z) := fun x ↦ by
  rw [smul_apply, inner_smul_right, RCLike.re_ofReal_mul]; exact mul_nonneg hc (hZ x)

/-- Scaling an accretive operator by a nonnegative real scalar `0 ≤ c` preserves accretivity. -/
theorem IsAccretive.smul_of_nonneg [SMul ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {Z : H →L[𝕜] H} (hZ : IsAccretive Z) {c : ℝ} (hc : 0 ≤ c) : IsAccretive (c • Z) := by
  have hcZ : c • Z = (c : 𝕜) • Z := by
    simpa only [RCLike.real_smul_eq_coe_mul, mul_one, one_smul] using
      (smul_assoc c (1 : 𝕜) Z).symm
  exact hcZ ▸ hZ.ofReal_smul_of_nonneg hc

/-- Every positive operator (`ContinuousLinearMap.IsPositive`) is accretive. -/
theorem IsPositive.isAccretive {Z : H →L[𝕜] H} (hZ : Z.IsPositive) : IsAccretive Z := fun x ↦ by
  rw [inner_re_symm]; exact hZ.re_inner_nonneg_left x

/-- Conjugation by a linear isometric equivalence `U : K ≃ₗᵢ[𝕜] H` preserves `IsAccretive`. -/
theorem isAccretive_conj_linearIsometryEquiv {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] (U : K ≃ₗᵢ[𝕜] H) {Z : H →L[𝕜] H} :
    IsAccretive ((U.symm : H →L[𝕜] K) ∘L Z ∘L (U : K →L[𝕜] H)) ↔ IsAccretive Z := by
  simp only [isAccretive_iff, comp_apply, LinearIsometryEquiv.coe_coe'']
  exact ⟨fun h x ↦ by simpa [← U.inner_map_map, U.apply_symm_apply] using h (U.symm x),
    fun h y ↦ by simpa [← U.inner_map_map, U.apply_symm_apply] using h (U y)⟩

/-- A bounded linear operator `Z : H →L[𝕜] H` is *uniformly accretive* with constant `γ : ℝ` if
`0 < γ` and `γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Z x⟫_𝕜` for all `x : H`. -/
def IsUniformlyAccretive (Z : H →L[𝕜] H) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ x : H, γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Z x⟫_𝕜

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsUniformlyAccretive`. -/
theorem isUniformlyAccretive_def (Z : H →L[𝕜] H) (γ : ℝ) :
    IsUniformlyAccretive Z γ = (0 < γ ∧ ∀ x : H, γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Z x⟫_𝕜) := by rfl

/-- Equivalence characterization of `PaperLib.ContinuousLinearMap.IsUniformlyAccretive`. -/
@[grind =]
theorem isUniformlyAccretive_iff {Z : H →L[𝕜] H} {γ : ℝ} :
    IsUniformlyAccretive Z γ ↔ 0 < γ ∧ ∀ x : H, γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Z x⟫_𝕜 := by
  exact Iff.rfl

/-- The coercivity constant `γ` of a uniformly accretive operator is strictly positive. -/
theorem IsUniformlyAccretive.pos {Z : H →L[𝕜] H} {γ : ℝ} (hZ : IsUniformlyAccretive Z γ) :
    0 < γ := hZ.1

/-- Pointwise quadratic-form lower bound `γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Z x⟫_𝕜` of a uniformly
accretive operator. -/
theorem IsUniformlyAccretive.le_re_inner {Z : H →L[𝕜] H} {γ : ℝ}
    (hZ : IsUniformlyAccretive Z γ) (x : H) : γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Z x⟫_𝕜 := hZ.2 x

/-- The identity operator `1 : H →L[𝕜] H` is uniformly accretive with constant `1`. -/
theorem isUniformlyAccretive_one : IsUniformlyAccretive (1 : H →L[𝕜] H) 1 :=
  ⟨one_pos, fun x ↦ by rw [one_apply_eq_self, inner_self_eq_norm_sq, one_mul]⟩

/-- Every uniformly accretive operator is accretive. -/
theorem IsUniformlyAccretive.isAccretive {Z : H →L[𝕜] H} {γ : ℝ}
    (hZ : IsUniformlyAccretive Z γ) : IsAccretive Z := fun x ↦
  (mul_nonneg hZ.1.le (sq_nonneg ‖x‖)).trans (hZ.2 x)

/-- On a nontrivial inner product space, the zero operator is not uniformly accretive for any
constant `γ : ℝ` (whereas `0` is accretive by `isAccretive_zero`). -/
theorem not_isUniformlyAccretive_zero [Nontrivial H] (γ : ℝ) :
    ¬ IsUniformlyAccretive (0 : H →L[𝕜] H) γ := by
  rintro ⟨hγ, h⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv0 := h v
  simp only [zero_apply, inner_zero_right, map_zero] at hv0
  exact not_lt.mpr hv0 (mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hv)))

/-- The *impedance-to-scattering Cayley transform* `(Z - 1) * Ring.inverse (1 + Z)` of a bounded
operator `Z : H →L[𝕜] H` (which equals `(Z - I)(I + Z)⁻¹` whenever `1 + Z` is invertible). -/
noncomputable def impedanceToScattering (Z : H →L[𝕜] H) : H →L[𝕜] H :=
  (Z - 1) * Ring.inverse (1 + Z)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.impedanceToScattering`. -/
theorem impedanceToScattering_def (Z : H →L[𝕜] H) :
    impedanceToScattering Z = (Z - 1) * Ring.inverse (1 + Z) := by rfl

/-- Matched unit boundary impedance `1` maps to zero reflection. -/
@[simp]
theorem impedanceToScattering_one : impedanceToScattering (1 : H →L[𝕜] H) = 0 := by
  simp [impedanceToScattering_def]

/-- Dirichlet/short-circuit zero impedance `0` maps to `-1`. -/
@[simp]
theorem impedanceToScattering_zero : impedanceToScattering (0 : H →L[𝕜] H) = -1 := by
  simp [impedanceToScattering_def]

/-- The *scattering-to-impedance Cayley transform* `(1 + S) * Ring.inverse (1 - S)` of a bounded
operator `S : H →L[𝕜] H` (which equals `(I + S)(I - S)⁻¹` whenever `1 - S` is invertible). -/
noncomputable def scatteringToImpedance (S : H →L[𝕜] H) : H →L[𝕜] H :=
  (1 + S) * Ring.inverse (1 - S)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.scatteringToImpedance`. -/
theorem scatteringToImpedance_def (S : H →L[𝕜] H) :
    scatteringToImpedance S = (1 + S) * Ring.inverse (1 - S) := by rfl

/-- Zero reflection `0` corresponds to the matched unit impedance `1`. -/
@[simp]
theorem scatteringToImpedance_zero : scatteringToImpedance (0 : H →L[𝕜] H) = 1 := by
  simp [scatteringToImpedance_def]

/-- Sign-inverting reflection `-1` corresponds to zero impedance `0`. -/
@[simp]
theorem scatteringToImpedance_neg_one : scatteringToImpedance (-1 : H →L[𝕜] H) = 0 := by
  simp [scatteringToImpedance_def]

end AccretiveDefs

section TransitionDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The *forward transition operator* (or *$T$-matrix*) `(-Complex.I) • (S - 1)` associated with a
scattering operator `S : H →L[ℂ] H`, satisfying `1 + Complex.I • scatteringTransition S = S`. -/
noncomputable def scatteringTransition (S : H →L[ℂ] H) : H →L[ℂ] H := (-Complex.I) • (S - 1)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.scatteringTransition`. -/
theorem scatteringTransition_def (S : H →L[ℂ] H) :
    scatteringTransition S = (-Complex.I) • (S - 1) := by rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.scatteringTransition`. -/
@[simp, grind =]
theorem scatteringTransition_apply (S : H →L[ℂ] H) (x : H) :
    scatteringTransition S x = (-Complex.I) • (S x - x) := by
  simp [scatteringTransition_def, sub_apply, one_def]

/-- Reconstruction of `S = 1 + Complex.I • scatteringTransition S` from its transition operator.
-/
@[simp]
theorem one_add_I_smul_scatteringTransition (S : H →L[ℂ] H) :
    1 + Complex.I • scatteringTransition S = S := by
  rw [scatteringTransition_def, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    add_sub_cancel]

/-- Trivial (transparent) scattering `1` has vanishing transition operator. -/
@[simp]
theorem scatteringTransition_one : scatteringTransition (1 : H →L[ℂ] H) = 0 := by
  simp [scatteringTransition_def]

end TransitionDef

/-! ### Numerical-Range Characterization, Lax–Milgram Invertibility, and Cayley Duality -/

section CayleyDuality

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An operator `Z : H →L[𝕜] H` is accretive if and only if every point `w` in its numerical range
`Z.numericalRange` has nonnegative real part `0 ≤ RCLike.re w`. -/
theorem isAccretive_iff_numericalRange {Z : H →L[𝕜] H} :
    IsAccretive Z ↔ ∀ w ∈ Z.numericalRange, 0 ≤ RCLike.re w := by
  refine ⟨fun hZ w hw ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_numericalRange_iff.mp hw; exact hZ x
  · by_cases hx : x = 0
    · simp [hx]
    · set u : H := ((‖x‖ : 𝕜)⁻¹) • x
      have hne : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hquad : ⟪x, Z x⟫_𝕜 = ((‖x‖ ^ 2 : ℝ) : 𝕜) * ⟪u, Z u⟫_𝕜 := by
        conv_lhs => rw [show x = (‖x‖ : 𝕜) • u by rw [smul_smul, mul_inv_cancel₀ hne, one_smul]]
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.ofReal_pow]
        ring
      rw [hquad, RCLike.re_ofReal_mul]
      exact mul_nonneg (sq_nonneg ‖x‖) (h _ (Z.inner_apply_self_mem_numericalRange hu))

/-- On a complete Hilbert space, `Z.adjoint` is accretive if and only if `Z` is accretive. -/
theorem isAccretive_adjoint_iff [CompleteSpace H] {Z : H →L[𝕜] H} :
    IsAccretive Z.adjoint ↔ IsAccretive Z := by
  simp only [isAccretive_iff]
  exact forall_congr' fun x ↦ by rw [adjoint_inner_right, inner_re_symm]

/-- Every accretive operator `Z` satisfies the lower norm estimate `‖x‖ ≤ ‖(1 + Z) x‖`. -/
theorem IsAccretive.norm_le_one_add {Z : H →L[𝕜] H} (hZ : IsAccretive Z) (x : H) :
    ‖x‖ ≤ ‖(1 + Z) x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hsq : ‖x‖ ^ 2 ≤ ‖x‖ * ‖(1 + Z) x‖ := calc
      ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + RCLike.re ⟪x, Z x⟫_𝕜 := le_add_of_nonneg_right (hZ x)
      _ = RCLike.re ⟪x, (1 + Z) x⟫_𝕜 := by
        rw [add_apply, one_apply_eq_self, inner_add_right, map_add, inner_self_eq_norm_sq]
      _ ≤ ‖⟪x, (1 + Z) x⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖(1 + Z) x‖ := norm_inner_le_norm _ _
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp (by rwa [sq] at hsq)

/-- **Lax–Milgram invertibility for accretive operators**: on a complete Hilbert space, `1 + Z` is
invertible (`IsUnit (1 + Z)`) for every accretive operator `Z : H →L[𝕜] H`. -/
theorem IsAccretive.isUnit_one_add [CompleteSpace H] {Z : H →L[𝕜] H} (hZ : IsAccretive Z) :
    IsUnit (1 + Z) := by
  refine isUnit_of_forall_le_norm_inner_map (1 + Z) (c := 1) one_pos fun x ↦ ?_
  rw [NNReal.coe_one, mul_one, norm_inner_symm]
  calc ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + RCLike.re ⟪x, Z x⟫_𝕜 := le_add_of_nonneg_right (hZ x)
    _ = RCLike.re ⟪x, (1 + Z) x⟫_𝕜 := by
      rw [add_apply, one_apply_eq_self, inner_add_right, map_add, inner_self_eq_norm_sq]
    _ ≤ ‖⟪x, (1 + Z) x⟫_𝕜‖ := RCLike.re_le_norm _

/-- For every accretive operator `Z`, the generalized resolvent `Ring.inverse (1 + Z)` is a
contraction: `‖Ring.inverse (1 + Z)‖ ≤ 1`. -/
theorem IsAccretive.opNorm_inverse_one_add_le_one {Z : H →L[𝕜] H}
    (hZ : IsAccretive Z) : ‖Ring.inverse (1 + Z)‖ ≤ 1 :=
  norm_ringInverse_le_of_forall_norm_le zero_le_one fun x ↦ by
    simpa only [one_mul] using hZ.norm_le_one_add x

/-- Resolvent expansion `impedanceToScattering Z = 1 - (2 : 𝕜) • Ring.inverse (1 + Z)` when
`1 + Z` is invertible. -/
theorem impedanceToScattering_eq_one_sub_two_smul {Z : H →L[𝕜] H} (hZ : IsUnit (1 + Z)) :
    impedanceToScattering Z = 1 - (2 : 𝕜) • Ring.inverse (1 + Z) := by
  have hsub : Z - 1 = (1 + Z) - (2 : 𝕜) • (1 : H →L[𝕜] H) := by module
  rw [impedanceToScattering_def, hsub, sub_mul, Ring.mul_inverse_cancel _ hZ, smul_mul_assoc,
    one_mul]

/-- When `1 + Z` is invertible, `1 - impedanceToScattering Z = (2 : 𝕜) • Ring.inverse (1 + Z)`.
-/
theorem one_sub_impedanceToScattering {Z : H →L[𝕜] H} (hZ : IsUnit (1 + Z)) :
    1 - impedanceToScattering Z = (2 : 𝕜) • Ring.inverse (1 + Z) := by
  rw [impedanceToScattering_eq_one_sub_two_smul hZ, sub_sub_cancel]

/-- When `1 + Z` is invertible,
`1 + impedanceToScattering Z = ((2 : 𝕜) • Z) * Ring.inverse (1 + Z)`. -/
theorem one_add_impedanceToScattering {Z : H →L[𝕜] H} (hZ : IsUnit (1 + Z)) :
    1 + impedanceToScattering Z = ((2 : 𝕜) • Z) * Ring.inverse (1 + Z) := by
  have hadd : (1 + Z) + (Z - 1) = (2 : 𝕜) • Z := by module
  conv_lhs => rw [← Ring.mul_inverse_cancel (1 + Z) hZ, impedanceToScattering_def, ← add_mul, hadd]

/-- When `1 + Z` is invertible, `1 - impedanceToScattering Z` is invertible. -/
theorem isUnit_one_sub_impedanceToScattering {Z : H →L[𝕜] H} (hZ : IsUnit (1 + Z)) :
    IsUnit (1 - impedanceToScattering Z) := by
  rw [one_sub_impedanceToScattering hZ, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (two_ne_zero (α := 𝕜))).map (algebraMap 𝕜 _)).mul hZ.ringInverse

/-- When `1 + Z` is invertible,
`Ring.inverse (1 - impedanceToScattering Z) = (2 : 𝕜)⁻¹ • (1 + Z)`. -/
theorem inverse_one_sub_impedanceToScattering {Z : H →L[𝕜] H} (hZ : IsUnit (1 + Z)) :
    Ring.inverse (1 - impedanceToScattering Z) = (2 : 𝕜)⁻¹ • (1 + Z) := by
  rw [one_sub_impedanceToScattering hZ, Algebra.smul_def,
    Ring.inverse_mul (Or.inr hZ.ringInverse), Ring.inverse_inverse hZ,
    ← map_inv_eq_ringInverse_map, ← Algebra.commutes, ← Algebra.smul_def]

/-- Left inverse law of the impedance–scattering Cayley correspondence: if `IsUnit (1 + Z)`, then
`scatteringToImpedance (impedanceToScattering Z) = Z`. -/
theorem scatteringToImpedance_impedanceToScattering {Z : H →L[𝕜] H} (hZ : IsUnit (1 + Z)) :
    scatteringToImpedance (impedanceToScattering Z) = Z := by
  rw [scatteringToImpedance_def, one_add_impedanceToScattering hZ,
    inverse_one_sub_impedanceToScattering hZ, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0), one_smul, mul_assoc,
    Ring.inverse_mul_cancel _ hZ, mul_one]

/-- Adjoint naturality of `impedanceToScattering`: when `1 + Z` is invertible on a complete Hilbert
space, `(impedanceToScattering Z).adjoint = impedanceToScattering Z.adjoint`. -/
theorem adjoint_impedanceToScattering [CompleteSpace H] {Z : H →L[𝕜] H} (hZ : IsUnit (1 + Z)) :
    (impedanceToScattering Z).adjoint = impedanceToScattering Z.adjoint := by
  have h1 : (1 : H →L[𝕜] H).adjoint = 1 := by rw [one_def, adjoint_id]
  have hZadj : IsUnit (1 + Z.adjoint) := by
    rw [show 1 + Z.adjoint = (1 + Z).adjoint by rw [map_add, h1], isUnit_adjoint_iff]; exact hZ
  rw [impedanceToScattering_eq_one_sub_two_smul hZ,
    impedanceToScattering_eq_one_sub_two_smul hZadj, map_sub, h1,
    map_smulₛₗ, map_ofNat, ← ringInverse_adjoint, map_add, h1]

/-- Dual resolvent expansion `scatteringToImpedance S = (2 : 𝕜) • Ring.inverse (1 - S) - 1` when
`1 - S` is invertible. -/
theorem scatteringToImpedance_eq_two_smul_sub_one {S : H →L[𝕜] H} (hS : IsUnit (1 - S)) :
    scatteringToImpedance S = (2 : 𝕜) • Ring.inverse (1 - S) - 1 := by
  have hadd : 1 + S = (2 : 𝕜) • (1 : H →L[𝕜] H) - (1 - S) := by module
  rw [scatteringToImpedance_def, hadd, sub_mul, smul_mul_assoc, one_mul,
    Ring.mul_inverse_cancel _ hS]

/-- When `1 - S` is invertible, `1 + scatteringToImpedance S = (2 : 𝕜) • Ring.inverse (1 - S)`.
-/
theorem one_add_scatteringToImpedance {S : H →L[𝕜] H} (hS : IsUnit (1 - S)) :
    1 + scatteringToImpedance S = (2 : 𝕜) • Ring.inverse (1 - S) := by
  rw [scatteringToImpedance_eq_two_smul_sub_one hS, add_sub_cancel]

/-- When `1 - S` is invertible,
`scatteringToImpedance S - 1 = ((2 : 𝕜) • S) * Ring.inverse (1 - S)`. -/
theorem scatteringToImpedance_sub_one {S : H →L[𝕜] H} (hS : IsUnit (1 - S)) :
    scatteringToImpedance S - 1 = ((2 : 𝕜) • S) * Ring.inverse (1 - S) := by
  have hsub : (1 + S) - (1 - S) = (2 : 𝕜) • S := by module
  calc scatteringToImpedance S - 1
      = (1 + S) * Ring.inverse (1 - S) - (1 - S) * Ring.inverse (1 - S) := by
          rw [scatteringToImpedance_def, Ring.mul_inverse_cancel _ hS]
    _ = ((2 : 𝕜) • S) * Ring.inverse (1 - S) := by rw [← sub_mul, hsub]

/-- When `1 - S` is invertible, `1 + scatteringToImpedance S` is invertible. -/
theorem isUnit_one_add_scatteringToImpedance {S : H →L[𝕜] H} (hS : IsUnit (1 - S)) :
    IsUnit (1 + scatteringToImpedance S) := by
  rw [one_add_scatteringToImpedance hS, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (two_ne_zero (α := 𝕜))).map (algebraMap 𝕜 _)).mul hS.ringInverse

/-- When `1 - S` is invertible,
`Ring.inverse (1 + scatteringToImpedance S) = (2 : 𝕜)⁻¹ • (1 - S)`. -/
theorem inverse_one_add_scatteringToImpedance {S : H →L[𝕜] H} (hS : IsUnit (1 - S)) :
    Ring.inverse (1 + scatteringToImpedance S) = (2 : 𝕜)⁻¹ • (1 - S) := by
  rw [one_add_scatteringToImpedance hS, Algebra.smul_def,
    Ring.inverse_mul (Or.inr hS.ringInverse), Ring.inverse_inverse hS,
    ← map_inv_eq_ringInverse_map, ← Algebra.commutes, ← Algebra.smul_def]

/-- Right inverse law of the impedance–scattering Cayley correspondence: if `IsUnit (1 - S)`, then
`impedanceToScattering (scatteringToImpedance S) = S`. -/
theorem impedanceToScattering_scatteringToImpedance {S : H →L[𝕜] H} (hS : IsUnit (1 - S)) :
    impedanceToScattering (scatteringToImpedance S) = S := by
  rw [impedanceToScattering_def, scatteringToImpedance_sub_one hS,
    inverse_one_add_scatteringToImpedance hS, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0), one_smul, mul_assoc,
    Ring.inverse_mul_cancel _ hS, mul_one]

/-- Adjoint naturality of `scatteringToImpedance`: when `1 - S` is invertible on a complete Hilbert
space, `(scatteringToImpedance S).adjoint = scatteringToImpedance S.adjoint`. -/
theorem adjoint_scatteringToImpedance [CompleteSpace H] {S : H →L[𝕜] H} (hS : IsUnit (1 - S)) :
    (scatteringToImpedance S).adjoint = scatteringToImpedance S.adjoint := by
  have h1 : (1 : H →L[𝕜] H).adjoint = 1 := by rw [one_def, adjoint_id]
  have hSadj : IsUnit (1 - S.adjoint) := by
    rw [show 1 - S.adjoint = (1 - S).adjoint by rw [map_sub, h1], isUnit_adjoint_iff]; exact hS
  rw [scatteringToImpedance_eq_two_smul_sub_one hS,
    scatteringToImpedance_eq_two_smul_sub_one hSadj, map_sub, h1,
    map_smulₛₗ, map_ofNat, ← ringInverse_adjoint, map_sub, h1]

variable (𝕜 H) in
/-- The bundled mutual-inverse Cayley equivalence between admissible boundary impedances
`{Z : H →L[𝕜] H // IsUnit (1 + Z)}` and non-resonant scattering operators
`{S : H →L[𝕜] H // IsUnit (1 - S)}`. -/
noncomputable def cayleyImpedanceEquiv :
    {Z : H →L[𝕜] H // IsUnit (1 + Z)} ≃ {S : H →L[𝕜] H // IsUnit (1 - S)} where
  toFun Z := ⟨impedanceToScattering Z.val, isUnit_one_sub_impedanceToScattering Z.property⟩
  invFun S := ⟨scatteringToImpedance S.val, isUnit_one_add_scatteringToImpedance S.property⟩
  left_inv Z := Subtype.ext (scatteringToImpedance_impedanceToScattering Z.property)
  right_inv S := Subtype.ext (impedanceToScattering_scatteringToImpedance S.property)

/-- Forward evaluation of `cayleyImpedanceEquiv` applies `impedanceToScattering`. -/
@[simp]
theorem cayleyImpedanceEquiv_apply (Z : {Z : H →L[𝕜] H // IsUnit (1 + Z)}) :
    ((cayleyImpedanceEquiv 𝕜 H Z : {S : H →L[𝕜] H // IsUnit (1 - S)}) : H →L[𝕜] H) =
      impedanceToScattering Z.val := by rfl

/-- Inverse evaluation of `cayleyImpedanceEquiv` applies `scatteringToImpedance`. -/
@[simp]
theorem cayleyImpedanceEquiv_symm_apply (S : {S : H →L[𝕜] H // IsUnit (1 - S)}) :
    (((cayleyImpedanceEquiv 𝕜 H).symm S : {Z : H →L[𝕜] H // IsUnit (1 + Z)}) : H →L[𝕜] H) =
      scatteringToImpedance S.val := by rfl

/-! ### Boundary Power-Balance Identity, Passivity, Unitarity, and Strict Absorption -/

/-- **Boundary power-balance identity**: for any `Z : H →L[𝕜] H` with `IsUnit (1 + Z)` and any
incident wave `x : H`, setting `u = Ring.inverse (1 + Z) x` yields
`‖x‖ ^ 2 - ‖impedanceToScattering Z x‖ ^ 2 = 4 * RCLike.re ⟪u, Z u⟫_𝕜`. -/
theorem norm_sq_sub_norm_impedanceToScattering_sq {Z : H →L[𝕜] H} (hZ : IsUnit (1 + Z))
    (x : H) :
    ‖x‖ ^ 2 - ‖impedanceToScattering Z x‖ ^ 2 =
      4 * RCLike.re ⟪Ring.inverse (1 + Z) x, Z (Ring.inverse (1 + Z) x)⟫_𝕜 := by
  set u : H := Ring.inverse (1 + Z) x
  have hCx : impedanceToScattering Z x = Z u - u := by
    rw [impedanceToScattering_def, mul_def, comp_apply, sub_apply, one_apply_eq_self]
  have hx : x = u + Z u := by
    simpa only [u, add_apply, one_apply_eq_self] using (apply_ringInverse_apply hZ x).symm
  calc ‖x‖ ^ 2 - ‖impedanceToScattering Z x‖ ^ 2
      = ‖u + Z u‖ ^ 2 - ‖Z u - u‖ ^ 2 := by rw [← hx, hCx]
    _ = 4 * RCLike.re ⟪u, Z u⟫_𝕜 := by
          rw [norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), inner_re_symm (Z u) u]; ring

/-- **Cayley passivity criterion**: when `IsUnit (1 + Z)`, the scattering operator
`impedanceToScattering Z` is a contraction (`‖impedanceToScattering Z‖ ≤ 1`) if and only if `Z`
is accretive. -/
theorem opNorm_impedanceToScattering_le_one_iff {Z : H →L[𝕜] H} (hZ : IsUnit (1 + Z)) :
    ‖impedanceToScattering Z‖ ≤ 1 ↔ IsAccretive Z := by
  rw [opNorm_le_iff zero_le_one, isAccretive_iff]
  refine ⟨fun h u ↦ ?_, fun h x ↦ ?_⟩
  · set x : H := (1 + Z) u
    have hid := norm_sq_sub_norm_impedanceToScattering_sq hZ x
    rw [ringInverse_apply_apply hZ u] at hid
    have hCx : ‖impedanceToScattering Z x‖ ≤ ‖x‖ := by simpa only [one_mul] using h x
    linarith [pow_le_pow_left₀ (norm_nonneg _) hCx 2]
  · rw [one_mul]
    have hid := norm_sq_sub_norm_impedanceToScattering_sq hZ x
    have hsq : ‖impedanceToScattering Z x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      linarith [h (Ring.inverse (1 + Z) x)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- On a nontrivial inner product space, any uniform accretivity constant `γ` of `Z` satisfies
`γ ≤ ‖Z‖`. -/
theorem IsUniformlyAccretive.le_opNorm [Nontrivial H] {Z : H →L[𝕜] H} {γ : ℝ}
    (hZ : IsUniformlyAccretive Z γ) : γ ≤ ‖Z‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h1 : γ * ‖v‖ ^ 2 ≤ ‖Z‖ * ‖v‖ ^ 2 := calc
    γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, Z v⟫_𝕜 := hZ.2 v
    _ ≤ ‖⟪v, Z v⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖v‖ * ‖Z v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Z‖ * ‖v‖) := by gcongr; exact Z.le_opNorm v
    _ = ‖Z‖ * ‖v‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right h1 (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- For a uniformly accretive operator `Z` with constant `γ`, `0 < 4 * γ / (1 + ‖Z‖) ^ 2`. -/
theorem IsUniformlyAccretive.four_mul_div_one_add_opNorm_sq_pos {Z : H →L[𝕜] H} {γ : ℝ}
    (hZ : IsUniformlyAccretive Z γ) : 0 < 4 * γ / (1 + ‖Z‖) ^ 2 := by
  have hγ : 0 < γ := hZ.1
  positivity

/-- On a nontrivial inner product space, `4 * γ / (1 + ‖Z‖) ^ 2 ≤ 1` whenever `Z` is uniformly
accretive with constant `γ`. -/
theorem IsUniformlyAccretive.four_mul_div_one_add_opNorm_sq_le_one [Nontrivial H]
    {Z : H →L[𝕜] H} {γ : ℝ} (hZ : IsUniformlyAccretive Z γ) :
    4 * γ / (1 + ‖Z‖) ^ 2 ≤ 1 := by
  rw [div_le_one (sq_pos_of_pos (by linarith [norm_nonneg Z]))]
  nlinarith [hZ.le_opNorm, sq_nonneg (1 - ‖Z‖)]

/-- **Quantitative strict absorption bound**: on a nontrivial complete Hilbert space, if `Z` is
uniformly accretive with constant `γ > 0`, then
`‖impedanceToScattering Z‖ ^ 2 ≤ 1 - 4 * γ / (1 + ‖Z‖) ^ 2`. -/
theorem IsUniformlyAccretive.opNorm_impedanceToScattering_sq_le [Nontrivial H] [CompleteSpace H]
    {Z : H →L[𝕜] H} {γ : ℝ} (hZ : IsUniformlyAccretive Z γ) :
    ‖impedanceToScattering Z‖ ^ 2 ≤ 1 - 4 * γ / (1 + ‖Z‖) ^ 2 := by
  have hU : IsUnit (1 + Z) := hZ.isAccretive.isUnit_one_add
  have hc_nonneg : 0 ≤ 1 - 4 * γ / (1 + ‖Z‖) ^ 2 :=
    sub_nonneg.mpr hZ.four_mul_div_one_add_opNorm_sq_le_one
  have hden_sq_pos : 0 < (1 + ‖Z‖) ^ 2 := sq_pos_of_pos (by linarith [norm_nonneg Z])
  have hpt : ∀ x : H, ‖impedanceToScattering Z x‖ ^ 2 ≤
      (1 - 4 * γ / (1 + ‖Z‖) ^ 2) * ‖x‖ ^ 2 := fun x ↦ by
    set u : H := Ring.inverse (1 + Z) x
    have hnorm_x : ‖x‖ ≤ (1 + ‖Z‖) * ‖u‖ := calc
      ‖x‖ = ‖u + Z u‖ := by
        rw [← apply_ringInverse_apply hU x, add_apply, one_apply_eq_self]
      _ ≤ ‖u‖ + ‖Z u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + ‖Z‖ * ‖u‖ := by gcongr; exact Z.le_opNorm u
      _ = (1 + ‖Z‖) * ‖u‖ := by ring
    have hsq_x : ‖x‖ ^ 2 ≤ (1 + ‖Z‖) ^ 2 * ‖u‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg x) hnorm_x 2
    have hu_lb : ‖x‖ ^ 2 / (1 + ‖Z‖) ^ 2 ≤ ‖u‖ ^ 2 :=
      (div_le_iff₀ hden_sq_pos).mpr (by linarith)
    have hid := norm_sq_sub_norm_impedanceToScattering_sq hU x
    have hγu : 4 * γ * (‖x‖ ^ 2 / (1 + ‖Z‖) ^ 2) ≤ 4 * (γ * ‖u‖ ^ 2) := by
      nlinarith [hZ.1, hu_lb]
    have hrew : (1 - 4 * γ / (1 + ‖Z‖) ^ 2) * ‖x‖ ^ 2 =
        ‖x‖ ^ 2 - 4 * γ * (‖x‖ ^ 2 / (1 + ‖Z‖) ^ 2) := by ring
    linarith [hZ.2 u]
  have hnorm := opNorm_le_sqrt_of_forall_sq_norm_le (impedanceToScattering Z) hpt
  calc ‖impedanceToScattering Z‖ ^ 2
      ≤ (Real.sqrt (1 - 4 * γ / (1 + ‖Z‖) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = 1 - 4 * γ / (1 + ‖Z‖) ^ 2 := Real.sq_sqrt hc_nonneg

/-- On a nontrivial complete Hilbert space, every uniformly accretive impedance `Z` maps to a
strict contraction `‖impedanceToScattering Z‖ < 1`. -/
theorem IsUniformlyAccretive.opNorm_impedanceToScattering_lt_one [Nontrivial H] [CompleteSpace H]
    {Z : H →L[𝕜] H} {γ : ℝ} (hZ : IsUniformlyAccretive Z γ) :
    ‖impedanceToScattering Z‖ < 1 := by
  have hsq : ‖impedanceToScattering Z‖ ^ 2 < 1 :=
    hZ.opNorm_impedanceToScattering_sq_le.trans_lt
      (sub_lt_self 1 hZ.four_mul_div_one_add_opNorm_sq_pos)
  nlinarith [norm_nonneg (impedanceToScattering Z)]

end CayleyDuality

section ComplexIsometryHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isometry_impedanceToScattering_iff_re_eq_zero {Z : H →L[ℂ] H}
    (hZ : IsUnit (1 + Z)) :
    Isometry (impedanceToScattering Z) ↔ ∀ u : H, (⟪u, Z u⟫_ℂ).re = 0 := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  refine ⟨fun hiso u ↦ ?_, fun hre x ↦ ?_⟩
  · set x : H := (1 + Z) u
    have hid := norm_sq_sub_norm_impedanceToScattering_sq hZ x
    rw [ringInverse_apply_apply hZ u, hiso x, sub_self, RCLike.re_to_complex] at hid
    linarith
  · have hid := norm_sq_sub_norm_impedanceToScattering_sq hZ x
    rw [RCLike.re_to_complex, hre (Ring.inverse (1 + Z) x), mul_zero, sub_eq_zero] at hid
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid).symm

end ComplexIsometryHelper

section ComplexUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Over `ℂ`, a bounded operator `Z : H →L[ℂ] H` on a complete Hilbert space is skew-adjoint
(`Z.adjoint = -Z`) if and only if `(⟪u, Z u⟫_ℂ).re = 0` for every `u : H`. -/
theorem skewAdjoint_iff_re_inner_eq_zero {Z : H →L[ℂ] H} :
    Z.adjoint = -Z ↔ ∀ u : H, (⟪u, Z u⟫_ℂ).re = 0 := by
  have h1 : Z.adjoint = -Z ↔ IsSelfAdjoint (Complex.I • Z) := by
    rw [Complex.isSelfAdjoint_I_smul_iff_mem_skewAdjoint, skewAdjoint.mem_iff, star_eq_adjoint]
  rw [h1, isSelfAdjoint_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  simp only [coe_coe, smul_apply, inner_smul_left, Complex.conj_I, Complex.conj_eq_iff_im]
  refine forall_congr' fun u ↦ ?_
  have hre : (⟪Z u, u⟫_ℂ).re = (⟪u, Z u⟫_ℂ).re := by
    simpa only [RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) (Z u) u
  have him : (-Complex.I * ⟪Z u, u⟫_ℂ).im = -(⟪u, Z u⟫_ℂ).re := by
    rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, hre]; ring
  rw [him, neg_eq_zero]

/-- Every skew-adjoint operator `Z.adjoint = -Z` on a complex Hilbert space is accretive. -/
theorem isAccretive_of_adjoint_eq_neg {Z : H →L[ℂ] H} (hZ : Z.adjoint = -Z) :
    IsAccretive Z := fun u ↦
  le_of_eq (by simpa only [RCLike.re_to_complex] using
    (skewAdjoint_iff_re_inner_eq_zero.mp hZ u).symm)

/-- **Cayley unitarity criterion**: on a complete complex Hilbert space, when `IsUnit (1 + Z)`,
`impedanceToScattering Z` is unitary if and only if `Z` is skew-adjoint (`Z.adjoint = -Z`). -/
theorem impedanceToScattering_mem_unitary_iff {Z : H →L[ℂ] H} (hZ : IsUnit (1 + Z)) :
    impedanceToScattering Z ∈ unitary (H →L[ℂ] H) ↔ Z.adjoint = -Z := by
  have hmem : impedanceToScattering Z ∈ unitary (H →L[ℂ] H) ↔
      Isometry (impedanceToScattering Z) ∧ Isometry (impedanceToScattering Z).adjoint := by
    rw [Unitary.mem_iff, star_eq_adjoint, mul_def, mul_def,
      ← (impedanceToScattering Z).isometry_iff_adjoint_comp_self]
    refine and_congr_right' ?_
    rw [(impedanceToScattering Z).adjoint.isometry_iff_adjoint_comp_self, adjoint_adjoint]
  rw [hmem, skewAdjoint_iff_re_inner_eq_zero]
  refine ⟨fun ⟨hiso, _⟩ ↦ (isometry_impedanceToScattering_iff_re_eq_zero hZ).mp hiso,
    fun hre ↦ ?_⟩
  have hskew : Z.adjoint = -Z := skewAdjoint_iff_re_inner_eq_zero.mpr hre
  have hZadj : IsUnit (1 + Z.adjoint) := by
    rw [show 1 + Z.adjoint = (1 + Z).adjoint by rw [map_add, one_def, adjoint_id],
      isUnit_adjoint_iff]
    exact hZ
  have hre_adj : ∀ u : H, (⟪u, Z.adjoint u⟫_ℂ).re = 0 := fun u ↦ by
    rw [hskew, neg_apply, inner_neg_right, Complex.neg_re, hre u, neg_zero]
  refine ⟨(isometry_impedanceToScattering_iff_re_eq_zero hZ).mpr hre, ?_⟩
  rw [adjoint_impedanceToScattering hZ]
  exact (isometry_impedanceToScattering_iff_re_eq_zero hZadj).mpr hre_adj

end ComplexUnitary

/-! ### Reactive Hermitian Matrix Specialization and Bridge to `Matrix.cayley` -/

end PaperLib.ContinuousLinearMap

namespace PaperLib.Matrix

open _root_.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Algebraic Cayley sign bridge: for any square complex matrix `K : Matrix n n ℂ`,
`((-Complex.I) • K - 1) * (1 + (-Complex.I) • K)⁻¹ = -K.cayley`. -/
theorem neg_I_smul_sub_one_mul_inv_one_add_neg_I_smul (K : Matrix n n ℂ) :
    ((-Complex.I) • K - 1) * (1 + (-Complex.I) • K)⁻¹ = -K.cayley := by
  have h1 : (-Complex.I) • K - 1 = -(1 + Complex.I • K) := by rw [neg_smul]; abel
  have h2 : 1 + (-Complex.I) • K = 1 - Complex.I • K := by rw [neg_smul, sub_eq_add_neg]
  rw [h1, h2, Matrix.neg_mul, Matrix.cayley_def]

end PaperLib.Matrix

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section HermitianMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix `K : Matrix n n ℂ`, the purely reactive impedance operator
`Z = (-Complex.I) • K.toEuclideanLin.toContinuousLinearMap` on `EuclideanSpace ℂ n` is
skew-adjoint (`Z.adjoint = -Z`). -/
theorem adjoint_neg_I_smul_toEuclideanLin {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    ((-Complex.I) • K.toEuclideanLin.toContinuousLinearMap).adjoint =
      -((-Complex.I) • K.toEuclideanLin.toContinuousLinearMap) := by
  have hadj : K.toEuclideanLin.toContinuousLinearMap.adjoint =
      K.toEuclideanLin.toContinuousLinearMap := by
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hK.eq]
  rw [map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, hadj]; module

/-- For a Hermitian matrix `K : Matrix n n ℂ`, the purely reactive impedance operator
`Z = (-Complex.I) • K.toEuclideanLin.toContinuousLinearMap` on `EuclideanSpace ℂ n` is accretive.
-/
theorem isAccretive_neg_I_smul_toEuclideanLin {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    IsAccretive ((-Complex.I) • K.toEuclideanLin.toContinuousLinearMap) :=
  isAccretive_of_adjoint_eq_neg (adjoint_neg_I_smul_toEuclideanLin hK)

/-- For a Hermitian matrix `K : Matrix n n ℂ`, the impedance-to-scattering Cayley transform of
`Z = (-Complex.I) • K.toEuclideanLin.toContinuousLinearMap` on `EuclideanSpace ℂ n` coincides with
the operator induced by `-K.cayley`. -/
theorem impedanceToScattering_neg_I_smul_toEuclideanLin {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    impedanceToScattering ((-Complex.I) • K.toEuclideanLin.toContinuousLinearMap) =
      (-K.cayley).toEuclideanLin.toContinuousLinearMap := by
  let ψ : Matrix n n ℂ →ₐ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    (Module.End.toContinuousLinearMap (𝕜 := ℂ) (EuclideanSpace ℂ n)).toAlgHom.comp
      (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun n ℂ).toBasis).toAlgHom
  have hψ : ∀ M : Matrix n n ℂ, ψ M = M.toEuclideanLin.toContinuousLinearMap := fun M ↦ by
    simp [ψ, Matrix.toEuclideanLin_eq_toLin_orthonormal]; rfl
  have hdet : IsUnit (1 + (-Complex.I) • K).det := by
    rw [neg_smul, ← sub_eq_add_neg]; exact hK.isUnit_det_one_sub_I_smul
  let A : Matrix n n ℂ := 1 + (-Complex.I) • K
  have hAB : ψ A * ψ A⁻¹ = 1 := by rw [← map_mul, Matrix.mul_nonsing_inv A hdet, map_one]
  have hBA : ψ A⁻¹ * ψ A = 1 := by rw [← map_mul, Matrix.nonsing_inv_mul A hdet, map_one]
  let u : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)ˣ := ⟨ψ A, ψ A⁻¹, hAB, hBA⟩
  have hu_inv : Ring.inverse (ψ A) = ψ A⁻¹ := Ring.inverse_unit u
  have h1A : 1 + (-Complex.I) • K.toEuclideanLin.toContinuousLinearMap = ψ A := by
    rw [← map_one ψ, ← hψ K, ← map_smul, ← map_add]
  have hsubA : (-Complex.I) • K.toEuclideanLin.toContinuousLinearMap - 1 =
      ψ ((-Complex.I) • K - 1) := by
    rw [← map_one ψ, ← hψ K, ← map_smul, ← map_sub]
  rw [impedanceToScattering_def, h1A, hsubA, hu_inv, ← map_mul,
    PaperLib.Matrix.neg_I_smul_sub_one_mul_inv_one_add_neg_I_smul, hψ]

/-- For a Hermitian matrix `K : Matrix n n ℂ`, the scattering operator
`impedanceToScattering ((-Complex.I) • K.toEuclideanLin.toContinuousLinearMap)` on
`EuclideanSpace ℂ n` is unitary. -/
theorem impedanceToScattering_neg_I_smul_toEuclideanLin_mem_unitary {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    impedanceToScattering ((-Complex.I) • K.toEuclideanLin.toContinuousLinearMap) ∈
      unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  (impedanceToScattering_mem_unitary_iff
    (isAccretive_neg_I_smul_toEuclideanLin hK).isUnit_one_add).mpr
    (adjoint_neg_I_smul_toEuclideanLin hK)

end HermitianMatrix

/-! ### Generalized and Unitary Optical Theorems -/

section OpticalVector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Vector extinction–scattering–absorption identity**: for every bounded operator `S : H →L[ℂ] H`
on a complex inner product space and every incident state `ψ : H`, twice the imaginary part of the
forward transition amplitude `⟪ψ, scatteringTransition S ψ⟫_ℂ` equals the scattered norm squared
`‖scatteringTransition S ψ‖ ^ 2` plus the absorbed norm defect `‖ψ‖ ^ 2 - ‖S ψ‖ ^ 2`. -/
theorem two_mul_im_inner_scatteringTransition (S : H →L[ℂ] H) (ψ : H) :
    2 * (⟪ψ, scatteringTransition S ψ⟫_ℂ).im =
      ‖scatteringTransition S ψ‖ ^ 2 + (‖ψ‖ ^ 2 - ‖S ψ‖ ^ 2) := by
  have hS : S ψ = ψ + Complex.I • scatteringTransition S ψ := by
    simpa only [add_apply, one_apply_eq_self, smul_apply] using
      (DFunLike.congr_fun (one_add_I_smul_scatteringTransition S) ψ).symm
  have hnormS : ‖S ψ‖ ^ 2 =
      ‖ψ‖ ^ 2 + 2 * (⟪ψ, Complex.I • scatteringTransition S ψ⟫_ℂ).re +
        ‖Complex.I • scatteringTransition S ψ‖ ^ 2 := by
    rw [hS, norm_add_sq (𝕜 := ℂ)]; rfl
  have hre : (⟪ψ, Complex.I • scatteringTransition S ψ⟫_ℂ).re =
      -(⟪ψ, scatteringTransition S ψ⟫_ℂ).im := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  rw [hre, norm_smul, Complex.norm_I, one_mul] at hnormS
  linarith

/-- **Passive extinction equivalence**: `S : H →L[ℂ] H` is a contraction (`‖S‖ ≤ 1`) if and only if
`‖scatteringTransition S ψ‖ ^ 2 ≤ 2 * (⟪ψ, scatteringTransition S ψ⟫_ℂ).im` for every `ψ : H`.
-/
theorem opNorm_le_one_iff_norm_scatteringTransition_sq_le (S : H →L[ℂ] H) :
    ‖S‖ ≤ 1 ↔ ∀ ψ : H, ‖scatteringTransition S ψ‖ ^ 2 ≤
      2 * (⟪ψ, scatteringTransition S ψ⟫_ℂ).im := by
  rw [opNorm_le_iff zero_le_one]
  refine forall_congr' fun ψ ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg (S ψ)) (norm_nonneg ψ)]
  have hid := two_mul_im_inner_scatteringTransition S ψ
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For every passive scatterer (`‖S‖ ≤ 1`), `0 ≤ (⟪ψ, scatteringTransition S ψ⟫_ℂ).im`. -/
theorem im_inner_scatteringTransition_nonneg {S : H →L[ℂ] H} (hS : ‖S‖ ≤ 1) (ψ : H) :
    0 ≤ (⟪ψ, scatteringTransition S ψ⟫_ℂ).im := by
  have h := (opNorm_le_one_iff_norm_scatteringTransition_sq_le S).mp hS ψ
  linarith [sq_nonneg ‖scatteringTransition S ψ‖]

/-- Pointwise optical theorem criterion for isometric scattering: `Isometry S` holds if and only if
`2 * (⟪ψ, scatteringTransition S ψ⟫_ℂ).im = ‖scatteringTransition S ψ‖ ^ 2` for all `ψ : H`. -/
theorem isometry_iff_two_mul_im_inner_scatteringTransition (S : H →L[ℂ] H) :
    Isometry S ↔
      ∀ ψ : H, 2 * (⟪ψ, scatteringTransition S ψ⟫_ℂ).im = ‖scatteringTransition S ψ‖ ^ 2 := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  refine forall_congr' fun ψ ↦ ?_
  have hid := two_mul_im_inner_scatteringTransition S ψ
  refine ⟨fun h ↦ by rw [h] at hid; linarith, fun h ↦ ?_⟩
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

end OpticalVector

section OpticalOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Operator optical identity**: on a complete complex Hilbert space, the absorption defect
operator `1 - S.adjoint * S` equals
`Complex.I • ((scatteringTransition S).adjoint - scatteringTransition S) -
  (scatteringTransition S).adjoint * scatteringTransition S`. -/
theorem one_sub_adjoint_mul_self_eq_scatteringTransition (S : H →L[ℂ] H) :
    1 - S.adjoint * S =
      Complex.I • ((scatteringTransition S).adjoint - scatteringTransition S) -
        (scatteringTransition S).adjoint * scatteringTransition S := by
  set T : H →L[ℂ] H := scatteringTransition S
  have hS : S = 1 + Complex.I • T := (one_add_I_smul_scatteringTransition S).symm
  have hSadj : S.adjoint = 1 - Complex.I • T.adjoint := by
    rw [hS, map_add, one_def, adjoint_id, ← one_def, map_smulₛₗ, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  calc 1 - S.adjoint * S
      = 1 - (1 - Complex.I • T.adjoint) * (1 + Complex.I • T) := by rw [hSadj, ← hS]
    _ = Complex.I • (T.adjoint - T) - T.adjoint * T := by
          simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
            Complex.I_mul_I, neg_one_smul, smul_sub]
          abel

/-- Operator optical theorem characterization of isometric scattering: `Isometry S` holds if and
only if `Complex.I • ((scatteringTransition S).adjoint - scatteringTransition S) =
  (scatteringTransition S).adjoint * scatteringTransition S`. -/
theorem isometry_iff_scatteringTransition_optical (S : H →L[ℂ] H) :
    Isometry S ↔
      Complex.I • ((scatteringTransition S).adjoint - scatteringTransition S) =
        (scatteringTransition S).adjoint * scatteringTransition S := by
  rw [S.isometry_iff_adjoint_comp_self, ← mul_def, eq_comm (a := S.adjoint * S),
    ← sub_eq_zero (a := (1 : H →L[ℂ] H)), one_sub_adjoint_mul_self_eq_scatteringTransition,
    sub_eq_zero]

/-- Equivalence between the operator optical identity and the vector optical identity on a complete
complex Hilbert space. -/
theorem scatteringTransition_optical_iff_two_mul_im_inner (S : H →L[ℂ] H) :
    Complex.I • ((scatteringTransition S).adjoint - scatteringTransition S) =
        (scatteringTransition S).adjoint * scatteringTransition S ↔
      ∀ ψ : H, 2 * (⟪ψ, scatteringTransition S ψ⟫_ℂ).im = ‖scatteringTransition S ψ‖ ^ 2 :=
  (isometry_iff_scatteringTransition_optical S).symm.trans
    (isometry_iff_two_mul_im_inner_scatteringTransition S)

/-- **Unitary optical theorem (`List.TFAE`)**: on a complete complex Hilbert space, isometric
flux preservation (`Isometry S` and `S.adjoint * S = 1`), the operator optical relation
`Complex.I • (T.adjoint - T) = T.adjoint * T`, and the pointwise optical balance
`∀ ψ, 2 * (⟪ψ, T ψ⟫_ℂ).im = ‖T ψ‖ ^ 2` are mutually equivalent for `T = scatteringTransition S`.
-/
theorem optical_theorem_tfae (S : H →L[ℂ] H) :
    List.TFAE [
      Isometry S,
      S.adjoint * S = 1,
      Complex.I • ((scatteringTransition S).adjoint - scatteringTransition S) =
        (scatteringTransition S).adjoint * scatteringTransition S,
      ∀ ψ : H, 2 * (⟪ψ, scatteringTransition S ψ⟫_ℂ).im = ‖scatteringTransition S ψ‖ ^ 2] := by
  tfae_have 1 ↔ 2 := S.isometry_iff_adjoint_comp_self
  tfae_have 1 ↔ 3 := isometry_iff_scatteringTransition_optical S
  tfae_have 1 ↔ 4 := isometry_iff_two_mul_im_inner_scatteringTransition S
  tfae_finish

end OpticalOperator

/-! ### Regime Separation Witnesses on Nontrivial Complex Hilbert Spaces -/

section RegimeSeparation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma impedanceToScattering_smul_one (z : ℂ) :
    impedanceToScattering (z • (1 : H →L[ℂ] H)) = ((z - 1) / (1 + z)) • (1 : H →L[ℂ] H) := by
  have h1 : 1 + z • (1 : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) (1 + z) := by
    rw [Algebra.algebraMap_eq_smul_one, add_smul, one_smul]
  have hsub : z • (1 : H →L[ℂ] H) - 1 = (z - 1) • (1 : H →L[ℂ] H) := by rw [sub_smul, one_smul]
  rw [impedanceToScattering_def, hsub, h1, ← map_inv_eq_ringInverse_map,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    ← div_eq_mul_inv]

/-- `1 + Complex.I • 1` is invertible on any complex inner product space `H`. -/
theorem isUnit_one_add_I_smul_one : IsUnit (1 + Complex.I • (1 : H →L[ℂ] H)) := by
  have hz : (1 : ℂ) + Complex.I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  have h1 : 1 + Complex.I • (1 : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) (1 + Complex.I) := by
    rw [Algebra.algebraMap_eq_smul_one, add_smul, one_smul]
  exact h1 ▸ (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ (H →L[ℂ] H))

/-- `impedanceToScattering (Complex.I • 1) = Complex.I • 1`. -/
@[simp]
theorem impedanceToScattering_I_smul_one :
    impedanceToScattering (Complex.I • (1 : H →L[ℂ] H)) = Complex.I • (1 : H →L[ℂ] H) := by
  have hz : (1 : ℂ) + Complex.I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  rw [impedanceToScattering_smul_one Complex.I]
  congr 1; rw [div_eq_iff hz]; linear_combination -Complex.I_mul_I

/-- `1 + (1 : H →L[ℂ] H)` is invertible on any complex inner product space `H`. -/
theorem isUnit_one_add_one : IsUnit (1 + (1 : H →L[ℂ] H)) := by
  have h1 : 1 + (1 : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) 2 := by
    rw [Algebra.algebraMap_eq_smul_one, two_smul]
  exact h1 ▸ (isUnit_iff_ne_zero.mpr two_ne_zero).map (algebraMap ℂ (H →L[ℂ] H))

/-- Matched absorptive impedance `1` maps to a strict contraction (`‖·‖ < 1`). -/
theorem opNorm_impedanceToScattering_one_lt_one :
    ‖impedanceToScattering (1 : H →L[ℂ] H)‖ < 1 := by
  rw [impedanceToScattering_one, norm_zero]; exact one_pos

/-- `1 + (-1 / 2 : ℂ) • 1` is invertible on any complex inner product space `H`. -/
theorem isUnit_one_add_neg_half_smul_one : IsUnit (1 + (-1 / 2 : ℂ) • (1 : H →L[ℂ] H)) := by
  have hz : (1 : ℂ) + (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have h1 : 1 + (-1 / 2 : ℂ) • (1 : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) (1 + (-1 / 2 : ℂ)) := by
    rw [Algebra.algebraMap_eq_smul_one, add_smul, one_smul]
  exact h1 ▸ (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ (H →L[ℂ] H))

/-- `impedanceToScattering ((-1 / 2 : ℂ) • 1) = (-3 : ℂ) • 1`. -/
@[simp]
theorem impedanceToScattering_neg_half_smul_one :
    impedanceToScattering ((-1 / 2 : ℂ) • (1 : H →L[ℂ] H)) = (-3 : ℂ) • (1 : H →L[ℂ] H) := by
  rw [impedanceToScattering_smul_one (-1 / 2 : ℂ)]; congr 1; norm_num

/-- Non-vacuity witness on any complex inner product space: there exists a uniformly accretive
operator (`Z = 1`, `γ = 1`). -/
private theorem exists_isUniformlyAccretive : ∃ Z : H →L[ℂ] H, IsUniformlyAccretive Z 1 :=
  ⟨1, isUniformlyAccretive_one⟩

section NontrivialRegimes

variable [Nontrivial H]

/-- On any nontrivial complex inner product space `H`, `(-1 / 2 : ℂ) • 1` is strictly amplifying
(`1 < ‖impedanceToScattering ((-1 / 2 : ℂ) • 1)‖`). -/
theorem one_lt_opNorm_impedanceToScattering_neg_half_smul_one :
    1 < ‖impedanceToScattering ((-1 / 2 : ℂ) • (1 : H →L[ℂ] H))‖ := by
  rw [impedanceToScattering_neg_half_smul_one, norm_smul, norm_one, mul_one]; norm_num

/-- On any nontrivial complex inner product space `H`, `(-1 / 2 : ℂ) • 1` is not accretive. -/
theorem not_isAccretive_neg_half_smul_one : ¬ IsAccretive ((-1 / 2 : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [← opNorm_impedanceToScattering_le_one_iff (isUnit_one_add_neg_half_smul_one (H := H)),
    not_le]
  exact one_lt_opNorm_impedanceToScattering_neg_half_smul_one

/-- Non-tautology witness on any nontrivial complex inner product space: there exists a bounded
linear operator that is not accretive. -/
private theorem exists_not_isAccretive : ∃ Z : H →L[ℂ] H, ¬ IsAccretive Z :=
  ⟨(-1 / 2 : ℂ) • 1, not_isAccretive_neg_half_smul_one⟩

section CompleteRegimes

variable [CompleteSpace H]

/-- On a nontrivial complete complex Hilbert space, `impedanceToScattering (Complex.I • 1)` is
unitary and distinct from `1`. -/
theorem impedanceToScattering_I_smul_one_mem_unitary_and_ne_one :
    impedanceToScattering (Complex.I • (1 : H →L[ℂ] H)) ∈ unitary (H →L[ℂ] H) ∧
      impedanceToScattering (Complex.I • (1 : H →L[ℂ] H)) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · refine (impedanceToScattering_mem_unitary_iff isUnit_one_add_I_smul_one).mpr ?_
    rw [map_smulₛₗ, Complex.conj_I, one_def, adjoint_id, ← one_def, neg_smul]
  · rw [impedanceToScattering_I_smul_one]
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv1 := DFunLike.congr_fun h v
    rw [smul_apply, one_apply_eq_self] at hv1
    have hsub : (Complex.I - 1) • v = 0 := by rw [sub_smul, one_smul, hv1, sub_self]
    have hIne : Complex.I - 1 ≠ 0 := fun hc ↦ by
      have him := congrArg Complex.im hc; norm_num at him
    exact hv ((smul_eq_zero.mp hsub).resolve_left hIne)

/-- **Three-regime boundary scattering separation**: on every nontrivial complete complex Hilbert
space `H`, the explicit impedances `Complex.I • 1`, `1`, and `(-1 / 2 : ℂ) • 1` have `1 + Z`
invertible and yield Cayley scattering operators that are respectively unitary and non-identity,
strictly contractive (`‖·‖ < 1`), and strictly amplifying (`1 < ‖·‖`). -/
theorem exists_lossless_absorptive_gain_impedances :
    ∃ Z_lossless Z_abs Z_gain : H →L[ℂ] H,
      IsUnit (1 + Z_lossless) ∧ IsUnit (1 + Z_abs) ∧ IsUnit (1 + Z_gain) ∧
      (impedanceToScattering Z_lossless ∈ unitary (H →L[ℂ] H) ∧
        impedanceToScattering Z_lossless ≠ 1) ∧
      ‖impedanceToScattering Z_abs‖ < 1 ∧
      1 < ‖impedanceToScattering Z_gain‖ :=
  ⟨Complex.I • 1, 1, (-1 / 2 : ℂ) • 1,
    isUnit_one_add_I_smul_one, isUnit_one_add_one, isUnit_one_add_neg_half_smul_one,
    impedanceToScattering_I_smul_one_mem_unitary_and_ne_one,
    opNorm_impedanceToScattering_one_lt_one,
    one_lt_opNorm_impedanceToScattering_neg_half_smul_one⟩

end CompleteRegimes

end NontrivialRegimes

end RegimeSeparation

end PaperLib.ContinuousLinearMap
