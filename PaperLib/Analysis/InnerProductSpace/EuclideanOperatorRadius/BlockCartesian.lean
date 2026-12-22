module

public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
public import PaperLib.Analysis.PDE.WaveguideScattering.CayleyImpedance

/-!
# Self-Adjoint Cartesian Symmetries, Diagonal Block Formulas, and Accretive-Dissipative Operators

This module develops Cartesian numerical-radius symmetries for combinations `H ± I • K` of
self-adjoint bounded operators, exact operator-norm and numerical-radius formulas for `2 × 2`
block-diagonal Hilbert operators, and the theory of accretive-dissipative bounded operators
(`PaperLib.ContinuousLinearMap.IsAccretiveDissipative`) on complex inner product and Hilbert
spaces together with `Fin 2` witnesses. Off-diagonal block formulas and Kittaneh's square-zero
numerical-radius identity are provided in
`PaperLib.Analysis.InnerProductSpace.CartesianNumerical.{BlockIdentities,BlockFormula}`. All
results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ContinuousLinearMap.IsAccretiveDissipative`: predicate for accretive-dissipative
  bounded linear operators on a complex inner product space.

## Main results

* `PaperLib.ContinuousLinearMap.realPart_add_I_smul_of_isSelfAdjoint`,
  `PaperLib.ContinuousLinearMap.imaginaryPart_add_I_smul_of_isSelfAdjoint`,
  `PaperLib.ContinuousLinearMap.numericalRadius_sub_I_smul`,
  `PaperLib.ContinuousLinearMap.numericalRadius_add_I_smul_comm`,
  `PaperLib.ContinuousLinearMap.numericalRadius_sq_add_I_smul_le`,
  `PaperLib.ContinuousLinearMap.numericalRadius_add_I_smul_le_sqrt`: Cartesian decomposition and
  numerical-radius symmetries and bounds for `H ± I • K` with self-adjoint `H, K`.
* `PaperLib.ContinuousLinearMap.norm_blockOp_diag`,
  `PaperLib.ContinuousLinearMap.numericalRadius_blockOp_diag`: diagonal `2 × 2` block operator-norm
  and numerical-radius identities.
* `PaperLib.ContinuousLinearMap.isAccretiveDissipative_iff_isAccretive`,
  `PaperLib.ContinuousLinearMap.isAccretiveDissipative_iff_numericalRange`,
  `PaperLib.ContinuousLinearMap.isAccretiveDissipative_iff_realPart_imaginaryPart_nonneg`,
  `PaperLib.ContinuousLinearMap.IsAccretiveDissipative.modulus_realPart_eq`,
  `PaperLib.ContinuousLinearMap.IsAccretiveDissipative.modulus_imaginaryPart_eq`:
  accretive-dissipative operators, Cartesian order characterizations, cone and congruence closure,
  and `Fin 2` witnesses.

## References

* Fuad Kittaneh, Mohammad Sal Moslehian, and Takeaki Yamazaki, *Cartesian decomposition and
  numerical radius inequalities*, Linear Algebra Appl. 471 (2015), 46–53,
  DOI `10.1016/j.laa.2014.12.016`.
* Mostafa Sattari, Mohammad Sal Moslehian, and Takeaki Yamazaki, *Some generalized numerical radius
  inequalities for Hilbert space operators*, Linear Algebra Appl. 470 (2015), 216–227,
  DOI `10.1016/j.laa.2014.08.003`.
* Silvestru Sever Dragomir, *Inequalities for the Numerical Radius of Linear Operators in Hilbert
  Spaces*, Springer, 2013, DOI `10.1007/978-3-319-01448-7`.
* Mohammad Sababheh, Hamid Reza Moradi, *Numerical Radius Bounds via the Euclidean Operator
  Radius and Norm*, arXiv:2310.03966 (2023) (source licensed under CC BY 4.0).
-/

public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

namespace PaperLib.ContinuousLinearMap

/-! ### Self-Adjoint Cartesian Numerical-Radius Symmetries -/

section SelfAdjointCartesian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For self-adjoint bounded operators `H, K : E →L[ℂ] E`, the real part of `H + I • K` is `H`. -/
theorem realPart_add_I_smul_of_isSelfAdjoint {H K : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) :
    (ℜ (H + Complex.I • K) : E →L[ℂ] E) = H := by
  rw [map_add, realPart_I_smul, hK.imaginaryPart, neg_zero, add_zero, hH.coe_realPart]

/-- For self-adjoint bounded operators `H, K : E →L[ℂ] E`, the imaginary part of `H + I • K`
is `K`. -/
theorem imaginaryPart_add_I_smul_of_isSelfAdjoint {H K : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) :
    (ℑ (H + Complex.I • K) : E →L[ℂ] E) = K := by
  rw [map_add, hH.imaginaryPart, zero_add, imaginaryPart_I_smul, hK.coe_realPart]

/-- Conjugation symmetry of the numerical radius for self-adjoint Cartesian combinations:
`w(H - I • K) = w(H + I • K)`. -/
theorem numericalRadius_sub_I_smul {H K : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) :
    (H - Complex.I • K).numericalRadius = (H + Complex.I • K).numericalRadius := by
  have hadj : (H + Complex.I • K)† = H - Complex.I • K := by
    rw [← star_eq_adjoint, star_add, star_smul, hH.star_eq, hK.star_eq,
      Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  rw [← hadj, numericalRadius_adjoint]

/-- Swapping the self-adjoint components `H` and `K` in `H + I • K` preserves the numerical
radius: `w(K + I • H) = w(H + I • K)`. -/
theorem numericalRadius_add_I_smul_comm {H K : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) :
    (K + Complex.I • H).numericalRadius = (H + Complex.I • K).numericalRadius := by
  have hrot : Complex.I • (H - Complex.I • K) = K + Complex.I • H := by
    rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  rw [← hrot, numericalRadius_smul, Complex.norm_I, one_mul, numericalRadius_sub_I_smul hH hK]

/-- Squared Cartesian numerical-radius bound for self-adjoint `H, K : E →L[ℂ] E`:
`(H + I • K).numericalRadius ^ 2 ≤ ‖H ^ 2 + K ^ 2‖`. -/
theorem numericalRadius_sq_add_I_smul_le {H K : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) :
    (H + Complex.I • K).numericalRadius ^ 2 ≤ ‖H ^ 2 + K ^ 2‖ := by
  have h := numericalRadius_sq_le_norm_realPart_sq_add_imaginaryPart_sq (H + Complex.I • K)
  rwa [realPart_add_I_smul_of_isSelfAdjoint hH hK,
    imaginaryPart_add_I_smul_of_isSelfAdjoint hH hK] at h

/-- Square-root Cartesian numerical-radius bound for self-adjoint `H, K : E →L[ℂ] E`:
`(H + I • K).numericalRadius ≤ √‖H ^ 2 + K ^ 2‖`. -/
theorem numericalRadius_add_I_smul_le_sqrt {H K : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) :
    (H + Complex.I • K).numericalRadius ≤ √‖H ^ 2 + K ^ 2‖ :=
  Real.le_sqrt_of_sq_le (numericalRadius_sq_add_I_smul_le hH hK)

end SelfAdjointCartesian

/-! ### Block Diagonal Operator Norm and Numerical Radius -/

section BlockNorm

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
  [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂] [NormedSpace 𝕜 F₁] [NormedSpace 𝕜 F₂]

/-- The operator norm of a `2 × 2` block-diagonal operator `[[A, 0], [0, D]]` on `L²` products is
`max ‖A‖ ‖D‖`. -/
@[simp] theorem norm_blockOp_diag (A : E₁ →L[𝕜] F₁) (D : E₂ →L[𝕜] F₂) :
    ‖blockOp A (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) D‖ = max ‖A‖ ‖D‖ := by
  set M := blockOp A (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) D
  set c : ℝ := max ‖A‖ ‖D‖
  have hc : 0 ≤ c := (norm_nonneg A).trans (le_max_left _ _)
  refine le_antisymm (opNorm_le_bound M hc fun x ↦ ?_) ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
    have hA : ‖A x.fst‖ ^ 2 ≤ c ^ 2 * ‖x.fst‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((A.le_opNorm x.fst).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (norm_nonneg _))) 2
    have hD : ‖D x.snd‖ ^ 2 ≤ c ^ 2 * ‖x.snd‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((D.le_opNorm x.snd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (norm_nonneg _))) 2
    rw [blockOp_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, add_zero, zero_add]
    linarith
  · exact max_le (by simpa [M] using opNorm_blockEntry11_le M)
      (by simpa [M] using opNorm_blockEntry22_le M)

end BlockNorm

section BlockDiagNumericalRadius

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]

/-- The numerical radius of a `2 × 2` block-diagonal operator `[[A, 0], [0, D]]` on an `L²`
direct sum of inner product spaces is `max A.numericalRadius D.numericalRadius`. -/
@[simp] theorem numericalRadius_blockOp_diag (A : E₁ →L[𝕜] E₁) (D : E₂ →L[𝕜] E₂) :
    (blockOp A (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) D).numericalRadius =
      max A.numericalRadius D.numericalRadius := by
  set M := blockOp A (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) D
  set c : ℝ := max A.numericalRadius D.numericalRadius
  have hc : 0 ≤ c := A.numericalRadius_nonneg.trans (le_max_left _ _)
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [numericalRadius_le_iff hc]
    intro z hz
    have hzsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hz, one_pow]
    have hinner : ⟪z, M z⟫_𝕜 = ⟪z.fst, A z.fst⟫_𝕜 + ⟪z.snd, D z.snd⟫_𝕜 := by
      rw [inner_blockOp_apply]; simp
    calc ‖⟪z, M z⟫_𝕜‖
        ≤ ‖⟪z.fst, A z.fst⟫_𝕜‖ + ‖⟪z.snd, D z.snd⟫_𝕜‖ := by rw [hinner]; exact norm_add_le _ _
      _ ≤ A.numericalRadius * ‖z.fst‖ ^ 2 + D.numericalRadius * ‖z.snd‖ ^ 2 :=
          add_le_add (A.norm_inner_apply_self_le_numericalRadius z.fst)
            (D.norm_inner_apply_self_le_numericalRadius z.snd)
      _ ≤ c * ‖z.fst‖ ^ 2 + c * ‖z.snd‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      _ = c := by nlinarith
  · rw [numericalRadius_le_iff M.numericalRadius_nonneg]
    intro x₁ hx₁
    let z : WithLp 2 (E₁ × E₂) := WithLp.inlLi 2 𝕜 E₁ E₂ x₁
    have hz : ‖z‖ = 1 := by rw [(WithLp.inlLi 2 𝕜 E₁ E₂).norm_map, hx₁]
    have hq : ⟪z, M z⟫_𝕜 = ⟪x₁, A x₁⟫_𝕜 := by
      rw [inner_blockOp_apply]
      simp [z]
    simpa [hq, hz] using M.norm_inner_apply_self_le_numericalRadius z
  · rw [numericalRadius_le_iff M.numericalRadius_nonneg]
    intro x₂ hx₂
    let z : WithLp 2 (E₁ × E₂) := WithLp.inrLi 2 𝕜 E₁ E₂ x₂
    have hz : ‖z‖ = 1 := by rw [(WithLp.inrLi 2 𝕜 E₁ E₂).norm_map, hx₂]
    have hq : ⟪z, M z⟫_𝕜 = ⟪x₂, D x₂⟫_𝕜 := by
      rw [inner_blockOp_apply]
      simp [z]
    simpa [hq, hz] using M.norm_inner_apply_self_le_numericalRadius z

end BlockDiagNumericalRadius

/-! ### Accretive-Dissipative Operators -/

section AccretiveDissipative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded linear operator `T : H →L[ℂ] H` on a complex inner product space is
*accretive-dissipative* if `0 ≤ (⟪x, T x⟫_ℂ).re` and `0 ≤ (⟪x, T x⟫_ℂ).im` for every `x : H`. -/
def IsAccretiveDissipative (T : H →L[ℂ] H) : Prop :=
  ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re ∧ 0 ≤ (⟪x, T x⟫_ℂ).im

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsAccretiveDissipative`. -/
theorem isAccretiveDissipative_def (T : H →L[ℂ] H) :
    IsAccretiveDissipative T = (∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re ∧ 0 ≤ (⟪x, T x⟫_ℂ).im) := by rfl

/-- Equivalence characterization of `PaperLib.ContinuousLinearMap.IsAccretiveDissipative`. -/
@[grind =]
theorem isAccretiveDissipative_iff {T : H →L[ℂ] H} :
    IsAccretiveDissipative T ↔ ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re ∧ 0 ≤ (⟪x, T x⟫_ℂ).im := by
  exact Iff.rfl

/-- Every accretive-dissipative operator is accretive. -/
theorem IsAccretiveDissipative.isAccretive {T : H →L[ℂ] H} (hT : IsAccretiveDissipative T) :
    PaperLib.ContinuousLinearMap.IsAccretive T :=
  PaperLib.ContinuousLinearMap.isAccretive_iff.mpr fun x ↦ (hT x).1

/-- An operator `T` is accretive-dissipative if and only if both `T` and `(-I) • T` are accretive.
-/
theorem isAccretiveDissipative_iff_isAccretive {T : H →L[ℂ] H} :
    IsAccretiveDissipative T ↔
      PaperLib.ContinuousLinearMap.IsAccretive T ∧
        PaperLib.ContinuousLinearMap.IsAccretive ((-Complex.I) • T) := by
  rw [isAccretiveDissipative_iff, PaperLib.ContinuousLinearMap.isAccretive_iff,
    PaperLib.ContinuousLinearMap.isAccretive_iff, ← forall_and]
  refine forall_congr' fun x ↦ and_congr Iff.rfl ?_
  rw [smul_apply, inner_smul_right, RCLike.re_to_complex]
  simp

/-- Numerical-range characterization: `T` is accretive-dissipative if and only if its numerical
range lies in the closed first quadrant `{z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im}`. -/
theorem isAccretiveDissipative_iff_numericalRange {T : H →L[ℂ] H} :
    IsAccretiveDissipative T ↔ ∀ z ∈ T.numericalRange, 0 ≤ z.re ∧ 0 ≤ z.im := by
  rw [isAccretiveDissipative_iff_isAccretive,
    PaperLib.ContinuousLinearMap.isAccretive_iff_numericalRange,
    PaperLib.ContinuousLinearMap.isAccretive_iff_numericalRange, numericalRange_smul]
  refine ⟨fun ⟨hre, him⟩ z hz ↦ ⟨hre z hz, ?_⟩, fun h ↦ ⟨fun z hz ↦ (h z hz).1, ?_⟩⟩
  · have h1 := him ((-Complex.I) * z) ⟨z, hz, rfl⟩
    simpa using h1
  · rintro _ ⟨z, hz, rfl⟩
    simpa using (h z hz).2

/-- The zero operator is accretive-dissipative. -/
theorem isAccretiveDissipative_zero : IsAccretiveDissipative (0 : H →L[ℂ] H) :=
  fun x ↦ by simp

/-- The sum of two accretive-dissipative operators is accretive-dissipative. -/
theorem IsAccretiveDissipative.add {S T : H →L[ℂ] H}
    (hS : IsAccretiveDissipative S) (hT : IsAccretiveDissipative T) :
    IsAccretiveDissipative (S + T) := fun x ↦ by
  rw [add_apply, inner_add_right, Complex.add_re, Complex.add_im]
  exact ⟨add_nonneg (hS x).1 (hT x).1, add_nonneg (hS x).2 (hT x).2⟩

/-- Scaling an accretive-dissipative operator by a nonnegative real scalar `0 ≤ c` preserves
`IsAccretiveDissipative`. -/
theorem IsAccretiveDissipative.smul_of_nonneg {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) {c : ℝ} (hc : 0 ≤ c) :
    IsAccretiveDissipative (c • T) := fun x ↦ by
  rw [← Complex.coe_smul, smul_apply, inner_smul_right, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  exact ⟨mul_nonneg hc (hT x).1, mul_nonneg hc (hT x).2⟩

/-- Conjugation by a complex linear isometric equivalence `U : K ≃ₗᵢ[ℂ] H` preserves
`IsAccretiveDissipative`. -/
theorem isAccretiveDissipative_conj_linearIsometryEquiv {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (U : K ≃ₗᵢ[ℂ] H) {T : H →L[ℂ] H} :
    IsAccretiveDissipative ((U.symm : H →L[ℂ] K) ∘L T ∘L (U : K →L[ℂ] H)) ↔
      IsAccretiveDissipative T := by
  rw [isAccretiveDissipative_iff_numericalRange, isAccretiveDissipative_iff_numericalRange,
    numericalRange_linearIsometryEquiv_conj]

/-- On any nontrivial complex inner product space, `-1` is not accretive-dissipative. -/
theorem not_isAccretiveDissipative_neg_one [Nontrivial H] :
    ¬ IsAccretiveDissipative (-1 : H →L[ℂ] H) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_re := (h v).1
  rw [neg_apply, one_apply_eq_self, inner_neg_right, Complex.neg_re,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hv_re
  exact not_lt.mpr hv_re (neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)))

end AccretiveDissipative

section AccretiveDissipativeComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma inner_self_im_eq_zero_of_isSelfAdjoint {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (x : H) : (⟪x, S x⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp <|
    (inner_conj_symm (S x) x).trans (hS.isSymmetric.apply_clm x x)

private lemma re_and_im_inner_eq_reApplyInnerSelf (T : H →L[ℂ] H) (x : H) :
    (⟪x, T x⟫_ℂ).re = (ℜ T : H →L[ℂ] H).reApplyInnerSelf x ∧
      (⟪x, T x⟫_ℂ).im = (ℑ T : H →L[ℂ] H).reApplyInnerSelf x := by
  have hT : T = (ℜ T : H →L[ℂ] H) + Complex.I • (ℑ T : H →L[ℂ] H) :=
    (realPart_add_I_smul_imaginaryPart T).symm
  have him_re := inner_self_im_eq_zero_of_isSelfAdjoint (ℜ T).property x
  have him_im := inner_self_im_eq_zero_of_isSelfAdjoint (ℑ T).property x
  have hsym_re : (ℜ T : H →L[ℂ] H).reApplyInnerSelf x = (⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ).re := by
    rw [reApplyInnerSelf_apply, (ℜ T).property.isSymmetric.apply_clm x x, RCLike.re_to_complex]
  have hsym_im : (ℑ T : H →L[ℂ] H).reApplyInnerSelf x = (⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ).re := by
    rw [reApplyInnerSelf_apply, (ℑ T).property.isSymmetric.apply_clm x x, RCLike.re_to_complex]
  have hquad : ⟪x, T x⟫_ℂ =
      ⟪x, (ℜ T : H →L[ℂ] H) x⟫_ℂ + Complex.I * ⟪x, (ℑ T : H →L[ℂ] H) x⟫_ℂ := by
    conv_lhs => rw [hT]
    rw [add_apply, smul_apply, inner_add_right, inner_smul_right]
  rw [hsym_re, hsym_im, hquad]
  simp [him_re, him_im]

/-- Congruence `X† ∘L T ∘L X` by any bounded operator `X : K →L[ℂ] H` between complete complex
Hilbert spaces preserves `IsAccretiveDissipative`. -/
theorem IsAccretiveDissipative.adjoint_comp_comp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) (X : K →L[ℂ] H) :
    IsAccretiveDissipative (X† ∘L T ∘L X) := by
  rw [isAccretiveDissipative_iff]
  intro y
  have hinner : ⟪y, (X† ∘L T ∘L X) y⟫_ℂ = ⟪X y, T (X y)⟫_ℂ := by
    simp [adjoint_inner_right]
  rw [hinner]
  exact hT (X y)

/-- **Cartesian order characterization of accretive-dissipative operators**: on a complete complex
Hilbert space, `T` is accretive-dissipative if and only if `0 ≤ ℜ T` and `0 ≤ ℑ T` in the Loewner
order. -/
theorem isAccretiveDissipative_iff_realPart_imaginaryPart_nonneg {T : H →L[ℂ] H} :
    IsAccretiveDissipative T ↔ 0 ≤ (ℜ T : H →L[ℂ] H) ∧ 0 ≤ (ℑ T : H →L[ℂ] H) := by
  have hsa_re : IsSelfAdjoint (ℜ T : H →L[ℂ] H) := (ℜ T).property
  have hsa_im : IsSelfAdjoint (ℑ T : H →L[ℂ] H) := (ℑ T).property
  rw [nonneg_iff_isPositive, nonneg_iff_isPositive, isPositive_def', isPositive_def',
    and_iff_right hsa_re, and_iff_right hsa_im, ← forall_and, isAccretiveDissipative_iff]
  exact forall_congr' fun x ↦ by
    rw [(re_and_im_inner_eq_reApplyInnerSelf T x).1, (re_and_im_inner_eq_reApplyInnerSelf T x).2]

/-- The real part `ℜ T` of an accretive-dissipative Hilbert-space operator is nonnegative in the
Loewner order. -/
theorem IsAccretiveDissipative.realPart_nonneg {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) : 0 ≤ (ℜ T : H →L[ℂ] H) :=
  (isAccretiveDissipative_iff_realPart_imaginaryPart_nonneg.mp hT).1

/-- The imaginary part `ℑ T` of an accretive-dissipative Hilbert-space operator is nonnegative in
the Loewner order. -/
theorem IsAccretiveDissipative.imaginaryPart_nonneg {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) : 0 ≤ (ℑ T : H →L[ℂ] H) :=
  (isAccretiveDissipative_iff_realPart_imaginaryPart_nonneg.mp hT).2

/-- The real part `ℜ T` of an accretive-dissipative Hilbert-space operator is positive. -/
theorem IsAccretiveDissipative.isPositive_realPart {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) : (ℜ T : H →L[ℂ] H).IsPositive :=
  nonneg_iff_isPositive.mp hT.realPart_nonneg

/-- The imaginary part `ℑ T` of an accretive-dissipative Hilbert-space operator is positive. -/
theorem IsAccretiveDissipative.isPositive_imaginaryPart {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) : (ℑ T : H →L[ℂ] H).IsPositive :=
  nonneg_iff_isPositive.mp hT.imaginaryPart_nonneg

/-- For an accretive-dissipative Hilbert-space operator `T`, `|ℜ T| = ℜ T`. -/
theorem IsAccretiveDissipative.modulus_realPart_eq {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) :
    (ℜ T : H →L[ℂ] H).modulus = (ℜ T : H →L[ℂ] H) :=
  hT.isPositive_realPart.modulus_eq

/-- For an accretive-dissipative Hilbert-space operator `T`, `|ℑ T| = ℑ T`. -/
theorem IsAccretiveDissipative.modulus_imaginaryPart_eq {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) :
    (ℑ T : H →L[ℂ] H).modulus = (ℑ T : H →L[ℂ] H) :=
  hT.isPositive_imaginaryPart.modulus_eq

end AccretiveDissipativeComplete

/-! ### Non-Normal and Negative Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section AccretiveDissipativeWitnesses

/-- The shifted `2 × 2` Jordan block `(2 + I) • 1 + jordanShiftFinTwo` on
`EuclideanSpace ℂ (Fin 2)` is accretive-dissipative. -/
theorem isAccretiveDissipative_two_add_I_smul_one_add_jordanShiftFinTwo :
    IsAccretiveDissipative ((2 + Complex.I) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      jordanShiftFinTwo) := fun x ↦ by
  have hJ : ‖⟪x, jordanShiftFinTwo x⟫_ℂ‖ ≤ (1 / 2) * ‖x‖ ^ 2 := by
    simpa [numericalRadius_jordanShiftFinTwo] using
      jordanShiftFinTwo.norm_inner_apply_self_le_numericalRadius x
  have hJ_re : -(1 / 2) * ‖x‖ ^ 2 ≤ (⟪x, jordanShiftFinTwo x⟫_ℂ).re := by
    linarith [neg_le_abs (⟪x, jordanShiftFinTwo x⟫_ℂ).re,
      Complex.abs_re_le_norm ⟪x, jordanShiftFinTwo x⟫_ℂ]
  have hJ_im : -(1 / 2) * ‖x‖ ^ 2 ≤ (⟪x, jordanShiftFinTwo x⟫_ℂ).im := by
    linarith [neg_le_abs (⟪x, jordanShiftFinTwo x⟫_ℂ).im,
      Complex.abs_im_le_norm ⟪x, jordanShiftFinTwo x⟫_ℂ]
  have hself : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have hdiag_re : ((2 + Complex.I) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re = 2 * ‖x‖ ^ 2 := by
    rw [Complex.re_mul_ofReal]; norm_num
  have hdiag_im : ((2 + Complex.I) * ((‖x‖ ^ 2 : ℝ) : ℂ)).im = ‖x‖ ^ 2 := by
    rw [Complex.im_mul_ofReal]; norm_num
  rw [add_apply, smul_apply, one_apply_eq_self, inner_add_right, inner_smul_right, hself,
    Complex.add_re, Complex.add_im, hdiag_re, hdiag_im]
  exact ⟨by linarith [sq_nonneg ‖x‖], by linarith [sq_nonneg ‖x‖]⟩

/-- The shifted `2 × 2` Jordan block `(2 + I) • 1 + jordanShiftFinTwo` on
`EuclideanSpace ℂ (Fin 2)` is not normal (`¬ IsStarNormal`). -/
theorem not_isStarNormal_two_add_I_smul_one_add_jordanShiftFinTwo :
    ¬ IsStarNormal ((2 + Complex.I) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      jordanShiftFinTwo) := by
  set T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (2 + Complex.I) • 1 + jordanShiftFinTwo
  intro hN
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have he₁_0 : e₁.ofLp 0 = 0 := by simp [e₁]
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 0, RCLike.ofReal_one, one_pow]
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 1, RCLike.ofReal_one, one_pow]
  have hJe₀ : jordanShiftFinTwo e₀ = 0 := by
    rw [jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply, h10, zero_smul]
  have hJe₁ : jordanShiftFinTwo e₁ = e₀ := by
    rw [jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply, h11, one_smul]
  have hJadj_e₀ : (star jordanShiftFinTwo) e₀ = e₁ := by
    rw [star_eq_adjoint, jordanShiftFinTwo_def, InnerProductSpace.adjoint_rankOne,
      InnerProductSpace.rankOne_apply, h00, one_smul]
  have hTe₀ : T e₀ = (2 + Complex.I) • e₀ := by
    simp [T, hJe₀]
  have hTstar_e₀ : (star T) e₀ = (2 - Complex.I) • e₀ + e₁ := by
    rw [show star T = (2 - Complex.I) • (1 : _ →L[ℂ] _) + star jordanShiftFinTwo by
      rw [show T = (2 + Complex.I) • (1 : _ →L[ℂ] _) + jordanShiftFinTwo from rfl,
        star_eq_adjoint, map_add, map_smulₛₗ, ← star_eq_adjoint, ← star_eq_adjoint, star_one]
      simp [sub_eq_add_neg, map_ofNat]]
    simp [hJadj_e₀]
  have hTe₁ : T e₁ = (2 + Complex.I) • e₁ + e₀ := by
    simp [T, hJe₁]
  have hcomm := congrArg (fun S : _ →L[ℂ] _ ↦ ((S e₀).ofLp 0).re) hN.star_comm_self.eq
  have hlhs : (((star T * T) e₀).ofLp 0).re = 5 := by
    rw [_root_.ContinuousLinearMap.mul_def, comp_apply, hTe₀, map_smul, hTstar_e₀]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, he₀_0, he₁_0]
    norm_num
  have hrhs : (((T * star T) e₀).ofLp 0).re = 6 := by
    rw [_root_.ContinuousLinearMap.mul_def, comp_apply, hTstar_e₀, map_add, map_smul, hTe₀, hTe₁]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_0, he₁_0]
    norm_num
  rw [hlhs, hrhs] at hcomm
  norm_num at hcomm

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: there exists a non-normal
accretive-dissipative bounded linear operator. -/
theorem exists_isAccretiveDissipative_not_isStarNormal :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsAccretiveDissipative T ∧ ¬ IsStarNormal T :=
  ⟨(2 + Complex.I) • 1 + jordanShiftFinTwo,
    isAccretiveDissipative_two_add_I_smul_one_add_jordanShiftFinTwo,
    not_isStarNormal_two_add_I_smul_one_add_jordanShiftFinTwo⟩

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: `-1` is not accretive-dissipative, so
`IsAccretiveDissipative` is a non-trivial predicate. -/
theorem exists_not_isAccretiveDissipative :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ¬ IsAccretiveDissipative T :=
  ⟨-1, not_isAccretiveDissipative_neg_one⟩

end AccretiveDissipativeWitnesses

end PaperLib.ContinuousLinearMap
