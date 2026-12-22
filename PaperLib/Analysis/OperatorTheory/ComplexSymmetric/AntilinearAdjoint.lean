module

public import PaperLib.Analysis.OperatorTheory.CNormal.Basic

/-!
# Antilinear Adjoints, Antilinear Normality, and $2$-Normality

This module develops the bounded antilinear adjoint $X^\#$ of a bounded conjugate-linear operator
$X : E \to_{\overline{\mathbb{C}}} F$ between Hilbert spaces, together with antilinear normality,
$2$-normality, and bridges to $C$-normality (`PaperLib.Analysis.OperatorTheory.CNormal.Basic`):

1. **Antilinear adjoints (`PaperLib.ContinuousLinearMap.antilinearAdjoint`)**: for any `RCLike 𝕜`
   and complete inner product spaces `E, F` over `𝕜`, the unique bounded conjugate-linear operator
   `antilinearAdjoint X : F →L⋆[𝕜] E` satisfying `⟪antilinearAdjoint X y, x⟫_𝕜 = ⟪X x, y⟫_𝕜`
   (equivalently `⟪X x, y⟫_𝕜 = starRingEnd 𝕜 ⟪x, antilinearAdjoint X y⟫_𝕜`), bundled as a
   `𝕜`-linear isometric equivalence `(E →L⋆[𝕜] F) ≃ₗᵢ[𝕜] (F →L⋆[𝕜] E)`, with involution and
   mixed linear/antilinear composition laws.
2. **Antilinear normality, $2$-normality, and $C$-normality bridges**:
   `PaperLib.ContinuousLinearMap.IsAntilinearNormal`, `PaperLib.ContinuousLinearMap.IsTwoNormal`,
   equivalence of `PaperLib.ContinuousLinearMap.IsCNormal C S` with antilinear normality of
   `S ∘ C` (`PaperLib.ContinuousLinearMap.isCNormal_iff_antilinearNormal`), adjoint invariance
   (`PaperLib.ContinuousLinearMap.isCNormal_adjoint_iff`), and scalar closure
   (`PaperLib.ContinuousLinearMap.IsCNormal.smul`).

## Main definitions

- `PaperLib.ContinuousLinearMap.antilinearAdjoint`
- `PaperLib.ContinuousLinearMap.IsAntilinearNormal`
- `PaperLib.ContinuousLinearMap.IsTwoNormal`

## Main results

- `PaperLib.ContinuousLinearMap.eq_antilinearAdjoint_iff`,
  `PaperLib.ContinuousLinearMap.antilinearAdjoint_inner_left`,
  `PaperLib.ContinuousLinearMap.antilinearAdjoint_inner_right`,
  `PaperLib.ContinuousLinearMap.inner_eq_conj_inner_antilinearAdjoint`,
  `PaperLib.ContinuousLinearMap.antilinearAdjoint_antilinearAdjoint`,
  `PaperLib.ContinuousLinearMap.antilinearAdjoint_symm_eq`,
  `PaperLib.ContinuousLinearMap.adjoint_comp_antilinear`,
  `PaperLib.ContinuousLinearMap.antilinearAdjoint_comp_linear`,
  `PaperLib.ContinuousLinearMap.antilinearAdjoint_linear_comp`,
  `PaperLib.ContinuousLinearMap.antilinearAdjoint_conjLinearIsometryEquiv`.
- `PaperLib.InnerProductSpace.IsConjugation.antilinearAdjoint_coe`,
  `PaperLib.InnerProductSpace.IsConjugation.antilinearAdjoint_coe_comp`,
  `PaperLib.InnerProductSpace.IsConjugation.antilinearAdjoint_comp_coe`.
- `PaperLib.ContinuousLinearMap.isAntilinearNormal_iff`,
  `PaperLib.ContinuousLinearMap.isTwoNormal_iff`,
  `PaperLib.ContinuousLinearMap.isTwoNormal_zero`,
  `PaperLib.ContinuousLinearMap.isTwoNormal_one`,
  `PaperLib.ContinuousLinearMap.IsTwoNormal.smul`,
  `PaperLib.ContinuousLinearMap.IsTwoNormal.adjoint`,
  `PaperLib.IsStarNormal.isTwoNormal`.
- `PaperLib.ContinuousLinearMap.isCNormal_iff_antilinearNormal`,
  `PaperLib.ContinuousLinearMap.isCNormal_adjoint_iff`,
  `PaperLib.ContinuousLinearMap.IsCNormal.smul`.

## References

- F. Herbut and M. Vujičić, *Basic Algebra of Antilinear Operators and Some Applications. I*,
  J. Math. Phys. 8 (1967), no. 6, 1345–1354, DOI: `10.1063/1.1705348`.
- S. R. Garcia, E. Prodan, and M. Putinar, *Mathematical and physical aspects of complex symmetric
  operators*, J. Phys. A 47 (2014), no. 35, 353001, DOI: `10.1088/1751-8113/47/35/353001`.
- C. Wang, J. Zhao, and S. Zhu, *Remarks on the structure of $C$-normal operators*,
  Linear and Multilinear Algebra 70 (2020), no. 9, 1682–1696,
  DOI: `10.1080/03081087.2020.1771254`.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and their Operators*,
  Cambridge University Press (2016), DOI: `10.1017/cbo9781316258231`.
- J. B. Conway, *A Course in Functional Analysis*, Graduate Texts in Mathematics,
  Springer (1985), DOI: `10.1007/978-1-4757-3828-5`.
* Messaoud Guesba, Ismail Lakehal, Sid Ahmed Ould Ahmed Mahmoud, *Structural properties of
  2-C-normal operators*, arXiv:2510.06883 (2025) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.InnerProductSpace

section AntilinearAdjoint

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

private noncomputable def antilinearAdjointDual (X : E →L⋆[𝕜] F) (y : F) : StrongDual 𝕜 E :=
  LinearMap.mkContinuous
    { toFun x := ⟪X x, y⟫_𝕜
      map_add' x₁ x₂ := by simp [inner_add_left]
      map_smul' c x := by
        simp [map_smulₛₗ, inner_smul_left] }
    (‖X‖ * ‖y‖)
    fun x ↦ by
      calc ‖⟪X x, y⟫_𝕜‖ ≤ ‖X x‖ * ‖y‖ := norm_inner_le_norm _ _
        _ ≤ (‖X‖ * ‖x‖) * ‖y‖ := by gcongr; exact X.le_opNorm x
        _ = ‖X‖ * ‖y‖ * ‖x‖ := by ring

@[simp]
private theorem antilinearAdjointDual_apply (X : E →L⋆[𝕜] F) (y : F) (x : E) :
    antilinearAdjointDual X y x = ⟪X x, y⟫_𝕜 := rfl

private theorem antilinearAdjointDual_add (X : E →L⋆[𝕜] F) (y₁ y₂ : F) :
    antilinearAdjointDual X (y₁ + y₂) =
      antilinearAdjointDual X y₁ + antilinearAdjointDual X y₂ := by
  ext x
  simp [inner_add_right]

private theorem antilinearAdjointDual_smul (X : E →L⋆[𝕜] F) (c : 𝕜) (y : F) :
    antilinearAdjointDual X (c • y) = c • antilinearAdjointDual X y := by
  ext x
  simp [inner_smul_right]

private noncomputable def antilinearAdjointAux [CompleteSpace E] (X : E →L⋆[𝕜] F) :
    F →L⋆[𝕜] E :=
  LinearMap.mkContinuous
    { toFun y := (toDual 𝕜 E).symm (antilinearAdjointDual X y)
      map_add' y₁ y₂ := by rw [antilinearAdjointDual_add, map_add]
      map_smul' c y := by
        rw [antilinearAdjointDual_smul]
        simp [map_smulₛₗ] }
    ‖X‖
    fun y ↦ by
      change ‖(toDual 𝕜 E).symm (antilinearAdjointDual X y)‖ ≤ ‖X‖ * ‖y‖
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg X) (norm_nonneg y)) _

private theorem antilinearAdjointAux_inner_left [CompleteSpace E] (X : E →L⋆[𝕜] F) (x : E)
    (y : F) : ⟪antilinearAdjointAux X y, x⟫_𝕜 = ⟪X x, y⟫_𝕜 := by
  change (toDual 𝕜 E ((toDual 𝕜 E).symm (antilinearAdjointDual X y))) x = ⟪X x, y⟫_𝕜
  rw [LinearIsometryEquiv.apply_symm_apply, antilinearAdjointDual_apply]

private theorem antilinearAdjointAux_inner_right [CompleteSpace E] (X : E →L⋆[𝕜] F) (x : E)
    (y : F) : ⟪x, antilinearAdjointAux X y⟫_𝕜 = ⟪y, X x⟫_𝕜 := by
  rw [← inner_conj_symm x (antilinearAdjointAux X y), antilinearAdjointAux_inner_left,
    inner_conj_symm]

private theorem antilinearAdjointAux_invol [CompleteSpace E] [CompleteSpace F]
    (X : E →L⋆[𝕜] F) : antilinearAdjointAux (antilinearAdjointAux X) = X := by
  ext x
  refine ext_inner_right 𝕜 fun y ↦ ?_
  rw [antilinearAdjointAux_inner_left, antilinearAdjointAux_inner_left]

private theorem antilinearAdjointAux_norm [CompleteSpace E] [CompleteSpace F]
    (X : E →L⋆[𝕜] F) : ‖antilinearAdjointAux X‖ = ‖X‖ := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg X) _
  · nth_rw 1 [← antilinearAdjointAux_invol X]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- The **antilinear adjoint** $X^\#$ of a bounded conjugate-linear operator `X : E →L⋆[𝕜] F`
between Hilbert spaces, uniquely characterized by `⟪X^# y, x⟫_𝕜 = ⟪X x, y⟫_𝕜` (equivalently
`⟪X x, y⟫_𝕜 = starRingEnd 𝕜 ⟪x, X^# y⟫_𝕜`), bundled as a `𝕜`-linear isometric equivalence
`(E →L⋆[𝕜] F) ≃ₗᵢ[𝕜] (F →L⋆[𝕜] E)`. -/
noncomputable def antilinearAdjoint [CompleteSpace E] [CompleteSpace F] :
    (E →L⋆[𝕜] F) ≃ₗᵢ[𝕜] (F →L⋆[𝕜] E) where
  toFun := antilinearAdjointAux
  invFun := antilinearAdjointAux
  map_add' X₁ X₂ := by
    ext y
    refine ext_inner_right 𝕜 fun x ↦ ?_
    change ⟪antilinearAdjointAux (X₁ + X₂) y, x⟫_𝕜 =
      ⟪antilinearAdjointAux X₁ y + antilinearAdjointAux X₂ y, x⟫_𝕜
    rw [antilinearAdjointAux_inner_left, add_apply, inner_add_left,
      inner_add_left, antilinearAdjointAux_inner_left, antilinearAdjointAux_inner_left]
  map_smul' c X := by
    ext y
    refine ext_inner_right 𝕜 fun x ↦ ?_
    change ⟪antilinearAdjointAux (c • X) y, x⟫_𝕜 =
      ⟪(RingHom.id 𝕜 c) • antilinearAdjointAux X y, x⟫_𝕜
    rw [antilinearAdjointAux_inner_left, smul_apply, RingHom.id_apply, inner_smul_left,
      inner_smul_left, antilinearAdjointAux_inner_left]
  left_inv := antilinearAdjointAux_invol
  right_inv := antilinearAdjointAux_invol
  norm_map' := antilinearAdjointAux_norm

/-- Uniqueness characterization of `PaperLib.ContinuousLinearMap.antilinearAdjoint`. -/
theorem eq_antilinearAdjoint_iff [CompleteSpace E] [CompleteSpace F]
    (X : E →L⋆[𝕜] F) (Y : F →L⋆[𝕜] E) :
    Y = antilinearAdjoint X ↔ ∀ x y, ⟪Y y, x⟫_𝕜 = ⟪X x, y⟫_𝕜 := by
  refine ⟨fun h x y ↦ by rw [h]; exact antilinearAdjointAux_inner_left X x y, fun h ↦ ?_⟩
  ext y
  refine ext_inner_right 𝕜 fun x ↦ ?_
  change ⟪Y y, x⟫_𝕜 = ⟪antilinearAdjointAux X y, x⟫_𝕜
  rw [antilinearAdjointAux_inner_left, h x y]

section Properties

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-- Fundamental inner-product identity: `⟪antilinearAdjoint X y, x⟫_𝕜 = ⟪X x, y⟫_𝕜`. -/
theorem antilinearAdjoint_inner_left (X : E →L⋆[𝕜] F) (x : E) (y : F) :
    ⟪antilinearAdjoint X y, x⟫_𝕜 = ⟪X x, y⟫_𝕜 :=
  antilinearAdjointAux_inner_left X x y

/-- Fundamental inner-product identity on the right:
`⟪x, antilinearAdjoint X y⟫_𝕜 = ⟪y, X x⟫_𝕜`. -/
theorem antilinearAdjoint_inner_right (X : E →L⋆[𝕜] F) (x : E) (y : F) :
    ⟪x, antilinearAdjoint X y⟫_𝕜 = ⟪y, X x⟫_𝕜 :=
  antilinearAdjointAux_inner_right X x y

/-- Conjugate inner-product form: `⟪X x, y⟫_𝕜 = starRingEnd 𝕜 ⟪x, antilinearAdjoint X y⟫_𝕜`. -/
theorem inner_eq_conj_inner_antilinearAdjoint (X : E →L⋆[𝕜] F) (x : E) (y : F) :
    ⟪X x, y⟫_𝕜 = starRingEnd 𝕜 ⟪x, antilinearAdjoint X y⟫_𝕜 := by
  rw [antilinearAdjoint_inner_right, inner_conj_symm]

/-- `antilinearAdjoint` is an involution. -/
@[simp]
theorem antilinearAdjoint_antilinearAdjoint (X : E →L⋆[𝕜] F) :
    antilinearAdjoint (antilinearAdjoint X) = X :=
  antilinearAdjointAux_invol X

/-- The inverse of `antilinearAdjoint` is `antilinearAdjoint`. -/
@[simp]
theorem antilinearAdjoint_symm_eq :
    (antilinearAdjoint (𝕜 := 𝕜) (E := E) (F := F)).symm = antilinearAdjoint := by
  ext X y
  exact rfl

/-- The linear adjoint of a composition of two conjugate-linear operators is the reverse-ordered
composition of their antilinear adjoints: `(X ∘ Y)† = Y^# ∘ X^#`. -/
theorem adjoint_comp_antilinear (X : F →L⋆[𝕜] G) (Y : E →L⋆[𝕜] F) :
    (X.comp Y).adjoint = (antilinearAdjoint Y).comp (antilinearAdjoint X) := by
  refine ((eq_adjoint_iff _ _).mpr fun z x ↦ ?_).symm
  simp only [comp_apply]
  rw [antilinearAdjoint_inner_left, antilinearAdjoint_inner_right]

/-- The antilinear adjoint of `X ∘ A` (`X` antilinear, `A` linear) is `A† ∘ X^#`. -/
@[simp]
theorem antilinearAdjoint_comp_linear (X : F →L⋆[𝕜] G) (A : E →L[𝕜] F) :
    antilinearAdjoint (X.comp A) = A.adjoint.comp (antilinearAdjoint X) := by
  refine ((eq_antilinearAdjoint_iff _ _).mpr fun x z ↦ ?_).symm
  simp only [comp_apply]
  rw [adjoint_inner_left, antilinearAdjoint_inner_left]

/-- The antilinear adjoint of `A ∘ X` (`A` linear, `X` antilinear) is `X^# ∘ A†`. -/
@[simp]
theorem antilinearAdjoint_linear_comp (A : F →L[𝕜] G) (X : E →L⋆[𝕜] F) :
    antilinearAdjoint (A.comp X) = (antilinearAdjoint X).comp A.adjoint := by
  refine ((eq_antilinearAdjoint_iff _ _).mpr fun x z ↦ ?_).symm
  simp only [comp_apply]
  rw [antilinearAdjoint_inner_left, adjoint_inner_right]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem inner_conjLinearIsometryEquiv_symm (C : E ≃ₗᵢ⋆[𝕜] F) (x : E) (y : F) :
    ⟪C.symm y, x⟫_𝕜 = ⟪C x, y⟫_𝕜 := by
  have hre : RCLike.re ⟪C.symm y, x⟫_𝕜 = RCLike.re ⟪C x, y⟫_𝕜 := by
    rw [inner_re_symm,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four]
    have h1 : ‖C x + y‖ = ‖x + C.symm y‖ := by
      simpa [map_add, C.apply_symm_apply] using C.norm_map (x + C.symm y)
    have h2 : ‖C x - y‖ = ‖x - C.symm y‖ := by
      simpa [map_sub, C.apply_symm_apply] using C.norm_map (x - C.symm y)
    rw [h1, h2]
  have him : RCLike.im ⟪C.symm y, x⟫_𝕜 = RCLike.im ⟪C x, y⟫_𝕜 := by
    rw [← neg_neg (RCLike.im ⟪C.symm y, x⟫_𝕜), ← inner_im_symm,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four]
    have hI : starRingEnd 𝕜 (RCLike.I : 𝕜) = -(RCLike.I : 𝕜) := by
      rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | _
      · simp [h0]
      · exact RCLike.conj_I
    have h1 : ‖C x - (RCLike.I : 𝕜) • y‖ = ‖x + (RCLike.I : 𝕜) • C.symm y‖ := by
      have hm : C (x + (RCLike.I : 𝕜) • C.symm y) = C x - (RCLike.I : 𝕜) • y := by
        rw [map_add, map_smulₛₗ, hI, neg_smul, ← sub_eq_add_neg, C.apply_symm_apply]
      rw [← hm, C.norm_map]
    have h2 : ‖C x + (RCLike.I : 𝕜) • y‖ = ‖x - (RCLike.I : 𝕜) • C.symm y‖ := by
      have hm : C (x - (RCLike.I : 𝕜) • C.symm y) = C x + (RCLike.I : 𝕜) • y := by
        rw [map_sub, map_smulₛₗ, hI, neg_smul, sub_neg_eq_add, C.apply_symm_apply]
      rw [← hm, C.norm_map]
    rw [h1, h2]
    ring
  exact RCLike.ext hre him

/-- The antilinear adjoint of a conjugate-linear isometric equivalence is its inverse. -/
@[simp]
theorem antilinearAdjoint_conjLinearIsometryEquiv (C : E ≃ₗᵢ⋆[𝕜] F) :
    antilinearAdjoint (C : E →L⋆[𝕜] F) = (C.symm : F →L⋆[𝕜] E) := by
  refine ((eq_antilinearAdjoint_iff _ _).mpr fun x y ↦ ?_).symm
  exact inner_conjLinearIsometryEquiv_symm C x y

end Properties

end AntilinearAdjoint

end ContinuousLinearMap

namespace InnerProductSpace

open _root_.InnerProductSpace
open PaperLib.ContinuousLinearMap

section ComplexConjugationRules

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A conjugation `C` is its own antilinear adjoint: $C^\# = C$. -/
theorem IsConjugation.antilinearAdjoint_coe
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) :
    antilinearAdjoint (C : H →L⋆[ℂ] H) = (C : H →L⋆[ℂ] H) := by
  rw [antilinearAdjoint_conjLinearIsometryEquiv, hC.symm_eq]

/-- For a conjugation `C` and bounded linear operator `S`, $(C S)^\# = S^* C$. -/
theorem IsConjugation.antilinearAdjoint_coe_comp
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (S : H →L[ℂ] H) :
    antilinearAdjoint ((C : H →L⋆[ℂ] H).comp S) = S.adjoint.comp (C : H →L⋆[ℂ] H) := by
  rw [antilinearAdjoint_comp_linear, hC.antilinearAdjoint_coe]

/-- For a conjugation `C` and bounded linear operator `S`, $(S C)^\# = C S^*$. -/
theorem IsConjugation.antilinearAdjoint_comp_coe
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (S : H →L[ℂ] H) :
    antilinearAdjoint (S.comp (C : H →L⋆[ℂ] H)) = (C : H →L⋆[ℂ] H).comp S.adjoint := by
  rw [antilinearAdjoint_linear_comp, hC.antilinearAdjoint_coe]

end ComplexConjugationRules

end InnerProductSpace

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.InnerProductSpace PaperLib.InnerProductSpace

section NormalityClasses

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- A bounded conjugate-linear operator `X : E →L⋆[𝕜] E` is *antilinearly normal* if
$X^\# X = X X^\#$. -/
@[expose] def IsAntilinearNormal (X : E →L⋆[𝕜] E) : Prop :=
  (antilinearAdjoint X).comp X = X.comp (antilinearAdjoint X)

/-- Pointwise characterization of `PaperLib.ContinuousLinearMap.IsAntilinearNormal`. -/
@[grind =]
theorem isAntilinearNormal_iff {X : E →L⋆[𝕜] E} :
    IsAntilinearNormal X ↔ ∀ x : E, antilinearAdjoint X (X x) = X (antilinearAdjoint X x) :=
  _root_.ContinuousLinearMap.ext_iff

/-- A bounded linear operator `S : E →L[𝕜] E` is *$2$-normal* if $S^2 S^* = S^* S^2$. -/
@[expose] def IsTwoNormal (S : E →L[𝕜] E) : Prop :=
  S ^ 2 * S.adjoint = S.adjoint * S ^ 2

/-- Pointwise characterization of `PaperLib.ContinuousLinearMap.IsTwoNormal`. -/
@[grind =]
theorem isTwoNormal_iff {S : E →L[𝕜] E} :
    IsTwoNormal S ↔ ∀ x : E, S (S (S.adjoint x)) = S.adjoint (S (S x)) := by
  simp only [IsTwoNormal, sq, _root_.ContinuousLinearMap.ext_iff]
  rfl

/-- `0` is $2$-normal. -/
@[simp]
theorem isTwoNormal_zero : IsTwoNormal (0 : E →L[𝕜] E) := by
  simp [IsTwoNormal]

/-- `1` is $2$-normal. -/
@[simp]
theorem isTwoNormal_one : IsTwoNormal (1 : E →L[𝕜] E) := by
  simp [IsTwoNormal]

/-- Scalar multiples of a $2$-normal operator are $2$-normal. -/
theorem IsTwoNormal.smul {S : E →L[𝕜] E} (hS : IsTwoNormal S) (c : 𝕜) :
    IsTwoNormal (c • S) := by
  rw [isTwoNormal_iff] at hS ⊢
  intro x
  simp only [smul_apply, _root_.ContinuousLinearMap.adjoint.map_smulₛₗ, map_smul, smul_smul]
  rw [hS x]
  ring_nf

/-- The adjoint of a $2$-normal operator is $2$-normal. -/
theorem IsTwoNormal.adjoint {S : E →L[𝕜] E} (hS : IsTwoNormal S) :
    IsTwoNormal S.adjoint := by
  rw [IsTwoNormal] at hS ⊢
  have h := congrArg _root_.ContinuousLinearMap.adjoint hS
  simp only [sq, mul_def, adjoint_comp, adjoint_adjoint] at h ⊢
  change (S.adjoint ∘L S.adjoint) ∘L S = S ∘L (S.adjoint ∘L S.adjoint)
  rw [comp_assoc] at h
  exact h.symm

end NormalityClasses

end ContinuousLinearMap

namespace IsStarNormal

open _root_.ContinuousLinearMap PaperLib.ContinuousLinearMap

/-- Every normal operator (`IsStarNormal`) is $2$-normal. -/
theorem isTwoNormal {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {S : E →L[𝕜] E} (hS : _root_.IsStarNormal S) : IsTwoNormal S := by
  have h : S * S.adjoint = S.adjoint * S := by
    simpa [star_eq_adjoint] using (star_comm_self' S).symm
  rw [IsTwoNormal, sq, mul_assoc, h, ← mul_assoc, h, mul_assoc]

end IsStarNormal

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.InnerProductSpace PaperLib.InnerProductSpace

section CNormality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a conjugation `C`, `S` is $C$-normal if and only if the antilinear operator `S ∘ C` is
antilinearly normal. -/
theorem isCNormal_iff_antilinearNormal {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    (S : H →L[ℂ] H) :
    IsCNormal C S ↔ IsAntilinearNormal (S.comp (C : H →L⋆[ℂ] H)) := by
  rw [isCNormal_iff, isAntilinearNormal_iff, hC.antilinearAdjoint_comp_coe]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simpa [hC.apply_apply] using h x
  · simpa [hC.apply_apply] using h x

/-- For a conjugation `C`, `S.adjoint` is $C$-normal if and only if `S` is $C$-normal. -/
theorem isCNormal_adjoint_iff {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (S : H →L[ℂ] H) :
    IsCNormal C S.adjoint ↔ IsCNormal C S :=
  ⟨fun h ↦ by simpa [adjoint_adjoint] using h.adjoint hC, IsCNormal.adjoint hC⟩

/-- Scalar multiples of a $C$-normal operator are $C$-normal. -/
theorem IsCNormal.smul {C : H ≃ₗᵢ⋆[ℂ] H} {S : H →L[ℂ] H}
    (hS : IsCNormal C S) (c : ℂ) :
    IsCNormal C (c • S) := by
  rw [isCNormal_iff] at hS ⊢
  intro x
  simp only [smul_apply, _root_.ContinuousLinearMap.adjoint.map_smulₛₗ, map_smulₛₗ,
    RingHomCompTriple.comp_apply, RingHom.id_apply, smul_smul]
  rw [hS x, map_mul, Complex.conj_conj, mul_comm]

end CNormality

section Witnesses

private noncomputable def witnessNilpotentTwoOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![x 1, 0]
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp }

private noncomputable def witnessIdempotentNonNormalOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![x 0 + x 1, 0]
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i
        · simp [add_add_add_comm]
        · simp
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i
        · simp [mul_add]
        · simp }

private noncomputable def witnessDiagTwoOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![x 0, 2 * x 1]
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i
        · simp
        · simp [mul_add]
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i
        · simp
        · simp; ring }

private noncomputable def witnessFlipConjTwo :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) :=
  { toFun x := WithLp.toLp 2 ![starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)]
    invFun x := WithLp.toLp 2 ![starRingEnd ℂ (x 1), starRingEnd ℂ (x 0)]
    map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
      fin_cases i <;> simp
    map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
      fin_cases i <;> simp
    left_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
      fin_cases i <;> simp
    right_inv x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
      fin_cases i <;> simp
    norm_map' x := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_comm] }

/-- Nontrivial positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)` for
`IsTwoNormal`, `IsCNormal`, and `IsAntilinearNormal`. -/
private theorem exists_nontrivial_antilinear_two_cnormal_witnesses :
    (∃ S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsTwoNormal S ∧ ¬ _root_.IsStarNormal S) ∧
    (∃ S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), ¬ IsTwoNormal S) ∧
    (∃ (C : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2))
      (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsConjugation C ∧ IsCNormal C S ∧ IsAntilinearNormal (S.comp (C : _ →L⋆[ℂ] _))) ∧
    (∃ (C : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2))
      (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsConjugation C ∧ ¬ IsCNormal C S ∧ ¬ IsAntilinearNormal (S.comp (C : _ →L⋆[ℂ] _))) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have he0_0 : (e 0) 0 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
  have he0_1 : (e 0) 1 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  have he1_0 : (e 1) 0 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  have he1_1 : (e 1) 1 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
  have hv : ∀ v : EuclideanSpace ℂ (Fin 2), v = v 0 • e 0 + v 1 • e 1 := fun v ↦ by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    fin_cases i
    · simp [he0_0, he1_0]
    · simp [he0_1, he1_1]
  have hnil_sq : witnessNilpotentTwoOp ^ 2 = 0 := by
    ext x i
    fin_cases i <;> simp [sq, witnessNilpotentTwoOp]
  have hnil_e0 : witnessNilpotentTwoOp (e 0) = 0 := by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    fin_cases i <;> simp [witnessNilpotentTwoOp, he0_1]
  have hnil_e1 : witnessNilpotentTwoOp (e 1) = e 0 := by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    fin_cases i <;> simp [witnessNilpotentTwoOp, he1_1, he0_0, he0_1]
  have hnil_not_normal : ¬ _root_.IsStarNormal witnessNilpotentTwoOp := by
    intro hN
    have heq := congrArg (fun A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      ⟪e 0, A (e 0)⟫_ℂ) (star_comm_self' witnessNilpotentTwoOp)
    have h0 : witnessNilpotentTwoOp.adjoint (e 0) = e 1 := by
      refine ext_inner_right ℂ fun v ↦ ?_
      rw [adjoint_inner_left]
      conv_lhs => rw [hv v]
      conv_rhs => rw [hv v]
      simp [map_add, map_smul, hnil_e0, hnil_e1, inner_add_right, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal]
    have h1 : ⟪e 0, (witnessNilpotentTwoOp * star witnessNilpotentTwoOp) (e 0)⟫_ℂ = 1 := by
      change ⟪e 0, witnessNilpotentTwoOp ((star witnessNilpotentTwoOp) (e 0))⟫_ℂ = 1
      rw [star_eq_adjoint, h0, hnil_e1, orthonormal_iff_ite.mp e.orthonormal]
      simp
    have h2 : ⟪e 0, (star witnessNilpotentTwoOp * witnessNilpotentTwoOp) (e 0)⟫_ℂ = 0 := by
      change ⟪e 0, (star witnessNilpotentTwoOp) (witnessNilpotentTwoOp (e 0))⟫_ℂ = 0
      rw [hnil_e0, _root_.ContinuousLinearMap.map_zero, inner_zero_right]
    rw [h1, h2] at heq
    norm_num at heq
  have hidemp_not_two : ¬ IsTwoNormal witnessIdempotentNonNormalOp := by
    intro h2
    rw [isTwoNormal_iff] at h2
    have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) (h2 (e 0))
    have hA_sq : ∀ v : EuclideanSpace ℂ (Fin 2),
        witnessIdempotentNonNormalOp (witnessIdempotentNonNormalOp v) =
          witnessIdempotentNonNormalOp v := fun v ↦ by
      refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
      fin_cases i <;> simp [witnessIdempotentNonNormalOp]
    have hAe0 : witnessIdempotentNonNormalOp (e 0) = e 0 := by
      refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
      fin_cases i <;> simp [witnessIdempotentNonNormalOp, he0_0, he0_1]
    have hAe1 : witnessIdempotentNonNormalOp (e 1) = e 0 := by
      refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
      fin_cases i <;> simp [witnessIdempotentNonNormalOp, he1_0, he1_1, he0_0, he0_1]
    have hAadj_e0 : witnessIdempotentNonNormalOp.adjoint (e 0) = e 0 + e 1 := by
      refine ext_inner_right ℂ fun v ↦ ?_
      rw [adjoint_inner_left]
      conv_lhs => rw [hv v]
      conv_rhs => rw [hv v]
      simp [map_add, map_smul, hAe0, hAe1, inner_add_right, inner_add_left,
        inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
    rw [hA_sq, hAe0, hAe0, hAadj_e0] at hval
    have hL : (witnessIdempotentNonNormalOp (e 0 + e 1)) 1 = 0 := by
      simp [witnessIdempotentNonNormalOp]
    have hR : (e 0 + e 1) 1 = (1 : ℂ) := by simp [he0_1, he1_1]
    rw [hL, hR] at hval
    norm_num at hval
  have hflip : IsConjugation witnessFlipConjTwo := fun x ↦
    WithLp.ofLp_injective 2 <| funext fun i ↦ by
      fin_cases i <;> simp [witnessFlipConjTwo]
  have hdiag_adj : witnessDiagTwoOp.adjoint = witnessDiagTwoOp := by
    refine ((eq_adjoint_iff witnessDiagTwoOp witnessDiagTwoOp).mpr fun x y ↦ ?_).symm
    have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    simp [PiLp.inner_apply, Fin.sum_univ_two, witnessDiagTwoOp, hc2]
    ring
  have hdiag_not_cnorm : ¬ IsCNormal witnessFlipConjTwo witnessDiagTwoOp := by
    intro hC
    rw [isCNormal_iff] at hC
    have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (hC (e 0))
    rw [hdiag_adj] at hval
    have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    have hl : (witnessFlipConjTwo (witnessDiagTwoOp (witnessDiagTwoOp
        (witnessFlipConjTwo (e 0))))) 0 = 4 := by
      simp [witnessFlipConjTwo, witnessDiagTwoOp, he0_0, he0_1, hc2]
      norm_num
    have hr : (witnessDiagTwoOp (witnessDiagTwoOp (e 0))) 0 = 1 := by
      simp [witnessDiagTwoOp, he0_0]
    rw [hl, hr] at hval
    norm_num at hval
  refine ⟨⟨witnessNilpotentTwoOp, ?_, hnil_not_normal⟩,
    ⟨witnessIdempotentNonNormalOp, hidemp_not_two⟩,
    ⟨e.conjugation, 1, isConjugation_orthonormalBasis e,
      IsConjugation.isCNormal_one (isConjugation_orthonormalBasis e),
      (isCNormal_iff_antilinearNormal (isConjugation_orthonormalBasis e) 1).mp
        (IsConjugation.isCNormal_one (isConjugation_orthonormalBasis e))⟩,
    ⟨witnessFlipConjTwo, witnessDiagTwoOp, hflip, hdiag_not_cnorm, ?_⟩⟩
  · rw [IsTwoNormal, hnil_sq, zero_mul, mul_zero]
  · rwa [← isCNormal_iff_antilinearNormal hflip witnessDiagTwoOp]

end Witnesses

end ContinuousLinearMap

end PaperLib
