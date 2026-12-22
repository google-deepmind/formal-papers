module

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Lumer--Giles Semi-Inner Products over Real and Complex Scalars

This module develops the general theory of Lumer--Giles semi-inner products over `RCLike` scalars
(`ℝ` and `ℂ`), Giles's projective-ray existence theorem via Hahn--Banach duality functionals,
uniqueness on smooth normed spaces and inner product spaces, linear angular coercivity, and
uniform-convexity angular separation for idempotent operators and invertible perturbations.

## Main declarations

* `NormedSpace.IsSemiInnerProduct`: predicate for a pairing `s : E → E → 𝕜` that is `𝕜`-linear
  in the first argument, conjugate-homogeneous in the second (`s x (c • y) = star c * s x y`),
  normalized (`s x x = (‖x‖ : 𝕜) ^ 2`), and Cauchy--Schwarz bounded (`‖s x y‖ ≤ ‖x‖ * ‖y‖`).
* `NormedSpace.IsSemiInnerProduct.toStrongDual`, `NormedSpace.IsSemiInnerProduct.mem_dualitySet`,
  `NormedSpace.IsSemiInnerProduct.isBirkhoffOrthogonal`: dual-functional realization in
  `TauCeti.dualitySet` and implication to `NormedSpace.IsBirkhoffOrthogonal`.
* `NormedSpace.IsLumerSemiInnerProduct`, `NormedSpace.isSemiInnerProduct_real_iff`: real-scalar
  specialization equating `IsSemiInnerProduct ℝ` with real Lumer semi-inner products.
* `NormedSpace.gilesDualityFunctional`, `NormedSpace.gilesSemiInnerProduct`,
  `NormedSpace.isSemiInnerProduct_gilesSemiInnerProduct`, `NormedSpace.exists_isSemiInnerProduct`:
  Giles's (1967) homogeneous duality-selection construction on every `𝕜`-seminormed space.
* `NormedSpace.smoothSemiInnerProduct`, `NormedSpace.isSemiInnerProduct_smoothSemiInnerProduct`,
  `NormedSpace.IsSemiInnerProduct.eq_dualityMap`, `NormedSpace.gilesSemiInnerProduct_eq_dualityMap`,
  `NormedSpace.isSemiInnerProduct_inner`, `NormedSpace.smoothSemiInnerProduct_eq_inner`,
  `NormedSpace.gilesSemiInnerProduct_eq_inner`: uniqueness on smooth spaces and inner product
  spaces.
* `NormedSpace.IsSemiInnerProduct.norm_add_ofReal_smul_ge_of_re_ge`,
  `NormedSpace.IsSemiInnerProduct.norm_add_smul_ge_of_re_ge`: linear angular coercivity lower
  bounds without uniform convexity.
*
`NormedSpace.IsSemiInnerProduct.exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem_comp_isUnit`
  and `NormedSpace.IsSemiInnerProduct.exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem`:
  uniform-convexity angular separation for continuous idempotents `P` and units `S`.
* Positive and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` and `(Fin 2 → ℂ, ‖·‖_∞)`.

## References

* Dimosthenis Drivaliaris, Nikos Yannakakis, *A geometric characterization of range-kernel
  complementarity*, arXiv:2301.08471 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace NormedSpace

/-! ### Lumer--Giles semi-inner products and calculus -/

section SemiInnerProduct

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A pairing `s : E → E → 𝕜` on a seminormed space over `𝕜 = ℝ` or `ℂ` is a **Lumer--Giles
semi-inner product** if it is additive and `𝕜`-homogeneous in its first argument,
conjugate-homogeneous in its second argument (`s x (c • y) = star c * s x y`), normalized by
`s x x = (‖x‖ : 𝕜) ^ 2`, and satisfies the Cauchy--Schwarz bound `‖s x y‖ ≤ ‖x‖ * ‖y‖`. -/
@[expose] def IsSemiInnerProduct (s : E → E → 𝕜) : Prop :=
  (∀ x₁ x₂ y : E, s (x₁ + x₂) y = s x₁ y + s x₂ y) ∧
  (∀ (c : 𝕜) (x y : E), s (c • x) y = c * s x y) ∧
  (∀ (c : 𝕜) (x y : E), s x (c • y) = star c * s x y) ∧
  (∀ x : E, s x x = (‖x‖ : 𝕜) ^ 2) ∧
  (∀ x y : E, ‖s x y‖ ≤ ‖x‖ * ‖y‖)

variable {𝕜}

/-- Defining characterization of `NormedSpace.IsSemiInnerProduct`. -/
theorem isSemiInnerProduct_def {s : E → E → 𝕜} :
    IsSemiInnerProduct 𝕜 s ↔
      (∀ x₁ x₂ y : E, s (x₁ + x₂) y = s x₁ y + s x₂ y) ∧
      (∀ (c : 𝕜) (x y : E), s (c • x) y = c * s x y) ∧
      (∀ (c : 𝕜) (x y : E), s x (c • y) = star c * s x y) ∧
      (∀ x : E, s x x = (‖x‖ : 𝕜) ^ 2) ∧
      (∀ x y : E, ‖s x y‖ ≤ ‖x‖ * ‖y‖) :=
  Iff.rfl

/-- Unfolded equivalence characterization of `NormedSpace.IsSemiInnerProduct`. -/
@[simp, grind =]
theorem isSemiInnerProduct_iff {s : E → E → 𝕜} :
    IsSemiInnerProduct 𝕜 s ↔
      (∀ x₁ x₂ y : E, s (x₁ + x₂) y = s x₁ y + s x₂ y) ∧
      (∀ (c : 𝕜) (x y : E), s (c • x) y = c * s x y) ∧
      (∀ (c : 𝕜) (x y : E), s x (c • y) = star c * s x y) ∧
      (∀ x : E, s x x = (‖x‖ : 𝕜) ^ 2) ∧
      (∀ x y : E, ‖s x y‖ ≤ ‖x‖ * ‖y‖) :=
  Iff.rfl

namespace IsSemiInnerProduct

variable {s : E → E → 𝕜}

/-- Additivity in the first argument. -/
theorem add_left (hs : IsSemiInnerProduct 𝕜 s) (x₁ x₂ y : E) :
    s (x₁ + x₂) y = s x₁ y + s x₂ y :=
  hs.1 x₁ x₂ y

/-- `𝕜`-homogeneity in the first argument. -/
theorem smul_left (hs : IsSemiInnerProduct 𝕜 s) (c : 𝕜) (x y : E) :
    s (c • x) y = c * s x y :=
  hs.2.1 c x y

/-- Conjugate-homogeneity in the second argument. -/
theorem smul_right (hs : IsSemiInnerProduct 𝕜 s) (c : 𝕜) (x y : E) :
    s x (c • y) = star c * s x y :=
  hs.2.2.1 c x y

/-- Diagonal normalization `s x x = (‖x‖ : 𝕜) ^ 2`. -/
theorem apply_self (hs : IsSemiInnerProduct 𝕜 s) (x : E) :
    s x x = (‖x‖ : 𝕜) ^ 2 :=
  hs.2.2.2.1 x

/-- Cauchy--Schwarz inequality `‖s x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_le (hs : IsSemiInnerProduct 𝕜 s) (x y : E) :
    ‖s x y‖ ≤ ‖x‖ * ‖y‖ :=
  hs.2.2.2.2 x y

/-- Vanishing at zero in the first argument. -/
theorem zero_left (hs : IsSemiInnerProduct 𝕜 s) (y : E) : s 0 y = 0 := by
  rw [← zero_smul 𝕜 (0 : E), hs.smul_left, zero_mul]

/-- Vanishing at zero in the second argument. -/
theorem zero_right (hs : IsSemiInnerProduct 𝕜 s) (x : E) : s x 0 = 0 := by
  rw [← zero_smul 𝕜 (0 : E), hs.smul_right, star_zero, zero_mul]

/-- Negation in the first argument. -/
theorem neg_left (hs : IsSemiInnerProduct 𝕜 s) (x y : E) : s (-x) y = -s x y := by
  rw [← neg_one_smul 𝕜 x, hs.smul_left, neg_one_mul]

/-- Negation in the second argument. -/
theorem neg_right (hs : IsSemiInnerProduct 𝕜 s) (x y : E) : s x (-y) = -s x y := by
  rw [← neg_one_smul 𝕜 y, hs.smul_right, star_neg, star_one, neg_one_mul]

/-- Subtraction in the first argument. -/
theorem sub_left (hs : IsSemiInnerProduct 𝕜 s) (x₁ x₂ y : E) :
    s (x₁ - x₂) y = s x₁ y - s x₂ y := by
  rw [sub_eq_add_neg, hs.add_left, hs.neg_left, sub_eq_add_neg]

/-- Scaling the second argument by a real scalar embedded in `𝕜`. -/
theorem smul_ofReal_right (hs : IsSemiInnerProduct 𝕜 s) (r : ℝ) (x y : E) :
    s x ((r : 𝕜) • y) = (r : 𝕜) * s x y := by
  rw [hs.smul_right, RCLike.star_def, RCLike.conj_ofReal]

/-- Real scalar homogeneity in the first argument. -/
theorem smul_real_left [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hs : IsSemiInnerProduct 𝕜 s) (r : ℝ) (x y : E) :
    s (r • x) y = (r : 𝕜) * s x y := by
  rw [← algebraMap_smul 𝕜 r x, RCLike.algebraMap_eq_ofReal, hs.smul_left]

/-- Real scalar homogeneity in the second argument. -/
theorem smul_real_right [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hs : IsSemiInnerProduct 𝕜 s) (r : ℝ) (x y : E) :
    s x (r • y) = (r : 𝕜) * s x y := by
  rw [← algebraMap_smul 𝕜 r y, RCLike.algebraMap_eq_ofReal, hs.smul_ofReal_right]

/-- Real part of the diagonal evaluation `RCLike.re (s x x) = ‖x‖ ^ 2`. -/
theorem re_apply_self (hs : IsSemiInnerProduct 𝕜 s) (x : E) :
    RCLike.re (s x x) = ‖x‖ ^ 2 := by
  rw [hs.apply_self, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Imaginary part of the diagonal evaluation `RCLike.im (s x x) = 0`. -/
theorem im_apply_self (hs : IsSemiInnerProduct 𝕜 s) (x : E) :
    RCLike.im (s x x) = 0 := by
  rw [hs.apply_self, ← RCLike.ofReal_pow, RCLike.ofReal_im]

/-- Real-part Cauchy--Schwarz upper bound `RCLike.re (s x y) ≤ ‖x‖ * ‖y‖`. -/
theorem re_le_norm_mul_norm (hs : IsSemiInnerProduct 𝕜 s) (x y : E) :
    RCLike.re (s x y) ≤ ‖x‖ * ‖y‖ :=
  (RCLike.re_le_norm (s x y)).trans (hs.norm_le x y)

/-- Absolute real-part Cauchy--Schwarz bound `|RCLike.re (s x y)| ≤ ‖x‖ * ‖y‖`. -/
theorem abs_re_le_norm_mul_norm (hs : IsSemiInnerProduct 𝕜 s) (x y : E) :
    |RCLike.re (s x y)| ≤ ‖x‖ * ‖y‖ :=
  (RCLike.abs_re_le_norm (s x y)).trans (hs.norm_le x y)

/-- Normalized Cauchy--Schwarz quotient bound `‖s x y‖ / (‖x‖ * ‖y‖) ≤ 1` (including the
totalized `0 / 0 = 0` boundary case). -/
theorem norm_apply_div_le_one (hs : IsSemiInnerProduct 𝕜 s) (x y : E) :
    ‖s x y‖ / (‖x‖ * ‖y‖) ≤ 1 :=
  div_le_one_of_le₀ (hs.norm_le x y) (mul_nonneg (norm_nonneg x) (norm_nonneg y))

/-- Normalized real-part cosine bound `RCLike.re (s x y) / (‖x‖ * ‖y‖) ∈ [-1, 1]` for all
`x, y : E`. -/
theorem re_div_norm_mem_Icc (hs : IsSemiInnerProduct 𝕜 s) (x y : E) :
    RCLike.re (s x y) / (‖x‖ * ‖y‖) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hden : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  have habs : |RCLike.re (s x y) / (‖x‖ * ‖y‖)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hden]
    exact div_le_one_of_le₀ (hs.abs_re_le_norm_mul_norm x y) hden
  exact abs_le.mp habs

/-- Vanishing of a semi-inner product `s y x = 0` implies `IsBirkhoffOrthogonal 𝕜 x y`. -/
theorem isBirkhoffOrthogonal (hs : IsSemiInnerProduct 𝕜 s) {x y : E} (h : s y x = 0) :
    IsBirkhoffOrthogonal 𝕜 x y := by
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · exact isBirkhoffOrthogonal_of_norm_eq_zero hx y
  · refine isBirkhoffOrthogonal_def.mpr fun c ↦
      le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))
    have hval : s (x + c • y) x = (‖x‖ : 𝕜) ^ 2 := by
      rw [hs.add_left, hs.smul_left, h, mul_zero, add_zero, hs.apply_self]
    calc
      ‖x‖ * ‖x‖ = ‖((‖x‖ : 𝕜) ^ 2)‖ := by
        rw [norm_pow, RCLike.norm_ofReal, abs_norm, sq]
      _ = ‖s (x + c • y) x‖ := by rw [hval]
      _ ≤ ‖x + c • y‖ * ‖x‖ := hs.norm_le (x + c • y) x

/-- The continuous `𝕜`-linear functional `x ↦ s x y` associated to a semi-inner product `s` and
vector `y : E`. -/
def toStrongDual (hs : IsSemiInnerProduct 𝕜 s) (y : E) : StrongDual 𝕜 E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ s x y
      map_add' := fun x₁ x₂ ↦ hs.add_left x₁ x₂ y
      map_smul' := fun c x ↦ by simp [hs.smul_left] }
    ‖y‖ fun x ↦ by
      simpa [mul_comm] using hs.norm_le x y

/-- Defining linear-map formula for `NormedSpace.IsSemiInnerProduct.toStrongDual`. -/
theorem toStrongDual_def (hs : IsSemiInnerProduct 𝕜 s) (y : E) :
    hs.toStrongDual y =
      LinearMap.mkContinuous
        { toFun := fun x ↦ s x y
          map_add' := fun x₁ x₂ ↦ hs.add_left x₁ x₂ y
          map_smul' := fun c x ↦ by simp [hs.smul_left] }
        ‖y‖ fun x ↦ by
          simpa [mul_comm] using hs.norm_le x y :=
  by rfl

/-- Evaluation formula for `NormedSpace.IsSemiInnerProduct.toStrongDual`. -/
@[simp, grind =]
theorem toStrongDual_apply (hs : IsSemiInnerProduct 𝕜 s) (x y : E) :
    hs.toStrongDual y x = s x y :=
  by rfl

/-- For every `y : E`, the continuous dual functional `x ↦ s x y` lies in
`TauCeti.dualitySet 𝕜 y`. -/
theorem mem_dualitySet (hs : IsSemiInnerProduct 𝕜 s) (y : E) :
    hs.toStrongDual y ∈ TauCeti.dualitySet 𝕜 y := by
  refine TauCeti.mem_dualitySet_iff_norm_le.mpr ⟨hs.apply_self y, ?_⟩
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _

end IsSemiInnerProduct

end SemiInnerProduct

section RealBridge

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pairing `s : E → E → ℝ` on a real seminormed space `E` is a **Lumer semi-inner product** if
it is additive and `ℝ`-homogeneous in its first argument, satisfies `s x x = ‖x‖ ^ 2` and
`|s x y| ≤ ‖x‖ * ‖y‖`, and is `ℝ`-homogeneous in its second argument. Realized as
`IsSemiInnerProduct ℝ s`. -/
abbrev IsLumerSemiInnerProduct (s : E → E → ℝ) : Prop :=
  IsSemiInnerProduct ℝ s

/-- Over `ℝ`, Lumer--Giles semi-inner products (`IsSemiInnerProduct ℝ s`) coincide with Lumer
semi-inner products (`IsLumerSemiInnerProduct s`). -/
theorem isSemiInnerProduct_real_iff {s : E → E → ℝ} :
    IsSemiInnerProduct ℝ s ↔ IsLumerSemiInnerProduct s :=
  Iff.rfl

end RealBridge

/-! ### Giles (1967) existence via projective ray quotients -/

section GilesExistence

variable (𝕜 E : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private def rayRel (u v : {y : E // ‖y‖ ≠ 0}) : Prop :=
  ∃ c : 𝕜, c ≠ 0 ∧ v.val = c • u.val

private lemma rayRel_equivalence : Equivalence (rayRel 𝕜 E) where
  refl u := ⟨1, one_ne_zero, (one_smul 𝕜 u.val).symm⟩
  symm := by
    rintro u v ⟨c, hc, hvc⟩
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [hvc, inv_smul_smul₀ hc]⟩
  trans := by
    rintro u v w ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
    exact ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, by rw [h₂, h₁, smul_smul]⟩

private def raySetoid : Setoid {y : E // ‖y‖ ≠ 0} :=
  ⟨rayRel 𝕜 E, rayRel_equivalence 𝕜 E⟩

section
variable {E}

private lemma ray_rep_spec {y : E} (hy : ‖y‖ ≠ 0) :
    ∃ c : 𝕜, c ≠ 0 ∧
      y = c • (Quotient.out (Quotient.mk (raySetoid 𝕜 E) ⟨y, hy⟩)).val :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (raySetoid 𝕜 E) ⟨y, hy⟩))

private noncomputable def rayScale {y : E} (hy : ‖y‖ ≠ 0) : 𝕜 :=
  (ray_rep_spec 𝕜 hy).choose

private lemma rayScale_eq {y : E} (hy : ‖y‖ ≠ 0) :
    y = rayScale 𝕜 hy • (Quotient.out (Quotient.mk (raySetoid 𝕜 E) ⟨y, hy⟩)).val :=
  (ray_rep_spec 𝕜 hy).choose_spec.2

end

variable {𝕜 E}

private noncomputable def rayRepDual (q : Quotient (raySetoid 𝕜 E)) : StrongDual 𝕜 E :=
  (TauCeti.dualitySet_nonempty 𝕜 (Quotient.out q).val).choose

private lemma rayRepDual_mem (q : Quotient (raySetoid 𝕜 E)) :
    rayRepDual q ∈ TauCeti.dualitySet 𝕜 (Quotient.out q).val :=
  (TauCeti.dualitySet_nonempty 𝕜 (Quotient.out q).val).choose_spec

private lemma smul_eq_zero_of_norm_ne_zero {r : E} (hr : ‖r‖ ≠ 0) {d : 𝕜} (hdr : d • r = 0) :
    d = 0 := by
  have hnorm : ‖d‖ * ‖r‖ = 0 := by
    rw [← norm_smul, hdr, norm_zero]
  exact norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_right hr)

variable (𝕜 E) in
/-- Giles's (1967) conjugate-homogeneous duality selection `E → StrongDual 𝕜 E`, constructed by
choosing one duality functional in `TauCeti.dualitySet 𝕜` for each projective ray of nonzero
seminorm and extending by conjugate-homogeneity and zero on `‖y‖ = 0`. -/
noncomputable def gilesDualityFunctional (y : E) : StrongDual 𝕜 E :=
  if hy : ‖y‖ = 0 then 0
  else star (rayScale 𝕜 hy) • rayRepDual (Quotient.mk (raySetoid 𝕜 E) ⟨y, hy⟩)

/-- For every `y : E`, `gilesDualityFunctional 𝕜 E y` belongs to `TauCeti.dualitySet 𝕜 y`. -/
theorem gilesDualityFunctional_mem_dualitySet (y : E) :
    gilesDualityFunctional 𝕜 E y ∈ TauCeti.dualitySet 𝕜 y := by
  by_cases hy : ‖y‖ = 0
  · simp only [gilesDualityFunctional, hy, ↓reduceDIte]
    exact TauCeti.mem_dualitySet_iff.mpr ⟨by simp [hy], by simp [hy]⟩
  · simp only [gilesDualityFunctional, hy, ↓reduceDIte]
    have hmem := TauCeti.star_smul_mem_dualitySet
      (rayRepDual_mem (Quotient.mk (raySetoid 𝕜 E) ⟨y, hy⟩)) (rayScale 𝕜 hy)
    rwa [← rayScale_eq 𝕜 hy] at hmem

/-- Evaluating `gilesDualityFunctional` at `0` yields `0`. -/
@[simp, grind =]
theorem gilesDualityFunctional_zero :
    gilesDualityFunctional 𝕜 E (0 : E) = 0 := by
  simp [gilesDualityFunctional]

/-- Diagonal evaluation `gilesDualityFunctional 𝕜 E y y = (‖y‖ : 𝕜) ^ 2`. -/
@[simp, grind =]
theorem gilesDualityFunctional_apply_self (y : E) :
    gilesDualityFunctional 𝕜 E y y = (‖y‖ : 𝕜) ^ 2 :=
  (TauCeti.mem_dualitySet_iff.mp (gilesDualityFunctional_mem_dualitySet y)).1

/-- Operator norm equality `‖gilesDualityFunctional 𝕜 E y‖ = ‖y‖`. -/
@[simp, grind =]
theorem norm_gilesDualityFunctional (y : E) :
    ‖gilesDualityFunctional 𝕜 E y‖ = ‖y‖ :=
  (TauCeti.mem_dualitySet_iff.mp (gilesDualityFunctional_mem_dualitySet y)).2

/-- Conjugate-homogeneity
`gilesDualityFunctional 𝕜 E (c • y) = star c • gilesDualityFunctional 𝕜 E y`. -/
@[simp, grind =]
theorem gilesDualityFunctional_smul (c : 𝕜) (y : E) :
    gilesDualityFunctional 𝕜 E (c • y) = star c • gilesDualityFunctional 𝕜 E y := by
  by_cases hy : ‖y‖ = 0
  · have hcy : ‖c • y‖ = 0 := by rw [norm_smul, hy, mul_zero]
    simp only [gilesDualityFunctional, hy, hcy, ↓reduceDIte]
    ext x; simp
  · rcases eq_or_ne c 0 with rfl | hc
    · ext x; simp
    · have hcy : ‖c • y‖ ≠ 0 := by
        rw [norm_smul]
        exact mul_ne_zero (norm_ne_zero_iff.mpr hc) hy
      have hq : Quotient.mk (raySetoid 𝕜 E) ⟨c • y, hcy⟩ =
          Quotient.mk (raySetoid 𝕜 E) ⟨y, hy⟩ :=
        (Quotient.sound (⟨c, hc, rfl⟩ : rayRel 𝕜 E ⟨y, hy⟩ ⟨c • y, hcy⟩)).symm
      let q : Quotient (raySetoid 𝕜 E) := Quotient.mk (raySetoid 𝕜 E) ⟨y, hy⟩
      let r : E := (Quotient.out q).val
      have hr : ‖r‖ ≠ 0 := (Quotient.out q).property
      have hy_eq : y = rayScale 𝕜 hy • r := rayScale_eq 𝕜 hy
      have hcy_eq : c • y = rayScale 𝕜 hcy • r := by
        have h := rayScale_eq 𝕜 hcy
        rwa [hq] at h
      have hdiff : (rayScale 𝕜 hcy - c * rayScale 𝕜 hy) • r = 0 := by
        rw [sub_smul, mul_smul, ← hy_eq, ← hcy_eq, sub_self]
      have hscale : rayScale 𝕜 hcy = c * rayScale 𝕜 hy :=
        sub_eq_zero.mp (smul_eq_zero_of_norm_ne_zero hr hdiff)
      simp only [gilesDualityFunctional, hy, hcy, ↓reduceDIte, hq, hscale]
      rw [star_mul, mul_comm (star (rayScale 𝕜 hy)), ← smul_smul]

variable (𝕜 E) in
/-- **Giles's (1967) semi-inner product** on an arbitrary `𝕜`-seminormed space `E`, defined via
the conjugate-homogeneous projective-ray duality selection `gilesDualityFunctional`. -/
noncomputable def gilesSemiInnerProduct (x y : E) : 𝕜 :=
  gilesDualityFunctional 𝕜 E y x

/-- Defining duality-selection formula for `NormedSpace.gilesSemiInnerProduct`. -/
theorem gilesSemiInnerProduct_def (x y : E) :
    gilesSemiInnerProduct 𝕜 E x y = gilesDualityFunctional 𝕜 E y x :=
  by rfl

/-- **Giles's (1967) theorem**: `gilesSemiInnerProduct 𝕜 E` is a Lumer--Giles semi-inner product
on every `𝕜`-seminormed space `E`. -/
theorem isSemiInnerProduct_gilesSemiInnerProduct :
    IsSemiInnerProduct 𝕜 (gilesSemiInnerProduct 𝕜 E) := by
  refine ⟨fun x₁ x₂ y ↦ ?_, fun c x y ↦ ?_, fun c x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact (gilesDualityFunctional 𝕜 E y).map_add x₁ x₂
  · simp [gilesSemiInnerProduct_def]
  · simp [gilesSemiInnerProduct_def]
  · simp [gilesSemiInnerProduct_def]
  · calc
      ‖gilesSemiInnerProduct 𝕜 E x y‖ = ‖gilesDualityFunctional 𝕜 E y x‖ := rfl
      _ ≤ ‖gilesDualityFunctional 𝕜 E y‖ * ‖x‖ := (gilesDualityFunctional 𝕜 E y).le_opNorm x
      _ = ‖x‖ * ‖y‖ := by rw [norm_gilesDualityFunctional, mul_comm]

variable (𝕜 E) in
/-- **Existence of Lumer--Giles semi-inner products**: every `𝕜`-seminormed space admits at least
one `IsSemiInnerProduct 𝕜` pairing. -/
theorem exists_isSemiInnerProduct : ∃ s : E → E → 𝕜, IsSemiInnerProduct 𝕜 s :=
  ⟨gilesSemiInnerProduct 𝕜 E, isSemiInnerProduct_gilesSemiInnerProduct⟩

end GilesExistence

/-! ### Uniqueness on smooth normed spaces and inner product spaces -/

section SmoothAndInner

section Smooth

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [IsSmoothNorm E]

/-- The **canonical Lumer--Giles semi-inner product** on a smooth `𝕜`-seminormed space `E`,
defined by `smoothSemiInnerProduct 𝕜 x y = dualityMap 𝕜 y x`. -/
@[expose] noncomputable def smoothSemiInnerProduct (x y : E) : 𝕜 :=
  dualityMap 𝕜 y x

variable {𝕜}

/-- Defining duality-map formula for `NormedSpace.smoothSemiInnerProduct`. -/
theorem smoothSemiInnerProduct_def :
    smoothSemiInnerProduct 𝕜 (E := E) = fun x y ↦ dualityMap 𝕜 y x :=
  by rfl

/-- Evaluation formula `smoothSemiInnerProduct 𝕜 x y = dualityMap 𝕜 y x`. -/
@[simp, grind =]
theorem smoothSemiInnerProduct_apply (x y : E) :
    smoothSemiInnerProduct 𝕜 x y = dualityMap 𝕜 y x :=
  by rfl

/-- On a smooth `𝕜`-seminormed space, `smoothSemiInnerProduct 𝕜` is a Lumer--Giles semi-inner
product. -/
theorem isSemiInnerProduct_smoothSemiInnerProduct :
    IsSemiInnerProduct 𝕜 (smoothSemiInnerProduct 𝕜 (E := E)) := by
  refine ⟨fun x₁ x₂ y ↦ ?_, fun c x y ↦ ?_, fun c x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simp [map_add]
  · simp [map_smul, smul_eq_mul]
  · simp [dualityMap_smul, smul_eq_mul]
  · simp
  · calc
      ‖smoothSemiInnerProduct 𝕜 x y‖ = ‖dualityMap 𝕜 y x‖ := rfl
      _ ≤ ‖dualityMap 𝕜 y‖ * ‖x‖ := (dualityMap 𝕜 y).le_opNorm x
      _ = ‖x‖ * ‖y‖ := by rw [norm_dualityMap, mul_comm]

/-- **Uniqueness on smooth spaces**: every `IsSemiInnerProduct 𝕜` pairing on a smooth
`𝕜`-seminormed space agrees with `dualityMap 𝕜 y x`. -/
theorem IsSemiInnerProduct.eq_dualityMap {s : E → E → 𝕜} (hs : IsSemiInnerProduct 𝕜 s)
    (x y : E) : s x y = dualityMap 𝕜 y x := by
  have hmem : hs.toStrongDual y = dualityMap 𝕜 y :=
    eq_dualityMap_of_mem_dualitySet (hs.mem_dualitySet y)
  simpa using DFunLike.congr_fun hmem x

/-- Every `IsSemiInnerProduct 𝕜` pairing on a smooth `𝕜`-seminormed space equals
`smoothSemiInnerProduct 𝕜`. -/
theorem IsSemiInnerProduct.eq_smoothSemiInnerProduct {s : E → E → 𝕜}
    (hs : IsSemiInnerProduct 𝕜 s) (x y : E) : s x y = smoothSemiInnerProduct 𝕜 x y :=
  hs.eq_dualityMap x y

/-- On a smooth `𝕜`-seminormed space, Birkhoff--James orthogonality `IsBirkhoffOrthogonal 𝕜 x y`
is equivalent to `smoothSemiInnerProduct 𝕜 y x = 0`. -/
theorem isBirkhoffOrthogonal_iff_smoothSemiInnerProduct_eq_zero {x y : E} :
    IsBirkhoffOrthogonal 𝕜 x y ↔ smoothSemiInnerProduct 𝕜 y x = 0 := by
  rw [isBirkhoffOrthogonal_iff_exists_dualitySet, smoothSemiInnerProduct_apply]
  exact ⟨fun ⟨f, hf, hfy⟩ ↦ eq_dualityMap_of_mem_dualitySet hf ▸ hfy,
    fun h ↦ ⟨dualityMap 𝕜 x, dualityMap_mem_dualitySet 𝕜 x, h⟩⟩

/-- On a smooth `𝕜`-seminormed space, `gilesSemiInnerProduct 𝕜 E x y = dualityMap 𝕜 y x`. -/
theorem gilesSemiInnerProduct_eq_dualityMap (x y : E) :
    gilesSemiInnerProduct 𝕜 E x y = dualityMap 𝕜 y x :=
  isSemiInnerProduct_gilesSemiInnerProduct.eq_dualityMap x y

end Smooth

section InnerProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In any inner product space over `𝕜`, the swapped inner product `(x, y) ↦ ⟪y, x⟫_𝕜` (which is
`𝕜`-linear in `x` and conjugate-linear in `y`) is a Lumer--Giles semi-inner product. -/
theorem isSemiInnerProduct_inner :
    IsSemiInnerProduct 𝕜 (fun x y : E ↦ ⟪y, x⟫_𝕜) := by
  refine ⟨fun x₁ x₂ y ↦ inner_add_right y x₁ x₂, fun c x y ↦ inner_smul_right y x c,
    fun c x y ↦ ?_, fun x ↦ inner_self_eq_norm_sq_to_K x, fun x y ↦ ?_⟩
  · dsimp only
    rw [inner_smul_left, RCLike.star_def]
  · simpa [mul_comm] using norm_inner_le_norm y x

/-- In a smooth inner product space over `𝕜`, `smoothSemiInnerProduct 𝕜 x y = ⟪y, x⟫_𝕜`. -/
theorem smoothSemiInnerProduct_eq_inner [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [IsSmoothNorm E]
    (x y : E) : smoothSemiInnerProduct 𝕜 x y = ⟪y, x⟫_𝕜 := by
  rw [smoothSemiInnerProduct_apply]
  exact (isSemiInnerProduct_inner.eq_dualityMap x y).symm

/-- In any inner product space over `𝕜`, `gilesSemiInnerProduct 𝕜 E x y = ⟪y, x⟫_𝕜`. -/
theorem gilesSemiInnerProduct_eq_inner (x y : E) :
    gilesSemiInnerProduct 𝕜 E x y = ⟪y, x⟫_𝕜 := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  let : IsSmoothNorm E := isSmoothNorm_of_innerProductSpace 𝕜
  calc
    gilesSemiInnerProduct 𝕜 E x y = dualityMap 𝕜 y x := gilesSemiInnerProduct_eq_dualityMap x y
    _ = ⟪y, x⟫_𝕜 := (isSemiInnerProduct_inner.eq_dualityMap x y).symm

end InnerProduct

end SmoothAndInner

/-! ### Linear angular coercivity and uniform-convexity projection separation -/

section AngularCoercivityAndUniformConvexity

namespace IsSemiInnerProduct

section AngularCoercivity

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Vector-level angular coercivity**: if the normalized real-part pairing satisfies
`-1 + δ ≤ RCLike.re (s u v) / (‖u‖ * ‖v‖)` whenever `‖u‖ ≠ 0` and `‖v‖ ≠ 0`, then
`min (δ / 2) 1 * ‖u‖ ≤ ‖u + (t : 𝕜) • v‖` for all `t ≥ 0`. -/
theorem norm_add_ofReal_smul_ge_of_re_ge {s : E → E → 𝕜} (hs : IsSemiInnerProduct 𝕜 s)
    {u v : E} {δ : ℝ}
    (hre : ‖u‖ ≠ 0 → ‖v‖ ≠ 0 → -1 + δ ≤ RCLike.re (s u v) / (‖u‖ * ‖v‖))
    {t : ℝ} (ht : 0 ≤ t) :
    min (δ / 2) 1 * ‖u‖ ≤ ‖u + (t : 𝕜) • v‖ := by
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · rw [← hu0, mul_zero]
    exact norm_nonneg _
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using mul_le_of_le_one_left hu_pos.le (min_le_right (δ / 2) 1)
    · rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
      · have htv : ‖(t : 𝕜) • v‖ = 0 := by rw [norm_smul, ← hv0, mul_zero]
        have htri := norm_sub_le (u + (t : 𝕜) • v) ((t : 𝕜) • v)
        rw [add_sub_cancel_right, htv, add_zero] at htri
        exact (mul_le_of_le_one_left hu_pos.le (min_le_right (δ / 2) 1)).trans htri
      · have htri : ‖u‖ - t * ‖v‖ ≤ ‖u + (t : 𝕜) • v‖ := by
          have hsub := norm_sub_le (u + (t : 𝕜) • v) ((t : 𝕜) • v)
          rw [add_sub_cancel_right, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht] at hsub
          linarith
        have hre_mul : (-1 + δ) * (‖u‖ * ‖v‖) ≤ RCLike.re (s u v) :=
          (le_div_iff₀ (mul_pos hu_pos hv_pos)).mp (hre hu_pos.ne' hv_pos.ne')
        have hs_eq : RCLike.re (s (u + (t : 𝕜) • v) v) = RCLike.re (s u v) + t * ‖v‖ ^ 2 := by
          rw [hs.add_left, hs.smul_left, hs.apply_self, map_add, RCLike.re_ofReal_mul,
            ← RCLike.ofReal_pow, RCLike.ofReal_re]
        have hs_le : RCLike.re (s (u + (t : 𝕜) • v) v) ≤ ‖u + (t : 𝕜) • v‖ * ‖v‖ :=
          hs.re_le_norm_mul_norm _ _
        have hmul : ((-1 + δ) * ‖u‖ + t * ‖v‖) * ‖v‖ ≤ ‖u + (t : 𝕜) • v‖ * ‖v‖ := by
          calc
            ((-1 + δ) * ‖u‖ + t * ‖v‖) * ‖v‖ = (-1 + δ) * (‖u‖ * ‖v‖) + t * ‖v‖ ^ 2 := by ring
            _ ≤ RCLike.re (s u v) + t * ‖v‖ ^ 2 := by linarith
            _ = RCLike.re (s (u + (t : 𝕜) • v) v) := hs_eq.symm
            _ ≤ ‖u + (t : 𝕜) • v‖ * ‖v‖ := hs_le
        have h2 : (-1 + δ) * ‖u‖ + t * ‖v‖ ≤ ‖u + (t : 𝕜) • v‖ :=
          le_of_mul_le_mul_right hmul hv_pos
        have hhalf : (δ / 2) * ‖u‖ ≤ ‖u + (t : 𝕜) • v‖ := by linarith
        exact (mul_le_mul_of_nonneg_right (min_le_left (δ / 2) 1) hu_pos.le).trans hhalf

/-- **Operator-level angular coercivity**: if
`-1 + δ ≤ RCLike.re (s (A x) (T x)) / (‖A x‖ * ‖T x‖)` whenever `A x ≠ 0` and `T x ≠ 0`, then
`min (δ / 2) 1 * ‖A x‖ ≤ ‖(A + (t : 𝕜) • T) x‖` for all `x` and all `t ≥ 0`. -/
theorem norm_add_smul_ge_of_re_ge {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {s : E' → E' → 𝕜}
    (hs : IsSemiInnerProduct 𝕜 s) {A T : F →L[𝕜] E'} {δ : ℝ}
    (hre : ∀ x : F, A x ≠ 0 → T x ≠ 0 →
      -1 + δ ≤ RCLike.re (s (A x) (T x)) / (‖A x‖ * ‖T x‖))
    (x : F) {t : ℝ} (ht : 0 ≤ t) :
    min (δ / 2) 1 * ‖A x‖ ≤ ‖(A + (t : 𝕜) • T) x‖ := by
  simpa using hs.norm_add_ofReal_smul_ge_of_re_ge
    (fun hAx hTx ↦ hre x (norm_ne_zero_iff.mp hAx) (norm_ne_zero_iff.mp hTx)) ht

/-- Real-scalar variant of `norm_add_smul_ge_of_re_ge` for `‖A x + t • T x‖`. -/
theorem norm_add_real_smul_ge_of_re_ge {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedSpace ℝ E']
    [IsScalarTower ℝ 𝕜 E'] {s : E' → E' → 𝕜} (hs : IsSemiInnerProduct 𝕜 s) {A T : F →L[𝕜] E'}
    {δ : ℝ}
    (hre : ∀ x : F, A x ≠ 0 → T x ≠ 0 →
      -1 + δ ≤ RCLike.re (s (A x) (T x)) / (‖A x‖ * ‖T x‖))
    (x : F) {t : ℝ} (ht : 0 ≤ t) :
    min (δ / 2) 1 * ‖A x‖ ≤ ‖A x + t • T x‖ := by
  rw [← algebraMap_smul 𝕜 t (T x), RCLike.algebraMap_eq_ofReal]
  exact hs.norm_add_ofReal_smul_ge_of_re_ge
    (fun hAx hTx ↦ hre x (norm_ne_zero_iff.mp hAx) (norm_ne_zero_iff.mp hTx)) ht

end AngularCoercivity

section UniformConvexity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformConvexSpace E]

/-- **Uniform-convexity projection-unit angular separation**: in a uniformly convex normed space
over `𝕜`, for any continuous idempotent `P : E →L[𝕜] E` and invertible continuous linear operator
`S : E →L[𝕜] E` (`IsUnit S`), there exists `δ > 0` such that for every semi-inner product `s` and
every `x : E` with `P x ≠ 0`,
`-1 + δ ≤ RCLike.re (s (S (P x)) (S x)) / (‖S (P x)‖ * ‖S x‖)`. -/
theorem exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem_comp_isUnit
    {s : E → E → 𝕜} (hs : IsSemiInnerProduct 𝕜 s)
    {S : E →L[𝕜] E} (hS : IsUnit S) {P : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x : E, P x ≠ 0 → -1 + δ ≤ RCLike.re (s (S (P x)) (S x)) / (‖S (P x)‖ * ‖S x‖) := by
  by_cases hP0 : P = 0
  · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (hx (by simp [hP0]))⟩
  · let u : (E →L[𝕜] E)ˣ := hS.unit
    have hu : (u : E →L[𝕜] E) = S := hS.unit_spec
    let S_inv : E →L[𝕜] E := (↑u⁻¹ : E →L[𝕜] E)
    have hS_left : S_inv * S = 1 := by
      rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hS_right : S * S_inv = 1 := by
      rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hS_inv_apply (z : E) : S_inv (S z) = z := by
      change (S_inv * S) z = z
      rw [hS_left, one_apply_eq_self]
    have hS_apply_inv (z : E) : S (S_inv z) = z := by
      change (S * S_inv) z = z
      rw [hS_right, one_apply_eq_self]
    let P' : E →L[𝕜] E := S * P * S_inv
    have hP'_apply (z : E) : P' z = S (P (S_inv z)) := rfl
    have hP'_idem (z : E) : P' (P' z) = P' z := by
      calc
        P' (P' z) = S (P (S_inv (S (P (S_inv z))))) := rfl
        _ = S (P (P (S_inv z))) := by rw [hS_inv_apply]
        _ = S ((P * P) (S_inv z)) := rfl
        _ = S (P (S_inv z)) := by rw [hP.eq]
    have hP'_ne : P' ≠ 0 := by
      intro h0
      apply hP0
      ext x
      have hx0 : P' (S x) = 0 := by rw [h0, zero_apply]
      rw [hP'_apply, hS_inv_apply] at hx0
      have hx1 := congrArg S_inv hx0
      rwa [hS_inv_apply, map_zero] at hx1
    have hP'_norm_pos : 0 < ‖P'‖ := norm_pos_iff.mpr hP'_ne
    obtain ⟨δ, hδ, huc⟩ := exists_forall_sphere_dist_add_le_two_sub E (inv_pos.mpr hP'_norm_pos)
    refine ⟨δ, hδ, fun x hPx ↦ ?_⟩
    have hSPx_ne : S (P x) ≠ 0 := fun h0 ↦
      hPx (by simpa [hS_inv_apply] using congrArg S_inv h0)
    have hSx_ne : S x ≠ 0 := fun h0 ↦ by
      have hx0 : x = 0 := by simpa [hS_inv_apply] using congrArg S_inv h0
      exact hPx (by simp [hx0])
    have hSPx_pos : 0 < ‖S (P x)‖ := norm_pos_iff.mpr hSPx_ne
    have hSx_pos : 0 < ‖S x‖ := norm_pos_iff.mpr hSx_ne
    let v : E := ‖S (P x)‖⁻¹ • S (P x)
    let w : E := ‖S x‖⁻¹ • S x
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSPx_pos.le),
        inv_mul_cancel₀ hSPx_pos.ne']
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSx_pos.le),
        inv_mul_cancel₀ hSx_pos.ne']
    have hP'_smul (r : ℝ) (z : E) : P' (r • z) = r • P' z := by
      rw [← algebraMap_smul 𝕜 r z, map_smul, algebraMap_smul]
    have hP'v : P' v = v := by
      dsimp [v]
      rw [hP'_smul, hP'_apply, hS_inv_apply, show P (P x) = (P * P) x from rfl, hP.eq]
    have hP'w : P' w = (‖S (P x)‖ / ‖S x‖) • v := by
      dsimp [w, v]
      rw [hP'_smul, hP'_apply, hS_inv_apply, smul_smul]
      congr 1
      field_simp [hSPx_pos.ne']
    have hsep : ‖P'‖⁻¹ ≤ ‖w - (-v)‖ := by
      have hge1 : 1 ≤ ‖S (P x)‖ / ‖S x‖ + 1 :=
        le_add_of_nonneg_left (div_nonneg hSPx_pos.le hSx_pos.le)
      have hP'wv : P' (w - (-v)) = (‖S (P x)‖ / ‖S x‖ + 1) • v := by
        rw [sub_neg_eq_add, map_add, hP'w, hP'v, add_smul, one_smul]
      have hnorm_wv : 1 ≤ ‖w - (-v)‖ * ‖P'‖ := by
        calc
          1 ≤ ‖S (P x)‖ / ‖S x‖ + 1 := hge1
          _ = ‖(‖S (P x)‖ / ‖S x‖ + 1) • v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
          _ = ‖P' (w - (-v))‖ := by rw [hP'wv]
          _ ≤ ‖P'‖ * ‖w - (-v)‖ := P'.le_opNorm _
          _ = ‖w - (-v)‖ * ‖P'‖ := mul_comm _ _
      exact (inv_le_iff_one_le_mul₀ hP'_norm_pos).mpr hnorm_wv
    have hsub_le : ‖w - v‖ ≤ 2 - δ := by
      simpa [sub_eq_add_neg] using huc hw_norm (by simpa using hv_norm) hsep
    have hre_vw : -1 + δ ≤ RCLike.re (s v w) := by
      have hcalc : 1 - RCLike.re (s v w) ≤ 2 - δ := by
        have h1 : 1 - RCLike.re (s v w) = RCLike.re (s (w - v) w) := by
          rw [hs.sub_left, map_sub, hs.re_apply_self, hw_norm, one_pow]
        rw [h1]
        calc
          RCLike.re (s (w - v) w) ≤ ‖w - v‖ * ‖w‖ := hs.re_le_norm_mul_norm (w - v) w
          _ = ‖w - v‖ := by rw [hw_norm, mul_one]
          _ ≤ 2 - δ := hsub_le
      linarith
    have hsvw : RCLike.re (s v w) = RCLike.re (s (S (P x)) (S x)) / (‖S (P x)‖ * ‖S x‖) := by
      dsimp [v, w]
      rw [hs.smul_real_left, hs.smul_real_right, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
      field_simp [hSPx_pos.ne', hSx_pos.ne']
    rwa [← hsvw]

/-- **Uniform-convexity projection angular separation**: in a uniformly convex normed space over
`𝕜`, for any continuous idempotent `P : E →L[𝕜] E`, there exists `δ > 0` such that for every
semi-inner product `s` and every `x : E` with `P x ≠ 0`,
`-1 + δ ≤ RCLike.re (s (P x) x) / (‖P x‖ * ‖x‖)`. -/
theorem exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem
    {s : E → E → 𝕜} (hs : IsSemiInnerProduct 𝕜 s)
    {P : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x : E, P x ≠ 0 → -1 + δ ≤ RCLike.re (s (P x) x) / (‖P x‖ * ‖x‖) := by
  simpa using hs.exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem_comp_isUnit
    (S := 1) isUnit_one hP

end UniformConvexity

end IsSemiInnerProduct

section UniformConvexCoercivity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformConvexSpace E]

/-- **Uniform-convexity projection-unit coercivity**: for any continuous idempotent
`P : E →L[𝕜] E` and unit `S : E →L[𝕜] E`, there exists `c > 0` such that
`c * ‖S (P x)‖ ≤ ‖(S * P + (t : 𝕜) • S) x‖` for all `x : E` and `t ≥ 0`. -/
theorem exists_pos_mul_norm_le_norm_add_smul_of_isIdempotentElem_comp_isUnit
    {S : E →L[𝕜] E} (hS : IsUnit S) {P : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (x : E) {t : ℝ}, 0 ≤ t → c * ‖S (P x)‖ ≤ ‖(S * P + (t : 𝕜) • S) x‖ := by
  have hs := isSemiInnerProduct_gilesSemiInnerProduct (𝕜 := 𝕜) (E := E)
  obtain ⟨δ, hδ, hsep⟩ :=
    hs.exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem_comp_isUnit hS hP
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one, fun x t ht ↦ ?_⟩
  have hre : ∀ y : E, (S * P) y ≠ 0 → S y ≠ 0 →
      -1 + δ ≤ RCLike.re (gilesSemiInnerProduct 𝕜 E ((S * P) y) (S y)) /
        (‖(S * P) y‖ * ‖S y‖) := by
    intro y hSPy _
    have hPy : P y ≠ 0 := fun h0 ↦ hSPy (by change S (P y) = 0; simp [h0])
    exact hsep y hPy
  exact hs.norm_add_smul_ge_of_re_ge hre x ht

/-- **Uniform-convexity projection coercivity**: for any continuous idempotent `P : E →L[𝕜] E`,
there exists `c > 0` such that `c * ‖P x‖ ≤ ‖(P + (t : 𝕜) • 1) x‖` for all `x : E` and
`t ≥ 0`. -/
theorem exists_pos_mul_norm_le_norm_add_smul_of_isIdempotentElem
    {P : E →L[𝕜] E} (hP : IsIdempotentElem P) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (x : E) {t : ℝ}, 0 ≤ t → c * ‖P x‖ ≤ ‖(P + (t : 𝕜) • 1) x‖ := by
  simpa using exists_pos_mul_norm_le_norm_add_smul_of_isIdempotentElem_comp_isUnit
    (S := 1) isUnit_one hP

end UniformConvexCoercivity

end AngularCoercivityAndUniformConvexity

/-! ### Positive and sharpness witnesses -/

section Witnesses

private lemma pi_fin_two_complex_norm_eq {v : Fin 2 → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : ‖v 0‖ ≤ r) (h1 : ‖v 1‖ ≤ r) (heq : ‖v 0‖ = r ∨ ‖v 1‖ = r) : ‖v‖ = r :=
  le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ by fin_cases i <;> simpa)
    (heq.elim (fun h ↦ h ▸ by simpa using norm_le_pi_norm v 0)
      (fun h ↦ h ▸ by simpa using norm_le_pi_norm v 1))

/-- Positive witness: on `EuclideanSpace ℂ (Fin 2)`, `gilesSemiInnerProduct` coincides with the
standard complex inner product `(x, y) ↦ ⟪y, x⟫_ℂ`. -/
theorem gilesSemiInnerProduct_euclideanSpace_complex_fin_two
    (x y : EuclideanSpace ℂ (Fin 2)) :
    gilesSemiInnerProduct ℂ (EuclideanSpace ℂ (Fin 2)) x y = ⟪y, x⟫_ℂ :=
  gilesSemiInnerProduct_eq_inner x y

/-- Positive witness: `smoothSemiInnerProduct ℂ` on `EuclideanSpace ℂ (Fin 2)` satisfies
`IsSemiInnerProduct ℂ`. -/
theorem isSemiInnerProduct_euclideanSpace_complex_fin_two :
    IsSemiInnerProduct ℂ (smoothSemiInnerProduct ℂ (E := EuclideanSpace ℂ (Fin 2))) :=
  isSemiInnerProduct_smoothSemiInnerProduct

/-- Positive uniform-convexity witness: on `EuclideanSpace ℂ (Fin 2)`, the oblique continuous
idempotent `P(z₀, z₁) = (z₀ - 3 z₁, 0)` (with `‖P‖ ≥ 3 > 1`) satisfies uniform angular
separation `-1 + δ ≤ RCLike.re ⟪x, P x⟫_ℂ / (‖P x‖ * ‖x‖)` for some `δ > 0`. -/
theorem exists_pos_neg_one_add_le_div_norm_oblique_euclideanSpace_complex_fin_two :
    ∃ P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsIdempotentElem P ∧ 1 < ‖P‖ ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ x : EuclideanSpace ℂ (Fin 2), P x ≠ 0 →
          -1 + δ ≤ RCLike.re ⟪x, P x⟫_ℂ / (‖P x‖ * ‖x‖) := by
  let e := EuclideanSpace.equiv (Fin 2) ℂ
  let P₀ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then ContinuousLinearMap.proj 0 - (3 : ℂ) • ContinuousLinearMap.proj 1 else 0
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (e.symm.toContinuousLinearMap.comp P₀).comp e.toContinuousLinearMap
  have hP_idem : IsIdempotentElem P := by
    ext v i
    have hPi : ∀ w : EuclideanSpace ℂ (Fin 2),
        P w 0 = w 0 - 3 * w 1 ∧ P w 1 = 0 := fun w ↦ by
      simp [P, P₀, e]
    fin_cases i
    · have h1 := (hPi (P v)).1
      have h0 := hPi v
      simpa using h1.trans (by rw [h0.1, h0.2, mul_zero, sub_zero])
    · exact (hPi (P v)).2.trans (hPi v).2.symm
  have hP_norm : 1 < ‖P‖ := by
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₁_norm : ‖e₁‖ = 1 := by
      simp [e₁, PiLp.norm_single]
    have hPe₁ : P e₁ = EuclideanSpace.single 0 (-3 : ℂ) := by
      ext i
      fin_cases i <;> simp [P, P₀, e, e₁]
    have hnorm_Pe₁ : ‖P e₁‖ = 3 := by
      rw [hPe₁, PiLp.norm_single]
      norm_num
    have hle := P.le_opNorm e₁
    rw [he₁_norm, hnorm_Pe₁, mul_one] at hle
    linarith
  obtain ⟨δ, hδ, hsep⟩ :=
    IsSemiInnerProduct.exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem
      (isSemiInnerProduct_inner (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2))) hP_idem
  exact ⟨P, hP_idem, hP_norm, δ, hδ, hsep⟩

/-- Non-smoothness witness on `(Fin 2 → ℂ, ‖·‖_∞)`: both coordinate projections lie in
`TauCeti.dualitySet ℂ (fun _ ↦ 1)`, so `Fin 2 → ℂ` is not smooth. -/
theorem not_isSmoothNorm_pi_fin_two_complex : ¬ IsSmoothNorm (Fin 2 → ℂ) := by
  rw [isSmoothNorm_iff_forall_dualitySet_subsingleton ℂ]
  intro hsub
  let x : Fin 2 → ℂ := fun _ ↦ 1
  have hx_norm : ‖x‖ = 1 :=
    pi_fin_two_complex_norm_eq zero_le_one (by simp [x]) (by simp [x]) (Or.inl (by simp [x]))
  let p₀ : StrongDual ℂ (Fin 2 → ℂ) := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 0
  let p₁ : StrongDual ℂ (Fin 2 → ℂ) := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 1
  have hp₀ : p₀ ∈ TauCeti.dualitySet ℂ x := by
    refine TauCeti.mem_dualitySet_iff_norm_le.mpr ⟨by simp [p₀, x, hx_norm], ?_⟩
    refine p₀.opNorm_le_bound (by rw [hx_norm]; exact zero_le_one) fun v ↦ ?_
    simpa [p₀, hx_norm] using norm_le_pi_norm v 0
  have hp₁ : p₁ ∈ TauCeti.dualitySet ℂ x := by
    refine TauCeti.mem_dualitySet_iff_norm_le.mpr ⟨by simp [p₁, x, hx_norm], ?_⟩
    refine p₁.opNorm_le_bound (by rw [hx_norm]; exact zero_le_one) fun v ↦ ?_
    simpa [p₁, hx_norm] using norm_le_pi_norm v 1
  have heq := DFunLike.congr_fun (hsub x hp₀ hp₁) (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  simp [p₀, p₁] at heq

private noncomputable def piFinTwoPickFirst (x y : Fin 2 → ℂ) : ℂ :=
  if ‖y 1‖ ≤ ‖y 0‖ then x 0 * star (y 0) else x 1 * star (y 1)

private noncomputable def piFinTwoPickSecond (x y : Fin 2 → ℂ) : ℂ :=
  if ‖y 0‖ ≤ ‖y 1‖ then x 1 * star (y 1) else x 0 * star (y 0)

private lemma isSemiInnerProduct_piFinTwoPick (b : Bool) :
    IsSemiInnerProduct ℂ (if b then piFinTwoPickFirst else piFinTwoPickSecond) := by
  refine isSemiInnerProduct_iff.mpr ⟨fun x₁ x₂ y ↦ ?_, fun c x y ↦ ?_, fun c x y ↦ ?_,
    fun x ↦ ?_, fun x y ↦ ?_⟩
  · cases b <;> simp only [piFinTwoPickFirst, piFinTwoPickSecond, ↓reduceIte,
      Bool.false_eq_true] <;> split_ifs <;> simp [add_mul]
  · cases b <;> simp only [piFinTwoPickFirst, piFinTwoPickSecond, ↓reduceIte,
      Bool.false_eq_true] <;> split_ifs <;> simp [mul_assoc]
  · rcases eq_or_ne c 0 with rfl | hc
    · cases b <;> simp [piFinTwoPickFirst, piFinTwoPickSecond]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      cases b <;> simp only [piFinTwoPickFirst, piFinTwoPickSecond, ↓reduceIte,
        Bool.false_eq_true, Pi.smul_apply, smul_eq_mul, norm_mul,
        mul_le_mul_iff_right₀ hc_pos] <;> split_ifs <;> simp [star_mul, mul_left_comm, mul_comm]
  · have hmul_star (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, RCLike.mul_conj]
      rfl
    cases b <;> simp only [piFinTwoPickFirst, piFinTwoPickSecond, ↓reduceIte,
      Bool.false_eq_true] <;> split_ifs with hle
    · have hx : ‖x‖ = ‖x 1‖ :=
        pi_fin_two_complex_norm_eq (norm_nonneg _) hle le_rfl (Or.inr rfl)
      rw [hmul_star, hx]
      rfl
    · have hx : ‖x‖ = ‖x 0‖ :=
        pi_fin_two_complex_norm_eq (norm_nonneg _) le_rfl (le_of_not_ge hle) (Or.inl rfl)
      rw [hmul_star, hx]
      rfl
    · have hx : ‖x‖ = ‖x 0‖ :=
        pi_fin_two_complex_norm_eq (norm_nonneg _) le_rfl hle (Or.inl rfl)
      rw [hmul_star, hx]
      rfl
    · have hx : ‖x‖ = ‖x 1‖ :=
        pi_fin_two_complex_norm_eq (norm_nonneg _) (le_of_not_ge hle) le_rfl (Or.inr rfl)
      rw [hmul_star, hx]
      rfl
  · have hbound (i : Fin 2) : ‖x i * star (y i)‖ ≤ ‖x‖ * ‖y‖ := by
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
    cases b <;> simp only [piFinTwoPickFirst, piFinTwoPickSecond, ↓reduceIte,
      Bool.false_eq_true] <;> split_ifs
    · exact hbound 1
    · exact hbound 0
    · exact hbound 0
    · exact hbound 1

/-- Non-uniqueness witness on `(Fin 2 → ℂ, ‖·‖_∞)`: there exist two distinct Lumer--Giles
semi-inner products over `ℂ` on `Fin 2 → ℂ`. -/
theorem exists_two_isSemiInnerProduct_pi_fin_two_complex :
    ∃ s₀ s₁ : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ,
      IsSemiInnerProduct ℂ s₀ ∧ IsSemiInnerProduct ℂ s₁ ∧ s₀ ≠ s₁ := by
  refine ⟨piFinTwoPickFirst, piFinTwoPickSecond,
    isSemiInnerProduct_piFinTwoPick true, isSemiInnerProduct_piFinTwoPick false, fun h ↦ ?_⟩
  let x : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let y : Fin 2 → ℂ := fun _ ↦ 1
  have heq := congrArg (fun f : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ ↦ f x y) h
  simp [piFinTwoPickFirst, piFinTwoPickSecond, x, y] at heq

/-- Sharpness witness for uniform-convexity angular separation: on the non-uniformly-convex space
`(Fin 2 → ℂ, ‖·‖_∞)`, the oblique idempotent `P(z₀, z₁) = (z₀ - 3 z₁, 0)` violates uniform
angular separation for every Lumer--Giles semi-inner product `s` (attaining normalized real-part
ratio `-1` at `x = (-1, -1/2)`). -/
theorem exists_isIdempotentElem_not_angular_separation_pi_fin_two_complex :
    ∃ P : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ), IsIdempotentElem P ∧
      ∀ s : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ, IsSemiInnerProduct ℂ s →
        ¬ (∃ δ : ℝ, 0 < δ ∧
          ∀ x : Fin 2 → ℂ, P x ≠ 0 → -1 + δ ≤ RCLike.re (s (P x) x) / (‖P x‖ * ‖x‖)) := by
  let P : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then ContinuousLinearMap.proj 0 - (3 : ℂ) • ContinuousLinearMap.proj 1 else 0
  have hP_idem : IsIdempotentElem P := by
    ext v i
    fin_cases i <;> simp [P]
  refine ⟨P, hP_idem, fun s hs ⟨δ, hδ, hsep⟩ ↦ ?_⟩
  let x : Fin 2 → ℂ := fun i ↦ if i = 0 then -1 else -(1 / 2 : ℂ)
  have hx_norm : ‖x‖ = 1 := by
    refine pi_fin_two_complex_norm_eq zero_le_one (by norm_num [x]) (by norm_num [x])
      (Or.inl (by norm_num [x]))
  have hPx_eq : P x = fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℂ) else 0 := by
    ext i
    fin_cases i
    · simp [P, x]; norm_num
    · simp [P, x]
  have hPx_ne : P x ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0
    rw [hPx_eq] at h00
    norm_num at h00
  have hPx_norm : ‖P x‖ = 1 / 2 := by
    rw [hPx_eq]
    exact pi_fin_two_complex_norm_eq (by positivity) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  let f : StrongDual ℂ (Fin 2 → ℂ) := hs.toStrongDual x
  have hf_mem := hs.mem_dualitySet x
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf_mem
  rw [hx_norm] at hfx hfn
  let e₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 1
  let a : ℂ := f e₀
  let b : ℂ := f e₁
  let α : ℂ := if a = 0 then 1 else star a / (‖a‖ : ℂ)
  let β : ℂ := if b = 0 then 1 else star b / (‖b‖ : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    by_cases ha : a = 0
    · simp [α, ha]
    · have hα : α = star a / (‖a‖ : ℂ) := by simp [α, ha]
      rw [hα, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a), norm_star,
        div_self (norm_ne_zero_iff.mpr ha)]
  have hβ_norm : ‖β‖ = 1 := by
    by_cases hb : b = 0
    · simp [β, hb]
    · have hβ : β = star b / (‖b‖ : ℂ) := by simp [β, hb]
      rw [hβ, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg b), norm_star,
        div_self (norm_ne_zero_iff.mpr hb)]
  let w : Fin 2 → ℂ := α • e₀ + β • e₁
  have hw_norm : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    fin_cases i <;> simp [w, e₀, e₁, hα_norm, hβ_norm]
  have hαa : α * a = (‖a‖ : ℂ) := by
    by_cases ha : a = 0
    · simp [α, ha]
    · have hα : α = star a / (‖a‖ : ℂ) := by simp [α, ha]
      rw [hα, div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul]
      have ha0 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
      field_simp [ha0]
      rfl
  have hβb : β * b = (‖b‖ : ℂ) := by
    by_cases hb : b = 0
    · simp [β, hb]
    · have hβ : β = star b / (‖b‖ : ℂ) := by simp [β, hb]
      rw [hβ, div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul]
      have hb0 : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
      field_simp [hb0]
      rfl
  have hsum_le : ‖a‖ + ‖b‖ ≤ 1 := by
    have hfw : f w = ((‖a‖ + ‖b‖ : ℝ) : ℂ) := by
      simp only [w, map_add, map_smul, smul_eq_mul]
      rw [hαa, hβb, ← Complex.ofReal_add]
    have hle := f.le_opNorm w
    rw [hfw, hfn, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    exact hle.trans hw_norm
  have hx_dec : x = (-1 : ℂ) • e₀ + (-(1 / 2 : ℂ)) • e₁ := by
    ext i
    fin_cases i <;> simp [x, e₀, e₁]
  have hfx_re : 1 = -RCLike.re a - (1 / 2 : ℝ) * RCLike.re b := by
    have h1 : f x = -a - (1 / 2 : ℂ) * b := by
      nth_rw 1 [hx_dec]
      simp [a, b, sub_eq_add_neg]
    have h2 := congrArg RCLike.re (hfx.symm.trans h1)
    simp only [one_pow, map_one, map_sub, map_neg, RCLike.one_re] at h2
    have hhalf : RCLike.re ((1 / 2 : ℂ) * b) = (1 / 2 : ℝ) * RCLike.re b := by
      simp
    linarith
  have ha_abs : -RCLike.re a ≤ ‖a‖ := by
    linarith [(abs_le.mp (RCLike.abs_re_le_norm a)).1]
  have hb_abs : -(1 / 2 : ℝ) * RCLike.re b ≤ (1 / 2 : ℝ) * ‖b‖ := by
    have := RCLike.abs_re_le_norm b
    linarith [(abs_le.mp this).1]
  have hb_zero : ‖b‖ = 0 := by linarith [norm_nonneg b]
  have hre_a : RCLike.re a = -1 := by linarith [norm_nonneg b]
  have hPx_dec : P x = (1 / 2 : ℂ) • e₀ := by
    rw [hPx_eq]
    ext i
    fin_cases i <;> simp [e₀]
  have hs_val : RCLike.re (s (P x) x) = -(1 / 2 : ℝ) := by
    have hfe : s (P x) x = f (P x) := rfl
    rw [hfe, hPx_dec, map_smul, smul_eq_mul, show f e₀ = a from rfl]
    have hmul : RCLike.re ((1 / 2 : ℂ) * a) = (1 / 2 : ℝ) * RCLike.re a := by
      simp
    rw [hmul, hre_a]
    ring
  have hbound := hsep x hPx_ne
  rw [hs_val, hPx_norm, hx_norm] at hbound
  linarith

/-- Non-uniform-convexity corollary on `(Fin 2 → ℂ, ‖·‖_∞)`, obtained directly from the
projection angular separation failure witness and `gilesSemiInnerProduct`. -/
theorem not_uniformConvexSpace_pi_fin_two_complex : ¬ UniformConvexSpace (Fin 2 → ℂ) := by
  intro _
  obtain ⟨P, hP_idem, hfail⟩ := exists_isIdempotentElem_not_angular_separation_pi_fin_two_complex
  exact hfail (gilesSemiInnerProduct ℂ (Fin 2 → ℂ)) isSemiInnerProduct_gilesSemiInnerProduct
    (isSemiInnerProduct_gilesSemiInnerProduct.exists_pos_neg_one_add_le_div_norm_of_isIdempotentElem
      hP_idem)

end Witnesses

end NormedSpace
