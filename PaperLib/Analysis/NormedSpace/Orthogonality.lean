module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Normed.Module.DualitySet

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Birkhoff--James, Roberts, and Isosceles Orthogonality

This module develops synthetic orthogonality relations in general seminormed and normed vector
spaces where no inner product need be present, together with their duality-set, hyperplane, and
inner-product characterizations.

Given vectors `x` and `y` in a seminormed space `E` over `𝕜`,
`NormedSpace.IsBirkhoffOrthogonal 𝕜 x y` asserts `‖x‖ ≤ ‖x + c • y‖` for all `c : 𝕜`,
`NormedSpace.IsRobertsOrthogonal 𝕜 x y` asserts `‖x + c • y‖ = ‖x - c • y‖` for all `c : 𝕜`, and
`NormedSpace.IsIsoscelesOrthogonal x y` asserts `‖x + y‖ = ‖x - y‖`. Over `RCLike 𝕜`, James's
theorem characterizes Birkhoff--James orthogonality by the existence of a normalized Hahn--Banach
duality functional `f ∈ TauCeti.dualitySet 𝕜 x` annihilating `y`, yielding right and (over `ℝ`)
left directional projections as well as the hyperplane norm-attainment criterion
`‖f x‖ = ‖f‖ * ‖x‖ ↔ ∀ y ∈ ker f, IsBirkhoffOrthogonal 𝕜 x y`. In inner product spaces these
notions collapse to `⟪x, y⟫_𝕜 = 0`, whereas on `Fin 2 → ℝ` equipped with the supremum norm
Birkhoff--James orthogonality is explicitly asymmetric.

## Main declarations

* `NormedSpace.IsBirkhoffOrthogonal`, `NormedSpace.IsRobertsOrthogonal`,
  `NormedSpace.IsIsoscelesOrthogonal`: Birkhoff--James, Roberts, and isosceles orthogonality.
* `LinearIsometry.isBirkhoffOrthogonal_iff`, `LinearIsometryEquiv.isBirkhoffOrthogonal_iff`,
  `NormedSpace.IsRobertsOrthogonal.isBirkhoffOrthogonal`,
  `NormedSpace.IsRobertsOrthogonal.isIsoscelesOrthogonal`: invariance and implication hierarchy.
* `NormedSpace.isBirkhoffOrthogonal_iff_exists_dualitySet`: James's duality-set characterization
  via `TauCeti.dualitySet`.
* `NormedSpace.exists_isBirkhoffOrthogonal_add_smul`,
  `NormedSpace.exists_add_smul_isBirkhoffOrthogonal`: existence of right and left Birkhoff--James
  directional projections.
* `NormedSpace.norm_apply_eq_norm_mul_norm_iff_forall_ker_isBirkhoffOrthogonal`: hyperplane
  norm-attainment criterion for continuous linear functionals.
* `NormedSpace.isBirkhoffOrthogonal_iff_inner_eq_zero`,
  `NormedSpace.isRobertsOrthogonal_iff_inner_eq_zero`,
  `NormedSpace.isIsoscelesOrthogonal_iff_inner_eq_zero`: inner-product characterizations.
* `NormedSpace.exists_isBirkhoffOrthogonal_and_not_symm`,
  `NormedSpace.exists_isRobertsOrthogonal_and_not_isIsoscelesOrthogonal`: explicit asymmetry and
  nontrivial positive/negative witnesses on `Fin 2 → ℝ`.
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace NormedSpace

/-! ### Definitions and elementary structural laws -/

section Semiring

variable (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- A vector `x` in a seminormed module `E` over `𝕜` is **Birkhoff--James orthogonal** to `y` if
`‖x‖ ≤ ‖x + c • y‖` for every scalar `c : 𝕜`. -/
def IsBirkhoffOrthogonal (x y : E) : Prop :=
  ∀ c : 𝕜, ‖x‖ ≤ ‖x + c • y‖

/-- A vector `x` in a seminormed module `E` over `𝕜` is **Roberts orthogonal** to `y` if
`‖x + c • y‖ = ‖x - c • y‖` for every scalar `c : 𝕜`. -/
def IsRobertsOrthogonal (x y : E) : Prop :=
  ∀ c : 𝕜, ‖x + c • y‖ = ‖x - c • y‖

variable {𝕜}

/-- Defining characterization of `IsBirkhoffOrthogonal`. -/
theorem isBirkhoffOrthogonal_def {x y : E} :
    IsBirkhoffOrthogonal 𝕜 x y ↔ ∀ c : 𝕜, ‖x‖ ≤ ‖x + c • y‖ :=
  Iff.rfl

/-- Defining characterization of `IsRobertsOrthogonal`. -/
theorem isRobertsOrthogonal_def {x y : E} :
    IsRobertsOrthogonal 𝕜 x y ↔ ∀ c : 𝕜, ‖x + c • y‖ = ‖x - c • y‖ :=
  Iff.rfl

/-- The zero vector is Birkhoff--James orthogonal to every vector. -/
@[simp, grind .]
theorem isBirkhoffOrthogonal_zero_left (y : E) : IsBirkhoffOrthogonal 𝕜 (0 : E) y :=
  fun c ↦ by simp

/-- Every vector is Birkhoff--James orthogonal to zero. -/
@[simp, grind .]
theorem isBirkhoffOrthogonal_zero_right (x : E) : IsBirkhoffOrthogonal 𝕜 x (0 : E) :=
  fun c ↦ by simp

/-- Any vector of seminorm zero is Birkhoff--James orthogonal to every vector. -/
theorem isBirkhoffOrthogonal_of_norm_eq_zero {x : E} (hx : ‖x‖ = 0) (y : E) :
    IsBirkhoffOrthogonal 𝕜 x y :=
  fun c ↦ by simp [hx]

/-- Birkhoff--James orthogonality is right-homogeneous under arbitrary scalars. -/
theorem IsBirkhoffOrthogonal.smul_right {x y : E} (h : IsBirkhoffOrthogonal 𝕜 x y) (b : 𝕜) :
    IsBirkhoffOrthogonal 𝕜 x (b • y) :=
  fun c ↦ by simpa only [smul_smul] using h (c * b)

/-- The zero vector is Roberts orthogonal to every vector. -/
@[simp, grind .]
theorem isRobertsOrthogonal_zero_left (y : E) : IsRobertsOrthogonal 𝕜 (0 : E) y :=
  fun c ↦ by simp

/-- Every vector is Roberts orthogonal to zero. -/
@[simp, grind .]
theorem isRobertsOrthogonal_zero_right (x : E) : IsRobertsOrthogonal 𝕜 x (0 : E) :=
  fun c ↦ by simp

end Semiring

section Isosceles

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Vectors `x` and `y` in a seminormed additive group `E` are **isosceles orthogonal** if
`‖x + y‖ = ‖x - y‖`. -/
def IsIsoscelesOrthogonal (x y : E) : Prop :=
  ‖x + y‖ = ‖x - y‖

/-- Defining characterization of `IsIsoscelesOrthogonal`. -/
theorem isIsoscelesOrthogonal_def {x y : E} :
    IsIsoscelesOrthogonal x y ↔ ‖x + y‖ = ‖x - y‖ :=
  Iff.rfl

/-- Isosceles orthogonality is symmetric. -/
theorem IsIsoscelesOrthogonal.symm {x y : E} (h : IsIsoscelesOrthogonal x y) :
    IsIsoscelesOrthogonal y x := by
  rw [isIsoscelesOrthogonal_def, add_comm, norm_sub_rev]
  exact h

/-- Symmetry equivalence for `IsIsoscelesOrthogonal`. -/
theorem isIsoscelesOrthogonal_comm {x y : E} :
    IsIsoscelesOrthogonal x y ↔ IsIsoscelesOrthogonal y x :=
  ⟨IsIsoscelesOrthogonal.symm, IsIsoscelesOrthogonal.symm⟩

/-- The zero vector is isosceles orthogonal to every vector. -/
@[simp, grind .]
theorem isIsoscelesOrthogonal_zero_left (y : E) : IsIsoscelesOrthogonal (0 : E) y := by
  simp [isIsoscelesOrthogonal_def]

/-- Every vector is isosceles orthogonal to zero. -/
@[simp, grind .]
theorem isIsoscelesOrthogonal_zero_right (x : E) : IsIsoscelesOrthogonal x (0 : E) := by
  simp [isIsoscelesOrthogonal_def]

/-- Roberts orthogonality over any scalar semiring implies isosceles orthogonality. -/
theorem IsRobertsOrthogonal.isIsoscelesOrthogonal {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 E]
    {x y : E} (h : IsRobertsOrthogonal 𝕜 x y) : IsIsoscelesOrthogonal x y := by
  simpa [isIsoscelesOrthogonal_def] using h 1

end Isosceles

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- A vector `x` is Birkhoff--James orthogonal to itself if and only if `‖x‖ = 0`. -/
@[simp, grind =]
theorem isBirkhoffOrthogonal_self_iff {x : E} :
    IsBirkhoffOrthogonal 𝕜 x x ↔ ‖x‖ = 0 := by
  refine ⟨fun h ↦ le_antisymm ?_ (norm_nonneg x), fun hx ↦ ?_⟩
  · simpa using h (-1)
  · exact isBirkhoffOrthogonal_of_norm_eq_zero hx x

/-- Negating the left vector preserves and reflects Birkhoff--James orthogonality. -/
@[simp]
theorem isBirkhoffOrthogonal_neg_left {x y : E} :
    IsBirkhoffOrthogonal 𝕜 (-x) y ↔ IsBirkhoffOrthogonal 𝕜 x y := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h (-c)
    have heq : -x + (-c) • y = -(x + c • y) := by rw [neg_smul, ← neg_add]
    rwa [norm_neg, heq, norm_neg] at hc
  · have hc := h (-c)
    have heq : -x + c • y = -(x + (-c) • y) := by simp [neg_smul, add_comm]
    rwa [norm_neg, heq, norm_neg]

/-- Negating the right vector preserves and reflects Birkhoff--James orthogonality. -/
@[simp]
theorem isBirkhoffOrthogonal_neg_right {x y : E} :
    IsBirkhoffOrthogonal 𝕜 x (-y) ↔ IsBirkhoffOrthogonal 𝕜 x y := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · simpa using h (-c)
  · simpa [smul_neg, ← neg_smul] using h (-c)

end Ring

section NormedSelf

variable {𝕜 E : Type*} [Ring 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]

/-- In a normed group, `x` is Birkhoff--James orthogonal to itself if and only if `x = 0`. -/
theorem isBirkhoffOrthogonal_self_iff_eq_zero {x : E} :
    IsBirkhoffOrthogonal 𝕜 x x ↔ x = 0 := by
  rw [isBirkhoffOrthogonal_self_iff, norm_eq_zero]

end NormedSelf

section DivisionSemiring

variable {𝕜 E : Type*} [DivisionSemiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Scaling the right vector by a nonzero scalar preserves and reflects Birkhoff--James
orthogonality. -/
@[simp]
theorem isBirkhoffOrthogonal_smul_right_iff {x y : E} {c : 𝕜} (hc : c ≠ 0) :
    IsBirkhoffOrthogonal 𝕜 x (c • y) ↔ IsBirkhoffOrthogonal 𝕜 x y :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul_right c⁻¹, fun h ↦ h.smul_right c⟩

end DivisionSemiring

section NormedDivisionRing

variable {𝕜 E : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [NormSMulClass 𝕜 E]

/-- Birkhoff--James orthogonality is left-homogeneous under scalar multiplication. -/
theorem IsBirkhoffOrthogonal.smul_left {x y : E} (h : IsBirkhoffOrthogonal 𝕜 x y) (a : 𝕜) :
    IsBirkhoffOrthogonal 𝕜 (a • x) y := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · intro c
    have heq : a • x + c • y = a • (x + (a⁻¹ * c) • y) := by
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha]
    rw [heq, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (h (a⁻¹ * c)) (norm_nonneg a)

/-- Birkhoff--James orthogonality is jointly homogeneous in both arguments. -/
theorem IsBirkhoffOrthogonal.smul {x y : E} (h : IsBirkhoffOrthogonal 𝕜 x y) (a b : 𝕜) :
    IsBirkhoffOrthogonal 𝕜 (a • x) (b • y) :=
  (h.smul_left a).smul_right b

/-- Scaling the left vector by a nonzero scalar preserves and reflects Birkhoff--James
orthogonality. -/
@[simp]
theorem isBirkhoffOrthogonal_smul_left_iff {x y : E} {c : 𝕜} (hc : c ≠ 0) :
    IsBirkhoffOrthogonal 𝕜 (c • x) y ↔ IsBirkhoffOrthogonal 𝕜 x y :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul_left c⁻¹, fun h ↦ h.smul_left c⟩

/-- Roberts orthogonality over a normed division ring is symmetric. -/
theorem IsRobertsOrthogonal.symm {x y : E} (h : IsRobertsOrthogonal 𝕜 x y) :
    IsRobertsOrthogonal 𝕜 y x := by
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h1 : y + c • x = c • (x + c⁻¹ • y) := by
      rw [smul_add, smul_inv_smul₀ hc, add_comm]
    have h2 : y - c • x = -(c • (x - c⁻¹ • y)) := by
      rw [smul_sub, smul_inv_smul₀ hc, neg_sub]
    rw [h1, h2, norm_neg, norm_smul, norm_smul, h c⁻¹]

/-- Symmetry equivalence for `IsRobertsOrthogonal` over a normed division ring. -/
theorem isRobertsOrthogonal_comm {x y : E} :
    IsRobertsOrthogonal 𝕜 x y ↔ IsRobertsOrthogonal 𝕜 y x :=
  ⟨IsRobertsOrthogonal.symm, IsRobertsOrthogonal.symm⟩

end NormedDivisionRing

section RealHierarchy

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real seminormed space, Roberts orthogonality over any scalar semiring implies
Birkhoff--James orthogonality. -/
theorem IsRobertsOrthogonal.isBirkhoffOrthogonal {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 E]
    {x y : E} (h : IsRobertsOrthogonal 𝕜 x y) : IsBirkhoffOrthogonal 𝕜 x y := by
  intro c
  have htwo : (2 : ℝ) • x = (x + c • y) + (x - c • y) := by
    rw [two_smul]
    abel
  have hle : ‖(2 : ℝ) • x‖ ≤ ‖x + c • y‖ + ‖x - c • y‖ := by
    rw [htwo]
    exact norm_add_le _ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← h c] at hle
  linarith

/-- In a real seminormed space, `x` is isosceles orthogonal to itself if and only if `‖x‖ = 0`. -/
@[simp, grind =]
theorem isIsoscelesOrthogonal_self_iff {x : E} :
    IsIsoscelesOrthogonal x x ↔ ‖x‖ = 0 := by
  rw [isIsoscelesOrthogonal_def, sub_self, norm_zero, ← two_smul ℝ x, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  constructor <;> intro h <;> linarith

end RealHierarchy

section RealNormedSelf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, `x` is isosceles orthogonal to itself if and only if `x = 0`. -/
theorem isIsoscelesOrthogonal_self_iff_eq_zero {x : E} :
    IsIsoscelesOrthogonal x x ↔ x = 0 := by
  rw [isIsoscelesOrthogonal_self_iff, norm_eq_zero]

end RealNormedSelf

end NormedSpace

namespace LinearIsometry

/-- Linear isometries preserve and reflect Birkhoff--James orthogonality. -/
@[simp]
theorem isBirkhoffOrthogonal_iff {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module 𝕜 E] [Module 𝕜 F] (T : E →ₗᵢ[𝕜] F) {x y : E} :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 (T x) (T y) ↔ NormedSpace.IsBirkhoffOrthogonal 𝕜 x y := by
  simp only [NormedSpace.isBirkhoffOrthogonal_def, ← T.map_smul, ← T.map_add, T.norm_map]

end LinearIsometry

namespace LinearIsometryEquiv

/-- Linear isometric equivalences preserve and reflect Birkhoff--James orthogonality. -/
@[simp]
theorem isBirkhoffOrthogonal_iff {𝕜 E F : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module 𝕜 E] [Module 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) {x y : E} :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 (e x) (e y) ↔ NormedSpace.IsBirkhoffOrthogonal 𝕜 x y :=
  e.toLinearIsometry.isBirkhoffOrthogonal_iff

end LinearIsometryEquiv

namespace NormedSpace

/-! ### James's duality-set characterization and directional projections -/

section DualitySet

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Existence of a norm-one-bounded continuous linear functional on `E` taking prescribed values
`α` and `β` at `x` and `y` whenever `‖a * α + b * β‖ ≤ ‖a • x + b • y‖` holds for all `a b : 𝕜`. -/
theorem exists_strongDual_norm_le_one_of_two_bound (x y : E) (α β : 𝕜)
    (hbound : ∀ a b : 𝕜, ‖a * α + b * β‖ ≤ ‖a • x + b • y‖) :
    ∃ g : StrongDual 𝕜 E, ‖g‖ ≤ 1 ∧ g x = α ∧ g y = β := by
  classical
  let F : 𝕜 × 𝕜 →ₗ[𝕜] E :=
    (LinearMap.fst 𝕜 𝕜 𝕜).smulRight x + (LinearMap.snd 𝕜 𝕜 𝕜).smulRight y
  let L : 𝕜 × 𝕜 →ₗ[𝕜] 𝕜 :=
    (LinearMap.fst 𝕜 𝕜 𝕜).smulRight α + (LinearMap.snd 𝕜 𝕜 𝕜).smulRight β
  have hFL : ∀ p : 𝕜 × 𝕜, ‖L p‖ ≤ ‖F p‖ := fun ⟨a, b⟩ ↦ by
    simpa [F, L, smul_eq_mul] using hbound a b
  have hker : ∀ p q : 𝕜 × 𝕜, F p = F q → L p = L q := by
    intro p q hpq
    have hsub : F (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hnorm : ‖L (p - q)‖ ≤ 0 := by simpa [hsub] using hFL (p - q)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by rw [← map_sub]; exact hnorm))
  let f₀ : LinearMap.range F →ₗ[𝕜] 𝕜 :=
    { toFun := fun z ↦ L z.property.choose
      map_add' := fun z₁ z₂ ↦ by
        have hsum : F (z₁ + z₂).property.choose = F (z₁.property.choose + z₂.property.choose) := by
          rw [map_add, z₁.property.choose_spec, z₂.property.choose_spec, (z₁ +
            z₂).property.choose_spec,
            Submodule.coe_add]
        rw [hker _ _ hsum, map_add]
      map_smul' := fun c z ↦ by
        have hsm : F (c • z).property.choose = F (c • z.property.choose) := by
          rw [map_smul, z.property.choose_spec, (c • z).property.choose_spec, Submodule.coe_smul]
        simp [hker _ _ hsm] }
  have hf₀_apply : ∀ p : 𝕜 × 𝕜, f₀ ⟨F p, ⟨p, rfl⟩⟩ = L p := fun p ↦
    hker _ p (⟨F p, ⟨p, rfl⟩⟩ : LinearMap.range F).property.choose_spec
  have hf₀_le : ∀ z : LinearMap.range F, ‖f₀ z‖ ≤ (normSeminorm 𝕜 E) z := fun z ↦ by
    simpa [f₀, z.property.choose_spec] using hFL z.property.choose
  obtain ⟨g, hg_ext, hg_le⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm (LinearMap.range F) f₀
      continuous_norm hf₀_le
  have hgx : g x = α := by
    have hxF : F (1, 0) = x := by simp [F]
    calc
      g x = g (⟨F (1, 0), ⟨(1, 0), rfl⟩⟩ : LinearMap.range F) := by simp [hxF]
      _ = f₀ ⟨F (1, 0), ⟨(1, 0), rfl⟩⟩ := hg_ext _
      _ = α := by simp [hf₀_apply, L]
  have hgy : g y = β := by
    have hyF : F (0, 1) = y := by simp [F]
    calc
      g y = g (⟨F (0, 1), ⟨(0, 1), rfl⟩⟩ : LinearMap.range F) := by simp [hyF]
      _ = f₀ ⟨F (0, 1), ⟨(0, 1), rfl⟩⟩ := hg_ext _
      _ = β := by simp [hf₀_apply, L]
  refine ⟨g, g.opNorm_le_bound zero_le_one fun w ↦ by simpa using hg_le w, hgx, hgy⟩

/-- **James's duality-set characterization**: `x` is Birkhoff--James orthogonal to `y` over `𝕜` if
and only if there exists a normalized duality functional `f ∈ TauCeti.dualitySet 𝕜 x` with
`f y = 0`. -/
theorem isBirkhoffOrthogonal_iff_exists_dualitySet {x y : E} :
    IsBirkhoffOrthogonal 𝕜 x y ↔ ∃ f ∈ TauCeti.dualitySet 𝕜 x, f y = 0 := by
  constructor
  · intro h
    obtain ⟨g, hg_norm, hgx, hgy⟩ :=
      exists_strongDual_norm_le_one_of_two_bound x y (‖x‖ : 𝕜) 0 fun a b ↦ by
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        · have heq : a • x + b • y = a • (x + (a⁻¹ * b) • y) := by
            rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha]
          rw [mul_zero, add_zero, norm_mul, RCLike.norm_ofReal, abs_norm, heq, norm_smul]
          exact mul_le_mul_of_nonneg_left (h (a⁻¹ * b)) (norm_nonneg a)
    exact ⟨(‖x‖ : 𝕜) • g, TauCeti.smul_mem_dualitySet hg_norm hgx, by simp [hgy]⟩
  · rintro ⟨f, hf, hfy⟩ c
    obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    rcases eq_or_ne ‖x‖ 0 with hx | hx
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have hval : f (x + c • y) = (‖x‖ : 𝕜) ^ 2 := by
        rw [map_add, map_smul, smul_eq_mul, hfy, mul_zero, add_zero, hfx]
      have hle := f.le_opNorm (x + c • y)
      rw [hval, norm_pow, RCLike.norm_ofReal, abs_norm, hfn, sq] at hle
      exact le_of_mul_le_mul_left hle hx_pos

/-- **Right directional projection existence**: for all `x, y : E`, there exists `a : 𝕜` such that
`x` is Birkhoff--James orthogonal to `a • x + y`. -/
theorem exists_isBirkhoffOrthogonal_add_smul (x y : E) :
    ∃ a : 𝕜, IsBirkhoffOrthogonal 𝕜 x (a • x + y) := by
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · exact ⟨0, isBirkhoffOrthogonal_of_norm_eq_zero hx _⟩
  · obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 x
    have hfx : f x = (‖x‖ : 𝕜) ^ 2 := (TauCeti.mem_dualitySet_iff.mp hf).1
    have hx2 : ((‖x‖ : 𝕜) ^ 2) ≠ 0 := pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hx)
    refine ⟨-(f y / (‖x‖ : 𝕜) ^ 2), isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f, hf, ?_⟩⟩
    rw [map_add, map_smul, smul_eq_mul, hfx, neg_mul, div_mul_cancel₀ _ hx2, neg_add_cancel]

end DualitySet

section LeftProjection

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Left directional projection existence over `ℝ`**: for all `x, y : E` in a real seminormed
space, there exists `a : ℝ` such that `a • x + y` is Birkhoff--James orthogonal to `x`. -/
theorem exists_add_smul_isBirkhoffOrthogonal (x y : E) :
    ∃ a : ℝ, IsBirkhoffOrthogonal ℝ (a • x + y) x := by
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · refine ⟨0, fun c ↦ ?_⟩
    have hcx : ‖c • x‖ = 0 := by rw [norm_smul, hx, mul_zero]
    have hle := norm_sub_le (0 • x + y + c • x) (c • x)
    simpa [hcx] using hle
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    let φ : ℝ → ℝ := fun t ↦ ‖t • x + y‖
    have hφ_cont : Continuous φ := by fun_prop
    let R : ℝ := 2 * ‖y‖ / ‖x‖ + 1
    have hR_pos : 0 < R := by positivity
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
    obtain ⟨a, ha_mem, ha_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hφ_cont.continuousOn
    have ha0 : φ a ≤ ‖y‖ := by simpa [φ] using isMinOn_iff.mp ha_min 0 h0_mem
    refine ⟨a, fun c ↦ ?_⟩
    have hglob : φ a ≤ φ (a + c) := by
      by_cases hmem : a + c ∈ Set.Icc (-R) R
      · exact isMinOn_iff.mp ha_min (a + c) hmem
      · have habs : R < |a + c| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
          rcases hmem with hlt | hgt
          · exact lt_abs.mpr (Or.inr (by linarith))
          · exact lt_abs.mpr (Or.inl hgt)
        have htri : |(a + c)| * ‖x‖ - ‖y‖ ≤ φ (a + c) := by
          have h1 : ‖(a + c) • x‖ ≤ ‖(a + c) • x + y‖ + ‖y‖ := by
            simpa using norm_sub_le ((a + c) • x + y) y
          rw [norm_smul, Real.norm_eq_abs] at h1
          linarith
        have hR_mul : 2 * ‖y‖ < |a + c| * ‖x‖ := by
          have hmul : R * ‖x‖ < |a + c| * ‖x‖ := mul_lt_mul_of_pos_right habs hx_pos
          have hRx : R * ‖x‖ = 2 * ‖y‖ + ‖x‖ := by
            dsimp [R]
            field_simp [hx]
          linarith
        linarith
    have heq : (a + c) • x + y = (a • x + y) + c • x := by
      rw [add_smul]
      abel
    simpa [φ, heq] using hglob

end LeftProjection

/-! ### Hyperplane norm attainment, inner-product spaces, and asymmetry on `ℓ^∞₂` -/

section HyperplaneNormAttainment

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Hyperplane norm-attainment criterion**: a nonzero continuous linear functional `f` attains
its operator norm at a nonzero vector `x` (`‖f x‖ = ‖f‖ * ‖x‖`) if and only if `x` is
Birkhoff--James orthogonal to every vector in `ker f`. -/
theorem norm_apply_eq_norm_mul_norm_iff_forall_ker_isBirkhoffOrthogonal
    {f : StrongDual 𝕜 E} {x : E} (hf : f ≠ 0) (hx : x ≠ 0) :
    ‖f x‖ = ‖f‖ * ‖x‖ ↔ ∀ y ∈ LinearMap.ker f.toLinearMap, IsBirkhoffOrthogonal 𝕜 x y := by
  constructor
  · intro hfx y hy c
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have hy0 : f y = 0 := hy
    have hcalc : ‖f‖ * ‖x‖ ≤ ‖f‖ * ‖x + c • y‖ := by
      calc
        ‖f‖ * ‖x‖ = ‖f x‖ := hfx.symm
        _ = ‖f (x + c • y)‖ := by rw [map_add, map_smul, smul_eq_mul, hy0, mul_zero, add_zero]
        _ ≤ ‖f‖ * ‖x + c • y‖ := f.le_opNorm (x + c • y)
    exact le_of_mul_le_mul_left hcalc hf_pos
  · intro hker
    have hfx_ne : f x ≠ 0 := by
      intro h0
      exact hx (isBirkhoffOrthogonal_self_iff_eq_zero.mp (hker x h0))
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine le_antisymm (f.le_opNorm x) ?_
    have hbound : ‖f‖ ≤ ‖f x‖ / ‖x‖ := by
      refine f.opNorm_le_bound (by positivity) fun z ↦ ?_
      rcases eq_or_ne (f z) 0 with hfz | hfz
      · rw [hfz, norm_zero]
        positivity
      · let w : E := z - (f z / f x) • x
        have hw : w ∈ LinearMap.ker f.toLinearMap := by
          change f (z - (f z / f x) • x) = 0
          rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfx_ne, sub_self]
        have horth := hker w hw (f x / f z)
        have hdiv : (f x / f z) * (f z / f x) = 1 := by field_simp [hfx_ne, hfz]
        have hcomb : x + (f x / f z) • w = (f x / f z) • z := by
          dsimp [w]
          rw [smul_sub, smul_smul, hdiv, one_smul, add_sub_left_comm, sub_self, add_zero]
        rw [hcomb, norm_smul, norm_div] at horth
        have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr hfz
        rw [div_mul_eq_mul_div, le_div_iff₀ hfz_pos] at horth
        rw [div_mul_eq_mul_div, le_div_iff₀ hx_pos, mul_comm]
        exact horth
    calc
      ‖f‖ * ‖x‖ ≤ (‖f x‖ / ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hbound hx_pos.le
      _ = ‖f x‖ := div_mul_cancel₀ _ hx_pos.ne'

end HyperplaneNormAttainment

section InnerProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In an inner product space over `𝕜`, Birkhoff--James orthogonality coincides with
`⟪x, y⟫_𝕜 = 0`. -/
theorem isBirkhoffOrthogonal_iff_inner_eq_zero {x y : E} :
    IsBirkhoffOrthogonal 𝕜 x y ↔ ⟪x, y⟫_𝕜 = 0 := by
  constructor
  · intro h
    rcases eq_or_ne ‖y‖ 0 with hy0 | hy
    · refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
      calc
        ‖⟪x, y⟫_𝕜‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
        _ = 0 := by rw [hy0, mul_zero]
    · have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hy
      let c : 𝕜 := -(conj ⟪x, y⟫_𝕜 / (‖y‖ : 𝕜) ^ 2)
      have hc := h c
      have hsq : ‖x‖ ^ 2 ≤ ‖x + c • y‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg x) hc 2
      have hre : RCLike.re ⟪x, c • y⟫_𝕜 = -(‖⟪x, y⟫_𝕜‖ ^ 2 / ‖y‖ ^ 2) := by
        rw [inner_smul_right]
        dsimp [c]
        have hmul :
            -(conj ⟪x, y⟫_𝕜 / (‖y‖ : 𝕜) ^ 2) * ⟪x, y⟫_𝕜 =
              -((‖⟪x, y⟫_𝕜‖ ^ 2 / ‖y‖ ^ 2 : ℝ) : 𝕜) := by
          rw [neg_mul, div_mul_eq_mul_div, RCLike.conj_mul, RCLike.ofReal_div,
            RCLike.ofReal_pow, RCLike.ofReal_pow]
        rw [hmul, map_neg, RCLike.ofReal_re]
      have hcnorm : ‖c • y‖ ^ 2 = ‖⟪x, y⟫_𝕜‖ ^ 2 / ‖y‖ ^ 2 := by
        rw [norm_smul, mul_pow]
        dsimp [c]
        rw [norm_neg, norm_div, RCLike.norm_conj, norm_pow, RCLike.norm_ofReal, abs_norm, div_pow]
        field_simp [hy_pos.ne']
      rw [norm_add_sq (𝕜 := 𝕜), hre, hcnorm] at hsq
      have hnonpos : ‖⟪x, y⟫_𝕜‖ ^ 2 / ‖y‖ ^ 2 ≤ 0 := by linarith
      have hle0 : ‖⟪x, y⟫_𝕜‖ ^ 2 ≤ 0 := by
        have hm := (div_le_iff₀ hy_pos).mp hnonpos
        linarith
      have hzero : ‖⟪x, y⟫_𝕜‖ ^ 2 = 0 := le_antisymm hle0 (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · intro hxy c
    have hsq : ‖x‖ ^ 2 ≤ ‖x + c • y‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := 𝕜), inner_smul_right, hxy, mul_zero, map_zero, mul_zero, add_zero]
      linarith [sq_nonneg ‖c • y‖]
    nlinarith [norm_nonneg x, norm_nonneg (x + c • y)]

/-- In an inner product space over `𝕜`, Roberts orthogonality coincides with `⟪x, y⟫_𝕜 = 0`. -/
theorem isRobertsOrthogonal_iff_inner_eq_zero {x y : E} :
    IsRobertsOrthogonal 𝕜 x y ↔ ⟪x, y⟫_𝕜 = 0 := by
  constructor
  · intro h
    have hc := congrArg (· ^ 2) (h (conj ⟪x, y⟫_𝕜))
    rw [norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.conj_mul,
      ← RCLike.ofReal_pow, RCLike.ofReal_re] at hc
    have hzero : ‖⟪x, y⟫_𝕜‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · intro hxy c
    have hsq : ‖x + c • y‖ ^ 2 = ‖x - c • y‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), inner_smul_right, hxy, mul_zero, map_zero]
      ring
    nlinarith [norm_nonneg (x + c • y), norm_nonneg (x - c • y)]

end InnerProduct

section RealInnerProduct

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, isosceles orthogonality coincides with `⟪x, y⟫_ℝ = 0`. -/
theorem isIsoscelesOrthogonal_iff_inner_eq_zero {x y : E} :
    IsIsoscelesOrthogonal x y ↔ ⟪x, y⟫_ℝ = 0 := by
  rw [isIsoscelesOrthogonal_def]
  constructor
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [norm_add_sq_real, norm_sub_sq_real] at hsq
    linarith
  · intro hxy
    have hsq : ‖x + y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, hxy]
      ring
    nlinarith [norm_nonneg (x + y), norm_nonneg (x - y)]

end RealInnerProduct

section AsymmetryWitness

/-- On `Fin 2 → ℝ` equipped with the supremum norm, the vectors `x = (1, 1)` and `y = (1, 0)`
satisfy `IsBirkhoffOrthogonal ℝ x y` and `¬ IsBirkhoffOrthogonal ℝ y x`; in particular,
Birkhoff--James orthogonality is not symmetric in general normed spaces. -/
theorem exists_isBirkhoffOrthogonal_and_not_symm :
    ∃ x y : Fin 2 → ℝ, IsBirkhoffOrthogonal ℝ x y ∧ ¬ IsBirkhoffOrthogonal ℝ y x := by
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hy_norm : ‖y‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · by_cases hi : i = 0 <;> simp [y, hi]
    · have h0 := norm_le_pi_norm y 0
      simpa [y] using h0
  refine ⟨x, y, ?_, ?_⟩
  · intro c
    rw [hx_norm]
    have h1 : (1 : ℝ) = ‖(x + c • y) 1‖ := by simp [x, y]
    rw [h1]
    exact norm_le_pi_norm (x + c • y) 1
  · intro hyx
    have hhalf := hyx (-((1 : ℝ) / 2))
    rw [hy_norm] at hhalf
    have hle : ‖y + (-((1 : ℝ) / 2)) • x‖ ≤ (1 : ℝ) / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i <;> norm_num [x, y]
    linarith

/-- On `Fin 2 → ℝ`, the coordinate vectors `e₀ = (1, 0)` and `e₁ = (0, 1)` witness both positive
and negative instances of Roberts and isosceles orthogonality. -/
theorem exists_isRobertsOrthogonal_and_not_isIsoscelesOrthogonal :
    ∃ x y : Fin 2 → ℝ, IsRobertsOrthogonal ℝ x y ∧ IsIsoscelesOrthogonal x y ∧
      ¬ IsRobertsOrthogonal ℝ x x ∧ ¬ IsIsoscelesOrthogonal x x := by
  let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let e1 : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 : e0 0 = 0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0) h
    simp [e0] at h0
  have hrob : IsRobertsOrthogonal ℝ e0 e1 := by
    intro c
    have hnorm (a : ℝ) : ‖e0 + a • e1‖ = max 1 |a| := by
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).mpr fun i ↦ ?_
        fin_cases i <;> simp [e0, e1]
      · refine max_le ?_ ?_
        · simpa [e0, e1] using norm_le_pi_norm (e0 + a • e1) 0
        · simpa [e0, e1] using norm_le_pi_norm (e0 + a • e1) 1
    have hsub : e0 - c • e1 = e0 + (-c) • e1 := by rw [sub_eq_add_neg, neg_smul]
    rw [hsub, hnorm c, hnorm (-c), abs_neg]
  refine ⟨e0, e1, hrob, hrob.isIsoscelesOrthogonal, ?_, ?_⟩
  · exact fun h ↦ he0_ne (isIsoscelesOrthogonal_self_iff_eq_zero.mp h.isIsoscelesOrthogonal)
  · exact fun h ↦ he0_ne (isIsoscelesOrthogonal_self_iff_eq_zero.mp h)

end AsymmetryWitness

end NormedSpace
