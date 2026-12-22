module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Inner-Product Forms, Affine Weights, and Anderson Acceleration Steps

This module develops the foundational bilinear-form geometry and step-difference algebra of
Anderson acceleration for fixed-point equations $u = G(u)$ on a real vector space $E$ equipped
with parameterized symmetric positive-definite bilinear forms
$B : E \to_{\mathbb{R}} E \to_{\mathbb{R}} \mathbb{R}$.

## Main declarations

- `IsInnerProductForm`, `formNorm`, `isInnerProductForm_innerₗ`, `formNorm_innerₗ`: symmetric
  positive-definite bilinear forms, induced quadratic norms $\|x\|_B = \sqrt{B(x, x)}$,
  standard inner-product bridges, injective linear pullbacks, polarization, Cauchy–Schwarz,
  triangle inequalities, and finite-dimensional norm equivalence.
- `andersonResidual`, `IsAffineWeight`, `affineWeightEquiv`, `affineComb`, `andersonStep`,
  `andersonWindow`: nonlinear fixed-point residuals, unit-sum affine weights, canonical
  unconstrained-difference coordinates, damped Anderson acceleration updates with step-difference
  identities, and sliding history windows.
-/

@[expose] public section

section InnerProductForms

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Let $E$ be a real vector space. A bilinear form $B : E \times E \to \mathbb{R}$ is an
inner-product form if $B$ is symmetric ($B(x, y) = B(y, x)$ for all $x, y \in E$) and strictly
positive on nonzero vectors ($B(x, x) > 0$ whenever $x \ne 0$). -/
def IsInnerProductForm (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y : E, B x y = B y x) ∧ ∀ x : E, x ≠ 0 → 0 < B x x

/-- Defining equivalence unfolding `IsInnerProductForm` into symmetry and strict positivity on
nonzero vectors. -/
@[simp, grind =]
lemma isInnerProductForm_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} :
    IsInnerProductForm B ↔ (∀ x y : E, B x y = B y x) ∧ ∀ x : E, x ≠ 0 → 0 < B x x :=
  Iff.rfl

/-- Multiplication $(x, y) \mapsto x y$ on $\mathbb{R}$ is an inner-product form. -/
lemma isInnerProductForm_mul_real : IsInnerProductForm (LinearMap.mul ℝ ℝ) :=
  ⟨fun x y ↦ mul_comm x y, fun _ hx ↦ mul_self_pos.mpr hx⟩

/-- There exists a nontrivial real vector space carrying an inner-product form. -/
lemma exists_isInnerProductForm :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : Nontrivial V)
      (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), IsInnerProductForm B :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance,
    LinearMap.mul ℝ ℝ, isInnerProductForm_mul_real⟩

/-- On any nontrivial real vector space, the zero bilinear form is not an inner-product form. -/
lemma not_isInnerProductForm_zero [Nontrivial E] :
    ¬ IsInnerProductForm (0 : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact (lt_irrefl (0 : ℝ)) (h.2 x hx)

/-- On any nontrivial real vector space, there exists a bilinear form failing
`IsInnerProductForm`. -/
lemma exists_not_isInnerProductForm [Nontrivial E] :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ¬ IsInnerProductForm B :=
  ⟨0, not_isInnerProductForm_zero⟩

namespace IsInnerProductForm

/-- Symmetry of an inner-product form: $B(x, y) = B(y, x)$. -/
lemma symm {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (x y : E) :
    B x y = B y x :=
  hB.1 x y

/-- Strict positivity of an inner-product form on nonzero vectors. -/
lemma apply_self_pos {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {x : E} (hx : x ≠ 0) :
    0 < B x x :=
  hB.2 x hx

/-- Nonnegativity of the diagonal values $B(x, x) \ge 0$ of an inner-product form. -/
lemma apply_self_nonneg {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (x : E) :
    0 ≤ B x x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (hB.apply_self_pos hx).le

/-- Definiteness of an inner-product form: $B(x, x) = 0$ if and only if $x = 0$. -/
lemma apply_self_eq_zero_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {x : E} :
    B x x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hx
  exact (hB.apply_self_pos hx).ne' h

/-- Scaling an inner-product form by a positive real scalar preserves `IsInnerProductForm`. -/
lemma smul {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {c : ℝ} (hc : 0 < c) :
    IsInnerProductForm (c • B) :=
  ⟨fun x y ↦ by simp [hB.symm x y],
    fun x hx ↦ mul_pos hc (hB.apply_self_pos hx)⟩

/-- The sum of two inner-product forms on $E$ is an inner-product form. -/
lemma add {B₁ B₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB₁ : IsInnerProductForm B₁)
    (hB₂ : IsInnerProductForm B₂) : IsInnerProductForm (B₁ + B₂) :=
  ⟨fun x y ↦ by simp [hB₁.symm x y, hB₂.symm x y],
    fun x hx ↦ add_pos (hB₁.apply_self_pos hx) (hB₂.apply_self_pos hx)⟩

/-- Pulling back an inner-product form along an injective linear map $f : E_1 \to E$ yields an
inner-product form on $E_1$. -/
lemma compl₁₂ {E₁ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {f : E₁ →ₗ[ℝ] E}
    (hf : Function.Injective f) : IsInnerProductForm (B.compl₁₂ f f) :=
  ⟨fun x y ↦ hB.symm (f x) (f y),
    fun x hx ↦ hB.apply_self_pos (fun hfx ↦ hx (hf (by simpa using hfx)))⟩

/-- Auxiliary `InnerProductSpace.Core` structure associated to an inner-product form $B$ on $E$,
activated locally inside proofs to transfer Hilbert-space geometry without global norm diamonds. -/
@[instance_reducible]
def toCore {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) :
    InnerProductSpace.Core ℝ E where
  inner x y := B x y
  conj_inner_symm x y := by simp [hB.symm y x]
  re_inner_nonneg x := hB.apply_self_nonneg x
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x hx := hB.apply_self_eq_zero_iff.mp hx

end IsInnerProductForm

end InnerProductForms

section FormNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The quadratic norm functional $\|x\|_B = \sqrt{B(x, x)}$ associated to a real bilinear form
$B : E \times E \to \mathbb{R}$. -/
noncomputable def formNorm (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) : ℝ :=
  Real.sqrt (B x x)

/-- Explicit formula unfolding `formNorm` to $\sqrt{B(x, x)}$. -/
lemma formNorm_def (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) :
    formNorm B x = Real.sqrt (B x x) :=
  rfl

/-- Evaluating `formNorm` at the zero bilinear form vanishes identically: $\|x\|_0 = 0$. -/
@[simp, grind =]
lemma formNorm_zero_left (x : E) : formNorm (0 : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) x = 0 := by
  simp [formNorm]

/-- On any normed real inner-product space $H$, Mathlib's bilinear inner-product map `innerₗ` is
an inner-product form. -/
lemma isInnerProductForm_innerₗ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsInnerProductForm (innerₗ H) :=
  ⟨fun x y ↦ real_inner_comm y x, fun _ hx ↦ real_inner_self_pos.mpr hx⟩

/-- For every bilinear form $B$ and vector $x \in E$, $\|x\|_B \ge 0$. -/
lemma formNorm_nonneg (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) : 0 ≤ formNorm B x :=
  Real.sqrt_nonneg (B x x)

/-- The induced norm of the zero vector vanishes: $\|0\|_B = 0$. -/
@[simp, grind =]
lemma formNorm_zero (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : formNorm B 0 = 0 := by
  simp [formNorm]

/-- Negation invariance of `formNorm`: $\|-x\|_B = \|x\|_B$. -/
@[simp, grind =]
lemma formNorm_neg (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) : formNorm B (-x) = formNorm B x := by
  simp [formNorm]

/-- Absolute homogeneity of `formNorm`: $\|c x\|_B = |c| \|x\|_B$ for all $c \in \mathbb{R}$ and
$x \in E$. -/
lemma formNorm_smul (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (c : ℝ) (x : E) :
    formNorm B (c • x) = |c| * formNorm B x := by
  simp only [formNorm, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hmul : c * (c * B x x) = c ^ 2 * B x x := by ring
  rw [hmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Compatibility of `formNorm` with bilinear pullback along a linear map $f : E_1 \to E$. -/
@[simp, grind =]
lemma formNorm_compl₁₂ {E₁ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f : E₁ →ₗ[ℝ] E) (x : E₁) :
    formNorm (B.compl₁₂ f f) x = formNorm B (f x) :=
  rfl

/-- On a seminormed real inner-product space $H$, `formNorm` of `innerₗ` coincides with the
ambient seminorm $\|x\|$. -/
@[simp, grind =]
lemma formNorm_innerₗ {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (x : H) :
    formNorm (innerₗ H) x = ‖x‖ :=
  (norm_eq_sqrt_real_inner x).symm

/-- For an inner-product form $B$, $\|x\|_B^2 = B(x, x)$ for all $x \in E$. -/
lemma formNorm_sq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (x : E) :
    formNorm B x ^ 2 = B x x :=
  Real.sq_sqrt (hB.apply_self_nonneg x)

/-- For an inner-product form $B$, $\|x\|_B = 0$ if and only if $x = 0$. -/
lemma formNorm_eq_zero_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {x : E} :
    formNorm B x = 0 ↔ x = 0 := by
  rw [formNorm_def, Real.sqrt_eq_zero (hB.apply_self_nonneg x), hB.apply_self_eq_zero_iff]

/-- For an inner-product form $B$, $0 < \|x\|_B$ if and only if $x \ne 0$. -/
lemma formNorm_pos_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {x : E} :
    0 < formNorm B x ↔ x ≠ 0 :=
  (formNorm_nonneg B x).lt_iff_ne.trans (ne_comm.trans (formNorm_eq_zero_iff hB).not)

/-- Polarization expansion $\|x + y\|_B^2 = \|x\|_B^2 + 2 B(x, y) + \|y\|_B^2$ for an
inner-product form $B$. -/
lemma formNorm_add_sq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (x y : E) :
    formNorm B (x + y) ^ 2 = formNorm B x ^ 2 + 2 * B x y + formNorm B y ^ 2 := by
  rw [formNorm_sq hB, formNorm_sq hB, formNorm_sq hB]
  simp only [map_add, LinearMap.add_apply, hB.symm y x]
  ring

/-- Difference polarization expansion $\|x - y\|_B^2 = \|x\|_B^2 - 2 B(x, y) + \|y\|_B^2$ for an
inner-product form $B$. -/
lemma formNorm_sub_sq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (x y : E) :
    formNorm B (x - y) ^ 2 = formNorm B x ^ 2 - 2 * B x y + formNorm B y ^ 2 := by
  rw [formNorm_sq hB, formNorm_sq hB, formNorm_sq hB]
  simp only [map_sub, LinearMap.sub_apply, hB.symm y x]
  ring

/-- Pythagorean identity for orthogonal vectors under an inner-product form $B$: if
$B(x, y) = 0$, then $\|x + y\|_B^2 = \|x\|_B^2 + \|y\|_B^2$. -/
lemma formNorm_add_sq_of_apply_eq_zero {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {x y : E} (hxy : B x y = 0) :
    formNorm B (x + y) ^ 2 = formNorm B x ^ 2 + formNorm B y ^ 2 := by
  rw [formNorm_add_sq hB, hxy, mul_zero, add_zero]

/-- Cauchy–Schwarz inequality for an inner-product form $B$:
$|B(x, y)| \le \|x\|_B \|y\|_B$ for all $x, y \in E$. -/
theorem abs_apply_le_formNorm_mul {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (x y : E) :
    |B x y| ≤ formNorm B x * formNorm B y := by
  let : InnerProductSpace.Core ℝ E := hB.toCore
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore (𝕜 := ℝ) inferInstance
  exact abs_real_inner_le_norm x y

/-- Triangle inequality for the quadratic norm induced by an inner-product form $B$:
$\|x + y\|_B \le \|x\|_B + \|y\|_B$. -/
theorem formNorm_add_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (x y : E) :
    formNorm B (x + y) ≤ formNorm B x + formNorm B y := by
  let : InnerProductSpace.Core ℝ E := hB.toCore
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  exact norm_add_le x y

/-- Difference triangle inequality $\|x - z\|_B \le \|x - y\|_B + \|y - z\|_B$ for an
inner-product form $B$. -/
lemma formNorm_sub_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (x y z : E) :
    formNorm B (x - z) ≤ formNorm B (x - y) + formNorm B (y - z) := by
  have h := formNorm_add_le hB (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

/-- Symmetry of distance in `formNorm`: $\|x - y\|_B = \|y - x\|_B$. -/
lemma formNorm_sub_comm (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : E) :
    formNorm B (x - y) = formNorm B (y - x) := by
  rw [← neg_sub, formNorm_neg]

/-- One-sided reverse triangle inequality $\|x\|_B - \|y\|_B \le \|x - y\|_B$ for an
inner-product form $B$. -/
lemma formNorm_sub_formNorm_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (x y : E) :
    formNorm B x - formNorm B y ≤ formNorm B (x - y) := by
  have h := formNorm_add_le hB (x - y) y
  rw [sub_add_cancel] at h
  linarith

/-- Reverse triangle inequality $|\|x\|_B - \|y\|_B| \le \|x - y\|_B$ for an inner-product form
$B$. -/
theorem abs_formNorm_sub_formNorm_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    (x y : E) : |formNorm B x - formNorm B y| ≤ formNorm B (x - y) := by
  rw [abs_sub_le_iff]
  exact ⟨formNorm_sub_formNorm_le hB x y,
    formNorm_sub_comm B y x ▸ formNorm_sub_formNorm_le hB y x⟩

/-- On a finite-dimensional real vector space $E$, any two inner-product forms $B_1$ and $B_2$
satisfy an upper norm comparison
$\exists c_2 > 0,\, \forall x \in E,\, \|x\|_{B_2} \le c_2 \|x\|_{B_1}$. -/
theorem exists_formNorm_le_mul_of_finiteDimensional [FiniteDimensional ℝ E]
    {B₁ B₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB₁ : IsInnerProductForm B₁) (hB₂ : IsInnerProductForm B₂) :
    ∃ c₂ > 0, ∀ x : E, formNorm B₂ x ≤ c₂ * formNorm B₁ x := by
  let e : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  obtain ⟨C₁, hC₁, h₁⟩ : ∃ C > 0, ∀ x : E, ‖e x‖ ≤ C * formNorm B₁ x := by
    let : InnerProductSpace.Core ℝ E := hB₁.toCore
    let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
    let : NormedSpace ℝ E := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)
    let f : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := e.toLinearMap.toContinuousLinearMap
    refine ⟨‖f‖ + 1, by positivity, fun x ↦ ?_⟩
    have hf : ‖e x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    have hnorm : ‖x‖ = formNorm B₁ x := rfl
    rw [hnorm] at hf
    have hx : 0 ≤ formNorm B₁ x := formNorm_nonneg B₁ x
    exact hf.trans (by nlinarith)
  obtain ⟨C₂, hC₂, h₂⟩ : ∃ C > 0, ∀ x : E, formNorm B₂ x ≤ C * ‖e x‖ := by
    let : InnerProductSpace.Core ℝ E := hB₂.toCore
    let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
    let : NormedSpace ℝ E := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)
    let g : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E := e.symm.toLinearMap.toContinuousLinearMap
    refine ⟨‖g‖ + 1, by positivity, fun x ↦ ?_⟩
    have hg : ‖g (e x)‖ ≤ ‖g‖ * ‖e x‖ := g.le_opNorm (e x)
    have hge : g (e x) = x := e.symm_apply_apply x
    have hnorm : ‖x‖ = formNorm B₂ x := rfl
    rw [hge, hnorm] at hg
    have hex : 0 ≤ ‖e x‖ := norm_nonneg (e x)
    exact hg.trans (by nlinarith)
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun x ↦ ?_⟩
  calc
    formNorm B₂ x ≤ C₂ * ‖e x‖ := h₂ x
    _ ≤ C₂ * (C₁ * formNorm B₁ x) := mul_le_mul_of_nonneg_left (h₁ x) hC₂.le
    _ = (C₂ * C₁) * formNorm B₁ x := (mul_assoc C₂ C₁ (formNorm B₁ x)).symm

/-- On a finite-dimensional real vector space $E$, any two inner-product forms $B_1$ and $B_2$
satisfy a lower norm comparison
$\exists c_1 > 0,\, \forall x \in E,\, c_1 \|x\|_{B_1} \le \|x\|_{B_2}$. -/
theorem exists_mul_formNorm_le_of_finiteDimensional [FiniteDimensional ℝ E]
    {B₁ B₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB₁ : IsInnerProductForm B₁) (hB₂ : IsInnerProductForm B₂) :
    ∃ c₁ > 0, ∀ x : E, c₁ * formNorm B₁ x ≤ formNorm B₂ x := by
  obtain ⟨c, hc, h⟩ := exists_formNorm_le_mul_of_finiteDimensional hB₂ hB₁
  refine ⟨c⁻¹, inv_pos.mpr hc, fun x ↦ ?_⟩
  rw [inv_mul_le_iff₀ hc]
  exact h x

end FormNorm

section ResidualAlgebra

variable {E : Type*} [AddCommGroup E]

/-- Nonlinear fixed-point residual $w(u) = G(u) - u$ associated to a self-map $G : E \to E$ on an
additive commutative group $E$. -/
def andersonResidual (G : E → E) (u : E) : E :=
  G u - u

/-- Explicit function-level formula unfolding `andersonResidual` on an additive commutative group
$E$. -/
lemma andersonResidual_def (G : E → E) :
    andersonResidual G = fun u ↦ G u - u :=
  rfl

/-- Pointwise evaluation formula for `andersonResidual` on an additive commutative group $E$. -/
@[simp, grind =]
lemma andersonResidual_apply (G : E → E) (u : E) :
    andersonResidual G u = G u - u :=
  rfl

/-- Fundamental residual-difference identity in an additive commutative group $E$:
$(G(y) - y) - (G(x) - x) = (G(y) - G(x)) - (y - x)$. -/
theorem andersonResidual_sub_andersonResidual (G : E → E) (x y : E) :
    andersonResidual G y - andersonResidual G x = (G y - G x) - (y - x) := by
  simp only [andersonResidual_apply]
  abel

end ResidualAlgebra

section AndersonStepAndIdentities

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Unit-sum affine weight condition $\sum_{j=0}^{m} \alpha_j = 1$ on
$\mathrm{Fin}(m + 1) \to \mathbb{R}$. -/
def IsAffineWeight {m : ℕ} (α : Fin (m + 1) → ℝ) : Prop :=
  ∑ j : Fin (m + 1), α j = 1

/-- Defining equivalence unfolding `IsAffineWeight` to the unit-sum identity
$\sum_{j=0}^{m} \alpha_j = 1$. -/
@[simp, grind =]
lemma isAffineWeight_iff {m : ℕ} {α : Fin (m + 1) → ℝ} :
    IsAffineWeight α ↔ ∑ j : Fin (m + 1), α j = 1 :=
  Iff.rfl

/-- Every standard basis weight $\alpha = e_k$ concentrating unit mass at index $k$ satisfies
`IsAffineWeight`. -/
@[grind .]
lemma isAffineWeight_single {m : ℕ} (k : Fin (m + 1)) :
    IsAffineWeight (Pi.single k (1 : ℝ)) := by
  simp [IsAffineWeight]

/-- The standard basis weight $\alpha = e_0$ concentrating unit mass at index $0$ satisfies
`IsAffineWeight`. -/
@[grind .]
lemma isAffineWeight_single_zero (m : ℕ) :
    IsAffineWeight (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) :=
  isAffineWeight_single 0

/-- For every depth $m \in \mathbb{N}$, there exists an affine weight on the nontrivial space
$\mathrm{Fin}(m + 1) \to \mathbb{R}$. -/
lemma exists_isAffineWeight (m : ℕ) :
    ∃ α : Fin (m + 1) → ℝ, IsAffineWeight α :=
  ⟨Pi.single 0 1, isAffineWeight_single_zero m⟩

/-- The zero weight vector fails `IsAffineWeight` at every depth $m \in \mathbb{N}$. -/
lemma not_isAffineWeight_zero (m : ℕ) :
    ¬ IsAffineWeight (0 : Fin (m + 1) → ℝ) := by
  simp [IsAffineWeight]

/-- For every depth $m \in \mathbb{N}$, there exists a vector in
$\mathrm{Fin}(m + 1) \to \mathbb{R}$ failing `IsAffineWeight`. -/
lemma exists_not_isAffineWeight (m : ℕ) :
    ∃ α : Fin (m + 1) → ℝ, ¬ IsAffineWeight α :=
  ⟨0, not_isAffineWeight_zero m⟩

/-- Canonical bijection between unit-sum affine weights on $\mathrm{Fin}(m + 1)$ and unconstrained
tail coordinates $\gamma \in \mathrm{Fin}\,m \to \mathbb{R}$, sending $\alpha$ to
$i \mapsto \alpha_{i+1}$ and reconstructing $\alpha_0 = 1 - \sum_{i=0}^{m-1} \gamma_i$. -/
def affineWeightEquiv (m : ℕ) :
    {α : Fin (m + 1) → ℝ // IsAffineWeight α} ≃ (Fin m → ℝ) where
  toFun α i := α.val i.succ
  invFun γ :=
    ⟨Fin.cons (1 - ∑ i : Fin m, γ i) γ, by
      rw [isAffineWeight_iff, Fin.sum_univ_succ, Fin.cons_zero]
      simp⟩
  left_inv α := by
    ext j
    refine Fin.cases ?_ (fun i ↦ by simp) j
    have hsum := α.property
    rw [isAffineWeight_iff, Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero]
    linarith
  right_inv γ := by ext i; simp

/-- Explicit forward-map formula for `affineWeightEquiv`. -/
lemma affineWeightEquiv_def (m : ℕ) :
    (affineWeightEquiv m : {α : Fin (m + 1) → ℝ // IsAffineWeight α} → (Fin m → ℝ)) =
      fun α i ↦ α.val i.succ :=
  rfl

/-- Forward evaluation of `affineWeightEquiv` extracts the tail weight $\alpha_{i+1}$. -/
@[simp, grind =]
lemma affineWeightEquiv_apply {m : ℕ} (α : {α : Fin (m + 1) → ℝ // IsAffineWeight α})
    (i : Fin m) : affineWeightEquiv m α i = α.val i.succ :=
  rfl

/-- Inverse evaluation of `affineWeightEquiv` prepends $1 - \sum_i \gamma_i$ via `Fin.cons`. -/
@[simp, grind =]
lemma coe_affineWeightEquiv_symm_apply {m : ℕ} (γ : Fin m → ℝ) :
    ((affineWeightEquiv m).symm γ : Fin (m + 1) → ℝ) = Fin.cons (1 - ∑ i : Fin m, γ i) γ :=
  rfl

/-- Weighted linear combination $\sum_{j=0}^{m} \alpha_j w_j$ of an $(m + 1)$-tuple in $E$. -/
def affineComb {m : ℕ} (w : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) : E :=
  ∑ j : Fin (m + 1), α j • w j

/-- Explicit formula unfolding `affineComb` to $\sum_{j=0}^{m} \alpha_j w_j$. -/
lemma affineComb_def {m : ℕ} (w : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) :
    affineComb w α = ∑ j : Fin (m + 1), α j • w j :=
  rfl

/-- Evaluating `affineComb` on the zero tuple vanishes identically. -/
@[simp, grind =]
lemma affineComb_zero_left {m : ℕ} (α : Fin (m + 1) → ℝ) :
    affineComb (0 : Fin (m + 1) → E) α = 0 := by
  simp [affineComb]

/-- Evaluating `affineComb` at the zero weight vector vanishes identically. -/
@[simp, grind =]
lemma affineComb_zero_right {m : ℕ} (w : Fin (m + 1) → E) :
    affineComb w 0 = 0 := by
  simp [affineComb]

/-- Damped Anderson acceleration update
$u_{\mathrm{next}} = \beta \sum_{j=0}^{m} \alpha_j G(u_j) + (1 - \beta) \sum_{j=0}^{m} \alpha_j u_j$
with history window $u : \mathrm{Fin}(m + 1) \to E$, weights $\alpha$, and damping parameter
$\beta \in \mathbb{R}$. -/
def andersonStep {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) (β : ℝ) : E :=
  β • (∑ j : Fin (m + 1), α j • G (u j)) + (1 - β) • (∑ j : Fin (m + 1), α j • u j)

/-- Explicit formula unfolding `andersonStep`. -/
lemma andersonStep_def {m : ℕ} (G : E → E) (u : Fin (m + 1) → E)
    (α : Fin (m + 1) → ℝ) (β : ℝ) :
    andersonStep G u α β =
      β • (∑ j : Fin (m + 1), α j • G (u j)) + (1 - β) • (∑ j : Fin (m + 1), α j • u j) :=
  rfl

/-- Unconstrained-difference expansion of a unit-sum combination: whenever
$\sum_{j=0}^{m} \alpha_j = 1$,
$\sum_{j=0}^{m} \alpha_j w_j = w_0 - \sum_{i=0}^{m-1} \alpha_{i+1} (w_0 - w_{i+1})$. -/
theorem sum_smul_eq_sub_sum_sub {m : ℕ} (w : Fin (m + 1) → E) {α : Fin (m + 1) → ℝ}
    (hα : IsAffineWeight α) :
    ∑ j : Fin (m + 1), α j • w j = w 0 - ∑ i : Fin m, α i.succ • (w 0 - w i.succ) := by
  have hα0 : α 0 = 1 - ∑ i : Fin m, α i.succ := by
    have h := hα
    rw [isAffineWeight_iff, Fin.sum_univ_succ] at h
    linarith
  rw [Fin.sum_univ_succ, hα0, sub_smul, one_smul, Finset.sum_smul]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

/-- Unconstrained-difference expansion of `affineComb` for unit-sum weights $\alpha$. -/
theorem affineComb_eq_sub_sum_sub {m : ℕ} (w : Fin (m + 1) → E) {α : Fin (m + 1) → ℝ}
    (hα : IsAffineWeight α) :
    affineComb w α = w 0 - ∑ i : Fin m, α i.succ • (w 0 - w i.succ) :=
  sum_smul_eq_sub_sum_sub w hα

/-- If two unit-sum affine weight vectors produce the same affine combination of $w$ and the
anchored differences $i \mapsto w_0 - w_{i+1}$ are linearly independent over $\mathbb{R}$, then
the weight vectors coincide. -/
theorem eq_of_affineComb_eq_of_linearIndependent {m : ℕ} {w : Fin (m + 1) → E}
    {α₁ α₂ : Fin (m + 1) → ℝ} (hα₁ : IsAffineWeight α₁) (hα₂ : IsAffineWeight α₂)
    (heq : affineComb w α₁ = affineComb w α₂)
    (hLI : LinearIndependent ℝ (fun i : Fin m ↦ w 0 - w i.succ)) : α₁ = α₂ := by
  have hdiff : ∑ i : Fin m, (α₂ i.succ - α₁ i.succ) • (w 0 - w i.succ) = 0 := by
    have hsub : affineComb w α₁ - affineComb w α₂ = 0 := sub_eq_zero.mpr heq
    rw [affineComb_eq_sub_sum_sub w hα₁, affineComb_eq_sub_sum_sub w hα₂] at hsub
    have hrw :
        (w 0 - ∑ i : Fin m, α₁ i.succ • (w 0 - w i.succ)) -
            (w 0 - ∑ i : Fin m, α₂ i.succ • (w 0 - w i.succ)) =
          ∑ i : Fin m, (α₂ i.succ - α₁ i.succ) • (w 0 - w i.succ) := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    exact hrw.symm.trans hsub
  have hcoeff : ∀ i : Fin m, α₂ i.succ - α₁ i.succ = 0 :=
    Fintype.linearIndependent_iff.mp hLI (fun i ↦ α₂ i.succ - α₁ i.succ) hdiff
  have hequiv : affineWeightEquiv m ⟨α₁, hα₁⟩ = affineWeightEquiv m ⟨α₂, hα₂⟩ := by
    ext i
    simp only [affineWeightEquiv_apply]
    linarith [hcoeff i]
  exact congrArg Subtype.val ((affineWeightEquiv m).injective hequiv)

/-- Evaluating `affineComb` on the inverse of `affineWeightEquiv` expresses the affine
combination in unconstrained difference coordinates $w_0 - \sum_i \gamma_i (w_0 - w_{i+1})$. -/
lemma affineComb_symm_affineWeightEquiv {m : ℕ} (w : Fin (m + 1) → E) (γ : Fin m → ℝ) :
    affineComb w ((affineWeightEquiv m).symm γ) =
      w 0 - ∑ i : Fin m, γ i • (w 0 - w i.succ) := by
  rw [affineComb_eq_sub_sum_sub w ((affineWeightEquiv m).symm γ).property]
  simp

/-- At the standard basis weight $\alpha = e_k$ concentrating unit mass at index $k$, `affineComb`
selects $w_k$. -/
@[simp, grind =]
lemma affineComb_single {m : ℕ} (w : Fin (m + 1) → E) (k : Fin (m + 1)) :
    affineComb w (Pi.single k (1 : ℝ)) = w k := by
  simp [affineComb, Pi.single_apply]

/-- At the trivial weight $\alpha = e_0$, `affineComb` selects $w_0$. -/
@[grind =]
lemma affineComb_single_zero {m : ℕ} (w : Fin (m + 1) → E) :
    affineComb w (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) = w 0 :=
  affineComb_single w 0

/-- A unit-sum affine combination of a constant tuple equals that constant vector. -/
lemma affineComb_const {m : ℕ} {w : Fin (m + 1) → E} {v : E} (hw : ∀ j, w j = v)
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) :
    affineComb w α = v := by
  simp_rw [affineComb_def, hw, ← Finset.sum_smul, isAffineWeight_iff.mp hα, one_smul]

/-- Residual decomposition of the damped Anderson step into the affine iterate combination plus
$\beta$ times the affine residual combination. -/
theorem andersonStep_eq_add_smul_residual {m : ℕ} (G : E → E) (u : Fin (m + 1) → E)
    (α : Fin (m + 1) → ℝ) (β : ℝ) :
    andersonStep G u α β =
      affineComb u α + β • affineComb (fun j ↦ andersonResidual G (u j)) α := by
  simp only [andersonStep_def, affineComb_def, andersonResidual_apply, smul_sub,
    Finset.sum_sub_distrib, sub_smul, one_smul]
  abel

/-- Undamped specialization ($\beta = 1$) of `andersonStep`:
$\mathrm{andersonStep}(G, u, \alpha, 1) = \sum_{j=0}^{m} \alpha_j G(u_j)$. -/
@[simp, grind =]
lemma andersonStep_one {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (α : Fin (m + 1) → ℝ) :
    andersonStep G u α 1 = ∑ j : Fin (m + 1), α j • G (u j) := by
  simp [andersonStep]

/-- Undamped `andersonStep` equals `affineComb` applied to $j \mapsto G(u_j)$. -/
lemma andersonStep_one_eq_affineComb {m : ℕ} (G : E → E) (u : Fin (m + 1) → E)
    (α : Fin (m + 1) → ℝ) :
    andersonStep G u α 1 = affineComb (fun j ↦ G (u j)) α := by
  simp [andersonStep, affineComb]

/-- Depth-$0$ ($m = 0$) reduction of the damped Anderson step to relaxed Picard iteration
$\beta G(u_0) + (1 - \beta) u_0$. -/
lemma andersonStep_depth_zero (G : E → E) (u : Fin 1 → E) {α : Fin 1 → ℝ}
    (hα : IsAffineWeight α) (β : ℝ) :
    andersonStep G u α β = β • G (u 0) + (1 - β) • u 0 := by
  have hα0 : α 0 = 1 := by simpa [IsAffineWeight] using hα
  simp [andersonStep, hα0]

/-- Depth-$0$ undamped ($m = 0$, $\beta = 1$) reduction to the standard Picard step $G(u_0)$. -/
lemma andersonStep_depth_zero_one (G : E → E) (u : Fin 1 → E) {α : Fin 1 → ℝ}
    (hα : IsAffineWeight α) :
    andersonStep G u α 1 = G (u 0) := by
  simp [andersonStep_depth_zero G u hα 1]

/-- At the trivial weight $\alpha = e_0$, `andersonStep` reduces to the relaxed Picard step
$\beta G(u_0) + (1 - \beta) u_0$. -/
lemma andersonStep_single_zero {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (β : ℝ) :
    andersonStep G u (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) β =
      β • G (u 0) + (1 - β) • u 0 := by
  simp [andersonStep, Pi.single_apply]

/-- At the trivial weight $\alpha = e_0$ and $\beta = 1$, `andersonStep` reduces to the standard
Picard update $G(u_0)$. -/
lemma andersonStep_single_zero_one {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) :
    andersonStep G u (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) 1 = G (u 0) := by
  simp

/-- Fixed-point preservation: if $G(u^*) = u^*$, every history iterate equals $u^*$, and $\alpha$
is a unit-sum affine weight, then `andersonStep` returns $u^*$ for every damping $\beta$. -/
theorem andersonStep_eq_of_fixedPt {m : ℕ} {G : E → E} {uStar : E} (hG : G uStar = uStar)
    {u : Fin (m + 1) → E} (hu : ∀ j, u j = uStar) {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α)
    (β : ℝ) :
    andersonStep G u α β = uStar := by
  have hw0 : ∀ j, andersonResidual G (u j) = 0 := fun j ↦ by
    rw [andersonResidual_apply, hu j, hG, sub_self]
  rw [andersonStep_eq_add_smul_residual, affineComb_const hu hα,
    affineComb_const hw0 hα, smul_zero, add_zero]

end AndersonStepAndIdentities

section AndersonDifferenceIdentities

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Reverse-triangle lower bound on residual differences:
$\|y - x\|_B - \|G(y) - G(x)\|_B \le \|w(y) - w(x)\|_B$. -/
lemma formNorm_sub_sub_formNorm_le_andersonResidual_sub {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) (G : E → E) (x y : E) :
    formNorm B (y - x) - formNorm B (G y - G x) ≤
      formNorm B (andersonResidual G y - andersonResidual G x) := by
  rw [andersonResidual_sub_andersonResidual, formNorm_sub_comm B (G y - G x) (y - x)]
  exact formNorm_sub_formNorm_le hB (y - x) (G y - G x)

/-- Contraction lower bound on residual differences: if $\|G(y) - G(x)\|_B \le \kappa \|y - x\|_B$,
then $(1 - \kappa) \|y - x\|_B \le \|w(y) - w(x)\|_B$. -/
theorem one_sub_mul_formNorm_sub_le_andersonResidual_sub {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {G : E → E} {x y : E} {κ : ℝ}
    (hκ : formNorm B (G y - G x) ≤ κ * formNorm B (y - x)) :
    (1 - κ) * formNorm B (y - x) ≤ formNorm B (andersonResidual G y - andersonResidual G x) := by
  linarith [formNorm_sub_sub_formNorm_le_andersonResidual_sub hB G x y]

/-- General depth-$m$ undamped step-difference expansion expressing $u_{\mathrm{next}} - v_0$ as
$w(v_0) - \sum_{i=0}^{m-1} \alpha_{i+1} (G(v_0) - G(v_{i+1}))$. -/
theorem andersonStep_one_sub_zero {m : ℕ} (G : E → E) (v : Fin (m + 1) → E)
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) :
    andersonStep G v α 1 - v 0 =
      andersonResidual G (v 0) - ∑ i : Fin m, α i.succ • (G (v 0) - G (v i.succ)) := by
  rw [andersonStep_one, sum_smul_eq_sub_sum_sub (fun j ↦ G (v j)) hα, andersonResidual_apply]
  abel

/-- Weighted difference identity for the undamped Anderson update: the $\alpha$-weighted sum of
$(u_{\mathrm{next}} - v_j)$ equals the affine residual combination $\sum_j \alpha_j w(v_j)$. -/
theorem sum_smul_sub_eq_affineComb_residual {m : ℕ} (G : E → E) (v : Fin (m + 1) → E)
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) :
    ∑ j : Fin (m + 1), α j • (andersonStep G v α 1 - v j) =
      affineComb (fun j ↦ andersonResidual G (v j)) α := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, isAffineWeight_iff.mp hα,
    one_smul, andersonStep_one, affineComb_def, andersonResidual_apply]

/-- General depth-$m$ undamped step-combination identity relating consecutive iterate differences
$(u_{\mathrm{next}} - v_0) + \sum_{i=0}^{m-1} \alpha_{i+1} (v_0 - v_{i+1})$ to the residual
combination $\sum_{j=0}^{m} \alpha_j w(v_j)$. -/
theorem andersonStep_one_sub_add_sum_sub_eq_affineComb_residual {m : ℕ} (G : E → E)
    (v : Fin (m + 1) → E) {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) :
    (andersonStep G v α 1 - v 0) + ∑ i : Fin m, α i.succ • (v 0 - v i.succ) =
      affineComb (fun j ↦ andersonResidual G (v j)) α := by
  have hv := affineComb_eq_sub_sum_sub v hα
  have hstep := andersonStep_eq_add_smul_residual G v α 1
  rw [one_smul, hv] at hstep
  rw [hstep]
  abel

/-- General depth-$m$ damped step-combination identity relating
$(u_{\mathrm{next}} - v_0) + \sum_{i=0}^{m-1} \alpha_{i+1} (v_0 - v_{i+1})$ to
$\beta \sum_{j=0}^{m} \alpha_j w(v_j)$. -/
theorem andersonStep_sub_add_sum_sub_eq_smul_affineComb_residual {m : ℕ} (G : E → E)
    (v : Fin (m + 1) → E) {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) (β : ℝ) :
    (andersonStep G v α β - v 0) + ∑ i : Fin m, α i.succ • (v 0 - v i.succ) =
      β • affineComb (fun j ↦ andersonResidual G (v j)) α := by
  rw [andersonStep_eq_add_smul_residual, affineComb_eq_sub_sum_sub v hα]
  abel

/-- General depth-$m$ damped step-difference expansion from $v_0$. -/
theorem andersonStep_sub_zero {m : ℕ} (G : E → E) (v : Fin (m + 1) → E)
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) (β : ℝ) :
    andersonStep G v α β - v 0 =
      β • andersonResidual G (v 0) -
        ∑ i : Fin m, α i.succ • (β • (G (v 0) - G (v i.succ)) + (1 - β) • (v 0 - v i.succ)) := by
  have hsum :
      ∑ i : Fin m, α i.succ • (β • (G (v 0) - G (v i.succ)) + (1 - β) • (v 0 - v i.succ)) =
        β • ∑ i : Fin m, α i.succ • (G (v 0) - G (v i.succ)) +
          (1 - β) • ∑ i : Fin m, α i.succ • (v 0 - v i.succ) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_add, smul_comm (α i.succ) β, smul_comm (α i.succ) (1 - β)]
  rw [hsum, andersonStep_def, sum_smul_eq_sub_sum_sub (fun j ↦ G (v j)) hα,
    sum_smul_eq_sub_sum_sub v hα, andersonResidual_apply, smul_sub, smul_sub, smul_sub,
    sub_smul, one_smul]
  abel

/-- Depth-$1$ undamped step-difference identity: whenever $\alpha_0 + \alpha_1 = 1$,
$(\alpha_0 G(u_1) + \alpha_1 G(u_0)) - u_1 = w(u_1) - \alpha_1 (G(u_1) - G(u_0))$. -/
theorem smul_add_smul_sub_eq_andersonResidual_sub_smul_sub (G : E → E) (u₁ u₀ : E)
    {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    (α₀ • G u₁ + α₁ • G u₀) - u₁ = andersonResidual G u₁ - α₁ • (G u₁ - G u₀) := by
  have hα0 : α₀ = 1 - α₁ := by linarith
  rw [hα0, sub_smul, one_smul, smul_sub, andersonResidual_apply]
  abel

/-- Depth-$1$ undamped two-step residual combination identity: whenever $\alpha_0 + \alpha_1 = 1$,
$((\alpha_0 G(u_1) + \alpha_1 G(u_0)) - u_1) + \alpha_1 (u_1 - u_0) =
\alpha_0 w(u_1) + \alpha_1 w(u_0)$. -/
theorem smul_add_smul_sub_add_smul_sub_eq_smul_andersonResidual_add (G : E → E) (u₁ u₀ : E)
    {α₀ α₁ : ℝ} (hα : α₀ + α₁ = 1) :
    ((α₀ • G u₁ + α₁ • G u₀) - u₁) + α₁ • (u₁ - u₀) =
      α₀ • andersonResidual G u₁ + α₁ • andersonResidual G u₀ := by
  have hα0 : α₀ = 1 - α₁ := by linarith
  rw [hα0, sub_smul, sub_smul, one_smul, one_smul, smul_sub, andersonResidual_apply,
    andersonResidual_apply, smul_sub, smul_sub]
  abel

/-- Depth-$1$ damped two-step residual combination identity for `andersonStep` on
$(u_1, u_0)$. -/
theorem andersonStep_fin_two_sub_add_smul_sub (G : E → E) (u₁ u₀ : E) {α₀ α₁ : ℝ}
    (hα : α₀ + α₁ = 1) (β : ℝ) :
    (andersonStep G ![u₁, u₀] ![α₀, α₁] β - u₁) + α₁ • (u₁ - u₀) =
      β • (α₀ • andersonResidual G u₁ + α₁ • andersonResidual G u₀) := by
  have hα' : IsAffineWeight ![α₀, α₁] := by
    simpa [IsAffineWeight, Fin.sum_univ_two] using hα
  have h := andersonStep_sub_add_sum_sub_eq_smul_affineComb_residual G ![u₁, u₀] hα' β
  simpa [affineComb, Fin.sum_univ_two] using h

/-- Depth-$1$ damped step-difference expansion for `andersonStep` on
$(u_1, u_0)$. -/
theorem andersonStep_fin_two_sub (G : E → E) (u₁ u₀ : E) {α₀ α₁ : ℝ}
    (hα : α₀ + α₁ = 1) (β : ℝ) :
    andersonStep G ![u₁, u₀] ![α₀, α₁] β - u₁ =
      β • andersonResidual G u₁ -
        α₁ • (β • (G u₁ - G u₀) + (1 - β) • (u₁ - u₀)) := by
  have hα' : IsAffineWeight ![α₀, α₁] := by
    simpa [IsAffineWeight, Fin.sum_univ_two] using hα
  have h := andersonStep_sub_zero G ![u₁, u₀] hα' β
  simpa using h

end AndersonDifferenceIdentities

section AndersonHistoryWindow

/-- Sliding history window $(u_k, u_{k-1}, \dots, u_{k - \min(k, m)})$ of length
$\min(k, m) + 1$ extracted from a trajectory $u : \mathbb{N} \to X$ at step $k$. -/
def andersonWindow {X : Type*} (u : ℕ → X) (m k : ℕ) (j : Fin (min k m + 1)) : X :=
  u (k - j.val)

/-- Explicit function-level formula unfolding `andersonWindow`. -/
lemma andersonWindow_def {X : Type*} (u : ℕ → X) (m k : ℕ) :
    andersonWindow u m k = fun j : Fin (min k m + 1) ↦ u (k - j.val) :=
  rfl

/-- Pointwise evaluation formula for `andersonWindow` at index $j$. -/
@[simp, grind =]
lemma andersonWindow_apply {X : Type*} (u : ℕ → X) (m k : ℕ) (j : Fin (min k m + 1)) :
    andersonWindow u m k j = u (k - j.val) :=
  rfl

end AndersonHistoryWindow
