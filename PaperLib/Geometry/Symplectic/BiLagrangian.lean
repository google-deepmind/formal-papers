module

public import PaperLib.Geometry.Symplectic.LibermannFoliation

import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Lagrangian Foliations and Bi-Lagrangian Structures

Under standard Lean axioms, this module develops Lagrangian foliations and bi-Lagrangian
structures on symplectic manifolds:

1. **Lagrangian foliations**: `SymplecticGeometry.IsLagrangianFoliation` requires
   `F.distribution x` to be a Lagrangian subspace of `(TangentSpace I x, hσ.symplecticFormAt x)` at
   every point `x`. On a nonempty finite-dimensional manifold, any Lagrangian foliation of rank `k`
   satisfies `2 * k = Module.finrank ℝ E`
   (`SymplecticGeometry.IsLagrangianFoliation.two_mul_finrank`), and every Lagrangian foliation is
   automatically Libermann (`SymplecticGeometry.IsLagrangianFoliation.isLibermannFoliation`).
2. **Bi-Lagrangian structures**: `SymplecticGeometry.IsBiLagrangian` packages two transverse
   Lagrangian foliations `(F₁, F₂)` whose distributions split `TangentSpace I x` at every point,
   forcing equal ranks `k₁ = k₂` and `2 * k₁ = Module.finrank ℝ E`
   (`SymplecticGeometry.IsBiLagrangian.finrank_eq`).
3. **Concrete witnesses**: On `(ℝ × ℝ, stdSymplecticForm.constSmooth)`, the horizontal and
   vertical foliations form an `IsBiLagrangian` pair, while the rank-zero foliation on `ℝ × ℝ`,
   the constant rank-one line foliation on `(ℝ × ℝ) × (ℝ × ℝ)`, and
   `SymplecticGeometry.nonLibermannRankOneFoliation` fail to be Lagrangian.

## Main declarations

* `SymplecticGeometry.IsLagrangianFoliation`
* `SymplecticGeometry.IsLagrangianFoliation.two_mul_finrank`
* `SymplecticGeometry.IsLagrangianFoliation.isLibermannFoliation`
* `SymplecticGeometry.IsBiLagrangian`
* `SymplecticGeometry.IsBiLagrangian.finrank_eq`
* `SymplecticGeometry.IsBiLagrangian.of_isIsotropic_of_isCompl`
* `SymplecticGeometry.horizontalProdFoliation`, `SymplecticGeometry.verticalProdFoliation`
* `SymplecticGeometry.isBiLagrangian_horizontal_vertical_prod`
* `SymplecticGeometry.not_isLagrangianFoliation_bot_prod_real`
* `SymplecticGeometry.not_isLagrangianFoliation_rank_one_line`
* `SymplecticGeometry.not_isLagrangianFoliation_nonLibermannRankOneFoliation`

## References

* P. Libermann, *Problèmes d'équivalence et géométrie symplectique*, Astérisque 107–108 (1983),
  43–68.
* P. Libermann, C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, Reidel, 1987,
  Chapter III.
* Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand
  Djiadeu Ngaha, Nozah Mba Frankel, *Geometric Dissipation Structures and the Koszul Form*,
  arXiv:2609.30976 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Module Set TauCeti TauCeti.SmoothTwoForm
open scoped ContDiff Manifold

namespace SymplecticGeometry

/-! ### 1. Lagrangian foliations -/

section Lagrangian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A foliation `F` on `(M, σ)` is a **Lagrangian foliation** if at every point `x : M`, its
tangent space `F.distribution x` is a Lagrangian subspace of
`(TangentSpace I x, hσ.symplecticFormAt x)`. -/
def IsLagrangianFoliation {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) : Prop :=
  ∀ x : M, (hσ.symplecticFormAt x).IsLagrangian (F.distribution x)

/-- Definitional unfolding of `SymplecticGeometry.IsLagrangianFoliation`. -/
theorem isLagrangianFoliation_def {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) :
    IsLagrangianFoliation hσ F =
      ∀ x : M, (hσ.symplecticFormAt x).IsLagrangian (F.distribution x) := by
  rfl

/-- Pointwise characterization of a Lagrangian foliation via `distributionOrthogonal`. -/
theorem isLagrangianFoliation_iff_forall {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) :
    IsLagrangianFoliation hσ F ↔
      ∀ x : M, hσ.distributionOrthogonal F.distribution x = F.distribution x := by
  simp only [IsLagrangianFoliation, SymplecticForm.isLagrangian_iff,
    SymplecticForm.isIsotropic_iff_le, SymplecticForm.isCoisotropic_iff_le,
    IsNondegenerate.distributionOrthogonal_def, le_antisymm_iff, and_comm]

/-- A foliation is Lagrangian if and only if its symplectic orthogonal distribution equals itself
everywhere. -/
theorem isLagrangianFoliation_iff {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (F : Foliation I n M k) :
    IsLagrangianFoliation hσ F ↔ hσ.distributionOrthogonal F.distribution = F.distribution := by
  rw [isLagrangianFoliation_iff_forall, funext_iff]

/-- The symplectic orthogonal distribution of a Lagrangian foliation equals its tangent
distribution. -/
theorem IsLagrangianFoliation.distributionOrthogonal_eq {n : ℕ∞ω} [IsManifold I (n + 1) M]
    {k : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F : Foliation I n M k}
    (hF : IsLagrangianFoliation hσ F) :
    hσ.distributionOrthogonal F.distribution = F.distribution :=
  (isLagrangianFoliation_iff hσ F).1 hF

/-- Every fiber of a Lagrangian foliation is isotropic. -/
theorem IsLagrangianFoliation.isIsotropic {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F : Foliation I n M k}
    (hF : IsLagrangianFoliation hσ F) (x : M) :
    (hσ.symplecticFormAt x).IsIsotropic (F.distribution x) :=
  (hF x).isIsotropic

/-- Every fiber of a Lagrangian foliation is coisotropic. -/
theorem IsLagrangianFoliation.isCoisotropic {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F : Foliation I n M k}
    (hF : IsLagrangianFoliation hσ F) (x : M) :
    (hσ.symplecticFormAt x).IsCoisotropic (F.distribution x) :=
  (hF x).isCoisotropic

/-- The two-form `σ` vanishes on pairs of tangent vectors to a Lagrangian foliation. -/
theorem IsLagrangianFoliation.eval₂_eq_zero {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F : Foliation I n M k}
    (hF : IsLagrangianFoliation hσ F) {x : M} {v w : TangentSpace I x}
    (hv : v ∈ F.distribution x) (hw : w ∈ F.distribution x) :
    SmoothBundleForm.eval₂ σ x v w = 0 := by
  rw [← hσ.symplecticFormAt_apply]
  exact (hF x).symplecticForm_apply_eq_zero hv hw

/-- **Dimension of a Lagrangian foliation.** On a nonempty manifold modelled on a finite-dimensional
space `E`, every Lagrangian foliation of rank `k` satisfies `2 * k = Module.finrank ℝ E`. -/
theorem IsLagrangianFoliation.two_mul_finrank [Nonempty M] [FiniteDimensional ℝ E]
    {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ} {σ : SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {F : Foliation I n M k} (hF : IsLagrangianFoliation hσ F) :
    2 * k = Module.finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h := (hF x).two_mul_finrank
  rw [F.finrank_distribution x, finrank_tangentSpace] at h
  exact h

/-- **Every Lagrangian foliation is Libermann.** Since `(F_x)^σ = F_x`, involutivity of `F`
immediately gives involutivity of `F^σ`. -/
theorem IsLagrangianFoliation.isLibermannFoliation {n : ℕ∞ω} [IsManifold I (n + 1) M] {k : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F : Foliation I n M k}
    (hF : IsLagrangianFoliation hσ F) :
    IsLibermannFoliation hσ F := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [isLibermannFoliation_iff_isInvolutiveDistribution, hF.distributionOrthogonal_eq]
  exact F.isInvolutiveDistribution

end Lagrangian

/-! ### 2. Bi-Lagrangian structures -/

section BiLagrangian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **bi-Lagrangian structure** on `(M, σ)` consists of two foliations `F₁` and `F₂` that are
both Lagrangian for `σ` and whose tangent distributions are complementary at every point. -/
@[ext]
structure IsBiLagrangian {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M]
    {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (F₁ : Foliation I n₁ M k₁) (F₂ : Foliation I n₂ M k₂) : Prop where
  /-- The first foliation is Lagrangian. -/
  isLagrangian₁ : IsLagrangianFoliation hσ F₁
  /-- The second foliation is Lagrangian. -/
  isLagrangian₂ : IsLagrangianFoliation hσ F₂
  /-- The tangent distributions of the two foliations split each tangent space. -/
  isCompl : ∀ x : M, IsCompl (F₁.distribution x) (F₂.distribution x)

/-- Characterization of `SymplecticGeometry.IsBiLagrangian`. -/
theorem isBiLagrangian_iff {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M]
    {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (F₁ : Foliation I n₁ M k₁) (F₂ : Foliation I n₂ M k₂) :
    IsBiLagrangian hσ F₁ F₂ ↔
      IsLagrangianFoliation hσ F₁ ∧ IsLagrangianFoliation hσ F₂ ∧
        ∀ x : M, IsCompl (F₁.distribution x) (F₂.distribution x) :=
  ⟨fun h ↦ ⟨h.isLagrangian₁, h.isLagrangian₂, h.isCompl⟩, fun ⟨h₁, h₂, hc⟩ ↦ ⟨h₁, h₂, hc⟩⟩

/-- Swapping the two foliations of a bi-Lagrangian structure yields a bi-Lagrangian structure. -/
theorem IsBiLagrangian.symm {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M]
    {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : Foliation I n₁ M k₁} {F₂ : Foliation I n₂ M k₂} (h : IsBiLagrangian hσ F₁ F₂) :
    IsBiLagrangian hσ F₂ F₁ :=
  ⟨h.isLagrangian₂, h.isLagrangian₁, fun x ↦ (h.isCompl x).symm⟩

/-- The first foliation of a bi-Lagrangian pair is Libermann. -/
theorem IsBiLagrangian.isLibermannFoliation₁ {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M]
    [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : Foliation I n₁ M k₁} {F₂ : Foliation I n₂ M k₂} (h : IsBiLagrangian hσ F₁ F₂) :
    IsLibermannFoliation hσ F₁ :=
  h.isLagrangian₁.isLibermannFoliation

/-- The second foliation of a bi-Lagrangian pair is Libermann. -/
theorem IsBiLagrangian.isLibermannFoliation₂ {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M]
    [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : Foliation I n₁ M k₁} {F₂ : Foliation I n₂ M k₂} (h : IsBiLagrangian hσ F₁ F₂) :
    IsLibermannFoliation hσ F₂ :=
  h.isLagrangian₂.isLibermannFoliation

/-- **Rank equality for bi-Lagrangian structures.** On a nonempty manifold modelled on a
finite-dimensional space `E`, any bi-Lagrangian pair `(F₁, F₂)` has equal leaf dimensions
`k₁ = k₂` and satisfies `2 * k₁ = Module.finrank ℝ E`. -/
theorem IsBiLagrangian.finrank_eq [Nonempty M] [FiniteDimensional ℝ E]
    {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M]
    {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F₁ : Foliation I n₁ M k₁} {F₂ : Foliation I n₂ M k₂} (h : IsBiLagrangian hσ F₁ F₂) :
    k₁ = k₂ ∧ 2 * k₁ = Module.finrank ℝ E := by
  have h₁ := h.isLagrangian₁.two_mul_finrank
  have h₂ := h.isLagrangian₂.two_mul_finrank
  omega

/-- Two complementary pointwise-isotropic foliations on a manifold modelled on a
finite-dimensional space automatically form a bi-Lagrangian structure. -/
theorem IsBiLagrangian.of_isIsotropic_of_isCompl [FiniteDimensional ℝ E]
    {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M]
    {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (F₁ : Foliation I n₁ M k₁) (F₂ : Foliation I n₂ M k₂)
    (hiso₁ : ∀ x, (hσ.symplecticFormAt x).IsIsotropic (F₁.distribution x))
    (hiso₂ : ∀ x, (hσ.symplecticFormAt x).IsIsotropic (F₂.distribution x))
    (hcompl : ∀ x, IsCompl (F₁.distribution x) (F₂.distribution x)) :
    IsBiLagrangian hσ F₁ F₂ := by
  have hdim1 : ∀ x : M, 2 * finrank ℝ (F₁.distribution x) = finrank ℝ (TangentSpace I x) := by
    intro x
    have hsum := Submodule.finrank_add_eq_of_isCompl (hcompl x)
    have hle₁ := (hiso₁ x).two_mul_finrank_le
    have hle₂ := (hiso₂ x).two_mul_finrank_le
    omega
  have hdim2 : ∀ x : M, 2 * finrank ℝ (F₂.distribution x) = finrank ℝ (TangentSpace I x) := by
    intro x
    have hsum := Submodule.finrank_add_eq_of_isCompl (hcompl x)
    have hle₁ := (hiso₁ x).two_mul_finrank_le
    have hle₂ := (hiso₂ x).two_mul_finrank_le
    omega
  exact ⟨fun x ↦ (hiso₁ x).isLagrangian_of_finrank (hdim1 x),
    fun x ↦ (hiso₂ x).isLagrangian_of_finrank (hdim2 x), hcompl⟩

end BiLagrangian

/-! ### 3. Concrete witnesses on `ℝ × ℝ` and `(ℝ × ℝ) × (ℝ × ℝ)` -/

section Witnesses

/-- The horizontal foliation of `ℝ × ℝ` by lines `ℝ × {y}`, defined by `Submodule.prod ⊤ ⊥`. -/
def horizontalProdFoliation :
    Foliation 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (finrank ℝ ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ))) :=
  Foliation.ofSubmodule (((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) : Submodule ℝ (ℝ × ℝ))
    (by simp)

/-- The vertical foliation of `ℝ × ℝ` by lines `{x} × ℝ`, defined by `Submodule.prod ⊥ ⊤`. -/
def verticalProdFoliation :
    Foliation 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (finrank ℝ ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ))) :=
  Foliation.ofSubmodule (((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) : Submodule ℝ (ℝ × ℝ))
    (by simp)

/-- The tangent distribution of `horizontalProdFoliation` is `⊤ × ⊥` at every point. -/
@[simp]
theorem horizontalProdFoliation_distribution (x : ℝ × ℝ) :
    horizontalProdFoliation.distribution x =
      ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) :=
  Foliation.ofSubmodule_distribution _ _ x

/-- The tangent distribution of `verticalProdFoliation` is `⊥ × ⊤` at every point. -/
@[simp]
theorem verticalProdFoliation_distribution (x : ℝ × ℝ) :
    verticalProdFoliation.distribution x =
      ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) :=
  Foliation.ofSubmodule_distribution _ _ x

/-- The horizontal foliation of `ℝ × ℝ` has rank `1`. -/
theorem finrank_prod_top_bot_real :
    finrank ℝ ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)) = 1 := by
  rw [(Submodule.prodEquiv (⊤ : Submodule ℝ ℝ) (⊥ : Submodule ℝ ℝ)).finrank_eq,
    Module.finrank_prod, finrank_top, finrank_bot, finrank_self, add_zero]

/-- The vertical foliation of `ℝ × ℝ` has rank `1`. -/
theorem finrank_prod_bot_top_real :
    finrank ℝ ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) = 1 := by
  rw [(Submodule.prodEquiv (⊥ : Submodule ℝ ℝ) (⊤ : Submodule ℝ ℝ)).finrank_eq,
    Module.finrank_prod, finrank_bot, finrank_top, finrank_self, zero_add]

/-- The horizontal foliation on `ℝ × ℝ` is Lagrangian for `stdSymplecticForm.constSmooth`. -/
theorem isLagrangianFoliation_horizontalProdFoliation :
    IsLagrangianFoliation
      (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
      horizontalProdFoliation := by
  intro x
  rw [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt, horizontalProdFoliation,
    Foliation.ofSubmodule_distribution]
  exact SymplecticForm.isLagrangian_prod_top_bot

/-- The vertical foliation on `ℝ × ℝ` is Lagrangian for `stdSymplecticForm.constSmooth`. -/
theorem isLagrangianFoliation_verticalProdFoliation :
    IsLagrangianFoliation
      (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
      verticalProdFoliation := by
  intro x
  rw [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt, verticalProdFoliation,
    Foliation.ofSubmodule_distribution]
  exact SymplecticForm.isLagrangian_prod_bot_top

/-- The horizontal and vertical foliations on `ℝ × ℝ` form a bi-Lagrangian pair for
`stdSymplecticForm.constSmooth`. -/
theorem isBiLagrangian_horizontal_vertical_prod :
    IsBiLagrangian
      (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
      horizontalProdFoliation verticalProdFoliation := by
  refine ⟨isLagrangianFoliation_horizontalProdFoliation,
    isLagrangianFoliation_verticalProdFoliation, fun x ↦ ?_⟩
  have hcompl : IsCompl ((⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ))
      ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.prod_inf_prod,
      Submodule.prod_sup_prod]
    simp
  rw [horizontalProdFoliation, verticalProdFoliation,
    Foliation.ofSubmodule_distribution, Foliation.ofSubmodule_distribution]
  exact hcompl

/-- Both the horizontal and vertical foliations on `ℝ × ℝ` are Libermann foliations. -/
theorem isLibermannFoliation_horizontalProdFoliation :
    IsLibermannFoliation
      (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
      horizontalProdFoliation :=
  isLagrangianFoliation_horizontalProdFoliation.isLibermannFoliation

/-- The vertical foliation on `ℝ × ℝ` is a Libermann foliation. -/
theorem isLibermannFoliation_verticalProdFoliation :
    IsLibermannFoliation
      (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
      verticalProdFoliation :=
  isLagrangianFoliation_verticalProdFoliation.isLibermannFoliation

/-- The second coordinate projection `Prod.snd` is leafwise constant along
`horizontalProdFoliation`. -/
theorem isLeafwiseConstant_snd_horizontalProdFoliation :
    horizontalProdFoliation.IsLeafwiseConstant (Prod.snd : ℝ × ℝ → ℝ) := by
  rw [TauCeti.Foliation.isLeafwiseConstant_def]
  intro x v hv
  rw [horizontalProdFoliation, Foliation.ofSubmodule_distribution] at hv
  let v' : ℝ × ℝ := v
  have hv' : v' ∈ (⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ) := hv
  rw [Submodule.mem_prod, Submodule.mem_bot] at hv'
  rw [mvfderiv_eq_fderiv_apply, fderiv_snd]
  exact hv'.2

/-- The rank-zero foliation on `ℝ × ℝ` is not Lagrangian for `stdSymplecticForm.constSmooth`. -/
theorem not_isLagrangianFoliation_bot_prod_real :
    ¬ IsLagrangianFoliation
        (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
        (Foliation.ofSubmodule (⊥ : Submodule ℝ (ℝ × ℝ)) (n := ∞) (by simp)) := by
  intro hL
  have hdim := hL.two_mul_finrank
  simp at hdim

/-- **Negative witness (non-Lagrangian rank-one foliation).** On `(ℝ × ℝ) × (ℝ × ℝ)` equipped with
`(stdSymplecticForm.prod stdSymplecticForm).constSmooth`, the rank-one foliation by translates of
`ℝ ∙ ((1, 0), (0, 0))` is not Lagrangian, since `2 * 1 ≠ 4`. -/
theorem not_isLagrangianFoliation_rank_one_line :
    let L : Submodule ℝ ((ℝ × ℝ) × (ℝ × ℝ)) := ℝ ∙ (((1, 0), (0, 0)) : (ℝ × ℝ) × (ℝ × ℝ))
    let omegaProd := (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))
    ¬ IsLagrangianFoliation
        (SymplecticForm.isSymplectic_constSmooth omegaProd).isNondegenerate
        (Foliation.ofSubmodule L (n := ∞) (by simp)) := by
  intro L omegaProd hL
  have hdim := hL.two_mul_finrank
  have hne : (((1, 0), (0, 0)) : (ℝ × ℝ) × (ℝ × ℝ)) ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun v : (ℝ × ℝ) × (ℝ × ℝ) ↦ v.1.1) h)
  have hLdim : finrank ℝ L = 1 := finrank_span_singleton hne
  rw [hLdim] at hdim
  norm_num at hdim

/-- `nonLibermannRankOneFoliation` is also not a Lagrangian foliation. -/
theorem not_isLagrangianFoliation_nonLibermannRankOneFoliation :
    let omegaProd := (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))
    ¬ IsLagrangianFoliation
        (SymplecticForm.isSymplectic_constSmooth omegaProd).isNondegenerate
        nonLibermannRankOneFoliation := by
  intro omegaProd hL
  exact not_isLibermannFoliation_nonLibermannRankOneFoliation hL.isLibermannFoliation

end Witnesses

end SymplecticGeometry
