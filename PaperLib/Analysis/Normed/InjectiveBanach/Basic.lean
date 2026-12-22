module

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Quantitative Injectivity, Universal `ℓ_∞` Embeddings, and Minimal Projections

This module develops the foundational theory of quantitatively injective Banach spaces, the
universal isometric embedding into `ℓ_∞(B_{X^*}, 𝕜)`, and minimal endomorphism projections onto
complemented subspaces.

For a scalar field `𝕜` and constant `μ ≥ 1`, a normed `𝕜`-space `X : Type v` is **`μ`-injective**
(`PaperLib.NormedSpace.IsLambdaInjective 𝕜 μ X`) if `X` is complete (`CompleteSpace X`) and for
every complete normed `𝕜`-space `F : Type (max u v)`, every complete subspace `E ⊆ F`, and every
continuous linear operator `T : E →L[𝕜] X`, there exists a continuous linear extension
`T' : F →L[𝕜] X` with `‖T'‖ ≤ μ * ‖T‖`. A space is **`(μ+)`-injective**
(`PaperLib.NormedSpace.IsLambdaPlusInjective 𝕜 μ X`) if `1 ≤ μ` and `X` is `(μ + ε)`-injective
for every `ε > 0`.

Over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), coordinatewise Hahn–Banach extension shows that `ℓ_∞(I, 𝕜)`
(`lp (fun _ : I ↦ 𝕜) ∞`) satisfies exact norm-preserving extension from arbitrary subspaces of
arbitrary seminormed spaces, and in particular is `1`-injective. Combining this with the canonical
linear isometric evaluation embedding `PaperLib.NormedSpace.toLpInftyUnitBall` of `X` into
`ℓ_∞(B_{X^*}, 𝕜)` (which lives in `Type (max u v)`) characterizes `μ`-injectivity of any Banach
space `X` via norm-`≤ μ` retractions from `1`-injective superspaces and upgrades the extension
property to arbitrary subspaces of seminormed spaces in any universe `Type w`.

In `namespace PaperLib.Submodule`, we model the set `𝒫(X, Y)` of bounded linear endomorphism
projections onto `Y ⊆ X` as `PaperLib.Submodule.projectionsOnto`, relate its operator-norm infimum
to `Submodule.relativeProjectionConstant`, define minimal projections
(`PaperLib.Submodule.IsMinimalProjection`), and prove invariance of `projectionsOnto`, minimal
projections, and projection-norm infima under conjugation by linear isometric equivalences
(`PaperLib.LinearIsometryEquiv.conjContinuousLinearMap`).

## Main declarations

- `PaperLib.NormedSpace.IsLambdaInjective`, `PaperLib.NormedSpace.IsLambdaPlusInjective`:
  quantitative `μ`-injectivity and `(μ+)`-injectivity of Banach spaces, with completeness,
  monotonicity, and same- and cross-universe isometric invariance
  (`PaperLib.NormedSpace.IsLambdaInjective.completeSpace`,
  `PaperLib.NormedSpace.IsLambdaPlusInjective.completeSpace`,
  `PaperLib.LinearIsometryEquiv.isLambdaInjective_iff`,
  `PaperLib.LinearIsometryEquiv.isLambdaInjective_iff_rclike`).
- `PaperLib.NormedSpace.exists_extension_lp_infty`,
  `PaperLib.NormedSpace.isLambdaInjective_lp_infty`: norm-preserving coordinatewise Hahn–Banach
  extension into `lp (fun _ : I ↦ 𝕜) ∞` and `1`-injectivity of `ℓ_∞(I, 𝕜)`.
- `PaperLib.NormedSpace.toLpInftyUnitBall`: canonical linear isometric embedding
  `X →ₗᵢ[𝕜] lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ∞`.
- `PaperLib.NormedSpace.IsLambdaInjective.exists_retraction_toLpInftyUnitBall`,
  `PaperLib.NormedSpace.IsLambdaInjective.exists_extension`,
  `PaperLib.NormedSpace.IsLambdaInjective.exists_extension_of_linearIsometry`: norm-`≤ μ`
  retraction from `ℓ_∞(B_{X^*}, 𝕜)` and arbitrary-universe operator extension for `μ`-injective
  Banach targets.
- `PaperLib.NormedSpace.isLambdaInjective_of_retraction`,
  `PaperLib.NormedSpace.isLambdaInjective_iff_exists_retraction`,
  `PaperLib.NormedSpace.IsLambdaInjective.prod`,
  `PaperLib.NormedSpace.IsLambdaPlusInjective.prod`,
  `PaperLib.NormedSpace.IsLambdaPlusInjective.of_one_left_prod`,
  `PaperLib.NormedSpace.exists_nontrivial_not_isLambdaInjective_one`: retraction characterization,
  `ℓ_∞` binary product stability for `μ`- and `(μ+)`-injectivity, and a nontrivial complete
  non-`1`-injective subspace witness in `ℓ_1^3(ℝ)`.
- `PaperLib.Submodule.projectionsOnto`, `PaperLib.Submodule.IsMinimalProjection`: endomorphism
  projections `𝒫(X, Y)` and minimal projections onto `Y`, bridged to
  `Submodule.relativeProjectionConstant` and `PaperLib.NormedSpace.IsLambdaInjective`.
- `PaperLib.LinearIsometryEquiv.conjContinuousLinearMap`,
  `PaperLib.Submodule.mem_projectionsOnto_iff_conjContinuousLinearMap`,
  `PaperLib.Submodule.isMinimalProjection_iff_conjContinuousLinearMap`,
  `PaperLib.Submodule.exists_isMinimalProjection_iff_map`,
  `PaperLib.Submodule.sInf_norm_projectionsOnto_map`: isometric conjugation of continuous linear
  endomorphisms and transport of minimal projections.

## References

* Tomasz Kania, Grzegorz Lewicki, *A forgotten theorem of Pe{\l}czy\'nski:
  $(\lambda+)$-injective spaces need not be $\lambda$-injective -- the case $\lambda\in (1,2]$*,
  arXiv:2201.07837 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped ENNReal NNReal

universe u v w

namespace PaperLib

/-! ### Quantitative `μ`-injectivity and `(μ+)`-injectivity -/

namespace NormedSpace

section Defs

variable (𝕜 : Type u) [NontriviallyNormedField 𝕜] (μ : ℝ)
  (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A normed `𝕜`-space `X : Type v` is **`μ`-injective** (`IsLambdaInjective 𝕜 μ X`) if `1 ≤ μ`,
`X` is complete (`CompleteSpace X`), and every continuous `𝕜`-linear operator `T : E →L[𝕜] X`
defined on a complete subspace `E` of a complete normed `𝕜`-space `F : Type (max u v)` admits a
continuous `𝕜`-linear extension `T' : F →L[𝕜] X` with `‖T'‖ ≤ μ * ‖T‖`. -/
def IsLambdaInjective : Prop :=
  1 ≤ μ ∧ CompleteSpace X ∧
    ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      (E : Submodule 𝕜 F) [CompleteSpace E] (T : E →L[𝕜] X),
      ∃ T' : F →L[𝕜] X, (∀ y : E, T' y = T y) ∧ ‖T'‖ ≤ μ * ‖T‖

/-- Defining equation for `PaperLib.NormedSpace.IsLambdaInjective`. -/
theorem isLambdaInjective_def :
    IsLambdaInjective 𝕜 μ X =
      (1 ≤ μ ∧ CompleteSpace X ∧
        ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
          (E : Submodule 𝕜 F) [CompleteSpace E] (T : E →L[𝕜] X),
          ∃ T' : F →L[𝕜] X, (∀ y : E, T' y = T y) ∧ ‖T'‖ ≤ μ * ‖T‖) :=
  (rfl)

/-- A normed `𝕜`-space `X : Type v` is **`(μ+)`-injective** (`IsLambdaPlusInjective 𝕜 μ X`) if
`1 ≤ μ` and `X` is `(μ + ε)`-injective for every `ε > 0`. -/
def IsLambdaPlusInjective : Prop :=
  1 ≤ μ ∧ ∀ ε : ℝ, 0 < ε → IsLambdaInjective 𝕜 (μ + ε) X

/-- Defining equation for `PaperLib.NormedSpace.IsLambdaPlusInjective`. -/
theorem isLambdaPlusInjective_def :
    IsLambdaPlusInjective 𝕜 μ X =
      (1 ≤ μ ∧ ∀ ε : ℝ, 0 < ε → IsLambdaInjective 𝕜 (μ + ε) X) :=
  (rfl)

end Defs

section Basic

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {μ μ₁ μ₂ : ℝ}
  {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Defining logical equivalence for `PaperLib.NormedSpace.IsLambdaInjective`. -/
@[grind =]
theorem isLambdaInjective_iff :
    IsLambdaInjective 𝕜 μ X ↔
      1 ≤ μ ∧ CompleteSpace X ∧
        ∀ (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
          (E : Submodule 𝕜 F) [CompleteSpace E] (T : E →L[𝕜] X),
          ∃ T' : F →L[𝕜] X, (∀ y : E, T' y = T y) ∧ ‖T'‖ ≤ μ * ‖T‖ :=
  Iff.rfl

/-- Every `μ`-injective normed space has injectivity constant `1 ≤ μ`. -/
theorem IsLambdaInjective.one_le (h : IsLambdaInjective 𝕜 μ X) : 1 ≤ μ :=
  h.1

/-- Every `μ`-injective normed space is complete. -/
theorem IsLambdaInjective.completeSpace (h : IsLambdaInjective 𝕜 μ X) : CompleteSpace X :=
  h.2.1

/-- Monotonicity of `IsLambdaInjective` in the constant `μ`. -/
theorem IsLambdaInjective.mono (hμ : μ₁ ≤ μ₂) (h : IsLambdaInjective 𝕜 μ₁ X) :
    IsLambdaInjective 𝕜 μ₂ X := by
  refine ⟨h.1.trans hμ, h.2.1, fun F _ _ _ E _ T ↦ ?_⟩
  obtain ⟨T', hT'ext, hT'norm⟩ := h.2.2 F E T
  exact ⟨T', hT'ext, hT'norm.trans (mul_le_mul_of_nonneg_right hμ (norm_nonneg T))⟩

/-- Defining logical equivalence for `PaperLib.NormedSpace.IsLambdaPlusInjective`. -/
@[grind =]
theorem isLambdaPlusInjective_iff :
    IsLambdaPlusInjective 𝕜 μ X ↔
      1 ≤ μ ∧ ∀ ε : ℝ, 0 < ε → IsLambdaInjective 𝕜 (μ + ε) X :=
  Iff.rfl

/-- Under `1 ≤ μ`, `(μ+)`-injectivity reduces to `(μ + ε)`-injectivity for all `ε > 0`. -/
theorem isLambdaPlusInjective_iff_of_one_le (hμ : 1 ≤ μ) :
    IsLambdaPlusInjective 𝕜 μ X ↔ ∀ ε : ℝ, 0 < ε → IsLambdaInjective 𝕜 (μ + ε) X :=
  ⟨And.right, fun h ↦ ⟨hμ, h⟩⟩

/-- Every `(μ+)`-injective normed space satisfies `1 ≤ μ`. -/
theorem IsLambdaPlusInjective.one_le (h : IsLambdaPlusInjective 𝕜 μ X) : 1 ≤ μ :=
  h.1

/-- Every `(μ+)`-injective normed space is complete. -/
theorem IsLambdaPlusInjective.completeSpace (h : IsLambdaPlusInjective 𝕜 μ X) : CompleteSpace X :=
  (h.2 1 zero_lt_one).completeSpace

/-- Every `μ`-injective normed space is `(μ+)`-injective. -/
theorem IsLambdaInjective.isLambdaPlusInjective (h : IsLambdaInjective 𝕜 μ X) :
    IsLambdaPlusInjective 𝕜 μ X :=
  ⟨h.one_le, fun _ hε ↦ h.mono (by linarith)⟩

/-- Monotonicity of `IsLambdaPlusInjective` in the constant `μ`. -/
theorem IsLambdaPlusInjective.mono (hμ : μ₁ ≤ μ₂) (h : IsLambdaPlusInjective 𝕜 μ₁ X) :
    IsLambdaPlusInjective 𝕜 μ₂ X :=
  ⟨h.one_le.trans hμ, fun ε hε ↦ (h.2 ε hε).mono (by linarith)⟩

end Basic

end NormedSpace

namespace LinearIsometryEquiv

section SameUniverse

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {μ : ℝ}
  {X Y : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma isLambdaInjective_imp (e : X ≃ₗᵢ[𝕜] Y)
    (hX : NormedSpace.IsLambdaInjective 𝕜 μ X) :
    NormedSpace.IsLambdaInjective 𝕜 μ Y := by
  have hY : CompleteSpace Y :=
    (completeSpace_congr (e := e.symm.toEquiv) e.symm.isometry.isUniformEmbedding).2 hX.2.1
  refine ⟨hX.one_le, hY, fun F _ _ _ E _ T ↦ ?_⟩
  let T₀ : E →L[𝕜] X := e.symm.toLinearIsometry.toContinuousLinearMap.comp T
  have hT₀_le : ‖T₀‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ by
      simpa [T₀] using T.le_opNorm y
  obtain ⟨S, hSext, hSnorm⟩ := hX.2.2 F E T₀
  let T' : F →L[𝕜] Y := e.toLinearIsometry.toContinuousLinearMap.comp S
  refine ⟨T', fun y ↦ ?_, ?_⟩
  · change e (S y) = T y
    rw [hSext y]
    exact e.apply_symm_apply (T y)
  · have hT'_le : ‖T'‖ ≤ ‖S‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun z ↦ by
        simpa [T'] using S.le_opNorm z
    have hμ0 : 0 ≤ μ := zero_le_one.trans hX.one_le
    exact hT'_le.trans (hSnorm.trans (mul_le_mul_of_nonneg_left hT₀_le hμ0))

/-- Same-universe linear isometric invariance of `PaperLib.NormedSpace.IsLambdaInjective`. -/
theorem isLambdaInjective_iff (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.IsLambdaInjective 𝕜 μ X ↔ NormedSpace.IsLambdaInjective 𝕜 μ Y :=
  ⟨isLambdaInjective_imp e, isLambdaInjective_imp e.symm⟩

/-- Same-universe linear isometric invariance of `PaperLib.NormedSpace.IsLambdaPlusInjective`. -/
theorem isLambdaPlusInjective_iff (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.IsLambdaPlusInjective 𝕜 μ X ↔ NormedSpace.IsLambdaPlusInjective 𝕜 μ Y := by
  simp only [NormedSpace.isLambdaPlusInjective_iff, isLambdaInjective_iff e]

end SameUniverse

end LinearIsometryEquiv

/-! ### `1`-injectivity of `ℓ_∞(I, 𝕜)`, universal `ℓ_∞(B_{X^*})` embedding, and extensions -/

namespace NormedSpace

section LpInfty

/-- **Metric extension property (`1`-injectivity) of `ℓ_∞(I, 𝕜)` across arbitrary universes.**
For every scalar field `𝕜` with `[RCLike 𝕜]`, index type `I`, seminormed `𝕜`-space `F`, subspace
`E ⊆ F`, and continuous `𝕜`-linear operator `T : E →L[𝕜] lp (fun _ : I ↦ 𝕜) ∞`, there exists a
continuous `𝕜`-linear extension `T' : F →L[𝕜] lp (fun _ : I ↦ 𝕜) ∞` preserving the operator norm
(`‖T'‖ = ‖T‖`). -/
theorem exists_extension_lp_infty {𝕜 : Type u} [RCLike 𝕜] {I : Type*} {F : Type w}
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (E : Submodule 𝕜 F)
    (T : E →L[𝕜] lp (fun _ : I ↦ 𝕜) ∞) :
    ∃ T' : F →L[𝕜] lp (fun _ : I ↦ 𝕜) ∞, (∀ y : E, T' y = T y) ∧ ‖T'‖ = ‖T‖ := by
  let π : I → StrongDual 𝕜 (lp (fun _ : I ↦ 𝕜) ∞) := fun i ↦ lp.evalCLM 𝕜 (fun _ : I ↦ 𝕜) ∞ i
  have hπ : ∀ (i : I) (u : lp (fun _ : I ↦ 𝕜) ∞), ‖π i u‖ ≤ ‖u‖ := fun i u ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero u i
  choose g hg hgnorm using fun i ↦ exists_extension_norm_eq E ((π i).comp T)
  have hg_le : ∀ i : I, ‖g i‖ ≤ ‖T‖ := by
    intro i
    rw [hgnorm i]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    exact (hπ i (T y)).trans (T.le_opNorm y)
  have hmem : ∀ x : F, Memℓp (fun i : I ↦ g i x) ∞ := fun x ↦
    memℓp_infty ⟨‖T‖ * ‖x‖, by
      rintro _ ⟨i, rfl⟩
      exact ((g i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hg_le i) (norm_nonneg x))⟩
  let T'_lin : F →ₗ[𝕜] lp (fun _ : I ↦ 𝕜) ∞ :=
    { toFun := fun x ↦ ⟨fun i ↦ g i x, hmem x⟩
      map_add' := fun x y ↦ lp.ext (funext fun i ↦ map_add (g i) x y)
      map_smul' := fun c x ↦ lp.ext (funext fun i ↦ map_smul (g i) c x) }
  have hT'_bound : ∀ x : F, ‖T'_lin x‖ ≤ ‖T‖ * ‖x‖ := fun x ↦
    lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg T) (norm_nonneg x)) fun i ↦
      ((g i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hg_le i) (norm_nonneg x))
  let T' : F →L[𝕜] lp (fun _ : I ↦ 𝕜) ∞ := T'_lin.mkContinuous ‖T‖ hT'_bound
  have hT'_ext : ∀ y : E, T' y = T y := fun y ↦ lp.ext (funext fun i ↦ hg i y)
  refine ⟨T', hT'_ext, le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T') fun y ↦ ?_
  rw [← hT'_ext y]
  exact T'.le_opNorm y

/-- For every scalar field `𝕜` with `[RCLike 𝕜]` and index type `I`, the Banach space
`lp (fun _ : I ↦ 𝕜) ∞` is `1`-injective. -/
theorem isLambdaInjective_lp_infty (𝕜 : Type u) [RCLike 𝕜] (I : Type v) :
    IsLambdaInjective 𝕜 1 (lp (fun _ : I ↦ 𝕜) ∞) := by
  refine ⟨le_rfl, inferInstance, fun F _ _ _ E _ T ↦ ?_⟩
  obtain ⟨T', hT'ext, hT'norm⟩ := exists_extension_lp_infty E T
  exact ⟨T', hT'ext, by rw [one_mul, hT'norm]⟩

private lemma toLpInftyUnitBall_memℓp {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) :
    Memℓp (fun f : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ f.val x) ∞ :=
  memℓp_infty ⟨‖x‖, by
    rintro _ ⟨f, rfl⟩
    have hf : ‖f.val‖ ≤ 1 := mem_closedBall_zero_iff.1 f.property
    calc ‖f.val x‖ ≤ ‖f.val‖ * ‖x‖ := f.val.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖⟩

/-- Canonical linear isometric embedding of a normed `𝕜`-space `X` (`[RCLike 𝕜]`) into
`ℓ_∞(B_{X^*}, 𝕜)` (`lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ∞`), sending `x : X`
to evaluation `f ↦ f.1 x` on the closed unit ball of `StrongDual 𝕜 X`. -/
noncomputable def toLpInftyUnitBall (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    X →ₗᵢ[𝕜] lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ∞ where
  toFun x := ⟨fun f ↦ f.val x, toLpInftyUnitBall_memℓp x⟩
  map_add' x y := lp.ext (funext fun f ↦ map_add f.val x y)
  map_smul' c x := lp.ext (funext fun f ↦ map_smul f.val c x)
  norm_map' x := by
    let u : lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ∞ :=
      ⟨fun f ↦ f.val x, toLpInftyUnitBall_memℓp x⟩
    change ‖u‖ = ‖x‖
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (norm_nonneg x) fun f ↦ ?_
      have hf : ‖f.val‖ ≤ 1 := mem_closedBall_zero_iff.1 f.property
      calc ‖f.val x‖ ≤ ‖f.val‖ * ‖x‖ := f.val.le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
        _ = ‖x‖ := one_mul ‖x‖
    · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' 𝕜 x
      let f₀ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 := ⟨g, mem_closedBall_zero_iff.2 hg_norm⟩
      have hval : ‖g x‖ = ‖x‖ := by
        rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
      rw [← hval]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero u f₀

/-- Coordinate evaluation formula for `PaperLib.NormedSpace.toLpInftyUnitBall`. -/
@[simp, grind =]
theorem toLpInftyUnitBall_apply {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X)
    (f : Metric.closedBall (0 : StrongDual 𝕜 X) 1) :
    toLpInftyUnitBall 𝕜 X x f = f.val x :=
  (rfl)

/-- Every `μ`-injective Banach space `X` over `𝕜` (`[RCLike 𝕜]`) admits a continuous linear
retraction `R` from `ℓ_∞(B_{X^*}, 𝕜)` across `toLpInftyUnitBall 𝕜 X` of operator norm at most
`μ`. -/
theorem IsLambdaInjective.exists_retraction_toLpInftyUnitBall {𝕜 : Type u} [RCLike 𝕜] {μ : ℝ}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (hX : IsLambdaInjective 𝕜 μ X) :
    ∃ R : lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ∞ →L[𝕜] X,
      (∀ x : X, R (toLpInftyUnitBall 𝕜 X x) = x) ∧ ‖R‖ ≤ μ := by
  let j := toLpInftyUnitBall 𝕜 X
  let E : Submodule 𝕜 (lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ∞) :=
    LinearMap.range j.toLinearMap
  let e : X ≃ₗᵢ[𝕜] E := j.equivRange
  have : CompleteSpace E :=
    (completeSpace_congr (e := e.symm.toEquiv) e.symm.isometry.isUniformEmbedding).2 ‹_›
  obtain ⟨R, hRext, hRnorm⟩ :=
    hX.2.2 (lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ∞) E
      e.symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨R, fun x ↦ ?_, ?_⟩
  · have hjx : j x = (e x : lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ∞) := rfl
    rw [hjx, hRext (e x)]
    exact e.symm_apply_apply x
  · have hμ0 : 0 ≤ μ := zero_le_one.trans hX.one_le
    calc ‖R‖ ≤ μ * ‖e.symm.toLinearIsometry.toContinuousLinearMap‖ := hRnorm
      _ ≤ μ * 1 :=
          mul_le_mul_of_nonneg_left e.symm.toLinearIsometry.norm_toContinuousLinearMap_le hμ0
      _ = μ := mul_one μ

/-- **Arbitrary-universe extension into `μ`-injective Banach spaces.** If `X : Type v` is a
`μ`-injective Banach space over `𝕜` (`[RCLike 𝕜]`), then for every seminormed `𝕜`-space
`F' : Type w` in any universe, every subspace `E' ⊆ F'` (not necessarily closed), and every
`T : E' →L[𝕜] X`, there exists `T' : F' →L[𝕜] X` extending `T` with `‖T'‖ ≤ μ * ‖T‖`. -/
theorem IsLambdaInjective.exists_extension {𝕜 : Type u} [RCLike 𝕜] {μ : ℝ}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (hX : IsLambdaInjective 𝕜 μ X) {F' : Type w} [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (E' : Submodule 𝕜 F') (T : E' →L[𝕜] X) :
    ∃ T' : F' →L[𝕜] X, (∀ y : E', T' y = T y) ∧ ‖T'‖ ≤ μ * ‖T‖ := by
  let j := toLpInftyUnitBall 𝕜 X
  obtain ⟨R, hR, hRnorm⟩ := hX.exists_retraction_toLpInftyUnitBall
  let T₀ : E' →L[𝕜] lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 X) 1 ↦ 𝕜) ∞ :=
    j.toContinuousLinearMap.comp T
  have hT₀_le : ‖T₀‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ by
      simpa [T₀] using T.le_opNorm y
  obtain ⟨S, hSext, hSnorm⟩ := exists_extension_lp_infty E' T₀
  refine ⟨R.comp S, fun y ↦ ?_, ?_⟩
  · change R (S y) = T y
    rw [hSext y]
    exact hR (T y)
  · calc ‖R.comp S‖ ≤ ‖R‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le R S
      _ = ‖R‖ * ‖T₀‖ := by rw [hSnorm]
      _ ≤ μ * ‖T‖ := mul_le_mul hRnorm hT₀_le (norm_nonneg T₀) (zero_le_one.trans hX.one_le)

/-- **Arbitrary-universe extension along any linear isometric embedding.** If `X : Type v` is a
`μ`-injective Banach space over `𝕜` (`[RCLike 𝕜]`), then every continuous linear operator
`T : E' →L[𝕜] X` from a normed space `E'` extends across any linear isometric embedding
`j : E' →ₗᵢ[𝕜] F'` into a seminormed space `F' : Type w` with `‖T'‖ ≤ μ * ‖T‖`. -/
theorem IsLambdaInjective.exists_extension_of_linearIsometry {𝕜 : Type u} [RCLike 𝕜] {μ : ℝ}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (hX : IsLambdaInjective 𝕜 μ X) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {F' : Type w} [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (j : E' →ₗᵢ[𝕜] F') (T : E' →L[𝕜] X) :
    ∃ T' : F' →L[𝕜] X, (∀ y : E', T' (j y) = T y) ∧ ‖T'‖ ≤ μ * ‖T‖ := by
  let M : Submodule 𝕜 F' := LinearMap.range j.toLinearMap
  let e : E' ≃ₗᵢ[𝕜] M := j.equivRange
  let T₀ : M →L[𝕜] X := T.comp e.symm.toLinearIsometry.toContinuousLinearMap
  have hT₀_le : ‖T₀‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z ↦ by
      simpa [T₀] using T.le_opNorm (e.symm z)
  obtain ⟨T', hT'ext, hT'norm⟩ := hX.exists_extension M T₀
  refine ⟨T', fun y ↦ ?_, ?_⟩
  · have hjy : j y = (e y : F') := rfl
    rw [hjy, hT'ext (e y)]
    change T (e.symm (e y)) = T y
    rw [e.symm_apply_apply]
  · exact hT'norm.trans (mul_le_mul_of_nonneg_left hT₀_le (zero_le_one.trans hX.one_le))

/-- **Retraction permanence of quantitative injectivity.** If `Z` is a `μ`-injective Banach space
over `𝕜` (`[RCLike 𝕜]`), `j : X →ₗᵢ[𝕜] Z` is a linear isometric embedding, and `R : Z →L[𝕜] X` is a
retraction (`∀ x, R (j x) = x`) with `‖R‖ ≤ c` (`1 ≤ c`), then `X` is `(c * μ)`-injective. -/
theorem isLambdaInjective_of_retraction {𝕜 : Type u} [RCLike 𝕜] {c μ : ℝ}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (hc : 1 ≤ c) (hZ : IsLambdaInjective 𝕜 μ Z) (j : X →ₗᵢ[𝕜] Z) (R : Z →L[𝕜] X)
    (hR : ∀ x : X, R (j x) = x) (hR_norm : ‖R‖ ≤ c) :
    IsLambdaInjective 𝕜 (c * μ) X := by
  have hXcomp : CompleteSpace X := ⟨fun {f} hf ↦ by
    obtain ⟨z, hz⟩ := CompleteSpace.complete (hf.map j.isometry.uniformContinuous)
    refine ⟨R z, ?_⟩
    have hcomp : Filter.map R (Filter.map j f) = f := by
      rw [Filter.map_map]
      simpa only [Function.comp_def, hR] using Filter.map_id'
    rw [← hcomp]
    exact (R.continuous.tendsto z).comp hz⟩
  refine ⟨one_le_mul_of_one_le_of_one_le hc hZ.one_le, hXcomp, fun F _ _ _ E _ T ↦ ?_⟩
  let T₀ : E →L[𝕜] Z := j.toContinuousLinearMap.comp T
  have hT₀_le : ‖T₀‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ by
      simpa [T₀] using T.le_opNorm y
  obtain ⟨S, hSext, hSnorm⟩ := hZ.exists_extension E T₀
  refine ⟨R.comp S, fun y ↦ ?_, ?_⟩
  · change R (S y) = T y
    rw [hSext y]
    exact hR (T y)
  · have hS_le : ‖S‖ ≤ μ * ‖T‖ :=
      hSnorm.trans (mul_le_mul_of_nonneg_left hT₀_le (zero_le_one.trans hZ.one_le))
    calc ‖R.comp S‖ ≤ ‖R‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le R S
      _ ≤ c * (μ * ‖T‖) := mul_le_mul hR_norm hS_le (norm_nonneg S) (zero_le_one.trans hc)
      _ = c * μ * ‖T‖ := (mul_assoc c μ ‖T‖).symm

/-- **Retraction characterization of `μ`-injectivity.** For `1 ≤ μ`, a Banach space `X` is
`μ`-injective if and only if for a given linear isometric embedding `j : X →ₗᵢ[𝕜] Z` into a
`1`-injective Banach space `Z`, there exists a continuous linear retraction `R : Z →L[𝕜] X`
satisfying `∀ x, R (j x) = x` and `‖R‖ ≤ μ`. -/
theorem isLambdaInjective_iff_exists_retraction {𝕜 : Type u} [RCLike 𝕜] {μ : ℝ}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (hZ : IsLambdaInjective 𝕜 1 Z) (j : X →ₗᵢ[𝕜] Z) (hμ : 1 ≤ μ) :
    IsLambdaInjective 𝕜 μ X ↔ ∃ R : Z →L[𝕜] X, (∀ x : X, R (j x) = x) ∧ ‖R‖ ≤ μ := by
  constructor
  · intro hX
    obtain ⟨R, hR, hRnorm⟩ := hX.exists_extension_of_linearIsometry j (ContinuousLinearMap.id 𝕜 X)
    refine ⟨R, hR, hRnorm.trans ?_⟩
    calc μ * ‖ContinuousLinearMap.id 𝕜 X‖ ≤ μ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (zero_le_one.trans hμ)
      _ = μ := mul_one μ
  · rintro ⟨R, hR, hRnorm⟩
    have h := isLambdaInjective_of_retraction hμ hZ j R hR hRnorm
    rwa [mul_one] at h

/-- **`ℓ_∞` binary product stability of quantitative injectivity.** If `X` is `μ₁`-injective and `Y`
is `μ₂`-injective (both complete over `𝕜` with `[RCLike 𝕜]`), then `X × Y` equipped with the
supremum product norm is `(max μ₁ μ₂)`-injective. -/
theorem IsLambdaInjective.prod {𝕜 : Type u} [RCLike 𝕜] {μ₁ μ₂ : ℝ}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hX : IsLambdaInjective 𝕜 μ₁ X) (hY : IsLambdaInjective 𝕜 μ₂ Y) :
    IsLambdaInjective 𝕜 (max μ₁ μ₂) (X × Y) := by
  refine ⟨hX.one_le.trans (le_max_left μ₁ μ₂), inferInstance, fun F _ _ _ E _ T ↦ ?_⟩
  let T₁ : E →L[𝕜] X := (ContinuousLinearMap.fst 𝕜 X Y).comp T
  let T₂ : E →L[𝕜] Y := (ContinuousLinearMap.snd 𝕜 X Y).comp T
  have hT₁ : ‖T₁‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦
      (le_max_left ‖(T y).1‖ ‖(T y).2‖).trans (T.le_opNorm y)
  have hT₂ : ‖T₂‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦
      (le_max_right ‖(T y).1‖ ‖(T y).2‖).trans (T.le_opNorm y)
  obtain ⟨S₁, hS₁ext, hS₁norm⟩ := hX.exists_extension E T₁
  obtain ⟨S₂, hS₂ext, hS₂norm⟩ := hY.exists_extension E T₂
  have hS₁_le : ‖S₁‖ ≤ max μ₁ μ₂ * ‖T‖ :=
    hS₁norm.trans (mul_le_mul (le_max_left μ₁ μ₂) hT₁ (norm_nonneg T₁)
      (zero_le_one.trans (hX.one_le.trans (le_max_left μ₁ μ₂))))
  have hS₂_le : ‖S₂‖ ≤ max μ₁ μ₂ * ‖T‖ :=
    hS₂norm.trans (mul_le_mul (le_max_right μ₁ μ₂) hT₂ (norm_nonneg T₂)
      (zero_le_one.trans (hX.one_le.trans (le_max_left μ₁ μ₂))))
  refine ⟨S₁.prod S₂, fun y ↦ Prod.ext (hS₁ext y) (hS₂ext y), ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (zero_le_one.trans (hX.one_le.trans (le_max_left μ₁ μ₂))) (norm_nonneg T))
    fun z ↦ max_le ?_ ?_
  · exact (S₁.le_opNorm z).trans (mul_le_mul_of_nonneg_right hS₁_le (norm_nonneg z))
  · exact (S₂.le_opNorm z).trans (mul_le_mul_of_nonneg_right hS₂_le (norm_nonneg z))

/-- **`ℓ_∞` binary product stability of `(μ+)`-injectivity.** If `X` is `(μ₁+)`-injective and `Y`
is `(μ₂+)`-injective (both complete over `𝕜` with `[RCLike 𝕜]`), then `X × Y` equipped with the
supremum product norm is `((max μ₁ μ₂)+)`-injective. -/
theorem IsLambdaPlusInjective.prod {𝕜 : Type u} [RCLike 𝕜] {μ₁ μ₂ : ℝ}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hX : IsLambdaPlusInjective 𝕜 μ₁ X) (hY : IsLambdaPlusInjective 𝕜 μ₂ Y) :
    IsLambdaPlusInjective 𝕜 (max μ₁ μ₂) (X × Y) := by
  refine ⟨hX.one_le.trans (le_max_left μ₁ μ₂), fun ε hε ↦ ?_⟩
  have hprod := (hX.2 ε hε).prod (hY.2 ε hε)
  rwa [max_add_add_right] at hprod

/-- Product stability of `(μ+)`-injectivity with a `1`-injective left factor: if `X` is
`1`-injective and `Y` is `(μ+)`-injective (both complete over `𝕜` with `[RCLike 𝕜]`), then
`X × Y` is `(μ+)`-injective. -/
theorem IsLambdaPlusInjective.of_one_left_prod {𝕜 : Type u} [RCLike 𝕜] {μ : ℝ}
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hX : IsLambdaInjective 𝕜 1 X) (hY : IsLambdaPlusInjective 𝕜 μ Y) :
    IsLambdaPlusInjective 𝕜 μ (X × Y) := by
  have hprod := hX.isLambdaPlusInjective.prod hY
  rwa [max_eq_right hY.one_le] at hprod

/-- **Negative `[Nontrivial]` witness for `1`-injectivity.** There exists a nontrivial complete
real subspace `M ⊆ ℓ_1^3(ℝ)` (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`) that is not `1`-injective. -/
theorem exists_nontrivial_not_isLambdaInjective_one :
    ∃ M : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
      Nontrivial M ∧ CompleteSpace M ∧ ¬ IsLambdaInjective ℝ 1 M := by
  obtain ⟨M, hnt, hlt⟩ := _root_.NormedSpace.exists_nontrivial_one_lt_relativeProjectionConstant
  refine ⟨M, hnt, inferInstance, fun hM ↦ ?_⟩
  obtain ⟨P, hP, hPnorm⟩ := hM.exists_extension M (ContinuousLinearMap.id ℝ M)
  have hP1 : ‖P‖ ≤ 1 := by
    calc ‖P‖ ≤ 1 * ‖ContinuousLinearMap.id ℝ M‖ := hPnorm
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le zero_le_one
      _ = 1 := one_mul 1
  have hle : M.relativeProjectionConstant ≤ 1 := by
    refine (M.relativeProjectionConstant_le_of_retraction P hP).trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 hP1
  exact not_le_of_gt hlt hle

/- Incomplete normed spaces (such as `c₀₀`) are neither `μ`-injective nor `(μ+)`-injective. -/
example :
    ∃ M : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞),
      ∀ μ : ℝ, ¬ IsLambdaInjective ℝ μ M ∧ ¬ IsLambdaPlusInjective ℝ μ M := by
  let c00 : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
    { carrier := {x | {n : ℕ | x n ≠ 0}.Finite}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ (hx.union hy).subset fun n hn ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hn (by simp [h.1, h.2])
      smul_mem' := fun c {x} hx ↦ hx.subset fun n hn ↦ by
        by_contra h
        simp only [Set.mem_ofPred_eq, not_not] at h
        exact hn (by simp [h]) }
  have hnotcomp : ¬ CompleteSpace c00 := by
    intro hcomp
    have hclosed : IsClosed (c00 : Set (lp (fun _ : ℕ ↦ ℝ) ∞)) := by
      have hc :=
        (completeSpace_iff_isComplete_range isometry_subtypeVal.isUniformInducing).mp hcomp
      simpa using hc.isClosed
    let y : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun n ↦ (2 : ℝ)⁻¹ ^ n, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (by norm_num)⟩⟩
    have hy_not : y ∉ c00 := by
      intro hy
      have huniv : ({n : ℕ | y n ≠ 0} : Set ℕ) = Set.univ :=
        Set.eq_univ_iff_forall.2 fun n ↦ pow_ne_zero n (by norm_num)
      change ({n : ℕ | y n ≠ 0} : Set ℕ).Finite at hy
      rw [huniv] at hy
      exact Set.infinite_univ hy
    let trunc : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun N ↦
      ⟨fun k ↦ if k < N then y k else 0, memℓp_infty ⟨‖y‖, by
        rintro _ ⟨k, rfl⟩
        dsimp only
        split_ifs
        · exact lp.norm_apply_le_norm ENNReal.top_ne_zero y k
        · simp [norm_nonneg]⟩⟩
    have hmem : ∀ N, trunc N ∈ (c00 : Set (lp (fun _ : ℕ ↦ ℝ) ∞)) := fun N ↦
      (Set.finite_lt_nat N).subset fun k hk ↦ by
        by_contra hkn
        have hk' : ¬ k < N := hkn
        exact hk (by change (if k < N then y k else 0) = 0; simp [hk'])
    have htend : Filter.Tendsto trunc Filter.atTop (nhds y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
      refine lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_
      change ‖(if k < N then y k else 0) - y k‖ ≤ (2 : ℝ)⁻¹ ^ N
      by_cases hk : k < N
      · simp [hk, pow_nonneg]
      · simp only [hk, ↓reduceIte, zero_sub, norm_neg]
        have hle : N ≤ k := Nat.le_of_not_lt hk
        change ‖(2 : ℝ)⁻¹ ^ k‖ ≤ (2 : ℝ)⁻¹ ^ N
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hle
    exact hy_not (hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem))
  exact ⟨c00, fun μ ↦ ⟨fun h ↦ hnotcomp h.completeSpace, fun h ↦ hnotcomp h.completeSpace⟩⟩

end LpInfty

end NormedSpace

namespace LinearIsometryEquiv

section CrossUniverse

variable {𝕜 : Type u} [RCLike 𝕜] {μ : ℝ}
  {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

private lemma isLambdaInjective_imp_rclike
    {A : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A] [CompleteSpace A]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (e : A ≃ₗᵢ[𝕜] B) (hA : NormedSpace.IsLambdaInjective 𝕜 μ A) :
    NormedSpace.IsLambdaInjective 𝕜 μ B := by
  have hB : CompleteSpace B :=
    (completeSpace_congr (e := e.symm.toEquiv) e.symm.isometry.isUniformEmbedding).2 ‹_›
  refine ⟨hA.one_le, hB, fun F _ _ _ E _ T ↦ ?_⟩
  let T₀ : E →L[𝕜] A := e.symm.toLinearIsometry.toContinuousLinearMap.comp T
  have hT₀_le : ‖T₀‖ ≤ ‖T‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ by
      simpa [T₀] using T.le_opNorm y
  obtain ⟨S, hSext, hSnorm⟩ := hA.exists_extension E T₀
  let T' : F →L[𝕜] B := e.toLinearIsometry.toContinuousLinearMap.comp S
  refine ⟨T', fun y ↦ ?_, ?_⟩
  · change e (S y) = T y
    rw [hSext y]
    exact e.apply_symm_apply (T y)
  · have hT'_le : ‖T'‖ ≤ ‖S‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun z ↦ by
        simpa [T'] using S.le_opNorm z
    exact hT'_le.trans
      (hSnorm.trans (mul_le_mul_of_nonneg_left hT₀_le (zero_le_one.trans hA.one_le)))

/-- Cross-universe linear isometric invariance of `PaperLib.NormedSpace.IsLambdaInjective` for
complete spaces over `[RCLike 𝕜]`. -/
theorem isLambdaInjective_iff_rclike (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.IsLambdaInjective 𝕜 μ X ↔ NormedSpace.IsLambdaInjective 𝕜 μ Y :=
  ⟨isLambdaInjective_imp_rclike e, isLambdaInjective_imp_rclike e.symm⟩

/-- Cross-universe linear isometric invariance of `PaperLib.NormedSpace.IsLambdaPlusInjective`
for complete spaces over `[RCLike 𝕜]`. -/
theorem isLambdaPlusInjective_iff_rclike (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.IsLambdaPlusInjective 𝕜 μ X ↔ NormedSpace.IsLambdaPlusInjective 𝕜 μ Y := by
  simp only [NormedSpace.isLambdaPlusInjective_iff, isLambdaInjective_iff_rclike e]

end CrossUniverse

end LinearIsometryEquiv

/-! ### Endomorphism projections `𝒫(X, Y)`, minimal projections, and isometric conjugation -/

namespace LinearIsometryEquiv

section Conj

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
  {X : Type v} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Z : Type w} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Conjugation `U ∘ P ∘ U⁻¹ : Z →L[𝕜] Z` of a continuous `𝕜`-linear endomorphism `P : X →L[𝕜] X`
by a linear isometric equivalence `U : X ≃ₗᵢ[𝕜] Z`. -/
def conjContinuousLinearMap (U : X ≃ₗᵢ[𝕜] Z) (P : X →L[𝕜] X) : Z →L[𝕜] Z :=
  U.toLinearIsometry.toContinuousLinearMap.comp
    (P.comp U.symm.toLinearIsometry.toContinuousLinearMap)

/-- Defining formula for `PaperLib.LinearIsometryEquiv.conjContinuousLinearMap`. -/
theorem conjContinuousLinearMap_def (U : X ≃ₗᵢ[𝕜] Z) (P : X →L[𝕜] X) :
    conjContinuousLinearMap U P =
      U.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp U.symm.toLinearIsometry.toContinuousLinearMap) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.LinearIsometryEquiv.conjContinuousLinearMap`. -/
@[simp, grind =]
theorem conjContinuousLinearMap_apply (U : X ≃ₗᵢ[𝕜] Z) (P : X →L[𝕜] X) (z : Z) :
    conjContinuousLinearMap U P z = U (P (U.symm z)) :=
  (rfl)

/-- Conjugating by `U` and then by `U.symm` recovers the original endomorphism. -/
@[simp, grind =]
theorem conjContinuousLinearMap_symm_comp (U : X ≃ₗᵢ[𝕜] Z) (P : X →L[𝕜] X) :
    conjContinuousLinearMap U.symm (conjContinuousLinearMap U P) = P := by
  ext x
  simp

/-- Conjugating by `U.symm` and then by `U` recovers the original endomorphism. -/
@[simp, grind =]
theorem conjContinuousLinearMap_comp_symm (U : X ≃ₗᵢ[𝕜] Z) (Q : Z →L[𝕜] Z) :
    conjContinuousLinearMap U (conjContinuousLinearMap U.symm Q) = Q := by
  ext z
  simp

private lemma norm_conjContinuousLinearMap_le
    {A B : Type*} [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup B] [NormedSpace 𝕜 B]
    (V : A ≃ₗᵢ[𝕜] B) (Q : A →L[𝕜] A) :
    ‖conjContinuousLinearMap V Q‖ ≤ ‖Q‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun b ↦ by
    calc ‖conjContinuousLinearMap V Q b‖ = ‖V (Q (V.symm b))‖ := rfl
      _ = ‖Q (V.symm b)‖ := V.norm_map _
      _ ≤ ‖Q‖ * ‖V.symm b‖ := Q.le_opNorm _
      _ = ‖Q‖ * ‖b‖ := by rw [V.symm.norm_map]

/-- Conjugation by a linear isometric equivalence preserves the operator norm. -/
@[simp, grind =]
theorem norm_conjContinuousLinearMap (U : X ≃ₗᵢ[𝕜] Z) (P : X →L[𝕜] X) :
    ‖conjContinuousLinearMap U P‖ = ‖P‖ := by
  refine le_antisymm (norm_conjContinuousLinearMap_le U P) ?_
  calc ‖P‖ = ‖conjContinuousLinearMap U.symm (conjContinuousLinearMap U P)‖ := by
          rw [conjContinuousLinearMap_symm_comp U]
    _ ≤ ‖conjContinuousLinearMap U P‖ := norm_conjContinuousLinearMap_le U.symm _

end Conj

end LinearIsometryEquiv

namespace Submodule

section Projections

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
  {X : Type v} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The set `𝒫(X, Y)` of continuous `𝕜`-linear endomorphism projections of `X` onto a subspace
`Y ⊆ X`, consisting of operators `P : X →L[𝕜] X` with `range P ⊆ Y` and `P y = y` for all
`y ∈ Y`. -/
def projectionsOnto (Y : Submodule 𝕜 X) : Set (X →L[𝕜] X) :=
  {P : X →L[𝕜] X | LinearMap.range P.toLinearMap ≤ Y ∧ ∀ y ∈ Y, P y = y}

/-- Defining formula for `PaperLib.Submodule.projectionsOnto`. -/
theorem projectionsOnto_def (Y : Submodule 𝕜 X) :
    projectionsOnto Y =
      {P : X →L[𝕜] X | LinearMap.range P.toLinearMap ≤ Y ∧ ∀ y ∈ Y, P y = y} :=
  (rfl)

/-- Membership characterization for `PaperLib.Submodule.projectionsOnto`. -/
@[grind =]
theorem mem_projectionsOnto_iff {Y : Submodule 𝕜 X} {P : X →L[𝕜] X} :
    P ∈ projectionsOnto Y ↔ LinearMap.range P.toLinearMap ≤ Y ∧ ∀ y ∈ Y, P y = y :=
  Iff.rfl

/-- An endomorphism `P : X →L[𝕜] X` belongs to `projectionsOnto Y` if and only if `P` is
idempotent (`P * P = P`) and has exact range `Y`. -/
theorem mem_projectionsOnto_iff_isIdempotentElem_range {Y : Submodule 𝕜 X} {P : X →L[𝕜] X} :
    P ∈ projectionsOnto Y ↔ IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = Y := by
  rw [mem_projectionsOnto_iff]
  constructor
  · rintro ⟨hle, hfix⟩
    refine ⟨?_, le_antisymm hle fun y hy ↦ ⟨y, hfix y hy⟩⟩
    ext x
    exact hfix (P x) (hle ⟨x, rfl⟩)
  · rintro ⟨hidem, hrange⟩
    refine ⟨hrange.le, fun y hy ↦ ?_⟩
    rw [← hrange] at hy
    obtain ⟨x, rfl⟩ := hy
    exact DFunLike.congr_fun hidem x

private lemma norm_subtypeL_comp_eq (Y : Submodule 𝕜 X) (R : X →L[𝕜] Y) :
    ‖Y.subtypeL.comp R‖ = ‖R‖ := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun x ↦ R.le_opNorm x
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Y.subtypeL.comp R)) fun x ↦
      (Y.subtypeL.comp R).le_opNorm x

private lemma norm_codRestrict_eq {Y : Submodule 𝕜 X} (P : X →L[𝕜] X) (hP : ∀ x, P x ∈ Y) :
    ‖P.codRestrict Y hP‖ = ‖P‖ := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ P.le_opNorm x
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (P.codRestrict Y hP)) fun x ↦
      (P.codRestrict Y hP).le_opNorm x

private lemma bddBelow_image_norm_projectionsOnto (Y : Submodule 𝕜 X) :
    BddBelow ((‖·‖) '' projectionsOnto Y) :=
  ⟨0, by rintro _ ⟨P, -, rfl⟩; exact norm_nonneg P⟩

/-- The relative projection constant `Y.relativeProjectionConstant` equals the infimum of extended
operator norms `‖P‖ₑ` over all endomorphism projections `P ∈ projectionsOnto Y`. -/
theorem relativeProjectionConstant_eq_iInf_projectionsOnto (Y : Submodule 𝕜 X) :
    Y.relativeProjectionConstant = ⨅ P ∈ projectionsOnto Y, ‖P‖ₑ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun P hP ↦ ?_
    let R : X →L[𝕜] Y := P.codRestrict Y fun x ↦ hP.1 ⟨x, rfl⟩
    have hR : ∀ y : Y, R y = y := fun y ↦ Subtype.ext (hP.2 y y.property)
    refine (Y.relativeProjectionConstant_le_of_retraction R hR).trans_eq ?_
    rw [← ofReal_norm, ← ofReal_norm, norm_codRestrict_eq]
  · rw [Y.le_relativeProjectionConstant_iff]
    intro R hR
    let P : X →L[𝕜] X := Y.subtypeL.comp R
    have hP : P ∈ projectionsOnto Y :=
      ⟨by rintro _ ⟨x, rfl⟩; exact (R x).property, fun y hy ↦ congrArg Subtype.val (hR ⟨y, hy⟩)⟩
    refine (iInf₂_le P hP).trans_eq ?_
    rw [← ofReal_norm, ← ofReal_norm, norm_subtypeL_comp_eq]

/-- A subspace `Y ⊆ X` has finite relative projection constant if and only if `projectionsOnto Y`
is nonempty (i.e., `Y` is complemented in `X`). -/
theorem relativeProjectionConstant_lt_top_iff (Y : Submodule 𝕜 X) :
    Y.relativeProjectionConstant < ⊤ ↔ (projectionsOnto Y).Nonempty := by
  rw [relativeProjectionConstant_eq_iInf_projectionsOnto Y, iInf_lt_iff]
  constructor
  · rintro ⟨P, hlt⟩
    rw [iInf_lt_iff] at hlt
    obtain ⟨hP, -⟩ := hlt
    exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, iInf_lt_iff.2 ⟨hP, eNorm_ne_top.lt_top⟩⟩

/-- When `projectionsOnto Y` is nonempty, `(Y.relativeProjectionConstant).toReal` equals the real
infimum `sInf ((‖·‖) '' projectionsOnto Y)`. -/
theorem toReal_relativeProjectionConstant_eq_sInf {Y : Submodule 𝕜 X}
    (hY : (projectionsOnto Y).Nonempty) :
    Y.relativeProjectionConstant.toReal = sInf ((‖·‖) '' projectionsOnto Y) := by
  have hne_top : Y.relativeProjectionConstant ≠ ⊤ :=
    ((relativeProjectionConstant_lt_top_iff Y).2 hY).ne
  refine le_antisymm ?_ ?_
  · refine le_csInf (hY.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg P) ?_
    rw [ofReal_norm, relativeProjectionConstant_eq_iInf_projectionsOnto Y]
    exact iInf₂_le P hP
  · have hsInf_nonneg : 0 ≤ sInf ((‖·‖) '' projectionsOnto Y) :=
      Real.sInf_nonneg (by rintro _ ⟨P, -, rfl⟩; exact norm_nonneg P)
    have hle_enorm :
        ENNReal.ofReal (sInf ((‖·‖) '' projectionsOnto Y)) ≤ Y.relativeProjectionConstant := by
      rw [relativeProjectionConstant_eq_iInf_projectionsOnto Y]
      refine le_iInf₂ fun P hP ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (csInf_le (bddBelow_image_norm_projectionsOnto Y) ⟨P, hP, rfl⟩)
    calc sInf ((‖·‖) '' projectionsOnto Y)
        = (ENNReal.ofReal (sInf ((‖·‖) '' projectionsOnto Y))).toReal :=
          (ENNReal.toReal_ofReal hsInf_nonneg).symm
      _ ≤ Y.relativeProjectionConstant.toReal := ENNReal.toReal_mono hne_top hle_enorm

/-- When `projectionsOnto Y` is nonempty, `Y.relativeProjectionConstant` equals
`ENNReal.ofReal (sInf ((‖·‖) '' projectionsOnto Y))`. -/
theorem relativeProjectionConstant_eq_ofReal_sInf {Y : Submodule 𝕜 X}
    (hY : (projectionsOnto Y).Nonempty) :
    Y.relativeProjectionConstant = ENNReal.ofReal (sInf ((‖·‖) '' projectionsOnto Y)) := by
  have hne_top : Y.relativeProjectionConstant ≠ ⊤ :=
    ((relativeProjectionConstant_lt_top_iff Y).2 hY).ne
  rw [← toReal_relativeProjectionConstant_eq_sInf hY, ENNReal.ofReal_toReal hne_top]

/-- A continuous linear operator `P : X →L[𝕜] X` is a **minimal projection** onto `Y ⊆ X`
(`IsMinimalProjection Y P`) if `P ∈ projectionsOnto Y` and `‖P‖ ≤ ‖Q‖` for every
`Q ∈ projectionsOnto Y`. -/
def IsMinimalProjection (Y : Submodule 𝕜 X) (P : X →L[𝕜] X) : Prop :=
  P ∈ projectionsOnto Y ∧ ∀ Q ∈ projectionsOnto Y, ‖P‖ ≤ ‖Q‖

/-- Defining formula for `PaperLib.Submodule.IsMinimalProjection`. -/
theorem isMinimalProjection_def (Y : Submodule 𝕜 X) (P : X →L[𝕜] X) :
    IsMinimalProjection Y P = (P ∈ projectionsOnto Y ∧ ∀ Q ∈ projectionsOnto Y, ‖P‖ ≤ ‖Q‖) :=
  (rfl)

/-- Logical equivalence unfolding `PaperLib.Submodule.IsMinimalProjection`. -/
@[grind =]
theorem isMinimalProjection_iff {Y : Submodule 𝕜 X} {P : X →L[𝕜] X} :
    IsMinimalProjection Y P ↔ P ∈ projectionsOnto Y ∧ ∀ Q ∈ projectionsOnto Y, ‖P‖ ≤ ‖Q‖ :=
  Iff.rfl

/-- `P` is a minimal projection onto `Y` if and only if `P ∈ projectionsOnto Y` and
`‖P‖ₑ = Y.relativeProjectionConstant`. -/
theorem isMinimalProjection_iff_enorm_eq {Y : Submodule 𝕜 X} {P : X →L[𝕜] X} :
    IsMinimalProjection Y P ↔ P ∈ projectionsOnto Y ∧ ‖P‖ₑ = Y.relativeProjectionConstant := by
  rw [isMinimalProjection_iff, relativeProjectionConstant_eq_iInf_projectionsOnto Y]
  refine and_congr_right fun hP ↦ ⟨fun hmin ↦ le_antisymm ?_ (iInf₂_le P hP), fun heq Q hQ ↦ ?_⟩
  · refine le_iInf₂ fun Q hQ ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmin Q hQ)
  · have hle : ‖P‖ₑ ≤ ‖Q‖ₑ := heq.trans_le (iInf₂_le Q hQ)
    rw [← ofReal_norm, ← ofReal_norm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg Q)).1 hle

/-- `P` is a minimal projection onto `Y` if and only if `P ∈ projectionsOnto Y` and
`‖P‖ = sInf ((‖·‖) '' projectionsOnto Y)`. -/
theorem isMinimalProjection_iff_norm_eq_sInf {Y : Submodule 𝕜 X} {P : X →L[𝕜] X} :
    IsMinimalProjection Y P ↔
      P ∈ projectionsOnto Y ∧ ‖P‖ = sInf ((‖·‖) '' projectionsOnto Y) := by
  rw [isMinimalProjection_iff]
  refine and_congr_right fun hP ↦ ⟨fun hmin ↦ le_antisymm ?_ ?_, fun heq Q hQ ↦ ?_⟩
  · have hne : (projectionsOnto Y).Nonempty := ⟨P, hP⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hmin Q hQ
  · exact csInf_le (bddBelow_image_norm_projectionsOnto Y) ⟨P, hP, rfl⟩
  · rw [heq]
    exact csInf_le (bddBelow_image_norm_projectionsOnto Y) ⟨Q, hQ, rfl⟩

end Projections

section InjectivityBridge

variable {𝕜 : Type u} [RCLike 𝕜]
  {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Subspace `μ`-injectivity inside a `1`-injective Banach space.** If `X` is a `1`-injective
Banach space over `[RCLike 𝕜]`, `Y ⊆ X` is a complete subspace, and `1 ≤ μ`, then `Y` is
`μ`-injective if and only if there exists an endomorphism projection `P ∈ projectionsOnto Y`
with `‖P‖ ≤ μ`. -/
theorem isLambdaInjective_iff_exists_projectionOnto (Y : Submodule 𝕜 X) [CompleteSpace Y]
    (hX : NormedSpace.IsLambdaInjective 𝕜 1 X) {μ : ℝ} (hμ : 1 ≤ μ) :
    NormedSpace.IsLambdaInjective 𝕜 μ Y ↔ ∃ P ∈ projectionsOnto Y, ‖P‖ ≤ μ := by
  rw [NormedSpace.isLambdaInjective_iff_exists_retraction hX Y.subtypeₗᵢ hμ]
  constructor
  · rintro ⟨R, hR, hRnorm⟩
    refine ⟨Y.subtypeL.comp R, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (R x).property
    · intro y hy
      exact congrArg Subtype.val (hR ⟨y, hy⟩)
    · rwa [norm_subtypeL_comp_eq]
  · rintro ⟨P, hP, hPnorm⟩
    let R : X →L[𝕜] Y := P.codRestrict Y fun x ↦ hP.1 ⟨x, rfl⟩
    refine ⟨R, fun y ↦ Subtype.ext (hP.2 y y.property), ?_⟩
    rwa [norm_codRestrict_eq]

end InjectivityBridge

section Conjugation

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
  {X : Type v} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Z : Type w} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

private lemma conjContinuousLinearMap_mem_projectionsOnto
    {A B : Type*} [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup B] [NormedSpace 𝕜 B]
    {M : Submodule 𝕜 A} (V : A ≃ₗᵢ[𝕜] B) {P : A →L[𝕜] A} (hP : P ∈ projectionsOnto M) :
    LinearIsometryEquiv.conjContinuousLinearMap V P ∈
      projectionsOnto (M.map V.toLinearEquiv.toLinearMap) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨P (V.symm b), hP.1 ⟨V.symm b, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    change V (P (V.symm (V y))) = V y
    rw [V.symm_apply_apply, hP.2 y hy]

/-- Conjugation by `U : X ≃ₗᵢ[𝕜] Z` maps `projectionsOnto Y` onto
`projectionsOnto (Y.map U.toLinearEquiv.toLinearMap)`. -/
theorem mem_projectionsOnto_iff_conjContinuousLinearMap (Y : Submodule 𝕜 X) (U : X ≃ₗᵢ[𝕜] Z)
    {P : X →L[𝕜] X} :
    P ∈ projectionsOnto Y ↔
      LinearIsometryEquiv.conjContinuousLinearMap U P ∈
        projectionsOnto (Y.map U.toLinearEquiv.toLinearMap) := by
  constructor
  · exact conjContinuousLinearMap_mem_projectionsOnto U
  · intro hUP
    have hsymm := conjContinuousLinearMap_mem_projectionsOnto U.symm hUP
    have hmap :
        (Y.map U.toLinearEquiv.toLinearMap).map U.symm.toLinearEquiv.toLinearMap = Y := by
      ext x
      simp
    rwa [LinearIsometryEquiv.conjContinuousLinearMap_symm_comp U, hmap] at hsymm

/-- Conjugation by `U : X ≃ₗᵢ[𝕜] Z` preserves minimal projections: `P` is a minimal projection
onto `Y` if and only if `LinearIsometryEquiv.conjContinuousLinearMap U P` is a minimal projection
onto `Y.map U.toLinearEquiv.toLinearMap`. -/
theorem isMinimalProjection_iff_conjContinuousLinearMap (Y : Submodule 𝕜 X) (U : X ≃ₗᵢ[𝕜] Z)
    {P : X →L[𝕜] X} :
    IsMinimalProjection Y P ↔
      IsMinimalProjection (Y.map U.toLinearEquiv.toLinearMap)
        (LinearIsometryEquiv.conjContinuousLinearMap U P) := by
  simp only [isMinimalProjection_iff, ← mem_projectionsOnto_iff_conjContinuousLinearMap Y U,
    LinearIsometryEquiv.norm_conjContinuousLinearMap U]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩
  · have hQ' : LinearIsometryEquiv.conjContinuousLinearMap U.symm Q ∈ projectionsOnto Y := by
      rw [mem_projectionsOnto_iff_conjContinuousLinearMap Y U]
      simpa using hQ
    simpa using h (LinearIsometryEquiv.conjContinuousLinearMap U.symm Q) hQ'
  · simpa using h (LinearIsometryEquiv.conjContinuousLinearMap U Q)
      ((mem_projectionsOnto_iff_conjContinuousLinearMap Y U).1 hQ)

/-- Existence of a minimal projection onto `Y` is invariant under transporting `Y` by a linear
isometric equivalence `U : X ≃ₗᵢ[𝕜] Z`. -/
theorem exists_isMinimalProjection_iff_map (Y : Submodule 𝕜 X) (U : X ≃ₗᵢ[𝕜] Z) :
    (∃ P, IsMinimalProjection Y P) ↔
      ∃ Q, IsMinimalProjection (Y.map U.toLinearEquiv.toLinearMap) Q := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨LinearIsometryEquiv.conjContinuousLinearMap U P,
      (isMinimalProjection_iff_conjContinuousLinearMap Y U).1 hP⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨LinearIsometryEquiv.conjContinuousLinearMap U.symm Q, ?_⟩
    rw [isMinimalProjection_iff_conjContinuousLinearMap Y U]
    simpa using hQ

/-- The set of operator norms of projections onto `Y` coincides with the set of operator norms of
projections onto `Y.map U.toLinearEquiv.toLinearMap`. -/
theorem image_norm_projectionsOnto_map (Y : Submodule 𝕜 X) (U : X ≃ₗᵢ[𝕜] Z) :
    (‖·‖) '' projectionsOnto (Y.map U.toLinearEquiv.toLinearMap) =
      (‖·‖) '' projectionsOnto Y := by
  ext r
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨LinearIsometryEquiv.conjContinuousLinearMap U.symm Q, ?_,
      LinearIsometryEquiv.norm_conjContinuousLinearMap U.symm Q⟩
    rw [mem_projectionsOnto_iff_conjContinuousLinearMap Y U]
    simpa using hQ
  · rintro ⟨P, hP, rfl⟩
    exact ⟨LinearIsometryEquiv.conjContinuousLinearMap U P,
      (mem_projectionsOnto_iff_conjContinuousLinearMap Y U).1 hP,
      LinearIsometryEquiv.norm_conjContinuousLinearMap U P⟩

/-- Transporting `Y` by a linear isometric equivalence `U : X ≃ₗᵢ[𝕜] Z` preserves the real infimum
`sInf ((‖·‖) '' projectionsOnto ·)` of projection norms. -/
theorem sInf_norm_projectionsOnto_map (Y : Submodule 𝕜 X) (U : X ≃ₗᵢ[𝕜] Z) :
    sInf ((‖·‖) '' projectionsOnto (Y.map U.toLinearEquiv.toLinearMap)) =
      sInf ((‖·‖) '' projectionsOnto Y) :=
  congrArg sInf (image_norm_projectionsOnto_map Y U)

end Conjugation

end Submodule

end PaperLib
