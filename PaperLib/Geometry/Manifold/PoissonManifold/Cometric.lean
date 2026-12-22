module

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic

/-!
# Smooth Nondegenerate Cotangent Metrics (Cometrics) and Warped Cometrics

Let `M` be a `C^∞` real manifold modeled on `I : ModelWithCorners ℝ E H`. This module develops
smooth symmetric nondegenerate bilinear forms on the cotangent bundle `T^* M` (cometrics) without
positivity assumptions, their musical isomorphisms, the canonical cometric induced by a tangent
pseudo-Riemannian metric, and contravariant warped product cometrics
`g^f = g_B^h + (f^h)^{-2} g_F^v`:

1. **Cotangent nondegenerate metrics**: `TauCeti.Manifold.CotangentNondegenerateMetric`, smooth
   pairings `eval` and `normSq` on `SmoothForm I M ℝ 1`, and basis-free `metricTrace`.
2. **Musical isomorphisms and smoothness**: `flat`, `sharp`, `isInvertible`, `contMDiff_inverse`,
   and `contMDiff_sharp` for finite-dimensional `E`.
3. **Tangent-to-cotangent cometric bridge**: `ContMDiffNondegenerateMetric.cometric` and its
   pointwise pairing formula `g̃.cometric x α β = α (g̃.sharp x β)`.
4. **Warped product cometrics**: `CotangentNondegenerateMetric.warped` on `M₁ × M₂`, identifying
   `(warpedNondegenerateMetric g₁ f hf hf₀ g₂).cometric` with
   `g₁.cometric.warped f hf hf₀ g₂.cometric`.

## Main declarations

- `TauCeti.Manifold.CotangentNondegenerateMetric`, `CotangentNondegenerateMetric.eval`,
  `CotangentNondegenerateMetric.normSq`, `CotangentNondegenerateMetric.flat`,
  `CotangentNondegenerateMetric.sharp`, `CotangentNondegenerateMetric.contMDiff_inverse`,
  `CotangentNondegenerateMetric.metricTrace`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.cometric`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.cometric_apply`.
- `TauCeti.Manifold.CotangentNondegenerateMetric.warped`,
  `TauCeti.Manifold.warpedNondegenerateMetric_cometric`.

## References

* B. Pal, P. Kumar, *Characterization of Einstein Poisson warped product space*,
  arXiv:2201.13134 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.Manifold

section CotangentMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- A smooth field of symmetric nondegenerate real bilinear forms on the cotangent bundle `T^* M`
(a pseudo-Riemannian cometric). No positivity or signature is assumed. -/
structure CotangentNondegenerateMetric where
  /-- The smooth section of continuous bilinear forms on the cotangent fibres. -/
  toContMDiffSection :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ,
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ⟯
  /-- Symmetry of the bilinear form in every cotangent fibre. -/
  symm (x : M) : (toContMDiffSection x).toBilinForm.IsSymm
  /-- Nondegeneracy of the bilinear form in every cotangent fibre. -/
  nondegenerate (x : M) : (toContMDiffSection x).toBilinForm.Nondegenerate

namespace CotangentNondegenerateMetric

instance : CoeFun (CotangentNondegenerateMetric I M) fun _ ↦
    (x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ where
  coe g := g.toContMDiffSection

/-- The underlying field of cotangent bilinear forms is smooth. -/
theorem contMDiff (g : CotangentNondegenerateMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) x (g x)) :=
  g.toContMDiffSection.contMDiff

/-- Evaluation of a smooth cotangent metric is symmetric in its covector arguments. -/
theorem apply_comm (g : CotangentNondegenerateMetric I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : g x α β = g x β α :=
  (g.symm x).eq α β

/-- Smooth cotangent metrics are equal when all their fibrewise pairings agree. -/
@[ext]
theorem ext {g h : CotangentNondegenerateMetric I M}
    (heq : ∀ x α β, g x α β = h x α β) : g = h := by
  cases g with
  | mk gs gsymm gnond =>
    cases h with
    | mk hs hsymm hnond =>
      congr 1
      apply ContMDiffSection.ext
      intro x
      ext α β
      exact heq x α β

/-- Smoothness of the pointwise pairing of two smooth cotangent sections under `g`. -/
theorem contMDiff_apply_sections (g : CotangentNondegenerateMetric I M)
    (α β : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g x (α x) (β x)) := fun x ↦ by
  have h := (g.contMDiff x).clm_bundle_apply₂ (α.contMDiff x) (β.contMDiff x)
  simpa [contMDiffAt_section_iff] using h

/-- Smooth pairing `g(α, β) ∈ C^∞⟮I, M; ℝ⟯` of two smooth one-forms under a cotangent metric `g`. -/
def eval (g : CotangentNondegenerateMetric I M) (α β : SmoothForm I M ℝ 1) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ g x (SmoothForm.degreeOneEquiv α x) (SmoothForm.degreeOneEquiv β x),
    g.contMDiff_apply_sections (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv β)⟩

/-- Pointwise evaluation formula for `CotangentNondegenerateMetric.eval`. -/
@[simp, grind =]
theorem eval_apply (g : CotangentNondegenerateMetric I M) (α β : SmoothForm I M ℝ 1) (x : M) :
    g.eval α β x = g x (SmoothForm.degreeOneEquiv α x) (SmoothForm.degreeOneEquiv β x) := by rfl

/-- Symmetry of `g.eval` on smooth one-forms. -/
theorem eval_comm (g : CotangentNondegenerateMetric I M) (α β : SmoothForm I M ℝ 1) :
    g.eval α β = g.eval β α :=
  ContMDiffMap.ext fun x ↦ g.apply_comm x _ _

/-- `C^∞⟮I, M; ℝ⟯`-bilinear pairing map induced by a cotangent metric `g` on
`SmoothForm I M ℝ 1`. -/
def evalLinear (g : CotangentNondegenerateMetric I M) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun α :=
    { toFun := fun β ↦ g.eval α β
      map_add' := fun β₁ β₂ ↦ ContMDiffMap.ext fun x ↦ by
        simp only [eval_apply, map_add, ContMDiffSection.coe_add, Pi.add_apply,
          ContMDiffMap.coe_add]
      map_smul' := fun f β ↦ ContMDiffMap.ext fun x ↦ by
        simp only [eval_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
          ContMDiffSection.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul,
          ContMDiffMap.coe_mul, Pi.mul_apply] }
  map_add' α₁ α₂ := LinearMap.ext fun β ↦ ContMDiffMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, eval_apply, map_add, ContMDiffSection.coe_add,
      Pi.add_apply, LinearMap.add_apply, ContMDiffMap.coe_add, add_apply]
  map_smul' f α := LinearMap.ext fun β ↦ ContMDiffMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, eval_apply,
      SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply, map_smul,
      LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
      smul_apply]

/-- Evaluation formula for `CotangentNondegenerateMetric.evalLinear`. -/
@[simp, grind =]
theorem evalLinear_apply (g : CotangentNondegenerateMetric I M) (α β : SmoothForm I M ℝ 1) :
    g.evalLinear α β = g.eval α β := by rfl

/-- Squared norm `‖α‖²_g = g(α, α) ∈ C^∞⟮I, M; ℝ⟯` of a smooth one-form under `g`. -/
def normSq (g : CotangentNondegenerateMetric I M) (α : SmoothForm I M ℝ 1) : C^∞⟮I, M; ℝ⟯ :=
  g.eval α α

/-- Pointwise evaluation formula for `CotangentNondegenerateMetric.normSq`. -/
@[simp, grind =]
theorem normSq_apply (g : CotangentNondegenerateMetric I M) (α : SmoothForm I M ℝ 1) (x : M) :
    g.normSq α x = g x (SmoothForm.degreeOneEquiv α x) (SmoothForm.degreeOneEquiv α x) := by rfl

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The flat musical isomorphism `T^*_x M ≃ₗ[ℝ] (T^*_x M)^*` induced by a cotangent metric `g`
at `x`. -/
def flat (g : CotangentNondegenerateMetric I M) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  (g x).toBilinForm.toDual (g.nondegenerate x)

/-- The sharp musical isomorphism `(T^*_x M)^* ≃ₗ[ℝ] T^*_x M` inverse to `g.flat x`. -/
def sharp (g : CotangentNondegenerateMetric I M) (x : M) :
    Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  (g.flat x).symm

/-- Flat undoes sharp on cotangent dual functionals. -/
@[simp]
theorem flat_sharp_apply (g : CotangentNondegenerateMetric I M) (x : M)
    (φ : Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ)) : g.flat x (g.sharp x φ) = φ :=
  (g.flat x).apply_symm_apply φ

/-- Sharp undoes flat on cotangent vectors. -/
@[simp]
theorem sharp_flat_apply (g : CotangentNondegenerateMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : g.sharp x (g.flat x α) = α :=
  (g.flat x).symm_apply_apply α

/-- The flat musical isomorphism evaluates as the cotangent metric pairing. -/
@[simp]
theorem flat_apply_apply (g : CotangentNondegenerateMetric I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : g.flat x α β = g x α β := by rfl

/-- The sharp representative of a functional on `T^*_x M` pairs with every covector to give that
functional. -/
@[simp]
theorem apply_sharp_apply (g : CotangentNondegenerateMetric I M) (x : M)
    (φ : Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ)) (β : TangentSpace I x →L[ℝ] ℝ) :
    g x (g.sharp x φ) β = φ β := by
  rw [← g.flat_apply_apply, flat_sharp_apply]

/-- By symmetry, the sharp representative also pairs on the right to give `φ`. -/
@[simp]
theorem apply_apply_sharp (g : CotangentNondegenerateMetric I M) (x : M)
    (φ : Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ)) (α : TangentSpace I x →L[ℝ] ℝ) :
    g x α (g.sharp x φ) = φ α := by
  rw [g.apply_comm, g.apply_sharp_apply]

/-- Characterization of `g.sharp x φ` by pairing against all covectors. -/
theorem eq_sharp_iff (g : CotangentNondegenerateMetric I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) (φ : Module.Dual ℝ (TangentSpace I x →L[ℝ] ℝ)) :
    α = g.sharp x φ ↔ ∀ β, g x α β = φ β := by
  constructor
  · rintro rfl β; exact g.apply_sharp_apply x φ β
  · intro h
    apply (g.flat x).injective
    ext β
    rw [g.flat_apply_apply, h, flat_sharp_apply]

/-- Each fibre map `g x : T^*_x M →L[ℝ] (T^*_x M) →L[ℝ] ℝ` is invertible. -/
theorem isInvertible (g : CotangentNondegenerateMetric I M) (x : M) : (g x).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_separatingLeft (g.nondegenerate x).1

/-- The inverse of `g x` agrees with `g.sharp x`. -/
@[simp]
theorem inverse_apply (g : CotangentNondegenerateMetric I M) (x : M)
    (φ : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) :
    (g x).inverse φ = g.sharp x φ := by
  rw [g.eq_sharp_iff]
  intro β
  rw [(g.isInvertible x).self_apply_inverse, ContinuousLinearMap.coe_coe]

/-- The fibrewise inverses of a cotangent metric form a smooth section of
`Hom((T^* M)^*, T^* M)`. -/
theorem contMDiff_inverse (g : CotangentNondegenerateMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, ((E →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun x ↦ TotalSpace.mk' (((E →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M ↦ ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))
        x (g x).inverse) :=
  ContMDiff.clm_bundle_inverse (b := fun x ↦ x) (ϕ := fun x ↦ g x) g.contMDiff g.isInvertible

/-- Raising the index of a smooth section of `(T^* M)^*` via `g.sharp` yields a smooth cotangent
section. -/
theorem contMDiff_sharp (g : CotangentNondegenerateMetric I M)
    {Φ : (x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hΦ : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] ℝ)
        (E := fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) x (Φ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (g.sharp x (Φ x))) := by
  simp_rw [← g.inverse_apply]
  exact fun x ↦ (g.contMDiff_inverse x).clm_bundle_apply (hΦ x)

/-- Agreement between `g.sharp x` and `LinearMap.BilinForm.metricSharp`. -/
theorem sharp_eq_metricSharp (g : CotangentNondegenerateMetric I M) (x : M) :
    g.sharp x = (g x).toBilinForm.metricSharp (g.nondegenerate x) :=
  LinearEquiv.ext fun φ ↦ by
    symm
    rw [g.eq_sharp_iff]
    intro β
    exact LinearMap.BilinForm.apply_metricSharp_apply (g x).toBilinForm (g.nondegenerate x) φ β

/-- Basis-free metric trace of a bilinear form `B` on `T^*_x M` with respect to `g`. -/
def metricTrace (g : CotangentNondegenerateMetric I M) (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ)) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x) B

/-- Additivity of `CotangentNondegenerateMetric.metricTrace`. -/
@[simp]
theorem metricTrace_add (g : CotangentNondegenerateMetric I M) (x : M)
    (B₁ B₂ : LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ)) :
    g.metricTrace x (B₁ + B₂) = g.metricTrace x B₁ + g.metricTrace x B₂ := by
  simp [metricTrace]

/-- Scalar multiplication compatibility of `CotangentNondegenerateMetric.metricTrace`. -/
@[simp]
theorem metricTrace_smul (g : CotangentNondegenerateMetric I M) (x : M) (c : ℝ)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ)) :
    g.metricTrace x (c • B) = c * g.metricTrace x B := by
  simp [metricTrace]

/-- Vanishing of `CotangentNondegenerateMetric.metricTrace` on the zero bilinear form. -/
@[simp]
theorem metricTrace_zero (g : CotangentNondegenerateMetric I M) (x : M) :
    g.metricTrace x 0 = 0 := by
  simp [metricTrace]

/-- The metric trace of `g x` itself equals `dim M = finrank ℝ E`. -/
@[simp]
theorem metricTrace_self (g : CotangentNondegenerateMetric I M) (x : M) :
    g.metricTrace x (g x).toBilinForm = (Module.finrank ℝ E : ℝ) := by
  simp only [metricTrace, LinearMap.BilinForm.metricTrace_self]
  have e : (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
    LinearEquiv.ofBijective (ContinuousLinearMap.coeLM ℝ)
      ⟨ContinuousLinearMap.coe_injective, fun f ↦ ⟨f.toContinuousLinearMap, rfl⟩⟩
  rw [e.finrank_eq, Subspace.dual_finrank_eq]
  rfl

/-- The metric trace of a rank-one bilinear form `g.flat x α ⊗ g.flat x β` equals `g x α β`. -/
@[simp]
theorem metricTrace_smulRight (g : CotangentNondegenerateMetric I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.metricTrace x ((g.flat x α).smulRight (g.flat x β)) = g x α β := by
  simp only [metricTrace, LinearMap.BilinForm.metricTrace_smulRight]
  rw [← g.sharp_eq_metricSharp, g.sharp_flat_apply, g.flat_apply_apply]

/-- Dual-basis expansion for `CotangentNondegenerateMetric.metricTrace`. -/
theorem metricTrace_eq_sum_dualBasis (g : CotangentNondegenerateMetric I M) (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x →L[ℝ] ℝ)) :
    g.metricTrace x B =
      ∑ i, B ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) :=
  LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) B b

/-- Pseudo-orthonormal basis formula for `CotangentNondegenerateMetric.metricTrace`. -/
theorem metricTrace_eq_sum_pseudoOrthonormal (g : CotangentNondegenerateMetric I M) (x : M)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x →L[ℝ] ℝ)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    g.metricTrace x B = ∑ i, ε i * B (b i) (b i) :=
  LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) B b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)

end FiniteDimensional

end CotangentNondegenerateMetric

end CotangentMetric

/-! ### Cometric induced by a tangent nondegenerate metric -/

section TangentToCotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def evalDualBilin (L : (E →L[ℝ] ℝ) →L[ℝ] E) :
    (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun α β ↦ α (L β))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul])).mkContinuous₂ ‖L‖ fun α β ↦ by
    calc ‖α (L β)‖ ≤ ‖α‖ * ‖L β‖ := α.le_opNorm _
      _ ≤ ‖α‖ * (‖L‖ * ‖β‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
      _ = ‖L‖ * ‖α‖ * ‖β‖ := by ring

private def clmEvalPrecomp :
    ((E →L[ℝ] ℝ) →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := evalDualBilin
      map_add' := fun L₁ L₂ ↦ ContinuousLinearMap.ext fun α ↦ ContinuousLinearMap.ext fun β ↦ by
        change α ((L₁ + L₂) β) = α (L₁ β) + α (L₂ β)
        rw [add_apply, map_add]
      map_smul' := fun c L ↦ ContinuousLinearMap.ext fun α ↦ ContinuousLinearMap.ext fun β ↦ by
        change α ((c • L) β) = c • α (L β)
        rw [smul_apply, map_smul] }
    1 fun L ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun α ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦ ?_
      change ‖α (L β)‖ ≤ ‖L‖ * ‖α‖ * ‖β‖
      calc ‖α (L β)‖ ≤ ‖α‖ * ‖L β‖ := α.le_opNorm _
        _ ≤ ‖α‖ * (‖L‖ * ‖β‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
        _ = ‖L‖ * ‖α‖ * ‖β‖ := by ring

/-- Smoothness of `(x, α, β) ↦ α (S x β)` for any smooth section `S` of `Hom(T^* M, TM)`. -/
private lemma contMDiff_evalDualHom
    (S : (x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x)
    (hS : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) x (S x))) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
        (E := fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
        x ((LinearMap.mk₂ ℝ (fun α β ↦ α (S x β))
          (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
          (fun _ _ _ ↦ by simp only [map_add])
          (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul])).toContinuousBilinearMap)) := by
  intro x₀
  rw [contMDiffAt_section_iff]
  have hS_at := hS x₀
  rw [contMDiffAt_section_iff] at hS_at
  have hcomp := (clmEvalPrecomp (E := E)).contDiff.contMDiff.contMDiffAt.comp x₀ hS_at
  apply hcomp.congr_of_eventuallyEq
  let eT := trivializationAt E (TangentSpace I : M → Type _) x₀
  let eR := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀
  let eC := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  filter_upwards [eT.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀)] with x hx
  have hx' : x ∈ eC.baseSet := ⟨hx, Set.mem_univ x⟩
  refine ContinuousLinearMap.ext fun α ↦ ContinuousLinearMap.ext fun β ↦ ?_
  change ContinuousLinearMap.inCoordinates (E →L[ℝ] ℝ) (fun y ↦ TangentSpace I y →L[ℝ] ℝ)
      ((E →L[ℝ] ℝ) →L[ℝ] ℝ) (fun y ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] Bundle.Trivial M ℝ y)
      x₀ x x₀ x _ α β = _
  rw [inCoordinates_apply_eq₂ (F₁ := E →L[ℝ] ℝ) (F₂ := E →L[ℝ] ℝ) (F₃ := ℝ)
    (E₁ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    (E₃ := Bundle.Trivial M ℝ) hx' hx' (Set.mem_univ x)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]
  let eHom := trivializationAt ((E →L[ℝ] ℝ) →L[ℝ] E)
    (fun y : M ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] TangentSpace I y) x₀
  have hcoord : (eHom ⟨x, S x⟩).2 β =
      eT.continuousLinearMapAt ℝ x (S x (eC.symmL ℝ x β)) := by
    change ContinuousLinearMap.inCoordinates (E →L[ℝ] ℝ)
      (fun y ↦ TangentSpace I y →L[ℝ] ℝ) E (TangentSpace I : M → Type _) x₀ x x₀ x (S x) β = _
    rw [ContinuousLinearMap.inCoordinates_eq hx' hx, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply ℝ eT x,
      Trivialization.linearMapAt_apply, eC.symmL_apply (R := ℝ) hx']
    simp only [hx, ↓reduceIte]
    rfl
  have hlhs : ((trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).symm x α)
      (S x ((trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).symm x β)) =
      (eC.symmL ℝ x α) (S x (eC.symmL ℝ x β)) := by
    rw [← eC.symmL_apply (R := ℝ) hx', ← eC.symmL_apply (R := ℝ) hx']
  rw [hlhs]
  change (eC.symmL ℝ x α) (S x (eC.symmL ℝ x β)) = α ((eHom ⟨x, S x⟩).2 β)
  rw [hcoord]
  have hα : eC.symmL ℝ x α =
      (eR.symmL ℝ x).comp (α.comp (eT.continuousLinearMapAt ℝ x)) :=
    Bundle.Trivialization.continuousLinearMap_symmL eT eR x α
  have heR : eR.symmL ℝ x = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [eR, Trivial.fiberBundle_trivializationAt']
  rw [hα, heR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]

/-- The smooth cotangent metric (cometric) induced by a tangent nondegenerate metric `g̃` via
`g(α, β) = α(g̃.sharp x β) = g̃(g̃.sharp x α, g̃.sharp x β)`. -/
def ContMDiffNondegenerateMetric.cometric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    CotangentNondegenerateMetric I M where
  toContMDiffSection :=
    ⟨fun x ↦ (LinearMap.mk₂ ℝ (fun α β ↦ α (g.sharp x β))
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_add, map_add])
        (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_smul, map_smul,
          smul_eq_mul])).toContinuousBilinearMap,
      (contMDiff_evalDualHom (fun x ↦ (g x).inverse.comp (ContinuousLinearMap.id ℝ _)) (by
        have h := g.isStrong.contMDiff_inverse
        simpa only [ContinuousLinearMap.comp_id] using h)).congr fun x ↦
        congrArg (TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) x)
          (ContinuousLinearMap.ext fun α ↦ ContinuousLinearMap.ext fun β ↦ by
            change α (g.sharp x β) = α (((g x).inverse.comp (ContinuousLinearMap.id ℝ _)) β)
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, g.inverse_apply])⟩
  symm x := ⟨fun α β ↦ by
    change α.toLinearMap (g.sharp x β.toLinearMap) = β.toLinearMap (g.sharp x α.toLinearMap)
    rw [← g.apply_sharp_apply x α.toLinearMap (g.sharp x β.toLinearMap), g.apply_comm,
      g.apply_sharp_apply]⟩
  nondegenerate x := by
    have hleft : ∀ α : TangentSpace I x →L[ℝ] ℝ,
        (∀ β : TangentSpace I x →L[ℝ] ℝ, α (g.sharp x β) = 0) → α = 0 := by
      intro α hα
      ext v
      simpa [g.sharp_flat_apply] using hα (g.flat x v).toContinuousLinearMap
    refine ⟨fun α hα ↦ hleft α fun β ↦ hα β, fun β hβ ↦ hleft β fun α ↦ ?_⟩
    have h : α.toLinearMap (g.sharp x β.toLinearMap) = 0 := hβ α
    change β.toLinearMap (g.sharp x α.toLinearMap) = 0
    rwa [← g.apply_sharp_apply x α.toLinearMap (g.sharp x β.toLinearMap), g.apply_comm,
      g.apply_sharp_apply] at h

/-- Pointwise evaluation formula for `ContMDiffNondegenerateMetric.cometric`. -/
@[simp, grind =]
theorem ContMDiffNondegenerateMetric.cometric_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.cometric x α β = α (g.sharp x β) := by
  simp only [ContMDiffNondegenerateMetric.cometric]
  rfl

/-- Equivalent symmetric pairing formula `g.cometric x α β = g x (g.sharp x α) (g.sharp x β)`. -/
theorem ContMDiffNondegenerateMetric.cometric_apply_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.cometric x α β = g x (g.sharp x α) (g.sharp x β) := by
  rw [cometric_apply, g.apply_sharp_apply]
  rfl

/-- Pairing `g.flat x v` and `g.flat x w` under `g.cometric` recovers `g x v w`. -/
theorem ContMDiffNondegenerateMetric.cometric_flat_flat
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v w : TangentSpace I x) :
    g.cometric x (g.flat x v).toContinuousLinearMap (g.flat x w).toContinuousLinearMap =
      g x v w := by
  rw [cometric_apply]
  change (g.flat x v) (g.sharp x (g.flat x w)) = g x v w
  rw [g.sharp_flat_apply, g.flat_apply_apply]

/-- The sharp map of `g.cometric` sends the canonical double-dual evaluation `α ↦ α v` to
`g.flat x v`. -/
@[simp]
theorem ContMDiffNondegenerateMetric.cometric_sharp_eval
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) :
    g.cometric.sharp x
      { toFun := fun (α : TangentSpace I x →L[ℝ] ℝ) ↦ α v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } = (g.flat x v).toContinuousLinearMap := by
  symm
  rw [g.cometric.eq_sharp_iff]
  intro β
  change g.cometric x (g.flat x v).toContinuousLinearMap β = β v
  rw [cometric_apply]
  change (g.flat x v) (g.sharp x β) = β v
  rw [g.flat_apply_apply, g.apply_comm, g.apply_sharp_apply]
  rfl

end TangentToCotangent

/-! ### Warped product cometrics -/

section WarpedCometric

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Splitting of the cotangent fibre `T^*_{(x, y)} (M₁ × M₂) ≃L[ℝ] T^*_x M₁ × T^*_y M₂`. -/
@[expose] def cotangentSpaceProdEquiv (p : M₁ × M₂) :
    (TangentSpace (I₁.prod I₂) p →L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I₁ p.1 →L[ℝ] ℝ) × (TangentSpace I₂ p.2 →L[ℝ] ℝ) :=
  ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).arrowCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (ContinuousLinearMap.coprodEquivL (S := ℝ)).symm

@[simp]
theorem cotangentSpaceProdEquiv_fst_apply (p : M₁ × M₂)
    (α : TangentSpace (I₁.prod I₂) p →L[ℝ] ℝ) (v₁ : TangentSpace I₁ p.1) :
    (cotangentSpaceProdEquiv p α).1 v₁ =
      α ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (v₁, 0)) := by
  have h := congrArg (fun φ ↦ φ (v₁, (0 : TangentSpace I₂ p.2)))
    ((ContinuousLinearMap.coprodEquivL (S := ℝ)).apply_symm_apply
      (((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).arrowCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)) α))
  rw [ContinuousLinearMap.coprodEquivL_apply_apply] at h
  calc (cotangentSpaceProdEquiv p α).1 v₁
      = (cotangentSpaceProdEquiv p α).1 v₁ + (cotangentSpaceProdEquiv p α).2 0 := by
          rw [map_zero, add_zero]
    _ = (((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).arrowCongr
          (ContinuousLinearEquiv.refl ℝ ℝ)) α) (v₁, (0 : TangentSpace I₂ p.2)) := h
    _ = α ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (v₁, 0)) :=
          (ContinuousLinearEquiv.arrowCongr_apply
            (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p)
            (ContinuousLinearEquiv.refl ℝ ℝ) α (v₁, 0)).trans rfl

@[simp]
theorem cotangentSpaceProdEquiv_snd_apply (p : M₁ × M₂)
    (α : TangentSpace (I₁.prod I₂) p →L[ℝ] ℝ) (v₂ : TangentSpace I₂ p.2) :
    (cotangentSpaceProdEquiv p α).2 v₂ =
      α ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (0, v₂)) := by
  have h := congrArg (fun φ ↦ φ ((0 : TangentSpace I₁ p.1), v₂))
    ((ContinuousLinearMap.coprodEquivL (S := ℝ)).apply_symm_apply
      (((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).arrowCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)) α))
  rw [ContinuousLinearMap.coprodEquivL_apply_apply] at h
  calc (cotangentSpaceProdEquiv p α).2 v₂
      = (cotangentSpaceProdEquiv p α).1 0 + (cotangentSpaceProdEquiv p α).2 v₂ := by
          rw [map_zero, zero_add]
    _ = (((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).arrowCongr
          (ContinuousLinearEquiv.refl ℝ ℝ)) α) ((0 : TangentSpace I₁ p.1), v₂) := h
    _ = α ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (0, v₂)) :=
          (ContinuousLinearEquiv.arrowCongr_apply
            (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p)
            (ContinuousLinearEquiv.refl ℝ ℝ) α (0, v₂)).trans rfl

@[simp]
theorem cotangentSpaceProdEquiv_symm_apply (p : M₁ × M₂)
    (α₁ : TangentSpace I₁ p.1 →L[ℝ] ℝ) (α₂ : TangentSpace I₂ p.2 →L[ℝ] ℝ)
    (v : TangentSpace (I₁.prod I₂) p) :
    (cotangentSpaceProdEquiv p).symm (α₁, α₂) v =
      α₁ (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p v).1 +
        α₂ (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p v).2 := by
  let eT := TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p
  let β := (cotangentSpaceProdEquiv p).symm (α₁, α₂)
  have hβ : cotangentSpaceProdEquiv p β = (α₁, α₂) :=
    (cotangentSpaceProdEquiv p).apply_symm_apply (α₁, α₂)
  have hv : v = eT.symm ((eT v).1, 0) + eT.symm (0, (eT v).2) := by
    apply eT.injective
    simp [eT.apply_symm_apply]
  calc β v = β (eT.symm ((eT v).1, 0)) + β (eT.symm (0, (eT v).2)) := by
        conv_lhs => rw [hv, map_add]
    _ = (cotangentSpaceProdEquiv p β).1 (eT v).1 + (cotangentSpaceProdEquiv p β).2 (eT v).2 := by
        rw [cotangentSpaceProdEquiv_fst_apply, cotangentSpaceProdEquiv_snd_apply]
    _ = α₁ (eT v).1 + α₂ (eT v).2 := by rw [hβ]

variable [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂]

private def warpedCotangentBilinear
    (g₁ : CotangentNondegenerateMetric I₁ M₁)
    (f : M₁ → ℝ)
    (g₂ : CotangentNondegenerateMetric I₂ M₂)
    (p : M₁ × M₂) :
    (TangentSpace (I₁.prod I₂) p →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace (I₁.prod I₂) p →L[ℝ] ℝ) →L[ℝ] ℝ :=
  let e := cotangentSpaceProdEquiv (I₁ := I₁) (I₂ := I₂) p
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    ((ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
      ((g₁ p.1).prodMap ((f p.1 ^ 2)⁻¹ • g₂ p.2)))

private lemma warpedCotangentBilinear_apply
    (g₁ : CotangentNondegenerateMetric I₁ M₁) (f : M₁ → ℝ)
    (g₂ : CotangentNondegenerateMetric I₂ M₂) (p : M₁ × M₂)
    (α β : TangentSpace (I₁.prod I₂) p →L[ℝ] ℝ) :
    warpedCotangentBilinear g₁ f g₂ p α β =
      g₁ p.1 (cotangentSpaceProdEquiv p α).1 (cotangentSpaceProdEquiv p β).1 +
        (f p.1 ^ 2)⁻¹ *
          g₂ p.2 (cotangentSpaceProdEquiv p α).2 (cotangentSpaceProdEquiv p β).2 := rfl

private lemma trivializationAt_cotangentSpaceProdEquiv_fst (p₀ q : M₁ × M₂)
    (hq : q ∈
      (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂) : M₁ × M₂ → Type _) p₀).baseSet)
    (γ : E₁ × E₂ →L[ℝ] ℝ) :
    (cotangentSpaceProdEquiv q
      ((trivializationAt (E₁ × E₂ →L[ℝ] ℝ)
        (fun w : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) w →L[ℝ] ℝ) p₀).symmL ℝ q γ)).1 =
      (trivializationAt (E₁ →L[ℝ] ℝ)
        (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ) p₀.1).symmL ℝ q.1
          ((ContinuousLinearMap.coprodEquivL ℝ).symm γ).1 := by
  let eT := trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂) : M₁ × M₂ → Type _) p₀
  let eT₁ := trivializationAt E₁ (TangentSpace I₁ : M₁ → Type _) p₀.1
  let eT₂ := trivializationAt E₂ (TangentSpace I₂ : M₂ → Type _) p₀.2
  let eR := trivializationAt ℝ (Bundle.Trivial (M₁ × M₂) ℝ) p₀
  let eR₁ := trivializationAt ℝ (Bundle.Trivial M₁ ℝ) p₀.1
  have hq' : q ∈ (chartAt (ModelProd H₁ H₂) p₀).source := hq
  have hq₁ : q.1 ∈ eT₁.baseSet := hq.1
  have heR : eR.symmL ℝ q = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [eR, Trivial.fiberBundle_trivializationAt']
  have heR₁ : eR₁.symmL ℝ q.1 = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [eR₁, Trivial.fiberBundle_trivializationAt']
  have hsymmC : (trivializationAt (E₁ × E₂ →L[ℝ] ℝ)
      (fun w : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) w →L[ℝ] ℝ) p₀).symmL ℝ q γ =
      γ.comp (eT.continuousLinearMapAt ℝ q) := by
    have h1 := Bundle.Trivialization.continuousLinearMap_symmL eT eR q γ
    rw [heR, ContinuousLinearMap.id_comp] at h1
    exact h1
  have hsymmC₁ : (trivializationAt (E₁ →L[ℝ] ℝ)
      (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ) p₀.1).symmL ℝ q.1
        ((ContinuousLinearMap.coprodEquivL ℝ).symm γ).1 =
      ((ContinuousLinearMap.coprodEquivL ℝ).symm γ).1.comp (eT₁.continuousLinearMapAt ℝ q.1) := by
    have h1 := Bundle.Trivialization.continuousLinearMap_symmL eT₁ eR₁ q.1
      ((ContinuousLinearMap.coprodEquivL ℝ).symm γ).1
    rw [heR₁, ContinuousLinearMap.id_comp] at h1
    exact h1
  ext v₁
  rw [cotangentSpaceProdEquiv_fst_apply, hsymmC, hsymmC₁, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have htan : eT.continuousLinearMapAt ℝ q
      ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) q).symm (v₁, 0)) =
      (eT₁.continuousLinearMapAt ℝ q.1 v₁, 0) := by
    have hts := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := I₁) (J := I₂) hq' (eT₁.continuousLinearMapAt ℝ q.1 v₁, 0)
    have hts' := congrArg
      (eT.continuousLinearMapAt ℝ q ∘
        (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) q).symm) hts
    dsimp only [Function.comp_apply] at hts'
    rw [ContinuousLinearEquiv.symm_apply_apply] at hts'
    have hlhs : eT.continuousLinearMapAt ℝ q
        (eT.symmL ℝ q (eT₁.continuousLinearMapAt ℝ q.1 v₁, 0)) =
        (eT₁.continuousLinearMapAt ℝ q.1 v₁, 0) :=
      eT.continuousLinearMapAt_symmL hq _
    have hrhs1 : eT₁.symmL ℝ q.1 (eT₁.continuousLinearMapAt ℝ q.1 v₁) = v₁ :=
      eT₁.symmL_continuousLinearMapAt hq₁ v₁
    have hrhs2 : eT₂.symmL ℝ q.2 0 = 0 := map_zero _
    change _ = eT.continuousLinearMapAt ℝ q
      ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) q).symm
        (eT₁.symmL ℝ q.1 (eT₁.continuousLinearMapAt ℝ q.1 v₁), eT₂.symmL ℝ q.2 0)) at hts'
    rw [hlhs, hrhs1, hrhs2] at hts'
    exact hts'.symm
  rw [htan]
  rfl

private lemma trivializationAt_cotangentSpaceProdEquiv_snd (p₀ q : M₁ × M₂)
    (hq : q ∈
      (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂) : M₁ × M₂ → Type _) p₀).baseSet)
    (γ : E₁ × E₂ →L[ℝ] ℝ) :
    (cotangentSpaceProdEquiv q
      ((trivializationAt (E₁ × E₂ →L[ℝ] ℝ)
        (fun w : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) w →L[ℝ] ℝ) p₀).symmL ℝ q γ)).2 =
      (trivializationAt (E₂ →L[ℝ] ℝ)
        (fun y : M₂ ↦ TangentSpace I₂ y →L[ℝ] ℝ) p₀.2).symmL ℝ q.2
          ((ContinuousLinearMap.coprodEquivL ℝ).symm γ).2 := by
  let eT := trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂) : M₁ × M₂ → Type _) p₀
  let eT₁ := trivializationAt E₁ (TangentSpace I₁ : M₁ → Type _) p₀.1
  let eT₂ := trivializationAt E₂ (TangentSpace I₂ : M₂ → Type _) p₀.2
  let eR := trivializationAt ℝ (Bundle.Trivial (M₁ × M₂) ℝ) p₀
  let eR₂ := trivializationAt ℝ (Bundle.Trivial M₂ ℝ) p₀.2
  have hq' : q ∈ (chartAt (ModelProd H₁ H₂) p₀).source := hq
  have hq₂ : q.2 ∈ eT₂.baseSet := hq.2
  have heR : eR.symmL ℝ q = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [eR, Trivial.fiberBundle_trivializationAt']
  have heR₂ : eR₂.symmL ℝ q.2 = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [eR₂, Trivial.fiberBundle_trivializationAt']
  have hsymmC : (trivializationAt (E₁ × E₂ →L[ℝ] ℝ)
      (fun w : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) w →L[ℝ] ℝ) p₀).symmL ℝ q γ =
      γ.comp (eT.continuousLinearMapAt ℝ q) := by
    have h1 := Bundle.Trivialization.continuousLinearMap_symmL eT eR q γ
    rw [heR, ContinuousLinearMap.id_comp] at h1
    exact h1
  have hsymmC₂ : (trivializationAt (E₂ →L[ℝ] ℝ)
      (fun y : M₂ ↦ TangentSpace I₂ y →L[ℝ] ℝ) p₀.2).symmL ℝ q.2
        ((ContinuousLinearMap.coprodEquivL ℝ).symm γ).2 =
      ((ContinuousLinearMap.coprodEquivL ℝ).symm γ).2.comp (eT₂.continuousLinearMapAt ℝ q.2) := by
    have h1 := Bundle.Trivialization.continuousLinearMap_symmL eT₂ eR₂ q.2
      ((ContinuousLinearMap.coprodEquivL ℝ).symm γ).2
    rw [heR₂, ContinuousLinearMap.id_comp] at h1
    exact h1
  ext v₂
  rw [cotangentSpaceProdEquiv_snd_apply, hsymmC, hsymmC₂, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have htan : eT.continuousLinearMapAt ℝ q
      ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) q).symm (0, v₂)) =
      (0, eT₂.continuousLinearMapAt ℝ q.2 v₂) := by
    have hts := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := I₁) (J := I₂) hq' (0, eT₂.continuousLinearMapAt ℝ q.2 v₂)
    have hts' := congrArg
      (eT.continuousLinearMapAt ℝ q ∘
        (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) q).symm) hts
    dsimp only [Function.comp_apply] at hts'
    rw [ContinuousLinearEquiv.symm_apply_apply] at hts'
    have hlhs : eT.continuousLinearMapAt ℝ q
        (eT.symmL ℝ q (0, eT₂.continuousLinearMapAt ℝ q.2 v₂)) =
        (0, eT₂.continuousLinearMapAt ℝ q.2 v₂) :=
      eT.continuousLinearMapAt_symmL hq _
    have hrhs1 : eT₁.symmL ℝ q.1 0 = 0 := map_zero _
    have hrhs2 : eT₂.symmL ℝ q.2 (eT₂.continuousLinearMapAt ℝ q.2 v₂) = v₂ :=
      eT₂.symmL_continuousLinearMapAt hq₂ v₂
    change _ = eT.continuousLinearMapAt ℝ q
      ((TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) q).symm
        (eT₁.symmL ℝ q.1 0, eT₂.symmL ℝ q.2 (eT₂.continuousLinearMapAt ℝ q.2 v₂))) at hts'
    rw [hlhs, hrhs1, hrhs2] at hts'
    exact hts'.symm
  rw [htan]
  rfl

private lemma coprodPrep_apply
    (B₁ : (E₁ →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] ℝ) →L[ℝ] ℝ)
    (B₂ : (E₂ →L[ℝ] ℝ) →L[ℝ] (E₂ →L[ℝ] ℝ) →L[ℝ] ℝ)
    (α β : E₁ × E₂ →L[ℝ] ℝ) :
    let ePre : ((E₁ →L[ℝ] ℝ) × (E₂ →L[ℝ] ℝ)) ≃L[ℝ] (E₁ × E₂ →L[ℝ] ℝ) :=
      ContinuousLinearMap.coprodEquivL ℝ
    let cop := (ContinuousLinearMap.coprodEquivL ℝ :
      (((E₁ →L[ℝ] ℝ) →L[ℝ] ℝ) × ((E₂ →L[ℝ] ℝ) →L[ℝ] ℝ)) ≃L[ℝ] _).toContinuousLinearMap
    let prep :=
      (ePre.arrowCongr (ePre.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))).toContinuousLinearMap
    prep (cop.comp (B₁.prodMap B₂)) α β =
      B₁ ((ContinuousLinearMap.coprodEquivL ℝ).symm α).1
        ((ContinuousLinearMap.coprodEquivL ℝ).symm β).1 +
      B₂ ((ContinuousLinearMap.coprodEquivL ℝ).symm α).2
        ((ContinuousLinearMap.coprodEquivL ℝ).symm β).2 := by
  intro ePre cop prep
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
    ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.coprodEquivL_apply_apply, prep, cop, ePre]

private lemma metric_inCoordinates_apply
    (g : CotangentNondegenerateMetric I₁ M₁) (p₀ q : M₁)
    (hqc : q ∈ (trivializationAt (E₁ →L[ℝ] ℝ)
      (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ) p₀).baseSet)
    (α₁ β₁ : E₁ →L[ℝ] ℝ) :
    ContinuousLinearMap.inCoordinates (E₁ →L[ℝ] ℝ)
        (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ)
        ((E₁ →L[ℝ] ℝ) →L[ℝ] ℝ)
        (fun x : M₁ ↦ (TangentSpace I₁ x →L[ℝ] ℝ) →L[ℝ] Bundle.Trivial M₁ ℝ x)
        p₀ q p₀ q (g.toContMDiffSection q) α₁ β₁ =
      (g.toContMDiffSection q)
        ((trivializationAt (E₁ →L[ℝ] ℝ)
          (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ) p₀).symmL ℝ q α₁)
        ((trivializationAt (E₁ →L[ℝ] ℝ)
          (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ) p₀).symmL ℝ q β₁) := by
  rw [inCoordinates_apply_eq₂ (F₁ := E₁ →L[ℝ] ℝ) (F₂ := E₁ →L[ℝ] ℝ) (F₃ := ℝ)
    (E₁ := fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ)
    (E₂ := fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ)
    (E₃ := Bundle.Trivial M₁ ℝ) hqc hqc (Set.mem_univ q)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  rw [← (trivializationAt (E₁ →L[ℝ] ℝ) (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ) p₀).symmL_apply
      (R := ℝ) hqc,
    ← (trivializationAt (E₁ →L[ℝ] ℝ) (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ) p₀).symmL_apply
      (R := ℝ) hqc]

private lemma warpedCotangentBilinear_inCoordinates_eq
    (g₁ : CotangentNondegenerateMetric I₁ M₁) (f : M₁ → ℝ)
    (g₂ : CotangentNondegenerateMetric I₂ M₂)
    (p₀ q : M₁ × M₂)
    (hq : q ∈ (trivializationAt (E₁ × E₂)
      (TangentSpace (I₁.prod I₂) : M₁ × M₂ → Type _) p₀).baseSet) :
    let ePre : ((E₁ →L[ℝ] ℝ) × (E₂ →L[ℝ] ℝ)) ≃L[ℝ] (E₁ × E₂ →L[ℝ] ℝ) :=
      ContinuousLinearMap.coprodEquivL ℝ
    let cop := (ContinuousLinearMap.coprodEquivL ℝ :
      (((E₁ →L[ℝ] ℝ) →L[ℝ] ℝ) × ((E₂ →L[ℝ] ℝ) →L[ℝ] ℝ)) ≃L[ℝ] _).toContinuousLinearMap
    let prep :=
      (ePre.arrowCongr (ePre.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))).toContinuousLinearMap
    ContinuousLinearMap.inCoordinates (E₁ × E₂ →L[ℝ] ℝ)
        (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q →L[ℝ] ℝ)
        ((E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] ℝ)
        (fun q : M₁ × M₂ ↦
          (TangentSpace (I₁.prod I₂) q →L[ℝ] ℝ) →L[ℝ] Bundle.Trivial (M₁ × M₂) ℝ q)
        p₀ q p₀ q (warpedCotangentBilinear g₁ f g₂ q) =
      prep (cop.comp
        (ContinuousLinearMap.inCoordinates (E₁ →L[ℝ] ℝ)
          (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ)
          ((E₁ →L[ℝ] ℝ) →L[ℝ] ℝ)
          (fun x : M₁ ↦ (TangentSpace I₁ x →L[ℝ] ℝ) →L[ℝ] Bundle.Trivial M₁ ℝ x)
          p₀.1 q.1 p₀.1 q.1 (g₁.toContMDiffSection q.1) |>.prodMap
          ((f q.1 ^ 2)⁻¹ •
            ContinuousLinearMap.inCoordinates (E₂ →L[ℝ] ℝ)
              (fun y : M₂ ↦ TangentSpace I₂ y →L[ℝ] ℝ)
              ((E₂ →L[ℝ] ℝ) →L[ℝ] ℝ)
              (fun y : M₂ ↦ (TangentSpace I₂ y →L[ℝ] ℝ) →L[ℝ] Bundle.Trivial M₂ ℝ y)
              p₀.2 q.2 p₀.2 q.2 (g₂.toContMDiffSection q.2)))) := by
  intro ePre cop prep
  let eC := trivializationAt (E₁ × E₂ →L[ℝ] ℝ)
    (fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q →L[ℝ] ℝ) p₀
  have hqc : q ∈ eC.baseSet := ⟨hq, Set.mem_univ q⟩
  have hqc₁ : q.1 ∈ (trivializationAt (E₁ →L[ℝ] ℝ)
    (fun x : M₁ ↦ TangentSpace I₁ x →L[ℝ] ℝ) p₀.1).baseSet := ⟨hq.1, Set.mem_univ q.1⟩
  have hqc₂ : q.2 ∈ (trivializationAt (E₂ →L[ℝ] ℝ)
    (fun y : M₂ ↦ TangentSpace I₂ y →L[ℝ] ℝ) p₀.2).baseSet := ⟨hq.2, Set.mem_univ q.2⟩
  refine ContinuousLinearMap.ext fun α ↦ ContinuousLinearMap.ext fun β ↦ ?_
  rw [coprodPrep_apply]
  rw [inCoordinates_apply_eq₂ (F₁ := E₁ × E₂ →L[ℝ] ℝ) (F₂ := E₁ × E₂ →L[ℝ] ℝ) (F₃ := ℝ)
    (E₁ := fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q →L[ℝ] ℝ)
    (E₂ := fun q : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) q →L[ℝ] ℝ)
    (E₃ := Bundle.Trivial (M₁ × M₂) ℝ) hqc hqc (Set.mem_univ q)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, smul_apply, smul_eq_mul,
    metric_inCoordinates_apply g₁ p₀.1 q.1 hqc₁,
    metric_inCoordinates_apply g₂ p₀.2 q.2 hqc₂]
  rw [← eC.symmL_apply (R := ℝ) hqc, ← eC.symmL_apply (R := ℝ) hqc,
    warpedCotangentBilinear_apply,
    trivializationAt_cotangentSpaceProdEquiv_fst p₀ q hq,
    trivializationAt_cotangentSpaceProdEquiv_fst p₀ q hq,
    trivializationAt_cotangentSpaceProdEquiv_snd p₀ q hq,
    trivializationAt_cotangentSpaceProdEquiv_snd p₀ q hq]

private lemma contMDiff_warpedCotangentBilinear
    (g₁ : CotangentNondegenerateMetric I₁ M₁)
    {f : M₁ → ℝ} (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : CotangentNondegenerateMetric I₂ M₂) :
    ContMDiff (I₁.prod I₂)
      ((I₁.prod I₂).prod 𝓘(ℝ, (E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] (E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' ((E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] (E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] ℝ) p
        (warpedCotangentBilinear g₁ f g₂ p)) := fun p₀ ↦ by
  rw [contMDiffAt_section_iff]
  have h₁ := g₁.contMDiff p₀.1
  have h₂ := g₂.contMDiff p₀.2
  rw [contMDiffAt_section_iff] at h₁ h₂
  have hf₂inv : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) ∞ (fun q : M₁ × M₂ ↦ (f q.1 ^ 2)⁻¹) p₀ :=
    (((hf p₀.1).comp p₀ contMDiffAt_fst).pow 2).inv₀ (pow_ne_zero 2 (hf₀ p₀.1))
  let ePre : ((E₁ →L[ℝ] ℝ) × (E₂ →L[ℝ] ℝ)) ≃L[ℝ] (E₁ × E₂ →L[ℝ] ℝ) :=
    ContinuousLinearMap.coprodEquivL ℝ
  let cop := (ContinuousLinearMap.coprodEquivL ℝ :
    (((E₁ →L[ℝ] ℝ) →L[ℝ] ℝ) × ((E₂ →L[ℝ] ℝ) →L[ℝ] ℝ)) ≃L[ℝ] _).toContinuousLinearMap
  let prep :=
    (ePre.arrowCongr (ePre.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))).toContinuousLinearMap
  have hinner := contMDiffAt_const (c := cop) |>.clm_comp
    ((h₁.comp p₀ contMDiffAt_fst).clm_prodMap (hf₂inv.smul (h₂.comp p₀ contMDiffAt_snd)))
  have h := (contMDiffAt_const (c := prep)).clm_apply hinner
  apply h.congr_of_eventuallyEq
  let eT := trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂) : M₁ × M₂ → Type _) p₀
  filter_upwards [eT.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ p₀)] with q hq
  exact warpedCotangentBilinear_inCoordinates_eq g₁ f g₂ p₀ q hq

/-- **Warped product cometric** `g₁^h + (f^h)^{-2} g₂^v` on `M₁ × M₂` associated with cotangent
metrics `g₁`, `g₂` and a smooth nowhere-vanishing warping function `f : M₁ → ℝ`. -/
def CotangentNondegenerateMetric.warped
    (g₁ : CotangentNondegenerateMetric I₁ M₁)
    (f : M₁ → ℝ) (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : CotangentNondegenerateMetric I₂ M₂) :
    CotangentNondegenerateMetric (I₁.prod I₂) (M₁ × M₂) where
  toContMDiffSection :=
    ⟨warpedCotangentBilinear g₁ f g₂,
      contMDiff_warpedCotangentBilinear g₁ hf hf₀ g₂⟩
  symm p := ⟨fun α β ↦ by
    change warpedCotangentBilinear g₁ f g₂ p α β = warpedCotangentBilinear g₁ f g₂ p β α
    rw [warpedCotangentBilinear_apply, warpedCotangentBilinear_apply, g₁.apply_comm,
      g₂.apply_comm]⟩
  nondegenerate p := by
    let e := cotangentSpaceProdEquiv (I₁ := I₁) (I₂ := I₂) p
    have hsq : (f p.1 ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (hf₀ p.1))
    have hleft : ∀ α : TangentSpace (I₁.prod I₂) p →L[ℝ] ℝ,
        (∀ β, warpedCotangentBilinear g₁ f g₂ p α β = 0) → α = 0 := by
      intro α hα
      apply e.injective
      rw [map_zero]
      refine Prod.ext ?_ ?_
      · refine (g₁.nondegenerate p.1).1 (e α).1 fun β₁ ↦ ?_
        have h1 := hα (e.symm (β₁, 0))
        rw [warpedCotangentBilinear_apply] at h1
        change g₁ p.1 (e α).1 (e (e.symm (β₁, 0))).1 +
          (f p.1 ^ 2)⁻¹ * g₂ p.2 (e α).2 (e (e.symm (β₁, 0))).2 = 0 at h1
        simpa [e] using h1
      · refine (g₂.nondegenerate p.2).1 (e α).2 fun β₂ ↦ ?_
        have h2 := hα (e.symm (0, β₂))
        rw [warpedCotangentBilinear_apply] at h2
        change g₁ p.1 (e α).1 (e (e.symm (0, β₂))).1 +
          (f p.1 ^ 2)⁻¹ * g₂ p.2 (e α).2 (e (e.symm (0, β₂))).2 = 0 at h2
        simpa [e, hsq] using h2
    refine ⟨fun α hα ↦ hleft α fun β ↦ hα β, fun β hβ ↦ hleft β fun α ↦ ?_⟩
    rw [warpedCotangentBilinear_apply, g₁.apply_comm, g₂.apply_comm,
      ← warpedCotangentBilinear_apply]
    exact hβ α

/-- Pointwise evaluation formula for `CotangentNondegenerateMetric.warped`. -/
@[simp, grind =]
theorem CotangentNondegenerateMetric.warped_apply
    (g₁ : CotangentNondegenerateMetric I₁ M₁)
    (f : M₁ → ℝ) (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : CotangentNondegenerateMetric I₂ M₂)
    (p : M₁ × M₂) (α β : TangentSpace (I₁.prod I₂) p →L[ℝ] ℝ) :
    g₁.warped f hf hf₀ g₂ p α β =
      g₁ p.1 (cotangentSpaceProdEquiv p α).1 (cotangentSpaceProdEquiv p β).1 +
        (f p.1 ^ 2)⁻¹ *
          g₂ p.2 (cotangentSpaceProdEquiv p α).2 (cotangentSpaceProdEquiv p β).2 := by
  change warpedCotangentBilinear g₁ f g₂ p α β = _
  rw [warpedCotangentBilinear_apply]

/-- The cometric of a semi-Riemannian warped product metric `g₁ + f² g₂` is the warped product
cometric `g₁.cometric + f⁻² g₂.cometric`. -/
theorem warpedNondegenerateMetric_cometric [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (f : M₁ → ℝ) (hf : ContMDiff I₁ 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) :
    (warpedNondegenerateMetric g₁ f hf hf₀ g₂).cometric =
      g₁.cometric.warped f hf hf₀ g₂.cometric := by
  ext p α β
  rw [ContMDiffNondegenerateMetric.cometric_apply, CotangentNondegenerateMetric.warped_apply,
    ContMDiffNondegenerateMetric.cometric_apply, ContMDiffNondegenerateMetric.cometric_apply]
  set eT := TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p
  set u₁ := g₁.sharp p.1 (cotangentSpaceProdEquiv p β).1
  set u₂ := g₂.sharp p.2 (cotangentSpaceProdEquiv p β).2
  set u : TangentSpace (I₁.prod I₂) p := eT.symm (u₁, (f p.1 ^ 2)⁻¹ • u₂)
  have hu : (warpedNondegenerateMetric g₁ f hf hf₀ g₂).sharp p β = u := by
    symm
    rw [ContMDiffNondegenerateMetric.eq_sharp_iff]
    intro w
    rw [warpedNondegenerateMetric_apply]
    change g₁ p.1 (eT u).1 (eT w).1 + f p.1 ^ 2 * g₂ p.2 (eT u).2 (eT w).2 = β w
    have hu_eq : eT u = (u₁, (f p.1 ^ 2)⁻¹ • u₂) := eT.apply_symm_apply _
    rw [hu_eq]
    simp only [map_smul, smul_apply, smul_eq_mul, u₁, u₂, g₁.apply_sharp_apply,
      g₂.apply_sharp_apply, ContinuousLinearMap.coe_coe]
    have hmul : f p.1 ^ 2 * ((f p.1 ^ 2)⁻¹ * (cotangentSpaceProdEquiv p β).2 (eT w).2) =
        (cotangentSpaceProdEquiv p β).2 (eT w).2 := by
      field_simp [hf₀ p.1]
    rw [hmul]
    have hsplit : w = eT.symm ((eT w).1, 0) + eT.symm (0, (eT w).2) := by
      apply eT.injective
      simp [eT.apply_symm_apply]
    conv_rhs => rw [hsplit, map_add]
    rw [cotangentSpaceProdEquiv_fst_apply, cotangentSpaceProdEquiv_snd_apply]
  rw [hu]
  have husplit : u = eT.symm (u₁, 0) + (f p.1 ^ 2)⁻¹ • eT.symm (0, u₂) := by
    apply eT.injective
    simp [u, map_add, map_smul, eT.apply_symm_apply]
  rw [husplit, map_add, map_smul, smul_eq_mul,
    ← cotangentSpaceProdEquiv_fst_apply, ← cotangentSpaceProdEquiv_snd_apply]

end WarpedCometric

/-! ### Concrete Euclidean and Minkowski cometric witnesses -/

section Witnesses

/-- Standard Euclidean cometric on `ℝ` (`g(dt, dt) = 1`). -/
def euclideanLineCometric : CotangentNondegenerateMetric 𝓘(ℝ, ℝ) ℝ :=
  (constNondegenerateMetric (ContinuousLinearMap.mul ℝ ℝ)
    ⟨fun u w ↦ mul_comm u w⟩
    ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩).cometric

/-- Minkowski line cometric `-dt²` on `ℝ` (`g(dt, dt) = -1`). -/
def minkowskiLineCometric : CotangentNondegenerateMetric 𝓘(ℝ, ℝ) ℝ :=
  (constNondegenerateMetric (-ContinuousLinearMap.mul ℝ ℝ)
    ⟨fun u w ↦ by simp [mul_comm]⟩
    ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩).cometric

/-- On `ℝ`, the Euclidean line cometric gives `+1` and the Minkowski line cometric gives `-1` on
the coordinate differential `dt = id`. -/
theorem lineCometric_witnesses (t : ℝ) :
    euclideanLineCometric t (ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ)
      (ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ) = 1 ∧
      minkowskiLineCometric t (ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ)
        (ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ) = -1 := by
  let dt : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  constructor
  · let g₁ := constNondegenerateMetric (ContinuousLinearMap.mul ℝ ℝ)
      ⟨fun u w ↦ mul_comm u w⟩
      ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩
    let one : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
    let idDual : Module.Dual ℝ (TangentSpace 𝓘(ℝ, ℝ) t) := LinearMap.id
    have h : g₁.sharp t idDual = one := by
      symm
      rw [g₁.eq_sharp_iff]
      intro w
      have happ := constNondegenerateMetric_apply (ContinuousLinearMap.mul ℝ ℝ)
        ⟨fun u w ↦ mul_comm u w⟩
        ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩ t one w
      rw [happ]
      let w' : ℝ := w
      change (1 : ℝ) * w' = w'
      ring
    change g₁.cometric t dt dt = 1
    rw [ContMDiffNondegenerateMetric.cometric_apply]
    change dt (g₁.sharp t idDual) = 1
    rw [h]
    rfl
  · let g₂ := constNondegenerateMetric (-ContinuousLinearMap.mul ℝ ℝ)
      ⟨fun u w ↦ by simp [mul_comm]⟩
      ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩
    let negOne : TangentSpace 𝓘(ℝ, ℝ) t := (-1 : ℝ)
    let idDual : Module.Dual ℝ (TangentSpace 𝓘(ℝ, ℝ) t) := LinearMap.id
    have h : g₂.sharp t idDual = negOne := by
      symm
      rw [g₂.eq_sharp_iff]
      intro w
      have happ := constNondegenerateMetric_apply (-ContinuousLinearMap.mul ℝ ℝ)
        ⟨fun u w ↦ by simp [mul_comm]⟩
        ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩ t negOne w
      rw [happ, neg_apply]
      let w' : ℝ := w
      change -((-1 : ℝ) * w') = w'
      ring
    change g₂.cometric t dt dt = -1
    rw [ContMDiffNondegenerateMetric.cometric_apply]
    change dt (g₂.sharp t idDual) = -1
    rw [h]
    rfl

end Witnesses

end TauCeti.Manifold

