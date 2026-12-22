module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic

import Mathlib.Analysis.Calculus.TangentCone.Seq

/-!
# Metric Projection, Cone Polarity, Moreau Decomposition, and Projected Gradient Criticality

Hilbert-space geometry of constrained first-order stationarity for trust-region and projected
gradient methods, reusing `GameTheory.hilbertProjection`, `ProperCone.polar` / `ProperCone.proj` /
Moreau decomposition, `TauCeti.subdifferential`, and Mathlib's `tangentConeAt`:

1. **Proof-irrelevant Hilbert metric projection** (`metricProj` via `GameTheory.hilbertProjection`,
   totalized off nonempty closed convex sets): idempotence, firm non-expansiveness, `1`-Lipschitz
   continuity, variational characterization, and agreement with `ProperCone.proj`.
2. **Calamai–Moré ray monotonicity**: descent inequality, step-norm monotonicity, and scaled
   step-norm antitonicity along `α ↦ metricProj Ω (x - α • g)` for `0 < α₁ ≤ α₂`.
3. **Cones, indicator subdifferential, and Moreau decomposition**: `erealIndicator`,
   `erealSubdifferential` (`TauCeti.subdifferential`), `normalCone`, `polarCone`, `radialCone`, and
   `bouligandTangentCone` (`tangentConeAt ℝ≥0`), proving `∂ι_Ω(x) = N_Ω(x)`, closure-of-radial-cone
   equality, bipolar duality, and Moreau decomposition via `ProperCone.eq_proj_and_polar_proj_iff`.
4. **Projected gradient & criticality**: `projectedGradient`, `criticality_tfae` (`List.TFAE`),
   and the step-length upper bound `‖metricProj Ω (x - α • g) - x‖ ≤ α * ‖projectedGradient Ω g x‖`.
5. **`PiLp 2` product decompositions & `ℝ²` witnesses**: coordinatewise splitting of `metricProj`,
   `polarCone`, `normalCone`, `bouligandTangentCone`, and `projectedGradient`; Moreau decomposition
   on the nonnegative orthant, critical/non-critical box corners, and a non-closed bipolar failure.

## Main declarations

- `Optimization.metricProj`, `Optimization.metricProj_eq_hilbertProjection`,
  `Optimization.eq_metricProj_iff`, `Optimization.lipschitzWith_one_metricProj`,
  `Optimization.inner_neg_smul_metricProj_le`, `Optimization.norm_metricProj_sub_smul_mono`,
  `Optimization.norm_metricProj_sub_smul_div_antitone`.
- `Optimization.erealIndicator`, `Optimization.erealSubdifferential`, `Optimization.normalCone`,
  `Optimization.normalConeProperCone`, `Optimization.polarCone`, `Optimization.radialCone`,
  `Optimization.bouligandTangentCone`, `Optimization.bouligandTangentConeProperCone`,
  `Optimization.erealSubdifferential_erealIndicator_eq_normalCone`,
  `Optimization.bouligandTangentCone_eq_closure_radialCone`,
  `Optimization.polarCone_bouligandTangentCone_eq_normalCone`,
  `Optimization.polarCone_normalCone_eq_bouligandTangentCone`,
  `Optimization.moreau_decomp_metricProj_iff`.
- `Optimization.projectedGradient`, `Optimization.criticality_tfae`,
  `Optimization.norm_metricProj_sub_le_norm_projectedGradient`,
  `Optimization.norm_metricProj_sub_div_le_norm_projectedGradient`.
- `Optimization.productSet`, `Optimization.metricProj_productSet`,
  `Optimization.normalCone_productSet`, `Optimization.bouligandTangentCone_productSet`,
  `Optimization.projectedGradient_productSet`, `Optimization.norm_projectedGradient_productSet_sq`.
- `Optimization.unitBox`, `Optimization.openHalfspaceCone`,
  `Optimization.moreau_decomp_nonnegOrthant_witness`,
  `Optimization.critical_unitBox_corner_witness`,
  `Optimization.not_critical_unitBox_corner_witness`,
  `Optimization.openHalfspaceCone_polarCone_polarCone_ne`.
-/

@[expose] public section

open scoped NNReal InnerProductSpace Topology

namespace Optimization

/-! ### Proof-irrelevant Hilbert metric projection -/

section MetricProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proof-irrelevant metric projection of `x : H` onto `Ω : Set H` in a complete real inner product
space: equals `GameTheory.hilbertProjection Ω` when `Ω` is nonempty, closed, and convex, and
defaults to `x` otherwise. -/
noncomputable def metricProj (Ω : Set H) (x : H) : H :=
  @dite H (Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω) (Classical.propDecidable _)
    (fun h ↦ GameTheory.hilbertProjection Ω h.1 h.2.1.isComplete h.2.2 x) (fun _ ↦ x)

/-- Definitional unfolding of `Optimization.metricProj`. -/
theorem metricProj_def (Ω : Set H) (x : H) :
    metricProj Ω x = @dite H (Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω) (Classical.propDecidable _)
      (fun h ↦ GameTheory.hilbertProjection Ω h.1 h.2.1.isComplete h.2.2 x) (fun _ ↦ x) := rfl

/-- On a nonempty closed convex set `Ω`, `metricProj` agrees with `GameTheory.hilbertProjection`. -/
theorem metricProj_eq_hilbertProjection {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x : H) :
    metricProj Ω x = GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv x := by
  rw [metricProj_def, dite_eq_left ⟨hne, hclosed, hconv⟩]

/-- Outside the nonempty closed convex hypothesis, `metricProj Ω` defaults to the identity. -/
theorem metricProj_of_not {Ω : Set H} (h : ¬ (Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω)) (x : H) :
    metricProj Ω x = x := by rw [metricProj_def, dite_eq_right h]

/-- The metric projection onto a nonempty closed convex set `Ω` belongs to `Ω`. -/
theorem metricProj_mem {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x : H) : metricProj Ω x ∈ Ω := by
  rw [metricProj_eq_hilbertProjection hne hclosed hconv]
  exact GameTheory.hilbertProjection_mem Ω hne hclosed.isComplete hconv x

/-- Obtuse-angle variational inequality for `Optimization.metricProj`. -/
theorem inner_sub_metricProj_le_zero {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (x : H) {y : H} (hy : y ∈ Ω) :
    ⟪x - metricProj Ω x, y - metricProj Ω x⟫_ℝ ≤ 0 := by
  rw [metricProj_eq_hilbertProjection hne hclosed hconv]
  exact GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv x hy

/-- Variational equivalence characterizing `Optimization.metricProj`. -/
theorem eq_metricProj_iff {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x p : H} :
    p = metricProj Ω x ↔ p ∈ Ω ∧ ∀ y ∈ Ω, ⟪x - p, y - p⟫_ℝ ≤ 0 := by
  rw [metricProj_eq_hilbertProjection hne hclosed hconv]
  exact GameTheory.eq_hilbertProjection_iff hne hclosed.isComplete hconv

/-- Points in `Ω` are fixed by `Optimization.metricProj Ω`, unconditionally. -/
@[simp] theorem metricProj_eq_self {Ω : Set H} {x : H} (hx : x ∈ Ω) : metricProj Ω x = x := by
  by_cases h : Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω
  · rw [metricProj_eq_hilbertProjection h.1 h.2.1 h.2.2]
    exact GameTheory.hilbertProjection_eq_self h.1 h.2.1.isComplete h.2.2 hx
  · exact metricProj_of_not h x

/-- Idempotence of `Optimization.metricProj Ω`, unconditionally. -/
@[simp, grind =] theorem metricProj_idem (Ω : Set H) (x : H) :
    metricProj Ω (metricProj Ω x) = metricProj Ω x := by
  by_cases h : Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω
  · exact metricProj_eq_self (metricProj_mem h.1 h.2.1 h.2.2 x)
  · simp [metricProj_of_not h]

/-- Fixed-point characterization of membership in a nonempty closed convex set `Ω`. -/
theorem metricProj_eq_self_iff {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : H} : metricProj Ω x = x ↔ x ∈ Ω :=
  ⟨fun hx ↦ hx ▸ metricProj_mem hne hclosed hconv x, metricProj_eq_self⟩

/-- Firm non-expansiveness of `Optimization.metricProj Ω`, unconditionally. -/
theorem norm_metricProj_sub_sq_le_inner (Ω : Set H) (x y : H) :
    ‖metricProj Ω x - metricProj Ω y‖ ^ 2 ≤ ⟪x - y, metricProj Ω x - metricProj Ω y⟫_ℝ := by
  by_cases h : Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω
  · rw [metricProj_eq_hilbertProjection h.1 h.2.1 h.2.2 x,
      metricProj_eq_hilbertProjection h.1 h.2.1 h.2.2 y]
    exact GameTheory.norm_hilbertProjection_sub_sq_le_inner h.1 h.2.1.isComplete h.2.2 x y
  · rw [metricProj_of_not h x, metricProj_of_not h y, real_inner_self_eq_norm_sq]

/-- Global `1`-Lipschitz continuity (non-expansiveness) of `Optimization.metricProj Ω`. -/
theorem lipschitzWith_one_metricProj (Ω : Set H) : LipschitzWith 1 (metricProj Ω) := by
  by_cases h : Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω
  · rw [show metricProj Ω = GameTheory.hilbertProjection Ω h.1 h.2.1.isComplete h.2.2 from
      funext (metricProj_eq_hilbertProjection h.1 h.2.1 h.2.2)]
    exact GameTheory.lipschitzWith_one_hilbertProjection Ω h.1 h.2.1.isComplete h.2.2
  · rw [show metricProj Ω = id from funext (metricProj_of_not h)]; exact LipschitzWith.id

/-- Global continuity of `Optimization.metricProj Ω`. -/
theorem continuous_metricProj (Ω : Set H) : Continuous (metricProj Ω) :=
  (lipschitzWith_one_metricProj Ω).continuous

/-- On any `K : ProperCone ℝ H`, `Optimization.metricProj (K : Set H)` equals `ProperCone.proj`. -/
theorem metricProj_eq_properCone_proj (K : ProperCone ℝ H) (x : H) :
    metricProj (K : Set H) x = K.proj x :=
  ((eq_metricProj_iff K.nonempty K.isClosed K.convex).mpr
    ⟨K.proj_mem x, fun _ hy ↦ K.inner_sub_proj_le_zero hy⟩).symm
end MetricProjection

/-! ### Calamai–Moré ray monotonicity -/

section CalamaiMore
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected-gradient descent inequality: for closed convex `Ω`, `x ∈ Ω`, `g : H`, and `0 < α`,
`⟪g, metricProj Ω (x - α • g) - x⟫_ℝ ≤ -(1 / α) * ‖metricProj Ω (x - α • g) - x‖ ^ 2`. -/
theorem inner_neg_smul_metricProj_le {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : H} (hx : x ∈ Ω) (g : H) {α : ℝ} (hα : 0 < α) :
    ⟪g, metricProj Ω (x - α • g) - x⟫_ℝ ≤ -(1 / α) * ‖metricProj Ω (x - α • g) - x‖ ^ 2 := by
  set p := metricProj Ω (x - α • g)
  have hvi : ⟪(x - α • g) - p, x - p⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero ⟨x, hx⟩ hclosed hconv (x - α • g) hx
  rw [show (x - α • g) - p = -(p - x) - α • g by abel, show x - p = -(p - x) by abel,
    inner_sub_left, inner_neg_left, inner_neg_right, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq, real_inner_smul_left] at hvi
  calc ⟪g, p - x⟫_ℝ = (α * ⟪g, p - x⟫_ℝ) / α := by field_simp [hα.ne']
    _ ≤ (-(‖p - x‖ ^ 2)) / α := div_le_div_of_nonneg_right (by linarith) hα.le
    _ = -(1 / α) * ‖p - x‖ ^ 2 := by ring

private lemma calamaiMore_quadratic {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : H} (hx : x ∈ Ω) (g : H) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (‖metricProj Ω (x - α₂ • g) - x‖ - ‖metricProj Ω (x - α₁ • g) - x‖) *
      (α₁ * ‖metricProj Ω (x - α₂ • g) - x‖ - α₂ * ‖metricProj Ω (x - α₁ • g) - x‖) ≤ 0 := by
  set p₁ := metricProj Ω (x - α₁ • g); set p₂ := metricProj Ω (x - α₂ • g)
  set s₁ := p₁ - x; set s₂ := p₂ - x
  have h₁ : ⟪(x - α₁ • g) - p₁, p₂ - p₁⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero ⟨x, hx⟩ hclosed hconv _ (metricProj_mem ⟨x, hx⟩ hclosed hconv _)
  have h₂ : ⟪(x - α₂ • g) - p₂, p₁ - p₂⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero ⟨x, hx⟩ hclosed hconv _ (metricProj_mem ⟨x, hx⟩ hclosed hconv _)
  rw [show (x - α₁ • g) - p₁ = -s₁ - α₁ • g by dsimp [s₁]; abel,
    show p₂ - p₁ = s₂ - s₁ by dsimp [s₁, s₂]; abel, inner_sub_left, inner_neg_left,
    real_inner_smul_left] at h₁
  rw [show (x - α₂ • g) - p₂ = -s₂ - α₂ • g by dsimp [s₂]; abel,
    show p₁ - p₂ = -(s₂ - s₁) by dsimp [s₁, s₂]; abel, inner_sub_left, inner_neg_left,
    inner_neg_right, inner_neg_right, neg_neg, real_inner_smul_left] at h₂
  have hcomb : α₁ * ⟪s₂, s₂ - s₁⟫_ℝ ≤ α₂ * ⟪s₁, s₂ - s₁⟫_ℝ := by nlinarith
  have hs₂ : ⟪s₂, s₂ - s₁⟫_ℝ = ‖s₂‖ ^ 2 - ⟪s₁, s₂⟫_ℝ := by
    rw [inner_sub_right s₂ s₂ s₁, real_inner_self_eq_norm_sq, real_inner_comm]
  have hs₁ : ⟪s₁, s₂ - s₁⟫_ℝ = ⟪s₁, s₂⟫_ℝ - ‖s₁‖ ^ 2 := by
    rw [inner_sub_right s₁ s₂ s₁, real_inner_self_eq_norm_sq]
  rw [hs₂, hs₁] at hcomb; nlinarith [real_inner_le_norm s₁ s₂]

/-- **Calamai–Moré monotonicity**: `‖metricProj Ω (x - α • g) - x‖` is nondecreasing for
`0 < α₁ ≤ α₂`. -/
theorem norm_metricProj_sub_smul_mono {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {x : H} (hx : x ∈ Ω) (g : H) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    ‖metricProj Ω (x - α₁ • g) - x‖ ≤ ‖metricProj Ω (x - α₂ • g) - x‖ := by
  have hq := calamaiMore_quadratic hclosed hconv hx g hα₁ (lt_of_lt_of_le hα₁ hα)
  set d₁ := ‖metricProj Ω (x - α₁ • g) - x‖; set d₂ := ‖metricProj Ω (x - α₂ • g) - x‖
  by_contra hlt; push Not at hlt
  have h₂ : α₁ * d₂ - α₂ * d₁ < 0 := by nlinarith [norm_nonneg (metricProj Ω (x - α₁ • g) - x)]
  nlinarith

/-- **Calamai–Moré antitonicity**: `‖metricProj Ω (x - α • g) - x‖ / α` is nonincreasing for
`0 < α₁ ≤ α₂`. -/
theorem norm_metricProj_sub_smul_div_antitone {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) (g : H) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα : α₁ ≤ α₂) :
    ‖metricProj Ω (x - α₂ • g) - x‖ / α₂ ≤ ‖metricProj Ω (x - α₁ • g) - x‖ / α₁ := by
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hα
  have hq := calamaiMore_quadratic hclosed hconv hx g hα₁ hα₂
  set d₁ := ‖metricProj Ω (x - α₁ • g) - x‖; set d₂ := ‖metricProj Ω (x - α₂ • g) - x‖
  rw [div_le_div_iff₀ hα₂ hα₁]; by_contra hlt; push Not at hlt
  have h₂ : 0 < d₂ - d₁ := by nlinarith [norm_nonneg (metricProj Ω (x - α₁ • g) - x)]
  nlinarith
end CalamaiMore

/-! ### Indicator functional, subdifferential, normal cone, and polar cone -/

section IndicatorAndSubdifferential
/-- Extended-real indicator function `ι_Ω : X → EReal`, taking `0` on `Ω` and `⊤` off `Ω`. -/
noncomputable def erealIndicator {X : Type*} (Ω : Set X) (x : X) : EReal :=
  @ite EReal (x ∈ Ω) (Classical.propDecidable _) 0 ⊤

/-- Definitional unfolding of `Optimization.erealIndicator`. -/
theorem erealIndicator_def {X : Type*} (Ω : Set X) (x : X) :
    erealIndicator Ω x = @ite EReal (x ∈ Ω) (Classical.propDecidable _) 0 ⊤ := rfl

/-- On `Ω`, `Optimization.erealIndicator Ω` equals `0`. -/
@[simp, grind =] theorem erealIndicator_of_mem {X : Type*} {Ω : Set X} {x : X} (hx : x ∈ Ω) :
    erealIndicator Ω x = 0 := by rw [erealIndicator_def]; exact ite_eq_left hx

/-- Outside `Ω`, `Optimization.erealIndicator Ω` equals `⊤`. -/
@[simp, grind =] theorem erealIndicator_of_notMem {X : Type*} {Ω : Set X} {x : X} (hx : x ∉ Ω) :
    erealIndicator Ω x = ⊤ := by rw [erealIndicator_def]; exact ite_eq_right hx

/-- `Optimization.erealIndicator` never attains `⊥`. -/
@[simp] theorem erealIndicator_ne_bot {X : Type*} (Ω : Set X) (x : X) :
    erealIndicator Ω x ≠ ⊥ := by by_cases hx : x ∈ Ω <;> simp [hx]

/-- `Optimization.erealIndicator Ω x = 0` holds if and only if `x ∈ Ω`. -/
@[simp, grind =] theorem erealIndicator_eq_zero_iff {X : Type*} {Ω : Set X} {x : X} :
    erealIndicator Ω x = 0 ↔ x ∈ Ω := by by_cases hx : x ∈ Ω <;> simp [hx]

/-- `Optimization.erealIndicator Ω x = ⊤` holds if and only if `x ∉ Ω`. -/
@[simp, grind =] theorem erealIndicator_eq_top_iff {X : Type*} {Ω : Set X} {x : X} :
    erealIndicator Ω x = ⊤ ↔ x ∉ Ω := by by_cases hx : x ∈ Ω <;> simp [hx]

/-- Extended-real subdifferential of `f : H → EReal` at `x : H` with respect to the inner product
pairing `innerₗ H`, defined via `TauCeti.subdifferential`. -/
noncomputable def erealSubdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (x : H) : Set H :=
  TauCeti.subdifferential (innerₗ H) f x

/-- Definitional unfolding of `Optimization.erealSubdifferential`. -/
theorem erealSubdifferential_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x : H) :
    erealSubdifferential f x = TauCeti.subdifferential (innerₗ H) f x := rfl

/-- Membership in `erealSubdifferential f x` is finiteness of `f x` and the affine minorant
inequality `f x + ⟪v, y - x⟫_ℝ ≤ f y`. -/
@[simp, grind =] theorem mem_erealSubdifferential_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x v : H} :
    v ∈ erealSubdifferential f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y : H, f x + (⟪v, y - x⟫_ℝ : EReal) ≤ f y := by
  rw [erealSubdifferential_def, TauCeti.mem_subdifferential_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [show ((innerₗ H) (y - x)) v = ⟪v, y - x⟫_ℝ from real_inner_comm v (y - x)]
end IndicatorAndSubdifferential

section Cones
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The convex normal cone `N_Ω(x) = {v | x ∈ Ω ∧ ∀ y ∈ Ω, ⟪v, y - x⟫_ℝ ≤ 0}` to `Ω` at `x`. -/
def normalCone (Ω : Set H) (x : H) : Set H := {v | x ∈ Ω ∧ ∀ y ∈ Ω, ⟪v, y - x⟫_ℝ ≤ 0}

/-- Definitional unfolding of `Optimization.normalCone`. -/
theorem normalCone_def (Ω : Set H) (x : H) :
    normalCone Ω x = {v | x ∈ Ω ∧ ∀ y ∈ Ω, ⟪v, y - x⟫_ℝ ≤ 0} := rfl

/-- Membership characterization for `Optimization.normalCone`. -/
@[simp, grind =] theorem mem_normalCone_iff {Ω : Set H} {x v : H} :
    v ∈ normalCone Ω x ↔ x ∈ Ω ∧ ∀ y ∈ Ω, ⟪v, y - x⟫_ℝ ≤ 0 := Iff.rfl

/-- Outside `Ω`, `Optimization.normalCone Ω x` is empty. -/
theorem normalCone_of_notMem {Ω : Set H} {x : H} (hx : x ∉ Ω) : normalCone Ω x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hv ↦ hx hv.1

/-- `0` belongs to `Optimization.normalCone Ω x` whenever `x ∈ Ω`. -/
theorem zero_mem_normalCone {Ω : Set H} {x : H} (hx : x ∈ Ω) : (0 : H) ∈ normalCone Ω x :=
  ⟨hx, fun _ _ ↦ by simp⟩

/-- `Optimization.normalCone Ω x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_normalCone {Ω : Set H} {x v : H} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ normalCone Ω x) : c • v ∈ normalCone Ω x :=
  ⟨hv.1, fun y hy ↦ by
    rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hc (hv.2 y hy)⟩

/-- `Optimization.normalCone Ω x` is closed under addition. -/
theorem add_mem_normalCone {Ω : Set H} {x u v : H} (hu : u ∈ normalCone Ω x)
    (hv : v ∈ normalCone Ω x) : u + v ∈ normalCone Ω x :=
  ⟨hu.1, fun y hy ↦ by rw [inner_add_left]; exact add_nonpos (hu.2 y hy) (hv.2 y hy)⟩

/-- `Optimization.normalCone Ω x` is always closed. -/
theorem isClosed_normalCone (Ω : Set H) (x : H) : IsClosed (normalCone Ω x) := by
  by_cases hx : x ∈ Ω
  · rw [show normalCone Ω x = ⋂ y ∈ Ω, {v : H | ⟪v, y - x⟫_ℝ ≤ 0} by ext v; simp [hx]]
    exact isClosed_biInter fun y _ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  · rw [normalCone_of_notMem hx]; exact isClosed_empty

/-- `Optimization.normalCone Ω x` is always convex. -/
theorem convex_normalCone (Ω : Set H) (x : H) : Convex ℝ (normalCone Ω x) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_normalCone (smul_mem_normalCone ha hu) (smul_mem_normalCone hb hv)

/-- Bundled `ProperCone ℝ H` whose carrier is `Optimization.normalCone Ω x` for `x ∈ Ω`. -/
def normalConeProperCone {Ω : Set H} {x : H} (hx : x ∈ Ω) : ProperCone ℝ H where
  carrier := normalCone Ω x
  add_mem' hu hv := add_mem_normalCone hu hv
  zero_mem' := zero_mem_normalCone hx
  smul_mem' c _ hv := smul_mem_normalCone c.val_nonneg hv
  isClosed' := isClosed_normalCone Ω x

/-- Definitional carrier equality for `Optimization.normalConeProperCone`. -/
theorem normalConeProperCone_def {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    (normalConeProperCone hx : Set H) = normalCone Ω x := rfl

/-- Membership in `Optimization.normalConeProperCone hx` coincides with `normalCone Ω x`. -/
@[simp, grind =] theorem mem_normalConeProperCone_iff {Ω : Set H} {x v : H} (hx : x ∈ Ω) :
    v ∈ normalConeProperCone hx ↔ v ∈ normalCone Ω x := Iff.rfl

/-- The convex subdifferential of `erealIndicator Ω` at `x` equals `normalCone Ω x`. -/
theorem erealSubdifferential_erealIndicator_eq_normalCone (Ω : Set H) (x : H) :
    erealSubdifferential (erealIndicator Ω) x = normalCone Ω x := by
  ext v; rw [mem_erealSubdifferential_iff, mem_normalCone_iff]
  by_cases hx : x ∈ Ω
  · simp only [hx, erealIndicator_of_mem, ne_eq, EReal.zero_ne_bot, EReal.zero_ne_top,
      not_false_eq_true, true_and, zero_add]
    refine ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
    · have hy' := h y; rw [erealIndicator_of_mem hy] at hy'; exact_mod_cast hy'
    · by_cases hy : y ∈ Ω
      · rw [erealIndicator_of_mem hy]; exact_mod_cast h y hy
      · rw [erealIndicator_of_notMem hy]; exact le_top
  · simp [hx]

/-- The polar cone `S° = {v | ∀ y ∈ S, ⟪v, y⟫_ℝ ≤ 0}` of a subset `S : Set H`. -/
def polarCone (S : Set H) : Set H := {v | ∀ y ∈ S, ⟪v, y⟫_ℝ ≤ 0}

/-- Definitional unfolding of `Optimization.polarCone`. -/
theorem polarCone_def (S : Set H) : polarCone S = {v | ∀ y ∈ S, ⟪v, y⟫_ℝ ≤ 0} := rfl

/-- Membership characterization for `Optimization.polarCone`. -/
@[simp, grind =] theorem mem_polarCone_iff {S : Set H} {v : H} :
    v ∈ polarCone S ↔ ∀ y ∈ S, ⟪v, y⟫_ℝ ≤ 0 := Iff.rfl

/-- `0` belongs to `Optimization.polarCone S` for every set `S`. -/
theorem zero_mem_polarCone (S : Set H) : (0 : H) ∈ polarCone S := fun _ _ ↦ by simp

/-- `Optimization.polarCone S` is closed under nonnegative scaling. -/
theorem smul_mem_polarCone {S : Set H} {v : H} {c : ℝ} (hc : 0 ≤ c) (hv : v ∈ polarCone S) :
    c • v ∈ polarCone S := fun y hy ↦ by
  rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hc (hv y hy)

/-- `Optimization.polarCone S` is closed under addition. -/
theorem add_mem_polarCone {S : Set H} {u v : H} (hu : u ∈ polarCone S) (hv : v ∈ polarCone S) :
    u + v ∈ polarCone S := fun y hy ↦ by
  rw [inner_add_left]; exact add_nonpos (hu y hy) (hv y hy)

/-- `Optimization.polarCone S` is closed. -/
theorem isClosed_polarCone (S : Set H) : IsClosed (polarCone S) := by
  rw [show polarCone S = ⋂ y ∈ S, {v : H | ⟪v, y⟫_ℝ ≤ 0} by ext v; simp]
  exact isClosed_biInter fun y _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- `Optimization.polarCone S` is convex. -/
theorem convex_polarCone (S : Set H) : Convex ℝ (polarCone S) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_polarCone (smul_mem_polarCone ha hu) (smul_mem_polarCone hb hv)

/-- Polarity is antitone with respect to set inclusion. -/
theorem polarCone_antitone {S T : Set H} (hST : S ⊆ T) : polarCone T ⊆ polarCone S :=
  fun _ hv _ hy ↦ hv _ (hST hy)

/-- Taking the closure preserves the polar cone: `polarCone (closure S) = polarCone S`. -/
@[simp] theorem polarCone_closure (S : Set H) : polarCone (closure S) = polarCone S := by
  refine Set.Subset.antisymm (polarCone_antitone subset_closure) fun v hv y hy ↦ ?_
  have hcl : IsClosed {w : H | ⟪v, w⟫_ℝ ≤ 0} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  exact closure_minimal (fun w hw ↦ hv w hw) hcl hy

/-- Any set is contained in its bipolar cone `polarCone (polarCone S)`. -/
theorem subset_polarCone_polarCone (S : Set H) : S ⊆ polarCone (polarCone S) :=
  fun y hy v hv ↦ by rw [real_inner_comm]; exact hv y hy

/-- The radial cone `{d | x ∈ Ω ∧ ∃ t ≥ 0, ∃ y ∈ Ω, d = t • (y - x)}` of `Ω` at `x`. -/
def radialCone (Ω : Set H) (x : H) : Set H :=
  {d | x ∈ Ω ∧ ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ Ω, d = t • (y - x)}

/-- Definitional unfolding of `Optimization.radialCone`. -/
theorem radialCone_def (Ω : Set H) (x : H) :
    radialCone Ω x = {d | x ∈ Ω ∧ ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ Ω, d = t • (y - x)} := rfl

/-- Membership characterization for `Optimization.radialCone`. -/
@[simp, grind =] theorem mem_radialCone_iff {Ω : Set H} {x d : H} :
    d ∈ radialCone Ω x ↔ x ∈ Ω ∧ ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ Ω, d = t • (y - x) := Iff.rfl

/-- `0` belongs to `Optimization.radialCone Ω x` whenever `x ∈ Ω`. -/
theorem zero_mem_radialCone {Ω : Set H} {x : H} (hx : x ∈ Ω) : (0 : H) ∈ radialCone Ω x :=
  ⟨hx, 0, le_rfl, x, hx, by simp⟩

/-- Every displacement `y - x` with `x, y ∈ Ω` lies in `Optimization.radialCone Ω x`. -/
theorem sub_mem_radialCone {Ω : Set H} {x y : H} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    y - x ∈ radialCone Ω x := ⟨hx, 1, zero_le_one, y, hy, by simp⟩

/-- `Optimization.radialCone Ω x` is closed under nonnegative scaling. -/
theorem smul_mem_radialCone {Ω : Set H} {x d : H} {c : ℝ} (hc : 0 ≤ c)
    (hd : d ∈ radialCone Ω x) : c • d ∈ radialCone Ω x := by
  rcases hd with ⟨hx, t, ht, y, hy, rfl⟩
  exact ⟨hx, c * t, mul_nonneg hc ht, y, hy, by rw [mul_smul]⟩

/-- For convex `Ω`, `Optimization.radialCone Ω x` is closed under addition. -/
theorem add_mem_radialCone {Ω : Set H} (hconv : Convex ℝ Ω) {x d₁ d₂ : H}
    (hd₁ : d₁ ∈ radialCone Ω x) (hd₂ : d₂ ∈ radialCone Ω x) : d₁ + d₂ ∈ radialCone Ω x := by
  rcases hd₁ with ⟨hx, t₁, ht₁, y₁, hy₁, rfl⟩
  rcases hd₂ with ⟨_, t₂, ht₂, y₂, hy₂, rfl⟩
  rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with hzero | hpos
  · simpa [show t₁ = 0 by linarith, show t₂ = 0 by linarith] using zero_mem_radialCone hx
  · set s := t₁ + t₂; have hs : s ≠ 0 := hpos.ne'
    have hmem : (t₁ / s) • y₁ + (t₂ / s) • y₂ ∈ Ω :=
      hconv hy₁ hy₂ (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le)
        (by rw [← add_div, div_self hs])
    refine ⟨hx, s, hpos.le, (t₁ / s) • y₁ + (t₂ / s) • y₂, hmem, ?_⟩
    simp only [smul_sub, smul_add, ← mul_smul, mul_div_cancel₀ _ hs]
    dsimp only [s]; rw [add_smul]; abel

/-- For convex `Ω`, `Optimization.radialCone Ω x` is convex. -/
theorem convex_radialCone {Ω : Set H} (hconv : Convex ℝ Ω) (x : H) : Convex ℝ (radialCone Ω x) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_radialCone hconv (smul_mem_radialCone ha hu) (smul_mem_radialCone hb hv)

/-- For any set `Ω` and `x ∈ Ω`, `polarCone (radialCone Ω x) = normalCone Ω x`. -/
theorem polarCone_radialCone_eq_normalCone {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    polarCone (radialCone Ω x) = normalCone Ω x := by
  ext v
  refine ⟨fun h ↦ ⟨hx, fun y hy ↦ h (y - x) (sub_mem_radialCone hx hy)⟩, fun h d hd ↦ ?_⟩
  rcases hd with ⟨_, t, ht, y, hy, rfl⟩
  rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos ht (h.2 y hy)

/-- The Bouligand (contingent) tangent cone to `Ω` at `x`, via Mathlib's `tangentConeAt ℝ≥0 Ω x`. -/
def bouligandTangentCone (Ω : Set H) (x : H) : Set H := tangentConeAt ℝ≥0 Ω x

/-- Definitional unfolding of `Optimization.bouligandTangentCone`. -/
theorem bouligandTangentCone_def (Ω : Set H) (x : H) :
    bouligandTangentCone Ω x = tangentConeAt ℝ≥0 Ω x := rfl

/-- Membership equivalence linking `bouligandTangentCone` to `tangentConeAt ℝ≥0`. -/
@[simp, grind =] theorem mem_bouligandTangentCone_iff {Ω : Set H} {x d : H} :
    d ∈ bouligandTangentCone Ω x ↔ d ∈ tangentConeAt ℝ≥0 Ω x := Iff.rfl

/-- Sequential characterization of `Optimization.bouligandTangentCone`. -/
theorem mem_bouligandTangentCone_iff_exists_seq {Ω : Set H} {x d : H} :
    d ∈ bouligandTangentCone Ω x ↔
      ∃ (c : ℕ → ℝ≥0) (u : ℕ → H), Filter.Tendsto u Filter.atTop (𝓝 0) ∧
        (∀ᶠ n in Filter.atTop, x + u n ∈ Ω) ∧
        Filter.Tendsto (fun n ↦ c n • u n) Filter.atTop (𝓝 d) :=
  mem_tangentConeAt_iff_exists_seq

/-- The Bouligand tangent cone is always closed. -/
theorem isClosed_bouligandTangentCone (Ω : Set H) (x : H) :
    IsClosed (bouligandTangentCone Ω x) := by
  rw [bouligandTangentCone_def, tangentConeAt_eq_biInter_closure]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

/-- For any set `Ω` and `x ∈ Ω`, `bouligandTangentCone Ω x ⊆ closure (radialCone Ω x)`. -/
theorem bouligandTangentCone_subset_closure_radialCone {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    bouligandTangentCone Ω x ⊆ closure (radialCone Ω x) := by
  intro d hd
  rcases mem_bouligandTangentCone_iff_exists_seq.mp hd with ⟨c, u, _, hmem, hlim⟩
  exact mem_closure_of_tendsto hlim (hmem.mono fun n hn ↦
    ⟨hx, (c n : ℝ), (c n).val_nonneg, x + u n, hn, by simp [NNReal.smul_def]⟩)

/-- For convex `Ω` and `x ∈ Ω`, `radialCone Ω x ⊆ bouligandTangentCone Ω x`. -/
theorem radialCone_subset_bouligandTangentCone {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) : radialCone Ω x ⊆ bouligandTangentCone Ω x := by
  rintro d ⟨_, t, ht, y, hy, rfl⟩
  let u : ℕ → H := fun n ↦ ((n : ℝ) + 1)⁻¹ • (y - x)
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨t * ((n : ℝ) + 1), mul_nonneg ht (by positivity)⟩
  have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 0) := by
    simpa [u, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (y - x)
  have hu_mem : ∀ n : ℕ, x + u n ∈ Ω := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [show x + u n = (1 - ((n : ℝ) + 1)⁻¹) • x + ((n : ℝ) + 1)⁻¹ • y by
      dsimp only [u]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact hconv hx hy (sub_nonneg.mpr hle) (inv_nonneg.mpr hpos.le) (sub_add_cancel _ _)
  have hcu : ∀ n : ℕ, c n • u n = t • (y - x) := fun n ↦ by
    change (t * ((n : ℝ) + 1)) • (((n : ℝ) + 1)⁻¹ • (y - x)) = t • (y - x)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  exact mem_bouligandTangentCone_iff_exists_seq.mpr
    ⟨c, u, hu_lim, Filter.Eventually.of_forall hu_mem, by simp [hcu]⟩

/-- For convex `Ω` and `x ∈ Ω`, `bouligandTangentCone Ω x = closure (radialCone Ω x)`. -/
theorem bouligandTangentCone_eq_closure_radialCone {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) : bouligandTangentCone Ω x = closure (radialCone Ω x) :=
  Set.Subset.antisymm (bouligandTangentCone_subset_closure_radialCone hx)
    (closure_minimal (radialCone_subset_bouligandTangentCone hconv hx)
      (isClosed_bouligandTangentCone Ω x))

/-- `0` belongs to `Optimization.bouligandTangentCone Ω x` whenever `x ∈ Ω`. -/
theorem zero_mem_bouligandTangentCone {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    (0 : H) ∈ bouligandTangentCone Ω x := zero_mem_tangentConeAt (subset_closure hx)

/-- `bouligandTangentCone Ω x` is closed under nonnegative scaling for convex `Ω` and `x ∈ Ω`. -/
theorem smul_mem_bouligandTangentCone {Ω : Set H} (hconv : Convex ℝ Ω) {x d : H} (hx : x ∈ Ω)
    {c : ℝ} (hc : 0 ≤ c) (hd : d ∈ bouligandTangentCone Ω x) :
    c • d ∈ bouligandTangentCone Ω x := by
  rw [bouligandTangentCone_eq_closure_radialCone hconv hx] at hd ⊢
  exact map_mem_closure (continuous_const_smul c) hd fun _ hu ↦ smul_mem_radialCone hc hu

/-- For convex `Ω` and `x ∈ Ω`, `bouligandTangentCone Ω x` is convex. -/
theorem convex_bouligandTangentCone {Ω : Set H} (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) :
    Convex ℝ (bouligandTangentCone Ω x) := by
  rw [bouligandTangentCone_eq_closure_radialCone hconv hx]
  exact (convex_radialCone hconv x).closure

/-- For convex `Ω` and `x ∈ Ω`, `bouligandTangentCone Ω x` is closed under addition. -/
theorem add_mem_bouligandTangentCone {Ω : Set H} (hconv : Convex ℝ Ω) {x u v : H} (hx : x ∈ Ω)
    (hu : u ∈ bouligandTangentCone Ω x) (hv : v ∈ bouligandTangentCone Ω x) :
    u + v ∈ bouligandTangentCone Ω x := by
  have hmid : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈ bouligandTangentCone Ω x :=
    convex_bouligandTangentCone hconv hx hu hv (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_add, smul_smul] using
    smul_mem_bouligandTangentCone hconv hx (c := (2 : ℝ)) (by norm_num) hmid

/-- Bundled `ProperCone ℝ H` with carrier `bouligandTangentCone Ω x` for convex `Ω`, `x ∈ Ω`. -/
def bouligandTangentConeProperCone {Ω : Set H} (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) :
    ProperCone ℝ H where
  carrier := bouligandTangentCone Ω x
  add_mem' hu hv := add_mem_bouligandTangentCone hconv hx hu hv
  zero_mem' := zero_mem_bouligandTangentCone hx
  smul_mem' c _ hd := smul_mem_bouligandTangentCone hconv hx c.val_nonneg hd
  isClosed' := isClosed_bouligandTangentCone Ω x

/-- Definitional carrier equality for `Optimization.bouligandTangentConeProperCone`. -/
theorem bouligandTangentConeProperCone_def {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) : (bouligandTangentConeProperCone hconv hx : Set H) = bouligandTangentCone Ω x :=
  rfl

/-- Membership in `bouligandTangentConeProperCone hconv hx` equals `bouligandTangentCone Ω x`. -/
@[simp, grind =] theorem mem_bouligandTangentConeProperCone_iff {Ω : Set H} (hconv : Convex ℝ Ω)
    {x d : H} (hx : x ∈ Ω) :
    d ∈ bouligandTangentConeProperCone hconv hx ↔ d ∈ bouligandTangentCone Ω x := Iff.rfl

/-- For convex `Ω` and `x ∈ Ω`, the polar of the Bouligand tangent cone is the normal cone. -/
theorem polarCone_bouligandTangentCone_eq_normalCone {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) : polarCone (bouligandTangentCone Ω x) = normalCone Ω x := by
  rw [bouligandTangentCone_eq_closure_radialCone hconv hx, polarCone_closure,
    polarCone_radialCone_eq_normalCone hx]
end Cones

/-! ### Polar cone duality and Moreau orthogonal decomposition -/

section PolarAndMoreau
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For `K : ProperCone ℝ H`, `polarCone (K : Set H)` equals the carrier of `ProperCone.polar K`. -/
theorem polarCone_eq_properCone_polar (K : ProperCone ℝ H) :
    polarCone (K : Set H) = (K.polar : Set H) := by
  ext v; simp only [mem_polarCone_iff, SetLike.mem_coe, ProperCone.mem_polar_iff]
  exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ by rw [real_inner_comm]

private def mkProperCone {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) : ProperCone ℝ H where
  carrier := K
  zero_mem' := by obtain ⟨u, hu⟩ := hne; simpa using hcone 0 le_rfl u hu
  smul_mem' c _ hu := hcone c c.val_nonneg _ hu
  add_mem' {u v} hu hv := by
    have hmid : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈ K :=
      hconv hu hv (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_add, smul_smul] using hcone 2 (by norm_num) _ hmid
  isClosed' := hclosed

private lemma mkProperCone_proj {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) (z : H) :
    metricProj K z = (mkProperCone hne hclosed hconv hcone).proj z :=
  metricProj_eq_properCone_proj (mkProperCone hne hclosed hconv hcone) z

private lemma mkProperCone_polar {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) :
    polarCone K = ((mkProperCone hne hclosed hconv hcone).polar : Set H) :=
  polarCone_eq_properCone_polar (mkProperCone hne hclosed hconv hcone)

private lemma mkProperCone_polar_proj {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) (z : H) :
    metricProj (polarCone K) z = (mkProperCone hne hclosed hconv hcone).polar.proj z := by
  rw [mkProperCone_polar hne hclosed hconv hcone, metricProj_eq_properCone_proj]

/-- Bipolar theorem for a nonempty closed convex cone `K : Set H`, via `ProperCone.polar_polar`. -/
theorem polarCone_polarCone {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) :
    polarCone (polarCone K) = K := by
  rw [mkProperCone_polar hne hclosed hconv hcone, polarCone_eq_properCone_polar,
    ProperCone.polar_polar]; rfl

/-- For convex `Ω` and `x ∈ Ω`, the polar of `normalCone Ω x` is `bouligandTangentCone Ω x`. -/
theorem polarCone_normalCone_eq_bouligandTangentCone {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) : polarCone (normalCone Ω x) = bouligandTangentCone Ω x := by
  let T := bouligandTangentConeProperCone hconv hx
  rw [← polarCone_bouligandTangentCone_eq_normalCone hconv hx,
    ← bouligandTangentConeProperCone_def hconv hx, polarCone_eq_properCone_polar T,
    polarCone_eq_properCone_polar T.polar, ProperCone.polar_polar]

/-- **Moreau's orthogonal cone decomposition** for a nonempty closed convex cone `K : Set H`,
reduced directly to `ProperCone.eq_proj_and_polar_proj_iff`. -/
theorem moreau_decomp_metricProj_iff {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) {z x y : H} :
    (x = metricProj K z ∧ y = metricProj (polarCone K) z) ↔
      x ∈ K ∧ y ∈ polarCone K ∧ ⟪x, y⟫_ℝ = 0 ∧ z = x + y := by
  rw [mkProperCone_proj hne hclosed hconv hcone, mkProperCone_polar_proj hne hclosed hconv hcone,
    mkProperCone_polar hne hclosed hconv hcone]
  exact ProperCone.eq_proj_and_polar_proj_iff (K := mkProperCone hne hclosed hconv hcone)

/-- Every `z : H` decomposes as `metricProj K z + metricProj (polarCone K) z = z`. -/
theorem add_polarCone_metricProj_eq_self {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) (z : H) :
    metricProj K z + metricProj (polarCone K) z = z := by
  rw [mkProperCone_proj hne hclosed hconv hcone, mkProperCone_polar_proj hne hclosed hconv hcone]
  exact (mkProperCone hne hclosed hconv hcone).add_polar_proj_eq_self z

/-- Orthogonality of `metricProj K z` and `metricProj (polarCone K) z`. -/
theorem inner_metricProj_polarCone_metricProj {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) (z : H) :
    ⟪metricProj K z, metricProj (polarCone K) z⟫_ℝ = 0 := by
  rw [mkProperCone_proj hne hclosed hconv hcone, mkProperCone_polar_proj hne hclosed hconv hcone]
  exact (mkProperCone hne hclosed hconv hcone).inner_proj_polar_proj z

/-- Pythagorean identity for Moreau's orthogonal cone decomposition. -/
theorem norm_sq_eq_norm_metricProj_sq_add_norm_polarCone_metricProj_sq {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) (z : H) :
    ‖z‖ ^ 2 = ‖metricProj K z‖ ^ 2 + ‖metricProj (polarCone K) z‖ ^ 2 := by
  rw [mkProperCone_proj hne hclosed hconv hcone, mkProperCone_polar_proj hne hclosed hconv hcone]
  exact (mkProperCone hne hclosed hconv hcone).norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq z
end PolarAndMoreau

/-! ### Projected gradient and 4-way criticality -/

section ProjectedGradientAndCriticality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected negative gradient at `x` with respect to `Ω`: the metric projection of `-g` onto
`bouligandTangentCone Ω x`. -/
noncomputable def projectedGradient (Ω : Set H) (g x : H) : H :=
  metricProj (bouligandTangentCone Ω x) (-g)

/-- Definitional unfolding of `Optimization.projectedGradient`. -/
theorem projectedGradient_def (Ω : Set H) (g x : H) :
    projectedGradient Ω g x = metricProj (bouligandTangentCone Ω x) (-g) := rfl

private lemma projectedGradient_eq_cone_proj {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) (g : H) :
    projectedGradient Ω g x = (bouligandTangentConeProperCone hconv hx).proj (-g) := by
  rw [projectedGradient_def, ← bouligandTangentConeProperCone_def hconv hx,
    metricProj_eq_properCone_proj]

/-- Zero gradient yields zero projected gradient, unconditionally. -/
@[simp, grind =] theorem projectedGradient_zero (Ω : Set H) (x : H) :
    projectedGradient Ω 0 x = 0 := by
  rw [projectedGradient_def, neg_zero]
  by_cases h : (bouligandTangentCone Ω x).Nonempty ∧ IsClosed (bouligandTangentCone Ω x) ∧
      Convex ℝ (bouligandTangentCone Ω x)
  · exact metricProj_eq_self (zero_mem_tangentConeAt (mem_closure_of_nonempty_tangentConeAt h.1))
  · exact metricProj_of_not h 0

/-- For convex `Ω` and `x ∈ Ω`, `projectedGradient Ω g x ∈ bouligandTangentCone Ω x`. -/
theorem projectedGradient_mem {Ω : Set H} (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) (g : H) :
    projectedGradient Ω g x ∈ bouligandTangentCone Ω x := by
  rw [projectedGradient_eq_cone_proj hconv hx]
  exact (bouligandTangentConeProperCone hconv hx).proj_mem (-g)

/-- Moreau orthogonality: `‖projectedGradient Ω g x‖ ^ 2 = ⟪-g, projectedGradient Ω g x⟫_ℝ`. -/
theorem norm_projectedGradient_sq_eq_inner {Ω : Set H} (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω)
    (g : H) : ‖projectedGradient Ω g x‖ ^ 2 = ⟪-g, projectedGradient Ω g x⟫_ℝ := by
  let T := bouligandTangentConeProperCone hconv hx
  rw [projectedGradient_eq_cone_proj hconv hx]
  have horth : ⟪-g - T.proj (-g), T.proj (-g)⟫_ℝ = 0 := T.inner_sub_proj_self (-g)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at horth; linarith

/-- Descent identity: `⟪g, projectedGradient Ω g x⟫_ℝ = -(‖projectedGradient Ω g x‖ ^ 2)`. -/
theorem inner_projectedGradient_eq_neg_norm_sq {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) (g : H) :
    ⟪g, projectedGradient Ω g x⟫_ℝ = -(‖projectedGradient Ω g x‖ ^ 2) := by
  have h := norm_projectedGradient_sq_eq_inner hconv hx g; rw [inner_neg_left] at h; linarith

/-- Non-expansiveness bound: `‖projectedGradient Ω g x‖ ≤ ‖g‖`. -/
theorem norm_projectedGradient_le_norm {Ω : Set H} (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω)
    (g : H) : ‖projectedGradient Ω g x‖ ≤ ‖g‖ := by
  have hsq : ‖projectedGradient Ω g x‖ ^ 2 ≤ ‖g‖ * ‖projectedGradient Ω g x‖ := by
    rw [norm_projectedGradient_sq_eq_inner hconv hx g]
    simpa [norm_neg] using real_inner_le_norm (-g) (projectedGradient Ω g x)
  rcases eq_or_lt_of_le (norm_nonneg (projectedGradient Ω g x)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg g
  · nlinarith

/-- The residual `-g - projectedGradient Ω g x` belongs to `normalCone Ω x`. -/
theorem neg_sub_projectedGradient_mem_normalCone {Ω : Set H} (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) (g : H) : -g - projectedGradient Ω g x ∈ normalCone Ω x := by
  let T := bouligandTangentConeProperCone hconv hx
  rw [projectedGradient_eq_cone_proj hconv hx,
    ← polarCone_bouligandTangentCone_eq_normalCone hconv hx,
    ← bouligandTangentConeProperCone_def hconv hx, polarCone_eq_properCone_polar T]
  exact T.sub_proj_mem_polar (-g)

/-- `projectedGradient Ω g x = 0` holds if and only if `-g ∈ normalCone Ω x`. -/
theorem projectedGradient_eq_zero_iff {Ω : Set H} (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω)
    (g : H) : projectedGradient Ω g x = 0 ↔ -g ∈ normalCone Ω x := by
  let T := bouligandTangentConeProperCone hconv hx
  rw [projectedGradient_eq_cone_proj hconv hx, T.proj_eq_zero_iff, ← SetLike.mem_coe,
    ← polarCone_eq_properCone_polar T, bouligandTangentConeProperCone_def hconv hx,
    polarCone_bouligandTangentCone_eq_normalCone hconv hx]

/-- **4-way criticality equivalence** (`List.TFAE`): for closed convex `Ω`, `x ∈ Ω`, and `g : H`,
fixed-point stationarity, variational inequality stationarity, normal-cone inclusion, and vanishing
projected gradient are all equivalent. -/
theorem criticality_tfae {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) {x : H}
    (hx : x ∈ Ω) (g : H) :
    List.TFAE
      [ metricProj Ω (x - g) = x,
        ∀ y ∈ Ω, 0 ≤ ⟪g, y - x⟫_ℝ,
        -g ∈ normalCone Ω x,
        projectedGradient Ω g x = 0 ] := by
  tfae_have 1 ↔ 2 := by
    have hvi := GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
      ⟨x, hx⟩ hclosed.isComplete hconv (G := fun _ ↦ g) (γ := 1) one_pos (x := x)
    rw [one_smul, ← metricProj_eq_hilbertProjection ⟨x, hx⟩ hclosed hconv (x - g),
      GameTheory.isVariationalInequalitySol_iff] at hvi
    simpa [hx] using hvi.symm
  tfae_have 2 ↔ 3 := by
    rw [mem_normalCone_iff]
    refine ⟨fun h ↦ ⟨hx, fun y hy ↦ by rw [inner_neg_left, neg_nonpos]; exact h y hy⟩,
      fun h y hy ↦ by have hy' := h.2 y hy; rwa [inner_neg_left, neg_nonpos] at hy'⟩
  tfae_have 3 ↔ 4 := (projectedGradient_eq_zero_iff hconv hx g).symm
  tfae_finish

/-- Step-length upper bound via `projectedGradient`: for closed convex `Ω`, `x ∈ Ω`, `g : H`, and
`0 ≤ α`, `‖metricProj Ω (x - α • g) - x‖ ≤ α * ‖projectedGradient Ω g x‖`. -/
theorem norm_metricProj_sub_le_norm_projectedGradient {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) (g : H) {α : ℝ} (hα : 0 ≤ α) :
    ‖metricProj Ω (x - α • g) - x‖ ≤ α * ‖projectedGradient Ω g x‖ := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp [metricProj_eq_self hx]
  · set p := metricProj Ω (x - α • g); set d := p - x; set u := projectedGradient Ω g x
    have hv : ⟪-g - u, d⟫_ℝ ≤ 0 := (neg_sub_projectedGradient_mem_normalCone hconv hx g).2 p
      (metricProj_mem ⟨x, hx⟩ hclosed hconv _)
    have hdesc : ⟪g, d⟫_ℝ ≤ -(1 / α) * ‖d‖ ^ 2 :=
      inner_neg_smul_metricProj_le hclosed hconv hx g hpos
    have hsplit : ⟪-g, d⟫_ℝ = ⟪u, d⟫_ℝ + ⟪-g - u, d⟫_ℝ := by rw [← inner_add_left]; congr 1; abel
    have hneg : -⟪g, d⟫_ℝ ≤ ‖u‖ * ‖d‖ := by
      rw [← inner_neg_left]
      exact (by linarith : ⟪-g, d⟫_ℝ ≤ ⟪u, d⟫_ℝ).trans (real_inner_le_norm u d)
    have hmul : α * ((1 / α) * ‖d‖ ^ 2) ≤ α * (‖u‖ * ‖d‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hpos.le
    rw [show α * ((1 / α) * ‖d‖ ^ 2) = ‖d‖ ^ 2 by field_simp [hpos.ne']] at hmul
    rcases eq_or_lt_of_le (norm_nonneg d) with h0 | hdpos
    · rw [← h0]; exact mul_nonneg hpos.le (norm_nonneg u)
    · nlinarith

/-- Scaled step-length upper bound: for `0 < α`,
`‖metricProj Ω (x - α • g) - x‖ / α ≤ ‖projectedGradient Ω g x‖`. -/
theorem norm_metricProj_sub_div_le_norm_projectedGradient {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) (g : H) {α : ℝ} (hα : 0 < α) :
    ‖metricProj Ω (x - α • g) - x‖ / α ≤ ‖projectedGradient Ω g x‖ := by
  rw [div_le_iff₀ hα, mul_comm]
  exact norm_metricProj_sub_le_norm_projectedGradient hclosed hconv hx g hα.le
end ProjectedGradientAndCriticality

/-! ### Product (`PiLp 2`) decompositions -/

section ProductSetBasic
variable {ι : Type*} {E : ι → Type*}
/-- The coordinatewise product set `{x : PiLp 2 E | ∀ k, x k ∈ Ω k}` inside `PiLp 2 E`. -/
def productSet (Ω : ∀ k : ι, Set (E k)) : Set (PiLp 2 E) := {x | ∀ k, x k ∈ Ω k}

/-- Definitional unfolding of `Optimization.productSet`. -/
theorem productSet_def (Ω : ∀ k : ι, Set (E k)) :
    productSet Ω = {x : PiLp 2 E | ∀ k, x k ∈ Ω k} := rfl

/-- Membership characterization for `Optimization.productSet`. -/
@[simp, grind =] theorem mem_productSet_iff {Ω : ∀ k : ι, Set (E k)} {x : PiLp 2 E} :
    x ∈ productSet Ω ↔ ∀ k, x k ∈ Ω k := Iff.rfl

/-- `Optimization.productSet Ω` is nonempty if and only if every factor `Ω k` is nonempty. -/
theorem nonempty_productSet_iff {Ω : ∀ k : ι, Set (E k)} :
    (productSet Ω).Nonempty ↔ ∀ k, (Ω k).Nonempty :=
  ⟨fun ⟨x, hx⟩ k ↦ ⟨x k, hx k⟩, fun h ↦
    ⟨WithLp.toLp 2 fun k ↦ (h k).some, fun k ↦ (h k).some_mem⟩⟩

/-- A `PiLp 2` product of closed sets is closed. -/
theorem isClosed_productSet [∀ k, TopologicalSpace (E k)] {Ω : ∀ k : ι, Set (E k)}
    (hclosed : ∀ k, IsClosed (Ω k)) : IsClosed (productSet Ω) := by
  rw [show productSet Ω = ⋂ k : ι, (fun x : PiLp 2 E ↦ x k) ⁻¹' Ω k by ext x; simp]
  exact isClosed_iInter fun k ↦ (hclosed k).preimage (PiLp.continuous_apply 2 E k)

/-- A `PiLp 2` product of convex sets is convex. -/
theorem convex_productSet [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)]
    {Ω : ∀ k : ι, Set (E k)} (hconv : ∀ k, Convex ℝ (Ω k)) : Convex ℝ (productSet Ω) :=
  fun _ hx _ hy _ _ ha hb hab k ↦ hconv k (hx k) (hy k) ha hb hab
end ProductSetBasic

section ProductDecompositions
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
/-- For a family of sets each containing `0`, `polarCone (productSet K)` splits coordinatewise. -/
theorem polarCone_productSet {K : ∀ k : ι, Set (E k)} (h0 : ∀ k, (0 : E k) ∈ K k) :
    polarCone (productSet K) = productSet (fun k ↦ polarCone (K k)) := by
  classical
  ext v; simp only [mem_polarCone_iff, mem_productSet_iff]
  refine ⟨fun h k yk hyk ↦ ?_, fun h y hy ↦ ?_⟩
  · let y : PiLp 2 E := WithLp.toLp 2 (Pi.single k yk)
    have hy : y ∈ productSet K := fun j ↦ by
      change Pi.single k yk j ∈ K j
      by_cases hj : j = k
      · subst hj; simpa using hyk
      · simp [Pi.single_eq_of_ne hj, h0 j]
    have hle := h y hy; rw [PiLp.inner_apply] at hle
    have hsum : ∑ j : ι, ⟪v.ofLp j, y.ofLp j⟫_ℝ = ⟪v k, yk⟫_ℝ :=
      (Finset.sum_eq_single k (fun j _ hj ↦ by simp [y, Pi.single_eq_of_ne hj])
        (by simp)).trans (by simp [y])
    rwa [hsum] at hle
  · rw [PiLp.inner_apply]; exact Finset.sum_nonpos fun k _ ↦ h k (y k) (hy k)

/-- The normal cone of `productSet Ω` splits coordinatewise at every point `x : PiLp 2 E`. -/
theorem normalCone_productSet (Ω : ∀ k : ι, Set (E k)) (x : PiLp 2 E) :
    normalCone (productSet Ω) x = productSet (fun k ↦ normalCone (Ω k) (x k)) := by
  classical
  ext v; simp only [mem_normalCone_iff, mem_productSet_iff]
  refine ⟨fun ⟨hx, h⟩ k ↦ ⟨hx k, fun yk hyk ↦ ?_⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun y hy ↦ ?_⟩⟩
  · let y : PiLp 2 E := WithLp.toLp 2 (Function.update x.ofLp k yk)
    have hy : ∀ j, y j ∈ Ω j := fun j ↦ by
      change Function.update x.ofLp k yk j ∈ Ω j
      by_cases hj : j = k
      · subst hj; simpa using hyk
      · simpa [hj] using hx j
    have hle := h y hy; rw [PiLp.inner_apply] at hle
    have hsum : ∑ j : ι, ⟪v.ofLp j, (y - x).ofLp j⟫_ℝ = ⟪v k, yk - x k⟫_ℝ :=
      (Finset.sum_eq_single k (fun j _ hj ↦ by simp [y, hj]) (by simp)).trans (by simp [y])
    rwa [hsum] at hle
  · rw [PiLp.inner_apply]; exact Finset.sum_nonpos fun k _ ↦ (h k).2 (y k) (hy k)

section CompleteFactors
variable [∀ k, CompleteSpace (E k)]
/-- Metric projection onto `productSet Ω` splits coordinatewise on `PiLp 2 E`. -/
theorem metricProj_productSet {Ω : ∀ k : ι, Set (E k)} (hne : ∀ k, (Ω k).Nonempty)
    (hclosed : ∀ k, IsClosed (Ω k)) (hconv : ∀ k, Convex ℝ (Ω k)) (x : PiLp 2 E) (k : ι) :
    metricProj (productSet Ω) x k = metricProj (Ω k) (x k) := by
  let p : PiLp 2 E := WithLp.toLp 2 fun j ↦ metricProj (Ω j) (x j)
  suffices hp : p = metricProj (productSet Ω) x by rw [← hp]
  rw [eq_metricProj_iff (nonempty_productSet_iff.mpr hne) (isClosed_productSet hclosed)
    (convex_productSet hconv)]
  refine ⟨fun j ↦ metricProj_mem (hne j) (hclosed j) (hconv j) (x j), fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  exact Finset.sum_nonpos fun j _ ↦
    inner_sub_metricProj_le_zero (hne j) (hclosed j) (hconv j) (x j) (hy j)

/-- For convex factor sets `Ω k` and `x ∈ productSet Ω`, `bouligandTangentCone` splits
coordinatewise on `PiLp 2 E`. -/
theorem bouligandTangentCone_productSet {Ω : ∀ k : ι, Set (E k)}
    (hconv : ∀ k, Convex ℝ (Ω k)) {x : PiLp 2 E} (hx : x ∈ productSet Ω) :
    bouligandTangentCone (productSet Ω) x =
      productSet (fun k ↦ bouligandTangentCone (Ω k) (x k)) := by
  rw [← polarCone_normalCone_eq_bouligandTangentCone (convex_productSet hconv) hx,
    normalCone_productSet, polarCone_productSet (fun k ↦ zero_mem_normalCone (hx k))]
  ext v; simp only [mem_productSet_iff]
  exact forall_congr' fun k ↦ by
    rw [polarCone_normalCone_eq_bouligandTangentCone (hconv k) (hx k)]

/-- For convex factor sets `Ω k` and `x ∈ productSet Ω`, `projectedGradient` splits
coordinatewise on `PiLp 2 E`. -/
theorem projectedGradient_productSet {Ω : ∀ k : ι, Set (E k)} (hconv : ∀ k, Convex ℝ (Ω k))
    {x : PiLp 2 E} (hx : x ∈ productSet Ω) (g : PiLp 2 E) (k : ι) :
    projectedGradient (productSet Ω) g x k = projectedGradient (Ω k) (g k) (x k) := by
  rw [projectedGradient_def, bouligandTangentCone_productSet hconv hx,
    metricProj_productSet (fun j ↦ ⟨0, zero_mem_bouligandTangentCone (hx j)⟩)
      (fun j ↦ isClosed_bouligandTangentCone (Ω j) (x j))
      (fun j ↦ convex_bouligandTangentCone (hconv j) (hx j))]
  rfl

/-- Squared norm decomposition of `projectedGradient` on `productSet Ω`. -/
theorem norm_projectedGradient_productSet_sq {Ω : ∀ k : ι, Set (E k)}
    (hconv : ∀ k, Convex ℝ (Ω k)) {x : PiLp 2 E} (hx : x ∈ productSet Ω) (g : PiLp 2 E) :
    ‖projectedGradient (productSet Ω) g x‖ ^ 2 =
      ∑ k : ι, ‖projectedGradient (Ω k) (g k) (x k)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [projectedGradient_productSet hconv hx g k]
end CompleteFactors
end ProductDecompositions

/-! ### Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses
/-- The closed unit box `[0, 1]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  productSet (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `Optimization.unitBox`. -/
theorem unitBox_def : unitBox = productSet (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := rfl

/-- Membership characterization for `Optimization.unitBox`. -/
@[simp, grind =] theorem mem_unitBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitBox ↔ ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

private lemma isClosed_unitBox : IsClosed unitBox := isClosed_productSet fun _ ↦ isClosed_Icc

private lemma convex_unitBox : Convex ℝ unitBox := convex_productSet fun _ ↦ convex_Icc (0 : ℝ) 1

/-- The open right half-plane augmented with `{0}` in `EuclideanSpace ℝ (Fin 2)`: a nonempty
convex cone that is not closed and fails bipolar duality. -/
def openHalfspaceCone : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∨ x = 0}

/-- Definitional unfolding of `Optimization.openHalfspaceCone`. -/
theorem openHalfspaceCone_def :
    openHalfspaceCone = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∨ x = 0} := rfl

/-- Membership characterization for `Optimization.openHalfspaceCone`. -/
@[simp, grind =] theorem mem_openHalfspaceCone_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openHalfspaceCone ↔ 0 < x 0 ∨ x = 0 := Iff.rfl

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma ne_zero_of_coord_one {v : EuclideanSpace ℝ (Fin 2)} {i : Fin 2} (hi : v i = 1) :
    v ≠ 0 := fun h ↦ by rw [h] at hi; simp at hi

/-- Concrete Moreau decomposition witness on the nonnegative orthant in `EuclideanSpace ℝ (Fin 2)`:
for `z = (-1, 2)`, the unique orthogonal cone decomposition is `x = (0, 2)` and `y = (-1, 0)`. -/
theorem moreau_decomp_nonnegOrthant_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := ProperCone.nonnegOrthant (Fin 2)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 2]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 2]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    x = metricProj K z ∧ y = metricProj (polarCone K) z ∧
      ⟪x, y⟫_ℝ = 0 ∧ z = x + y ∧ ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  intro K z x y; let P := ProperCone.nonnegOrthant (Fin 2)
  have hxK : x ∈ K := fun i ↦ by fin_cases i <;> simp [x]
  have hyP : y ∈ polarCone K := fun w hw ↦ by
    rw [inner_fin2]; have := hw 0; change (-1 : ℝ) * w 0 + 0 * w 1 ≤ 0; linarith
  have horth : ⟪x, y⟫_ℝ = 0 := by rw [inner_fin2]; change (0 : ℝ) * (-1) + 2 * 0 = 0; norm_num
  have hsum : z = x + y := by ext i; fin_cases i <;> norm_num [z, x, y]
  have hdecomp : x = metricProj K z ∧ y = metricProj (polarCone K) z :=
    (moreau_decomp_metricProj_iff P.nonempty P.isClosed P.convex
      (fun c hc _ hu ↦ P.smul_mem hu hc)).mpr ⟨hxK, hyP, horth, hsum⟩
  exact ⟨hdecomp.1, hdecomp.2, horth, hsum, by
    rw [hdecomp.1, hdecomp.2]
    exact norm_sq_eq_norm_metricProj_sq_add_norm_polarCone_metricProj_sq
      P.nonempty P.isClosed P.convex (fun c hc _ hu ↦ P.smul_mem hu hc) z⟩

/-- Positive criticality witness on `unitBox`: at corner `x₀ = (0, 1)` with nonzero gradient
`g = (1, -1)`, all four criticality conditions hold simultaneously. -/
theorem critical_unitBox_corner_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    x₀ ∈ unitBox ∧ g ≠ 0 ∧ metricProj unitBox (x₀ - g) = x₀ ∧
      (∀ y ∈ unitBox, 0 ≤ ⟪g, y - x₀⟫_ℝ) ∧
      -g ∈ normalCone unitBox x₀ ∧ projectedGradient unitBox g x₀ = 0 := by
  intro x₀ g
  have hx₀ : x₀ ∈ unitBox := fun i ↦ by fin_cases i <;> simp [x₀]
  have hvi : ∀ y ∈ unitBox, 0 ≤ ⟪g, y - x₀⟫_ℝ := fun y hy ↦ by
    rw [inner_fin2]; have := (hy 0).1; have := (hy 1).2
    change 0 ≤ 1 * (y 0 - 0) + (-1) * (y 1 - 1); linarith
  have htfae := criticality_tfae isClosed_unitBox convex_unitBox hx₀ g
  exact ⟨hx₀, ne_zero_of_coord_one (i := 0) rfl, (htfae.out 1 2).mpr hvi, hvi,
    (htfae.out 3 2).mpr hvi, (htfae.out 4 2).mpr hvi⟩

/-- Negative criticality witness on `unitBox`: at corner `x₀ = (0, 1)` with `g = (-1, -1)`, all
four criticality conditions fail, and `projectedGradient unitBox g x₀ = (1, 0)` is nonzero. -/
theorem not_critical_unitBox_corner_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), -1]
    x₀ ∈ unitBox ∧ metricProj unitBox (x₀ - g) ≠ x₀ ∧
      ¬ (∀ y ∈ unitBox, 0 ≤ ⟪g, y - x₀⟫_ℝ) ∧ -g ∉ normalCone unitBox x₀ ∧
      projectedGradient unitBox g x₀ = WithLp.toLp 2 ![(1 : ℝ), 0] ∧
      projectedGradient unitBox g x₀ ≠ 0 := by
  intro x₀ g; let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hx₀ : x₀ ∈ unitBox := fun i ↦ by fin_cases i <;> simp [x₀]
  have hnot_vi : ¬ (∀ y ∈ unitBox, 0 ≤ ⟪g, y - x₀⟫_ℝ) := fun h ↦ by
    have h0 := h (WithLp.toLp 2 ![(1 : ℝ), 1]) (fun i ↦ by fin_cases i <;> simp)
    rw [inner_fin2] at h0; change 0 ≤ (-1 : ℝ) * (1 - 0) + (-1) * (1 - 1) at h0; norm_num at h0
  have hp_eq : projectedGradient unitBox g x₀ = p := by
    symm
    rw [projectedGradient_def, eq_metricProj_iff ⟨0, zero_mem_bouligandTangentCone hx₀⟩
      (isClosed_bouligandTangentCone unitBox x₀) (convex_bouligandTangentCone convex_unitBox hx₀)]
    refine ⟨?_, fun d hd ↦ ?_⟩
    · have h11 : WithLp.toLp 2 ![(1 : ℝ), 1] ∈ unitBox := fun i ↦ by fin_cases i <;> simp
      rw [show p = WithLp.toLp 2 ![(1 : ℝ), 1] - x₀ by ext i; fin_cases i <;> norm_num [p, x₀]]
      exact radialCone_subset_bouligandTangentCone convex_unitBox hx₀ (sub_mem_radialCone hx₀ h11)
    · have hpol : -g - p ∈ polarCone (bouligandTangentCone unitBox x₀) := by
        rw [polarCone_bouligandTangentCone_eq_normalCone convex_unitBox hx₀]
        refine ⟨hx₀, fun y hy ↦ ?_⟩
        rw [inner_fin2]; have := (hy 1).2
        change (-(-1 : ℝ) - 1) * (y 0 - 0) + (-(-1) - 0) * (y 1 - 1) ≤ 0; linarith
      have horth : ⟪-g - p, p⟫_ℝ = 0 := by
        rw [inner_fin2]; change (-(-1 : ℝ) - 1) * 1 + (-(-1) - 0) * 0 = 0; norm_num
      rw [inner_sub_right, horth, sub_zero]; exact hpol d hd
  have htfae := criticality_tfae isClosed_unitBox convex_unitBox hx₀ g
  exact ⟨hx₀, mt (htfae.out 1 2).mp hnot_vi, hnot_vi, mt (htfae.out 3 2).mp hnot_vi, hp_eq,
    hp_eq ▸ ne_zero_of_coord_one (i := 0) rfl⟩

/-- Sharpness witness for closedness in the bipolar theorem: `openHalfspaceCone` is a nonempty
convex cone in `EuclideanSpace ℝ (Fin 2)` that is not closed and satisfies
`polarCone (polarCone openHalfspaceCone) ≠ openHalfspaceCone`. -/
theorem openHalfspaceCone_polarCone_polarCone_ne :
    openHalfspaceCone.Nonempty ∧ Convex ℝ openHalfspaceCone ∧
      (∀ c : ℝ, 0 ≤ c → ∀ u ∈ openHalfspaceCone, c • u ∈ openHalfspaceCone) ∧
      ¬ IsClosed openHalfspaceCone ∧
      polarCone (polarCone openHalfspaceCone) ≠ openHalfspaceCone := by
  have hne : openHalfspaceCone.Nonempty := ⟨0, Or.inr rfl⟩
  have hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ openHalfspaceCone, c • u ∈ openHalfspaceCone := by
    rintro c hc u (hu | rfl)
    · rcases eq_or_lt_of_le hc with rfl | hcpos
      · exact Or.inr (zero_smul ℝ u)
      · exact Or.inl (mul_pos hcpos hu)
    · exact Or.inr (smul_zero c)
  have hconv : Convex ℝ openHalfspaceCone := by
    intro u hu v hv a b ha hb hab
    rcases ha.eq_or_lt with rfl | hapos
    · simpa [show b = 1 by linarith] using hv
    rcases hb.eq_or_lt with rfl | hbpos
    · simpa [show a = 1 by linarith] using hu
    rcases hu with hu | rfl <;> rcases hv with hv | rfl
    · exact Or.inl (by change 0 < a * u 0 + b * v 0; positivity)
    · exact Or.inl (by change 0 < a * u 0 + b * 0; nlinarith)
    · exact Or.inl (by change 0 < a * 0 + b * v 0; nlinarith)
    · exact Or.inr (by simp)
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have he₁_notMem : e₁ ∉ openHalfspaceCone :=
    fun h ↦ h.elim (lt_irrefl (0 : ℝ)) (ne_zero_of_coord_one (i := 1) rfl)
  have he₁_bipolar : e₁ ∈ polarCone (polarCone openHalfspaceCone) := fun v hv ↦ by
    have hv1 : v 1 = 0 := by
      by_contra hne1
      have hle := hv (WithLp.toLp 2 ![(1 : ℝ), (|v 0| + 1) / v 1])
        (Or.inl (by change (0 : ℝ) < 1; norm_num))
      rw [inner_fin2] at hle
      change v 0 * 1 + v 1 * ((|v 0| + 1) / v 1) ≤ 0 at hle
      rw [mul_div_cancel₀ _ hne1] at hle; linarith [neg_abs_le (v 0)]
    rw [inner_fin2]; change 0 * v 0 + 1 * v 1 ≤ 0; rw [hv1]; norm_num
  have hne_bipolar : polarCone (polarCone openHalfspaceCone) ≠ openHalfspaceCone :=
    fun heq ↦ he₁_notMem (heq ▸ he₁_bipolar)
  exact ⟨hne, hconv, hcone, fun hcl ↦ hne_bipolar (polarCone_polarCone hne hcl hconv hcone),
    hne_bipolar⟩
end Witnesses
end Optimization
