module

public import PaperLib.Geometry.Finsler.ManifoldBerwald
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Manifold $(\alpha, \beta)$-Metrics, $m$-Kropina Domains, and Parallel 1-Form Constancy

Manifold-level theory for $(\alpha, \beta)$-metrics and $m$-Kropina metrics on smooth manifolds
with a nondegenerate metric `g` and smooth `1`-form `b` (standard Lean axioms): building blocks,
horizontal constancy for parallel `1`-forms, explicit `m`-Kropina Hessian and sharp nondegeneracy
equivalence, Finsler obstructions, `IsManifoldFinslerMetric` existence on `mKropinaConicDomain`,
and `ℝ³` Euclidean and Minkowski witnesses.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set
open TauCeti.Manifold (ContMDiffNondegenerateMetric christoffelMap christoffelMap_comm
  covariantDerivative_symm_apply_symm minkowskiBilin3CLM
  minkowskiBilin3CLM_apply minkowskiMetric3 minkowskiMetric3_apply)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FinslerGeometry

/-! ### 1. Manifold $(\alpha, \beta)$ and $m$-Kropina Building Blocks -/

section AlphaBetaBlocks

section NoManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `1`-form pairing `β(x, y) = b_x(y)` on `TM`. -/
def manifoldBeta (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (p : TangentBundle I M) : ℝ :=
  b p.proj p.snd

/-- Definitional expansion of `manifoldBeta`. -/
theorem manifoldBeta_def (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    manifoldBeta b = fun p ↦ b p.proj p.snd := by rfl

/-- Pointwise evaluation formula for `manifoldBeta`. -/
@[simp, grind =] theorem manifoldBeta_apply (b : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (p : TangentBundle I M) : manifoldBeta b p = b p.proj p.snd := by rfl

/-- Linear scaling of `manifoldBeta` along tangent fibers. -/
theorem manifoldBeta_smul (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (c : ℝ)
    (p : TangentBundle I M) : manifoldBeta b ⟨p.proj, c • p.snd⟩ = c * manifoldBeta b p := by
  simp only [manifoldBeta_apply, map_smul, smul_eq_mul]
end NoManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma metric_symm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) : g x u v = g x v u := (g.symm x).eq u v

private lemma chartMetric_symm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ : M}
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (u v : E) :
    g.chartMetric x₀ z u v = g.chartMetric x₀ z v u := (g.isSymm_chartMetric hz).eq u v

section ExplicitGB
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (b : (x : M) → TangentSpace I x →L[ℝ] ℝ)

/-- The indefinite Riemannian norm `α(p) = √|g_x(y, y)|` on `TM`. -/
def manifoldAlpha (p : TangentBundle I M) : ℝ := Real.sqrt |g p.proj p.snd p.snd|

/-- Definitional expansion of `manifoldAlpha`. -/
theorem manifoldAlpha_def : manifoldAlpha g = fun p ↦ Real.sqrt |g p.proj p.snd p.snd| := by rfl

/-- Pointwise evaluation formula for `manifoldAlpha`. -/
@[simp, grind =] theorem manifoldAlpha_apply (p : TangentBundle I M) :
    manifoldAlpha g p = Real.sqrt |g p.proj p.snd p.snd| := by rfl

/-- Nonnegativity of `manifoldAlpha`. -/
theorem manifoldAlpha_nonneg (p : TangentBundle I M) : 0 ≤ manifoldAlpha g p := Real.sqrt_nonneg _

/-- Squaring `manifoldAlpha g p` recovers `|g p.proj p.snd p.snd|`. -/
theorem sq_manifoldAlpha (p : TangentBundle I M) :
    manifoldAlpha g p ^ 2 = |g p.proj p.snd p.snd| := Real.sq_sqrt (abs_nonneg _)

/-- Positive `1`-homogeneity of `manifoldAlpha` for nonnegative scalars. -/
theorem manifoldAlpha_smul {c : ℝ} (hc : 0 ≤ c) (p : TangentBundle I M) :
    manifoldAlpha g ⟨p.proj, c • p.snd⟩ = c * manifoldAlpha g p := by
  have hq : g p.proj (c • p.snd) (c • p.snd) = (c * c) * g p.proj p.snd p.snd := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [manifoldAlpha_apply, manifoldAlpha_apply, hq, abs_mul, abs_of_nonneg (mul_self_nonneg c),
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc]

/-- General manifold `(α, β)`-functional `F(x, y) = α(x, y) * φ(β(x, y) / α(x, y))`. -/
def manifoldAlphaBeta (φ : ℝ → ℝ) (p : TangentBundle I M) : ℝ :=
  manifoldAlpha g p * φ (manifoldBeta b p / manifoldAlpha g p)

/-- Definitional expansion of `manifoldAlphaBeta`. -/
theorem manifoldAlphaBeta_def (φ : ℝ → ℝ) : manifoldAlphaBeta g b φ =
    fun p ↦ manifoldAlpha g p * φ (manifoldBeta b p / manifoldAlpha g p) := by rfl

/-- Pointwise evaluation formula for `manifoldAlphaBeta`. -/
@[simp, grind =] theorem manifoldAlphaBeta_apply (φ : ℝ → ℝ) (p : TangentBundle I M) :
    manifoldAlphaBeta g b φ p =
      manifoldAlpha g p * φ (manifoldBeta b p / manifoldAlpha g p) := by rfl

/-- Positive `1`-homogeneity of `manifoldAlphaBeta` along tangent fibers. -/
theorem manifoldAlphaBeta_smul_pos (φ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (p : TangentBundle I M) :
    manifoldAlphaBeta g b φ ⟨p.proj, c • p.snd⟩ = c * manifoldAlphaBeta g b φ p := by
  rw [manifoldAlphaBeta_apply, manifoldAlphaBeta_apply, manifoldAlpha_smul g hc.le,
    manifoldBeta_smul, mul_div_mul_left _ _ hc.ne', mul_assoc]

/-- The `m`-Kropina functional `F_m(x, y) = α(x, y)^{1 + m} * β(x, y)^{-m}` on `TM`. -/
def mKropinaMetric (m : ℝ) (p : TangentBundle I M) : ℝ :=
  manifoldAlpha g p ^ (1 + m) * manifoldBeta b p ^ (-m)

/-- Definitional expansion of `mKropinaMetric`. -/
theorem mKropinaMetric_def (m : ℝ) :
    mKropinaMetric g b m = fun p ↦ manifoldAlpha g p ^ (1 + m) * manifoldBeta b p ^ (-m) := by rfl

/-- Pointwise evaluation formula for `mKropinaMetric`. -/
@[simp, grind =] theorem mKropinaMetric_apply (m : ℝ) (p : TangentBundle I M) :
    mKropinaMetric g b m p = manifoldAlpha g p ^ (1 + m) * manifoldBeta b p ^ (-m) := by rfl
end ExplicitGB

/-- Strict positivity of `manifoldAlpha g p` whenever `g p.proj p.snd p.snd ≠ 0`. -/
theorem manifoldAlpha_pos {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {p : TangentBundle I M} (hp : g p.proj p.snd p.snd ≠ 0) : 0 < manifoldAlpha g p :=
  Real.sqrt_pos.mpr (abs_pos.mpr hp)

/-- Nonnegativity of `mKropinaMetric` wherever `0 ≤ b p.proj p.snd`. -/
theorem mKropinaMetric_nonneg {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} (m : ℝ) {p : TangentBundle I M}
    (hb : 0 ≤ b p.proj p.snd) : 0 ≤ mKropinaMetric g b m p :=
  mul_nonneg (Real.rpow_nonneg (manifoldAlpha_nonneg g p) _) (Real.rpow_nonneg hb _)

/-- Strict positivity of `mKropinaMetric` where `g(y, y) ≠ 0` and `0 < b(y)`. -/
theorem mKropinaMetric_pos {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} (m : ℝ) {p : TangentBundle I M}
    (hg : g p.proj p.snd p.snd ≠ 0) (hb : 0 < b p.proj p.snd) : 0 < mKropinaMetric g b m p :=
  mul_pos (Real.rpow_pos_of_pos (manifoldAlpha_pos hg) _) (Real.rpow_pos_of_pos hb _)

/-- Positive `1`-homogeneity of `mKropinaMetric` whenever `0 ≤ b p.proj p.snd`. -/
theorem mKropinaMetric_smul_pos {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} (m : ℝ) {p : TangentBundle I M}
    (hb : 0 ≤ b p.proj p.snd) {c : ℝ} (hc : 0 < c) :
    mKropinaMetric g b m ⟨p.proj, c • p.snd⟩ = c * mKropinaMetric g b m p := by
  rw [mKropinaMetric_apply, mKropinaMetric_apply, manifoldAlpha_smul g hc.le, manifoldBeta_smul,
    Real.mul_rpow hc.le (manifoldAlpha_nonneg g p),
    Real.mul_rpow hc.le (show 0 ≤ manifoldBeta b p from hb),
    mul_mul_mul_comm, ← Real.rpow_add hc, add_neg_cancel_right, Real.rpow_one]

/-- Realization of `mKropinaMetric g b m` as `manifoldAlphaBeta g b (fun s ↦ s ^ (-m))`. -/
theorem mKropinaMetric_eq_manifoldAlphaBeta {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} (m : ℝ) {p : TangentBundle I M}
    (hg : g p.proj p.snd p.snd ≠ 0) (hb : 0 < b p.proj p.snd) :
    mKropinaMetric g b m p = manifoldAlphaBeta g b (fun s ↦ s ^ (-m)) p := by
  have hα := manifoldAlpha_pos hg
  rw [mKropinaMetric_apply, manifoldAlphaBeta_apply,
    Real.div_rpow (show 0 ≤ manifoldBeta b p from hb.le) hα.le,
    div_eq_mul_inv, ← Real.rpow_neg hα.le, neg_neg,
    show manifoldAlpha g p ^ (1 + m) = manifoldAlpha g p * manifoldAlpha g p ^ m by
      rw [Real.rpow_add hα, Real.rpow_one]]
  ring

private theorem contMDiff_tangentPair_metric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (fun p : TangentBundle I M ↦ g p.proj p.snd p.snd) := fun p ↦ by
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
    (contMDiffAt_totalSpace_iff.mp
      ((g.contMDiff.comp (contMDiff_proj (TangentSpace I))).clm_bundle_apply₂
        (F₁ := E) (F₂ := E) (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) contMDiff_id contMDiff_id p)).2

private theorem contMDiff_manifoldBeta {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (b y))) :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (manifoldBeta b) := by
  rw [manifoldBeta_def]
  intro p
  exact (contMDiffAt_totalSpace_iff.mp ((hb.comp (contMDiff_proj (TangentSpace I))).clm_bundle_apply
    (E₂ := Trivial M ℝ) (contMDiff_id : ContMDiff I.tangent (I.prod 𝓘(ℝ, E)) ∞ _) p)).2

section DualAndDomain
variable [FiniteDimensional ℝ E]

private lemma metric_sharp_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (β : TangentSpace I x →L[ℝ] ℝ) (w : TangentSpace I x) : g x (g.sharp x β) w = β w :=
  g.apply_sharp_apply x β w

section ExplicitDual
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (b : (x : M) → TangentSpace I x →L[ℝ] ℝ)

/-- Squared `g`-dual norm `‖b_x‖²_g = g_x(b♯_x, b♯_x)` of a `1`-form `b` at `x : M`. -/
def covectorNormSqManifold (x : M) : ℝ := g x (g.sharp x (b x)) (g.sharp x (b x))

/-- Definitional expansion of `covectorNormSqManifold`. -/
theorem covectorNormSqManifold_def :
    covectorNormSqManifold g b = fun x ↦ g x (g.sharp x (b x)) (g.sharp x (b x)) := by rfl

/-- Pointwise evaluation formula for `covectorNormSqManifold`. -/
@[simp, grind =] theorem covectorNormSqManifold_apply (x : M) :
    covectorNormSqManifold g b x = g x (g.sharp x (b x)) (g.sharp x (b x)) := by rfl

/-- Evaluation of `covectorNormSqManifold` as `b_x(b♯_x)`. -/
theorem covectorNormSqManifold_eq_eval (x : M) :
    covectorNormSqManifold g b x = b x (g.sharp x (b x)) :=
  metric_sharp_apply g x (b x) (g.sharp x (b x))

/-- Quadratic scaling of `covectorNormSqManifold` under scaling `b` by `c : ℝ`. -/
theorem covectorNormSqManifold_smul (c : ℝ) (x : M) :
    covectorNormSqManifold g (fun y ↦ c • b y) x = c ^ 2 * covectorNormSqManifold g b x := by
  have hsharp : g.sharp x (c • b x : TangentSpace I x →L[ℝ] ℝ) = c • g.sharp x (b x) :=
    ((g.eq_sharp_iff x (c • g.sharp x (b x)) (c • b x : TangentSpace I x →L[ℝ] ℝ)).2 fun w ↦ by
      simp only [map_smul, smul_apply, metric_sharp_apply, smul_eq_mul]; rfl).symm
  rw [covectorNormSqManifold_apply, hsharp]
  simp only [map_smul, smul_apply, smul_eq_mul, covectorNormSqManifold_apply]; ring

/-- Determinant factor `(1 - m) * b(y)² + m * g(y, y) * ‖b‖²_g` for `m`-Kropina metrics. -/
def mKropinaDetFactor (m : ℝ) (x : M) (y : TangentSpace I x) : ℝ :=
  (1 - m) * b x y ^ 2 + m * g x y y * covectorNormSqManifold g b x

/-- Definitional expansion of `mKropinaDetFactor`. -/
theorem mKropinaDetFactor_def (m : ℝ) (x : M) (y : TangentSpace I x) :
    mKropinaDetFactor g b m x y =
      (1 - m) * b x y ^ 2 + m * g x y y * covectorNormSqManifold g b x := by rfl

/-- Pointwise evaluation formula for `mKropinaDetFactor`. -/
@[simp, grind =] theorem mKropinaDetFactor_apply (m : ℝ) (x : M) (y : TangentSpace I x) :
    mKropinaDetFactor g b m x y =
      (1 - m) * b x y ^ 2 + m * g x y y * covectorNormSqManifold g b x := by rfl

/-- Quadratic homogeneity of `mKropinaDetFactor` in the tangent vector `y`. -/
theorem mKropinaDetFactor_smul (m c : ℝ) (x : M) (y : TangentSpace I x) :
    mKropinaDetFactor g b m x (c • y) = c ^ 2 * mKropinaDetFactor g b m x y := by
  simp only [mKropinaDetFactor_apply, map_smul, smul_apply, smul_eq_mul]; ring

/-- Maximal conic domain `A_m(g, b) ⊆ TM` where `g(y, y) ≠ 0`, `b(y) > 0`, and
`mKropinaDetFactor g b m x y ≠ 0`. -/
def mKropinaConicDomain (m : ℝ) : Set (TangentBundle I M) :=
  {p | g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd ∧ mKropinaDetFactor g b m p.proj p.snd ≠ 0}

/-- Definitional expansion of `mKropinaConicDomain`. -/
theorem mKropinaConicDomain_def (m : ℝ) : mKropinaConicDomain g b m =
    {p | g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd ∧
      mKropinaDetFactor g b m p.proj p.snd ≠ 0} := by rfl
end ExplicitDual

/-- Inverse scaling of `covectorNormSqManifold` under rescaling `g' = c • g` (`c ≠ 0`). -/
theorem covectorNormSqManifold_rescale {g g' : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {c : ℝ} (hc : c ≠ 0) {x : M} (hg' : ∀ u v : TangentSpace I x, g' x u v = c * g x u v)
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    covectorNormSqManifold g' b x = c⁻¹ * covectorNormSqManifold g b x := by
  have hsharp : g'.sharp x (b x) = c⁻¹ • g.sharp x (b x) :=
    ((g'.eq_sharp_iff x (c⁻¹ • g.sharp x (b x)) (b x)).2 fun w ↦ by
      simp only [map_smul, smul_apply, smul_eq_mul, hg', metric_sharp_apply]
      change c⁻¹ * (c * b x w) = b x w; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]).symm
  rw [covectorNormSqManifold_apply, hsharp]
  simp only [map_smul, smul_apply, smul_eq_mul, hg', covectorNormSqManifold_apply]; field_simp

/-- Smoothness of `covectorNormSqManifold g b` for any smooth `1`-form `b`. -/
theorem contMDiff_covectorNormSqManifold (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (b y))) :
    ContMDiff I 𝓘(ℝ) ∞ (covectorNormSqManifold g b) := by
  rw [show covectorNormSqManifold g b = fun x : M ↦ b x (g.sharp x (b x)) from
    funext (covectorNormSqManifold_eq_eval g b)]
  exact fun x ↦ by
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
      (contMDiffAt_totalSpace_iff.mp ((hb.clm_bundle_apply (g.contMDiff_sharp le_rfl hb)) x)).2

/-- Membership characterization for `mKropinaConicDomain`. -/
@[simp, grind =] theorem mem_mKropinaConicDomain_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ} {p : TangentBundle I M} :
    p ∈ mKropinaConicDomain g b m ↔ g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd ∧
      mKropinaDetFactor g b m p.proj p.snd ≠ 0 := by rfl

/-- Positive fiber scaling preserves membership in `mKropinaConicDomain`. -/
theorem smul_mem_mKropinaConicDomain {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ} {p : TangentBundle I M}
    (hp : p ∈ mKropinaConicDomain g b m) {c : ℝ} (hc : 0 < c) :
    (⟨p.proj, c • p.snd⟩ : TangentBundle I M) ∈ mKropinaConicDomain g b m := by
  have hq : g p.proj (c • p.snd) (c • p.snd) = c ^ 2 * g p.proj p.snd p.snd := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  exact ⟨hq ▸ mul_ne_zero (pow_ne_zero 2 hc.ne') hp.1,
    by rw [map_smul, smul_eq_mul]; exact mul_pos hc hp.2.1,
    by dsimp only; rw [mKropinaDetFactor_smul]; exact mul_ne_zero (pow_ne_zero 2 hc.ne') hp.2.2⟩

/-- Openness of `mKropinaConicDomain g b m` in `TM` whenever `b` is smooth. -/
theorem isOpen_mKropinaConicDomain (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (b y))) (m : ℝ) :
    IsOpen (mKropinaConicDomain g b m) := by
  have hq := contMDiff_tangentPair_metric g; have hβ := contMDiff_manifoldBeta hb
  have hdet : ContMDiff I.tangent 𝓘(ℝ) ∞
      (fun p : TangentBundle I M ↦ mKropinaDetFactor g b m p.proj p.snd) :=
    (contMDiff_const.mul (hβ.pow 2)).add ((contMDiff_const.mul hq).mul
      ((contMDiff_covectorNormSqManifold g hb).comp (contMDiff_proj (TangentSpace I))))
  rw [show mKropinaConicDomain g b m = {p | g p.proj p.snd p.snd ≠ 0} ∩
      {p | 0 < b p.proj p.snd} ∩ {p | mKropinaDetFactor g b m p.proj p.snd ≠ 0} by
    ext p; simp [and_assoc]]
  exact ((isOpen_ne.preimage hq.continuous).inter (isOpen_Ioi.preimage hβ.continuous)).inter
    (isOpen_ne.preimage hdet.continuous)

end DualAndDomain
end AlphaBetaBlocks

/-! ### 2. Parallel 1-Form Horizontal Constancy and Nonlinear Connections -/

private theorem hasFDerivAt_bilin_diag_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (y : E) : HasFDerivAt (fun w : E ↦ B w w) (B y + B.flip y) y := by
  refine (B.hasFDerivAt.clm_apply (hasFDerivAt_id y)).congr_fderiv ?_
  ext u; simp [add_apply, ContinuousLinearMap.flip_apply]

private theorem hasDerivAt_abs_rpow {r : ℝ} (hr : r ≠ 0) (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |r| ^ p / r) r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · refine (((Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr hlt).ne')).comp r
      (hasDerivAt_neg r)).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt)
        fun t (ht : t < 0) ↦ congrArg (· ^ p) (abs_of_neg ht))).congr_deriv ?_
    rw [abs_of_neg hlt, Real.rpow_sub (neg_pos.mpr hlt), Real.rpow_one]; ring
  · refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hgt.ne')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt)
        fun t (ht : 0 < t) ↦ congrArg (· ^ p) (abs_of_pos ht))).congr_deriv ?_
    rw [abs_of_pos hgt, Real.rpow_sub hgt, Real.rpow_one]; ring

private theorem differentiableAt_sqrt_abs {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℝ (fun s : ℝ ↦ Real.sqrt |s|) t :=
  (hasDerivAt_abs_rpow ht (1 / 2 : ℝ)).differentiableAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ Real.sqrt_eq_rpow |s|)

section ParallelHorizConst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem contMDiffOn_inChartTotalSpace (x₀ : M) :
    ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞
      (fun p : E × E ↦ TotalSpace.mk' E (E := TangentSpace I) ((extChartAt I x₀).symm p.1)
        ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm p.1) p.2))
      ((extChartAt I x₀).target ×ˢ Set.univ) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have he : MapsTo (fun p : E × E ↦ TotalSpace.mk' E (E := TangentSpace I)
      ((extChartAt I x₀).symm p.1) (e.symm ((extChartAt I x₀).symm p.1) p.2))
      ((extChartAt I x₀).target ×ˢ Set.univ) e.source := fun p hp ↦ by
    rw [e.mem_source]; simpa [e] using (extChartAt I x₀).map_target hp.1
  rw [e.contMDiffOn_iff he]
  refine ⟨(contMDiffOn_extChartAt_symm x₀).comp contDiff_fst.contMDiff.contMDiffOn
    fun _ hp ↦ hp.1, contDiff_snd.contMDiff.contMDiffOn.congr fun p hp ↦ ?_⟩
  change (e ⟨(extChartAt I x₀).symm p.1, e.symm ((extChartAt I x₀).symm p.1) p.2⟩).2 = p.2
  rw [e.apply_mk_symm (by simpa [e] using (extChartAt I x₀).map_target hp.1)]

private theorem contDiffOn_inChartCovector_left {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (b y))) (x₀ : M) (y : E) :
    ContDiffOn ℝ ∞ (fun z' ↦ b ((extChartAt I x₀).symm z')
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z') y))
      (extChartAt I x₀).target := by
  simpa only [Function.comp_def, manifoldBeta_apply, id_eq] using contMDiffOn_iff_contDiffOn.mp
    ((contMDiff_manifoldBeta hb).comp_contMDiffOn ((contMDiffOn_inChartTotalSpace x₀).comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn :
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E × E) ∞ (fun z' ↦ (z', y)) (extChartAt I x₀).target)
      fun _ hz' ↦ ⟨hz', trivial⟩))

private theorem nondegenerate_inChartFinsler {A : Set (TangentBundle I M)}
    {F : TangentBundle I M → ℝ} (hA : IsManifoldFinslerMetric I A F) (x₀ : M) {z' y' : E}
    (hz' : z' ∈ (extChartAt I x₀).target)
    (hpA : (⟨(extChartAt I x₀).symm z',
      (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z') y'⟩ :
        TangentBundle I M) ∈ A) :
    (fundamentalTensor (inChartFinsler I F x₀ z') y').toBilinForm.Nondegenerate := by
  let e := trivializationAt E (TangentSpace I) x₀; let x' := (extChartAt I x₀).symm z'
  have hbase' : x' ∈ e.baseSet := by simpa [e, x'] using (extChartAt I x₀).map_target hz'
  let L : E →L[ℝ] E := e.symmL ℝ x'; let Linv : E →L[ℝ] E := e.continuousLinearMapAt ℝ x'
  let fₓ : E → ℝ := fun w ↦ F (TotalSpace.mk' E x' w)
  have hLy : (L y' : TangentSpace I x') = e.symm x' y' := e.symmL_apply hbase' y'
  have hfx_smooth : ContDiffAt ℝ 2 (halfSq fₓ) (L y') := by
    rw [show L y' = (e.symm x' y' : E) from hLy]
    exact ((hA.contDiffOn_fiber_halfSq x').contDiffAt
      ((hA.isConicSubbundle.fiberOpen x').mem_nhds hpA)).of_le (by simp)
  rw [show inChartFinsler I F x₀ z' = fₓ ∘ L from by
    ext w; rw [Function.comp_apply, inChartFinsler_apply]
    exact congrArg (fun v : TangentSpace I x' ↦ F ⟨x', v⟩) (e.symmL_apply hbase' w).symm]
  have hpull (a b : E) : fundamentalTensor (fₓ ∘ L) y' a b =
      fiberFundamentalTensor I F x' (e.symm x' y') (L a) (L b) := by
    have h := fundamentalTensor_comp_continuousLinearMap L hfx_smooth a b
    rw [show L y' = (e.symm x' y' : E) from hLy] at h
    exact h.trans (fiberFundamentalTensor_apply I F x' (e.symm x' y') (L a) (L b)).symm
  have hnd := hA.nondegenerate hpA
  refine ⟨fun a ha ↦ ?_, fun b hb' ↦ ?_⟩
  · have ha' : (L a : TangentSpace I x') = 0 := hnd.1 _ fun w ↦ by
      have hw := ha (Linv w)
      have hLw : (L (Linv w) : TangentSpace I x') = w := e.symmL_continuousLinearMapAt hbase' w
      rw [ContinuousLinearMap.toBilinForm_apply, hpull, hLw] at hw
      exact hw
    simpa [show Linv (L a) = a from e.continuousLinearMapAt_symmL hbase' a] using congrArg Linv ha'
  · have hb'' : (L b : TangentSpace I x') = 0 := hnd.2 _ fun w ↦ by
      have hw := hb' (Linv w)
      have hLw : (L (Linv w) : TangentSpace I x') = w := e.symmL_continuousLinearMapAt hbase' w
      rw [ContinuousLinearMap.toBilinForm_apply, hpull, hLw] at hw
      exact hw
    simpa [show Linv (L b) = b from e.continuousLinearMapAt_symmL hbase' b] using congrArg Linv hb''

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Horizontal constancy of `g(y, y)` in chart coordinates w.r.t. a Levi-Civita connection. -/
theorem fderiv_chartMetric_diag_eq_christoffelMap
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I)} (hcov : g.IsLeviCivitaConnection cov)
    {ι : Type*} [Fintype ι] (bBas : Module.Basis ι ℝ E)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) (y u : E) :
    fderiv ℝ (fun z' ↦ g.chartMetric x₀ z' y y) z u =
      fderiv ℝ (fun y' ↦ g.chartMetric x₀ z y' y') y
        (christoffelMap bBas
          (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
          ((extChartAt I x₀).symm z) y u) := by
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hint : extChartAt I x₀ x ∈ interior (Set.range I) := by
    rw [I.range_eq_univ, interior_univ]; trivial
  have hg_diff : DifferentiableAt ℝ (g.chartMetric x₀) z :=
    ((g.contDiffOn_chartMetric x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)
  have hlhs := DFunLike.congr_fun ((hg_diff.hasFDerivAt.clm_apply
    (hasFDerivAt_const y z)).clm_apply (hasFDerivAt_const y z)).fderiv u
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at hlhs
  have hcomp := hcov.isMetricCompatible.fderiv_chartMetric_apply bBas hx hint u y y
  rw [(extChartAt I x₀).right_inv hz] at hcomp
  have hrhs := DFunLike.congr_fun (hasFDerivAt_bilin_diag_self (g.chartMetric x₀ z) y).fderiv
    (christoffelMap bBas
      (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
      x y u)
  simp only [add_apply, ContinuousLinearMap.flip_apply] at hrhs
  rw [hlhs, hcomp, hrhs, chartMetric_symm g hz _ y, add_comm]

/-- Horizontal constancy of a parallel `1`-form `b(y)` in chart coordinates. -/
theorem fderiv_inChartCovector_eq_christoffelMap
    {cov : CovariantDerivative I E (TangentSpace I)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (b y)))
    (hpar : ∀ x : M, cov.hom (CovariantDerivative.trivial ℝ) b x = 0)
    {ι : Type*} [Fintype ι] (bBas : Module.Basis ι ℝ E)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) (y u : E) :
    fderiv ℝ (fun z' ↦ b ((extChartAt I x₀).symm z')
        ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z') y)) z u =
      fderiv ℝ (fun y' ↦ b ((extChartAt I x₀).symm z)
        ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y')) y
        (christoffelMap bBas
          (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
          ((extChartAt I x₀).symm z) y u) := by
  let e := trivializationAt E (TangentSpace I) x₀; let x := (extChartAt I x₀).symm z
  have hx : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hxz : extChartAt I x₀ x = z := (extChartAt I x₀).right_inv hz
  have hbase : x ∈ e.baseSet := by simpa [e] using hx
  have hrhs : fderiv ℝ (fun y' ↦ b x (e.symm x y')) y
      (christoffelMap bBas (cov.isCovariantDerivativeOn (s := e.baseSet)) x y u) =
      b x (e.symm x (christoffelMap bBas
        (cov.isCovariantDerivativeOn (s := e.baseSet)) x y u)) := by
    rw [show (fun y' ↦ b x (e.symm x y')) = ⇑((b x).comp (e.symmL ℝ x)) by
      ext y'; simp [e.symmL_apply hbase], ContinuousLinearMap.fderiv]; simp [e.symmL_apply hbase]
  let f₀ : E → ℝ := fun z' ↦ b ((extChartAt I x₀).symm z') (e.symm ((extChartAt I x₀).symm z') y)
  have hf₀_md : MDiffAt f₀ (extChartAt I x₀ x) := by
    rw [hxz]; exact (((contDiffOn_inChartCovector_left hb x₀ y).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)).mdifferentiableAt
  have hloc : (fun p : M ↦ b p (e.symm p y)) =ᶠ[𝓝 x] f₀ ∘ extChartAt I x₀ :=
    Filter.eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hx) fun p hp ↦ by
      dsimp only [Function.comp_apply, f₀]; rw [(extChartAt I x₀).left_inv hp]
  have hcomp : mvfderiv I (fun p ↦ b p (e.symm p y)) x (e.symm x u) = fderiv ℝ f₀ z u := by
    have hφ : mfderiv% (extChartAt I x₀) x (e.symm x u) = u := by
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hx),
        ← e.symmL_apply (R := ℝ) hbase]; exact e.continuousLinearMapAt_symmL hbase u
    rw [hloc.mvfderiv_eq, mvfderiv_comp_apply x hf₀_md
      (mdifferentiableAt_extChartAt (I := I) (x := x₀) (y := x) (by simpa using hx)),
      hφ, mvfderiv_eq_fderiv, hxz]; rfl
  have hhom := CovariantDerivative.hom_apply cov (CovariantDerivative.trivial ℝ)
    ((hb.mdifferentiable (by simp)) x)
    (((TauCeti.Manifold.contMDiffOn_symm_baseSet (n := 1) y).mdifferentiableOn
      one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hbase)) (e.symm x u)
  rw [hpar x, zero_apply, zero_apply, CovariantDerivative.trivial_apply, eq_sub_iff_add_eq,
    zero_add, covariantDerivative_symm_apply_symm bBas
      (cov.isCovariantDerivativeOn (s := e.baseSet)) hbase y u] at hhom
  rw [hrhs, ← hcomp, hhom]

section ParallelFinsler

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (TangentSpace I)} (hcov : g.IsLeviCivitaConnection cov)
  {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
    (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (b y)))
  (hpar : ∀ x : M, cov.hom (CovariantDerivative.trivial ℝ) b x = 0)
include hcov hb hpar

/-- Horizontal constancy of `halfSq (inChartFinsler I F x₀)` when `b` is parallel and `F` factors
through `H(g(y, y), b(y))` on an open neighborhood `U ⊆ TM`. -/
theorem fderiv_halfSq_inChartFinsler_eq_christoffelMap_of_isParallel
    {F : TangentBundle I M → ℝ} {U : Set (TangentBundle I M)} (hU : IsOpen U)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {H : ℝ × ℝ → ℝ} (hH : DifferentiableOn ℝ H Ω)
    (hF : ∀ p ∈ U, (g p.proj p.snd p.snd, b p.proj p.snd) ∈ Ω ∧
      F p = H (g p.proj p.snd p.snd, b p.proj p.snd))
    {ι : Type*} [Fintype ι] (bBas : Module.Basis ι ℝ E)
    (x₀ : M) {z y : E} (hz : z ∈ (extChartAt I x₀).target)
    (hmem : (⟨(extChartAt I x₀).symm z,
      (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ :
        TangentBundle I M) ∈ U) (u : E) :
    fderiv ℝ (fun z' ↦ halfSq (inChartFinsler I F x₀ z') y) z u =
      fderiv ℝ (halfSq (inChartFinsler I F x₀ z)) y
        (christoffelMap bBas
          (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
          ((extChartAt I x₀).symm z) y u) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let Φ : E × E → TangentBundle I M := fun p ↦ TotalSpace.mk' E (E := TangentSpace I)
    ((extChartAt I x₀).symm p.1) (e.symm ((extChartAt I x₀).symm p.1) p.2)
  let qf : E → E → ℝ := fun z' y' ↦ g.chartMetric x₀ z' y' y'
  let βf : E → E → ℝ := fun z' y' ↦
    b ((extChartAt I x₀).symm z') (e.symm ((extChartAt I x₀).symm z') y')
  let L₀ : ℝ × ℝ → ℝ := fun p ↦ (2⁻¹ : ℝ) * H p ^ 2
  have hΩc : IsOpen (((extChartAt I x₀).target ×ˢ Set.univ) ∩ Φ ⁻¹' U) :=
    (contMDiffOn_inChartTotalSpace x₀).continuousOn.isOpen_inter_preimage
      ((isOpen_extChartAt_target x₀).prod isOpen_univ) hU
  have hL₀ : DifferentiableAt ℝ L₀ (qf z y, βf z y) := by
    have hsub := (hF (Φ (z, y)) hmem).1
    dsimp only [Φ] at hsub; rw [← g.chartMetric_apply hz y y] at hsub
    exact ((hH.differentiableAt (hΩ.mem_nhds hsub)).pow 2).const_mul (2⁻¹ : ℝ)
  have heq_on : ∀ p ∈ ((extChartAt I x₀).target ×ˢ Set.univ) ∩ Φ ⁻¹' U,
      halfSq (inChartFinsler I F x₀ p.1) p.2 = L₀ (qf p.1 p.2, βf p.1 p.2) := fun p hp ↦ by
    rw [halfSq_apply, inChartFinsler_apply, (hF (Φ p) hp.2).2,
      (g.chartMetric_apply hp.1.1 p.2 p.2).symm]
  have hqz : DifferentiableAt ℝ (fun z' ↦ qf z' y) z :=
    ((((g.contDiffOn_chartMetric x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const y)).clm_apply (differentiableAt_const y)
  have hqy : DifferentiableAt ℝ (fun y' ↦ qf z y') y :=
    (hasFDerivAt_bilin_diag_self (g.chartMetric x₀ z) y).differentiableAt
  have hβz : DifferentiableAt ℝ (fun z' ↦ βf z' y) z :=
    ((contDiffOn_inChartCovector_left hb x₀ y).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)
  have hβy : DifferentiableAt ℝ (fun y' ↦ βf z y') y := by
    have hbase : (extChartAt I x₀).symm z ∈ e.baseSet := by
      simpa [e] using (extChartAt I x₀).map_target hz
    rw [show (fun y' ↦ βf z y') = ⇑((b ((extChartAt I x₀).symm z)).comp
        (e.symmL ℝ ((extChartAt I x₀).symm z))) by
      ext y'; simp only [ContinuousLinearMap.comp_apply, e.symmL_apply hbase, βf]]
    exact ContinuousLinearMap.differentiableAt _
  have hz_loc : (fun z' ↦ halfSq (inChartFinsler I F x₀ z') y) =ᶠ[𝓝 z]
      fun z' ↦ L₀ (qf z' y, βf z' y) := Filter.eventually_of_mem
    ((hΩc.preimage (continuous_id.prodMk continuous_const)).mem_nhds ⟨⟨hz, trivial⟩, hmem⟩)
    fun z' hz' ↦ heq_on (z', y) hz'
  have hy_loc : halfSq (inChartFinsler I F x₀ z) =ᶠ[𝓝 y] fun y' ↦ L₀ (qf z y', βf z y') :=
    Filter.eventually_of_mem
      ((hΩc.preimage (continuous_const.prodMk continuous_id)).mem_nhds ⟨⟨hz, trivial⟩, hmem⟩)
      fun y' hy' ↦ heq_on (z, y') hy'
  have hdz := (hL₀.hasFDerivAt.comp z (hqz.hasFDerivAt.prodMk hβz.hasFDerivAt)).fderiv
  have hdy := (hL₀.hasFDerivAt.comp y (hqy.hasFDerivAt.prodMk hβy.hasFDerivAt)).fderiv
  dsimp only [Function.comp_def] at hdz hdy
  rw [hz_loc.fderiv_eq, hy_loc.fderiv_eq, DFunLike.congr_fun hdz u, DFunLike.congr_fun hdy _]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  rw [fderiv_chartMetric_diag_eq_christoffelMap hcov bBas x₀ hz y u,
    fderiv_inChartCovector_eq_christoffelMap hb hpar bBas x₀ hz y u]

/-- Chartwise identification of `modelNonlinearConn` with `christoffelMap` for any
`IsManifoldFinslerMetric` factoring through `H(g(y, y), b(y))` when `b` is parallel. -/
theorem modelNonlinearConn_inChartFinsler_eq_christoffelMap_of_isParallel
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ} (hA : IsManifoldFinslerMetric I A F)
    {U : Set (TangentBundle I M)} (hU : IsOpen U) (hUA : U ⊆ A)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {H : ℝ × ℝ → ℝ} (hH : DifferentiableOn ℝ H Ω)
    (hF : ∀ p ∈ U, (g p.proj p.snd p.snd, b p.proj p.snd) ∈ Ω ∧
      F p = H (g p.proj p.snd p.snd, b p.proj p.snd))
    {ι : Type*} [Fintype ι] (bBas : Module.Basis ι ℝ E)
    (x₀ : M) {z y : E} (hz : z ∈ (extChartAt I x₀).target)
    (hmem : (⟨(extChartAt I x₀).symm z,
      (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ :
        TangentBundle I M) ∈ U) (u : E) :
    modelNonlinearConn (inChartFinsler I F x₀) z y u =
      christoffelMap bBas
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
        ((extChartAt I x₀).symm z) y u := by
  let e := trivializationAt E (TangentSpace I) x₀
  let Φ : E × E → TangentBundle I M := fun p ↦ TotalSpace.mk' E (E := TangentSpace I)
    ((extChartAt I x₀).symm p.1) (e.symm ((extChartAt I x₀).symm p.1) p.2)
  let Ωc : Set (E × E) := ((extChartAt I x₀).target ×ˢ Set.univ) ∩ Φ ⁻¹' U
  have hΦ_smooth := contMDiffOn_inChartTotalSpace (I := I) x₀
  have hE : ContDiffOn ℝ ∞ (fun p : E × E ↦ halfSq (inChartFinsler I F x₀ p.1) p.2) Ωc := by
    have hhalf : ContMDiffOn I.tangent 𝓘(ℝ) ∞ (manifoldHalfSq F) U := by
      rw [manifoldHalfSq_def]; exact contMDiffOn_const.mul ((hA.contMDiffOn.mono hUA).pow 2)
    refine (contMDiffOn_iff_contDiffOn.mp (hhalf.comp
      (hΦ_smooth.mono fun p (hp : p ∈ Ωc) ↦ hp.1) fun p (hp : p ∈ Ωc) ↦ hp.2)).congr
      fun p _ ↦ by
        rw [Function.comp_apply, halfSq_apply, manifoldHalfSq_apply, inChartFinsler_apply, one_div]
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2 hcov.torsion
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  exact modelNonlinearConn_eq_of_symmetric_horiz_const
    (hΦ_smooth.continuousOn.isOpen_inter_preimage ((isOpen_extChartAt_target x₀).prod isOpen_univ)
      hU) hE (fun _ hp ↦ nondegenerate_inChartFinsler hA x₀ hp.1.1 (hUA hp.2))
    ⟨⟨hz, trivial⟩, hmem⟩
    (fun v w ↦ christoffelMap_comm ht bBas x₀ ((extChartAt I x₀).map_target hz) v w)
    (fun _ hy' w ↦ fderiv_halfSq_inChartFinsler_eq_christoffelMap_of_isParallel hcov hb hpar hU hΩ
      hH hF bBas x₀ hz hy'.2 w) u

/-- Chartwise identification of `modelNonlinearConn` with `christoffelMap` for a manifold
`(α, β)`-metric when `b` is parallel. -/
theorem modelNonlinearConn_manifoldAlphaBeta_of_isParallel
    {A : Set (TangentBundle I M)} {φ : ℝ → ℝ}
    (hA : IsManifoldFinslerMetric I A (manifoldAlphaBeta g b φ))
    {V : Set ℝ} (hV : IsOpen V) (hφ : DifferentiableOn ℝ φ V)
    {ι : Type*} [Fintype ι] (bBas : Module.Basis ι ℝ E)
    (x₀ : M) {z y : E} (hz : z ∈ (extChartAt I x₀).target)
    (hpA : (⟨(extChartAt I x₀).symm z,
      (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ :
        TangentBundle I M) ∈ A)
    (hg₀ : g ((extChartAt I x₀).symm z)
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y)
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y) ≠ 0)
    (hV₀ : manifoldBeta b ⟨(extChartAt I x₀).symm z,
      (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ /
      manifoldAlpha g ⟨(extChartAt I x₀).symm z,
        (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ ∈ V) (u : E) :
    modelNonlinearConn (inChartFinsler I (manifoldAlphaBeta g b φ) x₀) z y u =
      christoffelMap bBas
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
        ((extChartAt I x₀).symm z) y u := by
  have hsqrt : Continuous (fun t : ℝ ↦ Real.sqrt |t|) := Real.continuous_sqrt.comp continuous_abs
  have hq_cont := (contMDiff_tangentPair_metric g).continuous
  exact modelNonlinearConn_inChartFinsler_eq_christoffelMap_of_isParallel hcov hb hpar hA
    (hA.isConicSubbundle.isOpen.inter (((contMDiff_manifoldBeta hb).continuous.continuousOn.div
      (hsqrt.comp hq_cont).continuousOn fun p hp ↦ (manifoldAlpha_pos hp).ne').isOpen_inter_preimage
      (isOpen_ne.preimage hq_cont) hV))
    Set.inter_subset_left
    ((continuous_snd.continuousOn.div (hsqrt.comp continuous_fst).continuousOn
      fun _ hp ↦ (Real.sqrt_pos.mpr (abs_pos.mpr hp)).ne').isOpen_inter_preimage
      (isOpen_ne.preimage continuous_fst) hV)
    (fun p hp ↦
      have hq : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.sqrt |p.1|) p :=
        (differentiableAt_sqrt_abs hp.1).comp p (differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 / Real.sqrt |p.1|) p := by
        simpa only [div_eq_mul_inv] using
          (differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).fun_mul
            (hq.fun_inv (Real.sqrt_pos.mpr (abs_pos.mpr hp.1)).ne')
      (hq.mul ((hφ.differentiableAt (hV.mem_nhds hp.2)).comp p hd)).differentiableWithinAt)
    (fun _ hp ↦ ⟨⟨hp.2.1, hp.2.2⟩, rfl⟩) bBas x₀ hz ⟨hpA, hg₀, hV₀⟩ u

/-- Chartwise identification of `modelNonlinearConn` with `christoffelMap` for an `m`-Kropina
metric when `b` is parallel. -/
theorem modelNonlinearConn_mKropinaMetric_of_isParallel
    {A : Set (TangentBundle I M)} {m : ℝ} (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    {ι : Type*} [Fintype ι] (bBas : Module.Basis ι ℝ E)
    (x₀ : M) {z y : E} (hz : z ∈ (extChartAt I x₀).target)
    (hpA : (⟨(extChartAt I x₀).symm z,
      (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y⟩ :
        TangentBundle I M) ∈ A)
    (hg₀ : g ((extChartAt I x₀).symm z)
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y)
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y) ≠ 0)
    (hb₀ : 0 < b ((extChartAt I x₀).symm z)
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) y)) (u : E) :
    modelNonlinearConn (inChartFinsler I (mKropinaMetric g b m) x₀) z y u =
      christoffelMap bBas
        (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x₀).baseSet))
        ((extChartAt I x₀).symm z) y u :=
  modelNonlinearConn_inChartFinsler_eq_christoffelMap_of_isParallel hcov hb hpar hA
    (hA.isConicSubbundle.isOpen.inter ((isOpen_ne.preimage
      (contMDiff_tangentPair_metric g).continuous).inter
      (isOpen_Ioi.preimage (contMDiff_manifoldBeta hb).continuous)))
    Set.inter_subset_left
    ((isOpen_ne.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd))
    (fun p hp ↦
      have h1 := ((differentiableAt_sqrt_abs hp.1).comp p
        (differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).rpow_const
        (Or.inl (Real.sqrt_pos.mpr (abs_pos.mpr hp.1)).ne')
      have h2 := (differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).rpow_const
        (Or.inl hp.2.ne')
      (h1.mul h2).differentiableWithinAt)
    (fun _ hp ↦ ⟨⟨hp.2.1, hp.2.2⟩, rfl⟩) bBas x₀ hz ⟨hpA, hg₀, hb₀⟩ u

end ParallelFinsler
end ParallelHorizConst

/-! ### 3. Explicit $m$-Kropina Hessian, Nondegeneracy, and Existence -/

section MKropinaHessian

private lemma mKropina_alg_y (q β₀ c m g_yu b_u : ℝ) (hq : q ≠ 0) (hβ : β₀ ≠ 0) :
    ((1 + m) * c / q) * g_yu + (2 * m * (1 + m) * c / q ^ 2) * g_yu * q -
        (2 * m * (1 + m) * c / (q * β₀)) * (g_yu * β₀ + b_u * q) +
        (m * (2 * m + 1) * c / β₀ ^ 2) * b_u * β₀ =
      c / (q * β₀) * ((1 + m) * β₀ * g_yu - m * q * b_u) := by field_simp; ring

private lemma mKropina_alg_sharp (q β₀ c m g_yu b_u ν : ℝ) (hq : q ≠ 0) (hβ : β₀ ≠ 0) :
    (q * β₀ ^ 2) * (((1 + m) * c / q) * b_u + (2 * m * (1 + m) * c / q ^ 2) * g_yu * β₀ -
        (2 * m * (1 + m) * c / (q * β₀)) * (g_yu * ν + b_u * β₀) +
        (m * (2 * m + 1) * c / β₀ ^ 2) * b_u * ν) =
      c * ((1 - m) * β₀ ^ 2 + m * q * ν) * b_u +
        2 * m * c * (β₀ ^ 2 - q * ν) / q * ((1 + m) * β₀ * g_yu - m * q * b_u) := by
  field_simp; ring

private lemma mKropina_alg_null (q β₀ c m g_yv b_v ν : ℝ) (hq : q ≠ 0) (hβ : β₀ ≠ 0) :
    ((1 + m) * c / q) * (q * b_v - 2 * β₀ * g_yv) +
        (2 * m * (1 + m) * c / q ^ 2) * (-q * β₀) * g_yv -
        (2 * m * (1 + m) * c / (q * β₀)) * ((-q * β₀) * b_v + (q * ν - 2 * β₀ ^ 2) * g_yv) +
        (m * (2 * m + 1) * c / β₀ ^ 2) * (q * ν - 2 * β₀ ^ 2) * b_v =
      c / (q * β₀ ^ 2) * ((1 - m) * β₀ ^ 2 + m * q * ν) *
        (-2 * (1 + m) * β₀ * g_yv + (2 * m + 1) * q * b_v) := by field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem halfSq_mKropina_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (m : ℝ) (x : M) {w : E} (hb : 0 < b x w) :
    halfSq (fun v : E ↦ mKropinaMetric g b m (TotalSpace.mk' E x v)) w =
      (1 / 2 : ℝ) * (|g x w w| ^ (1 + m) * b x w ^ (-2 * m)) := by
  rw [halfSq_apply, one_div]; simp only [mKropinaMetric_apply, manifoldAlpha_apply,
    manifoldBeta_apply, mul_pow]
  rw [show (Real.sqrt |g x w w| ^ (1 + m)) ^ 2 = |g x w w| ^ (1 + m) by
    rw [← Real.rpow_two, ← Real.rpow_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring,
    show (b x w ^ (-m)) ^ 2 = b x w ^ (-2 * m) by
      rw [← Real.rpow_two, ← Real.rpow_mul hb.le]; congr 1; ring]

private theorem hasFDerivAt_c_mKropina
    (gx : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u v : E, gx u v = gx v u) (bx : E →L[ℝ] ℝ)
    (m : ℝ) {y : E} (hg : gx y y ≠ 0) (hb : 0 < bx y) :
    HasFDerivAt (fun w : E ↦ |gx w w| ^ (1 + m) * bx w ^ (-2 * m))
      (((2 * (1 + m) * ((|gx y y| ^ (1 + m) * bx y ^ (-2 * m)) / gx y y)) • gx y) -
        ((2 * m * ((|gx y y| ^ (1 + m) * bx y ^ (-2 * m)) / bx y)) • bx)) y := by
  have hq : HasFDerivAt (fun w : E ↦ gx w w) ((2 : ℝ) • gx y) y :=
    (hasFDerivAt_bilin_diag_self gx y).congr_fderiv (by
      ext u; simp only [add_apply, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul]
      rw [hsym u y, two_mul])
  have h1 := (hasDerivAt_abs_rpow hg (1 + m)).comp_hasFDerivAt (f := fun w : E ↦ gx w w) y hq
  have h2 : HasFDerivAt (fun w : E ↦ bx w ^ (-2 * m)) ((-2 * m * bx y ^ (-2 * m) / bx y) • bx) y :=
    ((Real.hasDerivAt_rpow_const (x := bx y) (p := -2 * m)
      (Or.inl hb.ne')).comp_hasFDerivAt (f := fun w : E ↦ bx w) y bx.hasFDerivAt).congr_fderiv (by
        ext u; simp only [smul_apply, smul_eq_mul]; rw [Real.rpow_sub hb, Real.rpow_one]; ring)
  exact (h1.mul h2).congr_fderiv (by
    ext u; simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, sub_apply]; ring)

/-- Explicit first fiber derivative `fiberHalfSqDeriv` of `mKropinaMetric` on
`{g(y, y) ≠ 0, b(y) > 0}`. -/
theorem fiberHalfSqDeriv_mKropinaMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (m : ℝ) {x : M} {y : TangentSpace I x}
    (hg : g x y y ≠ 0) (hb : 0 < b x y) (u : TangentSpace I x) :
    let q := g x y y; let β₀ := b x y; let c := |q| ^ (1 + m) * β₀ ^ (-2 * m)
    fiberHalfSqDeriv I (mKropinaMetric g b m) x y u =
      (1 + m) * (c / q) * g x y u - m * (c / β₀) * b x u := by
  intro q β₀ c; let yE : E := y; let uE : E := u; let gx : E →L[ℝ] E →L[ℝ] ℝ := g x
  let bx : E →L[ℝ] ℝ := b x
  have hloc : halfSq (fun v : E ↦ mKropinaMetric g b m (TotalSpace.mk' E x v)) =ᶠ[𝓝 yE]
      fun w ↦ (1 / 2 : ℝ) * (|gx w w| ^ (1 + m) * bx w ^ (-2 * m)) :=
    Filter.eventually_of_mem ((isOpen_Ioi.preimage bx.continuous).mem_nhds hb) fun w hw ↦
      halfSq_mKropina_eq g b m x hw
  have hder := ((hasFDerivAt_c_mKropina gx (metric_symm g x) bx m (y := yE) hg hb).const_mul
    (1 / 2 : ℝ)).fderiv
  rw [fiberHalfSqDeriv_apply]
  change fderiv ℝ (halfSq (fun v : E ↦ mKropinaMetric g b m (TotalSpace.mk' E x v))) yE uE =
    (1 + m) * ((|gx yE yE| ^ (1 + m) * bx yE ^ (-2 * m)) / gx yE yE) * gx yE uE -
      m * ((|gx yE yE| ^ (1 + m) * bx yE ^ (-2 * m)) / bx yE) * bx uE
  rw [hloc.fderiv_eq, hder]; simp only [smul_apply, sub_apply, smul_eq_mul]; ring

/-- Explicit fiber fundamental tensor formula for `mKropinaMetric` on `{g(y,y) ≠ 0, b(y) > 0}`. -/
theorem fiberFundamentalTensor_mKropinaMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (m : ℝ) {x : M} {y : TangentSpace I x}
    (hg : g x y y ≠ 0) (hb : 0 < b x y) (u v : TangentSpace I x) :
    let q := g x y y; let β₀ := b x y; let c := |q| ^ (1 + m) * β₀ ^ (-2 * m)
    fiberFundamentalTensor I (mKropinaMetric g b m) x y u v =
      ((1 + m) * c / q) * g x u v + (2 * m * (1 + m) * c / q ^ 2) * g x y u * g x y v -
        (2 * m * (1 + m) * c / (q * β₀)) * (g x y u * b x v + b x u * g x y v) +
        (m * (2 * m + 1) * c / β₀ ^ 2) * b x u * b x v := by
  intro q β₀ c; let yE : E := y; let uE : E := u; let vE : E := v
  let gx : E →L[ℝ] E →L[ℝ] ℝ := g x; let bx : E →L[ℝ] ℝ := b x
  let cf : E → ℝ := fun w ↦ |gx w w| ^ (1 + m) * bx w ^ (-2 * m)
  let A : E → ℝ := fun w ↦ (1 + m) * (cf w * (gx w w)⁻¹)
  let B₁ : E → ℝ := fun w ↦ m * (cf w * (bx w)⁻¹)
  have hloc : fderiv ℝ (halfSq (fun v : E ↦ mKropinaMetric g b m (TotalSpace.mk' E x v))) =ᶠ[𝓝 yE]
      fun w ↦ A w • gx w - B₁ w • bx := by
    filter_upwards [((isOpen_ne.preimage (gx.isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id))).inter
      (isOpen_Ioi.preimage bx.continuous)).mem_nhds ⟨hg, hb⟩] with w hw
    ext z
    have hfd : fderiv ℝ (halfSq (fun v : E ↦ mKropinaMetric g b m (TotalSpace.mk' E x v))) w z =
        (1 + m) * (cf w / gx w w) * gx w z - m * (cf w / bx w) * bx z :=
      (fiberHalfSqDeriv_apply I _ x w z).symm.trans
        (fiberHalfSqDeriv_mKropinaMetric g b m (y := (w : TangentSpace I x)) hw.1 hw.2 _)
    rw [hfd]; simp only [sub_apply, smul_apply, smul_eq_mul, A, B₁, div_eq_mul_inv]
  have hq_fd : HasFDerivAt (fun w : E ↦ gx w w) ((2 : ℝ) • gx yE) yE :=
    (hasFDerivAt_bilin_diag_self gx yE).congr_fderiv (by
      ext z; simp only [add_apply, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul]
      rw [show gx z yE = gx yE z from metric_symm g x z yE, two_mul])
  have hc_fd := hasFDerivAt_c_mKropina gx (metric_symm g x) bx m (y := yE) hg hb
  have hH := ((hc_fd.mul ((hasDerivAt_inv (x := gx yE yE) hg).comp_hasFDerivAt
      (f := fun w : E ↦ gx w w) yE hq_fd)).const_mul (1 + m)).smul gx.hasFDerivAt |>.sub
    (((hc_fd.mul ((hasDerivAt_inv (x := bx yE) hb.ne').comp_hasFDerivAt
      (f := fun w : E ↦ bx w) yE bx.hasFDerivAt)).const_mul m).smul (hasFDerivAt_const bx yE))
  let qE := gx yE yE; let βE := bx yE; let cE := |qE| ^ (1 + m) * βE ^ (-2 * m)
  have hq0 : qE ≠ 0 := hg; have hβ0 : βE ≠ 0 := hb.ne'
  rw [fiberFundamentalTensor_apply]
  change fundamentalTensor (fun v : E ↦ mKropinaMetric g b m (TotalSpace.mk' E x v)) yE uE vE =
    ((1 + m) * cE / qE) * gx uE vE + (2 * m * (1 + m) * cE / qE ^ 2) * gx yE uE * gx yE vE -
      (2 * m * (1 + m) * cE / (qE * βE)) * (gx yE uE * bx vE + bx uE * gx yE vE) +
      (m * (2 * m + 1) * cE / βE ^ 2) * bx uE * bx vE
  rw [FinslerGeometry.fundamentalTensor_apply, hloc.fderiv_eq,
    show fderiv ℝ (fun w ↦ A w • gx w - B₁ w • bx) yE = _ from hH.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    zero_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul, mul_zero]
  simp only [show gx yE yE = qE from rfl, show bx yE = βE from rfl,
    show |qE| ^ (1 + m) * βE ^ (-2 * m) = cE from rfl]
  field_simp; ring

/-- For `m ≠ -1` and `[Nontrivial E]`, `IsManifoldFinslerMetric` for `mKropinaMetric` forces
`g(y, y) ≠ 0` everywhere on `A`. -/
theorem IsManifoldFinslerMetric.mKropinaMetric_g_ne_zero [Nontrivial E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ} {A : Set (TangentBundle I M)}
    (hF : IsManifoldFinslerMetric I A (mKropinaMetric g b m)) (hm : m ≠ -1)
    {p : TangentBundle I M} (hp : p ∈ A) : g p.proj p.snd p.snd ≠ 0 := by
  intro hg0; have hpos := hF.pos hp; have hm0 : 1 + m ≠ 0 := fun h ↦ hm (by linarith)
  simp only [mKropinaMetric_apply, manifoldAlpha_apply, hg0, abs_zero, Real.sqrt_zero,
    Real.zero_rpow hm0, zero_mul, lt_self_iff_false] at hpos

/-- Any `IsManifoldFinslerMetric` for `mKropinaMetric` with `0 < b` on `A` forces `b` to be
nowhere zero. -/
theorem IsManifoldFinslerMetric.mKropinaMetric_b_ne_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ} {A : Set (TangentBundle I M)}
    (hF : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hpos : ∀ p ∈ A, 0 < b p.proj p.snd) (x : M) : b x ≠ 0 := by
  obtain ⟨v, hv⟩ := hF.isConicSubbundle.exists_mem_fiber x
  intro hx0; have hvpos : 0 < b x v := hpos ⟨x, v⟩ hv
  rw [hx0, zero_apply, lt_self_iff_false] at hvpos; exact hvpos

variable [FiniteDimensional ℝ E]

/-- Sufficient condition (`m ≠ -1` and `mKropinaDetFactor ≠ 0`) for nondegeneracy of the
`m`-Kropina fundamental tensor (valid in every dimension). -/
theorem fiberFundamentalTensor_nondegenerate_mKropinaMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (m : ℝ) {x : M} {y : TangentSpace I x}
    (hg : g x y y ≠ 0) (hb : 0 < b x y) (hm : m ≠ -1)
    (hdet : mKropinaDetFactor g b m x y ≠ 0) :
    (fiberFundamentalTensor I (mKropinaMetric g b m) x y).toBilinForm.Nondegenerate := by
  have hsymm : (fiberFundamentalTensor I (mKropinaMetric g b m) x y).toBilinForm.IsSymm :=
    ⟨fun u v ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        fiberFundamentalTensor_mKropinaMetric g b m hg hb,
        fiberFundamentalTensor_mKropinaMetric g b m hg hb, metric_symm g x u v]; ring⟩
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hsymm.isRefl).2 fun u hu ↦ ?_
  let q := g x y y; let β₀ := b x y; let c := |q| ^ (1 + m) * β₀ ^ (-2 * m)
  have hc_pos : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hg) _) (Real.rpow_pos_of_pos hb _)
  have hm1 : 1 + m ≠ 0 := fun h ↦ hm (by linarith)
  have huy := hu y; have hub := hu (g.sharp x (b x))
  simp only [ContinuousLinearMap.toBilinForm_apply,
    fiberFundamentalTensor_mKropinaMetric g b m hg hb] at huy hub
  have h1 : (1 + m) * β₀ * g x y u - m * q * b x u = 0 := by
    rw [metric_symm g x u y, mKropina_alg_y q β₀ c m (g x y u) (b x u) hg hb.ne'] at huy
    exact (mul_eq_zero.mp huy).resolve_left (div_ne_zero hc_pos.ne' (mul_ne_zero hg hb.ne'))
  have h2 : c * mKropinaDetFactor g b m x y * b x u = 0 := by
    rw [metric_symm g x u (g.sharp x (b x)), metric_sharp_apply g x (b x) u,
      metric_symm g x y (g.sharp x (b x)), metric_sharp_apply g x (b x) y,
      ← covectorNormSqManifold_eq_eval g b x] at hub
    have hmul := congrArg ((q * β₀ ^ 2) * ·) hub
    rw [mul_zero, mKropina_alg_sharp q β₀ c m (g x y u) (b x u) _ hg hb.ne', h1, mul_zero,
      add_zero] at hmul
    simpa only [mKropinaDetFactor_apply] using hmul
  have hbu : b x u = 0 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hc_pos.ne' hdet)
  have hgyu : g x y u = 0 := by
    rw [hbu, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hm1 hb.ne')
  exact (g.nondegenerate x).1 u fun v ↦ by
    have huv := hu v
    simp only [ContinuousLinearMap.toBilinForm_apply,
      fiberFundamentalTensor_mKropinaMetric g b m hg hb, hbu, hgyu, mul_zero, zero_mul, add_zero,
      sub_zero] at huv
    exact (mul_eq_zero.mp huv).resolve_left (div_ne_zero (mul_ne_zero hm1 hc_pos.ne') hg)

/-- Sharp nondegeneracy equivalence for the `m`-Kropina fundamental tensor when
`2 ≤ finrank ℝ E`. -/
theorem fiberFundamentalTensor_nondegenerate_mKropinaMetric_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (m : ℝ)
    (hdim : 2 ≤ Module.finrank ℝ E) {x : M} {y : TangentSpace I x}
    (hg : g x y y ≠ 0) (hb : 0 < b x y) :
    (fiberFundamentalTensor I (mKropinaMetric g b m) x y).toBilinForm.Nondegenerate ↔
      m ≠ -1 ∧ mKropinaDetFactor g b m x y ≠ 0 := by
  refine ⟨fun hnd ↦ ⟨?_, ?_⟩, fun ⟨hm, hdet⟩ ↦
    fiberFundamentalTensor_nondegenerate_mKropinaMetric g b m hg hb hm hdet⟩
  · intro hm
    have hrk := LinearMap.finrank_range_add_finrank_ker (b x).toLinearMap
    have hrg : Module.finrank ℝ (LinearMap.range (b x).toLinearMap) ≤ 1 := by
      simpa only [Module.finrank_self] using
        Submodule.finrank_le (LinearMap.range (b x).toLinearMap)
    have : Nontrivial (LinearMap.ker (b x).toLinearMap) := (Module.finrank_pos_iff (R := ℝ)).mp (by
      change Module.finrank ℝ (LinearMap.range (b x).toLinearMap) +
        Module.finrank ℝ (LinearMap.ker (b x).toLinearMap) = Module.finrank ℝ E at hrk; omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : LinearMap.ker (b x).toLinearMap)
    exact hu (Subtype.ext (hnd.1 u.val fun v ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, fiberFundamentalTensor_mKropinaMetric g b m hg hb]
      simp [hm, show b x u.val = 0 from u.property]))
  · intro hdet; let q := g x y y; let β₀ := b x y
    let u₀ : TangentSpace I x := q • g.sharp x (b x) - (2 * β₀) • y
    refine (fun h0 : u₀ = 0 ↦ by
      have hgy : g x y u₀ = 0 := by rw [h0, map_zero]
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        metric_symm g x y (g.sharp x (b x)), metric_sharp_apply] at hgy
      exact mul_ne_zero hg hb.ne' (by change q * β₀ - 2 * β₀ * q = 0 at hgy; linarith))
      (hnd.1 u₀ fun v ↦ ?_)
    have hgu0v : g x u₀ v = q * b x v - 2 * β₀ * g x y v := by
      simp only [u₀, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, metric_sharp_apply]
    have hgyu0 : g x y u₀ = -q * β₀ := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        metric_symm g x y (g.sharp x (b x)), metric_sharp_apply]
      change q * β₀ - 2 * β₀ * q = -q * β₀; ring
    have hbu0 : b x u₀ = q * covectorNormSqManifold g b x - 2 * β₀ ^ 2 := by
      simp only [u₀, map_sub, map_smul, smul_eq_mul, ← covectorNormSqManifold_eq_eval]; ring
    simp only [ContinuousLinearMap.toBilinForm_apply,
      fiberFundamentalTensor_mKropinaMetric g b m hg hb, hgu0v, hgyu0, hbu0]
    rw [mKropina_alg_null q β₀ _ m (g x y v) (b x v) _ hg hb.ne',
      show (1 - m) * β₀ ^ 2 + m * q * covectorNormSqManifold g b x = 0 from hdet,
      mul_zero, zero_mul]

/-- Any `IsManifoldFinslerMetric` for `mKropinaMetric` in dimension `≥ 2` at a point with
`g(y, y) ≠ 0` and `b(y) > 0` forces `m ≠ -1` and `mKropinaDetFactor ≠ 0`. -/
theorem IsManifoldFinslerMetric.mKropinaMetric_ne_neg_one
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ} {A : Set (TangentBundle I M)}
    (hF : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdim : 2 ≤ Module.finrank ℝ E) {p : TangentBundle I M} (hp : p ∈ A)
    (hg : g p.proj p.snd p.snd ≠ 0) (hb : 0 < b p.proj p.snd) :
    m ≠ -1 ∧ mKropinaDetFactor g b m p.proj p.snd ≠ 0 :=
  (fiberFundamentalTensor_nondegenerate_mKropinaMetric_iff g b m hdim hg hb).1 (hF.nondegenerate hp)

/-- At any basepoint where `b` is null (`covectorNormSqManifold g b x = 0`), a `≥ 2`-dimensional
`m`-Kropina Finsler metric with `g(y, y) ≠ 0` and `b(y) > 0` forces `m ≠ 1`. -/
theorem IsManifoldFinslerMetric.mKropinaMetric_ne_one_of_null
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ} {A : Set (TangentBundle I M)}
    (hF : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdim : 2 ≤ Module.finrank ℝ E) {p : TangentBundle I M} (hp : p ∈ A)
    (hg : g p.proj p.snd p.snd ≠ 0) (hb : 0 < b p.proj p.snd)
    (hnull : covectorNormSqManifold g b p.proj = 0) : m ≠ 1 := fun hm1 ↦ by
  have hdet := (hF.mKropinaMetric_ne_neg_one hdim hp hg hb).2
  simp only [mKropinaDetFactor_apply, hm1, sub_self, zero_mul, hnull, mul_zero, add_zero,
    ne_self_iff_false] at hdet

/-- Under `∀ x, b x ≠ 0` and `∀ x, m ≠ 1 ∨ covectorNormSqManifold g b x ≠ 0`, the maximal conic
domain `mKropinaConicDomain g b m` is a conic subbundle of `TM`. -/
theorem isConicSubbundle_mKropinaConicDomain
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (b y)))
    {m : ℝ} (hb_ne : ∀ x : M, b x ≠ 0)
    (hnull : ∀ x : M, m ≠ 1 ∨ covectorNormSqManifold g b x ≠ 0) :
    IsConicSubbundle I (mKropinaConicDomain g b m) := by
  rw [isConicSubbundle_iff]
  refine ⟨isOpen_mKropinaConicDomain g hb m,
    fun p hp c hc ↦ smul_mem_mKropinaConicDomain hp hc, fun x ↦ ?_⟩
  by_cases hν : covectorNormSqManifold g b x = 0
  · have hm1 : m ≠ 1 := (hnull x).resolve_right (not_not.mpr hν)
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x, b x v ≠ 0 := by
      by_contra h0; push Not at h0; exact hb_ne x (ContinuousLinearMap.ext h0)
    let w : TangentSpace I x := (b x v)⁻¹ • v
    have hbw : b x w = 1 := by simp [w, inv_mul_cancel₀ hv]
    let t : ℝ := 1 / (1 + |g x w w|); have ht : 0 < t := div_pos zero_lt_one (by positivity)
    let y : TangentSpace I x := g.sharp x (b x) + t • w
    have hby : b x y = t := by
      simp only [y, map_add, map_smul, smul_eq_mul, hbw, mul_one,
        ← covectorNormSqManifold_eq_eval g b x, hν, zero_add]
    have hgyy : g x y y = t * (2 + t * g x w w) := by
      have h2 : g x (g.sharp x (b x)) w = 1 := by rw [metric_sharp_apply, hbw]
      have h3 : g x w (g.sharp x (b x)) = 1 := by rw [metric_symm g x, h2]
      simp only [y, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        show g x (g.sharp x (b x)) (g.sharp x (b x)) = 0 from hν, h2, h3]; ring
    have hbound : -1 < t * g x w w := (abs_lt.mp (by
      rw [abs_mul, abs_of_pos ht]
      calc t * |g x w w| = |g x w w| / (1 + |g x w w|) := by simp [t, div_eq_mul_inv, mul_comm]
        _ < 1 := (div_lt_one (by positivity)).2 (by linarith))).1
    refine ⟨y, hgyy ▸ mul_ne_zero ht.ne' (by linarith), hby ▸ ht, ?_⟩
    simp only [mKropinaDetFactor_apply, hν, mul_zero, add_zero, hby]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hm1)) (pow_ne_zero 2 ht.ne')
  · let ν := covectorNormSqManifold g b x
    have hq : g x (ν • g.sharp x (b x)) (ν • g.sharp x (b x)) = ν ^ 3 := by
      simp only [map_smul, smul_apply, smul_eq_mul, ← covectorNormSqManifold_apply g b x]
      change ν * (ν * ν) = ν ^ 3; ring
    have hβ : b x (ν • g.sharp x (b x)) = ν ^ 2 := by
      simp only [map_smul, smul_eq_mul, ← covectorNormSqManifold_eq_eval g b x]; ring
    refine ⟨ν • g.sharp x (b x), hq ▸ pow_ne_zero 3 hν, hβ ▸ sq_pos_of_ne_zero hν, ?_⟩
    rw [mKropinaDetFactor_apply, hq, hβ, show (1 - m) * (ν ^ 2) ^ 2 + m * ν ^ 3 * ν = ν ^ 4 by ring]
    exact pow_ne_zero 4 hν

/-- **Existence of Conic `m`-Kropina Finsler Metrics**: under `m ≠ -1`, `∀ x, b x ≠ 0`, and
`∀ x, m ≠ 1 ∨ covectorNormSqManifold g b x ≠ 0`, `(mKropinaConicDomain g b m, mKropinaMetric g b m)`
is a smooth pseudo-Finsler metric on `M`. -/
theorem isManifoldFinslerMetric_mKropinaMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (b y)))
    {m : ℝ} (hm : m ≠ -1) (hb_ne : ∀ x : M, b x ≠ 0)
    (hnull : ∀ x : M, m ≠ 1 ∨ covectorNormSqManifold g b x ≠ 0) :
    IsManifoldFinslerMetric I (mKropinaConicDomain g b m) (mKropinaMetric g b m) := by
  rw [isManifoldFinslerMetric_iff]
  refine ⟨isConicSubbundle_mKropinaConicDomain g hb hb_ne hnull, fun p hp ↦ ?_,
    fun _ hp ↦ mKropinaMetric_nonneg m hp.2.1.le,
    fun _ hp _ hc ↦ mKropinaMetric_smul_pos m hp.2.1.le hc,
    fun _ hp ↦ fiberFundamentalTensor_nondegenerate_mKropinaMetric g b m hp.1 hp.2.1 hm hp.2.2⟩
  apply ContMDiffAt.contMDiffWithinAt
  have hq := (contMDiff_tangentPair_metric g) p; have hβ := (contMDiff_manifoldBeta hb) p
  have habs : ContMDiffAt I.tangent 𝓘(ℝ) ∞
      (fun q : TangentBundle I M ↦ |g q.proj q.snd q.snd|) p := by
    rcases lt_or_gt_of_ne hp.1 with hlt | hgt
    · exact hq.neg.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_Iio.preimage (contMDiff_tangentPair_metric g).continuous).mem_nhds hlt)
        fun q (hqlt : g q.proj q.snd q.snd < 0) ↦ abs_of_neg hqlt)
    · exact hq.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_Ioi.preimage (contMDiff_tangentPair_metric g).continuous).mem_nhds hgt)
        fun q (hqgt : 0 < g q.proj q.snd q.snd) ↦ abs_of_pos hqgt)
  have hα : ContMDiffAt I.tangent 𝓘(ℝ) ∞ (manifoldAlpha g) p :=
    ((Real.contDiffAt_rpow_const_of_ne (n := ∞) (abs_ne_zero.mpr hp.1)
      (p := (1 / 2 : ℝ))).contMDiffAt.comp p habs).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [Function.comp_apply, manifoldAlpha_apply, Real.sqrt_eq_rpow])
  rw [mKropinaMetric_def]
  exact ((Real.contDiffAt_rpow_const_of_ne (n := ∞) (manifoldAlpha_pos hp.1).ne'
    (p := 1 + m)).contMDiffAt.comp p hα).mul
    ((Real.contDiffAt_rpow_const_of_ne (n := ∞) hp.2.1.ne' (p := -m)).contMDiffAt.comp p hβ)

end MKropinaHessian

/-! ### 4. Euclidean and Minkowski 3-Space Witnesses -/

section Witnesses

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

private theorem contMDiff_constCovector3 (L : E₃ →L[ℝ] ℝ) :
    ContMDiff I₃ ((I₃).prod 𝓘(ℝ, E₃ →L[ℝ] ℝ)) ∞
      (fun y : E₃ ↦ TotalSpace.mk' (E₃ →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I₃ z →L[ℝ] ℝ) y L) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := E₃) (V := TangentSpace I₃) (F₂ := ℝ) (W := Trivial E₃ ℝ) (c := fun _ ↦ L)
    fun _ _ _ _ ↦ ?_
  ext u; simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]; rfl

/-- **Euclidean `m = 1` Kropina witness**: on `EuclideanSpace ℝ (Fin 3)` with the standard
metric and constant `1`-form `dx₀`, `(mKropinaConicDomain g b 1, mKropinaMetric g b 1)` is a
smooth pseudo-Finsler metric containing `(0, e₀)`. -/
theorem isManifoldFinslerMetric_euclidean3_kropina :
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I₃ E₃
    let b : (x : E₃) → TangentSpace I₃ x →L[ℝ] ℝ := fun _ ↦ EuclideanSpace.proj 0
    let e₀ : TangentSpace I₃ (0 : E₃) := EuclideanSpace.basisFun (Fin 3) ℝ 0
    IsManifoldFinslerMetric I₃ (mKropinaConicDomain g b 1) (mKropinaMetric g b 1) ∧
      (⟨0, e₀⟩ : TangentBundle I₃ E₃) ∈ mKropinaConicDomain g b 1 := by
  intro g b e₀; let b₀ : E₃ →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀E : E₃ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hb_ne : ∀ x : E₃, b x ≠ 0 := fun x hx ↦ by
    let e₀T : TangentSpace I₃ x := e₀E; have h0 : b x e₀T = 0 := by rw [hx, zero_apply]
    change b₀ e₀E = 0 at h0; simp [b₀, e₀E] at h0
  have hν : ∀ x : E₃, covectorNormSqManifold g b x = 1 := fun x ↦ by
    have hsharp : g.sharp x (b x) = e₀E := ((g.eq_sharp_iff x e₀E (b x)).2 fun w ↦
      (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I₃ E₃ x e₀E w).trans
        (by let wE : E₃ := w; change inner ℝ e₀E wE = b₀ wE
            simp [e₀E, b₀, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left])).symm
    rw [covectorNormSqManifold_eq_eval, hsharp]; change b₀ e₀E = 1; simp [b₀, e₀E]
  refine ⟨isManifoldFinslerMetric_mKropinaMetric g (contMDiff_constCovector3 _) (by norm_num)
    hb_ne (fun x ↦ Or.inr (by rw [hν x]; norm_num)), ?_⟩
  have h00 : g 0 e₀ e₀ = 1 :=
    (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I₃ E₃ 0 _ _).trans
      (by change inner ℝ e₀E e₀E = 1; simp [e₀E, EuclideanSpace.basisFun_apply])
  have hb0 : 0 < b 0 e₀ := by change (0 : ℝ) < b₀ e₀E; simp [b₀, e₀E]
  refine ⟨by norm_num [h00], hb0, ?_⟩; rw [mKropinaDetFactor_apply, h00, hν 0]; norm_num

/-- **Minkowski null `m`-Kropina witness**: on `EuclideanSpace ℝ (Fin 3)` with `minkowskiMetric3`
and `b = g(e₀ + e₂, ·)`, `(mKropinaConicDomain, mKropinaMetric)` is a smooth pseudo-Finsler metric
for `m = 2`, whereas `m = 1` is obstructed on any open domain where `g(y, y) ≠ 0` and `b(y) > 0`. -/
theorem isManifoldFinslerMetric_minkowski3_null_witness :
    let w₀ : E₃ := EuclideanSpace.basisFun (Fin 3) ℝ 0 + EuclideanSpace.basisFun (Fin 3) ℝ 2
    let b : (x : E₃) → TangentSpace I₃ x →L[ℝ] ℝ := fun _ ↦ minkowskiBilin3CLM w₀
    IsManifoldFinslerMetric I₃ (mKropinaConicDomain minkowskiMetric3 b 2)
        (mKropinaMetric minkowskiMetric3 b 2) ∧
      (∀ x : E₃, covectorNormSqManifold minkowskiMetric3 b x = 0) ∧
      (∀ A : Set (TangentBundle I₃ E₃),
        IsManifoldFinslerMetric I₃ A (mKropinaMetric minkowskiMetric3 b 1) →
          ¬ ∃ p ∈ A, minkowskiMetric3 p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd) := by
  intro w₀ b
  have hb_ne : ∀ x : E₃, b x ≠ 0 := fun x hx ↦ by
    have h0 := DFunLike.congr_fun hx (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    change minkowskiBilin3CLM w₀ (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 0 at h0
    simp [w₀, EuclideanSpace.basisFun_apply] at h0
  have hν : ∀ x : E₃, covectorNormSqManifold minkowskiMetric3 b x = 0 := fun x ↦ by
    have hsharp : minkowskiMetric3.sharp x (b x) = w₀ :=
      ((minkowskiMetric3.eq_sharp_iff x w₀ (b x)).2 fun w ↦ minkowskiMetric3_apply x w₀ w).symm
    rw [covectorNormSqManifold_eq_eval, hsharp]; change minkowskiBilin3CLM w₀ w₀ = 0
    simp [w₀, EuclideanSpace.basisFun_apply]
  refine ⟨isManifoldFinslerMetric_mKropinaMetric minkowskiMetric3 (contMDiff_constCovector3 _)
    (by norm_num) hb_ne (fun _ ↦ Or.inl (by norm_num)), hν, fun A hF ⟨p, hp, hg, hb⟩ ↦ ?_⟩
  exact hF.mKropinaMetric_ne_one_of_null (by rw [finrank_euclideanSpace_fin]; norm_num)
    hp hg hb (hν p.proj) rfl

/-- **Parallel constant `1`-form witness**: applying
`modelNonlinearConn_mKropinaMetric_of_isParallel` to the Euclidean `m = 1` Kropina metric on
`EuclideanSpace ℝ (Fin 3)` shows its canonical nonlinear connection vanishes identically on
`mKropinaConicDomain`. -/
theorem modelNonlinearConn_euclidean3_kropina_eq_zero (x₀ : E₃) {z y : E₃}
    (hy : (⟨(extChartAt I₃ x₀).symm z,
      (trivializationAt E₃ (TangentSpace I₃) x₀).symm ((extChartAt I₃ x₀).symm z) y⟩ :
        TangentBundle I₃ E₃) ∈ mKropinaConicDomain
        (ContMDiffNondegenerateMetric.ofRiemannianBundle I₃ E₃) (fun _ ↦ EuclideanSpace.proj 0) 1)
    (u : E₃) :
    modelNonlinearConn (inChartFinsler I₃ (mKropinaMetric
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I₃ E₃) (fun _ ↦ EuclideanSpace.proj 0) 1)
        x₀) z y u = 0 := by
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I₃ E₃
  let b : (x : E₃) → TangentSpace I₃ x →L[ℝ] ℝ := fun _ ↦ EuclideanSpace.proj 0
  have hb := contMDiff_constCovector3 (EuclideanSpace.proj 0)
  have hpar : ∀ x : E₃, (CovariantDerivative.leviCivitaConnection I₃ E₃).hom
      (CovariantDerivative.trivial ℝ) b x = 0 := fun x ↦ by
    ext a v; let vE : E₃ := v; let aE : E₃ := a; let V : Π y : E₃, TangentSpace I₃ y := fun _ ↦ vE
    have hV : MDiffAt (T% V) x :=
      ((_root_.contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt
        (by simp)
    have hhom := CovariantDerivative.hom_apply (CovariantDerivative.leviCivitaConnection I₃ E₃)
      (CovariantDerivative.trivial ℝ) ((hb.mdifferentiable (by simp)) x) hV a
    have htriv : (CovariantDerivative.trivial ℝ) (fun y ↦ b y (V y)) x a = 0 := by
      rw [CovariantDerivative.trivial_apply, mvfderiv_eq_fderiv]
      change fderiv ℝ (fun _ : E₃ ↦ EuclideanSpace.proj (0 : Fin 3) vE) x aE = 0
      rw [(hasFDerivAt_const (EuclideanSpace.proj (0 : Fin 3) vE) x).fderiv, zero_apply]
    have hlc : CovariantDerivative.leviCivitaConnection I₃ E₃ V x a = 0 :=
      DFunLike.congr_fun (TauCeti.Manifold.leviCivitaConnection_const_model_space vE x) a
    rw [hhom, htriv, hlc, zero_apply, zero_apply]
    change (0 : ℝ) - EuclideanSpace.proj (0 : Fin 3) (0 : E₃) = 0; rw [map_zero, sub_zero]
  have hconn := modelNonlinearConn_mKropinaMetric_of_isParallel
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I₃ E₃) hb hpar isManifoldFinslerMetric_euclidean3_kropina.1
    (Module.finBasis ℝ E₃) x₀ (by simp) hy hy.1 hy.2.1 u
  have hch : christoffelMap (Module.finBasis ℝ E₃)
      ((CovariantDerivative.leviCivitaConnection I₃ E₃).isCovariantDerivativeOn
        (s := (trivializationAt E₃ (TangentSpace I₃) x₀).baseSet))
      ((extChartAt I₃ x₀).symm z) = 0 := TauCeti.Manifold.christoffelMap_leviCivita_model_space _
  rw [hconn, hch, zero_apply, zero_apply]

end Witnesses

end FinslerGeometry
