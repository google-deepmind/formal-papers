module

public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.Minimax.SionMinimax
public import PaperLib.Optimization.Performative.Sensitivity
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.GameTheory.Kakutani
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.Strong
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Performative Saddle-Point Equilibria on Product Hilbert Spaces

Develops performative saddle-point equilibria on `L²`-product Hilbert spaces
`WithLp 2 (E₁ × E₂)`, building on the canonical product feasible set `Optimization.prodSetLp` and
saddle-gradient operator `Optimization.saddleGradOp`
(`PaperLib.Optimization.Minimax.SaddleOperator` and
`PaperLib.Optimization.Compression.Cocoercive`). Covers compactness and squared difference
extensions, strong monotonicity and expectation sensitivity of `Optimization.saddleGradOp`,
variational/fixed-point equivalences, $W_1$-continuous compact-convex existence, and
Wood–Dall'Anese uniqueness theorems. For contraction rates, perturbed geometric recurrences,
stochastic disintegration convergence, and concrete witnesses, see
`PaperLib.Optimization.Performative.PrimalDualContraction`.

## Main declarations

- **Extensions for canonical `Optimization` carriers**: `Optimization.isCompact_prodSetLp`,
  `Optimization.norm_saddleGradOp_sub_sq`.
- **Strong monotonicity and expectations of `Optimization.saddleGradOp`**:
  `Performative.isStronglyMonotoneOperatorOn_saddleGradOp`, `Performative.integrable_toLp_prod`,
  `Performative.integral_toLp_prod`, `Performative.integral_saddleGradOp_eq`,
  `Performative.isStronglyMonotoneOperatorOn_integral`,
  `Performative.isStronglyMonotoneOperatorOn_integral_saddleGradOp`,
  `Performative.norm_integral_saddleGradOp_sub_le_of_pointwise`,
  `Performative.norm_integral_saddleGradOp_sub_le_of_isEpsilonSensitive`,
  `Performative.continuousOn_integral_of_wassersteinEDist_continuous`.
- **Saddle equilibria**: `Performative.IsPerformativeSaddleEquilibrium`,
  `Performative.isPerformativeSaddleEquilibrium_def`,
  `Performative.isPerformativeSaddleEquilibrium_iff`,
  `Performative.isPerformativeSaddleEquilibrium_iff_isSaddlePointOn`,
  `Performative.isPerformativeSaddleEquilibrium_iff_vi`,
  `Performative.isPerformativeSaddleEquilibrium_iff_hilbertProjection_eq`,
  `Performative.isPerformativeSaddleEquilibrium_iff_vi_of_stronglyMonotone`,
  `Performative.existsUnique_isPerformativeSaddleEquilibrium_of_stronglyMonotone`,
  `Performative.exists_isPerformativeSaddleEquilibrium_of_compact_convex`.

## References

* Andrea Simonetto, *Flexible Optimization for Cyber-Physical and Human Systems*,
  arXiv:2403.03847 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology Uniformity

/-! ### Extensions for canonical `Optimization.prodSetLp` and `Optimization.saddleGradOp` -/

namespace Optimization

section ProductLpExtensions

variable {E₁ E₂ : Type*}

/-- Compactness of `Optimization.prodSetLp K₁ K₂` when `K₁` and `K₂` are compact. -/
theorem isCompact_prodSetLp [TopologicalSpace E₁] [TopologicalSpace E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    IsCompact (prodSetLp K₁ K₂) :=
  (WithLp.homeomorphProd 2 E₁ E₂).isCompact_preimage.mpr (hK₁.prod hK₂)

/-- Squared-norm expansion for differences of `Optimization.saddleGradOp` across two operator
pairs. -/
theorem norm_saddleGradOp_sub_sq [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (gx₁ gx₂ : E₁ → E₂ → E₁) (gy₁ gy₂ : E₁ → E₂ → E₂) (p₁ p₂ : WithLp 2 (E₁ × E₂)) :
    ‖saddleGradOp gx₁ gy₁ p₁ - saddleGradOp gx₂ gy₂ p₂‖ ^ 2 =
      ‖gx₁ p₁.fst p₁.snd - gx₂ p₂.fst p₂.snd‖ ^ 2 +
        ‖gy₁ p₁.fst p₁.snd - gy₂ p₂.fst p₂.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, saddleGradOp_fst, saddleGradOp_snd]
  rw [show (-gy₁ p₁.fst p₁.snd) - (-gy₂ p₂.fst p₂.snd) =
      -(gy₁ p₁.fst p₁.snd - gy₂ p₂.fst p₂.snd) by abel, norm_neg]

end ProductLpExtensions

end Optimization

namespace Performative

/-! ### Strong monotonicity, expectations, and $W_1$-continuity of saddle operators -/

section SaddleOperatorPerformative

variable {E₁ E₂ : Type*}

section InnerProduct

variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private lemma strongConcaveOn_tangent_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} {μ : ℝ} {f : E → ℝ} {v y y' : E}
    (hconc : StrongConcaveOn s μ f) (hy : y ∈ s) (hy' : y' ∈ s)
    (hf : HasFDerivAt f (innerSL ℝ v) y) :
    f y' ≤ f y + ⟪v, y' - y⟫_ℝ - (μ / 2) * ‖y' - y‖ ^ 2 := by
  have hsc : StrongConvexOn s μ (-f) := hconc.neg
  have htan := hsc.add_add_le_of_hasFDerivWithinAt hy hy' hf.neg.hasFDerivWithinAt
  simp only [Pi.neg_apply, neg_apply, innerSL_apply_apply] at htan
  linarith

/-- **Strong monotonicity of `Optimization.saddleGradOp`**: if `x ↦ φ x y` is `μ`-strongly convex
on `X` with Fréchet gradient `gx x y` and `y ↦ φ x y` is `μ`-strongly concave on `Y` with Fréchet
gradient `gy x y`, then `Optimization.saddleGradOp gx gy` is `μ`-strongly monotone on
`Optimization.prodSetLp X Y`. -/
theorem isStronglyMonotoneOperatorOn_saddleGradOp {X : Set E₁} {Y : Set E₂} {μ : ℝ}
    {φ : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ φ x y))
    (hconc : ∀ x ∈ X, StrongConcaveOn Y μ (fun y ↦ φ x y))
    (hgx : ∀ x ∈ X, ∀ y ∈ Y, HasFDerivAt (fun x' ↦ φ x' y) (innerSL ℝ (gx x y)) x)
    (hgy : ∀ x ∈ X, ∀ y ∈ Y, HasFDerivAt (fun y' ↦ φ x y') (innerSL ℝ (gy x y)) y) :
    GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
      (Optimization.saddleGradOp gx gy) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  rintro p₁ ⟨hx₁, hy₁⟩ p₂ ⟨hx₂, hy₂⟩
  have hcx₁ := (hconv p₁.snd hy₁).add_add_le_of_hasFDerivWithinAt hx₁ hx₂
    (hgx p₁.fst hx₁ p₁.snd hy₁).hasFDerivWithinAt
  have hcx₂ := (hconv p₂.snd hy₂).add_add_le_of_hasFDerivWithinAt hx₂ hx₁
    (hgx p₂.fst hx₂ p₂.snd hy₂).hasFDerivWithinAt
  have hcy₁ := strongConcaveOn_tangent_le (hconc p₁.fst hx₁) hy₁ hy₂ (hgy p₁.fst hx₁ p₁.snd hy₁)
  have hcy₂ := strongConcaveOn_tangent_le (hconc p₂.fst hx₂) hy₂ hy₁ (hgy p₂.fst hx₂ p₂.snd hy₂)
  simp only [innerSL_apply_apply] at hcx₁ hcx₂
  rw [norm_sub_rev p₂.fst p₁.fst] at hcx₁
  rw [norm_sub_rev p₂.snd p₁.snd] at hcy₁
  have hx_inner : ⟪gx p₁.fst p₁.snd - gx p₂.fst p₂.snd, p₁.fst - p₂.fst⟫_ℝ =
      -⟪gx p₁.fst p₁.snd, p₂.fst - p₁.fst⟫_ℝ - ⟪gx p₂.fst p₂.snd, p₁.fst - p₂.fst⟫_ℝ := by
    rw [inner_sub_left, show p₂.fst - p₁.fst = -(p₁.fst - p₂.fst) by abel, inner_neg_right]; ring
  have hy_inner : ⟪-gy p₁.fst p₁.snd - -gy p₂.fst p₂.snd, p₁.snd - p₂.snd⟫_ℝ =
      ⟪gy p₁.fst p₁.snd, p₂.snd - p₁.snd⟫_ℝ + ⟪gy p₂.fst p₂.snd, p₁.snd - p₂.snd⟫_ℝ := by
    rw [inner_sub_left, inner_neg_left, inner_neg_left,
      show p₂.snd - p₁.snd = -(p₁.snd - p₂.snd) by abel, inner_neg_right]; ring
  rw [WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  change μ * (‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2) ≤
      ⟪(Optimization.saddleGradOp gx gy p₁).fst - (Optimization.saddleGradOp gx gy p₂).fst,
          p₁.fst - p₂.fst⟫_ℝ +
        ⟪(Optimization.saddleGradOp gx gy p₁).snd - (Optimization.saddleGradOp gx gy p₂).snd,
          p₁.snd - p₂.snd⟫_ℝ
  rw [Optimization.saddleGradOp_fst, Optimization.saddleGradOp_fst,
    Optimization.saddleGradOp_snd, Optimization.saddleGradOp_snd, hx_inner, hy_inner]
  linarith

end InnerProduct

section ExpectGrad

variable {Z : Type*} [MeasurableSpace Z]

/-- Integrability of `WithLp.toLp 2 (f z, g z)` from componentwise integrability. -/
theorem integrable_toLp_prod [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {ν : Measure Z} {f : Z → E₁} {g : Z → E₂}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun z ↦ WithLp.toLp 2 (f z, g z)) ν :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.integrable_comp
    (hf.prodMk hg)

section CompleteExpect

variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Bochner integrals on `WithLp 2 (E₁ × E₂)` commute with `WithLp.toLp 2`. -/
theorem integral_toLp_prod {ν : Measure Z} {f : Z → E₁} {g : Z → E₂}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    (∫ z, WithLp.toLp 2 (f z, g z) ∂ν) = WithLp.toLp 2 (∫ z, f z ∂ν, ∫ z, g z ∂ν) := by
  have hint := integrable_toLp_prod hf hg
  have h1 : (∫ z, WithLp.toLp 2 (f z, g z) ∂ν).fst = ∫ z, f z ∂ν := by
    simpa [WithLp.fstL_apply] using (WithLp.fstL 2 ℝ E₁ E₂).integral_comp_comm hint |>.symm
  have h2 : (∫ z, WithLp.toLp 2 (f z, g z) ∂ν).snd = ∫ z, g z ∂ν := by
    simpa [WithLp.sndL_apply] using (WithLp.sndL 2 ℝ E₁ E₂).integral_comp_comm hint |>.symm
  exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Componentwise integral form of `Optimization.saddleGradOp` over `WithLp 2 (E₁ × E₂)`. -/
theorem integral_saddleGradOp_eq {ν : Measure Z} {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂}
    {p : WithLp 2 (E₁ × E₂)} (hgx : Integrable (gx p.fst p.snd) ν)
    (hgy : Integrable (gy p.fst p.snd) ν) :
    (∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂ν) =
      WithLp.toLp 2 (∫ z, gx p.fst p.snd z ∂ν, -∫ z, gy p.fst p.snd z ∂ν) := by
  have hneg : Integrable (fun z ↦ -gy p.fst p.snd z) ν := hgy.neg
  change (∫ z, WithLp.toLp 2 (gx p.fst p.snd z, -gy p.fst p.snd z) ∂ν) = _
  rw [integral_toLp_prod hgx hneg, MeasureTheory.integral_neg]

/-- Preservation of `μ`-strong operator monotonicity under probability-measure expectations. -/
theorem isStronglyMonotoneOperatorOn_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure Z} [IsProbabilityMeasure ν]
    {K : Set E} {μ : ℝ} {G : E → Z → E}
    (hG : ∀ z : Z, GameTheory.IsStronglyMonotoneOperatorOn K μ (fun p ↦ G p z))
    (hint : ∀ p ∈ K, Integrable (G p) ν) :
    GameTheory.IsStronglyMonotoneOperatorOn K μ (fun p ↦ ∫ z, G p z ∂ν) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro p hp q hq
  have hint_sub : Integrable (fun z ↦ G p z - G q z) ν := (hint p hp).sub (hint q hq)
  rw [← integral_sub (hint p hp) (hint q hq)]
  have hcomm : ⟪∫ z, G p z - G q z ∂ν, p - q⟫_ℝ = ∫ z, ⟪G p z - G q z, p - q⟫_ℝ ∂ν := by
    have h1 := ((innerSL ℝ (p - q)).integral_comp_comm hint_sub).symm
    simp only [innerSL_apply_apply] at h1
    simpa only [real_inner_comm] using h1
  rw [hcomm]
  have hint_inner : Integrable (fun z ↦ ⟪G p z - G q z, p - q⟫_ℝ) ν := by
    simpa only [real_inner_comm, innerSL_apply_apply] using
      (innerSL ℝ (p - q)).integrable_comp hint_sub
  calc μ * ‖p - q‖ ^ 2 = ∫ _z, μ * ‖p - q‖ ^ 2 ∂ν := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ z, ⟪G p z - G q z, p - q⟫_ℝ ∂ν :=
        integral_mono (integrable_const _) hint_inner fun z ↦ hG z p hp q hq

/-- Preservation of `μ`-strong monotonicity under expectations of `Optimization.saddleGradOp`. -/
theorem isStronglyMonotoneOperatorOn_integral_saddleGradOp
    {ν : Measure Z} [IsProbabilityMeasure ν] {X : Set E₁} {Y : Set E₂} {μ : ℝ}
    {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂}
    (hstrong : ∀ z : Z, GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
      (Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z)))
    (hgx : ∀ p ∈ Optimization.prodSetLp X Y, Integrable (gx p.fst p.snd) ν)
    (hgy : ∀ p ∈ Optimization.prodSetLp X Y, Integrable (gy p.fst p.snd) ν) :
    GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
        (fun p ↦
          ∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂ν) ∧
      GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
        (fun p ↦ WithLp.toLp 2 (∫ z, gx p.fst p.snd z ∂ν, -∫ z, gy p.fst p.snd z ∂ν)) := by
  have hint : ∀ p ∈ Optimization.prodSetLp X Y, Integrable
      (fun z ↦ Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p) ν :=
    fun p hp ↦ integrable_toLp_prod (hgx p hp) (hgy p hp).neg
  have h1 := isStronglyMonotoneOperatorOn_integral hstrong hint
  refine ⟨h1, ?_⟩
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff] at h1 ⊢
  intro p hp q hq
  rw [← integral_saddleGradOp_eq (hgx p hp) (hgy p hp),
    ← integral_saddleGradOp_eq (hgx q hq) (hgy q hq)]
  exact h1 p hp q hq

/-- Lipschitzness of expected `Optimization.saddleGradOp` in both integral and componentwise
forms. -/
theorem norm_integral_saddleGradOp_sub_le_of_pointwise
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂} {L : ℝ} {p q : WithLp 2 (E₁ × E₂)}
    (hLip : ∀ z : Z,
      ‖Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p -
        Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) q‖ ≤
        L * ‖p - q‖)
    (hgxp : Integrable (gx p.fst p.snd) ν) (hgyp : Integrable (gy p.fst p.snd) ν)
    (hgxq : Integrable (gx q.fst q.snd) ν) (hgyq : Integrable (gy q.fst q.snd) ν) :
    ‖(∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂ν) -
        (∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) q ∂ν)‖ ≤
        L * ‖p - q‖ ∧
      ‖WithLp.toLp 2 (∫ z, gx p.fst p.snd z ∂ν, -∫ z, gy p.fst p.snd z ∂ν) -
        WithLp.toLp 2 (∫ z, gx q.fst q.snd z ∂ν, -∫ z, gy q.fst q.snd z ∂ν)‖ ≤ L * ‖p - q‖ := by
  have hintp := integrable_toLp_prod hgxp hgyp.neg
  have hintq := integrable_toLp_prod hgxq hgyq.neg
  have h1 := norm_integral_sub_integral_le_of_pointwise
    (g := fun r z ↦ Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) r)
    hLip hintp hintq
  refine ⟨h1, ?_⟩
  rwa [← integral_saddleGradOp_eq hgxp hgyp, ← integral_saddleGradOp_eq hgxq hgyq]

end CompleteExpect

/-- Expectation shift bound for `Optimization.saddleGradOp` under `IsEpsilonSensitive D ε`. -/
theorem norm_integral_saddleGradOp_sub_le_of_isEpsilonSensitive
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [PseudoMetricSpace Z]
    {D : E₁ → Measure Z} {ε Lz : ℝ} (hD : IsEpsilonSensitive D ε) (hLz : 0 ≤ Lz)
    {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂} {p : WithLp 2 (E₁ × E₂)}
    (hg_lip : ∀ z₁ z₂ : Z,
      ‖Optimization.saddleGradOp (fun x y ↦ gx x y z₁) (fun x y ↦ gy x y z₁) p -
        Optimization.saddleGradOp (fun x y ↦ gx x y z₂) (fun x y ↦ gy x y z₂) p‖ ≤
        Lz * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) {x₁ x₂ : E₁}
    (hx₁ : Integrable
      (fun z ↦ Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p) (D x₁))
    (hx₂ : Integrable
      (fun z ↦ Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p) (D x₂)) :
    ‖(∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂(D x₁)) -
        (∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂(D x₂))‖ ≤
      Lz * ε * dist x₁ x₂ :=
  norm_integral_sub_integral_le_of_isEpsilonSensitive hD hLz hg_lip hd hx₁ hx₂

end ExpectGrad

section WeakContinuity

/-- **Joint continuity of expected payoffs under $W_1$-continuous distributions on a compact
pseudometric Borel space**: if `D` is `1`-Wasserstein continuous on `X` and
`Φ : P × Z → ℝ` is continuous on `S ×ˢ Set.univ`, then `(x, p) ↦ ∫ z, Φ p z ∂(D x)` is
continuous on `X ×ˢ S`. -/
theorem continuousOn_integral_of_wassersteinEDist_continuous
    {E P Z : Type*} [PseudoMetricSpace E] [TopologicalSpace P]
    [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    {X : Set E} {S : Set P} {D : E → Measure Z} [∀ x, IsProbabilityMeasure (D x)]
    (hD_cont : ∀ x₀ ∈ X, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, dist x x₀ < δ →
      TauCeti.wassersteinEDist 1 (D x) (D x₀) < ENNReal.ofReal ε)
    {Φ : P → Z → ℝ} (hΦ_cont : ContinuousOn (Function.uncurry Φ) (S ×ˢ Set.univ)) :
    ContinuousOn (fun r : E × P ↦ ∫ z, Φ r.2 z ∂(D r.1)) (X ×ˢ S) := by
  let lpMap : E → LevyProkhorov (ProbabilityMeasure Z) :=
    fun x ↦ LevyProkhorov.ofMeasure (D x).toProbabilityMeasure
  have hlp_cont : ContinuousOn lpMap X := by
    intro x₀ hx₀
    rw [Metric.continuousWithinAt_iff]
    intro r hr
    have hr2 : 0 < r / 2 := half_pos hr
    obtain ⟨δ, hδ, hball⟩ := hD_cont x₀ hx₀ ((r / 2) ^ 2) (sq_pos_of_pos hr2)
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    have hW : TauCeti.wassersteinEDist 1 (D x) (D x₀) <
        ENNReal.ofReal (r / 2) * ENNReal.ofReal (r / 2) := by
      rw [← ENNReal.ofReal_mul hr2.le, ← pow_two]
      exact hball x hx hdist
    have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
      measurable_edist le_rfl hW
    rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
    exact (ENNReal.toReal_mono (by finiteness) hLP).trans_lt <| by
      simpa only [ENNReal.toReal_ofReal hr2.le] using half_lt_self hr
  have hprob_cont : ContinuousOn (fun x ↦ (D x).toProbabilityMeasure) X :=
    LevyProkhorov.continuous_toMeasure_probabilityMeasure.comp_continuousOn hlp_cont
  have hint_fn : ∀ x (p : P), p ∈ S → Integrable (Φ p) (D x) := fun x p hp ↦ by
    have hc : Continuous (Φ p) := continuousOn_univ.mp <|
      hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z _ ↦ ⟨hp, Set.mem_univ z⟩
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rintro ⟨x₀, p₀⟩ ⟨hx₀, hp₀⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro δ hδ
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hu : {y : ℝ × ℝ | dist y.1 y.2 < δ / 2} ∈ 𝓤 ℝ :=
    Metric.mem_uniformity_dist.mpr ⟨δ / 2, hhalf, fun _ _ h ↦ h⟩
  obtain ⟨v, hv_nhds, hv⟩ := isCompact_univ.mem_uniformity_of_prod hΦ_cont hp₀ hu
  have hc₀ : Continuous (Φ p₀) := continuousOn_univ.mp <|
    hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z _ ↦ ⟨hp₀, Set.mem_univ z⟩
  let g₀ : BoundedContinuousFunction Z ℝ := BoundedContinuousFunction.mkOfCompact ⟨Φ p₀, hc₀⟩
  have hweak : ContinuousWithinAt (fun x ↦ ∫ z, Φ p₀ z ∂(D x)) X x₀ :=
    (ProbabilityMeasure.continuous_integral g₀).continuousWithinAt.comp
      (hprob_cont x₀ hx₀) (mapsTo_univ _ _)
  have hu_nhds : {x | dist (∫ z, Φ p₀ z ∂(D x)) (∫ z, Φ p₀ z ∂(D x₀)) < δ / 2} ∈ 𝓝[X] x₀ :=
    Metric.tendsto_nhds.mp (hweak.tendsto) (δ / 2) hhalf
  rw [nhdsWithin_prod_eq]
  refine Filter.mem_of_superset (Filter.prod_mem_prod (Filter.inter_mem hu_nhds self_mem_nhdsWithin)
    (Filter.inter_mem hv_nhds self_mem_nhdsWithin)) ?_
  rintro ⟨x, p⟩ ⟨⟨hx_int, hxX⟩, ⟨hp_v, hpS⟩⟩
  have hpt : ∀ z : Z, ‖Φ p z - Φ p₀ z‖ ≤ δ / 2 := fun z ↦ by
    simpa only [Real.norm_eq_abs, Real.dist_eq] using (hv p hp_v z (Set.mem_univ z)).le
  have hterm1 : |∫ z, Φ p z ∂(D x) - ∫ z, Φ p₀ z ∂(D x)| ≤ δ / 2 := by
    rw [← Real.norm_eq_abs, ← integral_sub (hint_fn x p hpS) (hint_fn x p₀ hp₀)]
    calc ‖∫ z, Φ p z - Φ p₀ z ∂(D x)‖
        ≤ ∫ z, ‖Φ p z - Φ p₀ z‖ ∂(D x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, (δ / 2 : ℝ) ∂(D x) := integral_mono
          ((hint_fn x p hpS).sub (hint_fn x p₀ hp₀)).norm (integrable_const _) hpt
      _ = δ / 2 := by rw [integral_const, probReal_univ, one_smul]
  have hterm2 : |∫ z, Φ p₀ z ∂(D x) - ∫ z, Φ p₀ z ∂(D x₀)| < δ / 2 := by
    simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hx_int
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  linarith [abs_sub_le (∫ z, Φ p z ∂(D x)) (∫ z, Φ p₀ z ∂(D x)) (∫ z, Φ p₀ z ∂(D x₀))]

end WeakContinuity

end SaddleOperatorPerformative

/-! ### Performative saddle-point equilibria and Wood–Dall'Anese existence/uniqueness -/

section PerformativeSaddleEquilibrium

section EquilibriumDef

variable {E₁ E₂ Z : Type*} [MeasurableSpace Z]

/-- A pair `(xBar, yBar)` is a performative saddle-point equilibrium for `(X, Y, D, Φ)` if
`xBar ∈ X`, `yBar ∈ Y`, `xBar` minimizes `x ↦ sup_{y ∈ Y} E_{D(xBar)}[Φ(x, y; z)]` over `X`,
and `yBar` maximizes `y ↦ inf_{x ∈ X} E_{D(xBar)}[Φ(x, y; z)]` over `Y`. -/
@[expose] def IsPerformativeSaddleEquilibrium (X : Set E₁) (Y : Set E₂) (D : E₁ → Measure Z)
    (Φ : E₁ → E₂ → Z → ℝ) (xBar : E₁) (yBar : E₂) : Prop :=
  xBar ∈ X ∧ yBar ∈ Y ∧
    IsMinOn (fun x ↦ sSup ((fun y ↦ ∫ z, Φ x y z ∂(D xBar)) '' Y)) X xBar ∧
    IsMaxOn (fun y ↦ sInf ((fun x ↦ ∫ z, Φ x y z ∂(D xBar)) '' X)) Y yBar

/-- Definitional unfolding of `IsPerformativeSaddleEquilibrium`. -/
theorem isPerformativeSaddleEquilibrium_def (X : Set E₁) (Y : Set E₂) (D : E₁ → Measure Z)
    (Φ : E₁ → E₂ → Z → ℝ) (xBar : E₁) (yBar : E₂) :
    IsPerformativeSaddleEquilibrium X Y D Φ xBar yBar =
      (xBar ∈ X ∧ yBar ∈ Y ∧
        IsMinOn (fun x ↦ sSup ((fun y ↦ ∫ z, Φ x y z ∂(D xBar)) '' Y)) X xBar ∧
        IsMaxOn (fun y ↦ sInf ((fun x ↦ ∫ z, Φ x y z ∂(D xBar)) '' X)) Y yBar) := rfl

/-- Equivalence characterization of `IsPerformativeSaddleEquilibrium`. -/
@[simp, grind =]
theorem isPerformativeSaddleEquilibrium_iff {X : Set E₁} {Y : Set E₂} {D : E₁ → Measure Z}
    {Φ : E₁ → E₂ → Z → ℝ} {xBar : E₁} {yBar : E₂} :
    IsPerformativeSaddleEquilibrium X Y D Φ xBar yBar ↔
      xBar ∈ X ∧ yBar ∈ Y ∧
        IsMinOn (fun x ↦ sSup ((fun y ↦ ∫ z, Φ x y z ∂(D xBar)) '' Y)) X xBar ∧
        IsMaxOn (fun y ↦ sInf ((fun x ↦ ∫ z, Φ x y z ∂(D xBar)) '' X)) Y yBar := Iff.rfl

private lemma isPerformativeSaddleEquilibrium_iff_isSaddlePointOn_of_eq
    {X : Set E₁} {Y : Set E₂} {D : E₁ → Measure Z} {Φ : E₁ → E₂ → Z → ℝ} {xBar : E₁} {yBar : E₂}
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ ∫ z, Φ x y z ∂(D xBar)) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ ∫ z, Φ x y z ∂(D xBar)) '' Y))
    (hminimax : GameTheory.maximinValue X Y (fun x y ↦ ∫ z, Φ x y z ∂(D xBar)) =
      GameTheory.minimaxValue X Y (fun x y ↦ ∫ z, Φ x y z ∂(D xBar))) :
    IsPerformativeSaddleEquilibrium X Y D Φ xBar yBar ↔
      xBar ∈ X ∧ yBar ∈ Y ∧ IsSaddlePointOn X Y (fun x y ↦ ∫ z, Φ x y z ∂(D xBar)) xBar yBar := by
  let f : E₁ → E₂ → ℝ := fun x y ↦ ∫ z, Φ x y z ∂(D xBar)
  rw [isPerformativeSaddleEquilibrium_iff]
  refine ⟨fun ⟨hx, hy, hmin, hmax⟩ ↦ ⟨hx, hy, fun x hx' y hy' ↦ ?_⟩,
    fun ⟨hx, hy, hsaddle⟩ ↦ ⟨hx, hy, fun x hx' ↦ ?_, fun y hy' ↦ ?_⟩⟩
  · have hsup_le : sSup ((fun v ↦ f xBar v) '' Y) ≤ GameTheory.minimaxValue X Y f := by
      rw [GameTheory.minimaxValue_def]
      refine le_csInf (Set.Nonempty.image _ ⟨xBar, hx⟩) ?_
      rintro _ ⟨u, hu, rfl⟩; exact isMinOn_iff.mp hmin u hu
    have hle_inf : GameTheory.maximinValue X Y f ≤ sInf ((fun u ↦ f u yBar) '' X) := by
      rw [GameTheory.maximinValue_def]
      refine csSup_le (Set.Nonempty.image _ ⟨yBar, hy⟩) ?_
      rintro _ ⟨v, hv, rfl⟩; exact isMaxOn_iff.mp hmax v hv
    exact (le_csSup (hbdd_above xBar hx) ⟨y, hy', rfl⟩).trans
      (hsup_le.trans (hminimax.symm.le.trans (hle_inf.trans
        (csInf_le (hbdd_below yBar hy) ⟨x, hx', rfl⟩))))
  · have hsup_eq : sSup ((fun v ↦ f xBar v) '' Y) = f xBar yBar := by
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨yBar, hy⟩) ?_)
        (le_csSup (hbdd_above xBar hx) ⟨yBar, hy, rfl⟩)
      rintro _ ⟨v, hv, rfl⟩; exact hsaddle xBar hx v hv
    exact hsup_eq.le.trans
      ((hsaddle x hx' yBar hy).trans (le_csSup (hbdd_above x hx') ⟨yBar, hy, rfl⟩))
  · have hinf_eq : sInf ((fun u ↦ f u yBar) '' X) = f xBar yBar := by
      refine le_antisymm (csInf_le (hbdd_below yBar hy) ⟨xBar, hx, rfl⟩)
        (le_csInf (Set.Nonempty.image _ ⟨xBar, hx⟩) ?_)
      rintro _ ⟨u, hu, rfl⟩; exact hsaddle u hu yBar hy
    exact (csInf_le (hbdd_below y hy') ⟨xBar, hx, rfl⟩).trans
      ((hsaddle xBar hx y hy').trans hinf_eq.ge)

/-- **Saddle-point equivalence for performative equilibria on compact convex domains**: when `X`
and `Y` are nonempty compact convex and the expected payoff at `D xBar` is separately continuous,
convex in `x`, and concave in `y`, `IsPerformativeSaddleEquilibrium` is equivalent to being a
feasible saddle point of the expected payoff at `D xBar`. -/
theorem isPerformativeSaddleEquilibrium_iff_isSaddlePointOn
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {D : E₁ → Measure Z} {Φ : E₁ → E₂ → Z → ℝ} {xBar : E₁} {yBar : E₂}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ ∫ z, Φ x y z ∂(D xBar)) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ ∫ z, Φ x y z ∂(D xBar)))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ ∫ z, Φ x y z ∂(D xBar)) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ ∫ z, Φ x y z ∂(D xBar))) :
    IsPerformativeSaddleEquilibrium X Y D Φ xBar yBar ↔
      xBar ∈ X ∧ yBar ∈ Y ∧ IsSaddlePointOn X Y (fun x y ↦ ∫ z, Φ x y z ∂(D xBar)) xBar yBar := by
  have hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ ∫ z, Φ x y z ∂(D xBar)) '' X) :=
    fun y hy ↦ (hX_comp.image_of_continuousOn (hcont_x y hy)).bddBelow
  have hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ ∫ z, Φ x y z ∂(D xBar)) '' Y) :=
    fun x hx ↦ (hY_comp.image_of_continuousOn (hcont_y x hx)).bddAbove
  exact isPerformativeSaddleEquilibrium_iff_isSaddlePointOn_of_eq hbdd_below hbdd_above
    (Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
      hX_ne hY_ne hY_comp hbdd_below hcont_x hconv hcont_y hconc)

end EquilibriumDef

section HilbertEquiv

variable {E₁ E₂ Z : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [MeasurableSpace Z]

private lemma isSaddlePointOn_iff_vi_integral_saddleGradOp
    {X : Set E₁} {Y : Set E₂} (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    {ν : Measure Z} {Φ : E₁ → E₂ → Z → ℝ}
    {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂} {xBar : E₁} {yBar : E₂}
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ ∫ z, Φ x y z ∂ν))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ ∫ z, Φ x y z ∂ν))
    (hderiv_x : HasFDerivAt (fun x ↦ ∫ z, Φ x yBar z ∂ν)
      (innerSL ℝ (∫ z, gx xBar yBar z ∂ν)) xBar)
    (hderiv_y : HasFDerivAt (fun y ↦ ∫ z, Φ xBar y z ∂ν)
      (innerSL ℝ (∫ z, gy xBar yBar z ∂ν)) yBar)
    (hint_gx : Integrable (gx xBar yBar) ν) (hint_gy : Integrable (gy xBar yBar) ν) :
    (xBar ∈ X ∧ yBar ∈ Y ∧ IsSaddlePointOn X Y (fun x y ↦ ∫ z, Φ x y z ∂ν) xBar yBar) ↔
      GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
        (fun p ↦ ∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂ν)
        (WithLp.toLp 2 (xBar, yBar)) := by
  have hint_eq : (∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z)
      (WithLp.toLp 2 (xBar, yBar)) ∂ν) =
      Optimization.saddleGradOp (fun x y ↦ ∫ z, gx x y z ∂ν) (fun x y ↦ ∫ z, gy x y z ∂ν)
        (WithLp.toLp 2 (xBar, yBar)) := by
    rw [integral_saddleGradOp_eq hint_gx hint_gy, Optimization.saddleGradOp_apply]
    rfl
  have hvi_congr : GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
      (fun p ↦ ∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂ν)
      (WithLp.toLp 2 (xBar, yBar)) ↔
      GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
        (Optimization.saddleGradOp (fun x y ↦ ∫ z, gx x y z ∂ν) (fun x y ↦ ∫ z, gy x y z ∂ν))
        (WithLp.toLp 2 (xBar, yBar)) := by
    simp only [GameTheory.isVariationalInequalitySol_iff, hint_eq]
  rw [hvi_congr]
  refine ⟨fun ⟨hx, hy, hs⟩ ↦ (Optimization.isSaddlePointOn_iff_isVariationalInequalitySol
      hX_conv hY_conv hx hy hconv hconc hderiv_x hderiv_y).mp hs, fun hvi ↦ ?_⟩
  have hmem := hvi.mem
  rw [Optimization.mem_prodSetLp_iff, WithLp.toLp_fst, WithLp.toLp_snd] at hmem
  exact ⟨hmem.1, hmem.2, (Optimization.isSaddlePointOn_iff_isVariationalInequalitySol
    hX_conv hY_conv hmem.1 hmem.2 hconv hconc hderiv_x hderiv_y).mpr hvi⟩

/-- **Variational inequality equivalence for performative saddle equilibria** on nonempty compact
convex sets `X, Y`. -/
theorem isPerformativeSaddleEquilibrium_iff_vi
    {X : Set E₁} {Y : Set E₂} {D : E₁ → Measure Z} {Φ : E₁ → E₂ → Z → ℝ}
    {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂} {xBar : E₁} {yBar : E₂}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ ∫ z, Φ x y z ∂(D xBar)) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ ∫ z, Φ x y z ∂(D xBar)))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ ∫ z, Φ x y z ∂(D xBar)) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ ∫ z, Φ x y z ∂(D xBar)))
    (hderiv_x : HasFDerivAt (fun x ↦ ∫ z, Φ x yBar z ∂(D xBar))
      (innerSL ℝ (∫ z, gx xBar yBar z ∂(D xBar))) xBar)
    (hderiv_y : HasFDerivAt (fun y ↦ ∫ z, Φ xBar y z ∂(D xBar))
      (innerSL ℝ (∫ z, gy xBar yBar z ∂(D xBar))) yBar)
    (hint_gx : Integrable (gx xBar yBar) (D xBar)) (hint_gy : Integrable (gy xBar yBar) (D xBar)) :
    IsPerformativeSaddleEquilibrium X Y D Φ xBar yBar ↔
      GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
        (fun p ↦
          ∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂(D xBar))
        (WithLp.toLp 2 (xBar, yBar)) := by
  rw [isPerformativeSaddleEquilibrium_iff_isSaddlePointOn
    hX_ne hX_comp hY_ne hY_comp hcont_x hconv hcont_y hconc]
  exact isSaddlePointOn_iff_vi_integral_saddleGradOp
    (hconv hY_ne.some hY_ne.some_mem).1 (hconc hX_ne.some hX_ne.some_mem).1
    hconv hconc hderiv_x hderiv_y hint_gx hint_gy

/-- **Projected fixed-point equivalence for performative saddle equilibria** on nonempty compact
convex sets `X, Y` for any positive step size `0 < η`. -/
theorem isPerformativeSaddleEquilibrium_iff_hilbertProjection_eq
    {X : Set E₁} {Y : Set E₂} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    {D : E₁ → Measure Z} {Φ : E₁ → E₂ → Z → ℝ} {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂}
    {xBar : E₁} {yBar : E₂} {η : ℝ} (hη : 0 < η)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ ∫ z, Φ x y z ∂(D xBar)) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ ∫ z, Φ x y z ∂(D xBar)))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ ∫ z, Φ x y z ∂(D xBar)) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ ∫ z, Φ x y z ∂(D xBar)))
    (hderiv_x : HasFDerivAt (fun x ↦ ∫ z, Φ x yBar z ∂(D xBar))
      (innerSL ℝ (∫ z, gx xBar yBar z ∂(D xBar))) xBar)
    (hderiv_y : HasFDerivAt (fun y ↦ ∫ z, Φ xBar y z ∂(D xBar))
      (innerSL ℝ (∫ z, gy xBar yBar z ∂(D xBar))) yBar)
    (hint_gx : Integrable (gx xBar yBar) (D xBar)) (hint_gy : Integrable (gy xBar yBar) (D xBar)) :
    IsPerformativeSaddleEquilibrium X Y D Φ xBar yBar ↔
      GameTheory.hilbertProjection (Optimization.prodSetLp X Y)
        (Optimization.nonempty_prodSetLp hX_ne hY_ne)
        (Optimization.isComplete_prodSetLp hX_comp.isComplete hY_comp.isComplete)
        (Optimization.convex_prodSetLp hX_conv hY_conv)
        (WithLp.toLp 2 (xBar, yBar) -
          η • ∫ z, Optimization.saddleGradOp
            (fun x y ↦ gx x y z) (fun x y ↦ gy x y z)
            (WithLp.toLp 2 (xBar, yBar)) ∂(D xBar)) = WithLp.toLp 2 (xBar, yBar) := by
  rw [isPerformativeSaddleEquilibrium_iff_vi
    hX_ne hX_comp hY_ne hY_comp hcont_x hconv hcont_y hconc hderiv_x hderiv_y hint_gx hint_gy]
  exact GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    (Optimization.nonempty_prodSetLp hX_ne hY_ne)
    (Optimization.isComplete_prodSetLp hX_comp.isComplete hY_comp.isComplete)
    (Optimization.convex_prodSetLp hX_conv hY_conv) hη

private lemma bddBelow_of_strongConvexOn_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E} {μ : ℝ} {f : E → ℝ} {v x₀ : E}
    (hμ : 0 < μ) (hX : StrongConvexOn X μ f) (hx₀ : x₀ ∈ X)
    (hf : HasFDerivAt f (innerSL ℝ v) x₀) : BddBelow (f '' X) := by
  refine ⟨f x₀ - ‖v‖ ^ 2 / (2 * μ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have htan := hX.add_add_le_of_hasFDerivWithinAt hx₀ hx hf.hasFDerivWithinAt
  simp only [innerSL_apply_apply] at htan
  have hcs : -⟪v, x - x₀⟫_ℝ ≤ ‖v‖ * ‖x - x₀‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm v (x - x₀))
  have hsq : 2 * μ * (‖v‖ * ‖x - x₀‖ - (μ / 2) * ‖x - x₀‖ ^ 2) ≤ ‖v‖ ^ 2 := by
    have h0 : 0 ≤ (μ * ‖x - x₀‖ - ‖v‖) ^ 2 := sq_nonneg _; linarith
  have hdiv : ‖v‖ * ‖x - x₀‖ - (μ / 2) * ‖x - x₀‖ ^ 2 ≤ ‖v‖ ^ 2 / (2 * μ) :=
    (le_div_iff₀ (by positivity : 0 < 2 * μ)).mpr (by linarith)
  linarith

private lemma bddAbove_of_strongConcaveOn_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Y : Set E} {μ : ℝ} {f : E → ℝ} {v y₀ : E}
    (hμ : 0 < μ) (hY : StrongConcaveOn Y μ f) (hy₀ : y₀ ∈ Y)
    (hf : HasFDerivAt f (innerSL ℝ v) y₀) : BddAbove (f '' Y) := by
  have hderiv : HasFDerivAt (-f) (innerSL ℝ (-v)) y₀ := by
    simpa only [map_neg] using hf.neg
  obtain ⟨b, hb⟩ := bddBelow_of_strongConvexOn_hasFDerivAt hμ hY.neg hy₀ hderiv
  refine ⟨-b, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h := hb ⟨y, hy, rfl⟩
  simp only [Pi.neg_apply] at h
  linarith

private lemma strongConcaveOn_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure Z} [IsProbabilityMeasure ν] {s : Set E} {μ : ℝ}
    {ℓ : E → Z → ℝ} (hs : Convex ℝ s)
    (hℓ : ∀ z : Z, StrongConcaveOn s μ (fun y ↦ ℓ y z))
    (hint : ∀ y ∈ s, Integrable (ℓ y) ν) : StrongConcaveOn s μ (fun y ↦ ∫ z, ℓ y z ∂ν) := by
  have hsc := strongConvexOn_integral hs (fun z ↦ (hℓ z).neg) (fun y hy ↦ (hint y hy).neg)
  have heq : (fun y ↦ ∫ z, -ℓ y z ∂ν) = fun y ↦ -(∫ z, ℓ y z ∂ν) := by
    ext y; exact MeasureTheory.integral_neg _
  have hsc' : StrongConvexOn s μ (fun y ↦ -(∫ z, ℓ y z ∂ν)) := by rwa [← heq]
  have hneg : StrongConcaveOn s μ (-fun y ↦ -(∫ z, ℓ y z ∂ν)) := UniformConvexOn.neg hsc'
  have heq2 : (-fun y ↦ -(∫ z, ℓ y z ∂ν)) = fun y ↦ ∫ z, ℓ y z ∂ν :=
    funext fun y ↦ neg_neg _
  rwa [← heq2]

private lemma expectedSaddleGrad_strongMonotone
    {X : Set E₁} {Y : Set E₂} {μ : ℝ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {Φ : E₁ → E₂ → Z → ℝ} {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂}
    (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    (hΦ_sc : ∀ z : Z, ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ Φ x y z))
    (hΦ_scv : ∀ z : Z, ∀ x ∈ X, StrongConcaveOn Y μ (fun y ↦ Φ x y z))
    (hint_Φ : ∀ x ∈ X, ∀ y ∈ Y, Integrable (Φ x y) ν)
    (hint_gx : ∀ x ∈ X, ∀ y ∈ Y, Integrable (gx x y) ν)
    (hint_gy : ∀ x ∈ X, ∀ y ∈ Y, Integrable (gy x y) ν)
    (hderiv_x : ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivAt (fun x' ↦ ∫ z, Φ x' y z ∂ν) (innerSL ℝ (∫ z, gx x y z ∂ν)) x)
    (hderiv_y : ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivAt (fun y' ↦ ∫ z, Φ x y' z ∂ν) (innerSL ℝ (∫ z, gy x y z ∂ν)) y) :
    GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
      (fun p ↦ ∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂ν) := by
  have hsc_x : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ ∫ z, Φ x y z ∂ν) := fun y hy ↦
    strongConvexOn_integral hX_conv (fun z ↦ hΦ_sc z y hy) (fun x hx ↦ hint_Φ x hx y hy)
  have hsc_y : ∀ x ∈ X, StrongConcaveOn Y μ (fun y ↦ ∫ z, Φ x y z ∂ν) := fun x hx ↦
    strongConcaveOn_integral hY_conv (fun z ↦ hΦ_scv z x hx) (fun y hy ↦ hint_Φ x hx y hy)
  have hgrad := isStronglyMonotoneOperatorOn_saddleGradOp hsc_x hsc_y hderiv_x hderiv_y
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff] at hgrad ⊢
  intro p₁ hp₁ p₂ hp₂
  rw [integral_saddleGradOp_eq (hint_gx p₁.fst hp₁.1 p₁.snd hp₁.2)
        (hint_gy p₁.fst hp₁.1 p₁.snd hp₁.2),
      integral_saddleGradOp_eq (hint_gx p₂.fst hp₂.1 p₂.snd hp₂.2)
        (hint_gy p₂.fst hp₂.1 p₂.snd hp₂.2)]
  exact hgrad p₁ hp₁ p₂ hp₂

private lemma expectedSaddleGrad_lip
    {X : Set E₁} {Y : Set E₂} {μ L : ℝ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂}
    (hint_gx : ∀ x ∈ X, ∀ y ∈ Y, Integrable (gx x y) ν)
    (hint_gy : ∀ x ∈ X, ∀ y ∈ Y, Integrable (gy x y) ν)
    (hLip_p : ∀ z : Z, ∀ p₁ ∈ Optimization.prodSetLp X Y, ∀ p₂ ∈ Optimization.prodSetLp X Y,
      ‖Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₁ -
        Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₂‖ ≤
        L * ‖p₁ - p₂‖)
    {p₁ p₂ : WithLp 2 (E₁ × E₂)}
    (hp₁ : p₁ ∈ Optimization.prodSetLp X Y) (hp₂ : p₂ ∈ Optimization.prodSetLp X Y) :
    ‖(∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₁ ∂ν) -
        (∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₂ ∂ν)‖ ≤
      max μ L * ‖p₁ - p₂‖ :=
  (norm_integral_saddleGradOp_sub_le_of_pointwise (fun z ↦ hLip_p z p₁ hp₁ p₂ hp₂)
    (hint_gx p₁.fst hp₁.1 p₁.snd hp₁.2) (hint_gy p₁.fst hp₁.1 p₁.snd hp₁.2)
    (hint_gx p₂.fst hp₂.1 p₂.snd hp₂.2) (hint_gy p₂.fst hp₂.1 p₂.snd hp₂.2)).1.trans
    (mul_le_mul_of_nonneg_right (le_max_right μ L) (norm_nonneg _))

/-- Without compactness, under `μ`-strong convexity-concavity (`0 < μ`), Lipschitz saddle gradient,
and closed convex sets `X, Y` in Hilbert spaces, `IsPerformativeSaddleEquilibrium` is equivalent
to solving the expected saddle-gradient VI. -/
theorem isPerformativeSaddleEquilibrium_iff_vi_of_stronglyMonotone
    {X : Set E₁} {Y : Set E₂} {μ L : ℝ} {D : E₁ → Measure Z} [∀ x, IsProbabilityMeasure (D x)]
    {Φ : E₁ → E₂ → Z → ℝ} {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂} {xBar : E₁} {yBar : E₂}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y) (hμ : 0 < μ)
    (hΦ_sc : ∀ z : Z, ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ Φ x y z))
    (hΦ_scv : ∀ z : Z, ∀ x ∈ X, StrongConcaveOn Y μ (fun y ↦ Φ x y z))
    (hint_Φ : ∀ x ∈ X, ∀ y ∈ Y, Integrable (Φ x y) (D xBar))
    (hint_gx : ∀ x ∈ X, ∀ y ∈ Y, Integrable (gx x y) (D xBar))
    (hint_gy : ∀ x ∈ X, ∀ y ∈ Y, Integrable (gy x y) (D xBar))
    (hderiv_x : ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivAt (fun x' ↦ ∫ z, Φ x' y z ∂(D xBar)) (innerSL ℝ (∫ z, gx x y z ∂(D xBar))) x)
    (hderiv_y : ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivAt (fun y' ↦ ∫ z, Φ x y' z ∂(D xBar)) (innerSL ℝ (∫ z, gy x y z ∂(D xBar))) y)
    (hLip_p : ∀ z : Z, ∀ p₁ ∈ Optimization.prodSetLp X Y, ∀ p₂ ∈ Optimization.prodSetLp X Y,
      ‖Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₁ -
        Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₂‖ ≤
        L * ‖p₁ - p₂‖) :
    IsPerformativeSaddleEquilibrium X Y D Φ xBar yBar ↔
      GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
        (fun p ↦
          ∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂(D xBar))
        (WithLp.toLp 2 (xBar, yBar)) := by
  let ν := D xBar
  let f : E₁ → E₂ → ℝ := fun x y ↦ ∫ z, Φ x y z ∂ν
  have hsc_x : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ f x y) := fun y hy ↦
    strongConvexOn_integral hX_conv (fun z ↦ hΦ_sc z y hy) (fun x hx ↦ hint_Φ x hx y hy)
  have hsc_y : ∀ x ∈ X, StrongConcaveOn Y μ (fun y ↦ f x y) := fun x hx ↦
    strongConcaveOn_integral hY_conv (fun z ↦ hΦ_scv z x hx) (fun y hy ↦ hint_Φ x hx y hy)
  obtain ⟨pStar, hpStar_vi, -⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (Optimization.nonempty_prodSetLp hX_ne hY_ne)
      (Optimization.isComplete_prodSetLp hX_closed.isComplete hY_closed.isComplete)
      (Optimization.convex_prodSetLp hX_conv hY_conv) hμ (le_max_left μ L)
      (expectedSaddleGrad_strongMonotone hX_conv hY_conv hΦ_sc hΦ_scv hint_Φ hint_gx hint_gy
        hderiv_x hderiv_y)
      (fun _ hp₁ _ hp₂ ↦ expectedSaddleGrad_lip hint_gx hint_gy hLip_p hp₁ hp₂)
  have hpStar_mem : pStar.fst ∈ X ∧ pStar.snd ∈ Y := hpStar_vi.mem
  have hpStar_vi' : GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
      (fun p ↦ ∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂ν)
      (WithLp.toLp 2 (pStar.fst, pStar.snd)) := hpStar_vi
  have hpStar_saddle :
      pStar.fst ∈ X ∧ pStar.snd ∈ Y ∧ IsSaddlePointOn X Y f pStar.fst pStar.snd :=
    (isSaddlePointOn_iff_vi_integral_saddleGradOp hX_conv hY_conv
      (fun y hy ↦ strongConvexOn_zero.mp ((hsc_x y hy).mono hμ.le))
      (fun x hx ↦ strongConcaveOn_zero.mp ((hsc_y x hx).mono hμ.le))
      (hderiv_x pStar.fst hpStar_mem.1 pStar.snd hpStar_mem.2)
      (hderiv_y pStar.fst hpStar_mem.1 pStar.snd hpStar_mem.2)
      (hint_gx pStar.fst hpStar_mem.1 pStar.snd hpStar_mem.2)
      (hint_gy pStar.fst hpStar_mem.1 pStar.snd hpStar_mem.2)).mpr hpStar_vi'
  have hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X) := fun y hy ↦
    bddBelow_of_strongConvexOn_hasFDerivAt hμ (hsc_x y hy) hX_ne.some_mem
      (hderiv_x hX_ne.some hX_ne.some_mem y hy)
  have hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y) := fun x hx ↦
    bddAbove_of_strongConcaveOn_hasFDerivAt hμ (hsc_y x hx) hY_ne.some_mem
      (hderiv_y x hx hY_ne.some hY_ne.some_mem)
  have hminimax : GameTheory.maximinValue X Y f = GameTheory.minimaxValue X Y f :=
    GameTheory.maximinValue_eq_minimaxValue_of_isSaddlePointOn
      hpStar_mem.1 hpStar_mem.2 hpStar_saddle.2.2 hbdd_below hbdd_above
  rw [isPerformativeSaddleEquilibrium_iff_isSaddlePointOn_of_eq hbdd_below hbdd_above hminimax]
  refine ⟨fun ⟨hx, hy, hs⟩ ↦ (isSaddlePointOn_iff_vi_integral_saddleGradOp hX_conv hY_conv
        (fun y hy' ↦ strongConvexOn_zero.mp ((hsc_x y hy').mono hμ.le))
        (fun x hx' ↦ strongConcaveOn_zero.mp ((hsc_y x hx').mono hμ.le))
        (hderiv_x xBar hx yBar hy) (hderiv_y xBar hx yBar hy)
        (hint_gx xBar hx yBar hy) (hint_gy xBar hx yBar hy)).mp ⟨hx, hy, hs⟩, fun hvi ↦ ?_⟩
  have hmem := hvi.mem
  rw [Optimization.mem_prodSetLp_iff, WithLp.toLp_fst, WithLp.toLp_snd] at hmem
  exact (isSaddlePointOn_iff_vi_integral_saddleGradOp hX_conv hY_conv
    (fun y hy' ↦ strongConvexOn_zero.mp ((hsc_x y hy').mono hμ.le))
    (fun x hx' ↦ strongConcaveOn_zero.mp ((hsc_y x hx').mono hμ.le))
    (hderiv_x xBar hmem.1 yBar hmem.2) (hderiv_y xBar hmem.1 yBar hmem.2)
    (hint_gx xBar hmem.1 yBar hmem.2) (hint_gy xBar hmem.1 yBar hmem.2)).mpr hvi

/-- **Wood–Dall'Anese existence and uniqueness of performative saddle equilibria**: on nonempty
closed convex subsets `X, Y` of real Hilbert spaces, if `D` is `ε`-sensitive, `Φ` is `μ`-strongly
convex-`μ`-strongly concave (`0 < μ`), the saddle gradient is `L`-Lipschitz in `(p, z)`, and the
performative contraction threshold `ε * L < μ` holds, then there exists a unique performative
saddle-point equilibrium in `WithLp 2 (E₁ × E₂)`. -/
theorem existsUnique_isPerformativeSaddleEquilibrium_of_stronglyMonotone [PseudoMetricSpace Z]
    {X : Set E₁} {Y : Set E₂} {μ L ε : ℝ} {D : E₁ → Measure Z} [∀ x, IsProbabilityMeasure (D x)]
    {Φ : E₁ → E₂ → Z → ℝ} {gx : E₁ → E₂ → Z → E₁} {gy : E₁ → E₂ → Z → E₂}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hμ : 0 < μ) (hL : 0 ≤ L) (hD : IsEpsilonSensitive D ε)
    (hΦ_sc : ∀ z : Z, ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ Φ x y z))
    (hΦ_scv : ∀ z : Z, ∀ x ∈ X, StrongConcaveOn Y μ (fun y ↦ Φ x y z))
    (hint_Φ : ∀ x₀ ∈ X, ∀ x ∈ X, ∀ y ∈ Y, Integrable (Φ x y) (D x₀))
    (hint_gx : ∀ x₀ ∈ X, ∀ x ∈ X, ∀ y ∈ Y, Integrable (gx x y) (D x₀))
    (hint_gy : ∀ x₀ ∈ X, ∀ x ∈ X, ∀ y ∈ Y, Integrable (gy x y) (D x₀))
    (hderiv_x : ∀ x₀ ∈ X, ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivAt (fun x' ↦ ∫ z, Φ x' y z ∂(D x₀)) (innerSL ℝ (∫ z, gx x y z ∂(D x₀))) x)
    (hderiv_y : ∀ x₀ ∈ X, ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivAt (fun y' ↦ ∫ z, Φ x y' z ∂(D x₀)) (innerSL ℝ (∫ z, gy x y z ∂(D x₀))) y)
    (hLip_p : ∀ z : Z, ∀ p₁ ∈ Optimization.prodSetLp X Y, ∀ p₂ ∈ Optimization.prodSetLp X Y,
      ‖Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₁ -
        Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p₂‖ ≤
        L * ‖p₁ - p₂‖)
    (hLip_z : ∀ p ∈ Optimization.prodSetLp X Y, ∀ z₁ z₂ : Z,
      ‖Optimization.saddleGradOp (fun x y ↦ gx x y z₁) (fun x y ↦ gy x y z₁) p -
        Optimization.saddleGradOp (fun x y ↦ gx x y z₂) (fun x y ↦ gy x y z₂) p‖ ≤
        L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (hcontract : ε * L < μ) :
    ∃! p : WithLp 2 (E₁ × E₂), IsPerformativeSaddleEquilibrium X Y D Φ p.fst p.snd := by
  let K : Set (WithLp 2 (E₁ × E₂)) := Optimization.prodSetLp X Y
  let G : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) :=
    fun q p ↦
      ∫ z, Optimization.saddleGradOp (fun x y ↦ gx x y z) (fun x y ↦ gy x y z) p ∂(D q.fst)
  have hstrong_G : ∀ q ∈ K, GameTheory.IsStronglyMonotoneOperatorOn K μ (G q) := fun q hq ↦
    expectedSaddleGrad_strongMonotone hX_conv hY_conv hΦ_sc hΦ_scv
      (hint_Φ q.fst hq.1) (hint_gx q.fst hq.1) (hint_gy q.fst hq.1)
      (hderiv_x q.fst hq.1) (hderiv_y q.fst hq.1)
  have hLip_G : ∀ q ∈ K, ∀ p₁ ∈ K, ∀ p₂ ∈ K, ‖G q p₁ - G q p₂‖ ≤ max μ L * ‖p₁ - p₂‖ :=
    fun q hq _ hp₁ _ hp₂ ↦
      expectedSaddleGrad_lip (hint_gx q.fst hq.1) (hint_gy q.fst hq.1) hLip_p hp₁ hp₂
  have hex : ∀ q : ↥K, ∃! p, GameTheory.IsVariationalInequalitySol K (G q.val) p := fun q ↦
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (Optimization.nonempty_prodSetLp hX_ne hY_ne)
      (Optimization.isComplete_prodSetLp hX_closed.isComplete hY_closed.isComplete)
      (Optimization.convex_prodSetLp hX_conv hY_conv) hμ (le_max_left μ L)
          (hstrong_G q.val q.property)
      (hLip_G q.val q.property)
  let BR : ↥K → ↥K := fun q ↦ ⟨(hex q).choose, (hex q).choose_spec.1.mem⟩
  have hBR_vi : ∀ q : ↥K, GameTheory.IsVariationalInequalitySol K (G q.val) (BR q).val :=
    fun q ↦ (hex q).choose_spec.1
  let c : ℝ≥0 := ⟨ε * L / μ, div_nonneg (mul_nonneg hD.nonneg hL) hμ.le⟩
  have hBR_lip : LipschitzWith c BR := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro q₁ q₂
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have hdafer := GameTheory.norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone
      hμ (hBR_vi q₁) (hBR_vi q₂) (hstrong_G q₁.val q₁.property)
    have hbr2_mem : (BR q₂).val ∈ K := (BR q₂).property
    have hshift : ‖G q₁.val (BR q₂).val - G q₂.val (BR q₂).val‖ ≤ (ε * L) * ‖q₁.val - q₂.val‖ := by
      have hint1 := integrable_toLp_prod
          (hint_gx q₁.val.fst q₁.property.1 _ hbr2_mem.1 _ hbr2_mem.2)
        (hint_gy q₁.val.fst q₁.property.1 _ hbr2_mem.1 _ hbr2_mem.2).neg
      have hint2 := integrable_toLp_prod
          (hint_gx q₂.val.fst q₂.property.1 _ hbr2_mem.1 _ hbr2_mem.2)
        (hint_gy q₂.val.fst q₂.property.1 _ hbr2_mem.1 _ hbr2_mem.2).neg
      have hkr := norm_integral_saddleGradOp_sub_le_of_isEpsilonSensitive hD hL
        (hLip_z (BR q₂).val hbr2_mem) hd hint1 hint2
      have hdist : dist q₁.val.fst q₂.val.fst ≤ ‖q₁.val - q₂.val‖ := by
        simpa only [dist_eq_norm] using WithLp.dist_fst_le q₁.val q₂.val
      calc ‖G q₁.val (BR q₂).val - G q₂.val (BR q₂).val‖ ≤ L * ε * dist q₁.val.fst q₂.val.fst := hkr
        _ ≤ L * ε * ‖q₁.val - q₂.val‖ := mul_le_mul_of_nonneg_left hdist (mul_nonneg hL hD.nonneg)
        _ = (ε * L) * ‖q₁.val - q₂.val‖ := by ring
    calc ‖(BR q₁).val - (BR q₂).val‖ ≤ ‖G q₁.val (BR q₂).val - G q₂.val (BR q₂).val‖ / μ := hdafer
      _ ≤ ((ε * L) * ‖q₁.val - q₂.val‖) / μ := div_le_div_of_nonneg_right hshift hμ.le
      _ = (c : ℝ) * ‖q₁.val - q₂.val‖ := by
          change (ε * L * ‖q₁.val - q₂.val‖) / μ = (ε * L / μ) * ‖q₁.val - q₂.val‖; ring
  have hcomp_K : CompleteSpace ↥K :=
    (Optimization.isComplete_prodSetLp hX_closed.isComplete hY_closed.isComplete).completeSpace_coe
  let q₀ : ↥K := ⟨(Optimization.nonempty_prodSetLp hX_ne hY_ne).some,
    (Optimization.nonempty_prodSetLp hX_ne hY_ne).some_mem⟩
  have hcontract_BR : ContractingWith c BR := ⟨(div_lt_one hμ).mpr hcontract, hBR_lip⟩
  obtain ⟨pBar, hfix, -, -⟩ := hcontract_BR.exists_fixedPoint q₀ (edist_ne_top q₀ (BR q₀))
  have hpBar_vi : GameTheory.IsVariationalInequalitySol K (G pBar.val)
      (WithLp.toLp 2 (pBar.val.fst, pBar.val.snd)) := by
    have hpBar_eq : WithLp.toLp 2 (pBar.val.fst, pBar.val.snd) = pBar.val := rfl
    rw [hpBar_eq]
    nth_rw 2 [← hfix.eq]
    exact hBR_vi pBar
  have hpBar_eqm : IsPerformativeSaddleEquilibrium X Y D Φ pBar.val.fst pBar.val.snd :=
    (isPerformativeSaddleEquilibrium_iff_vi_of_stronglyMonotone
      hX_ne hX_closed hX_conv hY_ne hY_closed hY_conv hμ hΦ_sc hΦ_scv
      (hint_Φ pBar.val.fst pBar.property.1) (hint_gx pBar.val.fst pBar.property.1)
      (hint_gy pBar.val.fst pBar.property.1) (hderiv_x pBar.val.fst pBar.property.1)
      (hderiv_y pBar.val.fst pBar.property.1) hLip_p).mpr hpBar_vi
  refine ⟨pBar.val, hpBar_eqm, fun pAlt hpAlt ↦ ?_⟩
  have hpAlt_mem : pAlt ∈ K := ⟨hpAlt.1, hpAlt.2.1⟩
  have hpAlt_vi : GameTheory.IsVariationalInequalitySol K (G pAlt) pAlt :=
    (isPerformativeSaddleEquilibrium_iff_vi_of_stronglyMonotone
      hX_ne hX_closed hX_conv hY_ne hY_closed hY_conv hμ hΦ_sc hΦ_scv
      (hint_Φ pAlt.fst hpAlt_mem.1) (hint_gx pAlt.fst hpAlt_mem.1)
      (hint_gy pAlt.fst hpAlt_mem.1) (hderiv_x pAlt.fst hpAlt_mem.1)
      (hderiv_y pAlt.fst hpAlt_mem.1) hLip_p).mp hpAlt
  have : Nonempty ↥K := ⟨q₀⟩
  have hpAlt_fix : Function.IsFixedPt BR ⟨pAlt, hpAlt_mem⟩ :=
    Subtype.ext ((hex ⟨pAlt, hpAlt_mem⟩).choose_spec.2 pAlt hpAlt_vi).symm
  exact congrArg Subtype.val
    ((hcontract_BR.fixedPoint_unique hpAlt_fix).trans (hcontract_BR.fixedPoint_unique hfix).symm)

end HilbertEquiv

/-- **Wood–Dall'Anese compact-convex existence without strong convexity-concavity**
(Wood–Dall'Anese 2023, Theorem 2.5): in finite-dimensional real normed spaces, on nonempty
compact convex sets `X, Y` with compact pseudometric Borel space `Z`, if `D` is `1`-Wasserstein
continuous on `X`, `Φ` is jointly continuous on `X ×ˢ Y ×ˢ Set.univ`, and the expected payoff
`(x, y) ↦ ∫ z, Φ x y z ∂(D x₀)` is convex in `x` and concave in `y` for each `x₀ ∈ X`, then at
least one performative saddle-point equilibrium exists. -/
theorem exists_isPerformativeSaddleEquilibrium_of_compact_convex {E₁ E₂ Z : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    {X : Set E₁} {Y : Set E₂} {D : E₁ → Measure Z} [∀ x, IsProbabilityMeasure (D x)]
    {Φ : E₁ → E₂ → Z → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hD_cont : ∀ x₀ ∈ X, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, dist x x₀ < δ →
      TauCeti.wassersteinEDist 1 (D x) (D x₀) < ENNReal.ofReal ε)
    (hΦ_cont : ContinuousOn (fun q : E₁ × E₂ × Z ↦ Φ q.1 q.2.1 q.2.2) (X ×ˢ Y ×ˢ Set.univ))
    (hconv : ∀ x₀ ∈ X, ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ ∫ z, Φ x y z ∂(D x₀)))
    (hconc : ∀ x₀ ∈ X, ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ ∫ z, Φ x y z ∂(D x₀))) :
    ∃ xBar ∈ X, ∃ yBar ∈ Y, IsPerformativeSaddleEquilibrium X Y D Φ xBar yBar := by
  have hΦ_uncurry : ContinuousOn (Function.uncurry (fun p : E₁ × E₂ ↦ Φ p.1 p.2))
      ((X ×ˢ Y) ×ˢ Set.univ) :=
    hΦ_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousOn
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨hx, hy⟩, hz⟩ ↦ ⟨hx, hy, hz⟩
  have hjoint : ContinuousOn (fun r : E₁ × (E₁ × E₂) ↦ ∫ z, Φ r.2.1 r.2.2 z ∂(D r.1))
      (X ×ˢ (X ×ˢ Y)) :=
    continuousOn_integral_of_wassersteinEDist_continuous hD_cont hΦ_uncurry
  have hcont : ∀ x₀ ∈ X, ContinuousOn (fun p : E₁ × E₂ ↦ ∫ z, Φ p.1 p.2 z ∂(D x₀)) (X ×ˢ Y) :=
    fun x₀ hx₀ ↦ hjoint.comp (continuous_const.prodMk continuous_id).continuousOn
      fun p hp ↦ ⟨hx₀, hp⟩
  let F : E₁ × E₂ → Set (E₁ × E₂) := fun p ↦
    {q ∈ X ×ˢ Y | IsSaddlePointOn X Y (fun u v ↦ ∫ z, Φ u v z ∂(D p.1)) q.1 q.2}
  have hF_ne : ∀ p ∈ X ×ˢ Y, (F p).Nonempty := by
    rintro ⟨x₀, y₀⟩ ⟨hx₀, _⟩
    obtain ⟨x, hx, y, hy, hs⟩ := GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn
      hX_ne hX_comp hY_ne hY_comp (show ContinuousOn (Function.uncurry
        (fun u v ↦ ∫ z, Φ u v z ∂(D x₀))) (X ×ˢ Y) from hcont x₀ hx₀)
      (fun y hy ↦ (hconv x₀ hx₀ y hy).quasiconvexOn)
      (fun x hx ↦ (hconc x₀ hx₀ x hx).quasiconcaveOn)
    exact ⟨(x, y), ⟨hx, hy⟩, hs⟩
  have hF_conv : ∀ p ∈ X ×ˢ Y, Convex ℝ (F p) := by
    rintro ⟨x₀, y₀⟩ ⟨hx₀, _⟩ ⟨x₁, y₁⟩ ⟨⟨hx₁, hy₁⟩, hs₁⟩ ⟨x₂, y₂⟩ ⟨⟨hx₂, hy₂⟩, hs₂⟩
      a b ha hb hab
    refine ⟨⟨hX_conv hx₁ hx₂ ha hb hab, hY_conv hy₁ hy₂ ha hb hab⟩, fun x hx y hy ↦ ?_⟩
    let f : E₁ → E₂ → ℝ := fun u v ↦ ∫ z, Φ u v z ∂(D x₀)
    have hval := GameTheory.isSaddlePointOn_value_eq hx₁ hy₁ hx₂ hy₂ hs₁ hs₂
    have hf1y := hs₁ x₁ hx₁ y hy
    have hf2y := (hs₂ x₂ hx₂ y hy).trans hval.symm.le
    have hfx1 := hs₁ x hx y₁ hy₁
    have hfx2 := hval.le.trans (hs₂ x hx y₂ hy₂)
    have hc1 : f (a • x₁ + b • x₂) y ≤ a * f x₁ y + b * f x₂ y := by
      simpa only [smul_eq_mul] using (hconv x₀ hx₀ y hy).2 hx₁ hx₂ ha hb hab
    have hc2 : a * f x y₁ + b * f x y₂ ≤ f x (a • y₁ + b • y₂) := by
      simpa only [smul_eq_mul] using (hconc x₀ hx₀ x hx).2 hy₁ hy₂ ha hb hab
    have hlhs : a * f x₁ y + b * f x₂ y ≤ f x₁ y₁ := by
      calc a * f x₁ y + b * f x₂ y ≤ a * f x₁ y₁ + b * f x₁ y₁ := by gcongr
        _ = f x₁ y₁ := by rw [← add_mul, hab, one_mul]
    have hrhs : f x₁ y₁ ≤ a * f x y₁ + b * f x y₂ := by
      calc f x₁ y₁ = a * f x₁ y₁ + b * f x₁ y₁ := by rw [← add_mul, hab, one_mul]
        _ ≤ a * f x y₁ + b * f x y₂ := by gcongr
    exact hc1.trans (hlhs.trans (hrhs.trans hc2))
  have hF_closed : GameTheory.HasClosedGraphOn (X ×ˢ Y) (X ×ˢ Y) F := by
    rw [GameTheory.hasClosedGraphOn_iff]
    rw [show {r : ↥(X ×ˢ Y) × ↥(X ×ˢ Y) | (r.2 : E₁ × E₂) ∈ F (r.1 : E₁ × E₂)} =
        ⋂ uv : ↥(X ×ˢ Y), {r : ↥(X ×ˢ Y) × ↥(X ×ˢ Y) |
          (∫ z, Φ r.2.val.1 uv.val.2 z ∂(D r.1.val.1)) ≤
              (∫ z, Φ uv.val.1 r.2.val.2 z ∂(D r.1.val.1))} by
      ext ⟨p, q⟩
      simp only [F, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall, Set.mem_prod]
      exact ⟨fun ⟨_, hs⟩ u v huv ↦ hs u huv.1 v huv.2,
        fun h ↦ ⟨q.property, fun u hu v hv ↦ h u v ⟨hu, hv⟩⟩⟩]
    refine isClosed_iInter fun ⟨⟨u, v⟩, hu, hv⟩ ↦ isClosed_le ?_ ?_
    · have hmap : Continuous (fun r : ↥(X ×ˢ Y) × ↥(X ×ˢ Y) ↦ (r.1.val.1, (r.2.val.1, v))) :=
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
          ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
            continuous_const)
      exact continuousOn_univ.mp
        (hjoint.comp hmap.continuousOn fun r _ ↦ ⟨r.1.property.1, r.2.property.1, hv⟩)
    · have hmap : Continuous (fun r : ↥(X ×ˢ Y) × ↥(X ×ˢ Y) ↦ (r.1.val.1, (u, r.2.val.2))) :=
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
          (continuous_const.prodMk
            (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)))
      exact continuousOn_univ.mp
        (hjoint.comp hmap.continuousOn fun r _ ↦ ⟨r.1.property.1, hu, r.2.property.2⟩)
  have hF_sub : ∀ p ∈ X ×ˢ Y, F p ⊆ X ×ˢ Y := fun _ _ _ hq ↦ hq.1
  obtain ⟨⟨xBar, yBar⟩, ⟨hxBar, hyBar⟩, hfix⟩ := GameTheory.kakutani_fixed_point
    (hX_ne.prod hY_ne) (hX_comp.prod hY_comp) (hX_conv.prod hY_conv)
    hF_sub hF_ne hF_conv hF_closed
  exact ⟨xBar, hxBar, yBar, hyBar, (isPerformativeSaddleEquilibrium_iff_isSaddlePointOn
    hX_ne hX_comp hY_ne hY_comp
    (fun y hy ↦ (hcont xBar hxBar).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hx ↦ ⟨hx, hy⟩) (hconv xBar hxBar)
    (fun x hx ↦ (hcont xBar hxBar).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨hx, hy⟩) (hconc xBar hxBar)).mpr ⟨hxBar, hyBar, hfix.2⟩⟩

end PerformativeSaddleEquilibrium

end Performative
