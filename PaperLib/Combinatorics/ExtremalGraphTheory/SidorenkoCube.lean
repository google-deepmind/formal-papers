/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
import TauCeti.Combinatorics.DenseGraphLimits.Applications
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Sidorenko's Inequality for the 3-Dimensional Hypercube

This module establishes Sidorenko's inequality for the 3-dimensional hypercube $Q_3$
(`SimpleGraph.hypercubeGraph 3`), both in the analytic graphon formulation and for finite simple
graphs, extending `TauCeti.DenseGraphLimits.sidorenko_cycleGraph_four`.

Hatami (2010) proved Sidorenko's conjecture for all hypercubes $Q_d$; for the 3-cube $Q_3$ an
elementary Cauchy--Schwarz argument (following Sidorenko and Zhao) proceeds in three steps by
viewing $Q_3$ as the Cartesian product $C_4 \square K_2$:
1. The $4$-cycle density satisfies $t(C_4, W) \ge t(K_2, W)^4$
   (`TauCeti.DenseGraphLimits.sidorenko_cycleGraph_four`).
2. Writing $t(C_4, W) = \int m(w)\, g(w)\, d\nu(w)$ on pairs $w = (x, y)$ with edge weight
   $m(w) = W(x, y)$ and $g(w) = \int m(z)\, K(z, w)\, d\nu(z)$ where
   $K((x, y), (u, v)) = W(x, u) W(y, v)$, a weighted Cauchy--Schwarz inequality yields
   $t(C_4, W)^2 \le t(K_2, W) \int m(w)\, g(w)^2\, d\nu(w)$.
3. Swapping integrals rewrites $\int m(w)\, g(w)^2\, d\nu(w)$ as
   $\int m(q_1) m(q_2)\, h(q_1, q_2)\, d(\nu \otimes \nu)$, and a second weighted Cauchy--Schwarz
   inequality produces $t(K_2, W)^2 \cdot t(Q_3, W)$.

Combining the three bounds yields $t(Q_3, W) \ge t(K_2, W)^{12}$. Evaluating on the step graphon
`finiteGraphGraphon` of an arbitrary finite simple graph yields the finite homomorphism-density
and homomorphism-count corollaries.

## Main declarations

* `TauCeti.DenseGraphLimits.sidorenko_hypercubeGraph_three` — Sidorenko's inequality
  `t(K₂, W) ^ 12 ≤ t(Q₃, W)` for every graphon `W`.
* `TauCeti.DenseGraphLimits.homDensityFin_hypercubeGraph_three_ge` — finite-graph homomorphism
  density version `t(K₂, G) ^ 12 ≤ t(Q₃, G)`.
* `SimpleGraph.sidorenko_hypercubeGraph_three` — explicit cardinality ratio bound
  `(2 * G.edgeFinset.card) ^ 12 ≤ |V| ^ 16 * |Hom(Q₃, G)|` for every finite simple graph `G`.

## Source correspondence

* `TauCeti.DenseGraphLimits.sidorenko_hypercubeGraph_three` ↔ `thm:sidorenko-cube-graphon`
* `TauCeti.DenseGraphLimits.homDensityFin_hypercubeGraph_three_ge` ↔ `cor:sidorenko-cube-finite`
* `SimpleGraph.sidorenko_hypercubeGraph_three` ↔ `cor:sidorenko-cube-count`

## References

* H. Hatami, "Graph norms and Sidorenko's conjecture", *Israel Journal of Mathematics* 175
  (2010), 125–150.
* A. Sidorenko, "A correlation inequality for bipartite graphs", *Graphs and Combinatorics* 9
  (1993), 201–204.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press (2023).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace DenseGraphLimits

private theorem unit_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

/-! ### Weighted Cauchy--Schwarz inequality on probability spaces -/

private theorem sq_integral_mul_le_integral_mul_integral_mul_sq
    {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {w f : X → ℝ} (hw : Integrable w ρ) (hwf : Integrable (fun x ↦ w x * f x) ρ)
    (hwf2 : Integrable (fun x ↦ w x * f x ^ 2) ρ) (hw_nonneg : ∀ x, 0 ≤ w x) :
    (∫ x, w x * f x ∂ρ) ^ 2 ≤ (∫ x, w x ∂ρ) * (∫ x, w x * f x ^ 2 ∂ρ) := by
  have h1 : Integrable (fun p : X × X ↦ (w p.1 * f p.1 ^ 2) * w p.2) (ρ.prod ρ) :=
    hwf2.mul_prod hw
  have h2 : Integrable (fun p : X × X ↦ w p.1 * (w p.2 * f p.2 ^ 2)) (ρ.prod ρ) :=
    hw.mul_prod hwf2
  have h12 : Integrable (fun p : X × X ↦
      (w p.1 * f p.1 ^ 2) * w p.2 + w p.1 * (w p.2 * f p.2 ^ 2)) (ρ.prod ρ) := h1.add h2
  have h3 : Integrable (fun p : X × X ↦ (2 : ℝ) * ((w p.1 * f p.1) * (w p.2 * f p.2)))
      (ρ.prod ρ) := (hwf.mul_prod hwf).const_mul 2
  have hnonneg :
      0 ≤ ∫ p : X × X, w p.1 * w p.2 * (f p.1 - f p.2) ^ 2 ∂(ρ.prod ρ) :=
    integral_nonneg fun p ↦
      mul_nonneg (mul_nonneg (hw_nonneg p.1) (hw_nonneg p.2)) (sq_nonneg _)
  have heq :
      (fun p : X × X ↦ w p.1 * w p.2 * (f p.1 - f p.2) ^ 2) =
        fun p ↦ ((w p.1 * f p.1 ^ 2) * w p.2 + w p.1 * (w p.2 * f p.2 ^ 2)) -
          2 * ((w p.1 * f p.1) * (w p.2 * f p.2)) := by
    funext p
    ring
  rw [heq, integral_sub h12 h3, integral_add h1 h2, integral_const_mul,
    integral_prod_mul (fun x ↦ w x * f x ^ 2) w,
    integral_prod_mul w (fun x ↦ w x * f x ^ 2),
    integral_prod_mul (fun x ↦ w x * f x) (fun x ↦ w x * f x)] at hnonneg
  nlinarith

/-! ### Coordinate transports for $C_4$ and $Q_3$ -/

private def swapMidEquiv (Ω : Type*) [MeasurableSpace Ω] :
    (Ω × Ω) × (Ω × Ω) ≃ᵐ (Ω × Ω) × (Ω × Ω) :=
  ((MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl Ω).prodCongr MeasurableEquiv.prodAssoc.symm)).trans
    ((MeasurableEquiv.refl Ω).prodCongr MeasurableEquiv.prodComm)).trans
  MeasurableEquiv.prodAssoc.symm

private theorem swapMidEquiv_apply {Ω : Type*} [MeasurableSpace Ω]
    (p : (Ω × Ω) × (Ω × Ω)) :
    swapMidEquiv Ω p = ((p.1.1, p.2.2), (p.1.2, p.2.1)) := rfl

private theorem measurePreserving_swapMidEquiv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] :
    MeasurePreserving (swapMidEquiv Ω)
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Ω) (β := Ω) (γ := Ω × Ω))
      ((μ.prod μ).prod (μ.prod μ)) (μ.prod (μ.prod (μ.prod μ))) :=
    measurePreserving_prodAssoc μ μ (μ.prod μ)
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl Ω).prodCongr
        (MeasurableEquiv.prodAssoc (α := Ω) (β := Ω) (γ := Ω)).symm)
      (μ.prod (μ.prod (μ.prod μ))) (μ.prod ((μ.prod μ).prod μ)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ μ μ).symm
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl Ω).prodCongr (MeasurableEquiv.prodComm (α := Ω × Ω) (β := Ω)))
      (μ.prod ((μ.prod μ).prod μ)) (μ.prod (μ.prod (μ.prod μ))) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := μ))
  have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Ω) (β := Ω) (γ := Ω × Ω)).symm
      (μ.prod (μ.prod (μ.prod μ))) ((μ.prod μ).prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ (μ.prod μ)).symm
  exact h4.comp (h3.comp (h2.comp h1))

/-- Explicit vertex bijection between `Fin 3 → Bool` and `(Fin 4) × (Fin 2)` using the Gray-code
order of the 4-cycle on the first two coordinates and the third coordinate as the fiber. -/
private def cubeVertexToSigma (b : Fin 3 → Bool) : Σ _ : Fin 4, Fin 2 :=
  ⟨match b 0, b 1 with
   | false, false => 0
   | false, true => 1
   | true, true => 2
   | true, false => 3,
   if b 2 then 1 else 0⟩

private def sigmaToCubeVertex (s : Σ _ : Fin 4, Fin 2) : Fin 3 → Bool :=
  match s.1 with
  | ⟨0, _⟩ => ![false, false, decide (s.2 = 1)]
  | ⟨1, _⟩ => ![false, true, decide (s.2 = 1)]
  | ⟨2, _⟩ => ![true, true, decide (s.2 = 1)]
  | ⟨3, _⟩ => ![true, false, decide (s.2 = 1)]

private def cubeVertexEquiv : (Fin 3 → Bool) ≃ Σ _ : Fin 4, Fin 2 where
  toFun := cubeVertexToSigma
  invFun := sigmaToCubeVertex
  left_inv := by decide
  right_inv := by decide

private def cubeCoordEquiv (Ω : Type*) [MeasurableSpace Ω] :
    ((Fin 3 → Bool) → Ω) ≃ᵐ ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)) :=
  (((MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin 4, Fin 2 ↦ Ω) cubeVertexEquiv).trans
      (MeasurableEquiv.piCurry (fun (_ : Fin 4) (_ : Fin 2) ↦ Ω))).trans
    (MeasurableEquiv.piCongrRight (fun _ : Fin 4 ↦ MeasurableEquiv.finTwoArrow))).trans
  (finFourArrowPairPair (β := Ω × Ω))

private theorem measurePreserving_cubeCoordEquiv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] :
    MeasurePreserving (cubeCoordEquiv Ω)
      (Measure.pi fun _ : Fin 3 → Bool ↦ μ)
      (((μ.prod μ).prod (μ.prod μ)).prod ((μ.prod μ).prod (μ.prod μ))) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Σ _ : Fin 4, Fin 2 ↦ Ω) cubeVertexEquiv)
      (Measure.pi fun _ : Fin 3 → Bool ↦ μ)
      (Measure.pi fun _ : Σ _ : Fin 4, Fin 2 ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Σ _ : Fin 4, Fin 2 ↦ μ) cubeVertexEquiv
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (_ : Fin 4) (_ : Fin 2) ↦ Ω))
      (Measure.pi fun _ : Σ _ : Fin 4, Fin 2 ↦ μ)
      (Measure.pi fun _ : Fin 4 ↦ Measure.pi fun _ : Fin 2 ↦ μ) :=
    measurePreserving_piCurry (fun (_ : Fin 4) (_ : Fin 2) ↦ μ)
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrRight (fun _ : Fin 4 ↦ MeasurableEquiv.finTwoArrow (α := Ω)))
      (Measure.pi fun _ : Fin 4 ↦ Measure.pi fun _ : Fin 2 ↦ μ)
      (Measure.pi fun _ : Fin 4 ↦ μ.prod μ) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_finTwoArrow μ
  have h4 : MeasurePreserving (finFourArrowPairPair (β := Ω × Ω))
      (Measure.pi fun _ : Fin 4 ↦ μ.prod μ)
      (((μ.prod μ).prod (μ.prod μ)).prod ((μ.prod μ).prod (μ.prod μ))) :=
    measurePreserving_finFourArrowPairPair fun _ ↦ μ.prod μ
  exact h4.comp (h3.comp (h2.comp h1))

private theorem cubeCoordEquiv_symm_apply {Ω : Type*} [MeasurableSpace Ω]
    (p : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω))) (b : Fin 3 → Bool) :
    (cubeCoordEquiv Ω).symm p b =
      match (cubeVertexEquiv b).1, (cubeVertexEquiv b).2 with
      | ⟨0, _⟩, ⟨0, _⟩ => p.1.1.1
      | ⟨0, _⟩, ⟨1, _⟩ => p.1.1.2
      | ⟨1, _⟩, ⟨0, _⟩ => p.2.1.1
      | ⟨1, _⟩, ⟨1, _⟩ => p.2.1.2
      | ⟨2, _⟩, ⟨0, _⟩ => p.1.2.1
      | ⟨2, _⟩, ⟨1, _⟩ => p.1.2.2
      | ⟨3, _⟩, ⟨0, _⟩ => p.2.2.1
      | ⟨3, _⟩, ⟨1, _⟩ => p.2.2.2 := by
  have hstep :
      (cubeCoordEquiv Ω).symm p b =
        MeasurableEquiv.finTwoArrow.symm
          (finFourArrowPairPair.symm p (cubeVertexEquiv b).1) (cubeVertexEquiv b).2 := by
    change (Equiv.piCongrLeft (fun _ : Σ _ : Fin 4, Fin 2 ↦ Ω) cubeVertexEquiv).symm
        (Sigma.uncurry fun i ↦ MeasurableEquiv.finTwoArrow.symm (finFourArrowPairPair.symm p i))
        b = _
    rw [Equiv.piCongrLeft_symm_apply]
    rfl
  rw [hstep, finFourArrowPairPair_symm_apply]
  rcases cubeVertexEquiv b with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  interval_cases i <;> interval_cases j <;>
    simp [MeasurableEquiv.finTwoArrow_symm_apply]

/-! ### Explicit edge list of `SimpleGraph.hypercubeGraph 3` -/

private def v000 : Fin 3 → Bool := ![false, false, false]

private def v001 : Fin 3 → Bool := ![false, false, true]

private def v010 : Fin 3 → Bool := ![false, true, false]

private def v011 : Fin 3 → Bool := ![false, true, true]

private def v110 : Fin 3 → Bool := ![true, true, false]

private def v111 : Fin 3 → Bool := ![true, true, true]

private def v100 : Fin 3 → Bool := ![true, false, false]

private def v101 : Fin 3 → Bool := ![true, false, true]

private def cubeThreeEdgeList : List (Sym2 (Fin 3 → Bool)) :=
  [s(v000, v001), s(v110, v111), s(v010, v011), s(v100, v101),
   s(v000, v010), s(v001, v011), s(v110, v010), s(v111, v011),
   s(v000, v100), s(v001, v101), s(v110, v100), s(v111, v101)]

private theorem cubeThreeEdgeList_nodup : cubeThreeEdgeList.Nodup := by decide

private theorem hypercubeGraph_three_edgeFinset_eq :
    (SimpleGraph.hypercubeGraph 3).edgeFinset = cubeThreeEdgeList.toFinset := by
  decide

/-! ### Graphon kernels and Cauchy--Schwarz chain for $Q_3$ -/

section GraphonSidorenko

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def pairEdge (W : Graphon Ω μ) (z : Ω × Ω) : ℝ :=
  W z.1 z.2

private def pairStep (W : Graphon Ω μ) (z w : Ω × Ω) : ℝ :=
  W z.1 w.1 * W z.2 w.2

private def pairDeg (W : Graphon Ω μ) (w : Ω × Ω) : ℝ :=
  ∫ z, pairEdge W z * pairStep W z w ∂(μ.prod μ)

private def pairCodeg (W : Graphon Ω μ) (q : (Ω × Ω) × (Ω × Ω)) : ℝ :=
  ∫ w, pairEdge W w * pairStep W q.1 w * pairStep W q.2 w ∂(μ.prod μ)

private theorem pairEdge_nonneg (W : Graphon Ω μ) (z : Ω × Ω) : 0 ≤ pairEdge W z :=
  W.nonneg z.1 z.2

private theorem pairEdge_le_one (W : Graphon Ω μ) (z : Ω × Ω) : pairEdge W z ≤ 1 :=
  W.le_one z.1 z.2

private theorem measurable_pairEdge (W : Graphon Ω μ) : Measurable (pairEdge W) :=
  W.measurable

private theorem pairStep_nonneg (W : Graphon Ω μ) (z w : Ω × Ω) : 0 ≤ pairStep W z w :=
  mul_nonneg (W.nonneg _ _) (W.nonneg _ _)

private theorem pairStep_le_one (W : Graphon Ω μ) (z w : Ω × Ω) : pairStep W z w ≤ 1 :=
  unit_mul_le_one (W.le_one _ _) (W.nonneg _ _) (W.le_one _ _)

private theorem measurable_pairStep (W : Graphon Ω μ) :
    Measurable (fun p : (Ω × Ω) × (Ω × Ω) ↦ pairStep W p.1 p.2) := by
  have h1 : Measurable (fun p : (Ω × Ω) × (Ω × Ω) ↦ W p.1.1 p.2.1) :=
    W.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : (Ω × Ω) × (Ω × Ω) ↦ W p.1.2 p.2.2) :=
    W.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  exact h1.mul h2

private theorem integrable_of_measurable_unit {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsProbabilityMeasure ρ] {f : X → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (h0 x)]
    exact h1 x)

private theorem measurable_pairDeg (W : Graphon Ω μ) : Measurable (pairDeg W) := by
  have h : Measurable (fun p : (Ω × Ω) × (Ω × Ω) ↦ pairEdge W p.1 * pairStep W p.1 p.2) :=
    ((measurable_pairEdge W).comp measurable_fst).mul (measurable_pairStep W)
  exact h.stronglyMeasurable.integral_prod_left.measurable

private theorem pairDeg_nonneg (W : Graphon Ω μ) (w : Ω × Ω) : 0 ≤ pairDeg W w :=
  integral_nonneg fun z ↦ mul_nonneg (pairEdge_nonneg W z) (pairStep_nonneg W z w)

private theorem pairDeg_le_one (W : Graphon Ω μ) (w : Ω × Ω) : pairDeg W w ≤ 1 := by
  calc
    pairDeg W w ≤ ∫ _ : Ω × Ω, (1 : ℝ) ∂(μ.prod μ) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦
        mul_nonneg (pairEdge_nonneg W z) (pairStep_nonneg W z w)) (integrable_const 1)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      exact unit_mul_le_one (pairEdge_le_one W z) (pairStep_nonneg W z w) (pairStep_le_one W z w)
    _ = 1 := by simp

private theorem measurable_pairCodeg (W : Graphon Ω μ) : Measurable (pairCodeg W) := by
  have h1 : Measurable (fun p : ((Ω × Ω) × (Ω × Ω)) × (Ω × Ω) ↦ pairEdge W p.2) :=
    (measurable_pairEdge W).comp measurable_snd
  have h2 : Measurable (fun p : ((Ω × Ω) × (Ω × Ω)) × (Ω × Ω) ↦ pairStep W p.1.1 p.2) :=
    (measurable_pairStep W).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h3 : Measurable (fun p : ((Ω × Ω) × (Ω × Ω)) × (Ω × Ω) ↦ pairStep W p.1.2 p.2) :=
    (measurable_pairStep W).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact ((h1.mul h2).mul h3).stronglyMeasurable.integral_prod_right.measurable

private theorem pairCodeg_nonneg (W : Graphon Ω μ) (q : (Ω × Ω) × (Ω × Ω)) :
    0 ≤ pairCodeg W q :=
  integral_nonneg fun w ↦
    mul_nonneg (mul_nonneg (pairEdge_nonneg W w) (pairStep_nonneg W q.1 w))
      (pairStep_nonneg W q.2 w)

private theorem pairCodeg_le_one (W : Graphon Ω μ) (q : (Ω × Ω) × (Ω × Ω)) :
    pairCodeg W q ≤ 1 := by
  calc
    pairCodeg W q ≤ ∫ _ : Ω × Ω, (1 : ℝ) ∂(μ.prod μ) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w ↦
        mul_nonneg (mul_nonneg (pairEdge_nonneg W w) (pairStep_nonneg W q.1 w))
          (pairStep_nonneg W q.2 w)) (integrable_const 1)
        (Filter.Eventually.of_forall fun w ↦ ?_)
      exact unit_mul_le_one
        (unit_mul_le_one (pairEdge_le_one W w) (pairStep_nonneg W q.1 w) (pairStep_le_one W q.1 w))
        (pairStep_nonneg W q.2 w) (pairStep_le_one W q.2 w)
    _ = 1 := by simp

private theorem integral_pairEdge_eq (W : Graphon Ω μ) :
    ∫ z, pairEdge W z ∂(μ.prod μ) = homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  rw [homDensity_top_fin_two]
  rfl

private theorem integral_pairEdge_mul_pairDeg_eq_cycleGraph_four (W : Graphon Ω μ) :
    ∫ w, pairEdge W w * pairDeg W w ∂(μ.prod μ) =
      homDensity (SimpleGraph.cycleGraph 4) W := by
  have hint : Integrable
      (fun p : (Ω × Ω) × (Ω × Ω) ↦ pairEdge W p.1 * (pairEdge W p.2 * pairStep W p.2 p.1))
      ((μ.prod μ).prod (μ.prod μ)) := by
    refine integrable_of_measurable_unit ?_
      (fun p ↦ mul_nonneg (pairEdge_nonneg W p.1)
        (mul_nonneg (pairEdge_nonneg W p.2) (pairStep_nonneg W p.2 p.1)))
      (fun p ↦ unit_mul_le_one (pairEdge_le_one W p.1)
        (mul_nonneg (pairEdge_nonneg W p.2) (pairStep_nonneg W p.2 p.1))
        (unit_mul_le_one (pairEdge_le_one W p.2) (pairStep_nonneg W p.2 p.1)
          (pairStep_le_one W p.2 p.1)))
    have hm1 : Measurable (fun p : (Ω × Ω) × (Ω × Ω) ↦ pairEdge W p.1) :=
      (measurable_pairEdge W).comp measurable_fst
    have hm2 : Measurable (fun p : (Ω × Ω) × (Ω × Ω) ↦ pairEdge W p.2) :=
      (measurable_pairEdge W).comp measurable_snd
    have hm3 : Measurable (fun p : (Ω × Ω) × (Ω × Ω) ↦ pairStep W p.2 p.1) :=
      (measurable_pairStep W).comp (measurable_snd.prodMk measurable_fst)
    exact hm1.mul (hm2.mul hm3)
  calc
    ∫ w, pairEdge W w * pairDeg W w ∂(μ.prod μ)
      = ∫ w, ∫ z, pairEdge W w * (pairEdge W z * pairStep W z w) ∂(μ.prod μ) ∂(μ.prod μ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only
          rw [pairDeg, ← integral_const_mul]
    _ = ∫ p : (Ω × Ω) × (Ω × Ω),
          pairEdge W p.1 * (pairEdge W p.2 * pairStep W p.2 p.1)
            ∂((μ.prod μ).prod (μ.prod μ)) := (integral_prod _ hint).symm
    _ = ∫ p : (Ω × Ω) × (Ω × Ω),
          W (swapMidEquiv Ω p).1.1 (swapMidEquiv Ω p).2.1 *
            W (swapMidEquiv Ω p).2.1 (swapMidEquiv Ω p).1.2 *
            W (swapMidEquiv Ω p).1.2 (swapMidEquiv Ω p).2.2 *
            W (swapMidEquiv Ω p).2.2 (swapMidEquiv Ω p).1.1
            ∂((μ.prod μ).prod (μ.prod μ)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          simp only [swapMidEquiv_apply, pairEdge, pairStep]
          rw [W.symm p.2.2 p.2.1, W.symm p.1.2 p.2.2]
          ring
    _ = ∫ p : (Ω × Ω) × (Ω × Ω),
          W p.1.1 p.2.1 * W p.2.1 p.1.2 * W p.1.2 p.2.2 * W p.2.2 p.1.1
            ∂((μ.prod μ).prod (μ.prod μ)) :=
          (measurePreserving_swapMidEquiv μ).integral_comp'
            (fun p : (Ω × Ω) × (Ω × Ω) ↦
              W p.1.1 p.2.1 * W p.2.1 p.1.2 * W p.1.2 p.2.2 * W p.2.2 p.1.1)
    _ = homDensity (SimpleGraph.cycleGraph 4) W := (homDensity_cycleGraph_four W).symm

private theorem integral_pairEdge_mul_pairDeg_sq_eq (W : Graphon Ω μ) :
    ∫ w, pairEdge W w * pairDeg W w ^ 2 ∂(μ.prod μ) =
      ∫ q : (Ω × Ω) × (Ω × Ω),
        (pairEdge W q.1 * pairEdge W q.2) * pairCodeg W q
          ∂((μ.prod μ).prod (μ.prod μ)) := by
  let F : (Ω × Ω) → ((Ω × Ω) × (Ω × Ω)) → ℝ := fun w q ↦
    pairEdge W w * ((pairEdge W q.1 * pairStep W q.1 w) * (pairEdge W q.2 * pairStep W q.2 w))
  have hF_int : Integrable (Function.uncurry F)
      ((μ.prod μ).prod ((μ.prod μ).prod (μ.prod μ))) := by
    refine integrable_of_measurable_unit ?_
      (fun p ↦ mul_nonneg (pairEdge_nonneg W p.1)
        (mul_nonneg (mul_nonneg (pairEdge_nonneg W p.2.1) (pairStep_nonneg W p.2.1 p.1))
          (mul_nonneg (pairEdge_nonneg W p.2.2) (pairStep_nonneg W p.2.2 p.1))))
      (fun p ↦ unit_mul_le_one (pairEdge_le_one W p.1)
        (mul_nonneg (mul_nonneg (pairEdge_nonneg W p.2.1) (pairStep_nonneg W p.2.1 p.1))
          (mul_nonneg (pairEdge_nonneg W p.2.2) (pairStep_nonneg W p.2.2 p.1)))
        (unit_mul_le_one
          (unit_mul_le_one (pairEdge_le_one W p.2.1) (pairStep_nonneg W p.2.1 p.1)
            (pairStep_le_one W p.2.1 p.1))
          (mul_nonneg (pairEdge_nonneg W p.2.2) (pairStep_nonneg W p.2.2 p.1))
          (unit_mul_le_one (pairEdge_le_one W p.2.2) (pairStep_nonneg W p.2.2 p.1)
            (pairStep_le_one W p.2.2 p.1))))
    have hm1 : Measurable (fun p : (Ω × Ω) × ((Ω × Ω) × (Ω × Ω)) ↦ pairEdge W p.1) :=
      (measurable_pairEdge W).comp measurable_fst
    have hm2 : Measurable (fun p : (Ω × Ω) × ((Ω × Ω) × (Ω × Ω)) ↦ pairEdge W p.2.1) :=
      (measurable_pairEdge W).comp (measurable_fst.comp measurable_snd)
    have hm3 : Measurable (fun p : (Ω × Ω) × ((Ω × Ω) × (Ω × Ω)) ↦ pairStep W p.2.1 p.1) :=
      (measurable_pairStep W).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
    have hm4 : Measurable (fun p : (Ω × Ω) × ((Ω × Ω) × (Ω × Ω)) ↦ pairEdge W p.2.2) :=
      (measurable_pairEdge W).comp (measurable_snd.comp measurable_snd)
    have hm5 : Measurable (fun p : (Ω × Ω) × ((Ω × Ω) × (Ω × Ω)) ↦ pairStep W p.2.2 p.1) :=
      (measurable_pairStep W).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
    exact hm1.mul ((hm2.mul hm3).mul (hm4.mul hm5))
  calc
    ∫ w, pairEdge W w * pairDeg W w ^ 2 ∂(μ.prod μ)
      = ∫ w, ∫ q : (Ω × Ω) × (Ω × Ω), F w q ∂((μ.prod μ).prod (μ.prod μ)) ∂(μ.prod μ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only
          rw [pow_two, pairDeg, ← integral_prod_mul (fun z ↦ pairEdge W z * pairStep W z w)
            (fun z ↦ pairEdge W z * pairStep W z w), ← integral_const_mul]
    _ = ∫ q : (Ω × Ω) × (Ω × Ω), ∫ w, F w q ∂(μ.prod μ) ∂((μ.prod μ).prod (μ.prod μ)) :=
          integral_integral_swap hF_int
    _ = ∫ q : (Ω × Ω) × (Ω × Ω),
          (pairEdge W q.1 * pairEdge W q.2) * pairCodeg W q
            ∂((μ.prod μ).prod (μ.prod μ)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
          dsimp only
          rw [pairCodeg, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          simp only [F]
          ring

private theorem prod_edgeFactor_hypercubeGraph_three (W : Graphon Ω μ)
    (p : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω))) :
    ∏ e ∈ (SimpleGraph.hypercubeGraph 3).edgeFinset,
        edgeFactor W ((cubeCoordEquiv Ω).symm p) e =
      (pairEdge W p.1.1 * pairEdge W p.1.2) *
        ((pairEdge W p.2.1 * pairStep W p.1.1 p.2.1 * pairStep W p.1.2 p.2.1) *
          (pairEdge W p.2.2 * pairStep W p.1.1 p.2.2 * pairStep W p.1.2 p.2.2)) := by
  have h000 : (cubeCoordEquiv Ω).symm p v000 = p.1.1.1 := by
    rw [cubeCoordEquiv_symm_apply]; rfl
  have h001 : (cubeCoordEquiv Ω).symm p v001 = p.1.1.2 := by
    rw [cubeCoordEquiv_symm_apply]; rfl
  have h010 : (cubeCoordEquiv Ω).symm p v010 = p.2.1.1 := by
    rw [cubeCoordEquiv_symm_apply]; rfl
  have h011 : (cubeCoordEquiv Ω).symm p v011 = p.2.1.2 := by
    rw [cubeCoordEquiv_symm_apply]; rfl
  have h110 : (cubeCoordEquiv Ω).symm p v110 = p.1.2.1 := by
    rw [cubeCoordEquiv_symm_apply]; rfl
  have h111 : (cubeCoordEquiv Ω).symm p v111 = p.1.2.2 := by
    rw [cubeCoordEquiv_symm_apply]; rfl
  have h100 : (cubeCoordEquiv Ω).symm p v100 = p.2.2.1 := by
    rw [cubeCoordEquiv_symm_apply]; rfl
  have h101 : (cubeCoordEquiv Ω).symm p v101 = p.2.2.2 := by
    rw [cubeCoordEquiv_symm_apply]; rfl
  rw [hypercubeGraph_three_edgeFinset_eq, List.prod_toFinset _ cubeThreeEdgeList_nodup]
  simp only [cubeThreeEdgeList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    edgeFactor_mk, h000, h001, h010, h011, h110, h111, h100, h101, pairEdge, pairStep]
  ring

private theorem homDensity_hypercubeGraph_three_eq (W : Graphon Ω μ) :
    homDensity (SimpleGraph.hypercubeGraph 3) W =
      ∫ q : (Ω × Ω) × (Ω × Ω),
        (pairEdge W q.1 * pairEdge W q.2) * pairCodeg W q ^ 2
          ∂((μ.prod μ).prod (μ.prod μ)) := by
  let G : ((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)) → ℝ := fun p ↦
    (pairEdge W p.1.1 * pairEdge W p.1.2) *
      ((pairEdge W p.2.1 * pairStep W p.1.1 p.2.1 * pairStep W p.1.2 p.2.1) *
        (pairEdge W p.2.2 * pairStep W p.1.1 p.2.2 * pairStep W p.1.2 p.2.2))
  have hG_eq :
      (fun p ↦ ∏ e ∈ (SimpleGraph.hypercubeGraph 3).edgeFinset,
        edgeFactor W ((cubeCoordEquiv Ω).symm p) e) = G :=
    funext (prod_edgeFactor_hypercubeGraph_three W)
  have hG_int : Integrable G
      (((μ.prod μ).prod (μ.prod μ)).prod ((μ.prod μ).prod (μ.prod μ))) := by
    rw [← hG_eq]
    simpa only [Function.comp_def] using
      (measurePreserving_cubeCoordEquiv μ).symm.integrable_comp_of_integrable
        (integrable_homDensity_integrand (SimpleGraph.hypercubeGraph 3) W)
  calc
    homDensity (SimpleGraph.hypercubeGraph 3) W
      = ∫ p, ∏ e ∈ (SimpleGraph.hypercubeGraph 3).edgeFinset,
          edgeFactor W ((cubeCoordEquiv Ω).symm p) e
            ∂(((μ.prod μ).prod (μ.prod μ)).prod ((μ.prod μ).prod (μ.prod μ))) := by
          rw [homDensity_def]
          exact ((measurePreserving_cubeCoordEquiv μ).symm.integral_comp'
            (fun x ↦ ∏ e ∈ (SimpleGraph.hypercubeGraph 3).edgeFinset, edgeFactor W x e)).symm
    _ = ∫ p, G p ∂(((μ.prod μ).prod (μ.prod μ)).prod ((μ.prod μ).prod (μ.prod μ))) := by
          rw [hG_eq]
    _ = ∫ q, ∫ r, G (q, r) ∂((μ.prod μ).prod (μ.prod μ)) ∂((μ.prod μ).prod (μ.prod μ)) :=
          integral_prod G hG_int
    _ = ∫ q : (Ω × Ω) × (Ω × Ω),
          (pairEdge W q.1 * pairEdge W q.2) * pairCodeg W q ^ 2
            ∂((μ.prod μ).prod (μ.prod μ)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
          simp only [G]
          rw [integral_const_mul,
            integral_prod_mul
              (fun w ↦ pairEdge W w * pairStep W q.1 w * pairStep W q.2 w)
              (fun w ↦ pairEdge W w * pairStep W q.1 w * pairStep W q.2 w),
            ← pow_two]
          rfl

/-- **Sidorenko's inequality for the 3-dimensional hypercube $Q_3$ (graphon form).**
For every graphon `W`, the homomorphism density of the 3-cube `SimpleGraph.hypercubeGraph 3` is at
least the twelfth power of the edge density `t(K₂, W)`. -/
theorem sidorenko_hypercubeGraph_three (W : Graphon Ω μ) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 12 ≤
      homDensity (SimpleGraph.hypercubeGraph 3) W := by
  set p := homDensity (⊤ : SimpleGraph (Fin 2)) W
  set J := ∫ w, pairEdge W w * pairDeg W w ∂(μ.prod μ)
  set I := ∫ w, pairEdge W w * pairDeg W w ^ 2 ∂(μ.prod μ)
  set T := homDensity (SimpleGraph.hypercubeGraph 3) W
  have hp_nonneg : 0 ≤ p := homDensity_nonneg _ W
  have hT_nonneg : 0 ≤ T := homDensity_nonneg _ W
  rcases eq_or_lt_of_le hp_nonneg with hp0 | hp_pos
  · rw [← hp0]
    simpa using hT_nonneg
  have hC4 : p ^ 4 ≤ J := by
    rw [show J = homDensity (SimpleGraph.cycleGraph 4) W from
      integral_pairEdge_mul_pairDeg_eq_cycleGraph_four W]
    exact sidorenko_cycleGraph_four W
  have hCS1 : J ^ 2 ≤ p * I := by
    have h1 := sq_integral_mul_le_integral_mul_integral_mul_sq
      (ρ := μ.prod μ) (w := pairEdge W) (f := pairDeg W)
      (integrable_of_measurable_unit (measurable_pairEdge W)
        (pairEdge_nonneg W) (pairEdge_le_one W))
      (integrable_of_measurable_unit ((measurable_pairEdge W).mul (measurable_pairDeg W))
        (fun w ↦ mul_nonneg (pairEdge_nonneg W w) (pairDeg_nonneg W w))
        (fun w ↦ unit_mul_le_one (pairEdge_le_one W w) (pairDeg_nonneg W w) (pairDeg_le_one W w)))
      (integrable_of_measurable_unit
        ((measurable_pairEdge W).mul ((measurable_pairDeg W).pow_const 2))
        (fun w ↦ mul_nonneg (pairEdge_nonneg W w) (sq_nonneg _))
        (fun w ↦ unit_mul_le_one (pairEdge_le_one W w) (sq_nonneg _)
          (by nlinarith [pairDeg_nonneg W w, pairDeg_le_one W w])))
      (pairEdge_nonneg W)
    rwa [integral_pairEdge_eq W] at h1
  have hCS2 : I ^ 2 ≤ p ^ 2 * T := by
    let w2 : (Ω × Ω) × (Ω × Ω) → ℝ := fun q ↦ pairEdge W q.1 * pairEdge W q.2
    have hw2_meas : Measurable w2 :=
      ((measurable_pairEdge W).comp measurable_fst).mul
        ((measurable_pairEdge W).comp measurable_snd)
    have hw2_nonneg : ∀ q, 0 ≤ w2 q := fun q ↦
      mul_nonneg (pairEdge_nonneg W q.1) (pairEdge_nonneg W q.2)
    have hw2_le_one : ∀ q, w2 q ≤ 1 := fun q ↦
      unit_mul_le_one (pairEdge_le_one W q.1) (pairEdge_nonneg W q.2) (pairEdge_le_one W q.2)
    have h2 := sq_integral_mul_le_integral_mul_integral_mul_sq
      (ρ := (μ.prod μ).prod (μ.prod μ)) (w := w2) (f := pairCodeg W)
      (integrable_of_measurable_unit hw2_meas hw2_nonneg hw2_le_one)
      (integrable_of_measurable_unit (hw2_meas.mul (measurable_pairCodeg W))
        (fun q ↦ mul_nonneg (hw2_nonneg q) (pairCodeg_nonneg W q))
        (fun q ↦ unit_mul_le_one (hw2_le_one q) (pairCodeg_nonneg W q) (pairCodeg_le_one W q)))
      (integrable_of_measurable_unit (hw2_meas.mul ((measurable_pairCodeg W).pow_const 2))
        (fun q ↦ mul_nonneg (hw2_nonneg q) (sq_nonneg _))
        (fun q ↦ unit_mul_le_one (hw2_le_one q) (sq_nonneg _)
          (by nlinarith [pairCodeg_nonneg W q, pairCodeg_le_one W q])))
      hw2_nonneg
    have hint_w2 : ∫ q, w2 q ∂((μ.prod μ).prod (μ.prod μ)) = p ^ 2 := by
      simp only [w2, integral_prod_mul (pairEdge W) (pairEdge W), integral_pairEdge_eq W,
        pow_two, p]
    rw [← integral_pairEdge_mul_pairDeg_sq_eq W, hint_w2,
      ← homDensity_hypercubeGraph_three_eq W] at h2
    exact h2
  have hp8_le : p ^ 8 ≤ p * I := by
    have hp4_nonneg : 0 ≤ p ^ 4 := pow_nonneg hp_nonneg 4
    have hsq : (p ^ 4) ^ 2 ≤ J ^ 2 := by nlinarith
    calc
      p ^ 8 = (p ^ 4) ^ 2 := by ring
      _ ≤ J ^ 2 := hsq
      _ ≤ p * I := hCS1
  have hp7_le : p ^ 7 ≤ I := by
    have : p * p ^ 7 ≤ p * I := by
      calc
        p * p ^ 7 = p ^ 8 := by ring
        _ ≤ p * I := hp8_le
    exact le_of_mul_le_mul_left this hp_pos
  have hp14_le : p ^ 14 ≤ p ^ 2 * T := by
    have hp7_nonneg : 0 ≤ p ^ 7 := pow_nonneg hp_nonneg 7
    have hsq : (p ^ 7) ^ 2 ≤ I ^ 2 := by nlinarith
    calc
      p ^ 14 = (p ^ 7) ^ 2 := by ring
      _ ≤ I ^ 2 := hsq
      _ ≤ p ^ 2 * T := hCS2
  have : p ^ 2 * p ^ 12 ≤ p ^ 2 * T := by
    calc
      p ^ 2 * p ^ 12 = p ^ 14 := by ring
      _ ≤ p ^ 2 * T := hp14_le
  exact le_of_mul_le_mul_left this (pow_pos hp_pos 2)

end GraphonSidorenko

/-! ### Finite-graph corollaries -/

private theorem homDensityFin_eq_of_iso_right {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (F : SimpleGraph U) {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    homDensityFin F G = homDensityFin F H := by
  rw [homDensityFin_def, homDensityFin_def, Fintype.card_congr e.toEquiv]
  congr 2
  exact Nat.card_congr
    { toFun := fun φ ↦ e.toHom.comp φ
      invFun := fun ψ ↦ e.symm.toHom.comp ψ
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }

/-- **Sidorenko's inequality for the 3-dimensional hypercube $Q_3$ (finite-graph density form).**
For every finite simple graph `G`, `t(K₂, G) ^ 12 ≤ t(Q₃, G)`. -/
theorem homDensityFin_hypercubeGraph_three_ge {V : Type*} [Fintype V] (G : SimpleGraph V) :
    homDensityFin (⊤ : SimpleGraph (Fin 2)) G ^ 12 ≤
      homDensityFin (SimpleGraph.hypercubeGraph 3) G := by
  by_cases hV : Fintype.card V = 0
  · simp [homDensityFin_def, hV]
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
    let e := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
    have hiso : G ≃g G' :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [G', Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, a', b', hab, ha, hb⟩
            rw [← e.injective ha, ← e.injective hb]
            exact hab
          · intro hab
            exact ⟨e.injective.ne hab.ne, a, b, hab, rfl, rfl⟩ }
    rw [homDensityFin_eq_of_iso_right _ hiso, homDensityFin_eq_of_iso_right _ hiso,
      ← homDensity_finiteGraphGraphon (⊤ : SimpleGraph (Fin 2)) hpos G',
      ← homDensity_finiteGraphGraphon (SimpleGraph.hypercubeGraph 3) hpos G']
    exact sidorenko_hypercubeGraph_three (finiteGraphGraphon G')

end DenseGraphLimits

end TauCeti

namespace SimpleGraph

/-- **Sidorenko's inequality for the 3-dimensional hypercube $Q_3$ (homomorphism-count form).**
Every finite simple graph `G` on `|V|` vertices satisfies
`(2 * G.edgeFinset.card) ^ 12 ≤ |V| ^ 16 * |Hom(Q₃, G)|`. -/
theorem sidorenko_hypercubeGraph_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (2 * (G.edgeFinset.card : ℝ)) ^ 12 ≤
      (Fintype.card V : ℝ) ^ 16 * (Nat.card (hypercubeGraph 3 →g G) : ℝ) := by
  by_cases hV : Fintype.card V = 0
  · have hE : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e
      induction e using Sym2.ind with
      | _ a b => exact absurd (Fintype.card_pos_iff.mpr ⟨a⟩) (by omega)
    simp [hV, hE]
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have h := TauCeti.DenseGraphLimits.homDensityFin_hypercubeGraph_three_ge G
    rw [TauCeti.DenseGraphLimits.homDensityFin_top_fin_two,
      TauCeti.DenseGraphLimits.homDensityFin_def] at h
    have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
    rw [hcard, div_pow, ← pow_mul] at h
    have h24 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 24 := pow_pos hpos 24
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt h24)
    have hne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hpos
    have hL : (2 * (G.edgeFinset.card : ℝ)) ^ 12 / (Fintype.card V : ℝ) ^ (2 * 12) *
        (Fintype.card V : ℝ) ^ 24 = (2 * (G.edgeFinset.card : ℝ)) ^ 12 := by
      field_simp [hne]
    have hR : (Nat.card (hypercubeGraph 3 →g G) : ℝ) / (Fintype.card V : ℝ) ^ 8 *
        (Fintype.card V : ℝ) ^ 24 =
          (Fintype.card V : ℝ) ^ 16 * (Nat.card (hypercubeGraph 3 →g G) : ℝ) := by
      field_simp [hne]
    linarith

end SimpleGraph

end
