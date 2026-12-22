/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.OperatorBV.Basic
public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.BoundedVariation.OperatorBV.LipschitzStarCover
import PaperLib.Analysis.BoundedVariation.OperatorBV.StarShapedCompactness

/-!
# Compact Embedding of $\mathrm{BV}^{\mathbb{A}}(\Omega)$ into $L^1(\Omega)$

For a $\mathbb{C}$-elliptic constant-coefficient homogeneous first-order symbol
$\mathbb{A} : \mathbb{R}^d \to \mathcal{L}(V, W)$ and a bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^d$, this module proves unconditionally under standard Lean axioms the
Gmeineder--Raiță compact embedding theorem `OperatorBV.bva_isCompactOperator_toLpCLM`
(`BVA A volume Ω ↪ L¹(Ω; V)` is a compact linear operator) and derives precompactness of open
and closed $\mathrm{BV}^{\mathbb{A}}$-balls in $L^1(\Omega; V)$. The proof covers $\Omega$ by
finitely many bounded open subdomains star-shaped with respect to a ball
(`PaperLib.Analysis.BoundedVariation.OperatorBV.LipschitzStarCover`), applies the star-shaped
compact embedding (`PaperLib.Analysis.BoundedVariation.OperatorBV.StarShapedCompactness`), and
glues compactness across the finite cover. Companion one-dimensional base cases and the planar
$\bar{\partial}$ non-compactness sharpness obstruction live in
`PaperLib.Analysis.OperatorBV.CompactnessBase`.

## Main results

* `OperatorBV.bva_isCompactOperator_toLpCLM`
* `OperatorBV.IsCEllipticSymbol.isCompact_closure_image_closedBall_bva`
* `OperatorBV.IsCEllipticSymbol.isCompact_closure_image_ball_bva`

## References

* F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly differentiable functions on
  domains*, J. Funct. Anal. 277 (2019), no. 12, 108278, Theorem 1.1 & Corollary 4.7.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti PaperLib.OperatorBV
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: Gmeineder--Raiță $\mathrm{BV}^{\mathbb{A}}$ Compact Embedding -/

section CompactEmbedding

/-- **Gmeineder--Raiță $\mathrm{BV}^{\mathbb{A}}$ compact embedding theorem**
(F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly differentiable functions on
domains*, *J. Funct. Anal.* **277** (2019), no. 12, 108278, Theorem 1.1 & Corollary 4.7):
for every $\mathbb{C}$-elliptic symbol `A` between finite-dimensional real inner product spaces and
every bounded Lipschitz domain `Ω ⊆ ℝ^d`, the canonical inclusion
`BVA.toLpCLM : BVA A volume Ω →L[ℝ] (EuclideanSpace ℝ (Fin d) →₁[volume.restrict Ω] V)` is a
compact linear operator. Proved unconditionally under standard Lean axioms. -/
theorem bva_isCompactOperator_toLpCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : IsBoundedLipschitzDomain (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (BVA.toLpCLM (A := A) (μ := volume) (Ω := Omega)) := by
  obtain ⟨t, ht_props, ht_cov⟩ := exists_finset_starShaped_cover_of_isBoundedLipschitzDomain hOmega
  refine bva_isCompactOperator_toLpCLM_of_finset_cover t (fun U hU ↦ (ht_props U hU).1) ht_cov
    fun U hU ↦ ?_
  obtain ⟨x₀, r₀, hstar⟩ := (ht_props U hU).2.2
  exact bva_isCompactOperator_toLpCLM_of_isStarShapedWrtBall hA (ht_props U hU).2.1 hstar

/-- The $L^1(\Omega)$-closure of any closed ball of positive radius in
$\mathrm{BV}^{\mathbb{A}}(\Omega)$ is compact when $\mathbb{A}$ is $\mathbb{C}$-elliptic and
$\Omega \subseteq \mathbb{R}^d$ is a bounded Lipschitz domain. -/
theorem IsCEllipticSymbol.isCompact_closure_image_closedBall_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr : 0 < r) :
    IsCompact (closure ((BVA.toLpCLM (A := A) (μ := volume) (Ω := Ω)) ''
      Metric.closedBall 0 r)) :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall
    (BVA.toLpCLM (A := A) (μ := volume) (Ω := Ω)).toLinearMap hr).mp
    (bva_isCompactOperator_toLpCLM hA hΩ)

/-- The $L^1(\Omega)$-closure of any open ball of positive radius in
$\mathrm{BV}^{\mathbb{A}}(\Omega)$ is compact when $\mathbb{A}$ is $\mathbb{C}$-elliptic and
$\Omega \subseteq \mathbb{R}^d$ is a bounded Lipschitz domain. -/
theorem IsCEllipticSymbol.isCompact_closure_image_ball_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr : 0 < r) :
    IsCompact (closure ((BVA.toLpCLM (A := A) (μ := volume) (Ω := Ω)) ''
      Metric.ball 0 r)) :=
  (isCompactOperator_iff_isCompact_closure_image_ball
    (BVA.toLpCLM (A := A) (μ := volume) (Ω := Ω)).toLinearMap hr).mp
    (bva_isCompactOperator_toLpCLM hA hΩ)

end CompactEmbedding

end OperatorBV
