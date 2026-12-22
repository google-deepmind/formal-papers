/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MetricRegularity.ConeExcess
public import PaperLib.Optimization.VariationalAnalysis.ConvexSubtransversality

/-!
# Parametric Optimal Value Subdifferential Calculus under Subtransversality

This module defines the extended-real parametric optimal value function
$v(p) := \inf_{x \in R(p)} \varphi(p, x)$ and bivariate real epigraph, and establishes exact
subdifferential calculus for parametric convex optimization problems under epigraph-graph
subtransversality and set-valued inclusion global error bounds:

1. **Parametric optimal value function and bivariate epigraph**: `VariationalAnalysis.valueFun`,
   `VariationalAnalysis.epigraphProd`, together with unfolding, empty-core, and bound lemmas.
2. **Parametric value-function subdifferential via coderivatives**:
   `VariationalAnalysis.subdifferential_valueFun_of_areSubtransversalAt` proves the exact
   Huong–An–Xu coderivative decomposition
   $u^* \in \partial v(\bar p) \iff \exists (p^*, x^*) \in \partial \varphi(\bar p, \bar x),\
   \exists q^* \in D^* R(\bar p, \bar x)(x^*),\ u^* = p^* + q^*$ under epigraph-graph
   subtransversality at $((\bar p, \bar x), \varphi(\bar p, \bar x))$.
3. **Graph normal cone and value subdifferential via excess subdifferential**:
   `VariationalAnalysis.dualNormalCone_graph_core_eq_conicHull_subdifferential_eExcess` and
   `VariationalAnalysis.subdifferential_valueFun_core_eq` express the normal cone to the feasible
   graph $\mathrm{gph}(p \mapsto F(p, \cdot)^{+1}(C))$ and the value-function subdifferential
   directly in terms of `ProperCone.conicHull` of
   $\partial((p, x) \mapsto \mathrm{exc}(F(p, x); C))$
   whenever a global error bound holds with rate $\alpha > 1$.
4. **Non-vacuity witnesses on $\mathbb{R}$**: concrete parametric optimization problem
   $\min_{x \ge p} x = p$ verifying both the coderivative and excess-subdifferential formulas.

## Main declarations

- `VariationalAnalysis.valueFun`, `VariationalAnalysis.valueFun_def`,
  `VariationalAnalysis.valueFun_apply`, `VariationalAnalysis.valueFun_of_empty`,
  `VariationalAnalysis.valueFun_le_of_mem`, `VariationalAnalysis.le_valueFun_iff`.
- `VariationalAnalysis.epigraphProd`, `VariationalAnalysis.epigraphProd_def`,
  `VariationalAnalysis.mem_epigraphProd_iff`.
- `VariationalAnalysis.subdifferential_valueFun_of_areSubtransversalAt`.
- `VariationalAnalysis.dualNormalCone_graph_core_eq_conicHull_subdifferential_eExcess`,
  `VariationalAnalysis.subdifferential_valueFun_core_eq`.
- `VariationalAnalysis.valueFun_Ici_real_witness`,
  `VariationalAnalysis.dualNormalCone_graph_core_Ici_sub_real_witness`.

## References

* Amos Uderzo, *Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion
  Constraints*, arXiv:2412.04155 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal Pointwise Topology

namespace VariationalAnalysis

section ValueFunDefs

variable {P X : Type*}

/-- Parametric optimal value function $v(p) := \inf_{x \in R(p)} \varphi(p, x)$ in `EReal`. -/
noncomputable def valueFun (φ : P → X → EReal) (R : P → Set X) (p : P) : EReal :=
  ⨅ x ∈ R p, φ p x

/-- Definitional unfolding of `VariationalAnalysis.valueFun`. -/
lemma valueFun_def (φ : P → X → EReal) (R : P → Set X) :
    valueFun φ R = fun p ↦ ⨅ x ∈ R p, φ p x := by rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.valueFun`. -/
lemma valueFun_apply (φ : P → X → EReal) (R : P → Set X) (p : P) :
    valueFun φ R p = ⨅ x ∈ R p, φ p x := by rfl

/-- On an empty feasible set `R p = ∅`, `valueFun φ R p = ⊤`. -/
@[simp] lemma valueFun_of_empty (φ : P → X → EReal) {R : P → Set X} {p : P} (hp : R p = ∅) :
    valueFun φ R p = ⊤ := by simp [valueFun_apply, hp]

/-- Any feasible point `x ∈ R p` bounds `valueFun φ R p` from above by `φ p x`. -/
lemma valueFun_le_of_mem (φ : P → X → EReal) {R : P → Set X} {p : P} {x : X} (hx : x ∈ R p) :
    valueFun φ R p ≤ φ p x := by
  rw [valueFun_apply]; exact iInf₂_le x hx

/-- Lower-bound characterization of `valueFun φ R p`. -/
lemma le_valueFun_iff {φ : P → X → EReal} {R : P → Set X} {p : P} {a : EReal} :
    a ≤ valueFun φ R p ↔ ∀ x ∈ R p, a ≤ φ p x := by
  rw [valueFun_apply]; exact le_iInf₂_iff

/-- Real epigraph of a bivariate function `φ : P → X → EReal` inside `(P × X) × ℝ`. -/
def epigraphProd (φ : P → X → EReal) : Set ((P × X) × ℝ) :=
  {q | φ q.1.1 q.1.2 ≤ (q.2 : EReal)}

/-- Definitional unfolding of `VariationalAnalysis.epigraphProd`. -/
lemma epigraphProd_def (φ : P → X → EReal) :
    epigraphProd φ = {q | φ q.1.1 q.1.2 ≤ (q.2 : EReal)} := by rfl

/-- Membership characterization for `VariationalAnalysis.epigraphProd`. -/
@[simp, grind =] lemma mem_epigraphProd_iff {φ : P → X → EReal} {q : (P × X) × ℝ} :
    q ∈ epigraphProd φ ↔ φ q.1.1 q.1.2 ≤ (q.2 : EReal) := by rfl

end ValueFunDefs

section ValueFunctionCalculus

variable {P X : Type*} [SeminormedAddCommGroup P] [NormedSpace ℝ P]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma strongDual_eq_zero_of_opNorm_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ℓ : StrongDual ℝ E} (hℓ : ‖ℓ‖ = 0) : ℓ = 0 := by
  ext x; exact abs_eq_zero.mp (le_antisymm (by simpa [hℓ] using ℓ.le_opNorm x) (abs_nonneg _))

/-- **Parametric convex value-function subdifferential formula via coderivatives**: under
epigraphical convexity of `φ`, graph convexity of `R`, attainment
`valueFun φ R pBar = φ pBar xBar ∈ ℝ`, and epigraph-graph subtransversality at
`((pBar, xBar), (φ pBar xBar).toReal)`, `uStar ∈ ∂(valueFun φ R)(pBar)` iff there exist
`(pStar, xStar) ∈ ∂φ(pBar, xBar)` and `qStar ∈ convexCoderivative R pBar xBar xStar` with
`uStar = pStar + qStar`. -/
theorem subdifferential_valueFun_of_areSubtransversalAt {φ : P → X → EReal}
    (hφ_conv : Convex ℝ (epigraphProd φ)) (hφ_bot : ∀ p x, φ p x ≠ ⊥) {R : P → Set X}
    (hR_conv : Convex ℝ (SetValuedMap.graph R)) {pBar : P} {xBar : X} (hxBar : xBar ∈ R pBar)
    (hφ_top : φ pBar xBar ≠ ⊤) (hval : valueFun φ R pBar = φ pBar xBar)
    (hSub : AreSubtransversalAt (epigraphProd φ) (SetValuedMap.graph R ×ˢ (Set.univ : Set ℝ))
      ((pBar, xBar), (φ pBar xBar).toReal)) :
    ∀ uStar : StrongDual ℝ P,
      uStar ∈ TauCeti.subdifferential (topDualPairing ℝ P).flip (valueFun φ R) pBar ↔
        ∃ (pStar : StrongDual ℝ P) (xStar : StrongDual ℝ X),
          pStar.coprod xStar ∈ TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
            (fun q : P × X ↦ φ q.1 q.2) (pBar, xBar) ∧
          ∃ qStar ∈ convexCoderivative R pBar xBar xStar, uStar = pStar + qStar := by
  intro uStar
  have hval_bot : valueFun φ R pBar ≠ ⊥ := hval ▸ hφ_bot pBar xBar
  have hval_top : valueFun φ R pBar ≠ ⊤ := hval ▸ hφ_top
  constructor
  · intro huStar
    let rBar : ℝ := (φ pBar xBar).toReal
    let zBar : (P × X) × ℝ := ((pBar, xBar), rBar)
    have hrBar_coe : (rBar : EReal) = φ pBar xBar := EReal.coe_toReal hφ_top (hφ_bot pBar xBar)
    have hzBar_mem :
        zBar ∈ epigraphProd φ ∩ (SetValuedMap.graph R ×ˢ (Set.univ : Set ℝ)) :=
      ⟨mem_epigraphProd_iff.mpr hrBar_coe.symm.le, SetValuedMap.mem_graph_iff.mpr hxBar, trivial⟩
    let ζ : StrongDual ℝ ((P × X) × ℝ) :=
      (uStar.coprod (0 : StrongDual ℝ X)).coprod (-(ContinuousLinearMap.id ℝ ℝ))
    have hζ_norm : ζ ∈ dualNormalCone
        (epigraphProd φ ∩ (SetValuedMap.graph R ×ˢ (Set.univ : Set ℝ))) zBar := by
      refine mem_dualNormalCone_iff.mpr ⟨hzBar_mem, fun ⟨⟨p, x⟩, r⟩ ⟨hpA, hpB⟩ ↦ ?_⟩
      have hle_r := (TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ P).flip huStar p).trans
        ((valueFun_le_of_mem φ (SetValuedMap.mem_graph_iff.mp hpB.1)).trans
          (mem_epigraphProd_iff.mp hpA))
      rw [hval, ← hrBar_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_r
      change (rBar : ℝ) + uStar (p - pBar) ≤ r at hle_r
      change uStar (p - pBar) + 0 + -(r - rBar) ≤ 0; linarith
    rw [dualNormalCone_inter_of_areSubtransversalAt hφ_conv (hR_conv.prod convex_univ) hzBar_mem
      hSub] at hζ_norm
    obtain ⟨η₁, hη₁, η₂, hη₂, hζ_eq⟩ := hζ_norm
    have hη₁' := mem_dualNormalCone_iff.mp hη₁
    have hη₂' := mem_dualNormalCone_iff.mp hη₂
    let pStar : StrongDual ℝ P :=
      η₁.comp ((ContinuousLinearMap.inl ℝ (P × X) ℝ).comp (ContinuousLinearMap.inl ℝ P X))
    let xStar : StrongDual ℝ X :=
      η₁.comp ((ContinuousLinearMap.inl ℝ (P × X) ℝ).comp (ContinuousLinearMap.inr ℝ P X))
    let qStar : StrongDual ℝ P :=
      η₂.comp ((ContinuousLinearMap.inl ℝ (P × X) ℝ).comp (ContinuousLinearMap.inl ℝ P X))
    let wStar : StrongDual ℝ X :=
      η₂.comp ((ContinuousLinearMap.inl ℝ (P × X) ℝ).comp (ContinuousLinearMap.inr ℝ P X))
    let μ : ℝ := η₂ ((0, 0), (1 : ℝ))
    have hμ0 : μ = 0 := by
      have hplus := hη₂'.2 ((pBar, xBar), rBar + 1) ⟨SetValuedMap.mem_graph_iff.mpr hxBar, trivial⟩
      have hminus := hη₂'.2 ((pBar, xBar), rBar - 1) ⟨SetValuedMap.mem_graph_iff.mpr hxBar, trivial⟩
      rw [show (((pBar, xBar), rBar + 1) - zBar : (P × X) × ℝ) = ((0, 0), 1) by
        ext <;> simp [zBar]] at hplus
      rw [show (((pBar, xBar), rBar - 1) - zBar : (P × X) × ℝ) = -((0, 0), (1 : ℝ)) by
        ext <;> simp [zBar], map_neg] at hminus
      exact le_antisymm hplus (by linarith)
    have hnegLam : η₁ ((0, 0), (1 : ℝ)) = -1 := by
      have hsum := congrArg (· ((0, 0), (1 : ℝ))) hζ_eq
      change η₁ ((0, 0), 1) + η₂ ((0, 0), 1) = uStar 0 + (0 : StrongDual ℝ X) 0 + -(1 : ℝ) at hsum
      rw [map_zero, zero_apply, add_zero, zero_add] at hsum
      change η₁ ((0, 0), 1) + μ = -1 at hsum; linarith
    have huStar_eq : uStar = pStar + qStar := by
      ext p; simpa [ζ, pStar, qStar] using (congrArg (· ((p, 0), (0 : ℝ))) hζ_eq).symm
    have hwStar_eq : wStar = -xStar := by
      ext x
      have hsum := congrArg (· ((0, x), (0 : ℝ))) hζ_eq
      have h0 : η₁ (((0 : P), x), (0 : ℝ)) + η₂ (((0 : P), x), (0 : ℝ)) = 0 := by
        simpa [ζ] using hsum
      change xStar x + wStar x = 0 at h0; change wStar x = -xStar x; linarith
    have hη_split : ∀ (p : P) (x : X) (r : ℝ), ((p, x), r) =
        ((ContinuousLinearMap.inl ℝ (P × X) ℝ) ((ContinuousLinearMap.inl ℝ P X) p) +
          (ContinuousLinearMap.inl ℝ (P × X) ℝ) ((ContinuousLinearMap.inr ℝ P X) x)) +
        r • ((0, 0), (1 : ℝ)) := fun _ _ _ ↦ by ext <;> simp
    have hsub_φ : pStar.coprod xStar ∈ TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
        (fun q : P × X ↦ φ q.1 q.2) (pBar, xBar) := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨hφ_bot pBar xBar, hφ_top, fun ⟨p, x⟩ ↦ ?_⟩
      rcases eq_or_ne (φ p x) ⊤ with htop | hne_top
      · rw [htop]; exact le_top
      · have htest := hη₁'.2 ((p, x), (φ p x).toReal)
          (mem_epigraphProd_iff.mpr (by simp [EReal.coe_toReal hne_top (hφ_bot p x)]))
        rw [show ((p, x), (φ p x).toReal) - zBar = ((p - pBar, x - xBar), (φ p x).toReal - rBar)
          by ext <;> simp [zBar]] at htest
        conv_lhs at htest => rw [hη_split, map_add, map_add, map_smul, smul_eq_mul, hnegLam]
        rw [← hrBar_coe, ← EReal.coe_toReal hne_top (hφ_bot p x)]
        change (rBar : EReal) + ((pStar (p - pBar) + xStar (x - xBar) : ℝ) : EReal) ≤
          ((φ p x).toReal : EReal)
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        change pStar (p - pBar) + xStar (x - xBar) + ((φ p x).toReal - rBar) * -1 ≤ 0 at htest
        linarith
    refine ⟨pStar, xStar, hsub_φ, qStar, mem_convexCoderivative_iff.mpr
      (mem_dualNormalCone_iff.mpr ⟨SetValuedMap.mem_graph_iff.mpr hxBar, fun ⟨p, x⟩ hpx ↦ ?_⟩),
      huStar_eq⟩
    have htest := hη₂'.2 ((p, x), rBar) ⟨hpx, trivial⟩
    rw [show ((p, x), rBar) - zBar = ((p - pBar, x - xBar), (0 : ℝ)) by ext <;> simp [zBar]]
      at htest
    conv_lhs at htest => rw [hη_split, map_add, map_add, map_smul, zero_smul, add_zero]
    change qStar (p - pBar) + wStar (x - xBar) ≤ 0 at htest
    rw [hwStar_eq] at htest
    simpa [ContinuousLinearMap.coprod_apply] using htest
  · rintro ⟨pStar, xStar, hsub_φ, qStar, hcod_R, rfl⟩
    have hcod_R' := mem_dualNormalCone_iff.mp (mem_convexCoderivative_iff.mp hcod_R)
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hval_bot, hval_top, fun p ↦ ?_⟩
    rw [hval, le_valueFun_iff]
    intro x hxRp
    have hsub1 :=
      TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ (P × X)).flip hsub_φ (p, x)
    have hsub2 := hcod_R'.2 (p, x) (SetValuedMap.mem_graph_iff.mpr hxRp)
    change qStar (p - pBar) + (-xStar) (x - xBar) ≤ 0 at hsub2
    have hcoe : ((topDualPairing ℝ P).flip (p - pBar) (pStar + qStar) : EReal) ≤
        ((topDualPairing ℝ (P × X)).flip ((p, x) - (pBar, xBar))
          (pStar.coprod xStar) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      change pStar (p - pBar) + qStar (p - pBar) ≤ pStar (p - pBar) + xStar (x - xBar)
      rw [neg_apply] at hsub2; linarith
    exact (add_le_add le_rfl hcoe).trans hsub1

/-- **Exact graph normal-cone formula via excess subdifferential**: if
`(pBar, xBar) ∈ SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C)` and the global error
bound `Metric.infEDist x (SetValuedMap.core (F p) C) ≤ eExcess (F p x) C / ENNReal.ofReal (α - 1)`
holds for some `α > 1`, then
`dualNormalCone (SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C)) (pBar, xBar) =
ProperCone.conicHull (∂((p, x) ↦ eExcess (F p x) C)(pBar, xBar))`. -/
theorem dualNormalCone_graph_core_eq_conicHull_subdifferential_eExcess {Y : Type*}
    [PseudoEMetricSpace Y] {F : P → X → Set Y}
    {C : Set Y} {pBar : P} {xBar : X}
    (hpBar : (pBar, xBar) ∈ SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C))
    {α : ℝ} (hα : 1 < α)
    (hEB : ∀ p : P, ∀ x : X,
      Metric.infEDist x (SetValuedMap.core (F p) C) ≤
        eExcess (F p x) C / ENNReal.ofReal (α - 1)) :
    dualNormalCone (SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C)) (pBar, xBar) =
      ProperCone.conicHull (TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
        (fun q : P × X ↦ (eExcess (F q.1 q.2) C : EReal)) (pBar, xBar)) := by
  let R : P → Set X := fun p ↦ SetValuedMap.core (F p) C
  have hexc_eq_zero : ∀ {p x}, (p, x) ∈ SetValuedMap.graph R → eExcess (F p x) C = 0 := by
    intro p x hpx
    rw [← nonpos_iff_eq_zero, eExcess_le_iff]
    intro y hy
    have hcore : x ∈ SetValuedMap.core (F p) C := SetValuedMap.mem_graph_iff.mp hpx
    have hmem : y ∈ C := SetValuedMap.mem_core_iff.mp hcore hy
    exact (Metric.infEDist_zero_of_mem hmem).le
  have hzero_bar : (eExcess (F pBar xBar) C : EReal) = 0 := by rw [hexc_eq_zero hpBar]; rfl
  ext ζ; rw [ProperCone.mem_conicHull_iff]
  refine ⟨fun hζ ↦ ?_, fun ⟨t, ht, ξ, hξ, hζ_eq⟩ ↦ ?_⟩
  · have hζ' := mem_dualNormalCone_iff.mp hζ
    by_cases hnorm : ‖ζ‖ = 0
    · have hζ0 : ζ = 0 := strongDual_eq_zero_of_opNorm_zero hnorm
      subst hζ0
      refine ⟨0, le_rfl, 0, ?_, (zero_smul ℝ (0 : StrongDual ℝ (P × X))).symm⟩
      rw [TauCeti.mem_subdifferential_iff]
      exact ⟨by simp [hzero_bar], by simp [hzero_bar], fun q ↦ by
        simp [hzero_bar, EReal.coe_ennreal_nonneg]⟩
    · have hnorm_pos : 0 < ‖ζ‖ := lt_of_le_of_ne (norm_nonneg ζ) (Ne.symm hnorm)
      have hα1 : 0 < α - 1 := sub_pos.mpr hα
      let t : ℝ := ‖ζ‖ / (α - 1)
      have ht_pos : 0 < t := div_pos hnorm_pos hα1
      refine ⟨t, ht_pos.le, t⁻¹ • ζ, ?_, by rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]⟩
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨by simp [hzero_bar], by simp [hzero_bar], fun ⟨p, x⟩ ↦ ?_⟩
      rw [hzero_bar, zero_add]
      rcases eq_or_ne (eExcess (F p x) C) ⊤ with htop | hne_top
      · rw [htop, EReal.coe_ennreal_top]; exact le_top
      · have hEB_px := hEB p x
        have h_inf_ne_top : Metric.infEDist x (R p) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.div_ne_top hne_top (ENNReal.ofReal_pos.mpr hα1).ne') hEB_px
        have hRp_ne : (R p).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at h_inf_ne_top
        have hζ_le_inf : ζ ((p, x) - (pBar, xBar)) ≤ ‖ζ‖ * Metric.infDist x (R p) := by
          suffices hdiv : ζ ((p, x) - (pBar, xBar)) / ‖ζ‖ ≤ Metric.infDist x (R p) by
            rwa [div_le_iff₀ hnorm_pos, mul_comm] at hdiv
          rw [Metric.le_infDist hRp_ne]
          intro w hw
          rw [div_le_iff₀ hnorm_pos, dist_eq_norm, mul_comm]
          have hsplit : ζ ((p, x) - (pBar, xBar)) =
              ζ ((p, x) - (p, w)) + ζ ((p, w) - (pBar, xBar)) := by
            rw [← map_add, sub_add_sub_cancel]
          have hnorm_prod : ‖(p, x) - (p, w)‖ = ‖x - w‖ := by
            change ‖((p - p, x - w) : P × X)‖ = ‖x - w‖
            rw [sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
          have hxw := (le_abs_self _).trans ((ζ.le_opNorm _).trans_eq (by rw [hnorm_prod]))
          linarith [hζ'.2 (p, w) (SetValuedMap.mem_graph_iff.mpr hw)]
        have hinf_le_exc : Metric.infDist x (R p) ≤ (eExcess (F p x) C).toReal / (α - 1) := by
          have htoReal := (ENNReal.toReal_le_toReal h_inf_ne_top
            (ENNReal.div_ne_top hne_top (ENNReal.ofReal_pos.mpr hα1).ne')).mpr hEB_px
          rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal hα1.le] at htoReal
        have hreal : (t⁻¹ • ζ) ((p, x) - (pBar, xBar)) ≤ (eExcess (F p x) C).toReal := by
          change t⁻¹ * ζ ((p, x) - (pBar, xBar)) ≤ (eExcess (F p x) C).toReal
          calc t⁻¹ * ζ ((p, x) - (pBar, xBar)) ≤ t⁻¹ * (‖ζ‖ * Metric.infDist x (R p)) :=
                mul_le_mul_of_nonneg_left hζ_le_inf (inv_nonneg.mpr ht_pos.le)
            _ ≤ t⁻¹ * (‖ζ‖ * ((eExcess (F p x) C).toReal / (α - 1))) := by gcongr
            _ = (eExcess (F p x) C).toReal := by dsimp [t]; field_simp
        rw [← EReal.coe_ennreal_toReal hne_top]
        exact EReal.coe_le_coe_iff.mpr hreal
  · rw [hζ_eq]; refine mem_dualNormalCone_iff.mpr ⟨hpBar, fun ⟨p, x⟩ hpx ↦ ?_⟩
    have hsub := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ (P × X)).flip hξ (p, x)
    have hzero_px : (eExcess (F p x) C : EReal) = 0 := by rw [hexc_eq_zero hpx]; rfl
    rw [hzero_bar, zero_add, hzero_px, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub
    exact mul_nonpos_of_nonneg_of_nonpos ht hsub

/-- **Excess-subdifferential value-function formula for set-valued inclusion cores**: when
`R p = SetValuedMap.core (F p) C` with `C` a convex cone, `F` `C`-concave on `P × X`, `φ`
epigraphically convex, `valueFun φ R pBar = φ pBar xBar ∈ ℝ`, the epigraph and `graph R × ℝ`
subtransversal at `((pBar, xBar), (φ pBar xBar).toReal)`, and the global error bound holding with
`α > 1`, we have `uStar ∈ ∂(valueFun φ R)(pBar)` iff there exist `(pStar, xStar) ∈ ∂φ(pBar, xBar)`
and `qStar` with
`(qStar, -xStar) ∈ ProperCone.conicHull (∂((p, x) ↦ eExcess (F p x) C)(pBar, xBar))` and
`uStar = pStar + qStar`. -/
theorem subdifferential_valueFun_core_eq {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : P → X → EReal}
    (hφ_conv : Convex ℝ (epigraphProd φ)) (hφ_bot : ∀ p x, φ p x ≠ ⊥) {F : P → X → Set Y}
    {C : Set Y} (hCconv : Convex ℝ C) (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hF : IsCConcave (fun q : P × X ↦ F q.1 q.2) C) {pBar : P} {xBar : X}
    (hxBar : xBar ∈ SetValuedMap.core (F pBar) C) (hφ_top : φ pBar xBar ≠ ⊤)
    (hval : valueFun φ (fun p ↦ SetValuedMap.core (F p) C) pBar = φ pBar xBar)
    (hSub : AreSubtransversalAt (epigraphProd φ)
      (SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C) ×ˢ (Set.univ : Set ℝ))
      ((pBar, xBar), (φ pBar xBar).toReal))
    {α : ℝ} (hα : 1 < α)
    (hEB : ∀ p : P, ∀ x : X,
      Metric.infEDist x (SetValuedMap.core (F p) C) ≤
        eExcess (F p x) C / ENNReal.ofReal (α - 1)) :
    ∀ uStar : StrongDual ℝ P,
      uStar ∈ TauCeti.subdifferential (topDualPairing ℝ P).flip
          (valueFun φ (fun p ↦ SetValuedMap.core (F p) C)) pBar ↔
        ∃ (pStar : StrongDual ℝ P) (xStar : StrongDual ℝ X),
          pStar.coprod xStar ∈ TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
            (fun q : P × X ↦ φ q.1 q.2) (pBar, xBar) ∧
          ∃ qStar : StrongDual ℝ P, qStar.coprod (-xStar) ∈ ProperCone.conicHull
            (TauCeti.subdifferential (topDualPairing ℝ (P × X)).flip
              (fun q : P × X ↦ (eExcess (F q.1 q.2) C : EReal)) (pBar, xBar)) ∧
            uStar = pStar + qStar := by
  intro uStar
  have hR_conv := IsCConcave.convex_graph_core hF hCconv hCcone
  have hvf := subdifferential_valueFun_of_areSubtransversalAt hφ_conv hφ_bot hR_conv hxBar hφ_top
    hval hSub uStar
  have hcone := dualNormalCone_graph_core_eq_conicHull_subdifferential_eExcess
    (SetValuedMap.mem_graph_iff.mpr hxBar) hα hEB
  simp only [mem_convexCoderivative_iff, hcone] at hvf
  exact hvf

end ValueFunctionCalculus

/-! ### Non-Vacuity Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Concrete witness for `valueFun` and `subdifferential_valueFun_of_areSubtransversalAt` on `ℝ`:
for `φ p x = x` and `R p = Ici p`, `valueFun φ R p = p` for every `p : ℝ`, and `id ∈ ∂v(0)` is
decomposed into `(0, id) ∈ ∂φ(0, 0)` and `id ∈ convexCoderivative R 0 0 id`. -/
theorem valueFun_Ici_real_witness :
    let φ : ℝ → ℝ → EReal := fun _ x ↦ (x : EReal)
    let R : ℝ → Set ℝ := fun p ↦ Ici p
    (∀ p : ℝ, valueFun φ R p = (p : EReal)) ∧
      ContinuousLinearMap.id ℝ ℝ ∈
        TauCeti.subdifferential (topDualPairing ℝ ℝ).flip (valueFun φ R) 0 := by
  intro φ R
  have hval : ∀ p : ℝ, valueFun φ R p = (p : EReal) := fun p ↦
    le_antisymm (valueFun_le_of_mem φ (le_rfl : p ∈ R p))
      (le_valueFun_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr hx)
  refine ⟨hval, ?_⟩
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨by simp [hval 0], by simp [hval 0], fun p ↦ ?_⟩
  rw [hval 0, hval p]
  simp

/-- Concrete witness for `dualNormalCone_graph_core_eq_conicHull_subdifferential_eExcess` on `ℝ`:
for `F p x = Iic (p - x)` and `C = Iic 0` (whose core is `Ici p`), the global error bound holds
with `α = 2`, so the normal cone to `graph (core (F ·) C)` at `(0, 0)` equals the conical hull of
the excess subdifferential. -/
theorem dualNormalCone_graph_core_Ici_sub_real_witness :
    let F : ℝ → ℝ → Set ℝ := fun p x ↦ Iic (p - x)
    let C : Set ℝ := Iic 0
    dualNormalCone (SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C)) (0, 0) =
      ProperCone.conicHull (TauCeti.subdifferential (topDualPairing ℝ (ℝ × ℝ)).flip
        (fun q : ℝ × ℝ ↦ (eExcess (F q.1 q.2) C : EReal)) (0, 0)) := by
  intro F C
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ SetValuedMap.graph (fun p ↦ SetValuedMap.core (F p) C) := by
    rw [SetValuedMap.mem_graph_iff, SetValuedMap.mem_core_iff]
    simp [F, C]
  refine dualNormalCone_graph_core_eq_conicHull_subdifferential_eExcess hp0 one_lt_two fun p x ↦ ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, div_one]
  rcases le_total p x with hpx | hxp
  · have hx_core : x ∈ SetValuedMap.core (F p) C := by
      rw [SetValuedMap.mem_core_iff]; intro y hy
      have hy' : y ≤ p - x := hy
      change y ≤ 0; linarith
    simp [Metric.infEDist_zero_of_mem hx_core]
  · have hp_core : p ∈ SetValuedMap.core (F p) C := by
      rw [SetValuedMap.mem_core_iff]; intro y hy
      have hy' : y ≤ p - p := hy
      change y ≤ 0; linarith
    calc
      Metric.infEDist x (SetValuedMap.core (F p) C) ≤ edist x p :=
        Metric.infEDist_le_edist_of_mem hp_core
      _ = ENNReal.ofReal (p - x) := by
          rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxp), neg_sub]
      _ ≤ Metric.infEDist (p - x) C := by
          rw [Metric.le_infEDist]; intro c hc
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (by
            have hc0 : c ≤ 0 := hc
            rw [abs_of_nonneg (by linarith)]; linarith)
      _ ≤ eExcess (F p x) C := infEDist_le_eExcess (le_rfl : p - x ∈ F p x)

end Witnesses

end VariationalAnalysis
