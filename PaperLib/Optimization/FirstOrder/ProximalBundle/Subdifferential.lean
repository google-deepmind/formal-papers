/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Approximate Subdifferentials, Composite Linearization Proximal Steps, and Bundle Aggregation

Foundational variational-analysis primitives for proximal bundle methods on dual pairs `(E, F, B)`
and Hilbert spaces `H`, building on `TauCeti.epsSubdifferential` (imported from
`PaperLib.Analysis.Convex.BrondstedRockafellar`):

1. **Approximate ($\varepsilon$-)subdifferential sum rule and separation witnesses** over
   `TauCeti.epsSubdifferential`: the approximate sum rule
   `PaperLib.Optimization.add_mem_epsSubdifferential_add`, together with `[Nontrivial H]`
   separation witnesses against `TauCeti.subdifferential`.
2. **Composite proximal-linearized step and quadratic growth**: exact $(1/\tau)$-strong-convexity
   three-point quadratic growth at proximal and regularized minimizers
   (`PaperLib.Optimization.le_add_norm_sq_of_forall_le`,
   `PaperLib.Optimization.toReal_add_norm_sq_le_of_mem_moreauYosidaResolvent`,
   `PaperLib.Optimization.toReal_proximalOp_add_norm_sq_le`), composite affine-plus-$h$ model
   (`PaperLib.Optimization.compositeLinearModel`) with properness, convexity, lower semicontinuity,
   and the single-resolvent reduction identity
   `PaperLib.Optimization.proximalOp_compositeLinearModel`.
3. **Convex-combination bundle aggregation** (`PaperLib.Optimization.bundleConvexComb`): properness,
   epigraphical convexity, and lower semicontinuity of $(1 - \tau) \Gamma_1 + \tau \Gamma_2$ for
   `τ ∈ (0, 1)`.

## Main definitions

- `PaperLib.Optimization.compositeLinearModel`: the composite affine-plus-$h$ proximal-linearized
  bundle model.
- `PaperLib.Optimization.bundleConvexComb`: convex-combination aggregation of two extended-real
  bundle models.

## Main results

- `PaperLib.Optimization.add_mem_epsSubdifferential_add`,
  `PaperLib.Optimization.exists_nontrivial_mem_epsSubdifferential`,
  `PaperLib.Optimization.exists_nontrivial_mem_epsSubdifferential_not_mem_subdifferential`.
- `PaperLib.Optimization.le_add_norm_sq_of_forall_le`,
  `PaperLib.Optimization.toReal_add_norm_sq_le_of_mem_moreauYosidaResolvent`,
  `PaperLib.Optimization.toReal_proximalOp_add_norm_sq_le`.
- `PaperLib.Optimization.isProperPotential_compositeLinearModel`,
  `PaperLib.Optimization.convex_epigraph_compositeLinearModel`,
  `PaperLib.Optimization.lowerSemicontinuous_compositeLinearModel`,
  `PaperLib.Optimization.proximalOp_compositeLinearModel`.
- `PaperLib.Optimization.isProperPotential_bundleConvexComb`,
  `PaperLib.Optimization.convex_epigraph_bundleConvexComb`,
  `PaperLib.Optimization.lowerSemicontinuous_bundleConvexComb`.

## References

- A. D. Ioffe, *Approximate subdifferentials and applications II*, Mathematika (1986),
  DOI: `10.1112/s0025579300013930`.
- R. Correa and C. Lemaréchal, *Convergence of some algorithms for convex minimization*,
  Mathematical Programming (1993), DOI: `10.1007/bf01585170`.
- W. de Oliveira, C. Sagastizábal, and C. Lemaréchal, *Convex proximal bundle methods in depth:
  a unified analysis for inexact oracles*, Mathematical Programming (2014),
  DOI: `10.1007/s10107-014-0809-6`.
- J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer (2001),
  DOI: `10.1007/978-3-642-56468-0`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI: `10.1515/9781400873173`.
- J. F. Bonnans, J. C. Gilbert, C. Lemaréchal, and C. A. Sagastizábal, *Numerical Optimization*,
  Springer (2006), DOI: `10.1007/978-3-540-35447-5`.
* Jiaming Liang, Renato D. C. Monteiro, *A unified analysis of a class of proximal bundle
  methods for solving hybrid convex composite optimization problems*, arXiv:2110.01084 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.Optimization

/-! ### Approximate ($\varepsilon$-)subdifferential sum rule and witnesses -/

section EpsSubdifferentialExtras

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {ε₁ ε₂ : ℝ} {f g : E → EReal} {x : E} {y₁ y₂ : F}

/-- Approximate subdifferential sum rule: if `y₁ ∈ ∂_{ε₁} f(x)` and `y₂ ∈ ∂_{ε₂} g(x)`,
then `y₁ + y₂ ∈ ∂_{ε₁ + ε₂} (f + g)(x)`. -/
theorem add_mem_epsSubdifferential_add
    (h₁ : y₁ ∈ TauCeti.epsSubdifferential B f ε₁ x)
    (h₂ : y₂ ∈ TauCeti.epsSubdifferential B g ε₂ x) :
    y₁ + y₂ ∈ TauCeti.epsSubdifferential B (fun z ↦ f z + g z) (ε₁ + ε₂) x := by
  have hbot₁ := TauCeti.apply_ne_bot_of_mem_epsSubdifferential B h₁
  have hbot₂ := TauCeti.apply_ne_bot_of_mem_epsSubdifferential B h₂
  have hx₁ := TauCeti.ne_top_of_mem_epsSubdifferential B h₁
  have hx₂ := TauCeti.ne_top_of_mem_epsSubdifferential B h₂
  rw [TauCeti.mem_epsSubdifferential_iff]
  refine ⟨EReal.add_ne_bot_iff.2 ⟨hbot₁ x, hbot₂ x⟩, EReal.add_ne_top hx₁ hx₂, fun x' ↦ ?_⟩
  rcases eq_or_ne (f x') ⊤ with hfx' | hfx'
  · rw [hfx', EReal.top_add_of_ne_bot (hbot₂ x')]; exact le_top
  rcases eq_or_ne (g x') ⊤ with hgx' | hgx'
  · rw [hgx', EReal.add_top_of_ne_bot (hbot₁ x')]; exact le_top
  have e₁ := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential B h₁ hfx'
  have e₂ := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential B h₂ hgx'
  rw [← EReal.coe_toReal hx₁ (hbot₁ x), ← EReal.coe_toReal hx₂ (hbot₂ x),
    ← EReal.coe_toReal hfx' (hbot₁ x'), ← EReal.coe_toReal hgx' (hbot₂ x'),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, map_add]
  linarith

end EpsSubdifferentialExtras

section EpsSubdifferentialWitnesses

/-- Positive `[Nontrivial]` witness: on any nontrivial real inner product space `H`, `0` is a
`1`-approximate subgradient of `z ↦ (‖z‖ : EReal)` at a unit vector `x ≠ 0`. -/
theorem exists_nontrivial_mem_epsSubdifferential (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : H → EReal) (ε : ℝ) (x y : H),
      x ≠ 0 ∧ y ∈ TauCeti.epsSubdifferential (innerₗ H) f ε x := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  let x : H := ‖u‖⁻¹ • u
  have hx_norm : ‖x‖ = 1 := by
    simp [x, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hun.le), inv_mul_cancel₀ hun.ne']
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx_norm
  refine ⟨fun z ↦ (‖z‖ : EReal), 1, x, 0, hx0, ?_⟩
  rw [TauCeti.mem_epsSubdifferential_coe_iff]
  intro x'
  simp only [map_zero, hx_norm]
  linarith [norm_nonneg x']

/-- Negative `[Nontrivial]` separation witness: on any nontrivial real inner product space `H`,
there exist a convex function, `x ≠ 0`, `ε > 0`, and `y` in `∂_ε f(x)` that does NOT belong to
the exact subdifferential `∂f(x)`. -/
theorem exists_nontrivial_mem_epsSubdifferential_not_mem_subdifferential (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : H → EReal) (ε : ℝ) (x y : H),
      0 < ε ∧ y ∈ TauCeti.epsSubdifferential (innerₗ H) f ε x ∧
        y ∉ TauCeti.subdifferential (innerₗ H) f x := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  let x : H := ‖u‖⁻¹ • u
  have hx_norm : ‖x‖ = 1 := by
    simp [x, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hun.le), inv_mul_cancel₀ hun.ne']
  refine ⟨fun z ↦ (‖z‖ : EReal), 1, x, 0, zero_lt_one, ?_, ?_⟩
  · rw [TauCeti.mem_epsSubdifferential_coe_iff]
    intro x'
    simp only [map_zero, hx_norm]
    linarith [norm_nonneg x']
  · rw [TauCeti.mem_subdifferential_coe_iff]
    push Not
    refine ⟨0, ?_⟩
    simp [hx_norm]

end EpsSubdifferentialWitnesses

/-! ### Quadratic growth at proximal / regularized minimizers -/

section ProximalQuadraticGrowth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Quadratic growth / three-point inequality for regularized minimizers** (real step size
`0 < lam`): if `Γ : H → EReal` never takes `⊥`, has convex real epigraph, and `xp` minimizes
`u ↦ Γ u + (‖u - xc‖^2 / (2 * lam) : ℝ)` globally on `H`, then for every `z : H` with
`Γ z ≠ ⊤`, `((Γ xp).toReal + ‖xp - xc‖^2 / (2 * lam)) + ‖z - xp‖^2 / (2 * lam) ≤
(Γ z).toReal + ‖z - xc‖^2 / (2 * lam)`. -/
theorem le_add_norm_sq_of_forall_le {Γ : H → EReal} (hbot : ∀ u, Γ u ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | Γ p.1 ≤ p.2}) {lam : ℝ} (hlam : 0 < lam)
    {xc xp : H}
    (hmin : ∀ u : H,
      Γ xp + ((‖xp - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        Γ u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal))
    {z : H} (hz : Γ z ≠ ⊤) :
    ((Γ xp).toReal + ‖xp - xc‖ ^ 2 / (2 * lam)) + ‖z - xp‖ ^ 2 / (2 * lam) ≤
      (Γ z).toReal + ‖z - xc‖ ^ 2 / (2 * lam) := by
  let τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hlam
  have hxp_mem : xp ∈ TauCeti.moreauYosidaResolvent Γ τ xc := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro u
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xc xp,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xc u,
      dist_eq_norm, dist_eq_norm, norm_sub_rev xc xp, norm_sub_rev xc u]
    exact hmin u
  have hsub := VariationalAnalysis.mem_subdifferential_of_mem_moreauYosidaResolvent
    hτ hbot hconv ⟨z, hz⟩ hxp_mem
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hz
  rw [innerₗ_apply_apply, real_inner_smul_right] at hineq
  have hpol : ‖z - xc‖ ^ 2 =
      ‖xp - xc‖ ^ 2 + 2 * ⟪z - xp, xp - xc⟫_ℝ + ‖z - xp‖ ^ 2 := by
    rw [show z - xc = (xp - xc) + (z - xp) by abel,
      norm_add_sq_real (xp - xc) (z - xp), real_inner_comm]
  have hinv : (τ : ℝ)⁻¹ * ⟪z - xp, xc - xp⟫_ℝ = -(⟪z - xp, xp - xc⟫_ℝ / lam) := by
    rw [show xc - xp = -(xp - xc) by abel, inner_neg_right]
    change lam⁻¹ * (-⟪z - xp, xp - xc⟫_ℝ) = -(⟪z - xp, xp - xc⟫_ℝ / lam)
    ring
  rw [hinv] at hineq
  have hdiv : ⟪z - xp, xp - xc⟫_ℝ / lam =
      ‖z - xc‖ ^ 2 / (2 * lam) - ‖xp - xc‖ ^ 2 / (2 * lam) - ‖z - xp‖ ^ 2 / (2 * lam) := by
    rw [hpol]
    field_simp [hlam.ne']
    ring
  linarith

/-- **Quadratic growth at any Moreau–Yosida resolvent point** `xp ∈ J_τ Γ(xc)` for
`0 < τ : ℝ≥0`. -/
theorem toReal_add_norm_sq_le_of_mem_moreauYosidaResolvent {Γ : H → EReal}
    (hbot : ∀ u, Γ u ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | Γ p.1 ≤ p.2})
    {τ : ℝ≥0} (hτ : 0 < τ) {xc xp : H}
    (hxp : xp ∈ TauCeti.moreauYosidaResolvent Γ τ xc) {z : H} (hz : Γ z ≠ ⊤) :
    ((Γ xp).toReal + ‖xp - xc‖ ^ 2 / (2 * τ)) + ‖z - xp‖ ^ 2 / (2 * τ) ≤
      (Γ z).toReal + ‖z - xc‖ ^ 2 / (2 * τ) := by
  refine le_add_norm_sq_of_forall_le hbot hconv (NNReal.coe_pos.2 hτ) (fun u ↦ ?_) hz
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hxp u
  rwa [dist_eq_norm, dist_eq_norm, norm_sub_rev xc xp, norm_sub_rev xc u] at hmin

/-- **Quadratic growth at `VariationalAnalysis.proximalOp Γ τ xc`** on a Hilbert space. -/
theorem toReal_proximalOp_add_norm_sq_le [CompleteSpace H] {Γ : H → EReal}
    (hΓ : VariationalAnalysis.IsProperPotential Γ)
    (hconv : Convex ℝ {p : H × ℝ | Γ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Γ)
    {τ : ℝ≥0} (hτ : 0 < τ) (xc : H) {z : H} (hz : Γ z ≠ ⊤) :
    ((Γ (VariationalAnalysis.proximalOp Γ τ xc)).toReal +
        ‖VariationalAnalysis.proximalOp Γ τ xc - xc‖ ^ 2 / (2 * τ)) +
        ‖z - VariationalAnalysis.proximalOp Γ τ xc‖ ^ 2 / (2 * τ) ≤
      (Γ z).toReal + ‖z - xc‖ ^ 2 / (2 * τ) :=
  toReal_add_norm_sq_le_of_mem_moreauYosidaResolvent hΓ.ne_bot hconv hτ
    (VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent hΓ hconv hlsc hτ xc) hz

end ProximalQuadraticGrowth

/-! ### Composite affine-plus-$h$ model and proximal resolvent reduction -/

section CompositeLinearModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Composite affine-plus-`h` proximal-linearized bundle model:
`u ↦ (val + ⟪s, u - x₀⟫_ℝ : EReal) + h u`. -/
@[expose] def compositeLinearModel (h : H → EReal) (val : ℝ) (s x₀ : H) (u : H) : EReal :=
  ((val + ⟪s, u - x₀⟫_ℝ : ℝ) : EReal) + h u

/-- Definitional unfolding of `compositeLinearModel`. -/
theorem compositeLinearModel_def (h : H → EReal) (val : ℝ) (s x₀ : H) :
    compositeLinearModel h val s x₀ =
      fun u ↦ ((val + ⟪s, u - x₀⟫_ℝ : ℝ) : EReal) + h u := rfl

/-- Pointwise evaluation formula for `compositeLinearModel`. -/
@[grind =] theorem compositeLinearModel_apply (h : H → EReal) (val : ℝ) (s x₀ u : H) :
    compositeLinearModel h val s x₀ u = ((val + ⟪s, u - x₀⟫_ℝ : ℝ) : EReal) + h u := rfl

/-- `compositeLinearModel h val s x₀ u ≠ ⊥` whenever `h u ≠ ⊥`. -/
theorem compositeLinearModel_ne_bot {h : H → EReal} {u : H} (hu : h u ≠ ⊥)
    (val : ℝ) (s x₀ : H) : compositeLinearModel h val s x₀ u ≠ ⊥ := by
  rw [compositeLinearModel_apply, ne_eq, EReal.add_eq_bot_iff]
  rintro (hcoe | hhu)
  · exact EReal.coe_ne_bot _ hcoe
  · exact hu hhu

/-- `compositeLinearModel h val s x₀ u ≠ ⊤` iff `h u ≠ ⊤`. -/
theorem compositeLinearModel_ne_top_iff (h : H → EReal) (val : ℝ) (s x₀ u : H) :
    compositeLinearModel h val s x₀ u ≠ ⊤ ↔ h u ≠ ⊤ := by
  rw [compositeLinearModel_apply, ne_eq, EReal.add_eq_top_iff]
  simp [EReal.coe_ne_top]

/-- Real-representative evaluation of `compositeLinearModel` when `h u` is finite. -/
theorem toReal_compositeLinearModel {h : H → EReal} {u : H}
    (hbot : h u ≠ ⊥) (htop : h u ≠ ⊤) (val : ℝ) (s x₀ : H) :
    (compositeLinearModel h val s x₀ u).toReal = val + ⟪s, u - x₀⟫_ℝ + (h u).toReal := by
  conv_lhs =>
    rw [compositeLinearModel_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add,
      EReal.toReal_coe]

/-- Properness of `compositeLinearModel h val s x₀` from properness of `h`. -/
theorem isProperPotential_compositeLinearModel {h : H → EReal}
    (hh : VariationalAnalysis.IsProperPotential h) (val : ℝ) (s x₀ : H) :
    VariationalAnalysis.IsProperPotential (compositeLinearModel h val s x₀) := by
  refine ⟨fun u ↦ compositeLinearModel_ne_bot (hh.ne_bot u) val s x₀, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hh.exists_ne_top
  exact ⟨z₀, (compositeLinearModel_ne_top_iff h val s x₀ z₀).2 hz₀⟩

/-- Epigraphical convexity of `compositeLinearModel h val s x₀` from convexity of `h`. -/
theorem convex_epigraph_compositeLinearModel {h : H → EReal}
    (hh : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (val : ℝ) (s x₀ : H) :
    Convex ℝ {p : H × ℝ | compositeLinearModel h val s x₀ p.1 ≤ p.2} := by
  have heq : {p : H × ℝ | compositeLinearModel h val s x₀ p.1 ≤ p.2} =
      {p : H × ℝ |
        h p.1 + ((innerₗ H p.1 s + (val - ⟪s, x₀⟫_ℝ) : ℝ) : EReal) ≤ p.2} := by
    ext ⟨u, r⟩
    simp only [Set.mem_ofPred_eq, compositeLinearModel_apply, innerₗ_apply_apply]
    have hlin : val + ⟪s, u - x₀⟫_ℝ = ⟪u, s⟫_ℝ + (val - ⟪s, x₀⟫_ℝ) := by
      rw [inner_sub_right, real_inner_comm s u]
      ring
    rw [add_comm, hlin]
  rw [heq]
  exact (TauCeti.convex_epigraph_add_affine_iff (innerₗ H) s (val - ⟪s, x₀⟫_ℝ)).2 hh

private lemma lowerSemicontinuousAt_coe_add {α : Type*} [TopologicalSpace α]
    {f : α → EReal} {g : α → ℝ} {z₀ : α}
    (hf : LowerSemicontinuousAt f z₀) (hg : ContinuousAt g z₀) :
    LowerSemicontinuousAt (fun z ↦ (g z : EReal) + f z) z₀ := fun c hc ↦ by
  change c < (g z₀ : EReal) + f z₀ at hc
  generalize hfz : f z₀ = w at hc
  induction w with
  | bot => rw [EReal.add_bot] at hc; exact False.elim (not_lt_bot hc)
  | top =>
    obtain ⟨r, hcr⟩ : ∃ r : ℝ, c < (r : EReal) := by
      induction c with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | top => simp [EReal.add_top_of_ne_bot] at hc
      | coe s => exact ⟨s + 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have h1 := (tendsto_order.1 hg.tendsto).1 (g z₀ - 1) (by linarith)
    have hlt_top : ((r - g z₀ + 1 : ℝ) : EReal) < f z₀ := by rw [hfz]; exact EReal.coe_lt_top _
    filter_upwards [h1, hf _ hlt_top] with z hz1 hz2
    refine hcr.trans_le
      ((?_ : (r : EReal) ≤ (g z : EReal) + ((r - g z₀ + 1 : ℝ) : EReal)).trans
        (add_le_add_right hz2.le (g z : EReal)))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  | coe a =>
    rw [← EReal.coe_add] at hc
    obtain ⟨t, hct, ht_lt⟩ : ∃ t : ℝ, c < (t : EReal) ∧ t < g z₀ + a := by
      induction c with
      | bot => exact ⟨g z₀ + a - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact False.elim (not_top_lt hc)
      | coe r =>
        rw [EReal.coe_lt_coe_iff] at hc
        exact ⟨(r + (g z₀ + a)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    let δ : ℝ := (g z₀ + a - t) / 2
    have h1 : ∀ᶠ z in 𝓝 z₀, g z₀ - δ < g z :=
      (tendsto_order.1 hg.tendsto).1 (g z₀ - δ) (by dsimp only [δ]; linarith)
    have hlt_a : ((a - δ : ℝ) : EReal) < f z₀ := by
      rw [hfz, EReal.coe_lt_coe_iff]; dsimp only [δ]; linarith
    filter_upwards [h1, hf _ hlt_a] with z hz1 hz2
    refine hct.trans_le ((?_ : (t : EReal) ≤ (g z : EReal) + ((a - δ : ℝ) : EReal)).trans
      (add_le_add_right hz2.le (g z : EReal)))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp only [δ] at hz1 ⊢; linarith

/-- Lower semicontinuity of `compositeLinearModel h val s x₀` when `h` is lower semicontinuous. -/
theorem lowerSemicontinuous_compositeLinearModel {h : H → EReal}
    (hlsc : LowerSemicontinuous h) (val : ℝ) (s x₀ : H) :
    LowerSemicontinuous (compositeLinearModel h val s x₀) := fun z₀ ↦ by
  have hg : Continuous (fun u : H ↦ val + ⟪s, u - x₀⟫_ℝ) :=
    continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))
  exact lowerSemicontinuousAt_coe_add (hlsc z₀) hg.continuousAt

/-- **Single-resolvent reduction identity**: the proximal step for the affine-tilted model
`compositeLinearModel h val s x₀` at center `xc` with parameter `τ > 0` equals the proximal
step for `h` at the shifted center `xc - (τ : ℝ) • s`. -/
theorem proximalOp_compositeLinearModel [CompleteSpace H] {h : H → EReal}
    (hh : VariationalAnalysis.IsProperPotential h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hlsc : LowerSemicontinuous h)
    {τ : ℝ≥0} (hτ : 0 < τ) (val : ℝ) (s x₀ xc : H) :
    VariationalAnalysis.proximalOp (compositeLinearModel h val s x₀) τ xc =
      VariationalAnalysis.proximalOp h τ (xc - (τ : ℝ) • s) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let p := VariationalAnalysis.proximalOp h τ (xc - (τ : ℝ) • s)
  have hp_sub : (τ : ℝ)⁻¹ • ((xc - (τ : ℝ) • s) - p) ∈
      TauCeti.subdifferential (innerₗ H) h p :=
    VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hh hconv hlsc hτ
      (xc - (τ : ℝ) • s)
  have hcomp_sub : (τ : ℝ)⁻¹ • (xc - p) ∈
      TauCeti.subdifferential (innerₗ H) (compositeLinearModel h val s x₀) p := by
    have heq : compositeLinearModel h val s x₀ =
        fun u ↦ h u + ((innerₗ H u s + (val - ⟪s, x₀⟫_ℝ) : ℝ) : EReal) := by
      ext u; simp only [compositeLinearModel_apply, innerₗ_apply_apply]
      have hlin : val + ⟪s, u - x₀⟫_ℝ = ⟪u, s⟫_ℝ + (val - ⟪s, x₀⟫_ℝ) := by
        rw [inner_sub_right, real_inner_comm s u]; ring
      rw [add_comm, hlin]
    rw [heq, TauCeti.mem_subdifferential_add_affine_iff]
    have hshift : (τ : ℝ)⁻¹ • (xc - p) - s =
        (τ : ℝ)⁻¹ • ((xc - (τ : ℝ) • s) - p) := by
      rw [smul_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]; abel
    rwa [hshift]
  exact ((VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_compositeLinearModel hh val s x₀)
    (convex_epigraph_compositeLinearModel hconv val s x₀)
    (lowerSemicontinuous_compositeLinearModel hlsc val s x₀) hτ).2 hcomp_sub).symm

end CompositeLinearModel

/-! ### Convex-combination bundle aggregation -/

section BundleConvexComb

variable {E : Type*}

/-- Convex-combination aggregation of two extended-real models:
`u ↦ ((1 - τ : ℝ) : EReal) * Γ₁ u + (τ : EReal) * Γ₂ u`. -/
@[expose] def bundleConvexComb (τ : ℝ) (Γ₁ Γ₂ : E → EReal) (u : E) : EReal :=
  ((1 - τ : ℝ) : EReal) * Γ₁ u + (τ : EReal) * Γ₂ u

/-- Definitional unfolding of `bundleConvexComb`. -/
theorem bundleConvexComb_def (τ : ℝ) (Γ₁ Γ₂ : E → EReal) :
    bundleConvexComb τ Γ₁ Γ₂ =
      fun u ↦ ((1 - τ : ℝ) : EReal) * Γ₁ u + (τ : EReal) * Γ₂ u := rfl

/-- Pointwise evaluation formula for `bundleConvexComb`. -/
@[grind =] theorem bundleConvexComb_apply (τ : ℝ) (Γ₁ Γ₂ : E → EReal) (u : E) :
    bundleConvexComb τ Γ₁ Γ₂ u =
      ((1 - τ : ℝ) : EReal) * Γ₁ u + (τ : EReal) * Γ₂ u := rfl

private lemma coe_mul_ne_bot_of_nonneg {c : ℝ} (hc : 0 ≤ c) {z : EReal} (hz : z ≠ ⊥) :
    (c : EReal) * z ≠ ⊥ := by
  induction z with
  | bot => exact absurd rfl hz
  | coe _ => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top =>
    rcases eq_or_lt_of_le hc with rfl | h
    · simp
    · rw [EReal.coe_mul_top_of_pos h]; exact top_ne_bot

private lemma coe_mul_eq_top_of_pos_iff {c : ℝ} (hc : 0 < c) {z : EReal} :
    (c : EReal) * z = ⊤ ↔ z = ⊤ := by
  induction z with
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | coe _ => simp [← EReal.coe_mul]

/-- For `0 ≤ τ ≤ 1`, `bundleConvexComb τ Γ₁ Γ₂ u ≠ ⊥` whenever `Γ₁ u ≠ ⊥` and `Γ₂ u ≠ ⊥`. -/
theorem bundleConvexComb_ne_bot {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {Γ₁ Γ₂ : E → EReal} {u : E} (h₁ : Γ₁ u ≠ ⊥) (h₂ : Γ₂ u ≠ ⊥) :
    bundleConvexComb τ Γ₁ Γ₂ u ≠ ⊥ :=
  EReal.add_ne_bot_iff.2
    ⟨coe_mul_ne_bot_of_nonneg (sub_nonneg.2 hτ1) h₁, coe_mul_ne_bot_of_nonneg hτ0 h₂⟩

/-- For `0 < τ < 1` and components never `⊥` at `u`, `bundleConvexComb τ Γ₁ Γ₂ u ≠ ⊤` iff
`Γ₁ u ≠ ⊤ ∧ Γ₂ u ≠ ⊤`. -/
theorem bundleConvexComb_ne_top_iff {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {Γ₁ Γ₂ : E → EReal} {u : E} (hb₁ : Γ₁ u ≠ ⊥) (hb₂ : Γ₂ u ≠ ⊥) :
    bundleConvexComb τ Γ₁ Γ₂ u ≠ ⊤ ↔ Γ₁ u ≠ ⊤ ∧ Γ₂ u ≠ ⊤ := by
  have hm₁ := coe_mul_ne_bot_of_nonneg (sub_nonneg.2 hτ1.le) hb₁
  have hm₂ := coe_mul_ne_bot_of_nonneg hτ0.le hb₂
  rw [bundleConvexComb_apply, ne_eq, EReal.add_eq_top_iff]
  simp only [hm₁, hm₂, ne_eq, not_false_eq_true, and_true, true_and,
    coe_mul_eq_top_of_pos_iff (sub_pos.2 hτ1), coe_mul_eq_top_of_pos_iff hτ0, not_or]

/-- Real-representative evaluation of `bundleConvexComb` when both components are finite. -/
theorem toReal_bundleConvexComb (τ : ℝ) {Γ₁ Γ₂ : E → EReal} {u : E}
    (hb₁ : Γ₁ u ≠ ⊥) (ht₁ : Γ₁ u ≠ ⊤) (hb₂ : Γ₂ u ≠ ⊥) (ht₂ : Γ₂ u ≠ ⊤) :
    (bundleConvexComb τ Γ₁ Γ₂ u).toReal =
      (1 - τ) * (Γ₁ u).toReal + τ * (Γ₂ u).toReal := by
  conv_lhs =>
    rw [bundleConvexComb_apply, ← EReal.coe_toReal ht₁ hb₁, ← EReal.coe_toReal ht₂ hb₂,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]

/-- Properness of `bundleConvexComb τ Γ₁ Γ₂` for `0 < τ < 1` when both components never
take `⊥` and share a common point of finite value. -/
theorem isProperPotential_bundleConvexComb {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {Γ₁ Γ₂ : E → EReal} (hb₁ : ∀ u, Γ₁ u ≠ ⊥) (hb₂ : ∀ u, Γ₂ u ≠ ⊥)
    (hdom : ∃ z₀, Γ₁ z₀ ≠ ⊤ ∧ Γ₂ z₀ ≠ ⊤) :
    VariationalAnalysis.IsProperPotential (bundleConvexComb τ Γ₁ Γ₂) := by
  refine ⟨fun u ↦ bundleConvexComb_ne_bot hτ0.le hτ1.le (hb₁ u) (hb₂ u), ?_⟩
  obtain ⟨z₀, hz₁, hz₂⟩ := hdom
  exact ⟨z₀, (bundleConvexComb_ne_top_iff hτ0 hτ1 (hb₁ z₀) (hb₂ z₀)).2 ⟨hz₁, hz₂⟩⟩

/-- Epigraphical convexity of `bundleConvexComb τ Γ₁ Γ₂` for `0 < τ < 1` when `Γ₁` and `Γ₂`
never take `⊥` and have convex real epigraphs. -/
theorem convex_epigraph_bundleConvexComb [AddCommMonoid E] [SMul ℝ E]
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {Γ₁ Γ₂ : E → EReal}
    (hb₁ : ∀ u, Γ₁ u ≠ ⊥) (hb₂ : ∀ u, Γ₂ u ≠ ⊥)
    (hc₁ : Convex ℝ {p : E × ℝ | Γ₁ p.1 ≤ p.2})
    (hc₂ : Convex ℝ {p : E × ℝ | Γ₂ p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | bundleConvexComb τ Γ₁ Γ₂ p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  obtain ⟨hp₁, hp₂⟩ := (bundleConvexComb_ne_top_iff hτ0 hτ1 (hb₁ p.1) (hb₂ p.1)).1
    (ne_top_of_le_ne_top (EReal.coe_ne_top p.2) hp)
  obtain ⟨hq₁, hq₂⟩ := (bundleConvexComb_ne_top_iff hτ0 hτ1 (hb₁ q.1) (hb₂ q.1)).1
    (ne_top_of_le_ne_top (EReal.coe_ne_top q.2) hq)
  have hcomb₁ := TauCeti.le_coe_of_convex_epigraph hc₁ hp₁ hq₁ ha hb hab
  have hcomb₂ := TauCeti.le_coe_of_convex_epigraph hc₂ hp₂ hq₂ ha hb hab
  have hp_real : (1 - τ) * (Γ₁ p.1).toReal + τ * (Γ₂ p.1).toReal ≤ p.2 := by
    rw [← toReal_bundleConvexComb τ (hb₁ p.1) hp₁ (hb₂ p.1) hp₂]
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hp
      (bundleConvexComb_ne_bot hτ0.le hτ1.le (hb₁ p.1) (hb₂ p.1)) (EReal.coe_ne_top p.2)
  have hq_real : (1 - τ) * (Γ₁ q.1).toReal + τ * (Γ₂ q.1).toReal ≤ q.2 := by
    rw [← toReal_bundleConvexComb τ (hb₁ q.1) hq₁ (hb₂ q.1) hq₂]
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hq
      (bundleConvexComb_ne_bot hτ0.le hτ1.le (hb₁ q.1) (hb₂ q.1)) (EReal.coe_ne_top q.2)
  have hmul₁ := mul_le_mul_of_nonneg_left hcomb₁ (EReal.coe_nonneg.2 (sub_nonneg.2 hτ1.le))
  have hmul₂ := mul_le_mul_of_nonneg_left hcomb₂ (EReal.coe_nonneg.2 hτ0.le)
  have hsum : bundleConvexComb τ Γ₁ Γ₂ (a • p.1 + b • q.1) ≤
      (((1 - τ) * (a * (Γ₁ p.1).toReal + b * (Γ₁ q.1).toReal) +
        τ * (a * (Γ₂ p.1).toReal + b * (Γ₂ q.1).toReal) : ℝ) : EReal) := by
    calc bundleConvexComb τ Γ₁ Γ₂ (a • p.1 + b • q.1)
        = ((1 - τ : ℝ) : EReal) * Γ₁ (a • p.1 + b • q.1) +
            (τ : EReal) * Γ₂ (a • p.1 + b • q.1) := rfl
      _ ≤ ((1 - τ : ℝ) : EReal) *
            ((a * (Γ₁ p.1).toReal + b * (Γ₁ q.1).toReal : ℝ) : EReal) +
            (τ : EReal) * ((a * (Γ₂ p.1).toReal + b * (Γ₂ q.1).toReal : ℝ) : EReal) :=
          add_le_add hmul₁ hmul₂
      _ = _ := by rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  exact hsum.trans (EReal.coe_le_coe_iff.2 (by nlinarith))

private lemma coe_mul_lt_iff_of_pos {c : ℝ} (hc : 0 < c) (a x : EReal) :
    a < (c : EReal) * x ↔ ((c⁻¹ : ℝ) : EReal) * a < x := by
  have hcancel1 : ((c : EReal) * (((c⁻¹ : ℝ) : EReal) * a)) = a := by
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]
  have hcancel2 : (((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x)) = x := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
  refine ⟨fun h ↦ not_le.1 fun hle ↦ not_le.2 h
      (hcancel1 ▸ (EReal.coe_mul_le_coe_mul_iff hc x _).2 hle),
    fun h ↦ not_le.1 fun hle ↦ not_le.2 h
      (hcancel2 ▸ (EReal.coe_mul_le_coe_mul_iff (inv_pos.2 hc) _ a).2 hle)⟩

private lemma lowerSemicontinuous_coe_mul_of_pos [TopologicalSpace E] {c : ℝ} (hc : 0 < c)
    {f : E → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun u ↦ (c : EReal) * f u) := fun u a ha ↦ by
  have hdiv : ((c⁻¹ : ℝ) : EReal) * a < f u := (coe_mul_lt_iff_of_pos hc a (f u)).1 ha
  filter_upwards [hf u (((c⁻¹ : ℝ) : EReal) * a) hdiv] with z hz
  exact (coe_mul_lt_iff_of_pos hc a (f z)).2 hz

/-- Lower semicontinuity of `bundleConvexComb τ Γ₁ Γ₂` for `0 < τ < 1` when `Γ₁` and `Γ₂`
are lower semicontinuous and never take `⊥`. -/
theorem lowerSemicontinuous_bundleConvexComb [TopologicalSpace E]
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {Γ₁ Γ₂ : E → EReal}
    (hb₁ : ∀ u, Γ₁ u ≠ ⊥) (hb₂ : ∀ u, Γ₂ u ≠ ⊥)
    (hlsc₁ : LowerSemicontinuous Γ₁) (hlsc₂ : LowerSemicontinuous Γ₂) :
    LowerSemicontinuous (bundleConvexComb τ Γ₁ Γ₂) := by
  have h1 : LowerSemicontinuous (fun u ↦ ((1 - τ : ℝ) : EReal) * Γ₁ u) :=
    lowerSemicontinuous_coe_mul_of_pos (sub_pos.2 hτ1) hlsc₁
  have h2 : LowerSemicontinuous (fun u ↦ (τ : EReal) * Γ₂ u) :=
    lowerSemicontinuous_coe_mul_of_pos hτ0 hlsc₂
  exact h1.add' h2 fun u ↦ EReal.continuousAt_add
    (.inr (coe_mul_ne_bot_of_nonneg hτ0.le (hb₂ u)))
    (.inl (coe_mul_ne_bot_of_nonneg (sub_nonneg.2 hτ1.le) (hb₁ u)))

end BundleConvexComb

end PaperLib.Optimization

end

end
