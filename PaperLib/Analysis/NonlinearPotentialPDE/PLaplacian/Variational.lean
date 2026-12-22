module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import TauCeti.Analysis.Variational.BoundedSublevels
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Quasiconvex
import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Variational.DirectMethod

/-!
# `p`-Poincaré Coercivity, Variational Solvability, Weak Comparison, and Radial Solutions

This module establishes `p`-Poincaré coercivity (`SupportsPPoincare`), the inhomogeneous
`p`-Dirichlet action functional (`pDirichletAction`), its Euler–Lagrange characterization,
existence and uniqueness of weak `p`-Dirichlet solutions via the direct method, the weak
comparison principle, Euclidean slab and ball specializations, distributional `p`-harmonicity
away from `0` of the classical radial fundamental profile, and non-vacuity/separation witnesses on
the planar unit disk.

## Main declarations

* `TauCeti.PDE.SupportsPPoincare`,
  `TauCeti.PDE.SupportsPPoincare.norm_le_one_add_mul_norm_gradient`,
  `TauCeti.PDE.SupportsPPoincare.eq_zero_of_gradient_eq_zero`, `TauCeti.PDE.subToW1p0OrZero`,
  `TauCeti.PDE.pDirichletAction`, `TauCeti.PDE.isClosed_affineDirichletSet`,
  `TauCeti.PDE.convex_affineDirichletSet`, `TauCeti.PDE.continuousOn_pDirichletAction`,
  `TauCeti.PDE.convexOn_pDirichletAction`,
  `TauCeti.PDE.hasBoundedSublevelsOn_pDirichletAction_of_subset_affine`.
* `TauCeti.PDE.isWeakPLaplaceDirichletSol_iff_isMinOn`,
  `TauCeti.PDE.isWeakPLaplaceDirichletSol_iff_forall_le`,
  `TauCeti.PDE.existsUnique_isWeakPLaplaceDirichletSol`,
  `TauCeti.PDE.ae_le_of_isWeakPSubsolution_of_isWeakPSupersolution`.
* `TauCeti.PDE.supportsPPoincare_of_subset_slab`, `TauCeti.PDE.supportsPPoincare_of_subset_ball`,
  `TauCeti.PDE.existsUnique_isWeakPLaplaceDirichletSol_of_subset_slab`,
  `TauCeti.PDE.existsUnique_isWeakPLaplaceDirichletSol_of_subset_ball`.
* `TauCeti.PDE.radialFundamentalProfile`, `TauCeti.PDE.contDiffAt_radialFundamentalProfile`,
  `TauCeti.PDE.hasFDerivAt_radialFundamentalProfile`,
  `TauCeti.PDE.gradient_radialFundamentalProfile`,
  `TauCeti.PDE.pLaplaceVec_gradient_radialFundamentalProfile`,
  `TauCeti.PDE.integral_inner_pLaplaceVec_gradient_radialFundamentalProfile_eq_zero`.
* `TauCeti.PDE.unitBallR2`, `TauCeti.PDE.not_supportsPPoincare_unitBallR2_zero`,
  `TauCeti.PDE.exists_weakPLaplace_witnesses_unitBallR2`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### `p`-Poincaré coercivity, variational solvability, and weak comparison -/

namespace TauCeti.PDE

section PoincareDef

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- An open set `Ω ⊆ E` supports a `p`-Poincaré inequality on `W^{1,p}_0(Ω, m)` with constant
`C_P` if `0 ≤ C_P` and `‖φ‖_{L^p(Ω)} ≤ C_P * ‖∇φ‖_{L^p(Ω)}` for every `φ ∈ W^{1,p}_0(Ω, m)`. -/
def SupportsPPoincare (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (C_P : ℝ) : Prop :=
  0 ≤ C_P ∧ ∀ ⦃u : W1p m Ω p⦄, u ∈ w1p0Submodule m Ω p → ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖

/-- Definitional characterization of `SupportsPPoincare m Ω p C_P`. -/
theorem supportsPPoincare_def (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (C_P : ℝ) : SupportsPPoincare m Ω p C_P ↔
      0 ≤ C_P ∧ ∀ ⦃u : W1p m Ω p⦄, u ∈ w1p0Submodule m Ω p →
        ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖ := by rfl

end PoincareDef

section VariationalAndComparison

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Equivalence characterizing `SupportsPPoincare m Ω p C_P` via nonnegativity of `C_P` and the
`L^p`-norm Poincaré bound on `W^{1,p}_0(Ω, m)`. -/
@[grind =] theorem supportsPPoincare_iff {C_P : ℝ} : SupportsPPoincare m Ω p C_P ↔
    0 ≤ C_P ∧ ∀ ⦃u : W1p m Ω p⦄, u ∈ w1p0Submodule m Ω p →
      ‖W1p.value u‖ ≤ C_P * ‖W1p.gradient u‖ := by rfl

/-- Full Sobolev-norm bound `‖u‖ ≤ (1 + C_P) * ‖∇u‖` on `W^{1,p}_0(Ω, m)` under
`SupportsPPoincare m Ω p C_P`. -/
theorem SupportsPPoincare.norm_le_one_add_mul_norm_gradient {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {u : W1p m Ω p} (hu : u ∈ w1p0Submodule m Ω p) :
    ‖u‖ ≤ (1 + C_P) * ‖W1p.gradient u‖ := by
  linarith [W1p.norm_le_norm_value_add_norm_gradient u, hP.2 hu]

/-- Under `SupportsPPoincare m Ω p C_P`, any `u ∈ W^{1,p}_0(Ω, m)` with zero weak gradient
vanishes in `W^{1,p}(Ω, m)`. -/
theorem SupportsPPoincare.eq_zero_of_gradient_eq_zero {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {u : W1p m Ω p} (hu : u ∈ w1p0Submodule m Ω p)
    (hgrad : W1p.gradient u = 0) : u = 0 := by
  have hle := hP.norm_le_one_add_mul_norm_gradient hu
  rw [hgrad, norm_zero, mul_zero] at hle; exact norm_le_zero_iff.mp hle

/-- Inclusion of `v - g` into `W1p0 m Ω p`, mapped to `0` outside `{v | v - g ∈ W^{1,p}_0}`. -/
def subToW1p0OrZero (g v : W1p m Ω p) : W1p0 m Ω p := by
  classical exact if hv : v - g ∈ w1p0Submodule m Ω p then ⟨v - g, hv⟩ else 0

/-- Evaluation of `subToW1p0OrZero g v` when `v - g ∈ W^{1,p}_0(Ω, m)`. -/
@[simp, grind =] theorem subToW1p0OrZero_of_mem {g v : W1p m Ω p}
    (hv : v - g ∈ w1p0Submodule m Ω p) : subToW1p0OrZero g v = ⟨v - g, hv⟩ := by
  classical simp [subToW1p0OrZero, hv]

/-- The inhomogeneous `p`-Dirichlet action functional `J_{g, ℓ}(v) = E_p(v) - ℓ(v - g)` on
`W^{1,p}(Ω, m)`. -/
def pDirichletAction (g : W1p m Ω p) (ℓ : StrongDual ℝ (W1p0 m Ω p)) (v : W1p m Ω p) : ℝ :=
  pDirichletEnergy v - ℓ (subToW1p0OrZero g v)

/-- Definitional unfolding of `pDirichletAction g ℓ v`. -/
theorem pDirichletAction_def (g : W1p m Ω p) (ℓ : StrongDual ℝ (W1p0 m Ω p)) (v : W1p m Ω p) :
    pDirichletAction g ℓ v = pDirichletEnergy v - ℓ (subToW1p0OrZero g v) := by rfl

/-- Evaluation of `pDirichletAction g ℓ v` on the affine Dirichlet class `g + W^{1,p}_0(Ω, m)`. -/
@[simp, grind =] theorem pDirichletAction_of_mem {g : W1p m Ω p} {ℓ : StrongDual ℝ (W1p0 m Ω p)}
    {v : W1p m Ω p} (hv : v - g ∈ w1p0Submodule m Ω p) :
    pDirichletAction g ℓ v = pDirichletEnergy v - ℓ ⟨v - g, hv⟩ := by
  rw [pDirichletAction, subToW1p0OrZero_of_mem hv]

/-- Affine parameterization `pDirichletAction g ℓ (g + w) = E_p(g + w) - ℓ(w)` for `w ∈ W1p0`. -/
theorem pDirichletAction_add_coe (g : W1p m Ω p) (ℓ : StrongDual ℝ (W1p0 m Ω p))
    (w : W1p0 m Ω p) : pDirichletAction g ℓ (g + (w : W1p m Ω p)) =
      pDirichletEnergy (g + (w : W1p m Ω p)) - ℓ w := by
  have hmem : g + (w : W1p m Ω p) - g ∈ w1p0Submodule m Ω p := by
    rw [add_sub_cancel_left]; exact w.property
  rw [pDirichletAction_of_mem hmem]
  exact congrArg (pDirichletEnergy (g + (w : W1p m Ω p)) - ℓ ·)
    (Subtype.ext (add_sub_cancel_left g (w : W1p m Ω p)))

/-- The affine Dirichlet class `{v ∈ W^{1,p}(Ω, m) | v - g ∈ W^{1,p}_0(Ω, m)}` is norm-closed. -/
theorem isClosed_affineDirichletSet (g : W1p m Ω p) :
    IsClosed {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p} :=
  (w1p0Submodule m Ω p).isClosed.preimage (continuous_id.sub continuous_const)

/-- The affine Dirichlet class `{v ∈ W^{1,p}(Ω, m) | v - g ∈ W^{1,p}_0(Ω, m)}` is convex. -/
theorem convex_affineDirichletSet (g : W1p m Ω p) :
    Convex ℝ {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p} := fun v₁ hv₁ v₂ hv₂ a b _ _ hab ↦ by
  have heq : a • v₁ + b • v₂ - g = a • (v₁ - g) + b • (v₂ - g) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [mem_ofPred_eq, heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a hv₁) (Submodule.smul_mem _ b hv₂)

/-- Continuity of `pDirichletAction g ℓ` on any subset `S` of the affine Dirichlet class. -/
theorem continuousOn_pDirichletAction (hp_top : p ≠ ∞) (g : W1p m Ω p)
    (ℓ : StrongDual ℝ (W1p0 m Ω p)) {S : Set (W1p m Ω p)}
    (hS : S ⊆ {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p}) :
    ContinuousOn (pDirichletAction g ℓ) S := by
  let A := {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p}
  have hcont_A : ContinuousOn (pDirichletAction g ℓ) A := by
    rw [continuousOn_iff_continuous_domRestrict, show A.domRestrict (pDirichletAction g ℓ) =
      fun x : A ↦ pDirichletEnergy x.val - ℓ ⟨x.val - g, x.property⟩ from
        funext fun x ↦ pDirichletAction_of_mem x.property]
    exact ((continuous_pDirichletEnergy hp_top).comp continuous_subtypeVal).sub
      (ℓ.continuous.comp (Continuous.subtype_mk (continuous_subtypeVal.sub continuous_const) _))
  exact hcont_A.mono hS

/-- Convexity of `pDirichletAction g ℓ` on any convex subset `S` of the affine Dirichlet class. -/
theorem convexOn_pDirichletAction (hp_top : p ≠ ∞) (g : W1p m Ω p)
    (ℓ : StrongDual ℝ (W1p0 m Ω p)) {S : Set (W1p m Ω p)} (hS_conv : Convex ℝ S)
    (hS : S ⊆ {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p}) :
    ConvexOn ℝ S (pDirichletAction g ℓ) := by
  refine ⟨hS_conv, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
  have hv_comb : a • v₁ + b • v₂ - g ∈ w1p0Submodule m Ω p :=
    convex_affineDirichletSet g (hS hv₁) (hS hv₂) ha hb hab
  have hsub_eq : (⟨a • v₁ + b • v₂ - g, hv_comb⟩ : W1p0 m Ω p) =
      a • ⟨v₁ - g, hS hv₁⟩ + b • ⟨v₂ - g, hS hv₂⟩ := Subtype.ext <| by
    dsimp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [pDirichletAction_of_mem hv_comb, pDirichletAction_of_mem (hS hv₁),
    pDirichletAction_of_mem (hS hv₂), hsub_eq, map_add, map_smul, map_smul]
  have hE := (convexOn_univ_pDirichletEnergy hp_top).2 (mem_univ v₁) (mem_univ v₂) ha hb hab
  simp only [smul_eq_mul] at hE ⊢; linarith

/-- **Bounded sublevels of the inhomogeneous `p`-Dirichlet action on affine-compatible sets.**
Under `SupportsPPoincare m Ω p C_P` and `1 < p < ∞`, `pDirichletAction g ℓ` has bounded sublevels
on every subset `S ⊆ {v ∈ W^{1,p}(Ω, m) | v - g ∈ W^{1,p}_0(Ω, m)}`. -/
theorem hasBoundedSublevelsOn_pDirichletAction_of_subset_affine (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω p C_P) (g : W1p m Ω p)
    (ℓ : StrongDual ℝ (W1p0 m Ω p)) {S : Set (W1p m Ω p)}
    (hS : S ⊆ {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p}) :
    HasBoundedSublevelsOn (pDirichletAction g ℓ) S := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hp1_pos : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
  have hC1_pos : 0 < 1 + C_P := by linarith [hP.1]
  set c₀ : ℝ := 1 / (2 ^ (p.toReal - 1) * p.toReal * (1 + C_P) ^ p.toReal)
  have hc₀ : 0 < c₀ := by positivity
  set β₀ : ℝ := ‖W1p.gradient g‖ ^ p.toReal / p.toReal
  have hgrowth_w : ∀ w : W1p0 m Ω p,
      c₀ * ‖w‖ ^ p.toReal - β₀ ≤ pDirichletEnergy (g + (w : W1p m Ω p)) := fun w ↦ by
    have hw_tri : ‖W1p.gradient (w : W1p m Ω p)‖ ≤
        ‖W1p.gradient (g + (w : W1p m Ω p))‖ + ‖W1p.gradient g‖ := by
      have heq : W1p.gradient (w : W1p m Ω p) =
          W1p.gradient (g + (w : W1p m Ω p)) - W1p.gradient g := by
        rw [map_add, add_sub_cancel_left]
      rw [heq]; exact norm_sub_le _ _
    have hrpow_sum : ‖W1p.gradient (w : W1p m Ω p)‖ ^ p.toReal ≤
        2 ^ (p.toReal - 1) *
          (‖W1p.gradient (g + (w : W1p m Ω p))‖ ^ p.toReal + ‖W1p.gradient g‖ ^ p.toReal) := by
      have hconv := (convexOn_rpow hp_gt.le).2 (norm_nonneg (W1p.gradient (g + (w : W1p m Ω p))))
        (norm_nonneg (W1p.gradient g)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hmid : ((‖W1p.gradient (g + (w : W1p m Ω p))‖ + ‖W1p.gradient g‖) / 2) ^ p.toReal ≤
          (‖W1p.gradient (g + (w : W1p m Ω p))‖ ^ p.toReal +
            ‖W1p.gradient g‖ ^ p.toReal) / 2 := by simpa [div_eq_inv_mul, mul_add] using hconv
      rw [Real.div_rpow (by positivity) zero_le_two,
        div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ p.toReal)] at hmid
      have h2split : (2 : ℝ) ^ p.toReal / 2 = 2 ^ (p.toReal - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one 2, ← Real.rpow_add zero_lt_two]; rfl
      refine (Real.rpow_le_rpow (norm_nonneg _) hw_tri hp_pos.le).trans (hmid.trans_eq ?_)
      linear_combination (‖W1p.gradient (g + (w : W1p m Ω p))‖ ^ p.toReal +
        ‖W1p.gradient g‖ ^ p.toReal) * h2split
    have hpoin_pow : ‖w‖ ^ p.toReal ≤
        (1 + C_P) ^ p.toReal * ‖W1p.gradient (w : W1p m Ω p)‖ ^ p.toReal :=
      (Real.rpow_le_rpow (norm_nonneg w) (hP.norm_le_one_add_mul_norm_gradient w.property)
        hp_pos.le).trans_eq (Real.mul_rpow hC1_pos.le (norm_nonneg _))
    have hD_pos : 0 < 2 ^ (p.toReal - 1) * p.toReal * (1 + C_P) ^ p.toReal := by positivity
    have hmain : c₀ * ‖w‖ ^ p.toReal ≤ pDirichletEnergy (g + (w : W1p m Ω p)) + β₀ := by
      dsimp only [c₀, β₀]; rw [pDirichletEnergy_def, one_div_mul_eq_div, div_le_iff₀ hD_pos]
      refine hpoin_pow.trans ((mul_le_mul_of_nonneg_left hrpow_sum (by positivity)).trans_eq ?_)
      field_simp [hp_pos.ne']
    linarith
  refine hasBoundedSublevelsOn_iff.mpr fun t ↦ isBounded_iff_forall_norm_le.mpr ?_
  let M : ℝ := max 1 (max ((2 * ‖ℓ‖ / c₀) ^ (p.toReal - 1)⁻¹)
    ((2 * max (t + β₀) 0 / c₀) ^ p.toReal⁻¹))
  refine ⟨‖g‖ + M, fun v ⟨hvS, hvt⟩ ↦ ?_⟩
  let w : W1p0 m Ω p := ⟨v - g, hS hvS⟩
  have hgv : g + (w : W1p m Ω p) = v := add_sub_cancel g v
  have hact : pDirichletAction g ℓ v = pDirichletEnergy (g + (w : W1p m Ω p)) - ℓ w := by
    rw [← hgv, pDirichletAction_add_coe, hgv]
  have hle_sum : c₀ * ‖w‖ ^ p.toReal ≤ ‖ℓ‖ * ‖w‖ + (t + β₀) := by
    have h1 := hgrowth_w w
    have h2 : ℓ w ≤ ‖ℓ‖ * ‖w‖ := (le_abs_self (ℓ w)).trans (ℓ.le_opNorm w)
    linarith [hact ▸ hvt]
  have hw_norm : ‖w‖ ≤ M := by
    by_contra hlt
    rw [not_le] at hlt
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans ((le_max_left _ _).trans_lt hlt)
    have hterm1 : ‖ℓ‖ * ‖w‖ ≤ (c₀ / 2) * ‖w‖ ^ p.toReal := by
      have hpow1 : 2 * ‖ℓ‖ / c₀ ≤ ‖w‖ ^ (p.toReal - 1) := by
        have h1 : (2 * ‖ℓ‖ / c₀) ^ (p.toReal - 1)⁻¹ ≤ ‖w‖ :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hlt.le
        have h2 := Real.rpow_le_rpow (by positivity) h1 hp1_pos.le
        rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1_pos.ne', Real.rpow_one] at h2
      have hsplit : ‖w‖ ^ p.toReal = ‖w‖ ^ (p.toReal - 1) * ‖w‖ := by
        rw [← Real.rpow_add_one hw_pos.ne', sub_add_cancel]
      rw [div_le_iff₀ hc₀] at hpow1
      rw [hsplit]
      nlinarith [hw_pos]
    have hterm2 : t + β₀ < (c₀ / 2) * ‖w‖ ^ p.toReal := by
      have h1 : (2 * max (t + β₀) 0 / c₀) ^ p.toReal⁻¹ < ‖w‖ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt
      have h2 := Real.rpow_lt_rpow (by positivity) h1 hp_pos
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one,
        div_lt_iff₀ hc₀] at h2
      linarith [le_max_left (t + β₀) 0]
    linarith
  exact (hgv ▸ norm_add_le g (w : W1p m Ω p)).trans (add_le_add_right hw_norm ‖g‖)

/-- **Euler–Lagrange characterization of the inhomogeneous `p`-Dirichlet problem.** For
`1 < p < ∞`, `u ∈ W^{1,p}(Ω, m)` is a weak solution of `-Δ_p u = ℓ` with `u - g ∈ W^{1,p}_0(Ω, m)`
if and only if `u` lies in `g + W^{1,p}_0(Ω, m)` and minimizes `pDirichletAction g ℓ` there. -/
theorem isWeakPLaplaceDirichletSol_iff_isMinOn (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {g : W1p m Ω p} {ℓ : StrongDual ℝ (W1p0 m Ω p)} {u : W1p m Ω p} :
    IsWeakPLaplaceDirichletSol g ℓ u ↔
      u - g ∈ w1p0Submodule m Ω p ∧
        IsMinOn (pDirichletAction g ℓ) {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p} u := by
  rw [isWeakPLaplaceDirichletSol_iff]
  refine ⟨fun ⟨hu_mem, hu_eq⟩ ↦ ⟨hu_mem, isMinOn_iff.mpr fun v hv_mem ↦ ?_⟩,
    fun ⟨hu_mem, hmin⟩ ↦ ⟨hu_mem, fun φ ↦ ?_⟩⟩
  · have hvug : v - u = (v - g) - (u - g) := by abel
    have hdiff_mem : v - u ∈ w1p0Submodule m Ω p := hvug ▸ Submodule.sub_mem _ hv_mem hu_mem
    have hpair : pLaplacePairing u (v - u) = ℓ ⟨v - g, hv_mem⟩ - ℓ ⟨u - g, hu_mem⟩ := by
      have hlin : (⟨v - u, hdiff_mem⟩ : W1p0 m Ω p) = ⟨v - g, hv_mem⟩ - ⟨u - g, hu_mem⟩ :=
        Subtype.ext hvug
      exact (hu_eq ⟨v - u, hdiff_mem⟩).trans (by rw [hlin, map_sub])
    rw [pDirichletAction_of_mem hu_mem, pDirichletAction_of_mem hv_mem]
    linarith [pDirichletEnergy_add_pLaplacePairing_sub_le hp1 hp_top u v]
  · have hge_zero : ∀ ψ : W1p0 m Ω p, 0 ≤ pLaplacePairing u (ψ : W1p m Ω p) - ℓ ψ := fun ψ ↦ by
      let h : ℝ → ℝ := fun t ↦ pDirichletEnergy (u + t • (ψ : W1p m Ω p)) - t * ℓ ψ
      have hd2 : HasDerivAt (fun t : ℝ ↦ t * ℓ ψ) (ℓ ψ) 0 := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (ℓ ψ)
      have hd : HasDerivAt h (pLaplacePairing u (ψ : W1p m Ω p) - ℓ ψ) 0 :=
        (hasDerivAt_pDirichletEnergy_line hp1 hp_top u (ψ : W1p m Ω p)).sub hd2
      have hmin_t : ∀ t : ℝ, h 0 ≤ h t := fun t ↦ by
        have ht_eq : u + t • (ψ : W1p m Ω p) - g = (u - g) + t • (ψ : W1p m Ω p) := by abel
        have ht_mem : u + t • (ψ : W1p m Ω p) - g ∈ w1p0Submodule m Ω p :=
          ht_eq ▸ Submodule.add_mem _ hu_mem (Submodule.smul_mem _ t ψ.property)
        have hstep := isMinOn_iff.mp hmin (u + t • (ψ : W1p m Ω p)) ht_mem
        have hsub_eq : (⟨u + t • (ψ : W1p m Ω p) - g, ht_mem⟩ : W1p0 m Ω p) =
            ⟨u - g, hu_mem⟩ + t • ψ := Subtype.ext ht_eq
        rw [pDirichletAction_of_mem hu_mem, pDirichletAction_of_mem ht_mem, hsub_eq, map_add,
          map_smul, smul_eq_mul] at hstep
        dsimp only [h]; simp only [zero_smul, add_zero, zero_mul, sub_zero]; linarith
      have hslope_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (t - 0)⁻¹ • (h t - h 0) :=
        eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun t (ht : 0 < t) ↦ by
          simp only [sub_zero, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmin_t t))
      exact ge_of_tendsto hd.tendsto_slope_zero_right
        (by simpa [slope_def_module] using hslope_nonneg)
    have h2 := hge_zero (-φ)
    simp only [Submodule.coe_neg, pLaplacePairing_neg_right, map_neg] at h2
    linarith [hge_zero φ]

/-- Pointwise inequality form of the Euler–Lagrange characterization: `u` solves `-Δ_p u = ℓ` with
`u - g ∈ W^{1,p}_0(Ω, m)` if and only if `u - g ∈ W^{1,p}_0(Ω, m)` and
`pDirichletAction g ℓ u ≤ pDirichletAction g ℓ v` for all `v` with `v - g ∈ W^{1,p}_0(Ω, m)`. -/
theorem isWeakPLaplaceDirichletSol_iff_forall_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {g : W1p m Ω p} {ℓ : StrongDual ℝ (W1p0 m Ω p)} {u : W1p m Ω p} :
    IsWeakPLaplaceDirichletSol g ℓ u ↔
      u - g ∈ w1p0Submodule m Ω p ∧
        ∀ v : W1p m Ω p, v - g ∈ w1p0Submodule m Ω p →
          pDirichletAction g ℓ u ≤ pDirichletAction g ℓ v := by
  rw [isWeakPLaplaceDirichletSol_iff_isMinOn hp1 hp_top, isMinOn_iff]; rfl

/-- **Existence and uniqueness for the inhomogeneous `p`-Laplace Dirichlet problem** under
`p`-Poincaré coercivity (`1 < p < ∞`). -/
theorem existsUnique_isWeakPLaplaceDirichletSol (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) (g : W1p m Ω p) (ℓ : StrongDual ℝ (W1p0 m Ω p)) :
    ∃! u : W1p m Ω p, IsWeakPLaplaceDirichletSol g ℓ u := by
  let A := {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p}
  have hA_closed : IsClosed A := isClosed_affineDirichletSet g
  have hA_conv : Convex ℝ A := convex_affineDirichletSet g
  have hqconv : QuasiconvexOn ℝ A (pDirichletAction g ℓ) :=
    (convexOn_pDirichletAction hp_top g ℓ hA_conv subset_rfl).quasiconvexOn
  obtain ⟨u₀, hu₀A, hmin⟩ :=
    hqconv.exists_isMinOn_of_isClosed (W1p.surjective_inclusionInDoubleDual hp1 hp_top)
      (continuousOn_pDirichletAction hp_top g ℓ subset_rfl).lowerSemicontinuousOn
      ⟨g, by simp [A]⟩ hA_conv hA_closed
      (hasBoundedSublevelsOn_pDirichletAction_of_subset_affine hp1 hp_top hP g ℓ subset_rfl)
  have hu₀_sol : IsWeakPLaplaceDirichletSol g ℓ u₀ :=
    (isWeakPLaplaceDirichletSol_iff_isMinOn hp1 hp_top).mpr ⟨hu₀A, hmin⟩
  refine ⟨u₀, hu₀_sol, fun u₁ hu₁ ↦ ?_⟩
  have hdiff_mem : u₁ - u₀ ∈ w1p0Submodule m Ω p :=
    (show u₁ - u₀ = (u₁ - g) - (u₀ - g) by abel) ▸
      Submodule.sub_mem _ hu₁.sub_mem hu₀_sol.sub_mem
  let φ : W1p0 m Ω p := ⟨u₁ - u₀, hdiff_mem⟩
  have hpair_eq : pLaplacePairing u₁ (u₁ - u₀) - pLaplacePairing u₀ (u₁ - u₀) = 0 := by
    change pLaplacePairing u₁ (φ : W1p m Ω p) - pLaplacePairing u₀ (φ : W1p m Ω p) = 0
    rw [hu₁.pairing_eq φ, hu₀_sol.pairing_eq φ, sub_self]
  have hgrad_sub : W1p.gradient (u₁ - u₀) = 0 := by
    rw [map_sub, (pLaplacePairing_sub_eq_zero_iff hp1 hp_top).mp hpair_eq, sub_self]
  exact sub_eq_zero.mp (hP.eq_zero_of_gradient_eq_zero hdiff_mem hgrad_sub)

/-- **Weak comparison principle for the `p`-Laplacian.** Under `SupportsPPoincare m Ω p C_P`
(`1 < p < ∞`), if `u` is a weak `p`-subsolution, `w` is a weak `p`-supersolution, and
`(u - w)⁺ ∈ W^{1,p}_0(Ω, m)`, then `u ≤ w` `m`-almost everywhere on `Ω`. -/
theorem ae_le_of_isWeakPSubsolution_of_isWeakPSupersolution (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω p C_P) {u w : W1p m Ω p}
    (hu : IsWeakPSubsolution u) (hw : IsWeakPSupersolution w)
    (hbdry : W1p.posPart hp_top (u - w) ∈ w1p0Submodule m Ω p) :
    ∀ᵐ x ∂m.restrict Ω, W1p.value u x ≤ W1p.value w x := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  let η : W1p0 m Ω p := ⟨W1p.posPart hp_top (u - w), hbdry⟩
  have hη_nonneg := value_posPart_nonneg_ae hp_top (u - w)
  have hle_zero : pLaplacePairing u (η : W1p m Ω p) - pLaplacePairing w (η : W1p m Ω p) ≤ 0 :=
    sub_nonpos.mpr
      (((isWeakPSubsolution_iff.mp hu) η hη_nonneg).trans
        ((isWeakPSupersolution_iff.mp hw) η hη_nonneg))
  set S : Set E := {x | 0 < W1p.value (u - w) x}
  set ψ : E → ℝ := S.indicator fun x ↦
    ⟪pLaplaceVec p.toReal (W1p.gradient u x) - pLaplaceVec p.toReal (W1p.gradient w x),
      W1p.gradient u x - W1p.gradient w x⟫_ℝ
  have hgrad_η : ⇑(W1p.gradient (η : W1p m Ω p)) =ᵐ[m.restrict Ω]
      S.indicator (⇑(W1p.gradient u) - ⇑(W1p.gradient w)) := by
    have hsub : ⇑(W1p.gradient (u - w)) =ᵐ[m.restrict Ω]
        ⇑(W1p.gradient u) - ⇑(W1p.gradient w) :=
      map_sub W1p.gradient u w ▸ Lp.coeFn_sub (W1p.gradient u) (W1p.gradient w)
    filter_upwards [W1p.gradient_posPart_ae hp_top (u - w), hsub] with x hx hgx
    rw [hx]; by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS]; exact hgx
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]
  have hint_u := integrable_inner_pLaplaceVec_gradient hp1 hp_top u (η : W1p m Ω p)
  have hint_w := integrable_inner_pLaplaceVec_gradient hp1 hp_top w (η : W1p m Ω p)
  have hψ_ae : (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x),
        W1p.gradient (η : W1p m Ω p) x⟫_ℝ -
      ⟪pLaplaceVec p.toReal (W1p.gradient w x), W1p.gradient (η : W1p m Ω p) x⟫_ℝ)
      =ᵐ[m.restrict Ω] ψ := by
    filter_upwards [hgrad_η] with x hx
    rw [hx]; by_cases hxS : x ∈ S <;> simp [ψ, hxS, inner_sub_left]
  have hψ_nonneg : 0 ≤ᵐ[m.restrict Ω] ψ := Eventually.of_forall fun x ↦
    indicator_nonneg (fun _ _ ↦ inner_pLaplaceVec_sub_nonneg hp_gt _ _) x
  have hint_nonpos : ∫ x, ψ x ∂m.restrict Ω ≤ 0 := by
    rw [← integral_congr_ae hψ_ae, integral_sub hint_u hint_w, ← pLaplacePairing_def,
      ← pLaplacePairing_def]; exact hle_zero
  have hψ_zero : ψ =ᵐ[m.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hψ_nonneg ((hint_u.sub hint_w).congr hψ_ae)).mp
      (le_antisymm hint_nonpos (integral_nonneg_of_ae hψ_nonneg))
  have hgrad_zero_ae : ⇑(W1p.gradient (η : W1p m Ω p)) =ᵐ[m.restrict Ω] 0 := by
    filter_upwards [hgrad_η, hψ_zero] with x hx hψx
    rw [hx]; by_cases hxS : x ∈ S
    · simp only [ψ, indicator_of_mem hxS, Pi.zero_apply] at hψx
      simp [hxS, sub_eq_zero.mpr ((inner_pLaplaceVec_sub_eq_zero_iff hp_gt).mp hψx)]
    · simp [hxS]
  have hη_eq0 : (η : W1p m Ω p) = 0 :=
    hP.eq_zero_of_gradient_eq_zero hbdry (Lp.eq_zero_iff_ae_eq_zero.mpr hgrad_zero_ae)
  have hval_posPart0 : Lp.posPart (W1p.value (u - w)) = 0 := by
    rw [← W1p.value_posPart hp_top (u - w)]; change W1p.value (η : W1p m Ω p) = 0
    rw [hη_eq0, map_zero]
  filter_upwards [W1p.value_sub_ae u w, Lp.coeFn_posPart (W1p.value (u - w)),
    Lp.eq_zero_iff_ae_eq_zero.mp hval_posPart0] with x hsub_x hpos_x hz_x
  have hle_diff : W1p.value (u - w) x ≤ 0 := (le_max_left _ _).trans_eq (hpos_x.symm.trans hz_x)
  rw [hsub_x, Pi.sub_apply] at hle_diff; linarith

end VariationalAndComparison

/-! ### Euclidean slab and ball specializations of `SupportsPPoincare` -/

section EuclideanPoincare

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every open domain `Ω ⊆ ℝ^{n+1}` contained in a slab `{x | a ≤ x i ≤ b}` (`a ≤ b`) supports a
`p`-Poincaré inequality on `W^{1,p}_0(Ω, volume)` with constant `b - a`. -/
theorem supportsPPoincare_of_subset_slab {i : Fin (n + 1)} {a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b) :
    SupportsPPoincare volume Ω p (b - a) :=
  ⟨sub_nonneg.mpr hab, fun _ hu ↦ W1p.norm_value_le_mul_norm_gradient_of_subset_slab hΩ hu⟩

/-- Every open domain `Ω ⊆ ℝ^{n+1}` contained in `Metric.ball c R` (`0 ≤ R`) supports a
`p`-Poincaré inequality on `W^{1,p}_0(Ω, volume)` with constant `2 * R`. -/
theorem supportsPPoincare_of_subset_ball {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball c R) :
    SupportsPPoincare volume Ω p (2 * R) :=
  ⟨by positivity, fun _ hu ↦ W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ hu⟩

/-- Unique solvability of the inhomogeneous `p`-Dirichlet problem on any slab-contained open
subset `Ω ⊆ ℝ^{n+1}` (`1 < p < ∞`). -/
theorem existsUnique_isWeakPLaplaceDirichletSol_of_subset_slab (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {i : Fin (n + 1)} {a b : ℝ} (hab : a ≤ b)
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    (g : W1p volume Ω p) (ℓ : StrongDual ℝ (W1p0 volume Ω p)) :
    ∃! u, IsWeakPLaplaceDirichletSol g ℓ u :=
  existsUnique_isWeakPLaplaceDirichletSol hp1 hp_top (supportsPPoincare_of_subset_slab hab hΩ) g ℓ

/-- Unique solvability of the inhomogeneous `p`-Dirichlet problem on any ball-contained open
subset `Ω ⊆ ℝ^{n+1}` (`1 < p < ∞`). -/
theorem existsUnique_isWeakPLaplaceDirichletSol_of_subset_ball (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball c R)
    (g : W1p volume Ω p) (ℓ : StrongDual ℝ (W1p0 volume Ω p)) :
    ∃! u, IsWeakPLaplaceDirichletSol g ℓ u :=
  existsUnique_isWeakPLaplaceDirichletSol hp1 hp_top (supportsPPoincare_of_subset_ball hR hΩ) g ℓ

end EuclideanPoincare

/-! ### Classical radial `p`-harmonic fundamental profile away from `0` -/

section RadialFundamental

open scoped ContDiff

section NormedRadial

variable {E : Type*} [NormedAddCommGroup E]

/-- The classical radial `p`-harmonic fundamental profile
`Φ_{n, p}(x) = ((p - 1) / (n - p)) * ‖x‖ ^ ((p - n) / (p - 1))` (`p ≠ n`, `1 < p`). -/
def radialFundamentalProfile (n : ℕ) (p : ℝ) (x : E) : ℝ :=
  ((p - 1) / ((n : ℝ) - p)) * ‖x‖ ^ ((p - (n : ℝ)) / (p - 1))

/-- Definitional unfolding of `radialFundamentalProfile n p x`. -/
theorem radialFundamentalProfile_def (n : ℕ) (p : ℝ) (x : E) :
    radialFundamentalProfile n p x =
      ((p - 1) / ((n : ℝ) - p)) * ‖x‖ ^ ((p - (n : ℝ)) / (p - 1)) := by rfl

/-- Evenness of `radialFundamentalProfile n p`: `Φ_{n, p}(-x) = Φ_{n, p}(x)`. -/
@[simp, grind =] theorem radialFundamentalProfile_neg (n : ℕ) (p : ℝ) (x : E) :
    radialFundamentalProfile n p (-x) = radialFundamentalProfile n p x := by
  simp [radialFundamentalProfile]

end NormedRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothness (`C^∞`) of `radialFundamentalProfile n p` at every `x ≠ 0`. -/
theorem contDiffAt_radialFundamentalProfile (n : ℕ) (p : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (radialFundamentalProfile n p) x :=
  contDiffAt_const.mul ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx))

/-- Fréchet derivative of `radialFundamentalProfile n p` away from `0` for `1 < p` and `p ≠ n`. -/
theorem hasFDerivAt_radialFundamentalProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p ≠ (n : ℝ))
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialFundamentalProfile n p)
      ((-(‖x‖ ^ ((1 - (n : ℝ)) / (p - 1) - 1))) • innerSL ℝ x) x := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hnp : (n : ℝ) - p ≠ 0 := sub_ne_zero.mpr hpn.symm
  set β : ℝ := (p - (n : ℝ)) / (p - 1)
  have hβ_sub : β - 2 = (1 - (n : ℝ)) / (p - 1) - 1 := by dsimp only [β]; field_simp [hp1]; ring
  have hcoeff : ((p - 1) / ((n : ℝ) - p)) * (β * ‖x‖ ^ (β - 2)) =
      -(‖x‖ ^ ((1 - (n : ℝ)) / (p - 1) - 1)) := by
    rw [hβ_sub]; dsimp only [β]; field_simp [hp1, hnp]; ring
  exact ((TauCeti.hasFDerivAt_norm_rpow_of_ne β hx).const_mul
    ((p - 1) / ((n : ℝ) - p))).congr_fderiv (by rw [smul_smul, hcoeff])

/-- Classical gradient formula `∇ Φ_{n, p}(x) = -‖x‖ ^ ((1 - n) / (p - 1) - 1) • x` away from `0`
(`1 < p`, `p ≠ n`). -/
theorem gradient_radialFundamentalProfile [CompleteSpace E] {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p ≠ (n : ℝ)) {x : E} (hx : x ≠ 0) :
    ∇ (radialFundamentalProfile n p) x =
      -(‖x‖ ^ ((1 - (n : ℝ)) / (p - 1) - 1)) • x := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  have hdual : (InnerProductSpace.toDual ℝ E) (-(‖x‖ ^ ((1 - (n : ℝ)) / (p - 1) - 1)) • x) =
      (-(‖x‖ ^ ((1 - (n : ℝ)) / (p - 1) - 1))) • innerSL ℝ x := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  rw [hdual]; exact hasFDerivAt_radialFundamentalProfile hp hpn hx

/-- Pointwise nonlinear flux identity `J_p(∇ Φ_{n, p}(x)) = -‖x‖ ^ (-n) • x` away from `0`
(`1 < p`, `p ≠ n`). -/
theorem pLaplaceVec_gradient_radialFundamentalProfile [CompleteSpace E] {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p ≠ (n : ℝ)) {x : E} (hx : x ≠ 0) :
    pLaplaceVec p (∇ (radialFundamentalProfile n p) x) = -(‖x‖ ^ (-(n : ℝ))) • x := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [gradient_radialFundamentalProfile hp hpn hx, neg_smul, pLaplaceVec_neg,
    pLaplaceVec_smul_of_nonneg hp (by positivity) x, pLaplaceVec_def, smul_smul, ← neg_smul]
  congr 1; rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]; congr 2
  field_simp [hp1_pos.ne']; ring

/-- **Distributional `p`-harmonicity of `radialFundamentalProfile` on `E \ {0}`.** On any
finite-dimensional real inner product space `E` with Haar measure `m`, for `1 < p < ∞`,
`p ≠ finrank ℝ E`, and any compactly supported `C¹` test function `ψ : E → ℝ` with
`0 ∉ tsupport ψ`, one has `∫ x, ⟪J_p(∇ Φ_{dim E, p}(x)), ∇ψ(x)⟫ dm(x) = 0`. -/
theorem integral_inner_pLaplaceVec_gradient_radialFundamentalProfile_eq_zero
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {p : ℝ} (hp : 1 < p)
    (hpn : p ≠ (finrank ℝ E : ℝ)) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (h0 : (0 : E) ∉ tsupport ψ) :
    ∫ x, ⟪pLaplaceVec p (∇ (radialFundamentalProfile (finrank ℝ E) p) x), ∇ ψ x⟫_ℝ ∂m = 0 := by
  let U : Set E := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hKU : tsupport ψ ⊆ U := fun x hx hzero ↦ h0 (hzero ▸ hx)
  obtain ⟨χ, hχ, -, hχ1, _, hχU⟩ := hψc.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  set d : ℝ := (finrank ℝ E : ℝ)
  let G : E → E := fun x ↦ -(‖x‖ ^ (-d)) • x
  let H : E → E := fun x ↦ χ x • G x
  have hG_smooth : ContDiffOn ℝ ∞ G U := fun x hx ↦
    (((contDiffAt_norm ℝ hx).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hx)).neg.smul contDiffAt_id).contDiffWithinAt
  have hH1 : ContDiff ℝ 1 H :=
    (hG_smooth.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU).of_le (by simp)
  let b := stdOrthonormalBasis ℝ E
  have hpt_eq : ∀ x,
      ⟪pLaplaceVec p (∇ (radialFundamentalProfile (finrank ℝ E) p) x), ∇ ψ x⟫_ℝ =
        ∑ i, ⟪H x, b i⟫_ℝ * fderiv ℝ ψ x (b i) := fun x ↦ by
    have hH_eq : ⟪pLaplaceVec p (∇ (radialFundamentalProfile (finrank ℝ E) p) x), ∇ ψ x⟫_ℝ =
        ⟪H x, ∇ ψ x⟫_ℝ := by
      by_cases hx : x ∈ tsupport ψ
      · rw [pLaplaceVec_gradient_radialFundamentalProfile hp hpn (hKU hx)]
        simp [H, G, d, (hχ1 x hx).self_of_nhds]
      · simp [_root_.gradient, fderiv_of_notMem_tsupport ℝ hx]
    rw [hH_eq, ← b.sum_inner_mul_inner (H x) (∇ ψ x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_right, conj_trivial]
  simp_rw [hpt_eq]
  have hc_hi : ∀ i, ContDiff ℝ 1 (fun y ↦ ⟪H y, b i⟫_ℝ) := fun i ↦ by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (b i)] using
      (innerSL ℝ (b i)).contDiff.comp hH1
  have hint_prod : ∀ i, Integrable (fun x ↦ ⟪H x, b i⟫_ℝ * fderiv ℝ ψ x (b i)) m := fun i ↦
    (((hc_hi i).continuous).mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      ((hψc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left)
  have hint_div : ∀ i, Integrable (fun x ↦ fderiv ℝ (fun y ↦ ⟪H y, b i⟫_ℝ) x (b i) * ψ x) m :=
    fun i ↦ ((((hc_hi i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  rw [integral_finsetSum _ fun i _ ↦ hint_prod i]
  have hibp : ∀ i, ∫ x, ⟪H x, b i⟫_ℝ * fderiv ℝ ψ x (b i) ∂m =
      -∫ x, fderiv ℝ (fun y ↦ ⟪H y, b i⟫_ℝ) x (b i) * ψ x ∂m := fun i ↦
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint_div i) (hint_prod i)
      (((hc_hi i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left)
      (fun x _ ↦ (hc_hi i).differentiable one_ne_zero x)
      (fun x _ ↦ hψ.differentiable one_ne_zero x)
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint_div i, ← integral_neg]
  suffices hzero_pt : ∀ x, (∑ i, fderiv ℝ (fun y ↦ ⟪H y, b i⟫_ℝ) x (b i) * ψ x) = 0 by
    rw [integral_neg, integral_eq_zero_of_ae (Eventually.of_forall hzero_pt), neg_zero]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · have hx0 : x ≠ 0 := hKU hx
    have hdivG : ∑ i, fderiv ℝ (fun y ↦ ⟪H y, b i⟫_ℝ) x (b i) = 0 := by
      have hterm : ∀ i, fderiv ℝ (fun y ↦ ⟪H y, b i⟫_ℝ) x (b i) =
          d * ‖x‖ ^ (-d - 2) * ⟪x, b i⟫_ℝ ^ 2 - ‖x‖ ^ (-d) := fun i ↦ by
        have hloc : (fun y ↦ ⟪H y, b i⟫_ℝ) =ᶠ[𝓝 x] fun y ↦ -(‖y‖ ^ (-d)) * ⟪y, b i⟫_ℝ :=
          (hχ1 x hx).mono fun y hy ↦ by simp [H, G, hy, real_inner_smul_left]
        rw [hloc.fderiv_eq]
        have hd1 : HasFDerivAt (fun y : E ↦ -(‖y‖ ^ (-d)))
            ((d * ‖x‖ ^ (-d - 2)) • innerSL ℝ x) x :=
          (((TauCeti.hasFDerivAt_norm_rpow_of_ne (-d) hx0).const_mul (-1 : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ by ring)).congr_fderiv
            (by rw [smul_smul]; congr 1; ring)
        have hd2 : HasFDerivAt (fun y : E ↦ ⟪y, b i⟫_ℝ) (innerSL ℝ (b i)) x := by
          simpa [real_inner_comm] using (innerSL ℝ (b i)).hasFDerivAt (x := x)
        have hmul : HasFDerivAt (fun y : E ↦ -(‖y‖ ^ (-d)) * ⟪y, b i⟫_ℝ)
            ((-(‖x‖ ^ (-d))) • innerSL ℝ (b i) +
              ⟪x, b i⟫_ℝ • ((d * ‖x‖ ^ (-d - 2)) • innerSL ℝ x)) x := hd1.mul hd2
        have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b i)) hmul.fderiv
        simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul] at happ
        have hbi : ⟪b i, b i⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
        rw [happ, hbi]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_sq_inner_left x]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrpow_combine : ‖x‖ ^ (-d - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (-d) := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hx0)]
        congr 1; push_cast; ring
      rw [mul_assoc d, hrpow_combine]; dsimp only [d]; ring
    rw [← Finset.sum_mul, hdivG, zero_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end RadialFundamental

/-! ### Domain-authentic non-vacuity and separation witnesses on the planar unit disk -/

section Witnesses

/-- The open unit disk `Metric.ball 0 1` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def unitBallR2 : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩

/-- The underlying set of `unitBallR2` is `Metric.ball 0 1`. -/
theorem coe_unitBallR2 : (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := by rfl

private def unitBallR2Bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def unitBallR2BumpTest : 𝓓(unitBallR2, ℝ) :=
  ⟨unitBallR2Bump, unitBallR2Bump.contDiff, unitBallR2Bump.hasCompactSupport, by
    rw [unitBallR2Bump.tsupport_eq, coe_unitBallR2]
    exact closedBall_subset_ball (by dsimp [unitBallR2Bump]; norm_num)⟩

private def unitBallR2BumpW1p0 : W1p0 volume unitBallR2 2 :=
  ⟨W1p.ofTestFunctionₗ volume unitBallR2 2 unitBallR2BumpTest,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule unitBallR2BumpTest⟩

private lemma unitBallR2BumpW1p0_value_nonneg_ae :
    ∀ᵐ x ∂volume.restrict (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ W1p.value (unitBallR2BumpW1p0 : W1p volume unitBallR2 2) x :=
  (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBallR2) (p := 2)
    unitBallR2BumpTest).mono fun _ hx ↦ hx ▸ unitBallR2Bump.nonneg

private lemma unitBallR2BumpW1p0_value_ne_zero :
    W1p.value (unitBallR2BumpW1p0 : W1p volume unitBallR2 2) ≠ 0 := by
  intro hv0
  have hzero_ae : ∀ᵐ x ∂volume.restrict (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))),
      (unitBallR2Bump : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
    (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBallR2) (p := 2)
      unitBallR2BumpTest).symm.trans (hv0 ▸ Lp.coeFn_zero ℝ 2 _)
  have hball_ae : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)),
      (1 : ℝ) = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num))
      hzero_ae, ae_restrict_mem measurableSet_ball] with x hx hmem
    exact (unitBallR2Bump.one_of_mem_closedBall (ball_subset_closedBall hmem)).symm.trans hx
  have : (ae (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume 0 (by norm_num)).ne')
  obtain ⟨_, h10⟩ := hball_ae.exists; norm_num at h10

/-- Negative witness for `SupportsPPoincare`: the planar unit disk `unitBallR2` does not support a
`2`-Poincaré inequality with constant `0`. -/
theorem not_supportsPPoincare_unitBallR2_zero : ¬ SupportsPPoincare volume unitBallR2 2 0 := by
  intro h0
  have hv_le := h0.2 unitBallR2BumpW1p0.property
  rw [zero_mul] at hv_le
  exact unitBallR2BumpW1p0_value_ne_zero (norm_le_zero_iff.mp hv_le)

/-- Domain-authentic positive and negative witnesses on `W1p volume unitBallR2 2` for
`SupportsPPoincare`, `IsWeakPLaplaceDirichletSol`, `IsWeakPSupersolution`, `IsWeakPSubsolution`,
and `IsWeakPHarmonic`. -/
theorem exists_weakPLaplace_witnesses_unitBallR2 :
    SupportsPPoincare volume unitBallR2 2 2 ∧
      (∃ u : W1p volume unitBallR2 2, IsWeakPLaplaceDirichletSol 0 0 u) ∧
      (∃ u : W1p volume unitBallR2 2, ¬ IsWeakPLaplaceDirichletSol 0 0 u) ∧
      (∃ u : W1p volume unitBallR2 2, IsWeakPSupersolution u) ∧
      (∃ u : W1p volume unitBallR2 2, ¬ IsWeakPSupersolution u) ∧
      (∃ u : W1p volume unitBallR2 2, IsWeakPSubsolution u) ∧
      (∃ u : W1p volume unitBallR2 2, ¬ IsWeakPSubsolution u) ∧
      (∃ u : W1p volume unitBallR2 2, IsWeakPHarmonic u) ∧
      (∃ u : W1p volume unitBallR2 2, ¬ IsWeakPHarmonic u) := by
  have hP : SupportsPPoincare volume unitBallR2 2 2 := by
    have h := supportsPPoincare_of_subset_ball (Ω := unitBallR2) (p := 2)
      (c := (0 : EuclideanSpace ℝ (Fin 2))) (R := 1) zero_le_one subset_rfl
    rwa [mul_one] at h
  let u : W1p volume unitBallR2 2 := unitBallR2BumpW1p0
  have hgrad_ne : W1p.gradient u ≠ 0 := fun h0 ↦ by
    have hv_le := hP.2 unitBallR2BumpW1p0.property; rw [h0, norm_zero, mul_zero] at hv_le
    exact unitBallR2BumpW1p0_value_ne_zero (norm_le_zero_iff.mp hv_le)
  have hpair_pos : 0 < pLaplacePairing u u := by
    rw [pLaplacePairing_self (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad_ne) _
  have hnot_sub : ¬ IsWeakPSubsolution u := fun h ↦
    not_lt_of_ge ((isWeakPSubsolution_iff.mp h) unitBallR2BumpW1p0
      unitBallR2BumpW1p0_value_nonneg_ae) hpair_pos
  have hnot_harm : ¬ IsWeakPHarmonic u := fun h ↦ hnot_sub h.isWeakPSubsolution
  have hnot_sup : ¬ IsWeakPSupersolution (-u) := by rwa [isWeakPSupersolution_neg_iff]
  have hsol0 : IsWeakPLaplaceDirichletSol (0 : W1p volume unitBallR2 2) 0 0 :=
    isWeakPLaplaceDirichletSol_zero_iff.mpr
      ⟨by rw [sub_self]; exact Submodule.zero_mem _, isWeakPHarmonic_zero⟩
  have hnot_sol : ¬ IsWeakPLaplaceDirichletSol (0 : W1p volume unitBallR2 2) 0 u := fun h ↦
    hnot_harm (isWeakPLaplaceDirichletSol_zero_iff.mp h).2
  exact ⟨hP, ⟨0, hsol0⟩, ⟨u, hnot_sol⟩, ⟨0, isWeakPSupersolution_zero⟩, ⟨-u, hnot_sup⟩,
    ⟨0, isWeakPSubsolution_zero⟩, ⟨u, hnot_sub⟩, ⟨0, isWeakPHarmonic_zero⟩, ⟨u, hnot_harm⟩⟩

end Witnesses

end TauCeti.PDE
