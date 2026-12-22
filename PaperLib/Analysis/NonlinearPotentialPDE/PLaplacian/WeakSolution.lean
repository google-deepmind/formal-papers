module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `p`-Dirichlet Energy, Weak `p`-Laplace Pairing, and Weak Solution Predicates

This module develops the `p`-Dirichlet energy `E_p(u) = ‖∇u‖_{L^p(Ω)}^p / p`, the weak `p`-Laplace
pairing `A_p(u, v) = ∫_Ω ⟪J_p(∇u), ∇v⟫ dm` and its bundled continuous linear functional
`pLaplacePairingL`, the directional Gâteaux derivative of `E_p`, and the weak solution,
supersolution, subsolution, and `p`-harmonic predicates on `W^{1,p}(Ω, m)`.

## Main declarations

* `TauCeti.PDE.pDirichletEnergy`, `TauCeti.PDE.pDirichletEnergy_nonneg`,
  `TauCeti.PDE.pDirichletEnergy_eq_integral`, `TauCeti.PDE.continuous_pDirichletEnergy`,
  `TauCeti.PDE.convexOn_univ_pDirichletEnergy`.
* `TauCeti.PDE.pLaplacePairing`, `TauCeti.PDE.memLp_pLaplaceVec_gradient`,
  `TauCeti.PDE.norm_toLp_pLaplaceVec_gradient`, `TauCeti.PDE.integrable_inner_pLaplaceVec_gradient`,
  `TauCeti.PDE.pLaplacePairingL`, `TauCeti.PDE.abs_pLaplacePairing_le`,
  `TauCeti.PDE.norm_pLaplacePairingL_le`, `TauCeti.PDE.pDirichletEnergy_add_pLaplacePairing_sub_le`,
  `TauCeti.PDE.pLaplacePairing_sub_nonneg`, `TauCeti.PDE.pLaplacePairing_sub_eq_zero_iff`,
  `TauCeti.PDE.hasDerivAt_pDirichletEnergy_line`.
* `TauCeti.PDE.IsWeakPLaplaceDirichletSol`, `TauCeti.PDE.IsWeakPSupersolution`,
  `TauCeti.PDE.IsWeakPSubsolution`, `TauCeti.PDE.IsWeakPHarmonic`,
  `TauCeti.PDE.value_posPart_nonneg_ae`, `TauCeti.PDE.isWeakPHarmonic_iff_sub_and_super`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### `p`-Dirichlet energy, weak `p`-Laplace pairing, and weak solution predicates -/

namespace TauCeti.PDE

section EnergyAndPairing

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `p`-Dirichlet energy `E_p(u) = ‖∇u‖_{L^p(Ω)}^p / p` of `u ∈ W^{1,p}(Ω, m)`. -/
def pDirichletEnergy (u : W1p m Ω p) : ℝ := ‖W1p.gradient u‖ ^ p.toReal / p.toReal

/-- Definitional unfolding of `pDirichletEnergy u` as `‖W1p.gradient u‖ ^ p.toReal / p.toReal`. -/
theorem pDirichletEnergy_def (u : W1p m Ω p) :
    pDirichletEnergy u = ‖W1p.gradient u‖ ^ p.toReal / p.toReal := by rfl

/-- Nonnegativity of the `p`-Dirichlet energy. -/
theorem pDirichletEnergy_nonneg (u : W1p m Ω p) : 0 ≤ pDirichletEnergy u :=
  div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg

/-- Evenness of the `p`-Dirichlet energy: `E_p(-u) = E_p(u)`. -/
@[simp, grind =] theorem pDirichletEnergy_neg (u : W1p m Ω p) :
    pDirichletEnergy (-u) = pDirichletEnergy u := by simp [pDirichletEnergy]

/-- The `p`-Dirichlet energy of the zero Sobolev function vanishes for `p ≠ ∞`. -/
@[simp, grind =] theorem pDirichletEnergy_zero (hp_top : p ≠ ∞) :
    pDirichletEnergy (0 : W1p m Ω p) = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  simp [pDirichletEnergy, Real.zero_rpow (ENNReal.toReal_pos hp0 hp_top).ne']

/-- Integral representation `E_p(u) = (∫_Ω ‖∇u(x)‖^p dm(x)) / p` for finite exponents `p ≠ ∞`. -/
theorem pDirichletEnergy_eq_integral (hp_top : p ≠ ∞) (u : W1p m Ω p) :
    pDirichletEnergy u = (∫ x, ‖W1p.gradient u x‖ ^ p.toReal ∂m.restrict Ω) / p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  rw [pDirichletEnergy, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient u)]

/-- Continuity of `pDirichletEnergy` on `W1p m Ω p` for `p ≠ ∞`. -/
theorem continuous_pDirichletEnergy (hp_top : p ≠ ∞) :
    Continuous (pDirichletEnergy : W1p m Ω p → ℝ) := by
  have hpos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp_top
  exact ((W1p.gradient (mu := m) (Omega := Ω) (p := p)).continuous.norm.rpow_const
    fun _ ↦ Or.inr hpos.le).div_const p.toReal

/-- Convexity of `pDirichletEnergy` on `W1p m Ω p` for `p ≠ ∞`. -/
theorem convexOn_univ_pDirichletEnergy (hp_top : p ≠ ∞) :
    ConvexOn ℝ univ (pDirichletEnergy : W1p m Ω p → ℝ) := by
  have h1le : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [pDirichletEnergy, smul_eq_mul]
  have htri : ‖W1p.gradient (a • u + b • v)‖ ≤ a * ‖W1p.gradient u‖ + b * ‖W1p.gradient v‖ := by
    rw [map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hrpow : ‖W1p.gradient (a • u + b • v)‖ ^ p.toReal ≤
      a * ‖W1p.gradient u‖ ^ p.toReal + b * ‖W1p.gradient v‖ ^ p.toReal := by
    simpa only [smul_eq_mul] using (Real.rpow_le_rpow (norm_nonneg _) htri
      (zero_le_one.trans h1le)).trans ((convexOn_rpow h1le).2 (norm_nonneg _) (norm_nonneg _)
        ha hb hab)
  exact (div_le_div_of_nonneg_right hrpow (zero_le_one.trans h1le)).trans_eq (by ring)

/-- The weak `p`-Laplace pairing `A_p(u, v) = ∫_Ω ⟪‖∇u(x)‖^(p - 2) ∇u(x), ∇v(x)⟫ dm(x)`. -/
def pLaplacePairing (u v : W1p m Ω p) : ℝ :=
  ∫ x, ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient v x⟫_ℝ ∂m.restrict Ω

/-- Definitional unfolding of the weak `p`-Laplace pairing `pLaplacePairing u v`. -/
theorem pLaplacePairing_def (u v : W1p m Ω p) : pLaplacePairing u v =
    ∫ x, ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient v x⟫_ℝ ∂m.restrict Ω := by rfl

private lemma conjExponent_props (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ENNReal.conjExponent p ≠ 0 ∧ ENNReal.conjExponent p ≠ ∞ ∧
      (ENNReal.conjExponent p).toReal = p.toReal / (p.toReal - 1) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  exact ⟨ENNReal.HolderConjugate.ne_zero (ENNReal.conjExponent p) p,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne,
    (ENNReal.HolderConjugate.toReal (q := ENNReal.conjExponent p) hp_gt).conjugate_eq⟩

/-- For `1 < p < ∞` and `u ∈ W^{1,p}(Ω, m)`, the nonlinear flux `J_p(∇u)` belongs to the dual
Lebesgue–Bochner space `L^{p / (p - 1)}(Ω, m; E)`. -/
theorem memLp_pLaplaceVec_gradient (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p m Ω p) :
    MemLp (fun x ↦ pLaplaceVec p.toReal (W1p.gradient u x))
      (ENNReal.conjExponent p) (m.restrict Ω) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  obtain ⟨hq0, hq_top, hq_eq⟩ := conjExponent_props hp1 hp_top
  rw [← integrable_norm_rpow_iff ((continuous_pLaplaceVec hp_gt).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (W1p.gradient u))) hq0 hq_top]
  have hnorm_eq : (fun x ↦ ‖pLaplaceVec p.toReal (W1p.gradient u x)‖ ^
        (ENNReal.conjExponent p).toReal) = fun x ↦ ‖W1p.gradient u x‖ ^ p.toReal := by
    funext x; rw [norm_pLaplaceVec hp_gt, hq_eq, ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
  rw [hnorm_eq]
  exact (Lp.memLp (W1p.gradient u)).integrable_norm_rpow (zero_lt_one.trans hp1).ne' hp_top

/-- The `L^{p / (p - 1)}(Ω)` norm of `J_p(∇u)` equals `‖∇u‖_{L^p(Ω)} ^ (p - 1)`. -/
theorem norm_toLp_pLaplaceVec_gradient (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p m Ω p) :
    ‖(memLp_pLaplaceVec_gradient hp1 hp_top u).toLp _‖ =
      ‖W1p.gradient u‖ ^ (p.toReal - 1) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  obtain ⟨hq0, hq_top, hq_eq⟩ := conjExponent_props hp1 hp_top
  have hq_pos : 0 < (ENNReal.conjExponent p).toReal := ENNReal.toReal_pos hq0 hq_top
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  set J := (memLp_pLaplaceVec_gradient hp1 hp_top u).toLp _
  have hJ_pow : ‖J‖ ^ (ENNReal.conjExponent p).toReal = ‖W1p.gradient u‖ ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top J,
      ← Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp1).ne' hp_top (W1p.gradient u)]
    refine integral_congr_ae ((memLp_pLaplaceVec_gradient hp1 hp_top u).coeFn_toLp.mono
      fun x hx ↦ ?_)
    dsimp only; rw [hx, norm_pLaplaceVec hp_gt, hq_eq, ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
  rw [← Real.rpow_rpow_inv (norm_nonneg J) hq_pos.ne', hJ_pow, hq_eq,
    ← Real.rpow_mul (norm_nonneg _), inv_div]
  congr 1; field_simp [hp_pos.ne']

/-- Integrability of the pointwise `p`-Laplace pairing integrand on `Ω` for `1 < p < ∞`. -/
theorem integrable_inner_pLaplaceVec_gradient (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v : W1p m Ω p) :
    Integrable (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient v x⟫_ℝ)
      (m.restrict Ω) :=
  memLp_one_iff_integrable.mp <| (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1
    (memLp_pLaplaceVec_gradient hp1 hp_top u) (Lp.memLp (W1p.gradient v))

/-- Bundled continuous linear functional `v ↦ A_p(u, v)` on `W1p m Ω p` for `1 < p < ∞`. -/
def pLaplacePairingL (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p m Ω p) :
    W1p m Ω p →L[ℝ] ℝ :=
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing (m.restrict Ω)
    (ENNReal.conjExponent p) p ((memLp_pLaplaceVec_gradient hp1 hp_top u).toLp _)).comp
    W1p.gradient)

/-- Evaluation of `pLaplacePairingL hp1 hp_top u` at `v` equals `pLaplacePairing u v`. -/
@[simp, grind =] theorem pLaplacePairingL_apply (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v : W1p m Ω p) : pLaplacePairingL hp1 hp_top u v = pLaplacePairing u v := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  simp only [pLaplacePairingL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral, pLaplacePairing]
  refine integral_congr_ae ((memLp_pLaplaceVec_gradient hp1 hp_top u).coeFn_toLp.mono
    fun x hx ↦ ?_)
  dsimp only; rw [hx, innerSL_apply_apply]

private lemma gradient_zero_eq : W1p.gradient (0 : W1p m Ω p) = 0 := map_zero _

/-- The weak `p`-Laplace pairing vanishes when the test argument is `0`. -/
@[simp, grind =] theorem pLaplacePairing_zero_right (u : W1p m Ω p) : pLaplacePairing u 0 = 0 := by
  rw [pLaplacePairing, gradient_zero_eq]
  exact integral_eq_zero_of_ae ((Lp.coeFn_zero E p (m.restrict Ω)).mono fun _ hx ↦ by
    dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, inner_zero_right])

/-- The weak `p`-Laplace pairing vanishes when the first argument is `0`. -/
@[simp, grind =] theorem pLaplacePairing_zero_left (v : W1p m Ω p) : pLaplacePairing 0 v = 0 := by
  rw [pLaplacePairing, gradient_zero_eq]
  exact integral_eq_zero_of_ae ((Lp.coeFn_zero E p (m.restrict Ω)).mono fun _ hx ↦ by
    dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, pLaplaceVec_zero, inner_zero_left])

/-- Oddness of `pLaplacePairing` in the first argument: `A_p(-u, v) = -A_p(u, v)`. -/
@[simp, grind =] theorem pLaplacePairing_neg_left (u v : W1p m Ω p) :
    pLaplacePairing (-u) v = -pLaplacePairing u v := by
  rw [pLaplacePairing, pLaplacePairing, map_neg, ← integral_neg]
  exact integral_congr_ae ((Lp.coeFn_neg (W1p.gradient u)).mono fun _ hx ↦ by
    dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, pLaplaceVec_neg, inner_neg_left])

/-- Oddness of `pLaplacePairing` in the test argument: `A_p(u, -v) = -A_p(u, v)`. -/
@[simp, grind =] theorem pLaplacePairing_neg_right (u v : W1p m Ω p) :
    pLaplacePairing u (-v) = -pLaplacePairing u v := by
  rw [pLaplacePairing, pLaplacePairing, map_neg, ← integral_neg]
  exact integral_congr_ae ((Lp.coeFn_neg (W1p.gradient v)).mono fun _ hx ↦ by
    dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, inner_neg_right])

/-- Additivity of `pLaplacePairing u` in the test argument for `1 < p < ∞`. -/
theorem pLaplacePairing_add_right (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v₁ v₂ : W1p m Ω p) :
    pLaplacePairing u (v₁ + v₂) = pLaplacePairing u v₁ + pLaplacePairing u v₂ := by
  simp only [← pLaplacePairingL_apply hp1 hp_top, map_add]

/-- Subtraction linearity of `pLaplacePairing u` in the test argument for `1 < p < ∞`. -/
theorem pLaplacePairing_sub_right (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v₁ v₂ : W1p m Ω p) :
    pLaplacePairing u (v₁ - v₂) = pLaplacePairing u v₁ - pLaplacePairing u v₂ := by
  simp only [← pLaplacePairingL_apply hp1 hp_top, map_sub]

/-- Scalar homogeneity of `pLaplacePairing u` in the test argument for `1 < p < ∞`. -/
theorem pLaplacePairing_smul_right (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (c : ℝ) (u v : W1p m Ω p) :
    pLaplacePairing u (c • v) = c * pLaplacePairing u v := by
  simpa only [← pLaplacePairingL_apply hp1 hp_top, smul_eq_mul] using
    map_smul (pLaplacePairingL hp1 hp_top u) c v

/-- Diagonal identity `A_p(u, u) = ‖∇u‖_{L^p(Ω)}^p` for `1 < p < ∞`. -/
theorem pLaplacePairing_self (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p m Ω p) :
    pLaplacePairing u u = ‖W1p.gradient u‖ ^ p.toReal := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  rw [pLaplacePairing,
    ← Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp1).ne' hp_top (W1p.gradient u)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_pLaplaceVec_self hp_gt _)

/-- **Hölder bound for the weak `p`-Laplace pairing.** For `1 < p < ∞` and `u, v ∈ W^{1,p}(Ω, m)`,
`|A_p(u, v)| ≤ ‖∇u‖_{L^p(Ω)} ^ (p - 1) * ‖∇v‖_{L^p(Ω)}`. -/
theorem abs_pLaplacePairing_le (hp1 : 1 < p) (hp_top : p ≠ ∞) (u v : W1p m Ω p) :
    |pLaplacePairing u v| ≤ ‖W1p.gradient u‖ ^ (p.toReal - 1) * ‖W1p.gradient v‖ := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  set J := (memLp_pLaplaceVec_gradient hp1 hp_top u).toLp _
  set h1 := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).holder 1 J (W1p.gradient v)
  have hpair_eq : pLaplacePairing u v = ∫ x, h1 x ∂m.restrict Ω := by
    rw [pLaplacePairing]; refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).coeFn_holder (r := (1 : ℝ≥0∞)) J
      (W1p.gradient v), (memLp_pLaplaceVec_gradient hp1 hp_top u).coeFn_toLp] with x hh hx
    dsimp only [h1] at hh ⊢; rw [hh, hx, innerSL_apply_apply]
  have hnorm_inner : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [innerSL_apply_norm, one_mul]
  calc |pLaplacePairing u v| = ‖∫ x, h1 x ∂m.restrict Ω‖ := by rw [hpair_eq, Real.norm_eq_abs]
    _ ≤ ‖h1‖ := by simpa only [L1.integral_eq_integral] using L1.norm_integral_le h1
    _ ≤ 1 * ‖J‖ * ‖W1p.gradient v‖ :=
        ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).norm_holder_apply_apply_le (r := (1 : ℝ≥0∞)) J
          (W1p.gradient v)).trans (by gcongr)
    _ = ‖W1p.gradient u‖ ^ (p.toReal - 1) * ‖W1p.gradient v‖ := by
        rw [one_mul, norm_toLp_pLaplaceVec_gradient hp1 hp_top u]

/-- Operator-norm bound `‖A_p(u, ·)‖ ≤ ‖∇u‖_{L^p(Ω)} ^ (p - 1)` on `W1p m Ω p`. -/
theorem norm_pLaplacePairingL_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p m Ω p) :
    ‖pLaplacePairingL hp1 hp_top u‖ ≤ ‖W1p.gradient u‖ ^ (p.toReal - 1) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    rw [pLaplacePairingL_apply, Real.norm_eq_abs]
    exact (abs_pLaplacePairing_le hp1 hp_top u v).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le v) (by positivity))

/-- **Integrated subgradient inequality (`E_p(u) + A_p(u, v - u) ≤ E_p(v)`).** -/
theorem pDirichletEnergy_add_pLaplacePairing_sub_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v : W1p m Ω p) :
    pDirichletEnergy u + pLaplacePairing u (v - u) ≤ pDirichletEnergy v := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hint_u : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ p.toReal / p.toReal) (m.restrict Ω) :=
    ((Lp.memLp (W1p.gradient u)).integrable_norm_rpow hp0 hp_top).div_const p.toReal
  have hint_v : Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ p.toReal / p.toReal) (m.restrict Ω) :=
    ((Lp.memLp (W1p.gradient v)).integrable_norm_rpow hp0 hp_top).div_const p.toReal
  have hint_pair := integrable_inner_pLaplaceVec_gradient hp1 hp_top u (v - u)
  rw [pDirichletEnergy_eq_integral hp_top u, pDirichletEnergy_eq_integral hp_top v,
    ← integral_div, ← integral_div, pLaplacePairing, ← integral_add hint_u hint_pair]
  refine integral_mono_ae (hint_u.add hint_pair) hint_v ?_
  filter_upwards [map_sub W1p.gradient v u ▸ Lp.coeFn_sub (W1p.gradient v) (W1p.gradient u)] with
    x hx
  simpa only [hx, Pi.sub_apply] using
    rpow_div_add_inner_pLaplaceVec_le hp_gt (W1p.gradient u x) (W1p.gradient v x)

/-- **Integrated monotonicity (`0 ≤ A_p(u, u - v) - A_p(v, u - v)`).** -/
theorem pLaplacePairing_sub_nonneg (hp1 : 1 < p) (hp_top : p ≠ ∞) (u v : W1p m Ω p) :
    0 ≤ pLaplacePairing u (u - v) - pLaplacePairing v (u - v) := by
  have hneg : pLaplacePairing u (v - u) = -pLaplacePairing u (u - v) := by
    rw [← neg_sub u v, pLaplacePairing_neg_right]
  linarith [pDirichletEnergy_add_pLaplacePairing_sub_le hp1 hp_top u v,
    pDirichletEnergy_add_pLaplacePairing_sub_le hp1 hp_top v u]

/-- **Strict monotonicity in `L^p(Ω; E)`:** `A_p(u, u - v) - A_p(v, u - v) = 0 ↔ ∇u = ∇v`. -/
theorem pLaplacePairing_sub_eq_zero_iff (hp1 : 1 < p) (hp_top : p ≠ ∞) {u v : W1p m Ω p} :
    pLaplacePairing u (u - v) - pLaplacePairing v (u - v) = 0 ↔
      W1p.gradient u = W1p.gradient v := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  refine ⟨fun h0 ↦ ?_, fun hgrad ↦ ?_⟩
  · have hint_u := integrable_inner_pLaplaceVec_gradient hp1 hp_top u (u - v)
    have hint_v := integrable_inner_pLaplaceVec_gradient hp1 hp_top v (u - v)
    set φ : E → ℝ := fun x ↦
      ⟪pLaplaceVec p.toReal (W1p.gradient u x) - pLaplaceVec p.toReal (W1p.gradient v x),
        W1p.gradient u x - W1p.gradient v x⟫_ℝ
    have hsub : ⇑(W1p.gradient (u - v)) =ᵐ[m.restrict Ω] ⇑(W1p.gradient u) - ⇑(W1p.gradient v) := by
      simpa only [map_sub] using Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v)
    have hφ_ae : (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient (u - v) x⟫_ℝ -
          ⟪pLaplaceVec p.toReal (W1p.gradient v x), W1p.gradient (u - v) x⟫_ℝ)
        =ᵐ[m.restrict Ω] φ :=
      hsub.mono fun x hx ↦ by dsimp only [φ]; rw [hx, Pi.sub_apply, inner_sub_left]
    have hint_eq : ∫ x, φ x ∂m.restrict Ω = 0 := by
      rw [← integral_congr_ae hφ_ae, integral_sub hint_u hint_v, ← pLaplacePairing_def,
        ← pLaplacePairing_def, h0]
    have hφ_zero : φ =ᵐ[m.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x ↦ inner_pLaplaceVec_sub_nonneg hp_gt _ _)
        ((hint_u.sub hint_v).congr hφ_ae)).mp hint_eq
    exact Lp.ext (hφ_zero.mono fun x hx ↦ (inner_pLaplaceVec_sub_eq_zero_iff hp_gt).mp hx)
  · have hp_z : ∀ w : W1p m Ω p, pLaplacePairing w (u - v) = 0 := fun w ↦ by
      rw [pLaplacePairing, map_sub, hgrad, sub_self, ← gradient_zero_eq]
      exact pLaplacePairing_zero_right w
    rw [hp_z u, hp_z v, sub_self]

/-- **Directional Gâteaux derivative of the `p`-Dirichlet energy.** For `1 < p < ∞` and
`u, w ∈ W^{1,p}(Ω, m)`, `t ↦ E_p(u + t • w)` is differentiable at `0` with derivative
`A_p(u, w)`. -/
theorem hasDerivAt_pDirichletEnergy_line (hp1 : 1 < p) (hp_top : p ≠ ∞) (u w : W1p m Ω p) :
    HasDerivAt (fun t : ℝ ↦ pDirichletEnergy (u + t • w)) (pLaplacePairing u w) 0 := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  set a := W1p.gradient u; set b := W1p.gradient w
  let F : ℝ → E → ℝ := fun t x ↦ ‖a x + t • b x‖ ^ p.toReal / p.toReal
  let F' : ℝ → E → ℝ := fun t x ↦ ⟪pLaplaceVec p.toReal (a x + t • b x), b x⟫_ℝ
  let bound : E → ℝ := fun x ↦ (‖a x‖ + ‖b x‖) ^ (p.toReal - 1) * ‖b x‖
  have hline_eq : (fun t : ℝ ↦ pDirichletEnergy (u + t • w)) =
      fun t : ℝ ↦ ∫ x, F t x ∂m.restrict Ω := funext fun t ↦ by
    rw [pDirichletEnergy_eq_integral hp_top (u + t • w), ← integral_div]
    have hlin : W1p.gradient (u + t • w) = a + t • b := by
      rw [map_add, map_smul]
    refine integral_congr_ae ?_; rw [hlin]
    filter_upwards [Lp.coeFn_add a (t • b), Lp.coeFn_smul t b] with x hx1 hx2
    dsimp only [F]; rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
  have hcont_p : Continuous (fun r : ℝ ↦ r ^ p.toReal / p.toReal) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).div_const p.toReal
  have hcont_p1 : Continuous (fun r : ℝ ↦ r ^ (p.toReal - 1)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp_gt).le
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (m.restrict Ω) :=
    Eventually.of_forall fun t ↦ hcont_p.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable a).add ((Lp.aestronglyMeasurable b).const_smul t)).norm)
  have hF_int : Integrable (F 0) (m.restrict Ω) := by
    simpa [F] using ((Lp.memLp a).integrable_norm_rpow hp0 hp_top).div_const p.toReal
  have hF'_meas : AEStronglyMeasurable (F' 0) (m.restrict Ω) := by
    simpa [F'] using (integrable_inner_pLaplaceVec_gradient hp1 hp_top u w).aestronglyMeasurable
  have hbound_int : Integrable bound (m.restrict Ω) := by
    have hsum_mem : MemLp (fun x ↦ ‖a x‖ + ‖b x‖) p (m.restrict Ω) :=
      (Lp.memLp a).norm.add (Lp.memLp b).norm
    obtain ⟨hq0, hq_top, hq_eq⟩ := conjExponent_props hp1 hp_top
    have hrpow_mem : MemLp (fun x ↦ (‖a x‖ + ‖b x‖) ^ (p.toReal - 1))
        (ENNReal.conjExponent p) (m.restrict Ω) := by
      rw [← integrable_norm_rpow_iff
        (hcont_p1.comp_aestronglyMeasurable hsum_mem.aestronglyMeasurable) hq0 hq_top]
      have heq : (fun x ↦ ‖(‖a x‖ + ‖b x‖) ^ (p.toReal - 1)‖ ^
            (ENNReal.conjExponent p).toReal) = fun x ↦ ‖‖a x‖ + ‖b x‖‖ ^ p.toReal := by
        funext x; have hnn : 0 ≤ ‖a x‖ + ‖b x‖ := by positivity
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), Real.norm_of_nonneg hnn, hq_eq,
          ← Real.rpow_mul hnn, mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
      rw [heq]; exact hsum_mem.integrable_norm_rpow hp0 hp_top
    exact hrpow_mem.integrable_mul (Lp.memLp b).norm
  have hdiff : ∀ᵐ x ∂m.restrict Ω, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ a x + s • b x) (b x) t := by
        simpa using ((hasDerivAt_id t).smul_const (b x)).const_add (a x)
      refine (((hasFDerivAt_norm_rpow (a x + t • b x) hp_gt).comp_hasDerivAt t hpath).div_const
        p.toReal).congr_deriv ?_
      simp only [F', pLaplaceVec_def, smul_apply, innerSL_apply_apply, real_inner_smul_left,
        smul_eq_mul]; field_simp [hp_pos.ne']
  have hbound : ∀ᵐ x ∂m.restrict Ω, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x :=
    Eventually.of_forall fun x t ht ↦ by
      have ht_le : |t| ≤ 1 := (mem_ball_zero_iff.mp ht).le
      rw [Real.norm_eq_abs]
      refine (abs_inner_pLaplaceVec_le hp_gt _ _).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) ?_ (sub_pos.mpr hp_gt).le) (norm_nonneg _))
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg (b x)])
  rw [hline_eq]
  simpa [F', pLaplacePairing, a, b] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) zero_lt_one)
      hF_meas hF_int hF'_meas hbound hbound_int hdiff).2

end EnergyAndPairing

/-! ### Weak solutions, subsolutions, supersolutions, and `p`-harmonic functions -/

section WeakSolutionPredicates

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A function `u ∈ W^{1,p}(Ω, m)` is a weak solution of the inhomogeneous `p`-Dirichlet problem
`-Δ_p u = ℓ` with boundary data `g` if `u - g ∈ W^{1,p}_0(Ω, m)` and `A_p(u, φ) = ℓ(φ)` for every
`φ ∈ W^{1,p}_0(Ω, m)`. -/
def IsWeakPLaplaceDirichletSol (g : W1p m Ω p) (ℓ : StrongDual ℝ (W1p0 m Ω p))
    (u : W1p m Ω p) : Prop :=
  u - g ∈ w1p0Submodule m Ω p ∧ ∀ φ : W1p0 m Ω p, pLaplacePairing u (φ : W1p m Ω p) = ℓ φ

/-- Definitional characterization of `IsWeakPLaplaceDirichletSol g ℓ u`. -/
theorem isWeakPLaplaceDirichletSol_def (g : W1p m Ω p) (ℓ : StrongDual ℝ (W1p0 m Ω p))
    (u : W1p m Ω p) : IsWeakPLaplaceDirichletSol g ℓ u ↔
      u - g ∈ w1p0Submodule m Ω p ∧ ∀ φ : W1p0 m Ω p, pLaplacePairing u (φ : W1p m Ω p) = ℓ φ := by
  rfl

/-- Equivalence characterizing `IsWeakPLaplaceDirichletSol g ℓ u` via boundary membership and
weak testing against `W^{1,p}_0(Ω, m)`. -/
@[grind =] theorem isWeakPLaplaceDirichletSol_iff {g : W1p m Ω p}
    {ℓ : StrongDual ℝ (W1p0 m Ω p)} {u : W1p m Ω p} : IsWeakPLaplaceDirichletSol g ℓ u ↔
      u - g ∈ w1p0Submodule m Ω p ∧ ∀ φ : W1p0 m Ω p, pLaplacePairing u (φ : W1p m Ω p) = ℓ φ := by
  rfl

/-- A weak `p`-Dirichlet solution with boundary data `g` satisfies `u - g ∈ W^{1,p}_0(Ω, m)`. -/
theorem IsWeakPLaplaceDirichletSol.sub_mem {g : W1p m Ω p} {ℓ : StrongDual ℝ (W1p0 m Ω p)}
    {u : W1p m Ω p} (hu : IsWeakPLaplaceDirichletSol g ℓ u) : u - g ∈ w1p0Submodule m Ω p := hu.1

/-- A weak `p`-Dirichlet solution `u` satisfies `A_p(u, φ) = ℓ(φ)` for all `φ ∈ W^{1,p}_0(Ω, m)`. -/
theorem IsWeakPLaplaceDirichletSol.pairing_eq {g : W1p m Ω p} {ℓ : StrongDual ℝ (W1p0 m Ω p)}
    {u : W1p m Ω p} (hu : IsWeakPLaplaceDirichletSol g ℓ u) (φ : W1p0 m Ω p) :
    pLaplacePairing u (φ : W1p m Ω p) = ℓ φ := hu.2 φ

/-- A function `u ∈ W^{1,p}(Ω, m)` is a weak `p`-supersolution of `-Δ_p u = 0` in `Ω` if
`0 ≤ A_p(u, φ)` for every `m`-almost everywhere nonnegative `φ ∈ W^{1,p}_0(Ω, m)`. -/
def IsWeakPSupersolution (u : W1p m Ω p) : Prop :=
  ∀ φ : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (φ : W1p m Ω p) x) →
    0 ≤ pLaplacePairing u (φ : W1p m Ω p)

/-- Definitional characterization of `IsWeakPSupersolution u`. -/
theorem isWeakPSupersolution_def (u : W1p m Ω p) : IsWeakPSupersolution u ↔
    ∀ φ : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (φ : W1p m Ω p) x) →
      0 ≤ pLaplacePairing u (φ : W1p m Ω p) := by rfl

/-- Equivalence characterizing weak `p`-supersolutions via nonnegative `W^{1,p}_0(Ω, m)` test
functions. -/
@[grind =] theorem isWeakPSupersolution_iff {u : W1p m Ω p} : IsWeakPSupersolution u ↔
    ∀ φ : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (φ : W1p m Ω p) x) →
      0 ≤ pLaplacePairing u (φ : W1p m Ω p) := by rfl

/-- A function `u ∈ W^{1,p}(Ω, m)` is a weak `p`-subsolution of `-Δ_p u = 0` in `Ω` if
`A_p(u, φ) ≤ 0` for every `m`-almost everywhere nonnegative `φ ∈ W^{1,p}_0(Ω, m)`. -/
def IsWeakPSubsolution (u : W1p m Ω p) : Prop :=
  ∀ φ : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (φ : W1p m Ω p) x) →
    pLaplacePairing u (φ : W1p m Ω p) ≤ 0

/-- Definitional characterization of `IsWeakPSubsolution u`. -/
theorem isWeakPSubsolution_def (u : W1p m Ω p) : IsWeakPSubsolution u ↔
    ∀ φ : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (φ : W1p m Ω p) x) →
      pLaplacePairing u (φ : W1p m Ω p) ≤ 0 := by rfl

/-- Equivalence characterizing weak `p`-subsolutions via nonnegative `W^{1,p}_0(Ω, m)` test
functions. -/
@[grind =] theorem isWeakPSubsolution_iff {u : W1p m Ω p} : IsWeakPSubsolution u ↔
    ∀ φ : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (φ : W1p m Ω p) x) →
      pLaplacePairing u (φ : W1p m Ω p) ≤ 0 := by rfl

/-- Negation duality: `-u` is a weak `p`-subsolution if and only if `u` is a weak
`p`-supersolution. -/
theorem isWeakPSubsolution_neg_iff {u : W1p m Ω p} :
    IsWeakPSubsolution (-u) ↔ IsWeakPSupersolution u := by
  simp only [isWeakPSubsolution_iff, isWeakPSupersolution_iff, pLaplacePairing_neg_left,
    neg_nonpos]

/-- Negation duality: `-u` is a weak `p`-supersolution if and only if `u` is a weak
`p`-subsolution. -/
theorem isWeakPSupersolution_neg_iff {u : W1p m Ω p} :
    IsWeakPSupersolution (-u) ↔ IsWeakPSubsolution u := by
  simp only [isWeakPSupersolution_iff, isWeakPSubsolution_iff, pLaplacePairing_neg_left,
    Left.nonneg_neg_iff]

/-- A function `u ∈ W^{1,p}(Ω, m)` is weakly `p`-harmonic in `Ω` if `A_p(u, φ) = 0` for every
`φ ∈ W^{1,p}_0(Ω, m)`. -/
def IsWeakPHarmonic (u : W1p m Ω p) : Prop :=
  ∀ φ : W1p0 m Ω p, pLaplacePairing u (φ : W1p m Ω p) = 0

/-- Definitional characterization of `IsWeakPHarmonic u`. -/
theorem isWeakPHarmonic_def (u : W1p m Ω p) :
    IsWeakPHarmonic u ↔ ∀ φ : W1p0 m Ω p, pLaplacePairing u (φ : W1p m Ω p) = 0 := by rfl

/-- Equivalence characterizing weak `p`-harmonicity via testing against `W^{1,p}_0(Ω, m)`. -/
@[grind =] theorem isWeakPHarmonic_iff {u : W1p m Ω p} :
    IsWeakPHarmonic u ↔ ∀ φ : W1p0 m Ω p, pLaplacePairing u (φ : W1p m Ω p) = 0 := by rfl

/-- Negation invariance: `-u` is weakly `p`-harmonic if and only if `u` is weakly
`p`-harmonic. -/
theorem isWeakPHarmonic_neg_iff {u : W1p m Ω p} :
    IsWeakPHarmonic (-u) ↔ IsWeakPHarmonic u := by
  simp only [isWeakPHarmonic_iff, pLaplacePairing_neg_left, neg_eq_zero]

/-- The zero function in `W^{1,p}(Ω, m)` is a weak `p`-supersolution. -/
theorem isWeakPSupersolution_zero : IsWeakPSupersolution (0 : W1p m Ω p) := fun _ _ ↦ by simp

/-- The zero function in `W^{1,p}(Ω, m)` is a weak `p`-subsolution. -/
theorem isWeakPSubsolution_zero : IsWeakPSubsolution (0 : W1p m Ω p) := fun _ _ ↦ by simp

/-- The zero function in `W^{1,p}(Ω, m)` is weakly `p`-harmonic. -/
theorem isWeakPHarmonic_zero : IsWeakPHarmonic (0 : W1p m Ω p) := fun _ ↦ by simp

/-- Every weakly `p`-harmonic function is a weak `p`-supersolution. -/
theorem IsWeakPHarmonic.isWeakPSupersolution {u : W1p m Ω p} (hu : IsWeakPHarmonic u) :
    IsWeakPSupersolution u := fun φ _ ↦ (hu φ).ge

/-- Every weakly `p`-harmonic function is a weak `p`-subsolution. -/
theorem IsWeakPHarmonic.isWeakPSubsolution {u : W1p m Ω p} (hu : IsWeakPHarmonic u) :
    IsWeakPSubsolution u := fun φ _ ↦ (hu φ).le

/-- A function `u` is a weak `p`-Dirichlet solution with zero right-hand side and boundary data `g`
if and only if `u - g ∈ W^{1,p}_0(Ω, m)` and `u` is weakly `p`-harmonic. -/
theorem isWeakPLaplaceDirichletSol_zero_iff {g u : W1p m Ω p} :
    IsWeakPLaplaceDirichletSol g 0 u ↔ u - g ∈ w1p0Submodule m Ω p ∧ IsWeakPHarmonic u := by
  simp only [isWeakPLaplaceDirichletSol_iff, isWeakPHarmonic_iff, zero_apply]

/-- Pointwise `m`-a.e. nonnegativity of `W1p.posPart`. -/
theorem value_posPart_nonneg_ae (hp_top : p ≠ ∞) (v : W1p m Ω p) :
    ∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (W1p.posPart hp_top v) x := by
  rw [W1p.value_posPart]
  exact (Lp.coeFn_posPart _).mono fun _ hx ↦ hx.symm ▸ le_max_right _ _

/-- For `1 < p < ∞`, `u ∈ W^{1,p}(Ω, m)` is weakly `p`-harmonic if and only if it is both a weak
`p`-subsolution and a weak `p`-supersolution. -/
theorem isWeakPHarmonic_iff_sub_and_super (hp1 : 1 < p) (hp_top : p ≠ ∞) {u : W1p m Ω p} :
    IsWeakPHarmonic u ↔ IsWeakPSubsolution u ∧ IsWeakPSupersolution u := by
  refine ⟨fun hu ↦ ⟨hu.isWeakPSubsolution, hu.isWeakPSupersolution⟩, fun ⟨hsub, hsup⟩ φ ↦ ?_⟩
  let φ_pos : W1p0 m Ω p :=
    ⟨W1p.posPart hp_top φ.val, W1p.posPart_mem_w1p0Submodule hp_top φ.property⟩
  let φ_neg : W1p0 m Ω p :=
    ⟨W1p.posPart hp_top (-φ.val),
      W1p.posPart_mem_w1p0Submodule hp_top (Submodule.neg_mem _ φ.property)⟩
  have hpos_ae := value_posPart_nonneg_ae hp_top φ.val
  have hneg_ae := value_posPart_nonneg_ae hp_top (-φ.val)
  have hdecomp : (φ : W1p m Ω p) = φ_pos.val - φ_neg.val := W1p.ext_value <| Lp.ext <| by
    filter_upwards [W1p.value_sub_ae φ_pos.val φ_neg.val,
      W1p.value_posPart hp_top φ.val ▸ Lp.coeFn_posPart (W1p.value φ.val),
      W1p.value_posPart hp_top (-φ.val) ▸ Lp.coeFn_posPart (W1p.value (-φ.val)),
      W1p.value_neg_ae φ.val] with x hsub_x hp_x hn_x hneg_x
    rw [hsub_x, Pi.sub_apply, hp_x, hn_x, hneg_x, Pi.neg_apply]
    rcases le_total 0 (W1p.value φ.val x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  rw [hdecomp, pLaplacePairing_sub_right hp1 hp_top,
    le_antisymm (hsub φ_pos hpos_ae) (hsup φ_pos hpos_ae),
    le_antisymm (hsub φ_neg hneg_ae) (hsup φ_neg hneg_ae), sub_self]

end WeakSolutionPredicates

end TauCeti.PDE
