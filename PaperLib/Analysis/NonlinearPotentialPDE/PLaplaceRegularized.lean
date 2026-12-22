module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.AsymptoticRayleigh
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.MaximalInfinityEigenfunction
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.MorreyZero
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.PQAsymptoticPDE
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.PQEigenfunction
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.SublinearInfinityComparison
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakToViscosity
public import PaperLib.Analysis.NonlinearPotentialPDE.RadialEllipticWeight

import Mathlib.Analysis.Convex.Quasiconvex
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Variational.BoundedSublevels
import TauCeti.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Sobolev.Duality.Basic

/-!
# Regularized Radial Elliptic Variational Theory in `W^{1,2}`

For any `w : RadialEllipticWeight`, this module develops the `W^{1,2}` variational theory for
weak solutions of `-div (w.flux (∇h)) = 0`:

1. Continuity, convexity, and directional Gateaux differentiability of the integral energy
   `w.dirichletEnergy v = ∫_Ω w.energy (∇v)` on `W^{1,2}(Ω)`.
2. Existence and uniqueness of Dirichlet minimizers and weak solutions in `g + W_0^{1,2}(Ω)` under
   2-Poincaré coercivity (`RadialEllipticWeight.existsUnique_dirichletMin`).
3. One-sided and two-sided `L^∞` maximum principles (`RadialEllipticWeight.ae_le_of_isWeakSol`,
   `RadialEllipticWeight.ae_abs_le_of_isWeakSol`).
4. Averaged flux derivative and discrete integration by parts for difference quotients of
   `w.flux (∇h)` (`RadialEllipticWeight.avgFluxDeriv`, `integral_flux_diffQuot_eq_zero`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace TauCeti.PDE

section VariationalH1

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E}

/-- Integral Dirichlet energy `J_w(v) = ∫_Ω w.energy (∇v)` on `W^{1,2}(Ω)`. -/
def RadialEllipticWeight.dirichletEnergy (w : RadialEllipticWeight)
    (v : W1p m Ω 2) : ℝ :=
  ∫ x in (Ω : Set E), w.energy (W1p.gradient v x) ∂m

theorem RadialEllipticWeight.dirichletEnergy_def (w : RadialEllipticWeight)
    (v : W1p m Ω 2) :
    w.dirichletEnergy v =
      ∫ x in (Ω : Set E), w.energy (W1p.gradient v x) ∂m := by
  rfl

private lemma integrable_norm_gradient_sq (v : W1p m Ω 2) :
    Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ 2) (m.restrict (Ω : Set E)) :=
  (Lp.memLp (W1p.gradient v)).norm.integrable_sq

theorem RadialEllipticWeight.integrable_energy_gradient (w : RadialEllipticWeight)
    (v : W1p m Ω 2) :
    Integrable (fun x ↦ w.energy (W1p.gradient v x)) (m.restrict (Ω : Set E)) := by
  have hcont : Continuous (w.energy : E → ℝ) :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (w.hasFDerivAt_energy ξ).continuousAt
  have hmeas : AEStronglyMeasurable (fun x ↦ w.energy (W1p.gradient v x))
      (m.restrict (Ω : Set E)) :=
    hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient v))
  have hdom : Integrable (fun x ↦ (1 / 2 : ℝ) * w.cHi * ‖W1p.gradient v x‖ ^ 2)
      (m.restrict (Ω : Set E)) :=
    (integrable_norm_gradient_sq v).const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (w.energy_nonneg _)]
  exact (w.energy_bounds _).2

theorem RadialEllipticWeight.integrable_inner_flux_gradient (w : RadialEllipticWeight)
    (u v : W1p m Ω 2) :
    Integrable (fun x ↦ ⟪w.flux (W1p.gradient u x), W1p.gradient v x⟫_ℝ)
      (m.restrict (Ω : Set E)) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ⟪w.flux (W1p.gradient u x), W1p.gradient v x⟫_ℝ)
      (m.restrict (Ω : Set E)) :=
    (w.contDiff_flux.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient u))).inner
      (Lp.aestronglyMeasurable (W1p.gradient v))
  have hdom : Integrable (fun x ↦ w.cHi * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖))
      (m.restrict (Ω : Set E)) :=
    ((Lp.memLp (W1p.gradient u)).norm.integrable_mul
      (Lp.memLp (W1p.gradient v)).norm).const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪w.flux (W1p.gradient u x), W1p.gradient v x⟫_ℝ|
      ≤ ‖w.flux (W1p.gradient u x)‖ * ‖W1p.gradient v x‖ := abs_real_inner_le_norm _ _
    _ = w.μ (‖W1p.gradient u x‖ ^ 2) * ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ := by
        rw [w.norm_flux]
    _ ≤ w.cHi * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (w.hμ_bounds _ (sq_nonneg _)).2 (norm_nonneg _))
          (norm_nonneg _)

private lemma norm_gradient_sq_eq (u : W1p m Ω 2) :
    ‖W1p.gradient u‖ ^ 2 = ∫ x in (Ω : Set E), ‖W1p.gradient u x‖ ^ 2 ∂m :=
  (W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u).symm

theorem RadialEllipticWeight.continuous_dirichletEnergy (w : RadialEllipticWeight) :
    Continuous (w.dirichletEnergy (m := m) (Ω := Ω)) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  set M := w.cHi * (2 * ‖W1p.gradient u‖ + 1) + 1
  have hM : 0 < M := by positivity [w.c_hi_pos]
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun v huv ↦ ?_⟩
  rw [Real.dist_eq, dirichletEnergy, dirichletEnergy,
    ← integral_sub (w.integrable_energy_gradient v) (w.integrable_energy_gradient u)]
  have hvu : ‖W1p.gradient (v - u)‖ ≤ dist v u := by
    rw [dist_eq_norm]
    exact W1p.norm_gradient_le (v - u)
  have hgv : ‖W1p.gradient v‖ ≤ ‖W1p.gradient u‖ + 1 := by
    have : ‖W1p.gradient v‖ - ‖W1p.gradient u‖ ≤ ‖W1p.gradient v - W1p.gradient u‖ :=
      norm_sub_norm_le _ _
    rw [← map_sub] at this
    linarith [hvu.trans (lt_min_iff.mp huv).1.le]
  have hbd : |∫ x in (Ω : Set E),
        (w.energy (W1p.gradient v x) - w.energy (W1p.gradient u x)) ∂m| ≤
      w.cHi * (‖W1p.gradient v‖ + ‖W1p.gradient u‖) * ‖W1p.gradient (v - u)‖ := by
    have hint_vu : Integrable (fun x ↦ ‖W1p.gradient v x‖ * ‖W1p.gradient (v - u) x‖)
        (m.restrict (Ω : Set E)) :=
      (Lp.memLp (W1p.gradient v)).norm.integrable_mul (Lp.memLp (W1p.gradient (v - u))).norm
    have hint_uu : Integrable (fun x ↦ ‖W1p.gradient u x‖ * ‖W1p.gradient (v - u) x‖)
        (m.restrict (Ω : Set E)) :=
      (Lp.memLp (W1p.gradient u)).norm.integrable_mul (Lp.memLp (W1p.gradient (v - u))).norm
    have hint1 : Integrable (fun x ↦ (‖W1p.gradient v x‖ + ‖W1p.gradient u x‖) *
        ‖W1p.gradient (v - u) x‖) (m.restrict (Ω : Set E)) := by
      have heq : (fun x ↦ (‖W1p.gradient v x‖ + ‖W1p.gradient u x‖) *
            ‖W1p.gradient (v - u) x‖) =
          fun x ↦ ‖W1p.gradient v x‖ * ‖W1p.gradient (v - u) x‖ +
            ‖W1p.gradient u x‖ * ‖W1p.gradient (v - u) x‖ := funext fun _ ↦ by ring
      rw [heq]; exact hint_vu.add hint_uu
    have hpt : ∫ x in (Ω : Set E),
          |w.energy (W1p.gradient v x) - w.energy (W1p.gradient u x)| ∂m ≤
        w.cHi * ∫ x in (Ω : Set E),
          (‖W1p.gradient v x‖ + ‖W1p.gradient u x‖) * ‖W1p.gradient (v - u) x‖ ∂m := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((w.integrable_energy_gradient v).sub
        (w.integrable_energy_gradient u)).abs (hint1.const_mul _) ?_
      filter_upwards [W1p.gradient_sub_ae v u] with x hx
      calc |w.energy (W1p.gradient v x) - w.energy (W1p.gradient u x)|
          ≤ w.cHi * (‖W1p.gradient v x‖ + ‖W1p.gradient u x‖) *
              ‖W1p.gradient v x - W1p.gradient u x‖ := w.abs_energy_sub_le _ _
        _ = w.cHi * ((‖W1p.gradient v x‖ + ‖W1p.gradient u x‖) *
              ‖W1p.gradient (v - u) x‖) := by
            rw [hx, Pi.sub_apply]; ring
    have hcs : ∫ x in (Ω : Set E),
        (‖W1p.gradient v x‖ + ‖W1p.gradient u x‖) * ‖W1p.gradient (v - u) x‖ ∂m ≤
        (‖W1p.gradient v‖ + ‖W1p.gradient u‖) * ‖W1p.gradient (v - u)‖ := by
      have hmem : ∀ q : W1p m Ω 2,
          MemLp (W1p.gradient q : E → E) (ENNReal.ofReal (2 : ℝ)) (m.restrict (Ω : Set E)) :=
        fun q ↦ by simpa using Lp.memLp (W1p.gradient q)
      have hsq : ∀ q : W1p m Ω 2,
          (∫ x in (Ω : Set E), ‖W1p.gradient q x‖ ^ (2 : ℝ) ∂m) ^ ((1 : ℝ) / 2) =
            ‖W1p.gradient q‖ := fun q ↦ by
        simp only [Real.rpow_two, ← Real.sqrt_eq_rpow,
          W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, Real.sqrt_sq (norm_nonneg _)]
      have hL2 := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (hmem v) (hmem (v - u))
      have hL2' := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (hmem u) (hmem (v - u))
      rw [hsq v, hsq (v - u)] at hL2
      rw [hsq u, hsq (v - u)] at hL2'
      have hadd : (fun x ↦ (‖W1p.gradient v x‖ + ‖W1p.gradient u x‖) *
            ‖W1p.gradient (v - u) x‖) =
          fun x ↦ ‖W1p.gradient v x‖ * ‖W1p.gradient (v - u) x‖ +
            ‖W1p.gradient u x‖ * ‖W1p.gradient (v - u) x‖ := funext fun _ ↦ by ring
      rw [hadd, integral_add hint_vu hint_uu]
      linarith
    calc |∫ x in (Ω : Set E), (w.energy (W1p.gradient v x) - w.energy (W1p.gradient u x)) ∂m|
        ≤ ∫ x in (Ω : Set E),
            |w.energy (W1p.gradient v x) - w.energy (W1p.gradient u x)| ∂m :=
          abs_integral_le_integral_abs
      _ ≤ w.cHi * ((‖W1p.gradient v‖ + ‖W1p.gradient u‖) * ‖W1p.gradient (v - u)‖) :=
          hpt.trans (mul_le_mul_of_nonneg_left hcs w.c_hi_pos.le)
      _ = w.cHi * (‖W1p.gradient v‖ + ‖W1p.gradient u‖) * ‖W1p.gradient (v - u)‖ := by ring
  calc |∫ x in (Ω : Set E), (w.energy (W1p.gradient v x) - w.energy (W1p.gradient u x)) ∂m|
      ≤ w.cHi * (‖W1p.gradient v‖ + ‖W1p.gradient u‖) * ‖W1p.gradient (v - u)‖ := hbd
    _ ≤ w.cHi * (2 * ‖W1p.gradient u‖ + 1) * dist v u := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) w.c_hi_pos.le) hvu
          (norm_nonneg _) (mul_nonneg w.c_hi_pos.le (by positivity))
    _ ≤ M * dist v u := by gcongr; linarith
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_min_iff.mp huv).2 hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

theorem RadialEllipticWeight.convexOn_dirichletEnergy (w : RadialEllipticWeight) :
    ConvexOn ℝ (univ : Set (W1p m Ω 2)) (w.dirichletEnergy (m := m) (Ω := Ω)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [RadialEllipticWeight.dirichletEnergy_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((w.integrable_energy_gradient u).const_mul a)
      ((w.integrable_energy_gradient v).const_mul b)]
  refine integral_mono_ae (w.integrable_energy_gradient (a • u + b • v))
    (((w.integrable_energy_gradient u).const_mul a).add
      ((w.integrable_energy_gradient v).const_mul b)) ?_
  filter_upwards [W1p.gradient_add_ae (a • u) (b • v), W1p.gradient_smul_ae a u,
    W1p.gradient_smul_ae b v] with x hadd hsa hsb
  simp only [Pi.add_apply, Pi.smul_apply] at hadd hsa hsb
  rw [hadd, hsa, hsb]
  exact w.convexOn_energy.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Gateaux derivative of `w.dirichletEnergy` along `u + t • φ`. -/
theorem RadialEllipticWeight.hasDerivAt_dirichletEnergy_line (w : RadialEllipticWeight)
    (u φ : W1p m Ω 2) :
    HasDerivAt (fun t : ℝ ↦ w.dirichletEnergy (u + t • φ))
      (∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient u x), W1p.gradient φ x⟫_ℝ ∂m) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  let F : ℝ → E → ℝ := fun t x ↦
    t⁻¹ * (w.energy (W1p.gradient u x + t • W1p.gradient φ x) - w.energy (W1p.gradient u x))
  have hslope : ∀ t : ℝ, t ≠ 0 →
      slope (fun s : ℝ ↦ w.dirichletEnergy (u + s • φ)) 0 t =
        ∫ x in (Ω : Set E), F t x ∂m := by
    intro t _
    simp only [slope_def_field, zero_smul, add_zero, sub_zero,
      RadialEllipticWeight.dirichletEnergy_def,
      ← integral_sub (w.integrable_energy_gradient (u + t • φ)) (w.integrable_energy_gradient u),
      div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_add_ae u (t • φ), W1p.gradient_smul_ae t φ] with x ha hs
    dsimp only [F]
    simp only [Pi.add_apply, Pi.smul_apply] at ha hs
    rw [ha, hs]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := F)
    (bound := fun x ↦ w.cHi * (2 * ‖W1p.gradient u x‖ + ‖W1p.gradient φ x‖) *
      ‖W1p.gradient φ x‖) ?_ ?_ ?_ ?_).congr' ?_
  · exact Eventually.of_forall fun t ↦ by
      have hcont : Continuous (w.energy : E → ℝ) :=
        continuous_iff_continuousAt.mpr fun ξ ↦ (w.hasFDerivAt_energy ξ).continuousAt
      exact ((hcont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (W1p.gradient u)).add
          ((Lp.aestronglyMeasurable (W1p.gradient φ)).const_smul t))).sub
        (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u)))).const_mul _
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with t ht ht0
    refine Eventually.of_forall fun x ↦ ?_
    have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    have hbd := w.abs_energy_sub_le (W1p.gradient u x + t • W1p.gradient φ x) (W1p.gradient u x)
    have hsub : W1p.gradient u x + t • W1p.gradient φ x - W1p.gradient u x =
        t • W1p.gradient φ x := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs] at hbd
    have hsum : ‖W1p.gradient u x + t • W1p.gradient φ x‖ + ‖W1p.gradient u x‖ ≤
        2 * ‖W1p.gradient u x‖ + ‖W1p.gradient φ x‖ := by
      have htr := norm_add_le (W1p.gradient u x) (t • W1p.gradient φ x)
      rw [norm_smul, Real.norm_eq_abs] at htr
      nlinarith [norm_nonneg (W1p.gradient φ x)]
    calc |t|⁻¹ * |w.energy (W1p.gradient u x + t • W1p.gradient φ x) -
            w.energy (W1p.gradient u x)|
        ≤ |t|⁻¹ * (w.cHi * (‖W1p.gradient u x + t • W1p.gradient φ x‖ + ‖W1p.gradient u x‖) *
            (|t| * ‖W1p.gradient φ x‖)) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = w.cHi * (‖W1p.gradient u x + t • W1p.gradient φ x‖ + ‖W1p.gradient u x‖) *
            ‖W1p.gradient φ x‖ := by field_simp [abs_ne_zero.mpr ht0]
      _ ≤ w.cHi * (2 * ‖W1p.gradient u x‖ + ‖W1p.gradient φ x‖) * ‖W1p.gradient φ x‖ := by
          gcongr; exact w.c_hi_pos.le
  · have hu := (Lp.memLp (W1p.gradient u)).norm
    have hφ := (Lp.memLp (W1p.gradient φ)).norm
    have h1 : Integrable (fun x ↦ (2 * ‖W1p.gradient u x‖ + ‖W1p.gradient φ x‖) *
        ‖W1p.gradient φ x‖) (m.restrict (Ω : Set E)) :=
      ((hu.const_mul 2).add hφ).integrable_mul hφ
    simpa [mul_assoc] using h1.const_mul w.cHi
  · refine Eventually.of_forall fun x ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ w.energy (W1p.gradient u x + s • W1p.gradient φ x))
        ⟪w.flux (W1p.gradient u x), W1p.gradient φ x⟫_ℝ 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ W1p.gradient u x + s • W1p.gradient φ x)
          (W1p.gradient φ x) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (W1p.gradient φ x)).const_add
          (W1p.gradient u x)
      have he := w.hasFDerivAt_energy (W1p.gradient u x)
      rw [show W1p.gradient u x = W1p.gradient u x + (0 : ℝ) • W1p.gradient φ x by simp] at he
      simpa [Function.comp_def, innerSL_apply_apply] using he.comp_hasDerivAt 0 hline
    simpa [F, slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hslope t ht).symm

variable [FiniteDimensional ℝ E]

/-- Weak Euler–Lagrange equation for a radial elliptic weight on `Ω`. -/
def RadialEllipticWeight.IsWeakSol (w : RadialEllipticWeight) (u : W1p m Ω 2) : Prop :=
  ∀ φ : W1p0 m Ω 2,
    ∫ x in (Ω : Set E),
      ⟪w.flux (W1p.gradient u x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m = 0

theorem RadialEllipticWeight.isWeakSol_def (w : RadialEllipticWeight) (u : W1p m Ω 2) :
    w.IsWeakSol u ↔ ∀ φ : W1p0 m Ω 2,
      ∫ x in (Ω : Set E),
        ⟪w.flux (W1p.gradient u x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ ∂m = 0 := by
  rfl

theorem RadialEllipticWeight.isWeakSol_neg (w : RadialEllipticWeight) {u : W1p m Ω 2}
    (hu : w.IsWeakSol u) : w.IsWeakSol (-u) := by
  intro φ
  have hae : (fun x ↦ ⟪w.flux (W1p.gradient (-u) x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ) =ᵐ[
      m.restrict (Ω : Set E)]
      fun x ↦ -⟪w.flux (W1p.gradient u x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ := by
    filter_upwards [W1p.gradient_neg_ae u] with x hx
    rw [hx, Pi.neg_apply, w.flux_def, norm_neg, smul_neg, ← w.flux_def, inner_neg_left]
  rw [integral_congr_ae hae, integral_neg, hu φ, neg_zero]

/-- Existence and uniqueness of a minimizer and weak solution in `g + W_0^{1,2}(Ω)` under
2-Poincaré coercivity. -/
theorem RadialEllipticWeight.existsUnique_dirichletMin (w : RadialEllipticWeight)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω 2 C_P) (g : W1p m Ω 2) :
    ∃! h : W1p m Ω 2,
      h - g ∈ w1p0Submodule m Ω 2 ∧
      w.IsWeakSol h ∧
      ∀ v : W1p m Ω 2, v - g ∈ w1p0Submodule m Ω 2 →
        w.dirichletEnergy h ≤ w.dirichletEnergy v := by
  let A : Set (W1p m Ω 2) := {v | v - g ∈ w1p0Submodule m Ω 2}
  have hA_closed : IsClosed A := isClosed_affineDirichletSet g
  have hA_conv : Convex ℝ A := convex_affineDirichletSet g
  have hqconv : QuasiconvexOn ℝ A (w.dirichletEnergy (m := m) (Ω := Ω)) :=
    (w.convexOn_dirichletEnergy.subset (subset_univ A) hA_conv).quasiconvexOn
  have hcoerc : HasBoundedSublevelsOn (w.dirichletEnergy (m := m) (Ω := Ω)) A := by
    have hlow : ∀ v ∈ A,
        (1 / 2 : ℝ) * w.cLo * ‖W1p.gradient v‖ ^ 2 ≤ w.dirichletEnergy v := fun v _ ↦ by
      rw [RadialEllipticWeight.dirichletEnergy_def, norm_gradient_sq_eq, ← integral_const_mul]
      refine integral_mono_ae ((integrable_norm_gradient_sq v).const_mul _)
        (w.integrable_energy_gradient v) (Eventually.of_forall fun x ↦ (w.energy_bounds _).1)
    have hCP : 0 ≤ C_P := ((supportsPPoincare_def m Ω 2 C_P).mp hP).1
    have hK : 0 < 1 + C_P := by linarith
    have hα : 0 < w.cLo / (8 * (1 + C_P) ^ 2) := by positivity [w.hc_lo]
    set α : ℝ := w.cLo / (8 * (1 + C_P) ^ 2)
    set β : ℝ := (1 / 2 : ℝ) * w.cLo * (‖g‖ ^ 2 / (2 * (1 + C_P) ^ 2) + ‖W1p.gradient g‖ ^ 2)
    have hquad : ∀ v ∈ A, α * ‖v‖ ^ 2 - β ≤ w.dirichletEnergy v := fun v hv ↦ by
      have hvg : ‖v - g‖ ≤ (1 + C_P) * ‖W1p.gradient (v - g)‖ :=
        hP.norm_le_one_add_mul_norm_gradient hv
      have hnorm : ‖v‖ ≤ (1 + C_P) * (‖W1p.gradient v‖ + ‖W1p.gradient g‖) + ‖g‖ := by
        have h1 : ‖v‖ ≤ ‖v - g‖ + ‖g‖ := by
          simpa [sub_add_cancel] using norm_add_le (v - g) g
        have h2 : ‖W1p.gradient (v - g)‖ ≤ ‖W1p.gradient v‖ + ‖W1p.gradient g‖ := by
          rw [map_sub]; exact norm_sub_le _ _
        nlinarith
      have hsq1 : ‖v‖ ^ 2 ≤
          2 * (1 + C_P) ^ 2 * (‖W1p.gradient v‖ + ‖W1p.gradient g‖) ^ 2 + 2 * ‖g‖ ^ 2 := by
        have h1 : ‖v‖ ^ 2 ≤ ((1 + C_P) * (‖W1p.gradient v‖ + ‖W1p.gradient g‖) + ‖g‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg v]) hnorm
        nlinarith [sq_nonneg ((1 + C_P) * (‖W1p.gradient v‖ + ‖W1p.gradient g‖) - ‖g‖)]
      have hsq2 : (‖W1p.gradient v‖ + ‖W1p.gradient g‖) ^ 2 ≤
          2 * ‖W1p.gradient v‖ ^ 2 + 2 * ‖W1p.gradient g‖ ^ 2 := by
        nlinarith [sq_nonneg (‖W1p.gradient v‖ - ‖W1p.gradient g‖)]
      have hsq3 : ‖v‖ ^ 2 ≤
          4 * (1 + C_P) ^ 2 * ‖W1p.gradient v‖ ^ 2 +
            4 * (1 + C_P) ^ 2 * ‖W1p.gradient g‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
        nlinarith [sq_nonneg (1 + C_P)]
      have hden : 0 < 8 * (1 + C_P) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq3 (div_nonneg w.hc_lo.le hden.le)
      have hident : α *
          (4 * (1 + C_P) ^ 2 * ‖W1p.gradient v‖ ^ 2 +
            4 * (1 + C_P) ^ 2 * ‖W1p.gradient g‖ ^ 2 + 2 * ‖g‖ ^ 2) =
          (1 / 2 : ℝ) * w.cLo * ‖W1p.gradient v‖ ^ 2 + β := by
        dsimp only [α, β]; field_simp [hK.ne']; ring
      have hfin : α * ‖v‖ ^ 2 - β ≤ (1 / 2 : ℝ) * w.cLo * ‖W1p.gradient v‖ ^ 2 := by linarith
      exact hfin.trans (hlow v hv)
    refine TauCeti.hasBoundedSublevelsOn_iff_forall_exists_le_of_le_norm.mpr fun b ↦
      ⟨Real.sqrt (max ((b + β) / α) 0), fun v hvA hvR ↦ ?_⟩
    have hsqR : max ((b + β) / α) 0 ≤ ‖v‖ ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (max ((b + β) / α) 0) := Real.sqrt_nonneg _
      have := sq_le_sq' (by linarith) hvR
      rwa [Real.sq_sqrt (le_max_right _ _)] at this
    have h1 : (b + β) / α ≤ ‖v‖ ^ 2 := (le_max_left _ _).trans hsqR
    have h2 : b ≤ α * ‖v‖ ^ 2 - β := by
      have := mul_le_mul_of_nonneg_left h1 hα.le
      rw [mul_div_cancel₀ _ hα.ne'] at this
      linarith
    exact h2.trans (hquad v hvA)
  obtain ⟨h, hhA, hmin_prop⟩ :=
    hqconv.exists_isMinOn_of_isClosed
      (W1p.surjective_inclusionInDoubleDual (by norm_num) (by simp))
      w.continuous_dirichletEnergy.continuousOn.lowerSemicontinuousOn
      ⟨g, by simp [A]⟩ hA_conv hA_closed hcoerc
  have hmin : ∀ v : W1p m Ω 2, v - g ∈ w1p0Submodule m Ω 2 →
      w.dirichletEnergy h ≤ w.dirichletEnergy v := fun v hv ↦
    isMinOn_iff.mp hmin_prop v hv
  have hweak : w.IsWeakSol h := by
    intro φ
    have hloc : IsLocalMin (fun t : ℝ ↦ w.dirichletEnergy (h + t • (φ : W1p m Ω 2))) 0 :=
      Eventually.of_forall fun t ↦ by
        simp only [zero_smul, add_zero]
        refine hmin (h + t • (φ : W1p m Ω 2)) ?_
        rw [show h + t • (φ : W1p m Ω 2) - g =
          (h - g) + t • (φ : W1p m Ω 2) by abel]
        exact Submodule.add_mem _ hhA (Submodule.smul_mem _ t φ.property)
    exact (w.hasDerivAt_dirichletEnergy_line h (φ : W1p m Ω 2)).deriv ▸ hloc.deriv_eq_zero
  refine ⟨h, ⟨hhA, hweak, hmin⟩, fun h' ⟨hh'A, hweak', _⟩ ↦ ?_⟩
  have hdiff : h' - h ∈ w1p0Submodule m Ω 2 :=
    (show h' - h = (h' - g) - (h - g) by abel) ▸ Submodule.sub_mem _ hh'A hhA
  let φ : W1p0 m Ω 2 := ⟨h' - h, hdiff⟩
  have heq : ∫ x in (Ω : Set E),
      ⟪w.flux (W1p.gradient h' x) - w.flux (W1p.gradient h x),
        W1p.gradient (h' - h) x⟫_ℝ ∂m = 0 := by
    have h1 := hweak' φ
    have h2 := hweak φ
    have : (fun x ↦ ⟪w.flux (W1p.gradient h' x) - w.flux (W1p.gradient h x),
        W1p.gradient (h' - h) x⟫_ℝ) =
        fun x ↦ ⟪w.flux (W1p.gradient h' x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ -
          ⟪w.flux (W1p.gradient h x), W1p.gradient (φ : W1p m Ω 2) x⟫_ℝ := by
      ext x; exact inner_sub_left _ _ _
    rw [this, integral_sub (w.integrable_inner_flux_gradient h' _)
      (w.integrable_inner_flux_gradient h _), h1, h2, sub_self]
  have hge : (1 - w.θLo) * w.cLo * ‖W1p.gradient (h' - h)‖ ^ 2 ≤ 0 := by
    rw [← heq, norm_gradient_sq_eq, ← integral_const_mul]
    refine integral_mono_ae ((integrable_norm_gradient_sq (h' - h)).const_mul _)
      (((w.integrable_inner_flux_gradient h' _).sub
        (w.integrable_inner_flux_gradient h _)).congr
        (Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)) ?_
    filter_upwards [W1p.gradient_sub_ae h' h] with x hx
    rw [hx, Pi.sub_apply]
    exact w.inner_flux_sub_ge (W1p.gradient h' x) (W1p.gradient h x)
  have hgrad0 : W1p.gradient (h' - h) = 0 := by
    have hc : 0 < (1 - w.θLo) * w.cLo := mul_pos w.one_sub_θ_lo_pos w.hc_lo
    have h0 : ‖W1p.gradient (h' - h)‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  exact sub_eq_zero.mp (hP.eq_zero_of_gradient_eq_zero hdiff hgrad0)

/-- Maximum principle for `w.IsWeakSol`: if `h - g ∈ W^{1,2}_0(Ω)` and `g ≤ M` a.e. (`M ≥ 0`),
then `h ≤ M` a.e. on `Ω`. -/
theorem RadialEllipticWeight.ae_le_of_isWeakSol (w : RadialEllipticWeight)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω 2 C_P) {h g : W1p m Ω 2}
    (hh : w.IsWeakSol h) (hbdry : h - g ∈ w1p0Submodule m Ω 2)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ᵐ x ∂m.restrict (Ω : Set E), W1p.value g x ≤ M) :
    ∀ᵐ x ∂m.restrict (Ω : Set E), W1p.value h x ≤ M := by
  have hmem : W1p.posPartAbove (by simp) hM h ∈ w1p0Submodule m Ω 2 := by
    let S : Set (W1p m Ω 2) :=
      {v | W1p.posPartAbove (by simp) hM (g + v) ∈ w1p0Submodule m Ω 2}
    have hS_closed : IsClosed S :=
      (w1p0Submodule m Ω 2).isClosed.preimage
        ((W1p.continuous_posPartAbove (by simp) hM).comp (continuous_const.add continuous_id))
    have hsub : w1p0Submodule m Ω 2 ≤ S :=
      w1p0Submodule_subset_of_isClosed hS_closed fun φ ↦ by
        refine W1p.mem_w1p0Submodule_of_isCompact (by simp) φ.hasCompactSupport
          φ.tsupport_subset ?_
        filter_upwards [W1p.value_posPartAbove_ae (by simp) hM
            (g + W1p.ofTestFunctionₗ m Ω 2 φ),
          W1p.value_add_ae g (W1p.ofTestFunctionₗ m Ω 2 φ),
          W1p.value_ofTestFunctionₗ_ae (p := 2) φ, hg] with x hpos hadd hφ hgx hxK
        rw [hpos, hadd, Pi.add_apply, hφ, image_eq_zero_of_notMem_tsupport hxK, add_zero,
          max_eq_right (by linarith)]
    have h1 := hsub hbdry
    simpa [S, add_sub_cancel] using h1
  let ψ : W1p0 m Ω 2 := ⟨W1p.posPartAbove (by simp) hM h, hmem⟩
  have hzero := hh ψ
  have hge : w.cLo * ‖W1p.gradient (ψ : W1p m Ω 2)‖ ^ 2 ≤ 0 := by
    rw [← hzero, norm_gradient_sq_eq, ← integral_const_mul]
    refine integral_mono_ae ((integrable_norm_gradient_sq (ψ : W1p m Ω 2)).const_mul _)
      (w.integrable_inner_flux_gradient h (ψ : W1p m Ω 2)) ?_
    filter_upwards [W1p.gradient_posPartAbove_ae (by simp) hM h] with x hx
    change w.cLo * ‖W1p.gradient (W1p.posPartAbove (by simp) hM h) x‖ ^ 2 ≤
      ⟪w.flux (W1p.gradient h x), W1p.gradient (W1p.posPartAbove (by simp) hM h) x⟫_ℝ
    rw [hx]
    by_cases hgt : M < W1p.value h x
    · rw [indicator_of_mem hgt, w.flux_def, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (w.hμ_bounds _ (sq_nonneg _)).1 (sq_nonneg _)
    · rw [indicator_of_notMem hgt]; simp
  have hgrad0 : W1p.gradient (ψ : W1p m Ω 2) = 0 := by
    have h0 : ‖W1p.gradient (ψ : W1p m Ω 2)‖ ^ 2 ≤ 0 := by nlinarith [w.hc_lo]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  have hψ0 : (ψ : W1p m Ω 2) = 0 := hP.eq_zero_of_gradient_eq_zero hmem hgrad0
  have hval0 : W1p.value (W1p.posPartAbove (by simp) hM h) = 0 := by
    change W1p.value (ψ : W1p m Ω 2) = 0
    rw [hψ0, map_zero]
  filter_upwards [W1p.value_posPartAbove_ae (by simp) hM h,
    Lp.eq_zero_iff_ae_eq_zero.mp hval0] with x hx hz
  have : max (W1p.value h x - M) 0 = 0 := hx.symm.trans hz
  linarith [le_max_left (W1p.value h x - M) 0]

/-- Two-sided `L^∞` maximum principle for `w.IsWeakSol`. -/
theorem RadialEllipticWeight.ae_abs_le_of_isWeakSol (w : RadialEllipticWeight)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω 2 C_P) {h g : W1p m Ω 2}
    (hh : w.IsWeakSol h) (hbdry : h - g ∈ w1p0Submodule m Ω 2)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ᵐ x ∂m.restrict (Ω : Set E), |W1p.value g x| ≤ M) :
    ∀ᵐ x ∂m.restrict (Ω : Set E), |W1p.value h x| ≤ M := by
  have hup := w.ae_le_of_isWeakSol hP hh hbdry hM (hg.mono fun x hx ↦ (le_abs_self _).trans hx)
  have hbdry_neg : (-h) - (-g) ∈ w1p0Submodule m Ω 2 := by
    rw [show (-h) - (-g) = -(h - g) by abel]
    exact Submodule.neg_mem _ hbdry
  have hg_neg : ∀ᵐ x ∂m.restrict (Ω : Set E), W1p.value (-g) x ≤ M := by
    filter_upwards [W1p.value_neg_ae g, hg] with x hnx hx
    rw [hnx, Pi.neg_apply]; exact (neg_le_abs _).trans hx
  have hdn := w.ae_le_of_isWeakSol hP (w.isWeakSol_neg hh) hbdry_neg hM hg_neg
  filter_upwards [hup, hdn, W1p.value_neg_ae h] with x h1 h2 hnh
  rw [hnh, Pi.neg_apply] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

end VariationalH1

section FluxDifferenceQuotient

/-- Averaged directional derivative `∫₀¹ w.fluxDeriv (ξ₁ + s (ξ₂ - ξ₁)) ζ ds`. -/
def RadialEllipticWeight.avgFluxDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : RadialEllipticWeight) (ξ₁ ξ₂ ζ : E) : E :=
  ∫ s in (0 : ℝ)..1, w.fluxDeriv (ξ₁ + s • (ξ₂ - ξ₁)) ζ

@[simp]
theorem RadialEllipticWeight.avgFluxDeriv_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (w : RadialEllipticWeight) (ξ ζ : E) :
    w.avgFluxDeriv ξ ξ ζ = w.fluxDeriv ξ ζ := by
  simp [RadialEllipticWeight.avgFluxDeriv]

@[simp]
theorem RadialEllipticWeight.avgFluxDeriv_zero_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : RadialEllipticWeight) (ξ₁ ξ₂ : E) :
    w.avgFluxDeriv ξ₁ ξ₂ 0 = 0 := by
  simp [RadialEllipticWeight.avgFluxDeriv]

theorem RadialEllipticWeight.norm_fluxDeriv_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : RadialEllipticWeight) (ξ ζ : E) :
    ‖w.fluxDeriv ξ ζ‖ ≤ (1 + w.θHi) * w.μ (‖ξ‖ ^ 2) * ‖ζ‖ :=
  ((w.fluxDeriv ξ).le_opNorm ζ).trans
    (mul_le_mul_of_nonneg_right (w.opNorm_fluxDeriv_le ξ) (norm_nonneg ζ))

theorem RadialEllipticWeight.norm_fluxDeriv_apply_le_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : RadialEllipticWeight) (ξ ζ : E) :
    ‖w.fluxDeriv ξ ζ‖ ≤ (1 + w.θHi) * w.cHi * ‖ζ‖ := by
  have h1 := w.norm_fluxDeriv_apply_le ξ ζ
  have h2 := (w.hμ_bounds (‖ξ‖ ^ 2) (sq_nonneg _)).2
  have h3 : 0 ≤ 1 + w.θHi := w.one_add_θ_hi_pos.le
  calc ‖w.fluxDeriv ξ ζ‖
      ≤ (1 + w.θHi) * w.μ (‖ξ‖ ^ 2) * ‖ζ‖ := h1
    _ ≤ (1 + w.θHi) * w.cHi * ‖ζ‖ := by gcongr

theorem RadialEllipticWeight.continuous_fluxDeriv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : RadialEllipticWeight) :
    Continuous (fun p : E × E ↦ w.fluxDeriv p.1 p.2) := by
  have hdμ : Continuous (fun ξ : E ↦ deriv w.μ (‖ξ‖ ^ 2)) := by
    have hd : ContDiffOn ℝ ∞ (deriv w.μ) (Ioi (-w.dom)) :=
      w.hμ_smooth.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
    exact continuous_iff_continuousAt.mpr fun ξ ↦
      (hd.continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith [w.hdom, sq_nonneg ‖ξ‖])))).comp
        (continuous_norm.pow 2).continuousAt
  have hrew : (fun p : E × E ↦ w.fluxDeriv p.1 p.2) = fun p ↦
      w.μ (‖p.1‖ ^ 2) • p.2 + (2 * deriv w.μ (‖p.1‖ ^ 2) * ⟪p.1, p.2⟫_ℝ) • p.1 :=
    funext fun p ↦ w.fluxDeriv_apply p.1 p.2
  rw [hrew]
  exact ((w.contDiff_μ_norm_sq.continuous.comp continuous_fst).smul continuous_snd).add
    (((continuous_const.mul (hdμ.comp continuous_fst)).mul
      (continuous_fst.inner continuous_snd)).smul continuous_fst)

theorem RadialEllipticWeight.continuous_avgFluxDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : RadialEllipticWeight) :
    Continuous (fun p : E × E × E ↦ w.avgFluxDeriv p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_seqContinuous]
  intro u p hu
  have hu1 : Tendsto (fun m ↦ (u m).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hu
  have hu2 : Tendsto (fun m ↦ (u m).2.1) atTop (𝓝 p.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto p).comp hu
  have hu3 : Tendsto (fun m ↦ (u m).2.2) atTop (𝓝 p.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto p).comp hu
  have hnorm_ev : ∀ᶠ m in atTop, ‖(u m).2.2‖ ≤ ‖p.2.2‖ + 1 :=
    (hu3.norm.eventually (gt_mem_nhds (lt_add_one ‖p.2.2‖))).mono fun _ hm ↦ hm.le
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ (1 + w.θHi) * w.cHi * (‖p.2.2‖ + 1))
    (Eventually.of_forall fun m ↦ (w.continuous_fluxDeriv_apply.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const)).aestronglyMeasurable)
    (hnorm_ev.mono fun m hm ↦ Eventually.of_forall fun s _ ↦ by
      have hpos : 0 ≤ (1 + w.θHi) * w.cHi := mul_nonneg w.one_add_θ_hi_pos.le w.c_hi_pos.le
      exact (w.norm_fluxDeriv_apply_le_const _ _).trans (mul_le_mul_of_nonneg_left hm hpos))
    intervalIntegrable_const (Eventually.of_forall fun s _ ↦ ?_)
  have harg : Tendsto (fun m ↦ ((u m).1 + s • ((u m).2.1 - (u m).1), (u m).2.2)) atTop
      (𝓝 (p.1 + s • (p.2.1 - p.1), p.2.2)) :=
    (hu1.add ((tendsto_const_nhds (x := s)).smul (hu2.sub hu1))).prodMk_nhds hu3
  exact (w.continuous_fluxDeriv_apply.tendsto _).comp harg

theorem RadialEllipticWeight.inner_flux_sub_eq_avgFluxDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (w : RadialEllipticWeight) (ξ₁ ξ₂ ζ : E) :
    ⟪w.flux ξ₂ - w.flux ξ₁, ζ⟫_ℝ = ⟪ξ₂ - ξ₁, w.avgFluxDeriv ξ₁ ξ₂ ζ⟫_ℝ := by
  let γ : ℝ → E := fun s ↦ ξ₁ + s • (ξ₂ - ξ₁)
  have hγd : ∀ s : ℝ, HasDerivAt γ (ξ₂ - ξ₁) s := fun s ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (ξ₂ - ξ₁)).const_add ξ₁
  have hg : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ ⟪w.flux (γ t), ζ⟫_ℝ)
        (⟪w.fluxDeriv (γ s) (ξ₂ - ξ₁), ζ⟫_ℝ) s := by
    intro s _
    have h1 := (w.hasFDerivAt_flux (γ s)).comp_hasDerivAt s (hγd s)
    have h2 := (innerSL ℝ ζ).hasFDerivAt.comp_hasDerivAt s h1
    simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h2
  have hcont_v : Continuous (fun s : ℝ ↦ w.fluxDeriv (γ s) ζ) :=
    w.continuous_fluxDeriv_apply.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
  have hcont_s : Continuous (fun s : ℝ ↦ ⟪w.fluxDeriv (γ s) (ξ₂ - ξ₁), ζ⟫_ℝ) := by
    have heq : (fun s : ℝ ↦ ⟪w.fluxDeriv (γ s) (ξ₂ - ξ₁), ζ⟫_ℝ) =
        fun s ↦ ⟪ξ₂ - ξ₁, w.fluxDeriv (γ s) ζ⟫_ℝ := funext fun s ↦ by
      rw [real_inner_comm, w.inner_fluxDeriv_symm, real_inner_comm]
    rw [heq]; exact continuous_const.inner hcont_v
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
    (hcont_s.intervalIntegrable (μ := volume) 0 1)
  have hdiff :
      ⟪w.flux (γ 1), ζ⟫_ℝ - ⟪w.flux (γ 0), ζ⟫_ℝ = ⟪w.flux ξ₂ - w.flux ξ₁, ζ⟫_ℝ := by
    simp [γ, inner_sub_left]
  rw [← hdiff, ← hftc]
  have hsymm : (fun s : ℝ ↦ ⟪w.fluxDeriv (γ s) (ξ₂ - ξ₁), ζ⟫_ℝ) =
      fun s ↦ innerSL ℝ (ξ₂ - ξ₁) (w.fluxDeriv (γ s) ζ) := funext fun s ↦ by
    rw [innerSL_apply_apply, real_inner_comm, w.inner_fluxDeriv_symm, real_inner_comm]
  rw [hsymm, RadialEllipticWeight.avgFluxDeriv]
  exact (innerSL ℝ (ξ₂ - ξ₁)).intervalIntegral_comp_comm
    (hcont_v.intervalIntegrable (μ := volume) 0 1)

theorem RadialEllipticWeight.norm_avgFluxDeriv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : RadialEllipticWeight) (ξ₁ ξ₂ ζ : E) :
    ‖w.avgFluxDeriv ξ₁ ξ₂ ζ‖ ≤ (1 + w.θHi) * w.cHi * ‖ζ‖ := by
  have hbd : ∀ s ∈ uIoc (0 : ℝ) 1, ‖w.fluxDeriv (ξ₁ + s • (ξ₂ - ξ₁)) ζ‖ ≤
      (1 + w.θHi) * w.cHi * ‖ζ‖ := fun s _ ↦ w.norm_fluxDeriv_apply_le_const _ _
  rw [RadialEllipticWeight.avgFluxDeriv]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

theorem RadialEllipticWeight.tendsto_avgFluxDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (w : RadialEllipticWeight) (ξ₁ ζ : E) {u : ℕ → E}
    (hu : Tendsto u atTop (𝓝 ξ₁)) :
    Tendsto (fun m ↦ w.avgFluxDeriv ξ₁ (u m) ζ) atTop (𝓝 (w.fluxDeriv ξ₁ ζ)) := by
  have hlim : w.fluxDeriv ξ₁ ζ = ∫ _s in (0 : ℝ)..1, w.fluxDeriv ξ₁ ζ := by
    rw [intervalIntegral.integral_const]; simp
  rw [hlim]
  have hmeas : ∀ m, AEStronglyMeasurable (fun s : ℝ ↦ w.fluxDeriv (ξ₁ + s • (u m - ξ₁)) ζ)
      (volume.restrict (uIoc (0 : ℝ) 1)) := fun m ↦
    (w.continuous_fluxDeriv_apply.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const)).aestronglyMeasurable
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (1 + w.θHi) * w.cHi * ‖ζ‖) (Eventually.of_forall hmeas)
    (Eventually.of_forall fun m ↦ Eventually.of_forall fun s _ ↦
      w.norm_fluxDeriv_apply_le_const _ _)
    intervalIntegrable_const (Eventually.of_forall fun s _ ↦ ?_)
  have harg : Tendsto (fun m ↦ (ξ₁ + s • (u m - ξ₁), ζ)) atTop (𝓝 (ξ₁, ζ)) := by
    have h0 :
        Tendsto (fun m ↦ ξ₁ + s • (u m - ξ₁)) atTop (𝓝 (ξ₁ + s • (ξ₁ - ξ₁))) :=
      (tendsto_const_nhds (x := ξ₁)).add
        ((tendsto_const_nhds (x := s)).smul (hu.sub (tendsto_const_nhds (x := ξ₁))))
    simpa using h0.prodMk_nhds (tendsto_const_nhds (x := ζ))
  exact (w.continuous_fluxDeriv_apply.tendsto (ξ₁, ζ)).comp harg

theorem memLp_two_integrable_inner {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure E}
    {f g : E → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine ((hf.norm.integrable_sq.add hg.norm.integrable_sq).div_const 2).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  have h1 := abs_real_inner_le_norm (f x) (g x)
  have h2 : 0 ≤ (‖f x‖ - ‖g x‖) ^ 2 := sq_nonneg _
  nlinarith

theorem abs_integral_inner_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure E} {f g : E → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have heq : ∫ x, ⟪f x, g x⟫_ℝ ∂μ = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]
  rw [heq]; exact abs_real_inner_le_norm _ _

/-- Discrete integration by parts for `w.IsWeakSol`: for any `v ∈ W^{1,2}_0(U)` supported in a
compact set `S ⊆ U` with `cthickening r S ⊆ Ω` and `0 < |t| < r`, the forward difference
quotient of `w.flux (∇h)` tested against `∇v` vanishes. -/
theorem RadialEllipticWeight.integral_flux_diffQuot_eq_zero {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω U : Opens E} (w : RadialEllipticWeight)
    {h : W1p m Ω 2} (hh : w.IsWeakSol h) (hU : U ≤ Ω)
    {e : E} (he : ‖e‖ = 1) {r t : ℝ} (htr : |t| < r)
    {S : Set E} (hS : IsCompact S) (hSΩ : cthickening r S ⊆ (Ω : Set E))
    (v : W1p0 m U 2)
    (hvS : ∀ᵐ x ∂m.restrict (U : Set E), x ∉ S → W1p.value (v : W1p m U 2) x = 0)
    (hvgS : ∀ᵐ x ∂m.restrict (U : Set E), x ∉ S → W1p.gradient (v : W1p m U 2) x = 0) :
    ∫ x in (U : Set E),
      ⟪t⁻¹ • (w.flux (W1p.gradient h (x + t • e)) - w.flux (W1p.gradient h x)),
        W1p.gradient (v : W1p m U 2) x⟫_ℝ ∂m = 0 := by
  have htop_eq : m.restrict ((⊤ : Opens E) : Set E) = m := by
    rw [Opens.coe_top, Measure.restrict_univ]
  let vTop : W1p m ⊤ 2 := (W1p0.extendByZeroL le_top v).val
  have hval_vTop : ∀ᵐ x ∂m, W1p.value vTop x =
      (U : Set E).indicator (W1p.value (v : W1p m U 2)) x := by
    have h1 := (coeFn_extendByZeroLpₗᵢ ℝ (μ := m) U.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : U ≤ ⊤))
      (W1p.value (v : W1p m U 2))).filter_mono (ae_mono htop_eq.ge)
    have h2 : W1p.value vTop = extendByZeroLpₗᵢ ℝ m U.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : U ≤ ⊤)) (W1p.value (v : W1p m U 2)) :=
      W1p0.value_extendByZeroL le_top v
    rw [h2]; exact h1
  have hgrad_vTop : ∀ᵐ x ∂m, W1p.gradient vTop x =
      (U : Set E).indicator (W1p.gradient (v : W1p m U 2)) x := by
    have h1 := (coeFn_extendByZeroLpₗᵢ ℝ (μ := m) U.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : U ≤ ⊤))
      (W1p.gradient (v : W1p m U 2))).filter_mono (ae_mono htop_eq.ge)
    have h2 : W1p.gradient vTop = extendByZeroLpₗᵢ ℝ m U.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : U ≤ ⊤)) (W1p.gradient (v : W1p m U 2)) :=
      W1p0.gradient_extendByZeroL le_top v
    rw [h2]; exact h1
  have hvTop_S : ∀ᵐ x ∂m, x ∉ S → W1p.value vTop x = 0 := by
    have h1 := (ae_restrict_iff' U.isOpen.measurableSet).mp hvS
    filter_upwards [hval_vTop, h1] with x hx1 hx2 hxS
    rw [hx1]
    by_cases hxU : x ∈ (U : Set E)
    · rw [indicator_of_mem hxU]; exact hx2 hxU hxS
    · rw [indicator_of_notMem hxU]
  have hgradTop_S : ∀ᵐ x ∂m, x ∉ S → W1p.gradient vTop x = 0 := by
    have h1 := (ae_restrict_iff' U.isOpen.measurableSet).mp hvgS
    filter_upwards [hgrad_vTop, h1] with x hx1 hx2 hxS
    rw [hx1]
    by_cases hxU : x ∈ (U : Set E)
    · rw [indicator_of_mem hxU]; exact hx2 hxU hxS
    · rw [indicator_of_notMem hxU]
  let φTop : W1p m ⊤ 2 := W1p.differenceQuotient le_rfl e (-t) (mapsTo_univ _ _) vTop
  let φΩ : W1p m Ω 2 := W1p.restrictL le_top φTop
  have hK : IsCompact (S ∪ ((· + t • e) '' S)) :=
    hS.union (hS.image (continuous_id.add continuous_const))
  have hKΩ : S ∪ ((· + t • e) '' S) ⊆ (Ω : Set E) := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hSΩ (self_subset_cthickening _ hx)
    · refine hSΩ (mem_cthickening_of_dist_le (y + t • e) y r S hy ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one]
      exact htr.le
  have hφ_mem : φΩ ∈ w1p0Submodule m Ω 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact (by simp) hK hKΩ ?_
    have hq : ∀ᵐ x ∂m, x + (-t) • e ∉ S → W1p.value vTop (x + (-t) • e) = 0 :=
      (measurePreserving_add_right m ((-t) • e)).quasiMeasurePreserving.ae hvTop_S
    have hdq_v : ∀ᵐ x ∂m, W1p.value φTop x =
        (-t)⁻¹ * (W1p.value vTop (x + (-t) • e) - W1p.value vTop x) :=
      (W1p.value_differenceQuotient_ae le_rfl e (-t) (mapsTo_univ _ _) vTop).filter_mono
        (ae_mono htop_eq.ge)
    filter_upwards [W1p.value_restrictL_ae le_top φTop, ae_restrict_of_ae hdq_v,
      ae_restrict_of_ae hvTop_S, ae_restrict_of_ae hq] with x hres hdq h0 h1 hxK
    rw [hres, hdq]
    have hxS : x ∉ S := fun h ↦ hxK (Or.inl h)
    have hxsS : x + (-t) • e ∉ S := fun h ↦ hxK (Or.inr ⟨x + (-t) • e, h, by module⟩)
    rw [h1 hxsS, h0 hxS, sub_self, mul_zero]
  have htest := (w.isWeakSol_def h).mp hh ⟨φΩ, hφ_mem⟩
  let F : E → E := (Ω : Set E).indicator fun x ↦ w.flux (W1p.gradient h x)
  have hF_mem : MemLp F 2 m := by
    have h1 : MemLp (fun x ↦ w.flux (W1p.gradient h x)) 2 (m.restrict (Ω : Set E)) := by
      have hmeas := w.contDiff_flux.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.gradient h))
      refine ((Lp.memLp (W1p.gradient h)).norm.const_mul w.cHi).mono' hmeas
        (Eventually.of_forall fun x ↦ ?_)
      rw [w.norm_flux]
      exact mul_le_mul_of_nonneg_right (w.hμ_bounds _ (sq_nonneg _)).2 (norm_nonneg _)
    have hext : MemLp
        (extendByZeroLpₗᵢ ℝ (μ := m) Ω.isOpen.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (h1.toLp _) : _ → _) 2 m :=
      (Lp.memLp (extendByZeroLpₗᵢ ℝ (μ := m) Ω.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (h1.toLp _))).mono_measure htop_eq.ge
    refine hext.ae_eq ?_
    have hcoe := (coeFn_extendByZeroLpₗᵢ ℝ (μ := m) Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (h1.toLp _)).filter_mono
      (ae_mono htop_eq.ge)
    have hto := (ae_restrict_iff' Ω.isOpen.measurableSet).mp h1.coeFn_toLp
    filter_upwards [hcoe, hto] with x hx1 hx2
    rw [hx1]
    by_cases hxΩ : x ∈ (Ω : Set E)
    · simp only [F, indicator_of_mem hxΩ, hx2 hxΩ]
    · simp only [F, indicator_of_notMem hxΩ]
  have hvTop_grad_mem : MemLp (W1p.gradient vTop : E → E) 2 m :=
    (Lp.memLp (W1p.gradient vTop)).mono_measure htop_eq.ge
  have hvTop_shift_mem : MemLp (fun x ↦ W1p.gradient vTop (x + (-t) • e)) 2 m :=
    hvTop_grad_mem.comp_measurePreserving (measurePreserving_add_right m ((-t) • e))
  have hint1 : Integrable (fun x ↦ ⟪F x, W1p.gradient vTop (x + (-t) • e)⟫_ℝ) m :=
    memLp_two_integrable_inner hF_mem hvTop_shift_mem
  have hint2 : Integrable (fun x ↦ ⟪F x, W1p.gradient vTop x⟫_ℝ) m :=
    memLp_two_integrable_inner hF_mem hvTop_grad_mem
  have hglobal :
      ∫ x in (Ω : Set E), ⟪w.flux (W1p.gradient h x), W1p.gradient φΩ x⟫_ℝ ∂m =
      (-t)⁻¹ * ((∫ x, ⟪F x, W1p.gradient vTop (x + (-t) • e)⟫_ℝ ∂m) -
        (∫ x, ⟪F x, W1p.gradient vTop x⟫_ℝ ∂m)) := by
    rw [← integral_sub hint1 hint2, ← integral_const_mul,
      ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae ?_
    have hres_g := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
      (W1p.gradient_restrictL_ae le_top φTop)
    have hdq_g : ∀ᵐ x ∂m, W1p.gradient φTop x =
        (-t)⁻¹ • (W1p.gradient vTop (x + (-t) • e) - W1p.gradient vTop x) :=
      (W1p.gradient_differenceQuotient_ae le_rfl e (-t) (mapsTo_univ _ _) vTop).filter_mono
        (ae_mono htop_eq.ge)
    filter_upwards [hres_g, hdq_g] with x hr hd
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ, hr hxΩ, hd, inner_smul_right, inner_sub_right]
      simp [F, indicator_of_mem hxΩ]
    · rw [indicator_of_notMem hxΩ]
      simp [F, indicator_of_notMem hxΩ]
  have hshift : ∫ x, ⟪F x, W1p.gradient vTop (x + (-t) • e)⟫_ℝ ∂m =
      ∫ y, ⟪F (y + t • e), W1p.gradient vTop y⟫_ℝ ∂m := by
    have hmp := measurePreserving_add_right m (t • e)
    rw [← hmp.integral_comp (Homeomorph.addRight (t • e)).measurableEmbedding
      (fun x ↦ ⟪F x, W1p.gradient vTop (x + (-t) • e)⟫_ℝ)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have : y + t • e + (-t) • e = y := by module
    rw [this]
  have hUeq : (-t)⁻¹ * ((∫ y, ⟪F (y + t • e), W1p.gradient vTop y⟫_ℝ ∂m) -
        (∫ y, ⟪F y, W1p.gradient vTop y⟫_ℝ ∂m)) =
      -∫ y in (U : Set E),
        ⟪t⁻¹ • (w.flux (W1p.gradient h (y + t • e)) - w.flux (W1p.gradient h y)),
          W1p.gradient (v : W1p m U 2) y⟫_ℝ ∂m := by
    have hint1' : Integrable (fun y ↦ ⟪F (y + t • e), W1p.gradient vTop y⟫_ℝ) m :=
      memLp_two_integrable_inner
        (hF_mem.comp_measurePreserving (measurePreserving_add_right m (t • e))) hvTop_grad_mem
    rw [← integral_sub hint1' hint2, ← integral_const_mul, ← integral_neg,
      ← integral_indicator U.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_vTop, hgradTop_S] with y hy hyS
    by_cases hyU : y ∈ (U : Set E)
    · by_cases hySm : y ∈ S
      · have hyΩ : y ∈ (Ω : Set E) := hU hyU
        have hytΩ : y + t • e ∈ (Ω : Set E) :=
          hSΩ (mem_cthickening_of_dist_le (y + t • e) y r S hySm (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one]
            exact htr.le))
        rw [indicator_of_mem hyU, hy, indicator_of_mem hyU]
        simp only [F, indicator_of_mem hytΩ, indicator_of_mem hyΩ, inv_neg, neg_mul,
          inner_smul_left, inner_sub_left, RCLike.conj_to_real]
      · rw [indicator_of_mem hyU]
        have h0 : W1p.gradient vTop y = 0 := hyS hySm
        have h0' : W1p.gradient (v : W1p m U 2) y = 0 := by
          rw [hy, indicator_of_mem hyU] at h0; exact h0
        simp [h0, h0']
    · rw [indicator_of_notMem hyU, hy, indicator_of_notMem hyU]
      simp
  rw [hglobal, hshift, hUeq] at htest
  linarith

end FluxDifferenceQuotient

end TauCeti.PDE

end
