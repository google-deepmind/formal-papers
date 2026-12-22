/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemilinearEllipticSplitting.KwongSobolevTools
public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Defs

import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import PaperLib.MeasureTheory.Function.BrezisLieb
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Sobolev Modulus, Nehari Minimization, and Euler--Lagrange Equations

Inner-product polarization on $W_0^{1,2}(\Omega, \mu)$, the Dirichlet Sobolev modulus
$|u| \in W_0^{1,p}(\Omega, \mu)$ for $1 \le p < \infty$, Fréchet differentiation of the
energy-subcritical $L^p$ functional, the Euler--Lagrange theorem on the Nehari manifold
$\mathcal{N}_\lambda(\mathbb{R}^N; 0)$, and variational existence of a positive autonomous
Nehari ground state on $\mathbb{R}^N$ for arbitrary $\lambda > 0$ via Lions' vanishing lemma,
local Rellich--Kondrachov compactness, and Brezis--Lieb splitting.

## Main declarations

* `PaperLib.Analysis.PDE.w1p0_inner_eq`: polarization identity for the $W_0^{1,2}(\Omega, \mu)$
  inner product.
* `PaperLib.Analysis.PDE.w1p0Abs`: Sobolev modulus $|u| \in W_0^{1,p}(\Omega, \mu)$ for
  $1 \le p < \infty$, with a.e. value/nonnegativity, $L^p$ and $W_0^{1,p}$ norm invariance,
  nonvanishing, autonomous action preservation, and Nehari manifold preservation.
* `PaperLib.Analysis.PDE.hasDerivAt_integral_abs_rpow`: directional derivative of
  $u \mapsto \int_\Omega |u|^p$ in the energy-subcritical regime.
* `PaperLib.Analysis.PDE.isAutonomousLimitSol_of_nehari_minimizer`: every Nehari minimizer at
  $\lambda > 0$ is a weak autonomous solution of $-\Delta u + \lambda u = |u|^{p-2} u$.
* `PaperLib.Analysis.PDE.exists_nehari_minimizer`: existence of a nonzero a.e.-nonnegative weak
  solution minimizing $E_{\lambda,\infty}$ over $\mathcal{N}_\lambda(\mathbb{R}^N; 0)$ for any
  $\lambda > 0$.
-/

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Inner product polarization and Sobolev modulus -/

section InnerAndAbs

private lemma norm_smul_sq_of_pos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t : ℝ} (ht : 0 < t) (u : H) : ‖t • u‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]

private lemma eq_of_inner_eq_all {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} (h : ∀ z : H, ⟪z, x⟫_ℝ = ⟪z, y⟫_ℝ) : x = y := by
  have hsq : ‖x - y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, h (x - y), sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma hasDerivAt_quad_zero (a b c : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a + 2 * b * ε + c * ε ^ 2) (2 * b) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ a + 2 * b * ε) (2 * b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b)).const_add a
  have h2 : HasDerivAt (fun ε : ℝ ↦ c * ε ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)
  exact (h1.add h2).congr_deriv (add_zero _)

private lemma tendsto_sub_sq_of_real {a b : ℕ → ℝ} {m c : ℝ}
    (ha : Tendsto a atTop (𝓝 m)) (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun k ↦ a k - 2 * b k + c) atTop (𝓝 (m - c)) := by
  have h1 := (ha.sub (hb.const_mul 2)).add (tendsto_const_nhds (x := c))
  rwa [show m - 2 * c + c = m - c by ring] at h1

private lemma w1p0_value_add {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    W1p.value ((u + v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      W1p.value (u : H¹(⊤Ω[N])) + W1p.value (v : H¹(⊤Ω[N])) := by
  rw [Submodule.coe_add, map_add]

private lemma w1p0_value_sub {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    W1p.value ((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      W1p.value (u : H¹(⊤Ω[N])) - W1p.value (v : H¹(⊤Ω[N])) := by
  rw [Submodule.coe_sub, map_sub]

private lemma w1p0_gradient_add {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    W1p.gradient ((u + v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      W1p.gradient (u : H¹(⊤Ω[N])) + W1p.gradient (v : H¹(⊤Ω[N])) := by
  rw [Submodule.coe_add, map_add]

private lemma w1p0_gradient_sub {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    W1p.gradient ((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      W1p.gradient (u : H¹(⊤Ω[N])) - W1p.gradient (v : H¹(⊤Ω[N])) := by
  rw [Submodule.coe_sub, map_sub]

private lemma w1p0_value_smul {N : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[N])) :
    W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) = c • W1p.value (u : H¹(⊤Ω[N])) := by
  rw [Submodule.coe_smul, map_smul]

private lemma w1p0_gradient_smul {N : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[N])) :
    W1p.gradient ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) = c • W1p.gradient (u : H¹(⊤Ω[N])) := by
  rw [Submodule.coe_smul, map_smul]

private lemma w1p0_value_smul_ae {N : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[N])) :
    (W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ c * W1p.value (u : H¹(⊤Ω[N])) x := by
  have h1 : (W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      =ᵐ[volume.restrict ⊤Ω[N]] fun x ↦ c * W1p.value (u : H¹(⊤Ω[N])) x := by
    rw [w1p0_value_smul]; exact (Lp.coeFn_smul c (W1p.value (u : H¹(⊤Ω[N])))).mono fun _ hx ↦ hx
  exact h1.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

private lemma w1p0_value_add_smul_ae {N : ℕ} (u φ : H₀¹(⊤Ω[N])) (ε : ℝ) :
    (W1p.value ((u + ε • φ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (u : H¹(⊤Ω[N])) x + ε * W1p.value (φ : H¹(⊤Ω[N])) x := by
  have h1 : (W1p.value ((u + ε • φ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      =ᵐ[volume.restrict ⊤Ω[N]] fun x ↦ W1p.value (u : H¹(⊤Ω[N])) x +
        W1p.value ((ε • φ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x := by
    rw [w1p0_value_add]
    exact Lp.coeFn_add (W1p.value (u : H¹(⊤Ω[N])))
      (W1p.value ((ε • φ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])))
  have h2 := h1.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  filter_upwards [h2, w1p0_value_smul_ae ε φ] with x hx1 hx2
  rw [hx1, hx2]

private lemma w1p0_integral_abs_rpow_smul {N : ℕ} {p c : ℝ} (hc : 0 < c) (u : H₀¹(⊤Ω[N])) :
    (∫ x : ℝ^[N], |W1p.value ((c • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) =
      c ^ p * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  rw [← integral_const_mul]
  exact integral_congr_ae ((w1p0_value_smul_ae c u).mono fun _ hx ↦ by
    dsimp only; rw [hx, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)])

private lemma w1p0_value_zero_lp_zero {N : ℕ} {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ^[N], |W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) = 0 := by
  have hae : (fun x : ℝ^[N] ↦ |W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume] 0 :=
    ((Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))).filter_mono
      (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))).mono fun x hx ↦ by
      change |W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p = 0
      rw [Submodule.coe_zero, map_zero, hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne']
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

private lemma w1p0_integral_abs_rpow_pos {N : ℕ} {p : ℝ} (hp : 0 < p) {u : H₀¹(⊤Ω[N])}
    (hu : u ≠ 0)
    (hint : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume) :
    0 < ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  by_contra hle; push Not at hle
  have hI0 : (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ by positivity)
  have hae0 : (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint).mp hI0
  have hval0 : W1p.value (u : H¹(⊤Ω[N])) = 0 := by
    apply Lp.ext
    have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    have hae0' : (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p)
        =ᵐ[volume.restrict ⊤Ω[N]] 0 :=
      hae0.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    filter_upwards [hae0', h0] with x hx hz
    rw [hz, Pi.zero_apply]
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hx)
  exact hu (W1p0.ext_value (by rwa [Submodule.coe_zero, map_zero]))

section GeneralSobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Polarization identity for the $W_0^{1,2}(\Omega, \mu)$ Hilbert inner product. -/
public theorem w1p0_inner_eq (u v : W1p0 mu Omega 2) :
    ⟪u, v⟫_ℝ = ⟪W1p.value (u : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ +
      ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ :=
  W1p.inner_eq_inner_value_add_inner_gradient (u : W1p mu Omega 2) (v : W1p mu Omega 2)

/-- Pointwise Sobolev modulus $|u| \in W_0^{1,p}(\Omega, \mu)$ for $1 \le p < \infty$. -/
public def w1p0Abs {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p0 mu Omega p) :
    W1p0 mu Omega p :=
  ⟨W1p.abs hp (u : W1p mu Omega p), W1p.abs_mem_w1p0Submodule hp u.property⟩

/-- Almost-everywhere value formula for `w1p0Abs` on $(\Omega, \mu)$. -/
public theorem value_w1p0Abs_ae {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p0 mu Omega p) :
    (W1p.value (w1p0Abs hp u : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ |W1p.value (u : W1p mu Omega p) x| :=
  W1p.value_abs_ae hp (u : W1p mu Omega p)

/-- `w1p0Abs hp u` is almost everywhere nonnegative on $(\Omega, \mu)$. -/
public theorem w1p0Abs_ae_nonneg {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p0 mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (w1p0Abs hp u : W1p mu Omega p) x :=
  (value_w1p0Abs_ae hp u).mono fun _ hx ↦ by rw [hx]; exact abs_nonneg _

/-- `w1p0Abs` preserves the $L^p(\Omega, \mu)$ norm of the value for $1 \le p < \infty$. -/
public theorem norm_value_w1p0Abs {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p0 mu Omega p) :
    ‖W1p.value (w1p0Abs hp u : W1p mu Omega p)‖ = ‖W1p.value (u : W1p mu Omega p)‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    ((value_w1p0Abs_ae hp u).mono fun _ hx ↦ by
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])

/-- `w1p0Abs` preserves the $L^p(\Omega, \mu; E)$ norm of the weak gradient for
$1 \le p < \infty$. -/
public theorem norm_gradient_w1p0Abs {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p0 mu Omega p) :
    ‖W1p.gradient (w1p0Abs hp u : W1p mu Omega p)‖ = ‖W1p.gradient (u : W1p mu Omega p)‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    (W1p.norm_gradient_abs_ae hp (u : W1p mu Omega p))

/-- `w1p0Abs` preserves the $W_0^{1,p}(\Omega, \mu)$ norm for $1 \le p < \infty$. -/
public theorem norm_w1p0Abs {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p0 mu Omega p) : ‖w1p0Abs hp u‖ = ‖u‖ :=
  W1p.norm_abs hp (u : W1p mu Omega p)

/-- `w1p0Abs` preserves the integral $\int_\Omega |u|^q \, d\mu$ for every $q \in \mathbb{R}$. -/
public theorem setIntegral_abs_rpow_w1p0Abs {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : ℝ) (u : W1p0 mu Omega p) :
    (∫ x in Omega, |W1p.value (w1p0Abs hp u : W1p mu Omega p) x| ^ q ∂mu) =
      ∫ x in Omega, |W1p.value (u : W1p mu Omega p) x| ^ q ∂mu :=
  integral_congr_ae ((value_w1p0Abs_ae hp u).mono fun _ hx ↦ by
    dsimp only; rw [hx, abs_abs])

/-- `w1p0Abs` preserves nonvanishing in $W_0^{1,p}(\Omega, \mu)$. -/
public theorem w1p0Abs_ne_zero {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {u : W1p0 mu Omega p} (hu : u ≠ 0) : w1p0Abs hp u ≠ 0 := by
  intro h0
  apply hu
  rw [← norm_eq_zero, ← norm_w1p0Abs hp u, h0, norm_zero]

end GeneralSobolev

/-- `w1p0Abs` preserves `autonomousAction` on any open domain $\Omega \subseteq \mathbb{R}^N$. -/
public theorem autonomousAction_w1p0Abs {N : ℕ} {Omega : Opens ℝ^[N]} (p lam : ℝ)
    (u : H₀¹(Omega)) :
    autonomousAction Omega p lam (w1p0Abs ENNReal.ofNat_ne_top u) =
      autonomousAction Omega p lam u := by
  rw [autonomousAction_def, autonomousAction_def, autonomousEnergy_def, autonomousEnergy_def,
    norm_gradient_w1p0Abs, norm_value_w1p0Abs, setIntegral_abs_rpow_w1p0Abs]

/-- `w1p0Abs` preserves membership in the Nehari manifold $\mathcal{N}_\lambda(\Omega; V)$ on
any open domain $\Omega \subseteq \mathbb{R}^N$ and for any potential $V$. -/
public theorem w1p0Abs_isMassNehariMember {N : ℕ} {Omega : Opens ℝ^[N]} {p lam : ℝ}
    {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)} (hu : IsMassNehariMember Omega p lam V u) :
    IsMassNehariMember Omega p lam V (w1p0Abs ENNReal.ofNat_ne_top u) := by
  obtain ⟨hne, hint_V, hint_p, hneh⟩ := isMassNehariMember_iff.mp hu
  have hae := value_w1p0Abs_ae ENNReal.ofNat_ne_top u
  have hV_ae : (fun x ↦ V x * (W1p.value (w1p0Abs ENNReal.ofNat_ne_top u : H¹(Omega)) x) ^ 2)
      =ᵐ[volume.restrict Omega]
      fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2 :=
    hae.mono fun _ hx ↦ by dsimp only; rw [hx, sq_abs]
  have hp_ae : (fun x ↦ |W1p.value (w1p0Abs ENNReal.ofNat_ne_top u : H¹(Omega)) x| ^ p)
      =ᵐ[volume.restrict Omega]
      fun x ↦ |W1p.value (u : H¹(Omega)) x| ^ p :=
    hae.mono fun _ hx ↦ by dsimp only; rw [hx, abs_abs]
  refine isMassNehariMember_iff.mpr
    ⟨w1p0Abs_ne_zero ENNReal.ofNat_ne_top hne, hint_V.congr hV_ae.symm, hint_p.congr hp_ae.symm, ?_⟩
  rw [norm_gradient_w1p0Abs, norm_value_w1p0Abs, integral_congr_ae hV_ae,
    setIntegral_abs_rpow_w1p0Abs]
  exact hneh

private lemma hilbert_norm_add_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (ε : ℝ) :
    ‖x + ε • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ * ε + ‖y‖ ^ 2 * ε ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma hilbert_norm_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm]

end InnerAndAbs

/-! ### Hilbert weak compactness and local Rellich--Kondrachov -/

section BrezisLiebAndCompactness

private def diagBuild {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ (m : ℕ) (ρ : ℕ → ℕ), StrictMono ρ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ P m (ρ ∘ χ)) :
    ℕ → {ψ : ℕ → ℕ // StrictMono ψ}
  | 0 => ⟨id, strictMono_id⟩
  | m + 1 =>
    let prev := diagBuild hstep m
    let h := hstep m prev.val prev.property
    ⟨prev.val ∘ h.choose, prev.property.comp h.choose_spec.1⟩

/-- Generic Cantor diagonal subsequence extractor for countable families of properties preserved
under subsequences. -/
private lemma exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ (m : ℕ) (ρ : ℕ → ℕ), StrictMono ρ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ P m (ρ ∘ χ))
    (hsub : ∀ {m : ℕ} {ρ₁ ρ₂ : ℕ → ℕ}, P m ρ₁ →
      (∃ N₀ : ℕ, ∀ k, ∃ j, ρ₂ (N₀ + k) = ρ₁ j ∧ k ≤ j) → P m ρ₂) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P m φ := by
  let φ : ℕ → ℕ := fun k ↦ (diagBuild hstep k).val k
  have hbuild_step : ∀ m k,
      ∃ j, (diagBuild hstep (m + 1)).val k = (diagBuild hstep m).val j ∧ k ≤ j := fun m k ↦
    ⟨(hstep m (diagBuild hstep m).val (diagBuild hstep m).property).choose k, rfl,
      (hstep m (diagBuild hstep m).val (diagBuild hstep m).property).choose_spec.1.id_le k⟩
  have hbuild_le : ∀ {m n} (_hmn : m ≤ n) (k : ℕ),
      ∃ j, (diagBuild hstep n).val k = (diagBuild hstep m).val j ∧ k ≤ j := by
    intro m n hmn
    induction hmn with
    | refl => intro k; exact ⟨k, rfl, le_rfl⟩
    | @step n _ ih =>
      intro k
      obtain ⟨j₁, hj₁, hkj₁⟩ := hbuild_step n k
      obtain ⟨j₂, hj₂, hj₁₂⟩ := ih j₁
      exact ⟨j₂, hj₁.trans hj₂, hkj₁.trans hj₁₂⟩
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨j, hj, hkj⟩ := hbuild_step k (k + 1)
    change (diagBuild hstep k).val k < (diagBuild hstep (k + 1)).val (k + 1)
    rw [hj]
    exact (diagBuild hstep k).property (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hkj)
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  have hPm : P m (diagBuild hstep (m + 1)).val :=
    (hstep m (diagBuild hstep m).val (diagBuild hstep m).property).choose_spec.2
  refine hsub hPm ⟨m + 1, fun k ↦ ?_⟩
  obtain ⟨j, hj, hkj⟩ := hbuild_le (Nat.le_add_right (m + 1) k) (m + 1 + k)
  exact ⟨j, hj, (Nat.le_add_left k (m + 1)).trans hkj⟩

private lemma orthogonal_decomp_of_complete {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : Submodule ℝ H) [CompleteSpace S] (y : H) :
    ∃ pS : H, pS ∈ S ∧ ∀ z ∈ S, ⟪y - pS, z⟫_ℝ = 0 :=
  ⟨S.starProjection y, Submodule.starProjection_apply_mem S y, fun z hz ↦
    Submodule.starProjection_inner_eq_zero y z hz⟩

/-- Sequential weak compactness in any real Hilbert space. -/
private theorem hilbert_exists_subseq_weak_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H} {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : H), StrictMono φ ∧
      ∀ y : H, Tendsto (fun k ↦ ⟪y, v (φ k)⟫_ℝ) atTop (𝓝 ⟪y, u₀⟫_ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hv 0)
  have hdiag := exists_diagonal_subseq (P := fun m ρ ↦ ∃ l : ℝ,
      Tendsto (fun k ↦ ⟪v m, v (ρ k)⟫_ℝ) atTop (𝓝 l))
    (fun m ρ _ ↦ by
      have hmem : ∀ k, ⟪v m, v (ρ k)⟫_ℝ ∈ Icc (-(M * M)) (M * M) := fun k ↦ by
        rw [mem_Icc, ← abs_le]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hv m) (hv (ρ k)) (norm_nonneg _) hM0)
      obtain ⟨l, -, χ, hχ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
      exact ⟨χ, hχ, l, hlim⟩)
    (fun {m ρ₁ ρ₂} ⟨l, hl⟩ ⟨N₀, htail⟩ ↦ by
      refine ⟨l, (tendsto_add_atTop_iff_nat N₀).mp ?_⟩
      rw [Metric.tendsto_atTop] at hl ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hl ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      obtain ⟨j, hj, hkj⟩ := htail k
      rw [add_comm k N₀, hj]; exact hK j (hk.trans hkj))
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hdiag
  have hcauchy_range : ∀ m : ℕ, CauchySeq (fun k ↦ ⟪v m, v (φ k)⟫_ℝ) := fun m ↦
    (hφ_lim m).choose_spec.cauchySeq
  let S : Submodule ℝ H := (Submodule.span ℝ (Set.range v)).topologicalClosure
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  have hcauchy_span : ∀ y ∈ Submodule.span ℝ (Set.range v),
      CauchySeq (fun k ↦ ⟪y, v (φ k)⟫_ℝ) := fun y hy ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨m, rfl⟩; exact hcauchy_range m
    · simpa only [inner_zero_left] using tendsto_const_nhds.cauchySeq
    · intro x z _ _ hx hz
      obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete hx
      obtain ⟨lz, hlz⟩ := cauchySeq_tendsto_of_complete hz
      simpa only [inner_add_left] using (hlx.add hlz).cauchySeq
    · intro c x _ hx
      obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete hx
      simpa only [inner_smul_left, RCLike.conj_to_real] using (hlx.const_mul c).cauchySeq
  have hcauchy_S : ∀ y ∈ S, CauchySeq (fun k ↦ ⟪y, v (φ k)⟫_ℝ) := fun y hy ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / (3 * (M + 1))) (by positivity)
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hcauchy_span z hz) (ε / 3) (by positivity)
    have hbd_sub : ∀ k, |⟪y - z, v (φ k)⟫_ℝ| < ε / 3 := fun k ↦ by
      calc |⟪y - z, v (φ k)⟫_ℝ| ≤ ‖y - z‖ * ‖v (φ k)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y - z‖ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith [hv (φ k)]) (norm_nonneg _)
        _ < (ε / (3 * (M + 1))) * (M + 1) := by
            rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_right hyz (by positivity)
        _ = ε / 3 := by field_simp [show M + 1 ≠ 0 by positivity]
    refine ⟨K, fun i hi j hj ↦ ?_⟩
    have h3 : |⟪z, v (φ i)⟫_ℝ - ⟪z, v (φ j)⟫_ℝ| < ε / 3 := by
      simpa only [Real.dist_eq] using hK i hi j hj
    rw [Real.dist_eq, show ⟪y, v (φ i)⟫_ℝ - ⟪y, v (φ j)⟫_ℝ =
        ⟪y - z, v (φ i)⟫_ℝ + (⟪z, v (φ i)⟫_ℝ - ⟪z, v (φ j)⟫_ℝ) - ⟪y - z, v (φ j)⟫_ℝ by
      rw [inner_sub_left, inner_sub_left]; ring]
    calc |⟪y - z, v (φ i)⟫_ℝ + (⟪z, v (φ i)⟫_ℝ - ⟪z, v (φ j)⟫_ℝ) - ⟪y - z, v (φ j)⟫_ℝ|
        ≤ |⟪y - z, v (φ i)⟫_ℝ + (⟪z, v (φ i)⟫_ℝ - ⟪z, v (φ j)⟫_ℝ)| + |⟪y - z, v (φ j)⟫_ℝ| :=
          abs_sub _ _
      _ ≤ (|⟪y - z, v (φ i)⟫_ℝ| + |⟪z, v (φ i)⟫_ℝ - ⟪z, v (φ j)⟫_ℝ|) + |⟪y - z, v (φ j)⟫_ℝ| := by
          gcongr; exact abs_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hbd_sub i, hbd_sub j]
      _ = ε := by ring
  have hconv_all : ∀ y : H, ∃ l : ℝ, Tendsto (fun k ↦ ⟪y, v (φ k)⟫_ℝ) atTop (𝓝 l) := fun y ↦ by
    obtain ⟨pS, hpS_mem, hperp⟩ :=
      @orthogonal_decomp_of_complete H _ _ S hS_closed.completeSpace_coe y
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy_S pS hpS_mem)
    refine ⟨l, hl.congr fun k ↦ ?_⟩
    have hzk := hperp (v (φ k))
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ k, rfl⟩))
    rw [inner_sub_left] at hzk
    linarith
  choose L hL using hconv_all
  let fL : H →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun x y ↦ tendsto_nhds_unique (hL (x + y))
        (by simpa only [inner_add_left] using (hL x).add (hL y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hL (c • x))
        (by simpa only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_eq_mul] using
          (hL x).const_mul c) }
  let gL : H →L[ℝ] ℝ := fL.mkContinuous M fun y ↦ by
    have hbd : ∀ k, |⟪y, v (φ k)⟫_ℝ| ≤ M * ‖y‖ := fun k ↦
      (abs_real_inner_le_norm y (v (φ k))).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hv (φ k)) (norm_nonneg y))
    exact le_of_tendsto (hL y).abs (Eventually.of_forall hbd)
  let u₀ : H := (InnerProductSpace.toDual ℝ H).symm gL
  refine ⟨φ, u₀, hφ_mono, fun y ↦ ?_⟩
  have heq : ⟪y, u₀⟫_ℝ = L y := by
    rw [real_inner_comm]
    have h1 := congrArg (fun T : H →L[ℝ] ℝ ↦ T y)
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply gL)
    simpa only [u₀, InnerProductSpace.toDual_apply_apply, gL, fL, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk] using h1
  rw [heq]; exact hL y

private def fastSubseq {P : ℕ → ℕ → Prop} (hfast : ∀ j n₀, ∃ n, n₀ < n ∧ P j n) : ℕ → ℕ
  | 0 => (hfast 0 0).choose
  | j + 1 => (hfast (j + 1) (fastSubseq hfast j)).choose

/-- Compact Rellich step on a single ball $B(0, m + 1)$. -/
private theorem exists_subseq_strong_single_ball {N : ℕ}
    {v : ℕ → H₀¹(⊤Ω[N])} {u₀ : H₀¹(⊤Ω[N])} {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M)
    (hweak : ∀ y : H₀¹(⊤Ω[N]), Tendsto (fun n ↦ ⟪y, v n⟫_ℝ) atTop (𝓝 ⟪y, u₀⟫_ℝ))
    (m : ℕ) (ρ : ℕ → ℕ) (hρ : StrictMono ρ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      Tendsto (fun k ↦
        ∫ x in ball (0 : ℝ^[N]) (m + 1 : ℝ),
          (W1p.value (v (ρ (χ k)) : H¹(⊤Ω[N])) x - W1p.value (u₀ : H¹(⊤Ω[N])) x) ^ 2)
        atTop (𝓝 0) := by
  let Bm : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) (m + 1 : ℝ), isOpen_ball⟩
  have hVc : IsCompact (closure (Bm : Set ℝ^[N])) :=
    (isCompact_closedBall (0 : ℝ^[N]) (m + 1 : ℝ)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  let Km : H¹(⊤Ω[N]) →L[ℝ] Lp ℝ 2 (volume.restrict (Bm : Set ℝ^[N])) :=
    (W1p.value (mu := volume) (Omega := Bm) (p := 2)).comp
      (W1p.restrictL (le_top : Bm ≤ ⊤Ω[N]))
  have hKm_comp : IsCompactOperator Km :=
    W1p.isCompactOperator_value_restrictL (mu := volume) (Omega := ⊤Ω[N]) (V := Bm) (p := 2)
      hVc (subset_univ _)
  have hC_comp : IsCompact (closure (Km '' closedBall 0 M)) :=
    hKm_comp.isCompact_closure_image_closedBall M
  have hmem : ∀ k, Km (v (ρ k) : H¹(⊤Ω[N])) ∈ closure (Km '' closedBall 0 M) := fun k ↦
    subset_closure ⟨(v (ρ k) : H¹(⊤Ω[N])), by
      rw [mem_closedBall_zero_iff]; exact hv (ρ k), rfl⟩
  have hsubEx := hC_comp.tendsto_subseq hmem
  let g := hsubEx.choose
  have hg_ex := hsubEx.choose_spec.2
  let χ : ℕ → ℕ := hg_ex.choose
  have hχ : StrictMono χ := hg_ex.choose_spec.1
  have hg_lim := hg_ex.choose_spec.2
  have hg_eq : g = Km (u₀ : H¹(⊤Ω[N])) := by
    have hinner : ∀ h : Lp ℝ 2 (volume.restrict (Bm : Set ℝ^[N])),
        ⟪h, g⟫_ℝ = ⟪h, Km (u₀ : H¹(⊤Ω[N]))⟫_ℝ := fun h ↦ by
      let subL : H₀¹(⊤Ω[N]) →L[ℝ] H¹(⊤Ω[N]) := (w1p0Submodule volume ⊤Ω[N] 2).subtypeL
      let Lh : H₀¹(⊤Ω[N]) →L[ℝ] ℝ := (innerSL ℝ h).comp (Km.comp subL)
      let yh : H₀¹(⊤Ω[N]) := (InnerProductSpace.toDual ℝ H₀¹(⊤Ω[N])).symm Lh
      have hyh : ∀ w : H₀¹(⊤Ω[N]), ⟪yh, w⟫_ℝ = ⟪h, Km (w : H¹(⊤Ω[N]))⟫_ℝ := fun w ↦ by
        have h1 := congrArg (fun T : H₀¹(⊤Ω[N]) →L[ℝ] ℝ ↦ T w)
          ((InnerProductSpace.toDual ℝ H₀¹(⊤Ω[N])).apply_symm_apply Lh)
        simpa only [yh, InnerProductSpace.toDual_apply_apply, Lh, subL,
          ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply] using h1
      have h1 : Tendsto (fun k ↦ ⟪h, Km (v (ρ (χ k)) : H¹(⊤Ω[N]))⟫_ℝ) atTop (𝓝 ⟪h, g⟫_ℝ) :=
        ((innerSL ℝ h).continuous.tendsto g).comp hg_lim
      have h2 : Tendsto (fun k ↦ ⟪h, Km (v (ρ (χ k)) : H¹(⊤Ω[N]))⟫_ℝ) atTop
          (𝓝 ⟪h, Km (u₀ : H¹(⊤Ω[N]))⟫_ℝ) := by
        simp_rw [← hyh]
        exact (hweak yh).comp (hρ.comp hχ).tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    exact eq_of_inner_eq_all hinner
  have hg_lim' : Tendsto (fun k ↦ Km (v (ρ (χ k)) : H¹(⊤Ω[N]))) atTop
      (𝓝 (Km (u₀ : H¹(⊤Ω[N])))) := hg_eq ▸ hg_lim
  refine ⟨χ, hχ, ?_⟩
  have hnorm0 : Tendsto (fun k ↦ ‖Km (v (ρ (χ k)) : H¹(⊤Ω[N])) - Km (u₀ : H¹(⊤Ω[N]))‖ ^ 2)
      atTop (𝓝 0) := by
    have hsub := (hg_lim'.sub_const (Km (u₀ : H¹(⊤Ω[N])))).norm.pow 2
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using hsub
  refine hnorm0.congr fun k ↦ ?_
  let dH : H¹(⊤Ω[N]) := (v (ρ (χ k)) : H¹(⊤Ω[N])) - (u₀ : H¹(⊤Ω[N]))
  have hsub_eq : Km (v (ρ (χ k)) : H¹(⊤Ω[N])) - Km (u₀ : H¹(⊤Ω[N])) =
      W1p.value (W1p.restrictL (le_top : Bm ≤ ⊤Ω[N]) dH) := by
    simp only [Km, dH, ContinuousLinearMap.comp_apply, ← map_sub]
  rw [hsub_eq, ← W1p.integral_value_sq_eq_norm_value_sq]
  refine integral_congr_ae ?_
  have h1 := W1p.value_restrictL_ae (le_top : Bm ≤ ⊤Ω[N]) dH
  have h2 : (W1p.value dH : ℝ^[N] → ℝ) =ᵐ[volume.restrict (Bm : Set ℝ^[N])]
      fun x ↦ W1p.value (v (ρ (χ k)) : H¹(⊤Ω[N])) x - W1p.value (u₀ : H¹(⊤Ω[N])) x := by
    dsimp only [dH]; rw [map_sub]
    exact ae_restrict_of_ae_restrict_of_subset (subset_univ _)
      (Lp.coeFn_sub (W1p.value (v (ρ (χ k)) : H¹(⊤Ω[N]))) (W1p.value (u₀ : H¹(⊤Ω[N]))))
  exact (h1.trans h2).mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]

/-- Pure measure-theoretic Borel--Cantelli extraction of a.e. convergence from fast $L^2$ decay
on growing balls. -/
private lemma ae_tendsto_of_fast_ball_l2 {N : ℕ} {f : ℕ → ℝ^[N] → ℝ} {g : ℝ^[N] → ℝ}
    (hint : ∀ j m, IntegrableOn (fun x ↦ (f j x - g x) ^ 2)
      (ball (0 : ℝ^[N]) (m + 1 : ℝ)) volume)
    (hfast : ∀ j : ℕ, (∫ x in ball (0 : ℝ^[N]) (j + 1 : ℝ), (f j x - g x) ^ 2) <
      (1 / 2 : ℝ) ^ j) :
    ∀ᵐ x : ℝ^[N] ∂volume, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) := by
  have hball : ∀ m : ℕ, ∀ᵐ x ∂volume.restrict (ball (0 : ℝ^[N]) (m + 1 : ℝ)),
      Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) := fun m ↦ by
    let d : ℕ → ℝ^[N] → ℝ := fun j x ↦ (f (j + m) x - g x) ^ 2
    have hd_meas : ∀ j, AEMeasurable (fun x ↦ ENNReal.ofReal (d j x))
        (volume.restrict (ball (0 : ℝ^[N]) (m + 1 : ℝ))) := fun j ↦
      (hint (j + m) m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hsum_lt : (∫⁻ x in ball (0 : ℝ^[N]) (m + 1 : ℝ), ∑' j, ENNReal.ofReal (d j x)) < ∞ := by
      rw [lintegral_tsum hd_meas]
      have hle : ∀ j, (∫⁻ x in ball (0 : ℝ^[N]) (m + 1 : ℝ), ENNReal.ofReal (d j x)) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + m)) := fun j ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint (j + m) m)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsub : ball (0 : ℝ^[N]) ((m : ℝ) + 1) ⊆ ball (0 : ℝ^[N]) ((j : ℝ) + (m : ℝ) + 1) :=
          ball_subset_ball (by linarith)
        exact (setIntegral_mono_set (by simpa only [Nat.cast_add] using hint (j + m) (j + m))
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub)).trans
          (by simpa only [Nat.cast_add] using (hfast (j + m)).le)
      have hts : (∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + m))) < ∞ := by
        have hsumR : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + m)) := by
          have : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + m)) =
              fun j ↦ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ j := by ext j; rw [add_comm, pow_add]
          rw [this]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (by norm_num) _) hsumR]
        exact ENNReal.ofReal_lt_top
      exact (tsum_le_tsum hle).trans_lt hts
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hd_meas) hsum_lt.ne] with x hx
    have h0R : Tendsto (fun j ↦ d j x) atTop (𝓝 0) :=
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)).congr fun j ↦ by
        dsimp only [Function.comp_apply]; rw [ENNReal.toReal_ofReal (sq_nonneg _)]
    have habs : Tendsto (fun j ↦ |f (j + m) x - g x|) atTop (𝓝 0) := by
      simpa [d, Function.comp_def, Real.sqrt_sq_eq_abs] using
        (Real.continuous_sqrt.tendsto 0).comp h0R
    exact (tendsto_add_atTop_iff_nat m).mp
      (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs))
  have hall : ∀ᵐ x : ℝ^[N] ∂volume, ∀ m : ℕ, x ∈ ball (0 : ℝ^[N]) (m + 1 : ℝ) →
      Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) :=
    ae_all_iff.mpr fun m ↦ (ae_restrict_iff' isOpen_ball.measurableSet).mp (hball m)
  filter_upwards [hall] with x hx
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  exact hx m (by rw [mem_ball_zero_iff]; linarith)

/-- From a bounded weakly convergent sequence in $H^1(\mathbb{R}^N)$, extract a subsequence
converging strongly in $L^2(B(0, m+1))$ for every $m$ and pointwise a.e. on $\mathbb{R}^N$. -/
private theorem exists_subseq_strong_ball_and_ae {N : ℕ}
    {v : ℕ → H₀¹(⊤Ω[N])} {u₀ : H₀¹(⊤Ω[N])} {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M)
    (hweak : ∀ y : H₀¹(⊤Ω[N]), Tendsto (fun n ↦ ⟪y, v n⟫_ℝ) atTop (𝓝 ⟪y, u₀⟫_ℝ)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ m : ℕ, Tendsto (fun k ↦
        ∫ x in ball (0 : ℝ^[N]) (m + 1 : ℝ),
          (W1p.value (v (ψ k) : H¹(⊤Ω[N])) x - W1p.value (u₀ : H¹(⊤Ω[N])) x) ^ 2)
        atTop (𝓝 0)) ∧
      (∀ᵐ x : ℝ^[N] ∂volume, Tendsto (fun k ↦ W1p.value (v (ψ k) : H¹(⊤Ω[N])) x)
        atTop (𝓝 (W1p.value (u₀ : H¹(⊤Ω[N])) x))) := by
  have hdiagEx := exists_diagonal_subseq
    (P := fun m ρ ↦ Tendsto (fun k ↦
      ∫ x in ball (0 : ℝ^[N]) (m + 1 : ℝ),
        (W1p.value (v (ρ k) : H¹(⊤Ω[N])) x - W1p.value (u₀ : H¹(⊤Ω[N])) x) ^ 2) atTop (𝓝 0))
    (fun m ρ hρ ↦ exists_subseq_strong_single_ball hv hweak m ρ hρ)
    (fun {m ρ₁ ρ₂} hlim ⟨N₀, htail⟩ ↦ by
      refine (tendsto_add_atTop_iff_nat N₀).mp ?_
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε; have hK := hlim ε hε
      refine ⟨hK.choose, fun k hk ↦ ?_⟩
      have hj := htail k; rw [add_comm k N₀, hj.choose_spec.1]
      exact hK.choose_spec hj.choose (hk.trans hj.choose_spec.2))
  let ψ₁ : ℕ → ℕ := hdiagEx.choose
  have hψ₁_mono : StrictMono ψ₁ := hdiagEx.choose_spec.1
  have hψ₁_lim := hdiagEx.choose_spec.2
  have hfast : ∀ (j n₀ : ℕ), ∃ n, n₀ < n ∧
      (∫ x in ball (0 : ℝ^[N]) (j + 1 : ℝ),
        (W1p.value (v (ψ₁ n) : H¹(⊤Ω[N])) x - W1p.value (u₀ : H¹(⊤Ω[N])) x) ^ 2) <
        (1 / 2 : ℝ) ^ j := fun j n₀ ↦ by
    have hKEx := Metric.tendsto_atTop.mp (hψ₁_lim j) ((1 / 2 : ℝ) ^ j)
      (pow_pos (by norm_num) j)
    refine ⟨max hKEx.choose (n₀ + 1), lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right _ _), ?_⟩
    have hlt := hKEx.choose_spec (max hKEx.choose (n₀ + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
    exact hlt
  let η : ℕ → ℕ := fastSubseq hfast
  have hη_mono : StrictMono η :=
    strictMono_nat_of_lt_succ fun j ↦ (hfast (j + 1) (η j)).choose_spec.1
  have hη_lt : ∀ j : ℕ,
      (∫ x in ball (0 : ℝ^[N]) (j + 1 : ℝ),
        (W1p.value (v (ψ₁ (η j)) : H¹(⊤Ω[N])) x - W1p.value (u₀ : H¹(⊤Ω[N])) x) ^ 2) <
        (1 / 2 : ℝ) ^ j := fun j ↦ by
    cases j with
    | zero => exact (hfast 0 0).choose_spec.2
    | succ j => exact (hfast (j + 1) (η j)).choose_spec.2
  let ψ : ℕ → ℕ := ψ₁ ∘ η
  refine ⟨ψ, hψ₁_mono.comp hη_mono, fun m ↦ (hψ₁_lim m).comp hη_mono.tendsto_atTop, ?_⟩
  exact ae_tendsto_of_fast_ball_l2
    (f := fun k ↦ (W1p.value (v (ψ k) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ))
    (g := (W1p.value (u₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ))
    (fun j m ↦ ((Lp.memLp (W1p.value (v (ψ j) : H¹(⊤Ω[N])))).sub
      (Lp.memLp (W1p.value (u₀ : H¹(⊤Ω[N]))))).integrable_sq.mono_measure
        (Measure.restrict_mono (subset_univ _) le_rfl))
    hη_lt

end BrezisLiebAndCompactness

/-! ### Nehari minimization and Euler--Lagrange equation for arbitrary $\lambda > 0$ -/

section NehariMinimization

private lemma rpow_concavity_le_one {p t : ℝ} (hp2 : 2 < p) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hle : t ^ (2 / p) + (1 - t) ^ (2 / p) ≤ 1) : t = 1 := by
  by_contra hne
  have htlt : t < 1 := lt_of_le_of_ne ht1 hne
  have h1tpos : 0 < 1 - t := sub_pos.mpr htlt
  have h1tlt : 1 - t < 1 := by linarith
  have hexp : 2 / p < 1 := (div_lt_one (by linarith)).mpr hp2
  have h1 : t < t ^ (2 / p) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt ht0 htlt hexp
  have h2 : 1 - t < (1 - t) ^ (2 / p) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt h1tpos h1tlt hexp
  linarith

private lemma rpow_sub_one_mul {x q : ℝ} (hx : 0 < x) : x ^ (q - 1) * x = x ^ q := by
  calc x ^ (q - 1) * x = x ^ (q - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (q - 1 + 1) := (Real.rpow_add hx _ _).symm
    _ = x ^ q := by ring_nf

private lemma rpow_sub_two_mul {x q : ℝ} (hx : 0 < x) : x ^ (q - 2) * x = x ^ (q - 1) := by
  have h := rpow_sub_one_mul (q := q - 1) hx; rwa [show q - 1 - 1 = q - 2 by ring] at h

private lemma rpow_neg_inv_cancel {x p : ℝ} (hx : 0 < x) (hp : p ≠ 0) :
    (x ^ (-(1 / p))) ^ p * x = 1 := by
  rw [← Real.rpow_mul hx.le, neg_mul, one_div_mul_cancel hp, Real.rpow_neg_one,
    inv_mul_cancel₀ hx.ne']

private lemma rpow_neg_inv_sq {x p : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / p))) ^ 2 = (x ^ (2 / p))⁻¹ := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]; congr 1; ring

private lemma scale_nehari_alg {p a I : ℝ} (hp2 : 2 < p) (ha : 0 < a) (hI : 0 < I) :
    let t : ℝ := (a / I) ^ (1 / (p - 2))
    t ^ p * I = t ^ 2 * a ∧ t ^ 2 * a = (a / I ^ (2 / p)) ^ (p / (p - 2)) := by
  intro t
  have hpne : p ≠ 0 := by linarith
  have hp2ne : p - 2 ≠ 0 := (sub_pos.mpr hp2).ne'
  have htpos : 0 < t := Real.rpow_pos_of_pos (div_pos ha hI) _
  have htp2 : t ^ (p - 2) = a / I := by
    dsimp only [t]; rw [← Real.rpow_mul (div_nonneg ha.le hI.le), one_div_mul_cancel hp2ne,
      Real.rpow_one]
  have htp : t ^ p = t ^ 2 * (a / I) := by
    calc t ^ p = t ^ (2 + (p - 2)) := by ring_nf
      _ = t ^ (2 : ℝ) * t ^ (p - 2) := Real.rpow_add htpos 2 (p - 2)
      _ = t ^ 2 * (a / I) := by rw [Real.rpow_two, htp2]
  refine ⟨by rw [htp]; field_simp [hI.ne'], ?_⟩
  have ht2 : t ^ 2 = (a / I) ^ (2 / (p - 2)) := by
    dsimp only [t]; rw [← Real.rpow_two, ← Real.rpow_mul (div_nonneg ha.le hI.le)]; congr 1; ring
  rw [ht2, Real.div_rpow ha.le hI.le, Real.div_rpow ha.le (Real.rpow_nonneg hI.le _),
    ← Real.rpow_mul hI.le, show (2 / p) * (p / (p - 2)) = 2 / (p - 2) by field_simp [hpne]]
  have hnum : a ^ (2 / (p - 2)) * a = a ^ (p / (p - 2)) := by
    calc a ^ (2 / (p - 2)) * a = a ^ (2 / (p - 2)) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ (2 / (p - 2) + 1) := (Real.rpow_add ha _ _).symm
      _ = a ^ (p / (p - 2)) := by congr 1; field_simp [hp2ne]; ring
  rw [div_mul_eq_mul_div, hnum]

private lemma nehari_opt_alg {p m : ℝ} (hp2 : 2 < p) (hm : 0 < m) :
    let c : ℝ := m ^ (1 / (p - 2))
    c ^ 2 * m = m ^ (p / (p - 2)) ∧ c ^ p = m ^ (p / (p - 2)) := by
  intro c
  have hp2ne : p - 2 ≠ 0 := (sub_pos.mpr hp2).ne'
  refine ⟨?_, by dsimp only [c]; rw [← Real.rpow_mul hm.le]; congr 1; ring⟩
  calc (m ^ (1 / (p - 2))) ^ 2 * m = m ^ (1 / (p - 2) * 2) * m ^ (1 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hm.le, Real.rpow_one]
    _ = m ^ (1 / (p - 2) * 2 + 1) := (Real.rpow_add hm _ _).symm
    _ = m ^ (p / (p - 2)) := by congr 1; field_simp [hp2ne]; ring

private lemma nehari_lb_alg {p m a : ℝ} (hp2 : 2 < p) (hm : 0 < m) (ha : 0 < a)
    (hle : m * a ^ (2 / p) ≤ a) : m ^ (p / (p - 2)) ≤ a := by
  have hpne : p ≠ 0 := by linarith
  have hp2ne : p - 2 ≠ 0 := (sub_pos.mpr hp2).ne'
  have hdiv : m ≤ a ^ ((p - 2) / p) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos ha (2 / p))
    calc m * a ^ (2 / p) ≤ a := hle
      _ = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ = a ^ ((p - 2) / p + 2 / p) := by congr 1; field_simp [hpne]; ring
      _ = a ^ ((p - 2) / p) * a ^ (2 / p) := Real.rpow_add ha _ _
  have hpow := Real.rpow_le_rpow hm.le hdiv (div_nonneg (by linarith : 0 ≤ p) (sub_pos.mpr hp2).le)
  rwa [← Real.rpow_mul ha.le,
    show ((p - 2) / p) * (p / (p - 2)) = 1 by field_simp [hpne, hp2ne], Real.rpow_one] at hpow

private lemma young_pow_pred_mul {p a b : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ a ^ p + b ^ p := by
  rcases le_total a b with h | h
  · calc a ^ (p - 1) * b ≤ b ^ (p - 1) * b :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha h (by linarith)) hb
      _ = b ^ p := by
          rcases eq_or_lt_of_le hb with rfl | hbpos
          · simp [Real.zero_rpow (by linarith : p ≠ 0)]
          · exact rpow_sub_one_mul hbpos
      _ ≤ a ^ p + b ^ p := le_add_of_nonneg_left (Real.rpow_nonneg ha p)
  · calc a ^ (p - 1) * b ≤ a ^ (p - 1) * a :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha (p - 1))
      _ = a ^ p := by
          rcases eq_or_lt_of_le ha with rfl | hapos
          · simp [Real.zero_rpow (by linarith : p ≠ 0)]
          · exact rpow_sub_one_mul hapos
      _ ≤ a ^ p + b ^ p := le_add_of_nonneg_right (Real.rpow_nonneg hb p)

private lemma deriv_abs_rpow_bound {p a b ε : ℝ} (hp : 2 < p) (hε : |ε| ≤ 1) :
    |p * |a + ε * b| ^ (p - 2) * (a + ε * b) * b| ≤ p * 2 ^ (p - 1) * (|a| ^ p + 2 * |b| ^ p) := by
  have hprod : |p * |a + ε * b| ^ (p - 2) * (a + ε * b) * b| =
      p * |a + ε * b| ^ (p - 1) * |b| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases h0 : a + ε * b = 0
    · simp [h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · rw [mul_assoc p, rpow_sub_two_mul (q := p) (abs_pos.mpr h0)]
  rw [hprod]
  have hsum_le : |a + ε * b| ≤ 2 * max |a| |b| := by
    have h1 : |a + ε * b| ≤ |a| + |b| := by
      calc |a + ε * b| ≤ |a| + |ε * b| := abs_add_le _ _
        _ = |a| + |ε| * |b| := by rw [abs_mul]
        _ ≤ |a| + 1 * |b| := by gcongr
        _ = |a| + |b| := by ring
    linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have hpow_le : |a + ε * b| ^ (p - 1) ≤ 2 ^ (p - 1) * (|a| ^ (p - 1) + |b| ^ (p - 1)) := by
    calc |a + ε * b| ^ (p - 1)
        ≤ (2 * max |a| |b|) ^ (p - 1) := Real.rpow_le_rpow (abs_nonneg _) hsum_le (by linarith)
      _ = 2 ^ (p - 1) * (max |a| |b|) ^ (p - 1) := Real.mul_rpow zero_le_two (by positivity)
      _ ≤ 2 ^ (p - 1) * (|a| ^ (p - 1) + |b| ^ (p - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total |a| |b| with h | h
          · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
          · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have hy := young_pow_pred_mul hp (abs_nonneg a) (abs_nonneg b)
  have hbp : |b| ^ (p - 1) * |b| = |b| ^ p := by
    by_cases h0 : b = 0
    · simp [h0, Real.zero_rpow (by linarith : p ≠ 0)]
    · exact rpow_sub_one_mul (abs_pos.mpr h0)
  calc p * |a + ε * b| ^ (p - 1) * |b|
      ≤ p * (2 ^ (p - 1) * (|a| ^ (p - 1) + |b| ^ (p - 1))) * |b| := by gcongr
    _ = p * 2 ^ (p - 1) * (|a| ^ (p - 1) * |b| + |b| ^ (p - 1) * |b|) := by ring
    _ ≤ p * 2 ^ (p - 1) * ((|a| ^ p + |b| ^ p) + |b| ^ p) := by rw [hbp]; gcongr
    _ = p * 2 ^ (p - 1) * (|a| ^ p + 2 * |b| ^ p) := by ring

private lemma hasDerivAt_integral_abs_add_smul_rpow {N : ℕ} {p : ℝ} (hp2 : 2 < p)
    {fu fφ : ℝ^[N] → ℝ} (hfu_meas : AEStronglyMeasurable fu volume)
    (hfφ_meas : AEStronglyMeasurable fφ volume)
    (hfu_int : Integrable (fun x ↦ |fu x| ^ p) volume)
    (hfφ_int : Integrable (fun x ↦ |fφ x| ^ p) volume) :
    Integrable (fun x ↦ |fu x| ^ (p - 2) * fu x * fφ x) volume ∧
      HasDerivAt (fun ε : ℝ ↦ ∫ x : ℝ^[N], |fu x + ε * fφ x| ^ p)
        (p * ∫ x : ℝ^[N], |fu x| ^ (p - 2) * fu x * fφ x) 0 := by
  let F : ℝ → ℝ^[N] → ℝ := fun ε x ↦ |fu x + ε * fφ x| ^ p
  let F' : ℝ → ℝ^[N] → ℝ := fun ε x ↦
    p * |fu x + ε * fφ x| ^ (p - 2) * (fu x + ε * fφ x) * fφ x
  let bound : ℝ^[N] → ℝ := fun x ↦ p * 2 ^ (p - 1) * (|fu x| ^ p + 2 * |fφ x| ^ p)
  have hbound_int : Integrable bound volume :=
    (hfu_int.add (hfφ_int.const_mul 2)).const_mul (p * 2 ^ (p - 1))
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) volume :=
    Eventually.of_forall fun ε ↦
      (((hfu_meas.add (hfφ_meas.const_mul ε)).norm.aemeasurable.pow_const p)).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by simpa [F] using hfu_int
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    have h1 : AEStronglyMeasurable (fun x ↦ p * |fu x| ^ (p - 2) * fu x * fφ x) volume :=
      ((((hfu_meas.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable.const_mul p).mul
        hfu_meas).mul hfφ_meas)
    simpa [F'] using h1
  have h_bound : ∀ᵐ x ∂volume, ∀ ε ∈ ball (0 : ℝ) 1, ‖F' ε x‖ ≤ bound x :=
    Eventually.of_forall fun x ε hε ↦ by
      rw [Real.norm_eq_abs]
      exact deriv_abs_rpow_bound hp2
        (by rw [mem_ball_zero_iff, Real.norm_eq_abs] at hε; exact hε.le)
  have h_diff : ∀ᵐ x ∂volume, ∀ ε ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' ε x) ε :=
    Eventually.of_forall fun x ε _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ fu x + t * fφ x) (fφ x) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (fφ x)).const_add (fu x)
      exact (_root_.hasDerivAt_abs_rpow (fu x + ε * fφ x) (by linarith : 1 < p)).comp ε hlin
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF0_int hF'0_meas h_bound hbound_int h_diff
  have hint_clean : Integrable (fun x ↦ |fu x| ^ (p - 2) * fu x * fφ x) volume := by
    refine (hdom.1.const_mul p⁻¹).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F']; simp only [zero_mul, add_zero]
    have hpne : p ≠ 0 := by linarith
    field_simp [hpne]
  have hderiv_val : (∫ x, F' 0 x) = p * ∫ x, |fu x| ^ (p - 2) * fu x * fφ x := by
    have h1 : (fun x ↦ F' 0 x) = fun x ↦ p * (|fu x| ^ (p - 2) * fu x * fφ x) := by
      ext x; dsimp only [F']; simp [mul_assoc]
    rw [h1, integral_const_mul]
  exact ⟨hint_clean, hderiv_val ▸ hdom.2⟩

/-- Directional derivative of $u \mapsto \int_{\mathbb{R}^N} |u|^p$ along any direction
$\varphi \in H^1(\mathbb{R}^N)$ in the energy-subcritical regime. -/
public theorem hasDerivAt_integral_abs_rpow {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    (u φ : H₀¹(⊤Ω[N])) :
    Integrable (fun x : ℝ^[N] ↦
        |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
          W1p.value (φ : H¹(⊤Ω[N])) x) volume ∧
      HasDerivAt (fun ε : ℝ ↦ ∫ x : ℝ^[N],
          |W1p.value ((u + ε • φ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p)
        (p * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (φ : H¹(⊤Ω[N])) x) 0 := by
  have hhp := isEnergySubcritical_iff.mp hp
  have hLp := (kwong_memLp_of_le_sobolevCritical hhp.1 hhp.2.1.le
    (fun h3 ↦ (hhp.2.2 h3).le)).choose_spec.2
  have hcore := hasDerivAt_integral_abs_add_smul_rpow hhp.2.1
    ((Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])))).mono_measure (by simp))
    ((Lp.aestronglyMeasurable (W1p.value (φ : H¹(⊤Ω[N])))).mono_measure (by simp))
    (hLp u).2.1 (hLp φ).2.1
  refine ⟨hcore.1, hcore.2.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)⟩
  exact integral_congr_ae ((w1p0_value_add_smul_ae u φ ε).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx])

private def weightedNormSq {N : ℕ} (lam : ℝ) (u : H₀¹(⊤Ω[N])) : ℝ :=
  ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 + lam * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2

private def weightedInner {N : ℕ} (lam : ℝ) (u v : H₀¹(⊤Ω[N])) : ℝ :=
  ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ +
    lam * ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ

private lemma min_mul_norm_sq_le_weightedNormSq {N : ℕ} (lam : ℝ) (u : H₀¹(⊤Ω[N])) :
    min 1 lam * ‖u‖ ^ 2 ≤ weightedNormSq lam u := by
  rw [W1p0.norm_sq_eq, weightedNormSq]
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 lam)
      (sq_nonneg ‖W1p.gradient (u : H¹(⊤Ω[N]))‖),
    mul_le_mul_of_nonneg_right (min_le_right 1 lam)
      (sq_nonneg ‖W1p.value (u : H¹(⊤Ω[N]))‖)]

private lemma weightedNormSq_nonneg {N : ℕ} {lam : ℝ} (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) :
    0 ≤ weightedNormSq lam u := add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (sq_nonneg _))

private lemma weightedNormSq_pos {N : ℕ} {lam : ℝ} (hlam : 0 < lam) {u : H₀¹(⊤Ω[N])}
    (hu : u ≠ 0) : 0 < weightedNormSq lam u :=
  lt_of_lt_of_le (mul_pos (lt_min zero_lt_one hlam) (sq_pos_of_pos (norm_pos_iff.mpr hu)))
    (min_mul_norm_sq_le_weightedNormSq lam u)

private lemma weightedNormSq_smul_of_pos {N : ℕ} (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (u : H₀¹(⊤Ω[N])) : weightedNormSq lam (t • u) = t ^ 2 * weightedNormSq lam u := by
  simp only [weightedNormSq, w1p0_gradient_smul, w1p0_value_smul, norm_smul_sq_of_pos ht]; ring

private lemma weightedNormSq_add_smul {N : ℕ} (lam : ℝ) (u φ : H₀¹(⊤Ω[N])) (ε : ℝ) :
    weightedNormSq lam (u + ε • φ) =
      weightedNormSq lam u + 2 * weightedInner lam u φ * ε + weightedNormSq lam φ * ε ^ 2 := by
  have hv := (congrArg (‖·‖ ^ 2) ((w1p0_value_add u (ε • φ)).trans
      (congrArg (W1p.value (u : H¹(⊤Ω[N])) + ·) (w1p0_value_smul ε φ)))).trans
    (hilbert_norm_add_smul_sq (W1p.value (u : H¹(⊤Ω[N]))) (W1p.value (φ : H¹(⊤Ω[N]))) ε)
  have hg := (congrArg (‖·‖ ^ 2) ((w1p0_gradient_add u (ε • φ)).trans
      (congrArg (W1p.gradient (u : H¹(⊤Ω[N])) + ·) (w1p0_gradient_smul ε φ)))).trans
    (hilbert_norm_add_smul_sq (W1p.gradient (u : H¹(⊤Ω[N]))) (W1p.gradient (φ : H¹(⊤Ω[N]))) ε)
  simp only [weightedNormSq, weightedInner, hg, hv]; ring

private lemma weightedNormSq_sub {N : ℕ} (lam : ℝ) (u v : H₀¹(⊤Ω[N])) :
    weightedNormSq lam (u - v) =
      weightedNormSq lam u - 2 * weightedInner lam v u + weightedNormSq lam v := by
  have hv := (congrArg (‖·‖ ^ 2) (w1p0_value_sub u v)).trans
    (hilbert_norm_sub_sq (W1p.value (u : H¹(⊤Ω[N]))) (W1p.value (v : H¹(⊤Ω[N]))))
  have hg := (congrArg (‖·‖ ^ 2) (w1p0_gradient_sub u v)).trans
    (hilbert_norm_sub_sq (W1p.gradient (u : H¹(⊤Ω[N]))) (W1p.gradient (v : H¹(⊤Ω[N]))))
  simp only [weightedNormSq, weightedInner, hg, hv]; ring

private lemma weightedNormSq_self_eq_weightedInner {N : ℕ} (lam : ℝ) (u : H₀¹(⊤Ω[N])) :
    weightedInner lam u u = weightedNormSq lam u := by
  simp only [weightedInner, weightedNormSq, real_inner_self_eq_norm_sq]

private lemma weightedNormSq_w1p0Abs {N : ℕ} (lam : ℝ) (u : H₀¹(⊤Ω[N])) :
    weightedNormSq lam (w1p0Abs ENNReal.ofNat_ne_top u) = weightedNormSq lam u := by
  simp only [weightedNormSq, norm_gradient_w1p0Abs, norm_value_w1p0Abs]

private lemma weightedNormSq_translateUniv {N : ℕ} (lam : ℝ) (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    weightedNormSq lam (W1p0.translateUniv y u) = weightedNormSq lam u := by
  simp only [weightedNormSq, W1p0.norm_gradient_translateUniv, W1p0.norm_value_translateUniv]

private lemma weightedInner_eq_inner_dual {N : ℕ} (lam : ℝ) (u₀ : H₀¹(⊤Ω[N])) :
    ∃ y : H₀¹(⊤Ω[N]), ∀ v : H₀¹(⊤Ω[N]), weightedInner lam u₀ v = ⟪y, v⟫_ℝ := by
  let subL : H₀¹(⊤Ω[N]) →L[ℝ] H¹(⊤Ω[N]) := (w1p0Submodule volume ⊤Ω[N] 2).subtypeL
  let gL : H₀¹(⊤Ω[N]) →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient (u₀ : H¹(⊤Ω[N])))).comp (W1p.gradient.comp subL) +
      lam • ((innerSL ℝ (W1p.value (u₀ : H¹(⊤Ω[N])))).comp (W1p.value.comp subL))
  refine ⟨(InnerProductSpace.toDual ℝ H₀¹(⊤Ω[N])).symm gL, fun v ↦ ?_⟩
  have h1 := congrArg (fun T : H₀¹(⊤Ω[N]) →L[ℝ] ℝ ↦ T v)
    ((InnerProductSpace.toDual ℝ H₀¹(⊤Ω[N])).apply_symm_apply gL)
  simpa only [InnerProductSpace.toDual_apply_apply, gL, subL, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply, smul_eq_mul,
    weightedInner] using h1.symm

private lemma autonomousAction_eq_of_nehari {N : ℕ} {p lam : ℝ} {u : H₀¹(⊤Ω[N])}
    (hu : IsMassNehariMember ⊤Ω[N] p lam 0 u) :
    autonomousAction ⊤Ω[N] p lam u = (1 / 2 - 1 / p) * weightedNormSq lam u := by
  have hneh := (isMassNehariMember_iff.mp hu).2.2.2
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
    setIntegral_univ] at hneh
  rw [autonomousAction_def, autonomousEnergy_def, weightedNormSq]
  simp only [Opens.coe_top, setIntegral_univ, ← hneh]
  ring

private lemma exists_unit_lp_element {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p) :
    ∃ u : H₀¹(⊤Ω[N]), (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) = 1 := by
  have hhp := isEnergySubcritical_iff.mp hp
  have hp2 : 2 < p := hhp.2.1
  have huEx := W1p0.exists_value_ne_zero (mu := volume) (Omega := ⊤Ω[N]) (p := 2) Set.univ_nonempty
  let u : H₀¹(⊤Ω[N]) := huEx.choose
  have hu_ne : u ≠ 0 := fun h0 ↦ huEx.choose_spec
    (by change W1p.value (u : H¹(⊤Ω[N])) = 0; rw [h0, Submodule.coe_zero, map_zero])
  have hI_int : Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume :=
    ((kwong_memLp_of_le_sobolevCritical hhp.1 hp2.le
      (fun h3 ↦ (hhp.2.2 h3).le)).choose_spec.2 u).2.1
  have hI_pos := w1p0_integral_abs_rpow_pos (by linarith) hu_ne hI_int
  let I : ℝ := ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p
  refine ⟨I ^ (-(1 / p)) • u, ?_⟩
  rw [w1p0_integral_abs_rpow_smul (Real.rpow_pos_of_pos hI_pos _)]
  exact rpow_neg_inv_cancel hI_pos (by linarith)

/-- Scaling any nonzero $u$ onto the Nehari manifold $\mathcal{N}_\lambda(\mathbb{R}^N; 0)$. -/
private lemma exists_scale_mem_nehari {N : ℕ} {p lam : ℝ} (hp : IsEnergySubcritical N p)
    (hlam : 0 < lam) {u : H₀¹(⊤Ω[N])} (hu : u ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ IsMassNehariMember ⊤Ω[N] p lam 0 (t • u) ∧
      weightedNormSq lam (t • u) =
        (weightedNormSq lam u /
          (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p)) ^ (p / (p - 2)) := by
  have hhp := isEnergySubcritical_iff.mp hp
  have hp2 : 2 < p := hhp.2.1
  have hLp := (kwong_memLp_of_le_sobolevCritical hhp.1 hp2.le
    (fun h3 ↦ (hhp.2.2 h3).le)).choose_spec.2
  have hI_pos := w1p0_integral_abs_rpow_pos (by linarith) hu (hLp u).2.1
  have hunorm_pos : 0 < weightedNormSq lam u := weightedNormSq_pos hlam hu
  let I : ℝ := ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p
  let t : ℝ := (weightedNormSq lam u / I) ^ (1 / (p - 2))
  have htpos : 0 < t := Real.rpow_pos_of_pos (div_pos hunorm_pos hI_pos) _
  have halg := scale_nehari_alg hp2 hunorm_pos hI_pos
  have hI_tu : (∫ x : ℝ^[N], |W1p.value ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) = t ^ p * I :=
    w1p0_integral_abs_rpow_smul htpos u
  have hnorm_tu : weightedNormSq lam (t • u) = t ^ 2 * weightedNormSq lam u :=
    weightedNormSq_smul_of_pos lam htpos u
  refine ⟨t, htpos, isMassNehariMember_iff.mpr ⟨smul_ne_zero htpos.ne' hu, by simp, ?_, ?_⟩, ?_⟩
  · simpa only [Opens.coe_top, Measure.restrict_univ] using (hLp (t • u)).2.1
  · simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
      setIntegral_univ]
    change weightedNormSq lam (t • u) = _
    rw [hnorm_tu, hI_tu, halg.1]
  · rw [hnorm_tu]; exact halg.2

private lemma rayleigh_of_scale_le {p u2 v2 Iv : ℝ} (hp2 : 2 < p) (hu2 : 0 < u2) (hv2 : 0 ≤ v2)
    (hIv : 0 ≤ Iv) (hle : u2 ≤ (v2 / Iv ^ (2 / p)) ^ (p / (p - 2))) :
    u2 ^ (1 - 2 / p) * Iv ^ (2 / p) ≤ v2 := by
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 / p := div_pos zero_lt_two hp_pos
  rcases eq_or_lt_of_le hIv with rfl | hIv_pos
  · rw [Real.zero_rpow h2p_pos.ne', mul_zero]; exact hv2
  · have hpow := Real.rpow_le_rpow hu2.le hle (div_nonneg (sub_pos.mpr hp2).le hp_pos.le)
    rw [← Real.rpow_mul (div_nonneg hv2 (Real.rpow_nonneg hIv _)),
      show (p / (p - 2)) * ((p - 2) / p) = 1 by field_simp [hp_pos.ne', (sub_pos.mpr hp2).ne'],
      Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos hIv_pos _)] at hpow
    have hexp : (p - 2) / p = 1 - 2 / p := by field_simp [hp_pos.ne']
    rwa [hexp] at hpow

private lemma euler_lagrange_from_rayleigh {p u2 a J : ℝ} {A F : ℝ → ℝ}
    (hp2 : 2 < p) (hu2 : 0 < u2) (hA0 : A 0 = u2) (hF0 : F 0 = u2)
    (hmin : ∀ ε, u2 ^ (1 - 2 / p) * (F ε) ^ (2 / p) ≤ A ε)
    (hA' : HasDerivAt A (2 * a) 0) (hF' : HasDerivAt F (p * J) 0) : a = J := by
  have hp_pos : 0 < p := by linarith
  let mQ : ℝ := u2 ^ (1 - 2 / p)
  let G : ℝ → ℝ := fun ε ↦ A ε - mQ * (F ε) ^ (2 / p)
  have hG0 : G 0 = 0 := by
    dsimp only [G, mQ]
    rw [hA0, hF0, ← Real.rpow_add hu2, show (1 - 2 / p) + 2 / p = 1 by ring,
      Real.rpow_one, sub_self]
  have hG_min : IsLocalMin G 0 := Eventually.of_forall fun ε ↦ by
    rw [hG0]; dsimp only [G]; linarith [hmin ε]
  have hF0_pos : 0 < F 0 := hF0 ▸ hu2
  have hderiv_rpow : HasDerivAt (fun ε ↦ mQ * (F ε) ^ (2 / p))
      (mQ * ((2 / p) * (F 0) ^ (2 / p - 1) * (p * J))) 0 := by
    have hr := (Real.hasDerivAt_rpow_const (p := 2 / p) (x := F 0) (Or.inl hF0_pos.ne')).comp
      (0 : ℝ) hF'
    simpa [mul_assoc] using hr.const_mul mQ
  have hG'0 := hG_min.hasDerivAt_eq_zero (hA'.sub hderiv_rpow)
  have hmQ_cancel : mQ * (F 0) ^ (2 / p - 1) = 1 := by
    dsimp only [mQ]
    rw [hF0, ← Real.rpow_add hu2, show (1 - 2 / p) + (2 / p - 1) = 0 by ring, Real.rpow_zero]
  have hmul : mQ * ((2 / p) * (F 0) ^ (2 / p - 1) * (p * J)) = 2 * J := by
    calc mQ * ((2 / p) * (F 0) ^ (2 / p - 1) * (p * J))
        = (mQ * (F 0) ^ (2 / p - 1)) * ((2 / p) * p) * J := by ring
      _ = 1 * 2 * J := by rw [hmQ_cancel, div_mul_cancel₀ _ hp_pos.ne']
      _ = 2 * J := by ring
  linarith

/-- **Euler--Lagrange theorem for Nehari minimizers**: for any $\lambda > 0$, every minimizer of
$E_{\lambda,\infty}$ over the Nehari manifold $\mathcal{N}_\lambda(\mathbb{R}^N; 0)$ solves
$-\Delta u + \lambda u = |u|^{p-2} u$ weakly on $\mathbb{R}^N$. -/
public theorem isAutonomousLimitSol_of_nehari_minimizer {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) {u : H₀¹(⊤Ω[N])}
    (hu : IsMassNehariMember ⊤Ω[N] p lam 0 u)
    (hmin : ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
      autonomousAction ⊤Ω[N] p lam u ≤ autonomousAction ⊤Ω[N] p lam v) :
    IsAutonomousLimitSol p lam u := by
  have hp2 := (isEnergySubcritical_iff.mp hp).2.1
  have hp_pos : 0 < p := by linarith
  have hcoef_pos : 0 < 1 / 2 - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hp2)
  have hu' := isMassNehariMember_iff.mp hu
  have hneh_u := hu'.2.2.2
  have hunorm_pos : 0 < weightedNormSq lam u := weightedNormSq_pos hlam hu'.1
  have hIu : (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) = weightedNormSq lam u := by
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
      setIntegral_univ] at hneh_u
    exact hneh_u.symm
  have hrayleigh : ∀ v : H₀¹(⊤Ω[N]),
      (weightedNormSq lam u) ^ (1 - 2 / p) *
        (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p) ≤ weightedNormSq lam v := by
    intro v
    by_cases hv0 : v = 0
    · have h0 : (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) = 0 :=
        hv0 ▸ w1p0_value_zero_lp_zero hp_pos
      have hmul0 : (weightedNormSq lam u) ^ (1 - 2 / p) *
          (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p) = 0 :=
        (congrArg (fun x ↦ (weightedNormSq lam u) ^ (1 - 2 / p) * x ^ (2 / p)) h0).trans
          (by rw [Real.zero_rpow (div_pos zero_lt_two hp_pos).ne', mul_zero])
      exact hmul0.trans_le (weightedNormSq_nonneg hlam v)
    have hsc := exists_scale_mem_nehari hp hlam hv0
    have hact_le : (1 / 2 - 1 / p) * weightedNormSq lam u ≤
        (1 / 2 - 1 / p) * weightedNormSq lam (hsc.choose • v) :=
      (autonomousAction_eq_of_nehari hu).symm.trans_le
        ((hmin (hsc.choose • v) hsc.choose_spec.2.1).trans_eq
          (autonomousAction_eq_of_nehari hsc.choose_spec.2.1))
    have hnorm_le : weightedNormSq lam u ≤ (weightedNormSq lam v /
        (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p)) ^ (p / (p - 2)) :=
      (le_of_mul_le_mul_left hact_le hcoef_pos).trans_eq hsc.choose_spec.2.2
    exact rayleigh_of_scale_le hp2 hunorm_pos (weightedNormSq_nonneg hlam v)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hnorm_le
  refine isAutonomousLimitSol_iff.mpr (isWeakSchrodingerSol_iff.mpr fun φ ↦ ?_)
  have hder := hasDerivAt_integral_abs_rpow hp u φ
  refine ⟨by simp, by simpa only [Opens.coe_top, Measure.restrict_univ] using hder.1, ?_⟩
  have hA' : HasDerivAt (fun ε : ℝ ↦ weightedNormSq lam (u + ε • φ))
      (2 * weightedInner lam u φ) 0 :=
    (hasDerivAt_quad_zero (weightedNormSq lam u) (weightedInner lam u φ)
      (weightedNormSq lam φ)).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ weightedNormSq_add_smul lam u φ ε)
  have hinner_eq : weightedInner lam u φ = ∫ x : ℝ^[N],
      |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (u : H¹(⊤Ω[N])) x *
        W1p.value (φ : H¹(⊤Ω[N])) x :=
    euler_lagrange_from_rayleigh hp2 hunorm_pos
      (by linarith [weightedNormSq_add_smul lam u φ 0])
      ((integral_congr_ae ((w1p0_value_add_smul_ae u φ 0).mono fun _ hx ↦
        congrArg (fun a ↦ |a| ^ p) (hx.trans (by ring)))).trans hIu)
      (fun ε ↦ hrayleigh (u + ε • φ)) hA' hder.2
  have hzero : (∫ x in ⊤Ω[N], (0 : ℝ^[N] → ℝ) x * W1p.value (u : H¹(⊤Ω[N])) x *
      W1p.value (φ : H¹(⊤Ω[N])) x) = 0 := by simp
  have hrhs : (∫ x in ⊤Ω[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (φ : H¹(⊤Ω[N])) x) = weightedInner lam u φ :=
    (setIntegral_univ (f := fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (φ : H¹(⊤Ω[N])) x)).trans hinner_eq.symm
  change weightedInner lam u φ + _ = _ at *
  linarith [hzero, hrhs]

private lemma inv_sq_le_of_one_le_mul_rpow {p Cs x : ℝ} (hp : 0 < p) (hCs : 0 < Cs) (hx : 0 ≤ x)
    (h : 1 ≤ (Cs * x) ^ p) : Cs⁻¹ ^ 2 ≤ x ^ 2 := by
  have h1 : 1 ≤ Cs * x := by
    have hpow := Real.rpow_le_rpow zero_le_one h (div_nonneg zero_le_one hp.le)
    rwa [Real.one_rpow, ← Real.rpow_mul (mul_nonneg hCs.le hx), mul_one_div_cancel hp.ne',
      Real.rpow_one] at hpow
  have hmul : Cs * Cs⁻¹ ≤ Cs * x := by rwa [mul_inv_cancel₀ hCs.ne']
  exact pow_le_pow_left₀ (inv_nonneg.mpr hCs.le) (le_of_mul_le_mul_left hmul hCs) 2

private lemma w1p0_translate_unitCube_le_ball {N : ℕ} (k : Fin N → ℤ) (v : H₀¹(⊤Ω[N])) :
    (∫ x in kwongUnitCube k, (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2) ≤
      ∫ x in ball (0 : ℝ^[N]) ((Nat.ceil (√(N : ℝ)) : ℕ) + 1 : ℝ),
        (W1p.value (W1p0.translateUniv (-kwongLatticePt k) v : H¹(⊤Ω[N])) x) ^ 2 := by
  let w : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-kwongLatticePt k) v
  have hcube0 : (∫ x in kwongUnitCube (0 : Fin N → ℤ), (W1p.value (w : H¹(⊤Ω[N])) x) ^ 2) =
      ∫ x in kwongUnitCube k, (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2 := by
    have hmp := (measurePreserving_add_right (volume : Measure ℝ^[N]) (kwongLatticePt k)
      ).restrict_preimage_emb (Homeomorph.addRight (kwongLatticePt k)).measurableEmbedding
        (kwongUnitCube k)
    have hpre : (fun x ↦ x + kwongLatticePt k) ⁻¹' kwongUnitCube k =
        kwongUnitCube (0 : Fin N → ℤ) := by
      rw [kwong_unitCube_eq_preimage_sub]; ext x; simp
    rw [hpre] at hmp
    rw [← hmp.integral_comp (Homeomorph.addRight (kwongLatticePt k)).measurableEmbedding
      (fun x ↦ (W1p.value (v : H¹(⊤Ω[N])) x) ^ 2)]
    have hae : (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ W1p.value (v : H¹(⊤Ω[N])) (x + kwongLatticePt k) := by
      simpa only [sub_neg_eq_add] using W1p0.value_translateUniv_ae (-kwongLatticePt k) v
    exact integral_congr_ae ((ae_restrict_of_ae hae).mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hsub : kwongUnitCube (0 : Fin N → ℤ) ⊆
      ball (0 : ℝ^[N]) ((Nat.ceil (√(N : ℝ)) : ℕ) + 1 : ℝ) :=
    subset_closure.trans (kwong_unitCube_zero_subset_ball.trans
      (ball_subset_ball (by linarith [Nat.le_ceil (√(N : ℝ))])))
  have hint2 : IntegrableOn (fun x ↦ (W1p.value (w : H¹(⊤Ω[N])) x) ^ 2)
      (ball (0 : ℝ^[N]) ((Nat.ceil (√(N : ℝ)) : ℕ) + 1 : ℝ)) volume :=
    (Lp.memLp (W1p.value (w : H¹(⊤Ω[N])))).integrable_sq.mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl)
  rw [← hcube0]
  exact setIntegral_mono_set hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hsub)

private lemma nehari_from_unit_minimizer {N : ℕ} {p lam mQ : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) (hmQ_pos : 0 < mQ)
    (hmQ_le : ∀ v : H₀¹(⊤Ω[N]),
      mQ * (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p) ≤ weightedNormSq lam v)
    {u₀ : H₀¹(⊤Ω[N])} (hu0_ne : u₀ ≠ 0)
    (hu0_lp : (∫ x : ℝ^[N], |W1p.value (u₀ : H¹(⊤Ω[N])) x| ^ p) = 1)
    (hu0_norm : weightedNormSq lam u₀ = mQ) :
    ∃ w : H₀¹(⊤Ω[N]),
      w ≠ 0 ∧ (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (w : H¹(⊤Ω[N])) x) ∧
      IsMassNehariMember ⊤Ω[N] p lam 0 w ∧ IsAutonomousLimitSol p lam w ∧
      ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
        autonomousAction ⊤Ω[N] p lam w ≤ autonomousAction ⊤Ω[N] p lam v := by
  have hhp := isEnergySubcritical_iff.mp hp
  have hp2 : 2 < p := hhp.2.1
  have hCs := (kwong_memLp_of_le_sobolevCritical hhp.1 hp2.le
    (fun h3 ↦ (hhp.2.2 h3).le)).choose_spec.2
  let u_abs : H₀¹(⊤Ω[N]) := w1p0Abs ENNReal.ofNat_ne_top u₀
  have hu_abs_lp : (∫ x : ℝ^[N], |W1p.value (u_abs : H¹(⊤Ω[N])) x| ^ p) = 1 := by
    simpa only [Opens.coe_top, setIntegral_univ] using
      (setIntegral_abs_rpow_w1p0Abs ENNReal.ofNat_ne_top p u₀).trans
        (by simpa only [Opens.coe_top, setIntegral_univ] using hu0_lp)
  have hu_abs_norm_sq : weightedNormSq lam u_abs = mQ := by
    rw [weightedNormSq_w1p0Abs]; exact hu0_norm
  let c : ℝ := mQ ^ (1 / (p - 2))
  have hcpos : 0 < c := Real.rpow_pos_of_pos hmQ_pos _
  let w : H₀¹(⊤Ω[N]) := c • u_abs
  have hopt := nehari_opt_alg hp2 hmQ_pos
  have hw_ne : w ≠ 0 := smul_ne_zero hcpos.ne' (w1p0Abs_ne_zero ENNReal.ofNat_ne_top hu0_ne)
  have hw_nonneg : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (w : H¹(⊤Ω[N])) x := by
    have hnn_univ : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (u_abs : H¹(⊤Ω[N])) x :=
      (w1p0Abs_ae_nonneg ENNReal.ofNat_ne_top u₀).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    filter_upwards [w1p0_value_smul_ae c u_abs, hnn_univ] with x hxw hxa
    rw [hxw]; exact mul_nonneg hcpos.le hxa
  have hw_norm_sq : weightedNormSq lam w = mQ ^ (p / (p - 2)) := by
    dsimp only [w]; rw [weightedNormSq_smul_of_pos lam hcpos u_abs, hu_abs_norm_sq]; exact hopt.1
  have hw_lp : (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) = mQ ^ (p / (p - 2)) := by
    rw [w1p0_integral_abs_rpow_smul hcpos u_abs, hu_abs_lp, mul_one]; exact hopt.2
  have hw_neh : IsMassNehariMember ⊤Ω[N] p lam 0 w := by
    refine isMassNehariMember_iff.mpr ⟨hw_ne, by simp, ?_, ?_⟩
    · simpa only [Opens.coe_top, Measure.restrict_univ] using (hCs w).2.1
    · simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
        setIntegral_univ]
      change weightedNormSq lam w = _
      rw [hw_lp, hw_norm_sq]
  have hw_min : ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
      autonomousAction ⊤Ω[N] p lam w ≤ autonomousAction ⊤Ω[N] p lam v := fun v hv ↦ by
    rw [autonomousAction_eq_of_nehari hw_neh, autonomousAction_eq_of_nehari hv, hw_norm_sq]
    have hcoef : 0 < 1 / 2 - 1 / p := by
      rw [sub_pos]; exact one_div_lt_one_div_of_lt zero_lt_two hp2
    refine mul_le_mul_of_nonneg_left ?_ hcoef.le
    have hv' := isMassNehariMember_iff.mp hv
    have hneh_v := hv'.2.2.2
    have hIv : (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) = weightedNormSq lam v := by
      simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Opens.coe_top,
        setIntegral_univ] at hneh_v
      exact hneh_v.symm
    have hle := hmQ_le v; rw [hIv] at hle
    exact nehari_lb_alg hp2 hmQ_pos (weightedNormSq_pos hlam hv'.1) hle
  exact ⟨w, hw_ne, hw_nonneg, hw_neh,
    isAutonomousLimitSol_of_nehari_minimizer hp hlam hw_neh hw_min, hw_min⟩

private lemma eq_of_rpow_concavity_bounds {p mQ u2 t : ℝ} (hp2 : 2 < p) (hmQ : 0 < mQ)
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h1 : mQ * (1 - t) ^ (2 / p) ≤ mQ - u2) (h2 : mQ * t ^ (2 / p) ≤ u2) :
    t = 1 ∧ u2 = mQ := by
  have h2p : 0 < 2 / p := div_pos zero_lt_two (by linarith)
  have hconc : t ^ (2 / p) + (1 - t) ^ (2 / p) ≤ 1 :=
    le_of_mul_le_mul_left (show mQ * (t ^ (2 / p) + (1 - t) ^ (2 / p)) ≤ mQ * 1 by linarith) hmQ
  have ht_eq : t = 1 := rpow_concavity_le_one hp2 ht0 ht1 hconc
  rw [ht_eq, sub_self, Real.zero_rpow h2p.ne', mul_zero] at h1
  rw [ht_eq, Real.one_rpow, mul_one] at h2
  exact ⟨ht_eq, le_antisymm (by linarith) h2⟩

private lemma unit_minimizer_of_weak_limit {N : ℕ} {p lam mQ δ : ℝ} {R₀ : ℕ}
    (hp : IsEnergySubcritical N p) (hmQ_pos : 0 < mQ) (hδpos : 0 < δ)
    (hmQ_le : ∀ v : H₀¹(⊤Ω[N]),
      mQ * (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p) ≤ weightedNormSq lam v)
    {u : ℕ → H₀¹(⊤Ω[N])} {u₀ : H₀¹(⊤Ω[N])}
    (hu_weak : Tendsto (fun k ↦ weightedInner lam u₀ (u k)) atTop (𝓝 (weightedInner lam u₀ u₀)))
    (hu_norm_lim : Tendsto (fun k ↦ weightedNormSq lam (u k)) atTop (𝓝 mQ))
    (hu_lp : ∀ k, (∫ x : ℝ^[N], |W1p.value (u k : H¹(⊤Ω[N])) x| ^ p) = 1)
    (hu_ball : ∀ k, δ ≤ ∫ x in ball (0 : ℝ^[N]) (R₀ + 1 : ℝ),
      (W1p.value (u k : H¹(⊤Ω[N])) x) ^ 2)
    (hu_ball_lim : Tendsto (fun k ↦ ∫ x in ball (0 : ℝ^[N]) (R₀ + 1 : ℝ),
      (W1p.value (u k : H¹(⊤Ω[N])) x - W1p.value (u₀ : H¹(⊤Ω[N])) x) ^ 2) atTop (𝓝 0))
    (hu_ae : ∀ᵐ x : ℝ^[N] ∂volume,
      Tendsto (fun k ↦ W1p.value (u k : H¹(⊤Ω[N])) x) atTop (𝓝 (W1p.value (u₀ : H¹(⊤Ω[N])) x))) :
    u₀ ≠ 0 ∧ (∫ x : ℝ^[N], |W1p.value (u₀ : H¹(⊤Ω[N])) x| ^ p) = 1 ∧
      weightedNormSq lam u₀ = mQ := by
  have hhp := isEnergySubcritical_iff.mp hp
  have hp2 : 2 < p := hhp.2.1
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 / p := div_pos zero_lt_two hp_pos
  have hCs := (kwong_memLp_of_le_sobolevCritical hhp.1 hp2.le
    (fun h3 ↦ (hhp.2.2 h3).le)).choose_spec.2
  have hu0_ne : u₀ ≠ 0 := by
    intro h0
    have hval0 : W1p.value (u₀ : H¹(⊤Ω[N])) = 0 :=
      (congrArg (fun z : H₀¹(⊤Ω[N]) ↦ W1p.value (z : H¹(⊤Ω[N]))) h0).trans (map_zero W1p.value)
    have hlim0 : Tendsto (fun k ↦ ∫ x in ball (0 : ℝ^[N]) (R₀ + 1 : ℝ),
        (W1p.value (u k : H¹(⊤Ω[N])) x) ^ 2) atTop (𝓝 0) := by
      refine hu_ball_lim.congr fun k ↦ integral_congr_ae ?_
      have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_univ _) hz] with x hx
      have h0x : W1p.value (u₀ : H¹(⊤Ω[N])) x = 0 :=
        (congrFun (congrArg (fun f : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) ↦
          (f : ℝ^[N] → ℝ)) hval0) x).trans hx
      exact (congrArg (fun a ↦ (W1p.value (u k : H¹(⊤Ω[N])) x - a) ^ 2) h0x).trans
        (congrArg (· ^ 2) (sub_zero _))
    linarith [ge_of_tendsto hlim0 (Eventually.of_forall hu_ball)]
  let t : ℝ := ∫ x : ℝ^[N], |W1p.value (u₀ : H¹(⊤Ω[N])) x| ^ p
  have ht_pos : 0 < t := w1p0_integral_abs_rpow_pos hp_pos hu0_ne (hCs u₀).2.1
  have hbdd : ∀ k, eLpNorm (W1p.value (u k : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      (ENNReal.ofReal p) volume ≤ 1 := fun k ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top ((Lp.aestronglyMeasurable _).mono_measure (by simp)),
      ENNReal.toReal_ofReal hp_pos.le]
    have hlint : (∫⁻ x : ℝ^[N], ‖W1p.value (u k : H¹(⊤Ω[N])) x‖ₑ ^ p) = 1 := by
      have hcongr : (fun x : ℝ^[N] ↦ ‖W1p.value (u k : H¹(⊤Ω[N])) x‖ₑ ^ p) =
          fun x ↦ ENNReal.ofReal (|W1p.value (u k : H¹(⊤Ω[N])) x| ^ p) := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hCs (u k)).2.1
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p), hu_lp k,
        ENNReal.ofReal_one]
    rw [hlint, ENNReal.one_rpow]
  have hBL := MeasureTheory.tendsto_integral_norm_rpow_sub_ofReal hp_pos
    (f := fun k ↦ (W1p.value (u k : H¹(⊤Ω[N])) : ℝ^[N] → ℝ))
    (g := (W1p.value (u₀ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ))
    (fun k ↦ (Lp.aestronglyMeasurable _).mono_measure (by simp))
    (hCs u₀).1 hu_ae ⟨1, by simp, Eventually.of_forall hbdd⟩
  simp_rw [Real.norm_eq_abs] at hBL
  have hdiff_lp_lim : Tendsto (fun k ↦
      ∫ x : ℝ^[N], |W1p.value ((u k - u₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) atTop (𝓝 (1 - t)) := by
    have h2 : Tendsto (fun k ↦
        ∫ x : ℝ^[N], |W1p.value (u k : H¹(⊤Ω[N])) x - W1p.value (u₀ : H¹(⊤Ω[N])) x| ^ p)
        atTop (𝓝 (1 - t)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hBL).congr fun k ↦ by linarith [hu_lp k]
    refine h2.congr fun k ↦ integral_congr_ae ?_
    have hae : (W1p.value ((u k - u₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ W1p.value (u k : H¹(⊤Ω[N])) x - W1p.value (u₀ : H¹(⊤Ω[N])) x :=
      (w1p0_value_sub (u k) u₀).symm ▸
        (Lp.coeFn_sub (W1p.value (u k : H¹(⊤Ω[N]))) (W1p.value (u₀ : H¹(⊤Ω[N])))).filter_mono
          (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    exact hae.symm.mono fun _ hx ↦ congrArg (fun a ↦ |a| ^ p) hx
  have ht_le1 : t ≤ 1 := by
    have h0le : 0 ≤ 1 - t := ge_of_tendsto hdiff_lp_lim
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    linarith
  have hself : weightedInner lam u₀ u₀ = weightedNormSq lam u₀ :=
    weightedNormSq_self_eq_weightedInner lam u₀
  have hhilb : Tendsto (fun k ↦ weightedNormSq lam (u k - u₀)) atTop
      (𝓝 (mQ - weightedNormSq lam u₀)) :=
    (tendsto_sub_sq_of_real hu_norm_lim (hself ▸ hu_weak)).congr fun k ↦
      (weightedNormSq_sub lam (u k) u₀).symm
  have hdiff_rpow_lim : Tendsto (fun k ↦
      mQ * (∫ x : ℝ^[N], |W1p.value ((u k - u₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p))
      atTop (𝓝 (mQ * (1 - t) ^ (2 / p))) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr h2p_pos.le).tendsto (1 - t)).comp
      hdiff_lp_lim).const_mul mQ
  have hbound_diff : mQ * (1 - t) ^ (2 / p) ≤ mQ - weightedNormSq lam u₀ :=
    le_of_tendsto_of_tendsto hdiff_rpow_lim hhilb (Eventually.of_forall fun k ↦ hmQ_le (u k - u₀))
  have hres := eq_of_rpow_concavity_bounds hp2 hmQ_pos ht_pos ht_le1 hbound_diff (hmQ_le u₀)
  exact ⟨hu0_ne, hres.1, hres.2⟩

private structure MinSeq (N : ℕ) (p lam : ℝ) where
  mQ : ℝ
  v : ℕ → H₀¹(⊤Ω[N])
  hmQ_pos : 0 < mQ
  hmQ_le : ∀ w : H₀¹(⊤Ω[N]),
    mQ * (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p) ≤ weightedNormSq lam w
  hv_lp : ∀ n, (∫ x : ℝ^[N], |W1p.value (v n : H¹(⊤Ω[N])) x| ^ p) = 1
  hv_norm : ∀ n, weightedNormSq lam (v n) < mQ + 1 / (n + 1 : ℝ)

private def buildMinSeq {N : ℕ} {p lam : ℝ} (hp : IsEnergySubcritical N p) (hlam : 0 < lam) :
    MinSeq N p lam := by
  have hhp := isEnergySubcritical_iff.mp hp
  have hp2 : 2 < p := hhp.2.1
  have hp_pos : 0 < p := by linarith
  have hsobo := kwong_memLp_of_le_sobolevCritical hhp.1 hp2.le (fun h3 ↦ (hhp.2.2 h3).le)
  let Cs : ℝ := hsobo.choose
  have hCs_pos : 0 < Cs := hsobo.choose_spec.1
  let c0 : ℝ := min 1 lam
  have hc0_pos : 0 < c0 := lt_min zero_lt_one hlam
  let S : Set ℝ := {r : ℝ | ∃ v : H₀¹(⊤Ω[N]),
    (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) = 1 ∧ r = weightedNormSq lam v}
  have hS_ne : S.Nonempty := by
    have hu0 := exists_unit_lp_element hp
    exact ⟨weightedNormSq lam hu0.choose, hu0.choose, hu0.choose_spec, rfl⟩
  have hS_lb : ∀ r ∈ S, c0 * Cs⁻¹ ^ 2 ≤ r := by
    rintro r ⟨v, hv1, rfl⟩
    have hle := (hsobo.choose_spec.2 v).2.2; rw [hv1] at hle
    have h1 := inv_sq_le_of_one_le_mul_rpow hp_pos hCs_pos (norm_nonneg v) hle
    exact (mul_le_mul_of_nonneg_left h1 hc0_pos.le).trans
      (min_mul_norm_sq_le_weightedNormSq lam v)
  have hS_bdd : BddBelow S := ⟨c0 * Cs⁻¹ ^ 2, hS_lb⟩
  let mQ : ℝ := sInf S
  have hmQ_pos : 0 < mQ :=
    lt_of_lt_of_le (mul_pos hc0_pos (pow_pos (inv_pos.mpr hCs_pos) 2)) (le_csInf hS_ne hS_lb)
  have hmQ_le : ∀ v : H₀¹(⊤Ω[N]),
      mQ * (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p) ≤
        weightedNormSq lam v := fun v ↦ by
    let Iv : ℝ := ∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p
    have hIv_nn : 0 ≤ Iv := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    rcases eq_or_lt_of_le hIv_nn with h0 | hpos
    · change mQ * Iv ^ (2 / p) ≤ weightedNormSq lam v
      rw [← h0, Real.zero_rpow (div_pos zero_lt_two hp_pos).ne', mul_zero]
      exact weightedNormSq_nonneg hlam v
    · let c : ℝ := Iv ^ (-(1 / p))
      have hcpos : 0 < c := Real.rpow_pos_of_pos hpos _
      have hI1 : (∫ x : ℝ^[N], |W1p.value ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) = 1 :=
        (w1p0_integral_abs_rpow_smul hcpos v).trans (rpow_neg_inv_cancel hpos hp_pos.ne')
      have hle : mQ ≤ c ^ 2 * weightedNormSq lam v :=
        (csInf_le hS_bdd ⟨c • v, hI1, rfl⟩).trans_eq (weightedNormSq_smul_of_pos lam hcpos v)
      rwa [rpow_neg_inv_sq hpos, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hpos _)] at hle
  have hex_seq : ∀ n : ℕ, ∃ v : H₀¹(⊤Ω[N]),
      (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) = 1 ∧
        weightedNormSq lam v < mQ + 1 / (n + 1 : ℝ) := fun n ↦ by
    have hlt := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right mQ (div_pos zero_lt_one (Nat.cast_add_one_pos n)))
    have hr := hlt.choose_spec.1
    exact ⟨hr.choose, hr.choose_spec.1, hr.choose_spec.2 ▸ hlt.choose_spec.2⟩
  exact ⟨mQ, fun n ↦ (hex_seq n).choose, hmQ_pos, hmQ_le,
    fun n ↦ (hex_seq n).choose_spec.1, fun n ↦ (hex_seq n).choose_spec.2⟩

private structure TransMinSeq (N : ℕ) (p lam : ℝ) where
  mQ : ℝ
  δ : ℝ
  M : ℝ
  wseq : ℕ → H₀¹(⊤Ω[N])
  hmQ_pos : 0 < mQ
  hδpos : 0 < δ
  hmQ_le : ∀ w : H₀¹(⊤Ω[N]),
    mQ * (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) ^ (2 / p) ≤ weightedNormSq lam w
  hwseq_bdd : ∀ n, ‖wseq n‖ ≤ M
  hwseq_lp : ∀ n, (∫ x : ℝ^[N], |W1p.value (wseq n : H¹(⊤Ω[N])) x| ^ p) = 1
  hwseq_lim : Tendsto (fun n ↦ weightedNormSq lam (wseq n)) atTop (𝓝 mQ)
  hwseq_ball : ∀ n, δ ≤ ∫ x in ball (0 : ℝ^[N]) ((Nat.ceil (√(N : ℝ)) : ℕ) + 1 : ℝ),
    (W1p.value (wseq n : H¹(⊤Ω[N])) x) ^ 2

private def buildTransMinSeq {N : ℕ} {p lam : ℝ} (hp : IsEnergySubcritical N p)
    (hlam : 0 < lam) : TransMinSeq N p lam := by
  let b := buildMinSeq hp hlam
  let c0 : ℝ := min 1 lam
  have hc0_pos : 0 < c0 := lt_min zero_lt_one hlam
  let M : ℝ := √((b.mQ + 1) / c0)
  have hMpos : 0 < M := Real.sqrt_pos.mpr (div_pos (by linarith [b.hmQ_pos]) hc0_pos)
  have hv_bdd : ∀ n, ‖b.v n‖ ≤ M := fun n ↦ by
    have hsq1 : c0 * ‖b.v n‖ ^ 2 ≤ b.mQ + 1 :=
      (min_mul_norm_sq_le_weightedNormSq lam (b.v n)).trans ((b.hv_norm n).le.trans (by
        linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ n + 1)
          (Nat.cast_add_one_pos n).le]))
    have hsq2 : ‖b.v n‖ ^ 2 ≤ (b.mQ + 1) / c0 := by
      rwa [le_div_iff₀ hc0_pos, mul_comm]
    exact (Real.sqrt_le_sqrt hsq2).trans_eq' (Real.sqrt_sq (norm_nonneg _))
  have hL := kwong_lions_vanishing_exists_cube hp hMpos zero_lt_one
  let δ : ℝ := hL.choose
  have hδpos : 0 < δ := hL.choose_spec.1
  have hex_k : ∀ n, ∃ k : Fin N → ℤ,
      δ ≤ ∫ x in kwongUnitCube k, (W1p.value (b.v n : H¹(⊤Ω[N])) x) ^ 2 := fun n ↦
    hL.choose_spec.2 (b.v n) (hv_bdd n) (b.hv_lp n).ge
  let ks : ℕ → Fin N → ℤ := fun n ↦ (hex_k n).choose
  let wseq : ℕ → H₀¹(⊤Ω[N]) := fun n ↦ W1p0.translateUniv (-kwongLatticePt (ks n)) (b.v n)
  have hwseq_norm : ∀ n, ‖wseq n‖ = ‖b.v n‖ := fun n ↦ (W1p0.translateUniv _).norm_map _
  have hwseq_wnorm : ∀ n, weightedNormSq lam (wseq n) = weightedNormSq lam (b.v n) := fun n ↦
    weightedNormSq_translateUniv lam (-kwongLatticePt (ks n)) (b.v n)
  have hwseq_lp : ∀ n, (∫ x : ℝ^[N], |W1p.value (wseq n : H¹(⊤Ω[N])) x| ^ p) = 1 := fun n ↦
    (W1p0.integral_abs_rpow_translateUniv _ _ _).trans (b.hv_lp n)
  have hwseq_lim : Tendsto (fun n ↦ weightedNormSq lam (wseq n)) atTop (𝓝 b.mQ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := b.mQ)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦
        ((mul_one b.mQ).symm.trans
          (congrArg (b.mQ * ·) ((Real.one_rpow (2 / p)).symm.trans
            (congrArg (· ^ (2 / p)) (hwseq_lp n).symm)))).trans_le (b.hmQ_le (wseq n)))
      (fun n ↦ (hwseq_wnorm n).trans_le (b.hv_norm n).le)
  exact ⟨b.mQ, δ, M, wseq, b.hmQ_pos, hδpos, b.hmQ_le,
    fun n ↦ (hwseq_norm n).trans_le (hv_bdd n), hwseq_lp, hwseq_lim,
    fun n ↦ ((hex_k n).choose_spec).trans (w1p0_translate_unitCube_le_ball (ks n) (b.v n))⟩

/-- **Existence of a positive Nehari minimizer**: for every energy-subcritical dimension and
exponent and every $\lambda > 0$, there exists a nonzero a.e.-nonnegative weak solution of
$-\Delta w + \lambda w = |w|^{p-2} w$ on $\mathbb{R}^N$ minimizing $E_{\lambda,\infty}$ over
$\mathcal{N}_\lambda(\mathbb{R}^N; 0)$. -/
public theorem exists_nehari_minimizer {N : ℕ} {p lam : ℝ} (hp : IsEnergySubcritical N p)
    (hlam : 0 < lam) :
    ∃ w : H₀¹(⊤Ω[N]),
      w ≠ 0 ∧ (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (w : H¹(⊤Ω[N])) x) ∧
      IsMassNehariMember ⊤Ω[N] p lam 0 w ∧ IsAutonomousLimitSol p lam w ∧
      ∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
        autonomousAction ⊤Ω[N] p lam w ≤ autonomousAction ⊤Ω[N] p lam v := by
  let s := buildTransMinSeq hp hlam
  have hweak := hilbert_exists_subseq_weak_tendsto s.hwseq_bdd
  let φ : ℕ → ℕ := hweak.choose
  let u₀ : H₀¹(⊤Ω[N]) := hweak.choose_spec.choose
  have hφ_mono : StrictMono φ := hweak.choose_spec.choose_spec.1
  have hφ_weak : ∀ y : H₀¹(⊤Ω[N]), Tendsto (fun k ↦ ⟪y, s.wseq (φ k)⟫_ℝ) atTop (𝓝 ⟪y, u₀⟫_ℝ) :=
    hweak.choose_spec.choose_spec.2
  have hstr := exists_subseq_strong_ball_and_ae (fun k ↦ s.hwseq_bdd (φ k)) hφ_weak
  let ψ : ℕ → ℕ := hstr.choose
  have hψ_mono : StrictMono ψ := hstr.choose_spec.1
  obtain ⟨y_dual, hy_dual⟩ := weightedInner_eq_inner_dual lam u₀
  have hu_wweak : Tendsto (fun k ↦ weightedInner lam u₀ (s.wseq (φ (ψ k)))) atTop
      (𝓝 (weightedInner lam u₀ u₀)) := by
    simp_rw [hy_dual]
    exact (hφ_weak y_dual).comp hψ_mono.tendsto_atTop
  have hlim := unit_minimizer_of_weak_limit (R₀ := Nat.ceil (√(N : ℝ)))
    hp s.hmQ_pos s.hδpos s.hmQ_le hu_wweak
    (s.hwseq_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    (fun k ↦ s.hwseq_lp (φ (ψ k)))
    (fun k ↦ s.hwseq_ball (φ (ψ k)))
    (hstr.choose_spec.2.1 (Nat.ceil (√(N : ℝ)))) hstr.choose_spec.2.2
  exact nehari_from_unit_minimizer hp hlam s.hmQ_pos s.hmQ_le hlim.1 hlim.2.1 hlim.2.2

end NehariMinimization

end PaperLib.Analysis.PDE

end
