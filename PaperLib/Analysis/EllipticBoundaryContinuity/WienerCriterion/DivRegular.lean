/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.Capacity
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Perron.Regular
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import PaperLib.Analysis.EllipticBoundaryContinuity.Barrier
import TauCeti.Analysis.Sobolev.W1p.Morrey
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Divergence-Form Regular Boundary Points and Sharpness Witnesses (under standard Lean axioms)

This module defines variational boundary regularity (`TauCeti.PDE.IsDivRegularBoundaryPoint`) for
second-order divergence-form operators $-\mathrm{div}(a \nabla \cdot)$ with measurable matrix
coefficients on open subsets of $\mathbb{R}^\iota$, and establishes (under standard Lean axioms)
regularity witnesses
and hypothesis-sharpness counterexamples.

In particular, we prove that every boundary point of an open ball in dimension $n = 1$ is regular
for every coefficient matrix field $a$ (via Morrey's continuous embedding on
$W^{1,2}(\mathbb{R}^1)$), that the origin fails divergence-form boundary regularity on the
punctured unit ball $B_1(0) \setminus \{0\}$ in every dimension $n \ge 3$ (via smooth radial
cutoff approximation in $W_0^{1,2}$), that no interior point of an open set can be a regular
boundary point, and the dimensional separation witness contrasting $n = 1$ and $n = 3$ on
$B_1(0) \setminus \{0\}$.

## Main declarations

* `TauCeti.PDE.IsDivRegularBoundaryPoint`: variational boundary regularity for
  $-\mathrm{div}(a \nabla \cdot)$ at $x_0$ via the $\mu$-precise representative of weak solutions.
* `TauCeti.PDE.isDivRegularBoundaryPoint_def`, `TauCeti.PDE.isDivRegularBoundaryPoint_iff`:
  unfolding API for `IsDivRegularBoundaryPoint`.
* `TauCeti.PDE.isDivRegularBoundaryPoint_ball_dim1`: proved under standard Lean axioms, 1D ball
  regularity witness.
* `TauCeti.PDE.not_isDivRegularBoundaryPoint_puncturedBall`: proved under standard Lean axioms,
  punctured-ball irregularity
  counterexample in dimensions $|\iota| \ge 3$.
* `TauCeti.PDE.not_isDivRegularBoundaryPoint_of_mem`: proved under standard Lean axioms,
  interior-point non-regularity
  counterexample.
* `TauCeti.PDE.exists_puncturedBall_dim1_isBarrier_and_dim3_not_hasWienerConditionAt`: proved in
  standard Lean axioms, dimensional separation witness contrasting $n = 1$ and $n = 3$ on the
  punctured unit ball.

## References

* W. Littman, G. Stampacchia, H. F. Weinberger, *Regular points for elliptic equations with
  discontinuous coefficients*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 43--77.
* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier (Grenoble) 15 (1965), 189--258.
* Karina Gulyaeva, Sergei Kalmykov, Elena Prilepkina, *Extremal decomposition problems in the
  Euclidean space*, arXiv:1511.01662 (2015) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal Topology

namespace TauCeti.PDE

section DivRegularDef

/-- A point $x_0$ is a **regular boundary point** for the divergence-form operator
$-\mathrm{div}(a \nabla \cdot)$ on an open set $\Omega \subseteq \mathbb{R}^\iota$ if for every
continuous boundary datum $g \in C(\mathbb{R}^\iota)$ whose restriction to $\Omega$ belongs to
$W^{1,2}(\Omega, \mu)$ (`gw`), every weak $a$-harmonic solution $u \in W^{1,2}(\Omega, \mu)$ with
boundary trace $u - g_w \in W_0^{1,2}(\Omega, \mu)$ satisfies
$\lim_{x \to x_0,\, x \in \Omega} u^*(x) = g(x_0)$, where $u^*$ is the $\mu$-precise
representative of $u$. -/
@[expose]
def IsDivRegularBoundaryPoint
    {ι : Type*} [Fintype ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Prop :=
  ∀ (g : EuclideanSpace ℝ ι → ℝ) (gw : W1p mu Omega 2),
    Continuous g →
    (g =ᵐ[mu.restrict Omega] W1p.value gw) →
    ∀ u : W1p mu Omega 2,
      u - gw ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2,
        energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      Tendsto (TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u))
        (𝓝[Omega] x₀) (𝓝 (g x₀))

/-- Unfolding equation for `TauCeti.PDE.IsDivRegularBoundaryPoint`. -/
theorem isDivRegularBoundaryPoint_def
    {ι : Type*} [Fintype ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    IsDivRegularBoundaryPoint mu Omega a x₀ =
      (∀ (g : EuclideanSpace ℝ ι → ℝ) (gw : W1p mu Omega 2),
        Continuous g →
        (g =ᵐ[mu.restrict Omega] W1p.value gw) →
        ∀ u : W1p mu Omega 2,
          u - gw ∈ w1p0Submodule mu Omega 2 →
          (∀ v : W1p0 mu Omega 2,
            energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
          Tendsto (TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u))
            (𝓝[Omega] x₀) (𝓝 (g x₀))) := rfl

/-- Characterization of `TauCeti.PDE.IsDivRegularBoundaryPoint` via convergence of the
$\mu$-precise representative along $\mathcal{N}[\Omega](x_0)$. -/
theorem isDivRegularBoundaryPoint_iff
    {ι : Type*} [Fintype ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    IsDivRegularBoundaryPoint mu Omega a x₀ ↔
      ∀ (g : EuclideanSpace ℝ ι → ℝ) (gw : W1p mu Omega 2),
        Continuous g →
        (g =ᵐ[mu.restrict Omega] W1p.value gw) →
        ∀ u : W1p mu Omega 2,
          u - gw ∈ w1p0Submodule mu Omega 2 →
          (∀ v : W1p0 mu Omega 2,
            energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
          Tendsto (TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u))
            (𝓝[Omega] x₀) (𝓝 (g x₀)) := Iff.rfl

/-- **Base-Case (under standard Lean axioms) Witness 2 (Dimension 1)**: every boundary point $x_0
  \in
\partial B_R(c_0)$
of an open ball in $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) is a regular boundary point for
$-\mathrm{div}(a \nabla \cdot)$ for EVERY coefficient field $a$ and every additive Haar measure
$\mu$. -/
theorem isDivRegularBoundaryPoint_ball_dim1
    (mu : Measure (EuclideanSpace ℝ (Fin 1))) [mu.IsAddHaarMeasure]
    (a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 1)) {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ frontier (ball c₀ R)) :
    IsDivRegularBoundaryPoint mu ⟨ball c₀ R, isOpen_ball⟩ a x₀ := by
  intro g gw hg_cont hgw_ae u hu_trace _
  let Omega : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball c₀ R, isOpen_ball⟩
  let w0 : W1p0 mu Omega 2 := ⟨u - gw, hu_trace⟩
  let W : W1p mu ⊤ 2 := (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) w0 : W1p mu ⊤ 2)
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have h12 : (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ≥0) < (2 : ℝ≥0) := by
    simp [finrank_euclideanSpace]
  let m : EuclideanSpace ℝ (Fin 1) → ℝ := W1p.morreyRepresentative (p := (2 : ℝ≥0)) W h12
  have hm_cont : Continuous m := W1p.continuous_morreyRepresentative W h12
  have hm_ae : (W1p.value W : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[mu] m :=
    W1p.value_ae_eq_morreyRepresentative W h12
  have hm_zero_compl : m =ᵐ[mu.restrict (Omega : Set _)ᶜ] (0 : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    have h0 := W1p0.value_extendByZeroL_ae_eq_zero_compl w0
    rw [EventuallyEq, ae_restrict_iff' Omega.isOpen.isClosed_compl.measurableSet]
    filter_upwards [hm_ae, h0] with x hx1 hx2 hxc
    exact hx1.symm.trans (hx2 hxc)
  have hm_ext : ∀ y ∈ (closedBall c₀ R)ᶜ, m y = 0 := by
    intro y hy
    by_contra hne
    have hopen_ext : IsOpen (closedBall c₀ R)ᶜ := isClosed_closedBall.isOpen_compl
    have hopen_nz : IsOpen {z | m z ≠ 0} := isOpen_ne_fun hm_cont continuous_const
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hopen_ext.mem_nhds hy) (hopen_nz.mem_nhds hne))
    have hball_compl : ball y δ ⊆ (Omega : Set _)ᶜ :=
      fun z hz ↦ compl_subset_compl.2 ball_subset_closedBall (hδ_sub hz).1
    have hae_ball : ∀ᵐ z ∂mu.restrict (ball y δ), m z = 0 :=
      ae_restrict_of_ae_restrict_of_subset hball_compl hm_zero_compl
    have hneBot : (ae (mu.restrict (ball y δ))).NeBot :=
      ae_restrict_neBot.mpr (measure_ball_pos mu y hδ).ne'
    obtain ⟨z, hz0, hzball⟩ := (hae_ball.and (ae_restrict_mem isOpen_ball.measurableSet)).exists
    exact (hδ_sub hzball).2 hz0
  have hx₀_sphere : dist x₀ c₀ = R := by
    have hfr : frontier (ball c₀ R) ⊆ sphere c₀ R := by
      intro y hy
      have hfeq : frontier (ball c₀ R) = closure (ball c₀ R) \ ball c₀ R :=
        isOpen_ball.frontier_eq
      exact mem_sphere.mpr (le_antisymm
        (mem_closedBall.mp (closure_ball_subset_closedBall (frontier_subset_closure hy)))
        (not_lt.mp fun hlt ↦ (hfeq ▸ hy).2 hlt))
    exact mem_sphere.mp (hfr hx₀)
  have hm_x₀ : m x₀ = 0 := by
    have hx₀_cl : x₀ ∈ closure (closedBall c₀ R)ᶜ := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := ε / (2 * R)
      have ht : 0 < t := by positivity
      refine ⟨x₀ + t • (x₀ - c₀), ?_, ?_⟩
      · rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm,
          show x₀ + t • (x₀ - c₀) - c₀ = (1 + t) • (x₀ - c₀) by module,
          norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, hx₀_sphere]
        nlinarith
      · rw [dist_eq_norm, show x₀ - (x₀ + t • (x₀ - c₀)) = -(t • (x₀ - c₀)) by module,
          norm_neg, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm, hx₀_sphere]
        dsimp only [t]
        field_simp [hR.ne']
        linarith
    have hlim_zero : Tendsto m (𝓝[(closedBall c₀ R)ᶜ] x₀) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hm_ext y hy).symm)
    have : (𝓝[(closedBall c₀ R)ᶜ] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx₀_cl
    exact tendsto_nhds_unique (hm_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim_zero
  have hu_ae : (W1p.value u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ g x + m x := by
    have hW_res : (W1p.value W : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[mu.restrict Omega]
        W1p.value (u - gw) := by
      have h1 := W1p.value_restrictL_ae (le_top : Omega ≤ ⊤) W
      have h2 : W1p.restrictL (le_top : Omega ≤ ⊤) W = (u - gw : W1p mu Omega 2) := by
        simpa [W, w0] using W1p0.restrictL_extendByZeroL (le_top : Omega ≤ ⊤) w0
      simpa [h2] using h1.symm
    have hm_res : (W1p.value (u - gw) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[mu.restrict Omega] m :=
      hW_res.symm.trans (ae_restrict_of_ae hm_ae)
    have hsub_val : (W1p.value (u - gw) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[mu.restrict Omega]
        fun x ↦ W1p.value u x - W1p.value gw x :=
      W1p.value_sub_ae u gw
    filter_upwards [hgw_ae, hm_res, hsub_val] with x hgx hmx hux
    linarith
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  have hint_u : IntegrableOn (W1p.value u) (Omega : Set (EuclideanSpace ℝ (Fin 1))) mu :=
    (Lp.memLp (W1p.value u)).integrable one_le_two
  have hpr_eq : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 1))),
      TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u) x = g x + m x := fun x hx ↦
    TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt
      (Omega.isOpen.mem_nhds hx) ⟨_, Omega.isOpen.mem_nhds hx, hint_u⟩ hu_ae
      (hg_cont.add hm_cont).continuousAt
  have htend : Tendsto (fun x ↦ g x + m x) (𝓝[Omega] x₀) (𝓝 (g x₀)) := by
    have h1 : Tendsto g (𝓝[Omega] x₀) (𝓝 (g x₀)) :=
      hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto m (𝓝[Omega] x₀) (𝓝 0) :=
      hm_x₀ ▸ hm_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [add_zero] using h1.add h2
  exact htend.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hpr_eq x hx).symm)

/-- Support containment for the radial cutoff difference `x ↦ φ x - η₀ (r⁻¹ • x)` inside the
punctured unit ball `B_1(0) \ {0}`. -/
private lemma punctured_bump_cutoff_tsupport
    {ι : Type*} [Fintype ι]
    (φ η₀ : ContDiffBump (0 : EuclideanSpace ℝ ι))
    (hφ_in : φ.rIn = 1 / 4) (hφ_out : φ.rOut = 1 / 2)
    (hη_in : η₀.rIn = 1 / 2) (hη_out : η₀.rOut = 1)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 4) :
    tsupport (fun x : EuclideanSpace ℝ ι ↦ φ x - η₀ (r⁻¹ • x)) ⊆
      ball (0 : EuclideanSpace ℝ ι) 1 \ {0} := by
  let E := EuclideanSpace ℝ ι
  let g : E → ℝ := fun x ↦ φ x - η₀ (r⁻¹ • x)
  have hsub : Function.support g ⊆ closedBall (0 : E) (1 / 2) \ ball (0 : E) (r / 2) := by
    intro x hx
    rw [Function.mem_support] at hx
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hφ0 : φ x = 0 := by
        rw [← hφ_out, ← φ.tsupport_eq] at hnot
        exact image_eq_zero_of_notMem_tsupport hnot
      have hη0 : η₀ (r⁻¹ • x) = 0 := by
        have hnorm_gt : 1 / 2 < ‖x‖ := by simpa [mem_closedBall_zero_iff, not_le] using hnot
        have hgt1 : 1 < ‖r⁻¹ • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), inv_mul_eq_div,
            one_lt_div hr_pos]
          linarith
        have hnot_supp : r⁻¹ • x ∉ tsupport (η₀ : E → ℝ) := by
          rw [η₀.tsupport_eq, hη_out, mem_closedBall_zero_iff, not_le]
          exact hgt1
        exact image_eq_zero_of_notMem_tsupport (f := (η₀ : E → ℝ)) hnot_supp
      exact hx (by simp [g, hφ0, hη0])
    · intro hx_ball
      have hnorm_lt : ‖x‖ < r / 2 := by simpa [mem_ball_zero_iff] using hx_ball
      have hφ1 : φ x = 1 :=
        φ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, hφ_in]; linarith)
      have hη1 : η₀ (r⁻¹ • x) = 1 :=
        η₀.one_of_mem_closedBall (by
          rw [mem_closedBall_zero_iff, hη_in, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), inv_mul_le_iff₀ hr_pos]
          linarith)
      exact hx (by simp [g, hφ1, hη1])
  have hcl : IsClosed (closedBall (0 : E) (1 / 2) \ ball (0 : E) (r / 2)) :=
    isClosed_closedBall.sdiff isOpen_ball
  refine (closure_minimal hsub hcl).trans ?_
  rintro x ⟨hx1, hx2⟩
  refine ⟨closedBall_subset_ball (by norm_num) hx1, ?_⟩
  intro h0
  exact hx2 (h0 ▸ mem_ball_self (half_pos hr_pos))

/-- Smooth radial cutoff approximation on the punctured ball in dimension $|\iota| \ge 3$:
a bump $\varphi \in C_c^\infty(B_1(0))$ identically $1$ on $\overline{B}_{1/4}(0)$ belongs to
$W_0^{1,2}(B_1(0) \setminus \{0\}, \mu)$ upon restriction. -/
private lemma punctured_bump_restrict_mem_w1p0
    {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι)
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : EuclideanSpace ℝ ι)) (hφ_in : φ.rIn = 1 / 4) (hφ_out : φ.rOut = 1 / 2)
    (gw : W1p mu ⟨ball (0 : EuclideanSpace ℝ ι) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩ 2)
    (hgw_val : W1p.value gw =ᵐ[mu.restrict (ball (0 : EuclideanSpace ℝ ι) 1 \ {0})]
      (φ : EuclideanSpace ℝ ι → ℝ))
    (hgw_grad : W1p.gradient gw =ᵐ[mu.restrict (ball (0 : EuclideanSpace ℝ ι) 1 \ {0})]
      ∇ (φ : EuclideanSpace ℝ ι → ℝ)) :
    gw ∈ w1p0Submodule mu
      ⟨ball (0 : EuclideanSpace ℝ ι) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩ 2 := by
  let E := EuclideanSpace ℝ ι
  let Omega : Opens E := ⟨ball (0 : E) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  let η₀ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  rw [← SetLike.mem_coe, coe_w1p0Submodule, Metric.mem_closure_iff]
  intro ε hε
  have hη_grad_cont : Continuous (fun y : E ↦ ‖∇ (η₀ : E → ℝ) y‖ ^ 2) :=
    ((η₀.contDiff (n := 1)).continuous_gradient one_ne_zero).norm.pow 2
  have hη_grad_cpt : HasCompactSupport (fun y : E ↦ ‖∇ (η₀ : E → ℝ) y‖ ^ 2) := by
    have hsub : (fun y : E ↦ ‖∇ (η₀ : E → ℝ) y‖ ^ 2) =
        fun y : E ↦ ‖fderiv ℝ (η₀ : E → ℝ) y‖ ^ 2 :=
      funext fun y ↦ by rw [norm_gradient_eq_norm_fderiv]
    rw [hsub]
    exact (η₀.hasCompactSupport.fderiv ℝ).norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  set I₀ : ℝ := ∫ y, (η₀ y) ^ 2 ∂mu
  set I₁ : ℝ := ∫ y, ‖∇ (η₀ : E → ℝ) y‖ ^ 2 ∂mu
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ sq_nonneg _
  set M : ℝ := I₀ + I₁ + 1
  have hM_pos : 0 < M := by positivity
  set r : ℝ := min (1 / 4) (ε ^ 2 / (2 * M))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le_quarter : r ≤ 1 / 4 := min_le_left _ _
  have hr_le_one : r ≤ 1 := hr_le_quarter.trans (by norm_num)
  let ηr : E → ℝ := fun x ↦ η₀ (r⁻¹ • x)
  let T : E ≃ₜ E := Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr_pos.ne'))
  have hηr_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ηr :=
    η₀.contDiff.comp (ContDiff.const_smul r⁻¹ contDiff_id)
  have hηr_cpt : HasCompactSupport ηr := η₀.hasCompactSupport.comp_homeomorph T
  let g : E → ℝ := fun x ↦ φ x - ηr x
  have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := φ.contDiff.sub hηr_smooth
  have hg_cpt : HasCompactSupport g := φ.hasCompactSupport.sub hηr_cpt
  have hg_supp : tsupport g ⊆ (Omega : Set E) :=
    punctured_bump_cutoff_tsupport φ η₀ hφ_in hφ_out rfl rfl hr_pos hr_le_quarter
  let ψ : 𝓓(Omega, ℝ) := ⟨g, hg_smooth, hg_cpt, hg_supp⟩
  refine ⟨W1p.ofTestFunctionₗ mu Omega 2 ψ, ⟨ψ, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hval_sq : ‖W1p.value (W1p.ofTestFunctionₗ mu Omega 2 ψ - gw)‖ ^ 2 ≤
      r ^ Fintype.card ι * I₀ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae_v : (fun x ↦ ‖W1p.value (W1p.ofTestFunctionₗ mu Omega 2 ψ - gw) x‖ ^ 2) =ᵐ[
        mu.restrict Omega] (fun x ↦ (ηr x) ^ 2) := by
      filter_upwards [W1p.value_sub_ae (W1p.ofTestFunctionₗ mu Omega 2 ψ) gw,
        W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) ψ,
        hgw_val] with x hsub hψ hφx
      rw [hsub, Pi.sub_apply, hψ, hφx]
      change ‖(φ x - ηr x) - φ x‖ ^ 2 = (ηr x) ^ 2
      rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae_v]
    have hηr_sq_int : Integrable (fun x : E ↦ (ηr x) ^ 2) mu :=
      ((continuous_pow 2).comp hηr_smooth.continuous).integrable_of_hasCompactSupport
        (hηr_cpt.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
    calc ∫ x in Omega, (ηr x) ^ 2 ∂mu
        ≤ ∫ x, (ηr x) ^ 2 ∂mu :=
          setIntegral_le_integral hηr_sq_int (.of_forall fun _ ↦ sq_nonneg _)
      _ = r ^ Fintype.card ι * I₀ := by
          change ∫ x : E, (η₀ (r⁻¹ • x)) ^ 2 ∂mu = r ^ Fintype.card ι * I₀
          rw [Measure.integral_comp_smul mu (fun y : E ↦ (η₀ y) ^ 2) r⁻¹,
            smul_eq_mul, finrank_euclideanSpace, inv_pow, inv_inv, abs_of_pos (pow_pos hr_pos _)]
  have hgrad_sq : ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ - gw)‖ ^ 2 ≤
      r ^ (Fintype.card ι - 2) * I₁ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hgrad_ηr : ∀ x : E, ‖∇ ηr x‖ = r⁻¹ * ‖∇ (η₀ : E → ℝ) (r⁻¹ • x)‖ := fun x ↦ by
      rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv]
      have h1 : HasFDerivAt (fun y : E ↦ r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul r⁻¹
      have h2 : HasFDerivAt (η₀ : E → ℝ) (fderiv ℝ (η₀ : E → ℝ) (r⁻¹ • x)) (r⁻¹ • x) :=
        (η₀.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasFDerivAt
      change ‖fderiv ℝ ((η₀ : E → ℝ) ∘ fun y : E ↦ r⁻¹ • y) x‖ = _
      rw [(h2.comp x h1).fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
    have hae_g : (fun x ↦ ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ - gw) x‖ ^ 2) =ᵐ[
        mu.restrict Omega] (fun x ↦ (r⁻¹) ^ 2 * ‖∇ (η₀ : E → ℝ) (r⁻¹ • x)‖ ^ 2) := by
      have hψg : W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ) =ᵐ[mu.restrict Omega] ∇ g := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ
      have hsubg : ⇑(W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ - gw)) =ᵐ[mu.restrict Omega]
          ⇑(W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ)) - ⇑(W1p.gradient gw) :=
        W1p.gradient_sub_ae (W1p.ofTestFunctionₗ mu Omega 2 ψ) gw
      filter_upwards [hsubg, hψg, hgw_grad] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      have hgd : ∇ g x - ∇ (φ : E → ℝ) x = -∇ ηr x := by
        have hφd : DifferentiableAt ℝ (φ : E → ℝ) x :=
          (φ.contDiff (n := 1)).differentiable one_ne_zero x
        have hηd : DifferentiableAt ℝ ηr x :=
          (hηr_smooth.of_le (by simp)).differentiable one_ne_zero x
        rw [show g = (φ : E → ℝ) - ηr from rfl, gradient_sub hφd hηd, sub_sub_cancel_left]
      rw [hgd, norm_neg, hgrad_ηr x, mul_pow]
    rw [integral_congr_ae hae_g]
    have hcont_T : Continuous (fun x : E ↦ ‖∇ (η₀ : E → ℝ) (T x)‖ ^ 2) :=
      hη_grad_cont.comp T.continuous
    have hint_T : Integrable (fun x : E ↦ ‖∇ (η₀ : E → ℝ) (T x)‖ ^ 2) mu :=
      hcont_T.integrable_of_hasCompactSupport (hη_grad_cpt.comp_homeomorph T)
    have hint_g : Integrable (fun x : E ↦ (r⁻¹) ^ 2 * ‖∇ (η₀ : E → ℝ) (r⁻¹ • x)‖ ^ 2) mu := by
      have hTeq : ∀ x : E, T x = r⁻¹ • x := fun _ ↦ rfl
      simpa only [hTeq] using hint_T.const_mul ((r⁻¹) ^ 2)
    calc ∫ x in Omega, (r⁻¹) ^ 2 * ‖∇ (η₀ : E → ℝ) (r⁻¹ • x)‖ ^ 2 ∂mu
        ≤ ∫ x, (r⁻¹) ^ 2 * ‖∇ (η₀ : E → ℝ) (r⁻¹ • x)‖ ^ 2 ∂mu :=
          setIntegral_le_integral hint_g (.of_forall fun _ ↦ by positivity)
      _ = (r⁻¹) ^ 2 * (r ^ Fintype.card ι * I₁) := by
          rw [integral_const_mul,
            Measure.integral_comp_smul mu (fun y : E ↦ ‖∇ (η₀ : E → ℝ) y‖ ^ 2) r⁻¹,
            smul_eq_mul, finrank_euclideanSpace, inv_pow, inv_pow, inv_inv,
            abs_of_pos (pow_pos hr_pos _)]
      _ = r ^ (Fintype.card ι - 2) * I₁ := by
          have hsplit : r ^ Fintype.card ι = r ^ (Fintype.card ι - 2) * r ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hsplit]
          field_simp [hr_pos.ne']
  have hpow_n : r ^ Fintype.card ι ≤ r :=
    (pow_le_pow_of_le_one hr_pos.le hr_le_one (by omega : 1 ≤ Fintype.card ι)).trans_eq
      (pow_one r)
  have hpow_n2 : r ^ (Fintype.card ι - 2) ≤ r :=
    (pow_le_pow_of_le_one hr_pos.le hr_le_one (by omega : 1 ≤ Fintype.card ι - 2)).trans_eq
      (pow_one r)
  have hnorm_sq : ‖W1p.ofTestFunctionₗ mu Omega 2 ψ - gw‖ ^ 2 < ε ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    calc ‖W1p.value (W1p.ofTestFunctionₗ mu Omega 2 ψ - gw)‖ ^ 2 +
            ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ - gw)‖ ^ 2
        ≤ r ^ Fintype.card ι * I₀ + r ^ (Fintype.card ι - 2) * I₁ := add_le_add hval_sq hgrad_sq
      _ ≤ r * I₀ + r * I₁ :=
          add_le_add (mul_le_mul_of_nonneg_right hpow_n hI₀_nn)
            (mul_le_mul_of_nonneg_right hpow_n2 hI₁_nn)
      _ ≤ M * r := by dsimp only [M]; nlinarith
      _ ≤ M * (ε ^ 2 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = ε ^ 2 / 2 := by field_simp [hM_pos.ne']
      _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
  nlinarith [norm_nonneg (W1p.ofTestFunctionₗ mu Omega 2 ψ - gw)]

private lemma preciseRepresentative_value_zero_eq_zero
    {ι : Type*} [Fintype ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))) :
    TauCeti.MeasureTheory.preciseRepresentative mu
      (W1p.value (0 : W1p mu Omega 2)) x = 0 := by
  let E := EuclideanSpace ℝ ι
  obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Omega.isOpen x hx
  have hval0 : (W1p.value (0 : W1p mu Omega 2) : E → ℝ) =ᵐ[mu.restrict (ball x δ)]
      (0 : E → ℝ) := by
    have h0 : W1p.value (0 : W1p mu Omega 2) = 0 := by
      simp
    rw [h0]
    exact ae_restrict_of_ae_restrict_of_subset hBδ (Lp.coeFn_zero ℝ 2 (mu.restrict Omega))
  have : IsFiniteMeasure (mu.restrict (ball x δ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint0 : IntegrableOn (W1p.value (0 : W1p mu Omega 2)) (ball x δ) mu :=
    ((Lp.memLp _).mono_measure (Measure.restrict_mono hBδ le_rfl)).integrable one_le_two
  exact TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt
    (ball_mem_nhds x hδ) ⟨_, ball_mem_nhds x hδ, hint0⟩ hval0 continuous_const.continuousAt

/-- **Hypothesis (under standard Lean axioms)-Sharpness Counterexample 2 (Punctured Ball in $n \ge
3$)**: on the
punctured ball $\Omega = B_1(0) \setminus \{0\} \subseteq \mathbb{R}^\iota$ ($|\iota| \ge 3$),
the origin $0 \in \partial\Omega$ fails `IsDivRegularBoundaryPoint` for EVERY coefficient matrix
field $a$ and EVERY additive Haar measure $\mu$. -/
theorem not_isDivRegularBoundaryPoint_puncturedBall
    {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι)
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    ¬ IsDivRegularBoundaryPoint mu
      ⟨ball (0 : EuclideanSpace ℝ ι) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩ a 0 := by
  intro hreg
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let E := EuclideanSpace ℝ ι
  let Omega : Opens E := ⟨ball (0 : E) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  let B1 : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  let φ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hφ_supp : tsupport (φ : E → ℝ) ⊆ ball (0 : E) 1 :=
    φ.tsupport_eq.symm ▸ closedBall_subset_ball (by norm_num)
  let φB : 𝓓(B1, ℝ) := ⟨(φ : E → ℝ), φ.contDiff, φ.hasCompactSupport, hφ_supp⟩
  have hOmega_le : Omega ≤ B1 := sdiff_subset
  let gw : W1p mu Omega 2 := W1p.restrictL hOmega_le (W1p.ofTestFunctionₗ mu B1 2 φB)
  have hgw_val : W1p.value gw =ᵐ[mu.restrict Omega] (φ : E → ℝ) := by
    have h1 := W1p.value_restrictL_ae hOmega_le (W1p.ofTestFunctionₗ mu B1 2 φB)
    have h2 := W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B1) (p := 2) φB
    exact h1.trans (ae_restrict_of_ae_restrict_of_subset hOmega_le h2)
  have hgw_grad : W1p.gradient gw =ᵐ[mu.restrict Omega] ∇ (φ : E → ℝ) := by
    have h1 := W1p.gradient_restrictL_ae hOmega_le (W1p.ofTestFunctionₗ mu B1 2 φB)
    have h2 : W1p.gradient (W1p.ofTestFunctionₗ mu B1 2 φB) =ᵐ[mu.restrict B1]
        ∇ (φ : E → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := mu) 2 φB
    exact h1.trans (ae_restrict_of_ae_restrict_of_subset hOmega_le h2)
  have hgw_mem : gw ∈ w1p0Submodule mu Omega 2 :=
    punctured_bump_restrict_mem_w1p0 hcard mu φ rfl rfl gw hgw_val hgw_grad
  have hzero_trace : (0 : W1p mu Omega 2) - gw ∈ w1p0Submodule mu Omega 2 := by
    rw [zero_sub]
    exact (w1p0Submodule mu Omega 2).neg_mem hgw_mem
  have hzero_sol : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (0 : W1p mu Omega 2) (v : W1p mu Omega 2) = 0 := fun v ↦
    energyFormH1_zero_left a 0 0 (v : W1p mu Omega 2)
  have htend := hreg (φ : E → ℝ) gw φ.continuous hgw_val.symm 0 hzero_trace hzero_sol
  have htend0 : Tendsto (TauCeti.MeasureTheory.preciseRepresentative mu
      (W1p.value (0 : W1p mu Omega 2))) (𝓝[Omega] (0 : E)) (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦
        (preciseRepresentative_value_zero_eq_zero mu Omega hx).symm)
  have h0_cl : (0 : E) ∈ closure (Omega : Set E) :=
    frontier_subset_closure (zero_mem_frontier_ball_diff_singleton (F := E))
  have : (𝓝[(Omega : Set E)] (0 : E)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_cl
  have h01 : (0 : ℝ) = φ 0 := tendsto_nhds_unique htend0 htend
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  linarith

/-- **Hypothesis (under standard Lean axioms)-Sharpness Counterexample 3 (Necessity of $x_0 \in
\partial\Omega$)**:
no interior point $x_0 \in \Omega$ of an open set $\Omega \subseteq \mathbb{R}^\iota$ can satisfy
`IsDivRegularBoundaryPoint` for any coefficient matrix field $a$ and any additive Haar measure
$\mu$. -/
theorem not_isDivRegularBoundaryPoint_of_mem
    {ι : Type*} [Fintype ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ (Omega : Set (EuclideanSpace ℝ ι))) :
    ¬ IsDivRegularBoundaryPoint mu Omega a x₀ := by
  intro hreg
  let E := EuclideanSpace ℝ ι
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀
  let φ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hφ_supp : tsupport (φ : E → ℝ) ⊆ (Omega : Set E) :=
    (φ.tsupport_eq.symm ▸ closedBall_subset_ball (by dsimp only [φ]; linarith)).trans hBr
  let φT : 𝓓(Omega, ℝ) := ⟨(φ : E → ℝ), φ.contDiff, φ.hasCompactSupport, hφ_supp⟩
  let gw : W1p mu Omega 2 := W1p.ofTestFunctionₗ mu Omega 2 φT
  have hgw_val : (φ : E → ℝ) =ᵐ[mu.restrict Omega] W1p.value gw :=
    (W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) φT).symm
  have hgw_mem : gw ∈ w1p0Submodule mu Omega 2 := by
    rw [← SetLike.mem_coe, coe_w1p0Submodule]
    exact subset_closure ⟨φT, rfl⟩
  have hzero_trace : (0 : W1p mu Omega 2) - gw ∈ w1p0Submodule mu Omega 2 := by
    rw [zero_sub]
    exact (w1p0Submodule mu Omega 2).neg_mem hgw_mem
  have hzero_sol : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (0 : W1p mu Omega 2) (v : W1p mu Omega 2) = 0 := fun v ↦
    energyFormH1_zero_left a 0 0 (v : W1p mu Omega 2)
  have htend := hreg (φ : E → ℝ) gw φ.continuous hgw_val 0 hzero_trace hzero_sol
  have htend0 : Tendsto (TauCeti.MeasureTheory.preciseRepresentative mu
      (W1p.value (0 : W1p mu Omega 2))) (𝓝[Omega] x₀) (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦
        (preciseRepresentative_value_zero_eq_zero mu Omega hx).symm)
  have : (𝓝[(Omega : Set E)] x₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx₀)
  have h01 : (0 : ℝ) = φ x₀ := tendsto_nhds_unique htend0 htend
  have hφ0 : φ x₀ = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  linarith

/-- **standard Lean axioms Dimensional Sharpness Witness**: on the punctured unit ball $B_1(0)
\setminus \{0\}$,
dimension $n = 1$ admits a Laplacian Perron barrier at $0$, whereas dimension $n = 3$ simultaneously
fails Wiener's capacity divergence condition, Perron barrier existence, and divergence-form boundary
regularity for every coefficient matrix field $a$. -/
theorem exists_puncturedBall_dim1_isBarrier_and_dim3_not_hasWienerConditionAt
    (mu₃ : Measure (EuclideanSpace ℝ (Fin 3))) [mu₃.IsAddHaarMeasure]
    (a₃ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    (∃ w, TauCeti.IsBarrier (ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0}) 0 w) ∧
      ¬ HasWienerConditionAt mu₃ (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}) 0 ∧
      (¬ ∃ w, TauCeti.IsBarrier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}) 0 w) ∧
      ¬ IsDivRegularBoundaryPoint mu₃
        ⟨ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩ a₃ 0 :=
  ⟨(exists_isBarrier_punctured_ball_iff (n := 1) 0 one_pos).2 le_rfl,
    not_hasWienerConditionAt_puncturedBall mu₃ (by simp) 0 one_pos,
    not_exists_isBarrier_punctured_ball (n := 3) (by decide) 0 one_pos,
    not_isDivRegularBoundaryPoint_puncturedBall (by simp) mu₃ a₃⟩

end DivRegularDef

end TauCeti.PDE

end
