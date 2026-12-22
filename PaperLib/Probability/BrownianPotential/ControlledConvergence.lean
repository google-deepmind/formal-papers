module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# Cornea's Controlled Boundary Convergence and Harmonic Dirichlet Uniqueness

This module develops A. Cornea's filter-theoretic calculus of controlled boundary convergence
$h \xrightarrow{k} f$ on open domains and establishes uniqueness for the Dirichlet problem with
extended-real discontinuous boundary data under lower-semicontinuous superharmonic control
functions, proved under standard Lean axioms.

## Main declarations

* `Filter.TendstoControlled`: Cornea's controlled boundary convergence $h \xrightarrow{k} f$ on a
  set $D \subseteq X$ with nonnegative control $k$ and extended-real boundary data
  $f \colon X \to \mathrm{EReal}$.
* `Filter.eventually_le_iff_limsup_lt_top`: equivalence between eventual upper boundedness of $k$
  along $\mathcal{N}_A(y)$ and $\limsup_{A \ni x \to y} (k(x) : \mathrm{EReal}) < \top$.
* `Filter.TendstoControlled.tendsto_sub_div_one_add`: global damped ratio limit
  $\lim_{D \ni x \to y} \frac{h(x) - f(y)}{1 + k(x)} = 0$ on first-countable $T_1$ spaces.
* `Filter.TendstoControlled.sub_self_zero`: difference cancellation
  $h_1 - h_2 \xrightarrow{k_1 + k_2} 0$ for arbitrary extended-real boundary data
  $f \colon X \to \mathrm{EReal}$.
* `Filter.TendstoControlled.linear_combination`, `Filter.TendstoControlled.mono_control`,
  `Filter.TendstoControlled.add_zero_limit`: linearity, affine control domination, and stability
  under boundary-vanishing perturbations.
* `Filter.tendstoControlled_iff_tendsto_nhdsWithin_of_bddAbove` and
  `Filter.continuousOn_frontier_of_tendsto_nhdsWithin`: equivalence with classical boundary
  convergence for bounded controls and automatic continuity of classical boundary traces.
* `Filter.tendstoControlled_of_monotone_series`: Cornea's monotone series-control convergence
  theorem for nondecreasing sequences with summable remainder majorant.
* `InnerProductSpace.IsSuperharmonicOn` and `InnerProductSpace.IsResolutiveControlled`:
  lower-semicontinuous locally integrable superharmonic functions on inner product spaces, convex
  cone closure, inclusion of harmonic and continuous superharmonic functions, and resolutive
  boundary data.
* `InnerProductSpace.HarmonicOnNhd.eqOn_zero_of_tendstoControlled` and
  `InnerProductSpace.HarmonicOnNhd.eqOn_of_tendstoControlled`: uniqueness of harmonic solutions to
  the Dirichlet problem under superharmonic-controlled boundary convergence on bounded open sets.

## References

* Lucian Beznea, Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
  general boundary data*, arXiv:2312.00126 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Filter

open Set Topology

section GeneralTopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- Cornea's controlled boundary convergence $h \xrightarrow{k} f$ on a domain $D \subseteq X$:
the control function $k$ is nonnegative on $D$, and for every subset $A \subseteq D$ and every
boundary cluster point $y \in \mathrm{frontier}\,D \cap \mathrm{closure}\,A$:
1. if $k$ is eventually bounded above along $\mathcal{N}_A(y)$, then $f(y)$ is finite
   ($f(y) \neq \bot$ and $f(y) \neq \top$) and $\lim_{A \ni x \to y} h(x) = (f(y)).\mathrm{toReal}$;
2. if $\lim_{A \ni x \to y} k(x) = +\infty$, then $\lim_{A \ni x \to y} \frac{h(x)}{1 + k(x)} = 0$.

Reference: A. Cornea, *Controlled convergence in harmonic spaces*, 1998, Section 1. -/
def TendstoControlled (D : Set X) (h k : X → ℝ) (f : X → EReal) : Prop :=
  (∀ x ∈ D, 0 ≤ k x) ∧
    ∀ A : Set X, A ⊆ D → ∀ y ∈ frontier D ∩ closure A,
      ((∃ M : ℝ, ∀ᶠ x in 𝓝[A] y, k x ≤ M) →
        f y ≠ ⊥ ∧ f y ≠ ⊤ ∧ Tendsto h (𝓝[A] y) (𝓝 (f y).toReal)) ∧
      (Tendsto k (𝓝[A] y) atTop →
        Tendsto (fun x ↦ h x / (1 + k x)) (𝓝[A] y) (𝓝 0))

/-- Explicit definitional unfolding of `Filter.TendstoControlled`. -/
theorem tendstoControlled_def (D : Set X) (h k : X → ℝ) (f : X → EReal) :
    TendstoControlled D h k f =
      ((∀ x ∈ D, 0 ≤ k x) ∧
        ∀ A : Set X, A ⊆ D → ∀ y ∈ frontier D ∩ closure A,
          ((∃ M : ℝ, ∀ᶠ x in 𝓝[A] y, k x ≤ M) →
            f y ≠ ⊥ ∧ f y ≠ ⊤ ∧ Tendsto h (𝓝[A] y) (𝓝 (f y).toReal)) ∧
          (Tendsto k (𝓝[A] y) atTop →
            Tendsto (fun x ↦ h x / (1 + k x)) (𝓝[A] y) (𝓝 0))) := by
  rw [TendstoControlled]

/-- Logical characterization of `Filter.TendstoControlled`. -/
@[simp, grind =]
theorem tendstoControlled_iff {D : Set X} {h k : X → ℝ} {f : X → EReal} :
    TendstoControlled D h k f ↔
      (∀ x ∈ D, 0 ≤ k x) ∧
        ∀ A : Set X, A ⊆ D → ∀ y ∈ frontier D ∩ closure A,
          ((∃ M : ℝ, ∀ᶠ x in 𝓝[A] y, k x ≤ M) →
            f y ≠ ⊥ ∧ f y ≠ ⊤ ∧ Tendsto h (𝓝[A] y) (𝓝 (f y).toReal)) ∧
          (Tendsto k (𝓝[A] y) atTop →
            Tendsto (fun x ↦ h x / (1 + k x)) (𝓝[A] y) (𝓝 0)) := by
  rw [tendstoControlled_def]

/-- For a function $k$ that is nonnegative on $D$ and a subset $A \subseteq D$ clustering at $y$,
eventual upper boundedness of $k$ along $\mathcal{N}_A(y)$ is equivalent to finiteness of
$\limsup_{A \ni x \to y} (k(x) : \mathrm{EReal}) < \top$. -/
theorem eventually_le_iff_limsup_lt_top {D A : Set X} {k : X → ℝ} {y : X}
    (hAD : A ⊆ D) (hyA : y ∈ closure A) (hk : ∀ x ∈ D, 0 ≤ k x) :
    (∃ M : ℝ, ∀ᶠ x in 𝓝[A] y, k x ≤ M) ↔
      Filter.limsup (fun x ↦ (k x : EReal)) (𝓝[A] y) < ⊤ := by
  have hne : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hyA
  constructor
  · rintro ⟨M, hM⟩
    have hle : Filter.limsup (fun x ↦ (k x : EReal)) (𝓝[A] y) ≤ (M : EReal) := by
      refine Filter.limsup_le_of_le ⟨(0 : EReal), ?_⟩ ?_
      · intro b hb
        have h0 : ∀ᶠ x in 𝓝[A] y, (0 : EReal) ≤ (k x : EReal) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact EReal.coe_nonneg.mpr (hk x (hAD hx))
        obtain ⟨x, hx0, hxb⟩ := (h0.and hb).exists
        exact hx0.trans hxb
      · filter_upwards [hM] with x hx
        exact EReal.coe_le_coe_iff.mpr hx
    exact hle.trans_lt (EReal.coe_lt_top M)
  · intro hlt
    rw [Filter.limsup_eq, sInf_lt_iff] at hlt
    obtain ⟨a, ha, hatop⟩ := hlt
    rw [Set.mem_ofPred_eq] at ha
    have habot : a ≠ ⊥ := by
      intro hbot
      rw [hbot] at ha
      have h0 : ∀ᶠ x in 𝓝[A] y, (0 : EReal) ≤ (k x : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact EReal.coe_nonneg.mpr (hk x (hAD hx))
      obtain ⟨x, hx0, hxb⟩ := (h0.and ha).exists
      exact absurd (hx0.trans hxb) (by simp)
    refine ⟨a.toReal, ?_⟩
    filter_upwards [ha] with x hx
    have ha_eq : (a.toReal : EReal) = a := EReal.coe_toReal hatop.ne habot
    exact EReal.coe_le_coe_iff.mp (ha_eq.symm ▸ hx)

/-- Control nonnegativity extracted from `Filter.TendstoControlled`. -/
theorem TendstoControlled.control_nonneg {D : Set X} {h k : X → ℝ} {f : X → EReal}
    (hc : TendstoControlled D h k f) : ∀ x ∈ D, 0 ≤ k x :=
  hc.1

/-- First condition of `Filter.TendstoControlled`: convergence along subsets where $k$ is
eventually bounded above. -/
theorem TendstoControlled.tendsto_of_bddAbove {D A : Set X} {h k : X → ℝ} {f : X → EReal}
    (hc : TendstoControlled D h k f) (hAD : A ⊆ D) {y : X} (hy : y ∈ frontier D ∩ closure A)
    (hbdd : ∃ M : ℝ, ∀ᶠ x in 𝓝[A] y, k x ≤ M) :
    f y ≠ ⊥ ∧ f y ≠ ⊤ ∧ Tendsto h (𝓝[A] y) (𝓝 (f y).toReal) :=
  (hc.2 A hAD y hy).1 hbdd

/-- Second condition of `Filter.TendstoControlled`: damped ratio convergence along subsets where
$k(x) \to +\infty$. -/
theorem TendstoControlled.tendsto_div_of_atTop {D A : Set X} {h k : X → ℝ} {f : X → EReal}
    (hc : TendstoControlled D h k f) (hAD : A ⊆ D) {y : X} (hy : y ∈ frontier D ∩ closure A)
    (htop : Tendsto k (𝓝[A] y) atTop) :
    Tendsto (fun x ↦ h x / (1 + k x)) (𝓝[A] y) (𝓝 0) :=
  (hc.2 A hAD y hy).2 htop

/-- Controlled convergence depends only on the values of $h, k$ on $D$ and of $f$ on
$\mathrm{frontier}\,D$. -/
theorem TendstoControlled.congr {D : Set X} {h₁ h₂ k₁ k₂ : X → ℝ} {f₁ f₂ : X → EReal}
    (hc : TendstoControlled D h₁ k₁ f₁) (hh : EqOn h₁ h₂ D) (hk : EqOn k₁ k₂ D)
    (hf : EqOn f₁ f₂ (frontier D)) :
    TendstoControlled D h₂ k₂ f₂ := by
  refine ⟨fun x hx ↦ hk hx ▸ hc.1 x hx, fun A hAD y hy ↦ ?_⟩
  have hkA : k₁ =ᶠ[𝓝[A] y] k₂ := by
    filter_upwards [self_mem_nhdsWithin] with x hx using hk (hAD hx)
  have hhA : h₁ =ᶠ[𝓝[A] y] h₂ := by
    filter_upwards [self_mem_nhdsWithin] with x hx using hh (hAD hx)
  have hfy : f₁ y = f₂ y := hf hy.1
  constructor
  · rintro ⟨M, hM⟩
    have hM₁ : ∀ᶠ x in 𝓝[A] y, k₁ x ≤ M := by
      filter_upwards [hM, hkA] with x hx hkx using hkx.symm ▸ hx
    obtain ⟨hb, ht, hlim⟩ := hc.tendsto_of_bddAbove hAD hy ⟨M, hM₁⟩
    exact ⟨hfy ▸ hb, hfy ▸ ht, (hfy ▸ hlim).congr' hhA⟩
  · intro htop
    have htop₁ : Tendsto k₁ (𝓝[A] y) atTop := htop.congr' hkA.symm
    refine (hc.tendsto_div_of_atTop hAD hy htop₁).congr' ?_
    filter_upwards [hhA, hkA] with x hx hkx
    rw [hx, hkx]

/-- Controlled convergence is preserved by simultaneously negating $h$ and $f$. -/
theorem TendstoControlled.neg {D : Set X} {h k : X → ℝ} {f : X → EReal}
    (hc : TendstoControlled D h k f) :
    TendstoControlled D (-h) k (-f) := by
  refine ⟨hc.1, fun A hAD y hy ↦ ⟨fun hbdd ↦ ?_, fun htop ↦ ?_⟩⟩
  · obtain ⟨hb, ht, hlim⟩ := hc.tendsto_of_bddAbove hAD hy hbdd
    refine ⟨by simp [ht], by simp [hb], ?_⟩
    have hfy : f y = ((f y).toReal : EReal) := (EReal.coe_toReal ht hb).symm
    rw [Pi.neg_apply, hfy, ← EReal.coe_neg, EReal.toReal_coe]
    exact hlim.neg
  · have hlim := (hc.tendsto_div_of_atTop hAD hy htop).neg
    rw [neg_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun x ↦ ?_)
    simp [neg_div]

/-- Adding a function that tends to $0$ along $\mathcal{N}_D(y)$ at every boundary point $y$
preserves controlled convergence under the same control function $k$. -/
theorem TendstoControlled.add_zero_limit {D : Set X} {h k g : X → ℝ} {f : X → EReal}
    (hc : TendstoControlled D h k f)
    (hg : ∀ y ∈ frontier D, Tendsto g (𝓝[D] y) (𝓝 0)) :
    TendstoControlled D (h + g) k f := by
  refine ⟨hc.1, fun A hAD y hy ↦ ?_⟩
  have hgA : Tendsto g (𝓝[A] y) (𝓝 0) := (hg y hy.1).mono_left (nhdsWithin_mono y hAD)
  constructor
  · intro hbdd
    obtain ⟨hb, ht, hlim⟩ := hc.tendsto_of_bddAbove hAD hy hbdd
    refine ⟨hb, ht, ?_⟩
    have hadd := hlim.add hgA
    rw [add_zero] at hadd
    exact hadd
  · intro htop
    have hlim := hc.tendsto_div_of_atTop hAD hy htop
    have hg_norm : Tendsto (fun x ↦ ‖g x‖) (𝓝[A] y) (𝓝 0) := by
      simpa only [norm_zero] using hgA.norm
    have hg_div : Tendsto (fun x ↦ g x / (1 + k x)) (𝓝[A] y) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hg_norm
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hk0 : 0 ≤ k x := hc.1 x (hAD hx)
      have h1k : 0 < 1 + k x := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos h1k]
      exact div_le_self (abs_nonneg _) (by linarith)
    have hsum := hlim.add hg_div
    rw [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun x ↦ ?_)
    simp [add_div]

/-- Subtracting a function that tends to $0$ along $\mathcal{N}_D(y)$ at every boundary point $y$
preserves controlled convergence under the same control function $k$. -/
theorem TendstoControlled.sub_zero_limit {D : Set X} {h k g : X → ℝ} {f : X → EReal}
    (hc : TendstoControlled D h k f)
    (hg : ∀ y ∈ frontier D, Tendsto g (𝓝[D] y) (𝓝 0)) :
    TendstoControlled D (h - g) k f := by
  rw [sub_eq_add_neg]
  refine hc.add_zero_limit fun y hy ↦ ?_
  have hneg := (hg y hy).neg
  rw [neg_zero] at hneg
  exact hneg

/-- Every function attaining classical real boundary limits along $\mathcal{N}_D(y)$ converges
controlled by any nonnegative control function $k$ on $D$. -/
theorem tendstoControlled_of_tendsto_nhdsWithin {D : Set X} {h k f : X → ℝ}
    (hk : ∀ x ∈ D, 0 ≤ k x)
    (hh : ∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (f y))) :
    TendstoControlled D h k (fun x ↦ (f x : EReal)) := by
  refine ⟨hk, fun A hAD y hy ↦ ?_⟩
  have hhA : Tendsto h (𝓝[A] y) (𝓝 (f y)) := (hh y hy.1).mono_left (nhdsWithin_mono y hAD)
  constructor
  · intro _
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, by simpa using hhA⟩
  · intro htop
    have h1k : Tendsto (fun x ↦ 1 + k x) (𝓝[A] y) atTop :=
      tendsto_const_nhds.add_atTop htop
    have hinv : Tendsto (fun x ↦ (1 + k x)⁻¹) (𝓝[A] y) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1k
    simpa [div_eq_mul_inv] using hhA.mul hinv

/-- Conversely, if $h \xrightarrow{k} f$ on $D$ and the control $k$ is globally bounded above on
$D$, then $f$ is finite on $\mathrm{frontier}\,D$ and $h$ converges classically to $f$ along
$\mathcal{N}_D(y)$ at every boundary point $y \in \mathrm{frontier}\,D$. -/
theorem TendstoControlled.tendsto_nhdsWithin_of_bddAbove {D : Set X} {h k : X → ℝ}
    {f : X → EReal} (hc : TendstoControlled D h k f) (hbdd : ∃ M : ℝ, ∀ x ∈ D, k x ≤ M) :
    ∀ y ∈ frontier D, f y ≠ ⊥ ∧ f y ≠ ⊤ ∧ Tendsto h (𝓝[D] y) (𝓝 (f y).toReal) := by
  obtain ⟨M, hM⟩ := hbdd
  intro y hy
  refine hc.tendsto_of_bddAbove Subset.rfl ⟨hy, frontier_subset_closure hy⟩ ⟨M, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx using hM x hx

/-- Equivalence between controlled convergence under a bounded nonnegative control and classical
pointwise boundary convergence. -/
theorem tendstoControlled_iff_tendsto_nhdsWithin_of_bddAbove {D : Set X} {h k f : X → ℝ}
    (hk : ∀ x ∈ D, 0 ≤ k x) (hbdd : ∃ M : ℝ, ∀ x ∈ D, k x ≤ M) :
    TendstoControlled D h k (fun x ↦ (f x : EReal)) ↔
      ∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (f y)) := by
  refine ⟨fun hc y hy ↦ ?_, tendstoControlled_of_tendsto_nhdsWithin hk⟩
  simpa using (hc.tendsto_nhdsWithin_of_bddAbove hbdd y hy).2.2

/-- Controlled convergence with zero control is equivalent to classical boundary convergence. -/
theorem tendstoControlled_zero_control_iff {D : Set X} {h f : X → ℝ} :
    TendstoControlled D h 0 (fun x ↦ (f x : EReal)) ↔
      ∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (f y)) :=
  tendstoControlled_iff_tendsto_nhdsWithin_of_bddAbove (fun _ _ ↦ le_rfl) ⟨0, fun _ _ ↦ le_rfl⟩

end GeneralTopologicalSpace

section ClassicalBoundaryContinuity

/-- If an interior function $u \colon X \to Y$ between pseudometric spaces admits a pointwise
boundary limit $\lim_{D \ni x \to y} u(x) = \phi(y)$ at every $y \in \mathrm{frontier}\,D$, then
the boundary trace $\phi$ is automatically continuous on $\mathrm{frontier}\,D$. -/
theorem continuousOn_frontier_of_tendsto_nhdsWithin {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {D : Set X} {u ϕ : X → Y}
    (hlim : ∀ y ∈ frontier D, Tendsto u (𝓝[D] y) (𝓝 (ϕ y))) :
    ContinuousOn ϕ (frontier D) := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hlim y₀ hy₀) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
  have hne : (𝓝[D] y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hy)
  have hball : ∀ᶠ x in 𝓝[D] y, x ∈ Metric.ball y₀ δ :=
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hyd))
  have huy : ∀ᶠ x in 𝓝[D] y, dist (u x) (ϕ y) < ε / 2 :=
    Metric.tendsto_nhds.mp (hlim y hy) (ε / 2) (half_pos hε)
  have hmem : ∀ᶠ x in 𝓝[D] y, x ∈ D := self_mem_nhdsWithin
  obtain ⟨x, ⟨hxD, hxy₀⟩, hxy⟩ := ((hmem.and hball).and huy).exists
  calc dist (ϕ y) (ϕ y₀)
      ≤ dist (ϕ y) (u x) + dist (u x) (ϕ y₀) := dist_triangle _ _ _
    _ = dist (u x) (ϕ y) + dist (u x) (ϕ y₀) := by rw [dist_comm (ϕ y)]
    _ < ε / 2 + ε / 2 := add_lt_add hxy (hδu hxD (Metric.mem_ball.mp hxy₀))
    _ = ε := add_halves ε

end ClassicalBoundaryContinuity

section FirstCountableCalculus

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [T1Space X]

omit [FirstCountableTopology X] in
/-- Helper: if $D$ is open, $y \in \mathrm{frontier}\,D$, $x_n \in D$ tends to $y$, and
$k(x_n) \to +\infty$, then $k(z) \to +\infty$ along $\mathcal{N}_{\mathrm{range}\,x}(y)$. -/
private lemma tendsto_nhdsWithin_range_atTop_of_seq {D : Set X} (hD : IsOpen D) {y : X}
    (hy : y ∈ frontier D) {x : ℕ → X} (hxD : ∀ n, x n ∈ D)
    {k : X → ℝ} (hktop : Tendsto (fun n ↦ k (x n)) atTop atTop) :
    Tendsto k (𝓝[range x] y) atTop := by
  have hy_notD : y ∉ D := (hD.frontier_eq ▸ hy).2
  rw [Filter.tendsto_atTop]
  intro L
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Filter.tendsto_atTop.mp hktop) L)
  let F : Set X := x '' Set.Iio N
  have hF_closed : IsClosed F := ((Set.finite_Iio N).image x).isClosed
  have hy_notF : y ∉ F := by
    rintro ⟨n, -, rfl⟩
    exact hy_notD (hxD n)
  refine mem_nhdsWithin.mpr ⟨Fᶜ, hF_closed.isOpen_compl, hy_notF, ?_⟩
  rintro z ⟨hzF, n, rfl⟩
  have hnN : N ≤ n := by
    by_contra hlt
    exact hzF ⟨n, not_le.mp hlt, rfl⟩
  exact hN n hnN

/-- Helper: if a real sequence $(a_n)$ does not tend to $+\infty$, it admits a strictly increasing
subsequence bounded above by some constant $M \in \mathbb{R}$. -/
private lemma exists_strictMono_bddAbove_of_not_tendsto_atTop {a : ℕ → ℝ}
    (h : ¬ Tendsto a atTop atTop) :
    ∃ (M : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ j, a (φ j) ≤ M := by
  rw [Filter.tendsto_atTop] at h
  push Not at h
  obtain ⟨M, hM⟩ := h
  have hfreq : ∃ᶠ n in atTop, a n ≤ M := hM.mono fun _ hn ↦ hn.le
  obtain ⟨φ, hφ_mono, hφM⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨M, φ, hφ_mono, hφM⟩

/-- **Fundamental damped boundary ratio lemma** (Cornea 1998, Proposition 1.2): on a
first-countable $T_1$ space, if $D$ is open and $h \xrightarrow{k} f$ for a real-valued function
$f \colon X \to \mathbb{R}$, then $\lim_{D \ni x \to y} \frac{h(x) - f(y)}{1 + k(x)} = 0$ at every
boundary point $y \in \mathrm{frontier}\,D$. -/
theorem TendstoControlled.tendsto_sub_div_one_add {D : Set X} (hD : IsOpen D)
    {h k f : X → ℝ} (hc : TendstoControlled D h k (fun x ↦ (f x : EReal)))
    {y : X} (hy : y ∈ frontier D) :
    Tendsto (fun x ↦ (h x - f y) / (1 + k x)) (𝓝[D] y) (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro x hxlim
  by_contra hnot
  obtain ⟨s, hs0, hs_freq⟩ :
      ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ |(h (x n) - f y) / (1 + k (x n))| := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    refine ⟨ε, hε, ?_⟩
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hnN, hdist⟩ := hfreq N
    rw [Function.comp_apply, Real.dist_eq, sub_zero] at hdist
    exact ⟨n, hnN, hdist⟩
  have hxD_ev : ∀ᶠ n in atTop, x n ∈ D := hxlim.eventually self_mem_nhdsWithin
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hxD_ev
  obtain ⟨ψ, hψ_mono, hψ_ge⟩ := extraction_of_frequently_atTop hs_freq
  let z : ℕ → X := fun j ↦ x (ψ (j + N₀))
  have hzD : ∀ j, z j ∈ D := fun j ↦
    hN₀ (ψ (j + N₀)) ((Nat.le_add_left N₀ j).trans (hψ_mono.id_le _))
  have hz_tend : Tendsto z atTop (𝓝 y) :=
    (tendsto_nhdsWithin_iff.mp hxlim).1.comp
      (hψ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N₀))
  have hz_err : ∀ j, s ≤ |(h (z j) - f y) / (1 + k (z j))| := fun j ↦ hψ_ge (j + N₀)
  by_cases hktop : Tendsto (fun j ↦ k (z j)) atTop atTop
  · have hB_sub : range z ⊆ D := range_subset_iff.mpr hzD
    have hyB : y ∈ frontier D ∩ closure (range z) :=
      ⟨hy, mem_closure_of_tendsto hz_tend (Eventually.of_forall fun j ↦ mem_range_self j)⟩
    have hk_range : Tendsto k (𝓝[range z] y) atTop :=
      tendsto_nhdsWithin_range_atTop_of_seq hD hy hzD hktop
    have hdivB := hc.tendsto_div_of_atTop hB_sub hyB hk_range
    have hzj_nhds : Tendsto z atTop (𝓝[range z] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨hz_tend, Eventually.of_forall fun j ↦ mem_range_self j⟩
    have h1 : Tendsto (fun j ↦ h (z j) / (1 + k (z j))) atTop (𝓝 0) := hdivB.comp hzj_nhds
    have h2 : Tendsto (fun j ↦ f y / (1 + k (z j))) atTop (𝓝 0) := by
      have h1k : Tendsto (fun j ↦ 1 + k (z j)) atTop atTop := tendsto_const_nhds.add_atTop hktop
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1k)
    have hdiff : Tendsto (fun j ↦ (h (z j) - f y) / (1 + k (z j))) atTop (𝓝 0) := by
      have hsub := h1.sub h2
      rw [sub_zero] at hsub
      exact hsub.congr fun j ↦ (sub_div _ _ _).symm
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hdiff) s hs0
    have hlt := hJ J le_rfl
    rw [Real.dist_eq, sub_zero] at hlt
    exact (hlt.not_ge (hz_err J)).elim
  · obtain ⟨M, φ, hφ_mono, hφM⟩ := exists_strictMono_bddAbove_of_not_tendsto_atTop hktop
    let w : ℕ → X := fun j ↦ z (φ j)
    have hwD : ∀ j, w j ∈ D := fun j ↦ hzD (φ j)
    have hw_tend : Tendsto w atTop (𝓝 y) := hz_tend.comp hφ_mono.tendsto_atTop
    have hB_sub : range w ⊆ D := range_subset_iff.mpr hwD
    have hyB : y ∈ frontier D ∩ closure (range w) :=
      ⟨hy, mem_closure_of_tendsto hw_tend (Eventually.of_forall fun j ↦ mem_range_self j)⟩
    have hbddB : ∃ M : ℝ, ∀ᶠ q in 𝓝[range w] y, k q ≤ M :=
      ⟨M, eventually_mem_nhdsWithin.mono fun _ ⟨j, hj⟩ ↦ hj ▸ hφM j⟩
    have hlimB := (hc.tendsto_of_bddAbove hB_sub hyB hbddB).2.2
    rw [EReal.toReal_coe] at hlimB
    have hw_nhds : Tendsto w atTop (𝓝[range w] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨hw_tend, Eventually.of_forall fun j ↦ mem_range_self j⟩
    have hhw : Tendsto (fun j ↦ h (w j)) atTop (𝓝 (f y)) := hlimB.comp hw_nhds
    have hsub0 : Tendsto (fun j ↦ |h (w j) - f y|) atTop (𝓝 0) := by
      simpa using (hhw.sub_const (f y)).abs
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hsub0) s hs0
    have hlt := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_abs] at hlt
    have hk0 : 0 ≤ k (w J) := hc.1 (w J) (hwD J)
    have h1k_pos : 0 < 1 + k (w J) := by linarith
    have hdiv_le : |(h (w J) - f y) / (1 + k (w J))| ≤ |h (w J) - f y| := by
      rw [abs_div, abs_of_pos h1k_pos]
      exact div_le_self (abs_nonneg _) (by linarith)
    exact ((hdiv_le.trans_lt hlt).not_ge (hz_err (φ J))).elim

/-- Specialization of `tendsto_sub_div_one_add` to zero boundary data: if $h \xrightarrow{k} 0$ on
an open set $D$, then $\lim_{D \ni x \to y} \frac{h(x)}{1 + k(x)} = 0$ at every
$y \in \mathrm{frontier}\,D$. -/
theorem TendstoControlled.tendsto_div_one_add_zero {D : Set X} (hD : IsOpen D)
    {h k : X → ℝ} (hc : TendstoControlled D h k 0) {y : X} (hy : y ∈ frontier D) :
    Tendsto (fun x ↦ h x / (1 + k x)) (𝓝[D] y) (𝓝 0) := by
  have hc' : TendstoControlled D h k (fun x ↦ ((0 : ℝ) : EReal)) := hc
  simpa using hc'.tendsto_sub_div_one_add hD hy

omit [FirstCountableTopology X] in
/-- Symmetric helper for `sub_self_zero` when one control sequence diverges to $+\infty$ and the
other does not tend to $+\infty$. -/
private lemma false_of_sub_div_sum_ge_of_not_tendsto {D : Set X} (hD : IsOpen D)
    {h₁ h₂ k₁ k₂ : X → ℝ} {f : X → EReal} (hc₁ : TendstoControlled D h₁ k₁ f)
    (hc₂ : TendstoControlled D h₂ k₂ f) {y : X} (hy : y ∈ frontier D) {z : ℕ → X}
    (hzD : ∀ j, z j ∈ D) (hz_tend : Tendsto z atTop (𝓝 y))
    (hz_sum_top : Tendsto (fun j ↦ k₁ (z j) + k₂ (z j)) atTop atTop)
    (hk1_top : Tendsto (fun j ↦ k₁ (z j)) atTop atTop)
    (hk2_not : ¬ Tendsto (fun j ↦ k₂ (z j)) atTop atTop) {s : ℝ} (hs0 : 0 < s)
    (hz_err : ∀ j, s ≤ |(h₁ (z j) - h₂ (z j)) / (1 + k₁ (z j) + k₂ (z j))|) : False := by
  obtain ⟨M₂, φ, hφ_mono, hφM₂⟩ := exists_strictMono_bddAbove_of_not_tendsto_atTop hk2_not
  let w : ℕ → X := fun j ↦ z (φ j)
  have hwD : ∀ j, w j ∈ D := fun j ↦ hzD (φ j)
  have hw_tend : Tendsto w atTop (𝓝 y) := hz_tend.comp hφ_mono.tendsto_atTop
  have hB_sub : range w ⊆ D := range_subset_iff.mpr hwD
  have hyB : y ∈ frontier D ∩ closure (range w) :=
    ⟨hy, mem_closure_of_tendsto hw_tend (Eventually.of_forall fun j ↦ mem_range_self j)⟩
  have hw_B : Tendsto w atTop (𝓝[range w] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_tend, Eventually.of_forall fun j ↦ mem_range_self j⟩
  have hk1w_top : Tendsto (fun j ↦ k₁ (w j)) atTop atTop := hk1_top.comp hφ_mono.tendsto_atTop
  have ht1 := (hc₁.tendsto_div_of_atTop hB_sub hyB
    (tendsto_nhdsWithin_range_atTop_of_seq hD hy hwD hk1w_top)).comp hw_B
  have hbdd₂ : ∃ M : ℝ, ∀ᶠ q in 𝓝[range w] y, k₂ q ≤ M :=
    ⟨M₂, eventually_mem_nhdsWithin.mono fun _ ⟨j, hj⟩ ↦ hj ▸ hφM₂ j⟩
  have hh2_lim := ((hc₂.tendsto_of_bddAbove hB_sub hyB hbdd₂).2.2).comp hw_B
  have hw_sum_top : Tendsto (fun j ↦ k₁ (w j) + k₂ (w j)) atTop atTop :=
    hz_sum_top.comp hφ_mono.tendsto_atTop
  have hden_top : Tendsto (fun j ↦ 1 + k₁ (w j) + k₂ (w j)) atTop atTop :=
    (tendsto_const_nhds.add_atTop hw_sum_top).congr fun j ↦ (add_assoc _ _ _).symm
  have ht2 : Tendsto (fun j ↦ h₂ (w j) / (1 + k₁ (w j) + k₂ (w j))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hh2_lim.mul (tendsto_inv_atTop_zero.comp hden_top)
  have hsum0 : Tendsto (fun j ↦ |h₁ (w j) / (1 + k₁ (w j))| +
      |h₂ (w j) / (1 + k₁ (w j) + k₂ (w j))|) atTop (𝓝 0) := by
    simpa using ht1.abs.add ht2.abs
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hsum0) s hs0
  have hlt := hJ J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hlt
  have hk1_0 : 0 ≤ k₁ (w J) := hc₁.1 _ (hwD J)
  have hk2_0 : 0 ≤ k₂ (w J) := hc₂.1 _ (hwD J)
  have hd1 : 0 < 1 + k₁ (w J) := by linarith
  have hd12 : 0 < 1 + k₁ (w J) + k₂ (w J) := by linarith
  have hle : |(h₁ (w J) - h₂ (w J)) / (1 + k₁ (w J) + k₂ (w J))| ≤
      |h₁ (w J) / (1 + k₁ (w J))| + |h₂ (w J) / (1 + k₁ (w J) + k₂ (w J))| := by
    rw [abs_div, abs_div, abs_div, abs_of_pos hd12, abs_of_pos hd1]
    calc |h₁ (w J) - h₂ (w J)| / (1 + k₁ (w J) + k₂ (w J))
        ≤ (|h₁ (w J)| + |h₂ (w J)|) / (1 + k₁ (w J) + k₂ (w J)) :=
          div_le_div_of_nonneg_right (abs_sub _ _) hd12.le
      _ = |h₁ (w J)| / (1 + k₁ (w J) + k₂ (w J)) +
          |h₂ (w J)| / (1 + k₁ (w J) + k₂ (w J)) := add_div _ _ _
      _ ≤ |h₁ (w J)| / (1 + k₁ (w J)) + |h₂ (w J)| / (1 + k₁ (w J) + k₂ (w J)) :=
          add_le_add_left (div_le_div_of_nonneg_left (abs_nonneg _) hd1 (by linarith)) _
  exact (hle.trans_lt hlt).not_ge (hz_err (φ J))

/-- **Difference cancellation for extended-real boundary data**: if $h_1 \xrightarrow{k_1} f$ and
$h_2 \xrightarrow{k_2} f$ on an open set $D$ for an arbitrary extended-real function
$f \colon X \to \mathrm{EReal}$ (possibly taking $\pm\infty$ values), then
$h_1 - h_2 \xrightarrow{k_1 + k_2} 0$ on $D$. -/
theorem TendstoControlled.sub_self_zero {D : Set X} (hD : IsOpen D)
    {h₁ h₂ k₁ k₂ : X → ℝ} {f : X → EReal}
    (hc₁ : TendstoControlled D h₁ k₁ f) (hc₂ : TendstoControlled D h₂ k₂ f) :
    TendstoControlled D (h₁ - h₂) (k₁ + k₂) 0 := by
  refine ⟨fun x hx ↦ add_nonneg (hc₁.1 x hx) (hc₂.1 x hx), fun A hAD y hy ↦ ?_⟩
  constructor
  · rintro ⟨M, hM⟩
    have hM₁ : ∀ᶠ x in 𝓝[A] y, k₁ x ≤ M := by
      filter_upwards [hM, self_mem_nhdsWithin] with x hx hxA
      have hk2 : 0 ≤ k₂ x := hc₂.1 x (hAD hxA)
      linarith [Pi.add_apply k₁ k₂ x ▸ hx]
    have hM₂ : ∀ᶠ x in 𝓝[A] y, k₂ x ≤ M := by
      filter_upwards [hM, self_mem_nhdsWithin] with x hx hxA
      have hk1 : 0 ≤ k₁ x := hc₁.1 x (hAD hxA)
      linarith [Pi.add_apply k₁ k₂ x ▸ hx]
    obtain ⟨-, -, hlim₁⟩ := hc₁.tendsto_of_bddAbove hAD hy ⟨M, hM₁⟩
    obtain ⟨-, -, hlim₂⟩ := hc₂.tendsto_of_bddAbove hAD hy ⟨M, hM₂⟩
    refine ⟨by simp, by simp, ?_⟩
    have hsub := hlim₁.sub hlim₂
    rw [sub_self] at hsub
    rw [Pi.zero_apply, EReal.toReal_zero]
    exact hsub
  · intro htop
    rw [tendsto_iff_seq_tendsto]
    intro x hxlim
    by_contra hnot
    obtain ⟨s, hs0, hs_freq⟩ :
        ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ |(h₁ (x n) - h₂ (x n)) / (1 + (k₁ + k₂) (x n))| := by
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      refine ⟨ε, hε, ?_⟩
      rw [frequently_atTop]
      intro N
      obtain ⟨n, hnN, hdist⟩ := hfreq N
      rw [Function.comp_apply, Pi.sub_apply, Real.dist_eq, sub_zero] at hdist
      exact ⟨n, hnN, hdist⟩
    have hxA_ev : ∀ᶠ n in atTop, x n ∈ A := hxlim.eventually self_mem_nhdsWithin
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hxA_ev
    obtain ⟨ψ, hψ_mono, hψ_ge⟩ := extraction_of_frequently_atTop hs_freq
    let z : ℕ → X := fun j ↦ x (ψ (j + N₀))
    have hzA : ∀ j, z j ∈ A := fun j ↦
      hN₀ (ψ (j + N₀)) ((Nat.le_add_left N₀ j).trans (hψ_mono.id_le _))
    have hzD : ∀ j, z j ∈ D := fun j ↦ hAD (hzA j)
    have hz_nhdsA : Tendsto z atTop (𝓝[A] y) :=
      hxlim.comp (hψ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat N₀))
    have hz_tend : Tendsto z atTop (𝓝 y) := (tendsto_nhdsWithin_iff.mp hz_nhdsA).1
    have hz_sum_top : Tendsto (fun j ↦ k₁ (z j) + k₂ (z j)) atTop atTop :=
      htop.comp hz_nhdsA
    have hz_err : ∀ j, s ≤ |(h₁ (z j) - h₂ (z j)) / (1 + k₁ (z j) + k₂ (z j))| := by
      intro j
      have hj := hψ_ge (j + N₀)
      rw [Pi.add_apply, ← add_assoc] at hj
      exact hj
    by_cases hk1_top : Tendsto (fun j ↦ k₁ (z j)) atTop atTop
    · by_cases hk2_top : Tendsto (fun j ↦ k₂ (z j)) atTop atTop
      · have hB_sub : range z ⊆ D := range_subset_iff.mpr hzD
        have hyB : y ∈ frontier D ∩ closure (range z) :=
          ⟨hy.1, mem_closure_of_tendsto hz_tend (Eventually.of_forall fun j ↦ mem_range_self j)⟩
        have hz_B : Tendsto z atTop (𝓝[range z] y) :=
          tendsto_nhdsWithin_iff.mpr ⟨hz_tend, Eventually.of_forall fun j ↦ mem_range_self j⟩
        have ht1 := (hc₁.tendsto_div_of_atTop hB_sub hyB
          (tendsto_nhdsWithin_range_atTop_of_seq hD hy.1 hzD hk1_top)).comp hz_B
        have ht2 := (hc₂.tendsto_div_of_atTop hB_sub hyB
          (tendsto_nhdsWithin_range_atTop_of_seq hD hy.1 hzD hk2_top)).comp hz_B
        have hsum0 : Tendsto (fun j ↦ |h₁ (z j) / (1 + k₁ (z j))| +
            |h₂ (z j) / (1 + k₂ (z j))|) atTop (𝓝 0) := by
          simpa using ht1.abs.add ht2.abs
        obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hsum0) s hs0
        have hlt := hJ J le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hlt
        have hk1_0 : 0 ≤ k₁ (z J) := hc₁.1 _ (hzD J)
        have hk2_0 : 0 ≤ k₂ (z J) := hc₂.1 _ (hzD J)
        have hd1 : 0 < 1 + k₁ (z J) := by linarith
        have hd2 : 0 < 1 + k₂ (z J) := by linarith
        have hd12 : 0 < 1 + k₁ (z J) + k₂ (z J) := by linarith
        have hle : |(h₁ (z J) - h₂ (z J)) / (1 + k₁ (z J) + k₂ (z J))| ≤
            |h₁ (z J) / (1 + k₁ (z J))| + |h₂ (z J) / (1 + k₂ (z J))| := by
          rw [abs_div, abs_div, abs_div, abs_of_pos hd12, abs_of_pos hd1, abs_of_pos hd2]
          calc |h₁ (z J) - h₂ (z J)| / (1 + k₁ (z J) + k₂ (z J))
              ≤ (|h₁ (z J)| + |h₂ (z J)|) / (1 + k₁ (z J) + k₂ (z J)) :=
                div_le_div_of_nonneg_right (abs_sub _ _) hd12.le
            _ = |h₁ (z J)| / (1 + k₁ (z J) + k₂ (z J)) +
                |h₂ (z J)| / (1 + k₁ (z J) + k₂ (z J)) := add_div _ _ _
            _ ≤ |h₁ (z J)| / (1 + k₁ (z J)) + |h₂ (z J)| / (1 + k₂ (z J)) :=
                add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hd1 (by linarith))
                  (div_le_div_of_nonneg_left (abs_nonneg _) hd2 (by linarith))
        exact ((hle.trans_lt hlt).not_ge (hz_err J)).elim
      · exact false_of_sub_div_sum_ge_of_not_tendsto hD hc₁ hc₂ hy.1 hzD hz_tend
          hz_sum_top hk1_top hk2_top hs0 hz_err
    · obtain ⟨M₁, φ, hφ_mono, hφM₁⟩ := exists_strictMono_bddAbove_of_not_tendsto_atTop hk1_top
      let w : ℕ → X := fun j ↦ z (φ j)
      have hwD : ∀ j, w j ∈ D := fun j ↦ hzD (φ j)
      have hw_tend : Tendsto w atTop (𝓝 y) := hz_tend.comp hφ_mono.tendsto_atTop
      have hw_sum_top : Tendsto (fun j ↦ k₂ (w j) + k₁ (w j)) atTop atTop :=
        (hz_sum_top.comp hφ_mono.tendsto_atTop).congr fun j ↦ add_comm _ _
      have hk2w_top : Tendsto (fun j ↦ k₂ (w j)) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro L
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((Filter.tendsto_atTop.mp hw_sum_top) (L + M₁))
        exact eventually_atTop.mpr ⟨N, fun j hj ↦ by linarith [hN j hj, hφM₁ j]⟩
      have hk1w_not : ¬ Tendsto (fun j ↦ k₁ (w j)) atTop atTop := by
        intro htop1
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((Filter.tendsto_atTop.mp htop1) (M₁ + 1))
        linarith [hN N le_rfl, hφM₁ N]
      have hw_err : ∀ j, s ≤ |(h₂ (w j) - h₁ (w j)) / (1 + k₂ (w j) + k₁ (w j))| := by
        intro j
        have hj := hz_err (φ j)
        have heq : (h₂ (w j) - h₁ (w j)) / (1 + k₂ (w j) + k₁ (w j)) =
            -((h₁ (w j) - h₂ (w j)) / (1 + k₁ (w j) + k₂ (w j))) := by
          have : 1 + k₂ (w j) + k₁ (w j) = 1 + k₁ (w j) + k₂ (w j) := by ring
          rw [this, ← neg_div, neg_sub]
        rwa [heq, abs_neg]
      exact false_of_sub_div_sum_ge_of_not_tendsto hD hc₂ hc₁ hy.1 hwD hw_tend
        hw_sum_top hk2w_top hk1w_not hs0 hw_err

/-- **Linearity of controlled convergence**: for real-valued boundary data $f_1, f_2$ on an open
domain $D$ in a first-countable $T_1$ space and $\alpha \in \mathbb{R}$,
$h_1 \xrightarrow{k_1} f_1$ and $h_2 \xrightarrow{k_2} f_2$ imply
$h_1 + \alpha h_2 \xrightarrow{k_1 + k_2} f_1 + \alpha f_2$. -/
theorem TendstoControlled.linear_combination {D : Set X} (hD : IsOpen D)
    {h₁ h₂ k₁ k₂ f₁ f₂ : X → ℝ} (α : ℝ)
    (hc₁ : TendstoControlled D h₁ k₁ (fun x ↦ (f₁ x : EReal)))
    (hc₂ : TendstoControlled D h₂ k₂ (fun x ↦ (f₂ x : EReal))) :
    TendstoControlled D (fun x ↦ h₁ x + α * h₂ x) (k₁ + k₂)
      (fun x ↦ ((f₁ x + α * f₂ x : ℝ) : EReal)) := by
  refine ⟨fun x hx ↦ add_nonneg (hc₁.1 x hx) (hc₂.1 x hx), fun A hAD y hy ↦ ?_⟩
  constructor
  · rintro ⟨M, hM⟩
    have hM₁ : ∀ᶠ x in 𝓝[A] y, k₁ x ≤ M := by
      filter_upwards [hM, self_mem_nhdsWithin] with x hx hxA
      have hk2 : 0 ≤ k₂ x := hc₂.1 x (hAD hxA)
      linarith [Pi.add_apply k₁ k₂ x ▸ hx]
    have hM₂ : ∀ᶠ x in 𝓝[A] y, k₂ x ≤ M := by
      filter_upwards [hM, self_mem_nhdsWithin] with x hx hxA
      have hk1 : 0 ≤ k₁ x := hc₁.1 x (hAD hxA)
      linarith [Pi.add_apply k₁ k₂ x ▸ hx]
    have hlim₁ : Tendsto h₁ (𝓝[A] y) (𝓝 (f₁ y)) := by
      simpa using (hc₁.tendsto_of_bddAbove hAD hy ⟨M, hM₁⟩).2.2
    have hlim₂ : Tendsto h₂ (𝓝[A] y) (𝓝 (f₂ y)) := by
      simpa using (hc₂.tendsto_of_bddAbove hAD hy ⟨M, hM₂⟩).2.2
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    rw [EReal.toReal_coe]
    exact hlim₁.add (hlim₂.const_mul α)
  · intro htop
    have hr₁ := (hc₁.tendsto_sub_div_one_add hD hy.1).mono_left (nhdsWithin_mono y hAD)
    have hr₂ := (hc₂.tendsto_sub_div_one_add hD hy.1).mono_left (nhdsWithin_mono y hAD)
    have hr₁_norm : Tendsto (fun x ↦ ‖(h₁ x - f₁ y) / (1 + k₁ x)‖) (𝓝[A] y) (𝓝 0) := by
      simpa only [norm_zero] using hr₁.norm
    have hr₂_norm : Tendsto (fun x ↦ ‖(h₂ x - f₂ y) / (1 + k₂ x)‖) (𝓝[A] y) (𝓝 0) := by
      simpa only [norm_zero] using hr₂.norm
    have ht₁ : Tendsto (fun x ↦ (h₁ x - f₁ y) / (1 + k₁ x) *
        ((1 + k₁ x) / (1 + (k₁ + k₂) x))) (𝓝[A] y) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hr₁_norm
      filter_upwards [self_mem_nhdsWithin] with x hxA
      have hk1 : 0 ≤ k₁ x := hc₁.1 x (hAD hxA)
      have hk2 : 0 ≤ k₂ x := hc₂.1 x (hAD hxA)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hfrac : |(1 + k₁ x) / (1 + (k₁ + k₂) x)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (by linarith) (by simp [Pi.add_apply]; linarith))]
        exact div_le_one_of_le₀ (by simp [Pi.add_apply]; linarith)
          (by simp [Pi.add_apply]; linarith)
      exact mul_le_of_le_one_right (abs_nonneg _) hfrac
    have ht₂ : Tendsto (fun x ↦ α * ((h₂ x - f₂ y) / (1 + k₂ x) *
        ((1 + k₂ x) / (1 + (k₁ + k₂) x)))) (𝓝[A] y) (𝓝 0) := by
      have hinner : Tendsto (fun x ↦ (h₂ x - f₂ y) / (1 + k₂ x) *
          ((1 + k₂ x) / (1 + (k₁ + k₂) x))) (𝓝[A] y) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hr₂_norm
        filter_upwards [self_mem_nhdsWithin] with x hxA
        have hk1 : 0 ≤ k₁ x := hc₁.1 x (hAD hxA)
        have hk2 : 0 ≤ k₂ x := hc₂.1 x (hAD hxA)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hfrac : |(1 + k₂ x) / (1 + (k₁ + k₂) x)| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg (by linarith) (by simp [Pi.add_apply]; linarith))]
          exact div_le_one_of_le₀ (by simp [Pi.add_apply]; linarith)
            (by simp [Pi.add_apply]; linarith)
        exact mul_le_of_le_one_right (abs_nonneg _) hfrac
      simpa using hinner.const_mul α
    have ht₃ : Tendsto (fun x ↦ (f₁ y + α * f₂ y) / (1 + (k₁ + k₂) x)) (𝓝[A] y) (𝓝 0) := by
      have h1k : Tendsto (fun x ↦ 1 + (k₁ + k₂) x) (𝓝[A] y) atTop :=
        tendsto_const_nhds.add_atTop htop
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1k)
    have hsum : Tendsto (fun x ↦
        (h₁ x - f₁ y) / (1 + k₁ x) * ((1 + k₁ x) / (1 + (k₁ + k₂) x)) +
        α * ((h₂ x - f₂ y) / (1 + k₂ x) * ((1 + k₂ x) / (1 + (k₁ + k₂) x))) +
        (f₁ y + α * f₂ y) / (1 + (k₁ + k₂) x)) (𝓝[A] y) (𝓝 0) := by
      simpa using (ht₁.add ht₂).add ht₃
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hxA
    have hk1 : 0 ≤ k₁ x := hc₁.1 x (hAD hxA)
    have hk2 : 0 ≤ k₂ x := hc₂.1 x (hAD hxA)
    have hd1 : 1 + k₁ x ≠ 0 := by linarith
    have hd2 : 1 + k₂ x ≠ 0 := by linarith
    have hd12 : 1 + (k₁ + k₂) x ≠ 0 := by simp [Pi.add_apply]; linarith
    field_simp [hd1, hd2, hd12]
    ring

/-- Sum of two real-valued controlled boundary limits. -/
theorem TendstoControlled.add {D : Set X} (hD : IsOpen D)
    {h₁ h₂ k₁ k₂ f₁ f₂ : X → ℝ}
    (hc₁ : TendstoControlled D h₁ k₁ (fun x ↦ (f₁ x : EReal)))
    (hc₂ : TendstoControlled D h₂ k₂ (fun x ↦ (f₂ x : EReal))) :
    TendstoControlled D (h₁ + h₂) (k₁ + k₂) (fun x ↦ ((f₁ x + f₂ x : ℝ) : EReal)) := by
  have h := hc₁.linear_combination hD 1 hc₂
  refine h.congr (fun x _ ↦ by simp) (fun _ _ ↦ rfl) (fun x _ ↦ by simp)

/-- Scalar multiple of a real-valued controlled boundary limit. -/
theorem TendstoControlled.const_mul {D : Set X} (hD : IsOpen D)
    {h k f : X → ℝ} (α : ℝ)
    (hc : TendstoControlled D h k (fun x ↦ (f x : EReal))) :
    TendstoControlled D (fun x ↦ α * h x) k (fun x ↦ ((α * f x : ℝ) : EReal)) := by
  have hzero : TendstoControlled D 0 0 (fun _ : X ↦ ((0 : ℝ) : EReal)) :=
    tendstoControlled_of_tendsto_nhdsWithin (fun _ _ ↦ le_rfl) (fun _ _ ↦ tendsto_const_nhds)
  have h := hzero.linear_combination hD α hc
  exact h.congr (fun x _ ↦ by simp) (fun x _ ↦ by simp) (fun x _ ↦ by simp)

/-- **Affine control domination**: if $h \xrightarrow{k} f$ for a real-valued function $f$ on an
open set $D$ in a first-countable $T_1$ space, $k' \ge 0$ on $D$, and $k(x) \le C k'(x) + B$ on $D$
for constants $C, B \ge 0$, then $h \xrightarrow{k'} f$ on $D$. -/
theorem TendstoControlled.mono_control {D : Set X} (hD : IsOpen D)
    {h k k' f : X → ℝ} (hc : TendstoControlled D h k (fun x ↦ (f x : EReal)))
    (hk' : ∀ x ∈ D, 0 ≤ k' x) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hdom : ∀ x ∈ D, k x ≤ C * k' x + B) :
    TendstoControlled D h k' (fun x ↦ (f x : EReal)) := by
  refine ⟨hk', fun A hAD y hy ↦ ?_⟩
  constructor
  · rintro ⟨M, hM⟩
    have hMk : ∀ᶠ x in 𝓝[A] y, k x ≤ C * max M 0 + B := by
      filter_upwards [hM, self_mem_nhdsWithin] with x hx hxA
      have h1 : k x ≤ C * k' x + B := hdom x (hAD hxA)
      have h2 : k' x ≤ max M 0 := hx.trans (le_max_left M 0)
      nlinarith
    exact hc.tendsto_of_bddAbove hAD hy ⟨C * max M 0 + B, hMk⟩
  · intro htop
    have hr := (hc.tendsto_sub_div_one_add hD hy.1).mono_left (nhdsWithin_mono y hAD)
    have hr_bound : Tendsto (fun x ↦ (1 + B + C) * ‖(h x - f y) / (1 + k x)‖) (𝓝[A] y) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hr.norm.const_mul (1 + B + C)
    have hsub : Tendsto (fun x ↦ (h x - f y) / (1 + k' x)) (𝓝[A] y) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hr_bound
      filter_upwards [self_mem_nhdsWithin] with x hxA
      have hxD : x ∈ D := hAD hxA
      have hk0 : 0 ≤ k x := hc.1 x hxD
      have hk'0 : 0 ≤ k' x := hk' x hxD
      have h1k : 1 + k x ≤ (1 + B + C) * (1 + k' x) := by
        have := hdom x hxD
        nlinarith
      have hpos1 : 0 < 1 + k x := by linarith
      have hpos2 : 0 < 1 + k' x := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos2, div_le_iff₀ hpos2]
      calc |h x - f y|
          = (|h x - f y| / (1 + k x)) * (1 + k x) := by field_simp [hpos1.ne']
        _ ≤ (|h x - f y| / (1 + k x)) * ((1 + B + C) * (1 + k' x)) :=
            mul_le_mul_of_nonneg_left h1k (div_nonneg (abs_nonneg _) hpos1.le)
        _ = (1 + B + C) * ‖(h x - f y) / (1 + k x)‖ * (1 + k' x) := by
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos1]; ring
    have hfy : Tendsto (fun x ↦ f y / (1 + k' x)) (𝓝[A] y) (𝓝 0) := by
      have h1k' : Tendsto (fun x ↦ 1 + k' x) (𝓝[A] y) atTop :=
        tendsto_const_nhds.add_atTop htop
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1k')
    have hsum := hsub.add hfy
    rw [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun x ↦ ?_)
    ring

/-- **Cornea's monotone series-control convergence theorem** (Cornea 1998, Proposition 1.7):
if $(h_n)$ increases pointwise to $h$ on an open set $D$, $(\varphi_n)$ increases pointwise on
$\mathrm{frontier}\,D$ to $\varphi \colon X \to \mathrm{EReal}$, each $h_n$ converges to
$\varphi_n$ controlled by a common function $k_0$, and $\ell(x)$ majorizes the convergent series
$\sum_{n=0}^\infty (h(x) - h_n(x))$ on $D$, then $h \xrightarrow{k_0 + \ell} \varphi$ on $D$. -/
theorem tendstoControlled_of_monotone_series {D : Set X} (hD : IsOpen D)
    {hseq : ℕ → X → ℝ} {h : X → ℝ} {φseq : ℕ → X → ℝ} {φ : X → EReal} {k₀ l : X → ℝ}
    (hh_mono : ∀ x ∈ D, Monotone (fun n ↦ hseq n x))
    (hh_lim : ∀ x ∈ D, Tendsto (fun n ↦ hseq n x) atTop (𝓝 (h x)))
    (hφ_mono : ∀ y ∈ frontier D, Monotone (fun n ↦ φseq n y))
    (hφ_lim : ∀ y ∈ frontier D, Tendsto (fun n ↦ (φseq n y : EReal)) atTop (𝓝 (φ y)))
    (hctrl : ∀ n, TendstoControlled D (hseq n) k₀ (fun x ↦ (φseq n x : EReal)))
    (hsum_summable : ∀ x ∈ D, Summable (fun n ↦ h x - hseq n x))
    (hsum_le : ∀ x ∈ D, (∑' n, (h x - hseq n x)) ≤ l x) :
    TendstoControlled D h (k₀ + l) φ := by
  have hk₀_nonneg : ∀ x ∈ D, 0 ≤ k₀ x := (hctrl 0).1
  have hsub_nonneg : ∀ x ∈ D, ∀ n, 0 ≤ h x - hseq n x := by
    intro x hx n
    have hle : hseq n x ≤ h x := ge_of_tendsto (hh_lim x hx)
      (eventually_atTop.mpr ⟨n, fun m hm ↦ hh_mono x hx hm⟩)
    linarith
  have hl_nonneg : ∀ x ∈ D, 0 ≤ l x := fun x hx ↦
    (tsum_nonneg (hsub_nonneg x hx)).trans (hsum_le x hx)
  have htail : ∀ x ∈ D, ∀ N : ℕ, h x - hseq N x ≤ l x / (N + 1 : ℝ) := by
    intro x hx N
    have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    calc (h x - hseq N x) * (N + 1 : ℝ)
        = ∑ _n ∈ Finset.range (N + 1), (h x - hseq N x) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
              mul_comm]
      _ ≤ ∑ n ∈ Finset.range (N + 1), (h x - hseq n x) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            linarith [hh_mono x hx hnN]
      _ ≤ ∑' n, (h x - hseq n x) :=
            (hsum_summable x hx).sum_le_tsum (Finset.range (N + 1))
              (fun n _ ↦ hsub_nonneg x hx n)
      _ ≤ l x := hsum_le x hx
  refine ⟨fun x hx ↦ add_nonneg (hk₀_nonneg x hx) (hl_nonneg x hx), fun A hAD y hy ↦ ?_⟩
  have hne : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy.2
  constructor
  · rintro ⟨M, hM⟩
    have hMk₀ : ∀ᶠ x in 𝓝[A] y, k₀ x ≤ M := by
      filter_upwards [hM, self_mem_nhdsWithin] with x hx hxA
      linarith [hl_nonneg x (hAD hxA), Pi.add_apply k₀ l x ▸ hx]
    have hMl : ∀ᶠ x in 𝓝[A] y, l x ≤ M := by
      filter_upwards [hM, self_mem_nhdsWithin] with x hx hxA
      linarith [hk₀_nonneg x (hAD hxA), Pi.add_apply k₀ l x ▸ hx]
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨x, hxA, hxl⟩ := (eventually_mem_nhdsWithin.and hMl).exists
      exact (hl_nonneg x (hAD hxA)).trans hxl
    have hlim_n : ∀ n, Tendsto (hseq n) (𝓝[A] y) (𝓝 (φseq n y)) := fun n ↦ by
      simpa using ((hctrl n).tendsto_of_bddAbove hAD hy ⟨M, hMk₀⟩).2.2
    have hφ_bound : ∀ m N : ℕ, φseq m y ≤ φseq N y + M / (N + 1 : ℝ) := by
      intro m N
      have hev : ∀ᶠ x in 𝓝[A] y, hseq m x ≤ hseq N x + M / (N + 1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin, hMl] with x hxA hxl
        have hxD : x ∈ D := hAD hxA
        have h1 : hseq m x ≤ h x := by linarith [hsub_nonneg x hxD m]
        have h2 : h x - hseq N x ≤ l x / (N + 1 : ℝ) := htail x hxD N
        have h3 : l x / (N + 1 : ℝ) ≤ M / (N + 1 : ℝ) := by gcongr
        linarith
      exact le_of_tendsto_of_tendsto (hlim_n m) ((hlim_n N).add_const _) hev
    have hφ_bddAbove : BddAbove (range (fun m ↦ φseq m y)) := by
      refine ⟨φseq 0 y + M, ?_⟩
      rintro _ ⟨m, rfl⟩
      simpa using hφ_bound m 0
    have hφ_real_lim : Tendsto (fun m ↦ φseq m y) atTop (𝓝 (⨆ m, φseq m y)) :=
      tendsto_atTop_ciSup (hφ_mono y hy.1) hφ_bddAbove
    set L : ℝ := ⨆ m, φseq m y
    have hφ_ereal_lim : Tendsto (fun m ↦ (φseq m y : EReal)) atTop (𝓝 (L : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hφ_real_lim
    have hφ_eq : φ y = (L : EReal) := tendsto_nhds_unique (hφ_lim y hy.1) hφ_ereal_lim
    refine ⟨hφ_eq ▸ EReal.coe_ne_bot L, hφ_eq ▸ EReal.coe_ne_top L, ?_⟩
    rw [hφ_eq, EReal.toReal_coe]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : Tendsto (fun N : ℕ ↦ M / (N + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp h1) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hφ_real_lim) (ε / 2) (half_pos hε)
    let N := max N₁ N₂
    have hMN : M / (N + 1 : ℝ) < ε / 2 := by
      have hdist := hN₁ N (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hM_nonneg (by positivity))] at hdist
      exact hdist
    have hLN : |φseq N y - L| < ε / 2 := by
      simpa [Real.dist_eq] using hN₂ N (le_max_right _ _)
    have hφN_le_L : φseq N y ≤ L := le_ciSup hφ_bddAbove N
    have hhN_ev : ∀ᶠ x in 𝓝[A] y, |hseq N x - φseq N y| < ε / 2 :=
      Metric.tendsto_nhds.mp (hlim_n N) (ε / 2) (half_pos hε)
    filter_upwards [self_mem_nhdsWithin, hMl, hhN_ev] with x hxA hxl hhNx
    have hxD : x ∈ D := hAD hxA
    have hlow : hseq N x ≤ h x := by linarith [hsub_nonneg x hxD N]
    have hhigh : h x ≤ hseq N x + M / (N + 1 : ℝ) := by
      have h2 := htail x hxD N
      have h3 : l x / (N + 1 : ℝ) ≤ M / (N + 1 : ℝ) := by gcongr
      linarith
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hLN hhNx
    constructor <;> linarith
  · intro htop
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) (ε / 2) (half_pos hε)
    have hN_lt : (1 : ℝ) / (N + 1 : ℝ) < ε / 2 := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
      exact hdist
    have hrN := ((hctrl N).tendsto_sub_div_one_add hD hy.1).mono_left (nhdsWithin_mono y hAD)
    have hφN_div : Tendsto (fun x ↦ |φseq N y| / (1 + (k₀ + l) x)) (𝓝[A] y) (𝓝 0) := by
      have h1k : Tendsto (fun x ↦ 1 + (k₀ + l) x) (𝓝[A] y) atTop :=
        tendsto_const_nhds.add_atTop htop
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1k)
    have hsum0 : Tendsto (fun x ↦ |(hseq N x - φseq N y) / (1 + k₀ x)| +
        |φseq N y| / (1 + (k₀ + l) x)) (𝓝[A] y) (𝓝 0) := by
      simpa using hrN.abs.add hφN_div
    have hsmall : ∀ᶠ x in 𝓝[A] y, |(hseq N x - φseq N y) / (1 + k₀ x)| +
        |φseq N y| / (1 + (k₀ + l) x) < ε / 2 := by
      filter_upwards [Metric.tendsto_nhds.mp hsum0 (ε / 2) (half_pos hε),
        self_mem_nhdsWithin] with x hx hxA
      have hk0 : 0 ≤ k₀ x := hk₀_nonneg x (hAD hxA)
      have hl0 : 0 ≤ l x := hl_nonneg x (hAD hxA)
      have hnn : 0 ≤ |(hseq N x - φseq N y) / (1 + k₀ x)| +
          |φseq N y| / (1 + (k₀ + l) x) :=
        add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (by simp [Pi.add_apply]; linarith))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hx
      exact hx
    filter_upwards [self_mem_nhdsWithin, hsmall] with x hxA hx_sm
    have hxD : x ∈ D := hAD hxA
    have hk0 : 0 ≤ k₀ x := hk₀_nonneg x hxD
    have hl0 : 0 ≤ l x := hl_nonneg x hxD
    have hden_pos : 0 < 1 + (k₀ + l) x := by simp [Pi.add_apply]; linarith
    have hk0_pos : 0 < 1 + k₀ x := by linarith
    have hh_abs : |h x| ≤ |hseq N x| + l x / (N + 1 : ℝ) := by
      have hlow : 0 ≤ h x - hseq N x := hsub_nonneg x hxD N
      have hhigh : h x - hseq N x ≤ l x / (N + 1 : ℝ) := htail x hxD N
      have heq : h x = hseq N x + (h x - hseq N x) := by ring
      calc |h x| = |hseq N x + (h x - hseq N x)| := congrArg abs heq
        _ ≤ |hseq N x| + |h x - hseq N x| := abs_add_le _ _
        _ = |hseq N x| + (h x - hseq N x) := by rw [abs_of_nonneg hlow]
        _ ≤ |hseq N x| + l x / (N + 1 : ℝ) := by linarith
    have hhN_abs : |hseq N x| ≤ |hseq N x - φseq N y| + |φseq N y| := by
      have heq : hseq N x = (hseq N x - φseq N y) + φseq N y := by ring
      calc |hseq N x| = |(hseq N x - φseq N y) + φseq N y| := congrArg abs heq
        _ ≤ |hseq N x - φseq N y| + |φseq N y| := abs_add_le _ _
    have hl_div : (l x / (N + 1 : ℝ)) / (1 + (k₀ + l) x) ≤ 1 / (N + 1 : ℝ) := by
      have hNp : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      have heq : (l x / (N + 1 : ℝ)) / (1 + (k₀ + l) x) =
          (l x / (1 + (k₀ + l) x)) * (1 / (N + 1 : ℝ)) := by
        field_simp [hNp.ne', hden_pos.ne']
      rw [heq]
      have hle1 : l x / (1 + (k₀ + l) x) ≤ 1 :=
        div_le_one_of_le₀ (by simp [Pi.add_apply]; linarith) hden_pos.le
      exact mul_le_of_le_one_left (by positivity) hle1
    have hk0_le_den : 1 + k₀ x ≤ 1 + (k₀ + l) x := by simp [Pi.add_apply]; linarith
    have hterm1 : |hseq N x - φseq N y| / (1 + (k₀ + l) x) ≤
        |(hseq N x - φseq N y) / (1 + k₀ x)| := by
      rw [abs_div, abs_of_pos hk0_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hk0_pos hk0_le_den
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hden_pos]
    calc |h x| / (1 + (k₀ + l) x)
        ≤ (|hseq N x| + l x / (N + 1 : ℝ)) / (1 + (k₀ + l) x) :=
          div_le_div_of_nonneg_right hh_abs hden_pos.le
      _ = |hseq N x| / (1 + (k₀ + l) x) + (l x / (N + 1 : ℝ)) / (1 + (k₀ + l) x) :=
          add_div _ _ _
      _ ≤ (|hseq N x - φseq N y| + |φseq N y|) / (1 + (k₀ + l) x) + 1 / (N + 1 : ℝ) :=
          add_le_add (div_le_div_of_nonneg_right hhN_abs hden_pos.le) hl_div
      _ = |hseq N x - φseq N y| / (1 + (k₀ + l) x) + |φseq N y| / (1 + (k₀ + l) x) +
          1 / (N + 1 : ℝ) := by rw [add_div]
      _ ≤ |(hseq N x - φseq N y) / (1 + k₀ x)| + |φseq N y| / (1 + (k₀ + l) x) +
          1 / (N + 1 : ℝ) := by linarith
      _ < ε / 2 + ε / 2 := add_lt_add hx_sm hN_lt
      _ = ε := add_halves ε

end FirstCountableCalculus

end Filter

namespace InnerProductSpace

open Filter MeasureTheory Metric Set Topology

section Superharmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A real-valued function $u \colon E \to \mathbb{R}$ is **superharmonic** on a set $D \subseteq E$
if it is lower semicontinuous on $D$, locally Lebesgue integrable on $D$, and satisfies the
solid-ball super-mean-value inequality on every closed ball $\overline{B(x, r)} \subseteq D$
($r > 0$). -/
def IsSuperharmonicOn (u : E → ℝ) (D : Set E) : Prop :=
  LowerSemicontinuousOn u D ∧
    LocallyIntegrableOn u D volume ∧
    ∀ x ∈ D, ∀ r > 0, closedBall x r ⊆ D → (⨍ y in ball x r, u y) ≤ u x

/-- Explicit definitional unfolding of `InnerProductSpace.IsSuperharmonicOn`. -/
theorem isSuperharmonicOn_def (u : E → ℝ) (D : Set E) :
    IsSuperharmonicOn u D =
      (LowerSemicontinuousOn u D ∧
        LocallyIntegrableOn u D volume ∧
        ∀ x ∈ D, ∀ r > 0, closedBall x r ⊆ D → (⨍ y in ball x r, u y) ≤ u x) := by
  rw [IsSuperharmonicOn]

/-- Logical characterization of `InnerProductSpace.IsSuperharmonicOn`. -/
@[simp, grind =]
theorem isSuperharmonicOn_iff {u : E → ℝ} {D : Set E} :
    IsSuperharmonicOn u D ↔
      LowerSemicontinuousOn u D ∧
        LocallyIntegrableOn u D volume ∧
        ∀ x ∈ D, ∀ r > 0, closedBall x r ⊆ D → (⨍ y in ball x r, u y) ≤ u x := by
  rw [isSuperharmonicOn_def]

/-- Lower semicontinuity extracted from `IsSuperharmonicOn`. -/
theorem IsSuperharmonicOn.lowerSemicontinuousOn {u : E → ℝ} {D : Set E}
    (hu : IsSuperharmonicOn u D) : LowerSemicontinuousOn u D :=
  hu.1

/-- Local integrability extracted from `IsSuperharmonicOn`. -/
theorem IsSuperharmonicOn.locallyIntegrableOn {u : E → ℝ} {D : Set E}
    (hu : IsSuperharmonicOn u D) : LocallyIntegrableOn u D volume :=
  hu.2.1

/-- Ball super-mean-value inequality extracted from `IsSuperharmonicOn`. -/
theorem IsSuperharmonicOn.setAverage_ball_le {u : E → ℝ} {D : Set E}
    (hu : IsSuperharmonicOn u D) {x : E} (hx : x ∈ D) {r : ℝ} (hr : 0 < r)
    (hrD : closedBall x r ⊆ D) : (⨍ y in ball x r, u y) ≤ u x :=
  hu.2.2 x hx r hr hrD

/-- Superharmonicity is monotonic with respect to subsets. -/
theorem IsSuperharmonicOn.mono {u : E → ℝ} {D₁ D₂ : Set E}
    (hu : IsSuperharmonicOn u D₂) (hsub : D₁ ⊆ D₂) :
    IsSuperharmonicOn u D₁ :=
  ⟨hu.1.mono hsub, hu.2.1.mono_set hsub,
    fun x hx r hr hrD₁ ↦ hu.2.2 x (hsub hx) r hr (hrD₁.trans hsub)⟩

/-- Every constant function is superharmonic on any open set $D \subseteq E$. -/
theorem isSuperharmonicOn_const (c : ℝ) {D : Set E} (hD : IsOpen D) :
    IsSuperharmonicOn (fun _ ↦ c) D := by
  refine ⟨continuousOn_const.lowerSemicontinuousOn,
    continuousOn_const.locallyIntegrableOn hD.measurableSet, fun x _ r hr _ ↦ ?_⟩
  rw [setAverage_const (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne]

/-- The zero function is superharmonic on any open set $D \subseteq E$. -/
theorem isSuperharmonicOn_zero {D : Set E} (hD : IsOpen D) :
    IsSuperharmonicOn (0 : E → ℝ) D :=
  isSuperharmonicOn_const 0 hD

/-- Pointwise sum of two superharmonic functions on a set $D$ is superharmonic on $D$. -/
theorem IsSuperharmonicOn.add {u v : E → ℝ} {D : Set E}
    (hu : IsSuperharmonicOn u D) (hv : IsSuperharmonicOn v D) :
    IsSuperharmonicOn (u + v) D := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun x hx r hr hrD ↦ ?_⟩
  have hiu : IntegrableOn u (ball x r) volume :=
    (hu.2.1.integrableOn_compact_subset hrD (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hiv : IntegrableOn v (ball x r) volume :=
    (hv.2.1.integrableOn_compact_subset hrD (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  rw [setAverage_add hiu hiv, Pi.add_apply]
  exact add_le_add (hu.2.2 x hx r hr hrD) (hv.2.2 x hx r hr hrD)

/-- Nonnegative scalar multiple of a superharmonic function is superharmonic. -/
theorem IsSuperharmonicOn.const_smul {u : E → ℝ} {D : Set E}
    (hu : IsSuperharmonicOn u D) {c : ℝ} (hc : 0 ≤ c) :
    IsSuperharmonicOn (c • u) D := by
  refine ⟨?_, hu.2.1.smul c, fun x hx r hr hrD ↦ ?_⟩
  · rcases hc.eq_or_lt with rfl | hcp
    · rw [zero_smul]
      change LowerSemicontinuousOn (fun _ : E ↦ (0 : ℝ)) D
      exact continuousOn_const.lowerSemicontinuousOn
    · intro x hx y hy
      simp only [Pi.smul_apply, smul_eq_mul] at hy ⊢
      have hyc : y / c < u x := (div_lt_iff₀ hcp).mpr (by linarith)
      filter_upwards [hu.1 x hx (y / c) hyc] with z hz
      have := (div_lt_iff₀ hcp).mp hz
      linarith
  · simp only [Pi.smul_apply, smul_eq_mul, average_const_mul]
    exact mul_le_mul_of_nonneg_left (hu.2.2 x hx r hr hrD) hc

/-- Every harmonic function on an open set $D \subseteq E$ is superharmonic on $D$. -/
theorem HarmonicOnNhd.isSuperharmonicOn {u : E → ℝ} {D : Set E} (hD : IsOpen D)
    (hu : HarmonicOnNhd u D) : IsSuperharmonicOn u D := by
  refine ⟨hu.continuousOn.lowerSemicontinuousOn,
    hu.continuousOn.locallyIntegrableOn hD.measurableSet, fun x _ r hr hrD ↦ ?_⟩
  exact ((hu.mono hrD).setAverage_ball_eq hr).le

/-- Every continuous superharmonic function (`TauCeti.SubharmonicOn (-u) D`) on an open set
$D \subseteq E$ satisfies `InnerProductSpace.IsSuperharmonicOn u D`. -/
theorem _root_.TauCeti.SubharmonicOn.isSuperharmonicOn_neg {u : E → ℝ} {D : Set E} (hD : IsOpen D)
    (hu : TauCeti.SubharmonicOn (-u) D) : IsSuperharmonicOn u D := by
  have huc : ContinuousOn u D := by simpa using hu.continuousOn.neg
  refine ⟨huc.lowerSemicontinuousOn, huc.locallyIntegrableOn hD.measurableSet,
    fun x hx r hr hrD ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have heq : EqOn u (fun _ ↦ u x) (ball x r) := fun y _ ↦ congrArg u (Subsingleton.elim y x)
    rw [setAverage_congr_fun measurableSet_ball (ae_of_all _ heq),
      setAverage_const (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne]
  · let v : E → ℝ := fun z ↦ u (z + x)
    have hvc : ContinuousOn v (closedBall 0 r) :=
      huc.comp ((continuous_id.add continuous_const).continuousOn) fun z hz ↦ by
        rw [mem_closedBall_zero_iff] at hz
        exact hrD (by simpa [mem_closedBall, dist_eq_norm] using hz)
    have hv_sub : TauCeti.SubharmonicOn (-v) (ball 0 r) := by
      refine ⟨hvc.neg.mono ball_subset_closedBall, fun z hz ↦ ?_⟩
      have hzx : z + x ∈ D := hrD (ball_subset_closedBall (by
        rw [mem_ball_zero_iff] at hz
        simpa [mem_ball, dist_eq_norm] using hz))
      refine (hu.frequently_le_setAverage (z + x) hzx).mono fun ρ hρ ↦ ?_
      have hshift : (⨍ y in ball z ρ, (-v) y) = ⨍ y in ball (z + x) ρ, (-u) y := by
        simp only [v, Pi.neg_apply, setAverage_eq]
        rw [Measure.addHaar_real_ball_center volume z ρ,
          Measure.addHaar_real_ball_center volume (z + x) ρ,
          TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (fun y ↦ -u (y + x)) z ρ,
          TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (fun y ↦ -u y) (z + x) ρ]
        simp [add_assoc]
      rw [hshift]
      exact hρ
    have hsphere_le : ∀ s ∈ Ioo 0 r,
        ∫ θ : sphere (0 : E) 1, v (s • (θ : E)) ∂(volume : Measure E).toSphere ≤
          (volume : Measure E).toSphere.real univ * v 0 := by
      intro s hs
      obtain ⟨H, hH, hHc, hHv⟩ :=
        TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
          (hvc.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hs.2.le)))
      have hle0 : -v 0 ≤ -H 0 :=
        (hv_sub.mono (ball_subset_ball hs.2.le)).le_of_le_sphere
          (hvc.neg.mono (closedBall_subset_closedBall hs.2.le)) hH.neg hHc.neg
          (fun z hz ↦ by simp [hHv hz]) 0 (mem_closedBall_self hs.1.le)
      have hH0 : H 0 ≤ v 0 := neg_le_neg_iff.mp hle0
      have hcont_sph : ContinuousOn
          (fun ρ : ℝ ↦ ∫ θ : sphere (0 : E) 1, H (ρ • (θ : E)) ∂(volume : Measure E).toSphere)
          (Icc 0 s) := hHc.integral_toSphere_smul (μ := volume)
      have hρ_eq : EqOn
          (fun ρ : ℝ ↦ ∫ θ : sphere (0 : E) 1, H (ρ • (θ : E)) ∂(volume : Measure E).toSphere)
          (fun _ ↦ (volume : Measure E).toSphere.real univ * H 0) (Ioo 0 s) := by
        intro ρ hρ
        have hHρ : HarmonicOnNhd H (closedBall 0 ρ) :=
          hH.mono (closedBall_subset_ball hρ.2)
        simpa [zero_add, smul_eq_mul] using hHρ.integral_toSphere_eq (μ := volume) hρ.1.le
      have hs_eq : ∫ θ : sphere (0 : E) 1, H (s • (θ : E)) ∂(volume : Measure E).toSphere =
          (volume : Measure E).toSphere.real univ * H 0 :=
        (hρ_eq.of_subset_closure hcont_sph continuousOn_const Ioo_subset_Icc_self
          (by rw [closure_Ioo hs.1.ne])) ⟨hs.1.le, le_rfl⟩
      have hs_v : ∫ θ : sphere (0 : E) 1, v (s • (θ : E)) ∂(volume : Measure E).toSphere =
          ∫ θ : sphere (0 : E) 1, H (s • (θ : E)) ∂(volume : Measure E).toSphere := by
        refine integral_congr_ae (ae_of_all _ fun θ ↦ (hHv ?_).symm)
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
          Real.norm_of_nonneg hs.1.le]
      rw [hs_v, hs_eq]
      exact mul_le_mul_of_nonneg_left hH0 measureReal_nonneg
    have hiv : IntegrableOn v (ball (0 : E) r) volume :=
      (hvc.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    have hball_int : ∫ z in ball (0 : E) r, v z ≤ volume.real (ball (0 : E) r) * v 0 := by
      set σ : ℝ := (volume : Measure E).toSphere.real univ
      rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hiv]
      have hconst_int : IntegrableOn
          (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) * (σ * v 0)) (Ioo 0 r) volume :=
        (((continuous_pow _).mul continuous_const).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hsphere_int : IntegrableOn
          (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) •
            ∫ θ : sphere (0 : E) 1, v (s • (θ : E)) ∂(volume : Measure E).toSphere)
          (Ioo 0 r) volume :=
        ((((continuous_pow _).continuousOn).smul
          (hvc.integral_toSphere_smul (μ := volume))).integrableOn_compact isCompact_Icc).mono_set
            Ioo_subset_Icc_self
      calc ∫ s in Ioo 0 r, s ^ (Module.finrank ℝ E - 1) •
              ∫ θ : sphere (0 : E) 1, v (s • (θ : E)) ∂(volume : Measure E).toSphere
          ≤ ∫ s in Ioo 0 r, s ^ (Module.finrank ℝ E - 1) * (σ * v 0) := by
              refine setIntegral_mono_on hsphere_int hconst_int measurableSet_Ioo fun s hs ↦ ?_
              exact mul_le_mul_of_nonneg_left (hsphere_le s hs) (pow_nonneg hs.1.le _)
        _ = (∫ s in Ioo 0 r, s ^ (Module.finrank ℝ E - 1)) * σ * v 0 := by
              rw [integral_mul_const, mul_assoc]
        _ = volume.real (ball (0 : E) r) * v 0 := by
              rw [TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := (volume : Measure E))]
    have hvpos : 0 < volume.real (ball x r) :=
      ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvpos,
      TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add u x r,
      Measure.addHaar_real_ball_center volume x r]
    simpa [v, zero_add] using hball_int

/-- A boundary function $f \colon E \to \mathrm{EReal}$ is **resolutive** on $D \subseteq E$ (with
respect to Cornea's controlled convergence) if there exist a harmonic function $h$ on $D$ and a
superharmonic control function $k$ on $D$ such that $h \xrightarrow{k} f$ on $D$. -/
def IsResolutiveControlled (D : Set E) (f : E → EReal) : Prop :=
  ∃ h k : E → ℝ, HarmonicOnNhd h D ∧ IsSuperharmonicOn k D ∧ TendstoControlled D h k f

/-- Explicit definitional unfolding of `InnerProductSpace.IsResolutiveControlled`. -/
theorem isResolutiveControlled_def (D : Set E) (f : E → EReal) :
    IsResolutiveControlled D f =
      (∃ h k : E → ℝ, HarmonicOnNhd h D ∧ IsSuperharmonicOn k D ∧ TendstoControlled D h k f) := by
  rw [IsResolutiveControlled]

/-- Logical characterization of `InnerProductSpace.IsResolutiveControlled`. -/
@[simp, grind =]
theorem isResolutiveControlled_iff {D : Set E} {f : E → EReal} :
    IsResolutiveControlled D f ↔
      ∃ h k : E → ℝ, HarmonicOnNhd h D ∧ IsSuperharmonicOn k D ∧ TendstoControlled D h k f := by
  rw [isResolutiveControlled_def]

/-! ### Controlled Dirichlet Uniqueness -/

/-- Upper-semicontinuous maximum principle step: if $u$ is harmonic on a bounded open subset $D$ of
a nontrivial finite-dimensional inner product space $E$, $k$ is superharmonic on $D$, and
$u \xrightarrow{k} 0$ on $D$, then $u(x) \le \varepsilon (1 + k(x))$ on $D$ for every
$\varepsilon > 0$. -/
private lemma le_eps_mul_one_add_of_tendstoControlled [Nontrivial E] {u k : E → ℝ} {D : Set E}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hu : HarmonicOnNhd u D)
    (hk : IsSuperharmonicOn k D) (hctrl : TendstoControlled D u k 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ x ∈ D, u x ≤ ε * (1 + k x) := by
  intro x₀ hx₀D
  by_contra! hlt
  let w : E → ℝ := fun x ↦ u x - ε * (1 + k x)
  have hwx₀ : 0 < w x₀ := sub_pos.mpr hlt
  let W : Set E := interior {x : E | x ∈ D → w x ≤ 0}
  have hfrW : frontier D ⊆ W := by
    intro y hy
    rw [mem_interior_iff_mem_nhds]
    have hlim := hctrl.tendsto_div_one_add_zero hD hy
    have hev : ∀ᶠ x in 𝓝[D] y, |u x / (1 + k x)| < ε :=
      (Metric.tendsto_nhds.mp hlim ε hε).mono fun x hx ↦ by rwa [Real.dist_eq, sub_zero] at hx
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with x hx hxD
    have hk0 : 0 ≤ k x := hctrl.1 x hxD
    have h1k : 0 < 1 + k x := by linarith
    have hux : u x < ε * (1 + k x) :=
      (div_lt_iff₀ h1k).mp ((le_abs_self _).trans_lt (hx hxD))
    exact (sub_lt_zero.mpr hux).le
  have hWD_nonpos : ∀ x ∈ W, x ∈ D → w x ≤ 0 := fun x hxW hxD ↦ interior_subset hxW hxD
  let F : Set E := closure D \ W
  have hFc : IsCompact F := hDb.isCompact_closure.diff isOpen_interior
  have hFD : F ⊆ D := by
    intro y ⟨hycl, hynW⟩
    by_contra hyD
    exact hynW (hfrW (hD.frontier_eq ▸ ⟨hycl, hyD⟩))
  have hx₀F : x₀ ∈ F := ⟨subset_closure hx₀D, fun hx₀W ↦ hwx₀.not_ge (hWD_nonpos x₀ hx₀W hx₀D)⟩
  have hw_usc : UpperSemicontinuousOn w D := by
    have hu_usc : UpperSemicontinuousOn u D := hu.continuousOn.upperSemicontinuousOn
    have hk_usc : UpperSemicontinuousOn (fun x ↦ -(ε * (1 + k x))) D := by
      intro x hx y hy
      have hy' : (-y - ε) / ε < k x := (div_lt_iff₀ hε).mpr (by linarith)
      filter_upwards [hk.1 x hx ((-y - ε) / ε) hy'] with z hz
      have := (div_lt_iff₀ hε).mp hz
      linarith
    simpa [w, sub_eq_add_neg] using hu_usc.add hk_usc
  obtain ⟨z, hzF, hzmax⟩ := (hw_usc.mono hFD).exists_isMaxOn ⟨x₀, hx₀F⟩ hFc
  set M : ℝ := w z
  have hM_pos : 0 < M := hwx₀.trans_le (hzmax hx₀F)
  have hw_le_M : ∀ x ∈ D, w x ≤ M := by
    intro x hxD
    by_cases hxW : x ∈ W
    · exact (hWD_nonpos x hxW hxD).trans hM_pos.le
    · exact hzmax ⟨subset_closure hxD, hxW⟩
  let S : Set E := F ∩ w ⁻¹' Ici M
  have hSc : IsClosed S := ((hw_usc.mono hFD).isCompact_inter_preimage_Ici hFc M).isClosed
  have hzS : z ∈ S := ⟨hzF, le_rfl⟩
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y hyS
    have hyD : y ∈ D := hFD hyS.1
    have hwy : w y = M := le_antisymm (hw_le_M y hyD) hyS.2
    obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hyD)
    refine mem_of_superset (ball_mem_nhds y hr) fun y' hy' ↦ ?_
    have hiu : IntegrableOn u (ball y r) volume :=
      ((hu.continuousOn.mono hrD).integrableOn_compact (isCompact_closedBall y r)).mono_set
        ball_subset_closedBall
    have hik : IntegrableOn k (ball y r) volume :=
      (hk.2.1.integrableOn_compact_subset hrD (isCompact_closedBall y r)).mono_set
        ball_subset_closedBall
    have h1k_int : IntegrableOn (fun q ↦ ε * (1 + k q)) (ball y r) volume :=
      ((integrableOn_const measure_ball_lt_top.ne).add hik).const_mul ε
    have hiw : IntegrableOn w (ball y r) volume := hiu.sub h1k_int
    have him : IntegrableOn (fun _ : E ↦ M) (ball y r) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hv_ball : 0 < volume.real (ball y r) :=
      ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
    have hu_int : ∫ q in ball y r, u q = volume.real (ball y r) * u y := by
      simpa [smul_eq_mul] using (hu.mono hrD).setIntegral_ball_eq (μ := volume)
    have hk_int : ∫ q in ball y r, k q ≤ volume.real (ball y r) * k y := by
      have hk_avg := hk.2.2 y hyD r hr hrD
      rw [← measure_smul_setAverage k measure_ball_lt_top.ne, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hk_avg hv_ball.le
    have hw_int : volume.real (ball y r) * M ≤ ∫ q in ball y r, w q := by
      have hc1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (ball y r) volume :=
        integrableOn_const measure_ball_lt_top.ne
      have hw_decomp : ∫ q in ball y r, w q =
          (∫ q in ball y r, u q) - ε * (volume.real (ball y r) * 1 + ∫ q in ball y r, k q) := by
        change ∫ q in ball y r, (u q - ε * ((fun _ ↦ (1 : ℝ)) q + k q)) = _
        rw [integral_sub hiu h1k_int, integral_const_mul, integral_add hc1 hik,
          setIntegral_const, smul_eq_mul]
      rw [hw_decomp, hu_int, ← hwy]
      simp only [w, mul_one]
      nlinarith
    have hM_int : ∫ _q in ball y r, M ≤ ∫ q in ball y r, w q := by
      simpa [setIntegral_const, smul_eq_mul] using hw_int
    have hle_ae : w ≤ᵐ[volume.restrict (ball y r)] fun _ ↦ M :=
      ae_restrict_of_forall_mem measurableSet_ball fun q hq ↦
        hw_le_M q (hrD (ball_subset_closedBall hq))
    have hae : w =ᵐ[volume.restrict (ball y r)] fun _ ↦ M :=
      (integral_eq_iff_of_ae_le hiw him hle_ae).mp
        (le_antisymm (integral_mono_ae hiw him hle_ae) hM_int)
    have hy'D : y' ∈ D := hrD (ball_subset_closedBall hy')
    have hwy' : w y' = M := by
      by_contra hne
      have hlt' : w y' < M := lt_of_le_of_ne (hw_le_M y' hy'D) hne
      have husc_y' : ∀ᶠ q in 𝓝 y', w q < (w y' + M) / 2 := by
        have hwithin := hw_usc y' hy'D ((w y' + M) / 2) (by linarith)
        rwa [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hy'D)] at hwithin
      have hnhd : ball y r ∩ {q | w q < (w y' + M) / 2} ∈ 𝓝 y' :=
        Filter.inter_mem (isOpen_ball.mem_nhds hy') husc_y'
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnhd
      have hnull : volume (ball y r ∩ {q | w q ≠ M}) = 0 := by
        have hres : (volume.restrict (ball y r)) {q | w q ≠ M} = 0 := ae_iff.mp hae
        rwa [Measure.restrict_apply' measurableSet_ball, Set.inter_comm] at hres
      have hball_sub : ball y' ρ ⊆ ball y r ∩ {q | w q ≠ M} := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := hρ_sub hq
        exact ⟨hq1, by simp only [mem_ofPred_eq] at hq2 ⊢; linarith⟩
      exact (measure_ball_pos volume y' hρ).ne' (measure_mono_null hball_sub hnull)
    refine ⟨⟨subset_closure hy'D, fun hy'W ↦ ?_⟩, hwy'.symm.le⟩
    linarith [hWD_nonpos y' hy'W hy'D]
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨z, hzS⟩
  exact NormedSpace.unbounded_univ ℝ E (hS_univ ▸ hDb.subset (inter_subset_left.trans hFD))

/-- **Harmonic zero-uniqueness under controlled boundary convergence** (Cornea 1998; Beznea 2011,
Corollary 4.3): if $D$ is a bounded open subset of a nontrivial finite-dimensional real inner
product space $E$ and $u \colon E \to \mathbb{R}$ is harmonic on $D$ and converges to $0$
controlled by a superharmonic function $k$ on $D$, then $u = 0$ on $D$. -/
theorem HarmonicOnNhd.eqOn_zero_of_tendstoControlled [Nontrivial E] {u k : E → ℝ} {D : Set E}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hu : HarmonicOnNhd u D)
    (hk : IsSuperharmonicOn k D) (hctrl : TendstoControlled D u k 0) :
    EqOn u 0 D := by
  have hpos : ∀ ε > 0, ∀ x ∈ D, u x ≤ ε * (1 + k x) := fun ε hε ↦
    le_eps_mul_one_add_of_tendstoControlled hD hDb hu hk hctrl hε
  have hctrl_neg : TendstoControlled D (-u) k 0 := by
    simpa using hctrl.neg
  have hneg : ∀ ε > 0, ∀ x ∈ D, -u x ≤ ε * (1 + k x) := fun ε hε ↦
    le_eps_mul_one_add_of_tendstoControlled hD hDb hu.neg hk hctrl_neg hε
  intro x hxD
  simp only [Pi.zero_apply]
  by_contra hne
  have habs : 0 < |u x| := abs_pos.mpr hne
  have hk0 : 0 ≤ k x := hctrl.1 x hxD
  have h1k : 0 < 1 + k x := by linarith
  let ε : ℝ := |u x| / (2 * (1 + k x))
  have hε : 0 < ε := div_pos habs (by positivity)
  have hle : |u x| ≤ ε * (1 + k x) := abs_le.mpr ⟨by linarith [hneg ε hε x hxD], hpos ε hε x hxD⟩
  have heq : ε * (1 + k x) = |u x| / 2 := by
    simp only [ε]
    field_simp [h1k.ne']
  linarith

/-- **Uniqueness of solutions to the controlled Dirichlet problem** (Cornea 1998; Beznea 2011,
Corollary 4.3): for any extended-real boundary data $f \colon E \to \mathrm{EReal}$ on a bounded
open subset $D$ of a nontrivial finite-dimensional inner product space $E$, if $h_1, h_2$ are
harmonic on $D$ and satisfy $h_1 \xrightarrow{k_1} f$ and $h_2 \xrightarrow{k_2} f$ on $D$ for
superharmonic control functions $k_1, k_2$ on $D$, then $h_1 = h_2$ on $D$. -/
theorem HarmonicOnNhd.eqOn_of_tendstoControlled [Nontrivial E] {h₁ h₂ k₁ k₂ : E → ℝ}
    {f : E → EReal} {D : Set E} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hh₁ : HarmonicOnNhd h₁ D) (hh₂ : HarmonicOnNhd h₂ D)
    (hk₁ : IsSuperharmonicOn k₁ D) (hk₂ : IsSuperharmonicOn k₂ D)
    (hc₁ : TendstoControlled D h₁ k₁ f) (hc₂ : TendstoControlled D h₂ k₂ f) :
    EqOn h₁ h₂ D := by
  have hdiff_ctrl : TendstoControlled D (h₁ - h₂) (k₁ + k₂) 0 := hc₁.sub_self_zero hD hc₂
  have hzero := (hh₁.sub hh₂).eqOn_zero_of_tendstoControlled hD hDb (hk₁.add hk₂) hdiff_ctrl
  intro x hxD
  exact sub_eq_zero.mp (hzero hxD)

/-! ### Domain-Authentic Benchmarks and Dimensional Sharpness -/

/-- **Positive 3D benchmark (unbounded Newtonian control at a polar puncture with $+\infty$
boundary value)**: on the punctured unit ball $D = B(0, 1) \setminus \{0\} \subset \mathbb{R}^3$,
the control function $k(x) = \|x\|^{-1} - 1$ is strictly positive and superharmonic (indeed
harmonic) on $D$, diverges to $+\infty$ at $0$, and controls the convergence of any constant
harmonic function $c \in \mathbb{R}$ to the extended-real boundary datum equal to $c$ on $S^2$ and
$\top$ ($+\infty$) at the puncture $0$. -/
theorem tendstoControlled_punctured_ball_three (c : ℝ) :
    let D : Set (EuclideanSpace ℝ (Fin 3)) :=
      ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {(0 : EuclideanSpace ℝ (Fin 3))}
    let k : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖⁻¹ - 1
    let f : EuclideanSpace ℝ (Fin 3) → EReal :=
      fun y ↦ if y = 0 then ⊤ else (c : EReal)
    IsSuperharmonicOn k D ∧ (∀ x ∈ D, 0 < k x) ∧
      TendstoControlled D (fun _ ↦ c) k f := by
  intro D k f
  have hD_open : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hk_eq : EqOn k (fun x ↦ (4 * Real.pi) • TauCeti.newtonianKernel 3 (x - 0) - 1)
      ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) := by
    intro x hx
    simp only [k, sub_zero, TauCeti.newtonianKernel_three, smul_eq_mul]
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hx)
    field_simp [Real.pi_ne_zero, hx0]
  have hk_harm : HarmonicOnNhd k D := by
    have h1 : HarmonicOnNhd
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ (4 * Real.pi) • TauCeti.newtonianKernel 3 (x - 0) - 1)
        ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ) :=
      ((TauCeti.harmonicOnNhd_newtonianKernel_sub 3 0).const_smul (c := 4 * Real.pi)).sub
        (harmonicOnNhd_const 1)
    intro x hx
    have hx0 : x ∈ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _) := hx.2
    refine (harmonicAt_congr_nhds ?_).mpr (h1 x hx0)
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
    exact hk_eq hy
  have hk_pos : ∀ x ∈ D, 0 < k x := by
    intro x ⟨hx_ball, hx_ne⟩
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hx_ne)
    have hnorm_lt : ‖x‖ < 1 := by simpa using hx_ball
    exact sub_pos.mpr (one_lt_inv₀ hnorm_pos |>.mpr hnorm_lt)
  refine ⟨hk_harm.isSuperharmonicOn hD_open, hk_pos, fun x hx ↦ (hk_pos x hx).le,
    fun A hAD y ⟨hy_fr, hy_cl⟩ ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    have hktop : Tendsto k (𝓝[A] (0 : EuclideanSpace ℝ (Fin 3))) atTop := by
      rw [Filter.tendsto_atTop]
      intro L
      let r : ℝ := (max L 0 + 2)⁻¹
      have hr_pos : 0 < r := by positivity
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hr_pos),
        self_mem_nhdsWithin] with x hx_ball hxA
      have hx_ne : x ≠ 0 := (hAD hxA).2
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hnorm_lt : ‖x‖ < r := by simpa using hx_ball
      have hinv_gt : r⁻¹ < ‖x‖⁻¹ := (inv_lt_inv₀ hr_pos hnorm_pos).mpr hnorm_lt
      simp only [k, r, inv_inv] at hinv_gt ⊢
      linarith [le_max_left L 0]
    constructor
    · rintro ⟨M, hM⟩
      have hne : (𝓝[A] (0 : EuclideanSpace ℝ (Fin 3))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hy_cl
      have hgt : ∀ᶠ x in 𝓝[A] (0 : EuclideanSpace ℝ (Fin 3)), M + 1 ≤ k x :=
        (Filter.tendsto_atTop.mp hktop) (M + 1)
      obtain ⟨x, hx1, hx2⟩ := (hM.and hgt).exists
      linarith
    · intro _
      have h1k : Tendsto (fun x ↦ 1 + k x) (𝓝[A] 0) atTop :=
        tendsto_const_nhds.add_atTop hktop
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1k)
  · simp only [f, hy0, ite_false]
    constructor
    · intro _
      exact ⟨EReal.coe_ne_bot c, EReal.coe_ne_top c, by simpa using tendsto_const_nhds⟩
    · intro htop
      have h1k : Tendsto (fun x ↦ 1 + k x) (𝓝[A] y) atTop :=
        tendsto_const_nhds.add_atTop htop
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1k)

/-- **Sharpness of `[Nontrivial E]` in `eqOn_zero_of_tendstoControlled`**: on the zero-dimensional
Euclidean space `EuclideanSpace ℝ (Fin 0)`, the full space $D = \mathrm{univ}$ is bounded and open
with empty frontier, so the constant function $u \equiv 1$ is harmonic on $D$ and satisfies
$u \xrightarrow{0} 0$ on $D$, yet $u \neq 0$ on $D$. -/
theorem not_eqOn_zero_of_tendstoControlled_fin_zero :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 0))) (u k : EuclideanSpace ℝ (Fin 0) → ℝ),
      IsOpen D ∧ Bornology.IsBounded D ∧ HarmonicOnNhd u D ∧
        IsSuperharmonicOn k D ∧ TendstoControlled D u k 0 ∧ ¬ EqOn u 0 D := by
  have hb : Bornology.IsBounded (univ : Set (EuclideanSpace ℝ (Fin 0))) :=
    (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 0))) (r := 1)).subset fun x _ ↦ by
      rw [Subsingleton.elim x 0]
      simp
  refine ⟨univ, fun _ ↦ 1, 0, isOpen_univ, hb,
    harmonicOnNhd_const 1, isSuperharmonicOn_zero isOpen_univ, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ le_rfl, fun A _ y hy ↦ ?_⟩
    simp at hy
  · intro heq
    have := heq (mem_univ (0 : EuclideanSpace ℝ (Fin 0)))
    norm_num at this

end Superharmonic

end InnerProductSpace
