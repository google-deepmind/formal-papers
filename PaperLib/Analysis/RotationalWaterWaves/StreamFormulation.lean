module

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Steady Euler Water-Wave Formulation, Relative Stream Function, and Bernoulli Reconstruction

This module develops two-dimensional steady rotational water waves over a flat bed $y = -d$ in a
frame moving horizontally at wave speed $c \in \mathbb{R}$. Building on
`PaperLib.Analysis.Numerical.StreamVorticity`, we formalize the open and closed fluid domains and
their closure and connectedness, the relative stream-function velocity representation, the steady
moving-frame Euler system and free-boundary water-wave problem, the Bernoulli hydraulic head and
stream pressure, the semilinear elliptic stream-function problem, curried $C^2$ Schwarz symmetry and
planar chain rules, Bernoulli head conservation, exact stream-to-Euler reconstruction, and Couette
constant-vorticity witnesses.

## Main declarations

- `WaterWave.fluidDomain`, `WaterWave.closedFluidDomain`, `WaterWave.isOpen_fluidDomain`,
  `WaterWave.isClosed_closedFluidDomain`, `WaterWave.closure_fluidDomain_eq_closedFluidDomain`,
  `WaterWave.isConnected_fluidDomain`, `WaterWave.isPreconnected_fluidDomain`: open and closed
  planar fluid domains over $y = -d$ and their closure and connectedness.
- `WaterWave.waveVelU`, `WaterWave.waveVelV`, `WaterWave.SatisfiesSteadyMovingEulerOn`,
  `WaterWave.SatisfiesEulerWaterWave`: stream velocity components and moving-frame Euler systems.
- `WaterWave.bernoulliHead`, `WaterWave.streamPressure`, `WaterWave.SatisfiesStreamWaterWave`:
  Bernoulli head, stream pressure, and the free-boundary stream-function vorticity problem.
- `WaterWave.hasDerivAt_curried_comp`,
  `WaterWave.curriedPartialXY_eq_curriedPartialYX_of_contDiffAt`,
  `WaterWave.curriedPartialXY_eq_curriedPartialYX_of_contDiff`: curried planar chain rule and
  $C^2$ Schwarz symmetry.
- `WaterWave.curriedDiv2D_waveVel_eq_zero_of_comm`,
  `WaterWave.curriedScalarCurl2D_waveVel_eq_neg_laplacian2D`,
  `WaterWave.waveVel_kinematic_surface_of_const`, `WaterWave.waveVel_kinematic_bed_of_const`:
  solenoidality, vorticity-Laplacian identity, and kinematic boundary equivalence.
- `WaterWave.curriedPartialX_bernoulliHead_of_euler`,
  `WaterWave.curriedPartialY_bernoulliHead_of_euler`,
  `WaterWave.convective_bernoulliHead_eq_zero_of_euler`,
  `WaterWave.bernoulliHead_add_vorticityPrimitive_eq_on_of_isPreconnected`: Bernoulli head gradient
  and constancy of $E_{\mathrm{head}} + \Gamma \circ \psi$ on preconnected open sets.
- `WaterWave.satisfiesSteadyMovingEulerOn_of_streamWaterWave`,
  `WaterWave.satisfiesEulerWaterWave_of_streamWaterWave`, `WaterWave.couetteStream`,
  `WaterWave.satisfiesStreamWaterWave_couetteStream`,
  `WaterWave.satisfiesEulerWaterWave_couetteStream`: stream-to-Euler reconstruction and Couette
  laminar witnesses.

## References

* Fengquan Li, Fei Xu, Yong Zhang, *The symmetry for two class of steady stratified periodic
  water waves*, arXiv:2204.12671 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace WaterWave

open Set
open scoped ContDiff Topology

/-! ### Fluid domains and topological properties -/

section FluidDomain

/-- Open planar fluid domain $\Omega_{\mathrm{fluid}}(d, \eta) = \{(x, y) \in \mathbb{R}^2 :
-d < y < \eta(x)\}$ bounded below by the flat bed $y = -d$ and above by the free surface
$y = \eta(x)$. -/
def fluidDomain (d : ℝ) (η : ℝ → ℝ) : Set (ℝ × ℝ) := {q | -d < q.2 ∧ q.2 < η q.1}

/-- Definitional set formula for `fluidDomain`. -/
lemma fluidDomain_def (d : ℝ) (η : ℝ → ℝ) :
    fluidDomain d η = {q | -d < q.2 ∧ q.2 < η q.1} := rfl

/-- Membership characterization of `fluidDomain`. -/
@[simp, grind =]
lemma mem_fluidDomain {d : ℝ} {η : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ fluidDomain d η ↔ -d < q.2 ∧ q.2 < η q.1 := Iff.rfl

/-- Closed planar fluid domain $\overline{\Omega}_{\mathrm{fluid}}(d, \eta) =
\{(x, y) \in \mathbb{R}^2 : -d \le y \le \eta(x)\}$ over the flat bed $y = -d$. -/
def closedFluidDomain (d : ℝ) (η : ℝ → ℝ) : Set (ℝ × ℝ) := {q | -d ≤ q.2 ∧ q.2 ≤ η q.1}

/-- Definitional set formula for `closedFluidDomain`. -/
lemma closedFluidDomain_def (d : ℝ) (η : ℝ → ℝ) :
    closedFluidDomain d η = {q | -d ≤ q.2 ∧ q.2 ≤ η q.1} := rfl

/-- Membership characterization of `closedFluidDomain`. -/
@[simp, grind =]
lemma mem_closedFluidDomain {d : ℝ} {η : ℝ → ℝ} {q : ℝ × ℝ} :
    q ∈ closedFluidDomain d η ↔ -d ≤ q.2 ∧ q.2 ≤ η q.1 := Iff.rfl

/-- Every point of the open fluid domain lies in the closed fluid domain. -/
theorem fluidDomain_subset_closedFluidDomain (d : ℝ) (η : ℝ → ℝ) :
    fluidDomain d η ⊆ closedFluidDomain d η := fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.le, h₂.le⟩

/-- When the free-surface profile $\eta : \mathbb{R} \to \mathbb{R}$ is continuous, the open fluid
domain $\Omega_{\mathrm{fluid}}(d, \eta)$ is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_fluidDomain {d : ℝ} {η : ℝ → ℝ} (hη : Continuous η) : IsOpen (fluidDomain d η) :=
  (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (hη.comp continuous_fst))

/-- When the free-surface profile $\eta : \mathbb{R} \to \mathbb{R}$ is continuous, the closed
fluid domain $\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$ is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_closedFluidDomain {d : ℝ} {η : ℝ → ℝ} (hη : Continuous η) :
    IsClosed (closedFluidDomain d η) :=
  (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd (hη.comp continuous_fst))

/-- When $\eta$ is continuous and strictly above the flat bed ($\eta(x) > -d$ for all
$x \in \mathbb{R}$), the topological closure of $\Omega_{\mathrm{fluid}}(d, \eta)$ equals
$\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$. -/
theorem closure_fluidDomain_eq_closedFluidDomain {d : ℝ} {η : ℝ → ℝ}
    (hη : Continuous η) (hd : ∀ x, -d < η x) :
    closure (fluidDomain d η) = closedFluidDomain d η := by
  refine Subset.antisymm ((isClosed_closedFluidDomain hη).closure_subset_iff.mpr
    (fluidDomain_subset_closedFluidDomain d η)) ?_
  rintro ⟨x, y⟩ ⟨hy₁, hy₂⟩
  have hy_cl : y ∈ closure (Ioo (-d) (η x)) := by rw [closure_Ioo (hd x).ne]; exact ⟨hy₁, hy₂⟩
  rw [mem_closure_iff] at hy_cl ⊢
  intro U hU hxyU
  obtain ⟨y', hy'U, hy'Ioo⟩ := hy_cl _ (hU.preimage (by fun_prop)) hxyU
  exact ⟨(x, y'), hy'U, hy'Ioo⟩

/-- When $\eta$ is continuous and strictly above the flat bed ($\eta(x) > -d$ for all
$x \in \mathbb{R}$), the open fluid domain $\Omega_{\mathrm{fluid}}(d, \eta)$ is connected. -/
theorem isConnected_fluidDomain {d : ℝ} {η : ℝ → ℝ}
    (hη : Continuous η) (hd : ∀ x, -d < η x) : IsConnected (fluidDomain d η) := by
  refine ⟨⟨(0, (-d + η 0) / 2), by constructor <;> linarith [hd 0]⟩, ?_⟩
  let mid : ℝ → ℝ × ℝ := fun x ↦ (x, (-d + η x) / 2)
  have hmid_pre : IsPreconnected (range mid) := isPreconnected_range (by fun_prop)
  have hmid_sub : range mid ⊆ fluidDomain d η := by
    rintro _ ⟨x, rfl⟩; dsimp only [mid]; exact ⟨by linarith [hd x], by linarith [hd x]⟩
  have hfib : ∀ q ∈ fluidDomain d η,
      (fun y' : ℝ ↦ (q.1, y')) '' Ioo (-d) (η q.1) ⊆ fluidDomain d η ∧
      q ∈ (fun y' : ℝ ↦ (q.1, y')) '' Ioo (-d) (η q.1) ∧
      mid q.1 ∈ (fun y' : ℝ ↦ (q.1, y')) '' Ioo (-d) (η q.1) ∧
      IsPreconnected ((fun y' : ℝ ↦ (q.1, y')) '' Ioo (-d) (η q.1)) := by
    rintro ⟨x, y⟩ ⟨hy₁, hy₂⟩
    refine ⟨?_, ⟨y, ⟨hy₁, hy₂⟩, rfl⟩,
      ⟨(-d + η x) / 2, ⟨by linarith [hd x], by linarith [hd x]⟩, rfl⟩,
      isPreconnected_Ioo.image _ (Continuous.continuousOn (by fun_prop))⟩
    rintro _ ⟨y', ⟨hy'₁, hy'₂⟩, rfl⟩; exact ⟨hy'₁, hy'₂⟩
  refine isPreconnected_of_forall_pair fun q₁ hq₁ q₂ hq₂ ↦ ?_
  obtain ⟨h1_sub, h1_mem, h1_mid, h1_pre⟩ := hfib q₁ hq₁
  obtain ⟨h2_sub, h2_mem, h2_mid, h2_pre⟩ := hfib q₂ hq₂
  have hS1M : IsPreconnected (((fun y' : ℝ ↦ (q₁.1, y')) '' Ioo (-d) (η q₁.1)) ∪ range mid) :=
    h1_pre.union (mid q₁.1) h1_mid ⟨q₁.1, rfl⟩ hmid_pre
  exact ⟨_, union_subset (union_subset h1_sub hmid_sub) h2_sub,
    Or.inl (Or.inl h1_mem), Or.inr h2_mem,
    hS1M.union (mid q₂.1) (Or.inr ⟨q₂.1, rfl⟩) h2_mid h2_pre⟩

/-- When $\eta$ is continuous and strictly above the flat bed ($\eta(x) > -d$ for all
$x \in \mathbb{R}$), the open fluid domain $\Omega_{\mathrm{fluid}}(d, \eta)$ is preconnected. -/
theorem isPreconnected_fluidDomain {d : ℝ} {η : ℝ → ℝ}
    (hη : Continuous η) (hd : ∀ x, -d < η x) : IsPreconnected (fluidDomain d η) :=
  (isConnected_fluidDomain hη hd).isPreconnected

end FluidDomain

/-! ### Relative stream velocity, Euler water-wave system, and stream-function problem -/

section Definitions

/-- Eulerian horizontal velocity $u_{\mathrm{wave}}(\psi, c, x, y) = c + \partial_y \psi(x, y)$
associated to a relative stream function $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ in a
frame moving horizontally at speed $c \in \mathbb{R}$. -/
def waveVelU (ψ : ℝ → ℝ → ℝ) (c x y : ℝ) : ℝ := c + curriedPartialY ψ x y

/-- Definitional function formula for `waveVelU`. -/
lemma waveVelU_def (ψ : ℝ → ℝ → ℝ) (c : ℝ) :
    waveVelU ψ c = fun x y ↦ c + curriedPartialY ψ x y := rfl

/-- Pointwise evaluation of `waveVelU`. -/
@[simp, grind =]
lemma waveVelU_apply (ψ : ℝ → ℝ → ℝ) (c x y : ℝ) : waveVelU ψ c x y = c + curriedPartialY ψ x y :=
  rfl

/-- In the moving frame, the horizontal relative velocity $u_{\mathrm{wave}}(\psi, c, x, y) - c$
equals $\partial_y \psi(x, y)$. -/
@[grind =]
theorem waveVelU_sub_speed (ψ : ℝ → ℝ → ℝ) (c x y : ℝ) :
    waveVelU ψ c x y - c = curriedPartialY ψ x y := add_sub_cancel_left c (curriedPartialY ψ x y)

/-- Eulerian vertical velocity $v_{\mathrm{wave}}(\psi, x, y) = -\partial_x \psi(x, y)$ associated
to a relative stream function $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
def waveVelV (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := -curriedPartialX ψ x y

/-- Definitional function formula for `waveVelV`. -/
lemma waveVelV_def (ψ : ℝ → ℝ → ℝ) : waveVelV ψ = fun x y ↦ -curriedPartialX ψ x y := rfl

/-- Pointwise evaluation of `waveVelV`. -/
@[simp, grind =]
lemma waveVelV_apply (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : waveVelV ψ x y = -curriedPartialX ψ x y := rfl

/-- Steady moving-frame 2D Euler equations on $S \subseteq \mathbb{R}^2$ at speed $c$ and gravity
$g$: $\partial_x u + \partial_y v = 0$ and steady horizontal/vertical momentum balance. -/
def SatisfiesSteadyMovingEulerOn (S : Set (ℝ × ℝ)) (c g : ℝ) (u v P : ℝ → ℝ → ℝ) : Prop :=
  ∀ q ∈ S, curriedDiv2D u v q.1 q.2 = 0 ∧
    ((u q.1 q.2 - c) * curriedPartialX u q.1 q.2 + v q.1 q.2 * curriedPartialY u q.1 q.2 =
      -curriedPartialX P q.1 q.2) ∧
    ((u q.1 q.2 - c) * curriedPartialX v q.1 q.2 + v q.1 q.2 * curriedPartialY v q.1 q.2 =
      -curriedPartialY P q.1 q.2 - g)

/-- Definitional unfolding of `SatisfiesSteadyMovingEulerOn`. -/
@[simp, grind =]
lemma satisfiesSteadyMovingEulerOn_iff {S : Set (ℝ × ℝ)} {c g : ℝ} {u v P : ℝ → ℝ → ℝ} :
    SatisfiesSteadyMovingEulerOn S c g u v P ↔ ∀ q ∈ S, curriedDiv2D u v q.1 q.2 = 0 ∧
      ((u q.1 q.2 - c) * curriedPartialX u q.1 q.2 + v q.1 q.2 * curriedPartialY u q.1 q.2 =
        -curriedPartialX P q.1 q.2) ∧
      ((u q.1 q.2 - c) * curriedPartialX v q.1 q.2 + v q.1 q.2 * curriedPartialY v q.1 q.2 =
        -curriedPartialY P q.1 q.2 - g) := Iff.rfl

/-- Incompressibility $\partial_x u + \partial_y v = 0$ at an interior point $q \in S$. -/
theorem SatisfiesSteadyMovingEulerOn.div_eq_zero {S : Set (ℝ × ℝ)} {c g : ℝ} {u v P : ℝ → ℝ → ℝ}
    (h : SatisfiesSteadyMovingEulerOn S c g u v P) {q : ℝ × ℝ} (hq : q ∈ S) :
    curriedDiv2D u v q.1 q.2 = 0 := (h q hq).1

/-- Horizontal steady moving-frame Euler momentum equation at $q \in S$. -/
theorem SatisfiesSteadyMovingEulerOn.horiz_momentum {S : Set (ℝ × ℝ)} {c g : ℝ} {u v P : ℝ → ℝ → ℝ}
    (h : SatisfiesSteadyMovingEulerOn S c g u v P) {q : ℝ × ℝ} (hq : q ∈ S) :
    (u q.1 q.2 - c) * curriedPartialX u q.1 q.2 + v q.1 q.2 * curriedPartialY u q.1 q.2 =
      -curriedPartialX P q.1 q.2 := (h q hq).2.1

/-- Vertical steady moving-frame Euler momentum equation at $q \in S$. -/
theorem SatisfiesSteadyMovingEulerOn.vert_momentum {S : Set (ℝ × ℝ)} {c g : ℝ} {u v P : ℝ → ℝ → ℝ}
    (h : SatisfiesSteadyMovingEulerOn S c g u v P) {q : ℝ × ℝ} (hq : q ∈ S) :
    (u q.1 q.2 - c) * curriedPartialX v q.1 q.2 + v q.1 q.2 * curriedPartialY v q.1 q.2 =
      -curriedPartialY P q.1 q.2 - g := (h q hq).2.2

/-- Restriction of `SatisfiesSteadyMovingEulerOn` to a subset $S \subseteq T$. -/
theorem SatisfiesSteadyMovingEulerOn.mono {S T : Set (ℝ × ℝ)} {c g : ℝ} {u v P : ℝ → ℝ → ℝ}
    (h : SatisfiesSteadyMovingEulerOn T c g u v P) (hST : S ⊆ T) :
    SatisfiesSteadyMovingEulerOn S c g u v P := fun q hq ↦ h q (hST hq)

/-- Free-boundary steady Euler water-wave system over $y = -d$ at gravity $g$ and speed $c$:
$\eta(x) > -d$, interior Euler balance on $\Omega_{\mathrm{fluid}}(d, \eta)$, bed impermeability
$v(x, -d) = 0$, kinematic surface $v(x, \eta(x)) = (u(x, \eta(x)) - c)\eta'(x)$, and $P(x, \eta(x))
= 0$. -/
def SatisfiesEulerWaterWave (d g c : ℝ) (η : ℝ → ℝ) (u v P : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, -d < η x) ∧ SatisfiesSteadyMovingEulerOn (fluidDomain d η) c g u v P ∧
    (∀ x : ℝ, v x (-d) = 0) ∧ (∀ x : ℝ, v x (η x) = (u x (η x) - c) * deriv η x) ∧
    (∀ x : ℝ, P x (η x) = 0)

/-- Definitional unfolding of `SatisfiesEulerWaterWave`. -/
@[simp, grind =]
lemma satisfiesEulerWaterWave_iff {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ} :
    SatisfiesEulerWaterWave d g c η u v P ↔
      (∀ x : ℝ, -d < η x) ∧ SatisfiesSteadyMovingEulerOn (fluidDomain d η) c g u v P ∧
        (∀ x : ℝ, v x (-d) = 0) ∧ (∀ x : ℝ, v x (η x) = (u x (η x) - c) * deriv η x) ∧
        (∀ x : ℝ, P x (η x) = 0) := Iff.rfl

/-- Strict positivity of fluid depth $\eta(x) > -d$ for an Euler water wave. -/
theorem SatisfiesEulerWaterWave.bed_lt_surface {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ}
    (h : SatisfiesEulerWaterWave d g c η u v P) (x : ℝ) : -d < η x := h.1 x

/-- Interior steady moving-frame Euler equations on $\Omega_{\mathrm{fluid}}(d, \eta)$. -/
theorem SatisfiesEulerWaterWave.eulerOn {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ}
    (h : SatisfiesEulerWaterWave d g c η u v P) :
    SatisfiesSteadyMovingEulerOn (fluidDomain d η) c g u v P := h.2.1

/-- Kinematic flat-bed impermeability $v(x, -d) = 0$. -/
theorem SatisfiesEulerWaterWave.kinematic_bed {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ}
    (h : SatisfiesEulerWaterWave d g c η u v P) (x : ℝ) : v x (-d) = 0 := h.2.2.1 x

/-- Kinematic free-surface condition $v(x, \eta(x)) = (u(x, \eta(x)) - c)\eta'(x)$. -/
theorem SatisfiesEulerWaterWave.kinematic_surface {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ}
    (h : SatisfiesEulerWaterWave d g c η u v P) (x : ℝ) :
    v x (η x) = (u x (η x) - c) * deriv η x := h.2.2.2.1 x

/-- Dynamic free-surface pressure normalization $P(x, \eta(x)) = 0$. -/
theorem SatisfiesEulerWaterWave.dynamic_surface {d g c : ℝ} {η : ℝ → ℝ} {u v P : ℝ → ℝ → ℝ}
    (h : SatisfiesEulerWaterWave d g c η u v P) (x : ℝ) : P x (η x) = 0 := h.2.2.2.2 x

/-- Bernoulli hydraulic head
$E_{\mathrm{head}}(u, v, P, c, d, g, x, y) = \frac{1}{2}((u(x, y) - c)^2 + v(x, y)^2) + P(x, y) +
g(y + d)$ in the moving frame. -/
def bernoulliHead (u v P : ℝ → ℝ → ℝ) (c d g x y : ℝ) : ℝ :=
  ((u x y - c) ^ 2 + v x y ^ 2) / 2 + P x y + g * (y + d)

/-- Definitional function formula for `bernoulliHead`. -/
lemma bernoulliHead_def (u v P : ℝ → ℝ → ℝ) (c d g : ℝ) :
    bernoulliHead u v P c d g = fun x y ↦ ((u x y - c) ^ 2 + v x y ^ 2) / 2 + P x y + g * (y + d) :=
  rfl

/-- Pointwise evaluation of `bernoulliHead`. -/
@[simp, grind =]
lemma bernoulliHead_apply (u v P : ℝ → ℝ → ℝ) (c d g x y : ℝ) :
    bernoulliHead u v P c d g x y = ((u x y - c) ^ 2 + v x y ^ 2) / 2 + P x y + g * (y + d) := rfl

/-- Bernoulli stream pressure recovered from a relative stream function $\psi$, a vorticity
primitive $\Gamma : \mathbb{R} \to \mathbb{R}$, depth $d$, gravity $g$, and Bernoulli constant
$Q \in \mathbb{R}$:
$P_{\mathrm{stream}}(\psi, \Gamma, d, g, Q, x, y) =
\frac{Q}{2} - \frac{1}{2}((\partial_x \psi)^2 + (\partial_y \psi)^2) - g(y + d) -
\Gamma(\psi(x, y)) + \Gamma(0)$. -/
def streamPressure (ψ : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) (d g Q x y : ℝ) : ℝ :=
  Q / 2 - (curriedPartialX ψ x y ^ 2 + curriedPartialY ψ x y ^ 2) / 2 -
    g * (y + d) - Γ (ψ x y) + Γ 0

/-- Definitional function formula for `streamPressure`. -/
lemma streamPressure_def (ψ : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) (d g Q : ℝ) :
    streamPressure ψ Γ d g Q = fun x y ↦
      Q / 2 - (curriedPartialX ψ x y ^ 2 + curriedPartialY ψ x y ^ 2) / 2 -
        g * (y + d) - Γ (ψ x y) + Γ 0 := rfl

/-- Pointwise evaluation of `streamPressure`. -/
@[simp, grind =]
lemma streamPressure_apply (ψ : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) (d g Q x y : ℝ) :
    streamPressure ψ Γ d g Q x y =
      Q / 2 - (curriedPartialX ψ x y ^ 2 + curriedPartialY ψ x y ^ 2) / 2 -
        g * (y + d) - Γ (ψ x y) + Γ 0 := rfl

/-- Free-boundary stream-function water-wave system with bed depth $d$, gravity $g$, relative mass
flux $p_0 < 0$, Bernoulli constant $Q$, and vorticity function $\gamma : \mathbb{R} \to \mathbb{R}$:
strictly positive fluid depth $\eta(x) > -d$, interior semilinear elliptic vorticity equation
$\Delta \psi = -\gamma(\psi)$ on $\Omega_{\mathrm{fluid}}(d, \eta)$, normalized Dirichlet boundary
values $\psi(x, \eta(x)) = 0$ and $\psi(x, -d) = -p_0$, and quadratic Bernoulli free-surface
relation $|\nabla \psi(x, \eta(x))|^2 + 2 g(\eta(x) + d) = Q$. -/
def SatisfiesStreamWaterWave (d g p₀ Q : ℝ) (γ : ℝ → ℝ) (η : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  p₀ < 0 ∧ (∀ x : ℝ, -d < η x) ∧
    (∀ q ∈ fluidDomain d η, curriedLaplacian2D ψ q.1 q.2 = -γ (ψ q.1 q.2)) ∧
    (∀ x : ℝ, ψ x (η x) = 0) ∧ (∀ x : ℝ, ψ x (-d) = -p₀) ∧
    (∀ x : ℝ, curriedPartialX ψ x (η x) ^ 2 + curriedPartialY ψ x (η x) ^ 2 + 2 * g * (η x + d) = Q)

/-- Definitional unfolding of `SatisfiesStreamWaterWave`. -/
@[simp, grind =]
lemma satisfiesStreamWaterWave_iff {d g p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} :
    SatisfiesStreamWaterWave d g p₀ Q γ η ψ ↔
      p₀ < 0 ∧ (∀ x : ℝ, -d < η x) ∧
        (∀ q ∈ fluidDomain d η, curriedLaplacian2D ψ q.1 q.2 = -γ (ψ q.1 q.2)) ∧
        (∀ x : ℝ, ψ x (η x) = 0) ∧ (∀ x : ℝ, ψ x (-d) = -p₀) ∧
        (∀ x : ℝ,
          curriedPartialX ψ x (η x) ^ 2 + curriedPartialY ψ x (η x) ^ 2 + 2 * g * (η x + d) = Q) :=
  Iff.rfl

/-- Strict negativity of the relative mass flux $p_0 < 0$. -/
theorem SatisfiesStreamWaterWave.flux_neg {d g p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (h : SatisfiesStreamWaterWave d g p₀ Q γ η ψ) : p₀ < 0 := h.1

/-- Strict positivity of fluid depth $\eta(x) > -d$ for a stream-function water wave. -/
theorem SatisfiesStreamWaterWave.bed_lt_surface
    {d g p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (h : SatisfiesStreamWaterWave d g p₀ Q γ η ψ) (x : ℝ) : -d < η x := h.2.1 x

/-- Interior semilinear elliptic vorticity equation $\Delta \psi = -\gamma(\psi)$ on
$\Omega_{\mathrm{fluid}}(d, \eta)$. -/
theorem SatisfiesStreamWaterWave.laplacian_eq
    {d g p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (h : SatisfiesStreamWaterWave d g p₀ Q γ η ψ) {q : ℝ × ℝ} (hq : q ∈ fluidDomain d η) :
    curriedLaplacian2D ψ q.1 q.2 = -γ (ψ q.1 q.2) := h.2.2.1 q hq

/-- Free-surface Dirichlet normalization $\psi(x, \eta(x)) = 0$. -/
theorem SatisfiesStreamWaterWave.stream_surface
    {d g p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (h : SatisfiesStreamWaterWave d g p₀ Q γ η ψ) (x : ℝ) : ψ x (η x) = 0 := h.2.2.2.1 x

/-- Flat-bed Dirichlet boundary condition $\psi(x, -d) = -p_0$. -/
theorem SatisfiesStreamWaterWave.stream_bed
    {d g p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (h : SatisfiesStreamWaterWave d g p₀ Q γ η ψ) (x : ℝ) : ψ x (-d) = -p₀ := h.2.2.2.2.1 x

/-- Free-surface quadratic Bernoulli relation
$(\partial_x \psi(x, \eta(x)))^2 + (\partial_y \psi(x, \eta(x)))^2 + 2 g(\eta(x) + d) = Q$. -/
theorem SatisfiesStreamWaterWave.bernoulli_surface
    {d g p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (h : SatisfiesStreamWaterWave d g p₀ Q γ η ψ) (x : ℝ) :
    curriedPartialX ψ x (η x) ^ 2 + curriedPartialY ψ x (η x) ^ 2 + 2 * g * (η x + d) = Q :=
  h.2.2.2.2.2 x

end Definitions

/-! ### Curried two-variable calculus, planar chain rule, and Schwarz symmetry -/

section CurriedCalculus

private lemma hasDerivAt_uncurry_left {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    HasDerivAt (fun x' ↦ ψ x' y) (fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0)) x := by
  have hcurve : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact h.hasFDerivAt.comp_hasDerivAt x hcurve

private lemma hasDerivAt_uncurry_right {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    HasDerivAt (fun y' ↦ ψ x y') (fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1)) y := by
  have hcurve : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact h.hasFDerivAt.comp_hasDerivAt y hcurve

/-- If $(x, y) \mapsto \psi(x, y)$ is Fréchet differentiable at $(x, y)$, then
$D(\mathrm{uncurry}\,\psi)(x, y)(1, 0) = \partial_x \psi(x, y)$. -/
theorem fderiv_uncurry_inl {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0) = curriedPartialX ψ x y :=
  (curriedPartialX_eq_of_hasDerivAt (hasDerivAt_uncurry_left h)).symm

/-- If $(x, y) \mapsto \psi(x, y)$ is Fréchet differentiable at $(x, y)$, then
$D(\mathrm{uncurry}\,\psi)(x, y)(0, 1) = \partial_y \psi(x, y)$. -/
theorem fderiv_uncurry_inr {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1) = curriedPartialY ψ x y :=
  (curriedPartialY_eq_of_hasDerivAt (hasDerivAt_uncurry_right h)).symm

/-- If $(x, y) \mapsto \psi(x, y)$ is Fréchet differentiable at $(x, y)$, then the horizontal slice
$x' \mapsto \psi(x', y)$ has derivative $\partial_x \psi(x, y)$ at $x$. -/
theorem hasDerivAt_curriedPartialX {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    HasDerivAt (fun x' ↦ ψ x' y) (curriedPartialX ψ x y) x := by
  rw [← fderiv_uncurry_inl h]; exact hasDerivAt_uncurry_left h

/-- If $(x, y) \mapsto \psi(x, y)$ is Fréchet differentiable at $(x, y)$, then the vertical slice
$y' \mapsto \psi(x, y')$ has derivative $\partial_y \psi(x, y)$ at $y$. -/
theorem hasDerivAt_curriedPartialY {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    HasDerivAt (fun y' ↦ ψ x y') (curriedPartialY ψ x y) y := by
  rw [← fderiv_uncurry_inr h]; exact hasDerivAt_uncurry_right h

/-- If $(x, y) \mapsto \psi(x, y)$ is Fréchet differentiable at $(x, y)$, then the horizontal slice
$x' \mapsto \psi(x', y)$ is differentiable at $x$. -/
theorem differentiableAt_slice_left {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    DifferentiableAt ℝ (fun x' ↦ ψ x' y) x := (hasDerivAt_curriedPartialX h).differentiableAt

/-- If $(x, y) \mapsto \psi(x, y)$ is Fréchet differentiable at $(x, y)$, then the vertical slice
$y' \mapsto \psi(x, y')$ is differentiable at $y$. -/
theorem differentiableAt_slice_right {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    DifferentiableAt ℝ (fun y' ↦ ψ x y') y := (hasDerivAt_curriedPartialY h).differentiableAt

/-- Explicit coordinate formula for the Fréchet derivative of $\mathrm{uncurry}\,\psi$ at $(x, y)$
in terms of `curriedPartialX` and `curriedPartialY`. -/
theorem fderiv_uncurry_apply {ψ : ℝ → ℝ → ℝ} {x y dx dy : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry ψ) (x, y)) :
    fderiv ℝ (Function.uncurry ψ) (x, y) (dx, dy) =
      curriedPartialX ψ x y * dx + curriedPartialY ψ x y * dy := by
  have hsplit : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, fderiv_uncurry_inl h, fderiv_uncurry_inr h,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Planar chain rule for a curried function $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
along a curve $x' \mapsto (a(x'), b(x'))$. -/
theorem hasDerivAt_curried_comp {ψ : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {a' b' x : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (a x, b x))
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun x' ↦ ψ (a x') (b x'))
      (curriedPartialX ψ (a x) (b x) * a' + curriedPartialY ψ (a x) (b x) * b') x := by
  rw [← fderiv_uncurry_apply hψ]; exact hψ.hasFDerivAt.comp_hasDerivAt x (ha.prodMk hb)

private lemma eventually_curriedPartial_eq_fderiv {ψ : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) p) :
    (Function.uncurry (curriedPartialX ψ) =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ (Function.uncurry ψ) q (1, 0)) ∧
      (Function.uncurry (curriedPartialY ψ) =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ (Function.uncurry ψ) q (0, 1)) := by
  obtain ⟨v, hv, hcv⟩ := hψ.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hv with ⟨u, huv, hu_open, hp_u⟩
  have hu := hcv.mono huv
  constructor
  · filter_upwards [hu_open.mem_nhds hp_u] with ⟨x', y'⟩ hq
    exact (fderiv_uncurry_inl
      (((hu (x', y') hq).contDiffAt (hu_open.mem_nhds hq)).differentiableAt two_ne_zero)).symm
  · filter_upwards [hu_open.mem_nhds hp_u] with ⟨x', y'⟩ hq
    exact (fderiv_uncurry_inr
      (((hu (x', y') hq).contDiffAt (hu_open.mem_nhds hq)).differentiableAt two_ne_zero)).symm

/-- If $\mathrm{uncurry}\,\psi$ is $C^2$ at $p \in \mathbb{R}^2$, then
$(x', y') \mapsto \partial_x \psi(x', y')$ is Fréchet differentiable at $p$. -/
theorem differentiableAt_uncurry_curriedPartialX {ψ : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) p) :
    DifferentiableAt ℝ (Function.uncurry (curriedPartialX ψ)) p := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry ψ)) p :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (eventually_curriedPartial_eq_fderiv hψ).1.differentiableAt_iff.mpr
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt.comp p hfd_diff)

/-- If $\mathrm{uncurry}\,\psi$ is $C^2$ at $p \in \mathbb{R}^2$, then
$(x', y') \mapsto \partial_y \psi(x', y')$ is Fréchet differentiable at $p$. -/
theorem differentiableAt_uncurry_curriedPartialY {ψ : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) p) :
    DifferentiableAt ℝ (Function.uncurry (curriedPartialY ψ)) p := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry ψ)) p :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (eventually_curriedPartial_eq_fderiv hψ).2.differentiableAt_iff.mpr
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiableAt.comp p hfd_diff)

/-- Schwarz symmetry of mixed second partial derivatives at a point $(x, y)$ where
$\mathrm{uncurry}\,\psi$ is $C^2$: $\partial_{xy}\psi(x, y) = \partial_{yx}\psi(x, y)$. -/
theorem curriedPartialXY_eq_curriedPartialYX_of_contDiffAt {ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x, y)) :
    curriedPartialXY ψ x y = curriedPartialYX ψ x y := by
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry ψ) (x, y) := hψ.isSymmSndFDerivAt (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry ψ)) (x, y) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨hevX_2d, hevY_2d⟩ := eventually_curriedPartial_eq_fderiv hψ
  have hx_tend : Filter.Tendsto (fun x' : ℝ ↦ (x', y)) (𝓝 x) (𝓝 (x, y)) :=
    Continuous.tendsto (by fun_prop) x
  have hy_tend : Filter.Tendsto (fun y' : ℝ ↦ (x, y')) (𝓝 y) (𝓝 (x, y)) :=
    Continuous.tendsto (by fun_prop) y
  have hevY : (fun x' ↦ curriedPartialY ψ x' y) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ (Function.uncurry ψ) (x', y) (0, 1) := hevY_2d.comp_tendsto hx_tend
  have hevX : (fun y' ↦ curriedPartialX ψ x y') =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ (Function.uncurry ψ) (x, y') (1, 0) := hevX_2d.comp_tendsto hy_tend
  have h₁ : HasDerivAt (fun x' ↦ fderiv ℝ (Function.uncurry ψ) (x', y) (0, 1))
      (fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, y) (1, 0) (0, 1)) x := by
    have hcurve : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x
      (hfd_diff.hasFDerivAt.comp_hasDerivAt x hcurve)
  have h₂ : HasDerivAt (fun y' ↦ fderiv ℝ (Function.uncurry ψ) (x, y') (1, 0))
      (fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (x, y) (0, 1) (1, 0)) y := by
    have hcurve : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt y
      (hfd_diff.hasFDerivAt.comp_hasDerivAt y hcurve)
  rw [curriedPartialXY_apply, curriedPartialYX_apply, hevY.deriv_eq, hevX.deriv_eq,
    h₁.deriv, h₂.deriv]
  exact hsymm (1, 0) (0, 1)

/-- Schwarz symmetry of mixed second partial derivatives for globally $C^2$ planar fields
$\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem curriedPartialXY_eq_curriedPartialYX_of_contDiff {ψ : ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    curriedPartialXY ψ x y = curriedPartialYX ψ x y :=
  curriedPartialXY_eq_curriedPartialYX_of_contDiffAt hψ.contDiffAt

/-- If a Fréchet-differentiable planar function $F$ on a preconnected open set
$\Omega \subseteq \mathbb{R}^2$ has vanishing first partial derivatives throughout $\Omega$, then
$F$ is constant on $\Omega$. -/
theorem eq_on_of_curriedPartial_eq_zero {F : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hopen : IsOpen Ω) (hpre : IsPreconnected Ω)
    (hdiff : DifferentiableOn ℝ (Function.uncurry F) Ω)
    (hx : ∀ q ∈ Ω, curriedPartialX F q.1 q.2 = 0) (hy : ∀ q ∈ Ω, curriedPartialY F q.1 q.2 = 0)
    {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ Ω) (hq₂ : q₂ ∈ Ω) : F q₁.1 q₁.2 = F q₂.1 q₂.2 := by
  have hfd : Ω.EqOn (fderiv ℝ (Function.uncurry F)) 0 := by
    rintro ⟨x, y⟩ hq
    have hd := (hdiff (x, y) hq).differentiableAt (hopen.mem_nhds hq)
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
    rw [fderiv_uncurry_apply hd, hx (x, y) hq, hy (x, y) hq]; simp
  exact hopen.is_const_of_fderiv_eq_zero hpre hdiff hfd hq₁ hq₂

end CurriedCalculus

/-! ### Solenoidality, vorticity-Laplacian identity, and kinematic boundary conditions -/

section StreamIdentities

private lemma curriedPartialX_waveVelU (ψ : ℝ → ℝ → ℝ) (c x y : ℝ) :
    curriedPartialX (waveVelU ψ c) x y = curriedPartialXY ψ x y := by
  rw [curriedPartialX_apply, waveVelU_def, deriv_const_add, ← curriedPartialXY_apply]

private lemma curriedPartialY_waveVelU (ψ : ℝ → ℝ → ℝ) (c x y : ℝ) :
    curriedPartialY (waveVelU ψ c) x y = curriedPartialYY ψ x y := by
  rw [curriedPartialY_apply, waveVelU_def, deriv_const_add, ← curriedPartialYY_apply]

private lemma curriedPartialX_waveVelV (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialX (waveVelV ψ) x y = -curriedPartialXX ψ x y := by
  rw [waveVelV_def, curriedPartialX_neg, curriedPartialX_curriedPartialX]

private lemma curriedPartialY_waveVelV (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialY (waveVelV ψ) x y = -curriedPartialYX ψ x y := by
  rw [waveVelV_def, curriedPartialY_neg, curriedPartialY_curriedPartialX]

/-- At every point $(x, y)$ where the mixed second partial derivatives of $\psi$ commute, the
moving-frame velocity field $(u_{\mathrm{wave}}(\psi, c), v_{\mathrm{wave}}(\psi))$ is
divergence-free: $\partial_x u + \partial_y v = 0$. -/
theorem curriedDiv2D_waveVel_eq_zero_of_comm (ψ : ℝ → ℝ → ℝ) (c x y : ℝ)
    (hcomm : curriedPartialXY ψ x y = curriedPartialYX ψ x y) :
    curriedDiv2D (waveVelU ψ c) (waveVelV ψ) x y = 0 := by
  rw [curriedDiv2D_apply, curriedPartialX_waveVelU, curriedPartialY_waveVelV, hcomm, add_neg_cancel]

/-- Whenever $\mathrm{uncurry}\,\psi$ is $C^2$ at $(x, y)$, the velocity field
$(u_{\mathrm{wave}}(\psi, c), v_{\mathrm{wave}}(\psi))$ is divergence-free at $(x, y)$. -/
theorem curriedDiv2D_waveVel_eq_zero_of_contDiffAt {ψ : ℝ → ℝ → ℝ} (c : ℝ) {x y : ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x, y)) :
    curriedDiv2D (waveVelU ψ c) (waveVelV ψ) x y = 0 :=
  curriedDiv2D_waveVel_eq_zero_of_comm ψ c x y
    (curriedPartialXY_eq_curriedPartialYX_of_contDiffAt hψ)

/-- Unconditionally at every $(x, y) \in \mathbb{R}^2$, the planar scalar vorticity
$\omega_{\mathrm{vort}}(u, v) = \partial_x v - \partial_y u$ of
$(u, v) = (u_{\mathrm{wave}}(\psi, c), v_{\mathrm{wave}}(\psi))$ equals $-\Delta \psi(x, y)$. -/
@[simp, grind =]
theorem curriedScalarCurl2D_waveVel_eq_neg_laplacian2D (ψ : ℝ → ℝ → ℝ) (c x y : ℝ) :
    curriedScalarCurl2D (waveVelU ψ c) (waveVelV ψ) x y = -curriedLaplacian2D ψ x y := by
  rw [curriedScalarCurl2D_apply, curriedLaplacian2D_apply, curriedPartialX_waveVelV,
    curriedPartialY_waveVelU]; ring

/-- Kinematic free-surface equivalence: if $\mathrm{uncurry}\,\psi$ is Fréchet differentiable at
$(x, \eta(x))$, $\eta$ is differentiable at $x$, and $x' \mapsto \psi(x', \eta(x'))$ is constant on
$\mathbb{R}$, then $v_{\mathrm{wave}}(\psi, x, \eta(x)) =
(u_{\mathrm{wave}}(\psi, c, x, \eta(x)) - c)\eta'(x)$. -/
theorem waveVel_kinematic_surface_of_const {ψ : ℝ → ℝ → ℝ} {η : ℝ → ℝ} {c ψ₁ x : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (x, η x)) (hη : DifferentiableAt ℝ η x)
    (hsurf : ∀ x', ψ x' (η x') = ψ₁) :
    waveVelV ψ x (η x) = (waveVelU ψ c x (η x) - c) * deriv η x := by
  have hcomp : HasDerivAt (fun x' ↦ ψ x' (η x'))
      (curriedPartialX ψ x (η x) * 1 + curriedPartialY ψ x (η x) * deriv η x) x :=
    hasDerivAt_curried_comp (a := fun x' ↦ x') hψ (hasDerivAt_id x) hη.hasDerivAt
  have hzero : HasDerivAt (fun x' ↦ ψ x' (η x')) 0 x := by
    simpa [funext hsurf] using hasDerivAt_const x ψ₁
  have hrel := hcomp.unique hzero
  rw [waveVelV_apply, waveVelU_sub_speed]; linarith

/-- Kinematic bed equivalence: if $x' \mapsto \psi(x', -d)$ takes a constant value $\psi_0$ on
$\mathbb{R}$, then the vertical stream velocity vanishes along the flat bed $y = -d$:
$v_{\mathrm{wave}}(\psi, x, -d) = 0$. -/
theorem waveVel_kinematic_bed_of_const {ψ : ℝ → ℝ → ℝ} {d ψ₀ : ℝ}
    (hbed : ∀ x', ψ x' (-d) = ψ₀) (x : ℝ) : waveVelV ψ x (-d) = 0 := by
  rw [waveVelV_apply, curriedPartialX_apply, funext hbed, deriv_const, neg_zero]

end StreamIdentities

/-! ### Bernoulli head gradient, streamline conservation, and Euler reconstruction -/

section BernoulliAndReconstruction

private lemma hasDerivAt_half_sq_sum {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ (a s ^ 2 + b s ^ 2) / 2) (a t * a' + b t * b') t := by
  have hd := ((ha.pow 2).add (hb.pow 2)).div_const (2 : ℝ)
  have hval : a t * a' + b t * b' =
      (↑(2 : ℕ) * a t ^ (2 - 1) * a' + ↑(2 : ℕ) * b t ^ (2 - 1) * b') / 2 := by
    norm_num; ring
  rwa [hval]

private lemma hasDerivAt_grav_shift (g d y : ℝ) : HasDerivAt (fun y' : ℝ ↦ g * (y' + d)) g y := by
  have h₁ : HasDerivAt (fun y' : ℝ ↦ y' + d) 1 y := (hasDerivAt_id y).add_const d
  simpa only [mul_one] using h₁.const_mul g

/-- Horizontal partial derivative of the Bernoulli hydraulic head at a point where $(u, v, P)$
satisfies the horizontal steady moving-frame Euler momentum balance:
$\partial_x E_{\mathrm{head}}(x, y) = \omega_{\mathrm{vort}}(u, v, x, y)\,v(x, y)$. -/
theorem curriedPartialX_bernoulliHead_of_euler {u v P : ℝ → ℝ → ℝ} {c d g x y : ℝ}
    (hu : DifferentiableAt ℝ (fun x' ↦ u x' y) x) (hv : DifferentiableAt ℝ (fun x' ↦ v x' y) x)
    (hP : DifferentiableAt ℝ (fun x' ↦ P x' y) x)
    (hmomX : (u x y - c) * curriedPartialX u x y + v x y * curriedPartialY u x y =
      -curriedPartialX P x y) :
    curriedPartialX (bernoulliHead u v P c d g) x y = curriedScalarCurl2D u v x y * v x y := by
  have hd_kin := hasDerivAt_half_sq_sum (hu.hasDerivAt.sub_const c) hv.hasDerivAt
  have hd_head : HasDerivAt (fun x' ↦ bernoulliHead u v P c d g x' y)
      (((u x y - c) * curriedPartialX u x y + v x y * curriedPartialX v x y) +
        curriedPartialX P x y + 0) x :=
    (hd_kin.add hP.hasDerivAt).add (hasDerivAt_const x (g * (y + d)))
  rw [curriedPartialX_eq_of_hasDerivAt hd_head, curriedScalarCurl2D_apply]; linarith

/-- Vertical partial derivative of the Bernoulli hydraulic head at a point where $(u, v, P)$
satisfies the vertical steady moving-frame Euler momentum balance:
$\partial_y E_{\mathrm{head}}(x, y) = -\omega_{\mathrm{vort}}(u, v, x, y)\,(u(x, y) - c)$. -/
theorem curriedPartialY_bernoulliHead_of_euler {u v P : ℝ → ℝ → ℝ} {c d g x y : ℝ}
    (hu : DifferentiableAt ℝ (fun y' ↦ u x y') y) (hv : DifferentiableAt ℝ (fun y' ↦ v x y') y)
    (hP : DifferentiableAt ℝ (fun y' ↦ P x y') y)
    (hmomY : (u x y - c) * curriedPartialX v x y + v x y * curriedPartialY v x y =
      -curriedPartialY P x y - g) :
    curriedPartialY (bernoulliHead u v P c d g) x y =
      -curriedScalarCurl2D u v x y * (u x y - c) := by
  have hd_kin := hasDerivAt_half_sq_sum (hu.hasDerivAt.sub_const c) hv.hasDerivAt
  have hd_head : HasDerivAt (fun y' ↦ bernoulliHead u v P c d g x y')
      (((u x y - c) * curriedPartialY u x y + v x y * curriedPartialY v x y) +
        curriedPartialY P x y + g) y :=
    (hd_kin.add hP.hasDerivAt).add (hasDerivAt_grav_shift g d y)
  rw [curriedPartialY_eq_of_hasDerivAt hd_head, curriedScalarCurl2D_apply]; linarith

/-- Bernoulli's theorem along streamlines: for any differentiable solution $(u, v, P)$ of the
steady moving-frame Euler momentum equations at $(x, y)$, the convective derivative of the
Bernoulli hydraulic head along the relative velocity $(u - c, v)$ vanishes identically. -/
theorem convective_bernoulliHead_eq_zero_of_euler {u v P : ℝ → ℝ → ℝ} {c d g x y : ℝ}
    (huX : DifferentiableAt ℝ (fun x' ↦ u x' y) x) (hvX : DifferentiableAt ℝ (fun x' ↦ v x' y) x)
    (hPX : DifferentiableAt ℝ (fun x' ↦ P x' y) x) (huY : DifferentiableAt ℝ (fun y' ↦ u x y') y)
    (hvY : DifferentiableAt ℝ (fun y' ↦ v x y') y) (hPY : DifferentiableAt ℝ (fun y' ↦ P x y') y)
    (hmomX : (u x y - c) * curriedPartialX u x y + v x y * curriedPartialY u x y =
      -curriedPartialX P x y)
    (hmomY : (u x y - c) * curriedPartialX v x y + v x y * curriedPartialY v x y =
      -curriedPartialY P x y - g) :
    (u x y - c) * curriedPartialX (bernoulliHead u v P c d g) x y +
      v x y * curriedPartialY (bernoulliHead u v P c d g) x y = 0 := by
  rw [curriedPartialX_bernoulliHead_of_euler huX hvX hPX hmomX,
    curriedPartialY_bernoulliHead_of_euler huY hvY hPY hmomY]; ring

/-- Global constancy of total head $E_{\mathrm{head}} + \Gamma \circ \psi$ on any preconnected open
set $\Omega \subseteq \mathbb{R}^2$ where $(u, v) = (u_{\mathrm{wave}}(\psi, c),
v_{\mathrm{wave}}(\psi))$ comes from a $C^2$ stream function solving $-\Delta \psi = \gamma(\psi)$
and $(u, v, P)$ satisfies the steady moving-frame Euler equations. -/
theorem bernoulliHead_add_vorticityPrimitive_eq_on_of_isPreconnected
    {ψ P : ℝ → ℝ → ℝ} {γ Γ : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {c d g : ℝ}
    (hopen : IsOpen Ω) (hpre : IsPreconnected Ω)
    (hψ : ∀ q ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry ψ) q)
    (hP : DifferentiableOn ℝ (Function.uncurry P) Ω) (hΓ : ∀ s, HasDerivAt Γ (γ s) s)
    (hlap : ∀ q ∈ Ω, curriedLaplacian2D ψ q.1 q.2 = -γ (ψ q.1 q.2))
    (heuler : SatisfiesSteadyMovingEulerOn Ω c g (waveVelU ψ c) (waveVelV ψ) P)
    {q₁ q₂ : ℝ × ℝ} (hq₁ : q₁ ∈ Ω) (hq₂ : q₂ ∈ Ω) :
    bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g q₁.1 q₁.2 + Γ (ψ q₁.1 q₁.2) =
      bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g q₂.1 q₂.2 + Γ (ψ q₂.1 q₂.2) := by
  let F : ℝ → ℝ → ℝ := fun x y ↦
    bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g x y + Γ (ψ x y)
  have hdiffF : DifferentiableOn ℝ (Function.uncurry F) Ω := by
    intro q hq
    have hψq := hψ q hq
    have hpx_diff := differentiableAt_uncurry_curriedPartialX hψq
    have hpy_diff := differentiableAt_uncurry_curriedPartialY hψq
    have hPq := (hP q hq).differentiableAt (hopen.mem_nhds hq)
    have hΓψ : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ Γ (Function.uncurry ψ r)) q :=
      (hΓ (Function.uncurry ψ q)).differentiableAt.comp q (hψq.differentiableAt two_ne_zero)
    have hhead : DifferentiableAt ℝ
        (Function.uncurry (bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g)) q := by
      have heq : Function.uncurry (bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g) =
          fun r : ℝ × ℝ ↦ (2 : ℝ)⁻¹ * (Function.uncurry (curriedPartialY ψ) r ^ 2 +
            Function.uncurry (curriedPartialX ψ) r ^ 2) + Function.uncurry P r + g * (r.2 + d) := by
        ext ⟨x, y⟩
        simp only [Function.uncurry, bernoulliHead_apply, waveVelU_apply, waveVelV_apply]; ring
      rw [heq]
      have hkin := ((hpy_diff.pow 2).add (hpx_diff.pow 2)).const_mul (2 : ℝ)⁻¹
      have hgrav : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ g * (r.2 + d)) q := by fun_prop
      exact (hkin.add hPq).add hgrav
    exact (hhead.add hΓψ).differentiableWithinAt
  have hFx : ∀ q ∈ Ω, curriedPartialX F q.1 q.2 = 0 := by
    rintro ⟨x, y⟩ hq
    have hψq := hψ (x, y) hq
    have hu_x : DifferentiableAt ℝ (fun x' ↦ waveVelU ψ c x' y) x := by
      simpa [waveVelU_def] using
        (differentiableAt_slice_left (differentiableAt_uncurry_curriedPartialY hψq)).const_add c
    have hv_x : DifferentiableAt ℝ (fun x' ↦ waveVelV ψ x' y) x := by
      simpa [waveVelV_def] using
        (differentiableAt_slice_left (differentiableAt_uncurry_curriedPartialX hψq)).neg
    have hP_x := differentiableAt_slice_left ((hP (x, y) hq).differentiableAt (hopen.mem_nhds hq))
    have hEd : HasDerivAt (fun x' ↦ bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g x' y)
        (curriedPartialX (bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g) x y) x :=
      (((hasDerivAt_half_sq_sum (hu_x.hasDerivAt.sub_const c) hv_x.hasDerivAt).add
        hP_x.hasDerivAt).add (hasDerivAt_const x (g * (y + d)))).differentiableAt.hasDerivAt
    have hFd : HasDerivAt (fun x' ↦ F x' y)
        (curriedPartialX (bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g) x y +
          γ (ψ x y) * curriedPartialX ψ x y) x :=
      hEd.add ((hΓ (ψ x y)).comp x (hasDerivAt_curriedPartialX (hψq.differentiableAt two_ne_zero)))
    rw [curriedPartialX_eq_of_hasDerivAt hFd,
      curriedPartialX_bernoulliHead_of_euler hu_x hv_x hP_x (heuler.horiz_momentum hq),
      curriedScalarCurl2D_waveVel_eq_neg_laplacian2D, hlap (x, y) hq, waveVelV_apply]; ring
  have hFy : ∀ q ∈ Ω, curriedPartialY F q.1 q.2 = 0 := by
    rintro ⟨x, y⟩ hq
    have hψq := hψ (x, y) hq
    have hu_y : DifferentiableAt ℝ (fun y' ↦ waveVelU ψ c x y') y := by
      simpa [waveVelU_def] using
        (differentiableAt_slice_right (differentiableAt_uncurry_curriedPartialY hψq)).const_add c
    have hv_y : DifferentiableAt ℝ (fun y' ↦ waveVelV ψ x y') y := by
      simpa [waveVelV_def] using
        (differentiableAt_slice_right (differentiableAt_uncurry_curriedPartialX hψq)).neg
    have hP_y := differentiableAt_slice_right ((hP (x, y) hq).differentiableAt (hopen.mem_nhds hq))
    have hEd : HasDerivAt (fun y' ↦ bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g x y')
        (curriedPartialY (bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g) x y) y :=
      (((hasDerivAt_half_sq_sum (hu_y.hasDerivAt.sub_const c) hv_y.hasDerivAt).add
        hP_y.hasDerivAt).add (hasDerivAt_grav_shift g d y)).differentiableAt.hasDerivAt
    have hFd : HasDerivAt (fun y' ↦ F x y')
        (curriedPartialY (bernoulliHead (waveVelU ψ c) (waveVelV ψ) P c d g) x y +
          γ (ψ x y) * curriedPartialY ψ x y) y :=
      hEd.add ((hΓ (ψ x y)).comp y (hasDerivAt_curriedPartialY (hψq.differentiableAt two_ne_zero)))
    rw [curriedPartialY_eq_of_hasDerivAt hFd,
      curriedPartialY_bernoulliHead_of_euler hu_y hv_y hP_y (heuler.vert_momentum hq),
      curriedScalarCurl2D_waveVel_eq_neg_laplacian2D, hlap (x, y) hq, waveVelU_sub_speed]; ring
  exact eq_on_of_curriedPartial_eq_zero hopen hpre hdiffF hFx hFy hq₁ hq₂

/-- Pointwise algebraic Bernoulli identity for the reconstructed stream pressure:
$E_{\mathrm{head}}(u_{\mathrm{wave}}(\psi, c), v_{\mathrm{wave}}(\psi), P_{\mathrm{stream}},
c, d, g, x, y) + \Gamma(\psi(x, y)) = \frac{Q}{2} + \Gamma(0)$. -/
theorem bernoulliHead_streamPressure_add_vorticityPrimitive
    (ψ : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) (c d g Q x y : ℝ) :
    bernoulliHead (waveVelU ψ c) (waveVelV ψ) (streamPressure ψ Γ d g Q) c d g x y +
      Γ (ψ x y) = Q / 2 + Γ 0 := by
  rw [bernoulliHead_apply, streamPressure_apply, waveVelU_sub_speed, waveVelV_apply]; ring

private lemma curriedPartialX_streamPressure {ψ : ℝ → ℝ → ℝ} {γ Γ : ℝ → ℝ} {d g Q x y : ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x, y)) (hΓ : ∀ s, HasDerivAt Γ (γ s) s) :
    curriedPartialX (streamPressure ψ Γ d g Q) x y =
      -(curriedPartialX ψ x y * curriedPartialXX ψ x y +
        curriedPartialY ψ x y * curriedPartialXY ψ x y) - γ (ψ x y) * curriedPartialX ψ x y := by
  have hkin := hasDerivAt_half_sq_sum
    (differentiableAt_slice_left (differentiableAt_uncurry_curriedPartialX hψ)).hasDerivAt
    (differentiableAt_slice_left (differentiableAt_uncurry_curriedPartialY hψ)).hasDerivAt
  have hΓψ := (hΓ (ψ x y)).comp x (hasDerivAt_curriedPartialX (hψ.differentiableAt two_ne_zero))
  have hd : HasDerivAt (fun x' ↦ streamPressure ψ Γ d g Q x' y)
      (0 - (curriedPartialX ψ x y * curriedPartialXX ψ x y +
        curriedPartialY ψ x y * curriedPartialXY ψ x y) -
        0 - γ (ψ x y) * curriedPartialX ψ x y + 0) x :=
    ((((hasDerivAt_const x (Q / 2)).sub hkin).sub
      (hasDerivAt_const x (g * (y + d)))).sub hΓψ).add (hasDerivAt_const x (Γ 0))
  rw [curriedPartialX_eq_of_hasDerivAt hd]; ring

private lemma curriedPartialY_streamPressure {ψ : ℝ → ℝ → ℝ} {γ Γ : ℝ → ℝ} {d g Q x y : ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x, y)) (hΓ : ∀ s, HasDerivAt Γ (γ s) s) :
    curriedPartialY (streamPressure ψ Γ d g Q) x y =
      -(curriedPartialX ψ x y * curriedPartialYX ψ x y +
        curriedPartialY ψ x y * curriedPartialYY ψ x y) -
        g - γ (ψ x y) * curriedPartialY ψ x y := by
  have hkin := hasDerivAt_half_sq_sum
    (differentiableAt_slice_right (differentiableAt_uncurry_curriedPartialX hψ)).hasDerivAt
    (differentiableAt_slice_right (differentiableAt_uncurry_curriedPartialY hψ)).hasDerivAt
  have hΓψ := (hΓ (ψ x y)).comp y (hasDerivAt_curriedPartialY (hψ.differentiableAt two_ne_zero))
  have hd : HasDerivAt (fun y' ↦ streamPressure ψ Γ d g Q x y')
      (0 - (curriedPartialX ψ x y * curriedPartialYX ψ x y +
        curriedPartialY ψ x y * curriedPartialYY ψ x y) -
        g - γ (ψ x y) * curriedPartialY ψ x y + 0) y :=
    ((((hasDerivAt_const y (Q / 2)).sub hkin).sub (hasDerivAt_grav_shift g d y)).sub hΓψ).add
      (hasDerivAt_const y (Γ 0))
  rw [curriedPartialY_eq_of_hasDerivAt hd]; ring

/-- On any planar set $S$ where $\mathrm{uncurry}\,\psi$ is $C^2$ and solves
$\Delta \psi = -\gamma(\psi)$, the velocity-pressure triple
$(u_{\mathrm{wave}}(\psi, c), v_{\mathrm{wave}}(\psi), P_{\mathrm{stream}}(\psi, \Gamma, d, g, Q))$
satisfies the steady moving-frame Euler equations on $S$. -/
theorem satisfiesSteadyMovingEulerOn_of_laplacian_eq {S : Set (ℝ × ℝ)}
    {ψ : ℝ → ℝ → ℝ} {γ Γ : ℝ → ℝ} {c d g Q : ℝ}
    (hψ : ∀ q ∈ S, ContDiffAt ℝ 2 (Function.uncurry ψ) q) (hΓ : ∀ s, HasDerivAt Γ (γ s) s)
    (hlap : ∀ q ∈ S, curriedLaplacian2D ψ q.1 q.2 = -γ (ψ q.1 q.2)) :
    SatisfiesSteadyMovingEulerOn S c g (waveVelU ψ c) (waveVelV ψ)
      (streamPressure ψ Γ d g Q) := by
  rintro ⟨x, y⟩ hq; dsimp only
  have hψq := hψ (x, y) hq
  have hcomm := curriedPartialXY_eq_curriedPartialYX_of_contDiffAt hψq
  have hlap_xy : curriedPartialXX ψ x y + curriedPartialYY ψ x y = -γ (ψ x y) := by
    simpa only [curriedLaplacian2D_apply] using hlap (x, y) hq
  refine ⟨curriedDiv2D_waveVel_eq_zero_of_comm ψ c x y hcomm, ?_, ?_⟩
  · rw [waveVelU_sub_speed, waveVelV_apply, curriedPartialX_waveVelU, curriedPartialY_waveVelU,
      curriedPartialX_streamPressure hψq hΓ]
    linear_combination -curriedPartialX ψ x y * hlap_xy
  · rw [waveVelU_sub_speed, waveVelV_apply, curriedPartialX_waveVelV, curriedPartialY_waveVelV,
      curriedPartialY_streamPressure hψq hΓ]
    linear_combination -curriedPartialY ψ x y * hlap_xy

/-- If $(\eta, \psi)$ satisfies the free-boundary stream-function water-wave system with
$\psi \in C^2(\mathbb{R}^2)$ and $\Gamma' = \gamma$, then the reconstructed velocity-pressure
fields satisfy the steady moving-frame Euler equations on $\Omega_{\mathrm{fluid}}(d, \eta)$. -/
theorem satisfiesSteadyMovingEulerOn_of_streamWaterWave
    {d g c p₀ Q : ℝ} {γ Γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hstream : SatisfiesStreamWaterWave d g p₀ Q γ η ψ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hΓ : ∀ s, HasDerivAt Γ (γ s) s) :
    SatisfiesSteadyMovingEulerOn (fluidDomain d η) c g (waveVelU ψ c) (waveVelV ψ)
      (streamPressure ψ Γ d g Q) :=
  satisfiesSteadyMovingEulerOn_of_laplacian_eq (fun _ _ ↦ hψ.contDiffAt) hΓ
    (fun _ hq ↦ hstream.laplacian_eq hq)

/-- For any solution $(\eta, \psi)$ of the free-boundary stream-function water-wave system, the
scalar vorticity of $(u_{\mathrm{wave}}(\psi, c), v_{\mathrm{wave}}(\psi))$ equals $\gamma(\psi)$
throughout $\Omega_{\mathrm{fluid}}(d, \eta)$. -/
theorem scalarCurl_waveVel_eq_vorticity_of_streamWaterWave
    {d g c p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hstream : SatisfiesStreamWaterWave d g p₀ Q γ η ψ) {q : ℝ × ℝ} (hq : q ∈ fluidDomain d η) :
    curriedScalarCurl2D (waveVelU ψ c) (waveVelV ψ) q.1 q.2 = γ (ψ q.1 q.2) := by
  rw [curriedScalarCurl2D_waveVel_eq_neg_laplacian2D, hstream.laplacian_eq hq, neg_neg]

/-- Exact reconstruction of free-boundary Euler water waves from the stream-function problem: if
$(\eta, \psi)$ satisfies `SatisfiesStreamWaterWave d g p₀ Q γ η ψ` with differentiable $\eta$,
$\psi \in C^2(\mathbb{R}^2)$, and vorticity primitive $\Gamma' = \gamma$, then
$(u_{\mathrm{wave}}(\psi, c), v_{\mathrm{wave}}(\psi), P_{\mathrm{stream}}(\psi, \Gamma, d, g, Q))$
satisfies `SatisfiesEulerWaterWave d g c η`. -/
theorem satisfiesEulerWaterWave_of_streamWaterWave
    {d g c p₀ Q : ℝ} {γ Γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hstream : SatisfiesStreamWaterWave d g p₀ Q γ η ψ) (hη : Differentiable ℝ η)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hΓ : ∀ s, HasDerivAt Γ (γ s) s) :
    SatisfiesEulerWaterWave d g c η (waveVelU ψ c) (waveVelV ψ)
      (streamPressure ψ Γ d g Q) := by
  refine ⟨hstream.bed_lt_surface, satisfiesSteadyMovingEulerOn_of_streamWaterWave hstream hψ hΓ,
    waveVel_kinematic_bed_of_const hstream.stream_bed,
    fun x ↦ waveVel_kinematic_surface_of_const
      (hψ.contDiffAt.differentiableAt two_ne_zero) (hη x) hstream.stream_surface, fun x ↦ ?_⟩
  have hbern := hstream.bernoulli_surface x
  rw [streamPressure_apply, hstream.stream_surface x]; linarith

end BernoulliAndReconstruction

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Explicit Couette constant-vorticity laminar stream function
$\psi_{\mathrm{Couette}}(x, y) = -y - \frac{1}{2}y^2$ on $\mathbb{R}^2$ (unit vorticity
$\gamma \equiv 1$, flat surface $\eta \equiv 0$, unit depth $d = 1$, relative mass flux
$p_0 = -1/2$). -/
def couetteStream : ℝ → ℝ → ℝ := fun _ y ↦ -y - y ^ 2 / 2

/-- Definitional function formula for `couetteStream`. -/
lemma couetteStream_def : couetteStream = fun _ y ↦ -y - y ^ 2 / 2 := rfl

/-- Pointwise evaluation of `couetteStream`. -/
@[simp, grind =]
lemma couetteStream_apply (x y : ℝ) : couetteStream x y = -y - y ^ 2 / 2 := rfl

private lemma hasDerivAt_couetteStream_right (x y : ℝ) :
    HasDerivAt (fun t ↦ couetteStream x t) (-1 - y) y := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ -t) (-1) y := (hasDerivAt_id y).neg
  have h₂ := ((hasDerivAt_id y).pow 2).div_const (2 : ℝ)
  have hd := h₁.sub h₂
  have heq : (fun t ↦ couetteStream x t) = fun t : ℝ ↦ -t - t ^ 2 / 2 :=
    funext (couetteStream_apply x)
  have hval : -1 - y = -1 - (↑(2 : ℕ) * id y ^ (2 - 1) * 1) / 2 := by norm_num
  rwa [heq, hval]

/-- Horizontal partial derivative of `couetteStream` vanishes identically. -/
@[simp]
theorem curriedPartialX_couetteStream (x y : ℝ) : curriedPartialX couetteStream x y = 0 := by
  rw [curriedPartialX_apply, couetteStream_def, deriv_const]

/-- Vertical partial derivative of `couetteStream` evaluates to $-1 - y$. -/
@[simp]
theorem curriedPartialY_couetteStream (x y : ℝ) : curriedPartialY couetteStream x y = -1 - y :=
  curriedPartialY_eq_of_hasDerivAt (hasDerivAt_couetteStream_right x y)

/-- Planar Laplacian of `couetteStream` evaluates to constant vorticity $-1$. -/
@[simp]
theorem curriedLaplacian2D_couetteStream (x y : ℝ) : curriedLaplacian2D couetteStream x y = -1 := by
  have hx : ∀ x', HasDerivAt (fun s ↦ couetteStream s y) 0 x' :=
    fun x' ↦ hasDerivAt_const x' (-y - y ^ 2 / 2)
  have hyy : HasDerivAt (fun t : ℝ ↦ -1 - t) (-1) y := by
    have hd : HasDerivAt (fun t : ℝ ↦ -1 - t) (0 - 1) y :=
      (hasDerivAt_const y (-1 : ℝ)).sub (hasDerivAt_id y)
    simpa only [zero_sub] using hd
  rw [curriedLaplacian2D_eq_of_hasDerivAt hx (hasDerivAt_couetteStream_right x)
    (hasDerivAt_const x 0) hyy]; ring

/-- Positive non-vacuity witness: `couetteStream` solves `SatisfiesStreamWaterWave` with $d = 1$,
$g = 1$, $p_0 = -1/2$, $Q = 3$, constant vorticity $\gamma \equiv 1$, and $\eta \equiv 0$. -/
theorem satisfiesStreamWaterWave_couetteStream :
    SatisfiesStreamWaterWave 1 1 (-1 / 2) 3 (fun _ ↦ 1) (fun _ ↦ 0) couetteStream := by
  refine ⟨by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [couetteStream_apply]; norm_num
  · rw [curriedPartialX_couetteStream, curriedPartialY_couetteStream]; norm_num

/-- Positive non-vacuity witness: reconstructing from `couetteStream` yields an explicit rotational
solution of `SatisfiesEulerWaterWave` on $d = 1$, $g = 1$ at any wave speed $c \in \mathbb{R}$. -/
theorem satisfiesEulerWaterWave_couetteStream (c : ℝ) :
    SatisfiesEulerWaterWave 1 1 c (fun _ ↦ 0)
      (waveVelU couetteStream c) (waveVelV couetteStream)
      (streamPressure couetteStream id 1 1 3) := by
  have hcont : ContDiff ℝ 2 (Function.uncurry couetteStream) := by
    have heq : Function.uncurry couetteStream = fun q : ℝ × ℝ ↦ -q.2 - q.2 ^ 2 / 2 := by
      ext ⟨x, y⟩; rfl
    rw [heq]; fun_prop
  exact satisfiesEulerWaterWave_of_streamWaterWave satisfiesStreamWaterWave_couetteStream
    (differentiable_const 0) hcont hasDerivAt_id

/-- Separating negative witness: `SatisfiesStreamWaterWave` is refuted when the relative mass flux
$p_0$ is positive ($p_0 = 1 \not< 0$). -/
theorem not_satisfiesStreamWaterWave_pos_flux :
    ¬ SatisfiesStreamWaterWave 1 1 1 3 (fun _ ↦ 1) (fun _ ↦ 0) couetteStream := by
  intro h; linarith [h.flux_neg]

/-- Separating negative witness: a uniform nonzero upward velocity $v \equiv 1$ violates the
kinematic flat-bed impermeability condition of `SatisfiesEulerWaterWave`. -/
theorem not_satisfiesEulerWaterWave_upward_flow :
    ¬ SatisfiesEulerWaterWave 1 1 0 (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
  intro h; have hbed := h.kinematic_bed 0; norm_num at hbed

/-- Separating negative witness: a non-solenoidal planar velocity field $(x, 0)$ does not satisfy
`SatisfiesSteadyMovingEulerOn` on `Set.univ`. -/
theorem not_satisfiesSteadyMovingEulerOn_linearX :
    ¬ SatisfiesSteadyMovingEulerOn Set.univ 0 0 (fun x _ ↦ x) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro h
  have hdiv := h.div_eq_zero (mem_univ ((0 : ℝ), (0 : ℝ)))
  rw [curriedDiv2D_apply, curriedPartialX_eq_of_hasDerivAt (hasDerivAt_id 0),
    curriedPartialY_const] at hdiv
  norm_num at hdiv

end Witnesses
end WaterWave
end
