module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Parameterized Slow Manifolds, Fast Spectral Gaps, and Homological Iteration

This module develops amplitude-equilibrium splittings ($Q = \mathrm{id}_V - \iota \circ \Pi$,
$V = \mathrm{im}(\iota) \oplus \ker(\Pi)$), resolvent-coercive fast spectral gaps, parameterized
invariant slow manifolds on $\Omega \subseteq U \times P$, homological iteration operators,
resolvent Dini-Grönwall fast decay, Banach contractions on $\ker \Pi$, backward-horizon manifold and
reduced-field error bounds, and curved planar parabolic witnesses on $\mathbb{R} \times \mathbb{R}$.

## Main declarations

* `Dynamics.fastComplement`, `Dynamics.IsAmplitudeSplitting`, `Dynamics.HasFastSpectralGap`,
  `Dynamics.tangencyResidual`, `Dynamics.fastFiberDefect`, `Dynamics.IsInvariantSlowManifoldOn`,
  `Dynamics.slowLinearization`, `Dynamics.homologicalOp`, `Dynamics.SolvesHomologicalEqAt`,
  `Dynamics.homologicalRemainder`: slow-fast splittings, invariant slow manifolds, and homological
  operators.
* `Dynamics.IsAmplitudeSplitting.isCompl_range_ker`,
  `Dynamics.HasFastSpectralGap.norm_le_exp_add_div_of_hasDerivWithinAt`,
  `Dynamics.IsInvariantSlowManifoldOn.reduced_eq_proj`,
  `Dynamics.IsInvariantSlowManifoldOn.hasDerivAt_lift`, `Dynamics.tangencyResidual_add`,
  `Dynamics.SolvesHomologicalEqAt.unique`, `Dynamics.existsUnique_ker_fixedPoint`: direct-sum
  splitting, resolvent Dini-Grönwall decay, reduced projection, homological uniqueness, and Banach
  contraction on $\ker \Pi$.
* `Dynamics.HasFastSpectralGap.norm_fastFiberDefect_le_exp`,
  `Dynamics.HasFastSpectralGap.norm_manifold_sub_le_div_of_backward_horizon`,
  `Dynamics.HasFastSpectralGap.norm_reduced_sub_le_of_backward_horizon`,
  `Dynamics.planarParabolicField`, `Dynamics.planarParabolicManifold`: attraction, error bounds,
  and curved planar parabolic witnesses.

## References

* Riccardo Muolo, Hiroya Nakao, Christian Bick, *Physical and emergent nonpairwise interactions
  in oscillator networks: from higher-order phase reduction to coupling design*,
  arXiv:2609.20632 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Real

/-! ### Amplitude-equilibrium splittings, fast spectral gaps, and homological operators -/

section SplittingAndSpectralGap

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Fast complement operator $Q = \mathrm{id}_V - \iota \circ \Pi$ associated with continuous
$\mathbb{R}$-linear maps $\Pi \colon V \to U$ and $\iota \colon U \to V$. -/
def fastComplement (π : V →L[ℝ] U) (ι : U →L[ℝ] V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - ι.comp π

/-- Definitional equality for `Dynamics.fastComplement`. -/
lemma fastComplement_def (π : V →L[ℝ] U) (ι : U →L[ℝ] V) :
    fastComplement π ι = ContinuousLinearMap.id ℝ V - ι.comp π := rfl

/-- Pointwise evaluation of `Dynamics.fastComplement`. -/
@[simp, grind =]
lemma fastComplement_apply (π : V →L[ℝ] U) (ι : U →L[ℝ] V) (v : V) :
    fastComplement π ι v = v - ι (π v) := rfl

/-- A pair $(\Pi, \iota)$ of continuous $\mathbb{R}$-linear maps is an amplitude-equilibrium
splitting if $\Pi(\iota(u)) = u$ for all $u \in U$. -/
def IsAmplitudeSplitting (π : V →L[ℝ] U) (ι : U →L[ℝ] V) : Prop :=
  ∀ u : U, π (ι u) = u

/-- Definitional equality for `Dynamics.IsAmplitudeSplitting`. -/
lemma isAmplitudeSplitting_def (π : V →L[ℝ] U) (ι : U →L[ℝ] V) :
    IsAmplitudeSplitting π ι = ∀ u : U, π (ι u) = u := rfl

/-- Characterization of `Dynamics.IsAmplitudeSplitting`. -/
@[simp, grind =]
lemma isAmplitudeSplitting_iff {π : V →L[ℝ] U} {ι : U →L[ℝ] V} :
    IsAmplitudeSplitting π ι ↔ ∀ u : U, π (ι u) = u := Iff.rfl

/-- A continuous linear operator $L \colon V \to V$ has a fast spectral gap of rate $\nu \in
\mathbb{R}$ relative to $(\Pi, \iota)$ if $L \circ \iota = 0$, $L(\ker \Pi) \subseteq \ker \Pi$,
$\nu > 0$, and $(\lambda + \nu)\|w\| \le \|\lambda w - L(w)\|$ for all $\lambda \ge 0$ and
$w \in \ker \Pi$. -/
def HasFastSpectralGap (π : V →L[ℝ] U) (ι : U →L[ℝ] V) (L : V →L[ℝ] V) (ν : ℝ) : Prop :=
  (∀ u : U, L (ι u) = 0) ∧
    (∀ w ∈ LinearMap.ker π.toLinearMap, L w ∈ LinearMap.ker π.toLinearMap) ∧
    0 < ν ∧
    ∀ (lam : ℝ) (w : V), 0 ≤ lam → w ∈ LinearMap.ker π.toLinearMap →
      (lam + ν) * ‖w‖ ≤ ‖lam • w - L w‖

/-- Definitional equality for `Dynamics.HasFastSpectralGap`. -/
lemma hasFastSpectralGap_def (π : V →L[ℝ] U) (ι : U →L[ℝ] V) (L : V →L[ℝ] V) (ν : ℝ) :
    HasFastSpectralGap π ι L ν =
      ((∀ u : U, L (ι u) = 0) ∧
        (∀ w ∈ LinearMap.ker π.toLinearMap, L w ∈ LinearMap.ker π.toLinearMap) ∧
        0 < ν ∧
        ∀ (lam : ℝ) (w : V), 0 ≤ lam → w ∈ LinearMap.ker π.toLinearMap →
          (lam + ν) * ‖w‖ ≤ ‖lam • w - L w‖) := rfl

/-- Characterization of `Dynamics.HasFastSpectralGap`. -/
@[simp, grind =]
lemma hasFastSpectralGap_iff {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {L : V →L[ℝ] V} {ν : ℝ} :
    HasFastSpectralGap π ι L ν ↔
      (∀ u : U, L (ι u) = 0) ∧
        (∀ w ∈ LinearMap.ker π.toLinearMap, L w ∈ LinearMap.ker π.toLinearMap) ∧
        0 < ν ∧
        ∀ (lam : ℝ) (w : V), 0 ≤ lam → w ∈ LinearMap.ker π.toLinearMap →
          (lam + ν) * ‖w‖ ≤ ‖lam • w - L w‖ := Iff.rfl

end SplittingAndSpectralGap

section SlowManifoldDefs

variable {U V P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Tangency residual $\mathcal{R}_{\mathcal{F}}(\Phi, g)(u, p) = \mathcal{F}(\Phi(u, p), p) -
\mathrm{d}_u\Phi(u, p)[g(u, p)]$ of a candidate parameterized slow manifold $(\Phi, g)$. -/
noncomputable def tangencyResidual (F : V × P → V) (Φ : U × P → V) (g : U × P → U) (u : U)
    (p : P) : V :=
  F (Φ (u, p), p) - fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p))

/-- Definitional equality for `Dynamics.tangencyResidual`. -/
lemma tangencyResidual_def (F : V × P → V) (Φ : U × P → V) (g : U × P → U) :
    tangencyResidual F Φ g =
      fun u p ↦ F (Φ (u, p), p) - fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p)) := rfl

/-- Pointwise evaluation of `Dynamics.tangencyResidual`. -/
@[simp, grind =]
lemma tangencyResidual_apply (F : V × P → V) (Φ : U × P → V) (g : U × P → U) (u : U) (p : P) :
    tangencyResidual F Φ g u p =
      F (Φ (u, p), p) - fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p)) := rfl

/-- Fast-fiber defect $\delta_{\Pi, \Phi}(v, p) = v - \Phi(\Pi(v), p)$ measuring the displacement of
$v \in V$ from the parameterized graph $\Phi(\cdot, p)$ along fibers of $\Pi$. -/
def fastFiberDefect (π : V →L[ℝ] U) (Φ : U × P → V) (v : V) (p : P) : V :=
  v - Φ (π v, p)

/-- Definitional equality for `Dynamics.fastFiberDefect`. -/
lemma fastFiberDefect_def (π : V →L[ℝ] U) (Φ : U × P → V) :
    fastFiberDefect π Φ = fun v p ↦ v - Φ (π v, p) := rfl

/-- Pointwise evaluation of `Dynamics.fastFiberDefect`. -/
@[simp, grind =]
lemma fastFiberDefect_apply (π : V →L[ℝ] U) (Φ : U × P → V) (v : V) (p : P) :
    fastFiberDefect π Φ v p = v - Φ (π v, p) := rfl

/-- Parameterized invariant slow manifold predicate on $\Omega \subseteq U \times P$ relative to
$(\Pi, \iota)$: $\Pi(\Phi(u, p)) = u$ on $\Omega$, $\Phi(u, 0) = \iota(u)$ and $g(u, 0) = 0$
whenever $(u, 0) \in \Omega$, and $u' \mapsto \Phi(u', p)$ is Fréchet differentiable at $u$ with
$\mathrm{d}_u\Phi(u, p)[g(u, p)] = \mathcal{F}(\Phi(u, p), p)$ for all $(u, p) \in \Omega$. -/
def IsInvariantSlowManifoldOn [Zero P] (π : V →L[ℝ] U) (ι : U →L[ℝ] V) (F : V × P → V)
    (Ω : Set (U × P)) (Φ : U × P → V) (g : U × P → U) : Prop :=
  (∀ u p, (u, p) ∈ Ω → π (Φ (u, p)) = u) ∧
    (∀ u, (u, (0 : P)) ∈ Ω → Φ (u, 0) = ι u ∧ g (u, 0) = 0) ∧
    ∀ u p, (u, p) ∈ Ω →
      DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u ∧
        fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p)) = F (Φ (u, p), p)

/-- Definitional equality for `Dynamics.IsInvariantSlowManifoldOn`. -/
lemma isInvariantSlowManifoldOn_def [Zero P] (π : V →L[ℝ] U) (ι : U →L[ℝ] V) (F : V × P → V)
    (Ω : Set (U × P)) (Φ : U × P → V) (g : U × P → U) :
    IsInvariantSlowManifoldOn π ι F Ω Φ g =
      ((∀ u p, (u, p) ∈ Ω → π (Φ (u, p)) = u) ∧
        (∀ u, (u, (0 : P)) ∈ Ω → Φ (u, 0) = ι u ∧ g (u, 0) = 0) ∧
        ∀ u p, (u, p) ∈ Ω →
          DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u ∧
            fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p)) = F (Φ (u, p), p)) := rfl

/-- Characterization of `Dynamics.IsInvariantSlowManifoldOn`. -/
@[simp, grind =]
lemma isInvariantSlowManifoldOn_iff [Zero P] {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {F : V × P → V}
    {Ω : Set (U × P)} {Φ : U × P → V} {g : U × P → U} :
    IsInvariantSlowManifoldOn π ι F Ω Φ g ↔
      (∀ u p, (u, p) ∈ Ω → π (Φ (u, p)) = u) ∧
        (∀ u, (u, (0 : P)) ∈ Ω → Φ (u, 0) = ι u ∧ g (u, 0) = 0) ∧
        ∀ u p, (u, p) ∈ Ω →
          DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u ∧
            fderiv ℝ (fun u' ↦ Φ (u', p)) u (g (u, p)) = F (Φ (u, p), p) := Iff.rfl

end SlowManifoldDefs

section HomologicalDefs

variable {U V P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Zero P]

/-- Critical-fiber linearization $L_u = \mathrm{d}_v\mathcal{F}(\iota(u), 0)$ of a parameterized
vector field $\mathcal{F} \colon V \times P \to V$ along the critical embedding $\iota$. -/
noncomputable def slowLinearization (ι : U →L[ℝ] V) (F : V × P → V) (u : U) : V →L[ℝ] V :=
  fderiv ℝ (fun v ↦ F (v, 0)) (ι u)

/-- Definitional equality for `Dynamics.slowLinearization`. -/
lemma slowLinearization_def (ι : U →L[ℝ] V) (F : V × P → V) (u : U) :
    slowLinearization ι F u = fderiv ℝ (fun v ↦ F (v, 0)) (ι u) := rfl

/-- Pointwise evaluation of `Dynamics.slowLinearization`. -/
@[simp, grind =]
lemma slowLinearization_apply (ι : U →L[ℝ] V) (F : V × P → V) (u : U) (v : V) :
    slowLinearization ι F u v = fderiv ℝ (fun v' ↦ F (v', 0)) (ι u) v := rfl

/-- Homological operator $\mathcal{H}(\Phi', g')(u, p) = \iota(g'(u, p)) - L_u(\Phi'(u, p))$ for a
correction pair $(\Phi', g')$. -/
noncomputable def homologicalOp (ι : U →L[ℝ] V) (F : V × P → V) (Φ' : U × P → V)
    (g' : U × P → U) (u : U) (p : P) : V :=
  ι (g' (u, p)) - slowLinearization ι F u (Φ' (u, p))

/-- Definitional equality for `Dynamics.homologicalOp`. -/
lemma homologicalOp_def (ι : U →L[ℝ] V) (F : V × P → V) (Φ' : U × P → V) (g' : U × P → U) :
    homologicalOp ι F Φ' g' =
      fun u p ↦ ι (g' (u, p)) - slowLinearization ι F u (Φ' (u, p)) := rfl

/-- Pointwise evaluation of `Dynamics.homologicalOp`. -/
@[simp, grind =]
lemma homologicalOp_apply (ι : U →L[ℝ] V) (F : V × P → V) (Φ' : U × P → V) (g' : U × P → U)
    (u : U) (p : P) :
    homologicalOp ι F Φ' g' u p = ι (g' (u, p)) - slowLinearization ι F u (Φ' (u, p)) := rfl

/-- Pointwise homological equation predicate at $(u, p)$: $\Phi'(u, p) \in \ker \Pi$ and
$\mathcal{H}(\Phi', g')(u, p) = r(u, p)$. -/
def SolvesHomologicalEqAt (π : V →L[ℝ] U) (ι : U →L[ℝ] V) (F : V × P → V) (r : U × P → V)
    (Φ' : U × P → V) (g' : U × P → U) (u : U) (p : P) : Prop :=
  Φ' (u, p) ∈ LinearMap.ker π.toLinearMap ∧ homologicalOp ι F Φ' g' u p = r (u, p)

/-- Definitional equality for `Dynamics.SolvesHomologicalEqAt`. -/
lemma solvesHomologicalEqAt_def (π : V →L[ℝ] U) (ι : U →L[ℝ] V) (F : V × P → V) (r : U × P → V)
    (Φ' : U × P → V) (g' : U × P → U) (u : U) (p : P) :
    SolvesHomologicalEqAt π ι F r Φ' g' u p =
      (Φ' (u, p) ∈ LinearMap.ker π.toLinearMap ∧ homologicalOp ι F Φ' g' u p = r (u, p)) := rfl

/-- Characterization of `Dynamics.SolvesHomologicalEqAt`. -/
@[simp, grind =]
lemma solvesHomologicalEqAt_iff {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {F : V × P → V}
    {r : U × P → V} {Φ' : U × P → V} {g' : U × P → U} {u : U} {p : P} :
    SolvesHomologicalEqAt π ι F r Φ' g' u p ↔
      Φ' (u, p) ∈ LinearMap.ker π.toLinearMap ∧ homologicalOp ι F Φ' g' u p = r (u, p) := Iff.rfl

/-- Nonlinear homological remainder
$\mathcal{E}(\Phi, g; \Phi', g')(u, p) = (\mathcal{F}(\Phi + \Phi', p) - \mathcal{F}(\Phi, p) -
L_u(\Phi')) - (\mathrm{d}_u\Phi[g'] - \iota(g')) - \mathrm{d}_u\Phi'[g + g']$ evaluated at
$(u, p)$. -/
noncomputable def homologicalRemainder (ι : U →L[ℝ] V) (F : V × P → V) (Φ : U × P → V)
    (g : U × P → U) (Φ' : U × P → V) (g' : U × P → U) (u : U) (p : P) : V :=
  (F (Φ (u, p) + Φ' (u, p), p) - F (Φ (u, p), p) - slowLinearization ι F u (Φ' (u, p))) -
    (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g' (u, p)) - ι (g' (u, p))) -
    fderiv ℝ (fun u' ↦ Φ' (u', p)) u (g (u, p) + g' (u, p))

/-- Definitional equality for `Dynamics.homologicalRemainder`. -/
lemma homologicalRemainder_def (ι : U →L[ℝ] V) (F : V × P → V) (Φ : U × P → V) (g : U × P → U)
    (Φ' : U × P → V) (g' : U × P → U) :
    homologicalRemainder ι F Φ g Φ' g' =
      fun u p ↦
        (F (Φ (u, p) + Φ' (u, p), p) - F (Φ (u, p), p) - slowLinearization ι F u (Φ' (u, p))) -
          (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g' (u, p)) - ι (g' (u, p))) -
          fderiv ℝ (fun u' ↦ Φ' (u', p)) u (g (u, p) + g' (u, p)) := rfl

/-- Pointwise evaluation of `Dynamics.homologicalRemainder`. -/
@[simp, grind =]
lemma homologicalRemainder_apply (ι : U →L[ℝ] V) (F : V × P → V) (Φ : U × P → V) (g : U × P → U)
    (Φ' : U × P → V) (g' : U × P → U) (u : U) (p : P) :
    homologicalRemainder ι F Φ g Φ' g' u p =
      (F (Φ (u, p) + Φ' (u, p), p) - F (Φ (u, p), p) - slowLinearization ι F u (Φ' (u, p))) -
        (fderiv ℝ (fun u' ↦ Φ (u', p)) u (g' (u, p)) - ι (g' (u, p))) -
        fderiv ℝ (fun u' ↦ Φ' (u', p)) u (g (u, p) + g' (u, p)) := rfl

end HomologicalDefs

/-! ### Direct-sum splitting and resolvent Dini-Grönwall fast decay -/

section SplittingAndGronwall

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Operator-level left-inverse identity $\Pi \circ \iota = \mathrm{id}_U$ for an
amplitude-equilibrium splitting. -/
theorem IsAmplitudeSplitting.comp_eq_id {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    (h : IsAmplitudeSplitting π ι) : π.comp ι = ContinuousLinearMap.id ℝ U :=
  ContinuousLinearMap.ext fun u ↦ h u

/-- Under an amplitude-equilibrium splitting $(\Pi, \iota)$, the critical embedding $\iota$ is
injective. -/
theorem IsAmplitudeSplitting.injective_incl {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    (h : IsAmplitudeSplitting π ι) : Function.Injective ι :=
  Function.LeftInverse.injective h

/-- Under an amplitude-equilibrium splitting $(\Pi, \iota)$, the slow projection $\Pi$ is
surjective. -/
theorem IsAmplitudeSplitting.surjective_proj {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    (h : IsAmplitudeSplitting π ι) : Function.Surjective π :=
  Function.RightInverse.surjective h

/-- Under an amplitude-equilibrium splitting $(\Pi, \iota)$, the slow projection annihilates the
fast complement: $\Pi \circ Q = 0$. -/
theorem IsAmplitudeSplitting.proj_comp_fastComplement {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    (h : IsAmplitudeSplitting π ι) : π.comp (fastComplement π ι) = 0 := by
  ext v
  simp [h (π v)]

private lemma IsAmplitudeSplitting.fastComplement_mem_ker {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    (h : IsAmplitudeSplitting π ι) (v : V) :
    fastComplement π ι v ∈ LinearMap.ker π.toLinearMap := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.comp_apply,
    h.proj_comp_fastComplement, zero_apply]

/-- Under an amplitude-equilibrium splitting $(\Pi, \iota)$, the fast complement annihilates the
critical embedding: $Q \circ \iota = 0$. -/
theorem IsAmplitudeSplitting.fastComplement_comp_incl {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    (h : IsAmplitudeSplitting π ι) : (fastComplement π ι).comp ι = 0 := by
  ext u
  simp [h u]

/-- Under an amplitude-equilibrium splitting $(\Pi, \iota)$, the fast complement $Q$ is
idempotent: $Q \circ Q = Q$. -/
theorem IsAmplitudeSplitting.fastComplement_comp_self {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    (h : IsAmplitudeSplitting π ι) :
    (fastComplement π ι).comp (fastComplement π ι) = fastComplement π ι := by
  ext v
  simp [h (π v)]

/-- An amplitude-equilibrium splitting $(\Pi, \iota)$ induces the internal direct-sum
decomposition $V = \mathrm{im}(\iota) \oplus \ker(\Pi)$. -/
theorem IsAmplitudeSplitting.isCompl_range_ker {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    (h : IsAmplitudeSplitting π ι) :
    IsCompl (LinearMap.range ι.toLinearMap) (LinearMap.ker π.toLinearMap) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro v ⟨⟨u, rfl⟩, hv⟩
    have hπ : π (ι u) = 0 := hv
    rw [h u] at hπ
    simp [hπ]
  · rw [eq_top_iff]
    intro v _
    have hdecomp : ι (π v) + fastComplement π ι v = v := by simp
    exact hdecomp ▸ Submodule.add_mem_sup ⟨π v, rfl⟩ (h.fastComplement_mem_ker v)

/-- Fast-fiber coercivity: if $L$ has a fast spectral gap of rate $\nu > 0$ relative to
$(\Pi, \iota)$, then $\nu\|w\| \le \|L(w)\|$ for all $w \in \ker \Pi$. -/
theorem HasFastSpectralGap.norm_mul_le_norm {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {L : V →L[ℝ] V}
    {ν : ℝ} (h : HasFastSpectralGap π ι L ν) {w : V} (hw : w ∈ LinearMap.ker π.toLinearMap) :
    ν * ‖w‖ ≤ ‖L w‖ := by
  simpa using h.2.2.2 0 w le_rfl hw

/-- Under a fast spectral gap of rate $\nu > 0$, $L$ is injective on $\ker \Pi$, so
$\ker L \cap \ker \Pi = \{0\}$. -/
theorem HasFastSpectralGap.ker_inf_ker_eq_bot {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {L : V →L[ℝ] V}
    {ν : ℝ} (h : HasFastSpectralGap π ι L ν) :
    LinearMap.ker L.toLinearMap ⊓ LinearMap.ker π.toLinearMap = ⊥ := by
  rw [eq_bot_iff]
  rintro w ⟨hwL, hwπ⟩
  have hcoerc := h.norm_mul_le_norm hwπ
  have hLw : L w = 0 := hwL
  rw [hLw, norm_zero] at hcoerc
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hcoerc h.2.2.1)

/-- When $(\Pi, \iota)$ is an amplitude-equilibrium splitting and $L$ has a fast spectral gap
relative to $(\Pi, \iota)$, the slow projection annihilates $L$ globally: $\Pi \circ L = 0$. -/
theorem HasFastSpectralGap.comp_eq_zero {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {L : V →L[ℝ] V}
    {ν : ℝ} (hgap : HasFastSpectralGap π ι L ν) (hsplit : IsAmplitudeSplitting π ι) :
    π.comp L = 0 := by
  ext v
  have hdecomp : ι (π v) + fastComplement π ι v = v := by simp
  have hLker : L (fastComplement π ι v) ∈ LinearMap.ker π.toLinearMap :=
    hgap.2.1 _ (hsplit.fastComplement_mem_ker v)
  have hπL : π (L (fastComplement π ι v)) = 0 := hLker
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  rw [← hdecomp, map_add, map_add, hgap.1 (π v), map_zero, zero_add, hπL]

/-- Resolvent Dini-Grönwall fast decay: if $L$ has a fast spectral gap of rate $\nu > 0$ relative
to $(\Pi, \iota)$, and $w \colon \mathbb{R} \to V$ is continuous on $[a, b]$ with $\Pi(w(t)) = 0$,
right derivative $w'(t)$ within $[t, \infty)$, and $\|w'(t) - L(w(t))\| \le \kappa\|w(t)\| +
\varepsilon$ on $[a, b)$ for $\kappa < \nu$, then
$\|w(t)\| \le \|w(a)\| e^{-(\nu - \kappa)(t - a)} + \frac{\varepsilon}{\nu - \kappa}(1 -
e^{-(\nu - \kappa)(t - a)})$ for all $t \in [a, b]$. -/
theorem HasFastSpectralGap.norm_le_exp_add_div_of_hasDerivWithinAt {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    {L : V →L[ℝ] V} {ν : ℝ} (hgap : HasFastSpectralGap π ι L ν) {w w' : ℝ → V} {a b κ ε : ℝ}
    (hκ : κ < ν) (hw_cont : ContinuousOn w (Icc a b)) (hw_ker : ∀ t ∈ Ico a b, π (w t) = 0)
    (hw_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt w (w' t) (Ici t) t)
    (hw_bound : ∀ t ∈ Ico a b, ‖w' t - L (w t)‖ ≤ κ * ‖w t‖ + ε) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ≤ ‖w a‖ * Real.exp (-(ν - κ) * (t - a)) +
      (ε / (ν - κ)) * (1 - Real.exp (-(ν - κ) * (t - a))) := by
  have hK : -(ν - κ) ≠ 0 := by linarith
  have hlim : ∀ t ∈ Ico a b, ∀ r, (-ν * ‖w t‖ + ‖w' t - L (w t)‖) < r →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (‖w z‖ - ‖w t‖) < r := by
    intro t ht r hr
    have h_slope : Tendsto (slope w t) (𝓝[>] t) (𝓝 (w' t)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 (hw_deriv t ht).Ioi_of_Ici
    have h_cont : Tendsto w (𝓝[>] t) (𝓝 (w t)) :=
      (hw_deriv t ht).Ioi_of_Ici.continuousWithinAt
    have h_rhs : Tendsto (fun z ↦ -ν * ‖w z‖ + ‖slope w t z - L (w z)‖) (𝓝[>] t)
        (𝓝 (-ν * ‖w t‖ + ‖w' t - L (w t)‖)) :=
      (h_cont.norm.const_mul (-ν)).add (h_slope.sub ((L.continuous.tendsto _).comp h_cont)).norm
    have h_ev : ∀ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (‖w z‖ - ‖w t‖) < r := by
      filter_upwards [Ioo_mem_nhdsGT ht.2, h_rhs (isOpen_Iio.mem_nhds hr)] with z hz hz_lt
      have hpos : 0 < z - t := sub_pos.2 hz.1
      have hker : w z ∈ LinearMap.ker π.toLinearMap := hw_ker z ⟨ht.1.trans hz.1.le, hz.2⟩
      have hres := hgap.2.2.2 (z - t)⁻¹ (w z) (inv_nonneg.2 hpos.le) hker
      have hcalc : (z - t)⁻¹ * (‖w z‖ - ‖w t‖) ≤ -ν * ‖w z‖ + ‖slope w t z - L (w z)‖ := by
        have h1 : ‖(z - t)⁻¹ • w z - L (w z)‖ ≤
            ‖(z - t)⁻¹ • w t‖ + ‖slope w t z - L (w z)‖ := by
          have heq : (z - t)⁻¹ • w z - L (w z) =
              (z - t)⁻¹ • w t + (slope w t z - L (w z)) := by
            simp only [slope_def_module, smul_sub]
            abel
          rw [heq]
          exact norm_add_le _ _
        have h2 : ‖(z - t)⁻¹ • w t‖ = (z - t)⁻¹ * ‖w t‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
        linarith
      exact hcalc.trans_lt hz_lt
    exact h_ev.frequently
  have hgr := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s ↦ ‖w s‖) (f' := fun s ↦ -ν * ‖w s‖ + ‖w' s - L (w s)‖)
    (δ := ‖w a‖) (K := -(ν - κ)) (ε := ε)
    hw_cont.norm hlim le_rfl (fun s hs ↦ by linarith [hw_bound s hs]) t ht
  rw [gronwallBound_of_K_ne_0 hK] at hgr
  dsimp only at hgr
  have hdiv : ε / -(ν - κ) * (Real.exp (-(ν - κ) * (t - a)) - 1) =
      (ε / (ν - κ)) * (1 - Real.exp (-(ν - κ) * (t - a))) := by
    rw [div_neg]
    ring
  linarith

end SplittingAndGronwall

/-! ### Reduced projection, homological solvability, slaved contraction, and error bounds -/

section ReducedAndLift

variable {U V P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Zero P]

/-- Reduced projection formula: if $(\Phi, g)$ is an invariant slow manifold on $\Omega$ and
$(u', p) \in \Omega$ for $u'$ in a neighborhood of $u$, then
$g(u, p) = \Pi(\mathcal{F}(\Phi(u, p), p))$. -/
theorem IsInvariantSlowManifoldOn.reduced_eq_proj {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    {F : V × P → V} {Ω : Set (U × P)} {Φ : U × P → V} {g : U × P → U}
    (hinv : IsInvariantSlowManifoldOn π ι F Ω Φ g) {u : U} {p : P} (hmem : (u, p) ∈ Ω)
    (hnhds : ∀ᶠ u' in 𝓝 u, (u', p) ∈ Ω) :
    g (u, p) = π (F (Φ (u, p), p)) := by
  have h_eq : (fun u' ↦ π (Φ (u', p))) =ᶠ[𝓝 u] id :=
    hnhds.mono fun u' hu' ↦ hinv.1 u' p hu'
  have hf1 : HasFDerivAt (fun u' ↦ π (Φ (u', p))) (π.comp (fderiv ℝ (fun u' ↦ Φ (u', p)) u)) u :=
    π.hasFDerivAt.comp u (hinv.2.2 u p hmem).1.hasFDerivAt
  have hf2 : HasFDerivAt (fun u' ↦ π (Φ (u', p))) (ContinuousLinearMap.id ℝ U) u :=
    (hasFDerivAt_id u).congr_of_eventuallyEq h_eq
  have happ := ContinuousLinearMap.ext_iff.mp (hf1.unique hf2) (g (u, p))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    (hinv.2.2 u p hmem).2] at happ
  exact happ.symm

/-- Trajectory lifting: if $(\Phi, g)$ is an invariant slow manifold on $\Omega$ and a curve
$u \colon \mathbb{R} \to U$ satisfies $(u(t), p) \in \Omega$ and $\dot{u}(t) = g(u(t), p)$, then
the lifted curve $s \mapsto \Phi(u(s), p)$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}s}\Phi(u(s), p)\big|_{s = t} = \mathcal{F}(\Phi(u(t), p), p)$. -/
theorem IsInvariantSlowManifoldOn.hasDerivAt_lift {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    {F : V × P → V} {Ω : Set (U × P)} {Φ : U × P → V} {g : U × P → U}
    (hinv : IsInvariantSlowManifoldOn π ι F Ω Φ g) {u : ℝ → U} {p : P} {t : ℝ}
    (hmem : (u t, p) ∈ Ω) (hu : HasDerivAt u (g (u t, p)) t) :
    HasDerivAt (fun s ↦ Φ (u s, p)) (F (Φ (u t, p), p)) t := by
  obtain ⟨hdiff, htang⟩ := hinv.2.2 (u t) p hmem
  simpa only [Function.comp_def, htang] using hdiff.hasFDerivAt.comp_hasDerivAt t hu

end ReducedAndLift

section HomologicalAndBanach

variable {U V P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Zero P]

/-- Homological cancellation identity: when $u' \mapsto \Phi(u', p)$ and $u' \mapsto \Phi'(u', p)$
are Fréchet differentiable at $u$, the perturbed tangency residual decomposes as
$\mathcal{R}_{\mathcal{F}}(\Phi + \Phi', g + g')(u, p) = (\mathcal{R}_{\mathcal{F}}(\Phi, g)(u, p)
- \mathcal{H}(\Phi', g')(u, p)) + \mathcal{E}(\Phi, g; \Phi', g')(u, p)$. -/
theorem tangencyResidual_add (ι : U →L[ℝ] V) (F : V × P → V) (Φ : U × P → V) (g : U × P → U)
    (Φ' : U × P → V) (g' : U × P → U) {u : U} {p : P}
    (hΦ : DifferentiableAt ℝ (fun u' ↦ Φ (u', p)) u)
    (hΦ' : DifferentiableAt ℝ (fun u' ↦ Φ' (u', p)) u) :
    tangencyResidual F (Φ + Φ') (g + g') u p =
      (tangencyResidual F Φ g u p - homologicalOp ι F Φ' g' u p) +
        homologicalRemainder ι F Φ g Φ' g' u p := by
  have hfderiv : fderiv ℝ (fun u' ↦ Φ (u', p) + Φ' (u', p)) u =
      fderiv ℝ (fun u' ↦ Φ (u', p)) u + fderiv ℝ (fun u' ↦ Φ' (u', p)) u :=
    fderiv_add hΦ hΦ'
  simp only [tangencyResidual_apply, homologicalOp_apply, homologicalRemainder_apply,
    Pi.add_apply, hfderiv, add_apply, map_add]
  abel

/-- Unique reduced homological projection: under an amplitude-equilibrium splitting $(\Pi, \iota)$
and a fast spectral gap for $L_u = \mathrm{d}_v\mathcal{F}(\iota(u), 0)$, any solution $(\Phi', g')$
of the homological equation for $r$ at $(u, p)$ satisfies $g'(u, p) = \Pi(r(u, p))$. -/
theorem SolvesHomologicalEqAt.reduced_eq_proj {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {F : V × P → V}
    {r : U × P → V} {Φ' : U × P → V} {g' : U × P → U} {u : U} {p : P} {ν : ℝ}
    (hsol : SolvesHomologicalEqAt π ι F r Φ' g' u p) (hsplit : IsAmplitudeSplitting π ι)
    (hgap : HasFastSpectralGap π ι (slowLinearization ι F u) ν) :
    g' (u, p) = π (r (u, p)) := by
  have hπ : π (homologicalOp ι F Φ' g' u p) = π (r (u, p)) := congrArg π hsol.2
  have hL0 : π (slowLinearization ι F u (Φ' (u, p))) = 0 :=
    hgap.2.1 (Φ' (u, p)) hsol.1
  simpa only [homologicalOp_apply, map_sub, hsplit (g' (u, p)), hL0, sub_zero] using hπ

/-- Uniqueness in both components for the homological equation at $(u, p)$ under an
amplitude-equilibrium splitting and a fast spectral gap for $L_u$. -/
theorem SolvesHomologicalEqAt.unique {π : V →L[ℝ] U} {ι : U →L[ℝ] V} {F : V × P → V}
    {r : U × P → V} {Φ₁' Φ₂' : U × P → V} {g₁' g₂' : U × P → U} {u : U} {p : P} {ν : ℝ}
    (hsol₁ : SolvesHomologicalEqAt π ι F r Φ₁' g₁' u p)
    (hsol₂ : SolvesHomologicalEqAt π ι F r Φ₂' g₂' u p)
    (hsplit : IsAmplitudeSplitting π ι)
    (hgap : HasFastSpectralGap π ι (slowLinearization ι F u) ν) :
    Φ₁' (u, p) = Φ₂' (u, p) ∧ g₁' (u, p) = g₂' (u, p) := by
  have hg₁ : g₁' (u, p) = π (r (u, p)) := hsol₁.reduced_eq_proj hsplit hgap
  have hg₂ : g₂' (u, p) = π (r (u, p)) := hsol₂.reduced_eq_proj hsplit hgap
  have hg_eq : g₁' (u, p) = g₂' (u, p) := hg₁.trans hg₂.symm
  have hdiff_ker : Φ₁' (u, p) - Φ₂' (u, p) ∈ LinearMap.ker π.toLinearMap :=
    Submodule.sub_mem _ hsol₁.1 hsol₂.1
  have hL_eq : slowLinearization ι F u (Φ₁' (u, p) - Φ₂' (u, p)) = 0 := by
    have heq := hsol₁.2.trans hsol₂.2.symm
    simp only [homologicalOp_apply, hg_eq] at heq
    have hsub : slowLinearization ι F u (Φ₁' (u, p)) = slowLinearization ι F u (Φ₂' (u, p)) :=
      sub_right_inj.mp heq
    rw [map_sub, hsub, sub_self]
  have hmem_bot : Φ₁' (u, p) - Φ₂' (u, p) ∈
      LinearMap.ker (slowLinearization ι F u).toLinearMap ⊓ LinearMap.ker π.toLinearMap :=
    ⟨hL_eq, hdiff_ker⟩
  rw [hgap.ker_inf_ker_eq_bot, Submodule.mem_bot] at hmem_bot
  exact ⟨sub_eq_zero.mp hmem_bot, hg_eq⟩

end HomologicalAndBanach

section BanachFiberContraction

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma contractingWith_kerRestrict (π : V →L[ℝ] U) {G : V → V} {K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hmaps : ∀ w ∈ LinearMap.ker π.toLinearMap, G w ∈ LinearMap.ker π.toLinearMap)
    (hlip : ∀ w₁ ∈ LinearMap.ker π.toLinearMap, ∀ w₂ ∈ LinearMap.ker π.toLinearMap,
      ‖G w₁ - G w₂‖ ≤ K * ‖w₁ - w₂‖) :
    ContractingWith (Real.toNNReal K)
      (fun x : LinearMap.ker π.toLinearMap ↦ ⟨G x.val, hmaps x.val x.property⟩) := by
  refine ⟨(Real.toNNReal_lt_one).mpr hK1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK0]
  exact hlip x.val x.property y.val y.property

variable [CompleteSpace V]

/-- The Banach fiber contraction $G \colon V \to V$ on $\ker \Pi$ admits a unique fixed point
$w^* \in \ker \Pi$, and every fixed point $w \in \ker \Pi$ satisfies $\|w\| \le \|G(0)\| / (1 - K)$.
-/
theorem existsUnique_ker_fixedPoint (π : V →L[ℝ] U) {G : V → V} {K : ℝ} (hK0 : 0 ≤ K)
    (hK1 : K < 1)
    (hmaps : ∀ w ∈ LinearMap.ker π.toLinearMap, G w ∈ LinearMap.ker π.toLinearMap)
    (hlip : ∀ w₁ ∈ LinearMap.ker π.toLinearMap, ∀ w₂ ∈ LinearMap.ker π.toLinearMap,
      ‖G w₁ - G w₂‖ ≤ K * ‖w₁ - w₂‖) :
    (∃! w, w ∈ LinearMap.ker π.toLinearMap ∧ G w = w) ∧
      ∀ w, w ∈ LinearMap.ker π.toLinearMap → G w = w → ‖w‖ ≤ ‖G 0‖ / (1 - K) := by
  let W : Submodule ℝ V := LinearMap.ker π.toLinearMap
  have : CompleteSpace W := π.isClosed_ker.completeSpace_coe
  let G_W : W → W := fun x ↦ ⟨G x.val, hmaps x.val x.property⟩
  have hcontr := contractingWith_kerRestrict π hK0 hK1 hmaps hlip
  let w_star : W := hcontr.fixedPoint G_W
  have hfw : G w_star.val = w_star.val := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hnorm : ∀ z, z ∈ LinearMap.ker π.toLinearMap → G z = z → ‖z‖ ≤ ‖G 0‖ / (1 - K) := by
    intro z hz hfz
    have htri : ‖z‖ ≤ ‖G z - G 0‖ + ‖G 0‖ := by
      calc ‖z‖ = ‖G z - G 0 + G 0‖ := by rw [hfz, sub_add_cancel]
        _ ≤ ‖G z - G 0‖ + ‖G 0‖ := norm_add_le _ _
    have hlipz : ‖G z - G 0‖ ≤ K * ‖z‖ := by
      simpa only [sub_zero] using hlip z hz 0 (Submodule.zero_mem _)
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine ⟨⟨w_star.val, ⟨w_star.property, hfw⟩, fun z ⟨hz, hfz⟩ ↦ ?_⟩, hnorm⟩
  exact congrArg Subtype.val (hcontr.fixedPoint_unique (x := ⟨z, hz⟩) (Subtype.ext hfz))

/-- Unique fixed point $w^* \in \ker \Pi$ of a $K$-contraction $G \colon V \to V$ preserving
$\ker \Pi$ on a real Banach space $V$. -/
noncomputable def kerFixedPoint (π : V →L[ℝ] U) {G : V → V} {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hmaps : ∀ w ∈ LinearMap.ker π.toLinearMap, G w ∈ LinearMap.ker π.toLinearMap)
    (hlip : ∀ w₁ ∈ LinearMap.ker π.toLinearMap, ∀ w₂ ∈ LinearMap.ker π.toLinearMap,
      ‖G w₁ - G w₂‖ ≤ K * ‖w₁ - w₂‖) : V :=
  (existsUnique_ker_fixedPoint π hK0 hK1 hmaps hlip).1.choose

/-- Membership $w^* \in \ker \Pi$ for `Dynamics.kerFixedPoint`. -/
theorem kerFixedPoint_mem (π : V →L[ℝ] U) {G : V → V} {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hmaps : ∀ w ∈ LinearMap.ker π.toLinearMap, G w ∈ LinearMap.ker π.toLinearMap)
    (hlip : ∀ w₁ ∈ LinearMap.ker π.toLinearMap, ∀ w₂ ∈ LinearMap.ker π.toLinearMap,
      ‖G w₁ - G w₂‖ ≤ K * ‖w₁ - w₂‖) :
    kerFixedPoint π hK0 hK1 hmaps hlip ∈ LinearMap.ker π.toLinearMap :=
  (existsUnique_ker_fixedPoint π hK0 hK1 hmaps hlip).1.choose_spec.1.1

/-- Fixed-point equation $G(w^*) = w^*$ for `Dynamics.kerFixedPoint`. -/
theorem kerFixedPoint_eq (π : V →L[ℝ] U) {G : V → V} {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hmaps : ∀ w ∈ LinearMap.ker π.toLinearMap, G w ∈ LinearMap.ker π.toLinearMap)
    (hlip : ∀ w₁ ∈ LinearMap.ker π.toLinearMap, ∀ w₂ ∈ LinearMap.ker π.toLinearMap,
      ‖G w₁ - G w₂‖ ≤ K * ‖w₁ - w₂‖) :
    G (kerFixedPoint π hK0 hK1 hmaps hlip) = kerFixedPoint π hK0 hK1 hmaps hlip :=
  (existsUnique_ker_fixedPoint π hK0 hK1 hmaps hlip).1.choose_spec.1.2

/-- Quantitative norm bound $\|w^*\| \le \|G(0)\| / (1 - K)$ for `Dynamics.kerFixedPoint`. -/
theorem norm_kerFixedPoint_le (π : V →L[ℝ] U) {G : V → V} {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hmaps : ∀ w ∈ LinearMap.ker π.toLinearMap, G w ∈ LinearMap.ker π.toLinearMap)
    (hlip : ∀ w₁ ∈ LinearMap.ker π.toLinearMap, ∀ w₂ ∈ LinearMap.ker π.toLinearMap,
      ‖G w₁ - G w₂‖ ≤ K * ‖w₁ - w₂‖) :
    ‖kerFixedPoint π hK0 hK1 hmaps hlip‖ ≤ ‖G 0‖ / (1 - K) :=
  (existsUnique_ker_fixedPoint π hK0 hK1 hmaps hlip).2 _
    (kerFixedPoint_mem π hK0 hK1 hmaps hlip) (kerFixedPoint_eq π hK0 hK1 hmaps hlip)

end BanachFiberContraction

section AttractionAndErrorBounds

variable {U V P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Transverse exponential attraction: under a fast spectral gap of rate $\nu > 0$ for $L$, if the
fast-fiber defect $w(t) = \delta_{\Pi, \Phi}(v(t), p)$ is continuous on $[a, b]$ and satisfies
$\Pi(\Phi(\Pi(v(t)), p)) = \Pi(v(t))$, right derivative $w'(t)$ within $[t, \infty)$, and
$\|w'(t) - L(w(t))\| \le \kappa\|w(t)\|$ ($\kappa < \nu$) on $[a, b)$, then
$\|\delta_{\Pi, \Phi}(v(t), p)\| \le \|\delta_{\Pi, \Phi}(v(a), p)\| e^{-(\nu - \kappa)(t - a)}$
for all $t \in [a, b]$. -/
theorem HasFastSpectralGap.norm_fastFiberDefect_le_exp {π : V →L[ℝ] U} {ι : U →L[ℝ] V}
    {L : V →L[ℝ] V} {ν : ℝ} (hgap : HasFastSpectralGap π ι L ν) {Φ : U × P → V} {v w' : ℝ → V}
    {p : P} {a b κ : ℝ} (hκ : κ < ν)
    (hw_cont : ContinuousOn (fun t ↦ fastFiberDefect π Φ (v t) p) (Icc a b))
    (hsec : ∀ t ∈ Ico a b, π (Φ (π (v t), p)) = π (v t))
    (hw_deriv : ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun s ↦ fastFiberDefect π Φ (v s) p) (w' t) (Ici t) t)
    (hw_bound : ∀ t ∈ Ico a b,
      ‖w' t - L (fastFiberDefect π Φ (v t) p)‖ ≤ κ * ‖fastFiberDefect π Φ (v t) p‖) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖fastFiberDefect π Φ (v t) p‖ ≤
      ‖fastFiberDefect π Φ (v a) p‖ * Real.exp (-(ν - κ) * (t - a)) := by
  have hw_ker : ∀ s ∈ Ico a b, π (fastFiberDefect π Φ (v s) p) = 0 := by
    intro s hs
    simp [fastFiberDefect_apply, hsec s hs]
  have hw_bound0 : ∀ s ∈ Ico a b,
      ‖w' s - L (fastFiberDefect π Φ (v s) p)‖ ≤ κ * ‖fastFiberDefect π Φ (v s) p‖ + 0 := by
    intro s hs
    simpa only [add_zero] using hw_bound s hs
  simpa only [zero_div, zero_mul, add_zero] using
    hgap.norm_le_exp_add_div_of_hasDerivWithinAt hκ hw_cont hw_ker hw_deriv hw_bound0 ht

/-- Backward-horizon slow-manifold error bound: if along backward slow curves $u_T$ on $[-T, 0]$
($T > 0$) with $u_T(0) = u_0$ and uniformly bounded initial error $\|\tilde{\Phi}(u_T(-T), p) -
\Phi(u_T(-T), p)\| \le M$, the fiber difference $e_T(s) = \tilde{\Phi}(u_T(s), p) - \Phi(u_T(s), p)$
is continuous on $[-T, 0]$ and satisfies $\Pi(\tilde{\Phi}(u_T(s), p)) = \Pi(\Phi(u_T(s), p)) =
u_T(s)$ and $\|e_T'(s) - L(e_T(s))\| \le \kappa\|e_T(s)\| + \varepsilon$ ($\kappa < \nu$) on
$[-T, 0)$, then $\|\tilde{\Phi}(u_0, p) - \Phi(u_0, p)\| \le \varepsilon / (\nu - \kappa)$. -/
theorem HasFastSpectralGap.norm_manifold_sub_le_div_of_backward_horizon {π : V →L[ℝ] U}
    {ι : U →L[ℝ] V} {L : V →L[ℝ] V} {ν : ℝ} (hgap : HasFastSpectralGap π ι L ν)
    {Φ_tilde Φ : U × P → V} {u : ℝ → ℝ → U} {e' : ℝ → ℝ → V} {u₀ : U} {p : P} {κ ε M : ℝ}
    (hκ : κ < ν) (hu0 : ∀ T : ℝ, 0 < T → u T 0 = u₀)
    (hinit : ∀ T : ℝ, 0 < T → ‖Φ_tilde (u T (-T), p) - Φ (u T (-T), p)‖ ≤ M)
    (he_cont : ∀ T : ℝ, 0 < T →
      ContinuousOn (fun s ↦ Φ_tilde (u T s, p) - Φ (u T s, p)) (Icc (-T) 0))
    (hsec_tilde : ∀ T : ℝ, 0 < T → ∀ s ∈ Ico (-T) 0, π (Φ_tilde (u T s, p)) = u T s)
    (hsec : ∀ T : ℝ, 0 < T → ∀ s ∈ Ico (-T) 0, π (Φ (u T s, p)) = u T s)
    (he_deriv : ∀ T : ℝ, 0 < T → ∀ s ∈ Ico (-T) 0,
      HasDerivWithinAt (fun τ ↦ Φ_tilde (u T τ, p) - Φ (u T τ, p)) (e' T s) (Ici s) s)
    (he_bound : ∀ T : ℝ, 0 < T → ∀ s ∈ Ico (-T) 0,
      ‖e' T s - L (Φ_tilde (u T s, p) - Φ (u T s, p))‖ ≤
        κ * ‖Φ_tilde (u T s, p) - Φ (u T s, p)‖ + ε) :
    ‖Φ_tilde (u₀, p) - Φ (u₀, p)‖ ≤ ε / (ν - κ) := by
  have hγ : 0 < ν - κ := sub_pos.mpr hκ
  have hT_bound : ∀ T : ℝ, 0 < T →
      ‖Φ_tilde (u₀, p) - Φ (u₀, p)‖ ≤
        M * Real.exp (-(ν - κ) * T) + (ε / (ν - κ)) * (1 - Real.exp (-(ν - κ) * T)) := by
    intro T hT
    have hker : ∀ s ∈ Ico (-T) 0, π (Φ_tilde (u T s, p) - Φ (u T s, p)) = 0 := by
      intro s hs
      rw [map_sub, hsec_tilde T hT s hs, hsec T hT s hs, sub_self]
    have h0_mem : (0 : ℝ) ∈ Icc (-T) 0 := ⟨by linarith, le_rfl⟩
    have hgr := hgap.norm_le_exp_add_div_of_hasDerivWithinAt hκ (he_cont T hT) hker
      (he_deriv T hT) (he_bound T hT) h0_mem
    have hshift : (0 : ℝ) - -T = T := by ring
    rw [hu0 T hT, hshift] at hgr
    have hexp_pos : 0 ≤ Real.exp (-(ν - κ) * T) := (Real.exp_pos _).le
    have hinit_mul : ‖Φ_tilde (u T (-T), p) - Φ (u T (-T), p)‖ * Real.exp (-(ν - κ) * T) ≤
        M * Real.exp (-(ν - κ) * T) :=
      mul_le_mul_of_nonneg_right (hinit T hT) hexp_pos
    linarith
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-(ν - κ) * T)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
  have htend : Tendsto
      (fun T : ℝ ↦ M * Real.exp (-(ν - κ) * T) + (ε / (ν - κ)) * (1 - Real.exp (-(ν - κ) * T)))
      atTop (𝓝 (M * 0 + (ε / (ν - κ)) * (1 - 0))) :=
    (hexp.const_mul M).add ((tendsto_const_nhds.sub hexp).const_mul (ε / (ν - κ)))
  have hle : ‖Φ_tilde (u₀, p) - Φ (u₀, p)‖ ≤ M * 0 + (ε / (ν - κ)) * (1 - 0) :=
    ge_of_tendsto htend ((eventually_gt_atTop 0).mono fun T hT ↦ hT_bound T hT)
  linarith

/-- Reduced vector-field error estimate from a slow-manifold graph bound: if
$g(u_0, p) = \Pi(\mathcal{F}(\Phi(u_0, p), p))$, $\Pi(\mathrm{d}_u\tilde{\Phi}(u_0, p)[
\tilde{g}(u_0, p)]) = \tilde{g}(u_0, p)$, $\|\mathcal{F}(\tilde{\Phi}(u_0, p), p) -
\mathcal{F}(\Phi(u_0, p), p)\| \le L_{\mathcal{F}}\|\tilde{\Phi}(u_0, p) - \Phi(u_0, p)\|$ with
$L_{\mathcal{F}} \ge 0$, $\|\tilde{\Phi}(u_0, p) - \Phi(u_0, p)\| \le B$, and
$\|\mathcal{R}_{\mathcal{F}}(\tilde{\Phi}, \tilde{g})(u_0, p)\| \le \varepsilon$, then
$\|\tilde{g}(u_0, p) - g(u_0, p)\| \le \|\Pi\|(L_{\mathcal{F}} B + \varepsilon)$. -/
theorem norm_reduced_sub_le_of_manifold_bound (π : V →L[ℝ] U) {F : V × P → V}
    {Φ_tilde Φ : U × P → V} {g_tilde g : U × P → U} {u₀ : U} {p : P} {L_F B ε : ℝ}
    (hLF : 0 ≤ L_F) (hg : g (u₀, p) = π (F (Φ (u₀, p), p)))
    (hg_tilde : π (fderiv ℝ (fun u' ↦ Φ_tilde (u', p)) u₀ (g_tilde (u₀, p))) = g_tilde (u₀, p))
    (hlip : ‖F (Φ_tilde (u₀, p), p) - F (Φ (u₀, p), p)‖ ≤ L_F * ‖Φ_tilde (u₀, p) - Φ (u₀, p)‖)
    (hman : ‖Φ_tilde (u₀, p) - Φ (u₀, p)‖ ≤ B)
    (hres : ‖tangencyResidual F Φ_tilde g_tilde u₀ p‖ ≤ ε) :
    ‖g_tilde (u₀, p) - g (u₀, p)‖ ≤ ‖π‖ * (L_F * B + ε) := by
  have hdiff_eq : g_tilde (u₀, p) - g (u₀, p) =
      π ((F (Φ_tilde (u₀, p), p) - F (Φ (u₀, p), p)) -
        tangencyResidual F Φ_tilde g_tilde u₀ p) := by
    rw [tangencyResidual_apply]
    simp only [map_sub, hg_tilde, ← hg]
    abel
  rw [hdiff_eq]
  refine (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg π))
  calc ‖(F (Φ_tilde (u₀, p), p) - F (Φ (u₀, p), p)) - tangencyResidual F Φ_tilde g_tilde u₀ p‖
    _ ≤ ‖F (Φ_tilde (u₀, p), p) - F (Φ (u₀, p), p)‖ +
          ‖tangencyResidual F Φ_tilde g_tilde u₀ p‖ := norm_sub_le _ _
    _ ≤ L_F * ‖Φ_tilde (u₀, p) - Φ (u₀, p)‖ + ε := add_le_add hlip hres
    _ ≤ L_F * B + ε := add_le_add (mul_le_mul_of_nonneg_left hman hLF) le_rfl

/-- Combined backward-horizon reduced-field error bound
$\|\tilde{g}(u_0, p) - g(u_0, p)\| \le \|\Pi\|(L_{\mathcal{F}}\,\varepsilon / (\nu - \kappa) +
\varepsilon)$. -/
theorem HasFastSpectralGap.norm_reduced_sub_le_of_backward_horizon {π : V →L[ℝ] U}
    {ι : U →L[ℝ] V} {L : V →L[ℝ] V} {ν : ℝ} (hgap : HasFastSpectralGap π ι L ν)
    {F : V × P → V} {Φ_tilde Φ : U × P → V} {g_tilde g : U × P → U}
    {u : ℝ → ℝ → U} {e' : ℝ → ℝ → V} {u₀ : U} {p : P} {κ ε M L_F : ℝ}
    (hκ : κ < ν) (hLF : 0 ≤ L_F) (hu0 : ∀ T : ℝ, 0 < T → u T 0 = u₀)
    (hinit : ∀ T : ℝ, 0 < T → ‖Φ_tilde (u T (-T), p) - Φ (u T (-T), p)‖ ≤ M)
    (he_cont : ∀ T : ℝ, 0 < T →
      ContinuousOn (fun s ↦ Φ_tilde (u T s, p) - Φ (u T s, p)) (Icc (-T) 0))
    (hsec_tilde : ∀ T : ℝ, 0 < T → ∀ s ∈ Ico (-T) 0, π (Φ_tilde (u T s, p)) = u T s)
    (hsec : ∀ T : ℝ, 0 < T → ∀ s ∈ Ico (-T) 0, π (Φ (u T s, p)) = u T s)
    (he_deriv : ∀ T : ℝ, 0 < T → ∀ s ∈ Ico (-T) 0,
      HasDerivWithinAt (fun τ ↦ Φ_tilde (u T τ, p) - Φ (u T τ, p)) (e' T s) (Ici s) s)
    (he_bound : ∀ T : ℝ, 0 < T → ∀ s ∈ Ico (-T) 0,
      ‖e' T s - L (Φ_tilde (u T s, p) - Φ (u T s, p))‖ ≤
        κ * ‖Φ_tilde (u T s, p) - Φ (u T s, p)‖ + ε)
    (hg : g (u₀, p) = π (F (Φ (u₀, p), p)))
    (hg_tilde : π (fderiv ℝ (fun u' ↦ Φ_tilde (u', p)) u₀ (g_tilde (u₀, p))) = g_tilde (u₀, p))
    (hlip : ‖F (Φ_tilde (u₀, p), p) - F (Φ (u₀, p), p)‖ ≤ L_F * ‖Φ_tilde (u₀, p) - Φ (u₀, p)‖)
    (hres : ‖tangencyResidual F Φ_tilde g_tilde u₀ p‖ ≤ ε) :
    ‖g_tilde (u₀, p) - g (u₀, p)‖ ≤ ‖π‖ * (L_F * (ε / (ν - κ)) + ε) :=
  norm_reduced_sub_le_of_manifold_bound π hLF hg hg_tilde hlip
    (hgap.norm_manifold_sub_le_div_of_backward_horizon hκ hu0 hinit he_cont hsec_tilde hsec
      he_deriv he_bound)
    hres

end AttractionAndErrorBounds

/-! ### Curved planar parabolic slow-manifold and `[Nontrivial]` witnesses -/

section ParabolicWitnesses

/-- On any nontrivial real normed space $U$, the product $U \times U$ admits both an
amplitude-equilibrium splitting $(\mathrm{fst}, \mathrm{inl})$ and a continuous linear pair
$(\mathrm{snd}, \mathrm{inl})$ that fails `Dynamics.IsAmplitudeSplitting`. -/
theorem exists_isAmplitudeSplitting_and_not_isAmplitudeSplitting (U : Type*)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Nontrivial U] :
    (∃ (π : (U × U) →L[ℝ] U) (ι : U →L[ℝ] (U × U)), IsAmplitudeSplitting π ι) ∧
      ∃ (π : (U × U) →L[ℝ] U) (ι : U →L[ℝ] (U × U)), ¬ IsAmplitudeSplitting π ι := by
  refine ⟨⟨ContinuousLinearMap.fst ℝ U U, ContinuousLinearMap.inl ℝ U U, fun _ ↦ rfl⟩,
    ⟨ContinuousLinearMap.snd ℝ U U, ContinuousLinearMap.inl ℝ U U, ?_⟩⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  intro h
  exact hu (h u).symm

/-- Planar slow coordinate projection $\Pi(x, y) = x$ on $\mathbb{R} \times \mathbb{R}$. -/
def planarSlowProj : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ

/-- Definitional equality for `Dynamics.planarSlowProj`. -/
lemma planarSlowProj_def : planarSlowProj = ContinuousLinearMap.fst ℝ ℝ ℝ := rfl

/-- Pointwise evaluation of `Dynamics.planarSlowProj`. -/
@[simp, grind =]
lemma planarSlowProj_apply (v : ℝ × ℝ) : planarSlowProj v = v.1 := rfl

/-- Planar critical-fiber inclusion $\iota(u) = (u, 0)$ into $\mathbb{R} \times \mathbb{R}$. -/
def planarSlowIncl : ℝ →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.inl ℝ ℝ ℝ

/-- Definitional equality for `Dynamics.planarSlowIncl`. -/
lemma planarSlowIncl_def : planarSlowIncl = ContinuousLinearMap.inl ℝ ℝ ℝ := rfl

/-- Pointwise evaluation of `Dynamics.planarSlowIncl`. -/
@[simp, grind =]
lemma planarSlowIncl_apply (u : ℝ) : planarSlowIncl u = (u, 0) := rfl

/-- The planar pair $(\Pi(x, y) = x,\; \iota(u) = (u, 0))$ is an amplitude-equilibrium
splitting. -/
theorem isAmplitudeSplitting_planarSlow :
    IsAmplitudeSplitting planarSlowProj planarSlowIncl :=
  fun _ ↦ rfl

/-- Curved planar parabolic vector field
$\mathcal{F}((x, y), p) = (-p x^3,\; -y + p x^2 - 2 p^2 x^4)$ on
$(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$. -/
def planarParabolicField (vp : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (-vp.2 * vp.1.1 ^ 3, -vp.1.2 + vp.2 * vp.1.1 ^ 2 - 2 * vp.2 ^ 2 * vp.1.1 ^ 4)

/-- Definitional equality for `Dynamics.planarParabolicField`. -/
lemma planarParabolicField_def :
    planarParabolicField =
      fun vp : (ℝ × ℝ) × ℝ ↦
        (-vp.2 * vp.1.1 ^ 3, -vp.1.2 + vp.2 * vp.1.1 ^ 2 - 2 * vp.2 ^ 2 * vp.1.1 ^ 4) := rfl

/-- Pointwise evaluation of `Dynamics.planarParabolicField`. -/
@[simp, grind =]
lemma planarParabolicField_apply (v : ℝ × ℝ) (p : ℝ) :
    planarParabolicField (v, p) = (-p * v.1 ^ 3, -v.2 + p * v.1 ^ 2 - 2 * p ^ 2 * v.1 ^ 4) := rfl

private lemma slowLinearization_planarParabolicField_eq (u : ℝ) :
    slowLinearization planarSlowIncl planarParabolicField u =
      (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (-ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  rw [slowLinearization_def]
  have hfn : (fun v : ℝ × ℝ ↦ planarParabolicField (v, 0)) =
      ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (-ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    ext ⟨x, y⟩ <;> simp
  rw [hfn, ContinuousLinearMap.fderiv]

/-- At $p = 0$, the critical-fiber linearization $L_u = \mathrm{d}_v\mathcal{F}(\iota(u), 0)$ of
`Dynamics.planarParabolicField` has fast spectral gap of rate $1$ relative to
`(\Pi, \iota)`. -/
theorem hasFastSpectralGap_planarParabolicField (u : ℝ) :
    HasFastSpectralGap planarSlowProj planarSlowIncl
      (slowLinearization planarSlowIncl planarParabolicField u) 1 := by
  rw [slowLinearization_planarParabolicField_eq]
  refine ⟨fun _ ↦ by simp, fun w _ ↦ by simp, zero_lt_one, ?_⟩
  intro lam w hlam hw
  have hw1 : w.1 = 0 := hw
  have hw_eq : w = (0, w.2) := Prod.ext hw1 rfl
  rw [hw_eq]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.inr_apply, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg w.2),
    Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_sub_mk, sub_zero, sub_neg_eq_add]
  have hfactor : lam * w.2 + w.2 = (lam + 1) * w.2 := by ring
  have hnorm_rhs : ‖lam * w.2 + w.2‖ = (lam + 1) * ‖w.2‖ := by
    rw [hfactor, norm_mul, Real.norm_of_nonneg (by linarith)]
  rw [hnorm_rhs, max_eq_right (by positivity)]

/-- The zero operator on $\mathbb{R} \times \mathbb{R}$ fails `Dynamics.HasFastSpectralGap` for
every rate $\nu \in \mathbb{R}$ relative to `(planarSlowProj, planarSlowIncl)`. -/
theorem not_hasFastSpectralGap_zero_planarSlow (ν : ℝ) :
    ¬ HasFastSpectralGap planarSlowProj planarSlowIncl 0 ν := by
  intro h
  have hw : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.ker planarSlowProj.toLinearMap := rfl
  have hcoerc := h.norm_mul_le_norm hw
  simp only [zero_apply, Prod.norm_mk, norm_zero, norm_one,
    zero_le_one, max_eq_right, mul_one] at hcoerc
  linarith [h.2.2.1]

/-- Exact parabolic slow manifold embedding $\Phi(u, p) = (u, p u^2)$ for
`Dynamics.planarParabolicField`. -/
def planarParabolicManifold (up : ℝ × ℝ) : ℝ × ℝ :=
  (up.1, up.2 * up.1 ^ 2)

/-- Definitional equality for `Dynamics.planarParabolicManifold`. -/
lemma planarParabolicManifold_def :
    planarParabolicManifold = fun up : ℝ × ℝ ↦ (up.1, up.2 * up.1 ^ 2) := rfl

/-- Pointwise evaluation of `Dynamics.planarParabolicManifold`. -/
@[simp, grind =]
lemma planarParabolicManifold_apply (u p : ℝ) :
    planarParabolicManifold (u, p) = (u, p * u ^ 2) := rfl

/-- Exact cubic reduced vector field $g(u, p) = -p u^3$ on the parabolic slow manifold. -/
def planarParabolicReduced (up : ℝ × ℝ) : ℝ :=
  -up.2 * up.1 ^ 3

/-- Definitional equality for `Dynamics.planarParabolicReduced`. -/
lemma planarParabolicReduced_def :
    planarParabolicReduced = fun up : ℝ × ℝ ↦ -up.2 * up.1 ^ 3 := rfl

/-- Pointwise evaluation of `Dynamics.planarParabolicReduced`. -/
@[simp, grind =]
lemma planarParabolicReduced_apply (u p : ℝ) :
    planarParabolicReduced (u, p) = -p * u ^ 3 := rfl

private lemma hasFDerivAt_planarParabolicManifold (u p : ℝ) :
    HasFDerivAt (fun u' : ℝ ↦ planarParabolicManifold (u', p))
      ((ContinuousLinearMap.id ℝ ℝ).prod ((2 * p * u) • ContinuousLinearMap.id ℝ ℝ)) u := by
  have hd1 : HasDerivAt (fun u' : ℝ ↦ u') 1 u := hasDerivAt_id u
  have hd2 : HasDerivAt (fun u' : ℝ ↦ p * u' ^ 2) (2 * p * u) u := by
    convert (hasDerivAt_pow 2 u).const_mul p using 1
    ring
  have hprod := hd1.hasFDerivAt.prodMk hd2.hasFDerivAt
  refine hprod.congr_fderiv ?_
  ext1
  ext <;> simp [mul_comm]

/-- The parabolic pair $(\Phi(u, p) = (u, p u^2),\; g(u, p) = -p u^3)$ is a globally invariant
slow manifold on `Set.univ` for `Dynamics.planarParabolicField`. -/
theorem isInvariantSlowManifoldOn_planarParabolic :
    IsInvariantSlowManifoldOn planarSlowProj planarSlowIncl planarParabolicField univ
      planarParabolicManifold planarParabolicReduced := by
  refine ⟨fun u p _ ↦ rfl, fun u _ ↦ ⟨by simp, by simp⟩, fun u p _ ↦ ?_⟩
  have hf := hasFDerivAt_planarParabolicManifold u p
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  ext
  · simp
  · simp
    ring

/-- At $(u, p) = (1, 1)$, the flat critical section $((u, p) \mapsto \iota(u),\; 0)$ has nonzero
tangency residual $(-1, -1) \ne 0$ for `Dynamics.planarParabolicField`. -/
theorem tangencyResidual_planarSlowIncl_one_one :
    tangencyResidual planarParabolicField (fun up : ℝ × ℝ ↦ planarSlowIncl up.1) 0 1 1 =
      (-1, -1) ∧
    tangencyResidual planarParabolicField (fun up : ℝ × ℝ ↦ planarSlowIncl up.1) 0 1 1 ≠ 0 := by
  have hval :
      tangencyResidual planarParabolicField (fun up : ℝ × ℝ ↦ planarSlowIncl up.1) 0 1 1 =
        (-1, -1) := by
    simp only [tangencyResidual_apply, planarParabolicField_apply, planarSlowIncl_apply,
      Pi.zero_apply, map_zero, sub_zero]
    ext <;> norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  intro h0
  have h1 : (-1 : ℝ) = 0 := congrArg Prod.fst h0
  norm_num at h1

/-- The flat critical section $((u, p) \mapsto \iota(u),\; 0)$ fails
`Dynamics.IsInvariantSlowManifoldOn` on `Set.univ` for `Dynamics.planarParabolicField`. -/
theorem not_isInvariantSlowManifoldOn_planarSlowIncl :
    ¬ IsInvariantSlowManifoldOn planarSlowProj planarSlowIncl planarParabolicField univ
      (fun up : ℝ × ℝ ↦ planarSlowIncl up.1) 0 := by
  intro hinv
  have htang := (hinv.2.2 1 1 (mem_univ _)).2
  have hres :
      tangencyResidual planarParabolicField (fun up : ℝ × ℝ ↦ planarSlowIncl up.1) 0 1 1 = 0 := by
    rw [tangencyResidual_apply, htang, sub_self]
  exact tangencyResidual_planarSlowIncl_one_one.2 hres

/-- One-step homological manifold correction $\Phi'(u, p) = (0, p u^2)$ for
`Dynamics.planarParabolicField`. -/
def planarParabolicHomologicalManifold (up : ℝ × ℝ) : ℝ × ℝ :=
  (0, up.2 * up.1 ^ 2)

/-- Definitional equality for `Dynamics.planarParabolicHomologicalManifold`. -/
lemma planarParabolicHomologicalManifold_def :
    planarParabolicHomologicalManifold = fun up : ℝ × ℝ ↦ (0, up.2 * up.1 ^ 2) := rfl

/-- Pointwise evaluation of `Dynamics.planarParabolicHomologicalManifold`. -/
@[simp, grind =]
lemma planarParabolicHomologicalManifold_apply (u p : ℝ) :
    planarParabolicHomologicalManifold (u, p) = (0, p * u ^ 2) := rfl

/-- One-step homological reduced-field correction $g'(u, p) = -p u^3$ for
`Dynamics.planarParabolicField`. -/
def planarParabolicHomologicalReduced (up : ℝ × ℝ) : ℝ :=
  -up.2 * up.1 ^ 3

/-- Definitional equality for `Dynamics.planarParabolicHomologicalReduced`. -/
lemma planarParabolicHomologicalReduced_def :
    planarParabolicHomologicalReduced = fun up : ℝ × ℝ ↦ -up.2 * up.1 ^ 3 := rfl

/-- Pointwise evaluation of `Dynamics.planarParabolicHomologicalReduced`. -/
@[simp, grind =]
lemma planarParabolicHomologicalReduced_apply (u p : ℝ) :
    planarParabolicHomologicalReduced (u, p) = -p * u ^ 3 := rfl

/-- Leading-order residual $r(u, p) = (-p u^3, p u^2)$ of the flat section $(\iota, 0)$ for
`Dynamics.planarParabolicField`. -/
def planarParabolicLeadingResidual (up : ℝ × ℝ) : ℝ × ℝ :=
  (-up.2 * up.1 ^ 3, up.2 * up.1 ^ 2)

/-- Definitional equality for `Dynamics.planarParabolicLeadingResidual`. -/
lemma planarParabolicLeadingResidual_def :
    planarParabolicLeadingResidual = fun up : ℝ × ℝ ↦ (-up.2 * up.1 ^ 3, up.2 * up.1 ^ 2) := rfl

/-- Pointwise evaluation of `Dynamics.planarParabolicLeadingResidual`. -/
@[simp, grind =]
lemma planarParabolicLeadingResidual_apply (u p : ℝ) :
    planarParabolicLeadingResidual (u, p) = (-p * u ^ 3, p * u ^ 2) := rfl

/-- One homological iteration $(\Phi', g')(u, p) = ((0, p u^2), -p u^3)$ solves the homological
equation for the leading residual $(-p u^3, p u^2)$ and recovers the exact parabolic slow manifold
$\iota(u) + \Phi'(u, p) = \Phi(u, p)$ and $0 + g'(u, p) = g(u, p)$. -/
theorem solvesHomologicalEqAt_planarParabolic (u p : ℝ) :
    SolvesHomologicalEqAt planarSlowProj planarSlowIncl planarParabolicField
      planarParabolicLeadingResidual planarParabolicHomologicalManifold
      planarParabolicHomologicalReduced u p ∧
    planarSlowIncl u + planarParabolicHomologicalManifold (u, p) =
      planarParabolicManifold (u, p) ∧
    0 + planarParabolicHomologicalReduced (u, p) = planarParabolicReduced (u, p) := by
  refine ⟨⟨rfl, ?_⟩, ?_, by simp⟩
  · rw [homologicalOp_apply, slowLinearization_planarParabolicField_eq]
    ext <;> simp
  · ext <;> simp

end ParabolicWitnesses

end Dynamics
