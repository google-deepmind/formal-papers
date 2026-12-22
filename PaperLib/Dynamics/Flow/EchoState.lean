module

public import PaperLib.Dynamics.Flow.MinimalSet
public import PaperLib.Probability.StochasticApproximation.AttractorTrap

/-!
# Echo State Property, Attracting Sets, and Hidden vs. Self-Excited Attractors

This module develops the global echo state property (global initial-state forgetting) for
autonomous continuous $\mathbb{R}$-flows and two-parameter evolution families, the compact
global-ESP stationary-point theorem and homeomorphic conjugacy invariance, attracting sets and the
classification into hidden and self-excited attractors, and concrete `[Nontrivial]` witnesses:

1. **Global echo state property (`Flow.HasGlobalESP`, `Dynamics.HasGlobalESPOn`,
   `Dynamics.HasTimeDependentGlobalESP`)**: uniform asymptotic forgetting of initial states
   $\lim_{t \to +\infty} d(\varphi_t(x), \varphi_t(y)) = 0$, shift equivalence for autonomous
   cocycles $\Phi_{s, t}(x) = \varphi_{t - s}(x)$, the compact global-ESP stationary-point theorem
   (existence and uniqueness of a globally attracting stationary point on nonempty compact metric
   spaces, yielding obstruction criteria when `stationarySet = ∅`), and invariance under
   homeomorphic flow conjugacies on compact pseudometric spaces.
2. **Attracting sets, hidden attractors, and self-excited attractors (`Flow.IsAttractingSet`,
   `Flow.IsHiddenAttractor`, `Flow.IsSelfExcitedAttractor`)**: closed nonempty invariant sets
   contained in the interior of their basin of attraction `Dynamics.Semigroup.basinOfAttraction`,
   Leonov–Kuznetsov neighborhood characterizations relative to stationary points, the mutual
   exclusivity and exhaustiveness dichotomy, and equilibrium-free hidden-attractor sufficiency.
3. **Domain-authentic `[Nontrivial]` witnesses**:
   - Exponential contraction flow `Flow.expContraction` on real normed spaces, satisfying
     `Flow.HasGlobalESP` and realizing `{0}` as a self-excited attractor;
   - Forward exponential contraction `Dynamics.closedBallExpContraction` on the compact interval
     `Metric.closedBall (0 : ℝ) 1` satisfying `Dynamics.HasTimeDependentGlobalESP`, contrasted with
     the obstruction `Flow.not_hasGlobalESP_closedBall` for full $\mathbb{R}$-flows on
     `Metric.closedBall (0 : ℝ) 1`;
   - Product cylinder contraction flow `Flow.cylinderContractFlow` on `UnitAddCircle × ℝ` with
     `stationarySet = ∅` and proper compact invariant slice `Set.univ ×ˢ {(0 : ℝ)}` forming a
     hidden attractor, together with the compact equilibrium-free restriction
     `Flow.cylinderRotClosedBallFlow` on `UnitAddCircle ×ˢ Metric.closedBall (0 : ℝ) 1` failing
     `Flow.HasGlobalESP`.

## Main declarations

* `Flow.HasGlobalESP`, `Flow.hasGlobalESP_def`, `Flow.hasGlobalESP_iff`: global initial-state
  forgetting for continuous $\mathbb{R}$-flows on pseudometric spaces.
* `Dynamics.HasGlobalESPOn`, `Dynamics.hasGlobalESPOn_def`, `Dynamics.hasGlobalESPOn_iff`,
  `Dynamics.HasTimeDependentGlobalESP`, `Dynamics.hasTimeDependentGlobalESP_def`,
  `Dynamics.hasTimeDependentGlobalESP_iff`, `Dynamics.hasGlobalESPOn_flow_sub_iff`,
  `Dynamics.hasTimeDependentGlobalESP_flow_sub_iff`: two-parameter / non-autonomous global ESP and
  autonomous cocycle bridges.
* `Flow.tendsto_of_hasGlobalESP_of_isStationaryPt`, `Flow.exists_isStationaryPt_of_hasGlobalESP`,
  `Flow.existsUnique_isStationaryPt_of_hasGlobalESP`,
  `Flow.not_hasGlobalESP_of_stationarySet_eq_empty`,
  `Dynamics.not_hasGlobalESPOn_of_flow_stationarySet_eq_empty`: compact global-ESP stationary-point
  theorem and equilibrium-free obstructions.
* `Flow.HasGlobalESP.of_isSemiconjugacy_homeomorph`,
  `Flow.isSemiconjugacy_homeomorph_hasGlobalESP_iff`, `Flow.hasGlobalESP_conjFlow_iff`:
  conjugacy invariance of global ESP on compact pseudometric spaces.
* `Flow.IsAttractingSet`, `Flow.isAttractingSet_def`, `Flow.isAttractingSet_iff`,
  `Flow.IsHiddenAttractor`, `Flow.isHiddenAttractor_def`, `Flow.isHiddenAttractor_iff`,
  `Flow.IsSelfExcitedAttractor`, `Flow.isSelfExcitedAttractor_def`,
  `Flow.isSelfExcitedAttractor_iff`: attracting sets, hidden attractors, and self-excited
  attractors.
* `Flow.isHiddenAttractor_iff_forall_exists_nhds_disjoint`,
  `Flow.isSelfExcitedAttractor_iff_exists_forall_nhds_inter`,
  `Flow.not_isHiddenAttractor_iff_isSelfExcitedAttractor`,
  `Flow.isHiddenAttractor_or_isSelfExcitedAttractor`,
  `Flow.IsHiddenAttractor.not_isSelfExcitedAttractor`,
  `Flow.isHiddenAttractor_of_stationarySet_eq_empty`,
  `Flow.isHiddenAttractor_of_forall_not_isStationaryPt`: neighborhood characterizations, dichotomy,
  and equilibrium-free criteria.
* `Flow.expContraction`, `Dynamics.closedBallExpContraction`, `Flow.not_hasGlobalESP_closedBall`,
  `Flow.cylinderContractFlow`, `Flow.cylinderRotClosedBallFlow`: domain-authentic `[Nontrivial]`
  positive and negative witnesses.
-/

@[expose] public section

open Filter Function Set Topology

/-! ### Global echo state property for continuous flows and two-parameter families -/

namespace Flow

section GlobalESP

variable {X : Type*} [PseudoMetricSpace X]

/-- A continuous $\mathbb{R}$-flow $\varphi$ on a pseudometric space $X$ has the global echo state
property (global initial-state forgetting) if $\lim_{t \to +\infty} d(\varphi_t(x), \varphi_t(y))
= 0$ for every pair of initial states $x, y \in X$. -/
def HasGlobalESP (φ : Flow ℝ X) : Prop :=
  ∀ x y : X, Tendsto (fun t : ℝ ↦ dist (φ t x) (φ t y)) atTop (𝓝 0)

/-- Definitional equality for `Flow.HasGlobalESP`. -/
lemma hasGlobalESP_def (φ : Flow ℝ X) :
    φ.HasGlobalESP =
      (∀ x y : X, Tendsto (fun t : ℝ ↦ dist (φ t x) (φ t y)) atTop (𝓝 0)) := rfl

/-- Characterization of `Flow.HasGlobalESP`. -/
@[simp, grind =]
lemma hasGlobalESP_iff {φ : Flow ℝ X} :
    φ.HasGlobalESP ↔
      ∀ x y : X, Tendsto (fun t : ℝ ↦ dist (φ t x) (φ t y)) atTop (𝓝 0) := Iff.rfl

/-- If $\varphi$ has the global echo state property and $x_0 \in X$ is stationary for $\varphi$,
then every trajectory $t \mapsto \varphi_t(x)$ converges to $x_0$ as $t \to +\infty$. -/
theorem tendsto_of_hasGlobalESP_of_isStationaryPt {φ : Flow ℝ X} (h : φ.HasGlobalESP)
    {x₀ : X} (hx₀ : φ.IsStationaryPt x₀) (x : X) :
    Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓝 x₀) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact (h x x₀).congr fun t ↦ by rw [hx₀ t]

end GlobalESP

section CompactGlobalESP

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- **Compact Global-ESP Stationary-Point Theorem**: on a nonempty compact metric space $X$, every
continuous $\mathbb{R}$-flow $\varphi$ with the global echo state property admits a stationary
point. -/
theorem exists_isStationaryPt_of_hasGlobalESP (φ : Flow ℝ X) (h : φ.HasGlobalESP) :
    ∃ x : X, φ.IsStationaryPt x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨L, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n : ℕ ↦ φ (n : ℝ) x₀) (fun _ ↦ mem_univ _)
  refine ⟨L, fun t ↦ ?_⟩
  have hψ_top : Tendsto (fun n : ℕ ↦ (ψ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have h1 : Tendsto (fun n : ℕ ↦ φ t (φ (ψ n : ℝ) x₀)) atTop (𝓝 (φ t L)) :=
    (φ.continuous_toFun t).continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun n : ℕ ↦ dist (φ t (φ (ψ n : ℝ) x₀)) (φ (ψ n : ℝ) x₀)) atTop (𝓝 0) := by
    have hdist : Tendsto (fun n : ℕ ↦ dist (φ (ψ n : ℝ) (φ t x₀)) (φ (ψ n : ℝ) x₀))
        atTop (𝓝 0) := (h (φ t x₀) x₀).comp hψ_top
    simpa only [φ.apply_comm] using hdist
  have h3 : Tendsto (fun n : ℕ ↦ dist (φ t (φ (ψ n : ℝ) x₀)) (φ (ψ n : ℝ) x₀))
      atTop (𝓝 (dist (φ t L) L)) := h1.dist hlim
  exact dist_eq_zero.mp (tendsto_nhds_unique h3 h2)

/-- On a nonempty compact metric space $X$, every continuous $\mathbb{R}$-flow $\varphi$ with the
global echo state property admits a unique stationary point. -/
theorem existsUnique_isStationaryPt_of_hasGlobalESP (φ : Flow ℝ X) (h : φ.HasGlobalESP) :
    ∃! x : X, φ.IsStationaryPt x := by
  obtain ⟨x, hx⟩ := φ.exists_isStationaryPt_of_hasGlobalESP h
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hconst : Tendsto (fun _ : ℝ ↦ y) atTop (𝓝 x) :=
    (φ.tendsto_of_hasGlobalESP_of_isStationaryPt h hx y).congr fun t ↦ by rw [hy t]
  exact tendsto_const_nhds_iff.mp hconst

/-- If a continuous $\mathbb{R}$-flow $\varphi$ on a nonempty compact metric space $X$ has empty
stationary set (`φ.stationarySet = ∅`), then $\varphi$ does not satisfy the global echo state
property. -/
theorem not_hasGlobalESP_of_stationarySet_eq_empty (φ : Flow ℝ X) (hfix : φ.stationarySet = ∅) :
    ¬ φ.HasGlobalESP := by
  intro h
  obtain ⟨x, hx⟩ := φ.exists_isStationaryPt_of_hasGlobalESP h
  have hmem : x ∈ φ.stationarySet := hx
  rw [hfix] at hmem
  exact hmem

end CompactGlobalESP

section ConjugacyGlobalESP

variable {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y]

/-- A homeomorphic flow semiconjugacy $e \colon X \simeq_{\mathrm{t}} Y$ from $\varphi$ to $\psi$
preserves the global echo state property when $X$ is a compact pseudometric space. -/
theorem HasGlobalESP.of_isSemiconjugacy_homeomorph {e : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hconj : IsSemiconjugacy e φ ψ) (hφ : φ.HasGlobalESP) :
    ψ.HasGlobalESP := by
  have he_uc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  rw [Metric.uniformContinuous_iff] at he_uc
  intro y₁ y₂
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := he_uc ε hε
  have hdist := Metric.tendsto_nhds.mp (hφ (e.symm y₁) (e.symm y₂)) δ hδ_pos
  filter_upwards [hdist] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at ht ⊢
  have h1 : ψ t y₁ = e (φ t (e.symm y₁)) := by
    calc
      ψ t y₁ = ψ t (e (e.symm y₁)) := by rw [e.apply_symm_apply]
      _ = e (φ t (e.symm y₁)) := (hconj.semiconj t (e.symm y₁)).symm
  have h2 : ψ t y₂ = e (φ t (e.symm y₂)) := by
    calc
      ψ t y₂ = ψ t (e (e.symm y₂)) := by rw [e.apply_symm_apply]
      _ = e (φ t (e.symm y₂)) := (hconj.semiconj t (e.symm y₂)).symm
  rw [h1, h2]
  simpa only [Real.dist_eq, sub_zero] using hδ ht

/-- Homeomorphic flow conjugacy invariance of the global echo state property on compact pseudometric
spaces: if $e \colon X \simeq_{\mathrm{t}} Y$ semiconjugates $\varphi$ to $\psi$, then $\psi$ has
`HasGlobalESP` if and only if $\varphi$ has `HasGlobalESP`. -/
theorem isSemiconjugacy_homeomorph_hasGlobalESP_iff {e : X ≃ₜ Y} {φ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hconj : IsSemiconjugacy e φ ψ) :
    ψ.HasGlobalESP ↔ φ.HasGlobalESP := by
  refine ⟨fun hψ ↦ ?_, fun hφ ↦ hφ.of_isSemiconjugacy_homeomorph hconj⟩
  have hY_cpt : CompactSpace Y :=
    ⟨by rw [← Set.image_univ_of_surjective e.surjective]; exact isCompact_univ.image e.continuous⟩
  have hconj_symm : IsSemiconjugacy e.symm ψ φ :=
    ⟨e.symm.continuous, e.symm.surjective, fun t y ↦ e.map_flow_symm hconj t y⟩
  exact hψ.of_isSemiconjugacy_homeomorph hconj_symm

/-- Transporting a continuous $\mathbb{R}$-flow on a compact pseudometric space along a
homeomorphism $e \colon X \simeq_{\mathrm{t}} Y$ to a pseudometric space $Y$ preserves
`Flow.HasGlobalESP`. -/
theorem hasGlobalESP_conjFlow_iff (e : X ≃ₜ Y) (φ : Flow ℝ X) :
    (e.conjFlow φ).HasGlobalESP ↔ φ.HasGlobalESP :=
  isSemiconjugacy_homeomorph_hasGlobalESP_iff (e.isSemiconjugacy_conjFlow φ)

end ConjugacyGlobalESP

end Flow

namespace Dynamics

section TimeDependentESP

variable {X : Type*} [PseudoMetricSpace X]

/-- A two-parameter evolution family $\Phi \colon \mathbb{R} \to \mathbb{R} \to X \to X$ has the
global echo state property from initial time $s \in \mathbb{R}$ if
$\lim_{t \to +\infty} d(\Phi_{s, t}(x), \Phi_{s, t}(y)) = 0$ for all $x, y \in X$. -/
def HasGlobalESPOn (Φ : ℝ → ℝ → X → X) (s : ℝ) : Prop :=
  ∀ x y : X, Tendsto (fun t : ℝ ↦ dist (Φ s t x) (Φ s t y)) atTop (𝓝 0)

/-- Definitional equality for `Dynamics.HasGlobalESPOn`. -/
lemma hasGlobalESPOn_def (Φ : ℝ → ℝ → X → X) (s : ℝ) :
    HasGlobalESPOn Φ s =
      (∀ x y : X, Tendsto (fun t : ℝ ↦ dist (Φ s t x) (Φ s t y)) atTop (𝓝 0)) := rfl

/-- Characterization of `Dynamics.HasGlobalESPOn`. -/
@[simp, grind =]
lemma hasGlobalESPOn_iff {Φ : ℝ → ℝ → X → X} {s : ℝ} :
    HasGlobalESPOn Φ s ↔
      ∀ x y : X, Tendsto (fun t : ℝ ↦ dist (Φ s t x) (Φ s t y)) atTop (𝓝 0) := Iff.rfl

/-- A two-parameter evolution family $\Phi \colon \mathbb{R} \to \mathbb{R} \to X \to X$ has the
time-dependent global echo state property if it satisfies `Dynamics.HasGlobalESPOn Φ s` for every
initial time $s \in \mathbb{R}$. -/
def HasTimeDependentGlobalESP (Φ : ℝ → ℝ → X → X) : Prop :=
  ∀ s : ℝ, HasGlobalESPOn Φ s

/-- Definitional equality for `Dynamics.HasTimeDependentGlobalESP`. -/
lemma hasTimeDependentGlobalESP_def (Φ : ℝ → ℝ → X → X) :
    HasTimeDependentGlobalESP Φ = ∀ s : ℝ, HasGlobalESPOn Φ s := rfl

/-- Characterization of `Dynamics.HasTimeDependentGlobalESP`. -/
@[simp, grind =]
lemma hasTimeDependentGlobalESP_iff {Φ : ℝ → ℝ → X → X} :
    HasTimeDependentGlobalESP Φ ↔ ∀ s : ℝ, HasGlobalESPOn Φ s := Iff.rfl

/-- The autonomous cocycle $(s, t, x) \mapsto \varphi_{t - s}(x)$ induced by a continuous
$\mathbb{R}$-flow $\varphi$ satisfies `Dynamics.HasGlobalESPOn` at initial time $s$ if and only
if $\varphi$ satisfies `Flow.HasGlobalESP`. -/
theorem hasGlobalESPOn_flow_sub_iff (φ : Flow ℝ X) (s : ℝ) :
    HasGlobalESPOn (fun s t x ↦ φ (t - s) x) s ↔ φ.HasGlobalESP := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have ht : Tendsto (fun u : ℝ ↦ dist (φ ((u + s) - s) x) (φ ((u + s) - s) y)) atTop (𝓝 0) :=
      (h x y).comp (tendsto_atTop_add_const_right atTop s tendsto_id)
    simpa only [add_sub_cancel_right] using ht
  · have ht : Tendsto (fun t : ℝ ↦ dist (φ (t + (-s)) x) (φ (t + (-s)) y)) atTop (𝓝 0) :=
      (h x y).comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
    simpa only [← sub_eq_add_neg] using ht

/-- The autonomous cocycle $(s, t, x) \mapsto \varphi_{t - s}(x)$ induced by a continuous
$\mathbb{R}$-flow $\varphi$ satisfies `Dynamics.HasTimeDependentGlobalESP` if and only if
$\varphi$ satisfies `Flow.HasGlobalESP`. -/
theorem hasTimeDependentGlobalESP_flow_sub_iff (φ : Flow ℝ X) :
    HasTimeDependentGlobalESP (fun s t x ↦ φ (t - s) x) ↔ φ.HasGlobalESP := by
  simp only [hasTimeDependentGlobalESP_iff, hasGlobalESPOn_flow_sub_iff, forall_const]

/-- If a continuous $\mathbb{R}$-flow $\varphi$ on a nonempty compact metric space $X$ has empty
stationary set, then its induced cocycle $(s, t, x) \mapsto \varphi_{t - s}(x)$ fails
`Dynamics.HasGlobalESPOn` at every initial time $s \in \mathbb{R}$. -/
theorem not_hasGlobalESPOn_of_flow_stationarySet_eq_empty {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [Nonempty Y] (φ : Flow ℝ Y) (hfix : φ.stationarySet = ∅) (s : ℝ) :
    ¬ HasGlobalESPOn (fun s t x ↦ φ (t - s) x) s := by
  rw [hasGlobalESPOn_flow_sub_iff]
  exact φ.not_hasGlobalESP_of_stationarySet_eq_empty hfix

end TimeDependentESP

end Dynamics

/-! ### Attracting sets, hidden attractors, and self-excited attractors -/

namespace Flow

section Attractors

variable {X : Type*} [PseudoEMetricSpace X]

/-- A subset $A \subseteq X$ is an attracting set of a continuous $\mathbb{R}$-flow $\varphi$ on
an extended pseudometric space $X$ if $A$ is nonempty, closed, $\varphi$-invariant, and contained in
the interior of its basin of attraction $\mathcal{B}_\varphi(A)$. -/
def IsAttractingSet (φ : Flow ℝ X) (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧
    A ⊆ interior (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A)

/-- Definitional equality for `Flow.IsAttractingSet`. -/
lemma isAttractingSet_def (φ : Flow ℝ X) (A : Set X) :
    φ.IsAttractingSet A =
      (A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧
        A ⊆ interior (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A)) := rfl

/-- Characterization of `Flow.IsAttractingSet`. -/
@[simp, grind =]
lemma isAttractingSet_iff {φ : Flow ℝ X} {A : Set X} :
    φ.IsAttractingSet A ↔
      A.Nonempty ∧ IsClosed A ∧ IsInvariant φ A ∧
        A ⊆ interior (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A) := Iff.rfl

/-- Every attracting set is nonempty. -/
theorem IsAttractingSet.nonempty {φ : Flow ℝ X} {A : Set X} (hA : φ.IsAttractingSet A) :
    A.Nonempty := hA.1

/-- Every attracting set is closed. -/
theorem IsAttractingSet.isClosed {φ : Flow ℝ X} {A : Set X} (hA : φ.IsAttractingSet A) :
    IsClosed A := hA.2.1

/-- Every attracting set is $\varphi$-invariant. -/
theorem IsAttractingSet.isInvariant {φ : Flow ℝ X} {A : Set X} (hA : φ.IsAttractingSet A) :
    IsInvariant φ A := hA.2.2.1

/-- Every attracting set is contained in the interior of its basin of attraction. -/
theorem IsAttractingSet.subset_interior_basinOfAttraction {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsAttractingSet A) :
    A ⊆ interior (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A) := hA.2.2.2

/-- Every attracting set is contained in its basin of attraction. -/
theorem IsAttractingSet.subset_basinOfAttraction {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsAttractingSet A) :
    A ⊆ Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A :=
  hA.subset_interior_basinOfAttraction.trans interior_subset

/-- An attracting set $A \subseteq X$ of $\varphi$ is a **hidden attractor** if no stationary point
of $\varphi$ lies in the closure of its basin of attraction. -/
def IsHiddenAttractor (φ : Flow ℝ X) (A : Set X) : Prop :=
  φ.IsAttractingSet A ∧
    ∀ e : X, φ.IsStationaryPt e →
      e ∉ closure (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A)

/-- Definitional equality for `Flow.IsHiddenAttractor`. -/
lemma isHiddenAttractor_def (φ : Flow ℝ X) (A : Set X) :
    φ.IsHiddenAttractor A =
      (φ.IsAttractingSet A ∧
        ∀ e : X, φ.IsStationaryPt e →
          e ∉ closure (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A)) := rfl

/-- Characterization of `Flow.IsHiddenAttractor`. -/
@[simp, grind =]
lemma isHiddenAttractor_iff {φ : Flow ℝ X} {A : Set X} :
    φ.IsHiddenAttractor A ↔
      φ.IsAttractingSet A ∧
        ∀ e : X, φ.IsStationaryPt e →
          e ∉ closure (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A) := Iff.rfl

/-- Every hidden attractor is an attracting set. -/
theorem IsHiddenAttractor.isAttractingSet {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsHiddenAttractor A) : φ.IsAttractingSet A := hA.1

/-- No stationary point of $\varphi$ belongs to the closure of the basin of attraction of a hidden
attractor. -/
theorem IsHiddenAttractor.not_mem_closure_basinOfAttraction {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsHiddenAttractor A) {e : X} (he : φ.IsStationaryPt e) :
    e ∉ closure (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A) := hA.2 e he

/-- An attracting set $A \subseteq X$ of $\varphi$ is a **self-excited attractor** if some
stationary point of $\varphi$ belongs to the closure of its basin of attraction. -/
def IsSelfExcitedAttractor (φ : Flow ℝ X) (A : Set X) : Prop :=
  φ.IsAttractingSet A ∧
    ∃ e : X, φ.IsStationaryPt e ∧
      e ∈ closure (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A)

/-- Definitional equality for `Flow.IsSelfExcitedAttractor`. -/
lemma isSelfExcitedAttractor_def (φ : Flow ℝ X) (A : Set X) :
    φ.IsSelfExcitedAttractor A =
      (φ.IsAttractingSet A ∧
        ∃ e : X, φ.IsStationaryPt e ∧
          e ∈ closure (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A)) := rfl

/-- Characterization of `Flow.IsSelfExcitedAttractor`. -/
@[simp, grind =]
lemma isSelfExcitedAttractor_iff {φ : Flow ℝ X} {A : Set X} :
    φ.IsSelfExcitedAttractor A ↔
      φ.IsAttractingSet A ∧
        ∃ e : X, φ.IsStationaryPt e ∧
          e ∈ closure (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A) := Iff.rfl

/-- Every self-excited attractor is an attracting set. -/
theorem IsSelfExcitedAttractor.isAttractingSet {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsSelfExcitedAttractor A) : φ.IsAttractingSet A := hA.1

/-- Every self-excited attractor admits a stationary point in the closure of its basin of
attraction. -/
theorem IsSelfExcitedAttractor.exists_isStationaryPt_mem_closure_basinOfAttraction
    {φ : Flow ℝ X} {A : Set X} (hA : φ.IsSelfExcitedAttractor A) :
    ∃ e : X, φ.IsStationaryPt e ∧
      e ∈ closure (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A) := hA.2

/-- Neighborhood characterization of hidden attractors: $A$ is a hidden attractor of $\varphi$ if
and only if $A$ is an attracting set and every stationary point $e \in \mathrm{Fix}(\varphi)$ admits
a neighborhood $U \in \mathcal{N}(e)$ disjoint from $\mathcal{B}_\varphi(A)$. -/
theorem isHiddenAttractor_iff_forall_exists_nhds_disjoint {φ : Flow ℝ X} {A : Set X} :
    φ.IsHiddenAttractor A ↔
      φ.IsAttractingSet A ∧
        ∀ e : X, φ.IsStationaryPt e →
          ∃ U ∈ 𝓝 e, Disjoint U (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A) := by
  simp only [isHiddenAttractor_iff, mem_closure_iff_nhds, not_forall, Set.not_nonempty_iff_eq_empty,
    ← Set.disjoint_iff_inter_eq_empty, exists_prop]

/-- Neighborhood characterization of self-excited attractors: $A$ is a self-excited attractor of
$\varphi$ if and only if $A$ is an attracting set and some stationary point
$e \in \mathrm{Fix}(\varphi)$ has every neighborhood $U \in \mathcal{N}(e)$ intersecting
$\mathcal{B}_\varphi(A)$. -/
theorem isSelfExcitedAttractor_iff_exists_forall_nhds_inter {φ : Flow ℝ X} {A : Set X} :
    φ.IsSelfExcitedAttractor A ↔
      φ.IsAttractingSet A ∧
        ∃ e : X, φ.IsStationaryPt e ∧
          ∀ U ∈ 𝓝 e, (U ∩ Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) A).Nonempty := by
  simp only [isSelfExcitedAttractor_iff, mem_closure_iff_nhds]

/-- For an attracting set $A$ of $\varphi$, not being a hidden attractor is equivalent to being a
self-excited attractor. -/
theorem not_isHiddenAttractor_iff_isSelfExcitedAttractor {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsAttractingSet A) :
    ¬ φ.IsHiddenAttractor A ↔ φ.IsSelfExcitedAttractor A := by
  simp only [isHiddenAttractor_iff, isSelfExcitedAttractor_iff, hA, true_and, not_forall, not_not,
    exists_prop]

/-- Dichotomy for attracting sets: every attracting set $A$ of $\varphi$ is either a hidden
attractor or a self-excited attractor. -/
theorem isHiddenAttractor_or_isSelfExcitedAttractor {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsAttractingSet A) :
    φ.IsHiddenAttractor A ∨ φ.IsSelfExcitedAttractor A := by
  rw [← not_isHiddenAttractor_iff_isSelfExcitedAttractor hA]
  exact em _

/-- Hidden attractors and self-excited attractors are mutually exclusive. -/
theorem IsHiddenAttractor.not_isSelfExcitedAttractor {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsHiddenAttractor A) : ¬ φ.IsSelfExcitedAttractor A := by
  rintro ⟨_, e, he, hmem⟩
  exact hA.not_mem_closure_basinOfAttraction he hmem

/-- Every attracting set of a continuous $\mathbb{R}$-flow with empty stationary set is a hidden
attractor. -/
theorem isHiddenAttractor_of_stationarySet_eq_empty {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsAttractingSet A) (hfix : φ.stationarySet = ∅) :
    φ.IsHiddenAttractor A := by
  refine ⟨hA, fun e he ↦ ?_⟩
  have hmem : e ∈ φ.stationarySet := he
  rw [hfix] at hmem
  exact False.elim hmem

/-- Every attracting set of a continuous $\mathbb{R}$-flow having no stationary points is a hidden
attractor. -/
theorem isHiddenAttractor_of_forall_not_isStationaryPt {φ : Flow ℝ X} {A : Set X}
    (hA : φ.IsAttractingSet A) (hno : ∀ e : X, ¬ φ.IsStationaryPt e) :
    φ.IsHiddenAttractor A :=
  ⟨hA, fun e he ↦ absurd he (hno e)⟩

end Attractors

end Flow

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

namespace Flow

section ExpContractionWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear exponential contraction semigroup `PaperLib.Dynamics.Semigroup.expContractionFlow γ`
($\varphi_t(x) = e^{-\gamma t} x$) bundled as a continuous $\mathbb{R}$-flow on a real normed
space $E$. -/
noncomputable def expContraction (γ : ℝ) : Flow ℝ E where
  toFun := PaperLib.Dynamics.Semigroup.expContractionFlow γ
  cont' :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul continuous_snd)
  map_add' t₁ t₂ x := PaperLib.Dynamics.Semigroup.expContractionFlow_add γ t₁ t₂ x
  map_zero' x := PaperLib.Dynamics.Semigroup.expContractionFlow_zero γ x

/-- Definitional equality for `Flow.expContraction`. -/
lemma expContraction_def (γ : ℝ) :
    expContraction (E := E) γ =
      { toFun := PaperLib.Dynamics.Semigroup.expContractionFlow γ
        cont' :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul continuous_snd)
        map_add' := fun t₁ t₂ x ↦ PaperLib.Dynamics.Semigroup.expContractionFlow_add γ t₁ t₂ x
        map_zero' := fun x ↦ PaperLib.Dynamics.Semigroup.expContractionFlow_zero γ x } := rfl

/-- Pointwise evaluation of `Flow.expContraction`. -/
@[simp, grind =]
lemma expContraction_apply (γ t : ℝ) (x : E) :
    expContraction γ t x = PaperLib.Dynamics.Semigroup.expContractionFlow γ t x := rfl

/-- Positive global-ESP witness: for any contraction rate $\gamma > 0$ on any real normed space
$E$, `Flow.expContraction γ` satisfies `Flow.HasGlobalESP`. -/
theorem hasGlobalESP_expContraction {γ : ℝ} (hγ : 0 < γ) :
    (expContraction (E := E) γ).HasGlobalESP := by
  intro x y
  simp only [expContraction_apply, PaperLib.Dynamics.Semigroup.dist_expContractionFlow]
  have hlim :=
    PaperLib.Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ (dist x y)
  simpa only [mul_comm (dist x y)] using hlim

/-- Positive self-excited attractor witness: for any $\gamma > 0$ on a real normed space $E$, the
origin singleton `{0}` is a self-excited attractor of `Flow.expContraction γ`. -/
theorem isSelfExcitedAttractor_singleton_zero_expContraction {γ : ℝ} (hγ : 0 < γ) :
    (expContraction (E := E) γ).IsSelfExcitedAttractor ({0} : Set E) := by
  have hinv : IsInvariant (expContraction (E := E) γ) ({0} : Set E) := by
    intro t x hx
    rw [mem_singleton_iff.mp hx, mem_singleton_iff, expContraction_apply,
      PaperLib.Dynamics.Semigroup.expContractionFlow_map_zero]
  have hbasin :
      Dynamics.Semigroup.basinOfAttraction (fun t x ↦ expContraction (E := E) γ t x)
        ({0} : Set E) = Set.univ :=
    Dynamics.Semigroup.basinOfAttraction_singleton_zero_expContractionFlow hγ
  have hstat : (expContraction (E := E) γ).IsStationaryPt (0 : E) := by
    intro t
    exact PaperLib.Dynamics.Semigroup.expContractionFlow_map_zero γ t
  refine ⟨⟨singleton_nonempty 0, isClosed_singleton, hinv, ?_⟩, 0, hstat, ?_⟩
  · rw [hbasin, interior_univ]
    exact subset_univ _
  · rw [hbasin, closure_univ]
    exact mem_univ _

/-- Concrete 1D self-excited attractor witness: `{0}` is a self-excited attractor of
`Flow.expContraction (E := ℝ) 1` on `ℝ`. -/
theorem isSelfExcitedAttractor_singleton_zero_expContraction_real :
    (expContraction (E := ℝ) 1).IsSelfExcitedAttractor ({0} : Set ℝ) :=
  isSelfExcitedAttractor_singleton_zero_expContraction zero_lt_one

/-- Negative hidden-attractor witness: `{0}` is not a hidden attractor of
`Flow.expContraction (E := ℝ) 1` on `ℝ`. -/
theorem not_isHiddenAttractor_singleton_zero_expContraction_real :
    ¬ (expContraction (E := ℝ) 1).IsHiddenAttractor ({0} : Set ℝ) :=
  fun h ↦ h.not_isSelfExcitedAttractor isSelfExcitedAttractor_singleton_zero_expContraction_real

/-- Closed-ball full-flow obstruction: no continuous $\mathbb{R}$-flow on the compact unit
interval `Metric.closedBall (0 : ℝ) 1` satisfies `Flow.HasGlobalESP`, because every such flow
fixes the boundary points `-1` and `1`. -/
theorem not_hasGlobalESP_closedBall (φ : Flow ℝ (Metric.closedBall (0 : ℝ) 1)) :
    ¬ φ.HasGlobalESP := by
  intro h
  let u₁ : Metric.closedBall (0 : ℝ) 1 := ⟨1, by simp [Metric.mem_closedBall]⟩
  let u₂ : Metric.closedBall (0 : ℝ) 1 := ⟨-1, by simp [Metric.mem_closedBall]⟩
  have hfix : ∀ u : Metric.closedBall (0 : ℝ) 1, (u : ℝ) ∈ Metric.sphere (0 : ℝ) 1 →
      ∀ t : ℝ, (φ t u : ℝ) = (u : ℝ) := by
    intro u hu t
    have hmem : ∀ s : ℝ, (φ s u : ℝ) ∈ Metric.sphere (0 : ℝ) 1 := by
      intro s
      rw [Metric.mem_sphere, Real.dist_eq, sub_zero]
      by_contra hne_abs
      have hle : |(φ s u : ℝ)| ≤ 1 := by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using (φ s u).property
      have hlt : |(φ s u : ℝ)| < 1 := lt_of_le_of_ne hle hne_abs
      obtain ⟨h_gt_neg1, h_lt_one⟩ := abs_lt.mp hlt
      let S : Set (Metric.closedBall (0 : ℝ) 1) := {w | w ≠ u}
      have hS_img : Subtype.val '' S = Set.Icc (-1 : ℝ) 1 \ {(u : ℝ)} := by
        ext x
        simp only [S, mem_image, Set.mem_ofPred_eq, Subtype.exists, Metric.mem_closedBall,
          Real.dist_eq, sub_zero, abs_le, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw, hwu, rfl⟩
          exact ⟨hw, fun hwu' ↦ hwu (Subtype.ext hwu')⟩
        · rintro ⟨hx, hxu⟩
          exact ⟨x, hx, fun h ↦ hxu (congrArg Subtype.val h), rfl⟩
      have hS_pre : IsPreconnected S := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hS_img]
        have hu_eq : (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by
          simpa [Metric.mem_sphere, Real.dist_eq, abs_eq zero_le_one] using hu
        rcases hu_eq with hu1 | hu1
        · rw [hu1, show Set.Icc (-1 : ℝ) 1 \ {1} = Set.Ico (-1) 1 by
            ext x
            simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ico]
            exact ⟨fun ⟨⟨h1, h2⟩, hne'⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne'⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩⟩]
          exact isPreconnected_Ico
        · rw [hu1, show Set.Icc (-1 : ℝ) 1 \ {-1} = Set.Ioc (-1) 1 by
            ext x
            simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
            exact ⟨fun ⟨⟨h1, h2⟩, hne'⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne'), h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩]
          exact isPreconnected_Ioc
      have hT_pre : IsPreconnected {w : Metric.closedBall (0 : ℝ) 1 | w ≠ φ s u} := by
        have himg : (φ.toHomeomorph s) '' S = {w | w ≠ φ s u} := by
          ext w
          simp only [S, mem_image, Set.mem_ofPred_eq]
          exact ⟨fun ⟨x, hx, hxw⟩ ↦ fun hw ↦ hx ((φ.toHomeomorph s).injective (hxw.trans hw)),
            fun hw ↦ ⟨(φ.toHomeomorph s).symm w, fun h ↦ hw (by simp [← h]),
              (φ.toHomeomorph s).apply_symm_apply w⟩⟩
        rw [← himg]
        exact hS_pre.image _ (φ.continuous_toFun s).continuousOn
      let U₁ : Set (Metric.closedBall (0 : ℝ) 1) := {w | (w : ℝ) < (φ s u : ℝ)}
      let U₂ : Set (Metric.closedBall (0 : ℝ) 1) := {w | (φ s u : ℝ) < (w : ℝ)}
      have hU₁ : IsOpen U₁ := isOpen_lt continuous_subtypeVal continuous_const
      have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_subtypeVal
      have hsub : {w : Metric.closedBall (0 : ℝ) 1 | w ≠ φ s u} ⊆ U₁ ∪ U₂ := by
        intro w hw
        rcases lt_trichotomy (w : ℝ) (φ s u : ℝ) with h1 | h1 | h1
        · exact Or.inl h1
        · exact absurd (Subtype.ext h1) hw
        · exact Or.inr h1
      have hm₁ : (⟨-1, by simp [Metric.mem_closedBall]⟩ : Metric.closedBall (0 : ℝ) 1) ∈
          {w | w ≠ φ s u} ∩ U₁ :=
        ⟨fun h ↦ by have := congrArg Subtype.val h; linarith, h_gt_neg1⟩
      have hm₂ : (⟨1, by simp [Metric.mem_closedBall]⟩ : Metric.closedBall (0 : ℝ) 1) ∈
          {w | w ≠ φ s u} ∩ U₂ :=
        ⟨fun h ↦ by have := congrArg Subtype.val h; linarith, h_lt_one⟩
      obtain ⟨w, -, hw1, hw2⟩ := hT_pre U₁ U₂ hU₁ hU₂ hsub ⟨_, hm₁⟩ ⟨_, hm₂⟩
      have hw1' : (w : ℝ) < (φ s u : ℝ) := hw1
      have hw2' : (φ s u : ℝ) < (w : ℝ) := hw2
      exact lt_asymm hw1' hw2'
    by_contra hne
    have hsp : |(φ t u : ℝ)| = 1 := by simpa [Metric.mem_sphere, Real.dist_eq] using hmem t
    have hsp0 : |(u : ℝ)| = 1 := by simpa [Metric.mem_sphere, Real.dist_eq] using hu
    have h_opp : (φ t u : ℝ) = -(u : ℝ) := by
      rcases abs_eq zero_le_one |>.mp hsp with h1 | h1 <;>
        rcases abs_eq zero_le_one |>.mp hsp0 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · linarith
      · linarith
      · exact absurd (h1.trans h2.symm) hne
    have hcont : Continuous (fun s : ℝ ↦ (φ s u : ℝ)) :=
      continuous_subtypeVal.comp (φ.continuous continuous_id continuous_const)
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (φ 0 u : ℝ) (φ t u : ℝ) := by
      rw [φ.map_zero_apply, h_opp]
      rcases abs_eq zero_le_one |>.mp hsp0 with h2 | h2
      · rw [h2]; simp [Set.uIcc]
      · rw [h2]; simp [Set.uIcc]
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hcont.continuousOn h0_mem
    have hss : |(φ s u : ℝ)| = 1 := by simpa [Metric.mem_sphere, Real.dist_eq] using hmem s
    change (φ s u : ℝ) = 0 at hs
    rw [hs, abs_zero] at hss
    norm_num at hss
  have h1 : ∀ t : ℝ, (φ t u₁ : ℝ) = 1 := hfix u₁ (by simp [u₁])
  have h2 : ∀ t : ℝ, (φ t u₂ : ℝ) = -1 := hfix u₂ (by simp [u₂])
  have hdist_eq : (fun t : ℝ ↦ dist (φ t u₁) (φ t u₂)) = fun _ ↦ (2 : ℝ) := by
    ext t
    rw [Subtype.dist_eq, h1 t, h2 t, Real.dist_eq]
    norm_num
  have hlim := h u₁ u₂
  rw [hdist_eq] at hlim
  have : (2 : ℝ) = 0 := tendsto_const_nhds_iff.mp hlim
  norm_num at this

end ExpContractionWitness

end Flow

namespace Dynamics

section ClosedBallESPWitness

/-- Forward-time exponential contraction preserves `Metric.closedBall (0 : ℝ) 1`. -/
theorem mem_closedBall_exp_neg_max_mul (s t : ℝ) {x : ℝ}
    (hx : x ∈ Metric.closedBall (0 : ℝ) 1) :
    Real.exp (-max (t - s) 0) * x ∈ Metric.closedBall (0 : ℝ) 1 := by
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx ⊢
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-max (t - s) 0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [le_max_right (t - s) 0])
  calc
    Real.exp (-max (t - s) 0) * |x| ≤ 1 * 1 := mul_le_mul hexp hx (abs_nonneg x) zero_le_one
    _ = 1 := one_mul 1

/-- The forward exponential contraction evolution family on the compact unit interval
`Metric.closedBall (0 : ℝ) 1`, sending $(s, t, x) \mapsto e^{-\max(t - s, 0)} x$ (so for
$s = 0$ and $t \ge 0$ it acts by $x \mapsto e^{-t} x$). -/
noncomputable def closedBallExpContraction (s t : ℝ) (x : Metric.closedBall (0 : ℝ) 1) :
    Metric.closedBall (0 : ℝ) 1 :=
  ⟨Real.exp (-max (t - s) 0) * x.val, mem_closedBall_exp_neg_max_mul s t x.property⟩

/-- Definitional equality for `Dynamics.closedBallExpContraction`. -/
lemma closedBallExpContraction_def (s t : ℝ) (x : Metric.closedBall (0 : ℝ) 1) :
    closedBallExpContraction s t x =
      ⟨Real.exp (-max (t - s) 0) * x.val, mem_closedBall_exp_neg_max_mul s t x.property⟩ := rfl

/-- Coercion to `ℝ` of `Dynamics.closedBallExpContraction`. -/
@[simp, grind =]
lemma coe_closedBallExpContraction (s t : ℝ) (x : Metric.closedBall (0 : ℝ) 1) :
    (closedBallExpContraction s t x : ℝ) = Real.exp (-max (t - s) 0) * x.val := rfl

/-- Forward-time formula for `Dynamics.closedBallExpContraction` when $s \le t$. -/
lemma coe_closedBallExpContraction_of_le {s t : ℝ} (hst : s ≤ t)
    (x : Metric.closedBall (0 : ℝ) 1) :
    (closedBallExpContraction s t x : ℝ) = Real.exp (-(t - s)) * x.val := by
  simp [max_eq_left (sub_nonneg.mpr hst)]

/-- Zero-initial-time forward formula `(closedBallExpContraction 0 t x : ℝ) = Real.exp (-t) * x.1`
for $0 \le t$. -/
lemma coe_closedBallExpContraction_zero {t : ℝ} (ht : 0 ≤ t)
    (x : Metric.closedBall (0 : ℝ) 1) :
    (closedBallExpContraction 0 t x : ℝ) = Real.exp (-t) * x.val := by
  simpa only [sub_zero] using coe_closedBallExpContraction_of_le ht x

/-- Positive global-ESP witness on the compact nontrivial metric space
`Metric.closedBall (0 : ℝ) 1`: `Dynamics.closedBallExpContraction` satisfies
`Dynamics.HasGlobalESPOn` at every initial time $s \in \mathbb{R}$. -/
theorem hasGlobalESPOn_closedBallExpContraction (s : ℝ) :
    HasGlobalESPOn closedBallExpContraction s := by
  intro x y
  have hev : ∀ᶠ t : ℝ in atTop,
      dist (closedBallExpContraction s t x) (closedBallExpContraction s t y) =
        (Real.exp s * dist x.val y.val) * Real.exp (-1 * t) := by
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [Subtype.dist_eq, coe_closedBallExpContraction_of_le ht,
      coe_closedBallExpContraction_of_le ht, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (Real.exp_pos _), Real.dist_eq, neg_sub, sub_eq_add_neg, Real.exp_add]
    ring_nf
  have hlim : Tendsto (fun t : ℝ ↦ (Real.exp s * dist x.val y.val) * Real.exp (-1 * t))
      atTop (𝓝 0) :=
    PaperLib.Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero zero_lt_one _
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Positive time-dependent global-ESP witness on the compact nontrivial metric space
`Metric.closedBall (0 : ℝ) 1`: `Dynamics.closedBallExpContraction` satisfies
`Dynamics.HasTimeDependentGlobalESP`. -/
theorem hasTimeDependentGlobalESP_closedBallExpContraction :
    HasTimeDependentGlobalESP closedBallExpContraction :=
  hasGlobalESPOn_closedBallExpContraction

end ClosedBallESPWitness

end Dynamics

namespace Flow

section CylinderHiddenAttractorWitness

/-- The contracting product $\mathbb{R}$-flow on the cylinder `UnitAddCircle × ℝ` given by
$(t, (\theta, r)) \mapsto (\theta + [t], e^{-t} r)$. -/
noncomputable def cylinderContractFlow : Flow ℝ (UnitAddCircle × ℝ) where
  toFun t p := (p.1 + (t : UnitAddCircle), Real.exp (-t) * p.2)
  cont' :=
    ((continuous_fst.comp continuous_snd).add
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst)).prodMk
      ((Real.continuous_exp.comp continuous_fst.neg).mul (continuous_snd.comp continuous_snd))
  map_add' t₁ t₂ p := by
    ext
    · simp only [AddCircle.coe_add]
      abel
    · simp only [neg_add_rev, Real.exp_add]
      ring
  map_zero' p := by ext <;> simp

/-- Definitional equality for `Flow.cylinderContractFlow`. -/
lemma cylinderContractFlow_def :
    cylinderContractFlow =
      { toFun := fun t p ↦ (p.1 + (t : UnitAddCircle), Real.exp (-t) * p.2)
        cont' :=
          ((continuous_fst.comp continuous_snd).add
            ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst)).prodMk
            ((Real.continuous_exp.comp continuous_fst.neg).mul
              (continuous_snd.comp continuous_snd))
        map_add' := fun t₁ t₂ p ↦ by
          ext
          · simp only [AddCircle.coe_add]
            abel
          · simp only [neg_add_rev, Real.exp_add]
            ring
        map_zero' := fun p ↦ by ext <;> simp } := rfl

/-- Pointwise evaluation of `Flow.cylinderContractFlow`. -/
@[simp, grind =]
lemma cylinderContractFlow_apply (t : ℝ) (p : UnitAddCircle × ℝ) :
    cylinderContractFlow t p = (p.1 + (t : UnitAddCircle), Real.exp (-t) * p.2) := rfl

private lemma unitAddCircle_half_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  have h1 : (n : ℝ) = 1 / 2 := by simpa using hn
  have hpos : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have hlt : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

/-- The contracting cylinder flow `Flow.cylinderContractFlow` on `UnitAddCircle × ℝ` has empty
stationary set (`stationarySet = ∅`). -/
theorem stationarySet_cylinderContractFlow_eq_empty :
    cylinderContractFlow.stationarySet = ∅ := by
  ext ⟨θ, r⟩
  simp only [mem_stationarySet_iff, mem_empty_iff_false, iff_false]
  intro h
  have h12 : θ + ((1 / 2 : ℝ) : UnitAddCircle) = θ := congrArg Prod.fst (h (1 / 2))
  exact unitAddCircle_half_ne_zero (add_eq_left.mp h12)

/-- The horizontal circle slice `Set.univ ×ˢ ({0} : Set ℝ)` is a proper, compact, nonempty,
`cylinderContractFlow`-invariant subset of `UnitAddCircle × ℝ`. -/
theorem univ_prod_zero_ne_univ_and_compact_invariant :
    ((Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ) ≠ Set.univ) ∧
      IsCompact ((Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ)) ∧
      ((Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ)).Nonempty ∧
      IsInvariant cylinderContractFlow ((Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ)) := by
  refine ⟨fun h ↦ ?_, isCompact_univ.prod isCompact_singleton,
    ⟨((0 : UnitAddCircle), (0 : ℝ)), trivial, rfl⟩, fun t p hp ↦ ?_⟩
  · have hmem : ((0 : UnitAddCircle), (1 : ℝ)) ∈ (Set.univ : Set (UnitAddCircle × ℝ)) := trivial
    rw [← h] at hmem
    exact one_ne_zero hmem.2
  · rw [cylinderContractFlow_apply]
    exact ⟨trivial, by simp [mem_singleton_iff.mp hp.2]⟩

/-- The basin of attraction of `Set.univ ×ˢ ({0} : Set ℝ)` under `Flow.cylinderContractFlow` is
the entire cylinder `Set.univ`. -/
theorem basinOfAttraction_cylinderContractFlow_univ_prod_zero :
    Dynamics.Semigroup.basinOfAttraction (fun t p ↦ cylinderContractFlow t p)
      ((Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ)) = Set.univ := by
  let A : Set (UnitAddCircle × ℝ) := (Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ)
  have hA_ne : A.Nonempty := ⟨((0 : UnitAddCircle), (0 : ℝ)), trivial, rfl⟩
  ext ⟨θ, r⟩
  simp only [Set.mem_univ, iff_true]
  rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist hA_ne]
  have hle : ∀ t : ℝ, Metric.infDist (cylinderContractFlow t (θ, r)) A ≤
      |r| * Real.exp (-1 * t) := fun t ↦ by
    have hmem : (θ + (t : UnitAddCircle), (0 : ℝ)) ∈ A := ⟨trivial, rfl⟩
    have hdist : dist (cylinderContractFlow t (θ, r)) (θ + (t : UnitAddCircle), (0 : ℝ)) =
        |r| * Real.exp (-1 * t) := by
      rw [cylinderContractFlow_apply, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_mul,
        abs_of_pos (Real.exp_pos _), max_eq_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
      simpa using mul_comm (Real.exp (-t)) |r|
    exact hdist ▸ Metric.infDist_le_dist_of_mem hmem
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (PaperLib.Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero zero_lt_one |r|)
    (fun _ ↦ Metric.infDist_nonneg) hle

/-- The horizontal circle slice `Set.univ ×ˢ ({0} : Set ℝ)` is an attracting set of
`Flow.cylinderContractFlow`. -/
theorem isAttractingSet_cylinderContractFlow_univ_prod_zero :
    cylinderContractFlow.IsAttractingSet
      ((Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ)) := by
  obtain ⟨_, hK, hne, hinv⟩ := univ_prod_zero_ne_univ_and_compact_invariant
  refine ⟨hne, hK.isClosed, hinv, ?_⟩
  rw [basinOfAttraction_cylinderContractFlow_univ_prod_zero, interior_univ]
  exact subset_univ _

/-- Hidden-attractor witness: the proper compact invariant slice `Set.univ ×ˢ ({0} : Set ℝ)` is a
hidden attractor of `Flow.cylinderContractFlow`. -/
theorem isHiddenAttractor_cylinderContractFlow_univ_prod_zero :
    cylinderContractFlow.IsHiddenAttractor
      ((Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ)) :=
  isHiddenAttractor_of_stationarySet_eq_empty
    isAttractingSet_cylinderContractFlow_univ_prod_zero
    stationarySet_cylinderContractFlow_eq_empty

/-- `Flow.cylinderContractFlow` fails `Flow.HasGlobalESP`. -/
theorem not_hasGlobalESP_cylinderContractFlow :
    ¬ cylinderContractFlow.HasGlobalESP := by
  intro h
  let p₁ : UnitAddCircle × ℝ := ((0 : UnitAddCircle), (0 : ℝ))
  let p₂ : UnitAddCircle × ℝ := (((1 / 2 : ℝ) : UnitAddCircle), (0 : ℝ))
  have hdist_eq : (fun t : ℝ ↦ dist (cylinderContractFlow t p₁) (cylinderContractFlow t p₂)) =
      fun _ ↦ dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) := by
    ext t
    simp only [p₁, p₂, cylinderContractFlow_apply, mul_zero, Prod.dist_eq, dist_self, zero_add]
    have hcirc : dist (t : UnitAddCircle) (((1 / 2 : ℝ) : UnitAddCircle) + (t : UnitAddCircle)) =
        dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) := by
      rw [dist_eq_norm, dist_eq_norm, zero_sub, norm_neg]
      have hsub : (t : UnitAddCircle) - (((1 / 2 : ℝ) : UnitAddCircle) + (t : UnitAddCircle)) =
          -((1 / 2 : ℝ) : UnitAddCircle) := by abel
      rw [hsub, norm_neg]
    rw [hcirc, max_eq_left dist_nonneg]
  have hlim := h p₁ p₂
  rw [hdist_eq] at hlim
  have hzero : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 0 :=
    tendsto_const_nhds_iff.mp hlim
  exact unitAddCircle_half_ne_zero (dist_eq_zero.mp hzero).symm

/-- The compact cylinder `UnitAddCircle ×ˢ Metric.closedBall (0 : ℝ) 1` is invariant under
`Flow.cylinderRotFlow`. -/
theorem isInvariant_cylinderRotFlow_univ_prod_closedBall :
    IsInvariant cylinderRotFlow
      ((Set.univ : Set UnitAddCircle) ×ˢ Metric.closedBall (0 : ℝ) 1) :=
  fun _ _ hx ↦ ⟨trivial, hx.2⟩

/-- The compact cylinder rotation flow obtained by restricting `Flow.cylinderRotFlow` to the
compact invariant cylinder `UnitAddCircle ×ˢ Metric.closedBall (0 : ℝ) 1`. -/
noncomputable def cylinderRotClosedBallFlow :
    Flow ℝ ↥((Set.univ : Set UnitAddCircle) ×ˢ Metric.closedBall (0 : ℝ) 1) :=
  cylinderRotFlow.restrict isInvariant_cylinderRotFlow_univ_prod_closedBall

/-- Definitional equality for `Flow.cylinderRotClosedBallFlow`. -/
lemma cylinderRotClosedBallFlow_def :
    cylinderRotClosedBallFlow =
      cylinderRotFlow.restrict isInvariant_cylinderRotFlow_univ_prod_closedBall := rfl

/-- Coercion to `UnitAddCircle × ℝ` of `Flow.cylinderRotClosedBallFlow`. -/
@[simp, grind =]
lemma coe_cylinderRotClosedBallFlow_apply (t : ℝ)
    (p : ↥((Set.univ : Set UnitAddCircle) ×ˢ Metric.closedBall (0 : ℝ) 1)) :
    (cylinderRotClosedBallFlow t p : UnitAddCircle × ℝ) = cylinderRotFlow t p.val := rfl

/-- The compact restricted cylinder flow `Flow.cylinderRotClosedBallFlow` has empty stationary set
(`stationarySet = ∅`). -/
theorem stationarySet_cylinderRotClosedBallFlow_eq_empty :
    cylinderRotClosedBallFlow.stationarySet = ∅ := by
  ext p
  simp only [mem_stationarySet_iff, mem_empty_iff_false, iff_false]
  intro hp
  have hp' := (cylinderRotFlow.isStationaryPt_restrict_iff
    isInvariant_cylinderRotFlow_univ_prod_closedBall p).mp hp
  have h12 : ((1 / 2 : ℝ) : UnitAddCircle) + p.val.1 = p.val.1 := congrArg Prod.fst (hp' (1 / 2))
  exact unitAddCircle_half_ne_zero (add_eq_right.mp h12)

/-- Compact equilibrium-free failure of `Flow.HasGlobalESP`: `Flow.cylinderRotClosedBallFlow`
is a continuous $\mathbb{R}$-flow on a nonempty compact nontrivial metric space with empty
stationary set, hence fails `Flow.HasGlobalESP`. -/
theorem not_hasGlobalESP_cylinderRotClosedBallFlow :
    ¬ cylinderRotClosedBallFlow.HasGlobalESP := by
  have hcpt : CompactSpace ↥((Set.univ : Set UnitAddCircle) ×ˢ Metric.closedBall (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_univ.prod (isCompact_closedBall 0 1))
  have hne : Nonempty ↥((Set.univ : Set UnitAddCircle) ×ˢ Metric.closedBall (0 : ℝ) 1) :=
    ⟨⟨((0 : UnitAddCircle), (0 : ℝ)), trivial, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact not_hasGlobalESP_of_stationarySet_eq_empty
    cylinderRotClosedBallFlow stationarySet_cylinderRotClosedBallFlow_eq_empty

end CylinderHiddenAttractorWitness

end Flow
