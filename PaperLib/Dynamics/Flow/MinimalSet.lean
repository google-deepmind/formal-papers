module

public import PaperLib.Topology.Category.InverseLimit
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.Minimal
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Dynamics.Flow.Conjugacy

import Mathlib.Dynamics.FixedPoints.Topology
import TauCeti.Dynamics.Flow.Stable

/-!
# Stationary Sets, Minimal Flow Subsets, Flow Equivalence, and Sequential Inverse Limits

This module develops stationary points and stationary sets, minimal flow subsets, Birkhoff's
minimal-set existence theorem, periodic-orbit minimality, orientation-preserving flow equivalence,
and sequential inverse limits of continuous flows:

1. **Stationary points and stationary sets (`Flow.IsStationaryPt`, `Flow.stationarySet`)**:
   pointwise equilibrium predicate $\forall t \in \tau,\; \varphi_t(x) = x$, intersection formula
   $\mathrm{Fix}(\varphi) = \bigcap_{t \in \tau} \mathrm{Fix}(\varphi_t)$, singleton-orbit
   characterization $\mathcal{O}_\varphi(x) = \{x\}$, period-subgroup characterization
   $P_\varphi(x) = \top$, vanishing minimal period $T_{\min}(x) = 0$, flow invariance under
   commutative time monoids, restriction equivalence on invariant subsets, Hausdorff closedness,
   and forward-asymptotic limit stationarity $\lim_{t \to +\infty} \varphi_t(x) = L \implies
   L \in \mathrm{Fix}(\varphi)$.
2. **Minimal flow subsets, Birkhoff existence, and periodic-orbit minimality
   (`Flow.IsMinimalSet`)**: minimal closed nonempty $\varphi$-invariant subsets, closure invariance
   `IsInvariant.closure`, pairwise equality-or-disjointness dichotomy, stationary singleton
   minimality, orbit-closure characterization $\overline{\mathcal{O}_\varphi(x)} = M$ for
   topological additive groups, whole-space bridge to `AddAction.IsMinimal`, Birkhoff's minimal-set
   existence theorem on compact closed (and Hausdorff compact) invariant subsets via Zorn's lemma,
   and periodic-orbit compactness, closedness, minimality, and forward-dense uniqueness for
   continuous $\mathbb{R}$-flows on Hausdorff spaces.
3. **Flow equivalence (`Flow.IsFlowEquivalence`)**: orientation-preserving orbit reparametrization
   by strictly increasing surjective maps $t \mapsto \rho(t, x)$ along homeomorphisms
   $h \colon X \simeq_{\mathrm{t}} Y$, reflexivity, symmetry, transitivity, semiconjugacy and
   `Homeomorph.conjFlow` bridges, and invariance of `Flow.IsStationaryPt`, `Flow.stationarySet`,
   `IsInvariant`, and `Flow.IsMinimalSet`.
4. **Sequential inverse limits of continuous flows (`Topology.InverseSeq.IsFlowEquivariant`,
   `Topology.InverseLimit.flow`)**: single-step and multi-step bonding equivariance of levelwise
   continuous $\tau$-flows on countable inverse sequences, coordinatewise continuous $\tau$-flow on
   `Topology.InverseLimit`, coordinate projection semiconjugacies, and coordinatewise
   stationary-point characterization.
5. **Domain-authentic `[Nontrivial]` witnesses**: exponential scaling and additive translation flows
   on $\mathbb{R}$, unit-speed rotation on `UnitAddCircle` and the cylinder `UnitAddCircle × ℝ`, and
   the unit-shift real tower `Flow.unitShiftSeq` with translation flows versus non-equivariant
   exponential scaling flows.

## Main declarations

* `Flow.IsStationaryPt`, `Flow.isStationaryPt_def`, `Flow.isStationaryPt_iff`: stationary-point
  predicate for a continuous flow $\varphi$.
* `Flow.stationarySet`, `Flow.stationarySet_def`, `Flow.mem_stationarySet_iff`,
  `Flow.stationarySet_eq_iInter_fixedPoints`: the stationary set $\mathrm{Fix}(\varphi)$ and its
  fixed-point intersection representation.
* `Flow.isStationaryPt_iff_orbit_eq_singleton`, `Flow.isStationaryPt_iff_periods_eq_top`,
  `Flow.IsStationaryPt.minimalPeriod_eq_zero`, `Flow.isInvariant_stationarySet`,
  `Flow.isStationaryPt_restrict_iff`, `Flow.isClosed_stationarySet`,
  `Flow.isStationaryPt_of_tendsto_atTop`: structural characterizations and topological properties
  of stationary points.
* `Flow.IsMinimalSet`, `Flow.isMinimalSet_def`, `Flow.isMinimalSet_iff`,
  `Flow.IsMinimalSet.isClosed`, `Flow.IsMinimalSet.nonempty`, `Flow.IsMinimalSet.isInvariant`,
  `Flow.IsMinimalSet.eq_of_subset`: minimal closed nonempty invariant subsets of a flow.
* `IsInvariant.closure`, `Flow.IsMinimalSet.eq_or_disjoint`,
  `Flow.IsStationaryPt.isMinimalSet_singleton`, `Flow.isMinimalSet_iff_forall_closure_orbit_eq`,
  `Flow.isMinimalSet_univ_iff_isMinimal`: closure invariance, minimal-set dichotomy, and
  orbit-closure characterizations.
* `Flow.exists_isMinimalSet_subset_of_isCompact_isClosed`,
  `Flow.exists_isMinimalSet_subset_of_isCompact`: Birkhoff's minimal-set existence theorem.
* `Flow.orbit_eq_image_Icc_of_pos_period`, `Flow.isCompact_orbit_of_pos_period`,
  `Flow.isClosed_orbit_of_pos_period`, `Flow.isMinimalSet_orbit_of_pos_period`,
  `Flow.orbit_eq_univ_of_pos_period_of_dense_forwardOrbit`,
  `Flow.isMinimalSet_iff_eq_univ_of_pos_period_of_dense_forwardOrbit`: periodic-orbit compactness,
  closedness, minimality, and forward-dense uniqueness.
* `Flow.IsFlowEquivalence`, `Flow.isFlowEquivalence_def`, `Flow.isFlowEquivalence_iff`,
  `Flow.IsFlowEquivalence.refl`, `Flow.IsFlowEquivalence.symm`, `Flow.IsFlowEquivalence.trans`,
  `Flow.IsFlowEquivalence.of_isSemiconjugacy`, `Flow.isFlowEquivalence_conjFlow`,
  `Flow.IsFlowEquivalence.isStationaryPt_iff`, `Flow.IsFlowEquivalence.image_stationarySet`,
  `Flow.IsFlowEquivalence.isInvariant_image_iff`, `Flow.IsFlowEquivalence.isMinimalSet_image_iff`:
  orientation-preserving flow equivalence and invariance of dynamical loci.
* `Topology.InverseSeq.IsFlowEquivariant`, `Topology.InverseSeq.isFlowEquivariant_def`,
  `Topology.InverseSeq.isFlowEquivariant_iff`, `Topology.InverseSeq.bondingMap_flow_apply`,
  `Topology.InverseLimit.flow`, `Topology.InverseLimit.flow_def`,
  `Topology.InverseLimit.flow_apply_coe`, `Topology.InverseLimit.proj_flow_apply`,
  `Topology.InverseLimit.isSemiconjugacy_proj_of_surjective`,
  `Topology.InverseLimit.isStationaryPt_flow_iff`: equivariant inverse sequences of flows and
  coordinatewise sequential inverse-limit flows.
* `Flow.expScalingFlow`, `Flow.realAddFlow`, `Flow.unitAddCircleRotFlow`, `Flow.cylinderRotFlow`,
  `Flow.unitShiftSeq`: concrete `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

open Filter Function Set Topology

section ClosureInvariance

variable {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X] [AddZero τ]

/-- The topological closure $\overline{S}$ of any $\varphi$-invariant subset $S \subseteq X$ of a
continuous flow $\varphi$ is $\varphi$-invariant. -/
theorem _root_.IsInvariant.closure {ϕ : Flow τ X} {S : Set X} (hS : IsInvariant ϕ S) :
    IsInvariant ϕ (closure S) :=
  fun t ↦ (hS t).closure (ϕ.continuous_toFun t)

end ClosureInvariance

namespace Flow

/-! ### Stationary points and stationary sets -/

section Stationary

variable {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]

section AddZero

variable [AddZero τ] (ϕ : Flow τ X)

/-- A point $x \in X$ is a stationary point (equilibrium point) of a continuous flow $\varphi$ if
$\varphi_t(x) = x$ for every $t \in \tau$. -/
def IsStationaryPt (x : X) : Prop :=
  ∀ t : τ, ϕ t x = x

/-- Definitional equality for `Flow.IsStationaryPt`. -/
lemma isStationaryPt_def (x : X) :
    ϕ.IsStationaryPt x = ∀ t : τ, ϕ t x = x := rfl

/-- Characterization of `Flow.IsStationaryPt`. -/
@[simp, grind =]
lemma isStationaryPt_iff {ϕ : Flow τ X} {x : X} :
    ϕ.IsStationaryPt x ↔ ∀ t : τ, ϕ t x = x := Iff.rfl

/-- The stationary set $\mathrm{Fix}(\varphi) = \{x \in X \mid \forall t \in \tau,\;
\varphi_t(x) = x\}$ of a continuous flow $\varphi$. -/
def stationarySet : Set X :=
  {x : X | ϕ.IsStationaryPt x}

/-- Definitional equality for `Flow.stationarySet`. -/
lemma stationarySet_def :
    ϕ.stationarySet = {x : X | ϕ.IsStationaryPt x} := rfl

/-- Membership characterization for `Flow.stationarySet`. -/
@[simp, grind =]
lemma mem_stationarySet_iff {ϕ : Flow τ X} {x : X} :
    x ∈ ϕ.stationarySet ↔ ϕ.IsStationaryPt x := Iff.rfl

/-- The stationary set $\mathrm{Fix}(\varphi)$ is the intersection $\bigcap_{t \in \tau}
\mathrm{Fix}(\varphi_t)$ of the fixed-point sets of all time-$t$ maps. -/
theorem stationarySet_eq_iInter_fixedPoints :
    ϕ.stationarySet = ⋂ t : τ, fixedPoints (ϕ t) := by
  ext x
  simp [stationarySet, IsStationaryPt, IsFixedPt]

/-- Every stationary point $x \in X$ of $\varphi$ spans a $\varphi$-invariant singleton $\{x\}$. -/
theorem IsStationaryPt.isInvariant_singleton {ϕ : Flow τ X} {x : X} (hx : ϕ.IsStationaryPt x) :
    IsInvariant ϕ ({x} : Set X) := by
  intro t y hy
  rw [mem_singleton_iff.mp hy, mem_singleton_iff]
  exact hx t

/-- For any $\varphi$-invariant subset $S \subseteq X$ and $x \in S$, $x$ is a stationary point of
the restricted flow `ϕ.restrict hS` if and only if $x$ is a stationary point of $\varphi$ in $X$. -/
@[grind =]
theorem isStationaryPt_restrict_iff {ϕ : Flow τ X} {S : Set X} (hS : IsInvariant ϕ S) (x : S) :
    (ϕ.restrict hS).IsStationaryPt x ↔ ϕ.IsStationaryPt x.val := by
  simp [IsStationaryPt, Subtype.ext_iff]

/-- On a Hausdorff ($T_2$) topological space $X$, the stationary set $\mathrm{Fix}(\varphi)$ of any
continuous flow $\varphi$ is closed in $X$. -/
theorem isClosed_stationarySet [T2Space X] : IsClosed ϕ.stationarySet := by
  rw [ϕ.stationarySet_eq_iInter_fixedPoints]
  exact isClosed_iInter fun t ↦ isClosed_fixedPoints (ϕ.continuous_toFun t)

end AddZero

section AddMonoid

variable [AddMonoid τ] (ϕ : Flow τ X)

/-- For a continuous flow $\varphi$ of an additive monoid $\tau$, a point $x \in X$ is stationary if
and only if its orbit $\mathcal{O}_\varphi(x)$ is the singleton $\{x\}$. -/
theorem isStationaryPt_iff_orbit_eq_singleton {x : X} :
    ϕ.IsStationaryPt x ↔ ϕ.orbit x = {x} := by
  refine ⟨fun hx ↦ ?_, fun horb t ↦ ?_⟩
  · ext y
    simp only [mem_orbit_iff, mem_singleton_iff]
    exact ⟨fun ⟨t, ht⟩ ↦ ht.symm.trans (hx t), fun hy ↦ ⟨0, hy ▸ ϕ.map_zero_apply x⟩⟩
  · have hmem : ϕ t x ∈ ({x} : Set X) := horb ▸ ϕ.mem_orbit x t
    exact mem_singleton_iff.mp hmem

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid τ] (ϕ : Flow τ X)

/-- When the time monoid $\tau$ is commutative, the stationary set $\mathrm{Fix}(\varphi)$ is
$\varphi$-invariant. -/
theorem isInvariant_stationarySet : IsInvariant ϕ ϕ.stationarySet := by
  intro t x hx s
  rw [ϕ.apply_comm, hx s]

end AddCommMonoid

section AddGroup

variable [AddGroup τ] (ϕ : Flow τ X)

/-- For a continuous flow $\varphi$ of an additive group $\tau$, a point $x \in X$ is stationary if
and only if its period subgroup $P_\varphi(x)$ equals $\top$. -/
theorem isStationaryPt_iff_periods_eq_top {x : X} :
    ϕ.IsStationaryPt x ↔ ϕ.periods x = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  simp [IsStationaryPt]

end AddGroup

section Real

variable (ϕ : Flow ℝ X)

/-- Every stationary point $x$ of a continuous $\mathbb{R}$-flow $\varphi$ has minimal period
`ϕ.minimalPeriod x = 0`. -/
theorem IsStationaryPt.minimalPeriod_eq_zero {ϕ : Flow ℝ X} {x : X} (hx : ϕ.IsStationaryPt x) :
    ϕ.minimalPeriod x = 0 :=
  ϕ.minimalPeriod_eq_zero_of_forall_apply_eq hx

/-- On a Hausdorff ($T_2$) space $X$, if a trajectory $t \mapsto \varphi_t(x)$ of a continuous
$\mathbb{R}$-flow $\varphi$ converges to $L \in X$ as $t \to +\infty$, then $L$ is a stationary
point of $\varphi$. -/
theorem isStationaryPt_of_tendsto_atTop [T2Space X] {ϕ : Flow ℝ X} {x L : X}
    (hL : Tendsto (fun t : ℝ ↦ ϕ t x) atTop (𝓝 L)) : ϕ.IsStationaryPt L :=
  fun t ↦ fixed_of_mem_stableSet (ϕ.mem_stableSet.mpr hL) t

end Real

end Stationary

/-! ### Minimal flow subsets, Birkhoff existence, and periodic-orbit minimality -/

section MinimalSet

variable {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]

section AddZero

variable [AddZero τ] (ϕ : Flow τ X)

/-- A subset $M \subseteq X$ is a minimal set of a continuous flow $\varphi$ if $M$ is closed,
nonempty, and $\varphi$-invariant, and every closed nonempty $\varphi$-invariant subset
$N \subseteq M$ equals $M$. -/
def IsMinimalSet (M : Set X) : Prop :=
  IsClosed M ∧ M.Nonempty ∧ IsInvariant ϕ M ∧
    ∀ ⦃N : Set X⦄, N ⊆ M → IsClosed N → N.Nonempty → IsInvariant ϕ N → N = M

/-- Definitional equality for `Flow.IsMinimalSet`. -/
lemma isMinimalSet_def (M : Set X) :
    ϕ.IsMinimalSet M =
      (IsClosed M ∧ M.Nonempty ∧ IsInvariant ϕ M ∧
        ∀ ⦃N : Set X⦄, N ⊆ M → IsClosed N → N.Nonempty → IsInvariant ϕ N → N = M) := rfl

/-- Characterization of `Flow.IsMinimalSet`. -/
@[simp, grind =]
lemma isMinimalSet_iff {ϕ : Flow τ X} {M : Set X} :
    ϕ.IsMinimalSet M ↔
      IsClosed M ∧ M.Nonempty ∧ IsInvariant ϕ M ∧
        ∀ ⦃N : Set X⦄, N ⊆ M → IsClosed N → N.Nonempty → IsInvariant ϕ N → N = M := Iff.rfl

/-- Every minimal set of a flow $\varphi$ is closed. -/
theorem IsMinimalSet.isClosed {ϕ : Flow τ X} {M : Set X} (hM : ϕ.IsMinimalSet M) :
    IsClosed M := hM.1

/-- Every minimal set of a flow $\varphi$ is nonempty. -/
theorem IsMinimalSet.nonempty {ϕ : Flow τ X} {M : Set X} (hM : ϕ.IsMinimalSet M) :
    M.Nonempty := hM.2.1

/-- Every minimal set of a flow $\varphi$ is $\varphi$-invariant. -/
theorem IsMinimalSet.isInvariant {ϕ : Flow τ X} {M : Set X} (hM : ϕ.IsMinimalSet M) :
    IsInvariant ϕ M := hM.2.2.1

/-- Any closed nonempty $\varphi$-invariant subset $N \subseteq M$ of a minimal set $M$ equals
$M$. -/
theorem IsMinimalSet.eq_of_subset {ϕ : Flow τ X} {M N : Set X} (hM : ϕ.IsMinimalSet M)
    (hNM : N ⊆ M) (hNcl : IsClosed N) (hNne : N.Nonempty) (hNinv : IsInvariant ϕ N) :
    N = M :=
  hM.2.2.2 hNM hNcl hNne hNinv

/-- Any two minimal sets $M_1, M_2 \subseteq X$ of a continuous flow $\varphi$ are either equal or
disjoint. -/
theorem IsMinimalSet.eq_or_disjoint {ϕ : Flow τ X} {M₁ M₂ : Set X}
    (hM₁ : ϕ.IsMinimalSet M₁) (hM₂ : ϕ.IsMinimalSet M₂) :
    M₁ = M₂ ∨ Disjoint M₁ M₂ := by
  by_cases hdisj : Disjoint M₁ M₂
  · exact Or.inr hdisj
  · rw [not_disjoint_iff_nonempty_inter] at hdisj
    have hcl : IsClosed (M₁ ∩ M₂) := hM₁.isClosed.inter hM₂.isClosed
    have hinv : IsInvariant ϕ (M₁ ∩ M₂) :=
      fun t ↦ (hM₁.isInvariant t).inter_inter (hM₂.isInvariant t)
    have heq₁ : M₁ ∩ M₂ = M₁ := hM₁.eq_of_subset inter_subset_left hcl hdisj hinv
    have heq₂ : M₁ ∩ M₂ = M₂ := hM₂.eq_of_subset inter_subset_right hcl hdisj hinv
    exact Or.inl (heq₁.symm.trans heq₂)

/-- On a Hausdorff ($T_2$) space $X$, every stationary point $x \in \mathrm{Fix}(\varphi)$ defines a
singleton minimal set $\{x\}$ of $\varphi$. -/
theorem IsStationaryPt.isMinimalSet_singleton [T2Space X] {ϕ : Flow τ X} {x : X}
    (hx : ϕ.IsStationaryPt x) : ϕ.IsMinimalSet ({x} : Set X) := by
  refine ⟨isClosed_singleton, singleton_nonempty x, hx.isInvariant_singleton,
    fun N hNx _ ⟨y, hyN⟩ _ ↦ Subset.antisymm hNx ?_⟩
  rintro z rfl
  rwa [← mem_singleton_iff.mp (hNx hyN)]

/-- **Birkhoff Minimal-Set Existence Theorem** (general topological space): every compact, closed,
nonempty, $\varphi$-invariant subset $K \subseteq X$ contains a minimal set $M \subseteq K$ of
$\varphi$. -/
theorem exists_isMinimalSet_subset_of_isCompact_isClosed {ϕ : Flow τ X} {K : Set X}
    (hKcpt : IsCompact K) (hKcl : IsClosed K) (hKne : K.Nonempty) (hKinv : IsInvariant ϕ K) :
    ∃ M ⊆ K, ϕ.IsMinimalSet M := by
  let S : Set (Set X) := {F : Set X | F ⊆ K ∧ IsClosed F ∧ F.Nonempty ∧ IsInvariant ϕ F}
  have hKS : K ∈ S := ⟨Subset.rfl, hKcl, hKne, hKinv⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hchain hcne
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set X)) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact ⟨⟨s₁, hs₁⟩, Subset.rfl, h12⟩
      · exact ⟨⟨s₂, hs₂⟩, h21, Subset.rfl⟩
    have hne_inter : (⋂ s : c, (s : Set X)).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set X)) hdir (fun s ↦ (hcS s.property).2.2.1)
        (fun s ↦ hKcpt.of_isClosed_subset (hcS s.property).2.1 (hcS s.property).1) (fun s ↦
            (hcS s.property).2.1)
    rcases hcne with ⟨s₀, hs₀⟩
    refine ⟨⋂ s ∈ c, s, ⟨(biInter_subset_of_mem hs₀).trans (hcS hs₀).1,
      isClosed_biInter fun s hs ↦ (hcS hs).2.1, by rwa [biInter_eq_iInter], fun t x hx ↦ ?_⟩,
      fun s hs ↦ biInter_subset_of_mem hs⟩
    rw [mem_iInter₂] at hx ⊢
    exact fun s hs ↦ (hcS hs).2.2.2 t (hx s hs)
  rcases zorn_superset_nonempty S hzorn K hKS with ⟨M, hMK, hMmin⟩
  rcases hMmin.prop with ⟨_, hMcl, hMne, hMinv⟩
  refine ⟨M, hMK, hMcl, hMne, hMinv, fun N hNM hNcl hNne hNinv ↦ ?_⟩
  exact Subset.antisymm hNM (hMmin.le_of_le ⟨hNM.trans hMK, hNcl, hNne, hNinv⟩ hNM)

/-- **Birkhoff Minimal-Set Existence Theorem** (Hausdorff space): in a $T_2$ space $X$, every
compact, nonempty, $\varphi$-invariant subset $K \subseteq X$ contains a minimal set $M \subseteq K$
of $\varphi$. -/
theorem exists_isMinimalSet_subset_of_isCompact [T2Space X] {ϕ : Flow τ X} {K : Set X}
    (hKcpt : IsCompact K) (hKne : K.Nonempty) (hKinv : IsInvariant ϕ K) :
    ∃ M ⊆ K, ϕ.IsMinimalSet M :=
  exists_isMinimalSet_subset_of_isCompact_isClosed hKcpt hKcpt.isClosed hKne hKinv

end AddZero

section AddMonoid

variable [AddMonoid τ] (ϕ : Flow τ X)

private lemma orbit_subset_of_isInvariant {ϕ : Flow τ X} {M : Set X} (hM : IsInvariant ϕ M)
    {x : X} (hx : x ∈ M) : ϕ.orbit x ⊆ M := by
  rintro _ ⟨t, rfl⟩
  exact hM t hx

/-- If $M \subseteq X$ is a minimal set of a continuous flow $\varphi$ of an additive monoid $\tau$,
then the orbit closure $\overline{\mathcal{O}_\varphi(x)}$ equals $M$ for every $x \in M$. -/
theorem IsMinimalSet.closure_orbit_eq {ϕ : Flow τ X} {M : Set X} (hM : ϕ.IsMinimalSet M)
    {x : X} (hx : x ∈ M) : closure (ϕ.orbit x) = M :=
  hM.eq_of_subset (closure_minimal (orbit_subset_of_isInvariant hM.isInvariant hx) hM.isClosed)
    isClosed_closure (ϕ.nonempty_orbit x).closure (ϕ.isInvariant_orbit x).closure

/-- Orbit-closure characterization of `Flow.IsMinimalSet`: for a continuous flow $\varphi$ of an
additive monoid $\tau$, a subset $M \subseteq X$ is a minimal set of $\varphi$ if and only if $M$ is
closed, nonempty, and satisfies $\overline{\mathcal{O}_\varphi(x)} = M$ for every $x \in M$. -/
theorem isMinimalSet_iff_forall_closure_orbit_eq {M : Set X} :
    ϕ.IsMinimalSet M ↔
      IsClosed M ∧ M.Nonempty ∧ ∀ x ∈ M, closure (ϕ.orbit x) = M := by
  refine ⟨fun hM ↦ ⟨hM.isClosed, hM.nonempty, fun _ hx ↦ hM.closure_orbit_eq hx⟩, ?_⟩
  rintro ⟨hMcl, hMne, horb⟩
  have hMinv : IsInvariant ϕ M := fun t x hx ↦
    horb x hx ▸ subset_closure (ϕ.mem_orbit x t)
  refine ⟨hMcl, hMne, hMinv, fun N hNM hNcl ⟨y, hyN⟩ hNinv ↦ Subset.antisymm hNM ?_⟩
  rw [← horb y (hNM hyN)]
  exact closure_minimal (orbit_subset_of_isInvariant hNinv hyN) hNcl

/-- Whole-space minimality bridge: the ambient space `Set.univ` is a minimal set of a continuous
flow $\varphi$ of an additive monoid $\tau$ if and only if $X$ is nonempty and every $\varphi$-orbit
is dense in $X$ (`AddAction.IsMinimal`). -/
theorem isMinimalSet_univ_iff_isMinimal :
    ϕ.IsMinimalSet (Set.univ : Set X) ↔
      Nonempty X ∧ @AddAction.IsMinimal τ X _ _ ϕ.toAddAction := by
  rw [ϕ.isMinimalSet_iff_forall_closure_orbit_eq]
  let _ : AddAction τ X := ϕ.toAddAction
  simp only [isClosed_univ, nonempty_iff_univ_nonempty, mem_univ, forall_const,
    ← dense_iff_closure_eq, true_and]
  exact and_congr_right' ⟨fun h ↦ { dense_orbit := h }, fun h x ↦ h.dense_orbit x⟩

end AddMonoid

section PeriodicOrbit

variable (ϕ : Flow ℝ X)

private lemma flow_zsmul_period (ϕ : Flow ℝ X) {x : X} {T : ℝ} (hT : ϕ T x = x) (q : ℤ) :
    ϕ (q * T) x = x := by
  have hmem : (q : ℝ) * T ∈ ϕ.periods x := by
    simpa [zsmul_eq_mul] using (ϕ.periods x).zsmul_mem (ϕ.mem_periods.mpr hT) q
  exact ϕ.mem_periods.mp hmem

/-- For any continuous $\mathbb{R}$-flow $\varphi$ on $X$, if $x \in X$ has a positive period
$T > 0$ ($\varphi_T(x) = x$), then the full orbit $\mathcal{O}_\varphi(x)$ equals the compact
interval image $\varphi_{[0, T]}(x)$. -/
theorem orbit_eq_image_Icc_of_pos_period {x : X} {T : ℝ} (hTpos : 0 < T) (hTx : ϕ T x = x) :
    ϕ.orbit x = (fun t : ℝ ↦ ϕ t x) '' Icc 0 T := by
  ext y
  simp only [mem_orbit_iff, mem_image, mem_Icc]
  refine ⟨fun ⟨t, hty⟩ ↦ ?_, fun ⟨t, _, hty⟩ ↦ ⟨t, hty⟩⟩
  let q : ℤ := ⌊t / T⌋
  let r : ℝ := t - q * T
  have hq_le : (q : ℝ) * T ≤ t := (le_div_iff₀ hTpos).mp (Int.floor_le (t / T))
  have ht_lt : t < ((q : ℝ) + 1) * T := (div_lt_iff₀ hTpos).mp (Int.lt_floor_add_one (t / T))
  refine ⟨r, ⟨sub_nonneg.mpr hq_le, by dsimp [r]; linarith⟩, ?_⟩
  have ht_eq : t = r + q * T := by dsimp [r]; ring
  rw [← hty, ht_eq, ϕ.map_add, flow_zsmul_period ϕ hTx q]

/-- If $x \in X$ has a positive period $T > 0$ under a continuous $\mathbb{R}$-flow $\varphi$, then
its orbit $\mathcal{O}_\varphi(x)$ is compact. -/
theorem isCompact_orbit_of_pos_period {x : X} {T : ℝ} (hTpos : 0 < T) (hTx : ϕ T x = x) :
    IsCompact (ϕ.orbit x) := by
  rw [ϕ.orbit_eq_image_Icc_of_pos_period hTpos hTx]
  exact isCompact_Icc.image (ϕ.continuous continuous_id continuous_const)

/-- On a Hausdorff ($T_2$) space $X$, if $x \in X$ has a positive period $T > 0$ under a continuous
$\mathbb{R}$-flow $\varphi$, then its orbit $\mathcal{O}_\varphi(x)$ is closed in $X$. -/
theorem isClosed_orbit_of_pos_period [T2Space X] {x : X} {T : ℝ} (hTpos : 0 < T)
    (hTx : ϕ T x = x) : IsClosed (ϕ.orbit x) :=
  (ϕ.isCompact_orbit_of_pos_period hTpos hTx).isClosed

/-- On a Hausdorff ($T_2$) space $X$, every periodic orbit $\mathcal{O}_\varphi(x)$ with a positive
period $T > 0$ ($\varphi_T(x) = x$) is a minimal set of $\varphi$. -/
theorem isMinimalSet_orbit_of_pos_period [T2Space X] {x : X} {T : ℝ} (hTpos : 0 < T)
    (hTx : ϕ T x = x) : ϕ.IsMinimalSet (ϕ.orbit x) := by
  have hcl : IsClosed (ϕ.orbit x) := ϕ.isClosed_orbit_of_pos_period hTpos hTx
  rw [ϕ.isMinimalSet_iff_forall_closure_orbit_eq]
  refine ⟨hcl, ϕ.nonempty_orbit x, fun y hy ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (mem_orbit_iff ϕ).mp hy
  rw [ϕ.orbit_apply s x, hcl.closure_eq]

/-- On a Hausdorff ($T_2$) space $X$, if $x \in X$ has a positive period $T > 0$ and its forward
orbit $\mathcal{O}_\varphi^+(x)$ is dense in $X$, then $\mathcal{O}_\varphi(x) = X$. -/
theorem orbit_eq_univ_of_pos_period_of_dense_forwardOrbit [T2Space X] {x : X} {T : ℝ}
    (hTpos : 0 < T) (hTx : ϕ T x = x) (hdense : Dense (ϕ.forwardOrbit x)) :
    ϕ.orbit x = Set.univ := by
  have hcl : IsClosed (ϕ.orbit x) := ϕ.isClosed_orbit_of_pos_period hTpos hTx
  exact Subset.antisymm (subset_univ _) <|
    hdense.closure_eq ▸ closure_minimal (ϕ.forwardOrbit_subset_orbit x) hcl

/-- On a Hausdorff ($T_2$) space $X$, if $x \in X$ has a positive period $T > 0$ and its forward
orbit $\mathcal{O}_\varphi^+(x)$ is dense in $X$, then $X$ (`Set.univ`) is the unique minimal set of
$\varphi$. -/
theorem isMinimalSet_iff_eq_univ_of_pos_period_of_dense_forwardOrbit [T2Space X] {x : X} {T : ℝ}
    (hTpos : 0 < T) (hTx : ϕ T x = x) (hdense : Dense (ϕ.forwardOrbit x)) (M : Set X) :
    ϕ.IsMinimalSet M ↔ M = Set.univ := by
  have horb_univ : ϕ.orbit x = Set.univ :=
    ϕ.orbit_eq_univ_of_pos_period_of_dense_forwardOrbit hTpos hTx hdense
  have hmin_univ : ϕ.IsMinimalSet Set.univ :=
    horb_univ ▸ ϕ.isMinimalSet_orbit_of_pos_period hTpos hTx
  refine ⟨fun hM ↦ ?_, fun h ↦ h ▸ hmin_univ⟩
  rcases hM.eq_or_disjoint hmin_univ with rfl | hdisj
  · rfl
  · exact (hM.nonempty.ne_empty (disjoint_univ.mp hdisj)).elim

end PeriodicOrbit

end MinimalSet

/-! ### Flow equivalence and invariance of dynamical loci -/

section FlowEquivalence

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A homeomorphism $h \colon X \simeq_{\mathrm{t}} Y$ is a flow equivalence from a continuous
$\mathbb{R}$-flow $\varphi$ on $X$ to a continuous $\mathbb{R}$-flow $\psi$ on $Y$ if there exists
an orbit reparametrization $\rho \colon \mathbb{R} \to X \to \mathbb{R}$ such that for every
$x \in X$, the map $t \mapsto \rho(t, x)$ is strictly increasing and surjective onto $\mathbb{R}$,
and $h(\varphi_t(x)) = \psi_{\rho(t, x)}(h(x))$ for every $t \in \mathbb{R}$. -/
def IsFlowEquivalence (h : X ≃ₜ Y) (ϕ : Flow ℝ X) (ψ : Flow ℝ Y) : Prop :=
  ∃ ρ : ℝ → X → ℝ,
    (∀ x : X, StrictMono fun t : ℝ ↦ ρ t x) ∧
      (∀ x : X, Surjective fun t : ℝ ↦ ρ t x) ∧
      ∀ (t : ℝ) (x : X), h (ϕ t x) = ψ (ρ t x) (h x)

/-- Definitional equality for `Flow.IsFlowEquivalence`. -/
lemma isFlowEquivalence_def (h : X ≃ₜ Y) (ϕ : Flow ℝ X) (ψ : Flow ℝ Y) :
    IsFlowEquivalence h ϕ ψ =
      ∃ ρ : ℝ → X → ℝ,
        (∀ x : X, StrictMono fun t : ℝ ↦ ρ t x) ∧
          (∀ x : X, Surjective fun t : ℝ ↦ ρ t x) ∧
          ∀ (t : ℝ) (x : X), h (ϕ t x) = ψ (ρ t x) (h x) := rfl

/-- Characterization of `Flow.IsFlowEquivalence`. -/
@[simp, grind =]
lemma isFlowEquivalence_iff {h : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y} :
    IsFlowEquivalence h ϕ ψ ↔
      ∃ ρ : ℝ → X → ℝ,
        (∀ x : X, StrictMono fun t : ℝ ↦ ρ t x) ∧
          (∀ x : X, Surjective fun t : ℝ ↦ ρ t x) ∧
          ∀ (t : ℝ) (x : X), h (ϕ t x) = ψ (ρ t x) (h x) := Iff.rfl

/-- Every homeomorphic flow conjugacy (semiconjugacy by a homeomorphism
$h \colon X \simeq_{\mathrm{t}} Y$) is a flow equivalence with trivial time reparametrization
$\rho(t, x) = t$. -/
theorem IsFlowEquivalence.of_isSemiconjugacy {h : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hconj : IsSemiconjugacy h ϕ ψ) : IsFlowEquivalence h ϕ ψ :=
  ⟨fun t _ ↦ t, fun _ ↦ strictMono_id, fun _ ↦ surjective_id, hconj.semiconj⟩

/-- Any homeomorphism $h \colon X \simeq_{\mathrm{t}} Y$ is a flow equivalence from $\varphi$ to its
transported flow `h.conjFlow ϕ`. -/
theorem isFlowEquivalence_conjFlow (h : X ≃ₜ Y) (ϕ : Flow ℝ X) :
    IsFlowEquivalence h ϕ (h.conjFlow ϕ) :=
  IsFlowEquivalence.of_isSemiconjugacy (h.isSemiconjugacy_conjFlow ϕ)

/-- Flow equivalence is reflexive: the identity homeomorphism `Homeomorph.refl X` is a flow
equivalence from $\varphi$ to $\varphi$. -/
theorem IsFlowEquivalence.refl (ϕ : Flow ℝ X) :
    IsFlowEquivalence (Homeomorph.refl X) ϕ ϕ :=
  ⟨fun t _ ↦ t, fun _ ↦ strictMono_id, fun _ ↦ surjective_id, fun _ _ ↦ rfl⟩

/-- Flow equivalence is symmetric: if $h \colon X \simeq_{\mathrm{t}} Y$ is a flow equivalence from
$\varphi$ to $\psi$, then $h^{-1} \colon Y \simeq_{\mathrm{t}} X$ is a flow equivalence from $\psi$
to $\varphi$. -/
theorem IsFlowEquivalence.symm {h : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h ϕ ψ) : IsFlowEquivalence h.symm ψ ϕ := by
  rcases hh with ⟨ρ, hmono, hsurj, hflow⟩
  let e : ∀ x : X, ℝ ≃o ℝ := fun x ↦
    StrictMono.orderIsoOfSurjective (fun t : ℝ ↦ ρ t x) (hmono x) (hsurj x)
  refine ⟨fun s y ↦ (e (h.symm y)).symm s, fun y ↦ (e (h.symm y)).symm.strictMono,
    fun y ↦ (e (h.symm y)).symm.surjective, fun s y ↦ ?_⟩
  apply h.injective
  rw [h.apply_symm_apply, hflow ((e (h.symm y)).symm s) (h.symm y), h.apply_symm_apply]
  have he : ρ ((e (h.symm y)).symm s) (h.symm y) = s := (e (h.symm y)).apply_symm_apply s
  rw [he]

/-- Flow equivalence is transitive: composing flow equivalences $h \colon X \simeq_{\mathrm{t}} Y$
and $k \colon Y \simeq_{\mathrm{t}} Z$ yields a flow equivalence $h.\mathrm{trans}\;k \colon
X \simeq_{\mathrm{t}} Z$. -/
theorem IsFlowEquivalence.trans {h : X ≃ₜ Y} {k : Y ≃ₜ Z}
    {ϕ : Flow ℝ X} {ψ : Flow ℝ Y} {χ : Flow ℝ Z}
    (hh : IsFlowEquivalence h ϕ ψ) (hk : IsFlowEquivalence k ψ χ) :
    IsFlowEquivalence (h.trans k) ϕ χ := by
  rcases hh with ⟨ρ₁, hmono₁, hsurj₁, hflow₁⟩
  rcases hk with ⟨ρ₂, hmono₂, hsurj₂, hflow₂⟩
  refine ⟨fun t x ↦ ρ₂ (ρ₁ t x) (h x), fun x ↦ (hmono₂ (h x)).comp (hmono₁ x),
    fun x ↦ (hsurj₂ (h x)).comp (hsurj₁ x), fun t x ↦ ?_⟩
  simp only [Homeomorph.trans_apply, hflow₁, hflow₂]

/-- Under a flow equivalence $h \colon X \simeq_{\mathrm{t}} Y$ from $\varphi$ to $\psi$, a point
$x \in X$ is stationary for $\varphi$ if and only if $h(x) \in Y$ is stationary for $\psi$. -/
theorem IsFlowEquivalence.isStationaryPt_iff {h : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h ϕ ψ) (x : X) :
    ϕ.IsStationaryPt x ↔ ψ.IsStationaryPt (h x) := by
  rcases hh with ⟨ρ, _, hsurj, hflow⟩
  refine ⟨fun hx s ↦ ?_, fun hy t ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := hsurj x s
    rw [← hflow t x, hx t]
  · apply h.injective
    rw [hflow t x, hy (ρ t x)]

/-- A flow equivalence $h \colon X \simeq_{\mathrm{t}} Y$ from $\varphi$ to $\psi$ maps the
stationary set $\mathrm{Fix}(\varphi)$ onto $\mathrm{Fix}(\psi)$. -/
theorem IsFlowEquivalence.image_stationarySet {h : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h ϕ ψ) :
    h '' ϕ.stationarySet = ψ.stationarySet := by
  ext y
  simp only [mem_image, mem_stationarySet_iff]
  refine ⟨?_, fun hy ↦ ⟨h.symm y, ?_, h.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hh.isStationaryPt_iff x).mp hx
  · rw [hh.isStationaryPt_iff (h.symm y), h.apply_symm_apply]
    exact hy

/-- Under a flow equivalence $h \colon X \simeq_{\mathrm{t}} Y$ from $\varphi$ to $\psi$, the image
$h(M) \subseteq Y$ is $\psi$-invariant if and only if $M \subseteq X$ is $\varphi$-invariant. -/
theorem IsFlowEquivalence.isInvariant_image_iff {h : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h ϕ ψ) (M : Set X) :
    IsInvariant ψ (h '' M) ↔ IsInvariant ϕ M := by
  rcases hh with ⟨ρ, _, hsurj, hflow⟩
  refine ⟨fun hinv t x hx ↦ ?_, ?_⟩
  · have hmem : h (ϕ t x) ∈ h '' M := by
      rw [hflow t x]
      exact hinv (ρ t x) ⟨x, hx, rfl⟩
    exact h.injective.mem_set_image.mp hmem
  · rintro hinv s _ ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := hsurj x s
    exact ⟨ϕ t x, hinv t hx, hflow t x⟩

/-- Under a flow equivalence $h \colon X \simeq_{\mathrm{t}} Y$ from $\varphi$ to $\psi$, the image
$h(M) \subseteq Y$ is a minimal set of $\psi$ if and only if $M \subseteq X$ is a minimal set of
$\varphi$. -/
theorem IsFlowEquivalence.isMinimalSet_image_iff {h : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hh : IsFlowEquivalence h ϕ ψ) (M : Set X) :
    ψ.IsMinimalSet (h '' M) ↔ ϕ.IsMinimalSet M := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · refine ⟨(h.isClosed_image (s := M)).mp hM.isClosed, image_nonempty.mp hM.nonempty,
      (hh.isInvariant_image_iff M).mp hM.isInvariant, fun N hNM hNcl hNne hNinv ↦ ?_⟩
    have himg : h '' N = h '' M :=
      hM.eq_of_subset (image_mono hNM) (h.isClosed_image.mpr hNcl) (hNne.image h)
        ((hh.isInvariant_image_iff N).mpr hNinv)
    exact h.injective.image_injective himg
  · refine ⟨h.isClosed_image.mpr hM.isClosed, hM.nonempty.image h,
      (hh.isInvariant_image_iff M).mpr hM.isInvariant, fun N' hN'M hN'cl hN'ne hN'inv ↦ ?_⟩
    have hsub : h.symm '' N' ⊆ M := by
      rintro _ ⟨y, hyN', rfl⟩
      obtain ⟨x, hxM, rfl⟩ := hN'M hyN'
      simpa using hxM
    have heq : h.symm '' N' = M :=
      hM.eq_of_subset hsub (h.symm.isClosed_image.mpr hN'cl) (hN'ne.image h.symm)
        ((hh.symm.isInvariant_image_iff N').mpr hN'inv)
    have hsymm : N' = h '' (h.symm '' N') := by ext; simp
    rw [hsymm, heq]

end FlowEquivalence

end Flow

/-! ### Sequential inverse limits of continuous flows -/

namespace Topology

universe u v

namespace InverseSeq

variable {τ : Type v} [TopologicalSpace τ] [AddZero τ]

/-- A family of continuous $\tau$-flows $(\varphi^{(n)})_{n \in \mathbb{N}}$ on the levels of a
countable inverse sequence $C = (X_n, b_n)_{n \in \mathbb{N}}$ is bonding-equivariant if every
single-step bonding map $b_n \colon X_{n+1} \to X_n$ intertwines $\varphi^{(n+1)}$ and
$\varphi^{(n)}$. -/
def IsFlowEquivariant (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (ϕ : ∀ n : ℕ, Flow τ (C.obj n)) : Prop :=
  ∀ (n : ℕ) (t : τ) (x : C.obj (n + 1)), C.bond n (ϕ (n + 1) t x) = ϕ n t (C.bond n x)

/-- Definitional equality for `Topology.InverseSeq.IsFlowEquivariant`. -/
lemma isFlowEquivariant_def (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (ϕ : ∀ n : ℕ, Flow τ (C.obj n)) :
    C.IsFlowEquivariant ϕ =
      ∀ (n : ℕ) (t : τ) (x : C.obj (n + 1)), C.bond n (ϕ (n + 1) t x) = ϕ n t (C.bond n x) := rfl

/-- Characterization of `Topology.InverseSeq.IsFlowEquivariant`. -/
@[simp, grind =]
lemma isFlowEquivariant_iff {C : InverseSeq.{u}} [∀ n, TopologicalSpace (C.obj n)]
    {ϕ : ∀ n : ℕ, Flow τ (C.obj n)} :
    C.IsFlowEquivariant ϕ ↔
      ∀ (n : ℕ) (t : τ) (x : C.obj (n + 1)), C.bond n (ϕ (n + 1) t x) = ϕ n t (C.bond n x) :=
  Iff.rfl

/-- If $(\varphi^{(n)})_{n \in \mathbb{N}}$ is bonding-equivariant on $C$, then every multi-step
bonding map $b_{n, m} \colon X_m \to X_n$ ($n \le m$) intertwines $\varphi^{(m)}$ and
$\varphi^{(n)}$. -/
theorem bondingMap_flow_apply {C : InverseSeq.{u}} [∀ n, TopologicalSpace (C.obj n)]
    {ϕ : ∀ n : ℕ, Flow τ (C.obj n)} (hϕ : C.IsFlowEquivariant ϕ) {n m : ℕ} (h : n ≤ m)
    (t : τ) (x : C.obj m) :
    C.bondingMap n m h (ϕ m t x) = ϕ n t (C.bondingMap n m h x) := by
  induction h with
  | refl => simp
  | @step k hnk ih =>
    rw [C.bondingMap_succ_right hnk, hϕ k t x, ih, ← C.bondingMap_succ_right hnk]

end InverseSeq

namespace InverseLimit

variable {τ : Type v} [TopologicalSpace τ]
variable {C : InverseSeq.{u}} [∀ n, TopologicalSpace (C.obj n)]

section AddZero

variable [AddZero τ] {ϕ : ∀ n : ℕ, Flow τ (C.obj n)}

/-- The coordinatewise continuous $\tau$-flow $\varphi^{(\infty)}$ on the sequential inverse limit
$\varprojlim C$ induced by a bonding-equivariant family of continuous $\tau$-flows
$(\varphi^{(n)})_{n \in \mathbb{N}}$. -/
def flow (hϕ : C.IsFlowEquivariant ϕ) :
    Flow τ (InverseLimit C) where
  toFun t x :=
    ⟨fun n ↦ ϕ n t (x n), fun n ↦ by rw [hϕ n t (x (n + 1)), x.property n]⟩
  cont' :=
    Continuous.subtype_mk
      (continuous_pi fun n ↦
        (ϕ n).continuous continuous_fst ((continuous_proj n).comp continuous_snd)) _
  map_add' t₁ t₂ x := ext fun n ↦ (ϕ n).map_add t₁ t₂ (x n)
  map_zero' x := ext fun n ↦ (ϕ n).map_zero_apply (x n)

/-- Definitional equality for `Topology.InverseLimit.flow`. -/
lemma flow_def (hϕ : C.IsFlowEquivariant ϕ) :
    flow hϕ =
      { toFun := fun t x ↦
          ⟨fun n ↦ ϕ n t (x n), fun n ↦ by rw [hϕ n t (x (n + 1)), x.property n]⟩
        cont' :=
          Continuous.subtype_mk
            (continuous_pi fun n ↦
              (ϕ n).continuous continuous_fst ((continuous_proj n).comp continuous_snd)) _
        map_add' := fun t₁ t₂ x ↦ ext fun n ↦ (ϕ n).map_add t₁ t₂ (x n)
        map_zero' := fun x ↦ ext fun n ↦ (ϕ n).map_zero_apply (x n) } := rfl

/-- Coordinatewise evaluation of `Topology.InverseLimit.flow`. -/
@[simp, grind =]
lemma flow_apply_coe (hϕ : C.IsFlowEquivariant ϕ)
    (t : τ) (x : InverseLimit C) (n : ℕ) :
    flow hϕ t x n = ϕ n t (x n) := rfl

/-- Each canonical projection $\pi_n \colon \varprojlim C \to C_n$ intertwines the inverse-limit
flow `Topology.InverseLimit.flow` with the $n$-th level flow $\varphi^{(n)}$. -/
@[simp, grind =]
lemma proj_flow_apply (hϕ : C.IsFlowEquivariant ϕ)
    (n : ℕ) (t : τ) (x : InverseLimit C) :
    proj C n (flow hϕ t x) = ϕ n t (proj C n x) := rfl

/-- A thread $x \in \varprojlim C$ is a stationary point of the inverse-limit flow
`Topology.InverseLimit.flow` if and only if each coordinate $x_n = \pi_n(x)$ is a stationary point
of $\varphi^{(n)}$. -/
theorem isStationaryPt_flow_iff (hϕ : C.IsFlowEquivariant ϕ)
    (x : InverseLimit C) :
    (flow hϕ).IsStationaryPt x ↔ ∀ n : ℕ, (ϕ n).IsStationaryPt (proj C n x) := by
  simp only [Flow.isStationaryPt_iff, InverseLimit.ext_iff, flow_apply_coe, proj_apply]
  exact forall_comm

end AddZero

section AddMonoid

variable [AddMonoid τ] {ϕ : ∀ n : ℕ, Flow τ (C.obj n)}

/-- Whenever the $n$-th coordinate projection $\pi_n \colon \varprojlim C \to C_n$ is surjective,
$\pi_n$ is a flow semiconjugacy from `Topology.InverseLimit.flow` to $\varphi^{(n)}$. -/
theorem isSemiconjugacy_proj_of_surjective
    (hϕ : C.IsFlowEquivariant ϕ) {n : ℕ} (hsurj : Surjective (proj C n)) :
    Flow.IsSemiconjugacy (proj C n) (flow hϕ) (ϕ n) :=
  ⟨continuous_proj n, hsurj, fun t x ↦ proj_flow_apply hϕ n t x⟩

end AddMonoid

end InverseLimit

end Topology

/-! ### Exponential scaling, translation, circle, cylinder, and unit-shift tower witnesses -/

namespace Flow

section Witnesses

/-- The exponential scaling $\mathbb{R}$-flow $(t, x) \mapsto e^t x$ on $\mathbb{R}$. -/
noncomputable def expScalingFlow : Flow ℝ ℝ where
  toFun t x := Real.exp t * x
  cont' := (Real.continuous_exp.comp continuous_fst).mul continuous_snd
  map_add' t₁ t₂ x := by rw [Real.exp_add, mul_assoc]
  map_zero' x := by rw [Real.exp_zero, one_mul]

/-- Definitional equality for `Flow.expScalingFlow`. -/
lemma expScalingFlow_def :
    expScalingFlow =
      { toFun := fun t x ↦ Real.exp t * x
        cont' := (Real.continuous_exp.comp continuous_fst).mul continuous_snd
        map_add' := fun t₁ t₂ x ↦ by rw [Real.exp_add, mul_assoc]
        map_zero' := fun x ↦ by rw [Real.exp_zero, one_mul] } := rfl

/-- Pointwise evaluation of `Flow.expScalingFlow`. -/
@[simp, grind =]
lemma expScalingFlow_apply (t x : ℝ) :
    expScalingFlow t x = Real.exp t * x := rfl

/-- Under the exponential scaling flow $(t, x) \mapsto e^t x$ on $\mathbb{R}$, the origin $0$ is a
stationary point. -/
theorem isStationaryPt_expScalingFlow_zero :
    expScalingFlow.IsStationaryPt (0 : ℝ) :=
  fun t ↦ mul_zero (Real.exp t)

/-- Under the exponential scaling flow $(t, x) \mapsto e^t x$ on $\mathbb{R}$, the point $1$ is not
a stationary point. -/
theorem not_isStationaryPt_expScalingFlow_one :
    ¬ expScalingFlow.IsStationaryPt (1 : ℝ) := by
  intro h
  have h1 : Real.exp 1 * 1 = 1 := h 1
  rw [mul_one] at h1
  exact one_ne_zero (Real.exp_injective (h1.trans Real.exp_zero.symm))

/-- The additive translation $\mathbb{R}$-flow $(t, x) \mapsto t + x$ on $\mathbb{R}$. -/
def realAddFlow : Flow ℝ ℝ where
  toFun t x := t + x
  cont' := continuous_fst.add continuous_snd
  map_add' t₁ t₂ x := add_assoc t₁ t₂ x
  map_zero' x := zero_add x

/-- Definitional equality for `Flow.realAddFlow`. -/
lemma realAddFlow_def :
    realAddFlow =
      { toFun := fun t x ↦ t + x
        cont' := continuous_fst.add continuous_snd
        map_add' := fun t₁ t₂ x ↦ add_assoc t₁ t₂ x
        map_zero' := fun x ↦ zero_add x } := rfl

/-- Pointwise evaluation of `Flow.realAddFlow`. -/
@[simp, grind =]
lemma realAddFlow_apply (t x : ℝ) :
    realAddFlow t x = t + x := rfl

/-- Under the additive translation flow $(t, x) \mapsto t + x$ on $\mathbb{R}$, the whole real line
`Set.univ` is a minimal set. -/
theorem isMinimalSet_univ_realAddFlow :
    realAddFlow.IsMinimalSet (Set.univ : Set ℝ) := by
  rw [realAddFlow.isMinimalSet_iff_forall_closure_orbit_eq]
  refine ⟨isClosed_univ, univ_nonempty, fun x _ ↦ ?_⟩
  have horb : realAddFlow.orbit x = Set.univ := by
    ext y
    simp only [mem_orbit_iff, realAddFlow_apply, mem_univ, iff_true]
    exact ⟨y - x, sub_add_cancel y x⟩
  rw [horb, closure_univ]

/-- Under the additive translation flow $(t, x) \mapsto t + x$ on $\mathbb{R}$, the singleton
$\{0\}$ is not invariant. -/
theorem not_isInvariant_realAddFlow_singleton_zero :
    ¬ IsInvariant realAddFlow ({(0 : ℝ)} : Set ℝ) := by
  intro h
  have h1 : realAddFlow 1 0 ∈ ({(0 : ℝ)} : Set ℝ) := h 1 (mem_singleton 0)
  simp only [realAddFlow_apply, add_zero, mem_singleton_iff, one_ne_zero] at h1

/-- Positive `[Nontrivial]` witness for `Flow.IsFlowEquivalence`: the identity homeomorphism on
$\mathbb{R}$ is a flow equivalence from `Flow.realAddFlow` to itself. -/
theorem isFlowEquivalence_refl_realAddFlow :
    IsFlowEquivalence (Homeomorph.refl ℝ) realAddFlow realAddFlow :=
  IsFlowEquivalence.refl realAddFlow

/-- Negative `[Nontrivial]` witness for `Flow.IsFlowEquivalence`: the identity homeomorphism on
$\mathbb{R}$ is not a flow equivalence from `Flow.realAddFlow` to `Flow.expScalingFlow`, since
$0$ is stationary for `Flow.expScalingFlow` but not for `Flow.realAddFlow`. -/
theorem not_isFlowEquivalence_realAddFlow_expScalingFlow :
    ¬ IsFlowEquivalence (Homeomorph.refl ℝ) realAddFlow expScalingFlow := by
  intro h
  have hstat : realAddFlow.IsStationaryPt (0 : ℝ) :=
    (h.isStationaryPt_iff 0).mpr isStationaryPt_expScalingFlow_zero
  have h1 : realAddFlow 1 0 = 0 := hstat 1
  simp only [realAddFlow_apply, add_zero] at h1
  exact one_ne_zero h1

/-- The unit-speed rotation $\mathbb{R}$-flow $(t, [x]) \mapsto [t] + [x]$ on `UnitAddCircle`
($\mathbb{R}/\mathbb{Z}$). -/
noncomputable def unitAddCircleRotFlow : Flow ℝ UnitAddCircle where
  toFun t y := (t : UnitAddCircle) + y
  cont' := ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).add continuous_snd
  map_add' t₁ t₂ y := by rw [AddCircle.coe_add, add_assoc]
  map_zero' y := by rw [AddCircle.coe_zero, zero_add]

/-- Definitional equality for `Flow.unitAddCircleRotFlow`. -/
lemma unitAddCircleRotFlow_def :
    unitAddCircleRotFlow =
      { toFun := fun t y ↦ (t : UnitAddCircle) + y
        cont' := ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).add continuous_snd
        map_add' := fun t₁ t₂ y ↦ by rw [AddCircle.coe_add, add_assoc]
        map_zero' := fun y ↦ by rw [AddCircle.coe_zero, zero_add] } := rfl

/-- Pointwise evaluation of `Flow.unitAddCircleRotFlow`. -/
@[simp, grind =]
lemma unitAddCircleRotFlow_apply (t : ℝ) (y : UnitAddCircle) :
    unitAddCircleRotFlow t y = (t : UnitAddCircle) + y := rfl

/-- On `UnitAddCircle`, the whole circle `Set.univ` is the unique minimal set of
`Flow.unitAddCircleRotFlow`. -/
theorem isMinimalSet_unitAddCircleRotFlow_iff_eq_univ (M : Set UnitAddCircle) :
    unitAddCircleRotFlow.IsMinimalSet M ↔ M = Set.univ := by
  refine unitAddCircleRotFlow.isMinimalSet_iff_eq_univ_of_pos_period_of_dense_forwardOrbit
    (x := (0 : UnitAddCircle)) (T := 1) one_pos (by simp [AddCircle.coe_period]) ?_ M
  rw [dense_iff_closure_eq]
  refine Subset.antisymm (subset_univ _) fun y _ ↦ subset_closure ?_
  obtain ⟨b, hb, rfl⟩ := AddCircle.eq_coe_Ico y
  rw [forwardOrbit_eq_range_nonneg]
  exact ⟨⟨b, hb.1⟩, add_zero (b : UnitAddCircle)⟩

/-- The unit-speed cylinder rotation $\mathbb{R}$-flow $(t, ([x], r)) \mapsto ([t] + [x], r)$ on
`UnitAddCircle × ℝ`. -/
noncomputable def cylinderRotFlow : Flow ℝ (UnitAddCircle × ℝ) where
  toFun t p := ((t : UnitAddCircle) + p.1, p.2)
  cont' :=
    (((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).add
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  map_add' _ _ _ := by ext <;> [simp [add_assoc]; rfl]
  map_zero' _ := by ext <;> [simp; rfl]

/-- Definitional equality for `Flow.cylinderRotFlow`. -/
lemma cylinderRotFlow_def :
    cylinderRotFlow =
      { toFun := fun t p ↦ ((t : UnitAddCircle) + p.1, p.2)
        cont' :=
          (((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).add
            (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
        map_add' := fun _ _ _ ↦ by ext <;> [simp [add_assoc]; rfl]
        map_zero' := fun _ ↦ by ext <;> [simp; rfl] } := rfl

/-- Pointwise evaluation of `Flow.cylinderRotFlow`. -/
@[simp, grind =]
lemma cylinderRotFlow_apply (t : ℝ) (p : UnitAddCircle × ℝ) :
    cylinderRotFlow t p = ((t : UnitAddCircle) + p.1, p.2) := rfl

/-- On the cylinder `UnitAddCircle × ℝ`, the horizontal circle slice
`Set.univ ×ˢ {(0 : ℝ)}` is a minimal set of `Flow.cylinderRotFlow`. -/
theorem isMinimalSet_cylinderRotFlow_univ_prod_zero :
    cylinderRotFlow.IsMinimalSet
      ((Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ)) := by
  have horb : cylinderRotFlow.orbit ((0 : UnitAddCircle), (0 : ℝ)) =
      (Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ) := by
    ext ⟨y, r⟩
    simp only [mem_orbit_iff, cylinderRotFlow_apply, add_zero, Prod.mk.injEq, mem_prod, mem_univ,
      mem_singleton_iff, true_and]
    refine ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ?_⟩
    obtain ⟨b, _, rfl⟩ := AddCircle.eq_coe_Ico y
    exact ⟨b, rfl, hr.symm⟩
  rw [← horb]
  exact cylinderRotFlow.isMinimalSet_orbit_of_pos_period one_pos
    (by ext <;> simp [AddCircle.coe_period])

/-- On the cylinder `UnitAddCircle × ℝ`, the horizontal slice `Set.univ ×ˢ {(0 : ℝ)}` is a proper
subset of `Set.univ`, so the whole cylinder `Set.univ` is not a minimal set of
`Flow.cylinderRotFlow`. -/
theorem not_isMinimalSet_univ_cylinderRotFlow :
    ¬ cylinderRotFlow.IsMinimalSet (Set.univ : Set (UnitAddCircle × ℝ)) := by
  intro hM
  have hmin := isMinimalSet_cylinderRotFlow_univ_prod_zero
  have heq : (Set.univ : Set UnitAddCircle) ×ˢ ({(0 : ℝ)} : Set ℝ) = Set.univ :=
    hM.eq_of_subset (subset_univ _) hmin.isClosed hmin.nonempty hmin.isInvariant
  have hmem : ((0 : UnitAddCircle), (1 : ℝ)) ∈ (Set.univ : Set (UnitAddCircle × ℝ)) := trivial
  rw [← heq] at hmem
  exact one_ne_zero hmem.2

/-- The countable inverse sequence $X_n = \mathbb{R}$ with unit-shift bonding maps
$b_n(x) = x + 1$. -/
abbrev unitShiftSeq : Topology.InverseSeq.{0} where
  obj _ := ℝ
  bond _ x := x + 1

/-- Every single-step bonding map $x \mapsto x + 1$ of `Flow.unitShiftSeq` is continuous. -/
theorem continuous_unitShiftSeq_bond (n : ℕ) :
    Continuous (unitShiftSeq.bond n) :=
  continuous_id.add continuous_const

/-- The family of additive translation flows $\varphi^{(n)}_t(x) = t + x$ is bonding-equivariant on
`Flow.unitShiftSeq`. -/
theorem isFlowEquivariant_unitShiftSeq_realAddFlow :
    unitShiftSeq.IsFlowEquivariant (fun _ ↦ realAddFlow) := by
  intro n t x
  dsimp [unitShiftSeq]
  ring

/-- Coherent thread $(x - n)_{n \in \mathbb{N}}$ in `Topology.InverseLimit unitShiftSeq` indexed by
its $0$-th coordinate $x \in \mathbb{R}$. -/
def unitShiftThread (x : ℝ) : Topology.InverseLimit unitShiftSeq :=
  ⟨fun n ↦ x - (n : ℝ), fun n ↦ by dsimp [unitShiftSeq]; push_cast; ring⟩

/-- Definitional equality for `Flow.unitShiftThread`. -/
lemma unitShiftThread_def (x : ℝ) :
    unitShiftThread x =
      ⟨fun n ↦ x - (n : ℝ), fun n ↦ by dsimp [unitShiftSeq]; push_cast; ring⟩ := rfl

/-- Coordinate evaluation of `Flow.unitShiftThread`. -/
@[simp, grind =]
lemma unitShiftThread_apply (x : ℝ) (n : ℕ) :
    unitShiftThread x n = x - (n : ℝ) := rfl

/-- The sequential inverse limit `Topology.InverseLimit unitShiftSeq` is nontrivial, witnessed by
the distinct coherent threads `unitShiftThread 0` and `unitShiftThread 1`. -/
scoped instance instNontrivialInverseLimitUnitShiftSeq :
    Nontrivial (Topology.InverseLimit unitShiftSeq) := by
  refine ⟨unitShiftThread 0, unitShiftThread 1, fun h ↦ ?_⟩
  have h0 : unitShiftThread 0 0 = unitShiftThread 1 0 := congrArg (fun z ↦ z 0) h
  norm_num at h0

/-- The coordinatewise inverse-limit translation flow on `Topology.InverseLimit unitShiftSeq` has
empty stationary set (`stationarySet = ∅`). -/
theorem stationarySet_inverseLimit_unitShiftSeq_eq_empty :
    (Topology.InverseLimit.flow
      isFlowEquivariant_unitShiftSeq_realAddFlow).stationarySet = ∅ := by
  ext x
  simp only [mem_stationarySet_iff, mem_empty_iff_false, iff_false]
  intro h
  have h0 : (Topology.InverseLimit.flow
      isFlowEquivariant_unitShiftSeq_realAddFlow) 1 x 0 = x 0 :=
    congrArg (fun z ↦ z 0) (h 1)
  simp only [Topology.InverseLimit.flow_apply_coe, realAddFlow_apply] at h0
  linarith

/-- The family of exponential scaling flows $\widehat{\varphi}^{(n)}_t(x) = e^t x$ is not
bonding-equivariant on `Flow.unitShiftSeq`. -/
theorem not_isFlowEquivariant_unitShiftSeq_expScalingFlow :
    ¬ unitShiftSeq.IsFlowEquivariant (fun _ ↦ expScalingFlow) := by
  intro h
  have h0 := h 0 1 0
  dsimp [unitShiftSeq] at h0
  rw [mul_zero, zero_add, mul_one] at h0
  exact one_ne_zero (Real.exp_injective (h0.symm.trans Real.exp_zero.symm))

end Witnesses

end Flow
