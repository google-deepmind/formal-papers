module

public import PaperLib.Dynamics.Semigroup.OmegaLimit

import PaperLib.Dynamics.Semigroup.GlobalAttractor

/-!
# Connectedness of Omega-Limit Sets, Subset Semiflows, and Eventual Invariant Cores

This module develops connectedness criteria for $\omega$-limit sets and compact global attractors,
continuous semiflows on subsets (`Dynamics.Semigroup.IsSemiflowOn`), restricted subspace semigroups
(`Dynamics.Semigroup.restrictSemigroup`), the forward-invariant eventual core reduction
(`Dynamics.Semigroup.eventualInvariantCore`) on eventually self-absorbing closed subsets, and
compact global attractors relative to a subset (`Dynamics.Semigroup.IsCompactGlobalAttractorOn`):
1. Connectedness of tail orbits (`Dynamics.Semigroup.isConnected_tailOrbit_of_continuousOn`),
   connectedness of compact sets from connected outer approximations
   (`Dynamics.Semigroup.isConnected_of_isCompact_of_forall_exists_isConnected`), connectedness of
   strictly invariant uniformly attracting compact subsets
   (`Dynamics.Semigroup.isConnected_of_isStrictlyInvariant_of_uniformlyAttracts`), connectedness of
   $\omega(B)$ under a single continuous forward trajectory
   (`Dynamics.Semigroup.isConnected_omegaLimit_of_continuousOn_time`), and connectedness of compact
   global attractors on real seminormed spaces
   (`Dynamics.Semigroup.IsCompactGlobalAttractor.isConnected`).
2. Restricted subspace semigroups `Dynamics.Semigroup.restrictSemigroup` on forward-invariant
   subsets, continuous semiflows `Dynamics.Semigroup.IsSemiflowOn` on subsets of topological
   spaces, and the closed tail-orbit eventual invariant core
   `Dynamics.Semigroup.eventualInvariantCore` ($C_{t_0}(X) = \overline{\bigcup_{t \ge t_0} S_t(X)}$)
   together with its forward invariance, subspace semigroup continuity, and $\omega$-limit
   preservation $\omega(X) = \omega(C_{t_0}(X)) = \iota(\omega_{S_C}(C_{t_0}(X)))$.
3. Compact global attractors relative to a subset (`Dynamics.Semigroup.IsCompactGlobalAttractorOn`),
   their maximality among strictly invariant subsets, uniqueness, nonemptiness, connectedness, and
   identification of $\omega(X)$ as the unique relative compact global attractor whenever the
   restricted semigroup on `Dynamics.Semigroup.eventualInvariantCore` is asymptotically smooth
   (`Dynamics.Semigroup.isCompactGlobalAttractorOn_omegaLimit_of_eventualInvariantCore`), together
   with concrete witnesses and `[Nontrivial]` counterexamples for
   `PaperLib.Dynamics.Semigroup.expContractionFlow`.

## Main declarations

- `Dynamics.Semigroup.isConnected_of_isCompact_of_forall_exists_isConnected`,
  `Dynamics.Semigroup.isConnected_of_isStrictlyInvariant_of_uniformlyAttracts`,
  `Dynamics.Semigroup.isConnected_tailOrbit_of_continuousOn`,
  `Dynamics.Semigroup.isConnected_omegaLimit_of_continuousOn_time`,
  `Dynamics.Semigroup.IsCompactGlobalAttractor.isConnected`: connectedness of tail orbits,
  $\omega$-limit sets, and compact global attractors.
- `Dynamics.Semigroup.restrictSemigroup`, `Dynamics.Semigroup.IsSemiflowOn`,
  `Dynamics.Semigroup.eventualInvariantCore`, `Dynamics.Semigroup.IsCompactGlobalAttractorOn`:
  restricted subspace semigroups, subset semiflows, forward-invariant eventual core, and relative
  compact global attractors.
- `Dynamics.Semigroup.isForwardInvariant_eventualInvariantCore_of_isSemiflowOn`,
  `Dynamics.Semigroup.isContinuousSemigroup_restrictSemigroup`,
  `Dynamics.Semigroup.omegaLimit_eventualInvariantCore_of_isSemiflowOn`,
  `Dynamics.Semigroup.image_val_omegaLimit_restrictSemigroup`: forward invariance, subspace
  semigroup continuity, and $\omega$-limit preservation on the eventual invariant core.
- `Dynamics.Semigroup.isCompactGlobalAttractorOn_omegaLimit_of_eventualInvariantCore`,
  `Dynamics.Semigroup.isConnected_omegaLimit_of_eventualInvariantCore`: existence, uniqueness, and
  connectedness of $\omega(X)$ as the compact global attractor relative to $X$ from asymptotic
  smoothness on the eventual invariant core.
- `Dynamics.Semigroup.isSemiflowOn_closedBall_expContractionFlow`,
  `Dynamics.Semigroup.not_isSemiflowOn_const_zero_closedBall`,
  `Dynamics.Semigroup.isCompactGlobalAttractorOn_singleton_zero_expContractionFlow`,
  `Dynamics.Semigroup.not_isCompactGlobalAttractorOn_singleton_zero_expContractionFlow_zero`:
  concrete semiflow and relative global attractor witnesses and counterexamples.

## References

* Dirk Hennig, Nikos I. Karachalios, *Dynamics of nonlocal and local discrete Ginzburg-Landau
  equations: global attractors and their congruence*, arXiv:2104.00338 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Restricted semigroups on forward-invariant subsets -/

section RestrictSemigroup

open Set

variable {α : Type*}

/-- The restriction of a family $S : \mathbb{R} \to \alpha \to \alpha$ to a forward-invariant
subset $C \subseteq \alpha$, acting as $z \mapsto S_t(z)$ for $t \ge 0$ and the identity for
$t < 0$. -/
noncomputable def restrictSemigroup (S : ℝ → α → α) (C : Set α)
    (hC : IsForwardInvariant S C) (t : ℝ) (z : C) : C :=
  if ht : 0 ≤ t then ⟨S t z.val, hC ht z.property⟩ else z

/-- Pointwise definitional equality for `Dynamics.Semigroup.restrictSemigroup`. -/
lemma restrictSemigroup_def (S : ℝ → α → α) (C : Set α)
    (hC : IsForwardInvariant S C) (t : ℝ) (z : C) :
    restrictSemigroup S C hC t z = if ht : 0 ≤ t then ⟨S t z.val, hC ht z.property⟩ else z :=
  rfl

/-- For $t \ge 0$, the coercion to $\alpha$ of `restrictSemigroup S C hC t z` equals $S_t(z)$. -/
@[simp, grind =]
lemma coe_restrictSemigroup_of_nonneg (S : ℝ → α → α) (C : Set α)
    (hC : IsForwardInvariant S C) {t : ℝ} (ht : 0 ≤ t) (z : C) :
    (restrictSemigroup S C hC t z : α) = S t z.val := by
  simp [restrictSemigroup_def, ht]

/-- For $t < 0$, `restrictSemigroup S C hC t` acts as the identity on $C$. -/
@[simp, grind =]
lemma restrictSemigroup_of_neg (S : ℝ → α → α) (C : Set α)
    (hC : IsForwardInvariant S C) {t : ℝ} (ht : t < 0) (z : C) :
    restrictSemigroup S C hC t z = z := by
  simp [restrictSemigroup_def, not_le.mpr ht]

/-- For $t \ge 0$ and any $W \subseteq C$, the ambient image of `restrictSemigroup S C hC t '' W`
coincides with $S_t(\iota(W))$. -/
lemma image_val_restrictSemigroup_of_nonneg (S : ℝ → α → α) (C : Set α)
    (hC : IsForwardInvariant S C) {t : ℝ} (ht : 0 ≤ t) (W : Set C) :
    Subtype.val '' (restrictSemigroup S C hC t '' W) = S t '' (Subtype.val '' W) := by
  ext y
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    rw [coe_restrictSemigroup_of_nonneg S C hC ht z]
    exact ⟨z.val, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨restrictSemigroup S C hC t z, ⟨z, hz, rfl⟩, coe_restrictSemigroup_of_nonneg S C hC ht z⟩

end RestrictSemigroup

/-! ### Subset semiflows, eventual invariant cores, and connected tail orbits -/

section TopologicalEventualSemiflow

open Set Filter

variable {E : Type*} [TopologicalSpace E]

/-- A family $S : \mathbb{R} \to E \to E$ acts as a continuous semiflow on $X \subseteq E$ if
$S_0(x) = x$ on $X$, $S_{t + s}(x) = S_t(S_s(x))$ for all $t, s \ge 0$ and $x \in X$, and $S_t$ is
continuous on $X$ for all $t \ge 0$. -/
def IsSemiflowOn (S : ℝ → E → E) (X : Set E) : Prop :=
  (∀ x ∈ X, S 0 x = x) ∧ (∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x ∈ X, S (t + s) x = S t (S s x)) ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ContinuousOn (S t) X

/-- Unfolding equivalence for `Dynamics.Semigroup.IsSemiflowOn`. -/
@[simp, grind =]
lemma isSemiflowOn_iff {S : ℝ → E → E} {X : Set E} :
    IsSemiflowOn S X ↔ (∀ x ∈ X, S 0 x = x) ∧
      (∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x ∈ X, S (t + s) x = S t (S s x)) ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ContinuousOn (S t) X :=
  Iff.rfl

/-- For a semiflow $S$ on $X$, $S_0(x) = x$ for every $x \in X$. -/
lemma IsSemiflowOn.map_zero {S : ℝ → E → E} {X : Set E} (hS : IsSemiflowOn S X) {x : E}
    (hx : x ∈ X) : S 0 x = x :=
  hS.1 x hx

/-- For a semiflow $S$ on $X$, $S_{t + s}(x) = S_t(S_s(x))$ for all $t, s \ge 0$ and $x \in X$. -/
lemma IsSemiflowOn.map_add {S : ℝ → E → E} {X : Set E} (hS : IsSemiflowOn S X) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) {x : E} (hx : x ∈ X) : S (t + s) x = S t (S s x) :=
  hS.2.1 ht hs x hx

/-- For a semiflow $S$ on $X$, the map $S_t$ is continuous on $X$ for every $t \ge 0$. -/
lemma IsSemiflowOn.continuousOn {S : ℝ → E → E} {X : Set E} (hS : IsSemiflowOn S X) {t : ℝ}
    (ht : 0 ≤ t) : ContinuousOn (S t) X :=
  hS.2.2 ht

/-- If $S$ is a continuous semiflow on $X$ and $Y \subseteq X$, then $S$ is a continuous semiflow
on $Y$. -/
lemma IsSemiflowOn.mono {S : ℝ → E → E} {X Y : Set E} (hS : IsSemiflowOn S X) (hYX : Y ⊆ X) :
    IsSemiflowOn S Y :=
  ⟨fun _ hx ↦ hS.map_zero (hYX hx), fun _ _ ht hs _ hx ↦ hS.map_add ht hs (hYX hx),
    fun _ ht ↦ (hS.continuousOn ht).mono hYX⟩

/-- Every global continuous semigroup on $E$ restricts to a continuous semiflow on any subset
$X \subseteq E$. -/
lemma IsContinuousSemigroup.isSemiflowOn {S : ℝ → E → E} (hS : IsContinuousSemigroup S)
    (X : Set E) : IsSemiflowOn S X :=
  ⟨fun x _ ↦ hS.map_zero x, fun _ _ ht hs x _ ↦ hS.map_add ht hs x,
    fun _ ht ↦ (hS.continuous_map ht).continuousOn⟩

/-- The forward-invariant eventual core $\overline{\bigcup_{t \ge t_0} S_t(X)}$ of an eventually
self-absorbing subset $X \subseteq E$ at time $t_0 \in \mathbb{R}$. -/
def eventualInvariantCore (S : ℝ → E → E) (X : Set E) (t₀ : ℝ) : Set E :=
  closure (⋃ t ≥ t₀, S t '' X)

/-- Definitional equality for `Dynamics.Semigroup.eventualInvariantCore`. -/
lemma eventualInvariantCore_def (S : ℝ → E → E) (X : Set E) (t₀ : ℝ) :
    eventualInvariantCore S X t₀ = closure (⋃ t ≥ t₀, S t '' X) :=
  rfl

/-- `Dynamics.Semigroup.eventualInvariantCore` coincides with the closure of the tail orbit
$\gamma_{t_0}^+(X)$. -/
lemma eventualInvariantCore_eq_closure_tailOrbit (S : ℝ → E → E) (X : Set E) (t₀ : ℝ) :
    eventualInvariantCore S X t₀ = closure (tailOrbit S X t₀) := by
  rw [eventualInvariantCore_def, tailOrbit_def]

/-- The eventual invariant core of the empty set is empty. -/
@[simp, grind =]
lemma eventualInvariantCore_empty (S : ℝ → E → E) (t₀ : ℝ) :
    eventualInvariantCore S (∅ : Set E) t₀ = ∅ := by
  rw [eventualInvariantCore_eq_closure_tailOrbit, tailOrbit_empty, closure_empty]

/-- The eventual invariant core `Dynamics.Semigroup.eventualInvariantCore` is closed. -/
lemma isClosed_eventualInvariantCore (S : ℝ → E → E) (X : Set E) (t₀ : ℝ) :
    IsClosed (eventualInvariantCore S X t₀) := by
  rw [eventualInvariantCore_def]
  exact isClosed_closure

/-- If $X$ is closed and $S_t(X) \subseteq X$ for $t \ge t_0$, then the eventual invariant core
`Dynamics.Semigroup.eventualInvariantCore` is contained in $X$. -/
lemma eventualInvariantCore_subset {S : ℝ → E → E} {X : Set E} {t₀ : ℝ} (hX_closed : IsClosed X)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) : eventualInvariantCore S X t₀ ⊆ X := by
  rw [eventualInvariantCore_def]
  exact closure_minimal (iUnion₂_subset fun _ ht ↦ mapsTo_iff_image_subset.mp (h_abs ht)) hX_closed

/-- If $X$ is nonempty, then `Dynamics.Semigroup.eventualInvariantCore` is nonempty. -/
lemma nonempty_eventualInvariantCore {S : ℝ → E → E} {X : Set E} (hX_ne : X.Nonempty) (t₀ : ℝ) :
    (eventualInvariantCore S X t₀).Nonempty := by
  rcases hX_ne with ⟨x, hx⟩
  rw [eventualInvariantCore_eq_closure_tailOrbit]
  exact ⟨S t₀ x, subset_closure (mem_tailOrbit_iff.mpr ⟨t₀, le_rfl, x, hx, rfl⟩)⟩

/-- If $S$ is a semiflow on a closed subset $X \subseteq E$ and $S_t(X) \subseteq X$ for all
$t \ge t_0$ ($t_0 \ge 0$), then `Dynamics.Semigroup.eventualInvariantCore` is forward invariant for
all $t \ge 0$. -/
theorem isForwardInvariant_eventualInvariantCore_of_isSemiflowOn {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) :
    IsForwardInvariant S (eventualInvariantCore S X t₀) := by
  intro t ht z hz
  have hU_sub : tailOrbit S X t₀ ⊆ X := fun y hy ↦ by
    rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
    exact h_abs hτ hx
  have hSU : S t '' tailOrbit S X t₀ ⊆ tailOrbit S X t₀ := by
    rintro w ⟨y, hy, rfl⟩
    rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
    exact mem_tailOrbit_iff.mpr ⟨t + τ, by linarith, x, hx, hS.map_add ht (ht₀.trans hτ) hx⟩
  have hzX : z ∈ X := eventualInvariantCore_subset hX_closed h_abs hz
  rw [eventualInvariantCore_eq_closure_tailOrbit] at hz ⊢
  exact closure_mono hSU (((hS.continuousOn ht) z hzX).mono hU_sub |>.mem_closure_image hz)

/-- Under a global continuous semigroup $S$, if $X$ is closed and $S_t(X) \subseteq X$ for all
$t \ge t_0$ ($t_0 \ge 0$), then `Dynamics.Semigroup.eventualInvariantCore` is forward invariant. -/
theorem isForwardInvariant_eventualInvariantCore {S : ℝ → E → E} (hS : IsContinuousSemigroup S)
    {X : Set E} (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) :
    IsForwardInvariant S (eventualInvariantCore S X t₀) :=
  isForwardInvariant_eventualInvariantCore_of_isSemiflowOn
    (IsContinuousSemigroup.isSemiflowOn hS X) hX_closed ht₀ h_abs

/-- If $S$ is a semiflow on a forward-invariant subset $C \subseteq E$, then
`Dynamics.Semigroup.restrictSemigroup` is a continuous semigroup on the subtype $C$. -/
theorem isContinuousSemigroup_restrictSemigroup {S : ℝ → E → E} {C : Set E}
    (hS : IsSemiflowOn S C) (hC : IsForwardInvariant S C) :
    IsContinuousSemigroup (restrictSemigroup S C hC) := by
  rw [isContinuousSemigroup_iff]
  refine ⟨fun z ↦ Subtype.ext (by rw [coe_restrictSemigroup_of_nonneg S C hC le_rfl z,
      hS.map_zero z.property]),
    fun t s ht hs z ↦ Subtype.ext (by
      rw [coe_restrictSemigroup_of_nonneg S C hC (add_nonneg ht hs) z,
        coe_restrictSemigroup_of_nonneg S C hC ht, coe_restrictSemigroup_of_nonneg S C hC hs,
        hS.map_add ht hs z.property]),
    fun t ht ↦ ?_⟩
  have h_eq : restrictSemigroup S C hC t = fun z : C ↦ ⟨S t z.val, hC ht z.property⟩ :=
    funext fun z ↦ Subtype.ext (coe_restrictSemigroup_of_nonneg S C hC ht z)
  rw [h_eq]
  exact ((hS.continuousOn ht).comp_continuous continuous_subtypeVal Subtype.prop).subtype_mk
    (fun z ↦ hC ht z.property)

/-- For a semiflow $S$ on a closed set $X$ with $S_t(X) \subseteq X$ for $t \ge t_0$ ($t_0 \ge 0$),
the $\omega$-limit set of $X$ equals that of `Dynamics.Semigroup.eventualInvariantCore`. -/
theorem omegaLimit_eventualInvariantCore_of_isSemiflowOn {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) :
    omegaLimit atTop S X = omegaLimit atTop S (eventualInvariantCore S X t₀) := by
  refine Subset.antisymm ?_
    (omegaLimit_mono_right atTop S (eventualInvariantCore_subset hX_closed h_abs))
  intro a ha
  rw [omegaLimit_atTop_eq_biInter_tailOrbit, mem_iInter₂] at ha ⊢
  intro t ht
  refine closure_mono ?_ (ha (t + t₀) (add_nonneg ht ht₀))
  intro y hy
  rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  have hts : t₀ ≤ τ - t := by linarith
  have h_add : S τ x = S t (S (τ - t) x) := by
    rw [← hS.map_add ht (ht₀.trans hts) hx, add_sub_cancel]
  have hxC : S (τ - t) x ∈ eventualInvariantCore S X t₀ := by
    rw [eventualInvariantCore_eq_closure_tailOrbit]
    exact subset_closure (mem_tailOrbit_iff.mpr ⟨τ - t, hts, x, hx, rfl⟩)
  rw [h_add]
  exact mem_tailOrbit_iff.mpr ⟨t, le_rfl, S (τ - t) x, hxC, rfl⟩

/-- For a global continuous semigroup $S$ and closed $X$ with $S_t(X) \subseteq X$ for $t \ge t_0$
($t_0 \ge 0$), $\omega(X)$ equals the $\omega$-limit set of
`Dynamics.Semigroup.eventualInvariantCore`. -/
theorem omegaLimit_eventualInvariantCore {S : ℝ → E → E} (hS : IsContinuousSemigroup S)
    {X : Set E} (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) :
    omegaLimit atTop S X = omegaLimit atTop S (eventualInvariantCore S X t₀) :=
  omegaLimit_eventualInvariantCore_of_isSemiflowOn
    (IsContinuousSemigroup.isSemiflowOn hS X) hX_closed ht₀ h_abs

/-- For $t_0 \ge 0$, $\omega(X)$ is contained in `Dynamics.Semigroup.eventualInvariantCore`. -/
lemma omegaLimit_subset_eventualInvariantCore {S : ℝ → E → E} {X : Set E} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    omegaLimit atTop S X ⊆ eventualInvariantCore S X t₀ := by
  rw [eventualInvariantCore_eq_closure_tailOrbit]
  exact omegaLimit_subset_closure_tailOrbit S X ht₀

/-- If $X$ is closed and $S_t(X) \subseteq X$ for $t \ge t_0$ ($t_0 \ge 0$), then
$\omega(X) \subseteq X$. -/
lemma omegaLimit_subset_of_eventually_mapsTo {S : ℝ → E → E} {X : Set E} (hX_closed : IsClosed X)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) :
    omegaLimit atTop S X ⊆ X :=
  (omegaLimit_subset_eventualInvariantCore ht₀).trans (eventualInvariantCore_subset hX_closed h_abs)

/-- For a closed forward-invariant subset $C \subseteq E$, the subspace inclusion maps the
$\omega$-limit set of `Dynamics.Semigroup.restrictSemigroup` onto $\omega(C)$. -/
lemma image_val_omegaLimit_restrictSemigroup {S : ℝ → E → E} {C : Set E}
    (hC_closed : IsClosed C) (hC_inv : IsForwardInvariant S C) :
    Subtype.val '' omegaLimit atTop (restrictSemigroup S C hC_inv) univ = omegaLimit atTop S C := by
  have h_tail : ∀ {t : ℝ}, 0 ≤ t →
      Subtype.val '' tailOrbit (restrictSemigroup S C hC_inv) univ t = tailOrbit S C t := by
    intro t ht
    ext y
    simp only [mem_image, mem_tailOrbit_iff, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, haC, ⟨τ, hτ, b, hbC, h_eq⟩, rfl⟩
      have h_val : (restrictSemigroup S C hC_inv τ ⟨b, hbC⟩ : E) = a := congr_arg Subtype.val h_eq
      rw [coe_restrictSemigroup_of_nonneg S C hC_inv (ht.trans hτ)] at h_val
      exact ⟨τ, hτ, b, hbC, h_val⟩
    · rintro ⟨τ, hτ, b, hbC, rfl⟩
      exact ⟨S τ b, hC_inv (ht.trans hτ) hbC, ⟨τ, hτ, b, hbC,
        Subtype.ext (coe_restrictSemigroup_of_nonneg S C hC_inv (ht.trans hτ) ⟨b, hbC⟩)⟩, rfl⟩
  have h_clos : ∀ W : Set C, Subtype.val '' closure W = closure (Subtype.val '' W) := fun W ↦ by
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hz
    · intro ha
      refine ⟨⟨a, closure_minimal (Subtype.coe_image_subset C W) hC_closed ha⟩, ?_, rfl⟩
      rwa [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  ext a
  rw [omegaLimit_atTop_eq_biInter_tailOrbit, omegaLimit_atTop_eq_biInter_tailOrbit]
  simp only [mem_image, mem_iInter, Subtype.exists]
  constructor
  · rintro ⟨x, hxC, h_mem, rfl⟩ t ht
    have hx_img : x ∈ Subtype.val '' closure (tailOrbit (restrictSemigroup S C hC_inv) univ t) :=
      ⟨⟨x, hxC⟩, h_mem t ht, rfl⟩
    rwa [h_clos, h_tail ht] at hx_img
  · intro h_mem
    have haC : a ∈ C := closure_minimal
      (tailOrbit_zero_subset_of_isForwardInvariant hC_inv) hC_closed (h_mem 0 le_rfl)
    refine ⟨a, haC, fun t ht ↦ ?_, rfl⟩
    have ha_img : a ∈ Subtype.val '' closure (tailOrbit (restrictSemigroup S C hC_inv) univ t) := by
      rw [h_clos, h_tail ht]
      exact h_mem t ht
    rcases ha_img with ⟨z, hz, hza⟩
    exact (Subtype.ext hza : z = ⟨a, haC⟩) ▸ hz

/-- If $B \subseteq E$ is connected, $S_\tau$ is continuous on $B$ for $\tau \ge t$, and some
$x_0 \in B$ has a continuous trajectory on $[t, \infty)$, then the tail orbit $\gamma_t^+(B)$ is
connected. -/
lemma isConnected_tailOrbit_of_continuousOn {S : ℝ → E → E} {B : Set E} {t : ℝ}
    (hB_conn : IsConnected B) (h_cont : ∀ ⦃τ : ℝ⦄, t ≤ τ → ContinuousOn (S τ) B)
    {x₀ : E} (hx₀ : x₀ ∈ B) (h_time : ContinuousOn (fun τ ↦ S τ x₀) (Ici t)) :
    IsConnected (tailOrbit S B t) := by
  let Γ : Set E := (fun τ ↦ S τ x₀) '' Ici t
  have hΓ_conn : IsConnected Γ := isConnected_Ici.image _ h_time
  refine ⟨⟨S t x₀, mem_tailOrbit_iff.mpr ⟨t, le_rfl, x₀, hx₀, rfl⟩⟩,
    fun u v hu hv huv ⟨y₁, hy₁, hy₁u⟩ ⟨y₂, hy₂, hy₂v⟩ ↦ ?_⟩
  rcases mem_tailOrbit_iff.mp hy₁ with ⟨τ₁, hτ₁, x₁, hx₁, rfl⟩
  rcases mem_tailOrbit_iff.mp hy₂ with ⟨τ₂, hτ₂, x₂, hx₂, rfl⟩
  have hΓ_sub : Γ ⊆ u ∪ v := by
    rintro w ⟨τ, hτ, rfl⟩
    exact huv (mem_tailOrbit_iff.mpr ⟨τ, hτ, x₀, hx₀, rfl⟩)
  have hB₁_sub : S τ₁ '' B ⊆ u ∪ v := by
    rintro w ⟨x, hx, rfl⟩
    exact huv (mem_tailOrbit_iff.mpr ⟨τ₁, hτ₁, x, hx, rfl⟩)
  have hB₂_sub : S τ₂ '' B ⊆ u ∪ v := by
    rintro w ⟨x, hx, rfl⟩
    exact huv (mem_tailOrbit_iff.mpr ⟨τ₂, hτ₂, x, hx, rfl⟩)
  by_cases h₁ : S τ₁ x₀ ∈ v
  · rcases (hB_conn.image _ (h_cont hτ₁)).isPreconnected u v hu hv hB₁_sub
      ⟨S τ₁ x₁, ⟨x₁, hx₁, rfl⟩, hy₁u⟩ ⟨S τ₁ x₀, ⟨x₀, hx₀, rfl⟩, h₁⟩ with ⟨w, ⟨x, hx, rfl⟩, hpu⟩
    exact ⟨S τ₁ x, mem_tailOrbit_iff.mpr ⟨τ₁, hτ₁, x, hx, rfl⟩, hpu⟩
  · have h₁u : S τ₁ x₀ ∈ u := (hB₁_sub ⟨x₀, hx₀, rfl⟩).resolve_right h₁
    by_cases h₂ : S τ₂ x₀ ∈ u
    · rcases (hB_conn.image _ (h_cont hτ₂)).isPreconnected u v hu hv hB₂_sub
        ⟨S τ₂ x₀, ⟨x₀, hx₀, rfl⟩, h₂⟩ ⟨S τ₂ x₂, ⟨x₂, hx₂, rfl⟩, hy₂v⟩ with ⟨w, ⟨x, hx, rfl⟩, hpu⟩
      exact ⟨S τ₂ x, mem_tailOrbit_iff.mpr ⟨τ₂, hτ₂, x, hx, rfl⟩, hpu⟩
    · have h₂v : S τ₂ x₀ ∈ v := (hB₂_sub ⟨x₀, hx₀, rfl⟩).resolve_left h₂
      rcases hΓ_conn.isPreconnected u v hu hv hΓ_sub ⟨S τ₁ x₀, ⟨τ₁, hτ₁, rfl⟩, h₁u⟩
        ⟨S τ₂ x₀, ⟨τ₂, hτ₂, rfl⟩, h₂v⟩ with ⟨w, ⟨τ, hτ, rfl⟩, hpu⟩
      exact ⟨S τ x₀, mem_tailOrbit_iff.mpr ⟨τ, hτ, x₀, hx₀, rfl⟩, hpu⟩

end TopologicalEventualSemiflow

/-! ### Connectedness of $\omega$-limit sets and relative compact global attractors -/

section PseudoMetricConnectedAttractor

open Set Filter Bornology

variable {E : Type*} [PseudoMetricSpace E]

/-- Let $A$ be a nonempty compact subset of a pseudometric space $E$. If for every
$\varepsilon > 0$ there exists a connected subset $C \subseteq E$ such that
$A \subseteq \overline{C}$ and every point of $C$ lies within distance $\varepsilon$ of $A$, then
$A$ is connected. -/
theorem isConnected_of_isCompact_of_forall_exists_isConnected {A : Set E} (hA_ne : A.Nonempty)
    (hA_comp : IsCompact A) (h_approx : ∀ ε > 0, ∃ C : Set E, IsConnected C ∧ A ⊆ closure C ∧
      ∀ y ∈ C, ∃ a ∈ A, dist y a < ε) : IsConnected A := by
  refine ⟨hA_ne, fun u v hu hv huv ⟨a₁, ha₁A, ha₁u⟩ ⟨a₂, ha₂A, ha₂v⟩ ↦ ?_⟩
  by_contra h_disj
  rw [not_nonempty_iff_eq_empty] at h_disj
  let K₁ : Set E := A \ v
  let K₂ : Set E := A \ u
  have ha₁K₁ : a₁ ∈ K₁ :=
    ⟨ha₁A, fun hv₁ ↦ eq_empty_iff_forall_notMem.mp h_disj a₁ ⟨ha₁A, ha₁u, hv₁⟩⟩
  have ha₂K₂ : a₂ ∈ K₂ :=
    ⟨ha₂A, fun hu₂ ↦ eq_empty_iff_forall_notMem.mp h_disj a₂ ⟨ha₂A, hu₂, ha₂v⟩⟩
  have hA_union : A ⊆ K₁ ∪ K₂ := fun a ha ↦ (huv ha).imp
    (fun hau ↦ ⟨ha, fun hav' ↦ eq_empty_iff_forall_notMem.mp h_disj a ⟨ha, hau, hav'⟩⟩)
    (fun hav ↦ ⟨ha, fun hau' ↦ eq_empty_iff_forall_notMem.mp h_disj a ⟨ha, hau', hav⟩⟩)
  choose rad hrad_pos hrad_sub using fun x : K₁ ↦
    Metric.isOpen_iff.mp hu x.val ((huv x.property.1).resolve_right x.property.2)
  have h_cov : K₁ ⊆ ⋃ x : K₁, Metric.ball x.val (rad x / 2) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrad_pos ⟨x, hx⟩))⟩
  rcases (hA_comp.diff hv).elim_finite_subcover (fun x : K₁ ↦ Metric.ball x.val (rad x / 2))
      (fun _ ↦ Metric.isOpen_ball) h_cov with ⟨F, hF_cov⟩
  have hF_ne : F.Nonempty := by
    rcases mem_iUnion₂.mp (hF_cov ha₁K₁) with ⟨x, hxF, -⟩
    exact ⟨x, hxF⟩
  let δ : ℝ := F.inf' hF_ne (fun x ↦ rad x / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦ half_pos (hrad_pos x)
  have h_sep : ∀ z ∈ K₁, ∀ y ∈ K₂, δ < dist z y := fun z hz y hy ↦ by
    rcases mem_iUnion₂.mp (hF_cov hz) with ⟨x, hxF, hzx⟩
    have hy_not : y ∉ Metric.ball x.val (rad x) := fun hyb ↦ hy.2 (hrad_sub x hyb)
    rw [Metric.mem_ball, dist_comm, not_lt] at hy_not
    rw [Metric.mem_ball, dist_comm] at hzx
    linarith [Finset.inf'_le (f := fun x : K₁ ↦ rad x / 2) hxF, dist_triangle x.val z y]
  let U₁ : Set E := ⋃ z ∈ K₁, Metric.ball z (δ / 2)
  let U₂ : Set E := ⋃ y ∈ K₂, Metric.ball y (δ / 2)
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU_disj : U₁ ∩ U₂ = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hp₁ hp₂
    rcases mem_iUnion₂.mp hp₁ with ⟨z, hz, hpz⟩
    rcases mem_iUnion₂.mp hp₂ with ⟨y, hy, hpy⟩
    rw [Metric.mem_ball, dist_comm] at hpz
    rw [Metric.mem_ball] at hpy
    linarith [h_sep z hz y hy, dist_triangle z p y]
  rcases h_approx (δ / 2) (half_pos hδ_pos) with ⟨C, hC_conn, hAC, hC_dist⟩
  have hC_sub : C ⊆ U₁ ∪ U₂ := fun w hw ↦ by
    rcases hC_dist w hw with ⟨a, haA, hwa⟩
    exact (hA_union haA).imp (fun h ↦ mem_biUnion h hwa) (fun h ↦ mem_biUnion h hwa)
  have hCU₁ : (C ∩ U₁).Nonempty := by
    rcases mem_closure_iff.mp (hAC ha₁A) U₁ hU₁_open
      (mem_biUnion ha₁K₁ (Metric.mem_ball_self (half_pos hδ_pos))) with ⟨p, hpU₁, hpC⟩
    exact ⟨p, hpC, hpU₁⟩
  have hCU₂ : (C ∩ U₂).Nonempty := by
    rcases mem_closure_iff.mp (hAC ha₂A) U₂ hU₂_open
      (mem_biUnion ha₂K₂ (Metric.mem_ball_self (half_pos hδ_pos))) with ⟨p, hpU₂, hpC⟩
    exact ⟨p, hpC, hpU₂⟩
  rcases hC_conn.isPreconnected U₁ U₂ hU₁_open hU₂_open hC_sub hCU₁ hCU₂ with ⟨p, -, hpU⟩
  rw [hU_disj] at hpU
  exact hpU

/-- If $B \subseteq E$ is connected, $A \subseteq B$ is compact and strictly invariant under $S$,
$S_t$ is eventually continuous on $B$ as $t \to +\infty$, and $A$ uniformly attracts $B$, then $A$
is connected. -/
theorem isConnected_of_isStrictlyInvariant_of_uniformlyAttracts {S : ℝ → E → E} {A B : Set E}
    (hB_conn : IsConnected B) (hAB : A ⊆ B) (h_cont : ∀ᶠ t in atTop, ContinuousOn (S t) B)
    (hA_comp : IsCompact A) (hA_inv : IsStrictlyInvariant S A)
    (hA_attr : UniformlyAttracts S A B) : IsConnected A := by
  refine isConnected_of_isCompact_of_forall_exists_isConnected
    (hA_attr.nonempty_of_nonempty hB_conn.nonempty) hA_comp fun ε hε ↦ ?_
  have hev := (ENNReal.tendsto_nhds_zero.mp (uniformlyAttracts_iff.mp hA_attr))
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  rcases ((eventually_ge_atTop (0 : ℝ)).and (h_cont.and hev)).exists with ⟨t, ht0, ht_cont, ht_d⟩
  have h_lt := ht_d.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  exact ⟨S t '' B, hB_conn.image (S t) ht_cont,
    ((isStrictlyInvariant_iff.mp hA_inv ht0).symm.subset.trans (image_mono hAB)).trans
      subset_closure,
    fun _ hy ↦ Metric.exists_dist_lt_of_hausdorffESemidist_lt h_lt hy⟩

/-- Let $B \subseteq E$ be a connected subset of a pseudometric space $E$. If $S_t$ is continuous
on $B$ for each $t \ge 0$, at least one point $x_0 \in B$ has a continuous forward trajectory on
$[0, \infty)$, and $\omega(B)$ is compact and uniformly attracts $B$, then $\omega(B)$ is
connected. -/
theorem isConnected_omegaLimit_of_continuousOn_time {S : ℝ → E → E} {B : Set E}
    (hB_conn : IsConnected B) (h_cont : ∀ ⦃t : ℝ⦄, 0 ≤ t → ContinuousOn (S t) B)
    (h_time : ∃ x₀ ∈ B, ContinuousOn (fun t ↦ S t x₀) (Ici 0))
    (h_comp : IsCompact (omegaLimit atTop S B))
    (h_attr : UniformlyAttracts S (omegaLimit atTop S B) B) :
    IsConnected (omegaLimit atTop S B) := by
  rcases h_time with ⟨x₀, hx₀, hx₀_cont⟩
  refine isConnected_of_isCompact_of_forall_exists_isConnected
    (h_attr.nonempty_of_nonempty hB_conn.nonempty) h_comp fun ε hε ↦ ?_
  have hev := (ENNReal.tendsto_nhds_zero.mp (uniformlyAttracts_iff.mp h_attr))
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  rcases eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and hev) with ⟨T, hT⟩
  have hT0 : 0 ≤ T := (hT T le_rfl).1
  refine ⟨tailOrbit S B T,
    isConnected_tailOrbit_of_continuousOn hB_conn (fun τ hτ ↦ h_cont (hT0.trans hτ)) hx₀
      (hx₀_cont.mono (Ici_subset_Ici.mpr hT0)),
    omegaLimit_subset_closure_tailOrbit S B hT0, fun y hy ↦ ?_⟩
  rcases mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  exact Metric.exists_dist_lt_of_hausdorffESemidist_lt
    ((hT τ hτ).2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))) ⟨x, hx, rfl⟩

/-- If $(S_t, E)$ is a continuous semigroup admitting a compact global attractor $A$ contained in a
bounded connected subset $B \subseteq E$, then $A$ is connected. -/
theorem IsCompactGlobalAttractor.isConnected_of_exists_isBounded_isConnected {S : ℝ → E → E}
    {A : Set E} (hA : IsCompactGlobalAttractor S A) (hS : IsContinuousSemigroup S)
    (hB : ∃ B : Set E, IsBounded B ∧ IsConnected B ∧ A ⊆ B) : IsConnected A := by
  rcases hB with ⟨B, hB_bdd, hB_conn, hAB⟩
  refine isConnected_of_isStrictlyInvariant_of_uniformlyAttracts hB_conn hAB ?_ hA.isCompact
    hA.isStrictlyInvariant (hA.uniformlyAttracts hB_bdd)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hS.continuous_map ht).continuousOn

/-- If $X$ is bounded, closed, and satisfies $S_t(X) \subseteq X$ for $t \ge t_0$, then
`Dynamics.Semigroup.eventualInvariantCore` is bounded. -/
lemma isBounded_eventualInvariantCore {S : ℝ → E → E} {X : Set E} (hX_bdd : IsBounded X)
    (hX_closed : IsClosed X) {t₀ : ℝ} (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) :
    IsBounded (eventualInvariantCore S X t₀) :=
  hX_bdd.subset (eventualInvariantCore_subset hX_closed h_abs)

/-- A subset $A \subseteq E$ is a compact global attractor of $S$ relative to $X \subseteq E$ if
$A \subseteq X$, $A$ is compact, $A$ is strictly invariant under $S$, and $A$ uniformly attracts
$X$. -/
def IsCompactGlobalAttractorOn (S : ℝ → E → E) (X A : Set E) : Prop :=
  A ⊆ X ∧ IsCompact A ∧ IsStrictlyInvariant S A ∧ UniformlyAttracts S A X

/-- Unfolding equivalence for `Dynamics.Semigroup.IsCompactGlobalAttractorOn`. -/
@[simp, grind =]
lemma isCompactGlobalAttractorOn_iff {S : ℝ → E → E} {X A : Set E} :
    IsCompactGlobalAttractorOn S X A ↔
      A ⊆ X ∧ IsCompact A ∧ IsStrictlyInvariant S A ∧ UniformlyAttracts S A X :=
  Iff.rfl

/-- Every compact global attractor $A$ of $S$ relative to $X$ is contained in $X$. -/
lemma IsCompactGlobalAttractorOn.subset {S : ℝ → E → E} {X A : Set E}
    (hA : IsCompactGlobalAttractorOn S X A) : A ⊆ X :=
  hA.1

/-- Every compact global attractor $A$ of $S$ relative to $X$ is compact in $E$. -/
lemma IsCompactGlobalAttractorOn.isCompact {S : ℝ → E → E} {X A : Set E}
    (hA : IsCompactGlobalAttractorOn S X A) : IsCompact A :=
  hA.2.1

/-- Every compact global attractor $A$ of $S$ relative to $X$ is strictly invariant under $S$. -/
lemma IsCompactGlobalAttractorOn.isStrictlyInvariant {S : ℝ → E → E} {X A : Set E}
    (hA : IsCompactGlobalAttractorOn S X A) : IsStrictlyInvariant S A :=
  hA.2.2.1

/-- Every compact global attractor $A$ of $S$ relative to $X$ uniformly attracts $X$. -/
lemma IsCompactGlobalAttractorOn.uniformlyAttracts {S : ℝ → E → E} {X A : Set E}
    (hA : IsCompactGlobalAttractorOn S X A) : UniformlyAttracts S A X :=
  hA.2.2.2

/-- If $A$ is a compact global attractor of $S$ relative to $X$, then $A$ uniformly attracts every
subset $B \subseteq X$. -/
lemma IsCompactGlobalAttractorOn.uniformlyAttracts_of_subset {S : ℝ → E → E} {X A B : Set E}
    (hA : IsCompactGlobalAttractorOn S X A) (hBX : B ⊆ X) : UniformlyAttracts S A B :=
  hA.uniformlyAttracts.mono_right hBX

/-- If $A$ is a compact global attractor relative to a nonempty set $X$, then $A$ is nonempty. -/
lemma IsCompactGlobalAttractorOn.nonempty {S : ℝ → E → E} {X A : Set E}
    (hA : IsCompactGlobalAttractorOn S X A) (hX : X.Nonempty) : A.Nonempty :=
  hA.uniformlyAttracts.nonempty_of_nonempty hX

/-- If $A$ is a compact global attractor relative to a connected set $X$ and $S_t$ is eventually
continuous on $X$, then $A$ is connected. -/
lemma IsCompactGlobalAttractorOn.isConnected {S : ℝ → E → E} {X A : Set E}
    (hA : IsCompactGlobalAttractorOn S X A) (hX_conn : IsConnected X)
    (h_cont : ∀ᶠ t in atTop, ContinuousOn (S t) X) : IsConnected A :=
  isConnected_of_isStrictlyInvariant_of_uniformlyAttracts hX_conn hA.subset h_cont hA.isCompact
    hA.isStrictlyInvariant hA.uniformlyAttracts

end PseudoMetricConnectedAttractor

/-! ### Uniqueness and eventual-core attractor theorem on metric spaces -/

section MetricEventualSemiflow

open Set Filter Bornology

variable {E : Type*} [MetricSpace E]

/-- If $A$ is a compact global attractor of $S$ relative to $X$, then $A$ contains every strictly
invariant subset $M \subseteq X$. -/
lemma IsCompactGlobalAttractorOn.subset_of_isStrictlyInvariant {S : ℝ → E → E} {X A M : Set E}
    (hA : IsCompactGlobalAttractorOn S X A) (hMX : M ⊆ X) (hM_inv : IsStrictlyInvariant S M) :
    M ⊆ A :=
  Dynamics.Semigroup.subset_of_isStrictlyInvariant_of_uniformlyAttracts hM_inv
    hA.isCompact.isClosed (hA.uniformlyAttracts_of_subset hMX)

/-- Any two compact global attractors of $S$ relative to $X$ are equal. -/
theorem IsCompactGlobalAttractorOn.eq_of_isCompactGlobalAttractorOn {S : ℝ → E → E}
    {X A₁ A₂ : Set E} (hA₁ : IsCompactGlobalAttractorOn S X A₁)
    (hA₂ : IsCompactGlobalAttractorOn S X A₂) : A₁ = A₂ :=
  Subset.antisymm (hA₂.subset_of_isStrictlyInvariant hA₁.subset hA₁.isStrictlyInvariant)
    (hA₁.subset_of_isStrictlyInvariant hA₂.subset hA₂.isStrictlyInvariant)

/-- If $S$ is a semiflow on a bounded closed eventually self-absorbing set $X$ and the restricted
semigroup on `Dynamics.Semigroup.eventualInvariantCore` is asymptotically smooth, then $\omega(X)$
is the compact global attractor of $S$ relative to $X$. -/
theorem isCompactGlobalAttractorOn_omegaLimit_of_eventualInvariantCore {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X)
    (h_smooth : IsAsymptoticallySmooth (restrictSemigroup S (eventualInvariantCore S X t₀)
      (isForwardInvariant_eventualInvariantCore_of_isSemiflowOn hS hX_closed ht₀ h_abs))) :
    IsCompactGlobalAttractorOn S X (omegaLimit atTop S X) := by
  let C := eventualInvariantCore S X t₀
  have hC_bdd := isBounded_eventualInvariantCore hX_bdd hX_closed h_abs
  have hC_inv := isForwardInvariant_eventualInvariantCore_of_isSemiflowOn hS hX_closed ht₀ h_abs
  rcases Metric.isBounded_iff.mp hC_bdd with ⟨M, hM⟩
  have h_ub : IsBounded (univ : Set C) :=
    Metric.isBounded_iff.mpr ⟨M, fun x _ y _ ↦ hM x.property y.property⟩
  have hA_C : IsCompactGlobalAttractor (restrictSemigroup S C hC_inv)
      (omegaLimit atTop (restrictSemigroup S C hC_inv) univ) :=
    isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth
      (isContinuousSemigroup_restrictSemigroup
        (hS.mono (eventualInvariantCore_subset hX_closed h_abs)) hC_inv)
      h_ub (isAbsorbingSet_iff.mpr fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ subset_univ _⟩) h_smooth
  have hω_eq : omegaLimit atTop S X =
      Subtype.val '' omegaLimit atTop (restrictSemigroup S C hC_inv) univ := by
    rw [omegaLimit_eventualInvariantCore_of_isSemiflowOn hS hX_closed ht₀ h_abs,
      image_val_omegaLimit_restrictSemigroup (isClosed_eventualInvariantCore S X t₀) hC_inv]
  rw [isCompactGlobalAttractorOn_iff]
  refine ⟨omegaLimit_subset_of_eventually_mapsTo hX_closed ht₀ h_abs,
    hω_eq ▸ hA_C.isCompact.image continuous_subtypeVal,
    isStrictlyInvariant_iff.mpr fun t ht ↦ ?_, ?_⟩
  · rw [hω_eq, ← image_val_restrictSemigroup_of_nonneg S C hC_inv ht,
      isStrictlyInvariant_iff.mp hA_C.isStrictlyInvariant ht]
  · have h_attr_C : UniformlyAttracts S (omegaLimit atTop S X) C := by
      rw [hω_eq, uniformlyAttracts_iff]
      refine (uniformlyAttracts_iff.mp (hA_C.uniformlyAttracts h_ub)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h_img : S t '' C = Subtype.val '' (restrictSemigroup S C hC_inv t '' univ) := by
        rw [image_val_restrictSemigroup_of_nonneg S C hC_inv ht, Subtype.coe_image_univ]
      rw [h_img, Metric.hausdorffESemidist_image isometry_subtypeVal]
    rw [uniformlyAttracts_iff, ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h_lim := tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
    filter_upwards [eventually_ge_atTop t₀,
      h_lim.eventually ((ENNReal.tendsto_nhds_zero.mp
        (uniformlyAttracts_iff.mp h_attr_C)) ε hε)] with t ht h_bound
    refine (Metric.hausdorffESemidist_mono_left ?_).trans h_bound
    rintro w ⟨x, hx, rfl⟩
    have h_split : S t x = S (t - t₀) (S t₀ x) := by
      rw [← hS.map_add (sub_nonneg.mpr ht) ht₀ hx, sub_add_cancel]
    have hxC : S t₀ x ∈ C := by
      change S t₀ x ∈ eventualInvariantCore S X t₀
      rw [eventualInvariantCore_eq_closure_tailOrbit]
      exact subset_closure (mem_tailOrbit_iff.mpr ⟨t₀, le_rfl, x, hx, rfl⟩)
    rw [h_split]
    exact ⟨S t₀ x, hxC, rfl⟩

/-- If $S$ is a semiflow on a connected bounded closed eventually self-absorbing set $X$ and the
restricted semigroup on `Dynamics.Semigroup.eventualInvariantCore` is asymptotically smooth, then
$\omega(X)$ is connected. -/
theorem isConnected_omegaLimit_of_eventualInvariantCore {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_conn : IsConnected X) (hX_bdd : IsBounded X)
    (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X)
    (h_smooth : IsAsymptoticallySmooth (restrictSemigroup S (eventualInvariantCore S X t₀)
      (isForwardInvariant_eventualInvariantCore_of_isSemiflowOn hS hX_closed ht₀ h_abs))) :
    IsConnected (omegaLimit atTop S X) :=
  (isCompactGlobalAttractorOn_omegaLimit_of_eventualInvariantCore hS hX_bdd hX_closed ht₀ h_abs
    h_smooth).isConnected hX_conn (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hS.continuousOn ht)

end MetricEventualSemiflow

/-! ### Connectedness of compact global attractors on real seminormed spaces -/

section SeminormedConnectedAttractor

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every compact global attractor $A$ of a continuous semigroup $(S_t, E)$ on a real seminormed
space $E$ is connected. -/
theorem IsCompactGlobalAttractor.isConnected {S : ℝ → E → E} {A : Set E}
    (hA : IsCompactGlobalAttractor S A) (hS : IsContinuousSemigroup S) : IsConnected A := by
  rcases hA.isCompact.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  exact IsCompactGlobalAttractor.isConnected_of_exists_isBounded_isConnected hA hS
    ⟨Metric.closedBall 0 (max R 0), Metric.isBounded_closedBall,
      ⟨⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩,
        (convex_closedBall (0 : E) (max R 0)).isPreconnected⟩,
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))⟩

end SeminormedConnectedAttractor

/-! ### Concrete semiflow and relative global attractor witnesses on real normed spaces -/

section NormedSemiflowWitnesses

open Set Metric Bornology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_mem_closedBall_norm_eq_one [Nontrivial E] :
    ∃ w ∈ closedBall (0 : E) 1, ‖w‖ = 1 := by
  rcases exists_ne (0 : E) with ⟨v, hv⟩
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- On any real normed space, the linear exponential contraction flow restricts to a semiflow on
$\overline{B}(0, 1)$. -/
theorem isSemiflowOn_closedBall_expContractionFlow (γ : ℝ) :
    IsSemiflowOn (expContractionFlow γ) (closedBall (0 : E) 1) :=
  IsContinuousSemigroup.isSemiflowOn
    (isContinuousSemigroup_expContractionFlow γ) (closedBall 0 1)

/-- On any nontrivial real normed space, the constant zero map $S_t(x) = 0$ is not a semiflow on
$\overline{B}(0, 1)$. -/
theorem not_isSemiflowOn_const_zero_closedBall [Nontrivial E] :
    ¬ IsSemiflowOn (fun _ _ ↦ (0 : E)) (closedBall (0 : E) 1) := by
  intro h
  rcases exists_mem_closedBall_norm_eq_one (E := E) with ⟨w, hw_mem, hw_norm⟩
  have h0 : (0 : E) = w := h.map_zero hw_mem
  rw [← h0, norm_zero] at hw_norm
  exact zero_ne_one hw_norm

/-- On any real normed space and for $\gamma > 0$, $\{0\}$ is the compact global attractor of
`PaperLib.Dynamics.Semigroup.expContractionFlow` relative to $\overline{B}(0, 1)$. -/
theorem isCompactGlobalAttractorOn_singleton_zero_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsCompactGlobalAttractorOn (expContractionFlow γ) (closedBall (0 : E) 1) {0} :=
  isCompactGlobalAttractorOn_iff.mpr
    ⟨singleton_subset_iff.mpr (mem_closedBall_self zero_le_one), isCompact_singleton,
      isStrictlyInvariant_singleton_zero_expContractionFlow γ,
      (isCompactGlobalAttractor_singleton_zero_expContractionFlow hγ).uniformlyAttracts
        isBounded_closedBall⟩

/-- On any nontrivial real normed space, for $\gamma = 0$ (identity flow), $\{0\}$ is not a compact
global attractor relative to $\overline{B}(0, 1)$. -/
theorem not_isCompactGlobalAttractorOn_singleton_zero_expContractionFlow_zero [Nontrivial E] :
    ¬ IsCompactGlobalAttractorOn (expContractionFlow (E := E) 0) (closedBall (0 : E) 1) {0} := by
  intro h
  rcases exists_mem_closedBall_norm_eq_one (E := E) with ⟨w, hw_mem, hw_norm⟩
  have hw_inv : IsStrictlyInvariant (expContractionFlow (E := E) 0) {w} := by
    rw [isStrictlyInvariant_iff]
    intro _ _
    simp
  have hw_zero : w ∈ ({0} : Set E) :=
    h.subset_of_isStrictlyInvariant (singleton_subset_iff.mpr hw_mem) hw_inv rfl
  rw [mem_singleton_iff] at hw_zero
  rw [hw_zero, norm_zero] at hw_norm
  exact zero_ne_one hw_norm

end NormedSemiflowWitnesses

end Dynamics.Semigroup
