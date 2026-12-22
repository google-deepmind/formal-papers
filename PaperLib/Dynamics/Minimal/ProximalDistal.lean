module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Dynamics.Flow
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Equiv

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Proximal and Distal Relations in Uniform Dynamical Systems

This module develops the proximal and distal relations of Hilbert, Gottschalk, Hedlund, and Ellis
for multiplicative and additive actions on uniform, pseudometric, metric, and compact spaces:
1. Pointwise proximal pairs (`MulAction.Proximal`, `AddAction.Proximal`), the proximal relation
   (`MulAction.proximalRel`, `AddAction.proximalRel`), distal points (`MulAction.IsDistalPt`,
   `AddAction.IsDistalPt`), distal actions (`MulAction.IsDistal`, `AddAction.IsDistal`), and
   proximal actions (`MulAction.IsProximalAction`, `AddAction.IsProximalAction`), equipped with
   complete `@[to_additive]` pairs and `@[simp, grind =]` characterization APIs.
2. Symmetry, reflexivity (over `[Nonempty M]`), monoid pullback, group invariance, pseudometric
   $\varepsilon$-approach (`MulAction.proximal_iff_forall_pos_exists_dist_lt`), metric uniform
   $\delta$-separation (`MulAction.isDistal_iff_forall_ne_exists_pos_forall_le_dist`), uniformly
   continuous $\varphi$-equivariant persistence, surjectivity transfer of `IsProximalAction`,
   `UniformEquiv` invariance, `SubMulAction` subtype inheritance, indexed `Pi` and binary `Prod`
   product preservation of `IsDistal`, and the distal--proximal dichotomy
   (`MulAction.subsingleton_of_isDistal_of_isProximalAction`).
3. The compact-space diagonal-intersection characterization of proximality
   (`MulAction.proximal_iff_closure_orbit_inter_diagonal_nonempty`,
   `MulAction.proximal_iff_exists_mem_closure_orbit_diagonal`).
4. Concrete separation witnesses via the discrete-time squaring maps $x \mapsto x^2$ on
   $[0, 1/2] \subseteq \mathbb{R}$ and $[0, 1] \subseteq \mathbb{R}$, together with isometric,
   scaling, and `[Nontrivial]` existential witnesses for all distal and proximal predicates in both
   additive and multiplicative form.

## Main declarations

- `MulAction.Proximal`, `AddAction.Proximal`, `MulAction.proximalRel`, `AddAction.proximalRel`:
  proximal pairs and the proximal relation $P_M(X) \subseteq X \times X$.
- `MulAction.IsDistalPt`, `AddAction.IsDistalPt`, `MulAction.IsDistal`, `AddAction.IsDistal`,
  `MulAction.IsProximalAction`, `AddAction.IsProximalAction`: distal points, distal actions, and
  proximal actions.
- `MulAction.Proximal.symm`, `MulAction.proximal_comm`, `MulAction.proximal_refl`,
  `MulAction.Proximal.of_smul`, `MulAction.Proximal.smul`, `MulAction.proximal_smul_iff`,
  `MulAction.IsDistalPt.smul`: algebraic symmetry, reflexivity, monoid pullback, and group
  invariance.
- `MulAction.proximal_iff_forall_pos_exists_dist_lt`,
  `MulAction.isDistal_iff_forall_ne_exists_pos_forall_le_dist`: pseudometric and metric
  characterizations of proximality and distality.
- `MulAction.Proximal.map_of_uniformContinuous`,
  `MulAction.IsProximalAction.of_surjective_uniformContinuous`,
  `MulAction.proximal_iff_of_uniformEquiv`, `MulAction.isDistal_iff_of_uniformEquiv`,
  `MulAction.isProximalAction_iff_of_uniformEquiv`, `MulAction.IsDistal.subMulAction`,
  `MulAction.IsDistal.pi`, `MulAction.IsDistal.prod`,
  `MulAction.subsingleton_of_isDistal_of_isProximalAction`: equivariant functoriality, subtype and
  product permanence, and the distal--proximal dichotomy.
- `MulAction.proximal_iff_closure_orbit_inter_diagonal_nonempty`,
  `MulAction.proximal_iff_exists_mem_closure_orbit_diagonal`: diagonal-intersection orbit-closure
  characterization on compact uniform spaces.
- `Dynamics.sqIccHalf`, `Dynamics.sqIccOne`, `Dynamics.isProximalAction_nat_sqIccHalf`,
  `Dynamics.not_isDistal_nat_sqIccHalf`, `Dynamics.proximal_nat_sqIccOne_zero`,
  `Dynamics.not_proximal_nat_sqIccOne_one`, `Dynamics.isDistalPt_nat_sqIccOne_one`,
  `Dynamics.not_isDistalPt_nat_sqIccOne_half`, `Dynamics.not_isDistal_nat_sqIccOne`,
  `Dynamics.not_isProximalAction_nat_sqIccOne`: concrete interval squaring dynamics and separation
  witnesses.
-/

@[expose] public section

open Filter Function Set UniformSpace
open scoped Uniformity Topology

/-! ### Proximal pairs, distal points, distal actions, and proximal actions -/

namespace MulAction

section Defs

variable {M X : Type*} [UniformSpace X] [SMul M X]

variable (M) in
/-- Two points $x, y \in X$ in a uniform space are *proximal* under an action of $M$ if for every
entourage $V \in \mathcal{U}_X$ there exists $m \in M$ such that $(m \cdot x, m \cdot y) \in V$. -/
@[to_additive
  /-- Two points $x, y \in X$ in a uniform space are *proximal* under an additive action of $M$ if
  for every entourage $V \in \mathcal{U}_X$ there exists $m \in M$ such that
  $(m +_v x, m +_v y) \in V$. -/]
def Proximal (x y : X) : Prop :=
  ∀ V ∈ 𝓤 X, ∃ m : M, (m • x, m • y) ∈ V

variable (M) in
/-- Definitional unfolding of `MulAction.Proximal`. -/
@[to_additive /-- Definitional unfolding of `AddAction.Proximal`. -/]
theorem proximal_def (x y : X) :
    Proximal M x y = ∀ V ∈ 𝓤 X, ∃ m : M, (m • x, m • y) ∈ V :=
  rfl

/-- Entourage characterization of `MulAction.Proximal`. -/
@[to_additive (attr := simp, grind =) /-- Entourage characterization of `AddAction.Proximal`. -/]
theorem proximal_iff {x y : X} :
    Proximal M x y ↔ ∀ V ∈ 𝓤 X, ∃ m : M, (m • x, m • y) ∈ V :=
  Iff.rfl

variable (M X) in
/-- The *proximal relation* $P_M(X) \subseteq X \times X$ consisting of all pairs $(x, y)$ that are
proximal under $M$. -/
@[to_additive
  /-- The *proximal relation* $P_M(X) \subseteq X \times X$ consisting of all pairs $(x, y)$ that
  are proximal under the additive action of $M$. -/]
def proximalRel : Set (X × X) :=
  {p : X × X | Proximal M p.1 p.2}

variable (M X) in
/-- Definitional unfolding of `MulAction.proximalRel`. -/
@[to_additive /-- Definitional unfolding of `AddAction.proximalRel`. -/]
theorem proximalRel_def :
    proximalRel M X = {p : X × X | Proximal M p.1 p.2} :=
  rfl

/-- Membership characterization of `MulAction.proximalRel`. -/
@[to_additive (attr := simp, grind =)
  /-- Membership characterization of `AddAction.proximalRel`. -/]
theorem mem_proximalRel_iff {p : X × X} :
    p ∈ proximalRel M X ↔ Proximal M p.1 p.2 :=
  Iff.rfl

variable (M) in
/-- A point $x \in X$ is a *distal point* under $M$ if every point $y \in X$ proximal to $x$ under
$M$ equals $x$. -/
@[to_additive
  /-- A point $x \in X$ is a *distal point* under the additive action of $M$ if every point
  $y \in X$ proximal to $x$ under $M$ equals $x$. -/]
def IsDistalPt (x : X) : Prop :=
  ∀ y : X, Proximal M x y → x = y

variable (M) in
/-- Definitional unfolding of `MulAction.IsDistalPt`. -/
@[to_additive /-- Definitional unfolding of `AddAction.IsDistalPt`. -/]
theorem isDistalPt_def (x : X) :
    IsDistalPt M x = ∀ y : X, Proximal M x y → x = y :=
  rfl

/-- Characterization of `MulAction.IsDistalPt` by absence of distinct proximal points. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddAction.IsDistalPt` by absence of distinct proximal points. -/]
theorem isDistalPt_iff {x : X} :
    IsDistalPt M x ↔ ∀ y : X, Proximal M x y → x = y :=
  Iff.rfl

end Defs

end MulAction

/-- An additive action of $M$ on a uniform space $X$ is *distal* if any two points of $X$ that are
proximal under $M$ are equal. -/
class AddAction.IsDistal (M X : Type*) [UniformSpace X] [VAdd M X] : Prop where
  /-- Any two points of $X$ that are proximal under the additive action of $M$ coincide. -/
  eq_of_proximal : ∀ ⦃x y : X⦄, AddAction.Proximal M x y → x = y

/-- An action of $M$ on a uniform space $X$ is *distal* if any two points of $X$ that are proximal
under $M$ are equal. -/
@[to_additive]
class MulAction.IsDistal (M X : Type*) [UniformSpace X] [SMul M X] : Prop where
  /-- Any two points of $X$ that are proximal under $M$ coincide. -/
  eq_of_proximal : ∀ ⦃x y : X⦄, MulAction.Proximal M x y → x = y

/-- An additive action of $M$ on a uniform space $X$ is *proximal* if every pair of points in $X$
is proximal under $M$. -/
class AddAction.IsProximalAction (M X : Type*) [UniformSpace X] [VAdd M X] : Prop where
  /-- Every pair of points $(x, y) \in X \times X$ is proximal under the additive action of $M$. -/
  proximal : ∀ x y : X, AddAction.Proximal M x y

/-- An action of $M$ on a uniform space $X$ is *proximal* if every pair of points in $X$ is proximal
under $M$. -/
@[to_additive]
class MulAction.IsProximalAction (M X : Type*) [UniformSpace X] [SMul M X] : Prop where
  /-- Every pair of points $(x, y) \in X \times X$ is proximal under $M$. -/
  proximal : ∀ x y : X, MulAction.Proximal M x y

namespace MulAction

section BasicUniform

variable {M X : Type*} [UniformSpace X] [SMul M X]

/-- Characterization of `MulAction.IsDistal` by pairwise absence of distinct proximal points. -/
@[to_additive
  /-- Characterization of `AddAction.IsDistal` by pairwise absence of distinct proximal points. -/]
theorem isDistal_iff :
    IsDistal M X ↔ ∀ ⦃x y : X⦄, Proximal M x y → x = y :=
  ⟨fun h ↦ h.eq_of_proximal, fun h ↦ ⟨h⟩⟩

/-- An action is distal if and only if every point of the phase space is a distal point. -/
@[to_additive
  /-- An additive action is distal if and only if every point of the phase space is a distal
  point. -/]
theorem isDistal_iff_forall_isDistalPt :
    IsDistal M X ↔ ∀ x : X, IsDistalPt M x :=
  isDistal_iff

/-- Every point of a distal dynamical system is a distal point. -/
@[to_additive /-- Every point of a distal additive dynamical system is a distal point. -/]
theorem IsDistal.isDistalPt [IsDistal M X] (x : X) : IsDistalPt M x :=
  fun _ hy ↦ IsDistal.eq_of_proximal hy

/-- Characterization of `MulAction.IsProximalAction` by universal pairwise proximality. -/
@[to_additive
  /-- Characterization of `AddAction.IsProximalAction` by universal pairwise proximality. -/]
theorem isProximalAction_iff :
    IsProximalAction M X ↔ ∀ x y : X, Proximal M x y :=
  ⟨fun h ↦ h.proximal, fun h ↦ ⟨h⟩⟩

/-- An action is proximal if and only if its proximal relation is the entire Cartesian square
$X \times X$. -/
@[to_additive
  /-- An additive action is proximal if and only if its proximal relation is the entire Cartesian
  square $X \times X$. -/]
theorem isProximalAction_iff_proximalRel_eq_univ :
    IsProximalAction M X ↔ proximalRel M X = Set.univ := by
  rw [isProximalAction_iff, eq_univ_iff_forall, Prod.forall]
  rfl

/-- Symmetry of the proximal relation: if $(x, y) \in P_M(X)$, then $(y, x) \in P_M(X)$. -/
@[to_additive
  /-- Symmetry of the additive proximal relation: if $(x, y) \in P_M(X)$, then
  $(y, x) \in P_M(X)$. -/]
theorem Proximal.symm {x y : X} (h : Proximal M x y) : Proximal M y x := by
  intro V hV
  obtain ⟨m, hm⟩ := h (Prod.swap ⁻¹' V) (symm_le_uniformity hV)
  exact ⟨m, hm⟩

/-- The proximal relation is symmetric in its two arguments. -/
@[to_additive /-- The additive proximal relation is symmetric in its two arguments. -/]
theorem proximal_comm {x y : X} : Proximal M x y ↔ Proximal M y x :=
  ⟨Proximal.symm, Proximal.symm⟩

/-- Reflexivity of the proximal relation when the acting carrier $M$ is nonempty. -/
@[to_additive
  /-- Reflexivity of the additive proximal relation when the acting carrier $M$ is nonempty. -/]
theorem proximal_refl [Nonempty M] (x : X) : Proximal M x x := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  exact fun _ hV ↦ ⟨m₀, refl_mem_uniformity hV⟩

/-- When $M$ is nonempty, the diagonal $\Delta_X$ is contained in the proximal relation $P_M(X)$. -/
@[to_additive
  /-- When $M$ is nonempty, the diagonal $\Delta_X$ is contained in the additive proximal relation
  $P_M(X)$. -/]
theorem diagonal_subset_proximalRel [Nonempty M] :
    Set.diagonal X ⊆ proximalRel M X := by
  rintro ⟨x, y⟩ hxy
  have heq : x = y := hxy
  exact heq ▸ proximal_refl x

/-- When $M$ is nonempty, the action of $M$ on $X$ is distal if and only if its proximal relation
equals the diagonal $\Delta_X$. -/
@[to_additive
  /-- When $M$ is nonempty, the additive action of $M$ on $X$ is distal if and only if its proximal
  relation equals the diagonal $\Delta_X$. -/]
theorem isDistal_iff_proximalRel_eq_diagonal [Nonempty M] :
    IsDistal M X ↔ proximalRel M X = Set.diagonal X := by
  rw [isDistal_iff, Subset.antisymm_iff]
  refine ⟨fun h ↦ ⟨fun p hp ↦ h hp, diagonal_subset_proximalRel⟩, ?_⟩
  rintro ⟨hsub, -⟩ x y hxy
  exact @hsub (x, y) hxy

/-- **Distal--proximal dichotomy**: any uniform space carrying an action of $M$ that is
simultaneously distal and proximal has at most one element. -/
@[to_additive
  /-- **Distal--proximal dichotomy**: any uniform space carrying an additive action of $M$ that is
  simultaneously distal and proximal has at most one element. -/]
theorem subsingleton_of_isDistal_of_isProximalAction [IsDistal M X] [IsProximalAction M X] :
    Subsingleton X :=
  ⟨fun x y ↦ IsDistal.eq_of_proximal (IsProximalAction.proximal (M := M) x y)⟩

end BasicUniform

section MonoidAndGroup

variable {X : Type*} [UniformSpace X]

/-- In a monoid action, proximality of $(m \cdot x, m \cdot y)$ pulls back to proximality of
$(x, y)$. -/
@[to_additive
  /-- In an additive monoid action, proximality of $(m +_v x, m +_v y)$ pulls back to proximality
  of $(x, y)$. -/]
theorem Proximal.of_smul {M : Type*} [Monoid M] [MulAction M X] {m : M} {x y : X}
    (h : Proximal M (m • x) (m • y)) : Proximal M x y := by
  intro V hV
  obtain ⟨s, hs⟩ := h V hV
  exact ⟨s * m, by simpa only [mul_smul] using hs⟩

/-- In a group action, proximality is invariant under simultaneous left translation by any group
element $g \in G$. -/
@[to_additive
  /-- In an additive group action, proximality is invariant under simultaneous translation by any
  group element $g \in G$. -/]
theorem Proximal.smul {G : Type*} [Group G] [MulAction G X] (g : G) {x y : X}
    (h : Proximal G x y) : Proximal G (g • x) (g • y) := by
  refine Proximal.of_smul (m := g⁻¹) ?_
  simpa only [inv_smul_smul] using h

/-- In a group action, $(g \cdot x, g \cdot y) \in P_G(X)$ holds if and only if
$(x, y) \in P_G(X)$. -/
@[to_additive
  /-- In an additive group action, $(g +_v x, g +_v y) \in P_G(X)$ holds if and only if
  $(x, y) \in P_G(X)$. -/]
theorem proximal_smul_iff {G : Type*} [Group G] [MulAction G X] (g : G) {x y : X} :
    Proximal G (g • x) (g • y) ↔ Proximal G x y :=
  ⟨Proximal.of_smul, Proximal.smul g⟩

/-- Under a group action, the set of distal points is invariant under the action of $G$. -/
@[to_additive
  /-- Under an additive group action, the set of distal points is invariant under the action of
  $G$. -/]
theorem IsDistalPt.smul {G : Type*} [Group G] [MulAction G X] (g : G) {x : X}
    (hx : IsDistalPt G x) : IsDistalPt G (g • x) := by
  intro y hy
  have hxy : Proximal G x (g⁻¹ • y) := by
    refine (proximal_smul_iff g).mp ?_
    simpa only [smul_inv_smul] using hy
  have heq := hx (g⁻¹ • y) hxy
  rw [heq, smul_inv_smul]

end MonoidAndGroup

/-! ### Metric and pseudometric characterizations -/

section PseudoMetric

variable {M X : Type*} [PseudoMetricSpace X] [SMul M X]

/-- On a pseudometric space, two points $x, y \in X$ are proximal under $M$ if and only if for
every $\varepsilon > 0$ there exists $m \in M$ such that $d(m \cdot x, m \cdot y) < \varepsilon$. -/
@[to_additive
  /-- On a pseudometric space, two points $x, y \in X$ are proximal under the additive action of
  $M$ if and only if for every $\varepsilon > 0$ there exists $m \in M$ such that
  $d(m +_v x, m +_v y) < \varepsilon$. -/]
theorem proximal_iff_forall_pos_exists_dist_lt {x y : X} :
    Proximal M x y ↔ ∀ ε > 0, ∃ m : M, dist (m • x) (m • y) < ε := by
  constructor
  · intro h ε hε
    exact h {p : X × X | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε)
  · intro h V hV
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hV
    obtain ⟨m, hm⟩ := h ε hε
    exact ⟨m, hsub hm⟩

end PseudoMetric

section Metric

variable {M X : Type*} [MetricSpace X] [SMul M X]

/-- On a metric space, the action of $M$ on $X$ is distal if and only if every pair of distinct
points $x \ne y$ admits $\delta > 0$ such that $d(m \cdot x, m \cdot y) \ge \delta$ for all
$m \in M$. -/
@[to_additive
  /-- On a metric space, the additive action of $M$ on $X$ is distal if and only if every pair of
  distinct points $x \ne y$ admits $\delta > 0$ such that $d(m +_v x, m +_v y) \ge \delta$ for all
  $m \in M$. -/]
theorem isDistal_iff_forall_ne_exists_pos_forall_le_dist :
    IsDistal M X ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ δ > 0, ∀ m : M, δ ≤ dist (m • x) (m • y) := by
  rw [isDistal_iff]
  constructor
  · intro h x y hne
    have hnp : ¬ Proximal M x y := fun hp ↦ hne (h hp)
    rw [proximal_iff_forall_pos_exists_dist_lt] at hnp
    push Not at hnp
    exact hnp
  · intro h x y hp
    by_contra hne
    obtain ⟨δ, hδ, hle⟩ := h hne
    obtain ⟨m, hlt⟩ := proximal_iff_forall_pos_exists_dist_lt.mp hp δ hδ
    exact (not_lt_of_ge (hle m)) hlt

end Metric

/-! ### Uniformly continuous equivariance, subtypes, and products -/

section Functoriality

variable {M N X Y : Type*} [UniformSpace X] [UniformSpace Y] [SMul M X] [SMul N Y]

/-- Uniformly continuous $\varphi$-equivariant maps preserve proximal pairs. -/
@[to_additive
  /-- Uniformly continuous $\varphi$-equivariant maps preserve proximal pairs for additive
  actions. -/]
theorem Proximal.map_of_uniformContinuous {φ : M → N} {π : X → Y}
    (hπ : UniformContinuous π) (heq : ∀ m x, π (m • x) = φ m • π x) {x₁ x₂ : X}
    (hx : Proximal M x₁ x₂) : Proximal N (π x₁) (π x₂) := by
  intro W hW
  obtain ⟨m, hm⟩ := hx (Prod.map π π ⁻¹' W) (hπ hW)
  refine ⟨φ m, ?_⟩
  simpa only [mem_preimage, Prod.map_apply, heq] using hm

/-- Surjective uniformly continuous $\varphi$-equivariant maps transfer proximality of the action
from $X$ onto $Y$. -/
@[to_additive
  /-- Surjective uniformly continuous $\varphi$-equivariant maps transfer proximality of an
  additive action from $X$ onto $Y$. -/]
theorem IsProximalAction.of_surjective_uniformContinuous {φ : M → N} {π : X → Y}
    (hπ : UniformContinuous π) (hsurj : Surjective π) (heq : ∀ m x, π (m • x) = φ m • π x)
    [IsProximalAction M X] : IsProximalAction N Y where
  proximal y₁ y₂ := by
    obtain ⟨x₁, rfl⟩ := hsurj y₁
    obtain ⟨x₂, rfl⟩ := hsurj y₂
    exact (IsProximalAction.proximal (M := M) x₁ x₂).map_of_uniformContinuous hπ heq

/-- Injective uniformly continuous $\varphi$-equivariant maps reflect distality from $Y$ back to
$X$. -/
@[to_additive
  /-- Injective uniformly continuous $\varphi$-equivariant maps reflect distality of additive
  actions from $Y$ back to $X$. -/]
theorem IsDistal.of_injective_uniformContinuous {φ : M → N} {π : X → Y}
    (hπ : UniformContinuous π) (hinj : Injective π)
    (heq : ∀ m x, π (m • x) = φ m • π x) [IsDistal N Y] : IsDistal M X where
  eq_of_proximal _ _ hx :=
    hinj (IsDistal.eq_of_proximal (hx.map_of_uniformContinuous hπ heq))

/-- A $\varphi$-equivariant uniform equivalence $e : X \simeq_u Y$ with $\varphi$ surjective
identifies the proximal relation of $M$ on $X$ with that of $N$ on $Y$. -/
@[to_additive
  /-- A $\varphi$-equivariant uniform equivalence $e : X \simeq_u Y$ with $\varphi$ surjective
  identifies the additive proximal relation of $M$ on $X$ with that of $N$ on $Y$. -/]
theorem proximal_iff_of_uniformEquiv {φ : M → N} (e : X ≃ᵤ Y) (hφ : Surjective φ)
    (heq : ∀ m x, e (m • x) = φ m • e x) {x₁ x₂ : X} :
    Proximal N (e x₁) (e x₂) ↔ Proximal M x₁ x₂ := by
  constructor
  · intro hy V hV
    have hsymm : UniformContinuous e.symm := e.uniformContinuous_symm
    obtain ⟨n, hn⟩ := hy (Prod.map e.symm e.symm ⁻¹' V) (hsymm hV)
    obtain ⟨m, rfl⟩ := hφ n
    have hsymm_eq : ∀ z, e.symm (φ m • e z) = m • z := fun z ↦ by
      rw [← heq m z, e.symm_apply_apply]
    refine ⟨m, ?_⟩
    simpa only [mem_preimage, Prod.map_apply, hsymm_eq] using hn
  · exact fun hx ↦ hx.map_of_uniformContinuous e.uniformContinuous heq

/-- A $\varphi$-equivariant uniform equivalence $e : X \simeq_u Y$ with $\varphi$ surjective
transfers distality equivalence between $X$ and $Y$. -/
@[to_additive
  /-- A $\varphi$-equivariant uniform equivalence $e : X \simeq_u Y$ with $\varphi$ surjective
  transfers additive distality equivalence between $X$ and $Y$. -/]
theorem isDistal_iff_of_uniformEquiv {φ : M → N} (e : X ≃ᵤ Y) (hφ : Surjective φ)
    (heq : ∀ m x, e (m • x) = φ m • e x) :
    IsDistal M X ↔ IsDistal N Y := by
  simp only [isDistal_iff]
  constructor
  · intro h y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := e.surjective y₁
    obtain ⟨x₂, rfl⟩ := e.surjective y₂
    exact congrArg e (h ((proximal_iff_of_uniformEquiv e hφ heq).mp hy))
  · intro h x₁ x₂ hx
    exact e.injective (h ((proximal_iff_of_uniformEquiv e hφ heq).mpr hx))

/-- A $\varphi$-equivariant uniform equivalence $e : X \simeq_u Y$ with $\varphi$ surjective
transfers action proximality equivalence between $X$ and $Y$. -/
@[to_additive
  /-- A $\varphi$-equivariant uniform equivalence $e : X \simeq_u Y$ with $\varphi$ surjective
  transfers additive action proximality equivalence between $X$ and $Y$. -/]
theorem isProximalAction_iff_of_uniformEquiv {φ : M → N} (e : X ≃ᵤ Y) (hφ : Surjective φ)
    (heq : ∀ m x, e (m • x) = φ m • e x) :
    IsProximalAction M X ↔ IsProximalAction N Y := by
  simp only [isProximalAction_iff]
  constructor
  · intro h y₁ y₂
    obtain ⟨x₁, rfl⟩ := e.surjective y₁
    obtain ⟨x₂, rfl⟩ := e.surjective y₂
    exact (proximal_iff_of_uniformEquiv e hφ heq).mpr (h x₁ x₂)
  · intro h x₁ x₂
    exact (proximal_iff_of_uniformEquiv e hφ heq).mp (h (e x₁) (e x₂))

end Functoriality

section SubtypesAndProducts

variable {M : Type*}

/-- Every `SubMulAction` of a distal uniform $M$-space inherits distality under the subspace
uniformity. -/
@[to_additive
  /-- Every `SubAddAction` of a distal uniform additive $M$-space inherits distality under the
  subspace uniformity. -/]
instance IsDistal.subMulAction {X : Type*} [UniformSpace X] [SMul M X] [IsDistal M X]
    (S : SubMulAction M X) : IsDistal M S where
  eq_of_proximal x y hxy := by
    have hval : Proximal M (x : X) (y : X) :=
      hxy.map_of_uniformContinuous (φ := id) uniformContinuous_subtypeVal (fun _ _ ↦ rfl)
    exact Subtype.ext (IsDistal.eq_of_proximal hval)

/-- An indexed product $\prod_{i \in I} X_i$ of distal uniform $M$-spaces is distal under the
coordinatewise action. -/
@[to_additive
  /-- An indexed product $\prod_{i \in I} X_i$ of distal uniform additive $M$-spaces is distal
  under the coordinatewise action. -/]
instance IsDistal.pi {ι : Type*} {X : ι → Type*} [∀ i, UniformSpace (X i)] [∀ i, SMul M (X i)]
    [∀ i, IsDistal M (X i)] : IsDistal M (∀ i, X i) where
  eq_of_proximal f g hfg := by
    funext i
    have hi : Proximal M (f i) (g i) :=
      hfg.map_of_uniformContinuous (φ := id) (Pi.uniformContinuous_proj X i) (fun _ _ ↦ rfl)
    exact IsDistal.eq_of_proximal hi

/-- The binary product $X \times Y$ of two distal uniform $M$-spaces is distal under the diagonal
action. -/
@[to_additive AddAction.IsDistal.prod
  /-- The binary product $X \times Y$ of two distal uniform additive $M$-spaces is distal under the
  diagonal action. -/]
instance IsDistal.prod {X Y : Type*} [UniformSpace X] [UniformSpace Y] [SMul M X] [SMul M Y]
    [IsDistal M X] [IsDistal M Y] : IsDistal M (X × Y) where
  eq_of_proximal p q hpq := by
    have hfst : Proximal M p.1 q.1 :=
      hpq.map_of_uniformContinuous (φ := id) uniformContinuous_fst (fun _ _ ↦ rfl)
    have hsnd : Proximal M p.2 q.2 :=
      hpq.map_of_uniformContinuous (φ := id) uniformContinuous_snd (fun _ _ ↦ rfl)
    exact Prod.ext (IsDistal.eq_of_proximal hfst) (IsDistal.eq_of_proximal hsnd)

end SubtypesAndProducts

/-! ### Orbit-closure diagonal intersection criterion on compact uniform spaces -/

section CompactDiagonal

variable {M X : Type*} [UniformSpace X] [SMul M X]

/-- On any uniform space, if the diagonal orbit closure $\overline{\mathcal{O}_M(x, y)}$ contains a
diagonal point $(z, z)$, then $x$ and $y$ are proximal under $M$. -/
@[to_additive
  /-- On any uniform space, if the diagonal orbit closure $\overline{\mathcal{O}_M(x, y)}$ contains
  a diagonal point $(z, z)$, then $x$ and $y$ are proximal under the additive action of $M$. -/]
theorem proximal_of_mem_closure_orbit_diagonal {x y z : X}
    (hz : (z, z) ∈ closure (orbit M (x, y))) : Proximal M x y := by
  intro V hV
  obtain ⟨p, hpV, m, rfl⟩ := mem_closure_iff_nhds.mp hz V (nhds_le_uniformity z hV)
  exact ⟨m, hpV⟩

/-- **Diagonal-intersection criterion for proximality**: on a compact uniform space $X$, two points
$x, y \in X$ are proximal under $M$ if and only if the diagonal orbit closure
$\overline{\mathcal{O}_M(x, y)} \subseteq X \times X$ intersects the diagonal $\Delta_X$. -/
@[to_additive
  /-- **Diagonal-intersection criterion for proximality**: on a compact uniform space $X$, two
  points $x, y \in X$ are proximal under the additive action of $M$ if and only if the diagonal
  orbit closure $\overline{\mathcal{O}_M(x, y)} \subseteq X \times X$ intersects the diagonal
  $\Delta_X$. -/]
theorem proximal_iff_closure_orbit_inter_diagonal_nonempty [CompactSpace X] {x y : X} :
    Proximal M x y ↔ (closure (orbit M (x, y)) ∩ Set.diagonal X).Nonempty := by
  rw [← not_disjoint_iff_nonempty_inter, disjoint_comm, ← disjoint_nhdsSet_principal,
    nhdsSet_diagonal_eq_uniformity, Filter.disjoint_principal_right]
  constructor
  · intro h hcompl
    obtain ⟨m, hm⟩ := h (orbit M (x, y))ᶜ hcompl
    exact hm (mem_orbit (x, y) m)
  · intro h V hV
    by_contra! hnot
    refine h ?_
    filter_upwards [hV] with p hp hmem
    obtain ⟨m, rfl⟩ := hmem
    exact hnot m hp

/-- On a compact uniform space $X$, two points $x, y \in X$ are proximal under $M$ if and only if
there exists $z \in X$ such that $(z, z) \in \overline{\mathcal{O}_M(x, y)}$. -/
@[to_additive
  /-- On a compact uniform space $X$, two points $x, y \in X$ are proximal under the additive
  action of $M$ if and only if there exists $z \in X$ such that
  $(z, z) \in \overline{\mathcal{O}_M(x, y)}$. -/]
theorem proximal_iff_exists_mem_closure_orbit_diagonal [CompactSpace X] {x y : X} :
    Proximal M x y ↔ ∃ z : X, (z, z) ∈ closure (orbit M (x, y)) := by
  rw [proximal_iff_closure_orbit_inter_diagonal_nonempty]
  constructor
  · rintro ⟨⟨z, w⟩, hcl, hdiag⟩
    have hzw : z = w := hdiag
    exact ⟨z, hzw ▸ hcl⟩
  · rintro ⟨z, hz⟩
    exact ⟨(z, z), hz, rfl⟩

end CompactDiagonal

end MulAction

/-! ### Concrete squaring dynamics on $[0, 1/2]$ and $[0, 1]$ -/

namespace Dynamics

/-- The squaring self-map $x \mapsto x^2$ on the compact interval $[0, 1/2] \subseteq \mathbb{R}$.
-/
def sqIccHalf (x : Set.Icc (0 : ℝ) (1 / 2)) : Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨x.val ^ 2, ⟨sq_nonneg x.val, by nlinarith [x.property.1, x.property.2]⟩⟩

/-- Definitional unfolding of `Dynamics.sqIccHalf`. -/
theorem sqIccHalf_def (x : Set.Icc (0 : ℝ) (1 / 2)) :
    sqIccHalf x = ⟨x.val ^ 2, ⟨sq_nonneg x.val, by nlinarith [x.property.1, x.property.2]⟩⟩ :=
  rfl

/-- Underlying real coordinate of `Dynamics.sqIccHalf`. -/
@[simp, grind =]
theorem coe_sqIccHalf (x : Set.Icc (0 : ℝ) (1 / 2)) :
    (sqIccHalf x : ℝ) = x.val ^ 2 :=
  rfl

/-- Continuity of the squaring map $x \mapsto x^2$ on $[0, 1/2]$. -/
@[continuity, fun_prop]
theorem continuous_sqIccHalf : Continuous sqIccHalf :=
  (continuous_subtypeVal.pow 2).subtype_mk _

/-- Scoped additive $\mathbb{N}$-action on $[0, 1/2]$ generated by iterating $x \mapsto x^2$. -/
scoped instance instAddActionNatSqIccHalf : AddAction ℕ (Set.Icc (0 : ℝ) (1 / 2)) :=
  (Flow.fromIter continuous_sqIccHalf).toAddAction

/-- Pointwise continuity of the scoped $\mathbb{N}$-action on $[0, 1/2]$. -/
scoped instance instContinuousConstVAddNatSqIccHalf :
    ContinuousConstVAdd ℕ (Set.Icc (0 : ℝ) (1 / 2)) where
  continuous_const_vadd n := continuous_sqIccHalf.iterate n

/-- Pointwise evaluation of the scoped additive $\mathbb{N}$-action on $[0, 1/2]$. -/
@[simp, grind =]
theorem vadd_sqIccHalf_apply (n : ℕ) (x : Set.Icc (0 : ℝ) (1 / 2)) :
    n +ᵥ x = sqIccHalf^[n] x :=
  rfl

/-- The $n$-th iterate of `Dynamics.sqIccHalf` raises the underlying real coordinate to the
$2^n$-th power. -/
@[simp]
theorem coe_iterate_sqIccHalf (n : ℕ) (x : Set.Icc (0 : ℝ) (1 / 2)) :
    (sqIccHalf^[n] x : ℝ) = x.val ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_sqIccHalf, ih, ← pow_mul, ← pow_succ]

/-- The compact interval $[0, 1/2] \subseteq \mathbb{R}$ is nontrivial ($0 \ne 1/2$). -/
scoped instance instNontrivialIccZeroHalf : Nontrivial (Set.Icc (0 : ℝ) (1 / 2)) :=
  ⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, fun h ↦ by
    have hval := congrArg Subtype.val h
    norm_num at hval⟩

/-- On $[0, 1/2] \subseteq \mathbb{R}$, the additive $\mathbb{N}$-action generated by
$x \mapsto x^2$ is proximal (`AddAction.IsProximalAction`). -/
theorem isProximalAction_nat_sqIccHalf :
    AddAction.IsProximalAction ℕ (Set.Icc (0 : ℝ) (1 / 2)) where
  proximal x y := by
    rw [AddAction.proximal_iff_forall_pos_exists_dist_lt]
    intro ε hε
    have hx_tendsto : Tendsto (fun n : ℕ ↦ x.val ^ (2 ^ n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one x.property.1 (by linarith [x.property.2])).comp
        (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
    have hy_tendsto : Tendsto (fun n : ℕ ↦ y.val ^ (2 ^ n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one y.property.1 (by linarith [y.property.2])).comp
        (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
    have hdist : Tendsto (fun n : ℕ ↦ dist (x.val ^ (2 ^ n)) (y.val ^ (2 ^ n))) atTop (𝓝 0) := by
      simpa only [dist_self] using hx_tendsto.dist hy_tendsto
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hdist ε hε
    refine ⟨n, ?_⟩
    have hsub : dist (n +ᵥ x) (n +ᵥ y) = dist (x.val ^ (2 ^ n)) (y.val ^ (2 ^ n)) := by
      rw [Subtype.dist_eq, vadd_sqIccHalf_apply, vadd_sqIccHalf_apply,
        coe_iterate_sqIccHalf, coe_iterate_sqIccHalf]
    rw [hsub]
    simpa only [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] using hn n le_rfl

/-- On $[0, 1/2] \subseteq \mathbb{R}$, the additive $\mathbb{N}$-action generated by
$x \mapsto x^2$ is not distal because it is proximal on a nontrivial space. -/
theorem not_isDistal_nat_sqIccHalf :
    ¬ AddAction.IsDistal ℕ (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro _
  have : AddAction.IsProximalAction ℕ (Set.Icc (0 : ℝ) (1 / 2)) := isProximalAction_nat_sqIccHalf
  have hsub : Subsingleton (Set.Icc (0 : ℝ) (1 / 2)) :=
    AddAction.subsingleton_of_isDistal_of_isProximalAction (M := ℕ)
  exact not_subsingleton (Set.Icc (0 : ℝ) (1 / 2)) hsub

/-- The squaring self-map $x \mapsto x^2$ on the compact unit interval $[0, 1] \subseteq
\mathbb{R}$. -/
def sqIccOne (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.val ^ 2, ⟨sq_nonneg x.val, by nlinarith [x.property.1, x.property.2]⟩⟩

/-- Definitional unfolding of `Dynamics.sqIccOne`. -/
theorem sqIccOne_def (x : Set.Icc (0 : ℝ) 1) :
    sqIccOne x = ⟨x.val ^ 2, ⟨sq_nonneg x.val, by nlinarith [x.property.1, x.property.2]⟩⟩ :=
  rfl

/-- Underlying real coordinate of `Dynamics.sqIccOne`. -/
@[simp, grind =]
theorem coe_sqIccOne (x : Set.Icc (0 : ℝ) 1) :
    (sqIccOne x : ℝ) = x.val ^ 2 :=
  rfl

/-- Continuity of the squaring map $x \mapsto x^2$ on $[0, 1]$. -/
@[continuity, fun_prop]
theorem continuous_sqIccOne : Continuous sqIccOne :=
  (continuous_subtypeVal.pow 2).subtype_mk _

/-- Scoped additive $\mathbb{N}$-action on $[0, 1]$ generated by iterating $x \mapsto x^2$. -/
scoped instance instAddActionNatSqIccOne : AddAction ℕ (Set.Icc (0 : ℝ) 1) :=
  (Flow.fromIter continuous_sqIccOne).toAddAction

/-- Pointwise continuity of the scoped $\mathbb{N}$-action on $[0, 1]$. -/
scoped instance instContinuousConstVAddNatSqIccOne :
    ContinuousConstVAdd ℕ (Set.Icc (0 : ℝ) 1) where
  continuous_const_vadd n := continuous_sqIccOne.iterate n

/-- Pointwise evaluation of the scoped additive $\mathbb{N}$-action on $[0, 1]$. -/
@[simp, grind =]
theorem vadd_sqIccOne_apply (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    n +ᵥ x = sqIccOne^[n] x :=
  rfl

/-- The $n$-th iterate of `Dynamics.sqIccOne` raises the underlying real coordinate to the $2^n$-th
power. -/
@[simp]
theorem coe_iterate_sqIccOne (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    (sqIccOne^[n] x : ℝ) = x.val ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_sqIccOne, ih, ← pow_mul, ← pow_succ]

/-- The compact unit interval $[0, 1] \subseteq \mathbb{R}$ is nontrivial ($0 \ne 1$). -/
scoped instance instNontrivialIccZeroOne : Nontrivial (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ by
    have hval := congrArg Subtype.val h
    norm_num at hval⟩

/-- Under $x \mapsto x^2$ on $[0, 1]$, every point $x \in [0, 1)$ is proximal to $0$. -/
theorem proximal_nat_sqIccOne_zero {x : Set.Icc (0 : ℝ) 1} (hx : x.val < 1) :
    AddAction.Proximal ℕ x ⟨0, by norm_num⟩ := by
  rw [AddAction.proximal_iff_forall_pos_exists_dist_lt]
  intro ε hε
  have hx_tendsto : Tendsto (fun n : ℕ ↦ x.val ^ (2 ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one x.property.1 hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hx_tendsto ε hε
  refine ⟨n + 1, ?_⟩
  have hzero : ((n + 1) +ᵥ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) : ℝ) = 0 := by
    rw [vadd_sqIccOne_apply, coe_iterate_sqIccOne]
    exact zero_pow (pow_ne_zero (n + 1) two_ne_zero)
  have hsub : dist ((n + 1) +ᵥ x) ((n + 1) +ᵥ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
      dist (x.val ^ (2 ^ (n + 1))) 0 := by
    rw [Subtype.dist_eq, hzero, vadd_sqIccOne_apply, coe_iterate_sqIccOne]
  rw [hsub]
  exact hn (n + 1) (Nat.le_succ n)

/-- Under $x \mapsto x^2$ on $[0, 1]$, the fixed endpoint $1$ is not proximal to any point
$y \in [0, 1)$. -/
theorem not_proximal_nat_sqIccOne_one {y : Set.Icc (0 : ℝ) 1} (hy : y.val < 1) :
    ¬ AddAction.Proximal ℕ ⟨1, by norm_num⟩ y := by
  rw [AddAction.proximal_iff_forall_pos_exists_dist_lt]
  push Not
  refine ⟨1 - y.val, sub_pos.mpr hy, fun n ↦ ?_⟩
  have hone : (n +ᵥ (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) : ℝ) = 1 := by
    rw [vadd_sqIccOne_apply, coe_iterate_sqIccOne, one_pow]
  have hyn : (n +ᵥ y : ℝ) ≤ y.val := by
    rw [vadd_sqIccOne_apply, coe_iterate_sqIccOne]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact pow_le_of_le_one y.property.1 y.property.2 (by omega)
  rw [Subtype.dist_eq, hone, Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- Under $x \mapsto x^2$ on $[0, 1]$, the endpoint $1$ is a distal point. -/
theorem isDistalPt_nat_sqIccOne_one :
    AddAction.IsDistalPt ℕ (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by
  intro y hy
  by_contra hne
  have hlt : y.val < 1 := lt_of_le_of_ne y.property.2 fun hval ↦ hne (Subtype.ext hval.symm)
  exact not_proximal_nat_sqIccOne_one hlt hy

/-- Under $x \mapsto x^2$ on $[0, 1]$, the interior point $1/2$ is not a distal point because it is
proximal to $0 \ne 1/2$. -/
theorem not_isDistalPt_nat_sqIccOne_half :
    ¬ AddAction.IsDistalPt ℕ (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by
  intro hdist
  have hp : AddAction.Proximal ℕ (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ⟨0, by norm_num⟩ :=
    proximal_nat_sqIccOne_zero (by norm_num)
  have heq := congrArg Subtype.val (hdist ⟨0, by norm_num⟩ hp)
  norm_num at heq

/-- Under $x \mapsto x^2$ on $[0, 1]$, the additive $\mathbb{N}$-action is not distal. -/
theorem not_isDistal_nat_sqIccOne :
    ¬ AddAction.IsDistal ℕ (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_isDistalPt_nat_sqIccOne_half (h.isDistalPt ⟨1 / 2, by norm_num⟩)

/-- Under $x \mapsto x^2$ on $[0, 1]$, the additive $\mathbb{N}$-action is not proximal. -/
theorem not_isProximalAction_nat_sqIccOne :
    ¬ AddAction.IsProximalAction ℕ (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_proximal_nat_sqIccOne_one (y := ⟨0, by norm_num⟩) (by norm_num)
    (h.proximal ⟨1, by norm_num⟩ ⟨0, by norm_num⟩)

end Dynamics

/-! ### Isometric, scaling, and `[Nontrivial]` existential witnesses -/

section Witnesses

open scoped Dynamics

namespace AddAction

/-- Isometric additive translations of $\mathbb{R}$ on $\mathbb{R}$ form a distal action. -/
instance instIsDistalRealSelf : AddAction.IsDistal ℝ ℝ := by
  rw [AddAction.isDistal_iff_forall_ne_exists_pos_forall_le_dist]
  intro x y hxy
  refine ⟨dist x y, dist_pos.mpr hxy, fun t ↦ ?_⟩
  rw [vadd_eq_add, vadd_eq_add, Real.dist_eq, Real.dist_eq]
  have hsub : t + x - (t + y) = x - y := by ring
  rw [hsub]

/-- The additive translation action of $\mathbb{R}$ on $\mathbb{R}$ is not proximal. -/
theorem not_isProximalAction_real_self : ¬ AddAction.IsProximalAction ℝ ℝ := by
  intro _
  exact not_subsingleton ℝ (AddAction.subsingleton_of_isDistal_of_isProximalAction (M := ℝ))

end AddAction

namespace MulAction

/-- Multiplicative scaling of $\mathbb{R}$ (as a monoid under multiplication) on $\mathbb{R}$ is a
proximal action because $0 \cdot x = 0 = 0 \cdot y$. -/
instance instIsProximalActionRealSelf : MulAction.IsProximalAction ℝ ℝ where
  proximal x y := by
    rw [MulAction.proximal_iff_forall_pos_exists_dist_lt]
    intro ε hε
    exact ⟨0, by simpa only [zero_smul, dist_self] using hε⟩

/-- Multiplicative scaling of $\mathbb{R}$ on $\mathbb{R}$ is not distal. -/
theorem not_isDistal_real_self : ¬ MulAction.IsDistal ℝ ℝ := by
  intro _
  exact not_subsingleton ℝ (MulAction.subsingleton_of_isDistal_of_isProximalAction (M := ℝ))

/-- Under the isometric sign action of $\mathbb{Z}^\times = \{1, -1\}$ on $\mathbb{R}$, every pair
of distinct points stays at constant positive distance, making `MulAction ℤˣ ℝ` distal. -/
instance instIsDistalUnitsIntReal : MulAction.IsDistal ℤˣ ℝ := by
  rw [MulAction.isDistal_iff_forall_ne_exists_pos_forall_le_dist]
  intro x y hxy
  refine ⟨dist x y, dist_pos.mpr hxy, fun u ↦ ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [one_smul, le_rfl]
  · have hneg : ∀ z : ℝ, (-1 : ℤˣ) • z = -z := fun z ↦ by
      rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
    rw [hneg x, hneg y, Real.dist_eq, Real.dist_eq]
    have hsub : -x - -y = -(x - y) := by ring
    rw [hsub, abs_neg]

end MulAction

/-- Positive `[Nontrivial]` non-vacuity witness for `AddAction.IsDistal`. -/
theorem AddAction.exists_nontrivial_isDistal :
    ∃ (M X : Type) (_ : AddGroup M) (_ : UniformSpace X) (_ : Nontrivial X) (_ : AddAction M X),
      AddAction.IsDistal M X :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` non-tautology witness for `AddAction.IsDistal` on a compact Hausdorff
phase space. -/
theorem AddAction.exists_nontrivial_not_isDistal :
    ∃ (M X : Type) (_ : AddMonoid M) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : AddAction M X), ¬ AddAction.IsDistal M X :=
  ⟨ℕ, Set.Icc (0 : ℝ) (1 / 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Dynamics.not_isDistal_nat_sqIccHalf⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `AddAction.IsProximalAction` on a compact
Hausdorff phase space. -/
theorem AddAction.exists_nontrivial_isProximalAction :
    ∃ (M X : Type) (_ : AddMonoid M) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : AddAction M X), AddAction.IsProximalAction M X :=
  ⟨ℕ, Set.Icc (0 : ℝ) (1 / 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Dynamics.isProximalAction_nat_sqIccHalf⟩

/-- Negative `[Nontrivial]` non-tautology witness for `AddAction.IsProximalAction` on a compact
Hausdorff phase space. -/
theorem AddAction.exists_nontrivial_not_isProximalAction :
    ∃ (M X : Type) (_ : AddMonoid M) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : AddAction M X), ¬ AddAction.IsProximalAction M X :=
  ⟨ℕ, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Dynamics.not_isProximalAction_nat_sqIccOne⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `AddAction.IsDistalPt` inside a non-distal
compact Hausdorff system. -/
theorem AddAction.exists_nontrivial_isDistalPt :
    ∃ (M X : Type) (_ : AddMonoid M) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : AddAction M X) (x : X),
      ¬ AddAction.IsDistal M X ∧ AddAction.IsDistalPt M x :=
  ⟨ℕ, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨1, by norm_num⟩, Dynamics.not_isDistal_nat_sqIccOne,
    Dynamics.isDistalPt_nat_sqIccOne_one⟩

/-- Negative `[Nontrivial]` non-tautology witness for `AddAction.IsDistalPt` on a compact Hausdorff
phase space. -/
theorem AddAction.exists_nontrivial_not_isDistalPt :
    ∃ (M X : Type) (_ : AddMonoid M) (_ : UniformSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : AddAction M X) (x : X), ¬ AddAction.IsDistalPt M x :=
  ⟨ℕ, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨1 / 2, by norm_num⟩, Dynamics.not_isDistalPt_nat_sqIccOne_half⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `MulAction.IsDistal` via a nontrivial group
action on $\mathbb{R}$. -/
theorem MulAction.exists_nontrivial_isDistal :
    ∃ (G X : Type) (_ : Group G) (_ : UniformSpace X) (_ : Nontrivial X) (_ : MulAction G X),
      MulAction.IsDistal G X :=
  ⟨ℤˣ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` non-tautology witness for `MulAction.IsDistal`. -/
theorem MulAction.exists_nontrivial_not_isDistal :
    ∃ (M X : Type) (_ : Monoid M) (_ : UniformSpace X) (_ : Nontrivial X) (_ : MulAction M X),
      ¬ MulAction.IsDistal M X :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    MulAction.not_isDistal_real_self⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `MulAction.IsProximalAction`. -/
theorem MulAction.exists_nontrivial_isProximalAction :
    ∃ (M X : Type) (_ : Monoid M) (_ : UniformSpace X) (_ : Nontrivial X) (_ : MulAction M X),
      MulAction.IsProximalAction M X :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` non-tautology witness for `MulAction.IsProximalAction`. -/
theorem MulAction.exists_nontrivial_not_isProximalAction :
    ∃ (G X : Type) (_ : Group G) (_ : UniformSpace X) (_ : Nontrivial X) (_ : MulAction G X),
      ¬ MulAction.IsProximalAction G X := by
  refine ⟨ℤˣ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ ?_⟩
  exact not_subsingleton ℝ (MulAction.subsingleton_of_isDistal_of_isProximalAction (M := ℤˣ))

/-- Positive `[Nontrivial]` non-vacuity witness for `MulAction.IsDistalPt`. -/
theorem MulAction.exists_nontrivial_isDistalPt :
    ∃ (G X : Type) (_ : Group G) (_ : UniformSpace X) (_ : Nontrivial X) (_ : MulAction G X)
      (x : X), MulAction.IsDistalPt G x :=
  ⟨ℤˣ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 1,
    MulAction.IsDistal.isDistalPt (M := ℤˣ) (1 : ℝ)⟩

/-- Negative `[Nontrivial]` non-tautology witness for `MulAction.IsDistalPt`. -/
theorem MulAction.exists_nontrivial_not_isDistalPt :
    ∃ (M X : Type) (_ : Monoid M) (_ : UniformSpace X) (_ : Nontrivial X) (_ : MulAction M X)
      (x : X), ¬ MulAction.IsDistalPt M x := by
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 1, fun hd ↦ ?_⟩
  have hp : MulAction.Proximal ℝ (1 : ℝ) 0 := MulAction.IsProximalAction.proximal (M := ℝ) 1 0
  exact one_ne_zero (hd 0 hp)

end Witnesses

end
