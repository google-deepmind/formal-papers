module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Dynamics.Transitive

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Linear Dynamics: Seminorm Unit Spheres, Hypercyclicity, and Li-Yorke Chaos

This module develops foundational definitions and characterizations for discrete topological
dynamics and linear dynamics of continuous linear operators on topological modules, locally convex
spaces, and seminormed or normed spaces:

- Unit spheres of seminorms (`Seminorm.unitSphere`), positivity (`Seminorm.pos_of_mem_unitSphere`),
  scalar normalizations and rescaling identities (`Seminorm.smul_inv_smul`,
  `Seminorm.cast_smul_inv_cast_smul`), and the metric unit sphere bridge
  (`Seminorm.unitSphere_normSeminorm`, `Seminorm.unitSphere_normSeminorm_eq_sphere`).
- Upward-directed seminorm families (`Dynamics.IsDirectedSeminormFamily`), bridged to
  `Subsingleton` (`Dynamics.isDirectedSeminormFamily_of_subsingleton`), `Directed`, `Monotone`, and
  finite suprema (`Dynamics.IsDirectedSeminormFamily.exists_finset_sup_le`).
- Discrete-time point transitivity, topological transitivity, topological mixing, and operator
  hypercyclicity (`Dynamics.IsTransitivePoint`, `Dynamics.IsPointTransitive`,
  `Dynamics.IsTopologicallyTransitive`, `Dynamics.IsTopologicallyMixing`,
  `Dynamics.IsHypercyclicVector`, `Dynamics.IsHypercyclic`), bridged to preimages, iterated operator
  powers (`Dynamics.clm_pow_apply_eq_iterate`), and monoid actions
  (`Dynamics.isTopologicallyTransitive_clm_iff_mulAction`).
- Li-Yorke pairs and Li-Yorke chaotic continuous linear operators (`Dynamics.IsLiYorkePair`,
  `Dynamics.IsLiYorkeChaotic`), including the `Filter.Frequently` proximal and Li-Yorke
  characterizations on $T_1$ spaces
  (`Dynamics.forall_nhds_exists_one_le_clm_pow_sub_mem_iff_frequently`,
  `Dynamics.isLiYorkePair_iff_frequently`) and nontrivial positive and negative witnesses.

## Main declarations

- `Seminorm.unitSphere`: the unit sphere $\{x \in X \mid p(x) = 1\}$ of a seminorm $p$.
- `Dynamics.IsDirectedSeminormFamily`: upward directedness of a `SeminormFamily 𝕜 X ι`.
- `Dynamics.IsTransitivePoint`, `Dynamics.IsPointTransitive`: dense forward orbits for discrete maps
  $f : X \to X$.
- `Dynamics.IsTopologicallyTransitive`, `Dynamics.IsTopologicallyMixing`: topological transitivity
  and mixing for discrete maps $f : X \to X$.
- `Dynamics.clm_pow_apply_eq_iterate`: `(T ^ n) x = (⇑T)^[n] x` for continuous linear endomorphisms
  on topological modules.
- `Dynamics.IsHypercyclicVector`, `Dynamics.IsHypercyclic`: hypercyclic vectors and hypercyclic
  continuous linear operators $T : X \to_L[\mathbb{K}] X$ on topological modules.
- `Dynamics.isTopologicallyTransitive_clm_iff_mulAction`: equivalence between
  `Dynamics.IsTopologicallyTransitive (⇑T)` and
  `MulAction.IsTopologicallyTransitive (Submonoid.powers T.toLinearMap) X`.
- `Dynamics.IsLiYorkePair`, `Dynamics.IsLiYorkeChaotic`: Li-Yorke pairs and Li-Yorke chaotic
  continuous linear operators, together with
  `Dynamics.forall_nhds_exists_one_le_clm_pow_sub_mem_iff_frequently` and
  `Dynamics.isLiYorkePair_iff_frequently`.

## References

* Mayara Antunes, Bernardo Carvalho, Margoth Tacuri, *Sensitivity, local stable/unstable sets
  and shadowing*, arXiv:2012.08894 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

section SeminormUnitSphere

namespace Seminorm

variable {𝕜 X : Type*} [SeminormedRing 𝕜] [AddGroup X] [SMul 𝕜 X]

/-- The unit sphere $\{x \in X \mid p(x) = 1\}$ of a seminorm $p$ on an additive group $X$ with a
$\mathbb{K}$-scalar action. -/
def unitSphere (p : Seminorm 𝕜 X) : Set X :=
  {x : X | p x = 1}

/-- Definitional equality for `Seminorm.unitSphere`. -/
lemma unitSphere_def (p : Seminorm 𝕜 X) : p.unitSphere = {x : X | p x = 1} :=
  rfl

/-- Equivalence characterizing membership in `Seminorm.unitSphere`. -/
@[simp, grind =]
lemma mem_unitSphere_iff {p : Seminorm 𝕜 X} {x : X} : x ∈ p.unitSphere ↔ p x = 1 :=
  Iff.rfl

/-- Zero never belongs to the unit sphere of a seminorm. -/
lemma zero_notMem_unitSphere (p : Seminorm 𝕜 X) : (0 : X) ∉ p.unitSphere := by
  simp

/-- Every vector on the unit sphere of a seminorm is nonzero. -/
lemma ne_zero_of_mem_unitSphere {p : Seminorm 𝕜 X} {x : X} (hx : x ∈ p.unitSphere) : x ≠ 0 := by
  rintro rfl
  exact p.zero_notMem_unitSphere hx

/-- Every vector on the unit sphere of a seminorm has strictly positive seminorm. -/
lemma pos_of_mem_unitSphere {p : Seminorm 𝕜 X} {x : X} (hx : x ∈ p.unitSphere) : 0 < p x := by
  rw [mem_unitSphere_iff.mp hx]
  exact zero_lt_one

/-- The unit sphere of a seminorm is symmetric under negation. -/
lemma neg_mem_unitSphere_iff {p : Seminorm 𝕜 X} {x : X} : -x ∈ p.unitSphere ↔ x ∈ p.unitSphere := by
  simp [map_neg_eq_map]

/-- Scaling a unit-sphere vector by a scalar of norm $1$ preserves membership in the unit sphere. -/
lemma smul_mem_unitSphere_of_norm_eq_one {p : Seminorm 𝕜 X} {c : 𝕜} {x : X}
    (hc : ‖c‖ = 1) (hx : x ∈ p.unitSphere) :
    c • x ∈ p.unitSphere := by
  rw [mem_unitSphere_iff, map_smul_eq_mul, hc, one_mul, mem_unitSphere_iff.mp hx]

end Seminorm

end SeminormUnitSphere

section NormSeminormUnitSphere

namespace Seminorm

variable {𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- On a seminormed space $X$ over a normed field $\mathbb{K}$, the unit sphere of
`normSeminorm 𝕜 X` coincides with `{x : X | ‖x‖ = 1}`. -/
@[simp]
lemma unitSphere_normSeminorm : (normSeminorm 𝕜 X).unitSphere = {x : X | ‖x‖ = 1} := by
  ext x
  simp

/-- On a seminormed space $X$ over a normed field $\mathbb{K}$, the unit sphere of
`normSeminorm 𝕜 X` coincides with `Metric.sphere (0 : X) 1`. -/
lemma unitSphere_normSeminorm_eq_sphere :
    (normSeminorm 𝕜 X).unitSphere = Metric.sphere (0 : X) 1 := by
  ext x
  simp

end Seminorm

end NormSeminormUnitSphere

section SeminormScalarNormalization

namespace Seminorm

/-- Normalizing a vector $x \in X$ with $p(x) \ne 0$ by the real scalar $(p(x))^{-1}$ places it on
the unit sphere of $p$, whenever the $\mathbb{R}$-action factors through a normed
$\mathbb{R}$-space $\mathbb{K}$. -/
lemma inv_smul_real_mem_unitSphere {𝕜 X : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    {p : Seminorm 𝕜 X} {x : X} (hx : p x ≠ 0) :
    (p x)⁻¹ • x ∈ p.unitSphere := by
  rw [mem_unitSphere_iff, ← smul_one_smul 𝕜 (p x)⁻¹ x, map_smul_eq_mul, norm_smul, norm_one,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (apply_nonneg p x)),
    inv_mul_cancel₀ hx]

/-- Rescaling the real-normalized vector $(p(x))^{-1} \cdot x$ by $p(x)$ recovers $x$ whenever
$p(x) \ne 0$. -/
lemma smul_inv_smul {𝕜 X : Type*} [SeminormedRing 𝕜] [AddGroup X] [SMul 𝕜 X] [MulAction ℝ X]
    {p : Seminorm 𝕜 X} {x : X} (hx : p x ≠ 0) :
    p x • ((p x)⁻¹ • x) = x :=
  smul_inv_smul₀ hx x

/-- Over an `RCLike` scalar field $\mathbb{K}$, normalizing $x \in X$ with $p(x) \ne 0$ by
$((p(x) : \mathbb{K}))^{-1}$ places it on the unit sphere of $p$. -/
lemma inv_cast_smul_mem_unitSphere {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {p : Seminorm 𝕜 X} {x : X} (hx : p x ≠ 0) :
    ((p x : 𝕜))⁻¹ • x ∈ p.unitSphere := by
  rw [mem_unitSphere_iff, map_smul_eq_mul, norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (apply_nonneg p x), inv_mul_cancel₀ hx]

/-- Over an `RCLike` scalar field $\mathbb{K}$, rescaling $((p(x) : \mathbb{K}))^{-1} \cdot x$ by
$(p(x) : \mathbb{K})$ recovers $x$ whenever $p(x) \ne 0$. -/
lemma cast_smul_inv_cast_smul {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {p : Seminorm 𝕜 X} {x : X} (hx : p x ≠ 0) :
    (p x : 𝕜) • (((p x : 𝕜))⁻¹ • x) = x :=
  smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr hx) x

end Seminorm

end SeminormScalarNormalization

section DirectedSeminormFamily

namespace Dynamics

/-- A family of seminorms $p : \mathrm{SeminormFamily}\ \mathbb{K}\ X\ \iota$ is upward directed if
for every $i, j \in \iota$ there exists $k \in \iota$ such that $p_i \le p_k$ and $p_j \le p_k$. -/
def IsDirectedSeminormFamily {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ι) : Prop :=
  ∀ i j : ι, ∃ k : ι, p i ≤ p k ∧ p j ≤ p k

/-- Definitional equality for `Dynamics.IsDirectedSeminormFamily`. -/
lemma isDirectedSeminormFamily_def {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (p : SeminormFamily 𝕜 X ι) :
    IsDirectedSeminormFamily p = (∀ i j : ι, ∃ k : ι, p i ≤ p k ∧ p j ≤ p k) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsDirectedSeminormFamily`. -/
@[simp, grind =]
lemma isDirectedSeminormFamily_iff {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {p : SeminormFamily 𝕜 X ι} :
    IsDirectedSeminormFamily p ↔ ∀ i j : ι, ∃ k : ι, p i ≤ p k ∧ p j ≤ p k :=
  Iff.rfl

/-- `Dynamics.IsDirectedSeminormFamily p` is equivalent to `Directed (· ≤ ·) p`. -/
lemma isDirectedSeminormFamily_iff_directed {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {p : SeminormFamily 𝕜 X ι} :
    IsDirectedSeminormFamily p ↔ Directed (· ≤ ·) p :=
  Iff.rfl

/-- Any seminorm family indexed by a subsingleton type is upward directed. -/
lemma isDirectedSeminormFamily_of_subsingleton {𝕜 X ι : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Subsingleton ι] (p : SeminormFamily 𝕜 X ι) :
    IsDirectedSeminormFamily p :=
  fun i j ↦ ⟨i, le_rfl, (Subsingleton.elim j i).symm ▸ le_rfl⟩

end Dynamics

/-- Any monotone seminorm family indexed by a preordered upward-directed type is upward directed. -/
lemma _root_.Monotone.isDirectedSeminormFamily {𝕜 X ι : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Preorder ι] [IsDirectedOrder ι]
    {p : SeminormFamily 𝕜 X ι} (hp : Monotone p) :
    Dynamics.IsDirectedSeminormFamily p :=
  hp.directed_le

namespace Dynamics

/-- For an upward-directed seminorm family $p$ on a nonempty index type $\iota$, every finite
supremum $\sup_{i \in s} p_i$ is bounded above by a single seminorm $p_k$ from the family. -/
lemma IsDirectedSeminormFamily.exists_finset_sup_le {𝕜 X ι : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Nonempty ι] {p : SeminormFamily 𝕜 X ι}
    (hp : IsDirectedSeminormFamily p) (s : Finset ι) :
    ∃ k : ι, s.sup p ≤ p k := by
  obtain ⟨k, hk⟩ := (isDirectedSeminormFamily_iff_directed.mp hp).finset_le s
  exact ⟨k, Finset.sup_le hk⟩

end Dynamics

end DirectedSeminormFamily

section TopologicalDynamics

namespace Dynamics

variable {X : Type*} [TopologicalSpace X]

/-- A point $x \in X$ is a transitive point for a discrete dynamical system $f : X \to X$ if its
forward orbit $\{f^{[n]}(x) \mid n \in \mathbb{N}\}$ is dense in $X$. -/
def IsTransitivePoint (f : X → X) (x : X) : Prop :=
  Dense (Set.range fun n : ℕ ↦ f^[n] x)

/-- Definitional equality for `Dynamics.IsTransitivePoint`. -/
lemma isTransitivePoint_def (f : X → X) (x : X) :
    IsTransitivePoint f x = Dense (Set.range fun n : ℕ ↦ f^[n] x) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsTransitivePoint`. -/
@[simp, grind =]
lemma isTransitivePoint_iff {f : X → X} {x : X} :
    IsTransitivePoint f x ↔ Dense (Set.range fun n : ℕ ↦ f^[n] x) :=
  Iff.rfl

/-- A discrete dynamical system $f : X \to X$ is point-transitive if it admits at least one
transitive point in $X$. -/
def IsPointTransitive (f : X → X) : Prop :=
  ∃ x : X, IsTransitivePoint f x

/-- Definitional equality for `Dynamics.IsPointTransitive`. -/
lemma isPointTransitive_def (f : X → X) :
    IsPointTransitive f = (∃ x : X, IsTransitivePoint f x) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsPointTransitive`. -/
@[simp, grind =]
lemma isPointTransitive_iff {f : X → X} :
    IsPointTransitive f ↔ ∃ x : X, IsTransitivePoint f x :=
  Iff.rfl

/-- A discrete dynamical system $f : X \to X$ is topologically transitive if for every pair of
nonempty open sets $U, V \subseteq X$, there exists $n \in \mathbb{N}$ such that
$f^{[n]}(U) \cap V$ is nonempty. -/
def IsTopologicallyTransitive (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, (f^[n] '' U ∩ V).Nonempty

/-- Definitional equality for `Dynamics.IsTopologicallyTransitive`. -/
lemma isTopologicallyTransitive_def (f : X → X) :
    IsTopologicallyTransitive f =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, (f^[n] '' U ∩ V).Nonempty) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsTopologicallyTransitive`. -/
@[simp, grind =]
lemma isTopologicallyTransitive_iff {f : X → X} :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, (f^[n] '' U ∩ V).Nonempty :=
  Iff.rfl

/-- Preimage characterization of `Dynamics.IsTopologicallyTransitive` for a discrete dynamical
system $f : X \to X$. -/
lemma isTopologicallyTransitive_iff_preimage {f : X → X} :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, (U ∩ f^[n] ⁻¹' V).Nonempty := by
  simp only [isTopologicallyTransitive_iff, Set.image_inter_nonempty_iff]

/-- A discrete dynamical system $f : X \to X$ is topologically mixing if for every pair of nonempty
open sets $U, V \subseteq X$, there exists $N \in \mathbb{N}$ such that $f^{[n]}(U) \cap V$ is
nonempty for all $n \ge N$. -/
def IsTopologicallyMixing (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ N : ℕ, ∀ n ≥ N, (f^[n] '' U ∩ V).Nonempty

/-- Definitional equality for `Dynamics.IsTopologicallyMixing`. -/
lemma isTopologicallyMixing_def (f : X → X) :
    IsTopologicallyMixing f =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N : ℕ, ∀ n ≥ N, (f^[n] '' U ∩ V).Nonempty) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsTopologicallyMixing`. -/
@[simp, grind =]
lemma isTopologicallyMixing_iff {f : X → X} :
    IsTopologicallyMixing f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N : ℕ, ∀ n ≥ N, (f^[n] '' U ∩ V).Nonempty :=
  Iff.rfl

/-- Preimage characterization of `Dynamics.IsTopologicallyMixing` for a discrete dynamical system
$f : X \to X$. -/
lemma isTopologicallyMixing_iff_preimage {f : X → X} :
    IsTopologicallyMixing f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N : ℕ, ∀ n ≥ N, (U ∩ f^[n] ⁻¹' V).Nonempty := by
  simp only [isTopologicallyMixing_iff, Set.image_inter_nonempty_iff]

/-- Every topologically mixing map $f : X \to X$ is topologically transitive. -/
lemma IsTopologicallyMixing.isTopologicallyTransitive {f : X → X}
    (hf : IsTopologicallyMixing f) : IsTopologicallyTransitive f := fun U V hU hUne hV hVne ↦ by
  obtain ⟨N, hN⟩ := hf U V hU hUne hV hVne
  exact ⟨N, hN N le_rfl⟩

end Dynamics

end TopologicalDynamics

section HypercyclicityAndCLMBridges

namespace Dynamics

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- Iterated operator powers `(T ^ n) x` of a continuous linear operator `T : X →L[𝕜] X` on a
topological module $X$ agree pointwise with functional iterates `(⇑T)^[n] x`. -/
lemma clm_pow_apply_eq_iterate (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) x = (⇑T)^[n] x :=
  congrFun (FunLike.coe_pow_eq_iterate T n) x

private lemma toLinearMap_pow_apply (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    (T.toLinearMap ^ n) x = (T ^ n) x := by
  rw [pow_apply_eq_iterate, clm_pow_apply_eq_iterate]
  rfl

/-- A vector $x \in X$ in a topological module $X$ is a hypercyclic vector for a continuous linear
operator $T : X \to_L[\mathbb{K}] X$ if its forward orbit $\{(T^n)(x) \mid n \in \mathbb{N}\}$ is
dense in $X$. -/
def IsHypercyclicVector (T : X →L[𝕜] X) (x : X) : Prop :=
  Dense (Set.range fun n : ℕ ↦ (T ^ n) x)

/-- Definitional equality for `Dynamics.IsHypercyclicVector`. -/
lemma isHypercyclicVector_def (T : X →L[𝕜] X) (x : X) :
    IsHypercyclicVector T x = Dense (Set.range fun n : ℕ ↦ (T ^ n) x) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsHypercyclicVector`. -/
@[simp, grind =]
lemma isHypercyclicVector_iff {T : X →L[𝕜] X} {x : X} :
    IsHypercyclicVector T x ↔ Dense (Set.range fun n : ℕ ↦ (T ^ n) x) :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
hypercyclic if it admits at least one hypercyclic vector in $X$. -/
def IsHypercyclic (T : X →L[𝕜] X) : Prop :=
  ∃ x : X, IsHypercyclicVector T x

/-- Definitional equality for `Dynamics.IsHypercyclic`. -/
lemma isHypercyclic_def (T : X →L[𝕜] X) :
    IsHypercyclic T = (∃ x : X, IsHypercyclicVector T x) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsHypercyclic`. -/
@[simp, grind =]
lemma isHypercyclic_iff {T : X →L[𝕜] X} :
    IsHypercyclic T ↔ ∃ x : X, IsHypercyclicVector T x :=
  Iff.rfl

/-- On a topological module $X$, a vector $x \in X$ is hypercyclic for
$T : X \to_L[\mathbb{K}] X$ if and only if $x$ is a transitive point of the underlying map
$T : X \to X$. -/
lemma isHypercyclicVector_iff_isTransitivePoint (T : X →L[𝕜] X) (x : X) :
    IsHypercyclicVector T x ↔ IsTransitivePoint (⇑T) x := by
  simp only [isHypercyclicVector_iff, isTransitivePoint_iff, clm_pow_apply_eq_iterate]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
hypercyclic if and only if its underlying map $T : X \to X$ is point-transitive. -/
lemma isHypercyclic_iff_isPointTransitive (T : X →L[𝕜] X) :
    IsHypercyclic T ↔ IsPointTransitive (⇑T) := by
  simp only [isHypercyclic_iff, isPointTransitive_iff, isHypercyclicVector_iff_isTransitivePoint]

/-- Operator-power characterization of `Dynamics.IsTopologicallyTransitive` for a continuous linear
operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$. -/
lemma isTopologicallyTransitive_clm_iff (T : X →L[𝕜] X) :
    IsTopologicallyTransitive (⇑T) ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, (⇑(T ^ n) '' U ∩ V).Nonempty := by
  simp only [isTopologicallyTransitive_iff, FunLike.coe_pow_eq_iterate T]

/-- Operator-power preimage characterization of `Dynamics.IsTopologicallyTransitive` for a
continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$. -/
lemma isTopologicallyTransitive_clm_iff_preimage (T : X →L[𝕜] X) :
    IsTopologicallyTransitive (⇑T) ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, (U ∩ ⇑(T ^ n) ⁻¹' V).Nonempty := by
  simp only [isTopologicallyTransitive_clm_iff, Set.image_inter_nonempty_iff]

/-- The underlying map of a continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological
module $X$ is topologically transitive if and only if the monoid action of
`Submonoid.powers T.toLinearMap` on $X$ satisfies `MulAction.IsTopologicallyTransitive`. -/
lemma isTopologicallyTransitive_clm_iff_mulAction (T : X →L[𝕜] X) :
    IsTopologicallyTransitive (⇑T) ↔
      MulAction.IsTopologicallyTransitive (Submonoid.powers T.toLinearMap) X := by
  rw [isTopologicallyTransitive_clm_iff, MulAction.isTopologicallyTransitive_iff]
  constructor
  · intro h U V hU hUne hV hVne
    obtain ⟨n, _, ⟨x, hxU, rfl⟩, hyV⟩ := h U V hU hUne hV hVne
    refine ⟨⟨T.toLinearMap ^ n, n, rfl⟩, (T ^ n) x, ?_, hyV⟩
    exact ⟨x, hxU, toLinearMap_pow_apply T n x⟩
  · intro h U V hU hUne hV hVne
    obtain ⟨⟨_, n, rfl⟩, _, ⟨x, hxU, rfl⟩, hyV⟩ := h hU hUne hV hVne
    refine ⟨n, (T.toLinearMap ^ n) x, ⟨x, hxU, ?_⟩, hyV⟩
    exact (toLinearMap_pow_apply T n x).symm

/-- Operator-power characterization of `Dynamics.IsTopologicallyMixing` for a continuous linear
operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$. -/
lemma isTopologicallyMixing_clm_iff (T : X →L[𝕜] X) :
    IsTopologicallyMixing (⇑T) ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N : ℕ, ∀ n ≥ N, (⇑(T ^ n) '' U ∩ V).Nonempty := by
  simp only [isTopologicallyMixing_iff, FunLike.coe_pow_eq_iterate T]

/-- Operator-power preimage characterization of `Dynamics.IsTopologicallyMixing` for a continuous
linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$. -/
lemma isTopologicallyMixing_clm_iff_preimage (T : X →L[𝕜] X) :
    IsTopologicallyMixing (⇑T) ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N : ℕ, ∀ n ≥ N, (U ∩ ⇑(T ^ n) ⁻¹' V).Nonempty := by
  simp only [isTopologicallyMixing_clm_iff, Set.image_inter_nonempty_iff]

end Dynamics

end HypercyclicityAndCLMBridges

section LiYorkeChaos

namespace Dynamics

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- Two points $x, y \in X$ form a Li-Yorke pair for a continuous linear operator
$T : X \to_L[\mathbb{K}] X$ on a topological module $X$ equipped with an additive group structure
if:
(1) for every neighborhood $V$ of $0$ there exists $n \ge 1$ such that $T^n x - T^n y \in V$; and
(2) there exists a neighborhood $U$ of $0$ such that $T^n x - T^n y \notin U$ frequently as
$n \to \infty$. -/
def IsLiYorkePair (T : X →L[𝕜] X) (x y : X) : Prop :=
  (∀ V ∈ nhds (0 : X), ∃ n : ℕ, 1 ≤ n ∧ (T ^ n) x - (T ^ n) y ∈ V) ∧
    ∃ U ∈ nhds (0 : X), ∃ᶠ n : ℕ in Filter.atTop, (T ^ n) x - (T ^ n) y ∉ U

/-- Definitional equality for `Dynamics.IsLiYorkePair`. -/
lemma isLiYorkePair_def (T : X →L[𝕜] X) (x y : X) :
    IsLiYorkePair T x y =
      ((∀ V ∈ nhds (0 : X), ∃ n : ℕ, 1 ≤ n ∧ (T ^ n) x - (T ^ n) y ∈ V) ∧
        ∃ U ∈ nhds (0 : X), ∃ᶠ n : ℕ in Filter.atTop, (T ^ n) x - (T ^ n) y ∉ U) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsLiYorkePair`. -/
@[simp, grind =]
lemma isLiYorkePair_iff {T : X →L[𝕜] X} {x y : X} :
    IsLiYorkePair T x y ↔
      (∀ V ∈ nhds (0 : X), ∃ n : ℕ, 1 ≤ n ∧ (T ^ n) x - (T ^ n) y ∈ V) ∧
        ∃ U ∈ nhds (0 : X), ∃ᶠ n : ℕ in Filter.atTop, (T ^ n) x - (T ^ n) y ∉ U :=
  Iff.rfl

/-- No vector forms a Li-Yorke pair with itself. -/
lemma not_isLiYorkePair_self (T : X →L[𝕜] X) (x : X) : ¬ IsLiYorkePair T x x := by
  rintro ⟨_, U, hU, hfreq⟩
  exact hfreq (Filter.Eventually.of_forall fun _ hmem ↦ hmem (by simpa using mem_of_mem_nhds hU))

/-- The two components of any Li-Yorke pair are distinct. -/
lemma IsLiYorkePair.ne {T : X →L[𝕜] X} {x y : X} (h : IsLiYorkePair T x y) : x ≠ y := by
  rintro rfl
  exact not_isLiYorkePair_self T x h

/-- By linearity, $(x, y)$ is a Li-Yorke pair for $T$ if and only if $(x - y, 0)$ is a Li-Yorke
pair for $T$. -/
lemma isLiYorkePair_iff_sub_zero (T : X →L[𝕜] X) (x y : X) :
    IsLiYorkePair T x y ↔ IsLiYorkePair T (x - y) 0 := by
  simp only [isLiYorkePair_iff, map_sub, map_zero, sub_zero]

/-- Symmetry of `Dynamics.IsLiYorkePair` when negation on $X$ is continuous. -/
lemma IsLiYorkePair.symm [ContinuousNeg X] {T : X →L[𝕜] X} {x y : X}
    (h : IsLiYorkePair T x y) : IsLiYorkePair T y x := by
  rcases h with ⟨h1, U, hU, h2⟩
  have hneg_nhds : ∀ W ∈ nhds (0 : X), (Neg.neg ⁻¹' W) ∈ nhds (0 : X) := fun W hW ↦ by
    simpa using continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hW)
  refine ⟨fun V hV ↦ ?_, Neg.neg ⁻¹' U, hneg_nhds U hU, ?_⟩
  · obtain ⟨n, hn, hmem⟩ := h1 (Neg.neg ⁻¹' V) (hneg_nhds V hV)
    exact ⟨n, hn, by simpa [neg_sub] using hmem⟩
  · exact h2.mono fun _ hn hmem ↦ hn (by simpa [neg_sub] using hmem)

/-- Commutativity of `Dynamics.IsLiYorkePair` when negation on $X$ is continuous. -/
lemma isLiYorkePair_comm [ContinuousNeg X] (T : X →L[𝕜] X) (x y : X) :
    IsLiYorkePair T x y ↔ IsLiYorkePair T y x :=
  ⟨IsLiYorkePair.symm, IsLiYorkePair.symm⟩

/-- On a $T_1$ topological module $X$ equipped with an additive group structure, the proximal
condition that $T^n x - T^n y$ visits every neighborhood of $0$ at some integer $n \ge 1$ holds if
and only if $T^n x - T^n y$ visits every neighborhood of $0$ frequently as $n \to \infty$. -/
theorem forall_nhds_exists_one_le_clm_pow_sub_mem_iff_frequently [T1Space X]
    (T : X →L[𝕜] X) (x y : X) :
    (∀ V ∈ nhds (0 : X), ∃ n : ℕ, 1 ≤ n ∧ (T ^ n) x - (T ^ n) y ∈ V) ↔
      ∀ V ∈ nhds (0 : X), ∃ᶠ n : ℕ in Filter.atTop, (T ^ n) x - (T ^ n) y ∈ V := by
  refine ⟨fun h V hV ↦ ?_, fun h V hV ↦ ?_⟩
  · by_cases hzero : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ (T ^ n₀) (x - y) = 0
    · obtain ⟨n₀, _, hn₀⟩ := hzero
      refine (Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩).frequently
      have hpow : (T ^ n) (x - y) = (T ^ (n - n₀)) ((T ^ n₀) (x - y)) := by
        rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hn]
      rw [← map_sub, hpow, hn₀, map_zero]
      exact mem_of_mem_nhds hV
    · have hz_ne : ∀ k : ℕ, 1 ≤ k → (T ^ k) (x - y) ≠ 0 :=
        fun k hk hk0 ↦ hzero ⟨k, hk, hk0⟩
      rw [Filter.frequently_atTop]
      intro N
      let F : Set X := (fun k : ℕ ↦ (T ^ k) (x - y)) '' (Finset.Ico 1 N : Set ℕ)
      have hF_closed : IsClosed F :=
        ((Finset.finite_toSet (Finset.Ico 1 N)).image _).isClosed
      have h0_notMem : (0 : X) ∉ F := by
        rintro ⟨k, hk, hkz⟩
        exact hz_ne k (Finset.mem_Ico.mp (Finset.mem_coe.mp hk)).1 hkz
      have hVF : V ∩ Fᶜ ∈ nhds (0 : X) :=
        Filter.inter_mem hV (hF_closed.isOpen_compl.mem_nhds h0_notMem)
      obtain ⟨n, hn1, hnV, hnF⟩ := h (V ∩ Fᶜ) hVF
      refine ⟨n, ?_, hnV⟩
      by_contra hlt
      exact hnF ⟨n, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hn1, Nat.lt_of_not_ge hlt⟩),
        map_sub (T ^ n) x y⟩
  · obtain ⟨n, hn, hnV⟩ := Filter.frequently_atTop.mp (h V hV) 1
    exact ⟨n, hn, hnV⟩

/-- On a $T_1$ topological module $X$ equipped with an additive group structure, $(x, y)$ is a
Li-Yorke pair for $T$ if and only if $T^n x - T^n y$ both enters every neighborhood of $0$
frequently and avoids some neighborhood of $0$ frequently as $n \to \infty$. -/
theorem isLiYorkePair_iff_frequently [T1Space X] (T : X →L[𝕜] X) (x y : X) :
    IsLiYorkePair T x y ↔
      (∀ V ∈ nhds (0 : X), ∃ᶠ n : ℕ in Filter.atTop, (T ^ n) x - (T ^ n) y ∈ V) ∧
        ∃ U ∈ nhds (0 : X), ∃ᶠ n : ℕ in Filter.atTop, (T ^ n) x - (T ^ n) y ∉ U := by
  rw [isLiYorkePair_iff, forall_nhds_exists_one_le_clm_pow_sub_mem_iff_frequently]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ equipped
with an additive group structure is Li-Yorke chaotic if there exists an uncountable scrambled set
$S \subseteq X$ whose distinct pairs are Li-Yorke pairs for $T$. -/
def IsLiYorkeChaotic (T : X →L[𝕜] X) : Prop :=
  ∃ S : Set X, ¬ S.Countable ∧ S.Pairwise (IsLiYorkePair T)

/-- Definitional equality for `Dynamics.IsLiYorkeChaotic`. -/
lemma isLiYorkeChaotic_def (T : X →L[𝕜] X) :
    IsLiYorkeChaotic T = (∃ S : Set X, ¬ S.Countable ∧ S.Pairwise (IsLiYorkePair T)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsLiYorkeChaotic`. -/
@[simp, grind =]
lemma isLiYorkeChaotic_iff {T : X →L[𝕜] X} :
    IsLiYorkeChaotic T ↔ ∃ S : Set X, ¬ S.Countable ∧ S.Pairwise (IsLiYorkePair T) :=
  Iff.rfl

end Dynamics

end LiYorkeChaos

section SeminormWitnesses

namespace Seminorm

/-- Positive `[Nontrivial]` witness for `Seminorm.unitSphere`. -/
theorem exists_mem_unitSphere :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (p : Seminorm ℝ X) (x : X), x ∈ p.unitSphere :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, normSeminorm ℝ ℝ, 1, by simp⟩

/-- Negative `[Nontrivial]` witness for `Seminorm.unitSphere`. -/
theorem exists_notMem_unitSphere :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (p : Seminorm ℝ X) (x : X) (_ : x ≠ 0), x ∉ p.unitSphere :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, normSeminorm ℝ ℝ, 2, by norm_num, by simp⟩

end Seminorm

namespace Dynamics

/-- Positive `[Nontrivial]` witness for `Dynamics.IsDirectedSeminormFamily`. -/
theorem exists_isDirectedSeminormFamily :
    ∃ (X ι : Type) (_ : Nontrivial X) (_ : Nontrivial ι) (_ : AddCommGroup X) (_ : Module ℝ X)
      (p : SeminormFamily ℝ X ι), IsDirectedSeminormFamily p := by
  refine ⟨ℝ × ℝ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun n ↦ (n + 1 : ℕ) • normSeminorm ℝ (ℝ × ℝ), ?_⟩
  exact Monotone.isDirectedSeminormFamily fun i j hij x ↦ by
    simp only [_root_.smul_apply, nsmul_eq_mul]
    have hx : 0 ≤ normSeminorm ℝ (ℝ × ℝ) x := apply_nonneg _ _
    have hij' : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_right hij 1)
    exact mul_le_mul_of_nonneg_right hij' hx

/-- Negative `[Nontrivial]` witness for `Dynamics.IsDirectedSeminormFamily`: the two coordinate
seminorms on $\mathbb{R} \times \mathbb{R}$ are incomparable. -/
theorem exists_not_isDirectedSeminormFamily :
    ∃ (X ι : Type) (_ : Nontrivial X) (_ : Nontrivial ι) (_ : AddCommGroup X) (_ : Module ℝ X)
      (p : SeminormFamily ℝ X ι), ¬ IsDirectedSeminormFamily p := by
  let p : SeminormFamily ℝ (ℝ × ℝ) Bool := fun b ↦
    if b then (normSeminorm ℝ ℝ).comp (LinearMap.fst ℝ ℝ ℝ)
    else (normSeminorm ℝ ℝ).comp (LinearMap.snd ℝ ℝ ℝ)
  refine ⟨ℝ × ℝ, Bool, inferInstance, inferInstance, inferInstance, inferInstance, p, ?_⟩
  rw [isDirectedSeminormFamily_iff]
  intro h
  obtain ⟨b, hb1, hb2⟩ := h true false
  cases b
  · have hle := hb1 (1, 0)
    simp [p] at hle
    linarith
  · have hle := hb2 (0, 1)
    simp [p] at hle
    linarith

end Dynamics

end SeminormWitnesses

section DynamicalWitnesses

namespace Dynamics

private def piLeftShift : (ℕ → ℝ) →L[ℝ] (ℕ → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (k + 1)

private lemma piLeftShift_pow_apply (n : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    (piLeftShift ^ n) x k = x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
    simp [piLeftShift, Nat.add_assoc]

private lemma isTopologicallyMixing_piLeftShift :
    IsTopologicallyMixing (⇑piLeftShift) := by
  rw [isTopologicallyMixing_clm_iff]
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨IU, uU, huU, hsubU⟩ := isOpen_pi_iff.mp hU u hu
  obtain ⟨IV, uV, huV, hsubV⟩ := isOpen_pi_iff.mp hV v hv
  let N := IU.sup id + 1
  refine ⟨N, fun n hn ↦ ?_⟩
  let w : ℕ → ℝ := fun k ↦ if k < n then u k else v (k - n)
  have hwU : w ∈ U := hsubU fun k hk ↦ by
    have hlt : k < n := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) hn
    simpa [w, hlt] using (huU k hk).2
  have hwV : (piLeftShift ^ n) w ∈ V := hsubV fun k hk ↦ by
    have hge : ¬ k + n < n := by omega
    simpa [piLeftShift_pow_apply, w, hge] using (huV k hk).2
  exact ⟨(piLeftShift ^ n) w, ⟨w, hwU, rfl⟩, hwV⟩

private lemma exists_isHypercyclicVector_piLeftShift :
    ∃ x : ℕ → ℝ, IsHypercyclicVector piLeftShift x := by
  let B := {U : Set (ℕ → ℝ) | U ∈ TopologicalSpace.countableBasis (ℕ → ℝ) ∧ U.Nonempty}
  have hB : B.Countable :=
    (TopologicalSpace.countable_countableBasis (ℕ → ℝ)).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  let G : B → Set (ℕ → ℝ) := fun b ↦ ⋃ n : ℕ, (⇑piLeftShift)^[n] ⁻¹' b.val
  have hopen : ∀ b : B, IsOpen (G b) := fun b ↦ isOpen_iUnion fun n ↦
    ((TopologicalSpace.isBasis_countableBasis (ℕ → ℝ)).isOpen b.property.1).preimage
      (piLeftShift.continuous.iterate n)
  have hdense : ∀ b : B, Dense (G b) := fun b ↦
    (TopologicalSpace.isBasis_countableBasis (ℕ → ℝ)).dense_iff.mpr fun V hV hVne ↦ by
      obtain ⟨n, _, ⟨y, hyV, rfl⟩, hyU⟩ :=
        isTopologicallyMixing_piLeftShift.isTopologicallyTransitive V b.val
          ((TopologicalSpace.isBasis_countableBasis (ℕ → ℝ)).isOpen hV) hVne
          ((TopologicalSpace.isBasis_countableBasis (ℕ → ℝ)).isOpen b.property.1) b.property.2
      exact ⟨y, hyV, Set.mem_iUnion.mpr ⟨n, hyU⟩⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  refine ⟨x, ?_⟩
  rw [isHypercyclicVector_iff]
  refine (TopologicalSpace.isBasis_countableBasis (ℕ → ℝ)).dense_iff.mpr fun U hU hUne ↦ ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx ⟨U, hU, hUne⟩)
  rw [Set.mem_preimage, ← clm_pow_apply_eq_iterate] at hn
  exact ⟨(piLeftShift ^ n) x, hn, ⟨n, rfl⟩⟩

private def twoSmulId : ℝ →L[ℝ] ℝ :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private lemma twoSmulId_pow_apply (k : ℕ) (x : ℝ) :
    (twoSmulId ^ k) x = (2 : ℝ) ^ k * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
    simp [twoSmulId, pow_succ, mul_assoc]

private lemma twoSmulId_ne_zero : twoSmulId ≠ 0 := by
  intro h0
  have h1 := congrArg (fun S : ℝ →L[ℝ] ℝ ↦ S 1) h0
  simp [twoSmulId] at h1

private lemma twoSmulId_ne_id : twoSmulId ≠ ContinuousLinearMap.id ℝ ℝ := by
  intro hid
  have h1 := congrArg (fun S : ℝ →L[ℝ] ℝ ↦ S 1) hid
  simp [twoSmulId] at h1

private lemma coe_twoSmulId_ne_id : (⇑twoSmulId : ℝ → ℝ) ≠ id := by
  intro hid
  have h1 := congrFun hid 1
  simp [twoSmulId] at h1

private lemma not_isTopologicallyTransitive_twoSmulId :
    ¬ IsTopologicallyTransitive (⇑twoSmulId) := by
  rw [isTopologicallyTransitive_clm_iff]
  intro h
  obtain ⟨n, _, ⟨x, hx, rfl⟩, hy⟩ :=
    h (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) isOpen_Iio ⟨-1, by norm_num⟩ isOpen_Ioi ⟨1, by norm_num⟩
  simp only [Set.mem_Iio, Set.mem_Ioi, twoSmulId_pow_apply] at hx hy
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le) hy

private lemma not_isHypercyclicVector_twoSmulId (x : ℝ) :
    ¬ IsHypercyclicVector twoSmulId x := by
  rw [isHypercyclicVector_iff]
  intro hx
  rcases le_or_gt 0 x with hx0 | hx0
  · obtain ⟨_, hy_lt, ⟨n, rfl⟩⟩ :=
      hx.inter_open_nonempty (Set.Iio (0 : ℝ)) isOpen_Iio ⟨-1, by norm_num⟩
    simp only [Set.mem_Iio, twoSmulId_pow_apply] at hy_lt
    exact not_lt_of_ge (mul_nonneg (by positivity) hx0) hy_lt
  · obtain ⟨_, hy_gt, ⟨n, rfl⟩⟩ :=
      hx.inter_open_nonempty (Set.Ioi (0 : ℝ)) isOpen_Ioi ⟨1, by norm_num⟩
    simp only [Set.mem_Ioi, twoSmulId_pow_apply] at hy_gt
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx0.le) hy_gt

private lemma not_isLiYorkePair_twoSmulId (x y : ℝ) :
    ¬ IsLiYorkePair twoSmulId x y := by
  intro h
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr h.ne)
  obtain ⟨n, _, hmem⟩ := h.1 (Metric.ball (0 : ℝ) |x - y|) (Metric.ball_mem_nhds 0 hpos)
  rw [Metric.mem_ball, dist_zero_right, twoSmulId_pow_apply, twoSmulId_pow_apply, ← mul_sub,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)] at hmem
  have hge : |x - y| ≤ (2 : ℝ) ^ n * |x - y| := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  linarith

private def dyadicSpike (m : ℕ) : ℝ :=
  if ∃ k < m + 1, m = 2 ^ k then 1 else 0

private lemma dyadicSpike_two_pow (k : ℕ) : dyadicSpike (2 ^ k) = 1 := by
  have hex : ∃ r < 2 ^ k + 1, 2 ^ k = 2 ^ r :=
    ⟨k, Nat.lt_succ_of_lt Nat.lt_two_pow_self, rfl⟩
  rw [dyadicSpike, ite_eq_left hex]

private lemma dyadicSpike_eq_zero_of_strict_between {k m : ℕ}
    (h1 : 2 ^ k < m) (h2 : m < 2 ^ (k + 1)) : dyadicSpike m = 0 := by
  have hno : ¬ ∃ r < m + 1, m = 2 ^ r := by
    rintro ⟨r, _, rfl⟩
    rcases le_or_gt r k with hr | hr
    · exact Nat.lt_irrefl _ (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by positivity) hr))
    · exact Nat.lt_irrefl _ (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by positivity) hr))
  rw [dyadicSpike, ite_eq_right hno]

private lemma isLiYorkePair_smul_dyadicSpike_zero {c : ℝ} (hc : c ≠ 0) :
    IsLiYorkePair piLeftShift (c • dyadicSpike) 0 := by
  rw [isLiYorkePair_iff]
  refine ⟨fun V hV ↦ ?_, ?_⟩
  · obtain ⟨W, hWV, hWopen, h0W⟩ := mem_nhds_iff.mp hV
    obtain ⟨IW, uW, huW, hsubW⟩ := isOpen_pi_iff.mp hWopen 0 h0W
    let K := IW.sup id + 2
    let n := 2 ^ K + 1
    refine ⟨n, Nat.le_add_left 1 (2 ^ K), hWV (hsubW fun j hj ↦ ?_)⟩
    have hj_le : j ≤ IW.sup id := Finset.le_sup (f := id) hj
    have hK_lt : K < 2 ^ K := Nat.lt_two_pow_self
    have hgt : 2 ^ K < j + n := by
      dsimp only [n]
      omega
    have hlt : j + n < 2 ^ (K + 1) := by
      have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
      dsimp only [n, K] at hK_lt ⊢
      omega
    simpa [piLeftShift_pow_apply, dyadicSpike_eq_zero_of_strict_between hgt hlt] using
      (huW j hj).2
  · let U : Set (ℕ → ℝ) := (fun z : ℕ → ℝ ↦ z 0) ⁻¹' Metric.ball (0 : ℝ) (|c| / 2)
    have hU : U ∈ nhds (0 : ℕ → ℝ) :=
      (continuous_apply 0).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds 0 (half_pos (abs_pos.mpr hc)))
    refine ⟨U, hU, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
    refine ⟨2 ^ N, Nat.le_of_lt Nat.lt_two_pow_self, fun hmem ↦ ?_⟩
    simp only [U, Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_zero, sub_zero,
      piLeftShift_pow_apply, Pi.smul_apply, smul_eq_mul, zero_add, dyadicSpike_two_pow, mul_one,
      Real.norm_eq_abs] at hmem
    linarith [abs_pos.mpr hc]

/-- Positive `[Nontrivial]` witness for `Dynamics.IsTopologicallyMixing`. -/
theorem exists_isTopologicallyMixing :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      IsTopologicallyMixing f :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, ⇑piLeftShift, isTopologicallyMixing_piLeftShift⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsTopologicallyMixing`. -/
theorem exists_not_isTopologicallyMixing :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (_ : f ≠ id),
      ¬ IsTopologicallyMixing f :=
  ⟨ℝ, inferInstance, inferInstance, ⇑twoSmulId, coe_twoSmulId_ne_id,
    fun h ↦ not_isTopologicallyTransitive_twoSmulId h.isTopologicallyTransitive⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsTopologicallyTransitive`. -/
theorem exists_isTopologicallyTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      IsTopologicallyTransitive f :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, ⇑piLeftShift,
    isTopologicallyMixing_piLeftShift.isTopologicallyTransitive⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsTopologicallyTransitive`. -/
theorem exists_not_isTopologicallyTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (_ : f ≠ id),
      ¬ IsTopologicallyTransitive f :=
  ⟨ℝ, inferInstance, inferInstance, ⇑twoSmulId, coe_twoSmulId_ne_id,
    not_isTopologicallyTransitive_twoSmulId⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsHypercyclicVector`. -/
theorem exists_isHypercyclicVector :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (x : X), IsHypercyclicVector T x := by
  obtain ⟨x, hx⟩ := exists_isHypercyclicVector_piLeftShift
  exact ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, piLeftShift, x, hx⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsHypercyclicVector`. -/
theorem exists_not_isHypercyclicVector :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (x : X) (_ : x ≠ 0),
      ¬ IsHypercyclicVector T x :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    twoSmulId, 1, one_ne_zero, not_isHypercyclicVector_twoSmulId 1⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsHypercyclic`. -/
theorem exists_isHypercyclic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsHypercyclic T := by
  obtain ⟨x, hx⟩ := exists_isHypercyclicVector_piLeftShift
  exact ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, piLeftShift, x, hx⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsHypercyclic`. -/
theorem exists_not_isHypercyclic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0)
      (_ : T ≠ ContinuousLinearMap.id ℝ X), ¬ IsHypercyclic T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    twoSmulId, twoSmulId_ne_zero, twoSmulId_ne_id,
    fun ⟨x, hx⟩ ↦ not_isHypercyclicVector_twoSmulId x hx⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsTransitivePoint`. -/
theorem exists_isTransitivePoint :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (x : X),
      IsTransitivePoint f x := by
  obtain ⟨X, _, _, _, _, T, x, hx⟩ := exists_isHypercyclicVector
  exact ⟨X, inferInstance, inferInstance, ⇑T, x,
    (isHypercyclicVector_iff_isTransitivePoint T x).mp hx⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsTransitivePoint`. -/
theorem exists_not_isTransitivePoint :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (_ : f ≠ id)
      (x : X) (_ : f x ≠ x), ¬ IsTransitivePoint f x :=
  ⟨ℝ, inferInstance, inferInstance, ⇑twoSmulId, coe_twoSmulId_ne_id, 1,
    by simp [twoSmulId],
    mt (isHypercyclicVector_iff_isTransitivePoint twoSmulId 1).mpr
      (not_isHypercyclicVector_twoSmulId 1)⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsPointTransitive`. -/
theorem exists_isPointTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      IsPointTransitive f := by
  obtain ⟨X, _, _, _, _, T, hT⟩ := exists_isHypercyclic
  exact ⟨X, inferInstance, inferInstance, ⇑T, (isHypercyclic_iff_isPointTransitive T).mp hT⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsPointTransitive`. -/
theorem exists_not_isPointTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (_ : f ≠ id),
      ¬ IsPointTransitive f := by
  obtain ⟨X, _, _, _, _, T, _, hTid, hT⟩ := exists_not_isHypercyclic
  exact ⟨X, inferInstance, inferInstance, ⇑T, fun h ↦ hTid (DFunLike.ext _ _ (congrFun h)),
    mt (isHypercyclic_iff_isPointTransitive T).mpr hT⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsLiYorkePair`. -/
theorem exists_isLiYorkePair :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (x y : X), IsLiYorkePair T x y :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    piLeftShift, (1 : ℝ) • dyadicSpike, 0, isLiYorkePair_smul_dyadicSpike_zero one_ne_zero⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsLiYorkePair`. -/
theorem exists_not_isLiYorkePair :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (x y : X) (_ : x ≠ y),
      ¬ IsLiYorkePair T x y :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    twoSmulId, 1, 0, one_ne_zero, not_isLiYorkePair_twoSmulId 1 0⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsLiYorkeChaotic`. -/
theorem exists_isLiYorkeChaotic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsLiYorkeChaotic T := by
  refine ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, piLeftShift,
    Set.range (fun t : ℝ ↦ t • dyadicSpike), ?_, ?_⟩
  · intro hcnt
    have hinj : Function.Injective (fun t : ℝ ↦ t • dyadicSpike) := fun t₁ t₂ h ↦ by
      have h1 := congrFun h 1
      have hd1 : dyadicSpike 1 = 1 := dyadicSpike_two_pow 0
      simpa [hd1] using h1
    have huniv : (Set.univ : Set ℝ).Countable := by
      simpa [Set.preimage_range] using hcnt.preimage hinj
    exact Cardinal.not_countable_real huniv
  · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ hne
    have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hne (congrArg (· • dyadicSpike) heq)
    rw [isLiYorkePair_iff_sub_zero, ← sub_smul]
    exact isLiYorkePair_smul_dyadicSpike_zero hsub

/-- Negative `[Nontrivial]` witness for `Dynamics.IsLiYorkeChaotic`. -/
theorem exists_not_isLiYorkeChaotic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0)
      (_ : T ≠ ContinuousLinearMap.id ℝ X), ¬ IsLiYorkeChaotic T := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    twoSmulId, twoSmulId_ne_zero, twoSmulId_ne_id, ?_⟩
  rintro ⟨S, hS_unc, hS_pw⟩
  have hS_nt : S.Nontrivial := by
    by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    exact hS_unc hsub.countable
  obtain ⟨x, hx, y, hy, hxy⟩ := hS_nt
  exact not_isLiYorkePair_twoSmulId x y (hS_pw hx hy hxy)

end Dynamics

end DynamicalWitnesses
