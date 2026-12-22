/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Perfect

import PaperLib.Dynamics.LinearDynamics.Chaos.Examples
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sequences

/-!
# Extended Limit Sets ($J$-Sets) and $J$-Class Continuous Linear Operators

This module develops the theory of point limit sets $L_T(x)$, extended limit sets (prolongational
limit sets or $J$-sets) $J_T(x)$, $J$-vectors, and $J$-class continuous linear operators
$T : X \to_L[\mathbb{K}] X$ on topological modules and normed spaces under standard Lean axioms:

- Point limit sets (`PaperLib.Dynamics.pointLimitSet`), extended limit sets
  (`PaperLib.Dynamics.extendedLimitSet`), the inclusion
  `PaperLib.Dynamics.pointLimitSet_subset_extendedLimitSet`, $J$-vectors
  (`PaperLib.Dynamics.IsJVector`), and $J$-class operators (`PaperLib.Dynamics.IsJClass`,
  requiring the existence of a nonzero $J$-vector $x \ne 0$), together with forward $T$-invariance
  (`PaperLib.Dynamics.mapsTo_pointLimitSet`, `PaperLib.Dynamics.mapsTo_extendedLimitSet`).
- Neighborhood characterizations on first-countable spaces
  (`PaperLib.Dynamics.mem_pointLimitSet_iff_nhds`,
  `PaperLib.Dynamics.mem_extendedLimitSet_iff_nhds`, `PaperLib.Dynamics.isJVector_iff_nhds`) and
  topological closedness (`PaperLib.Dynamics.isClosed_pointLimitSet`,
  `PaperLib.Dynamics.isClosed_extendedLimitSet`).
- Comparison with hypercyclicity and power-boundedness: every hypercyclic operator on a
  first-countable $T_1$ perfect topological module (or any nontrivial first-countable $T_1$
  topological vector space over a nontrivially normed field) is $J$-class with $J_T(x) = X$ for
  every $x \in X$ (`PaperLib.Dynamics.IsHypercyclicVector.extendedLimitSet_eq_univ_of_perfectSpace`,
  `PaperLib.Dynamics.IsHypercyclic.isJClass_of_perfectSpace`,
  `PaperLib.Dynamics.IsHypercyclicVector.extendedLimitSet_eq_univ`,
  `PaperLib.Dynamics.IsHypercyclic.isJClass`), whereas for every power-bounded operator on a
  seminormed space one has $J_T(x) = L_T(x)$
  (`PaperLib.Dynamics.extendedLimitSet_eq_pointLimitSet_of_powerBounded`).
- Nontrivial realizations on $\ell^\infty(\mathbb{N}, \mathbb{R})$ and $\mathbb{R}$ separating
  $J$-class operators from hypercyclic operators (`PaperLib.Dynamics.exists_nontrivial_isJClass`,
  `PaperLib.Dynamics.exists_nontrivial_isJClass_not_isHypercyclic`,
  `PaperLib.Dynamics.exists_nontrivial_not_isJClass`).

## Main definitions

- `PaperLib.Dynamics.pointLimitSet`: the point limit set $L_T(x)$ of subsequential orbit limits
  of $x$ under $T$.
- `PaperLib.Dynamics.extendedLimitSet`: the extended limit set $J_T(x)$ of limits
  $\lim_{k \to \infty} T^{n_k} u_k$ with $u_k \to x$ and $n_k \uparrow \infty$.
- `PaperLib.Dynamics.IsJVector`: predicate asserting $J_T(x) = X$.
- `PaperLib.Dynamics.IsJClass`: predicate asserting the existence of a nonzero $J$-vector
  $x \ne 0$ for $T$.

## Main results

- `PaperLib.Dynamics.pointLimitSet_subset_extendedLimitSet`: the inclusion $L_T(x) \subseteq
  J_T(x)$.
- `PaperLib.Dynamics.mem_pointLimitSet_iff_nhds`,
  `PaperLib.Dynamics.mem_extendedLimitSet_iff_nhds`, `PaperLib.Dynamics.isJVector_iff_nhds`:
  neighborhood characterizations on first-countable spaces.
- `PaperLib.Dynamics.isClosed_pointLimitSet`, `PaperLib.Dynamics.isClosed_extendedLimitSet`:
  closedness of $L_T(x)$ and $J_T(x)$ on first-countable spaces.
- `PaperLib.Dynamics.mapsTo_pointLimitSet`, `PaperLib.Dynamics.mapsTo_extendedLimitSet`: forward
  invariance $T(L_T(x)) \subseteq L_T(x)$ and $T(J_T(x)) \subseteq J_T(x)$.
- `PaperLib.Dynamics.IsHypercyclicVector.extendedLimitSet_eq_univ_of_perfectSpace`,
  `PaperLib.Dynamics.IsHypercyclic.isJClass_of_perfectSpace`,
  `PaperLib.Dynamics.IsHypercyclicVector.extendedLimitSet_eq_univ`,
  `PaperLib.Dynamics.IsHypercyclic.isJClass`: every hypercyclic operator on a nontrivial space is
  $J$-class with every vector a $J$-vector.
- `PaperLib.Dynamics.extendedLimitSet_eq_pointLimitSet_of_powerBounded`: collapse
  $J_T(x) = L_T(x)$ for power-bounded operators on seminormed spaces.
- `PaperLib.Dynamics.exists_nontrivial_isJClass`,
  `PaperLib.Dynamics.exists_nontrivial_isJClass_not_isHypercyclic`,
  `PaperLib.Dynamics.exists_nontrivial_not_isJClass`: nontrivial positive, separating, and negative
  witnesses on $\ell^\infty(\mathbb{N}, \mathbb{R})$ and $\mathbb{R}$.

## References

- G. Costakis and A. Manoussos, *J-class weighted shifts on the space of bounded sequences of
  complex numbers*, Integral Equations Operator Theory **62** (2008), 149–158,
  doi:10.1007/s00020-008-1621-6.
- K.-G. Grosse-Erdmann and A. Peris Manguillot, *Linear Chaos*, Universitext, Springer, 2011,
  doi:10.1007/978-1-4471-2170-1.
- F. Bayart and É. Matheron, *Dynamics of Linear Operators*, Cambridge Tracts in Mathematics
  **179**, Cambridge University Press, 2009, doi:10.1017/cbo9780511581113.
* A. R. Imanzadeh Fard, M. R. Azimi, I. Akbarbaglu, *$J$-class weighted translations on locally
  compact groups*, arXiv:2506.04730 (2025) (source licensed under CC BY 4.0).
-/

public section

open _root_.Dynamics
open scoped ENNReal

namespace PaperLib.Dynamics

section LimitSetsAndJClass

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- The point limit set $L_T(x)$ of a vector $x \in X$ under a continuous linear operator
$T : X \to_L[\mathbb{K}] X$, consisting of all limits $\lim_{k \to \infty} T^{n_k} x$ along
strictly increasing sequences $(n_k)_{k \in \mathbb{N}}$ in $\mathbb{N}$. -/
@[expose] def pointLimitSet (T : X →L[𝕜] X) (x : X) : Set X :=
  {y : X | ∃ n : ℕ → ℕ, StrictMono n ∧
    Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds y)}

/-- Definitional equality for `PaperLib.Dynamics.pointLimitSet`. -/
theorem pointLimitSet_def (T : X →L[𝕜] X) (x : X) :
    pointLimitSet T x =
      {y : X | ∃ n : ℕ → ℕ, StrictMono n ∧
        Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds y)} :=
  rfl

/-- Equivalence characterizing membership in `PaperLib.Dynamics.pointLimitSet`. -/
@[grind =]
theorem mem_pointLimitSet_iff {T : X →L[𝕜] X} {x y : X} :
    y ∈ pointLimitSet T x ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds y) :=
  Iff.rfl

/-- The extended limit set (prolongational limit set or $J$-set) $J_T(x)$ of a vector $x \in X$
under a continuous linear operator $T : X \to_L[\mathbb{K}] X$, consisting of all limits
$\lim_{k \to \infty} T^{n_k} u_k$ where $(n_k)_{k \in \mathbb{N}}$ is strictly increasing in
$\mathbb{N}$ and $(u_k)_{k \in \mathbb{N}}$ converges to $x$. -/
@[expose] def extendedLimitSet (T : X →L[𝕜] X) (x : X) : Set X :=
  {y : X | ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ u : ℕ → X,
    Filter.Tendsto u Filter.atTop (nhds x) ∧
    Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (u k)) Filter.atTop (nhds y)}

/-- Definitional equality for `PaperLib.Dynamics.extendedLimitSet`. -/
theorem extendedLimitSet_def (T : X →L[𝕜] X) (x : X) :
    extendedLimitSet T x =
      {y : X | ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ u : ℕ → X,
        Filter.Tendsto u Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (u k)) Filter.atTop (nhds y)} :=
  rfl

/-- Equivalence characterizing membership in `PaperLib.Dynamics.extendedLimitSet`. -/
@[grind =]
theorem mem_extendedLimitSet_iff {T : X →L[𝕜] X} {x y : X} :
    y ∈ extendedLimitSet T x ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ u : ℕ → X,
        Filter.Tendsto u Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (u k)) Filter.atTop (nhds y) :=
  Iff.rfl

/-- The point limit set $L_T(x)$ is always contained in the extended limit set $J_T(x)$. -/
theorem pointLimitSet_subset_extendedLimitSet (T : X →L[𝕜] X) (x : X) :
    pointLimitSet T x ⊆ extendedLimitSet T x := by
  intro y hy
  obtain ⟨n, hn, hTn⟩ := mem_pointLimitSet_iff.mp hy
  exact mem_extendedLimitSet_iff.mpr ⟨n, hn, fun _ ↦ x, tendsto_const_nhds, hTn⟩

/-- A vector $x \in X$ is a $J$-vector for a continuous linear operator
$T : X \to_L[\mathbb{K}] X$ if its extended limit set equals the whole space: $J_T(x) = X$. -/
@[expose] def IsJVector (T : X →L[𝕜] X) (x : X) : Prop :=
  extendedLimitSet T x = Set.univ

/-- Definitional equality for `PaperLib.Dynamics.IsJVector`. -/
theorem isJVector_def (T : X →L[𝕜] X) (x : X) :
    IsJVector T x = (extendedLimitSet T x = Set.univ) :=
  rfl

/-- Equivalence characterizing `PaperLib.Dynamics.IsJVector`. -/
@[simp, grind =]
theorem isJVector_iff {T : X →L[𝕜] X} {x : X} :
    IsJVector T x ↔ extendedLimitSet T x = Set.univ :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
$J$-class if it admits at least one nonzero $J$-vector $x \in X \setminus \{0\}$. -/
@[expose] def IsJClass (T : X →L[𝕜] X) : Prop :=
  ∃ x : X, x ≠ 0 ∧ IsJVector T x

/-- Definitional equality for `PaperLib.Dynamics.IsJClass`. -/
theorem isJClass_def (T : X →L[𝕜] X) :
    IsJClass T = (∃ x : X, x ≠ 0 ∧ IsJVector T x) :=
  rfl

/-- Equivalence characterizing `PaperLib.Dynamics.IsJClass`. -/
@[grind =]
theorem isJClass_iff {T : X →L[𝕜] X} :
    IsJClass T ↔ ∃ x : X, x ≠ 0 ∧ IsJVector T x :=
  Iff.rfl

/-- Any continuous linear operator admitting a nonzero $J$-vector is $J$-class. -/
theorem IsJVector.isJClass {T : X →L[𝕜] X} {x : X} (hx : IsJVector T x) (hx0 : x ≠ 0) :
    IsJClass T :=
  isJClass_iff.mpr ⟨x, hx0, hx⟩

/-- Forward $T$-invariance of the point limit set: $T(L_T(x)) \subseteq L_T(x)$. -/
theorem mapsTo_pointLimitSet (T : X →L[𝕜] X) (x : X) :
    Set.MapsTo (⇑T) (pointLimitSet T x) (pointLimitSet T x) := by
  intro y hy
  obtain ⟨n, hn, hTn⟩ := mem_pointLimitSet_iff.mp hy
  refine mem_pointLimitSet_iff.mpr ⟨fun k ↦ n k + 1, hn.add_const 1, ?_⟩
  have hcomp : Filter.Tendsto (fun k : ℕ ↦ T ((T ^ (n k)) x)) Filter.atTop (nhds (T y)) :=
    T.continuous.continuousAt.tendsto.comp hTn
  refine hcomp.congr fun k ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]

/-- Forward $T$-invariance of the extended limit set: $T(J_T(x)) \subseteq J_T(x)$. -/
theorem mapsTo_extendedLimitSet (T : X →L[𝕜] X) (x : X) :
    Set.MapsTo (⇑T) (extendedLimitSet T x) (extendedLimitSet T x) := by
  intro y hy
  obtain ⟨n, hn, u, hu, hTu⟩ := mem_extendedLimitSet_iff.mp hy
  refine mem_extendedLimitSet_iff.mpr ⟨fun k ↦ n k + 1, hn.add_const 1, u, hu, ?_⟩
  have hcomp : Filter.Tendsto (fun k : ℕ ↦ T ((T ^ (n k)) (u k))) Filter.atTop (nhds (T y)) :=
    T.continuous.continuousAt.tendsto.comp hTu
  refine hcomp.congr fun k ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]

end LimitSetsAndJClass

section FirstCountableCharacterization

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

private lemma mem_pointLimitSet_imp_nhds {T : X →L[𝕜] X} {x y : X} (hy : y ∈ pointLimitSet T x) :
    ∀ V ∈ nhds y, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (T ^ n) x ∈ V := by
  obtain ⟨n, hn_mono, hTn⟩ := mem_pointLimitSet_iff.mp hy
  intro V hV N
  have hev_V : ∀ᶠ k : ℕ in Filter.atTop, (T ^ (n k)) x ∈ V := hTn.eventually hV
  have hev_N : ∀ᶠ k : ℕ in Filter.atTop, N < n k :=
    hn_mono.tendsto_atTop.eventually (Filter.eventually_gt_atTop N)
  obtain ⟨k, hkV, hkN⟩ := (hev_V.and hev_N).exists
  exact ⟨n k, hkN, hkV⟩

/-- Neighborhood characterization of `PaperLib.Dynamics.pointLimitSet` on first-countable
topological modules: $y \in L_T(x)$ if and only if for every neighborhood $V$ of $y$ and every
$N \in \mathbb{N}$ there exists $n > N$ such that $T^n x \in V$. -/
theorem mem_pointLimitSet_iff_nhds [FirstCountableTopology X] (T : X →L[𝕜] X) (x y : X) :
    y ∈ pointLimitSet T x ↔ ∀ V ∈ nhds y, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (T ^ n) x ∈ V := by
  refine ⟨mem_pointLimitSet_imp_nhds, fun h ↦ ?_⟩
  obtain ⟨V, hV⟩ := Filter.exists_antitone_basis (nhds y)
  let seq : ℕ → {m : ℕ // (T ^ m) x ∈ V 0} :=
    Nat.rec
      (let h0 := h (V 0) (hV.mem 0) 0
      ⟨Classical.choose h0, (Classical.choose_spec h0).2⟩)
      fun k prev ↦
        let hk := h (V (k + 1)) (hV.mem (k + 1)) prev.val
        ⟨Classical.choose hk, hV.antitone (Nat.zero_le (k + 1)) (Classical.choose_spec hk).2⟩
  have hstep :
      ∀ k : ℕ, (seq k).val < (seq (k + 1)).val ∧ (T ^ (seq (k + 1)).val) x ∈ V (k + 1) := by
    intro k
    exact Classical.choose_spec (h (V (k + 1)) (hV.mem (k + 1)) (seq k).val)
  have hmemV : ∀ k : ℕ, (T ^ (seq k).val) x ∈ V k := by
    intro k
    cases k with
    | zero => exact (seq 0).property
    | succ k => exact (hstep k).2
  refine mem_pointLimitSet_iff.mpr ⟨fun k ↦ (seq k).val,
    strictMono_nat_of_lt_succ fun k ↦ (hstep k).1, ?_⟩
  refine hV.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
    Filter.eventually_atTop.mpr ⟨k, fun j hj ↦ ?_⟩
  exact hV.antitone hj (hmemV j)

private lemma mem_extendedLimitSet_imp_nhds {T : X →L[𝕜] X} {x y : X}
    (hy : y ∈ extendedLimitSet T x) :
    ∀ U ∈ nhds x, ∀ V ∈ nhds y, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ((⇑(T ^ n) '' U) ∩ V).Nonempty := by
  obtain ⟨n, hn_mono, u, hu, hTu⟩ := mem_extendedLimitSet_iff.mp hy
  intro U hU V hV N
  have hev_U : ∀ᶠ k : ℕ in Filter.atTop, u k ∈ U := hu.eventually hU
  have hev_V : ∀ᶠ k : ℕ in Filter.atTop, (T ^ (n k)) (u k) ∈ V := hTu.eventually hV
  have hev_N : ∀ᶠ k : ℕ in Filter.atTop, N < n k :=
    hn_mono.tendsto_atTop.eventually (Filter.eventually_gt_atTop N)
  obtain ⟨k, ⟨hkU, hkV⟩, hkN⟩ := ((hev_U.and hev_V).and hev_N).exists
  exact ⟨n k, hkN, (T ^ (n k)) (u k), ⟨u k, hkU, rfl⟩, hkV⟩

/-- Neighborhood characterization of `PaperLib.Dynamics.extendedLimitSet` on first-countable
topological modules: $y \in J_T(x)$ if and only if for every neighborhood $U$ of $x$, every
neighborhood $V$ of $y$, and every $N \in \mathbb{N}$, there exists $n > N$ such that
$T^n(U) \cap V \ne \emptyset$. -/
theorem mem_extendedLimitSet_iff_nhds [FirstCountableTopology X] (T : X →L[𝕜] X) (x y : X) :
    y ∈ extendedLimitSet T x ↔
      ∀ U ∈ nhds x, ∀ V ∈ nhds y, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ((⇑(T ^ n) '' U) ∩ V).Nonempty := by
  refine ⟨mem_extendedLimitSet_imp_nhds, fun h ↦ ?_⟩
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (nhds x)
  obtain ⟨V, hV⟩ := Filter.exists_antitone_basis (nhds y)
  let P (k : ℕ) := {p : ℕ × X // p.2 ∈ U k ∧ (T ^ p.1) p.2 ∈ V k}
  let step0 : P 0 :=
    let h0 := h (U 0) (hU.mem 0) (V 0) (hV.mem 0) 0
    let hn₀ := Classical.choose_spec h0
    let hw₀ := Classical.choose_spec hn₀.2
    let hu₀ := Classical.choose_spec hw₀.1
    ⟨(Classical.choose h0, Classical.choose hw₀.1), hu₀.1, hu₀.2.symm ▸ hw₀.2⟩
  let stepSucc : ∀ k : ℕ, P k → P (k + 1) := fun k prev ↦
    let hk := h (U (k + 1)) (hU.mem (k + 1)) (V (k + 1)) (hV.mem (k + 1)) prev.val.1
    let hn₁ := Classical.choose_spec hk
    let hw₁ := Classical.choose_spec hn₁.2
    let hu₁ := Classical.choose_spec hw₁.1
    ⟨(Classical.choose hk, Classical.choose hw₁.1), hu₁.1, hu₁.2.symm ▸ hw₁.2⟩
  let seq : (k : ℕ) → P k := Nat.rec step0 stepSucc
  have hlt : ∀ k : ℕ, (seq k).val.1 < (seq (k + 1)).val.1 := fun k ↦ by
    dsimp only [seq, stepSucc]
    exact (Classical.choose_spec (h (U (k + 1)) (hU.mem (k + 1)) (V (k + 1)) (hV.mem (k + 1))
      (seq k).val.1)).1
  refine mem_extendedLimitSet_iff.mpr ⟨fun k ↦ (seq k).val.1,
    strictMono_nat_of_lt_succ hlt, fun k ↦ (seq k).val.2, ?_, ?_⟩
  · refine hU.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
      Filter.eventually_atTop.mpr ⟨k, fun j hj ↦ ?_⟩
    exact hU.antitone hj (seq j).property.1
  · refine hV.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
      Filter.eventually_atTop.mpr ⟨k, fun j hj ↦ ?_⟩
    exact hV.antitone hj (seq j).property.2

/-- Neighborhood characterization of `PaperLib.Dynamics.IsJVector` on first-countable topological
modules. -/
theorem isJVector_iff_nhds [FirstCountableTopology X] (T : X →L[𝕜] X) (x : X) :
    IsJVector T x ↔
      ∀ y : X, ∀ U ∈ nhds x, ∀ V ∈ nhds y, ∀ N : ℕ,
        ∃ n : ℕ, N < n ∧ ((⇑(T ^ n) '' U) ∩ V).Nonempty := by
  rw [isJVector_iff, Set.eq_univ_iff_forall]
  exact forall_congr' fun y ↦ mem_extendedLimitSet_iff_nhds T x y

/-- On a first-countable topological module, the point limit set $L_T(x)$ is closed. -/
theorem isClosed_pointLimitSet [FirstCountableTopology X] (T : X →L[𝕜] X) (x : X) :
    IsClosed (pointLimitSet T x) := by
  refine isClosed_iff_clusterPt.mpr fun y hy ↦ ?_
  refine (mem_pointLimitSet_iff_nhds T x y).mpr fun V hV N ↦ ?_
  obtain ⟨W, hWV, hWopen, hyW⟩ := mem_nhds_iff.mp hV
  obtain ⟨z, hzW, hzL⟩ := clusterPt_principal_iff.mp hy W (hWopen.mem_nhds hyW)
  obtain ⟨n, hnN, hznW⟩ := (mem_pointLimitSet_iff_nhds T x z).mp hzL W (hWopen.mem_nhds hzW) N
  exact ⟨n, hnN, hWV hznW⟩

/-- On a first-countable topological module, the extended limit set $J_T(x)$ is closed. -/
theorem isClosed_extendedLimitSet [FirstCountableTopology X] (T : X →L[𝕜] X) (x : X) :
    IsClosed (extendedLimitSet T x) := by
  refine isClosed_iff_clusterPt.mpr fun y hy ↦ ?_
  refine (mem_extendedLimitSet_iff_nhds T x y).mpr fun U hU V hV N ↦ ?_
  obtain ⟨W, hWV, hWopen, hyW⟩ := mem_nhds_iff.mp hV
  obtain ⟨z, hzW, hzJ⟩ := clusterPt_principal_iff.mp hy W (hWopen.mem_nhds hyW)
  obtain ⟨n, hnN, w, hwU, hwW⟩ :=
    (mem_extendedLimitSet_iff_nhds T x z).mp hzJ U hU W (hWopen.mem_nhds hzW) N
  exact ⟨n, hnN, w, hwU, hWV hwW⟩

end FirstCountableCharacterization

section HypercyclicityAndPowerBoundedness

private lemma nonempty_sdiff_finset_of_isOpen_perfect {X : Type*} [TopologicalSpace X]
    [T1Space X] [PerfectSpace X] (s : Finset X) {W : Set X} (hW : IsOpen W) (hWne : W.Nonempty) :
    (W \ (s : Set X)).Nonempty := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using hWne
  | cons a s _ ih =>
    obtain ⟨w, hwW, hws⟩ := ih
    by_cases hwa : w = a
    · subst hwa
      obtain ⟨z, ⟨⟨hzW, hzs⟩, _⟩, hzw⟩ := preperfect_iff_nhds.mp hW.preperfect w hwW _
        ((hW.sdiff s.finite_toSet.isClosed).mem_nhds ⟨hwW, hws⟩)
      exact ⟨z, hzW, by simp [hzw, hzs]⟩
    · exact ⟨w, hwW, by simp [hwa, hws]⟩

section PerfectModuleHypercyclic

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- On a first-countable $T_1$ perfect topological module $X$, if $w \in X$ is a hypercyclic
vector for $T : X \to_L[\mathbb{K}] X$, then $J_T(x) = X$ for every $x \in X$. -/
theorem IsHypercyclicVector.extendedLimitSet_eq_univ_of_perfectSpace [FirstCountableTopology X]
    [T1Space X] [PerfectSpace X] {T : X →L[𝕜] X} {w : X} (hw : IsHypercyclicVector T w) (x : X) :
    extendedLimitSet T x = Set.univ := by
  classical
  rw [isHypercyclicVector_iff] at hw
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  refine (mem_extendedLimitSet_iff_nhds T x y).mpr fun U hU V hV N ↦ ?_
  obtain ⟨_, hm₁U, ⟨m₁, rfl⟩⟩ := hw.inter_open_nonempty (interior U) isOpen_interior
    ⟨x, mem_interior_iff_mem_nhds.mpr hU⟩
  let s : Finset X := (Finset.range (m₁ + N + 1)).image fun j : ℕ ↦ (T ^ j) w
  obtain ⟨_, ⟨hm₂V, hm₂s⟩, ⟨m₂, rfl⟩⟩ :=
    hw.inter_open_nonempty (interior V \ (s : Set X))
      (isOpen_interior.sdiff s.finite_toSet.isClosed)
      (nonempty_sdiff_finset_of_isOpen_perfect s isOpen_interior
        ⟨y, mem_interior_iff_mem_nhds.mpr hV⟩)
  have hm₂_ge : m₁ + N + 1 ≤ m₂ := by
    by_contra hlt
    exact hm₂s (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨m₂, Finset.mem_range.mpr (by omega), rfl⟩))
  refine ⟨m₂ - m₁, by omega, (T ^ m₂) w, ⟨(T ^ m₁) w, interior_subset hm₁U, ?_⟩,
    interior_subset hm₂V⟩
  rw [clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (by omega), ← clm_pow_apply_eq_iterate]

/-- On a first-countable $T_1$ perfect topological module $X$, if $T : X \to_L[\mathbb{K}] X$
admits a hypercyclic vector, then every $x \in X$ is a $J$-vector for $T$. -/
theorem IsHypercyclicVector.isJVector_of_perfectSpace [FirstCountableTopology X] [T1Space X]
    [PerfectSpace X] {T : X →L[𝕜] X} {w : X} (hw : IsHypercyclicVector T w) (x : X) :
    IsJVector T x :=
  isJVector_iff.mpr (IsHypercyclicVector.extendedLimitSet_eq_univ_of_perfectSpace hw x)

/-- On a first-countable $T_1$ perfect topological module $X$, every hypercyclic continuous linear
operator $T : X \to_L[\mathbb{K}] X$ is $J$-class. -/
theorem IsHypercyclic.isJClass_of_perfectSpace [FirstCountableTopology X] [T1Space X]
    [PerfectSpace X] {T : X →L[𝕜] X} (hT : IsHypercyclic T) :
    IsJClass T := by
  obtain ⟨w, hw⟩ := isHypercyclic_iff.mp hT
  obtain ⟨x, -, hx0⟩ := nonempty_sdiff_finset_of_isOpen_perfect ({0} : Finset X) isOpen_univ
    ⟨w, Set.mem_univ w⟩
  exact (IsHypercyclicVector.isJVector_of_perfectSpace hw x).isJClass (by simpa using hx0)

end PerfectModuleHypercyclic

section TVSHypercyclic

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X] [FirstCountableTopology X] [T1Space X] [ContinuousAdd X]
  [ContinuousSMul 𝕜 X]

/-- On a first-countable $T_1$ topological vector space $X$ over a nontrivially normed field
$\mathbb{K}$, if $w \in X$ is a hypercyclic vector for $T : X \to_L[\mathbb{K}] X$, then
$J_T(x) = X$ for every $x \in X$. -/
theorem IsHypercyclicVector.extendedLimitSet_eq_univ {T : X →L[𝕜] X} {w : X}
    (hw : IsHypercyclicVector T w) (x : X) :
    extendedLimitSet T x = Set.univ := by
  by_cases hnt : Nontrivial X
  · have : PerfectSpace X := perfectSpace_of_module 𝕜 X
    exact IsHypercyclicVector.extendedLimitSet_eq_univ_of_perfectSpace hw x
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    rw [Subsingleton.elim y x]
    refine pointLimitSet_subset_extendedLimitSet T x (mem_pointLimitSet_iff.mpr ?_)
    refine ⟨id, strictMono_id, tendsto_const_nhds.congr fun k ↦ ?_⟩
    exact Subsingleton.elim x ((T ^ k) x)

/-- On a first-countable $T_1$ topological vector space $X$ over a nontrivially normed field
$\mathbb{K}$, if $T : X \to_L[\mathbb{K}] X$ admits a hypercyclic vector, then every $x \in X$ is
a $J$-vector for $T$. -/
theorem IsHypercyclicVector.isJVector {T : X →L[𝕜] X} {w : X}
    (hw : IsHypercyclicVector T w) (x : X) :
    IsJVector T x :=
  isJVector_iff.mpr (IsHypercyclicVector.extendedLimitSet_eq_univ hw x)

/-- On a nontrivial first-countable $T_1$ topological vector space $X$ over a nontrivially normed
field $\mathbb{K}$, every hypercyclic continuous linear operator $T : X \to_L[\mathbb{K}] X$ is
$J$-class. -/
theorem IsHypercyclic.isJClass [Nontrivial X] {T : X →L[𝕜] X} (hT : IsHypercyclic T) :
    IsJClass T := by
  obtain ⟨w, hw⟩ := isHypercyclic_iff.mp hT
  obtain ⟨x, hx0⟩ := exists_ne (0 : X)
  exact (IsHypercyclicVector.isJVector hw x).isJClass hx0

end TVSHypercyclic

section PowerBounded

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If $T : X \to_L[\mathbb{K}] X$ is power-bounded on a seminormed space $X$ (that is,
$\sup_{n \in \mathbb{N}} \|T^n\| < \infty$), then $J_T(x) = L_T(x)$ for every $x \in X$. -/
theorem extendedLimitSet_eq_pointLimitSet_of_powerBounded {T : X →L[𝕜] X}
    (hT : ∃ M : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ M) (x : X) :
    extendedLimitSet T x = pointLimitSet T x := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (pointLimitSet_subset_extendedLimitSet T x)
  obtain ⟨n, hn_mono, u, hu, hTu⟩ := mem_extendedLimitSet_iff.mp hy
  obtain ⟨M, hM⟩ := hT
  have hux : Filter.Tendsto (fun k : ℕ ↦ x - u k) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := x)).sub hu
  have hnorm_ux : Filter.Tendsto (fun k : ℕ ↦ ‖x - u k‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hux
  have hM_mul : Filter.Tendsto (fun k : ℕ ↦ M * ‖x - u k‖) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hnorm_ux
  have hdiff_norm :
      Filter.Tendsto (fun k : ℕ ↦ ‖(T ^ (n k)) x - (T ^ (n k)) (u k)‖)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hM_mul
    calc ‖(T ^ (n k)) x - (T ^ (n k)) (u k)‖
      _ = ‖(T ^ (n k)) (x - u k)‖ := by rw [← map_sub]
      _ ≤ ‖T ^ (n k)‖ * ‖x - u k‖ := (T ^ (n k)).le_opNorm (x - u k)
      _ ≤ M * ‖x - u k‖ := mul_le_mul_of_nonneg_right (hM (n k)) (norm_nonneg _)
  have hdiff :
      Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x - (T ^ (n k)) (u k))
        Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_norm
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds y) := by
    simpa only [add_zero] using (hTu.add hdiff).congr fun k ↦ add_sub_cancel _ _
  exact mem_pointLimitSet_iff.mpr ⟨n, hn_mono, hlim⟩

end PowerBounded

end HypercyclicityAndPowerBoundedness

section Realizations

private noncomputable def lpInftyUnitZero : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ 0 1

private lemma lpInftyUnitZero_ne_zero : lpInftyUnitZero ≠ 0 := by
  intro h
  have h0 : lpInftyUnitZero 0 = (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 0 := congrArg (fun f ↦ f 0) h
  simp [lpInftyUnitZero] at h0

private lemma lpInftyUnitZero_apply_ne_zero {j : ℕ} (hj : j ≠ 0) : lpInftyUnitZero j = 0 := by
  simp [lpInftyUnitZero, lp.single_apply, hj]

private noncomputable def scaledBackwardShiftTop :
    lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  rolewiczOp (𝕜 := ℝ) ⊤ (2 : ℝ)

private lemma isJVector_scaledBackwardShiftTop_unitZero :
    IsJVector scaledBackwardShiftTop lpInftyUnitZero := by
  rw [isJVector_iff, Set.eq_univ_iff_forall]
  intro y
  let uFun (k j : ℕ) : ℝ :=
    if j < k + 1 then lpInftyUnitZero j else ((2 : ℝ)⁻¹) ^ (k + 1) * y (j - (k + 1))
  have hu_mem (k : ℕ) : Memℓp (uFun k) ⊤ := by
    refine memℓp_infty ⟨max ‖lpInftyUnitZero‖ ‖y‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only [uFun]
    split_ifs with hj
    · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero lpInftyUnitZero j).trans (le_max_left _ _)
    · have hpow_le : ((2 : ℝ)⁻¹) ^ (k + 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (by norm_num)
      have hy_le : ‖y (j - (k + 1))‖ ≤ ‖y‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero y (j - (k + 1))
      calc ‖((2 : ℝ)⁻¹) ^ (k + 1) * y (j - (k + 1))‖
        _ = ((2 : ℝ)⁻¹) ^ (k + 1) * ‖y (j - (k + 1))‖ := by
            rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 1 * ‖y‖ := mul_le_mul hpow_le hy_le (norm_nonneg _) zero_le_one
        _ ≤ max ‖lpInftyUnitZero‖ ‖y‖ := by simp
  let u (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨uFun k, hu_mem k⟩
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds lpInftyUnitZero) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k : ℕ, ‖u k - lpInftyUnitZero‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) * ‖y‖ := by
      intro k
      refine lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_
      rw [FunLike.coe_sub, Pi.sub_apply]
      change ‖uFun k j - lpInftyUnitZero j‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) * ‖y‖
      dsimp only [uFun]
      split_ifs with hj
      · simp only [sub_self, norm_zero]
        positivity
      · have hj0 : j ≠ 0 := by omega
        rw [lpInftyUnitZero_apply_ne_zero hj0, sub_zero, norm_mul,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (lp.norm_apply_le_norm ENNReal.top_ne_zero y (j - (k + 1))) (by positivity)
    have hpow_lim :
        Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (k + 1) * ‖y‖) Filter.atTop (nhds 0) := by
      have hpow0 : Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [Function.comp_def, zero_mul] using
        (hpow0.comp (Filter.tendsto_add_atTop_nat 1)).mul_const ‖y‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hpow_lim
  refine mem_extendedLimitSet_iff.mpr
    ⟨fun k ↦ k + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1, u, hu_tendsto, ?_⟩
  refine (tendsto_const_nhds (x := y)).congr fun k ↦ ?_
  symm
  ext m
  change ((rolewiczOp (𝕜 := ℝ) ⊤ (2 : ℝ) ^ (k + 1)) (u k)) m = y m
  rw [rolewiczOp_pow_apply]
  have hnot : ¬ m + (k + 1) < k + 1 := by omega
  change (2 : ℝ) ^ (k + 1) * uFun k (m + (k + 1)) = y m
  dsimp only [uFun]
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
  calc (2 : ℝ) ^ (k + 1) * (((2 : ℝ)⁻¹) ^ (k + 1) * y m)
    _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ (k + 1) * y m := by rw [← mul_assoc, ← mul_pow]
    _ = y m := by norm_num

private lemma isJClass_scaledBackwardShiftTop : IsJClass scaledBackwardShiftTop :=
  isJVector_scaledBackwardShiftTop_unitZero.isJClass lpInftyUnitZero_ne_zero

private lemma not_isHypercyclic_lpTop
    (T : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤) : ¬ IsHypercyclic T := by
  rw [isHypercyclic_iff]
  rintro ⟨w, hw⟩
  rw [isHypercyclicVector_iff] at hw
  let zFun (n : ℕ) : ℝ := if ((T ^ n) w) n ≤ 0 then 1 else -1
  have hz_mem : Memℓp zFun ⊤ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [zFun]
    split_ifs <;> norm_num
  let z : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨zFun, hz_mem⟩
  obtain ⟨_, hball, ⟨n, rfl⟩⟩ := hw.inter_open_nonempty (Metric.ball z 1) Metric.isOpen_ball
    ⟨z, Metric.mem_ball_self zero_lt_one⟩
  have hdist : ‖z - (T ^ n) w‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hball
  have hcoord : 1 ≤ ‖z n - ((T ^ n) w) n‖ := by
    change 1 ≤ |zFun n - ((T ^ n) w) n|
    dsimp only [zFun]
    split_ifs with hwn
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · push Not at hwn
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hle : ‖z n - ((T ^ n) w) n‖ ≤ ‖z - (T ^ n) w‖ := by
    simpa only [FunLike.coe_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (z - (T ^ n) w) n
  linarith

private lemma lpTop_nontrivial : Nontrivial (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
  ⟨⟨lpInftyUnitZero, 0, lpInftyUnitZero_ne_zero⟩⟩

/-- Sharpness regression check: scalar dilation by $2$ on $\mathbb{R}$ admits $0$ as a
$J$-vector, yet is not $J$-class because no nonzero vector is a $J$-vector. -/
example :
    IsJVector ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 ∧
      ¬ IsJClass ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  let T : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hpow : ∀ k : ℕ, ∀ x : ℝ, (T ^ k) x = (2 : ℝ) ^ k * x := fun k x ↦ by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
      simp [T, pow_succ, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [isJVector_iff, Set.eq_univ_iff_forall]
    intro y
    refine mem_extendedLimitSet_iff.mpr
      ⟨id, strictMono_id, fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k * y, ?_, ?_⟩
    · have hpow0 : Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [zero_mul] using hpow0.mul (tendsto_const_nhds (x := y))
    · refine (tendsto_const_nhds (x := y)).congr fun k ↦ ?_
      dsimp only [id_eq]
      rw [hpow]
      symm
      calc (2 : ℝ) ^ k * (((2 : ℝ)⁻¹) ^ k * y)
        _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k * y := by rw [← mul_assoc, ← mul_pow]
        _ = y := by norm_num
  · rw [isJClass_iff]
    rintro ⟨x, hx0, hxJ⟩
    have h0mem : (0 : ℝ) ∈ extendedLimitSet T x := by
      rw [isJVector_iff.mp hxJ]
      trivial
    obtain ⟨n, hn_mono, u, hu, hTu⟩ := mem_extendedLimitSet_iff.mp h0mem
    have h_abs_u : Filter.Tendsto (fun k : ℕ ↦ |u k|) Filter.atTop (nhds |x|) :=
      continuous_abs.continuousAt.tendsto.comp hu
    have hx_pos : 0 < |x| := abs_pos.mpr hx0
    have hev_u : ∀ᶠ k : ℕ in Filter.atTop, |x| / 2 < |u k| :=
      h_abs_u.eventually (eventually_gt_nhds (by linarith))
    have hev_n : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ n k :=
      hn_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop 1)
    have h_abs_Tu : Filter.Tendsto (fun k : ℕ ↦ |(T ^ (n k)) (u k)|) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp hTu
    have hev_Tu : ∀ᶠ k : ℕ in Filter.atTop, |(T ^ (n k)) (u k)| < |x| / 2 :=
      h_abs_Tu.eventually (eventually_lt_nhds (by linarith))
    obtain ⟨k, ⟨hku, hkn⟩, hkTu⟩ := ((hev_u.and hev_n).and hev_Tu).exists
    rw [hpow, abs_mul, abs_of_pos (by positivity)] at hkTu
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ (n k) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn
    nlinarith

/-- Positive `[Nontrivial]` realization of `PaperLib.Dynamics.IsJClass`: the scaled backward
shift `2 • B` on $\ell^\infty(\mathbb{N}, \mathbb{R})$ has $e_0 \ne 0$ as a $J$-vector and is
therefore $J$-class. -/
theorem exists_nontrivial_isJClass :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (T : X →L[ℝ] X), IsJClass T :=
  ⟨lp (fun _ : ℕ ↦ ℝ) ⊤, lpTop_nontrivial, inferInstance, inferInstance, scaledBackwardShiftTop,
    isJClass_scaledBackwardShiftTop⟩

/-- Separating `[Nontrivial]` realization on $\ell^\infty(\mathbb{N}, \mathbb{R})$: the scaled
backward shift `2 • B` is $J$-class without being hypercyclic (indeed no continuous linear
operator on the non-separable space $\ell^\infty(\mathbb{N}, \mathbb{R})$ is hypercyclic). -/
theorem exists_nontrivial_isJClass_not_isHypercyclic :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (T : X →L[ℝ] X), IsJClass T ∧ ¬ IsHypercyclic T :=
  ⟨lp (fun _ : ℕ ↦ ℝ) ⊤, lpTop_nontrivial, inferInstance, inferInstance, scaledBackwardShiftTop,
    isJClass_scaledBackwardShiftTop, not_isHypercyclic_lpTop scaledBackwardShiftTop⟩

/-- Negative `[Nontrivial]` realization of `PaperLib.Dynamics.IsJClass`: the zero operator on
$\mathbb{R}$ is power-bounded with $J_0(x) = L_0(x) = \{0\} \ne \mathbb{R}$ for every
$x \in \mathbb{R}$, so it is not $J$-class. -/
theorem exists_nontrivial_not_isJClass :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (T : X →L[ℝ] X), ¬ IsJClass T := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, (0 : ℝ →L[ℝ] ℝ), ?_⟩
  rw [isJClass_iff]
  rintro ⟨x, -, hx⟩
  have hpb : ∃ M : ℝ, ∀ n : ℕ, ‖(0 : ℝ →L[ℝ] ℝ) ^ n‖ ≤ M := by
    refine ⟨1, fun n ↦ ?_⟩
    cases n with
    | zero => simp
    | succ n => simp
  have h1_mem : (1 : ℝ) ∈ extendedLimitSet (0 : ℝ →L[ℝ] ℝ) x := by
    rw [isJVector_iff.mp hx]
    trivial
  rw [extendedLimitSet_eq_pointLimitSet_of_powerBounded hpb x, mem_pointLimitSet_iff] at h1_mem
  obtain ⟨n, hn_mono, hlim⟩ := h1_mem
  have hev_zero : ∀ᶠ k : ℕ in Filter.atTop, ((0 : ℝ →L[ℝ] ℝ) ^ (n k)) x = 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hn1 : 0 < n 1 := lt_of_le_of_lt (Nat.zero_le _) (hn_mono zero_lt_one)
    have hnk : 0 < n k := lt_of_lt_of_le hn1 (hn_mono.monotone hk)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnk)
    simp [hm]
  have h1_eq_zero : (1 : ℝ) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev_zero.mono fun _ hk ↦ hk.symm))
  norm_num at h1_eq_zero

end Realizations

end PaperLib.Dynamics
