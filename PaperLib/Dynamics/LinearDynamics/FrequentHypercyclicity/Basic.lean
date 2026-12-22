module

public import PaperLib.Dynamics.LinearDynamics.Chaos.Devaney
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Lower
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.PerfectSpace
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity

/-!
# Positive-Iterate Orbits, Frequent Hypercyclicity Basics, and Conjugacy Invariances

This module introduces frequent hypercyclicity (`Dynamics.IsFrequentlyHypercyclicVector`,
`Dynamics.IsFrequentlyHypercyclic`), develops positive-iterate orbit equivalence on perfect $T_1$
spaces (`Dynamics.dense_range_pow_succ_iff_isHypercyclicVector`,
`Dynamics.exists_dense_range_pow_succ_iff_isHypercyclic`), CLM characterizations and conjugacy
invariances for hypercyclicity, frequent hypercyclicity, Devaney chaos
(`Dynamics.isDevaneyChaotic_clm_iff_isHypercyclic_and_dense_periodicPts`), and hypercyclic
subspaces (`Dynamics.IsHypercyclicSubspace`, `Dynamics.HasHypercyclicSubspace`), together with
topological and continuous linear conjugacy equivalences.

## Main declarations

- `Dynamics.dense_range_iterate_succ_iff_isTransitivePoint`,
  `Dynamics.dense_range_pow_succ_iff_isHypercyclicVector`,
  `Dynamics.exists_dense_range_pow_succ_iff_isHypercyclic`,
  `Dynamics.dense_range_pow_succ_iff_isHypercyclicVector_of_tvs`,
  `Dynamics.exists_dense_range_pow_succ_iff_isHypercyclic_of_tvs`.
- `Dynamics.IsFrequentlyHypercyclicVector`, `Dynamics.isFrequentlyHypercyclicVector_def`,
  `Dynamics.isFrequentlyHypercyclicVector_iff`, `Dynamics.IsFrequentlyHypercyclic`,
  `Dynamics.isFrequentlyHypercyclic_def`, `Dynamics.isFrequentlyHypercyclic_iff`,
  `Dynamics.isFrequentlyHypercyclicVector_iff_liminf_prefixCard_succ`,
  `Dynamics.IsFrequentlyHypercyclicVector.isHypercyclicVector`,
  `Dynamics.IsFrequentlyHypercyclic.isHypercyclic`,
  `Dynamics.isFrequentlyHypercyclicVector_iff_pos_iterates`.
- `Dynamics.IsHypercyclicVector.map_conj`, `Dynamics.isHypercyclicVector_iff_of_conjugate`,
  `Dynamics.isHypercyclic_iff_of_conjugate`,
  `Dynamics.IsFrequentlyHypercyclicVector.map_conj`,
  `Dynamics.isFrequentlyHypercyclicVector_iff_of_conjugate`,
  `Dynamics.isFrequentlyHypercyclic_iff_of_conjugate`,
  `ContinuousLinearEquiv.isHypercyclic_conj_iff`,
  `ContinuousLinearEquiv.isHypercyclic_arrowCongr_iff`,
  `ContinuousLinearEquiv.isFrequentlyHypercyclic_conj_iff`,
  `ContinuousLinearEquiv.isFrequentlyHypercyclic_arrowCongr_iff`.
- `Dynamics.isDevaneyChaotic_clm_iff_isHypercyclic_and_dense_periodicPts`,
  `Dynamics.isDevaneyChaotic_clm_iff_of_tvs`,
  `Dynamics.isTopologicallyTransitive_iff_of_conjugate`,
  `Dynamics.isTopologicallyMixing_iff_of_conjugate`,
  `Dynamics.dense_periodicPts_iff_of_conjugate`,
  `Dynamics.isDevaneyChaotic_iff_of_conjugate`, `Homeomorph.isDevaneyChaotic_conj_iff`,
  `ContinuousLinearEquiv.isTopologicallyMixing_conj_iff`,
  `ContinuousLinearEquiv.dense_periodicPts_conj_iff`,
  `ContinuousLinearEquiv.isDevaneyChaotic_conj_iff`,
  `ContinuousLinearEquiv.isDevaneyChaotic_arrowCongr_iff`.
- `Dynamics.IsHypercyclicSubspace`, `Dynamics.isHypercyclicSubspace_def`,
  `Dynamics.isHypercyclicSubspace_iff`, `Dynamics.HasHypercyclicSubspace`,
  `Dynamics.hasHypercyclicSubspace_def`, `Dynamics.hasHypercyclicSubspace_iff`,
  `Dynamics.HasHypercyclicSubspace.isHypercyclic`,
  `Dynamics.IsHypercyclicSubspace.map_conj`,
  `Dynamics.hasHypercyclicSubspace_iff_of_conjugate`,
  `ContinuousLinearEquiv.hasHypercyclicSubspace_conj_iff`,
  `ContinuousLinearEquiv.hasHypercyclicSubspace_arrowCongr_iff`.

## References

* Antoni López-Martínez, *Frequently hypercyclic composition operators on the little Lipschitz
  space of a rooted tree*, arXiv:2505.02397 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

section PositiveIterateBridge

/-- On a perfect $T_1$ space $X$, the strictly positive forward orbit
$\{f^{[n+1]}(x) \mid n \in \mathbb{N}\}$ is dense in $X$ if and only if $x$ is a transitive point
for $f : X \to X$. -/
theorem dense_range_iterate_succ_iff_isTransitivePoint {X : Type*} [TopologicalSpace X]
    [T1Space X] [PerfectSpace X] (f : X → X) (x : X) :
    Dense (Set.range fun n : ℕ ↦ f^[n + 1] x) ↔ IsTransitivePoint f x := by
  rw [isTransitivePoint_iff]
  refine ⟨fun h ↦ h.mono ?_, fun h ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  · rw [dense_iff_inter_open]
    intro U hU ⟨u, hu⟩
    have hne : (U \ {x}).Nonempty := by
      by_cases hux : u = x
      · subst hux
        obtain ⟨z, ⟨hzU, _⟩, hzu⟩ :=
          preperfect_iff_nhds.mp hU.preperfect u hu U (hU.mem_nhds hu)
        exact ⟨z, hzU, hzu⟩
      · exact ⟨u, hu, hux⟩
    obtain ⟨_, ⟨hyU, hyx⟩, k, rfl⟩ :=
      h.inter_open_nonempty (U \ {x}) (hU.sdiff isClosed_singleton) hne
    rcases k with _ | n
    · exact False.elim (hyx rfl)
    · exact ⟨f^[n + 1] x, hyU, n, rfl⟩

/-- On a perfect $T_1$ topological module $X$, the strictly positive operator orbit
$\{(T^{n+1})(x) \mid n \in \mathbb{N}\}$ is dense in $X$ if and only if $x$ is a hypercyclic
vector for $T : X \to_L[\mathbb{K}] X$. -/
theorem dense_range_pow_succ_iff_isHypercyclicVector {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [PerfectSpace X]
    (T : X →L[𝕜] X) (x : X) :
    Dense (Set.range fun n : ℕ ↦ (T ^ (n + 1)) x) ↔ IsHypercyclicVector T x := by
  simp only [clm_pow_apply_eq_iterate, isHypercyclicVector_iff_isTransitivePoint,
    dense_range_iterate_succ_iff_isTransitivePoint]

/-- On a perfect $T_1$ topological module $X$, there exists $x \in X$ whose strictly positive
orbit $\{(T^{n+1})(x) \mid n \in \mathbb{N}\}$ is dense in $X$ if and only if
$T : X \to_L[\mathbb{K}] X$ is hypercyclic. -/
theorem exists_dense_range_pow_succ_iff_isHypercyclic {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [PerfectSpace X]
    (T : X →L[𝕜] X) :
    (∃ x : X, Dense (Set.range fun n : ℕ ↦ (T ^ (n + 1)) x)) ↔ IsHypercyclic T := by
  simp only [dense_range_pow_succ_iff_isHypercyclicVector, isHypercyclic_iff]

/-- Over a nontrivially normed field $\mathbb{K}$, on any $T_1$ topological vector space $X$,
$\{(T^{n+1})(x) \mid n \in \mathbb{N}\}$ is dense in $X$ if and only if $x$ is hypercyclic for
$T : X \to_L[\mathbb{K}] X$. -/
theorem dense_range_pow_succ_iff_isHypercyclicVector_of_tvs {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X]
    [ContinuousAdd X] [ContinuousSMul 𝕜 X] (T : X →L[𝕜] X) (x : X) :
    Dense (Set.range fun n : ℕ ↦ (T ^ (n + 1)) x) ↔ IsHypercyclicVector T x := by
  by_cases hnt : Nontrivial X
  · have : PerfectSpace X := perfectSpace_of_module 𝕜 X
    exact dense_range_pow_succ_iff_isHypercyclicVector T x
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    rw [isHypercyclicVector_iff]
    exact ⟨fun _ y ↦ Subsingleton.elim y ((T ^ 0) x) ▸ subset_closure ⟨0, rfl⟩,
      fun _ y ↦ Subsingleton.elim y ((T ^ 1) x) ▸ subset_closure ⟨0, rfl⟩⟩

/-- Over a nontrivially normed field $\mathbb{K}$, on any $T_1$ topological vector space $X$,
there exists $x \in X$ with dense strictly positive orbit $\{(T^{n+1})(x) \mid n \in \mathbb{N}\}$
if and only if $T : X \to_L[\mathbb{K}] X$ is hypercyclic. -/
theorem exists_dense_range_pow_succ_iff_isHypercyclic_of_tvs {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X]
    [ContinuousAdd X] [ContinuousSMul 𝕜 X] (T : X →L[𝕜] X) :
    (∃ x : X, Dense (Set.range fun n : ℕ ↦ (T ^ (n + 1)) x)) ↔ IsHypercyclic T := by
  simp only [dense_range_pow_succ_iff_isHypercyclicVector_of_tvs, isHypercyclic_iff]

end PositiveIterateBridge

section FrequentHypercyclicity

private lemma intertwine_clm_pow_apply {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [AddCommMonoid Y] [Module 𝕜 X] [Module 𝕜 Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) (n : ℕ) (x : X) :
    e ((T ^ n) x) = (S ^ n) (e x) := by
  rw [clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate]
  exact Function.Semiconj.iterate_right hconj n x

private lemma conjugate_clm_symm {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [AddCommMonoid Y] [Module 𝕜 X] [Module 𝕜 Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) (y : Y) :
    e.symm (S y) = T (e.symm y) :=
  e.injective (by simp [hconj])

section GeneralSemiring

variable {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [AddCommMonoid Y]
  [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y]

/-- A vector $x \in X$ in a topological module $X$ is frequently hypercyclic for
$T : X \to_L[\mathbb{K}] X$ if for every nonempty open $U \subseteq X$, the return-time set
$\{n \in \mathbb{N} \mid T^n x \in U\}$ has strictly positive lower natural density. -/
@[expose] def IsFrequentlyHypercyclicVector (T : X →L[𝕜] X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → 0 < lowerNaturalDensity {n : ℕ | (T ^ n) x ∈ U}

/-- Definitional equality for `Dynamics.IsFrequentlyHypercyclicVector`. -/
lemma isFrequentlyHypercyclicVector_def (T : X →L[𝕜] X) (x : X) :
    IsFrequentlyHypercyclicVector T x =
      (∀ U : Set X, IsOpen U → U.Nonempty → 0 < lowerNaturalDensity {n : ℕ | (T ^ n) x ∈ U}) := rfl

/-- Equivalence characterizing `Dynamics.IsFrequentlyHypercyclicVector`. -/
@[simp, grind =]
lemma isFrequentlyHypercyclicVector_iff {T : X →L[𝕜] X} {x : X} :
    IsFrequentlyHypercyclicVector T x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → 0 < lowerNaturalDensity {n : ℕ | (T ^ n) x ∈ U} :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
frequently hypercyclic if it admits at least one frequently hypercyclic vector in $X$. -/
@[expose]
def IsFrequentlyHypercyclic (T : X →L[𝕜] X) : Prop :=
  ∃ x : X, IsFrequentlyHypercyclicVector T x

/-- Definitional equality for `Dynamics.IsFrequentlyHypercyclic`. -/
lemma isFrequentlyHypercyclic_def (T : X →L[𝕜] X) :
    IsFrequentlyHypercyclic T = (∃ x : X, IsFrequentlyHypercyclicVector T x) := rfl

/-- Equivalence characterizing `Dynamics.IsFrequentlyHypercyclic`. -/
@[simp, grind =]
lemma isFrequentlyHypercyclic_iff {T : X →L[𝕜] X} :
    IsFrequentlyHypercyclic T ↔ ∃ x : X, IsFrequentlyHypercyclicVector T x := Iff.rfl

/-- Frequent hypercyclicity of a vector $x$ expressed directly via the lower limit of the
zero-based prefix ratios $|\{0 \le n \le N \mid T^n x \in U\}| / (N + 1)$. -/
theorem isFrequentlyHypercyclicVector_iff_liminf_prefixCard_succ (T : X →L[𝕜] X) (x : X) :
    IsFrequentlyHypercyclicVector T x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        0 < Filter.liminf
          (fun N : ℕ ↦ (prefixCard {n : ℕ | (T ^ n) x ∈ U} (N + 1) : ℝ) / ((N : ℝ) + 1))
          Filter.atTop := by
  have hshift (A : Set ℕ) : lowerNaturalDensity A =
      Filter.liminf (fun N : ℕ ↦ (prefixCard A (N + 1) : ℝ) / ((N : ℝ) + 1)) Filter.atTop := by
    rw [lowerNaturalDensity_eq_liminf_prefixCard,
      ← Filter.liminf_nat_add (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) 1]
    simp only [Nat.cast_add, Nat.cast_one]
  simp_rw [isFrequentlyHypercyclicVector_iff, hshift]

/-- Every frequently hypercyclic vector is a hypercyclic vector. -/
theorem IsFrequentlyHypercyclicVector.isHypercyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsFrequentlyHypercyclicVector T x) : IsHypercyclicVector T x := by
  rw [isHypercyclicVector_iff, dense_iff_inter_open]; intro U hU hUne
  obtain ⟨n, hn⟩ := (infinite_of_lowerNaturalDensity_pos (hx U hU hUne)).nonempty
  exact ⟨(T ^ n) x, hn, n, rfl⟩

/-- Every frequently hypercyclic continuous linear operator is hypercyclic. -/
theorem IsFrequentlyHypercyclic.isHypercyclic {T : X →L[𝕜] X} (hT : IsFrequentlyHypercyclic T) :
    IsHypercyclic T :=
  let ⟨x, hx⟩ := isFrequentlyHypercyclic_iff.mp hT
  isHypercyclic_iff.mpr ⟨x, hx.isHypercyclicVector⟩

/-- Restricting the visit-time set to positive iterates $n \ge 1$ yields an equivalent formulation
of `Dynamics.IsFrequentlyHypercyclicVector`. -/
theorem isFrequentlyHypercyclicVector_iff_pos_iterates (T : X →L[𝕜] X) (x : X) :
    IsFrequentlyHypercyclicVector T x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        0 < lowerNaturalDensity {n : ℕ | 1 ≤ n ∧ (T ^ n) x ∈ U} := by
  rw [isFrequentlyHypercyclicVector_iff]
  refine forall_congr' fun U ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hset : {n : ℕ | 1 ≤ n ∧ (T ^ n) x ∈ U} = {n : ℕ | (T ^ n) x ∈ U} \ {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, hp⟩ ↦ ⟨hp, by omega⟩, fun ⟨hp, h0⟩ ↦ ⟨by omega, hp⟩⟩
  rw [hset, lowerNaturalDensity_diff_finite _ (Set.finite_singleton 0)]

/-- Transfer of `IsHypercyclicVector` across a topological linear conjugacy `e ∘ T = S ∘ e`. -/
theorem IsHypercyclicVector.map_conj {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) {x : X} (hx : IsHypercyclicVector T x) :
    IsHypercyclicVector S (e x) := by
  rw [isHypercyclicVector_iff, dense_iff_inter_open]
  intro V hV ⟨y, hy⟩
  obtain ⟨_, huV, n, rfl⟩ := (isHypercyclicVector_iff.mp hx).inter_open_nonempty
    (e ⁻¹' V) (hV.preimage e.continuous) ⟨e.symm y, by simpa using hy⟩
  exact ⟨(S ^ n) (e x), by simpa [intertwine_clm_pow_apply hconj n x] using huV, n, rfl⟩

/-- Equivalence of `IsHypercyclicVector` under topological linear conjugacy `e ∘ T = S ∘ e`. -/
theorem isHypercyclicVector_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) (x : X) :
    IsHypercyclicVector S (e x) ↔ IsHypercyclicVector T x :=
  ⟨fun hy ↦ by simpa using hy.map_conj (conjugate_clm_symm hconj),
    fun hx ↦ hx.map_conj hconj⟩

/-- Invariance of `IsHypercyclic` under topological linear conjugacy `e ∘ T = S ∘ e`. -/
theorem isHypercyclic_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) :
    IsHypercyclic T ↔ IsHypercyclic S := by
  simp only [isHypercyclic_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx.map_conj hconj⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm y, hy.map_conj (conjugate_clm_symm hconj)⟩⟩

/-- Transfer of `IsFrequentlyHypercyclicVector` across a topological linear conjugacy
`e ∘ T = S ∘ e`. -/
theorem IsFrequentlyHypercyclicVector.map_conj {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) {x : X} (hx : IsFrequentlyHypercyclicVector T x) :
    IsFrequentlyHypercyclicVector S (e x) := by
  rw [isFrequentlyHypercyclicVector_iff]
  intro V hV ⟨y, hy⟩
  have hset : {n : ℕ | (S ^ n) (e x) ∈ V} = {n : ℕ | (T ^ n) x ∈ e ⁻¹' V} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, intertwine_clm_pow_apply hconj n x]
  rw [hset]
  exact isFrequentlyHypercyclicVector_iff.mp hx (e ⁻¹' V) (hV.preimage e.continuous)
    ⟨e.symm y, by simpa using hy⟩

/-- Equivalence of `IsFrequentlyHypercyclicVector` under topological linear conjugacy
`e ∘ T = S ∘ e`. -/
theorem isFrequentlyHypercyclicVector_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (hconj : ∀ x : X, e (T x) = S (e x)) (x : X) :
    IsFrequentlyHypercyclicVector S (e x) ↔ IsFrequentlyHypercyclicVector T x :=
  ⟨fun hy ↦ by simpa using hy.map_conj (conjugate_clm_symm hconj),
    fun hx ↦ hx.map_conj hconj⟩

/-- Invariance of `IsFrequentlyHypercyclic` under topological linear conjugacy `e ∘ T = S ∘ e`. -/
theorem isFrequentlyHypercyclic_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) :
    IsFrequentlyHypercyclic T ↔ IsFrequentlyHypercyclic S := by
  simp only [isFrequentlyHypercyclic_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx.map_conj hconj⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm y, hy.map_conj (conjugate_clm_symm hconj)⟩⟩

end GeneralSemiring

end FrequentHypercyclicity

section DevaneyChaos

/-- On a perfect $T_1$ second-countable Baire topological module $X$, a continuous linear operator
$T : X \to_L[\mathbb{K}] X$ is Devaney chaotic if and only if $T$ is hypercyclic and has a dense
set of periodic points. -/
theorem isDevaneyChaotic_clm_iff_isHypercyclic_and_dense_periodicPts {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [SecondCountableTopology X] [BaireSpace X]
    [T1Space X] [PerfectSpace X] (T : X →L[𝕜] X) :
    IsDevaneyChaotic (⇑T) ↔ IsHypercyclic T ∧ Dense (Function.periodicPts (⇑T)) := by
  rw [isDevaneyChaotic_iff, isHypercyclic_iff_isTopologicallyTransitive_of_perfectSpace]

/-- On a second-countable Baire $T_1$ topological vector space over a nontrivially normed field
$\mathbb{K}$, $T : X \to_L[\mathbb{K}] X$ is Devaney chaotic if and only if $T$ is hypercyclic and
has a dense set of periodic points. -/
theorem isDevaneyChaotic_clm_iff_of_tvs {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [SecondCountableTopology X] [BaireSpace X] (T : X →L[𝕜] X) :
    IsDevaneyChaotic (⇑T) ↔ IsHypercyclic T ∧ Dense (Function.periodicPts (⇑T)) := by
  rw [isDevaneyChaotic_iff, isHypercyclic_iff_isTopologicallyTransitive]

private lemma homeomorph_semiconj_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X ≃ₜ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    Function.Semiconj e.symm g f := fun y ↦
  e.injective (by simp [hconj (e.symm y)])

private lemma isTopologicallyTransitive_of_semiconj {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hc : Function.Semiconj e f g) (hf : IsTopologicallyTransitive f) :
    IsTopologicallyTransitive g := by
  rw [isTopologicallyTransitive_iff] at hf ⊢
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨n, _, ⟨x, hxU, rfl⟩, hxV⟩ := hf (e ⁻¹' U) (e ⁻¹' V)
    (hU.preimage e.continuous) ⟨e.symm u, by simpa using hu⟩
    (hV.preimage e.continuous) ⟨e.symm v, by simpa using hv⟩
  exact ⟨n, g^[n] (e x), ⟨e x, hxU, rfl⟩, by simpa [hc.iterate_right n x] using hxV⟩

private lemma isTopologicallyMixing_of_semiconj {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hc : Function.Semiconj e f g) (hf : IsTopologicallyMixing f) :
    IsTopologicallyMixing g := by
  rw [isTopologicallyMixing_iff] at hf ⊢
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨N, hN⟩ := hf (e ⁻¹' U) (e ⁻¹' V)
    (hU.preimage e.continuous) ⟨e.symm u, by simpa using hu⟩
    (hV.preimage e.continuous) ⟨e.symm v, by simpa using hv⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨x, hxU, rfl⟩, hxV⟩ := hN n hn
  exact ⟨g^[n] (e x), ⟨e x, hxU, rfl⟩, by simpa [hc.iterate_right n x] using hxV⟩

private lemma dense_periodicPts_of_semiconj {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hc : Function.Semiconj e f g) (hd : Dense (Function.periodicPts f)) :
    Dense (Function.periodicPts g) := by
  rw [dense_iff_inter_open]
  intro V hV ⟨y, hy⟩
  obtain ⟨x, hxV, hxp⟩ := hd.inter_open_nonempty (e ⁻¹' V)
    (hV.preimage e.continuous) ⟨e.symm y, by simpa using hy⟩
  exact ⟨e x, hxV, hc.mapsTo_periodicPts hxp⟩

/-- Invariance of `IsTopologicallyTransitive` under homeomorphic conjugacy `e ∘ f = g ∘ e`. -/
theorem isTopologicallyTransitive_iff_of_conjugate {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) :
    IsTopologicallyTransitive f ↔ IsTopologicallyTransitive g :=
  ⟨isTopologicallyTransitive_of_semiconj hconj,
    isTopologicallyTransitive_of_semiconj (homeomorph_semiconj_symm hconj)⟩

/-- Invariance of `IsTopologicallyMixing` under homeomorphic conjugacy `e ∘ f = g ∘ e`. -/
theorem isTopologicallyMixing_iff_of_conjugate {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) :
    IsTopologicallyMixing f ↔ IsTopologicallyMixing g :=
  ⟨isTopologicallyMixing_of_semiconj hconj,
    isTopologicallyMixing_of_semiconj (homeomorph_semiconj_symm hconj)⟩

/-- Invariance of `Dense (Function.periodicPts ·)` under homeomorphic conjugacy `e ∘ f = g ∘ e`. -/
theorem dense_periodicPts_iff_of_conjugate {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) :
    Dense (Function.periodicPts f) ↔ Dense (Function.periodicPts g) :=
  ⟨dense_periodicPts_of_semiconj hconj,
    dense_periodicPts_of_semiconj (homeomorph_semiconj_symm hconj)⟩

/-- Invariance of `Dynamics.IsDevaneyChaotic` under homeomorphic conjugacy `e ∘ f = g ∘ e`. -/
theorem isDevaneyChaotic_iff_of_conjugate {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) :
    IsDevaneyChaotic f ↔ IsDevaneyChaotic g := by
  rw [isDevaneyChaotic_iff, isDevaneyChaotic_iff,
    isTopologicallyTransitive_iff_of_conjugate hconj, dense_periodicPts_iff_of_conjugate hconj]

end DevaneyChaos

section HypercyclicSubspaces

variable {𝕜 X Y : Type*} [DivisionRing 𝕜] [AddCommGroup X] [AddCommGroup Y]
  [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y]

/-- A submodule $M \subseteq X$ of a topological vector space $X$ over a division ring $\mathbb{K}$
is a hypercyclic subspace for $T : X \to_L[\mathbb{K}] X$ if $M$ is closed in $X$, $M$ is infinite
dimensional over $\mathbb{K}$, and every nonzero vector $x \in M \setminus \{0\}$ is hypercyclic
for $T$. -/
def IsHypercyclicSubspace (T : X →L[𝕜] X) (M : Submodule 𝕜 X) : Prop :=
  IsClosed (M : Set X) ∧ ¬ FiniteDimensional 𝕜 M ∧ ∀ x ∈ M, x ≠ 0 → IsHypercyclicVector T x

/-- Equivalence characterizing `Dynamics.IsHypercyclicSubspace`. -/
@[simp, grind =]
lemma isHypercyclicSubspace_iff {T : X →L[𝕜] X} {M : Submodule 𝕜 X} :
    IsHypercyclicSubspace T M ↔
      IsClosed (M : Set X) ∧ ¬ FiniteDimensional 𝕜 M ∧
        ∀ x ∈ M, x ≠ 0 → IsHypercyclicVector T x :=
  Iff.rfl

/-- Definitional equality for `Dynamics.IsHypercyclicSubspace`. -/
lemma isHypercyclicSubspace_def (T : X →L[𝕜] X) (M : Submodule 𝕜 X) :
    IsHypercyclicSubspace T M =
      (IsClosed (M : Set X) ∧ ¬ FiniteDimensional 𝕜 M ∧
        ∀ x ∈ M, x ≠ 0 → IsHypercyclicVector T x) :=
  propext isHypercyclicSubspace_iff

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ admits a hypercyclic subspace if there
exists a submodule $M \subseteq X$ satisfying `Dynamics.IsHypercyclicSubspace T M`. -/
def HasHypercyclicSubspace (T : X →L[𝕜] X) : Prop :=
  ∃ M : Submodule 𝕜 X, IsHypercyclicSubspace T M

/-- Equivalence characterizing `Dynamics.HasHypercyclicSubspace`. -/
@[simp, grind =]
lemma hasHypercyclicSubspace_iff {T : X →L[𝕜] X} :
    HasHypercyclicSubspace T ↔ ∃ M : Submodule 𝕜 X, IsHypercyclicSubspace T M :=
  Iff.rfl

/-- Definitional equality for `Dynamics.HasHypercyclicSubspace`. -/
lemma hasHypercyclicSubspace_def (T : X →L[𝕜] X) :
    HasHypercyclicSubspace T = (∃ M : Submodule 𝕜 X, IsHypercyclicSubspace T M) :=
  propext hasHypercyclicSubspace_iff

/-- Every operator admitting a hypercyclic subspace is hypercyclic. -/
theorem HasHypercyclicSubspace.isHypercyclic {T : X →L[𝕜] X}
    (hT : HasHypercyclicSubspace T) : IsHypercyclic T := by
  obtain ⟨M, _, hinf, hvec⟩ := hasHypercyclicSubspace_iff.mp hT
  have hne_bot : M ≠ ⊥ := by
    rintro rfl
    exact hinf inferInstance
  obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact isHypercyclic_iff.mpr ⟨x, hvec x hxM hx0⟩

/-- Transfer of `IsHypercyclicSubspace` across a topological linear conjugacy `e ∘ T = S ∘ e`. -/
theorem IsHypercyclicSubspace.map_conj {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) {M : Submodule 𝕜 X}
    (hM : IsHypercyclicSubspace T M) :
    IsHypercyclicSubspace S (M.map e.toLinearEquiv.toLinearMap) := by
  obtain ⟨hcl, hinf, hvec⟩ := isHypercyclicSubspace_iff.mp hM
  refine isHypercyclicSubspace_iff.mpr
    ⟨?_, fun _ ↦ hinf (Module.Finite.equiv (e.toLinearEquiv.submoduleMap M).symm), ?_⟩
  · have hset : ((M.map e.toLinearEquiv.toLinearMap : Submodule 𝕜 Y) : Set Y) =
        e.symm ⁻¹' (M : Set X) := by
      ext y
      simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
        fun hy ↦ ⟨e.symm y, hy, by simp⟩⟩
    rw [hset]
    exact hcl.preimage e.symm.continuous
  · rintro _ ⟨x, hxM, rfl⟩ hex0
    have hx0 : x ≠ 0 := fun h0 ↦ hex0 (by simp [h0])
    exact (hvec x hxM hx0).map_conj hconj

/-- Invariance of `HasHypercyclicSubspace` under topological linear conjugacy `e ∘ T = S ∘ e`. -/
theorem hasHypercyclicSubspace_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) :
    HasHypercyclicSubspace T ↔ HasHypercyclicSubspace S := by
  simp only [hasHypercyclicSubspace_iff]
  exact ⟨fun ⟨M, hM⟩ ↦ ⟨M.map e.toLinearEquiv.toLinearMap, hM.map_conj hconj⟩,
    fun ⟨N, hN⟩ ↦ ⟨N.map e.symm.toLinearEquiv.toLinearMap,
      hN.map_conj (conjugate_clm_symm hconj)⟩⟩

end HypercyclicSubspaces

end Dynamics

namespace Homeomorph

/-- Conjugacy invariance of `Dynamics.IsDevaneyChaotic` under a homeomorphism `e : X ≃ₜ Y`. -/
theorem isDevaneyChaotic_conj_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (f : X → X) :
    Dynamics.IsDevaneyChaotic (e ∘ f ∘ e.symm) ↔ Dynamics.IsDevaneyChaotic f :=
  (Dynamics.isDevaneyChaotic_iff_of_conjugate (e := e) (fun x ↦ by simp)).symm

end Homeomorph

namespace ContinuousLinearEquiv

section Semiring

variable {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [AddCommMonoid Y]
  [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y]

/-- Conjugacy invariance of `Dynamics.IsHypercyclic` under `e : X ≃L[𝕜] Y`. -/
theorem isHypercyclic_conj_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.IsHypercyclic (e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap) ↔
      Dynamics.IsHypercyclic T :=
  (Dynamics.isHypercyclic_iff_of_conjugate (e := e) (fun x ↦ by simp)).symm

/-- Conjugacy invariance of `Dynamics.IsFrequentlyHypercyclic` under `e : X ≃L[𝕜] Y`. -/
theorem isFrequentlyHypercyclic_conj_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.IsFrequentlyHypercyclic
        (e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap) ↔
      Dynamics.IsFrequentlyHypercyclic T :=
  (Dynamics.isFrequentlyHypercyclic_iff_of_conjugate (e := e) (fun x ↦ by simp)).symm

/-- Conjugacy invariance of `Dynamics.IsTopologicallyMixing` under `e : X ≃L[𝕜] Y`. -/
theorem isTopologicallyMixing_conj_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.IsTopologicallyMixing
        ⇑(e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap) ↔
      Dynamics.IsTopologicallyMixing (⇑T) :=
  (Dynamics.isTopologicallyMixing_iff_of_conjugate (e := e.toHomeomorph) (fun x ↦ by simp)).symm

/-- Conjugacy invariance of `Dense (Function.periodicPts ·)` under `e : X ≃L[𝕜] Y`. -/
theorem dense_periodicPts_conj_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dense (Function.periodicPts
        ⇑(e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap)) ↔
      Dense (Function.periodicPts (⇑T)) :=
  (Dynamics.dense_periodicPts_iff_of_conjugate (e := e.toHomeomorph) (fun x ↦ by simp)).symm

/-- Conjugacy invariance of `Dynamics.IsDevaneyChaotic` under `e : X ≃L[𝕜] Y`. -/
theorem isDevaneyChaotic_conj_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.IsDevaneyChaotic ⇑(e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap) ↔
      Dynamics.IsDevaneyChaotic (⇑T) :=
  (Dynamics.isDevaneyChaotic_iff_of_conjugate (e := e.toHomeomorph) (fun x ↦ by simp)).symm

end Semiring

/-- Conjugacy invariance of `Dynamics.HasHypercyclicSubspace` under `e : X ≃L[𝕜] Y`. -/
theorem hasHypercyclicSubspace_conj_iff {𝕜 X Y : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [AddCommGroup Y] [Module 𝕜 X] [Module 𝕜 Y]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.HasHypercyclicSubspace
        (e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap) ↔
      Dynamics.HasHypercyclicSubspace T :=
  (Dynamics.hasHypercyclicSubspace_iff_of_conjugate (e := e) (fun x ↦ by simp)).symm

section ArrowCongr

variable {𝕜 X Y : Type*} [NormedField 𝕜] [AddCommGroup X] [AddCommGroup Y]
  [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y]
  [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
  [ContinuousConstSMul 𝕜 X] [ContinuousConstSMul 𝕜 Y]

/-- `ContinuousLinearEquiv.arrowCongr` conjugacy invariance of `Dynamics.IsHypercyclic`. -/
theorem isHypercyclic_arrowCongr_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.IsHypercyclic (e.arrowCongr e T) ↔ Dynamics.IsHypercyclic T :=
  e.isHypercyclic_conj_iff T

/-- `ContinuousLinearEquiv.arrowCongr` conjugacy invariance of
`Dynamics.IsFrequentlyHypercyclic`. -/
theorem isFrequentlyHypercyclic_arrowCongr_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.IsFrequentlyHypercyclic (e.arrowCongr e T) ↔ Dynamics.IsFrequentlyHypercyclic T :=
  e.isFrequentlyHypercyclic_conj_iff T

/-- `ContinuousLinearEquiv.arrowCongr` conjugacy invariance of `Dynamics.IsDevaneyChaotic`. -/
theorem isDevaneyChaotic_arrowCongr_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.IsDevaneyChaotic ⇑(e.arrowCongr e T) ↔ Dynamics.IsDevaneyChaotic (⇑T) :=
  e.isDevaneyChaotic_conj_iff T

/-- `ContinuousLinearEquiv.arrowCongr` conjugacy invariance of
`Dynamics.HasHypercyclicSubspace`. -/
theorem hasHypercyclicSubspace_arrowCongr_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.HasHypercyclicSubspace (e.arrowCongr e T) ↔ Dynamics.HasHypercyclicSubspace T :=
  e.hasHypercyclicSubspace_conj_iff T

end ArrowCongr

end ContinuousLinearEquiv
