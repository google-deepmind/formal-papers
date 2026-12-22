module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Topology.Algebra.Module.PerfectSpace

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Birkhoff's Transitivity Theorem and Hypercyclicity and Mixing Criteria

This module establishes Birkhoff's transitivity theorem and the Kitai--Gethner--Shapiro
dense-subset hypercyclicity and topological mixing criteria for continuous linear operators on
topological modules and topological vector spaces, together with concrete realizations on
$\mathbb{R}^{\mathbb{N}}$.

## Main declarations

- `Dynamics.IsHypercyclicVector.isTopologicallyTransitive_of_perfectSpace`,
  `Dynamics.IsHypercyclic.isTopologicallyTransitive_of_perfectSpace`,
  `Dynamics.isGδ_hypercyclicVectors`,
  `Dynamics.IsTopologicallyTransitive.residual_hypercyclicVectors`,
  `Dynamics.IsTopologicallyTransitive.dense_hypercyclicVectors`,
  `Dynamics.IsTopologicallyTransitive.isHypercyclic`,
  `Dynamics.isHypercyclic_iff_isTopologicallyTransitive_of_perfectSpace`,
  `Dynamics.IsHypercyclicVector.isTopologicallyTransitive`,
  `Dynamics.IsHypercyclic.isTopologicallyTransitive`,
  `Dynamics.isHypercyclic_iff_isTopologicallyTransitive`: Birkhoff's transitivity theorem.
- `Dynamics.isTopologicallyTransitive_clm_of_dense_tendsto_zero`,
  `Dynamics.isHypercyclic_of_dense_tendsto_zero`,
  `Dynamics.isTopologicallyMixing_clm_of_dense_tendsto_zero`: Kitai--Gethner--Shapiro criteria.
- `Dynamics.exists_nontrivial_isTopologicallyMixing_clm`,
  `Dynamics.exists_nontrivial_isHypercyclic_clm`,
  `Dynamics.exists_nontrivial_isTopologicallyTransitive_clm`: `[Nontrivial]` realizations on
  $\mathbb{R}^{\mathbb{N}}$.

## References

* Vincent Béhani, *Linear dynamics of an operator associated to the Collatz map*,
  arXiv:2303.03203 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section BirkhoffTransitivityPerfect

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

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- On a perfect $T_1$ topological module $X$, if $T : X \to_L[\mathbb{K}] X$ admits a hypercyclic
vector $x$, then $T$ is topologically transitive. -/
theorem IsHypercyclicVector.isTopologicallyTransitive_of_perfectSpace [T1Space X] [PerfectSpace X]
    {T : X →L[𝕜] X} {x : X} (hx : IsHypercyclicVector T x) :
    IsTopologicallyTransitive (⇑T) := by
  classical
  rw [isHypercyclicVector_iff] at hx
  rw [isTopologicallyTransitive_clm_iff]
  intro U V hU hUne hV hVne
  obtain ⟨_, huU, ⟨n₁, rfl⟩⟩ := hx.inter_open_nonempty U hU hUne
  let s : Finset X := (Finset.range (n₁ + 1)).image fun j : ℕ ↦ (T ^ j) x
  obtain ⟨_, ⟨hvV, hvs⟩, ⟨n₂, rfl⟩⟩ := hx.inter_open_nonempty (V \ (s : Set X))
    (hV.sdiff s.finite_toSet.isClosed) (nonempty_sdiff_finset_of_isOpen_perfect s hV hVne)
  have hlt : n₁ < n₂ := by
    by_contra hle
    exact hvs (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨n₂, Finset.mem_range.mpr (by omega), rfl⟩))
  refine ⟨n₂ - n₁, (T ^ n₂) x, ⟨(T ^ n₁) x, huU, ?_⟩, hvV⟩
  rw [clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hlt.le, ← clm_pow_apply_eq_iterate]

/-- On a perfect $T_1$ topological module $X$, every hypercyclic continuous linear operator
$T : X \to_L[\mathbb{K}] X$ is topologically transitive. -/
theorem IsHypercyclic.isTopologicallyTransitive_of_perfectSpace [T1Space X] [PerfectSpace X]
    {T : X →L[𝕜] X} (hT : IsHypercyclic T) :
    IsTopologicallyTransitive (⇑T) := by
  obtain ⟨x, hx⟩ := isHypercyclic_iff.mp hT
  exact hx.isTopologicallyTransitive_of_perfectSpace

private lemma hypercyclicVectors_eq_iInter_countableBasis [SecondCountableTopology X]
    (T : X →L[𝕜] X) :
    {x : X | IsHypercyclicVector T x} =
      ⋂ b : {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty},
        ⋃ n : ℕ, ⇑(T ^ n) ⁻¹' b.val := by
  ext x
  rw [Set.mem_ofPred_eq, isHypercyclicVector_iff,
    (TopologicalSpace.isBasis_countableBasis X).dense_iff, Set.mem_iInter]
  exact ⟨fun hx ⟨U, hU, hUne⟩ ↦ by
      obtain ⟨_, hnU, n, rfl⟩ := hx U hU hUne; exact Set.mem_iUnion.mpr ⟨n, hnU⟩,
    fun hx U hU hUne ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hx ⟨U, hU, hUne⟩); exact ⟨(T ^ n) x, hn, n, rfl⟩⟩

/-- On a second-countable topological module $X$, the set of hypercyclic vectors of any continuous
linear operator $T : X \to_L[\mathbb{K}] X$ is a $G_\delta$ subset of $X$. -/
theorem isGδ_hypercyclicVectors [SecondCountableTopology X] (T : X →L[𝕜] X) :
    IsGδ {x : X | IsHypercyclicVector T x} := by
  let B := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  rw [hypercyclicVectors_eq_iInter_countableBasis T]
  exact IsGδ.iInter_of_isOpen fun b ↦ isOpen_iUnion fun n ↦
    ((TopologicalSpace.isBasis_countableBasis X).isOpen b.property.1).preimage (T ^ n).continuous

/-- On a second-countable topological module $X$, if $T : X \to_L[\mathbb{K}] X$ is topologically
transitive, then `{x : X | IsHypercyclicVector T x}` is residual in $X$. -/
theorem IsTopologicallyTransitive.residual_hypercyclicVectors [SecondCountableTopology X]
    {T : X →L[𝕜] X} (hT : IsTopologicallyTransitive (⇑T)) :
    {x : X | IsHypercyclicVector T x} ∈ residual X := by
  let B := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  rw [hypercyclicVectors_eq_iInter_countableBasis T]
  refine countable_iInter_mem.mpr fun b ↦ residual_of_dense_open
    (isOpen_iUnion fun n ↦
      ((TopologicalSpace.isBasis_countableBasis X).isOpen b.property.1).preimage (T ^ n).continuous)
    ((TopologicalSpace.isBasis_countableBasis X).dense_iff.mpr fun V hV hVne ↦ ?_)
  obtain ⟨n, _, ⟨y, hyV, rfl⟩, hyU⟩ := (isTopologicallyTransitive_clm_iff T).mp hT V b.val
    ((TopologicalSpace.isBasis_countableBasis X).isOpen hV) hVne
    ((TopologicalSpace.isBasis_countableBasis X).isOpen b.property.1) b.property.2
  exact ⟨y, hyV, Set.mem_iUnion.mpr ⟨n, hyU⟩⟩

/-- On a second-countable Baire topological module $X$, if $T : X \to_L[\mathbb{K}] X$ is
topologically transitive, then the set of hypercyclic vectors of $T$ is dense in $X$. -/
theorem IsTopologicallyTransitive.dense_hypercyclicVectors [SecondCountableTopology X]
    [BaireSpace X] {T : X →L[𝕜] X} (hT : IsTopologicallyTransitive (⇑T)) :
    Dense {x : X | IsHypercyclicVector T x} :=
  dense_of_mem_residual hT.residual_hypercyclicVectors

/-- On a second-countable Baire topological module $X$, every topologically transitive continuous
linear operator $T : X \to_L[\mathbb{K}] X$ is hypercyclic. -/
theorem IsTopologicallyTransitive.isHypercyclic [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X} (hT : IsTopologicallyTransitive (⇑T)) :
    IsHypercyclic T :=
  have : Nonempty X := ⟨0⟩
  let ⟨x, hx⟩ := hT.dense_hypercyclicVectors.nonempty
  isHypercyclic_iff.mpr ⟨x, hx⟩

/-- Birkhoff's transitivity theorem for continuous linear operators on perfect $T_1$
second-countable Baire modules: $T : X \to_L[\mathbb{K}] X$ is hypercyclic if and only if $T$ is
topologically transitive. -/
theorem isHypercyclic_iff_isTopologicallyTransitive_of_perfectSpace [SecondCountableTopology X]
    [BaireSpace X] [T1Space X] [PerfectSpace X] (T : X →L[𝕜] X) :
    IsHypercyclic T ↔ IsTopologicallyTransitive (⇑T) :=
  ⟨IsHypercyclic.isTopologicallyTransitive_of_perfectSpace,
    IsTopologicallyTransitive.isHypercyclic⟩

end BirkhoffTransitivityPerfect

section BirkhoffTransitivityModule
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X] [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]

/-- On any $T_1$ topological vector space $X$ over a nontrivially normed field $\mathbb{K}$, if
$T : X \to_L[\mathbb{K}] X$ admits a hypercyclic vector $x$, then $T$ is topologically
transitive. -/
theorem IsHypercyclicVector.isTopologicallyTransitive {T : X →L[𝕜] X} {x : X}
    (hx : IsHypercyclicVector T x) :
    IsTopologicallyTransitive (⇑T) := by
  by_cases hnt : Nontrivial X
  · have : PerfectSpace X := perfectSpace_of_module 𝕜 X
    exact hx.isTopologicallyTransitive_of_perfectSpace
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    exact isTopologicallyTransitive_iff.mpr fun _ _ _ ⟨u, hu⟩ _ ⟨v, hv⟩ ↦
      ⟨0, u, by simpa using hu, Subsingleton.elim v u ▸ hv⟩

/-- On any $T_1$ topological vector space $X$ over a nontrivially normed field $\mathbb{K}$, every
hypercyclic continuous linear operator $T : X \to_L[\mathbb{K}] X$ is topologically transitive. -/
theorem IsHypercyclic.isTopologicallyTransitive {T : X →L[𝕜] X} (hT : IsHypercyclic T) :
    IsTopologicallyTransitive (⇑T) :=
  let ⟨_, hx⟩ := isHypercyclic_iff.mp hT
  hx.isTopologicallyTransitive

/-- Birkhoff's transitivity theorem for continuous linear operators on a second-countable Baire
$T_1$ topological vector space over a nontrivially normed field $\mathbb{K}$:
$T : X \to_L[\mathbb{K}] X$ is hypercyclic if and only if $T$ is topologically transitive. -/
theorem isHypercyclic_iff_isTopologicallyTransitive [SecondCountableTopology X] [BaireSpace X]
    (T : X →L[𝕜] X) :
    IsHypercyclic T ↔ IsTopologicallyTransitive (⇑T) :=
  ⟨IsHypercyclic.isTopologicallyTransitive, IsTopologicallyTransitive.isHypercyclic⟩

end BirkhoffTransitivityModule

section HypercyclicityAndMixingCriteria
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousAdd X]

private lemma eventually_mem_and_pow_mem_of_dense_tendsto_zero {T : X →L[𝕜] X} {D₁ D₂ : Set X}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) {n : ℕ → ℕ} {S : ℕ → X → X}
    (hT0 : ∀ x ∈ D₁, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds 0))
    (hS0 : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ S k y) Filter.atTop (nhds 0))
    (hTS : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (S k y)) Filter.atTop (nhds y))
    {U V : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ x y : X, ∀ᶠ k : ℕ in Filter.atTop, x + S k y ∈ U ∧ (T ^ (n k)) (x + S k y) ∈ V := by
  obtain ⟨x, hxU, hxD⟩ := hD₁.inter_open_nonempty U hU hUne
  obtain ⟨y, hyV, hyD⟩ := hD₂.inter_open_nonempty V hV hVne
  have hlimU : Filter.Tendsto (fun k : ℕ ↦ x + S k y) Filter.atTop (nhds x) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hS0 y hyD)
  have hlimV : Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (x + S k y)) Filter.atTop (nhds y) := by
    simpa only [zero_add] using ((hT0 x hxD).add (hTS y hyD)).congr
      fun k ↦ (map_add (T ^ (n k)) x (S k y)).symm
  exact ⟨x, y, (hlimU.eventually (hU.mem_nhds hxU)).and (hlimV.eventually (hV.mem_nhds hyV))⟩

/-- Kitai--Gethner--Shapiro topological transitivity criterion for continuous linear operators: if
there exist dense subsets $D_1, D_2 \subseteq X$, exponents $n_k \in \mathbb{N}$, and maps
$S_k : X \to X$ such that $T^{n_k} x \to 0$ for every $x \in D_1$, while $S_k y \to 0$ and
$T^{n_k}(S_k y) \to y$ for every $y \in D_2$, then $T$ is topologically transitive. -/
theorem isTopologicallyTransitive_clm_of_dense_tendsto_zero {T : X →L[𝕜] X} {D₁ D₂ : Set X}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) {n : ℕ → ℕ} {S : ℕ → X → X}
    (hT0 : ∀ x ∈ D₁, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds 0))
    (hS0 : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ S k y) Filter.atTop (nhds 0))
    (hTS : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (S k y)) Filter.atTop (nhds y)) :
    IsTopologicallyTransitive (⇑T) := by
  rw [isTopologicallyTransitive_clm_iff]
  intro U V hU hUne hV hVne
  obtain ⟨x, y, hev⟩ :=
    eventually_mem_and_pow_mem_of_dense_tendsto_zero hD₁ hD₂ hT0 hS0 hTS hU hUne hV hVne
  obtain ⟨k, hkU, hkV⟩ := hev.exists
  exact ⟨n k, (T ^ (n k)) (x + S k y), ⟨x + S k y, hkU, rfl⟩, hkV⟩

/-- Kitai--Gethner--Shapiro hypercyclicity criterion for continuous linear operators on a
second-countable Baire topological module $X$: if $T^{n_k} \to 0$ pointwise on a dense set $D_1$
and $S_k \to 0$ with $T^{n_k} \circ S_k \to \mathrm{id}$ pointwise on a dense set $D_2$, then $T$
is hypercyclic. -/
theorem isHypercyclic_of_dense_tendsto_zero [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X} {D₁ D₂ : Set X} (hD₁ : Dense D₁) (hD₂ : Dense D₂) {n : ℕ → ℕ}
    {S : ℕ → X → X}
    (hT0 : ∀ x ∈ D₁, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) x) Filter.atTop (nhds 0))
    (hS0 : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ S k y) Filter.atTop (nhds 0))
    (hTS : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ (T ^ (n k)) (S k y)) Filter.atTop (nhds y)) :
    IsHypercyclic T :=
  (isTopologicallyTransitive_clm_of_dense_tendsto_zero hD₁ hD₂ hT0 hS0 hTS).isHypercyclic

/-- Topological mixing criterion for continuous linear operators: if along the full sequence of
exponents $k \in \mathbb{N}$ one has $T^k x \to 0$ on a dense set $D_1$, while $S_k y \to 0$ and
$T^k(S_k y) \to y$ on a dense set $D_2$, then $T$ is topologically mixing. -/
theorem isTopologicallyMixing_clm_of_dense_tendsto_zero {T : X →L[𝕜] X} {D₁ D₂ : Set X}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) {S : ℕ → X → X}
    (hT0 : ∀ x ∈ D₁, Filter.Tendsto (fun k : ℕ ↦ (T ^ k) x) Filter.atTop (nhds 0))
    (hS0 : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ S k y) Filter.atTop (nhds 0))
    (hTS : ∀ y ∈ D₂, Filter.Tendsto (fun k : ℕ ↦ (T ^ k) (S k y)) Filter.atTop (nhds y)) :
    IsTopologicallyMixing (⇑T) := by
  rw [isTopologicallyMixing_clm_iff]
  intro U V hU hUne hV hVne
  obtain ⟨x, y, hev⟩ :=
    eventually_mem_and_pow_mem_of_dense_tendsto_zero (n := id) hD₁ hD₂ hT0 hS0 hTS hU hUne hV hVne
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, fun k hk ↦ ⟨(T ^ k) (x + S k y), ⟨x + S k y, (hN k hk).1, rfl⟩, (hN k hk).2⟩⟩

end HypercyclicityAndMixingCriteria

section SequenceSpaceWitnesses

private def seqLeftShift : (ℕ → ℝ) →L[ℝ] (ℕ → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (j + 1)

private lemma seqLeftShift_pow_apply (k : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    (seqLeftShift ^ k) x j = x (j + k) := by
  induction k generalizing x j with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
    simp [seqLeftShift, Nat.add_assoc]

private def seqRightShift (k : ℕ) (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < k then 0 else y (j - k)

private def eventuallyZeroSeqSet : Set (ℕ → ℝ) :=
  {x : ℕ → ℝ | ∃ N : ℕ, ∀ j ≥ N, x j = 0}

private lemma dense_eventuallyZeroSeqSet : Dense eventuallyZeroSeqSet := fun u ↦
  mem_closure_iff.mpr fun U hU hu ↦ by
    obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hU u hu
    let N : ℕ := I.sup id + 1
    let w : ℕ → ℝ := fun j ↦ if j < N then u j else 0
    have hwU : w ∈ U := hsub fun j hj ↦ by
      have hlt : j < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
      simpa [w, hlt] using (hV j hj).2
    exact ⟨w, hwU, N, fun j hj ↦ by simp [w, not_lt.mpr hj]⟩

private lemma seqLeftShift_pow_tendsto_zero :
    ∀ x ∈ eventuallyZeroSeqSet,
      Filter.Tendsto (fun k : ℕ ↦ (seqLeftShift ^ k) x) Filter.atTop (nhds 0) := by
  rintro x ⟨N, hxN⟩
  refine tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  simp only [seqLeftShift_pow_apply, Pi.zero_apply]
  exact (hxN (j + k) (by omega)).symm

private lemma seqRightShift_tendsto_zero :
    ∀ y ∈ eventuallyZeroSeqSet,
      Filter.Tendsto (fun k : ℕ ↦ seqRightShift k y) Filter.atTop (nhds 0) := fun y _ ↦
  tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨j + 1, fun k hk ↦ by
      have hlt : j < k := by omega
      simp [seqRightShift, hlt]⟩)

private lemma seqLeftShift_pow_seqRightShift_tendsto :
    ∀ y ∈ eventuallyZeroSeqSet,
      Filter.Tendsto (fun k : ℕ ↦ (seqLeftShift ^ k) (seqRightShift k y))
        Filter.atTop (nhds y) := fun y _ ↦
  tendsto_const_nhds.congr fun k ↦ by
    ext j
    have hnot : ¬ j + k < k := by omega
    simp [seqLeftShift_pow_apply, seqRightShift, hnot]

private lemma isTopologicallyMixing_seqLeftShift : IsTopologicallyMixing (⇑seqLeftShift) :=
  isTopologicallyMixing_clm_of_dense_tendsto_zero dense_eventuallyZeroSeqSet
    dense_eventuallyZeroSeqSet seqLeftShift_pow_tendsto_zero seqRightShift_tendsto_zero
    seqLeftShift_pow_seqRightShift_tendsto

private lemma isHypercyclic_seqLeftShift : IsHypercyclic seqLeftShift :=
  isHypercyclic_of_dense_tendsto_zero (n := id) dense_eventuallyZeroSeqSet
    dense_eventuallyZeroSeqSet seqLeftShift_pow_tendsto_zero seqRightShift_tendsto_zero
    seqLeftShift_pow_seqRightShift_tendsto

/-- Joint `[Nontrivial]` witness realizing the topological mixing criterion on the
second-countable Baire $T_1$ topological vector space $\mathbb{R}^{\mathbb{N}}$. -/
theorem exists_nontrivial_isTopologicallyMixing_clm :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (_ : T1Space X) (_ : ContinuousAdd X) (_ : ContinuousSMul ℝ X)
      (_ : SecondCountableTopology X) (_ : BaireSpace X) (T : X →L[ℝ] X),
      IsTopologicallyMixing (⇑T) :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, seqLeftShift,
    isTopologicallyMixing_seqLeftShift⟩

/-- Joint `[Nontrivial]` witness realizing the hypercyclicity criterion on the
second-countable Baire $T_1$ topological vector space $\mathbb{R}^{\mathbb{N}}$. -/
theorem exists_nontrivial_isHypercyclic_clm :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (_ : T1Space X) (_ : ContinuousAdd X) (_ : ContinuousSMul ℝ X)
      (_ : SecondCountableTopology X) (_ : BaireSpace X) (T : X →L[ℝ] X),
      IsHypercyclic T :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, seqLeftShift,
    isHypercyclic_seqLeftShift⟩

/-- Joint `[Nontrivial]` witness realizing Birkhoff's transitivity equivalence on the
second-countable Baire $T_1$ topological vector space $\mathbb{R}^{\mathbb{N}}$. -/
theorem exists_nontrivial_isTopologicallyTransitive_clm :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (_ : T1Space X) (_ : ContinuousAdd X) (_ : ContinuousSMul ℝ X)
      (_ : SecondCountableTopology X) (_ : BaireSpace X) (T : X →L[ℝ] X),
      IsTopologicallyTransitive (⇑T) :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, seqLeftShift,
    (isHypercyclic_iff_isTopologicallyTransitive seqLeftShift).mp isHypercyclic_seqLeftShift⟩

end SequenceSpaceWitnesses

end Dynamics
