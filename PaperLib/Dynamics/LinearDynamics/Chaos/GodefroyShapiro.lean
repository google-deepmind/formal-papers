module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Godefroy--Shapiro Criterion and Herzog--Schmoeger Exponential Hypercyclicity

This module develops hypercyclicity obstructions, the Godefroy--Shapiro eigenvector-span criterion
for topological mixing and hypercyclicity, the Herzog--Schmoeger eigenvector density and
exponential hypercyclicity theorem on complex Banach spaces, and concrete realizations on the
complex sequence spaces $\ell^1(\mathbb{N}, \mathbb{C})$ and $\ell^\infty(\mathbb{N}, \mathbb{C})$.

## Main declarations

- `Dynamics.IsHypercyclicVector.separableSpace`, `Dynamics.IsHypercyclic.separableSpace`,
  `Dynamics.not_isHypercyclic_of_not_separableSpace`,
  `Dynamics.not_isHypercyclic_of_tendsto_zero`: separability and zero-orbit obstructions to
  hypercyclicity.
- `Dynamics.isTopologicallyMixing_of_dense_span_eigenspaces`,
  `Dynamics.isHypercyclic_of_dense_span_eigenspaces`,
  `Dynamics.span_iUnion_ker_eq_span_eigenvectors`,
  `Dynamics.isTopologicallyMixing_of_dense_span_ker`,
  `Dynamics.isHypercyclic_of_dense_span_ker`,
  `Dynamics.isTopologicallyMixing_of_dense_span_eigenvectors`,
  `Dynamics.isHypercyclic_of_dense_span_eigenvectors`: the Godefroy--Shapiro eigenvector-span
  and kernel-span criteria for topological mixing and hypercyclicity.
- `Dynamics.dense_span_eigenvectors_of_surjective_dense_iUnion_ker_pow`,
  `Dynamics.exp_smul_apply_of_eigenvec`,
  `Dynamics.isTopologicallyMixing_exp_of_surjective_dense_iUnion_ker_pow`,
  `Dynamics.isHypercyclic_exp_of_surjective_dense_iUnion_ker_pow`: the Herzog--Schmoeger
  eigenvector density theorem and hypercyclicity/mixing of operator exponentials
  $\exp(t A)$ ($t \ne 0$).
- `Dynamics.lpBackwardShift`, `Dynamics.lpBackwardShift_def`, `Dynamics.lpBackwardShift_apply`,
  `Dynamics.lpBackwardShift_pow_apply`, `Dynamics.norm_lpBackwardShift`,
  `Dynamics.lpOneBackwardShift`, `Dynamics.surjective_lpOneBackwardShift`,
  `Dynamics.dense_iUnion_ker_pow_lpOneBackwardShift`, `Dynamics.separableSpace_lpOne`,
  `Dynamics.not_isHypercyclic_lpOneBackwardShift`,
  `Dynamics.isTopologicallyMixing_exp_lpOneBackwardShift`,
  `Dynamics.isHypercyclic_exp_lpOneBackwardShift`, `Dynamics.not_separableSpace_lpTop`,
  `Dynamics.not_isHypercyclic_lpTop`: nontrivial concrete realizations on
  $\ell^p(\mathbb{N}, \mathbb{K})$, $\ell^1(\mathbb{N}, \mathbb{C})$, and
  $\ell^\infty(\mathbb{N}, \mathbb{C})$.

## References

* Joel M. Cohen, Mauro Pagliacci, Massimo A Picardello, *Universal properties of the isotropic
  Laplace operator on homogeneous trees*, arXiv:2202.07772 (2022) (source licensed under CC BY
  4.0).
-/

public section

open scoped NNReal ENNReal

namespace Dynamics

section HypercyclicityObstructions

/-- If a continuous linear operator `T : X →L[𝕜] X` admits a hypercyclic vector, then `X` is
separable. -/
theorem IsHypercyclicVector.separableSpace {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {x : X}
    (hx : IsHypercyclicVector T x) :
    TopologicalSpace.SeparableSpace X :=
  ⟨⟨Set.range (fun n : ℕ ↦ (T ^ n) x), Set.countable_range _, isHypercyclicVector_iff.mp hx⟩⟩

/-- Every hypercyclic continuous linear operator `T : X →L[𝕜] X` acts on a separable space. -/
theorem IsHypercyclic.separableSpace {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} (hT : IsHypercyclic T) :
    TopologicalSpace.SeparableSpace X :=
  let ⟨_, hx⟩ := isHypercyclic_iff.mp hT
  hx.separableSpace

/-- No continuous linear operator on a non-separable topological module is hypercyclic. -/
theorem not_isHypercyclic_of_not_separableSpace {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (hX : ¬ TopologicalSpace.SeparableSpace X)
    (T : X →L[𝕜] X) :
    ¬ IsHypercyclic T :=
  fun hT ↦ hX hT.separableSpace

/-- On a nontrivial Hausdorff topological vector space over a nontrivially normed field
$\mathbb{K}$, if $(T^n x)_{n \in \mathbb{N}}$ converges to $0$ for every $x \in X$, then $T$ is
not hypercyclic. -/
theorem not_isHypercyclic_of_tendsto_zero {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    [Nontrivial X] [T2Space X] {T : X →L[𝕜] X}
    (h0 : ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ (T ^ n) x) Filter.atTop (nhds 0)) :
    ¬ IsHypercyclic T := by
  classical
  intro hT
  obtain ⟨x, hx⟩ := isHypercyclic_iff.mp hT
  obtain ⟨y, hy0⟩ := exists_ne (0 : X)
  obtain ⟨U, V, hU, hV, h0U, hyV, hUV⟩ := t2_separation hy0.symm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((h0 x).eventually (hU.mem_nhds h0U))
  let s : Finset X := (Finset.range N).image fun n : ℕ ↦ (T ^ n) x
  obtain ⟨r, hr0, hr1⟩ := NormedField.exists_norm_lt_one 𝕜
  have hrk : Filter.Tendsto (fun k : ℕ ↦ (1 : 𝕜) + r ^ k) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr1)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ((1 : 𝕜) + r ^ k) • y) Filter.atTop (nhds y) := by
    simpa only [one_smul] using hrk.smul_const y
  have hinj : Function.Injective fun k : ℕ ↦ ((1 : 𝕜) + r ^ k) • y := fun a b hab ↦
    (pow_right_strictAnti₀ hr0 hr1).injective <| by
      simpa only [norm_pow] using congrArg norm (add_left_cancel (smul_left_injective 𝕜 hy0 hab))
  have hne : (V \ (s : Set X)).Nonempty := by
    have hfin := s.finite_toSet.preimage hinj.injOn
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hlim.eventually (hV.mem_nhds hyV))
    have ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, ∀ k ≥ K₂, ((1 : 𝕜) + r ^ k) • y ∉ (s : Set X) :=
      if hne_pre : {k : ℕ | ((1 : 𝕜) + r ^ k) • y ∈ (s : Set X)}.Nonempty then
        let ⟨K, hK⟩ := hfin.bddAbove
        ⟨K + 1, fun k hk hmem ↦ absurd (hK hmem) (by omega)⟩
      else ⟨0, fun k _ hmem ↦ hne_pre ⟨k, hmem⟩⟩
    exact ⟨_, hK₁ (max K₁ K₂) (le_max_left _ _), hK₂ (max K₁ K₂) (le_max_right _ _)⟩
  obtain ⟨_, ⟨hvV, hvs⟩, ⟨n, rfl⟩⟩ := (isHypercyclicVector_iff.mp hx).inter_open_nonempty
    (V \ (s : Set X)) (hV.sdiff s.finite_toSet.isClosed) hne
  by_cases hn : n < N
  · exact hvs (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
  · exact Set.disjoint_left.mp hUV (hN n (Nat.le_of_not_lt hn)) hvV

end HypercyclicityObstructions

section GodefroyShapiroCriterion

private lemma clm_pow_smul_of_eigenvec {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {v : X} {μ : 𝕜}
    (hv : T v = μ • v) (k : ℕ) :
    (T ^ k) v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply', ← clm_pow_apply_eq_iterate, ih,
      map_smul, hv, smul_smul, ← pow_succ]

/-- The span of the union of eigenspaces $\ker(T - \mu I)$ over scalars satisfying a predicate $P$
equals the span of the corresponding eigenvector set. -/
theorem span_iUnion_ker_eq_span_eigenvectors {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) (P : 𝕜 → Prop) :
    Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : P μ),
        (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) =
      Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, P μ ∧ T x = μ • x} := by
  congr 1; ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
    ContinuousLinearMap.coe_coe, LinearMap.smul_apply, LinearMap.id_coe, id_eq, sub_eq_zero,
    Set.mem_ofPred_eq, exists_prop]

/-- **Godefroy--Shapiro Topological Mixing Criterion**: on a topological vector space $X$ over a
normed field $\mathbb{K}$, if both the eigenvectors of $T$ with eigenvalues of norm $< 1$ and the
eigenvectors of $T$ with eigenvalues of norm $> 1$ span dense subspaces of $X$, then $T$ is
topologically mixing. -/
theorem isTopologicallyMixing_of_dense_span_eigenspaces {𝕜 X : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    {T : X →L[𝕜] X}
    (hlt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T x = μ • x} : Set X))
    (hgt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X)) :
    IsTopologicallyMixing (⇑T) := by
  classical
  have hT0 : ∀ x ∈ (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T x = μ • x} : Set X),
      Filter.Tendsto (fun k : ℕ ↦ (T ^ k) x) Filter.atTop (nhds 0) := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨μ, hμ, hTy⟩ := hy
      simpa only [zero_smul] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ).smul
        (tendsto_const_nhds (x := y))).congr fun k ↦ (clm_pow_smul_of_eigenvec hTy k).symm
    | zero => exact tendsto_const_nhds.congr fun k ↦ (map_zero (T ^ k)).symm
    | add y z _ _ hy hz =>
      simpa only [add_zero] using (hy.add hz).congr fun k ↦ (map_add (T ^ k) y z).symm
    | smul c y _ hy =>
      simpa only [smul_zero] using
        ((tendsto_const_nhds (x := c)).smul hy).congr fun k ↦ (map_smul (T ^ k) c y).symm
  have hex : ∀ y ∈ (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X),
      ∃ u : ℕ → X, Filter.Tendsto u Filter.atTop (nhds 0) ∧ ∀ k : ℕ, (T ^ k) (u k) = y :=
    fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨μ, hμ, hTz⟩ := hz
        have hinv : ‖μ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hμ
        exact ⟨fun k ↦ (μ⁻¹) ^ k • z,
          by simpa only [zero_smul] using
            (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hinv).smul (tendsto_const_nhds (x := z)),
          fun k ↦ by rw [map_smul, clm_pow_smul_of_eigenvec hTz, smul_smul, ← mul_pow,
            inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans hμ)), one_pow, one_smul]⟩
      | zero => exact ⟨fun _ ↦ 0, tendsto_const_nhds, fun k ↦ map_zero (T ^ k)⟩
      | add y₁ y₂ _ _ hy₁ hy₂ =>
        obtain ⟨u₁, hu₁0, hu₁T⟩ := hy₁; obtain ⟨u₂, hu₂0, hu₂T⟩ := hy₂
        exact ⟨fun k ↦ u₁ k + u₂ k, by simpa only [add_zero] using hu₁0.add hu₂0,
          fun k ↦ by rw [map_add, hu₁T k, hu₂T k]⟩
      | smul c z _ hz =>
        obtain ⟨u, hu0, huT⟩ := hz
        exact ⟨fun k ↦ c • u k,
          by simpa only [smul_zero] using (tendsto_const_nhds (x := c)).smul hu0,
          fun k ↦ by rw [map_smul, huT k]⟩
  let D₂ : Set X := (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X)
  let S : ℕ → X → X := fun k y ↦ if hy : y ∈ D₂ then Classical.choose (hex y hy) k else 0
  exact isTopologicallyMixing_clm_of_dense_tendsto_zero (S := S) hlt hgt hT0
    (fun y hy ↦ (Classical.choose_spec (hex y hy)).1.congr fun k ↦ by
      dsimp only [S]; rw [dite_eq_left hy])
    (fun y hy ↦ tendsto_const_nhds.congr fun k ↦ by
      dsimp only [S]; rw [dite_eq_left hy, (Classical.choose_spec (hex y hy)).2 k])

/-- **Godefroy--Shapiro Hypercyclicity Criterion**: on a second-countable Baire topological vector
space $X$ over a normed field $\mathbb{K}$, if both the eigenvectors of $T$ with eigenvalues of
norm $< 1$ and the eigenvectors of $T$ with eigenvalues of norm $> 1$ span dense subspaces of $X$,
then $T$ is hypercyclic. -/
theorem isHypercyclic_of_dense_span_eigenspaces {𝕜 X : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X}
    (hlt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T x = μ • x} : Set X))
    (hgt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X)) :
    IsHypercyclic T :=
  (isTopologicallyMixing_of_dense_span_eigenspaces hlt hgt).isTopologicallyTransitive.isHypercyclic

/-- Kernel-form Godefroy--Shapiro Topological Mixing Criterion. -/
theorem isTopologicallyMixing_of_dense_span_ker {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X}
    (hlt : Dense (Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : ‖μ‖ < 1),
      (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) : Set X))
    (hgt : Dense (Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : 1 < ‖μ‖),
      (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) : Set X)) :
    IsTopologicallyMixing (⇑T) := by
  rw [span_iUnion_ker_eq_span_eigenvectors] at hlt hgt
  exact isTopologicallyMixing_of_dense_span_eigenspaces hlt hgt

/-- Kernel-form Godefroy--Shapiro Hypercyclicity Criterion. -/
theorem isHypercyclic_of_dense_span_ker {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X}
    (hlt : Dense (Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : ‖μ‖ < 1),
      (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) : Set X))
    (hgt : Dense (Submodule.span 𝕜 (⋃ (μ : 𝕜) (_ : 1 < ‖μ‖),
      (LinearMap.ker (T.toLinearMap - μ • LinearMap.id) : Set X)) : Set X)) :
    IsHypercyclic T :=
  (isTopologicallyMixing_of_dense_span_ker hlt hgt).isTopologicallyTransitive.isHypercyclic

/-- **Godefroy--Shapiro topological mixing criterion**: if a continuous linear operator
`T : X →L[𝕜] X` on a normed space over a nontrivially normed field $\mathbb{K}$ has dense linear
spans of eigenvectors for eigenvalues of norm $< 1$ and of norm $> 1$, then $T$ is topologically
mixing. -/
theorem isTopologicallyMixing_of_dense_span_eigenvectors {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (h_lt : Dense (Submodule.span 𝕜 {v : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T v = μ • v} : Set X))
    (h_gt : Dense (Submodule.span 𝕜 {v : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T v = μ • v} : Set X)) :
    IsTopologicallyMixing (⇑T) :=
  isTopologicallyMixing_of_dense_span_eigenspaces h_lt h_gt

/-- **Godefroy--Shapiro hypercyclicity criterion**: on a separable Banach space over a nontrivially
normed field $\mathbb{K}$, if both eigenvector spans for eigenvalues of norm $< 1$ and norm $> 1$
are dense, then $T$ is hypercyclic. -/
theorem isHypercyclic_of_dense_span_eigenvectors {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] {T : X →L[𝕜] X}
    (h_lt : Dense (Submodule.span 𝕜 {v : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T v = μ • v} : Set X))
    (h_gt : Dense (Submodule.span 𝕜 {v : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T v = μ • v} : Set X)) :
    IsHypercyclic T :=
  (isTopologicallyMixing_of_dense_span_eigenvectors h_lt
    h_gt).isTopologicallyTransitive.isHypercyclic

end GodefroyShapiroCriterion

section HerzogSchmoeger

private lemma clm_toLinearMap_pow_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : Y →L[ℂ] Y) (n : ℕ) (y : Y) :
    (A ^ n) y = (A.toLinearMap ^ n) y := by
  rw [clm_pow_apply_eq_iterate, pow_apply_eq_iterate]; rfl

private lemma exists_backward_chain_of_surjective {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {A : Y →L[ℂ] Y} {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ z : Y, ∃ w : Y, A w = z ∧ ‖w‖ ≤ C * ‖z‖)
    {m : ℕ} {y : Y} (hy : y ∈ LinearMap.ker (A.toLinearMap ^ (m + 1))) :
    ∃ (x : ℕ → Y) (M : ℝ), 0 ≤ M ∧ x m = y ∧ A (x 0) = 0 ∧
      (∀ k : ℕ, A (x (k + 1)) = x k) ∧ (∀ k : ℕ, ‖x k‖ ≤ M * C ^ k) := by
  classical
  choose g hg using hC
  let tail : ℕ → Y := Nat.rec y (fun _ z ↦ g z)
  have htail_step : ∀ j : ℕ, A (tail (j + 1)) = tail j := fun j ↦ (hg (tail j)).1
  have htail_norm : ∀ j : ℕ, ‖tail j‖ ≤ C ^ j * ‖y‖ := fun j ↦ by
    induction j with
    | zero => simp [tail]
    | succ j ih =>
      calc
        ‖tail (j + 1)‖ ≤ C * ‖tail j‖ := (hg (tail j)).2
        _ ≤ C * (C ^ j * ‖y‖) := mul_le_mul_of_nonneg_left ih hC_pos.le
        _ = C ^ (j + 1) * ‖y‖ := by rw [pow_succ', mul_assoc]
  let x : ℕ → Y := fun k ↦ if hk : k ≤ m then (A ^ (m - k)) y else tail (k - m)
  have hxm : x m = y := by simp [x]
  have hx0 : A (x 0) = 0 := by
    simp only [x, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
    rw [← mul_apply_eq_comp A (A ^ m), ← pow_succ', clm_toLinearMap_pow_apply]
    exact LinearMap.mem_ker.mp hy
  have hx_step : ∀ k : ℕ, A (x (k + 1)) = x k := fun k ↦ by
    by_cases hk : k + 1 ≤ m
    · simp only [x, hk, Nat.le_of_succ_le hk, ↓reduceDIte]
      rw [show m - k = 1 + (m - (k + 1)) by omega, pow_add, pow_one, mul_apply_eq_comp]
    · by_cases hkm : k = m
      · subst hkm
        simp only [x, le_refl, ↓reduceDIte, Nat.sub_self, pow_zero, one_apply_eq_self,
          Nat.add_sub_cancel_left]
        rw [dite_eq_right (by omega)]
        simpa [tail] using htail_step 0
      · simp only [x, hk, show ¬ k ≤ m by omega, ↓reduceDIte, show k + 1 - m = (k - m) + 1 by omega]
        exact htail_step (k - m)
  let M : ℝ := (Finset.range (m + 1)).sup' ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m)⟩
    fun k ↦ ‖x k‖ / C ^ k
  have hM_nonneg : 0 ≤ M := le_trans (div_nonneg (norm_nonneg _) (pow_nonneg hC_pos.le m))
    (Finset.le_sup' (fun k ↦ ‖x k‖ / C ^ k) (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  have hx_bound : ∀ k : ℕ, ‖x k‖ ≤ M * C ^ k := fun k ↦ by
    by_cases hk : k ≤ m
    · exact (div_le_iff₀ (pow_pos hC_pos k)).mp <|
        Finset.le_sup' (fun j ↦ ‖x j‖ / C ^ j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · have hm_le : ‖y‖ / C ^ m ≤ M := by
        simpa [hxm] using
          Finset.le_sup' (fun j ↦ ‖x j‖ / C ^ j) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      calc
        ‖x k‖ = ‖tail (k - m)‖ := by simp [x, hk]
        _ ≤ C ^ (k - m) * ‖y‖ := htail_norm (k - m)
        _ = (‖y‖ / C ^ m) * C ^ k := by
          rw [div_mul_eq_mul_div, eq_div_iff (pow_pos hC_pos m).ne']
          have hpow : C ^ (k - m) * C ^ m = C ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [mul_right_comm, hpow, mul_comm]
        _ ≤ M * C ^ k := mul_le_mul_of_nonneg_right hm_le (pow_nonneg hC_pos.le k)
  exact ⟨x, M, hM_nonneg, hxm, hx0, hx_step, hx_bound⟩

private lemma eigenvec_series_spec {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {A : Y →L[ℂ] Y} {C M : ℝ} (hC_pos : 0 < C)
    {x : ℕ → Y} (hx0 : A (x 0) = 0) (hx_step : ∀ k : ℕ, A (x (k + 1)) = x k)
    (hx_bound : ∀ k : ℕ, ‖x k‖ ≤ M * C ^ k) {μ : ℂ} (hμ : μ ∈ Metric.ball (0 : ℂ) C⁻¹) :
    Summable (fun k : ℕ ↦ μ ^ k • x k) ∧
      A (∑' k : ℕ, μ ^ k • x k) = μ • ∑' k : ℕ, μ ^ k • x k := by
  have hnorm_lt : ‖μ‖ * C < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hμ
    calc
      ‖μ‖ * C < C⁻¹ * C := mul_lt_mul_of_pos_right hμ hC_pos
      _ = 1 := inv_mul_cancel₀ hC_pos.ne'
  have hsum : Summable (fun k : ℕ ↦ μ ^ k • x k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ M * (‖μ‖ * C) ^ k)
      ((summable_geometric_of_lt_one (by positivity) hnorm_lt).mul_left M) fun k ↦ ?_
    calc
      ‖μ ^ k • x k‖ = ‖μ‖ ^ k * ‖x k‖ := by rw [norm_smul, norm_pow]
      _ ≤ ‖μ‖ ^ k * (M * C ^ k) := mul_le_mul_of_nonneg_left (hx_bound k) (by positivity)
      _ = M * (‖μ‖ * C) ^ k := by rw [mul_pow]; ring
  refine ⟨hsum, ?_⟩
  calc
    A (∑' k : ℕ, μ ^ k • x k) = ∑' k : ℕ, A (μ ^ k • x k) := A.map_tsum hsum
    _ = A (μ ^ 0 • x 0) + ∑' k : ℕ, A (μ ^ (k + 1) • x (k + 1)) :=
      (hsum.map A A.continuous).tsum_eq_zero_add
    _ = ∑' k : ℕ, μ ^ (k + 1) • x k := by simp [hx0, map_smul, hx_step]
    _ = ∑' k : ℕ, μ • (μ ^ k • x k) := tsum_congr fun k ↦ by rw [smul_smul, pow_succ']
    _ = μ • ∑' k : ℕ, μ ^ k • x k := hsum.tsum_const_smul μ

private lemma dual_coeff_eq_zero_of_open_vanish {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {C M : ℝ} (hC_pos : 0 < C)
    {x : ℕ → Y} (hx_bound : ∀ k : ℕ, ‖x k‖ ≤ M * C ^ k)
    (φ : StrongDual ℂ Y) {W : Set ℂ} (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hW_sub : W ⊆ Metric.ball (0 : ℂ) C⁻¹)
    (hvanish : ∀ μ ∈ W, (∑' k : ℕ, φ (x k) * μ ^ k) = 0) :
    ∀ k : ℕ, φ (x k) = 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun k ↦ φ (x k)
  let r₀ : ℝ≥0 := ⟨C⁻¹, (inv_pos.mpr hC_pos).le⟩
  have hrad : (r₀ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (‖φ‖ * M) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    calc
      ‖φ (x k)‖ * (r₀ : ℝ) ^ k ≤ (‖φ‖ * ‖x k‖) * (C⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right (φ.le_opNorm (x k)) (pow_nonneg (inv_nonneg.mpr hC_pos.le) k)
      _ ≤ (‖φ‖ * (M * C ^ k)) * (C⁻¹) ^ k := by gcongr; exact hx_bound k
      _ = ‖φ‖ * M * (C * C⁻¹) ^ k := by rw [mul_pow]; ring
      _ = ‖φ‖ * M := by rw [mul_inv_cancel₀ hC_pos.ne', one_pow, mul_one]
  have hr₀_pos : (0 : ℝ≥0∞) < r₀ := ENNReal.coe_pos.mpr (inv_pos.mpr hC_pos)
  have hp_pos : 0 < p.radius := lt_of_lt_of_le hr₀_pos hrad
  have hp_sum_eq : ∀ μ : ℂ, p.sum μ = ∑' k : ℕ, φ (x k) * μ ^ k := fun μ ↦
    tsum_congr fun k ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  obtain ⟨μ₀, hμ₀W⟩ := hW_ne
  have hμ₀_eb : μ₀ ∈ Metric.eball (0 : ℂ) p.radius := by
    have hμ₀ := hW_sub hμ₀W
    rw [Metric.mem_ball, dist_zero_right] at hμ₀
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hμ₀ : (‖μ₀‖₊ : ℝ≥0∞) < r₀) hrad
  have hfreq : ∃ᶠ μ in nhdsWithin μ₀ {μ₀}ᶜ, p.sum μ = 0 :=
    (Filter.Eventually.mono (nhdsWithin_le_nhds (hW_open.mem_nhds hμ₀W))
      fun μ hμ ↦ by rw [hp_sum_eq μ, hvanish μ hμ]).frequently
  have heqOn :=
    (p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_eball (0 : ℂ) p.radius).isPreconnected hμ₀_eb hfreq
  have hp0 : HasFPowerSeriesAt 0 p 0 := ((p.hasFPowerSeriesOnBall hp_pos).hasFPowerSeriesAt).congr
    (Filter.eventually_of_mem (Metric.eball_mem_nhds (0 : ℂ) hp_pos) heqOn)
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp0.eq_zero)

/-- **Herzog--Schmoeger eigenvector density theorem**: if $A : Y \to_L[\mathbb{C}] Y$ is a
surjective continuous linear operator on a complex Banach space whose generalized kernel
$\bigcup_{n \in \mathbb{N}} \ker(A^n)$ is dense in $Y$, then there exists $r > 0$ such that for
every nonempty open set $W \subseteq B(0, r) \subseteq \mathbb{C}$, the linear span of the
eigenvectors of $A$ with eigenvalues in $W$ is dense in $Y$. -/
theorem dense_span_eigenvectors_of_surjective_dense_iUnion_ker_pow {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {A : Y →L[ℂ] Y}
    (hsurj : Function.Surjective A)
    (hdense : Dense (⋃ n : ℕ, (LinearMap.ker (A.toLinearMap ^ n) : Set Y))) :
    ∃ r : ℝ, 0 < r ∧ ∀ W : Set ℂ, IsOpen W → W.Nonempty → W ⊆ Metric.ball (0 : ℂ) r →
      Dense (Submodule.span ℂ {v : Y | ∃ μ ∈ W, A v = μ • v} : Set Y) := by
  obtain ⟨C, hC_pos, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le A hsurj
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun W hW_open hW_ne hW_sub ↦ ?_⟩
  let S : Submodule ℂ Y := Submodule.span ℂ {v : Y | ∃ μ ∈ W, A v = μ • v}
  rw [Dense]
  intro z
  by_contra hz
  let Sc : Submodule ℂ Y := S.topologicalClosure
  have hSc_closed : IsClosed (Sc : Set Y) := S.isClosed_topologicalClosure
  have hmk_ne : Sc.mkQL z ≠ 0 := fun h0 ↦ hz ((Submodule.Quotient.mk_eq_zero Sc).mp h0)
  obtain ⟨ψ, _, hψ_eq⟩ := exists_dual_vector ℂ (Sc.mkQL z) (norm_ne_zero_iff.mpr hmk_ne)
  let φ : StrongDual ℂ Y := ψ.comp Sc.mkQL
  have hφ_z : φ z ≠ 0 := by
    change ψ (Sc.mkQL z) ≠ 0; rw [hψ_eq]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hmk_ne)
  have hφ_S : ∀ w ∈ S, φ w = 0 := fun w hw ↦ by
    simp [φ, (Submodule.Quotient.mk_eq_zero Sc).mpr (S.le_topologicalClosure hw)]
  have hφ_ker : ∀ y ∈ ⋃ n : ℕ, (LinearMap.ker (A.toLinearMap ^ n) : Set Y), φ y = 0 := by
    intro y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    rcases n with _ | m
    · simp [show y = 0 by simpa using LinearMap.mem_ker.mp hn]
    · obtain ⟨x, M, _, hxm, hx0, hx_step, hx_bound⟩ :=
        exists_backward_chain_of_surjective hC_pos hC hn
      have hvanish : ∀ μ ∈ W, (∑' k : ℕ, φ (x k) * μ ^ k) = 0 := fun μ hμW ↦ by
        obtain ⟨hsum, hAeig⟩ := eigenvec_series_spec hC_pos hx0 hx_step hx_bound (hW_sub hμW)
        have hφ_tsum : φ (∑' k : ℕ, μ ^ k • x k) = ∑' k : ℕ, φ (x k) * μ ^ k := by
          rw [φ.map_tsum hsum]
          exact tsum_congr fun k ↦ by rw [map_smul, smul_eq_mul, mul_comm]
        exact hφ_tsum.symm.trans (hφ_S _ (Submodule.subset_span ⟨μ, hμW, hAeig⟩))
      rw [← hxm]
      exact dual_coeff_eq_zero_of_open_vanish hC_pos hx_bound φ hW_open hW_ne hW_sub hvanish m
  have hφ_zero : φ = 0 := by
    ext y
    have hcl := (isClosed_singleton.preimage φ.continuous).closure_subset_iff.mpr hφ_ker
    rw [hdense.closure_eq] at hcl
    exact hcl (Set.mem_univ y)
  exact hφ_z (by simp [hφ_zero])

/-- If $A v = \mu \cdot v$ for $A : Y \to_L[\mathbb{C}] Y$, then
$\exp(t A)(v) = e^{t \mu} \cdot v$ for every $t \in \mathbb{C}$. -/
theorem exp_smul_apply_of_eigenvec {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {A : Y →L[ℂ] Y} {v : Y} {μ : ℂ} (hv : A v = μ • v) (t : ℂ) :
    (NormedSpace.exp (t • A)) v = Complex.exp (t * μ) • v := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • A)).map
    (ContinuousLinearMap.apply ℂ Y v) (ContinuousLinearMap.apply ℂ Y v).continuous
  have hterm : ∀ n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • ((t • A) ^ n) v =
      (((Nat.factorial n : ℂ)⁻¹) * (t * μ) ^ n) • v := fun n ↦ by
    rw [smul_pow, smul_apply, clm_pow_smul_of_eigenvec hv n, smul_smul, smul_smul, mul_pow,
      mul_assoc]
  have hexpC : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • (t * μ) ^ n)
      (Complex.exp (t * μ)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t * μ)
  have h2 : HasSum (fun n : ℕ ↦ (((Nat.factorial n : ℂ)⁻¹) * (t * μ) ^ n) • v)
      (Complex.exp (t * μ) • v) := by
    simpa only [smul_eq_mul] using hexpC.smul_const v
  exact h1.unique (h2.congr_fun hterm)

/-- **Herzog--Schmoeger topological mixing theorem for exponentials**: if
$A : Y \to_L[\mathbb{C}] Y$ is a surjective continuous linear operator on a complex Banach space
with dense generalized kernel $\bigcup_{n \in \mathbb{N}} \ker(A^n)$, then $\exp(t A)$ is
topologically mixing for every $t \in \mathbb{C} \setminus \{0\}$. -/
theorem isTopologicallyMixing_exp_of_surjective_dense_iUnion_ker_pow {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {A : Y →L[ℂ] Y}
    (hsurj : Function.Surjective A)
    (hdense : Dense (⋃ n : ℕ, (LinearMap.ker (A.toLinearMap ^ n) : Set Y)))
    {t : ℂ} (ht : t ≠ 0) :
    IsTopologicallyMixing (⇑(NormedSpace.exp (t • A))) := by
  obtain ⟨r, hr_pos, hr⟩ :=
    dense_span_eigenvectors_of_surjective_dense_iUnion_ker_pow hsurj hdense
  let u : ℂ := t⁻¹ * (‖t‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by simp [u, ht]
  have htu : t * u = (‖t‖ : ℂ) := by simp [u, ← mul_assoc, mul_inv_cancel₀ ht]
  let a : ℝ := r / 2
  have ha_pos : 0 < a := half_pos hr_pos
  have ha_lt : a < r := half_lt_self hr_pos
  let μ₁ : ℂ := (-(a : ℂ)) * u
  let μ₂ : ℂ := (a : ℂ) * u
  have hball : ∀ s : ℝ, |s| < r → (s : ℂ) * u ∈ Metric.ball (0 : ℂ) r := fun s hs ↦ by
    simpa [Metric.mem_ball, dist_zero_right, hu_norm] using hs
  have hnorm_exp : ∀ s : ℝ, ‖Complex.exp (t * ((s : ℂ) * u))‖ = Real.exp (s * ‖t‖) := fun s ↦ by
    rw [show t * ((s : ℂ) * u) = ((s * ‖t‖ : ℝ) : ℂ) by
        calc t * ((s : ℂ) * u) = (s : ℂ) * (t * u) := by ring
          _ = (s : ℂ) * (‖t‖ : ℂ) := by rw [htu]
          _ = ((s * ‖t‖ : ℝ) : ℂ) := by push_cast; ring,
      Complex.norm_exp_ofReal]
  have hnorm₁ : ‖Complex.exp (t * μ₁)‖ < 1 := by
    rw [show t * μ₁ = t * (((-a : ℝ) : ℂ) * u) by simp [μ₁], hnorm_exp (-a),
      Real.exp_lt_one_iff, neg_mul]
    exact neg_lt_zero.mpr (mul_pos ha_pos (norm_pos_iff.mpr ht))
  have hnorm₂ : 1 < ‖Complex.exp (t * μ₂)‖ := by
    rw [show t * μ₂ = t * ((a : ℂ) * u) by rfl, hnorm_exp a, Real.one_lt_exp_iff]
    exact mul_pos ha_pos (norm_pos_iff.mpr ht)
  let W₁ : Set ℂ := Metric.ball (0 : ℂ) r ∩ (fun μ : ℂ ↦ ‖Complex.exp (t * μ)‖) ⁻¹' Set.Iio 1
  let W₂ : Set ℂ := Metric.ball (0 : ℂ) r ∩ (fun μ : ℂ ↦ ‖Complex.exp (t * μ)‖) ⁻¹' Set.Ioi 1
  have hcont : Continuous (fun μ : ℂ ↦ ‖Complex.exp (t * μ)‖) :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).norm
  have hD₁ := hr W₁ (Metric.isOpen_ball.inter (isOpen_Iio.preimage hcont))
    ⟨μ₁, by simpa [μ₁, abs_neg, abs_of_pos ha_pos] using hball (-a) (by simpa [abs_of_pos ha_pos]),
      hnorm₁⟩ Set.inter_subset_left
  have hD₂ := hr W₂ (Metric.isOpen_ball.inter (isOpen_Ioi.preimage hcont))
    ⟨μ₂, hball a (by simpa [abs_of_pos ha_pos] using ha_lt), hnorm₂⟩ Set.inter_subset_left
  refine isTopologicallyMixing_of_dense_span_eigenvectors ?_ ?_
  · refine hD₁.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
    rintro v ⟨μ, ⟨_, hμ_lt⟩, hv⟩
    exact ⟨Complex.exp (t * μ), hμ_lt, exp_smul_apply_of_eigenvec hv t⟩
  · refine hD₂.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
    rintro v ⟨μ, ⟨_, hμ_gt⟩, hv⟩
    exact ⟨Complex.exp (t * μ), hμ_gt, exp_smul_apply_of_eigenvec hv t⟩

/-- **Herzog--Schmoeger hypercyclicity theorem for exponentials**: if $A : Y \to_L[\mathbb{C}] Y$
is a surjective continuous linear operator on a separable complex Banach space with dense
generalized kernel $\bigcup_{n \in \mathbb{N}} \ker(A^n)$, then $\exp(t A)$ is hypercyclic for
every $t \in \mathbb{C} \setminus \{0\}$. -/
theorem isHypercyclic_exp_of_surjective_dense_iUnion_ker_pow {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] {A : Y →L[ℂ] Y}
    (hsurj : Function.Surjective A)
    (hdense : Dense (⋃ n : ℕ, (LinearMap.ker (A.toLinearMap ^ n) : Set Y)))
    {t : ℂ} (ht : t ≠ 0) :
    IsHypercyclic (NormedSpace.exp (t • A)) :=
  (isTopologicallyMixing_exp_of_surjective_dense_iUnion_ker_pow hsurj hdense
    ht).isTopologicallyTransitive.isHypercyclic

end HerzogSchmoeger

section SequenceSpaceWitnesses

private noncomputable abbrev lp1Single (i : ℕ) (c : ℂ) : lp (fun _ : ℕ ↦ ℂ) 1 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 1 i c

/-- The unweighted backward shift $B((x_n)_{n \in \mathbb{N}}) = (x_{n+1})_{n \in \mathbb{N}}$ on
$\ell^p(\mathbb{N}, \mathbb{K})$ for $1 \le p \le \infty$. -/
@[expose] noncomputable def lpBackwardShift (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), by
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
        rcases eq_or_ne p ⊤ with rfl | hp_top
        · exact memℓp_infty ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact lp.norm_apply_le_norm hp0 x (n + 1)⟩
        · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
          refine memℓp_gen' (C := ‖x‖ ^ p.toReal) fun s ↦ ?_
          let emb : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
          simpa [Finset.sum_map, emb] using lp.sum_rpow_le_norm_rpow hpr x (s.map emb)⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 (fun x ↦ by
      rw [one_mul]
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      rcases eq_or_ne p ⊤ with rfl | hp_top
      · exact lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦ lp.norm_apply_le_norm hp0 x (n + 1)
      · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        refine lp.norm_le_of_forall_sum_le hpr (norm_nonneg x) fun s ↦ ?_
        let emb : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
        simpa [Finset.sum_map, emb] using lp.sum_rpow_le_norm_rpow hpr x (s.map emb))

/-- Definitional equality for `Dynamics.lpBackwardShift`. -/
lemma lpBackwardShift_def (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : lp (fun _ : ℕ ↦ 𝕜) p) : ⇑(lpBackwardShift 𝕜 p x) = fun n ↦ x (n + 1) := rfl

/-- Coordinatewise evaluation of `Dynamics.lpBackwardShift`. -/
@[simp, grind =]
lemma lpBackwardShift_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) : lpBackwardShift 𝕜 p x n = x (n + 1) := rfl

/-- Coordinate evaluation of iterates of `Dynamics.lpBackwardShift`. -/
lemma lpBackwardShift_pow_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    ((lpBackwardShift 𝕜 p ^ k) x) n = x (n + k) := by
  induction k generalizing x n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lpBackwardShift_apply, ih, Nat.add_right_comm, Nat.add_assoc]

/-- The unweighted backward shift on $\ell^p(\mathbb{N}, \mathbb{K})$ has operator norm $1$. -/
@[simp]
theorem norm_lpBackwardShift (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖lpBackwardShift 𝕜 p‖ = 1 := by
  have hpp : 0 < p := zero_lt_one.trans_le Fact.out
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let v : lp (fun _ : ℕ ↦ 𝕜) p := lp.single p 1 (1 : 𝕜)
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [lp.norm_single (E := fun _ : ℕ ↦ 𝕜) hpp 1 (1 : 𝕜), norm_one]
  have hBv : lpBackwardShift 𝕜 p v = lp.single p 0 (1 : 𝕜) := by
    ext n; rw [lpBackwardShift_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [v]
    · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) p 0 (1 : 𝕜) hn]
      exact lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) p 1 (1 : 𝕜) (by omega)
  have hBv_norm : ‖lpBackwardShift 𝕜 p v‖ = 1 := by
    rw [hBv, lp.norm_single (E := fun _ : ℕ ↦ 𝕜) hpp 0 (1 : 𝕜), norm_one]
  calc (1 : ℝ) = ‖lpBackwardShift 𝕜 p v‖ := hBv_norm.symm
    _ ≤ ‖lpBackwardShift 𝕜 p‖ * ‖v‖ := (lpBackwardShift 𝕜 p).le_opNorm v
    _ = ‖lpBackwardShift 𝕜 p‖ := by rw [hv_norm, mul_one]

/-- The continuous $\mathbb{C}$-linear unweighted backward shift on $\ell^1(\mathbb{N}, \mathbb{C})$
sending $(x_n)_{n \in \mathbb{N}}$ to $(x_{n+1})_{n \in \mathbb{N}}$. -/
@[expose] noncomputable def lpOneBackwardShift :
    lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
  lpBackwardShift ℂ 1

/-- Definitional equality for `Dynamics.lpOneBackwardShift`. -/
lemma lpOneBackwardShift_def (x : lp (fun _ : ℕ ↦ ℂ) 1) :
    ⇑(lpOneBackwardShift x) = fun n : ℕ ↦ x (n + 1) := rfl

/-- Coordinatewise evaluation of `Dynamics.lpOneBackwardShift`. -/
@[simp, grind =]
lemma lpOneBackwardShift_apply (x : lp (fun _ : ℕ ↦ ℂ) 1) (n : ℕ) :
    lpOneBackwardShift x n = x (n + 1) := rfl

/-- `Dynamics.lpOneBackwardShift` is surjective on $\ell^1(\mathbb{N}, \mathbb{C})$. -/
theorem surjective_lpOneBackwardShift : Function.Surjective lpOneBackwardShift := fun y ↦ by
  have hy : Summable fun n : ℕ ↦ ‖y n‖ := by
    simpa using (memℓp_gen_iff (by norm_num)).mp y.memℓp
  have hmem : Memℓp (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else y (n - 1)) 1 := by
    rw [memℓp_gen_iff (by norm_num), ← summable_nat_add_iff 1]; simpa using hy
  exact ⟨⟨fun n : ℕ ↦ if n = 0 then 0 else y (n - 1), hmem⟩, by ext n; simp⟩

/-- The generalized kernel $\bigcup_{n \in \mathbb{N}} \ker(\mathrm{lpOneBackwardShift}^n)$ is
dense in $\ell^1(\mathbb{N}, \mathbb{C})$. -/
theorem dense_iUnion_ker_pow_lpOneBackwardShift :
    Dense (⋃ n : ℕ, (LinearMap.ker (lpOneBackwardShift.toLinearMap ^ n) :
      Set (lp (fun _ : ℕ ↦ ℂ) 1))) := by
  intro x
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun N : ℕ ↦ ∑ i ∈ Finset.range N, lp1Single i (x i), fun N ↦ ?_,
    (lp.hasSum_single ENNReal.one_ne_top x).tendsto_sum_nat⟩
  refine Set.mem_iUnion.mpr ⟨N, LinearMap.mem_ker.mpr ?_⟩
  have hpow : (lpOneBackwardShift ^ N) (∑ i ∈ Finset.range N, lp1Single i (x i)) = 0 := by
    ext j
    change ((lpBackwardShift ℂ 1 ^ N) (∑ i ∈ Finset.range N, lp1Single i (x i))) j = _
    rw [lpBackwardShift_pow_apply, FunLike.coe_zero, Pi.zero_apply, FunLike.coe_sum,
      Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 i (x i)
      (by have := Finset.mem_range.mp hi; omega)
  simpa [clm_toLinearMap_pow_apply] using hpow

/-- The sequence space $\ell^1(\mathbb{N}, \mathbb{C})$ is separable. -/
theorem separableSpace_lpOne :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 1) :=
  lp.separableSpace ENNReal.one_ne_top

/-- `Dynamics.lpOneBackwardShift` is not hypercyclic on $\ell^1(\mathbb{N}, \mathbb{C})$ because
every orbit converges to $0$ in norm. -/
theorem not_isHypercyclic_lpOneBackwardShift :
    ¬ IsHypercyclic lpOneBackwardShift := by
  refine not_isHypercyclic_of_tendsto_zero (𝕜 := ℂ) fun x ↦ ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hx : Summable fun j : ℕ ↦ ‖x j‖ := by
    simpa using (memℓp_gen_iff (by norm_num)).mp x.memℓp
  have hnorm : ∀ n : ℕ,
      ‖(lpOneBackwardShift ^ n) x‖ = (∑' j : ℕ, ‖x j‖) - ∑ j ∈ Finset.range n, ‖x j‖ :=
    fun n ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      change (∑' j : ℕ, ‖((lpBackwardShift ℂ 1 ^ n) x) j‖) = _
      rw [tsum_congr fun j ↦ by rw [lpBackwardShift_pow_apply]]
      exact eq_sub_of_add_eq' (hx.sum_add_tsum_nat_add n)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (∑' j : ℕ, ‖x j‖) - ∑ j ∈ Finset.range n, ‖x j‖)
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' j : ℕ, ‖x j‖)).sub hx.hasSum.tendsto_sum_nat
  exact hlim.congr fun n ↦ (hnorm n).symm

/-- For every $t \in \mathbb{C} \setminus \{0\}$, the operator exponential
$\exp(t \cdot \mathrm{lpOneBackwardShift})$ is topologically mixing on
$\ell^1(\mathbb{N}, \mathbb{C})$. -/
theorem isTopologicallyMixing_exp_lpOneBackwardShift {t : ℂ} (ht : t ≠ 0) :
    IsTopologicallyMixing (⇑(NormedSpace.exp (t • lpOneBackwardShift))) :=
  isTopologicallyMixing_exp_of_surjective_dense_iUnion_ker_pow
    surjective_lpOneBackwardShift dense_iUnion_ker_pow_lpOneBackwardShift ht

/-- For every $t \in \mathbb{C} \setminus \{0\}$, the operator exponential
$\exp(t \cdot \mathrm{lpOneBackwardShift})$ is hypercyclic on
$\ell^1(\mathbb{N}, \mathbb{C})$. -/
theorem isHypercyclic_exp_lpOneBackwardShift {t : ℂ} (ht : t ≠ 0) :
    IsHypercyclic (NormedSpace.exp (t • lpOneBackwardShift)) :=
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 1) :=
    lp.separableSpace ENNReal.one_ne_top
  isHypercyclic_exp_of_surjective_dense_iUnion_ker_pow
    surjective_lpOneBackwardShift dense_iUnion_ker_pow_lpOneBackwardShift ht

/-- The Banach space $\ell^\infty(\mathbb{N}, \mathbb{C})$ is not separable. -/
theorem not_separableSpace_lpTop :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) ⊤) := by
  classical
  intro hsep
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (lp (fun _ : ℕ ↦ ℂ) ⊤)
  let e : Set ℕ → lp (fun _ : ℕ ↦ ℂ) ⊤ := fun S ↦
    ⟨fun n : ℕ ↦ if n ∈ S then 1 else 0, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩; dsimp only; split_ifs <;> norm_num⟩⟩
  have he_dist : ∀ {S T : Set ℕ}, S ≠ T → 1 ≤ dist (e S) (e T) := fun {S T} hST ↦ by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n ∈ S) ≠ (n ∈ T) := by
      by_contra! h; exact hST (Set.ext fun n ↦ eq_iff_iff.mp (h n))
    calc
      (1 : ℝ) = ‖(e S - e T) n‖ := by
        rw [FunLike.coe_sub, Pi.sub_apply]
        dsimp only [e]; rw [lp.coe_mk, lp.coe_mk]; split_ifs <;> simp_all
      _ ≤ ‖e S - e T‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (e S - e T) n
      _ = dist (e S) (e T) := (dist_eq_norm (e S) (e T)).symm
  have hpick : ∀ S : Set ℕ, ∃ d : D, dist (d : lp (fun _ : ℕ ↦ ℂ) ⊤) (e S) < 1 / 2 := fun S ↦ by
    obtain ⟨d, hd_ball, hdD⟩ := hDd.inter_open_nonempty (Metric.ball (e S) (1 / 2))
      Metric.isOpen_ball ⟨e S, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨d, hdD⟩, hd_ball⟩
  choose f hf using hpick
  have hf_inj : Function.Injective f := fun S T hST ↦ by
    by_contra hne
    have h1 := he_dist hne
    have h2 : dist (e S) (e T) ≤
        dist (e S) (f S : lp (fun _ : ℕ ↦ ℂ) ⊤) + dist (f T : lp (fun _ : ℕ ↦ ℂ) ⊤) (e T) := by
      simpa [hST] using dist_triangle (e S) (f S : lp (fun _ : ℕ ↦ ℂ) ⊤) (e T)
    have h3 : dist (e S) (f S : lp (fun _ : ℕ ↦ ℂ) ⊤) < 1 / 2 := by rw [dist_comm]; exact hf S
    linarith [hf T]
  have : Countable D := hDc.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat D
  exact Function.cantor_injective (g ∘ f) (hg.comp hf_inj)

/-- No continuous $\mathbb{C}$-linear operator on $\ell^\infty(\mathbb{N}, \mathbb{C})$ is
hypercyclic. -/
theorem not_isHypercyclic_lpTop
    (T : lp (fun _ : ℕ ↦ ℂ) ⊤ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ⊤) :
    ¬ IsHypercyclic T :=
  not_isHypercyclic_of_not_separableSpace not_separableSpace_lpTop T

/-- Joint `[Nontrivial]` witness realizing a surjective operator $A$ on a separable complex Banach
space that is not hypercyclic itself, yet $\exp(t A)$ is hypercyclic and topologically mixing for
every nonzero $t \in \mathbb{C}$. -/
theorem exists_nontrivial_not_isHypercyclic_exp_isHypercyclic :
    ∃ (Y : Type) (_ : Nontrivial Y) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
      (_ : CompleteSpace Y) (_ : TopologicalSpace.SeparableSpace Y) (A : Y →L[ℂ] Y),
      Function.Surjective A ∧ ¬ IsHypercyclic A ∧
        ∀ t : ℂ, t ≠ 0 →
          IsHypercyclic (NormedSpace.exp (t • A)) ∧
            IsTopologicallyMixing (⇑(NormedSpace.exp (t • A))) :=
  ⟨lp (fun _ : ℕ ↦ ℂ) 1, inferInstance,
    inferInstance, inferInstance, inferInstance, lp.separableSpace ENNReal.one_ne_top,
    lpOneBackwardShift, surjective_lpOneBackwardShift, not_isHypercyclic_lpOneBackwardShift,
    fun _ ht ↦ ⟨isHypercyclic_exp_lpOneBackwardShift ht,
      isTopologicallyMixing_exp_lpOneBackwardShift ht⟩⟩

/-- Joint `[Nontrivial]` witness realizing a non-separable complex Banach space on which no
continuous $\mathbb{C}$-linear operator is hypercyclic. -/
theorem exists_nontrivial_not_separableSpace_not_isHypercyclic :
    ∃ (Y : Type) (_ : Nontrivial Y) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
      (_ : CompleteSpace Y),
      ¬ TopologicalSpace.SeparableSpace Y ∧ ∀ T : Y →L[ℂ] Y, ¬ IsHypercyclic T :=
  ⟨lp (fun _ : ℕ ↦ ℂ) ⊤, inferInstance,
    inferInstance, inferInstance, inferInstance, not_separableSpace_lpTop, not_isHypercyclic_lpTop⟩

end SequenceSpaceWitnesses

end Dynamics
