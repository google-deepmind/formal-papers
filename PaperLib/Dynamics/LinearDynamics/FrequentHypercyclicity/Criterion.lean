module

public import PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity.Basic
public import PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity.Unconditional
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Bonilla--Grosse-Erdmann Frequent Hypercyclicity Criterion

This module defines the Frequent Hypercyclicity Criterion
(`Dynamics.SatisfiesFrequentHypercyclicityCriterion`) for continuous linear operators on topological
modules, establishes its ambient-map, permutation-convergence, and topological linear conjugacy
equivalences, and proves its core dynamical consequences: topological mixing, topological
transitivity, dense periodic points (Grosse-Erdmann--Peris), Devaney chaos, frequent
hypercyclicity, and hypercyclicity on separable Banach spaces.

## Main declarations

- `Dynamics.SatisfiesFrequentHypercyclicityCriterion`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_def`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_iff`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_iff_mapsTo`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_of_mapsTo`,
  `Dynamics.satisfiesFrequentHypercyclicityCriterion_iff_perm`.
- `Dynamics.satisfiesFrequentHypercyclicityCriterion_iff_of_conjugate`,
  `ContinuousLinearEquiv.satisfiesFrequentHypercyclicityCriterion_conj_iff`,
  `ContinuousLinearEquiv.satisfiesFrequentHypercyclicityCriterion_arrowCongr_iff`.
- `Dynamics.exists_pairwise_disjoint_lowerNaturalDensity_pos_sep`.
- `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isTopologicallyMixing`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isTopologicallyTransitive`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.dense_periodicPts`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isDevaneyChaotic`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isFrequentlyHypercyclic`,
  `Dynamics.SatisfiesFrequentHypercyclicityCriterion.isHypercyclic`.

## References

* Antoni López-Martínez, *Frequently hypercyclic composition operators on the little Lipschitz
  space of a rooted tree*, arXiv:2505.02397 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

section CriterionDefinition

/-- A continuous $\mathbb{K}$-linear operator $T : X \to_L[\mathbb{K}] X$ satisfies the
**Frequent Hypercyclicity Criterion** if there exist a dense subset $X_0 \subseteq X$ and a
right-inverse map $B : X_0 \to X_0$ such that $\sum_{n=0}^\infty T^n x$ and
$\sum_{n=0}^\infty B^{\circ n}(x)$ are unconditionally summable in $X$ and $T(B(x)) = x$ for
every $x \in X_0$. -/
def SatisfiesFrequentHypercyclicityCriterion {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) : Prop :=
  ∃ (X₀ : Set X) (B : X₀ → X₀),
    Dense X₀ ∧
    (∀ x : X₀, Summable fun n : ℕ ↦ (T ^ n) x.val) ∧
    (∀ x : X₀, Summable fun n : ℕ ↦ (B^[n] x).val) ∧
    (∀ x : X₀, T (B x).val = x.val)

/-- Logical characterization of `Dynamics.SatisfiesFrequentHypercyclicityCriterion`. -/
@[simp, grind =]
lemma satisfiesFrequentHypercyclicityCriterion_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) :
    SatisfiesFrequentHypercyclicityCriterion T ↔
      ∃ (X₀ : Set X) (B : X₀ → X₀),
        Dense X₀ ∧
        (∀ x : X₀, Summable fun n : ℕ ↦ (T ^ n) x.val) ∧
        (∀ x : X₀, Summable fun n : ℕ ↦ (B^[n] x).val) ∧
        (∀ x : X₀, T (B x).val = x.val) :=
  Iff.rfl

/-- Definitional unfolding of `Dynamics.SatisfiesFrequentHypercyclicityCriterion`. -/
lemma satisfiesFrequentHypercyclicityCriterion_def {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) :
    SatisfiesFrequentHypercyclicityCriterion T =
      ∃ (X₀ : Set X) (B : X₀ → X₀),
        Dense X₀ ∧
        (∀ x : X₀, Summable fun n : ℕ ↦ (T ^ n) x.val) ∧
        (∀ x : X₀, Summable fun n : ℕ ↦ (B^[n] x).val) ∧
        (∀ x : X₀, T (B x).val = x.val) :=
  propext (satisfiesFrequentHypercyclicityCriterion_iff T)

/-- Ambient-map formulation of `Dynamics.SatisfiesFrequentHypercyclicityCriterion` via a dense
subset $X_0 \subseteq X$ and a map $B : X \to X$ satisfying `Set.MapsTo B X₀ X₀`. -/
theorem satisfiesFrequentHypercyclicityCriterion_iff_mapsTo {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] (T : X →L[𝕜] X) :
    SatisfiesFrequentHypercyclicityCriterion T ↔
      ∃ (X₀ : Set X) (B : X → X),
        Set.MapsTo B X₀ X₀ ∧
        Dense X₀ ∧
        (∀ x ∈ X₀, Summable fun n : ℕ ↦ (T ^ n) x) ∧
        (∀ x ∈ X₀, Summable fun n : ℕ ↦ B^[n] x) ∧
        (∀ x ∈ X₀, T (B x) = x) := by
  classical
  constructor
  · rintro ⟨X₀, B₀, hD, hT_sum, hB_sum, hTB⟩
    let B : X → X := fun x ↦ if hx : x ∈ X₀ then (B₀ ⟨x, hx⟩).val else x
    have hmaps : Set.MapsTo B X₀ X₀ := fun x hx ↦ by simp [B, hx]
    have hiter : ∀ (n : ℕ) (x : X₀), B^[n] x.val = (B₀^[n] x).val := fun n ↦ by
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x]
        simp [B, (B₀^[n] x).property]
    refine ⟨X₀, B, hmaps, hD, fun x hx ↦ hT_sum ⟨x, hx⟩, ?_,
      fun x hx ↦ by simpa [B, hx] using hTB ⟨x, hx⟩⟩
    intro x hx
    exact (hB_sum ⟨x, hx⟩).congr fun n ↦ (hiter n ⟨x, hx⟩).symm
  · rintro ⟨X₀, B, hmaps, hD, hT_sum, hB_sum, hTB⟩
    let B₀ : X₀ → X₀ := hmaps.restrict B X₀ X₀
    have hiter : ∀ (n : ℕ) (x : X₀), (B₀^[n] x).val = B^[n] x.val := fun n ↦ by
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg B (ih x)
    refine ⟨X₀, B₀, hD, fun x ↦ hT_sum x.val x.property, ?_, fun x ↦ hTB x.val x.property⟩
    intro x
    exact (hB_sum x.val x.property).congr fun n ↦ (hiter n x).symm

/-- Ergonomic constructor for `Dynamics.SatisfiesFrequentHypercyclicityCriterion` from an ambient
map $B : X \to X$ preserving a dense subset $X_0 \subseteq X$. -/
theorem satisfiesFrequentHypercyclicityCriterion_of_mapsTo {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X}
    {X₀ : Set X} {B : X → X} (hmaps : Set.MapsTo B X₀ X₀) (hD : Dense X₀)
    (hT_sum : ∀ x ∈ X₀, Summable fun n : ℕ ↦ (T ^ n) x)
    (hB_sum : ∀ x ∈ X₀, Summable fun n : ℕ ↦ B^[n] x)
    (hTB : ∀ x ∈ X₀, T (B x) = x) :
    SatisfiesFrequentHypercyclicityCriterion T :=
  (satisfiesFrequentHypercyclicityCriterion_iff_mapsTo T).mpr
    ⟨X₀, B, hmaps, hD, hT_sum, hB_sum, hTB⟩

/-- Permutation-convergence characterization of
`Dynamics.SatisfiesFrequentHypercyclicityCriterion` on a complete seminormed module. -/
theorem satisfiesFrequentHypercyclicityCriterion_iff_perm {𝕜 X : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] (T : X →L[𝕜] X) :
    SatisfiesFrequentHypercyclicityCriterion T ↔
      ∃ (X₀ : Set X) (B : X₀ → X₀),
        Dense X₀ ∧
        (∀ (x : X₀) (σ : Equiv.Perm ℕ), ∃ s : X,
          Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (T ^ (σ k)) x.val) Filter.atTop
            (nhds s)) ∧
        (∀ (x : X₀) (σ : Equiv.Perm ℕ), ∃ s : X,
          Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (B^[σ k] x).val) Filter.atTop
            (nhds s)) ∧
        (∀ x : X₀, T (B x).val = x.val) := by
  simp_rw [satisfiesFrequentHypercyclicityCriterion_iff, summable_iff_forall_perm_tendsto_sum_nat]

private lemma pow_apply_iterate_eq_of_le {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {X₀ : Set X} {B : X₀ → X₀}
    (hTB : ∀ x : X₀, T (B x).val = x.val) {n m : ℕ} (hnm : n ≤ m) (x : X₀) :
    (T ^ n) (B^[m] x).val = (B^[m - n] x).val := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hm1 : 1 ≤ m := by omega
    have hstep : (B^[m] x).val = (B (B^[m - 1] x)).val := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, Function.iterate_succ_apply']
    rw [pow_succ, mul_apply_eq_comp, hstep, hTB (B^[m - 1] x), ih (by omega),
      Nat.sub_sub, Nat.add_comm 1 n]

private lemma pow_apply_iterate_eq_self {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {X₀ : Set X} {B : X₀ → X₀}
    (hTB : ∀ x : X₀, T (B x).val = x.val) (n : ℕ) (x : X₀) :
    (T ^ n) (B^[n] x).val = x.val := by
  simpa using pow_apply_iterate_eq_of_le hTB le_rfl x

private lemma pow_apply_iterate_eq_of_ge {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {X₀ : Set X} {B : X₀ → X₀}
    (hTB : ∀ x : X₀, T (B x).val = x.val) {n m : ℕ} (hmn : m ≤ n) (x : X₀) :
    (T ^ n) (B^[m] x).val = (T ^ (n - m)) x.val := by
  conv_lhs => rw [← Nat.sub_add_cancel hmn, pow_add, mul_apply_eq_comp,
    pow_apply_iterate_eq_self hTB m x]

end CriterionDefinition

section ConjugacyAndConsequences

private lemma summable_map_cle {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommMonoid X] [AddCommMonoid Y]
    [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃L[𝕜] Y)
    {u : ℕ → X} (hu : Summable u) :
    Summable fun n : ℕ ↦ e (u n) := by
  obtain ⟨s, hs⟩ := hu
  refine ⟨e s, ?_⟩
  exact (e.continuous.tendsto s |>.comp hs).congr fun F ↦ map_sum e.toAddMonoidHom u F

private lemma SatisfiesFrequentHypercyclicityCriterion.of_conjugate {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [AddCommMonoid Y] [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X]
    [TopologicalSpace Y] {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} {e : X ≃L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x))
    (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    SatisfiesFrequentHypercyclicityCriterion S := by
  obtain ⟨X₀, B, hD, hT_sum, hB_sum, hTB⟩ := hT
  let Y₀ : Set Y := e '' X₀
  have hDY : Dense Y₀ := e.surjective.denseRange.dense_image e.continuous hD
  have hy_symm : ∀ y : Y₀, e.symm y.val ∈ X₀ := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := y.property
    rwa [← hxy, e.symm_apply_apply]
  let B' : Y₀ → Y₀ := fun y ↦ ⟨e (B ⟨e.symm y.val, hy_symm y⟩).val, ⟨_, (B _).property, rfl⟩⟩
  have hpow : ∀ (n : ℕ) (x : X), e ((T ^ n) x) = (S ^ n) (e x) := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hconj, ih]
  have hB_iter : ∀ (n : ℕ) (y : Y₀),
      (B'^[n] y).val = e (B^[n] ⟨e.symm y.val, hy_symm y⟩).val :=
    fun n ↦ by
      induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        have hz : (⟨e.symm (B'^[n] y).val, hy_symm (B'^[n] y)⟩ : X₀) =
            B^[n] ⟨e.symm y.val, hy_symm y⟩ := by
          apply Subtype.ext
          dsimp only
          rw [ih y, e.symm_apply_apply]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change e (B ⟨e.symm (B'^[n] y).val, hy_symm (B'^[n] y)⟩).val = _
        rw [hz]
  refine ⟨Y₀, B', hDY, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx, hxy⟩ := y.property
    refine (summable_map_cle e (hT_sum ⟨x, hx⟩)).congr fun n ↦ ?_
    dsimp only
    rw [hpow n x, hxy]
  · intro y
    exact (summable_map_cle e (hB_sum ⟨e.symm y.val, hy_symm y⟩)).congr fun n ↦ (hB_iter n y).symm
  · intro y
    dsimp only [B']
    rw [← hconj, hTB]
    exact e.apply_symm_apply y.val

/-- Invariance of `Dynamics.SatisfiesFrequentHypercyclicityCriterion` under topological linear
conjugacy $\psi \circ T = S \circ \psi$. -/
theorem satisfiesFrequentHypercyclicityCriterion_iff_of_conjugate {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [AddCommMonoid Y] [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X]
    [TopologicalSpace Y] {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} {e : X ≃L[𝕜] Y}
    (hconj : ∀ x : X, e (T x) = S (e x)) :
    SatisfiesFrequentHypercyclicityCriterion T ↔ SatisfiesFrequentHypercyclicityCriterion S :=
  ⟨fun hT ↦ hT.of_conjugate hconj,
    fun hS ↦ hS.of_conjugate (e := e.symm) fun y ↦
      e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])⟩

/-- Every continuous linear operator satisfying the Frequent Hypercyclicity Criterion on a
topological additive group is topologically mixing. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isTopologicallyMixing {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {T : X →L[𝕜] X} (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsTopologicallyMixing (⇑T) := by
  classical
  obtain ⟨X₀, B, hD, hT_sum, hB_sum, hTB⟩ := hT
  let S : ℕ → X → X := fun k y ↦ if hy : y ∈ X₀ then (B^[k] ⟨y, hy⟩).val else 0
  refine isTopologicallyMixing_clm_of_dense_tendsto_zero hD hD (S := S)
    (fun x hx ↦ (hT_sum ⟨x, hx⟩).tendsto_atTop_zero)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · exact (hB_sum ⟨y, hy⟩).tendsto_atTop_zero.congr fun k ↦ by simp [S, hy]
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    simp only [S, hy, ↓reduceDIte]
    exact (pow_apply_iterate_eq_self hTB k ⟨y, hy⟩).symm

/-- Every continuous linear operator satisfying the Frequent Hypercyclicity Criterion on a
topological additive group is topologically transitive. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isTopologicallyTransitive {𝕜 X : Type*}
    [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {T : X →L[𝕜] X} (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsTopologicallyTransitive (⇑T) :=
  hT.isTopologicallyMixing.isTopologicallyTransitive

private lemma summable_and_norm_tsum_le_of_step {X : Type*} [SeminormedAddCommGroup X]
    [CompleteSpace X] {u : ℕ → X} (hu : Summable u) {F₀ : Finset ℕ} {c : ℝ}
    (hF₀ : ∀ F : Finset ℕ, Disjoint F F₀ → ‖∑ n ∈ F, u n‖ < c) {p : ℕ} (hp_pos : 0 < p)
    (hp_gt : ∀ n ∈ F₀, n < p) :
    Summable (fun k : ℕ ↦ u ((k + 1) * p)) ∧ ‖∑' k : ℕ, u ((k + 1) * p)‖ ≤ c := by
  let φ : ℕ → ℕ := fun k ↦ (k + 1) * p
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have := Nat.eq_of_mul_eq_mul_right hp_pos hab
    omega
  have hsum : Summable (u ∘ φ) := hu.comp_injective hφ_inj
  refine ⟨hsum, ?_⟩
  have htend : Filter.Tendsto (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, u (φ k)‖)
      Filter.atTop (nhds ‖∑' k : ℕ, u (φ k)‖) :=
    hsum.hasSum.tendsto_sum_nat.norm
  refine le_of_tendsto' htend fun N ↦ ?_
  have himg : ∑ k ∈ Finset.range N, u (φ k) = ∑ n ∈ (Finset.range N).image φ, u n :=
    (Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h).symm
  rw [himg]
  refine (hF₀ ((Finset.range N).image φ) ?_).le
  rw [Finset.disjoint_left]
  rintro _ hmem hmem₀
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
  have hlt : φ k < p := hp_gt _ hmem₀
  have hge : p ≤ φ k := Nat.le_mul_of_pos_left p (Nat.succ_pos k)
  omega

/-- **Grosse-Erdmann--Peris periodic-point density**: on a complete normed module, every continuous
linear operator satisfying the Frequent Hypercyclicity Criterion has a dense set of periodic
points. -/
theorem SatisfiesFrequentHypercyclicityCriterion.dense_periodicPts {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    Dense (Function.periodicPts (⇑T)) := by
  obtain ⟨X₀, B, hD, hT_sum, hB_sum, hTB⟩ := hT
  rw [Metric.dense_iff]
  intro w ε hε
  obtain ⟨x₀_val, hx₀_ball, hx₀_mem⟩ := hD.inter_open_nonempty (Metric.ball w (ε / 2))
    Metric.isOpen_ball ⟨w, Metric.mem_ball_self (half_pos hε)⟩
  let x₀ : X₀ := ⟨x₀_val, hx₀_mem⟩
  obtain ⟨F₁, hF₁⟩ := summable_iff_vanishing_norm.mp (hT_sum x₀) (ε / 6) (by positivity)
  obtain ⟨F₂, hF₂⟩ := summable_iff_vanishing_norm.mp (hB_sum x₀) (ε / 6) (by positivity)
  let p : ℕ := (F₁ ∪ F₂).sup id + 1
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp₁ : ∀ n ∈ F₁, n < p := fun n hn ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left F₂ hn))
  have hp₂ : ∀ n ∈ F₂, n < p := fun n hn ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right F₁ hn))
  obtain ⟨hsum_u, hnorm_u⟩ := summable_and_norm_tsum_le_of_step (hT_sum x₀) hF₁ hp_pos hp₁
  obtain ⟨hsum_v, hnorm_v⟩ := summable_and_norm_tsum_le_of_step (hB_sum x₀) hF₂ hp_pos hp₂
  let u_p : X := ∑' k : ℕ, (T ^ ((k + 1) * p)) x₀.val
  let v_p : X := ∑' k : ℕ, (B^[(k + 1) * p] x₀).val
  let z : X := x₀.val + u_p + v_p
  have hTu : (T ^ p) x₀.val + (T ^ p) u_p = u_p := by
    have hmap : (T ^ p) u_p = ∑' k : ℕ, (T ^ ((k + 1 + 1) * p)) x₀.val := by
      rw [(T ^ p).map_tsum hsum_u]
      refine tsum_congr fun k ↦ ?_
      rw [← mul_apply_eq_comp, ← pow_add, show p + (k + 1) * p = (k + 1 + 1) * p by ring]
    have hsplit : u_p = (T ^ p) x₀.val + ∑' k : ℕ, (T ^ ((k + 1 + 1) * p)) x₀.val := by
      simpa only [zero_add, one_mul] using hsum_u.tsum_eq_zero_add
    rw [← hmap] at hsplit
    exact hsplit.symm
  have hTv : (T ^ p) v_p = x₀.val + v_p := by
    have hsum_Tp : Summable fun k : ℕ ↦ (T ^ p) (B^[(k + 1) * p] x₀).val :=
      (hsum_v.map (T ^ p) (T ^ p).continuous).congr fun _ ↦ rfl
    rw [(T ^ p).map_tsum hsum_v, hsum_Tp.tsum_eq_zero_add]
    simp only [zero_add, one_mul, pow_apply_iterate_eq_self hTB p x₀]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hle : p ≤ (k + 1 + 1) * p := Nat.le_mul_of_pos_left p (by omega)
    rw [pow_apply_iterate_eq_of_le hTB hle x₀,
      show (k + 1 + 1) * p - p = (k + 1) * p by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]]
  have hper : z ∈ Function.periodicPts (⇑T) := by
    refine Function.mk_mem_periodicPts hp_pos ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← clm_pow_apply_eq_iterate]
    calc (T ^ p) (x₀.val + u_p + v_p)
        = ((T ^ p) x₀.val + (T ^ p) u_p) + (T ^ p) v_p := by rw [map_add, map_add]
      _ = u_p + (x₀.val + v_p) := by rw [hTu, hTv]
      _ = x₀.val + u_p + v_p := by abel
  refine ⟨z, ?_, hper⟩
  have hdist_zx : dist z x₀.val < ε / 2 := by
    rw [dist_eq_norm, show z - x₀.val = u_p + v_p by dsimp [z]; abel]
    calc ‖u_p + v_p‖ ≤ ‖u_p‖ + ‖v_p‖ := norm_add_le _ _
      _ ≤ ε / 6 + ε / 6 := add_le_add hnorm_u hnorm_v
      _ < ε / 2 := by linarith
  exact (dist_triangle z x₀.val w).trans_lt (add_lt_add hdist_zx hx₀_ball |>.trans_eq
      (add_halves ε))

/-- On a complete normed module, every continuous linear operator satisfying the Frequent
Hypercyclicity Criterion is Devaney chaotic. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isDevaneyChaotic {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X}
    (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsDevaneyChaotic (⇑T) :=
  isDevaneyChaotic_iff.mpr ⟨hT.isTopologicallyTransitive, hT.dense_periodicPts⟩

private lemma geom_half_sum_le (s : Finset ℕ) (a : ℕ) (hs : ∀ q ∈ s, a < q) :
    ∑ q ∈ s, (1 / (2 : ℝ)) ^ q ≤ 1 / (2 : ℝ) ^ a := by
  have hsum : Summable fun j : ℕ ↦ (1 / (2 : ℝ)) ^ (a + 1 + j) :=
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _).congr
      fun j ↦ (pow_add _ _ _).symm
  calc ∑ q ∈ s, (1 / (2 : ℝ)) ^ q
      = ∑ j ∈ s.image (· - (a + 1)), (1 / (2 : ℝ)) ^ (a + 1 + j) := by
        rw [Finset.sum_image fun x hx y hy h ↦ by have := hs x hx; have := hs y hy; omega]
        exact Finset.sum_congr rfl fun q hq ↦ by have := hs q hq; congr 1; omega
    _ ≤ ∑' j : ℕ, (1 / (2 : ℝ)) ^ (a + 1 + j) := hsum.sum_le_tsum _ fun _ _ ↦ by positivity
    _ = 1 / (2 : ℝ) ^ a := by
        simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
          (by norm_num), pow_succ, one_div_pow]; ring

private def sepRadius (N : ℕ → ℕ) (q : ℕ) : ℕ := 2 * (∑ j ∈ Finset.range (q + 1), N j) + 1

private def sepStep (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2 * sepRadius N 0 + 1
  | q + 1 => 36 * sepStep N q * 2 ^ (q + 1) * sepRadius N (q + 1)

private lemma sepRadius_pos (N : ℕ → ℕ) (q : ℕ) : 1 ≤ sepRadius N q := by unfold sepRadius; omega

private lemma add_lt_sepRadius (N : ℕ → ℕ) {p q : ℕ} (hpq : p ≤ q) :
    N p + N q < sepRadius N q := by
  unfold sepRadius
  have := Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : p < q + 1))
  have := Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : q < q + 1)); omega

private lemma sepStep_props (N : ℕ → ℕ) :
    (∀ q, 2 * sepRadius N q ≤ sepStep N q) ∧ StrictMono (sepStep N) := by
  have h2R : ∀ q, 2 * sepRadius N q ≤ sepStep N q := fun q ↦ by
    induction q with
    | zero => unfold sepStep; omega
    | succ q ih =>
      unfold sepStep
      have hpos : 1 ≤ sepStep N q := by have := sepRadius_pos N q; omega
      exact Nat.mul_le_mul_right _ <| (by norm_num : 2 ≤ 36 * 1 * 1).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left 36 hpos) Nat.one_le_two_pow)
  refine ⟨h2R, strictMono_nat_of_lt_succ fun q ↦ ?_⟩
  change sepStep N q < 36 * sepStep N q * 2 ^ (q + 1) * sepRadius N (q + 1)
  have hs : 1 ≤ sepStep N q := by have := h2R q; have := sepRadius_pos N q; omega
  have hm : 1 ≤ 2 ^ (q + 1) * sepRadius N (q + 1) :=
    Nat.mul_pos Nat.one_le_two_pow (sepRadius_pos N (q + 1))
  calc sepStep N q < 36 * sepStep N q := by omega
    _ = 36 * sepStep N q * 1 := (Nat.mul_one _).symm
    _ ≤ 36 * sepStep N q * (2 ^ (q + 1) * sepRadius N (q + 1)) := Nat.mul_le_mul_left _ hm
    _ = 36 * sepStep N q * 2 ^ (q + 1) * sepRadius N (q + 1) := by ring

private lemma prefixCardIcc_sepBad_le (N : ℕ → ℕ) {p q L : ℕ} (hpq : p < q) (hL_pos : 0 < L) :
    (prefixCardIcc {n : ℕ | ∃ m ∈ {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = k * sepStep N q},
        Int.natAbs ((n : ℤ) - (m : ℤ)) < sepRadius N q} L : ℝ) ≤
      (L : ℝ) / (4 * (sepStep N p : ℝ) * (2 : ℝ) ^ q) := by
  classical
  let Wq : Set ℕ := {n : ℕ | ∃ m ∈ {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = k * sepStep N q},
    Int.natAbs ((n : ℤ) - (m : ℤ)) < sepRadius N q}
  have h2R := (sepStep_props N).1 q; have hRq_pos := sepRadius_pos N q
  have hMq_pos : 1 ≤ sepStep N q := by omega
  have hMp_pos : 1 ≤ sepStep N p := by
    have := (sepStep_props N).1 p; have := sepRadius_pos N p; omega
  rw [prefixCardIcc_eq_card_filter]
  by_cases hMq_lt : sepStep N q < 2 * L
  · have hcard_nat : ((Finset.Icc 1 L).filter (· ∈ Wq)).card ≤
        (L / sepStep N q + 1) * (3 * sepRadius N q) := by
      have hsub : (Finset.Icc 1 L).filter (· ∈ Wq) ⊆ (Finset.Icc 1 (L / sepStep N q + 1)).biUnion
          fun k ↦ Finset.Icc (k * sepStep N q - sepRadius N q)
            (k * sepStep N q + sepRadius N q) := by
        intro n hn; obtain ⟨hnIcc, _, ⟨k, hk1, rfl⟩, hdist⟩ := Finset.mem_filter.mp hn
        have hnL := (Finset.mem_Icc.mp hnIcc).2
        refine Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨hk1, ?_⟩, Finset.mem_Icc.mpr (by omega)⟩
        have hkm_lt : k * sepStep N q < L + sepStep N q := by omega
        by_contra hk_gt
        have := Nat.mul_le_mul_right (sepStep N q) (show L / sepStep N q + 2 ≤ k by omega)
        have := Nat.lt_div_mul_add (a := L) hMq_pos; nlinarith
      calc ((Finset.Icc 1 L).filter (· ∈ Wq)).card
          ≤ ∑ k ∈ Finset.Icc 1 (L / sepStep N q + 1), (3 * sepRadius N q) :=
            ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
              Finset.sum_le_sum fun k hk ↦ by
                rw [Nat.card_Icc]
                have := h2R.trans (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hk).1); omega
        _ = (L / sepStep N q + 1) * (3 * sepRadius N q) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    have hMq_r : (0 : ℝ) < (sepStep N q : ℝ) := Nat.cast_pos.mpr hMq_pos
    have hMp_r : (0 : ℝ) < (sepStep N p : ℝ) := Nat.cast_pos.mpr hMp_pos
    have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hdiv_r : ((L / sepStep N q : ℕ) : ℝ) ≤ (L : ℝ) / (sepStep N q : ℝ) := by
      rw [le_div_iff₀ hMq_r]; exact_mod_cast Nat.div_mul_le_self L (sepStep N q)
    have hone_le : (1 : ℝ) ≤ 2 * (L : ℝ) / (sepStep N q : ℝ) := by
      rw [le_div_iff₀ hMq_r, one_mul]; exact_mod_cast hMq_lt.le
    have hstep_r : (36 : ℝ) * (sepStep N p : ℝ) * (2 : ℝ) ^ q * (sepRadius N q : ℝ) ≤
        (sepStep N q : ℝ) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      have := (sepStep_props N).2.monotone (by omega : p ≤ r)
      exact_mod_cast (show 36 * sepStep N p * 2 ^ (r + 1) * sepRadius N (r + 1) ≤
          sepStep N (r + 1) by
        change _ ≤ 36 * sepStep N r * 2 ^ (r + 1) * sepRadius N (r + 1); gcongr)
    calc (((Finset.Icc 1 L).filter (· ∈ Wq)).card : ℝ)
        ≤ ((L / sepStep N q + 1 : ℕ) : ℝ) * (3 * (sepRadius N q : ℝ)) := by exact_mod_cast hcard_nat
      _ ≤ (3 * (L : ℝ) / (sepStep N q : ℝ)) * (3 * (sepRadius N q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith [show (L : ℝ) / (sepStep N q : ℝ) +
            2 * (L : ℝ) / (sepStep N q : ℝ) = 3 * (L : ℝ) / (sepStep N q : ℝ) by ring])
            (by positivity)
      _ = (9 * (sepRadius N q : ℝ) * (L : ℝ)) / (sepStep N q : ℝ) := by ring
      _ ≤ (L : ℝ) / (4 * (sepStep N p : ℝ) * (2 : ℝ) ^ q) := by
          rw [div_le_div_iff₀ hMq_r (by positivity)]; nlinarith
  · have hemp : (Finset.Icc 1 L).filter (· ∈ Wq) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro n hn ⟨_, ⟨k, hk1, rfl⟩, hdist⟩
      have := (Finset.mem_Icc.mp hn).2; have := Nat.le_mul_of_pos_left (sepStep N q) hk1; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

/-- **Combinatorial Separation Lemma** for the Frequent Hypercyclicity Criterion: for every sequence
$N : \mathbb{N} \to \mathbb{N}$, there exists a pairwise disjoint family $(A_p)_{p \in \mathbb{N}}$
of subsets of $\mathbb{N}$ such that each $A_p$ has strictly positive lower natural density,
every $n \in A_p$ satisfies $n \ge N_p$, and any two distinct elements $n \in A_p$ and $m \in A_q$
satisfy $|n - m| \ge N_p + N_q$. -/
theorem exists_pairwise_disjoint_lowerNaturalDensity_pos_sep (N : ℕ → ℕ) :
    ∃ A : ℕ → Set ℕ,
      Pairwise (fun p q ↦ Disjoint (A p) (A q)) ∧
      (∀ p : ℕ, 0 < lowerNaturalDensity (A p)) ∧
      (∀ p : ℕ, ∀ n ∈ A p, N p ≤ n) ∧
      (∀ p q : ℕ, ∀ n ∈ A p, ∀ m ∈ A q, n ≠ m →
        N p + N q ≤ Int.natAbs ((n : ℤ) - (m : ℤ))) := by
  classical
  let B : ℕ → Set ℕ := fun p ↦ {n : ℕ | ∃ k : ℕ, 1 ≤ k ∧ n = k * sepStep N p}
  let W : ℕ → Set ℕ := fun q ↦ {n : ℕ | ∃ m ∈ B q, Int.natAbs ((n : ℤ) - (m : ℤ)) < sepRadius N q}
  let A : ℕ → Set ℕ := fun p ↦ {n : ℕ | n ∈ B p ∧ ∀ q > p, n ∉ W q}
  have hM_ge_2N : ∀ q, 2 * N q ≤ sepStep N q := fun q ↦ by
    have := add_lt_sepRadius N (le_refl q); have := (sepStep_props N).1 q; omega
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro p q hpq; rw [Set.disjoint_left]; intro n hnp hnq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hnp.2 q hlt ⟨n, hnq.1, by have := sepRadius_pos N q; simp; omega⟩
    · exact hnq.2 p hgt ⟨n, hnp.1, by have := sepRadius_pos N p; simp; omega⟩
  · intro p
    have hMp_pos : 1 ≤ sepStep N p := by
      have := (sepStep_props N).1 p; have := sepRadius_pos N p; omega
    have hMp_r : (0 : ℝ) < (sepStep N p : ℝ) := by positivity
    refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (4 * (sepStep N p : ℝ)))
      (le_lowerNaturalDensity_of_eventually_le_const_Icc <|
        (Filter.eventually_ge_atTop (sepStep N p)).mono fun L hL ↦ ?_)
    have hL_pos : 0 < L := lt_of_lt_of_le hMp_pos hL
    have hBp_lower : (L : ℝ) / (2 * (sepStep N p : ℝ)) ≤ (prefixCardIcc (B p) L : ℝ) := by
      have hBp_card : prefixCardIcc (B p) L = L / sepStep N p := by
        rw [prefixCardIcc_eq_card_filter, show (Finset.Icc 1 L).filter (· ∈ B p) =
            (Finset.Icc 1 (L / sepStep N p)).image (· * sepStep N p) by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, B,
            Set.mem_ofPred_eq]
          exact ⟨fun ⟨⟨_, hnL⟩, k, hk1, hkn⟩ ↦
              ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hMp_pos).mpr (hkn ▸ hnL)⟩, hkn.symm⟩,
            fun ⟨k, ⟨hk1, hkL⟩, hkn⟩ ↦ ⟨⟨hkn ▸ Nat.mul_pos hk1 hMp_pos,
              hkn ▸ (Nat.le_div_iff_mul_le hMp_pos).mp hkL⟩, k, hk1, hkn.symm⟩⟩,
          Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hMp_pos h),
          Nat.card_Icc, Nat.add_sub_cancel]
      rw [hBp_card, div_le_iff₀ (by positivity)]
      have : 1 ≤ L / sepStep N p := (Nat.le_div_iff_mul_le hMp_pos).mpr (by simpa using hL)
      have := Nat.lt_div_mul_add (a := L) hMp_pos
      exact_mod_cast (by nlinarith : L ≤ (L / sepStep N p) * (2 * sepStep N p))
    have hcard_split : prefixCardIcc (B p) L ≤
        prefixCardIcc (A p) L + ∑ q ∈ Finset.Ioo p (2 * L), prefixCardIcc (W q) L := by
      simp_rw [prefixCardIcc_eq_card_filter]
      refine (Finset.card_le_card (t := (Finset.Icc 1 L).filter (· ∈ A p) ∪
          (Finset.Ioo p (2 * L)).biUnion fun q ↦ (Finset.Icc 1 L).filter (· ∈ W q))
        fun n hn ↦ ?_).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
      obtain ⟨hnIcc, hnB⟩ := Finset.mem_filter.mp hn
      by_cases hnA : n ∈ A p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnIcc, hnA⟩)
      · have hex : ∃ q > p, n ∈ W q := by
          by_contra hnot; push Not at hnot; exact hnA ⟨hnB, hnot⟩
        obtain ⟨q, hqp, _, ⟨k, hk1, rfl⟩, hdist⟩ := hex
        have := Nat.le_mul_of_pos_left (sepStep N q) hk1
        have := (sepStep_props N).1 q; have := (Finset.mem_Icc.mp hnIcc).2
        exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨q, Finset.mem_Ioo.mpr
          ⟨hqp, lt_of_le_of_lt ((sepStep_props N).2.id_le q) (by omega)⟩,
          Finset.mem_filter.mpr ⟨hnIcc, k * sepStep N q, ⟨k, hk1, rfl⟩, hdist⟩⟩
    have hsum_W : (∑ q ∈ Finset.Ioo p (2 * L), (prefixCardIcc (W q) L : ℝ)) ≤
        (L : ℝ) / (4 * (sepStep N p : ℝ)) := by
      calc ∑ q ∈ Finset.Ioo p (2 * L), (prefixCardIcc (W q) L : ℝ)
          ≤ ((L : ℝ) / (4 * (sepStep N p : ℝ))) *
              ∑ q ∈ Finset.Ioo p (2 * L), (1 / (2 : ℝ)) ^ q := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q hq ↦
              (prefixCardIcc_sepBad_le N (Finset.mem_Ioo.mp hq).1 hL_pos).trans_eq
                (by rw [one_div_pow]; ring)
        _ ≤ ((L : ℝ) / (4 * (sepStep N p : ℝ))) * 1 := mul_le_mul_of_nonneg_left
            ((geom_half_sum_le _ 0 fun q hq ↦ by have := (Finset.mem_Ioo.mp hq).1; omega).trans_eq
              (by norm_num)) (by positivity)
        _ = (L : ℝ) / (4 * (sepStep N p : ℝ)) := mul_one _
    have hsplit_r : (prefixCardIcc (B p) L : ℝ) ≤ (prefixCardIcc (A p) L : ℝ) +
        ∑ q ∈ Finset.Ioo p (2 * L), (prefixCardIcc (W q) L : ℝ) := by exact_mod_cast hcard_split
    rw [le_div_iff₀ (Nat.cast_pos.mpr hL_pos)]
    linarith [show (L : ℝ) / (2 * (sepStep N p : ℝ)) - (L : ℝ) / (4 * (sepStep N p : ℝ)) =
      1 / (4 * (sepStep N p : ℝ)) * (L : ℝ) by ring]
  · rintro p n ⟨⟨k, hk1, rfl⟩, _⟩
    exact (show N p ≤ sepStep N p by have := hM_ge_2N p; omega).trans (Nat.le_mul_of_pos_left _ hk1)
  · intro p q n hn m hm hne
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact (add_lt_sepRadius N hlt.le).le.trans
        (by by_contra h; exact hn.2 q hlt ⟨m, hm.1, Nat.lt_of_not_ge h⟩)
    · obtain ⟨k₁, _, rfl⟩ := hn.1; obtain ⟨k₂, _, rfl⟩ := hm.1
      have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg (· * sepStep N p) h)
      rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
      calc N p + N p = 2 * N p := by ring
        _ ≤ sepStep N p := hM_ge_2N p
        _ ≤ Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ)) * sepStep N p := Nat.le_mul_of_pos_left _ (by omega)
    · have hge : sepRadius N p ≤ Int.natAbs ((m : ℤ) - (n : ℤ)) := by
        by_contra h; exact hm.2 p hgt ⟨n, hn.1, Nat.lt_of_not_ge h⟩
      rw [← Int.natAbs_neg, neg_sub] at hge
      rw [Nat.add_comm]; exact (add_lt_sepRadius N hgt.le).le.trans hge

private lemma exists_tail_norm_lt_of_summable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {f : ℕ → X} (hf : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ t : Finset ℕ, (∀ k ∈ t, K ≤ k) → ‖∑ k ∈ t, f k‖ < ε := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hf ε hε
  refine ⟨s.sup (fun n ↦ n) + 1, fun t ht ↦ hs t (Finset.disjoint_left.mpr fun k hkt hks ↦ ?_)⟩
  have := ht k hkt; have := Finset.le_sup (f := fun n : ℕ ↦ n) hks; omega

private lemma norm_sum_split_le {X : Type*} [NormedAddCommGroup X]
    {A : ℕ → Set ℕ} [∀ q, DecidablePred (· ∈ A q)]
    (hA_disj : Pairwise fun p q ↦ Disjoint (A p) (A q))
    {G : Finset ℕ} {f : ℕ → X} {p : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hf0 : ∀ m ∈ G, (∀ q, m ∉ A q) → f m = 0)
    (hG_lt : ∀ q < p, ‖∑ m ∈ G.filter (· ∈ A q), f m‖ ≤ c / ((p : ℝ) + 1))
    (hG_ge : ∀ q ≥ p, ‖∑ m ∈ G.filter (· ∈ A q), f m‖ ≤ (1 / (2 : ℝ)) ^ (q + 3)) :
    ‖∑ m ∈ G, f m‖ ≤ c + 1 / (2 : ℝ) ^ (p + 2) := by
  classical
  let G_in := G.filter (fun m ↦ ∃ q : ℕ, m ∈ A q)
  let idx : ℕ → ℕ := fun m ↦ if h : ∃ q : ℕ, m ∈ A q then Classical.choose h else 0
  let Q := G_in.image idx
  have hQ : ∑ m ∈ G, f m = ∑ q ∈ Q, ∑ m ∈ G.filter (· ∈ A q), f m := by
    have hzero : ∑ m ∈ G.filter (fun m ↦ ¬ ∃ q : ℕ, m ∈ A q), f m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        obtain ⟨hmG, hnot⟩ := Finset.mem_filter.mp hm; exact hf0 m hmG fun q hq ↦ hnot ⟨q, hq⟩
    rw [← Finset.sum_filter_add_sum_filter_not G (fun m ↦ ∃ q : ℕ, m ∈ A q), hzero, add_zero,
      ← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Q)
        (fun m hm ↦ Finset.mem_image_of_mem idx hm)]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_filter, G_in]
    refine ⟨fun ⟨⟨hmG, hex⟩, hidx⟩ ↦ ⟨hmG, (show Classical.choose hex = q by
        simpa [idx, hex] using hidx) ▸ Classical.choose_spec hex⟩, fun ⟨hmG, hmAq⟩ ↦ ?_⟩
    have hex : ∃ r : ℕ, m ∈ A r := ⟨q, hmAq⟩
    have hq : Classical.choose hex = q := by
      by_contra hne; exact Set.disjoint_left.mp (hA_disj hne) (Classical.choose_spec hex) hmAq
    exact ⟨⟨hmG, hex⟩, by simp [idx, hex, hq]⟩
  have hnot : Q.filter (fun q ↦ ¬ q < p) = Q.filter (p ≤ ·) := by ext q; simp [not_lt]
  rw [hQ]
  calc ‖∑ q ∈ Q, ∑ m ∈ G.filter (· ∈ A q), f m‖
      ≤ (∑ q ∈ Q.filter (· < p), ‖∑ m ∈ G.filter (· ∈ A q), f m‖) +
          (∑ q ∈ Q.filter (p ≤ ·), ‖∑ m ∈ G.filter (· ∈ A q), f m‖) := by
        rw [← hnot, Finset.sum_filter_add_sum_filter_not]; exact norm_sum_le _ _
    _ ≤ c + 1 / (2 : ℝ) ^ (p + 2) := by
        refine add_le_add ?_ ?_
        · calc ∑ q ∈ Q.filter (· < p), ‖∑ m ∈ G.filter (· ∈ A q), f m‖
              ≤ ((Q.filter (· < p)).card : ℝ) * (c / ((p : ℝ) + 1)) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                exact Finset.sum_le_sum fun q hq ↦ hG_lt q (Finset.mem_filter.mp hq).2
            _ ≤ (p : ℝ) * (c / ((p : ℝ) + 1)) := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_card fun q hq ↦ Finset.mem_range.mpr
                  (Finset.mem_filter.mp hq).2).trans_eq (Finset.card_range p)) (by positivity)
            _ ≤ c := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        · calc ∑ q ∈ Q.filter (p ≤ ·), ‖∑ m ∈ G.filter (· ∈ A q), f m‖
              ≤ ∑ r ∈ (Q.filter (p ≤ ·)).image (· + 3), (1 / (2 : ℝ)) ^ r := by
                rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
                exact Finset.sum_le_sum fun q hq ↦ hG_ge q (Finset.mem_filter.mp hq).2
            _ ≤ 1 / (2 : ℝ) ^ (p + 2) := geom_half_sum_le _ (p + 2) fun r hr ↦ by
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
                have := (Finset.mem_filter.mp hq).2; omega

private lemma norm_dir_tail_le {X : Type*} [NormedAddCommGroup X] {A : ℕ → Set ℕ}
    (hA_disj : Pairwise fun p q ↦ Disjoint (A p) (A q)) {N : ℕ → ℕ} {p : ℕ}
    {G : Finset ℕ} {f : ℕ → X} {φ : ℕ → ℕ} {g : ℕ → ℕ → X}
    (hf0 : ∀ m ∈ G, (∀ q, m ∉ A q) → f m = 0)
    (hinj : ∀ m₁ ∈ G, ∀ m₂ ∈ G, φ m₁ = φ m₂ → m₁ = m₂)
    (hstep : ∀ q : ℕ, ∀ m ∈ G, m ∈ A q → f m = g q (φ m) ∧ N p + N q ≤ φ m)
    (hg : ∀ r q : ℕ, q ≤ r → ∀ t : Finset ℕ, (∀ k ∈ t, N r ≤ k) →
      ‖∑ k ∈ t, g q k‖ ≤ 1 / (((r : ℝ) + 1) * (2 : ℝ) ^ (r + 3))) :
    ‖∑ m ∈ G, f m‖ ≤ 1 / (2 : ℝ) ^ (p + 3) + 1 / (2 : ℝ) ^ (p + 2) := by
  classical
  have himg (q : ℕ) :
      ∑ m ∈ G.filter (· ∈ A q), f m = ∑ k ∈ (G.filter (· ∈ A q)).image φ, g q k := by
    rw [Finset.sum_image fun m₁ hm₁ m₂ hm₂ h ↦
      hinj m₁ (Finset.mem_filter.mp hm₁).1 m₂ (Finset.mem_filter.mp hm₂).1 h]
    exact Finset.sum_congr rfl fun m hm ↦
      (hstep q m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2).1
  refine norm_sum_split_le hA_disj (p := p) (c := 1 / (2 : ℝ) ^ (p + 3)) (by positivity) hf0
    (fun q hq ↦ ?_) (fun q _ ↦ ?_)
  · rw [himg q, div_div, mul_comm ((2 : ℝ) ^ (p + 3))]
    exact hg p q hq.le _ fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have := (hstep q m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2).2; omega
  · rw [himg q]
    refine (hg q q le_rfl _ fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have := (hstep q m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2).2; omega).trans ?_
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (q + 3) by positivity])

/-- **Bonilla--Grosse-Erdmann Frequent Hypercyclicity Criterion**: on a separable Banach space
(or more generally a separable complete normed module), every continuous linear operator satisfying
the Frequent Hypercyclicity Criterion is frequently hypercyclic. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isFrequentlyHypercyclic {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : X →L[𝕜] X} (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsFrequentlyHypercyclic T := by
  classical
  obtain ⟨X₀, B, hX₀, hT_sum, hB_sum, hTB⟩ := hT
  have : Nonempty X₀ := hX₀.nonempty.to_subtype
  let d : ℕ → X := fun k ↦ (TopologicalSpace.denseSeq X₀ k : X)
  have hd_dense : DenseRange d := by
    rw [DenseRange, dense_iff_inter_open]; intro U hU hUne
    obtain ⟨u, huU, huX₀⟩ := hX₀.inter_open_nonempty U hU hUne
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq X₀).exists_mem_open
      (hU.preimage continuous_subtypeVal) ⟨⟨u, huX₀⟩, huU⟩
    exact ⟨d k, hk, k, rfl⟩
  let y : ℕ → X₀ := fun p ↦ TopologicalSpace.denseSeq X₀ (Nat.unpair p).1
  have hN_ex : ∀ p : ℕ, ∃ Np : ℕ, ∀ q ≤ p, ∀ t : Finset ℕ, (∀ k ∈ t, Np ≤ k) →
      ‖∑ k ∈ t, (T ^ k) (y q).val‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) ∧
      ‖∑ k ∈ t, (B^[k] (y q)).val‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) := fun p ↦ by
    have hεp : (0 : ℝ) < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) := by positivity
    have hq_ex (q : ℕ) : ∃ Kq : ℕ, ∀ t : Finset ℕ, (∀ k ∈ t, Kq ≤ k) →
        ‖∑ k ∈ t, (T ^ k) (y q).val‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) ∧
        ‖∑ k ∈ t, (B^[k] (y q)).val‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) := by
      obtain ⟨K₁, hK₁⟩ := exists_tail_norm_lt_of_summable (hT_sum (y q)) hεp
      obtain ⟨K₂, hK₂⟩ := exists_tail_norm_lt_of_summable (hB_sum (y q)) hεp
      exact ⟨max K₁ K₂, fun t ht ↦ ⟨hK₁ t fun k hk ↦ (le_max_left _ _).trans (ht k hk),
        hK₂ t fun k hk ↦ (le_max_right _ _).trans (ht k hk)⟩⟩
    exact ⟨(Finset.range (p + 1)).sup fun q ↦ Classical.choose (hq_ex q), fun q hqp t ht ↦
      Classical.choose_spec (hq_ex q) t fun k hk ↦
        (Finset.le_sup (f := fun r ↦ Classical.choose (hq_ex r))
          (Finset.mem_range.mpr (by omega))).trans (ht k hk)⟩
  let N : ℕ → ℕ := fun p ↦ Classical.choose (hN_ex p)
  have hN_spec : ∀ p q, q ≤ p → ∀ t : Finset ℕ, (∀ k ∈ t, N p ≤ k) →
      ‖∑ k ∈ t, (T ^ k) (y q).val‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) ∧
      ‖∑ k ∈ t, (B^[k] (y q)).val‖ < 1 / (((p : ℝ) + 1) * (2 : ℝ) ^ (p + 3)) :=
    fun p ↦ Classical.choose_spec (hN_ex p)
  obtain ⟨A, hA_disj, hA_dens, hA_ge, hA_sep⟩ :=
    exists_pairwise_disjoint_lowerNaturalDensity_pos_sep N
  let z : ℕ → X := fun m ↦ if h : ∃ q : ℕ, m ∈ A q then (B^[m] (y (Classical.choose h))).val else 0
  have hz_mem : ∀ {q m : ℕ}, m ∈ A q → z m = (B^[m] (y q)).val := fun {q m} hm ↦ by
    have hex : ∃ r : ℕ, m ∈ A r := ⟨q, hm⟩
    have heq : Classical.choose hex = q := by
      by_contra hne; exact Set.disjoint_left.mp (hA_disj hne) (Classical.choose_spec hex) hm
    dsimp only [z]; rw [dite_eq_left hex, heq]
  have hz_notMem : ∀ {m : ℕ}, (∀ q, m ∉ A q) → z m = 0 := fun hm ↦ by
    dsimp only [z]; exact dite_eq_right fun ⟨q, hq⟩ ↦ hm q hq
  have hz_sum : Summable z := by
    rw [summable_iff_vanishing_norm]; intro ε hε
    obtain ⟨P, hP⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).exists
    have hP_lt : 1 / (2 : ℝ) ^ (P + 2) < ε / 2 := (show 1 / (2 : ℝ) ^ (P + 2) ≤ (1 / (2 : ℝ)) ^ P by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega))).trans_lt hP
    have hK_ex (q : ℕ) : ∃ Kq : ℕ, ∀ t : Finset ℕ, (∀ m ∈ t, Kq ≤ m) →
        ‖∑ m ∈ t, (B^[m] (y q)).val‖ < (ε / 2) / ((P : ℝ) + 1) :=
      exists_tail_norm_lt_of_summable (hB_sum (y q)) (by positivity)
    refine ⟨Finset.range ((Finset.range P).sup fun q ↦ Classical.choose (hK_ex q)), fun F hF ↦
      lt_of_le_of_lt (norm_sum_split_le hA_disj (p := P) (c := ε / 2) (by positivity)
        (fun _ _ hm ↦ hz_notMem hm) (fun q hq ↦ ?_) (fun q _ ↦ ?_)) (by linarith)⟩
    · rw [Finset.sum_congr rfl fun m hm ↦ hz_mem (Finset.mem_filter.mp hm).2]
      exact (Classical.choose_spec (hK_ex q) _ fun m hm ↦
        (Finset.le_sup (f := fun r ↦ Classical.choose (hK_ex r)) (Finset.mem_range.mpr hq)).trans
          (not_lt.mp (Finset.mem_range.not.mp
            (Finset.disjoint_left.mp hF (Finset.mem_filter.mp hm).1)))).le
    · rw [Finset.sum_congr rfl fun m hm ↦ hz_mem (Finset.mem_filter.mp hm).2]
      refine (hN_spec q q le_rfl _ fun m hm ↦ hA_ge q m (Finset.mem_filter.mp hm).2).2.le.trans ?_
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity)
        (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (q + 3) by positivity])
  let x : X := ∑' m : ℕ, z m
  have happrox : ∀ p : ℕ, ∀ n ∈ A p, ‖(T ^ n) x - (y p).val‖ ≤ 1 / (2 : ℝ) ^ p := fun p n hn ↦ by
    have hlim : Filter.Tendsto (fun F : Finset ℕ ↦ ‖(∑ m ∈ F, (T ^ n) (z m)) - (y p).val‖)
        Filter.atTop (nhds ‖(T ^ n) x - (y p).val‖) :=
      (Filter.Tendsto.sub (hz_sum.hasSum.map (T ^ n).toAddMonoidHom (T ^ n).continuous)
        tendsto_const_nhds).norm
    refine le_of_tendsto hlim <| (Filter.eventually_ge_atTop {n}).mono fun F hFn ↦ ?_
    have hzn : (T ^ n) (z n) = (y p).val := by
      rw [hz_mem hn, pow_apply_iterate_eq_self hTB n (y p)]
    rw [← Finset.add_sum_erase F _ (Finset.singleton_subset_iff.mp hFn), hzn, add_sub_cancel_left]
    let F' := F.erase n
    have hsplit : ∑ m ∈ F', (T ^ n) (z m) =
        (∑ m ∈ F'.filter (· < n), (T ^ n) (z m)) + (∑ m ∈ F'.filter (n < ·), (T ^ n) (z m)) := by
      rw [← Finset.sum_filter_add_sum_filter_not F' (· < n)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_filter, F', Finset.mem_erase]
      exact ⟨fun ⟨⟨hne, hm⟩, _⟩ ↦ ⟨⟨hne, hm⟩, by omega⟩,
        fun ⟨⟨hne, hm⟩, _⟩ ↦ ⟨⟨hne, hm⟩, by omega⟩⟩
    have hlt_b := norm_dir_tail_le hA_disj (N := N) (p := p) (G := F'.filter (· < n))
      (f := fun m ↦ (T ^ n) (z m)) (φ := (n - ·)) (g := fun q k ↦ (T ^ k) (y q).val)
      (fun m _ hm ↦ by rw [hz_notMem hm, map_zero])
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have := (Finset.mem_filter.mp hm₁).2; have := (Finset.mem_filter.mp hm₂).2; omega)
      (fun q m hm hmAq ↦ by
        have hlt := (Finset.mem_filter.mp hm).2; have := hA_sep p q n hn m hmAq hlt.ne'
        exact ⟨by rw [hz_mem hmAq, pow_apply_iterate_eq_of_ge hTB hlt.le (y q)], by omega⟩)
      (fun r q hqr t ht ↦ (hN_spec r q hqr t ht).1.le)
    have hgt_b := norm_dir_tail_le hA_disj (N := N) (p := p) (G := F'.filter (n < ·))
      (f := fun m ↦ (T ^ n) (z m)) (φ := (· - n)) (g := fun q k ↦ (B^[k] (y q)).val)
      (fun m _ hm ↦ by rw [hz_notMem hm, map_zero])
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have := (Finset.mem_filter.mp hm₁).2; have := (Finset.mem_filter.mp hm₂).2; omega)
      (fun q m hm hmAq ↦ by
        have hgt := (Finset.mem_filter.mp hm).2; have := hA_sep p q n hn m hmAq hgt.ne
        exact ⟨by rw [hz_mem hmAq, pow_apply_iterate_eq_of_le hTB hgt.le (y q)], by omega⟩)
      (fun r q hqr t ht ↦ (hN_spec r q hqr t ht).2.le)
    rw [hsplit]
    calc ‖_ + _‖ ≤ (1 / (2 : ℝ) ^ (p + 3) + 1 / (2 : ℝ) ^ (p + 2)) +
            (1 / (2 : ℝ) ^ (p + 3) + 1 / (2 : ℝ) ^ (p + 2)) :=
          (norm_add_le _ _).trans (add_le_add hlt_b hgt_b)
      _ ≤ 1 / (2 : ℝ) ^ p := by
          have hp : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
          rw [show (2 : ℝ) ^ (p + 3) = 8 * (2 : ℝ) ^ p by rw [pow_add]; ring,
            show (2 : ℝ) ^ (p + 2) = 4 * (2 : ℝ) ^ p by rw [pow_add]; ring]
          field_simp [hp.ne']; linarith
  refine isFrequentlyHypercyclic_iff.mpr ⟨x, isFrequentlyHypercyclicVector_iff.mpr ?_⟩
  intro U hU ⟨u, hu⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨k, hk⟩ := hd_dense.exists_mem_open Metric.isOpen_ball
    ⟨u, Metric.mem_ball_self (by positivity : 0 < r / 2)⟩
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).eventually (gt_mem_nhds (by positivity : 0 < r / 2))).exists
  let p := Nat.pair k j
  refine lt_of_lt_of_le (hA_dens p) (lowerNaturalDensity_mono fun n hn ↦ hball <|
    Metric.mem_ball.mpr <| by
      have hyp : (y p).val = d k := by simp [y, d, p, Nat.unpair_pair]
      calc dist ((T ^ n) x) u ≤ ‖(T ^ n) x - (y p).val‖ + dist (d k) u := by
            rw [← dist_eq_norm, ← hyp]; exact dist_triangle _ _ _
        _ ≤ 1 / (2 : ℝ) ^ p + dist (d k) u := add_le_add (happrox p n hn) le_rfl
        _ < r / 2 + r / 2 := add_lt_add ((show 1 / (2 : ℝ) ^ p ≤ (1 / (2 : ℝ)) ^ j by
            rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.right_le_pair k j))
            ).trans_lt hj) (Metric.mem_ball.mp hk)
        _ = r := add_halves r)

/-- On a separable complete normed module, every continuous linear operator satisfying the
Frequent Hypercyclicity Criterion is hypercyclic. -/
theorem SatisfiesFrequentHypercyclicityCriterion.isHypercyclic {𝕜 X : Type*} [Semiring 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : X →L[𝕜] X} (hT : SatisfiesFrequentHypercyclicityCriterion T) :
    IsHypercyclic T :=
  hT.isFrequentlyHypercyclic.isHypercyclic

end ConjugacyAndConsequences

end Dynamics

namespace ContinuousLinearEquiv

/-- Conjugating $T : X \to_L[\mathbb{K}] X$ by $e : X \simeq_L[\mathbb{K}] Y$ preserves
`Dynamics.SatisfiesFrequentHypercyclicityCriterion`. -/
theorem satisfiesFrequentHypercyclicityCriterion_conj_iff {𝕜 X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [AddCommMonoid Y] [Module 𝕜 X] [Module 𝕜 Y]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion
        (e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap) ↔
      Dynamics.SatisfiesFrequentHypercyclicityCriterion T :=
  (Dynamics.satisfiesFrequentHypercyclicityCriterion_iff_of_conjugate (e := e)
    (fun x ↦ by simp)).symm

/-- `ContinuousLinearEquiv.arrowCongr` conjugacy invariance of
`Dynamics.SatisfiesFrequentHypercyclicityCriterion`. -/
theorem satisfiesFrequentHypercyclicityCriterion_arrowCongr_iff {𝕜 X Y : Type*}
    [NormedField 𝕜] [AddCommGroup X] [AddCommGroup Y] [Module 𝕜 X] [Module 𝕜 Y]
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalAddGroup X]
    [IsTopologicalAddGroup Y] [ContinuousConstSMul 𝕜 X] [ContinuousConstSMul 𝕜 Y]
    (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion (e.arrowCongr e T) ↔
      Dynamics.SatisfiesFrequentHypercyclicityCriterion T :=
  e.satisfiesFrequentHypercyclicityCriterion_conj_iff T

end ContinuousLinearEquiv
