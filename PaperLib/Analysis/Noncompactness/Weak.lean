module

public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.Normed.Module.DoubleDual

import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James
import TauCeti.Analysis.Normed.Operator.Norming

/-!
# De Blasi / Weak-Star Bidual Measures of Weak Noncompactness

This module develops set-to-set infimal distance `Metric.infSetDist` on pseudometric spaces together
with the weak-star bidual measures of weak noncompactness on normed spaces:

* `Metric.infSetDist`: the set-to-set infimal distance
  `infSetDist C D = sInf ((fun x ↦ infDist x D) '' C)` and its symmetry, nonnegativity, and
  pairwise-distance characterization on nonempty sets.
* `NormedSpace.weakStarClosureBidual` and `NormedSpace.weakStarClusterPtsBidual`: the weak-star
  closure of the canonical bidual image of a set `A ⊆ X` and the set of weak-star cluster points of
  the canonical bidual image of a sequence `u : ℕ → X`, viewed inside
  `StrongDual 𝕜 (StrongDual 𝕜 X)`.
* `NormedSpace.weakNoncompactness` and `NormedSpace.weakClusterNoncompactness`: the bidual
  directed-Hausdorff measure of weak noncompactness `ω(A)` and the sequential weak-star
  cluster-point measure `wk(A)`.

For bounded subsets of real or complex normed spaces, we establish the Angosto–Cascales two-sided
equivalence `wk(A) ≤ ω(A) ≤ 2 wk(A)` and the characterization `ω(A) = 0 ↔ wk(A) = 0 ↔
IsCompact (closure (toWeakSpace 𝕜 X '' A))` in Banach spaces, Granero's subspace comparison
inequalities `ω_X(A) ≤ ω_Y(A) ≤ 2 ω_X(A)` and `wk_X(A) ≤ wk_Y(A) ≤ 2 wk_X(A)`, and the
Granero–Hernández–Pfitzner `{0, 1}` unit-ball dichotomy (`0` when `X` is reflexive, `1` when `X` is
nonreflexive) together with dual symmetry between `X` and `StrongDual 𝕜 X`.

## Main declarations

* `Metric.infSetDist`, `Metric.infSetDist_def`, `Metric.infSetDist_nonneg`,
  `Metric.infSetDist_empty_left`, `Metric.infSetDist_empty_right`,
  `Metric.infSetDist_le_infDist_of_mem`, `Metric.infSetDist_le_dist_of_mem`,
  `Metric.le_infSetDist_iff`, `Metric.infSetDist_eq_sInf_dist`, `Metric.infSetDist_comm`.
* `NormedSpace.weakStarClosureBidual`, `NormedSpace.weakStarClusterPtsBidual`,
  `NormedSpace.weakNoncompactness`, `NormedSpace.weakClusterNoncompactness`, and their `_def`,
  membership, nonnegativity, empty-set, monotonicity, Banach–Alaoglu boundedness/cluster-point, and
  Goldstine unit-ball identities (`NormedSpace.weakStarClosureBidual_closedBall_zero_one`,
  `NormedSpace.weakNoncompactness_closedBall_zero_one_eq`,
  `NormedSpace.weakNoncompactness_closedBall_zero_one_le_one`,
  `NormedSpace.weakClusterNoncompactness_closedBall_zero_one_le_one`).
* Angosto–Cascales comparison and relative weak compactness:
  `NormedSpace.weakClusterNoncompactness_le_weakNoncompactness`,
  `NormedSpace.weakNoncompactness_le_two_mul_weakClusterNoncompactness`,
  `NormedSpace.weakNoncompactness_eq_zero_iff`,
  `NormedSpace.weakClusterNoncompactness_eq_zero_iff`.
* Granero subspace comparison:
  `NormedSpace.weakNoncompactness_image_subtype_le`,
  `NormedSpace.weakNoncompactness_le_two_mul_image_subtype`,
  `NormedSpace.weakClusterNoncompactness_image_subtype_le`,
  `NormedSpace.weakClusterNoncompactness_le_two_mul_image_subtype`.
* Granero–Hernández–Pfitzner unit-ball `{0, 1}` dichotomy and dual symmetry:
  `NormedSpace.weakNoncompactness_closedBall_eq_zero_of_reflexive`,
  `NormedSpace.weakClusterNoncompactness_closedBall_eq_zero_of_reflexive`,
  `NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive`,
  `NormedSpace.weakNoncompactness_closedBall_eq_one_of_not_reflexive`,
  `NormedSpace.weakClusterNoncompactness_closedBall_eq_zero_or_one`,
  `NormedSpace.weakNoncompactness_closedBall_eq_zero_or_one`,
  `NormedSpace.weakClusterNoncompactness_closedBall_strongDual_eq`,
  `NormedSpace.weakNoncompactness_closedBall_strongDual_eq`.

## References

* Dongyang Chen, Tomasz Kania, Yingbin Ruan, *Quantifying shrinking and boundedly complete
  bases*, arXiv:2104.06497 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Set Topology

/-! ### Set-to-Set Infimal Distance -/

namespace Metric

section InfSetDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The set-to-set infimal distance between subsets `C` and `D` of a pseudometric space, defined as
`sInf ((fun x ↦ infDist x D) '' C)`. When `C = ∅` or `D = ∅`, this evaluates to the totalized
default `0`. -/
noncomputable def infSetDist (C D : Set X) : ℝ :=
  sInf ((fun x ↦ infDist x D) '' C)

/-- Definitional unfolding of `Metric.infSetDist`. -/
theorem infSetDist_def (C D : Set X) :
    infSetDist C D = sInf ((fun x ↦ infDist x D) '' C) :=
  rfl

private lemma bddBelow_image_infDist (C D : Set X) :
    BddBelow ((fun x ↦ infDist x D) '' C) :=
  ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ infDist_nonneg⟩

/-- The set-to-set infimal distance between any two sets is nonnegative. -/
theorem infSetDist_nonneg {C D : Set X} : 0 ≤ infSetDist C D :=
  Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ infDist_nonneg

/-- The set-to-set infimal distance from the empty set vanishes. -/
@[simp]
theorem infSetDist_empty_left (D : Set X) : infSetDist ∅ D = 0 := by
  simp [infSetDist_def]

/-- Under Mathlib's totalized `infDist x ∅ = 0` convention, the set-to-set infimal distance to the
empty set vanishes. -/
@[simp]
theorem infSetDist_empty_right (C : Set X) : infSetDist C ∅ = 0 := by
  refine le_antisymm ?_ infSetDist_nonneg
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (csInf_le (bddBelow_image_infDist C ∅) ⟨x, hx, rfl⟩).trans_eq infDist_empty

/-- For `x ∈ C`, the set-to-set infimal distance `infSetDist C D` is bounded above by the
point-to-set distance `infDist x D`. -/
theorem infSetDist_le_infDist_of_mem {C D : Set X} {x : X} (hx : x ∈ C) :
    infSetDist C D ≤ infDist x D :=
  csInf_le (bddBelow_image_infDist C D) ⟨x, hx, rfl⟩

/-- For `x ∈ C` and `y ∈ D`, the set-to-set infimal distance `infSetDist C D` is at most
`dist x y`. -/
theorem infSetDist_le_dist_of_mem {C D : Set X} {x y : X} (hx : x ∈ C) (hy : y ∈ D) :
    infSetDist C D ≤ dist x y :=
  (infSetDist_le_infDist_of_mem hx).trans (infDist_le_dist_of_mem hy)

/-- Lower-bound characterization of `Metric.infSetDist` on nonempty sets: `r ≤ infSetDist C D`
holds if and only if `r ≤ dist x y` for every `x ∈ C` and `y ∈ D`. -/
theorem le_infSetDist_iff {C D : Set X} (hC : C.Nonempty) (hD : D.Nonempty) {r : ℝ} :
    r ≤ infSetDist C D ↔ ∀ x ∈ C, ∀ y ∈ D, r ≤ dist x y := by
  rw [infSetDist_def, le_csInf_iff (bddBelow_image_infDist C D) (hC.image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, le_infDist hD]

/-- For nonempty sets `C` and `D`, `infSetDist C D` equals the infimum of all pairwise distances
`dist x y` with `x ∈ C` and `y ∈ D`. -/
theorem infSetDist_eq_sInf_dist {C D : Set X} (hC : C.Nonempty) (hD : D.Nonempty) :
    infSetDist C D = sInf { d : ℝ | ∃ x ∈ C, ∃ y ∈ D, d = dist x y } := by
  set S : Set ℝ := { d : ℝ | ∃ x ∈ C, ∃ y ∈ D, d = dist x y }
  obtain ⟨x₀, hx₀⟩ := hC
  obtain ⟨y₀, hy₀⟩ := hD
  have hSne : S.Nonempty := ⟨dist x₀ y₀, x₀, hx₀, y₀, hy₀, rfl⟩
  have hSbdd : BddBelow S := ⟨0, fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg⟩
  refine le_antisymm (le_csInf hSne ?_)
    ((le_infSetDist_iff ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩).mpr fun x hx y hy ↦
      csInf_le hSbdd ⟨x, hx, y, hy, rfl⟩)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact infSetDist_le_dist_of_mem hx hy

/-- Symmetry of `Metric.infSetDist`. -/
theorem infSetDist_comm (C D : Set X) : infSetDist C D = infSetDist D C := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  rw [infSetDist_eq_sInf_dist hC hD, infSetDist_eq_sInf_dist hD hC]
  congr 1
  ext d
  exact ⟨fun ⟨x, hx, y, hy, hd⟩ ↦ ⟨y, hy, x, hx, hd.trans (dist_comm x y)⟩,
    fun ⟨y, hy, x, hx, hd⟩ ↦ ⟨x, hx, y, hy, hd.trans (dist_comm y x)⟩⟩

end InfSetDist

end Metric

/-! ### Weak-Star Bidual Closure, Cluster Points, and Measures of Weak Noncompactness -/

namespace NormedSpace

section Defs

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

variable (𝕜) in
/-- The weak-star closure in the continuous bidual `StrongDual 𝕜 (StrongDual 𝕜 X)` of the canonical
image of a subset `A ⊆ X`. -/
def weakStarClosureBidual (A : Set X) : Set (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
  { Φ | StrongDual.toWeakDual Φ ∈
    closure ((fun x ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X x)) '' A) }

variable (𝕜) in
/-- The set of weak-star cluster points in `StrongDual 𝕜 (StrongDual 𝕜 X)` of the canonical bidual
image of a sequence `u : ℕ → X` along `Filter.atTop`. -/
def weakStarClusterPtsBidual (u : ℕ → X) : Set (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
  { Φ | MapClusterPt (StrongDual.toWeakDual Φ) Filter.atTop
    (fun n ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X (u n))) }

variable (𝕜 X) in
/-- The bidual directed-Hausdorff measure of weak noncompactness `ω(A)` of a subset `A ⊆ X`,
measuring how far the weak-star closure `weakStarClosureBidual 𝕜 A` strays in bidual norm from the
canonical range `Set.range (inclusionInDoubleDual 𝕜 X)`. -/
noncomputable def weakNoncompactness (A : Set X) : ℝ :=
  Metric.directedHausdorffDist (weakStarClosureBidual 𝕜 A)
    (Set.range (inclusionInDoubleDual 𝕜 X))

variable (𝕜 X) in
/-- The sequential weak-star cluster-point measure of weak noncompactness `wk(A)` of a subset
`A ⊆ X`, defined as the supremum over sequences `u : ℕ → X` in `A` of the infimal bidual distance
from `weakStarClusterPtsBidual 𝕜 u` to `Set.range (inclusionInDoubleDual 𝕜 X)`. -/
noncomputable def weakClusterNoncompactness (A : Set X) : ℝ :=
  sSup { d : ℝ | ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧
    d = Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u)
      (Set.range (inclusionInDoubleDual 𝕜 X)) }

variable (𝕜) in
/-- Definitional unfolding of `NormedSpace.weakStarClosureBidual`. -/
theorem weakStarClosureBidual_def (A : Set X) :
    weakStarClosureBidual 𝕜 A =
      { Φ | StrongDual.toWeakDual Φ ∈
        closure ((fun x ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X x)) '' A) } :=
  rfl

variable (𝕜) in
/-- Definitional unfolding of `NormedSpace.weakStarClusterPtsBidual`. -/
theorem weakStarClusterPtsBidual_def (u : ℕ → X) :
    weakStarClusterPtsBidual 𝕜 u =
      { Φ | MapClusterPt (StrongDual.toWeakDual Φ) Filter.atTop
        (fun n ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X (u n))) } :=
  rfl

variable (𝕜 X) in
/-- Definitional unfolding of `NormedSpace.weakNoncompactness`. -/
theorem weakNoncompactness_def (A : Set X) :
    weakNoncompactness 𝕜 X A =
      Metric.directedHausdorffDist (weakStarClosureBidual 𝕜 A)
        (Set.range (inclusionInDoubleDual 𝕜 X)) :=
  rfl

variable (𝕜 X) in
/-- Definitional unfolding of `NormedSpace.weakClusterNoncompactness`. -/
theorem weakClusterNoncompactness_def (A : Set X) :
    weakClusterNoncompactness 𝕜 X A =
      sSup { d : ℝ | ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧
        d = Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u)
          (Set.range (inclusionInDoubleDual 𝕜 X)) } :=
  rfl

/-- Membership criterion for `NormedSpace.weakStarClosureBidual`. -/
@[simp, grind =]
theorem mem_weakStarClosureBidual_iff {A : Set X} {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)} :
    Φ ∈ weakStarClosureBidual 𝕜 A ↔
      StrongDual.toWeakDual Φ ∈
        closure ((fun x ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X x)) '' A) := Iff.rfl

/-- Membership criterion for `NormedSpace.weakStarClusterPtsBidual`. -/
@[simp, grind =]
theorem mem_weakStarClusterPtsBidual_iff {u : ℕ → X} {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)} :
    Φ ∈ weakStarClusterPtsBidual 𝕜 u ↔
      MapClusterPt (StrongDual.toWeakDual Φ) Filter.atTop
        (fun n ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X (u n))) := Iff.rfl

private lemma image_inclusionInDoubleDualWeak_image_toWeakSpace (A : Set X) :
    inclusionInDoubleDualWeak 𝕜 X '' (toWeakSpace 𝕜 X '' A) =
      (fun x ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X x)) '' A := by
  ext φ
  simp only [mem_image, exists_exists_and_eq_and, inclusionInDoubleDualWeak_apply,
    LinearEquiv.symm_apply_apply]

private lemma mem_weakStarClosureBidual_iff_inclusionWeak {A : Set X}
    {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)} :
    Φ ∈ weakStarClosureBidual 𝕜 A ↔
      StrongDual.toWeakDual Φ ∈
        closure (inclusionInDoubleDualWeak 𝕜 X '' (toWeakSpace 𝕜 X '' A)) := by
  rw [mem_weakStarClosureBidual_iff, image_inclusionInDoubleDualWeak_image_toWeakSpace]

private lemma mem_of_mem_weakStarClosureBidual {A : Set X}
    {S : Set (WeakDual 𝕜 (StrongDual 𝕜 X))} (hS : IsClosed S)
    (hA : ∀ x ∈ A, StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X x) ∈ S)
    {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)} (hΦ : Φ ∈ weakStarClosureBidual 𝕜 A) :
    StrongDual.toWeakDual Φ ∈ S := by
  rw [mem_weakStarClosureBidual_iff_inclusionWeak] at hΦ
  refine closure_minimal ?_ hS hΦ
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  simpa only [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply] using hA x hx

/-- The canonical bidual image of `A` is contained in `weakStarClosureBidual 𝕜 A`. -/
theorem subset_weakStarClosureBidual {A : Set X} :
    inclusionInDoubleDual 𝕜 X '' A ⊆ weakStarClosureBidual 𝕜 A := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_weakStarClosureBidual_iff_inclusionWeak]
  have hmem := subset_closure
    (mem_image_of_mem (inclusionInDoubleDualWeak 𝕜 X) (mem_image_of_mem (toWeakSpace 𝕜 X) hx))
  simpa only [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply] using hmem

/-- Monotonicity of `NormedSpace.weakStarClosureBidual` with respect to set inclusion. -/
theorem weakStarClosureBidual_mono {A₁ A₂ : Set X} (hsub : A₁ ⊆ A₂) :
    weakStarClosureBidual 𝕜 A₁ ⊆ weakStarClosureBidual 𝕜 A₂ := by
  intro Φ hΦ
  rw [mem_weakStarClosureBidual_iff_inclusionWeak] at hΦ ⊢
  exact closure_mono (image_mono (image_mono hsub)) hΦ

private lemma mem_weakStarClusterPtsBidual_iff_forall_tail {u : ℕ → X}
    {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)} :
    Φ ∈ weakStarClusterPtsBidual 𝕜 u ↔
      ∀ p : ℕ, Φ ∈ weakStarClosureBidual 𝕜 (u '' Ici p) := by
  rw [mem_weakStarClusterPtsBidual_iff, mapClusterPt_atTop_iff_forall_mem_closure]
  simp only [mem_weakStarClosureBidual_iff, image_image]

/-- Every weak-star cluster point of a sequence in `A` belongs to `weakStarClosureBidual 𝕜 A`. -/
theorem weakStarClusterPtsBidual_subset_weakStarClosureBidual {A : Set X} {u : ℕ → X}
    (hu : ∀ n, u n ∈ A) :
    weakStarClusterPtsBidual 𝕜 u ⊆ weakStarClosureBidual 𝕜 A := fun _ hΦ ↦
  weakStarClosureBidual_mono (by rintro _ ⟨n, -, rfl⟩; exact hu n)
    (mem_weakStarClusterPtsBidual_iff_forall_tail.mp hΦ 0)

/-- The weak-star bidual closure of the empty set is empty. -/
@[simp]
theorem weakStarClosureBidual_empty : weakStarClosureBidual 𝕜 (∅ : Set X) = ∅ := by ext; simp

/-- The bidual measure of weak noncompactness is always nonnegative. -/
theorem weakNoncompactness_nonneg {A : Set X} : 0 ≤ weakNoncompactness 𝕜 X A :=
  Metric.directedHausdorffDist_nonneg

/-- The sequential cluster-point measure of weak noncompactness is always nonnegative. -/
theorem weakClusterNoncompactness_nonneg {A : Set X} : 0 ≤ weakClusterNoncompactness 𝕜 X A :=
  Real.sSup_nonneg fun _ ⟨_, _, hd⟩ ↦ hd ▸ Metric.infSetDist_nonneg

variable (𝕜 X) in
/-- The bidual measure of weak noncompactness of the empty set is `0`. -/
@[simp]
theorem weakNoncompactness_empty : weakNoncompactness 𝕜 X ∅ = 0 := by
  simp [weakNoncompactness_def]

variable (𝕜 X) in
/-- The sequential cluster-point measure of weak noncompactness of the empty set is `0`. -/
@[simp]
theorem weakClusterNoncompactness_empty : weakClusterNoncompactness 𝕜 X ∅ = 0 := by
  have hempty : { d : ℝ | ∃ u : ℕ → X, (∀ n, u n ∈ (∅ : Set X)) ∧
      d = Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u)
        (Set.range (inclusionInDoubleDual 𝕜 X)) } = ∅ := by
    ext d
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun _ hu ↦ (hu 0).elim
  rw [weakClusterNoncompactness_def, hempty, Real.sSup_empty]

end Defs

section RCLikeSeminormed

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If every vector in `A` has norm at most `R`, then every functional in
`weakStarClosureBidual 𝕜 A` has operator norm at most `R`. -/
theorem norm_le_of_mem_weakStarClosureBidual {A : Set X} {R : ℝ} (hR : ∀ x ∈ A, ‖x‖ ≤ R)
    {Φ : StrongDual 𝕜 (StrongDual 𝕜 X)} (hΦ : Φ ∈ weakStarClosureBidual 𝕜 A) : ‖Φ‖ ≤ R := by
  have hmem := mem_of_mem_weakStarClosureBidual (WeakDual.isClosed_closedBall 0 R)
    (fun x hx ↦ by
      rw [mem_preimage, StrongDual.toStrongDual_toWeakDual,
        mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 X))]
      exact (double_dual_bound 𝕜 X x).trans (hR x hx)) hΦ
  exact (mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 X))).mp hmem

/-- For any bounded subset `A ⊆ X`, `weakStarClosureBidual 𝕜 A` is bounded in the bidual norm. -/
theorem isBounded_weakStarClosureBidual {A : Set X} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (weakStarClosureBidual 𝕜 A) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
  exact isBounded_iff_forall_norm_le.mpr ⟨R, fun _ hΦ ↦ norm_le_of_mem_weakStarClosureBidual hR hΦ⟩

/-- Every sequence in a bounded subset `A ⊆ X` admits at least one weak-star cluster point in the
bidual, by the Banach–Alaoglu theorem. -/
theorem nonempty_weakStarClusterPtsBidual {A : Set X} (hA : Bornology.IsBounded A)
    {u : ℕ → X} (hu : ∀ n, u n ∈ A) : (weakStarClusterPtsBidual 𝕜 u).Nonempty := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
  set K : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) R
  have hmap : Tendsto (fun n ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X (u n)))
      atTop (𝓟 K) := by
    refine tendsto_principal.mpr (Eventually.of_forall fun n ↦ ?_)
    rw [mem_preimage, StrongDual.toStrongDual_toWeakDual,
      mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 X))]
    exact (double_dual_bound 𝕜 X (u n)).trans (hR (u n) (hu n))
  obtain ⟨φ, -, hcl⟩ := (WeakDual.isCompact_closedBall 0 R).exists_mapClusterPt hmap
  refine ⟨WeakDual.toStrongDual φ, ?_⟩
  simpa only [mem_weakStarClusterPtsBidual_iff, WeakDual.toWeakDual_toStrongDual] using hcl

private lemma bddAbove_weakClusterNoncompactness_set {A : Set X} (hA : Bornology.IsBounded A) :
    BddAbove { d : ℝ | ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧
      d = Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u)
        (Set.range (inclusionInDoubleDual 𝕜 X)) } := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
  refine ⟨max R 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨Φ, hΦ⟩ := nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) hA hu
  have hΦA := weakStarClusterPtsBidual_subset_weakStarClosureBidual hu hΦ
  have h0 : (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) ∈ Set.range (inclusionInDoubleDual 𝕜 X) :=
    ⟨0, map_zero _⟩
  exact (Metric.infSetDist_le_dist_of_mem hΦ h0).trans
    ((dist_zero_right Φ).trans_le
      ((norm_le_of_mem_weakStarClosureBidual hR hΦA).trans (le_max_left R 0)))

private lemma bddAbove_image_infDist_weakStarClosureBidual {A : Set X}
    (hA : Bornology.IsBounded A) :
    BddAbove ((fun Φ ↦ Metric.infDist Φ (Set.range (inclusionInDoubleDual 𝕜 X))) ''
      weakStarClosureBidual 𝕜 A) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
  refine ⟨max R 0, ?_⟩
  rintro _ ⟨Φ, hΦ, rfl⟩
  have h0 : (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) ∈ Set.range (inclusionInDoubleDual 𝕜 X) :=
    ⟨0, map_zero _⟩
  exact (Metric.infDist_le_dist_of_mem h0).trans
    ((dist_zero_right Φ).trans_le
      ((norm_le_of_mem_weakStarClosureBidual hR hΦ).trans (le_max_left R 0)))

/-- Monotonicity of `NormedSpace.weakNoncompactness` on bounded sets. -/
theorem weakNoncompactness_mono {A₁ A₂ : Set X} (hsub : A₁ ⊆ A₂) (hA₂ : Bornology.IsBounded A₂) :
    weakNoncompactness 𝕜 X A₁ ≤ weakNoncompactness 𝕜 X A₂ :=
  Metric.directedHausdorffDist_mono_left (isBounded_weakStarClosureBidual hA₂)
    (weakStarClosureBidual_mono hsub)

/-- Monotonicity of `NormedSpace.weakClusterNoncompactness` on bounded sets. -/
theorem weakClusterNoncompactness_mono {A₁ A₂ : Set X} (hsub : A₁ ⊆ A₂)
    (hA₂ : Bornology.IsBounded A₂) :
    weakClusterNoncompactness 𝕜 X A₁ ≤ weakClusterNoncompactness 𝕜 X A₂ := by
  rcases A₁.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa only [weakClusterNoncompactness_empty] using
      weakClusterNoncompactness_nonneg (𝕜 := 𝕜) (A := A₂)
  · rw [weakClusterNoncompactness_def, weakClusterNoncompactness_def]
    refine csSup_le_csSup (bddAbove_weakClusterNoncompactness_set hA₂)
      ⟨_, fun _ ↦ x₀, fun _ ↦ hx₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, fun n ↦ hsub (hu n), rfl⟩

/-- **Goldstine's theorem** in `weakStarClosureBidual` form: the weak-star bidual closure of any
closed ball `closedBall x r` is the closed ball of radius `r` around `inclusionInDoubleDual 𝕜 X x`
in `StrongDual 𝕜 (StrongDual 𝕜 X)`. -/
theorem weakStarClosureBidual_closedBall (x : X) (r : ℝ) :
    weakStarClosureBidual 𝕜 (Metric.closedBall x r) =
      Metric.closedBall (inclusionInDoubleDual 𝕜 X x) r := by
  ext Φ
  rw [mem_weakStarClosureBidual_iff_inclusionWeak,
    closure_image_inclusionInDoubleDualWeak_closedBall]
  simp only [mem_preimage, StrongDual.toStrongDual_toWeakDual]

variable (𝕜 X) in
/-- **Goldstine's theorem** for the closed unit ball: `weakStarClosureBidual` maps the closed unit
ball of `X` onto the closed unit ball of `StrongDual 𝕜 (StrongDual 𝕜 X)`. -/
theorem weakStarClosureBidual_closedBall_zero_one :
    weakStarClosureBidual 𝕜 (Metric.closedBall (0 : X) 1) = Metric.closedBall 0 1 := by
  simpa only [map_zero] using weakStarClosureBidual_closedBall (𝕜 := 𝕜) (0 : X) 1

variable (𝕜 X) in
/-- On the closed unit ball of `X`, `weakNoncompactness` equals the directed Hausdorff distance
from the bidual closed unit ball to `Set.range (inclusionInDoubleDual 𝕜 X)`. -/
theorem weakNoncompactness_closedBall_zero_one_eq :
    weakNoncompactness 𝕜 X (Metric.closedBall 0 1) =
      Metric.directedHausdorffDist (Metric.closedBall 0 1)
        (Set.range (inclusionInDoubleDual 𝕜 X)) := by
  rw [weakNoncompactness_def, weakStarClosureBidual_closedBall_zero_one]

variable (𝕜 X) in
/-- The bidual measure of weak noncompactness of the closed unit ball is at most `1`. -/
theorem weakNoncompactness_closedBall_zero_one_le_one :
    weakNoncompactness 𝕜 X (Metric.closedBall 0 1) ≤ 1 := by
  rw [weakNoncompactness_closedBall_zero_one_eq, Metric.directedHausdorffDist_def]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  have h0 : (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) ∈ Set.range (inclusionInDoubleDual 𝕜 X) :=
    ⟨0, map_zero _⟩
  exact (Metric.infDist_le_dist_of_mem h0).trans
    ((dist_zero_right Φ).trans_le
      ((mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 X))).mp hΦ))

variable (𝕜 X) in
/-- The sequential cluster-point measure of weak noncompactness of the closed unit ball is at most
`1`. -/
theorem weakClusterNoncompactness_closedBall_zero_one_le_one :
    weakClusterNoncompactness 𝕜 X (Metric.closedBall 0 1) ≤ 1 := by
  rw [weakClusterNoncompactness_def]
  refine csSup_le ⟨_, fun _ ↦ 0, fun _ ↦ Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨Φ, hΦ⟩ := nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) Metric.isBounded_closedBall hu
  have hΦ_ball : Φ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 := by
    rw [← weakStarClosureBidual_closedBall_zero_one]
    exact weakStarClusterPtsBidual_subset_weakStarClosureBidual hu hΦ
  have h0 : (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) ∈ Set.range (inclusionInDoubleDual 𝕜 X) :=
    ⟨0, map_zero _⟩
  exact (Metric.infSetDist_le_dist_of_mem hΦ h0).trans
    ((dist_zero_right Φ).trans_le
      ((mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 X))).mp hΦ_ball))

end RCLikeSeminormed

/-! ### Angosto–Cascales Two-Sided Comparison and Relative Weak Compactness -/

section AngostoCascales

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Angosto–Cascales lower inequality**: for every bounded subset `A` of a real or complex normed
space `X`, `weakClusterNoncompactness 𝕜 X A ≤ weakNoncompactness 𝕜 X A`. -/
theorem weakClusterNoncompactness_le_weakNoncompactness {A : Set X} (hA : Bornology.IsBounded A) :
    weakClusterNoncompactness 𝕜 X A ≤ weakNoncompactness 𝕜 X A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  rw [weakClusterNoncompactness_def, weakNoncompactness_def, Metric.directedHausdorffDist_def]
  refine csSup_le ⟨_, fun _ ↦ x₀, fun _ ↦ hx₀, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨Φ, hΦ⟩ := nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) hA hu
  have hΦA := weakStarClusterPtsBidual_subset_weakStarClosureBidual hu hΦ
  exact (Metric.infSetDist_le_infDist_of_mem hΦ).trans
    (le_csSup (bddAbove_image_infDist_weakStarClosureBidual hA) ⟨Φ, hΦA, rfl⟩)

private lemma eval_eq_of_mapClusterPt_bidual {u : ℕ → X} {Ψ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hΨ : Ψ ∈ weakStarClusterPtsBidual 𝕜 u) {f : StrongDual 𝕜 X} {z : 𝕜}
    (hlim : Tendsto (fun n ↦ f (u n)) atTop (𝓝 z)) : Ψ f = z := by
  have hcl : MapClusterPt (Ψ f) atTop (fun n ↦ f (u n)) :=
    hΨ.continuousAt_comp (WeakDual.continuous_eval continuous_id f).continuousAt
  exact eq_of_nhds_neBot (ClusterPt.mono hcl hlim)

private lemma infDist_subspace_le_norm_sub_of_annihilate (S : Submodule 𝕜 X)
    (Ψ : StrongDual 𝕜 (StrongDual 𝕜 X))
    (hann : ∀ g : StrongDual 𝕜 X, (∀ y ∈ S, g y = 0) → ‖g‖ ≤ 1 → Ψ g = 0) (x : X) :
    Metric.infDist x (S : Set X) ≤ ‖Ψ - inclusionInDoubleDual 𝕜 X x‖ := by
  obtain ⟨g, hgS, hgnorm, hgx⟩ := Submodule.exists_dual_eq_infDist S x
  have hΨg : Ψ g = 0 := hann g hgS hgnorm
  have heval : ‖(Ψ - inclusionInDoubleDual 𝕜 X x) g‖ = Metric.infDist x (S : Set X) := by
    rw [sub_apply, hΨg, dual_def, hgx, zero_sub, norm_neg, RCLike.norm_ofReal,
      abs_of_nonneg Metric.infDist_nonneg]
  exact heval ▸ (Ψ - inclusionInDoubleDual 𝕜 X x).unit_le_opNorm g hgnorm

private lemma le_two_mul_norm_sub_of_subspace_bound (S : Submodule 𝕜 X)
    (Ψ : StrongDual 𝕜 (StrongDual 𝕜 X)) {c K : ℝ} (hK : 0 < K)
    (hS : ∀ y ∈ S, c ≤ K * ‖Ψ - inclusionInDoubleDual 𝕜 X y‖)
    (hann : ∀ g : StrongDual 𝕜 X, (∀ y ∈ S, g y = 0) → ‖g‖ ≤ 1 → Ψ g = 0) (x : X) :
    c ≤ 2 * K * ‖Ψ - inclusionInDoubleDual 𝕜 X x‖ := by
  let J := inclusionInDoubleDual 𝕜 X
  have hdistS : Metric.infDist x (S : Set X) ≤ ‖Ψ - J x‖ :=
    infDist_subspace_le_norm_sub_of_annihilate S Ψ hann x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hη : 0 < ε / K := div_pos hε hK
  obtain ⟨y, hyS, hxy⟩ := (Metric.infDist_lt_iff ⟨0, S.zero_mem⟩).mp
    (lt_add_of_pos_right (Metric.infDist x (S : Set X)) hη)
  rw [dist_eq_norm] at hxy
  have htri : ‖Ψ - J y‖ ≤ 2 * ‖Ψ - J x‖ + ε / K := by
    have hdecomp : Ψ - J y = (Ψ - J x) + J (x - y) := by rw [map_sub]; abel
    calc
      ‖Ψ - J y‖ = ‖(Ψ - J x) + J (x - y)‖ := by rw [hdecomp]
      _ ≤ ‖Ψ - J x‖ + ‖J (x - y)‖ := norm_add_le _ _
      _ ≤ ‖Ψ - J x‖ + ‖x - y‖ := by gcongr; exact double_dual_bound 𝕜 X (x - y)
      _ ≤ ‖Ψ - J x‖ + (Metric.infDist x (S : Set X) + ε / K) := by gcongr
      _ ≤ 2 * ‖Ψ - J x‖ + ε / K := by linarith
  calc
    c ≤ K * ‖Ψ - J y‖ := hS y hyS
    _ ≤ K * (2 * ‖Ψ - J x‖ + ε / K) := mul_le_mul_of_nonneg_left htri hK.le
    _ = 2 * K * ‖Ψ - J x‖ + ε := by
      have hne : K ≠ 0 := hK.ne'
      field_simp [hne]

private lemma le_two_mul_one_add_mul_weakClusterNoncompactness {A : Set X}
    (hA : Bornology.IsBounded A) {c : ℝ} (hc₀ : 0 < c) (hc : c < weakNoncompactness 𝕜 X A)
    {δ : ℝ} (hδ : 0 < δ) :
    c ≤ 2 * (1 + δ) * weakClusterNoncompactness 𝕜 X A := by
  classical
  let J := inclusionInDoubleDual 𝕜 X
  have hCne : (weakStarClosureBidual 𝕜 A).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [weakNoncompactness_def, hempty, Metric.directedHausdorffDist_empty_left] at hc
    linarith
  rw [weakNoncompactness_def, Metric.directedHausdorffDist_def] at hc
  obtain ⟨_, ⟨Φ, hΦ, rfl⟩, hcΦ⟩ :=
    (lt_csSup_iff (bddAbove_image_infDist_weakStarClosureBidual hA) (hCne.image _)).mp hc
  dsimp only at hcΦ
  let φ : WeakDual 𝕜 (StrongDual 𝕜 X) := StrongDual.toWeakDual Φ
  have hφ : φ ∈ closure ((fun x ↦ StrongDual.toWeakDual (J x)) '' A) := hΦ
  let M (s : Finset X) : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    Submodule.span 𝕜 (insert Φ (J '' (s : Set X)))
  have hfinite (s : Finset X) : FiniteDimensional 𝕜 (M s) :=
    FiniteDimensional.span_of_finite 𝕜 ((s.finite_toSet.image J).insert Φ)
  have hnorming (s : Finset X) : ∃ t : Finset (StrongDual 𝕜 X),
      (∀ f ∈ t, ‖f‖ ≤ 1) ∧ ∀ χ ∈ M s, ∃ f ∈ t, ‖χ‖ ≤ (1 + δ) * ‖χ f‖ := by
    let := hfinite s
    exact Submodule.exists_finset_norming (E := StrongDual 𝕜 X) (F := 𝕜) (M s) (by linarith)
  choose t ht hnorm using hnorming
  have happ (n : ℕ) (p : Finset X × Finset (StrongDual 𝕜 X)) :
      ∃ x ∈ A, ∀ f ∈ p.2 ∪ t p.1, ‖f x - Φ f‖ < 1 / ((n : ℝ) + 1) := by
    let U : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
      ⋂ f ∈ p.2 ∪ t p.1, { ψ | ‖ψ f - φ f‖ < 1 / ((n : ℝ) + 1) }
    have hU : IsOpen U := isOpen_biInter_finset fun f _ ↦
      isOpen_lt ((WeakDual.continuous_eval continuous_id f).sub continuous_const).norm
        continuous_const
    have hφU : φ ∈ U := by
      simp only [U, mem_iInter, mem_ofPred_eq, sub_self, norm_zero]
      intro _ _
      positivity
    obtain ⟨_, ⟨hxU, ⟨x, hx, rfl⟩⟩⟩ := mem_closure_iff.mp hφ U hU hφU
    refine ⟨x, hx, ?_⟩
    simpa only [U, mem_iInter, mem_ofPred_eq, φ, J, StrongDual.toWeakDual_apply, dual_def]
      using hxU
  choose a ha happly using happ
  let p : ℕ → Finset X × Finset (StrongDual 𝕜 X) :=
    Nat.rec (∅, ∅) (fun n q ↦ (insert (a n q) q.1, q.2 ∪ t q.1))
  let u (n : ℕ) : X := a n (p n)
  have hu (n : ℕ) : u n ∈ A := ha n (p n)
  have hp (n : ℕ) : p (n + 1) = (insert (u n) (p n).1, (p n).2 ∪ t (p n).1) := rfl
  have hmono₁ : Monotone (fun n ↦ (p n).1) := monotone_nat_of_le_succ fun n ↦ by
    rw [hp]; exact Finset.subset_insert _ _
  have hmono₂ : Monotone (fun n ↦ (p n).2) := monotone_nat_of_le_succ fun n ↦ by
    rw [hp]; exact Finset.subset_union_left
  let Y : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  have huY (n : ℕ) : u n ∈ Y :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))
  have hMmono : Monotone (fun n ↦ M (p n).1) := fun i j hij ↦
    Submodule.span_mono (insert_subset_insert (image_mono (hmono₁ hij)))
  let L : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    (⨆ n, M (p n).1).topologicalClosure
  have hΦL : Φ ∈ L := Submodule.le_topologicalClosure _
    ((le_iSup (fun n ↦ M (p n).1) 0) (Submodule.subset_span (mem_insert _ _)))
  have hJuL (n : ℕ) : J (u n) ∈ L := Submodule.le_topologicalClosure _
    ((le_iSup (fun n ↦ M (p n).1) (n + 1))
      (Submodule.subset_span (mem_insert_of_mem _ ⟨u n, by simp [hp], rfl⟩)))
  have hJYL {y : X} (hy : y ∈ Y) : J y ∈ L := by
    let N : Submodule 𝕜 X := L.comap J.toLinearMap
    have hNclosed : IsClosed (N : Set X) :=
      (⨆ n, M (p n).1).isClosed_topologicalClosure.preimage J.continuous
    have hspan : Submodule.span 𝕜 (Set.range u) ≤ N :=
      Submodule.span_le.mpr (range_subset_iff.mpr hJuL)
    exact (Submodule.span 𝕜 (Set.range u)).topologicalClosure_minimal hspan hNclosed hy
  have hcluster_bound : ∀ Ψ ∈ weakStarClusterPtsBidual 𝕜 u, ∀ x : X,
      c / (2 * (1 + δ)) ≤ dist Ψ (J x) := by
    intro Ψ hΨ x
    have heval (n : ℕ) (f : StrongDual 𝕜 X) (hf : f ∈ t (p n).1) : Ψ f = Φ f := by
      have happrox : Tendsto (fun m ↦ f (u m) - Φ f) atTop (𝓝 0) := by
        apply squeeze_zero_norm' _ tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [eventually_ge_atTop (n + 1)] with m hm
        have hf' : f ∈ (p m).2 := hmono₂ hm
          (by simpa only [hp] using Finset.mem_union_right (p n).2 hf)
        exact (happly m (p m) f (Finset.mem_union_left _ hf')).le
      have hlim : Tendsto (fun m ↦ f (u m)) atTop (𝓝 (Φ f)) := by
        have hadd := (happrox.add_const (Φ f)).congr fun m ↦ sub_add_cancel (f (u m)) (Φ f)
        rwa [zero_add] at hadd
      exact eval_eq_of_mapClusterPt_bidual hΨ hlim
    have hL_norm : ∀ χ ∈ L, ‖χ‖ ≤ (1 + δ) * ‖χ - (Φ - Ψ)‖ := by
      refine closure_minimal ?_ (isClosed_le continuous_norm
        (continuous_const.mul (continuous_id.sub continuous_const).norm))
      intro χ hχ
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hMmono.directed_le).mp hχ
      obtain ⟨f, hf, hχf⟩ := hnorm (p n).1 χ hn
      have hzero : (Φ - Ψ) f = 0 := by simp [heval n f hf]
      calc
        ‖χ‖ ≤ (1 + δ) * ‖χ f‖ := hχf
        _ = (1 + δ) * ‖(χ - (Φ - Ψ)) f‖ := by simp [hzero]
        _ ≤ (1 + δ) * ‖χ - (Φ - Ψ)‖ :=
          mul_le_mul_of_nonneg_left ((χ - (Φ - Ψ)).unit_le_opNorm f (ht (p n).1 f hf))
            (by positivity)
    have hy_bound : ∀ y ∈ Y, c ≤ (1 + δ) * ‖Ψ - J y‖ := fun y hy ↦ by
      have hc_le : c ≤ ‖Φ - J y‖ := by
        rw [← dist_eq_norm]
        exact hcΦ.le.trans (Metric.infDist_le_dist_of_mem ⟨y, rfl⟩)
      have hsub_eq : (Φ - J y) - (Φ - Ψ) = Ψ - J y := by abel
      exact hc_le.trans (hsub_eq ▸ hL_norm (Φ - J y) (L.sub_mem hΦL (hJYL hy)))
    have hann : ∀ g : StrongDual 𝕜 X, (∀ y ∈ Y, g y = 0) → ‖g‖ ≤ 1 → Ψ g = 0 := fun g hgY _ ↦ by
      have hgu : (fun m ↦ g (u m)) = fun _ ↦ (0 : 𝕜) := funext fun m ↦ hgY (u m) (huY m)
      exact eval_eq_of_mapClusterPt_bidual hΨ (hgu ▸ tendsto_const_nhds)
    have htot_x := le_two_mul_norm_sub_of_subspace_bound Y Ψ (by positivity) hy_bound hann x
    rw [dist_eq_norm, div_le_iff₀ (by positivity)]
    linarith
  have hinf_le : c / (2 * (1 + δ)) ≤
      Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u) (Set.range J) := by
    refine (Metric.le_infSetDist_iff (nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) hA hu)
      (range_nonempty J)).mpr ?_
    rintro Ψ hΨ _ ⟨x, rfl⟩
    exact hcluster_bound Ψ hΨ x
  have hsup_le : Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u) (Set.range J) ≤
      weakClusterNoncompactness 𝕜 X A := by
    rw [weakClusterNoncompactness_def]
    exact le_csSup (bddAbove_weakClusterNoncompactness_set hA) ⟨u, hu, rfl⟩
  have htot := (div_le_iff₀ (by positivity)).mp (hinf_le.trans hsup_le)
  linarith

/-- **Angosto–Cascales upper inequality**: for every bounded subset `A` of a real or complex normed
space `X`, `weakNoncompactness 𝕜 X A ≤ 2 * weakClusterNoncompactness 𝕜 X A`. -/
theorem weakNoncompactness_le_two_mul_weakClusterNoncompactness {A : Set X}
    (hA : Bornology.IsBounded A) :
    weakNoncompactness 𝕜 X A ≤ 2 * weakClusterNoncompactness 𝕜 X A := by
  let W := weakClusterNoncompactness 𝕜 X A
  let ω := weakNoncompactness 𝕜 X A
  change ω ≤ 2 * W
  have hW_nonneg : 0 ≤ W := weakClusterNoncompactness_nonneg
  by_contra hlt
  push Not at hlt
  let c := (ω + 2 * W) / 2
  have hc₀ : 0 < c := by dsimp only [c]; linarith
  have hc : c < ω := by dsimp only [c]; linarith
  have hc_le : c ≤ 2 * W := by
    rcases hW_nonneg.eq_or_lt with hW0 | hWpos
    · have h1 : c ≤ 2 * (1 + 1) * W :=
        le_two_mul_one_add_mul_weakClusterNoncompactness hA hc₀ hc zero_lt_one
      linarith
    · refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have hδ : 0 < η / (2 * W) := div_pos hη (by positivity)
      have h1 : c ≤ 2 * (1 + η / (2 * W)) * W :=
        le_two_mul_one_add_mul_weakClusterNoncompactness hA hc₀ hc hδ
      have h2 : 2 * (1 + η / (2 * W)) * W = 2 * W + η := by
        have hne : 2 * W ≠ 0 := by positivity
        field_simp [hne]
      linarith
  dsimp only [c] at hc_le
  linarith

/-- In a Banach space over `ℝ` or `ℂ`, a bounded set `A` has `weakNoncompactness 𝕜 X A = 0` if and
only if `A` is relatively weakly compact, i.e., `closure (toWeakSpace 𝕜 X '' A)` is compact. -/
theorem weakNoncompactness_eq_zero_iff [CompleteSpace X] {A : Set X}
    (hA : Bornology.IsBounded A) :
    weakNoncompactness 𝕜 X A = 0 ↔ IsCompact (closure (toWeakSpace 𝕜 X '' A)) := by
  let J := inclusionInDoubleDual 𝕜 X
  have hrange_closed : IsClosed (Set.range J) :=
    (inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.isComplete_range.isClosed
  have hzero_iff_sub : weakNoncompactness 𝕜 X A = 0 ↔ weakStarClosureBidual 𝕜 A ⊆ Set.range J := by
    constructor
    · intro h0 Φ hΦ
      rw [hrange_closed.mem_iff_infDist_zero (range_nonempty J)]
      refine le_antisymm ?_ Metric.infDist_nonneg
      rw [weakNoncompactness_def, Metric.directedHausdorffDist_def] at h0
      exact (le_csSup (bddAbove_image_infDist_weakStarClosureBidual hA) ⟨Φ, hΦ, rfl⟩).trans h0.le
    · intro hsub
      refine le_antisymm ?_ weakNoncompactness_nonneg
      rcases (weakStarClosureBidual 𝕜 A).eq_empty_or_nonempty with hempty | hne
      · simp [weakNoncompactness_def, hempty]
      · rw [weakNoncompactness_def, Metric.directedHausdorffDist_def]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨Φ, hΦ, rfl⟩
        exact (Metric.infDist_zero_of_mem (hsub hΦ)).le
  rw [hzero_iff_sub]
  constructor
  · intro hsub
    refine NormedSpace.isCompact_closure_of_isBounded 𝕜 X (toWeakSpace 𝕜 X '' A) ?_ ?_
    · simpa only [preimage_image_eq _ (toWeakSpace 𝕜 X).injective] using hA
    · intro φ hφ
      rw [image_inclusionInDoubleDualWeak_image_toWeakSpace] at hφ
      have hΦ : WeakDual.toStrongDual φ ∈ weakStarClosureBidual 𝕜 A := by
        simpa only [mem_weakStarClosureBidual_iff, WeakDual.toWeakDual_toStrongDual] using hφ
      have hrange : StrongDual.toWeakDual (WeakDual.toStrongDual φ) ∈
          Set.range (inclusionInDoubleDualWeak 𝕜 X) :=
        (toWeakDual_mem_range_inclusionInDoubleDualWeak_iff 𝕜 X _).mpr (hsub hΦ)
      simpa only [WeakDual.toWeakDual_toStrongDual] using hrange
  · intro hcpt Φ hΦ
    have himg_cpt : IsCompact (inclusionInDoubleDualWeak 𝕜 X '' closure (toWeakSpace 𝕜 X '' A)) :=
      hcpt.image (inclusionInDoubleDualWeak 𝕜 X).continuous
    have hmem := mem_of_mem_weakStarClosureBidual himg_cpt.isClosed
      (fun x hx ↦ by
        refine ⟨toWeakSpace 𝕜 X x, subset_closure (mem_image_of_mem _ hx), ?_⟩
        simp [inclusionInDoubleDualWeak_apply]) hΦ
    obtain ⟨w, -, hw⟩ := hmem
    exact (toWeakDual_mem_range_inclusionInDoubleDualWeak_iff 𝕜 X Φ).mp ⟨w, hw⟩

/-- In a Banach space over `ℝ` or `ℂ`, a bounded set `A` has `weakClusterNoncompactness 𝕜 X A = 0`
if and only if `closure (toWeakSpace 𝕜 X '' A)` is compact. -/
theorem weakClusterNoncompactness_eq_zero_iff [CompleteSpace X] {A : Set X}
    (hA : Bornology.IsBounded A) :
    weakClusterNoncompactness 𝕜 X A = 0 ↔ IsCompact (closure (toWeakSpace 𝕜 X '' A)) := by
  rw [← weakNoncompactness_eq_zero_iff (𝕜 := 𝕜) hA]
  have h₁ := weakClusterNoncompactness_le_weakNoncompactness (𝕜 := 𝕜) hA
  have h₂ := weakNoncompactness_le_two_mul_weakClusterNoncompactness (𝕜 := 𝕜) hA
  have h₃ : 0 ≤ weakNoncompactness 𝕜 X A := weakNoncompactness_nonneg
  have h₄ : 0 ≤ weakClusterNoncompactness 𝕜 X A := weakClusterNoncompactness_nonneg
  constructor <;> intro h <;> linarith

end AngostoCascales

/-! ### Granero Subspace Comparison -/

section GraneroSubspace

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private noncomputable def subtypeBidualMap (Y : Submodule 𝕜 X) :
    StrongDual 𝕜 (StrongDual 𝕜 Y) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 Y.subtypeL)

private lemma subtypeBidualMap_apply (Y : Submodule 𝕜 X) (ψ : StrongDual 𝕜 (StrongDual 𝕜 Y))
    (f : StrongDual 𝕜 X) :
    subtypeBidualMap Y ψ f = ψ (f.comp Y.subtypeL) :=
  rfl

private lemma subtypeBidualMap_inclusionInDoubleDual (Y : Submodule 𝕜 X) (y : Y) :
    subtypeBidualMap Y (inclusionInDoubleDual 𝕜 Y y) = inclusionInDoubleDual 𝕜 X (y : X) := by
  ext f
  rfl

private lemma norm_subtypeBidualMap (Y : Submodule 𝕜 X) (ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    ‖subtypeBidualMap Y ψ‖ = ‖ψ‖ := by
  refine le_antisymm ?_ ?_
  · refine (subtypeBidualMap Y ψ).opNorm_le_bound (norm_nonneg ψ) fun f ↦ ?_
    calc
      ‖subtypeBidualMap Y ψ f‖ = ‖ψ (f.comp Y.subtypeL)‖ := rfl
      _ ≤ ‖ψ‖ * ‖f.comp Y.subtypeL‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * (‖f‖ * ‖Y.subtypeL‖) :=
        mul_le_mul_of_nonneg_left (f.opNorm_comp_le _) (norm_nonneg ψ)
      _ ≤ ‖ψ‖ * (‖f‖ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left Y.norm_subtypeL_le (norm_nonneg f)) (norm_nonneg ψ)
      _ = ‖ψ‖ * ‖f‖ := by ring
  · refine ψ.opNorm_le_bound (norm_nonneg (subtypeBidualMap Y ψ)) fun g ↦ ?_
    obtain ⟨f, hf, hnorm⟩ := exists_extension_norm_eq Y g
    have hcomp : f.comp Y.subtypeL = g := ContinuousLinearMap.ext hf
    calc
      ‖ψ g‖ = ‖subtypeBidualMap Y ψ f‖ := by rw [subtypeBidualMap_apply, hcomp]
      _ ≤ ‖subtypeBidualMap Y ψ‖ * ‖f‖ := (subtypeBidualMap Y ψ).le_opNorm f
      _ = ‖subtypeBidualMap Y ψ‖ * ‖g‖ := by rw [hnorm]

private lemma isometry_subtypeBidualMap (Y : Submodule 𝕜 X) : Isometry (subtypeBidualMap Y) :=
  AddMonoidHomClass.isometry_of_norm (subtypeBidualMap Y) (norm_subtypeBidualMap Y)

private lemma injective_subtypeBidualMap (Y : Submodule 𝕜 X) :
    Function.Injective (subtypeBidualMap Y) :=
  (isometry_subtypeBidualMap Y).injective

private lemma weakStarClosureBidual_image_subtype {Y : Submodule 𝕜 X} {A : Set Y}
    (hA : Bornology.IsBounded A) :
    weakStarClosureBidual 𝕜 (((↑) : Y → X) '' A) =
      subtypeBidualMap Y '' weakStarClosureBidual 𝕜 A := by
  set ιw : WeakDual 𝕜 (StrongDual 𝕜 Y) → WeakDual 𝕜 (StrongDual 𝕜 X) :=
    fun φ ↦ StrongDual.toWeakDual (subtypeBidualMap Y (WeakDual.toStrongDual φ))
  have hcont : Continuous ιw :=
    WeakDual.continuous_precomp (ContinuousLinearMap.precomp 𝕜 Y.subtypeL)
  set SY : Set (WeakDual 𝕜 (StrongDual 𝕜 Y)) :=
    (fun y ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 Y y)) '' A
  set SX : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    (fun x ↦ StrongDual.toWeakDual (inclusionInDoubleDual 𝕜 X x)) '' (((↑) : Y → X) '' A)
  have hιSY : ιw '' SY = SX := by
    ext φ
    simp only [SY, SX, ιw, mem_image, exists_exists_and_eq_and, StrongDual.toStrongDual_toWeakDual,
      subtypeBidualMap_inclusionInDoubleDual]
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
  have hSY_KY : SY ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 Y)) R := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_preimage, StrongDual.toStrongDual_toWeakDual,
      mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 Y))]
    exact (double_dual_bound 𝕜 Y y).trans (hR y hy)
  have hcl_cpt : IsCompact (closure SY) :=
    (WeakDual.isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
      (closure_minimal hSY_KY (WeakDual.isClosed_closedBall 0 R))
  have hcl_eq : closure SX = ιw '' closure SY := by
    rw [← hιSY]
    exact subset_antisymm
      (closure_minimal (image_mono subset_closure) (hcl_cpt.image hcont).isClosed)
      (image_closure_subset_closure_image hcont)
  ext Φ
  constructor
  · intro hΦ
    change StrongDual.toWeakDual Φ ∈ closure SX at hΦ
    rw [hcl_eq] at hΦ
    obtain ⟨φ, hφ, hφΦ⟩ := hΦ
    refine ⟨WeakDual.toStrongDual φ, ?_, StrongDual.toWeakDual.injective hφΦ⟩
    simpa only [mem_weakStarClosureBidual_iff, WeakDual.toWeakDual_toStrongDual] using hφ
  · rintro ⟨ψ, hψ, rfl⟩
    change StrongDual.toWeakDual (subtypeBidualMap Y ψ) ∈ closure SX
    rw [hcl_eq]
    exact ⟨StrongDual.toWeakDual ψ, hψ, by simp [ιw]⟩

private lemma weakStarClusterPtsBidual_comp_subtype {Y : Submodule 𝕜 X} {A : Set Y}
    (hA : Bornology.IsBounded A) {u : ℕ → Y} (hu : ∀ n, u n ∈ A) :
    weakStarClusterPtsBidual 𝕜 (fun n ↦ (u n : X)) =
      subtypeBidualMap Y '' weakStarClusterPtsBidual 𝕜 u := by
  have htail_eq (p : ℕ) :
      weakStarClosureBidual 𝕜 ((fun n ↦ (u n : X)) '' Ici p) =
        subtypeBidualMap Y '' weakStarClosureBidual 𝕜 (u '' Ici p) := by
    have himg : ((fun n ↦ (u n : X)) '' Ici p) = (((↑) : Y → X) '' (u '' Ici p)) :=
      (image_image _ _ _).symm
    have hb : Bornology.IsBounded (u '' Ici p) := by
      refine hA.subset ?_
      rintro _ ⟨n, -, rfl⟩
      exact hu n
    rw [himg, weakStarClosureBidual_image_subtype hb]
  ext Φ
  rw [mem_weakStarClusterPtsBidual_iff_forall_tail]
  constructor
  · intro hΦ
    have h0 := hΦ 0
    rw [htail_eq 0] at h0
    obtain ⟨ψ, -, rfl⟩ := h0
    refine ⟨ψ, mem_weakStarClusterPtsBidual_iff_forall_tail.mpr fun p ↦ ?_, rfl⟩
    have hp := hΦ p
    rw [htail_eq p] at hp
    exact (injective_subtypeBidualMap Y).mem_set_image.mp hp
  · rintro ⟨ψ, hψ, rfl⟩ p
    rw [htail_eq p]
    exact mem_image_of_mem _ (mem_weakStarClusterPtsBidual_iff_forall_tail.mp hψ p)

private lemma infDist_subtypeBidualMap_le (Y : Submodule 𝕜 X)
    (ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    Metric.infDist (subtypeBidualMap Y ψ) (Set.range (inclusionInDoubleDual 𝕜 X)) ≤
      Metric.infDist ψ (Set.range (inclusionInDoubleDual 𝕜 Y)) := by
  refine (Metric.le_infDist (range_nonempty _)).mpr ?_
  rintro _ ⟨y, rfl⟩
  calc
    Metric.infDist (subtypeBidualMap Y ψ) (Set.range (inclusionInDoubleDual 𝕜 X))
      ≤ dist (subtypeBidualMap Y ψ) (inclusionInDoubleDual 𝕜 X (y : X)) :=
        Metric.infDist_le_dist_of_mem ⟨(y : X), rfl⟩
    _ = dist (subtypeBidualMap Y ψ) (subtypeBidualMap Y (inclusionInDoubleDual 𝕜 Y y)) := by
        rw [subtypeBidualMap_inclusionInDoubleDual]
    _ = dist ψ (inclusionInDoubleDual 𝕜 Y y) := (isometry_subtypeBidualMap Y).dist_eq _ _

private lemma infDist_le_two_mul_infDist_subtypeBidualMap (Y : Submodule 𝕜 X)
    (ψ : StrongDual 𝕜 (StrongDual 𝕜 Y)) :
    Metric.infDist ψ (Set.range (inclusionInDoubleDual 𝕜 Y)) ≤
      2 * Metric.infDist (subtypeBidualMap Y ψ) (Set.range (inclusionInDoubleDual 𝕜 X)) := by
  have hann : ∀ g : StrongDual 𝕜 X, (∀ y ∈ Y, g y = 0) → ‖g‖ ≤ 1 →
      subtypeBidualMap Y ψ g = 0 := fun g hgY _ ↦ by
    have hzero : g.comp Y.subtypeL = 0 := ContinuousLinearMap.ext fun y ↦ hgY y y.property
    rw [subtypeBidualMap_apply, hzero, map_zero]
  have hY_bound : ∀ y₀ ∈ Y, Metric.infDist ψ (Set.range (inclusionInDoubleDual 𝕜 Y)) ≤
      1 * ‖subtypeBidualMap Y ψ - inclusionInDoubleDual 𝕜 X y₀‖ := fun y₀ hy₀ ↦ by
    let y : Y := ⟨y₀, hy₀⟩
    rw [one_mul, ← dist_eq_norm, ← subtypeBidualMap_inclusionInDoubleDual Y y,
      (isometry_subtypeBidualMap Y).dist_eq]
    exact Metric.infDist_le_dist_of_mem ⟨y, rfl⟩
  have hle : Metric.infDist ψ (Set.range (inclusionInDoubleDual 𝕜 Y)) / 2 ≤
      Metric.infDist (subtypeBidualMap Y ψ) (Set.range (inclusionInDoubleDual 𝕜 X)) := by
    refine (Metric.le_infDist (range_nonempty _)).mpr ?_
    rintro _ ⟨x, rfl⟩
    have hpt := le_two_mul_norm_sub_of_subspace_bound Y (subtypeBidualMap Y ψ) zero_lt_one
      hY_bound hann x
    rw [dist_eq_norm, div_le_iff₀ two_pos]
    linarith
  linarith

/-- **Granero subspace lower inequality (`ω`)**: for any subspace `Y` of a real or complex normed
space `X` and any bounded subset `A ⊆ Y`,
`weakNoncompactness 𝕜 X ((↑) '' A) ≤ weakNoncompactness 𝕜 Y A`. No closedness or completeness
assumption on `Y` is required. -/
theorem weakNoncompactness_image_subtype_le {Y : Submodule 𝕜 X} {A : Set Y}
    (hA : Bornology.IsBounded A) :
    weakNoncompactness 𝕜 X (((↑) : Y → X) '' A) ≤ weakNoncompactness 𝕜 Y A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have hneY : (weakStarClosureBidual 𝕜 A).Nonempty :=
    ⟨inclusionInDoubleDual 𝕜 Y y₀, subset_weakStarClosureBidual ⟨y₀, hy₀, rfl⟩⟩
  rw [weakNoncompactness_def, weakNoncompactness_def, weakStarClosureBidual_image_subtype hA,
    Metric.directedHausdorffDist_def, Metric.directedHausdorffDist_def]
  refine csSup_le ((hneY.image _).image _) ?_
  rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
  exact (infDist_subtypeBidualMap_le Y ψ).trans
    (le_csSup (bddAbove_image_infDist_weakStarClosureBidual hA) ⟨ψ, hψ, rfl⟩)

/-- **Granero subspace upper inequality (`ω`)**: for any subspace `Y` of a real or complex normed
space `X` and any bounded subset `A ⊆ Y`,
`weakNoncompactness 𝕜 Y A ≤ 2 * weakNoncompactness 𝕜 X ((↑) '' A)`. No closedness or completeness
assumption on `Y` is required. -/
theorem weakNoncompactness_le_two_mul_image_subtype {Y : Submodule 𝕜 X} {A : Set Y}
    (hA : Bornology.IsBounded A) :
    weakNoncompactness 𝕜 Y A ≤ 2 * weakNoncompactness 𝕜 X (((↑) : Y → X) '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have hAX : Bornology.IsBounded (((↑) : Y → X) '' A) :=
    Y.subtypeL.lipschitzWith.isBounded_image hA
  have hneY : (weakStarClosureBidual 𝕜 A).Nonempty :=
    ⟨inclusionInDoubleDual 𝕜 Y y₀, subset_weakStarClosureBidual ⟨y₀, hy₀, rfl⟩⟩
  rw [weakNoncompactness_def, weakNoncompactness_def, Metric.directedHausdorffDist_def,
    Metric.directedHausdorffDist_def]
  refine csSup_le (hneY.image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  have hψX : subtypeBidualMap Y ψ ∈ weakStarClosureBidual 𝕜 (((↑) : Y → X) '' A) := by
    rw [weakStarClosureBidual_image_subtype hA]
    exact ⟨ψ, hψ, rfl⟩
  have hle := le_csSup (bddAbove_image_infDist_weakStarClosureBidual hAX)
    ⟨subtypeBidualMap Y ψ, hψX, rfl⟩
  exact (infDist_le_two_mul_infDist_subtypeBidualMap Y ψ).trans (by linarith)

/-- **Granero subspace lower inequality (`wk`)**: for any subspace `Y` of a real or complex normed
space `X` and any bounded subset `A ⊆ Y`,
`weakClusterNoncompactness 𝕜 X ((↑) '' A) ≤ weakClusterNoncompactness 𝕜 Y A`. No closedness or
completeness assumption on `Y` is required. -/
theorem weakClusterNoncompactness_image_subtype_le {Y : Submodule 𝕜 X} {A : Set Y}
    (hA : Bornology.IsBounded A) :
    weakClusterNoncompactness 𝕜 X (((↑) : Y → X) '' A) ≤ weakClusterNoncompactness 𝕜 Y A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  rw [weakClusterNoncompactness_def, weakClusterNoncompactness_def]
  refine csSup_le ⟨_, fun _ ↦ (y₀ : X), fun _ ↦ ⟨y₀, hy₀, rfl⟩, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  choose u hu huv using hv
  have hv_eq : v = fun n ↦ (u n : X) := funext fun n ↦ (huv n).symm
  rw [hv_eq, weakStarClusterPtsBidual_comp_subtype hA hu]
  have hcl_ne : (weakStarClusterPtsBidual 𝕜 u).Nonempty :=
    nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) hA hu
  have hinf_le :
      Metric.infSetDist (subtypeBidualMap Y '' weakStarClusterPtsBidual 𝕜 u)
        (Set.range (inclusionInDoubleDual 𝕜 X)) ≤
      Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u)
        (Set.range (inclusionInDoubleDual 𝕜 Y)) := by
    rw [Metric.infSetDist_def]
    refine le_csInf (hcl_ne.image _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (Metric.infSetDist_le_infDist_of_mem (mem_image_of_mem (subtypeBidualMap Y) hψ)).trans
      (infDist_subtypeBidualMap_le Y ψ)
  exact hinf_le.trans (le_csSup (bddAbove_weakClusterNoncompactness_set hA) ⟨u, hu, rfl⟩)

/-- **Granero subspace upper inequality (`wk`)**: for any subspace `Y` of a real or complex normed
space `X` and any bounded subset `A ⊆ Y`,
`weakClusterNoncompactness 𝕜 Y A ≤ 2 * weakClusterNoncompactness 𝕜 X ((↑) '' A)`. No closedness or
completeness assumption on `Y` is required. -/
theorem weakClusterNoncompactness_le_two_mul_image_subtype {Y : Submodule 𝕜 X} {A : Set Y}
    (hA : Bornology.IsBounded A) :
    weakClusterNoncompactness 𝕜 Y A ≤ 2 * weakClusterNoncompactness 𝕜 X (((↑) : Y → X) '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have hAX : Bornology.IsBounded (((↑) : Y → X) '' A) :=
    Y.subtypeL.lipschitzWith.isBounded_image hA
  rw [weakClusterNoncompactness_def]
  refine csSup_le ⟨_, fun _ ↦ y₀, fun _ ↦ hy₀, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  let v : ℕ → X := fun n ↦ (u n : X)
  have hv (n : ℕ) : v n ∈ (((↑) : Y → X) '' A) := ⟨u n, hu n, rfl⟩
  have hcl_ne : (weakStarClusterPtsBidual 𝕜 u).Nonempty :=
    nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) hA hu
  have hinf_le :
      Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u)
        (Set.range (inclusionInDoubleDual 𝕜 Y)) ≤
      2 * Metric.infSetDist (weakStarClusterPtsBidual 𝕜 v)
        (Set.range (inclusionInDoubleDual 𝕜 X)) := by
    suffices hdiv :
        Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u)
          (Set.range (inclusionInDoubleDual 𝕜 Y)) / 2 ≤
        Metric.infSetDist (weakStarClusterPtsBidual 𝕜 v)
          (Set.range (inclusionInDoubleDual 𝕜 X)) by linarith
    rw [show weakStarClusterPtsBidual 𝕜 v =
        subtypeBidualMap Y '' weakStarClusterPtsBidual 𝕜 u from
      weakStarClusterPtsBidual_comp_subtype hA hu]
    nth_rw 2 [Metric.infSetDist_def]
    refine le_csInf ((hcl_ne.image _).image _) ?_
    rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    dsimp only
    have h₁ := Metric.infSetDist_le_infDist_of_mem
      (D := Set.range (inclusionInDoubleDual 𝕜 Y)) hψ
    have h₂ := infDist_le_two_mul_infDist_subtypeBidualMap Y ψ
    linarith
  have hsup_le :
      Metric.infSetDist (weakStarClusterPtsBidual 𝕜 v)
        (Set.range (inclusionInDoubleDual 𝕜 X)) ≤
      weakClusterNoncompactness 𝕜 X (((↑) : Y → X) '' A) := by
    rw [weakClusterNoncompactness_def]
    exact le_csSup (bddAbove_weakClusterNoncompactness_set hAX) ⟨v, hv, rfl⟩
  linarith

end GraneroSubspace

/-! ### Granero–Hernández–Pfitzner Unit-Ball Dichotomy and Dual Symmetry -/

section GHPDichotomy

section TailConvHelper

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]

variable (𝕜) in
private def tailConvClosure (u : ℕ → X) : Set (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
  ⋂ p : ℕ, weakStarClosureBidual 𝕜 (convexHull ℝ (u '' Ici p))

variable (𝕜 X) in
private noncomputable def tailConvSup : ℝ :=
  sSup { d : ℝ | ∃ u : ℕ → X, (∀ n, ‖u n‖ ≤ 1) ∧
    d = Metric.infSetDist (tailConvClosure 𝕜 u) (Set.range (inclusionInDoubleDual 𝕜 X)) }

private lemma tailConvClosure_subset_closedBall {u : ℕ → X} (hu : ∀ n, ‖u n‖ ≤ 1) :
    tailConvClosure 𝕜 u ⊆ Metric.closedBall 0 1 := by
  intro Φ hΦ
  have hconv_sub : convexHull ℝ (u '' Ici 0) ⊆ Metric.closedBall (0 : X) 1 := by
    refine convexHull_min ?_ (convex_closedBall 0 1)
    rintro _ ⟨n, -, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hu n)
  rw [← weakStarClosureBidual_closedBall_zero_one]
  exact weakStarClosureBidual_mono hconv_sub (mem_iInter.mp hΦ 0)

private lemma nonempty_tailConvClosure {u : ℕ → X} (hu : ∀ n, ‖u n‖ ≤ 1) :
    (tailConvClosure 𝕜 u).Nonempty := by
  let K : ℕ → Set (WeakDual 𝕜 (StrongDual 𝕜 X)) := fun p ↦
    closure (inclusionInDoubleDualWeak 𝕜 X '' (toWeakSpace 𝕜 X '' convexHull ℝ (u '' Ici p)))
  have hanti : ∀ p : ℕ, K (p + 1) ⊆ K p := fun p ↦
    closure_mono (image_mono (image_mono
      (convexHull_mono (image_mono (Ici_subset_Ici.mpr (Nat.le_succ p))))))
  have hne : ∀ p : ℕ, (K p).Nonempty := fun p ↦
    ⟨inclusionInDoubleDualWeak 𝕜 X (toWeakSpace 𝕜 X (u p)),
      subset_closure (mem_image_of_mem _ (mem_image_of_mem _
        (subset_convexHull ℝ _ (mem_image_of_mem u self_mem_Ici))))⟩
  have hK0_sub : K 0 ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 := by
    refine closure_minimal ?_ (WeakDual.isClosed_closedBall 0 1)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_ball : x ∈ Metric.closedBall (0 : X) 1 := by
      refine convexHull_min ?_ (convex_closedBall 0 1) hx
      rintro _ ⟨n, -, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hu n)
    rw [mem_preimage, inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      StrongDual.toStrongDual_toWeakDual,
      mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 X))]
    exact (double_dual_bound 𝕜 X x).trans (mem_closedBall_zero_iff.mp hx_ball)
  have hK0_cpt : IsCompact (K 0) :=
    (WeakDual.isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure hK0_sub
  obtain ⟨φ, hφ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hanti hne hK0_cpt (fun _ ↦ isClosed_closure)
  refine ⟨WeakDual.toStrongDual φ, mem_iInter.mpr fun p ↦ ?_⟩
  rw [mem_weakStarClosureBidual_iff_inclusionWeak, WeakDual.toWeakDual_toStrongDual]
  exact mem_iInter.mp hφ p

private lemma weakStarClusterPtsBidual_subset_tailConvClosure (u : ℕ → X) :
    weakStarClusterPtsBidual 𝕜 u ⊆ tailConvClosure 𝕜 u := fun _ hΦ ↦
  mem_iInter.mpr fun p ↦ weakStarClosureBidual_mono (subset_convexHull ℝ _)
    (mem_weakStarClusterPtsBidual_iff_forall_tail.mp hΦ p)

private lemma bddAbove_tailConvSup_set :
    BddAbove { d : ℝ | ∃ u : ℕ → X, (∀ n, ‖u n‖ ≤ 1) ∧
      d = Metric.infSetDist (tailConvClosure 𝕜 u)
        (Set.range (inclusionInDoubleDual 𝕜 X)) } := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨Φ, hΦ⟩ := nonempty_tailConvClosure (𝕜 := 𝕜) hu
  have hΦ_ball := tailConvClosure_subset_closedBall hu hΦ
  have h0 : (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) ∈ Set.range (inclusionInDoubleDual 𝕜 X) :=
    ⟨0, map_zero _⟩
  exact (Metric.infSetDist_le_dist_of_mem hΦ h0).trans
    ((dist_zero_right Φ).trans_le
      ((mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 X))).mp hΦ_ball))

private lemma tailConvSup_le_weakClusterNoncompactness :
    tailConvSup 𝕜 X ≤ weakClusterNoncompactness 𝕜 X (Metric.closedBall 0 1) := by
  rw [tailConvSup, weakClusterNoncompactness_def]
  refine csSup_le ⟨_, fun _ ↦ 0, fun _ ↦ by simp, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu_ball (n : ℕ) : u n ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr (hu n)
  have hcl_ne : (weakStarClusterPtsBidual 𝕜 u).Nonempty :=
    nonempty_weakStarClusterPtsBidual (𝕜 := 𝕜) Metric.isBounded_closedBall hu_ball
  have hinf_le :
      Metric.infSetDist (tailConvClosure 𝕜 u) (Set.range (inclusionInDoubleDual 𝕜 X)) ≤
      Metric.infSetDist (weakStarClusterPtsBidual 𝕜 u)
        (Set.range (inclusionInDoubleDual 𝕜 X)) := by
    rw [Metric.infSetDist_def]
    refine le_csInf (hcl_ne.image _) ?_
    rintro _ ⟨Φ, hΦ, rfl⟩
    exact Metric.infSetDist_le_infDist_of_mem
      (weakStarClusterPtsBidual_subset_tailConvClosure u hΦ)
  exact hinf_le.trans
    (le_csSup (bddAbove_weakClusterNoncompactness_set Metric.isBounded_closedBall)
      ⟨u, hu_ball, rfl⟩)

private lemma tailConvSup_pos_of_not_reflexive [CompleteSpace X]
    (hX : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    0 < tailConvSup 𝕜 X := by
  obtain ⟨θ, x, f, hθ, hx, hf, hdiag, hzero⟩ :=
    TauCeti.exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual hX
  let J := inclusionInDoubleDual 𝕜 X
  let S : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have hxS (n : ℕ) : x n ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))
  have hc0_closed : IsClosed { z : X | Tendsto (fun i ↦ f i z) atTop (𝓝 0) } := by
    apply isClosed_of_closure_subset
    intro z hz
    rw [mem_ofPred_eq, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨y, hy, hzy⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hzy
    refine (Metric.tendsto_nhds.mp hy (ε / 2) (half_pos hε)).mono fun i hi ↦ ?_
    rw [dist_zero_right] at hi ⊢
    calc
      ‖f i z‖ = ‖f i (z - y) + f i y‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖f i (z - y)‖ + ‖f i y‖ := norm_add_le _ _
      _ < 1 * (ε / 2) + ε / 2 :=
        add_lt_add_of_le_of_lt (((f i).le_opNorm _).trans
          (mul_le_mul (hf i) hzy.le (norm_nonneg _) zero_le_one)) hi
      _ = ε := by ring
  let M₀ : Submodule 𝕜 X :=
    { carrier := { z | Tendsto (fun i ↦ f i z) atTop (𝓝 0) }
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by simpa using ha.add hb
      smul_mem' := fun c _ hz ↦ by simpa using hz.const_smul c }
  have hS_le_M₀ : S ≤ M₀ :=
    (Submodule.span 𝕜 (Set.range x)).topologicalClosure_minimal
      (Submodule.span_le.mpr (range_subset_iff.mpr fun j ↦ tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨j + 1, fun i hi ↦ (hzero i j (by omega)).symm⟩))) hc0_closed
  have hΨ_eval : ∀ Ψ ∈ tailConvClosure 𝕜 x, ∀ i : ℕ, Ψ (f i) = (θ : 𝕜) := fun Ψ hΨ i ↦ by
    have hconv_eq : convexHull ℝ (x '' Ici i) ⊆ { w : X | f i w = (θ : 𝕜) } := by
      refine convexHull_min ?_
        ((convex_singleton (θ : 𝕜)).linear_preimage ((f i).toLinearMap.restrictScalars ℝ))
      rintro _ ⟨j, hij, rfl⟩
      exact hdiag i j hij
    exact mem_of_mem_weakStarClosureBidual
      (isClosed_eq (WeakDual.continuous_eval continuous_id (f i)) continuous_const)
      (fun w hw ↦ hconv_eq hw) (mem_iInter.mp hΨ i)
  have hΨ_ann : ∀ Ψ ∈ tailConvClosure 𝕜 x, ∀ g : StrongDual 𝕜 X,
      (∀ s ∈ S, g s = 0) → ‖g‖ ≤ 1 → Ψ g = 0 := fun Ψ hΨ g hgS _ ↦ by
    have hconv_zero : convexHull ℝ (x '' Ici 0) ⊆ { w : X | g w = 0 } := by
      refine convexHull_min ?_
        ((convex_singleton (0 : 𝕜)).linear_preimage (g.toLinearMap.restrictScalars ℝ))
      rintro _ ⟨j, -, rfl⟩
      exact hgS (x j) (hxS j)
    exact mem_of_mem_weakStarClosureBidual
      (isClosed_eq (WeakDual.continuous_eval continuous_id g) continuous_const)
      (fun w hw ↦ hconv_zero hw) (mem_iInter.mp hΨ 0)
  have hbound : ∀ Ψ ∈ tailConvClosure 𝕜 x, ∀ z : X, θ / 2 ≤ dist Ψ (J z) := fun Ψ hΨ z ↦ by
    have hs_bound : ∀ s ∈ S, θ ≤ 1 * ‖Ψ - J s‖ := fun s hs ↦ by
      rw [one_mul]
      have hlim : Tendsto (fun i ↦ ‖(θ : 𝕜) - f i s‖) atTop (𝓝 θ) := by
        have hsub : Tendsto (fun i ↦ (θ : 𝕜) - f i s) atTop (𝓝 ((θ : 𝕜) - 0)) :=
          tendsto_const_nhds.sub (hS_le_M₀ hs)
        simpa only [sub_zero, RCLike.norm_ofReal, abs_of_pos hθ] using hsub.norm
      refine le_of_tendsto' hlim fun i ↦ ?_
      have heval : (Ψ - J s) (f i) = (θ : 𝕜) - f i s := by
        rw [sub_apply, hΨ_eval Ψ hΨ i, dual_def]
      exact heval ▸ (Ψ - J s).unit_le_opNorm (f i) (hf i)
    have hpt := le_two_mul_norm_sub_of_subspace_bound S Ψ zero_lt_one hs_bound (hΨ_ann Ψ hΨ) z
    rw [dist_eq_norm, div_le_iff₀ two_pos]
    linarith
  have hinf : θ / 2 ≤ Metric.infSetDist (tailConvClosure 𝕜 x) (Set.range J) := by
    refine (Metric.le_infSetDist_iff (nonempty_tailConvClosure (𝕜 := 𝕜) hx)
      (range_nonempty J)).mpr ?_
    rintro Ψ hΨ _ ⟨z, rfl⟩
    exact hbound Ψ hΨ z
  have hle_sup : Metric.infSetDist (tailConvClosure 𝕜 x) (Set.range J) ≤ tailConvSup 𝕜 X :=
    le_csSup bddAbove_tailConvSup_set ⟨x, hx, rfl⟩
  linarith

variable [IsScalarTower ℝ 𝕜 X] in
private lemma tailConvSup_amp_ineq {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < tailConvSup 𝕜 X) :
    tailConvSup 𝕜 X - ε ≤ tailConvSup 𝕜 X * (tailConvSup 𝕜 X + ε) := by
  let γ := tailConvSup 𝕜 X
  change γ - ε ≤ γ * (γ + ε)
  have hγ_pos : 0 < γ := hε.trans hε_lt
  let J := inclusionInDoubleDual 𝕜 X
  have hne_set : { d : ℝ | ∃ u : ℕ → X, (∀ n, ‖u n‖ ≤ 1) ∧
      d = Metric.infSetDist (tailConvClosure 𝕜 u) (Set.range J) }.Nonempty :=
    ⟨_, fun _ ↦ 0, fun _ ↦ by simp, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ :=
    (lt_csSup_iff bddAbove_tailConvSup_set hne_set).mp (show γ - ε < γ by linarith)
  have hy_lt : Metric.infSetDist (tailConvClosure 𝕜 y) (Set.range J) < γ + ε := by
    have hy_le : Metric.infSetDist (tailConvClosure 𝕜 y) (Set.range J) ≤ γ :=
      le_csSup bddAbove_tailConvSup_set ⟨y, hy, rfl⟩
    linarith
  rw [Metric.infSetDist_def] at hy_lt
  have hbdd_y : BddBelow ((fun Φ ↦ Metric.infDist Φ (Set.range J)) '' tailConvClosure 𝕜 y) :=
    ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ Metric.infDist_nonneg⟩
  obtain ⟨d₀, hd₀_mem, hd₀_lt⟩ :=
    (csInf_lt_iff hbdd_y ((nonempty_tailConvClosure (𝕜 := 𝕜) hy).image _)).mp hy_lt
  obtain ⟨Ψ₀, hΨ₀, rfl⟩ := hd₀_mem
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀_lt⟩ := (Metric.infDist_lt_iff (range_nonempty J)).mp hd₀_lt
  rw [dist_eq_norm] at hx₀_lt
  let c := γ + ε
  have hc_pos : 0 < c := by positivity
  have hex_w : ∀ m : ℕ, ∃ w ∈ convexHull ℝ (y '' Ici m), ‖w - x₀‖ < c := fun m ↦ by
    by_contra hnow
    push Not at hnow
    have hdisj : Disjoint (Metric.ball x₀ c) (convexHull ℝ (y '' Ici m)) := by
      refine Set.disjoint_left.mpr fun w hw_ball hw_conv ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hw_ball
      linarith [hnow w hw_conv]
    obtain ⟨g, u, hg_ball, hg_conv⟩ := RCLike.geometric_hahn_banach_open (𝕜 := 𝕜)
      (convex_ball x₀ c) Metric.isOpen_ball (convex_convexHull ℝ (y '' Ici m)) hdisj
    have hg_cball : ∀ a ∈ Metric.closedBall x₀ c, RCLike.re (g a) ≤ u := by
      rw [← closure_ball x₀ hc_pos.ne']
      exact closure_minimal (fun a ha ↦ (hg_ball a ha).le)
        (isClosed_le (RCLike.continuous_re.comp g.continuous) continuous_const)
    have hg_norm_le : RCLike.re (g x₀) + c * ‖g‖ ≤ u :=
      (StrongDual.re_apply_add_mul_norm_le_iff hc_pos.le).mpr hg_cball
    have hg_ne : g ≠ 0 := by
      intro hg0
      have h₁ := hg_ball x₀ (Metric.mem_ball_self hc_pos)
      have h₂ := hg_conv (y m) (subset_convexHull ℝ _ (mem_image_of_mem y self_mem_Ici))
      simp only [hg0, zero_apply, map_zero] at h₁ h₂
      linarith
    have hΨ₀_re : u ≤ RCLike.re (Ψ₀ g) :=
      mem_of_mem_weakStarClosureBidual
        (isClosed_le continuous_const
          (RCLike.continuous_re.comp (WeakDual.continuous_eval continuous_id g)))
        (fun b hb ↦ hg_conv b hb) (mem_iInter.mp hΨ₀ m)
    have hdiff : RCLike.re (Ψ₀ g) - RCLike.re (g x₀) ≤ ‖Ψ₀ - J x₀‖ * ‖g‖ := by
      have heq : RCLike.re (Ψ₀ g) - RCLike.re (g x₀) = RCLike.re ((Ψ₀ - J x₀) g) := by
        rw [sub_apply, dual_def, map_sub]
      exact heq ▸ (RCLike.re_le_norm _).trans ((Ψ₀ - J x₀).le_opNorm g)
    have hc_le : c ≤ ‖Ψ₀ - J x₀‖ :=
      le_of_mul_le_mul_right (by linarith) (norm_pos_iff.mpr hg_ne)
    linarith
  choose w hw_mem hw_norm using hex_w
  let z : ℕ → X := fun m ↦ ((c⁻¹ : ℝ) : 𝕜) • (w m - x₀)
  have hz_norm (m : ℕ) : ‖z m‖ ≤ 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc_pos)]
    exact (mul_le_mul_of_nonneg_left (hw_norm m).le (inv_nonneg.mpr hc_pos.le)).trans_eq
      (inv_mul_cancel₀ hc_pos.ne')
  have hne_c : (c : 𝕜) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hΦ_map : ∀ Φ ∈ tailConvClosure 𝕜 z, (c : 𝕜) • Φ + J x₀ ∈ tailConvClosure 𝕜 y :=
    fun Φ hΦ ↦ mem_iInter.mpr fun p ↦ by
      have haff_conv : Convex ℝ { v : X | (c : 𝕜) • v + x₀ ∈ convexHull ℝ (y '' Ici p) } := by
        intro v₁ hv₁ v₂ hv₂ a b ha hb hab
        simp only [mem_ofPred_eq] at hv₁ hv₂ ⊢
        have hcomm₁ : (c : 𝕜) • (a • v₁) = a • ((c : 𝕜) • v₁) := by
          rw [← RCLike.real_smul_eq_coe_smul c, ← RCLike.real_smul_eq_coe_smul c, smul_comm]
        have hcomm₂ : (c : 𝕜) • (b • v₂) = b • ((c : 𝕜) • v₂) := by
          rw [← RCLike.real_smul_eq_coe_smul c, ← RCLike.real_smul_eq_coe_smul c, smul_comm]
        have hlin : (c : 𝕜) • (a • v₁ + b • v₂) + x₀ =
            a • ((c : 𝕜) • v₁ + x₀) + b • ((c : 𝕜) • v₂ + x₀) := by
          have hx₀_comb : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
          rw [smul_add, hcomm₁, hcomm₂, smul_add, smul_add]
          nth_rw 1 [← hx₀_comb]
          abel
        rw [hlin]
        exact (convex_convexHull ℝ (y '' Ici p)) hv₁ hv₂ ha hb hab
      have hconv_sub : convexHull ℝ (z '' Ici p) ⊆
          { v : X | (c : 𝕜) • v + x₀ ∈ convexHull ℝ (y '' Ici p) } := by
        refine convexHull_min ?_ haff_conv
        rintro _ ⟨m, hmp, rfl⟩
        simp only [mem_ofPred_eq, z, RCLike.ofReal_inv, smul_inv_smul₀ hne_c, sub_add_cancel]
        exact convexHull_mono (image_mono (Ici_subset_Ici.mpr hmp)) (hw_mem m)
      let τ : WeakDual 𝕜 (StrongDual 𝕜 X) → WeakDual 𝕜 (StrongDual 𝕜 X) :=
        fun φ ↦ (c : 𝕜) • φ + StrongDual.toWeakDual (J x₀)
      have hτ_cont : Continuous τ := WeakDual.continuous_of_continuous_eval fun f ↦
        (continuous_const.mul (WeakDual.continuous_eval continuous_id f)).add continuous_const
      let Cy : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
        closure (inclusionInDoubleDualWeak 𝕜 X '' (toWeakSpace 𝕜 X '' convexHull ℝ (y '' Ici p)))
      have hpre := mem_of_mem_weakStarClosureBidual (isClosed_closure.preimage hτ_cont)
        (fun v hv ↦ by
          change τ (StrongDual.toWeakDual (J v)) ∈ Cy
          have hv_mem : inclusionInDoubleDualWeak 𝕜 X (toWeakSpace 𝕜 X ((c : 𝕜) • v + x₀)) ∈ Cy :=
            subset_closure (mem_image_of_mem _ (mem_image_of_mem _ (hconv_sub hv)))
          have heq : τ (StrongDual.toWeakDual (J v)) =
              inclusionInDoubleDualWeak 𝕜 X (toWeakSpace 𝕜 X ((c : 𝕜) • v + x₀)) := by
            apply WeakDual.toStrongDual.injective
            ext f
            simp [τ, J, RCLike.real_smul_eq_coe_mul, inclusionInDoubleDualWeak_apply]
          rwa [heq])
        (mem_iInter.mp hΦ p)
      rw [mem_weakStarClosureBidual_iff_inclusionWeak]
      simpa only [mem_preimage, τ, map_add, map_smul] using hpre
  have hdist_bound : ∀ Φ ∈ tailConvClosure 𝕜 z, ∀ x : X, (γ - ε) / c ≤ dist Φ (J x) :=
    fun Φ hΦ x ↦ by
      have hle := hy_gt.le.trans
        (Metric.infSetDist_le_dist_of_mem (hΦ_map Φ hΦ) ⟨(c : 𝕜) • x + x₀, rfl⟩)
      have hdist_eq : dist ((c : 𝕜) • Φ + J x₀) (J ((c : 𝕜) • x + x₀)) = c * dist Φ (J x) := by
        rw [dist_eq_norm, dist_eq_norm, map_add, map_smul]
        have hsub : (c : 𝕜) • Φ + J x₀ - ((c : 𝕜) • J x + J x₀) = (c : 𝕜) • (Φ - J x) := by
          rw [smul_sub]; abel
        rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos]
      rw [hdist_eq] at hle
      rwa [div_le_iff₀ hc_pos, mul_comm]
  have hinf_z : (γ - ε) / c ≤ Metric.infSetDist (tailConvClosure 𝕜 z) (Set.range J) := by
    refine (Metric.le_infSetDist_iff (nonempty_tailConvClosure (𝕜 := 𝕜) hz_norm)
      (range_nonempty J)).mpr ?_
    rintro Φ hΦ _ ⟨x, rfl⟩
    exact hdist_bound Φ hΦ x
  have hz_le_γ : Metric.infSetDist (tailConvClosure 𝕜 z) (Set.range J) ≤ γ :=
    le_csSup bddAbove_tailConvSup_set ⟨z, hz_norm, rfl⟩
  have htot := (div_le_iff₀ hc_pos).mp (hinf_z.trans hz_le_γ)
  dsimp only [c] at htot
  linarith

variable [IsScalarTower ℝ 𝕜 X] in
private lemma one_le_tailConvSup_of_not_reflexive [CompleteSpace X]
    (hX : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    1 ≤ tailConvSup 𝕜 X := by
  let γ := tailConvSup 𝕜 X
  change 1 ≤ γ
  have hγ_pos : 0 < γ := tailConvSup_pos_of_not_reflexive hX
  by_contra hlt
  push Not at hlt
  have hgap : 0 < γ - γ ^ 2 := by nlinarith
  let ε := min (γ / 2) ((γ - γ ^ 2) / 3)
  have hε_pos : 0 < ε := lt_min (half_pos hγ_pos) (by positivity)
  have hε_lt : ε < γ := (min_le_left _ _).trans_lt (half_lt_self hγ_pos)
  have hε_le : ε ≤ (γ - γ ^ 2) / 3 := min_le_right _ _
  have hamp : γ - ε ≤ γ * (γ + ε) := tailConvSup_amp_ineq hε_pos hε_lt
  nlinarith

end TailConvHelper

section MainDichotomy

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- In a reflexive Banach space over `ℝ` or `ℂ`, the closed unit ball has `weakNoncompactness`
equal to `0`. -/
theorem weakNoncompactness_closedBall_eq_zero_of_reflexive
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    weakNoncompactness 𝕜 X (Metric.closedBall 0 1) = 0 :=
  (weakNoncompactness_eq_zero_iff Metric.isBounded_closedBall).mpr
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hX Metric.isBounded_closedBall)

/-- In a reflexive Banach space over `ℝ` or `ℂ`, the closed unit ball has
`weakClusterNoncompactness` equal to `0`. -/
theorem weakClusterNoncompactness_closedBall_eq_zero_of_reflexive
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    weakClusterNoncompactness 𝕜 X (Metric.closedBall 0 1) = 0 :=
  (weakClusterNoncompactness_eq_zero_iff Metric.isBounded_closedBall).mpr
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hX Metric.isBounded_closedBall)

/-- **Granero–Hernández–Pfitzner theorem (`wk`)**: in a nonreflexive Banach space over `ℝ` or `ℂ`,
the closed unit ball has `weakClusterNoncompactness` equal to `1`. -/
theorem weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive
    (hX : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    weakClusterNoncompactness 𝕜 X (Metric.closedBall 0 1) = 1 := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  let : IsScalarTower ℝ 𝕜 X := .of_algebraMap_smul fun _ _ ↦ rfl
  refine le_antisymm (weakClusterNoncompactness_closedBall_zero_one_le_one 𝕜 X) ?_
  exact (one_le_tailConvSup_of_not_reflexive hX).trans tailConvSup_le_weakClusterNoncompactness

/-- **Granero–Hernández–Pfitzner theorem (`ω`)**: in a nonreflexive Banach space over `ℝ` or `ℂ`,
the closed unit ball has `weakNoncompactness` equal to `1`. -/
theorem weakNoncompactness_closedBall_eq_one_of_not_reflexive
    (hX : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    weakNoncompactness 𝕜 X (Metric.closedBall 0 1) = 1 := by
  refine le_antisymm (weakNoncompactness_closedBall_zero_one_le_one 𝕜 X) ?_
  exact (weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hX).symm.trans_le
    (weakClusterNoncompactness_le_weakNoncompactness Metric.isBounded_closedBall)

variable (𝕜 X) in
/-- **Unit-ball `{0, 1}` dichotomy (`wk`)**: in any Banach space over `ℝ` or `ℂ`,
`weakClusterNoncompactness 𝕜 X (closedBall 0 1)` is either `0` or `1`. -/
theorem weakClusterNoncompactness_closedBall_eq_zero_or_one :
    weakClusterNoncompactness 𝕜 X (Metric.closedBall 0 1) = 0 ∨
      weakClusterNoncompactness 𝕜 X (Metric.closedBall 0 1) = 1 := by
  by_cases hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)
  · exact Or.inl (weakClusterNoncompactness_closedBall_eq_zero_of_reflexive hX)
  · exact Or.inr (weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hX)

variable (𝕜 X) in
/-- **Unit-ball `{0, 1}` dichotomy (`ω`)**: in any Banach space over `ℝ` or `ℂ`,
`weakNoncompactness 𝕜 X (closedBall 0 1)` is either `0` or `1`. -/
theorem weakNoncompactness_closedBall_eq_zero_or_one :
    weakNoncompactness 𝕜 X (Metric.closedBall 0 1) = 0 ∨
      weakNoncompactness 𝕜 X (Metric.closedBall 0 1) = 1 := by
  by_cases hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)
  · exact Or.inl (weakNoncompactness_closedBall_eq_zero_of_reflexive hX)
  · exact Or.inr (weakNoncompactness_closedBall_eq_one_of_not_reflexive hX)

variable (𝕜 X) in
/-- **Dual unit-ball symmetry (`wk`)**: for any Banach space `X` over `ℝ` or `ℂ`, `X` and its
strong dual `StrongDual 𝕜 X` have the same unit-ball `weakClusterNoncompactness`. -/
theorem weakClusterNoncompactness_closedBall_strongDual_eq :
    weakClusterNoncompactness 𝕜 (StrongDual 𝕜 X) (Metric.closedBall 0 1) =
      weakClusterNoncompactness 𝕜 X (Metric.closedBall 0 1) := by
  by_cases hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)
  · have hX' : Function.Surjective (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 X)) :=
      TauCeti.surjective_inclusionInDoubleDual_strongDual_iff.mpr hX
    rw [weakClusterNoncompactness_closedBall_eq_zero_of_reflexive hX',
      weakClusterNoncompactness_closedBall_eq_zero_of_reflexive hX]
  · have hX' : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 X)) :=
      mt TauCeti.surjective_inclusionInDoubleDual_strongDual_iff.mp hX
    rw [weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hX',
      weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hX]

variable (𝕜 X) in
/-- **Dual unit-ball symmetry (`ω`)**: for any Banach space `X` over `ℝ` or `ℂ`, `X` and its
strong dual `StrongDual 𝕜 X` have the same unit-ball `weakNoncompactness`. -/
theorem weakNoncompactness_closedBall_strongDual_eq :
    weakNoncompactness 𝕜 (StrongDual 𝕜 X) (Metric.closedBall 0 1) =
      weakNoncompactness 𝕜 X (Metric.closedBall 0 1) := by
  by_cases hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)
  · have hX' : Function.Surjective (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 X)) :=
      TauCeti.surjective_inclusionInDoubleDual_strongDual_iff.mpr hX
    rw [weakNoncompactness_closedBall_eq_zero_of_reflexive hX',
      weakNoncompactness_closedBall_eq_zero_of_reflexive hX]
  · have hX' : ¬ Function.Surjective (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 X)) :=
      mt TauCeti.surjective_inclusionInDoubleDual_strongDual_iff.mp hX
    rw [weakNoncompactness_closedBall_eq_one_of_not_reflexive hX',
      weakNoncompactness_closedBall_eq_one_of_not_reflexive hX]

end MainDichotomy

end GHPDichotomy

end NormedSpace
