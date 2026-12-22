module

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Topology.Instances.Discrete

/-!
# Polish Ultrametric Space of Locally Finite Plane Trees and Galton–Watson Tree Laws

This module constructs the canonical Polish ultrametric space `ProbabilityTheory.PlaneTree`
of locally finite rooted ordered plane trees on Ulam–Harris words (`List ℕ`), bridges its
metric, topological, and Borel measurable structures to the product configuration space
`List ℕ → ℕ`, and establishes exact finite-tree, infinite-tree, and extinction identities for
the induced Galton–Watson plane-tree measure `ProbabilityTheory.gwPlaneTreeMeasure`.

## Main declarations

- `ProbabilityTheory.PlaneTree`, `ProbabilityTheory.PlaneTree.single`,
  `ProbabilityTheory.toPlaneTree`, `ProbabilityTheory.ulamHarrisAliveSet_toPlaneTree`,
  `ProbabilityTheory.toPlaneTree_eq_self`: canonical plane trees and the canonical projection from
  `List ℕ → ℕ`.
- `ProbabilityTheory.PlaneTree.trunc`, `ProbabilityTheory.PlaneTree.trunc_zero`,
  `ProbabilityTheory.PlaneTree.trunc_trunc`, `ProbabilityTheory.PlaneTree.trunc_eq_iff`,
  `ProbabilityTheory.PlaneTree.commonDepth`: level-$h$ tree truncation and common prefix depth.
- `ProbabilityTheory.instMetricSpacePlaneTree`,
  `ProbabilityTheory.instIsUltrametricDistPlaneTree`,
  `ProbabilityTheory.instCompleteSpacePlaneTree`,
  `ProbabilityTheory.instSecondCountableTopologyPlaneTree`,
  `ProbabilityTheory.instPolishSpacePlaneTree`,
  `ProbabilityTheory.instMeasurableSpacePlaneTree`,
  `ProbabilityTheory.instBorelSpacePlaneTree`, `ProbabilityTheory.continuous_toPlaneTree`,
  `ProbabilityTheory.measurable_toPlaneTree`: ultrametric Polish and Borel structures matching
  the closed subspace topology and measurable structure of `List ℕ → ℕ`.
- `ProbabilityTheory.PlaneTree.IsFinite`, `ProbabilityTheory.PlaneTree.IsInfinite`,
  `ProbabilityTheory.PlaneTree.isFinite_iff_not_hasInfiniteUlamHarrisRay`,
  `ProbabilityTheory.PlaneTree.isFinite_iff_exists_isRootedOrderedTree`,
  `ProbabilityTheory.finitePlaneTreeEquiv`, `ProbabilityTheory.countable_isFinite`,
  `ProbabilityTheory.measurableSet_isFinite`: finite vs. infinite plane trees and bijection with
  finite rooted ordered trees.
- `ProbabilityTheory.gwPlaneTreeMeasure`,
  `ProbabilityTheory.gwPlaneTreeMeasure_real_singleton_of_isFinite`,
  `ProbabilityTheory.gwPlaneTreeMeasure_real_singleton_eq_prod_offspring`,
  `ProbabilityTheory.gwPlaneTreeMeasure_singleton_eq_zero_of_isInfinite`,
  `ProbabilityTheory.gwPlaneTreeMeasure_real_isFinite`,
  `ProbabilityTheory.tsum_gwTreeWeight_eq_gwExtinctionProb`: Galton–Watson plane-tree measure,
  exact finite-tree weights, zero point mass on infinite trees for non-Dirac offspring laws, and
  the extinction-probability identity.

## References

* Víctor J. Maciá, *Galton-Watson processes, simple varieties of trees and Khinchin families*,
  arXiv:2506.18370 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Canonical locally finite plane trees and canonical projection -/

section PlaneTreeBasics

/-- A canonical locally finite rooted ordered plane tree encoded as a configuration
$\omega : \mathrm{List}\;\mathbb{N} \to \mathbb{N}$ whose non-alive words carry zero offspring. -/
@[ext]
structure PlaneTree where
  /-- Offspring count at each Ulam–Harris word $u \in \mathrm{List}\;\mathbb{N}$. -/
  toFun : List ℕ → ℕ
  /-- Canonical normalization: every word outside $\mathcal{T}(\mathrm{toFun})$ has $0$
  offspring. -/
  zero_of_not_alive : ∀ u : List ℕ, u ∉ ulamHarrisAliveSet toFun → toFun u = 0

/-- The coercion `ProbabilityTheory.PlaneTree.toFun` into $\mathrm{List}\;\mathbb{N} \to
\mathbb{N}$ is injective. -/
theorem PlaneTree.toFun_injective : Function.Injective PlaneTree.toFun :=
  fun _ _ h ↦ PlaneTree.ext h

/-- Non-alive words have offspring count zero in any `ProbabilityTheory.PlaneTree`. -/
theorem PlaneTree.eq_zero_of_not_alive (t : PlaneTree) {u : List ℕ}
    (hu : u ∉ ulamHarrisAliveSet t.toFun) : t.toFun u = 0 :=
  t.zero_of_not_alive u hu

/-- The trivial one-vertex plane tree consisting solely of the root $[]$ with zero offspring. -/
def PlaneTree.single : PlaneTree where
  toFun _ := 0
  zero_of_not_alive _ _ := rfl

/-- Pointwise evaluation of the one-vertex tree `ProbabilityTheory.PlaneTree.single`. -/
@[simp, grind =]
theorem PlaneTree.single_toFun (u : List ℕ) : PlaneTree.single.toFun u = 0 := rfl

instance : Inhabited PlaneTree := ⟨PlaneTree.single⟩

private lemma ulamHarrisAlive_toPlaneTreeFun (ω : List ℕ → ℕ) (u : List ℕ) :
    ulamHarrisAlive (fun w ↦ if ulamHarrisAlive ω w then ω w else 0) u =
      ulamHarrisAlive ω u := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih =>
    rw [ulamHarrisAlive_snoc, ulamHarrisAlive_snoc, ih]
    cases halive : ulamHarrisAlive ω v <;> simp

/-- Canonical projection from $\mathrm{List}\;\mathbb{N} \to \mathbb{N}$ to
`ProbabilityTheory.PlaneTree`, zeroing out all offspring counts outside $\mathcal{T}(\omega)$. -/
def toPlaneTree (ω : List ℕ → ℕ) : PlaneTree where
  toFun u := if ulamHarrisAlive ω u then ω u else 0
  zero_of_not_alive u hu := by
    rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_toPlaneTreeFun] at hu
    simp [hu]

/-- Pointwise evaluation of `ProbabilityTheory.toPlaneTree`. -/
@[simp, grind =]
theorem toPlaneTree_toFun (ω : List ℕ → ℕ) (u : List ℕ) :
    (toPlaneTree ω).toFun u = if ulamHarrisAlive ω u then ω u else 0 := rfl

/-- Aliveness invariance under `ProbabilityTheory.toPlaneTree`. -/
@[simp, grind =]
theorem ulamHarrisAlive_toPlaneTree (ω : List ℕ → ℕ) (u : List ℕ) :
    ulamHarrisAlive (toPlaneTree ω).toFun u = ulamHarrisAlive ω u :=
  ulamHarrisAlive_toPlaneTreeFun ω u

/-- Alive-set invariance under `ProbabilityTheory.toPlaneTree`:
$\mathcal{T}(\mathrm{toPlaneTree}(\omega)) = \mathcal{T}(\omega)$. -/
@[simp, grind =]
theorem ulamHarrisAliveSet_toPlaneTree (ω : List ℕ → ℕ) :
    ulamHarrisAliveSet (toPlaneTree ω).toFun = ulamHarrisAliveSet ω := by
  ext u; simp [mem_ulamHarrisAliveSet_iff]

/-- Applying `ProbabilityTheory.toPlaneTree` to an existing `ProbabilityTheory.PlaneTree` recovers
it identically. -/
@[simp]
theorem toPlaneTree_eq_self (t : PlaneTree) : toPlaneTree t.toFun = t := by
  ext u
  rw [toPlaneTree_toFun]
  split_ifs with hu
  · rfl
  · exact (t.zero_of_not_alive u (by simpa [mem_ulamHarrisAliveSet_iff] using hu)).symm

/-- If $\omega$ is already canonically zero outside $\mathcal{T}(\omega)$, then
`(toPlaneTree ω).toFun = ω`. -/
theorem toPlaneTree_toFun_eq_self {ω : List ℕ → ℕ}
    (hω : ∀ u : List ℕ, u ∉ ulamHarrisAliveSet ω → ω u = 0) :
    (toPlaneTree ω).toFun = ω := by
  ext u
  rw [toPlaneTree_toFun]
  split_ifs with hu
  · rfl
  · exact (hω u (by simpa [mem_ulamHarrisAliveSet_iff] using hu)).symm

/-- Idempotence of `ProbabilityTheory.toPlaneTree` on configuration functions. -/
theorem toPlaneTree_toPlaneTree (ω : List ℕ → ℕ) :
    toPlaneTree (toPlaneTree ω).toFun = toPlaneTree ω :=
  toPlaneTree_eq_self (toPlaneTree ω)

/-- Generation finset invariance under `ProbabilityTheory.toPlaneTree`. -/
@[simp]
theorem ulamHarrisGenFinset_toPlaneTree (ω : List ℕ → ℕ) (n : ℕ) :
    ulamHarrisGenFinset (toPlaneTree ω).toFun n = ulamHarrisGenFinset ω n := by
  ext u; simp [mem_ulamHarrisGenFinset]

/-- Generation size invariance under `ProbabilityTheory.toPlaneTree`. -/
@[simp]
theorem ulamHarrisGenSize_toPlaneTree (ω : List ℕ → ℕ) (n : ℕ) :
    ulamHarrisGenSize (toPlaneTree ω).toFun n = ulamHarrisGenSize ω n := by
  simp [ulamHarrisGenSize_apply]

/-- Geodesic ball invariance under `ProbabilityTheory.toPlaneTree`. -/
@[simp]
theorem ulamHarrisBallFinset_toPlaneTree (ω : List ℕ → ℕ) (R : ℕ) :
    ulamHarrisBallFinset (toPlaneTree ω).toFun R = ulamHarrisBallFinset ω R := by
  ext u; simp [mem_ulamHarrisBallFinset]

/-- Geodesic ball size invariance under `ProbabilityTheory.toPlaneTree`. -/
@[simp]
theorem ulamHarrisBallSize_toPlaneTree (ω : List ℕ → ℕ) (R : ℕ) :
    ulamHarrisBallSize (toPlaneTree ω).toFun R = ulamHarrisBallSize ω R := by
  simp [ulamHarrisBallSize_apply]

/-- Infinite-ray survival invariance under `ProbabilityTheory.toPlaneTree`. -/
theorem hasInfiniteUlamHarrisRay_toPlaneTree_iff (ω : List ℕ → ℕ) :
    HasInfiniteUlamHarrisRay (toPlaneTree ω).toFun ↔ HasInfiniteUlamHarrisRay ω := by
  simp [hasInfiniteUlamHarrisRay_iff]

/-- Exact characterization of the range of `ProbabilityTheory.PlaneTree.toFun` inside
$\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
theorem range_planeTree_toFun :
    Set.range PlaneTree.toFun =
      {ω : List ℕ → ℕ | ∀ u : List ℕ, u ∉ ulamHarrisAliveSet ω → ω u = 0} := by
  ext ω
  refine ⟨?_, fun hω ↦ ⟨⟨ω, hω⟩, rfl⟩⟩
  rintro ⟨t, rfl⟩
  exact t.zero_of_not_alive

end PlaneTreeBasics

/-! ### 2. Level-`h` truncation and common prefix depth -/

section TruncationAndDepth

private lemma ulamHarrisAlive_truncFun (h : ℕ) (t : PlaneTree) (u : List ℕ) :
    ulamHarrisAlive (fun w : List ℕ ↦ if w.length < h then t.toFun w else 0) u =
      (decide (u.length ≤ h) && ulamHarrisAlive t.toFun u) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton v i ih =>
    rw [ulamHarrisAlive_snoc, ulamHarrisAlive_snoc, ih]
    by_cases hv : v.length < h
    · have hvle : v.length ≤ h := hv.le
      simp [hv, hvle]
    · simp [hv]

/-- Level-$h$ truncation of a `ProbabilityTheory.PlaneTree`, retaining offspring counts strictly
above depth $h$ ($|u| < h$) and zeroing out all words of length $\ge h$. -/
def PlaneTree.trunc (h : ℕ) (t : PlaneTree) : PlaneTree where
  toFun u := if u.length < h then t.toFun u else 0
  zero_of_not_alive u hu := by
    rw [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_truncFun] at hu
    split_ifs with hlt
    · have hle : u.length ≤ h := hlt.le
      simp only [hle, decide_true, Bool.true_and] at hu
      exact t.zero_of_not_alive u (by simpa [mem_ulamHarrisAliveSet_iff] using hu)
    · rfl

/-- Pointwise evaluation of `ProbabilityTheory.PlaneTree.trunc`. -/
@[simp, grind =]
theorem PlaneTree.trunc_toFun (h : ℕ) (t : PlaneTree) (u : List ℕ) :
    (t.trunc h).toFun u = if u.length < h then t.toFun u else 0 := rfl

/-- Aliveness characterization for `ProbabilityTheory.PlaneTree.trunc`: $u$ is alive in
`t.trunc h` iff $|u| \le h$ and $u$ is alive in $t$. -/
@[simp, grind =]
theorem PlaneTree.ulamHarrisAlive_trunc (h : ℕ) (t : PlaneTree) (u : List ℕ) :
    ulamHarrisAlive (t.trunc h).toFun u =
      (decide (u.length ≤ h) && ulamHarrisAlive t.toFun u) :=
  ulamHarrisAlive_truncFun h t u

/-- Alive-set characterization for `ProbabilityTheory.PlaneTree.trunc`. -/
@[simp]
theorem PlaneTree.ulamHarrisAliveSet_trunc (h : ℕ) (t : PlaneTree) :
    ulamHarrisAliveSet (t.trunc h).toFun = {u ∈ ulamHarrisAliveSet t.toFun | u.length ≤ h} := by
  ext u
  simp only [mem_ulamHarrisAliveSet_iff, PlaneTree.ulamHarrisAlive_trunc, Bool.and_eq_true,
    decide_eq_true_eq, Set.mem_ofPred_eq]
  exact and_comm

/-- Truncation at depth $0$ yields the one-vertex tree `ProbabilityTheory.PlaneTree.single`. -/
@[simp, grind =]
theorem PlaneTree.trunc_zero (t : PlaneTree) : t.trunc 0 = PlaneTree.single := by
  ext u; simp

/-- All plane trees agree after truncation at depth $0$. -/
theorem PlaneTree.trunc_zero_eq (t t' : PlaneTree) : t.trunc 0 = t'.trunc 0 := by
  simp

/-- Iterated truncation identity: `(t.trunc h₁).trunc h₂ = t.trunc (min h₁ h₂)`. -/
@[simp, grind =]
theorem PlaneTree.trunc_trunc (h₁ h₂ : ℕ) (t : PlaneTree) :
    (t.trunc h₁).trunc h₂ = t.trunc (min h₁ h₂) := by
  ext u
  simp only [PlaneTree.trunc_toFun]
  split_ifs <;> first | rfl | omega

/-- Truncation equality characterization: `t.trunc h = t'.trunc h` iff $t$ and $t'$ agree on all
words of length strictly less than $h$. -/
theorem PlaneTree.trunc_eq_iff {t t' : PlaneTree} {h : ℕ} :
    t.trunc h = t'.trunc h ↔ ∀ u : List ℕ, u.length < h → t.toFun u = t'.toFun u := by
  refine ⟨fun H u hu ↦ ?_, fun H ↦ ?_⟩
  · have hfun := congrArg (fun x : PlaneTree ↦ x.toFun u) H
    simpa [PlaneTree.trunc_toFun, hu] using hfun
  · ext u
    simp only [PlaneTree.trunc_toFun]
    split_ifs with hu
    · exact H u hu
    · rfl

/-- Monotonicity of truncation equality under decreasing depth. -/
theorem PlaneTree.trunc_eq_of_le {t t' : PlaneTree} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    (H : t.trunc h₂ = t'.trunc h₂) : t.trunc h₁ = t'.trunc h₁ := by
  rw [← Nat.min_eq_right hle, ← PlaneTree.trunc_trunc, H, PlaneTree.trunc_trunc,
    Nat.min_eq_right hle]

/-- Geodesic-ball locality of truncation equality: `t.trunc h = t'.trunc h` iff $t$ and $t'$
agree on the finite set of alive words in `ulamHarrisBallFinset t.toFun h` of length $< h$. -/
theorem PlaneTree.trunc_eq_iff_ball {t t' : PlaneTree} {h : ℕ} :
    t.trunc h = t'.trunc h ↔
      ∀ u ∈ ulamHarrisBallFinset t.toFun h, u.length < h → t.toFun u = t'.toFun u := by
  rw [PlaneTree.trunc_eq_iff]
  refine ⟨fun H u _ hu ↦ H u hu, fun H u hu ↦ ?_⟩
  have hstrong : ∀ n : ℕ, ∀ w : List ℕ, w.length = n → w.length < h →
      ulamHarrisAlive t'.toFun w = ulamHarrisAlive t.toFun w ∧ t.toFun w = t'.toFun w := by
    intro n
    induction n with
    | zero =>
      intro w hlen hwh
      obtain rfl : w = [] := List.length_eq_zero_iff.mp hlen
      refine ⟨by simp, H [] (by simp) hwh⟩
    | succ n ih =>
      intro w hlen hwh
      have hne : w ≠ [] := mt List.length_eq_zero_iff.mpr (by omega)
      have hw_eq : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
      set v := w.dropLast
      have hvlen : v.length = n := by
        have := congrArg List.length hw_eq
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hvlt : v.length < h := by omega
      obtain ⟨ih_alive, ih_val⟩ := ih v hvlen hvlt
      have halive_eq : ulamHarrisAlive t'.toFun w = ulamHarrisAlive t.toFun w := by
        rw [hw_eq, ulamHarrisAlive_snoc, ulamHarrisAlive_snoc, ih_alive, ih_val]
      refine ⟨halive_eq, ?_⟩
      cases hvt : ulamHarrisAlive t.toFun w with
      | true =>
        exact H w (mem_ulamHarrisBallFinset.mpr ⟨hwh.le, hvt⟩) hwh
      | false =>
        have hvt' : ulamHarrisAlive t'.toFun w = false := halive_eq.trans hvt
        rw [t.zero_of_not_alive w (by simp [mem_ulamHarrisAliveSet_iff, hvt]),
          t'.zero_of_not_alive w (by simp [mem_ulamHarrisAliveSet_iff, hvt'])]
  exact (hstrong u.length u rfl hu).2

/-- A plane tree supported on words of length strictly less than $h$ equals its depth-$h$
truncation. -/
theorem PlaneTree.trunc_eq_self_of_forall_length_lt {t : PlaneTree} {h : ℕ}
    (H : ∀ u ∈ ulamHarrisAliveSet t.toFun, u.length < h) : t.trunc h = t := by
  ext u
  simp only [PlaneTree.trunc_toFun]
  split_ifs with hu
  · rfl
  · exact (t.zero_of_not_alive u fun hmem ↦ hu (H u hmem)).symm

/-- Distinct plane trees differ strictly after truncation at some positive depth $k + 1$. -/
theorem PlaneTree.exists_trunc_succ_ne_of_ne {t t' : PlaneTree} (hne : t ≠ t') :
    ∃ k : ℕ, t.trunc (k + 1) ≠ t'.trunc (k + 1) := by
  by_contra! hall
  apply hne
  ext u
  exact PlaneTree.trunc_eq_iff.mp (hall u.length) u (Nat.lt_succ_self u.length)

/-- Common truncation depth of two plane trees $t, t'$: for $t \ne t'$, the largest $d \in
\mathbb{N}$ such that `t.trunc d = t'.trunc d` (equivalently the least $d$ where
`t.trunc (d + 1) ≠ t'.trunc (d + 1)`), and $0$ when $t = t'$. -/
noncomputable def PlaneTree.commonDepth (t t' : PlaneTree) : ℕ :=
  @dite ℕ (t ≠ t') (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun k ↦ t.trunc (k + 1) ≠ t'.trunc (k + 1))
      (fun _ ↦ Classical.propDecidable _) (PlaneTree.exists_trunc_succ_ne_of_ne h))
    (fun _ ↦ 0)

/-- Self-common depth is $0$ by convention. -/
@[simp, grind =]
theorem PlaneTree.commonDepth_self (t : PlaneTree) : t.commonDepth t = 0 := by
  simp [PlaneTree.commonDepth]

/-- Symmetry of `ProbabilityTheory.PlaneTree.commonDepth`. -/
theorem PlaneTree.commonDepth_comm (t t' : PlaneTree) :
    t.commonDepth t' = t'.commonDepth t := by
  classical
  by_cases h : t = t'
  · subst h; rfl
  · have h' : t' ≠ t := fun heq ↦ h heq.symm
    rw [PlaneTree.commonDepth, dite_eq_left h, PlaneTree.commonDepth, dite_eq_left h']
    congr 1
    ext k
    exact ne_comm

/-- Two plane trees always coincide up to their common truncation depth. -/
theorem PlaneTree.trunc_commonDepth (t t' : PlaneTree) :
    t.trunc (t.commonDepth t') = t'.trunc (t.commonDepth t') := by
  by_cases h : t = t'
  · subst h; rfl
  · rw [PlaneTree.commonDepth, dite_eq_left h]
    set d := @Nat.find (fun k ↦ t.trunc (k + 1) ≠ t'.trunc (k + 1))
      (fun _ ↦ Classical.propDecidable _) (PlaneTree.exists_trunc_succ_ne_of_ne h)
    cases hd : d with
    | zero => exact PlaneTree.trunc_zero_eq t t'
    | succ m =>
      have hlt : m < @Nat.find (fun k ↦ t.trunc (k + 1) ≠ t'.trunc (k + 1))
          (fun _ ↦ Classical.propDecidable _) (PlaneTree.exists_trunc_succ_ne_of_ne h) := by
        change m < d; omega
      have hmin := @Nat.find_min (fun k ↦ t.trunc (k + 1) ≠ t'.trunc (k + 1))
        (fun _ ↦ Classical.propDecidable _) (PlaneTree.exists_trunc_succ_ne_of_ne h) m hlt
      rwa [not_ne_iff] at hmin

/-- Distinct plane trees differ strictly after truncation at depth `t.commonDepth t' + 1`. -/
theorem PlaneTree.trunc_commonDepth_succ_ne {t t' : PlaneTree} (hne : t ≠ t') :
    t.trunc (t.commonDepth t' + 1) ≠ t'.trunc (t.commonDepth t' + 1) := by
  rw [PlaneTree.commonDepth, dite_eq_left hne]
  exact @Nat.find_spec (fun k ↦ t.trunc (k + 1) ≠ t'.trunc (k + 1))
    (fun _ ↦ Classical.propDecidable _) (PlaneTree.exists_trunc_succ_ne_of_ne hne)

/-- For distinct plane trees $t \ne t'$, `t.trunc h = t'.trunc h` holds iff
$h \le \mathrm{commonDepth}(t, t')$. -/
theorem PlaneTree.trunc_eq_iff_le_commonDepth {t t' : PlaneTree} (hne : t ≠ t') {h : ℕ} :
    t.trunc h = t'.trunc h ↔ h ≤ t.commonDepth t' := by
  refine ⟨fun heq ↦ ?_, fun hle ↦ PlaneTree.trunc_eq_of_le hle (PlaneTree.trunc_commonDepth t t')⟩
  by_contra! hgt
  exact PlaneTree.trunc_commonDepth_succ_ne hne (PlaneTree.trunc_eq_of_le hgt heq)

/-- Ultrametric common-depth inequality: for $t_1 \ne t_3$,
$\min(\mathrm{commonDepth}(t_1, t_2), \mathrm{commonDepth}(t_2, t_3)) \le
\mathrm{commonDepth}(t_1, t_3)$. -/
theorem PlaneTree.min_commonDepth_le {t₁ t₂ t₃ : PlaneTree} (hne : t₁ ≠ t₃) :
    min (t₁.commonDepth t₂) (t₂.commonDepth t₃) ≤ t₁.commonDepth t₃ := by
  by_cases h₁₂ : t₁ = t₂
  · subst h₁₂; exact min_le_right _ _
  by_cases h₂₃ : t₂ = t₃
  · subst h₂₃; exact min_le_left _ _
  set m := min (t₁.commonDepth t₂) (t₂.commonDepth t₃)
  have hm₁ : t₁.trunc m = t₂.trunc m :=
    (PlaneTree.trunc_eq_iff_le_commonDepth h₁₂).mpr (min_le_left _ _)
  have hm₂ : t₂.trunc m = t₃.trunc m :=
    (PlaneTree.trunc_eq_iff_le_commonDepth h₂₃).mpr (min_le_right _ _)
  exact (PlaneTree.trunc_eq_iff_le_commonDepth hne).mp (hm₁.trans hm₂)

end TruncationAndDepth

/-! ### 3. Ultrametric Polish and Borel structure on `PlaneTree` -/

section PolishUltrametric

private noncomputable def planeTreeDistFun (t t' : PlaneTree) : ℝ :=
  @ite ℝ (t = t') (Classical.propDecidable _) 0 ((2 : ℝ) ^ (-(t.commonDepth t' : ℤ)))

private lemma planeTreeDistFun_self (t : PlaneTree) : planeTreeDistFun t t = 0 := by
  classical
  simp [planeTreeDistFun]

private lemma planeTreeDistFun_comm (t t' : PlaneTree) :
    planeTreeDistFun t t' = planeTreeDistFun t' t := by
  classical
  by_cases h : t = t'
  · subst h; rfl
  · have h' : t' ≠ t := fun heq ↦ h heq.symm
    simp [planeTreeDistFun, h, h', PlaneTree.commonDepth_comm]

private lemma planeTreeDistFun_nonneg (t t' : PlaneTree) : 0 ≤ planeTreeDistFun t t' := by
  classical
  dsimp only [planeTreeDistFun]
  split_ifs <;> positivity

private lemma planeTreeDistFun_triangle_max (t₁ t₂ t₃ : PlaneTree) :
    planeTreeDistFun t₁ t₃ ≤ max (planeTreeDistFun t₁ t₂) (planeTreeDistFun t₂ t₃) := by
  classical
  by_cases h₁₃ : t₁ = t₃
  · subst h₁₃; rw [planeTreeDistFun_self]; exact le_max_of_le_left (planeTreeDistFun_nonneg t₁ t₂)
  by_cases h₁₂ : t₁ = t₂
  · subst h₁₂; exact le_max_right _ _
  by_cases h₂₃ : t₂ = t₃
  · subst h₂₃; exact le_max_left _ _
  dsimp only [planeTreeDistFun]
  rw [ite_eq_right h₁₃, ite_eq_right h₁₂, ite_eq_right h₂₃]
  rcases min_le_iff.mp (PlaneTree.min_commonDepth_le (t₂ := t₂) h₁₃) with hle₁ | hle₂
  · exact le_max_of_le_left (zpow_le_zpow_right₀ one_le_two (by omega))
  · exact le_max_of_le_right (zpow_le_zpow_right₀ one_le_two (by omega))

private lemma planeTreeDistFun_triangle (t₁ t₂ t₃ : PlaneTree) :
    planeTreeDistFun t₁ t₃ ≤ planeTreeDistFun t₁ t₂ + planeTreeDistFun t₂ t₃ :=
  (planeTreeDistFun_triangle_max t₁ t₂ t₃).trans
    (max_le_add_of_nonneg (planeTreeDistFun_nonneg t₁ t₂) (planeTreeDistFun_nonneg t₂ t₃))

private lemma eq_of_planeTreeDistFun_eq_zero (t t' : PlaneTree) (h : planeTreeDistFun t t' = 0) :
    t = t' := by
  classical
  by_contra hne
  dsimp only [planeTreeDistFun] at h
  rw [ite_eq_right hne] at h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(t.commonDepth t' : ℤ)) := by positivity
  exact hpos.ne' h

private lemma planeTreeDistFun_lt_zpow_iff {t t' : PlaneTree} {h : ℕ} :
    planeTreeDistFun t t' < (2 : ℝ) ^ (-(h : ℤ)) ↔ t.trunc (h + 1) = t'.trunc (h + 1) := by
  classical
  by_cases heq : t = t'
  · subst heq
    simp [planeTreeDistFun_self]
  · dsimp only [planeTreeDistFun]
    rw [ite_eq_right heq, zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2),
      PlaneTree.trunc_eq_iff_le_commonDepth heq]
    simp only [neg_lt_neg_iff, Int.ofNat_lt]
    omega

private lemma isOpen_induced_iff_planeTreeDistFun (s : Set PlaneTree) :
    IsOpen[TopologicalSpace.induced PlaneTree.toFun inferInstance] s ↔
      ∀ t ∈ s, ∃ ε > 0, ∀ t', planeTreeDistFun t t' < ε → t' ∈ s := by
  let _ : TopologicalSpace PlaneTree := TopologicalSpace.induced PlaneTree.toFun inferInstance
  refine ⟨fun hs t ht ↦ ?_, fun H ↦ ?_⟩
  · rw [isOpen_induced_iff] at hs
    rcases hs with ⟨U, hU, rfl⟩
    obtain ⟨I, V, hV, hIU⟩ := isOpen_pi_iff.mp hU t.toFun ht
    set h : ℕ := I.sup List.length
    refine ⟨(2 : ℝ) ^ (-(h : ℤ)), by positivity, fun t' ht' ↦ hIU fun u hu ↦ ?_⟩
    have htrunc := planeTreeDistFun_lt_zpow_iff.mp ht'
    have hu_lt : u.length < h + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hu)
    rw [← PlaneTree.trunc_eq_iff.mp htrunc u hu_lt]
    exact (hV u hu).2
  · rw [isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨ε, hε, hball⟩ := H t ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    have hn' : (2 : ℝ) ^ (-(n : ℤ)) < ε := by
      simpa [zpow_neg, zpow_natCast, one_div] using hn
    let W : Set (List ℕ → ℕ) :=
      ((ulamHarrisBallFinset t.toFun n : Finset (List ℕ)) : Set (List ℕ)).pi
        (fun u ↦ {t.toFun u})
    have hW_open : IsOpen W :=
      isOpen_set_pi (ulamHarrisBallFinset t.toFun n).finite_toSet fun _ _ ↦ isOpen_discrete _
    refine ⟨PlaneTree.toFun ⁻¹' W, fun t' ht' ↦ hball t' ?_,
      isOpen_induced_iff.mpr ⟨W, hW_open, rfl⟩, fun u _ ↦ rfl⟩
    refine (planeTreeDistFun_lt_zpow_iff.mpr ?_).trans hn'
    refine PlaneTree.trunc_eq_iff_ball.mpr fun u hu _ ↦ ?_
    have hmem : u ∈ ulamHarrisBallFinset t.toFun n := by
      rw [mem_ulamHarrisBallFinset] at hu ⊢
      exact ⟨Nat.lt_succ_iff.mp (by omega), hu.2⟩
    exact (ht' u hmem).symm

/-- Ultrametric `MetricSpace` instance on `ProbabilityTheory.PlaneTree` with distance
$d(t, t') = 2^{-\mathrm{commonDepth}(t, t')}$ ($0$ when $t = t'$), whose induced topology agrees
definitionally with the subspace topology from $\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
noncomputable instance instMetricSpacePlaneTree : MetricSpace PlaneTree :=
  @MetricSpace.ofDistTopology PlaneTree
    (TopologicalSpace.induced PlaneTree.toFun inferInstance)
    (fun t t' ↦ @ite ℝ (t = t') (Classical.propDecidable _) 0
      ((2 : ℝ) ^ (-(t.commonDepth t' : ℤ))))
    (fun t ↦ by classical exact planeTreeDistFun_self t)
    (fun t t' ↦ by classical exact planeTreeDistFun_comm t t')
    (fun t₁ t₂ t₃ ↦ by classical exact planeTreeDistFun_triangle t₁ t₂ t₃)
    (fun s ↦ by classical exact isOpen_induced_iff_planeTreeDistFun s)
    (fun t t' h ↦ by classical exact eq_of_planeTreeDistFun_eq_zero t t' h)

/-- Explicit formula for the metric distance on `ProbabilityTheory.PlaneTree`. -/
theorem PlaneTree.dist_def (t t' : PlaneTree) :
    dist t t' = @ite ℝ (t = t') (Classical.propDecidable _) 0
      ((2 : ℝ) ^ (-(t.commonDepth t' : ℤ))) :=
  rfl

/-- Distance between distinct plane trees $t \ne t'$. -/
theorem PlaneTree.dist_eq_of_ne {t t' : PlaneTree} (hne : t ≠ t') :
    dist t t' = (2 : ℝ) ^ (-(t.commonDepth t' : ℤ)) := by
  rw [PlaneTree.dist_def, ite_eq_right hne]

/-- Every pair of plane trees has distance at most $1$. -/
theorem PlaneTree.dist_le_one (t t' : PlaneTree) : dist t t' ≤ 1 := by
  by_cases h : t = t'
  · subst h; simp
  · rw [PlaneTree.dist_eq_of_ne h]
    exact zpow_le_one_of_nonpos₀ one_le_two (by omega)

/-- Closed-ball characterization in `ProbabilityTheory.PlaneTree`:
$\mathrm{dist}(t, t') \le 2^{-h}$ iff `t.trunc h = t'.trunc h`. -/
theorem PlaneTree.dist_le_zpow_iff {t t' : PlaneTree} {h : ℕ} :
    dist t t' ≤ (2 : ℝ) ^ (-(h : ℤ)) ↔ t.trunc h = t'.trunc h := by
  by_cases heq : t = t'
  · subst heq
    simp
  · rw [PlaneTree.dist_eq_of_ne heq,
      zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2),
      PlaneTree.trunc_eq_iff_le_commonDepth heq]
    omega

/-- Open-ball characterization in `ProbabilityTheory.PlaneTree`:
$\mathrm{dist}(t, t') < 2^{-h}$ iff `t.trunc (h + 1) = t'.trunc (h + 1)`. -/
theorem PlaneTree.dist_lt_zpow_iff {t t' : PlaneTree} {h : ℕ} :
    dist t t' < (2 : ℝ) ^ (-(h : ℤ)) ↔ t.trunc (h + 1) = t'.trunc (h + 1) :=
  planeTreeDistFun_lt_zpow_iff

/-- Distance between a plane tree $t$ and its depth-$h$ truncation is at most $2^{-h}$. -/
theorem PlaneTree.dist_trunc_le (t : PlaneTree) (h : ℕ) :
    dist t (t.trunc h) ≤ (2 : ℝ) ^ (-(h : ℤ)) :=
  PlaneTree.dist_le_zpow_iff.mpr (by simp)

/-- Depth-$h$ truncations converge to $t$ in `ProbabilityTheory.PlaneTree` as $h \to \infty$. -/
theorem PlaneTree.tendsto_trunc_atTop (t : PlaneTree) :
    Tendsto (fun h : ℕ ↦ t.trunc h) atTop (𝓝 t) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨H, hH⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  refine ⟨H, fun h hh ↦ ?_⟩
  rw [dist_comm]
  refine (PlaneTree.dist_trunc_le t h).trans_lt ?_
  calc
    (2 : ℝ) ^ (-(h : ℤ)) ≤ (2 : ℝ) ^ (-(H : ℤ)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    _ = (1 / 2 : ℝ) ^ H := by simp [zpow_neg, zpow_natCast, one_div]
    _ < ε := hH

/-- `ProbabilityTheory.PlaneTree` satisfies the ultrametric inequality. -/
instance instIsUltrametricDistPlaneTree : IsUltrametricDist PlaneTree where
  dist_triangle_max t₁ t₂ t₃ := by
    change planeTreeDistFun t₁ t₃ ≤ max (planeTreeDistFun t₁ t₂) (planeTreeDistFun t₂ t₃)
    exact planeTreeDistFun_triangle_max t₁ t₂ t₃

/-- `ProbabilityTheory.PlaneTree.toFun` is a topological inducing map into
$\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
theorem PlaneTree.isInducing_toFun : Topology.IsInducing PlaneTree.toFun :=
  ⟨rfl⟩

/-- `ProbabilityTheory.PlaneTree.toFun` is continuous. -/
@[fun_prop]
theorem PlaneTree.continuous_toFun : Continuous PlaneTree.toFun :=
  PlaneTree.isInducing_toFun.continuous

/-- `ProbabilityTheory.PlaneTree.toFun` is a topological embedding into
$\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
theorem PlaneTree.isEmbedding_toFun : Topology.IsEmbedding PlaneTree.toFun :=
  ⟨PlaneTree.isInducing_toFun, PlaneTree.toFun_injective⟩

private lemma continuous_ulamHarrisAlive (u : List ℕ) :
    Continuous (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u) := by
  induction u with
  | nil =>
    simp_rw [ulamHarrisAlive_nil]
    exact continuous_const
  | cons i v ih =>
    simp_rw [ulamHarrisAlive_cons]
    have hshift : Continuous (ulamHarrisShift [i]) :=
      continuous_pi fun w ↦ continuous_apply ([i] ++ w)
    have h1 : Continuous (fun k : ℕ ↦ decide (i < k)) := continuous_of_discreteTopology
    have h2 : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
    exact h2.comp ((h1.comp (continuous_apply [])).prodMk (ih.comp hshift))

/-- The canonical range of `ProbabilityTheory.PlaneTree.toFun` is closed in
$\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
theorem PlaneTree.isClosed_range_toFun : IsClosed (Set.range PlaneTree.toFun) := by
  have hEq : Set.range PlaneTree.toFun =
      ⋂ u : List ℕ,
        ({ω : List ℕ → ℕ | ulamHarrisAlive ω u = true} ∪
          {ω : List ℕ → ℕ | ω u = (0 : ℕ)}) := by
    rw [range_planeTree_toFun]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, mem_ulamHarrisAliveSet_iff]
    refine forall_congr' fun u ↦ ?_
    tauto
  rw [hEq]
  refine isClosed_iInter fun u ↦ IsClosed.union ?_ ?_
  · exact isClosed_eq (continuous_ulamHarrisAlive u) continuous_const
  · exact isClosed_eq (continuous_apply u : Continuous fun ω : List ℕ → ℕ ↦ ω u) continuous_const

/-- `ProbabilityTheory.PlaneTree.toFun` is a closed embedding into
$\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
theorem PlaneTree.isClosedEmbedding_toFun : Topology.IsClosedEmbedding PlaneTree.toFun :=
  ⟨PlaneTree.isEmbedding_toFun, PlaneTree.isClosed_range_toFun⟩

/-- The canonical projection `ProbabilityTheory.toPlaneTree` from
$\mathrm{List}\;\mathbb{N} \to \mathbb{N}$ to `ProbabilityTheory.PlaneTree` is continuous. -/
@[fun_prop]
theorem continuous_toPlaneTree : Continuous toPlaneTree := by
  rw [PlaneTree.isInducing_toFun.continuous_iff]
  refine continuous_pi fun u ↦ ?_
  change Continuous fun ω : List ℕ → ℕ ↦ (toPlaneTree ω).toFun u
  have hfn : (fun ω : List ℕ → ℕ ↦ (toPlaneTree ω).toFun u) =
      (fun p : Bool × ℕ ↦ if p.1 then p.2 else 0) ∘
        fun ω ↦ (ulamHarrisAlive ω u, ω u) := rfl
  rw [hfn]
  exact continuous_of_discreteTopology.comp
    ((continuous_ulamHarrisAlive u).prodMk (continuous_apply u))

/-- Level-$h$ truncation `PlaneTree.trunc h` is continuous on `ProbabilityTheory.PlaneTree`. -/
@[fun_prop]
theorem PlaneTree.continuous_trunc (h : ℕ) : Continuous (PlaneTree.trunc h) := by
  rw [PlaneTree.isInducing_toFun.continuous_iff]
  refine continuous_pi fun u ↦ ?_
  by_cases hu : u.length < h
  · have hfn : (fun t : PlaneTree ↦ (t.trunc h).toFun u) = fun t ↦ t.toFun u := by
      ext t; simp [hu]
    rw [Function.comp_def, hfn]
    exact (continuous_apply u).comp PlaneTree.continuous_toFun
  · have hfn : (fun t : PlaneTree ↦ (t.trunc h).toFun u) = fun _ ↦ 0 := by
      ext t; simp [hu]
    rw [Function.comp_def, hfn]
    exact continuous_const

/-- `ProbabilityTheory.PlaneTree` is a complete metric space. -/
instance instCompleteSpacePlaneTree : CompleteSpace PlaneTree := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) (fun _ ↦ by positivity) fun u hu ↦ ?_
  have hagree : ∀ n m k : ℕ, n ≤ m → n ≤ k → ∀ w : List ℕ, w.length ≤ n →
      (u m).toFun w = (u k).toFun w := fun n m k hm hk w hw ↦
    PlaneTree.trunc_eq_iff.mp (PlaneTree.dist_lt_zpow_iff.mp (hu n m k hm hk)) w (by omega)
  let ωlim : List ℕ → ℕ := fun w ↦ (u w.length).toFun w
  have halive : ∀ n : ℕ, ∀ w : List ℕ, w.length ≤ n →
      ulamHarrisAlive ωlim w = ulamHarrisAlive (u n).toFun w := fun n w hw ↦ by
    refine ulamHarrisAlive_congr_of_length_lt fun v hv ↦ ?_
    exact hagree v.length v.length n le_rfl (by omega) v le_rfl
  let tlim : PlaneTree :=
    { toFun := ωlim
      zero_of_not_alive := fun w hw ↦ by
        rw [mem_ulamHarrisAliveSet_iff, halive w.length w le_rfl] at hw
        exact (u w.length).zero_of_not_alive w (by simpa [mem_ulamHarrisAliveSet_iff] using hw) }
  refine ⟨tlim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
  refine ⟨N, fun m hm ↦ ?_⟩
  have htrunc : (u m).trunc (N + 1) = tlim.trunc (N + 1) := by
    refine PlaneTree.trunc_eq_iff.mpr fun w hw ↦ ?_
    change (u m).toFun w = (u w.length).toFun w
    exact hagree w.length m w.length (by omega) le_rfl w le_rfl
  refine (PlaneTree.dist_lt_zpow_iff.mpr htrunc).trans ?_
  simpa [zpow_neg, zpow_natCast, one_div] using hN

/-- `ProbabilityTheory.PlaneTree` is second-countable. -/
instance instSecondCountableTopologyPlaneTree : SecondCountableTopology PlaneTree :=
  PlaneTree.isInducing_toFun.secondCountableTopology

/-- `ProbabilityTheory.PlaneTree` is a Polish space. -/
instance instPolishSpacePlaneTree : PolishSpace PlaneTree := inferInstance

/-- Subspace measurable structure on `ProbabilityTheory.PlaneTree` induced from the product
$\sigma$-algebra on $\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
instance instMeasurableSpacePlaneTree : MeasurableSpace PlaneTree :=
  MeasurableSpace.comap PlaneTree.toFun inferInstance

/-- `ProbabilityTheory.PlaneTree.toFun` is a measurable embedding into
$\mathrm{List}\;\mathbb{N} \to \mathbb{N}$. -/
theorem PlaneTree.measurableEmbedding_toFun : MeasurableEmbedding PlaneTree.toFun where
  injective := PlaneTree.toFun_injective
  measurable := measurable_iff_comap_le.mpr le_rfl
  measurableSet_image' := by
    rintro s ⟨t, ht, rfl⟩
    rw [Set.image_preimage_eq_inter_range]
    exact ht.inter PlaneTree.isClosed_range_toFun.measurableSet

/-- The subspace $\sigma$-algebra on `ProbabilityTheory.PlaneTree` agrees with its Borel
$\sigma$-algebra (`BorelSpace`). -/
instance instBorelSpacePlaneTree : BorelSpace PlaneTree :=
  PlaneTree.measurableEmbedding_toFun.borelSpace PlaneTree.isInducing_toFun

/-- `ProbabilityTheory.PlaneTree.toFun` is measurable. -/
@[fun_prop]
theorem PlaneTree.measurable_toFun : Measurable PlaneTree.toFun :=
  PlaneTree.measurableEmbedding_toFun.measurable

/-- `ProbabilityTheory.toPlaneTree` is measurable from $\mathrm{List}\;\mathbb{N} \to
\mathbb{N}$ to `ProbabilityTheory.PlaneTree`. -/
@[fun_prop]
theorem measurable_toPlaneTree : Measurable toPlaneTree :=
  continuous_toPlaneTree.measurable

/-- Level-$h$ truncation `PlaneTree.trunc h` is measurable. -/
@[fun_prop]
theorem PlaneTree.measurable_trunc (h : ℕ) : Measurable (PlaneTree.trunc h) :=
  (PlaneTree.continuous_trunc h).measurable

end PolishUltrametric

/-! ### 4. Finite vs. infinite plane trees and bijection with finite rooted ordered trees -/

section FiniteAndInfiniteTrees

/-- A plane tree $t$ is finite if its alive Ulam–Harris vertex set $\mathcal{T}(t)$ is finite. -/
def PlaneTree.IsFinite (t : PlaneTree) : Prop :=
  (ulamHarrisAliveSet t.toFun).Finite

/-- A plane tree $t$ is infinite if it is not finite. -/
def PlaneTree.IsInfinite (t : PlaneTree) : Prop :=
  ¬ t.IsFinite

/-- Characterization of `ProbabilityTheory.PlaneTree.IsFinite`. -/
@[simp, grind =]
theorem PlaneTree.isFinite_iff (t : PlaneTree) :
    t.IsFinite ↔ (ulamHarrisAliveSet t.toFun).Finite := Iff.rfl

/-- Characterization of `ProbabilityTheory.PlaneTree.IsInfinite`. -/
@[simp, grind =]
theorem PlaneTree.isInfinite_iff (t : PlaneTree) :
    t.IsInfinite ↔ (ulamHarrisAliveSet t.toFun).Infinite := Iff.rfl

/-- König finiteness equivalence: a `ProbabilityTheory.PlaneTree` is finite iff it admits no
infinite alive Ulam–Harris ray. -/
theorem PlaneTree.isFinite_iff_not_hasInfiniteUlamHarrisRay (t : PlaneTree) :
    t.IsFinite ↔ ¬ HasInfiniteUlamHarrisRay t.toFun := by
  rw [PlaneTree.isFinite_iff, hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet,
    Set.Infinite, not_not]

/-- A `ProbabilityTheory.PlaneTree` is infinite iff it admits an infinite alive Ulam–Harris
ray. -/
theorem PlaneTree.isInfinite_iff_hasInfiniteUlamHarrisRay (t : PlaneTree) :
    t.IsInfinite ↔ HasInfiniteUlamHarrisRay t.toFun := by
  rw [PlaneTree.isInfinite_iff, ← hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet]

/-- Extinction-level characterization of finiteness: `t.IsFinite` iff some generation size
`ulamHarrisGenSize t.toFun n` vanishes. -/
theorem PlaneTree.isFinite_iff_exists_ulamHarrisGenSize_eq_zero (t : PlaneTree) :
    t.IsFinite ↔ ∃ n : ℕ, ulamHarrisGenSize t.toFun n = 0 := by
  rw [PlaneTree.isFinite_iff,
    ← not_not (a := (ulamHarrisAliveSet t.toFun).Finite)]
  change ¬ (ulamHarrisAliveSet t.toFun).Infinite ↔ _
  rw [infinite_ulamHarrisAliveSet_iff_forall_ulamHarrisGenSize_pos]
  push Not
  simp

/-- Every level-$h$ truncation `t.trunc h` is a finite plane tree. -/
theorem PlaneTree.isFinite_trunc (h : ℕ) (t : PlaneTree) : (t.trunc h).IsFinite := by
  rw [PlaneTree.isFinite_iff]
  refine (ulamHarrisBallFinset t.toFun h).finite_toSet.subset fun u hu ↦ ?_
  rw [PlaneTree.ulamHarrisAliveSet_trunc, Set.mem_ofPred_eq] at hu
  rw [Finset.mem_coe, mem_ulamHarrisBallFinset]
  exact ⟨hu.2, hu.1⟩

/-- The finite set of alive Ulam–Harris words associated with a finite `PlaneTree`. -/
noncomputable def PlaneTree.toFinset (t : PlaneTree) (ht : t.IsFinite) : Finset (List ℕ) :=
  ((PlaneTree.isFinite_iff t).mp ht).toFinset

/-- Membership characterization for `ProbabilityTheory.PlaneTree.toFinset`. -/
@[simp]
theorem PlaneTree.mem_toFinset {t : PlaneTree} (ht : t.IsFinite) {u : List ℕ} :
    u ∈ t.toFinset ht ↔ u ∈ ulamHarrisAliveSet t.toFun :=
  Set.Finite.mem_toFinset ((PlaneTree.isFinite_iff t).mp ht)

/-- Coercion to `Set` for `ProbabilityTheory.PlaneTree.toFinset`. -/
@[simp]
theorem PlaneTree.coe_toFinset {t : PlaneTree} (ht : t.IsFinite) :
    (t.toFinset ht : Set (List ℕ)) = ulamHarrisAliveSet t.toFun :=
  Set.Finite.coe_toFinset ((PlaneTree.isFinite_iff t).mp ht)

/-- For any finite `ProbabilityTheory.PlaneTree`, its alive finset is a rooted ordered tree
(`ProbabilityTheory.IsRootedOrderedTree`). -/
theorem PlaneTree.isRootedOrderedTree_toFinset {t : PlaneTree} (ht : t.IsFinite) :
    IsRootedOrderedTree (t.toFinset ht) := by
  refine ⟨?_, fun u v huv hv ↦ ?_, fun u i j hj hij ↦ ?_⟩
  · rw [PlaneTree.mem_toFinset]
    exact nil_mem_ulamHarrisAliveSet t.toFun
  · rw [PlaneTree.mem_toFinset] at hv ⊢
    exact mem_ulamHarrisAliveSet_of_prefix huv hv
  · rw [PlaneTree.mem_toFinset] at hj ⊢
    rw [mem_ulamHarrisAliveSet_snoc_iff] at hj ⊢
    exact ⟨hj.1, lt_trans hij hj.2⟩

/-- A `ProbabilityTheory.PlaneTree` is finite iff its alive vertex set equals a finite rooted
ordered tree (`ProbabilityTheory.IsRootedOrderedTree`). -/
theorem PlaneTree.isFinite_iff_exists_isRootedOrderedTree (t : PlaneTree) :
    t.IsFinite ↔
      ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧
        ulamHarrisAliveSet t.toFun = (V : Set (List ℕ)) :=
  ⟨fun ht ↦ ⟨t.toFinset ht, PlaneTree.isRootedOrderedTree_toFinset ht,
      (PlaneTree.coe_toFinset ht).symm⟩,
    fun ⟨V, _, hV⟩ ↦ by rw [PlaneTree.isFinite_iff, hV]; exact V.finite_toSet⟩

/-- Offspring count vanishes outside a finite rooted ordered tree. -/
theorem treeOffspringCount_eq_zero_of_notMem {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) {u : List ℕ} (hu : u ∉ V) :
    treeOffspringCount V u = 0 := by
  rw [treeOffspringCount_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_treeChildIndices_iff] at hj
  exact hu (hV.2.1 ⟨[j], rfl⟩ hj)

/-- The alive set of `treeOffspringCount V` coincides with `V` for any rooted ordered tree `V`. -/
theorem ulamHarrisAliveSet_treeOffspringCount {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    ulamHarrisAliveSet (treeOffspringCount V) = (V : Set (List ℕ)) :=
  (hV.ulamHarrisAliveSet_eq_coe_iff (treeOffspringCount V)).mpr fun _ _ ↦ rfl

/-- Canonical bijection between finite `ProbabilityTheory.PlaneTree`s and finite rooted ordered
trees (`ProbabilityTheory.IsRootedOrderedTree`). -/
noncomputable def finitePlaneTreeEquiv :
    {t : PlaneTree // t.IsFinite} ≃ {V : Finset (List ℕ) // IsRootedOrderedTree V} where
  toFun t := ⟨t.val.toFinset t.property, PlaneTree.isRootedOrderedTree_toFinset t.property⟩
  invFun V :=
    ⟨{ toFun := treeOffspringCount V.val
       zero_of_not_alive := fun u hu ↦ by
         rw [ulamHarrisAliveSet_treeOffspringCount V.property, Finset.mem_coe] at hu
         exact treeOffspringCount_eq_zero_of_notMem V.property hu },
     by
       rw [PlaneTree.isFinite_iff, ulamHarrisAliveSet_treeOffspringCount V.property]
       exact V.val.finite_toSet⟩
  left_inv t := by
    apply Subtype.ext
    ext u
    dsimp only
    have hV := PlaneTree.isRootedOrderedTree_toFinset t.property
    by_cases hu : u ∈ t.val.toFinset t.property
    · have hmatch := (hV.ulamHarrisAliveSet_eq_coe_iff t.val.toFun).mp
        (PlaneTree.coe_toFinset t.property).symm
      exact (hmatch u hu).symm
    · rw [treeOffspringCount_eq_zero_of_notMem hV hu]
      rw [PlaneTree.mem_toFinset] at hu
      exact (t.val.zero_of_not_alive u hu).symm
  right_inv V := by
    apply Subtype.ext
    ext u
    dsimp only
    rw [PlaneTree.mem_toFinset, ulamHarrisAliveSet_treeOffspringCount V.property, Finset.mem_coe]

/-- Alive-set correspondence under `ProbabilityTheory.finitePlaneTreeEquiv`. -/
theorem ulamHarrisAliveSet_eq_finitePlaneTreeEquiv (t : {t : PlaneTree // t.IsFinite}) :
    ulamHarrisAliveSet t.val.toFun = ((finitePlaneTreeEquiv t).val : Set (List ℕ)) :=
  (PlaneTree.coe_toFinset t.property).symm

/-- `ProbabilityTheory.finitePlaneTreeEquiv` preserves vertex offspring counts everywhere on
$\mathrm{List}\;\mathbb{N}$. -/
theorem treeOffspringCount_finitePlaneTreeEquiv (t : {t : PlaneTree // t.IsFinite})
    (u : List ℕ) :
    treeOffspringCount (finitePlaneTreeEquiv t).val u = t.val.toFun u := by
  have hV := (finitePlaneTreeEquiv t).property
  by_cases hu : u ∈ (finitePlaneTreeEquiv t).val
  · exact ((hV.ulamHarrisAliveSet_eq_coe_iff t.val.toFun).mp
      (ulamHarrisAliveSet_eq_finitePlaneTreeEquiv t) u hu).symm
  · rw [treeOffspringCount_eq_zero_of_notMem hV hu]
    have hu' : u ∉ ulamHarrisAliveSet t.val.toFun := by
      rwa [ulamHarrisAliveSet_eq_finitePlaneTreeEquiv t, Finset.mem_coe]
    exact (t.val.zero_of_not_alive u hu').symm

/-- `ProbabilityTheory.finitePlaneTreeEquiv` preserves vertex cardinality (tree size). -/
theorem card_finitePlaneTreeEquiv (t : {t : PlaneTree // t.IsFinite}) :
    (finitePlaneTreeEquiv t).val.card = (ulamHarrisAliveSet t.val.toFun).ncard := by
  rw [ulamHarrisAliveSet_eq_finitePlaneTreeEquiv t, Set.ncard_coe_finset]

/-- Inverse-map evaluation of `ProbabilityTheory.finitePlaneTreeEquiv`. -/
@[simp]
theorem finitePlaneTreeEquiv_symm_toFun (V : {V : Finset (List ℕ) // IsRootedOrderedTree V})
    (u : List ℕ) :
    (finitePlaneTreeEquiv.symm V).val.toFun u = treeOffspringCount V.val u := rfl

/-- Alive set of `finitePlaneTreeEquiv.symm V`. -/
@[simp]
theorem ulamHarrisAliveSet_finitePlaneTreeEquiv_symm
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V}) :
    ulamHarrisAliveSet (finitePlaneTreeEquiv.symm V).val.toFun = (V.val : Set (List ℕ)) :=
  ulamHarrisAliveSet_treeOffspringCount V.property

/-- The subtype of finite `ProbabilityTheory.PlaneTree`s is countable. -/
instance instCountableSubtypeIsFinite : Countable {t : PlaneTree // t.IsFinite} :=
  finitePlaneTreeEquiv.countable_iff.mpr inferInstance

/-- The set of finite `ProbabilityTheory.PlaneTree`s is countable. -/
theorem countable_isFinite : ({t : PlaneTree | t.IsFinite}).Countable :=
  Set.countable_coe_iff.mp instCountableSubtypeIsFinite

/-- The set of finite `ProbabilityTheory.PlaneTree`s is Borel measurable (as a countable union
of singletons). -/
theorem measurableSet_isFinite : MeasurableSet {t : PlaneTree | t.IsFinite} := by
  have hEq : {t : PlaneTree | t.IsFinite} =
      ⋃ t : {t : PlaneTree // t.IsFinite}, ({t.val} : Set _) :=
    by ext x; simp
  rw [hEq]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _

/-- The set of infinite `ProbabilityTheory.PlaneTree`s is Borel measurable. -/
theorem measurableSet_isInfinite : MeasurableSet {t : PlaneTree | t.IsInfinite} :=
  measurableSet_isFinite.compl

end FiniteAndInfiniteTrees

/-! ### 5. Galton–Watson plane-tree measure: finite weights, atomlessness on infinite trees,
and extinction -/

section GWPlaneTreeMeasure

/-- The Galton–Watson probability measure on the Polish space `ProbabilityTheory.PlaneTree`,
defined as the pushforward of `ProbabilityTheory.gwTreeMeasure` $\mu$ along
`ProbabilityTheory.toPlaneTree`. -/
noncomputable def gwPlaneTreeMeasure (μ : Measure ℕ) : Measure PlaneTree :=
  (gwTreeMeasure μ).map toPlaneTree

/-- Definitional unfolding of `ProbabilityTheory.gwPlaneTreeMeasure`. -/
theorem gwPlaneTreeMeasure_def (μ : Measure ℕ) :
    gwPlaneTreeMeasure μ = (gwTreeMeasure μ).map toPlaneTree := rfl

/-- Whenever $\mu$ is a probability measure on $\mathbb{N}$, `ProbabilityTheory.gwPlaneTreeMeasure`
$\mu$ is a probability measure on `ProbabilityTheory.PlaneTree`. -/
instance instIsProbabilityMeasureGwPlaneTreeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (gwPlaneTreeMeasure μ) := by
  rw [gwPlaneTreeMeasure_def]
  infer_instance

private lemma preimage_toPlaneTree_singleton_of_isRootedOrderedTree {t : PlaneTree}
    {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V)
    (htV : ulamHarrisAliveSet t.toFun = (V : Set (List ℕ))) :
    toPlaneTree ⁻¹' {t} = (V : Set (List ℕ)).pi (fun u ↦ {treeOffspringCount V u}) := by
  ext ω
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi]
  refine ⟨fun h u hu ↦ ?_, fun h ↦ ?_⟩
  · have halive : ulamHarrisAliveSet ω = (V : Set (List ℕ)) := by
      rw [← ulamHarrisAliveSet_toPlaneTree ω, h, htV]
    exact (hV.ulamHarrisAliveSet_eq_coe_iff ω).mp halive u hu
  · have halive : ulamHarrisAliveSet ω = (V : Set (List ℕ)) :=
      (hV.ulamHarrisAliveSet_eq_coe_iff ω).mpr h
    ext u
    rw [toPlaneTree_toFun]
    split_ifs with hu
    · have huV : u ∈ V := by
        rw [← Finset.mem_coe, ← halive, mem_ulamHarrisAliveSet_iff]
        exact hu
      have hmatch := (hV.ulamHarrisAliveSet_eq_coe_iff t.toFun).mp htV
      rw [h u huV, hmatch u huV]
    · have hu_not : u ∉ ulamHarrisAliveSet t.toFun := by
        rw [htV, ← halive, mem_ulamHarrisAliveSet_iff]
        exact hu
      exact (t.zero_of_not_alive u hu_not).symm

/-- Exact singleton mass (in $\mathbb{R}_{\ge 0}^\infty$) on a finite plane tree $t$ with alive
vertex finset $V$. -/
theorem gwPlaneTreeMeasure_singleton_of_isRootedOrderedTree (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {t : PlaneTree} {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (htV : ulamHarrisAliveSet t.toFun = (V : Set (List ℕ))) :
    gwPlaneTreeMeasure μ {t} = ∏ u ∈ V, μ {treeOffspringCount V u} := by
  rw [gwPlaneTreeMeasure_def,
    Measure.map_apply measurable_toPlaneTree (measurableSet_singleton t),
    preimage_toPlaneTree_singleton_of_isRootedOrderedTree hV htV, gwTreeMeasure_def,
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]

/-- Exact singleton probability of a finite `ProbabilityTheory.PlaneTree` $t$ equals the
Galton–Watson tree weight `ProbabilityTheory.gwTreeWeight` of its associated finite rooted ordered
tree. -/
theorem gwPlaneTreeMeasure_real_singleton_of_isFinite (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : PlaneTree} (ht : t.IsFinite) :
    (gwPlaneTreeMeasure μ).real {t} =
      gwTreeWeight μ (finitePlaneTreeEquiv ⟨t, ht⟩).val := by
  have hV := (finitePlaneTreeEquiv ⟨t, ht⟩).property
  have htV := ulamHarrisAliveSet_eq_finitePlaneTreeEquiv ⟨t, ht⟩
  rw [Measure.real, gwPlaneTreeMeasure_singleton_of_isRootedOrderedTree μ hV htV,
    ENNReal.toReal_prod, gwTreeWeight_apply]
  rfl

/-- Exact singleton probability on the image of `finitePlaneTreeEquiv.symm V`. -/
@[simp]
theorem gwPlaneTreeMeasure_real_singleton_finitePlaneTreeEquiv_symm (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (V : {V : Finset (List ℕ) // IsRootedOrderedTree V}) :
    (gwPlaneTreeMeasure μ).real {(finitePlaneTreeEquiv.symm V).val} = gwTreeWeight μ V.val := by
  rw [gwPlaneTreeMeasure_real_singleton_of_isFinite μ (finitePlaneTreeEquiv.symm V).property,
    Equiv.apply_symm_apply]

/-- Fiberwise grouping of `ProbabilityTheory.gwTreeWeight` over any finset containing all
offspring counts of $V$. -/
theorem gwTreeWeight_eq_prod_of_subset (μ : Measure ℕ) {V : Finset (List ℕ)} {S : Finset ℕ}
    (hVS : ∀ u ∈ V, treeOffspringCount V u ∈ S) :
    gwTreeWeight μ V =
      ∏ j ∈ S, (μ.real {j}) ^ (V.filter fun u ↦ treeOffspringCount V u = j).card := by
  classical
  rw [gwTreeWeight_apply, ← Finset.prod_fiberwise_of_maps_to' (t := S)
    (g := treeOffspringCount V) hVS (fun j ↦ μ.real {j})]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_const]

/-- Fiberwise grouping of `ProbabilityTheory.gwTreeWeight` over realized offspring counts. -/
theorem gwTreeWeight_eq_prod_image (μ : Measure ℕ) (V : Finset (List ℕ)) :
    gwTreeWeight μ V =
      ∏ j ∈ V.image (treeOffspringCount V),
        (μ.real {j}) ^ (V.filter fun u ↦ treeOffspringCount V u = j).card := by
  classical
  exact gwTreeWeight_eq_prod_of_subset μ fun _ hu ↦ Finset.mem_image_of_mem _ hu

/-- For a finite rooted ordered tree $V$, all offspring counts satisfy $k_u(V) < |V|$, giving
$W_\mu(V) = \prod_{j < |V|} \mu_{\mathbb{R}}(\{j\})^{k_j(V)}$. -/
theorem gwTreeWeight_eq_prod_range_card (μ : Measure ℕ) {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    gwTreeWeight μ V =
      ∏ j ∈ Finset.range V.card,
        (μ.real {j}) ^ (V.filter fun u ↦ treeOffspringCount V u = j).card := by
  refine gwTreeWeight_eq_prod_of_subset μ fun u _ ↦ ?_
  rw [Finset.mem_range]
  have hsub : (treeChildIndices V u).image (fun i ↦ u ++ [i]) ⊆ V.erase [] := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    exact Finset.mem_erase.mpr ⟨by simp, mem_treeChildIndices_iff.mp hi⟩
  have hcard : treeOffspringCount V u ≤ (V.erase []).card := by
    rw [treeOffspringCount_apply,
      ← Finset.card_image_of_injective _ fun _ _ h ↦
        List.singleton_inj.mp (List.append_cancel_left h)]
    exact Finset.card_le_card hsub
  have hroot : ([] : List ℕ) ∈ V := hV.1
  rw [Finset.card_erase_of_mem hroot] at hcard
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨[], hroot⟩
  omega

/-- Infinite-product form of `ProbabilityTheory.gwTreeWeight` grouped by offspring count $j \in
\mathbb{N}$: $W_\mu(V) = \prod'_{j : \mathbb{N}} \mu_{\mathbb{R}}(\{j\})^{k_j(V)}$. -/
theorem gwTreeWeight_eq_tprod (μ : Measure ℕ) (V : Finset (List ℕ)) :
    gwTreeWeight μ V =
      ∏' j : ℕ, (μ.real {j}) ^ (V.filter fun u ↦ treeOffspringCount V u = j).card := by
  classical
  rw [gwTreeWeight_eq_prod_image μ V, tprod_eq_prod]
  intro j hj
  have hzero : (V.filter fun u ↦ treeOffspringCount V u = j).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hju
    exact hj (Finset.mem_image.mpr ⟨u, hu, hju⟩)
  rw [hzero, pow_zero]

/-- Offspring-histogram singleton mass formula on finite `ProbabilityTheory.PlaneTree`s:
$\mathbb{P}_\mu(\{t\}) = \prod'_{j : \mathbb{N}} \mu_{\mathbb{R}}(\{j\})^{k_j(V)}$ where $V$ is
the finite rooted ordered tree associated with $t$. -/
theorem gwPlaneTreeMeasure_real_singleton_eq_prod_offspring (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {t : PlaneTree} (ht : t.IsFinite) :
    (gwPlaneTreeMeasure μ).real {t} =
      ∏' j : ℕ,
        (μ.real {j}) ^
          ((finitePlaneTreeEquiv ⟨t, ht⟩).val.filter fun u ↦
            treeOffspringCount (finitePlaneTreeEquiv ⟨t, ht⟩).val u = j).card := by
  rw [gwPlaneTreeMeasure_real_singleton_of_isFinite μ ht, gwTreeWeight_eq_tprod]

private lemma exists_le_lt_one_of_forall_lt_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : ∀ j : ℕ, μ {j} < 1) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ ∀ j : ℕ, μ.real {j} ≤ p := by
  have hsum_enn : ∑' k : ℕ, μ {k} = 1 := by
    rw [← measure_iUnion (fun _ _ h ↦ Set.disjoint_singleton.mpr h)
      fun _ ↦ measurableSet_singleton _, Set.iUnion_of_singleton, measure_univ]
  have htsum : HasSum (fun k : ℕ ↦ μ.real {k}) 1 := by
    have hsum : Summable (fun k : ℕ ↦ μ.real {k}) :=
      ENNReal.summable_toReal (by rw [hsum_enn]; simp)
    have h1 : ∑' k : ℕ, μ.real {k} = 1 := by
      simp_rw [Measure.real]
      rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, hsum_enn, ENNReal.toReal_one]
    exact h1 ▸ hsum.hasSum
  obtain ⟨N, hN⟩ :=
    ((htsum.tendsto_sum_nat).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hNpos : 0 ∈ Finset.range N := Finset.mem_range.mpr (by
    by_contra! hN0
    have : N = 0 := Nat.le_zero.mp hN0
    subst this; norm_num at hN)
  have hNne : (Finset.range N).Nonempty := ⟨0, hNpos⟩
  let s : ℝ := (Finset.range N).sup' hNne (fun k ↦ μ.real {k})
  have hs_nn : 0 ≤ s := le_trans measureReal_nonneg (Finset.le_sup' (fun k ↦ μ.real {k}) hNpos)
  have hs_lt : s < 1 := by
    dsimp only [s]
    rw [Finset.sup'_lt_iff]
    intro k _
    rw [Measure.real]
    exact (ENNReal.toReal_strict_mono ENNReal.one_ne_top (hμ k)).trans_eq ENNReal.toReal_one
  refine ⟨max s (1 / 2), le_max_of_le_left hs_nn, max_lt hs_lt (by norm_num), fun j ↦ ?_⟩
  by_cases hj : j ∈ Finset.range N
  · exact le_max_of_le_left (Finset.le_sup' (fun k ↦ μ.real {k}) hj)
  · have hdisj : Disjoint (Finset.range N : Set ℕ) {j} := by
      rw [Finset.coe_range, Set.disjoint_singleton_right]
      simpa [Finset.mem_range] using hj
    have hcoe : (Finset.range N : Set ℕ) = ⋃ k ∈ Finset.range N, ({k} : Set ℕ) := by
      ext k; simp
    have hsum_range : (∑ k ∈ Finset.range N, μ.real {k}) + μ.real {j} =
        μ.real ((Finset.range N : Set ℕ) ∪ {j}) := by
      rw [measureReal_union hdisj (measurableSet_singleton j), hcoe, measureReal_biUnion_finset]
      · exact fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
      · exact fun _ _ ↦ measurableSet_singleton _
    have hle1 : μ.real ((Finset.range N : Set ℕ) ∪ {j}) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith [le_max_right s (1 / 2)]

/-- An infinite `ProbabilityTheory.PlaneTree` carries zero point mass under
`ProbabilityTheory.gwPlaneTreeMeasure` $\mu$ whenever $\mu$ has no unit atom
($\forall j, \mu(\{j\}) < 1$). -/
theorem gwPlaneTreeMeasure_singleton_eq_zero_of_isInfinite (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hμ : ∀ j : ℕ, μ {j} < 1) {t : PlaneTree} (ht : t.IsInfinite) :
    gwPlaneTreeMeasure μ {t} = 0 := by
  rw [PlaneTree.isInfinite_iff] at ht
  obtain ⟨p, hp0, hp1, hle⟩ := exists_le_lt_one_of_forall_lt_one μ hμ
  have hreal_zero : (gwPlaneTreeMeasure μ).real {t} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have hpow : ∀ n : ℕ, (gwPlaneTreeMeasure μ).real {t} ≤ p ^ n := fun n ↦ by
      obtain ⟨F, hF_sub, hF_card⟩ := ht.exists_subset_card_eq n
      have hpre : toPlaneTree ⁻¹' {t} ⊆ (F : Set (List ℕ)).pi (fun u ↦ {t.toFun u}) := by
        intro ω hω u hu
        have heq : toPlaneTree ω = t := Set.mem_preimage.mp hω
        have hmem : u ∈ ulamHarrisAliveSet ω := by
          rw [← ulamHarrisAliveSet_toPlaneTree ω, heq]
          exact hF_sub hu
        have htu : (toPlaneTree ω).toFun u = t.toFun u := by rw [heq]
        rwa [toPlaneTree_toFun, ite_eq_left (mem_ulamHarrisAliveSet_iff.mp hmem)] at htu
      have hm : gwPlaneTreeMeasure μ {t} ≤ ∏ u ∈ F, μ {t.toFun u} := by
        rw [gwPlaneTreeMeasure_def,
          Measure.map_apply measurable_toPlaneTree (measurableSet_singleton t),
          ← Measure.infinitePi_pi (fun _ : List ℕ ↦ μ) fun _ _ ↦ measurableSet_singleton _,
          ← gwTreeMeasure_def]
        exact measure_mono hpre
      have hm_real : (gwPlaneTreeMeasure μ).real {t} ≤ ∏ u ∈ F, μ.real {t.toFun u} := by
        simp only [Measure.real, ← ENNReal.toReal_prod]
        exact ENNReal.toReal_mono (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _) hm
      refine hm_real.trans ?_
      calc
        ∏ u ∈ F, μ.real {t.toFun u} ≤ ∏ _u ∈ F, p := by
          gcongr with u _
          exact hle (t.toFun u)
        _ = p ^ n := by rw [Finset.prod_const, hF_card]
    exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1) hpow
  rwa [Measure.real, ENNReal.toReal_eq_zero_iff,
    or_iff_left (measure_ne_top _ _)] at hreal_zero

/-- Characterization of non-Dirac probability measures on $\mathbb{N}$ via strict sub-unity
singleton masses. -/
theorem forall_measure_singleton_lt_one_iff_ne_dirac (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (∀ j : ℕ, μ {j} < 1) ↔ ∀ j : ℕ, μ ≠ Measure.dirac j := by
  refine ⟨fun h j heq ↦ ?_, fun h j ↦ ?_⟩
  · have hlt := h j
    rw [heq, Measure.dirac_apply' _ (measurableSet_singleton j)] at hlt
    simp at hlt
  · refine lt_of_le_of_ne (prob_le_one) fun heq1 ↦ h j ?_
    ext s _
    by_cases hj : j ∈ s
    · rw [Measure.dirac_apply_of_mem hj]
      exact le_antisymm prob_le_one
        (heq1.symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hj)))
    · rw [Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem hj]
      have hcompl : μ ({j}ᶜ) = 0 := by
        rw [prob_compl_eq_zero_iff (measurableSet_singleton j)]
        exact heq1
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hj) hcompl

/-- An infinite `ProbabilityTheory.PlaneTree` carries zero point mass under
`ProbabilityTheory.gwPlaneTreeMeasure` $\mu$ whenever $\mu$ is not a Dirac mass. -/
theorem gwPlaneTreeMeasure_singleton_eq_zero_of_ne_dirac (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : ∀ j : ℕ, μ ≠ Measure.dirac j) {t : PlaneTree} (ht : t.IsInfinite) :
    gwPlaneTreeMeasure μ {t} = 0 :=
  gwPlaneTreeMeasure_singleton_eq_zero_of_isInfinite μ
    ((forall_measure_singleton_lt_one_iff_ne_dirac μ).mpr hμ) ht

/-- Extinction-probability identity on `ProbabilityTheory.PlaneTree`:
`(gwPlaneTreeMeasure μ).real {t | t.IsFinite} = gwExtinctionProb μ`. -/
theorem gwPlaneTreeMeasure_real_isFinite (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (gwPlaneTreeMeasure μ).real {t : PlaneTree | t.IsFinite} = gwExtinctionProb μ := by
  have hpre : toPlaneTree ⁻¹' {t : PlaneTree | t.IsFinite} =
      {ω : List ℕ → ℕ | HasInfiniteUlamHarrisRay ω}ᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, PlaneTree.isFinite_iff,
      ulamHarrisAliveSet_toPlaneTree, Set.mem_compl_iff,
      hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet, Set.Infinite, not_not]
  rw [gwPlaneTreeMeasure_def, Measure.real,
    Measure.map_apply measurable_toPlaneTree measurableSet_isFinite, hpre,
    ← Measure.real, probReal_compl_eq_one_sub measurableSet_hasInfiniteUlamHarrisRay,
    gwTreeMeasure_real_hasInfiniteUlamHarrisRay, gwSurvivalProb_def]
  ring

/-- Survival-probability identity on `ProbabilityTheory.PlaneTree`:
`(gwPlaneTreeMeasure μ).real {t | t.IsInfinite} = gwSurvivalProb μ`. -/
theorem gwPlaneTreeMeasure_real_isInfinite (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (gwPlaneTreeMeasure μ).real {t : PlaneTree | t.IsInfinite} = gwSurvivalProb μ := by
  have hEq : {t : PlaneTree | t.IsInfinite} = {t : PlaneTree | t.IsFinite}ᶜ := rfl
  rw [hEq, probReal_compl_eq_one_sub measurableSet_isFinite,
    gwPlaneTreeMeasure_real_isFinite, gwSurvivalProb_def]

/-- Sum of Galton–Watson tree weights over all finite rooted ordered trees equals the
extinction probability: $\sum_{V} W_\mu(V) = q_{\mathrm{ext}}(\mu)$. -/
theorem tsum_gwTreeWeight_eq_gwExtinctionProb (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (∑' V : {V : Finset (List ℕ) // IsRootedOrderedTree V}, gwTreeWeight μ V.val) =
      gwExtinctionProb μ := by
  have hEq : {t : PlaneTree | t.IsFinite} =
      ⋃ t : {t : PlaneTree // t.IsFinite}, ({t.val} : Set PlaneTree) := by ext x; simp
  have hmeas : gwPlaneTreeMeasure μ {t : PlaneTree | t.IsFinite} =
      ∑' t : {t : PlaneTree // t.IsFinite}, gwPlaneTreeMeasure μ {t.val} := by
    rw [hEq]
    exact measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hne))
      fun _ ↦ measurableSet_singleton _
  have hreal : ∀ a : {t : PlaneTree // t.IsFinite},
      ((gwPlaneTreeMeasure μ) {a.val}).toReal = (gwPlaneTreeMeasure μ).real {a.val} := fun _ ↦ rfl
  rw [← gwPlaneTreeMeasure_real_isFinite μ, Measure.real, hmeas,
    ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]
  simp_rw [hreal]
  rw [← finitePlaneTreeEquiv.symm.tsum_eq
      (fun t : {t : PlaneTree // t.IsFinite} ↦ (gwPlaneTreeMeasure μ).real {t.val})]
  exact tsum_congr fun V ↦ (gwPlaneTreeMeasure_real_singleton_finitePlaneTreeEquiv_symm μ V).symm

end GWPlaneTreeMeasure

/-! ### 6. Non-vacuity, distance, and separation witnesses -/

section Witnesses

/-- Cherry tree: root `[]` with two child leaves `[0]` and `[1]`. -/
def PlaneTree.cherry : PlaneTree :=
  toPlaneTree fun u ↦ if u = [] then 2 else 0

/-- Cherry tree with one child `[0]` extended by a single grandchild `[0, 0]`. -/
def PlaneTree.cherryBranch : PlaneTree :=
  toPlaneTree fun u ↦ if u = [] then 2 else if u = [0] then 1 else 0

/-- Canonical infinite unary ray tree: every word of zeros $[0, \dots, 0]$ has one child. -/
def PlaneTree.infiniteRay : PlaneTree :=
  toPlaneTree fun _ ↦ 1

/-- `ProbabilityTheory.PlaneTree.single` is finite. -/
theorem isFinite_planeTree_single : PlaneTree.single.IsFinite := by
  rw [PlaneTree.isFinite_iff_exists_ulamHarrisGenSize_eq_zero]
  exact ⟨1, by simp [ulamHarrisGenSize_one]⟩

/-- `ProbabilityTheory.PlaneTree.cherry` is finite. -/
theorem isFinite_planeTree_cherry : PlaneTree.cherry.IsFinite := by
  rw [PlaneTree.isFinite_iff_exists_ulamHarrisGenSize_eq_zero]
  refine ⟨2, ?_⟩
  rw [ulamHarrisGenSize_succ_eq_sum]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [mem_ulamHarrisGenFinset] at hu
  have hne : u ≠ [] := mt List.length_eq_zero_iff.mpr (by omega)
  simp [PlaneTree.cherry, hne]

/-- `ProbabilityTheory.PlaneTree.infiniteRay` is infinite. -/
theorem isInfinite_planeTree_infiniteRay : PlaneTree.infiniteRay.IsInfinite := by
  rw [PlaneTree.isInfinite_iff_hasInfiniteUlamHarrisRay, PlaneTree.infiniteRay,
    hasInfiniteUlamHarrisRay_toPlaneTree_iff]
  refine ⟨fun _ ↦ 0, fun n ↦ ?_⟩
  induction n with
  | zero => exact nil_mem_ulamHarrisAliveSet _
  | succ n ih =>
    rw [List.ofFn_succ, mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨Nat.zero_lt_one, ih⟩

private lemma planeTree_single_ne_cherry : PlaneTree.single ≠ PlaneTree.cherry := by
  intro h
  have := congrArg (fun t : PlaneTree ↦ t.toFun []) h
  simp [PlaneTree.cherry] at this

/-- Exact common truncation depth between `PlaneTree.single` and `PlaneTree.cherry` is $0$. -/
theorem commonDepth_single_cherry :
    PlaneTree.single.commonDepth PlaneTree.cherry = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  by_contra! hpos
  have h1 : PlaneTree.single.trunc 1 = PlaneTree.cherry.trunc 1 :=
    (PlaneTree.trunc_eq_iff_le_commonDepth planeTree_single_ne_cherry).mpr hpos
  have := PlaneTree.trunc_eq_iff.mp h1 [] (by simp)
  simp [PlaneTree.cherry] at this

/-- Exact ultrametric distance between `PlaneTree.single` and `PlaneTree.cherry` is $1$. -/
theorem dist_single_cherry : dist PlaneTree.single PlaneTree.cherry = 1 := by
  rw [PlaneTree.dist_eq_of_ne planeTree_single_ne_cherry, commonDepth_single_cherry]
  simp

private lemma planeTree_cherry_ne_cherryBranch : PlaneTree.cherry ≠ PlaneTree.cherryBranch := by
  intro h
  have := congrArg (fun t : PlaneTree ↦ t.toFun [0]) h
  simp [PlaneTree.cherry, PlaneTree.cherryBranch] at this

/-- Exact common truncation depth between `PlaneTree.cherry` and `PlaneTree.cherryBranch` is $1$. -/
theorem commonDepth_cherry_cherryBranch :
    PlaneTree.cherry.commonDepth PlaneTree.cherryBranch = 1 := by
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    have h2 : PlaneTree.cherry.trunc 2 = PlaneTree.cherryBranch.trunc 2 :=
      (PlaneTree.trunc_eq_iff_le_commonDepth planeTree_cherry_ne_cherryBranch).mpr hgt
    have := PlaneTree.trunc_eq_iff.mp h2 [0] (by simp)
    simp [PlaneTree.cherry, PlaneTree.cherryBranch] at this
  · rw [← PlaneTree.trunc_eq_iff_le_commonDepth planeTree_cherry_ne_cherryBranch,
      PlaneTree.trunc_eq_iff]
    intro u hu
    obtain rfl : u = [] := List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hu)
    simp [PlaneTree.cherry, PlaneTree.cherryBranch]

/-- Exact ultrametric distance between `PlaneTree.cherry` and `PlaneTree.cherryBranch` is $1/2$. -/
theorem dist_cherry_cherryBranch : dist PlaneTree.cherry PlaneTree.cherryBranch = 1 / 2 := by
  rw [PlaneTree.dist_eq_of_ne planeTree_cherry_ne_cherryBranch, commonDepth_cherry_cherryBranch]
  norm_num

/-- Under the critical binary law $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$, the one-vertex
tree `{[]}` carries exact probability $1/2$. -/
theorem gwPlaneTreeMeasure_real_binaryHalf_single :
    (gwPlaneTreeMeasure (binaryOffspringMeasure (1 / 2) 0 (1 / 2))).real {PlaneTree.single} =
      1 / 2 := by
  have hprob : IsProbabilityMeasure (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [gwPlaneTreeMeasure_real_singleton_of_isFinite _ isFinite_planeTree_single]
  have hV_eq : (finitePlaneTreeEquiv ⟨PlaneTree.single, isFinite_planeTree_single⟩).val = {[]} := by
    ext u
    rw [← Finset.mem_coe, ← ulamHarrisAliveSet_eq_finitePlaneTreeEquiv]
    cases u with
    | nil => simp
    | cons i w => simp [mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons]
  rw [hV_eq, gwTreeWeight_apply, Finset.prod_singleton]
  have hk : treeOffspringCount ({[]} : Finset (List ℕ)) [] = 0 := by
    rw [treeOffspringCount_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    simp [mem_treeChildIndices_iff] at hj
  rw [hk, Measure.real, binaryOffspringMeasure_apply]
  norm_num

/-- Under $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$, the cherry tree carries probability $1/8$. -/
theorem gwPlaneTreeMeasure_real_binaryHalf_cherry :
    (gwPlaneTreeMeasure (binaryOffspringMeasure (1 / 2) 0 (1 / 2))).real {PlaneTree.cherry} =
      1 / 8 := by
  have hprob : IsProbabilityMeasure (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [gwPlaneTreeMeasure_real_singleton_of_isFinite _ isFinite_planeTree_cherry]
  have hV_eq :
      (finitePlaneTreeEquiv ⟨PlaneTree.cherry, isFinite_planeTree_cherry⟩).val =
        {[], [0], [1]} := by
    ext u
    rw [← Finset.mem_coe, ← ulamHarrisAliveSet_eq_finitePlaneTreeEquiv]
    cases u with
    | nil => simp
    | cons i w =>
      cases w with
      | nil =>
        simp only [PlaneTree.cherry, mem_ulamHarrisAliveSet_iff, ulamHarrisAliveSet_toPlaneTree,
          ulamHarrisAlive_cons, ulamHarrisAlive_nil, Bool.and_true, decide_eq_true_eq,
          ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true,
          reduceCtorEq, false_or]
        omega
      | cons j r =>
        simp [PlaneTree.cherry, mem_ulamHarrisAliveSet_iff, ulamHarrisAlive_cons]
  have hc0 : treeOffspringCount ({[], [0], [1]} : Finset (List ℕ)) [] = 2 := by
    have hset : treeChildIndices ({[], [0], [1]} : Finset (List ℕ)) [] = {0, 1} := by
      ext j; simp [mem_treeChildIndices_iff]
    rw [treeOffspringCount_apply, hset]; decide
  have hleaf : ∀ u ∈ ({[0], [1]} : Finset (List ℕ)),
      treeOffspringCount ({[], [0], [1]} : Finset (List ℕ)) u = 0 := by
    intro u hu
    rw [treeOffspringCount_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · simp [mem_treeChildIndices_iff] at hj
    · rw [Finset.mem_singleton.mp hu1] at hj
      simp [mem_treeChildIndices_iff] at hj
  rw [hV_eq, gwTreeWeight_apply, Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_singleton, hc0,
    hleaf [0] (by simp), hleaf [1] (by simp)]
  simp only [Measure.real, binaryOffspringMeasure_apply, Set.mem_singleton_iff,
    Set.indicator_of_mem, Set.indicator_of_notMem, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    not_false_eq_true, Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
  norm_num

/-- Under $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$, the infinite ray tree carries zero point
mass. -/
theorem gwPlaneTreeMeasure_binaryHalf_infiniteRay :
    gwPlaneTreeMeasure (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) {PlaneTree.infiniteRay} = 0 := by
  have hprob : IsProbabilityMeasure (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine gwPlaneTreeMeasure_singleton_eq_zero_of_isInfinite _ (fun j ↦ ?_)
    isInfinite_planeTree_infiniteRay
  rw [binaryOffspringMeasure_apply]
  rcases eq_or_ne j 0 with rfl | hj0
  · norm_num
  · rcases eq_or_ne j 2 with rfl | hj2
    · norm_num
    · by_cases h1 : j = 1
      · subst h1; norm_num
      · simp [hj0, h1, hj2]

/-- Under $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$, extinction occurs with probability $1$. -/
theorem gwPlaneTreeMeasure_real_binaryHalf_isFinite :
    (gwPlaneTreeMeasure (binaryOffspringMeasure (1 / 2) 0 (1 / 2))).real
      {t : PlaneTree | t.IsFinite} = 1 := by
  have hprob : IsProbabilityMeasure (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [gwPlaneTreeMeasure_real_isFinite,
    gwExtinctionProb_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- Under the supercritical law $\frac{1}{4}\delta_0 + \frac{3}{4}\delta_2$, finiteness holds
with probability $1/3$. -/
theorem gwPlaneTreeMeasure_real_supercritical_isFinite :
    (gwPlaneTreeMeasure (binaryOffspringMeasure (1 / 4) 0 (3 / 4))).real
      {t : PlaneTree | t.IsFinite} = 1 / 3 := by
  have hprob : IsProbabilityMeasure (binaryOffspringMeasure (1 / 4) 0 (3 / 4)) :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [gwPlaneTreeMeasure_real_isFinite,
    gwExtinctionProb_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- Dirac sharpness witness: under $\delta_1$, the infinite unary ray carries unit mass $1$. -/
theorem gwPlaneTreeMeasure_dirac_one_infiniteRay :
    gwPlaneTreeMeasure (Measure.dirac 1) {PlaneTree.infiniteRay} = 1 := by
  rw [gwPlaneTreeMeasure_def, gwTreeMeasure_def, Measure.infinitePi_dirac,
    Measure.map_dirac' measurable_toPlaneTree]
  change (Measure.dirac (toPlaneTree fun _ ↦ 1)) {PlaneTree.infiniteRay} = 1
  rw [show PlaneTree.infiniteRay = toPlaneTree fun _ ↦ 1 from rfl,
    Measure.dirac_apply_of_mem (Set.mem_singleton _)]

end Witnesses

end ProbabilityTheory
