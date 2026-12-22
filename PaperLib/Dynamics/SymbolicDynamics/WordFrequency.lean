module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Empirical Word Frequencies, Right Feeble Specification, and Specification-Cycle Approximation

This module develops normalized Hamming distances on finite words, word cylinders on one-sided
subshifts, the right feeble specification property, empirical word-occurrence counts and
quasi-regular / measure-generic sets with their $\boldsymbol{\Pi}^0_3$ Borel upper bounds,
uniqueness of Borel probability measures on non-empty admissible cylinders, and the
shift-invariant specification-cycle frequency approximation lemma.

## Main declarations
* `SymbolicDynamics.FullShift.hammingCount`, `SymbolicDynamics.FullShift.normHammingDist`:
  coordinate mismatch count and normalized Hamming distance on `List A`, together with symmetry and
  single-letter modification bounds.
* `SymbolicDynamics.FullShift.Subshift.subshiftCylinder`,
  `SymbolicDynamics.FullShift.Subshift.HasRightFeebleSpecificationOn`,
  `SymbolicDynamics.FullShift.Subshift.HasRightFeebleSpecification`, and
  `SymbolicDynamics.FullShift.exists_two_point_subshift_vacuous_without_nonempty`:
  subshift word cylinders `[w]_X`, the right feeble specification property on `Subshift A ℕ`, and
  the two-point constant subshift witness showing sharpness of `G.Nonempty`.
* `SymbolicDynamics.FullShift.wordOccCountSeq`, `SymbolicDynamics.FullShift.wordOccCountList`,
  `SymbolicDynamics.FullShift.Subshift.quasiRegularSet`, and
  `SymbolicDynamics.FullShift.Subshift.genericPoints`: empirical word-occurrence counts along
  infinite sequences and finite words, additivity/concatenation/Hamming perturbation bounds, and
  $\boldsymbol{\Pi}^0_3$ membership of `X.quasiRegularSet` and `X.genericPoints ν`.
* `SymbolicDynamics.FullShift.Subshift.exists_nonempty_list_measure_subshiftCylinder_ne` and
  `SymbolicDynamics.FullShift.Subshift.exists_spec_cycle_of_measurePreserving`: separation of
  distinct Borel probability measures on non-empty admissible cylinders and uniform-length
  specification-cycle approximation of shift-invariant cylinder measures.

## References

* Felipe García-Ramos, Gerardo González Robert, Mumtaz Hussain, *Transcendence and normality of
  complex numbers via Hurwitz continued fractions*, arXiv:2310.20029 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace SymbolicDynamics.FullShift

/-! ### 1. Normalized Hamming distance on finite words -/

section Hamming
variable {A : Type*}
/-- Number of coordinate positions `i < min u.length v.length` at which `u` and `v` differ. -/
def hammingCount (u v : List A) : ℕ := by
  classical
  exact ((Finset.range (min u.length v.length)).filter fun i ↦ u[i]? ≠ v[i]?).card

/-- Definitional formula for `hammingCount` via `getElem?` below `min u.length v.length`. -/
theorem hammingCount_def (u v : List A) : hammingCount u v =
    (by
      classical
      exact ((Finset.range (min u.length v.length)).filter fun i ↦ u[i]? ≠ v[i]?).card) :=
  rfl

/-- Characterization of `hammingCount` using indexed `getElem` proofs. -/
theorem hammingCount_eq_card_attach (u v : List A) : hammingCount u v = (by
    classical
    exact ((Finset.range (min u.length v.length)).attach.filter fun i ↦
      u[i.val]'((Finset.mem_range.mp i.property).trans_le (min_le_left _ _)) ≠
        v[i.val]'((Finset.mem_range.mp i.property).trans_le (min_le_right _ _))).card) := by
  classical
  rw [hammingCount_def]
  refine Finset.card_bij (fun i _ ↦ ⟨i, (Finset.mem_filter.mp ‹_›).1⟩) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) fun ⟨i, hi⟩ hmem ↦ ⟨i, ?_, rfl⟩
  · obtain ⟨hir, hne⟩ := Finset.mem_filter.mp hi
    have hu := (Finset.mem_range.mp hir).trans_le (min_le_left _ _)
    have hv := (Finset.mem_range.mp hir).trans_le (min_le_right _ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by
      rwa [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv, ne_eq,
        Option.some.injEq] at hne⟩
  · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hmem
    have hu := (Finset.mem_range.mp hi).trans_le (min_le_left _ _)
    have hv := (Finset.mem_range.mp hi).trans_le (min_le_right _ _)
    exact Finset.mem_filter.mpr ⟨hi, by
      simpa [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv] using hmem⟩

/-- Every word has zero Hamming count with itself. -/
@[simp, grind =] theorem hammingCount_self (u : List A) : hammingCount u u = 0 := by
  classical
  simp [hammingCount_def]

/-- `hammingCount` is symmetric for arbitrary words. -/
theorem hammingCount_comm (u v : List A) : hammingCount u v = hammingCount v u := by
  classical
  rw [hammingCount_def, hammingCount_def, min_comm]; congr 1; ext i; simp [ne_comm]

/-- `hammingCount u v` is bounded above by `min u.length v.length`. -/
theorem hammingCount_le_min_length (u v : List A) : hammingCount u v ≤ min u.length v.length := by
  classical
  rw [hammingCount_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- `hammingCount u v` is bounded above by `u.length`. -/
theorem hammingCount_le_length_left (u v : List A) : hammingCount u v ≤ u.length :=
  (hammingCount_le_min_length u v).trans (min_le_left _ _)

/-- If `u` and `v` disagree at every coordinate below `min u.length v.length`, then
`hammingCount u v = min u.length v.length`. -/
theorem hammingCount_eq_min_length_of_forall_ne {u v : List A}
    (h : ∀ (i : ℕ) (hi : i < min u.length v.length),
      u[i]'(hi.trans_le (min_le_left _ _)) ≠ v[i]'(hi.trans_le (min_le_right _ _))) :
    hammingCount u v = min u.length v.length := by
  classical
  rw [hammingCount_def]; convert Finset.card_range (min u.length v.length)
  refine Finset.filter_eq_self.mpr fun i hi ↦ ?_
  have him := Finset.mem_range.mp hi
  rw [List.getElem?_eq_getElem (him.trans_le (min_le_left _ _)),
    List.getElem?_eq_getElem (him.trans_le (min_le_right _ _)), ne_eq, Option.some.injEq]
  exact h i him

/-- Normalized Hamming distance `(hammingCount u v : ℝ) / (u.length : ℝ)` on `List A`. -/
def normHammingDist (u v : List A) : ℝ := (hammingCount u v : ℝ) / (u.length : ℝ)

/-- Definitional formula for `normHammingDist`. -/
theorem normHammingDist_def (u v : List A) :
    normHammingDist u v = (hammingCount u v : ℝ) / (u.length : ℝ) := rfl

/-- The normalized Hamming distance from a word to itself is zero. -/
@[simp, grind =] theorem normHammingDist_self (u : List A) : normHammingDist u u = 0 := by
  simp [normHammingDist_def]

/-- Normalized Hamming distance is always non-negative. -/
theorem normHammingDist_nonneg (u v : List A) : 0 ≤ normHammingDist u v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Normalized Hamming distance never exceeds `1`. -/
theorem normHammingDist_le_one (u v : List A) : normHammingDist u v ≤ 1 := by
  rw [normHammingDist_def]; rcases eq_or_ne u.length 0 with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))).mpr
      (Nat.cast_le.mpr (hammingCount_le_length_left u v))

/-- Normalized Hamming distance is symmetric on words of equal length. -/
theorem normHammingDist_comm_of_length_eq {u v : List A} (hlen : u.length = v.length) :
    normHammingDist u v = normHammingDist v u := by
  rw [normHammingDist_def, normHammingDist_def, hammingCount_comm, hlen]

/-- Words of equal length agreeing outside one index `i₀` satisfy `hammingCount u v ≤ 1`. -/
theorem hammingCount_le_one_of_eq_of_ne {u v : List A} (hlen : u.length = v.length) (i₀ : ℕ)
    (h : ∀ (i : ℕ) (hi : i < u.length), i ≠ i₀ → u[i] = v[i]'(hlen ▸ hi)) :
    hammingCount u v ≤ 1 := by
  classical
  rw [hammingCount_def, hlen, min_self]
  refine (Finset.card_le_card (t := {i₀}) fun i hi ↦ ?_).trans (by simp)
  obtain ⟨hir, hne⟩ := Finset.mem_filter.mp hi
  have hiu : i < u.length := hlen ▸ Finset.mem_range.mp hir
  rw [Finset.mem_singleton]; by_contra hii₀; apply hne
  rw [List.getElem?_eq_getElem hiu, List.getElem?_eq_getElem (Finset.mem_range.mp hir)]
  exact congrArg some (h i hiu hii₀)

/-- Single-letter modification bound: `normHammingDist u v ≤ 1 / (u.length : ℝ)`. -/
theorem normHammingDist_le_one_div_of_eq_of_ne {u v : List A} (hlen : u.length = v.length) (i₀ : ℕ)
    (h : ∀ (i : ℕ) (hi : i < u.length), i ≠ i₀ → u[i] = v[i]'(hlen ▸ hi)) :
    normHammingDist u v ≤ 1 / (u.length : ℝ) := by
  rw [normHammingDist_def]; gcongr; exact_mod_cast hammingCount_le_one_of_eq_of_ne hlen i₀ h
end Hamming

/-! ### 2. Subshift word cylinders and right feeble specification -/

namespace Subshift
section Cylinders
variable {A : Type*} [TopologicalSpace A]
/-- The symbolic cylinder `[w]_X = {x : X | prefixWord x.1 w.length = w}` in `X : Subshift A ℕ`. -/
def subshiftCylinder (X : Subshift A ℕ) (w : List A) : Set X :=
  {x : X | prefixWord x.val w.length = w}

/-- Definitional expansion of `Subshift.subshiftCylinder`. -/
theorem subshiftCylinder_def (X : Subshift A ℕ) (w : List A) :
    X.subshiftCylinder w = {x : X | prefixWord x.val w.length = w} := rfl

/-- Membership in `X.subshiftCylinder w` holds iff `prefixWord x.1 w.length = w`. -/
@[simp, grind =] theorem mem_subshiftCylinder_iff {X : Subshift A ℕ} {w : List A} {x : X} :
    x ∈ X.subshiftCylinder w ↔ prefixWord x.val w.length = w := Iff.rfl

/-- `X.subshiftCylinder w` is the preimage of `PiNat.wordCylinder w` under `Subtype.val`. -/
theorem subshiftCylinder_eq_preimage_wordCylinder (X : Subshift A ℕ) (w : List A) :
    X.subshiftCylinder w = (Subtype.val : X → ℕ → A) ⁻¹' PiNat.wordCylinder w := by
  ext x; rw [mem_subshiftCylinder_iff, mem_preimage, mem_wordCylinder_iff_prefixWord]

/-- The cylinder of the empty word `[]` is the entire subshift `Set.univ`. -/
@[simp, grind =] theorem subshiftCylinder_nil (X : Subshift A ℕ) :
    X.subshiftCylinder [] = Set.univ := by ext x; simp

/-- `X.subshiftCylinder w` is nonempty iff `w ∈ prefixLanguage (X : Set (ℕ → A))`. -/
theorem subshiftCylinder_nonempty_iff {X : Subshift A ℕ} {w : List A} :
    (X.subshiftCylinder w).Nonempty ↔ w ∈ prefixLanguage (X : Set (ℕ → A)) :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, x.property, hx⟩, fun ⟨y, hy, hw⟩ ↦ ⟨⟨y, hy⟩, hw⟩⟩

/-- `X.subshiftCylinder w` is empty iff `w ∉ prefixLanguage (X : Set (ℕ → A))`. -/
theorem subshiftCylinder_eq_empty_iff {X : Subshift A ℕ} {w : List A} :
    X.subshiftCylinder w = ∅ ↔ w ∉ prefixLanguage (X : Set (ℕ → A)) := by
  rw [← not_nonempty_iff_eq_empty, subshiftCylinder_nonempty_iff]

/-- Over a discrete alphabet, every symbolic cylinder `[w]_X` is clopen in `X`. -/
theorem isClopen_subshiftCylinder [DiscreteTopology A] (X : Subshift A ℕ) (w : List A) :
    IsClopen (X.subshiftCylinder w) :=
  subshiftCylinder_eq_preimage_wordCylinder X w ▸
    (PiNat.isClopen_wordCylinder w).preimage continuous_subtypeVal

/-- Over a discrete alphabet, every symbolic cylinder `[w]_X` is open in `X`. -/
theorem isOpen_subshiftCylinder [DiscreteTopology A] (X : Subshift A ℕ) (w : List A) :
    IsOpen (X.subshiftCylinder w) := (X.isClopen_subshiftCylinder w).isOpen

/-- Over a discrete alphabet, every symbolic cylinder `[w]_X` is closed in `X`. -/
theorem isClosed_subshiftCylinder [DiscreteTopology A] (X : Subshift A ℕ) (w : List A) :
    IsClosed (X.subshiftCylinder w) := (X.isClopen_subshiftCylinder w).isClosed

/-- Over a discrete alphabet, `[w]_X` is measurable in any `[OpensMeasurableSpace X]`. -/
@[measurability] theorem measurableSet_subshiftCylinder [DiscreteTopology A] (X : Subshift A ℕ)
    [MeasurableSpace X] [OpensMeasurableSpace X] (w : List A) :
    MeasurableSet (X.subshiftCylinder w) := (X.isOpen_subshiftCylinder w).measurableSet

/-- Prefix monotonicity: if `u <+: v`, then `[v]_X ⊆ [u]_X`. -/
theorem subshiftCylinder_subset_of_isPrefix {X : Subshift A ℕ} {u v : List A} (huv : u <+: v) :
    X.subshiftCylinder v ⊆ X.subshiftCylinder u := by
  rw [subshiftCylinder_eq_preimage_wordCylinder, subshiftCylinder_eq_preimage_wordCylinder]
  exact preimage_mono huv.wordCylinder_subset

/-- Intersection of two symbolic cylinders when `u <+: v`. -/
theorem subshiftCylinder_inter_of_isPrefix_left {X : Subshift A ℕ} {u v : List A} (huv : u <+: v) :
    X.subshiftCylinder u ∩ X.subshiftCylinder v = X.subshiftCylinder v :=
  inter_eq_self_of_subset_right (X.subshiftCylinder_subset_of_isPrefix huv)

/-- Intersection of two symbolic cylinders when `v <+: u`. -/
theorem subshiftCylinder_inter_of_isPrefix_right {X : Subshift A ℕ} {u v : List A} (hvu : v <+: u) :
    X.subshiftCylinder u ∩ X.subshiftCylinder v = X.subshiftCylinder u :=
  inter_eq_self_of_subset_left (X.subshiftCylinder_subset_of_isPrefix hvu)

/-- Two symbolic cylinders are disjoint whenever neither word is a prefix of the other. -/
theorem disjoint_subshiftCylinder_of_not_isPrefix {X : Subshift A ℕ} {u v : List A}
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u) : Disjoint (X.subshiftCylinder u) (X.subshiftCylinder v) :=
  disjoint_left.mpr fun _ hxu hxv ↦ by
    rw [subshiftCylinder_eq_preimage_wordCylinder, mem_preimage] at hxu hxv
    exact (PiNat.prefix_or_prefix_of_mem_wordCylinder hxu hxv).elim huv hvu

/-- Trichotomy for `[u]_X ∩ [v]_X`: `[v]_X` if `u <+: v`, `[u]_X` if `v <+: u`, `∅` otherwise. -/
theorem subshiftCylinder_inter (X : Subshift A ℕ) (u v : List A) :
    X.subshiftCylinder u ∩ X.subshiftCylinder v = (by
      classical
      exact if u <+: v then X.subshiftCylinder v
        else if v <+: u then X.subshiftCylinder u else ∅) := by
  classical
  split_ifs with huv hvu
  · exact X.subshiftCylinder_inter_of_isPrefix_left huv
  · exact X.subshiftCylinder_inter_of_isPrefix_right hvu
  · exact (X.disjoint_subshiftCylinder_of_not_isPrefix huv hvu).eq_bot

/-- Distinct words of the same length determine disjoint symbolic cylinders. -/
theorem disjoint_subshiftCylinder_of_length_eq {X : Subshift A ℕ} {u v : List A}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    Disjoint (X.subshiftCylinder u) (X.subshiftCylinder v) :=
  X.disjoint_subshiftCylinder_of_not_isPrefix (fun h ↦ hne (h.eq_of_length hlen))
    (fun h ↦ hne (h.eq_of_length hlen.symm).symm)

/-- Pairwise disjointness of symbolic cylinders indexed by `{w : List A // w.length = M}`. -/
theorem pairwise_disjoint_subshiftCylinder_length (X : Subshift A ℕ) (M : ℕ) :
    Pairwise fun u v : {w : List A // w.length = M} ↦
      Disjoint (X.subshiftCylinder u.val) (X.subshiftCylinder v.val) :=
  fun u v huv ↦ X.disjoint_subshiftCylinder_of_length_eq (u.property.trans v.property.symm)
    (Subtype.coe_ne_coe.mpr huv)

/-- For every length `M : ℕ`, the cylinders `[w]_X` with `w.length = M` partition `X`. -/
theorem iUnion_subshiftCylinder_length (X : Subshift A ℕ) (M : ℕ) :
    (⋃ w : {w : List A // w.length = M}, X.subshiftCylinder w.val) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_subshiftCylinder_iff, mem_univ, iff_true]
  exact ⟨⟨prefixWord x.val M, length_prefixWord x.val M⟩, by simp⟩
end Cylinders

section RightFeebleSpecification
variable {A : Type*} [TopologicalSpace A]
/-- Right feeble specification property on `X : Subshift A ℕ` with specification language `G`. -/
def HasRightFeebleSpecificationOn (X : Subshift A ℕ) (G : Set (List A)) : Prop :=
  G ⊆ prefixLanguage (X : Set (ℕ → A)) ∧ G.Nonempty ∧ (∀ u ∈ G, ∀ v ∈ G, u ++ v ∈ G) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u ∈ G, ∀ v ∈ prefixLanguage (X : Set (ℕ → A)), N ≤ v.length →
      ∃ s v' : List A, v'.length = v.length ∧ (s.length : ℝ) ≤ ε * (v.length : ℝ) ∧
        normHammingDist v v' < ε ∧ u ++ s ++ v' ∈ G

/-- Definitional expansion of `Subshift.HasRightFeebleSpecificationOn`. -/
theorem hasRightFeebleSpecificationOn_def (X : Subshift A ℕ) (G : Set (List A)) :
    X.HasRightFeebleSpecificationOn G =
      (G ⊆ prefixLanguage (X : Set (ℕ → A)) ∧ G.Nonempty ∧ (∀ u ∈ G, ∀ v ∈ G, u ++ v ∈ G) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u ∈ G, ∀ v ∈ prefixLanguage (X : Set (ℕ → A)), N ≤ v.length →
          ∃ s v' : List A, v'.length = v.length ∧ (s.length : ℝ) ≤ ε * (v.length : ℝ) ∧
            normHammingDist v v' < ε ∧ u ++ s ++ v' ∈ G) := rfl

/-- Unpacked characterization of `Subshift.HasRightFeebleSpecificationOn`. -/
@[simp, grind =] theorem hasRightFeebleSpecificationOn_iff {X : Subshift A ℕ} {G : Set (List A)} :
    X.HasRightFeebleSpecificationOn G ↔
      G ⊆ prefixLanguage (X : Set (ℕ → A)) ∧ G.Nonempty ∧ (∀ u ∈ G, ∀ v ∈ G, u ++ v ∈ G) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u ∈ G, ∀ v ∈ prefixLanguage (X : Set (ℕ → A)), N ≤ v.length →
          ∃ s v' : List A, v'.length = v.length ∧ (s.length : ℝ) ≤ ε * (v.length : ℝ) ∧
            normHammingDist v v' < ε ∧ u ++ s ++ v' ∈ G := Iff.rfl

/-- A subshift `X : Subshift A ℕ` has the **right feeble specification property** if it satisfies
`HasRightFeebleSpecificationOn G` for some `G : Set (List A)`. -/
def HasRightFeebleSpecification (X : Subshift A ℕ) : Prop :=
  ∃ G : Set (List A), X.HasRightFeebleSpecificationOn G

/-- Definitional expansion of `Subshift.HasRightFeebleSpecification`. -/
theorem hasRightFeebleSpecification_def (X : Subshift A ℕ) :
    X.HasRightFeebleSpecification = ∃ G : Set (List A), X.HasRightFeebleSpecificationOn G := rfl

/-- Unpacked characterization of `Subshift.HasRightFeebleSpecification`. -/
@[simp, grind =] theorem hasRightFeebleSpecification_iff {X : Subshift A ℕ} :
    X.HasRightFeebleSpecification ↔ ∃ G : Set (List A), X.HasRightFeebleSpecificationOn G := Iff.rfl

/-- Over any nonempty alphabet `A`, `(⊤ : Subshift A ℕ).HasRightFeebleSpecificationOn Set.univ`. -/
theorem hasRightFeebleSpecificationOn_top [Nonempty A] :
    (⊤ : Subshift A ℕ).HasRightFeebleSpecificationOn Set.univ :=
  ⟨fun w _ ↦ ⟨PiNat.prependWord w fun _ ↦ Classical.arbitrary A, trivial,
      prefixWord_prependWord w _⟩,
    ⟨[], trivial⟩, fun _ _ _ _ ↦ trivial, fun ε hε ↦ ⟨0, fun _ _ v _ _ ↦ ⟨[], v, rfl,
      by simpa using mul_nonneg hε.le (Nat.cast_nonneg _), by simpa using hε, trivial⟩⟩⟩

/-- Over any nonempty alphabet `A`, `(⊤ : Subshift A ℕ)` has right feeble specification. -/
theorem hasRightFeebleSpecification_top [Nonempty A] :
    (⊤ : Subshift A ℕ).HasRightFeebleSpecification := ⟨Set.univ, hasRightFeebleSpecificationOn_top⟩
end RightFeebleSpecification
end Subshift

section FeebleSpecWitnesses
private lemma hull_two_const_carrier :
    ((Subshift.hull ({Function.const ℕ false, Function.const ℕ true} : Set (ℕ → Bool)) :
        Subshift Bool ℕ) : Set (ℕ → Bool)) = {Function.const ℕ false, Function.const ℕ true} := by
  let S : Set (ℕ → Bool) := {Function.const ℕ false, Function.const ℕ true}
  have hmaps : ∀ n : ℕ, MapsTo (shift n) S S := fun _ _ hx ↦ by
    rcases hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  exact Subset.antisymm
    (Subshift.hull_le_iff (X := ⟨S, isClosed_singleton.union isClosed_singleton, hmaps⟩).mpr
      Subset.rfl) (Subshift.subset_hull S)

/-- The two-point constant subshift on `Bool` does not have right feeble specification. -/
theorem not_hasRightFeebleSpecification_two_const :
    ¬ (Subshift.hull ({Function.const ℕ false, Function.const ℕ true} :
        Set (ℕ → Bool))).HasRightFeebleSpecification := by
  let X := Subshift.hull ({Function.const ℕ false, Function.const ℕ true} : Set (ℕ → Bool))
  rintro ⟨G, hG_sub, ⟨u₀, hu₀⟩, -, hG_spec⟩
  obtain ⟨N, hN⟩ := hG_spec (1 / 2) (by norm_num)
  let m : ℕ := max N 1
  have hv_mem : ∀ b : Bool, List.replicate m b ∈ prefixLanguage (X : Set (ℕ → Bool)) := fun b ↦
    ⟨Function.const ℕ b, Subshift.subset_hull _ (by cases b <;> simp),
      prefixWord_eq_iff.mpr ⟨rfl, fun _ _ ↦ by simp⟩⟩
  obtain ⟨s₀, v₀', hv₀'_len, _, hdist₀, hmem₀⟩ :=
    hN u₀ hu₀ (List.replicate m false) (hv_mem false) (by simp [m])
  obtain ⟨s₁, v₁', hv₁'_len, _, hdist₁, hmem₁⟩ :=
    hN (u₀ ++ s₀ ++ v₀') hmem₀ (List.replicate m true) (hv_mem true) (by simp [m])
  obtain ⟨z, hzX, hz_pre⟩ := hG_sub hmem₁
  have hz_const : z = Function.const ℕ false ∨ z = Function.const ℕ true := by
    have hzX' : z ∈ (X : Set (ℕ → Bool)) := hzX
    rwa [hull_two_const_carrier, mem_insert_iff, mem_singleton_iff] at hzX'
  have hmem_of_dist : ∀ (b : Bool) (w : List Bool), w.length = (List.replicate m b).length →
      normHammingDist (List.replicate m b) w < 1 / 2 → b ∈ w := fun b w hw_len hw_dist ↦ by
    by_contra hnb
    have hall : ∀ (i : ℕ) (hi : i < w.length), w[i] = !b := fun i hi ↦ by
      cases hb : w[i] <;> cases b <;>
        first | rfl | exact False.elim (hnb (hb ▸ List.getElem_mem hi))
    have hm_min : min (List.replicate m b).length w.length = m := by
      rw [hw_len, min_self, List.length_replicate]
    have hhc : hammingCount (List.replicate m b) w = m := by
      rw [hammingCount_eq_min_length_of_forall_ne fun i hi ↦ by
        rw [List.getElem_replicate, hall i (by simpa [hw_len] using hm_min ▸ hi)]
        cases b <;> decide, hm_min]
    rw [normHammingDist_def, List.length_replicate, hhc,
      div_self (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))] at hw_dist; linarith
  have hsub₀ : false ∈ prefixWord z (u₀ ++ s₀ ++ v₀' ++ s₁ ++ v₁').length := by
    rw [hz_pre]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (hmem_of_dist false v₀' hv₀'_len hdist₀)))
  have hsub₁ : true ∈ prefixWord z (u₀ ++ s₀ ++ v₀' ++ s₁ ++ v₁').length := by
    rw [hz_pre]; exact List.mem_append_right _ (hmem_of_dist true v₁' hv₁'_len hdist₁)
  rcases hz_const with rfl | rfl
  · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hsub₁
    rw [getElem_prefixWord] at hget; exact Bool.false_ne_true hget
  · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hsub₀
    rw [getElem_prefixWord] at hget; exact Bool.false_ne_true hget.symm

/-- **Sharpness of `G.Nonempty` in `HasRightFeebleSpecificationOn`**: the two-point constant
subshift on `Bool` satisfies the remaining specification clauses vacuously with `G = ∅`, admits two
distinct shift-invariant Borel probability measures, yet `{⟨Function.const ℕ false, ...⟩}` is clopen
(hence $\boldsymbol{\Sigma}^0_3$). -/
theorem exists_two_point_subshift_vacuous_without_nonempty :
    let X := Subshift.hull ({Function.const ℕ false, Function.const ℕ true} : Set (ℕ → Bool))
    let G : Set (List Bool) := ∅
    let x₀ : X := ⟨Function.const ℕ false, Subshift.subset_hull _ (Or.inl rfl)⟩
    G ⊆ prefixLanguage (X : Set (ℕ → Bool)) ∧ (∀ u ∈ G, ∀ v ∈ G, u ++ v ∈ G) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u ∈ G, ∀ v ∈ prefixLanguage (X : Set (ℕ → Bool)),
        N ≤ v.length → ∃ s v' : List Bool, v'.length = v.length ∧
          (s.length : ℝ) ≤ ε * (v.length : ℝ) ∧ normHammingDist v v' < ε ∧ u ++ s ++ v' ∈ G) ∧
      (∃ μ₁ μ₂ : @Measure X (borel X),
        @IsProbabilityMeasure X (borel X) μ₁ ∧ @IsProbabilityMeasure X (borel X) μ₂ ∧
        @MeasurePreserving X X (borel X) (borel X) (X.restrictShift 1) μ₁ μ₁ ∧
        @MeasurePreserving X X (borel X) (borel X) (X.restrictShift 1) μ₂ μ₂ ∧ μ₁ ≠ μ₂) ∧
      IsClopen ({x₀} : Set X) ∧ PaperLib.Descriptive.IsBoldfaceSigma0 3 ({x₀} : Set X) := by
  intro X G x₀; let x₁ : X := ⟨Function.const ℕ true, Subshift.subset_hull _ (Or.inr rfl)⟩
  refine ⟨empty_subset _, fun _ hu ↦ False.elim hu, fun _ _ ↦ ⟨0, fun _ hu ↦ False.elim hu⟩, ?_, ?_⟩
  · let mX : MeasurableSpace X := borel X
    have hB : @BorelSpace X _ mX := ⟨rfl⟩
    have hT_meas : Measurable (X.restrictShift 1) := (X.continuous_restrictShift 1).measurable
    have hne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congrArg (fun z : X ↦ z.val 0) h)
    refine ⟨Measure.dirac x₀, Measure.dirac x₁, inferInstance, inferInstance,
      ⟨hT_meas, by rw [Measure.map_dirac' hT_meas]; rfl⟩,
      ⟨hT_meas, by rw [Measure.map_dirac' hT_meas]; rfl⟩, fun heq ↦ ?_⟩
    have hval := congrArg (fun μ : Measure X ↦ μ {x₀}) heq
    simp [Measure.dirac_apply' _ isClosed_singleton.measurableSet, hne.symm] at hval
  · have hcyl : ({x₀} : Set X) = X.subshiftCylinder [false] := by
      ext z; simp only [mem_singleton_iff, Subshift.mem_subshiftCylinder_iff]
      refine ⟨fun h ↦ by subst h; rfl, fun hz ↦ Subtype.ext ?_⟩
      have hzX : z.val ∈ (X : Set (ℕ → Bool)) := z.property
      rw [hull_two_const_carrier, mem_insert_iff, mem_singleton_iff] at hzX
      rcases hzX with h0 | h1; · exact h0
      have hget := (prefixWord_eq_iff.mp hz).2 0 (by simp); rw [h1] at hget; simp at hget
    have hclopen : IsClopen ({x₀} : Set X) := hcyl ▸ X.isClopen_subshiftCylinder [false]
    exact ⟨hclopen, PaperLib.Descriptive.isBoldfaceSigma0_of_isClopen hclopen 3⟩
end FeebleSpecWitnesses

/-! ### 3. Empirical word occurrences, quasi-regular points, and measure-generic points -/

section WordOccurrenceBounds
variable {A : Type*}
/-- Empirical occurrence count `e(w, x, N) = # {j < N | prefixWord (shift j x) w.length = w}`. -/
def wordOccCountSeq (w : List A) (x : ℕ → A) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun j ↦ prefixWord (shift j x) w.length = w).card

/-- Definitional expansion of `wordOccCountSeq`. -/
theorem wordOccCountSeq_def (w : List A) (x : ℕ → A) (N : ℕ) : wordOccCountSeq w x N =
    (by
      classical
      exact ((Finset.range N).filter fun j ↦ prefixWord (shift j x) w.length = w).card) :=
  rfl

/-- At horizon `0`, `wordOccCountSeq` vanishes. -/
@[simp, grind =] theorem wordOccCountSeq_zero (w : List A) (x : ℕ → A) :
    wordOccCountSeq w x 0 = 0 := by
  classical
  simp [wordOccCountSeq_def]

/-- The empty word `[]` occurs at every position `j < N`. -/
@[simp, grind =] theorem wordOccCountSeq_nil (x : ℕ → A) (N : ℕ) :
    wordOccCountSeq ([] : List A) x N = N := by
  classical
  simp [wordOccCountSeq_def]

/-- `wordOccCountSeq w x N` never exceeds `N`. -/
theorem wordOccCountSeq_le (w : List A) (x : ℕ → A) (N : ℕ) : wordOccCountSeq w x N ≤ N := by
  classical
  rw [wordOccCountSeq_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- One-step recursion for `wordOccCountSeq`. -/
theorem wordOccCountSeq_succ (w : List A) (x : ℕ → A) (N : ℕ) :
    wordOccCountSeq w x (N + 1) = wordOccCountSeq w x N +
      (by
        classical
        exact if prefixWord (shift N x) w.length = w then 1 else 0) := by
  classical
  simp [wordOccCountSeq_def, Finset.range_add_one, Finset.filter_insert, add_comm]
  split_ifs <;> simp [add_comm]

/-- `wordOccCountSeq w x N` depends only on `prefixWord x (N + w.length)`. -/
theorem wordOccCountSeq_eq_of_prefixWord_eq {w : List A} {x y : ℕ → A} {N : ℕ}
    (h : prefixWord x (N + w.length) = prefixWord y (N + w.length)) :
    wordOccCountSeq w x N = wordOccCountSeq w y N := by
  classical
  rw [wordOccCountSeq_def, wordOccCountSeq_def]; congr 1
  refine Finset.filter_congr fun j hj ↦ ?_
  have hjN := Finset.mem_range.mp hj
  suffices prefixWord (shift j x) w.length = prefixWord (shift j y) w.length by rw [this]
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hji : j + i < N + w.length := by simp at hi₁; omega
  have hget := congrArg (fun u : List A ↦ u[j + i]?) h
  rw [List.getElem?_eq_getElem (by simpa using hji), List.getElem?_eq_getElem (by simpa using hji),
    getElem_prefixWord, getElem_prefixWord] at hget
  simpa [shift_apply, add_comm j i] using Option.some.inj hget

/-- Exact shift additivity of `wordOccCountSeq` across adjacent windows of lengths `M` and `K`. -/
theorem wordOccCountSeq_add (w : List A) (x : ℕ → A) (M K : ℕ) :
    wordOccCountSeq w x (M + K) = wordOccCountSeq w x M + wordOccCountSeq w (shift M x) K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← add_assoc, wordOccCountSeq_succ, ih, wordOccCountSeq_succ, add_assoc, shift_add M K x]

/-- Factor occurrences `# {j < B.length + 1 - w.length | (B.drop j).take w.length = w}` of `w` in
`B : List A` (`B.length` when `w = []`). -/
def wordOccCountList (w B : List A) : ℕ := by
  classical
  exact if w = [] then B.length
    else ((Finset.range (B.length + 1 - w.length)).filter fun j ↦ (B.drop j).take w.length = w).card

/-- Definitional expansion of `wordOccCountList`. -/
theorem wordOccCountList_def (w B : List A) : wordOccCountList w B = (by
    classical
    exact if w = [] then B.length else
      ((Finset.range (B.length + 1 - w.length)).filter fun j ↦
        (B.drop j).take w.length = w).card) :=
  rfl

/-- The empty word `[]` has occurrence count `B.length` in `B`. -/
@[simp, grind =] theorem wordOccCountList_nil (B : List A) :
    wordOccCountList ([] : List A) B = B.length := by
  classical
  simp [wordOccCountList_def]

/-- Formula for `wordOccCountList w B` when `w ≠ []`. -/
theorem wordOccCountList_eq_of_ne_nil {w : List A} (hw : w ≠ []) (B : List A) :
    wordOccCountList w B = (by
      classical
      exact ((Finset.range (B.length + 1 - w.length)).filter
        fun j ↦ (B.drop j).take w.length = w).card) := by
  classical
  rw [wordOccCountList_def, ite_eq_right hw]

/-- When `B.length < w.length`, `wordOccCountList w B = 0`. -/
theorem wordOccCountList_eq_zero_of_lt {w B : List A} (h : B.length < w.length) :
    wordOccCountList w B = 0 := by
  classical
  rw [wordOccCountList_eq_of_ne_nil (List.length_pos_iff.mp (by omega)),
    show B.length + 1 - w.length = 0 by omega]; simp

/-- For every non-empty word `w`, `wordOccCountList w B ≤ B.length + 1 - w.length`. -/
theorem wordOccCountList_le_sub_of_ne_nil {w : List A} (hw : w ≠ []) (B : List A) :
    wordOccCountList w B ≤ B.length + 1 - w.length := by
  classical
  rw [wordOccCountList_eq_of_ne_nil hw]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `wordOccCountList w B` never exceeds `B.length`. -/
theorem wordOccCountList_le_length (w B : List A) : wordOccCountList w B ≤ B.length := by
  by_cases hw : w = []; · subst hw; simp
  have := List.length_pos_iff.mpr hw
  exact (wordOccCountList_le_sub_of_ne_nil hw B).trans (by omega)

private lemma drop_take_eq_prefixWord_of_prefixWord_eq {x : ℕ → A} {B : List A}
    (hpre : prefixWord x B.length = B) {j m : ℕ} (hjm : j + m ≤ B.length) :
    (B.drop j).take m = prefixWord (shift j x) m :=
  List.ext_getElem (by simp; omega) fun i hi₁ _ ↦ by
    rw [List.getElem_take, List.getElem_drop, getElem_prefixWord, shift_apply]
    simpa [add_comm j i] using ((prefixWord_eq_iff.mp hpre).2 (j + i) (by simp at hi₁; omega)).symm

/-- Finite-prefix comparison: if `prefixWord (shift M x) B.length = B`, then
`|(wordOccCountSeq w (shift M x) B.length : ℝ) - (wordOccCountList w B : ℝ)| ≤ w.length`. -/
theorem abs_wordOccCountSeq_sub_wordOccCountList_le {w B : List A} {x : ℕ → A} {M : ℕ}
    (hpre : prefixWord (shift M x) B.length = B) :
    |(wordOccCountSeq w (shift M x) B.length : ℝ) - (wordOccCountList w B : ℝ)| ≤
      (w.length : ℝ) := by
  classical
  by_cases hw : w = []; · subst hw; simp
  have hw_pos : 1 ≤ w.length := List.length_pos_iff.mpr hw
  let K : ℕ := B.length + 1 - w.length
  let Sseq := (Finset.range B.length).filter fun j ↦ prefixWord (shift j (shift M x)) w.length = w
  let Slist := (Finset.range K).filter fun j ↦ (B.drop j).take w.length = w
  have hsub : Slist ⊆ Sseq := fun j hj ↦ by
    obtain ⟨hjr, htake⟩ := Finset.mem_filter.mp hj; have hjK := Finset.mem_range.mp hjr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (drop_take_eq_prefixWord_of_prefixWord_eq hpre (by omega)).symm.trans htake⟩
  have hsdiff : Sseq \ Slist ⊆ Finset.Ico K B.length := fun j hj ↦ by
    obtain ⟨hjseq, hjnot⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hjr, hpw⟩ := Finset.mem_filter.mp hjseq; have hjB := Finset.mem_range.mp hjr
    refine Finset.mem_Ico.mpr ⟨?_, hjB⟩; by_contra hlt; push Not at hlt
    exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
      (drop_take_eq_prefixWord_of_prefixWord_eq hpre (by omega)).trans hpw⟩)
  have hle₁ : wordOccCountList w B ≤ wordOccCountSeq w (shift M x) B.length := by
    rw [wordOccCountList_eq_of_ne_nil hw, wordOccCountSeq_def]; exact Finset.card_le_card hsub
  have hle₂ : wordOccCountSeq w (shift M x) B.length ≤ wordOccCountList w B + w.length := by
    rw [wordOccCountList_eq_of_ne_nil hw, wordOccCountSeq_def]
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hrem := (Finset.card_le_card hsdiff).trans (by rw [Nat.card_Ico]; omega : _ ≤ w.length)
    change Sseq.card ≤ Slist.card + w.length; omega
  exact abs_le.mpr ⟨by linarith [Nat.cast_le (α := ℝ).mpr hle₁, Nat.cast_nonneg (α := ℝ) w.length],
    by linarith [show (wordOccCountSeq w (shift M x) B.length : ℝ) ≤
      (wordOccCountList w B : ℝ) + (w.length : ℝ) by exact_mod_cast hle₂]⟩

/-- Finite-list concatenation bound for `wordOccCountList w (B₁ ++ B₂)`. -/
theorem abs_wordOccCountList_append_sub_le (w B₁ B₂ : List A) :
    |(wordOccCountList w (B₁ ++ B₂) : ℝ) - (wordOccCountList w B₁ : ℝ) -
        (wordOccCountList w B₂ : ℝ)| ≤ (w.length : ℝ) := by
  classical
  by_cases hw : w = []; · subst hw; simp
  have hw_pos : 1 ≤ w.length := List.length_pos_iff.mpr hw
  let K₁ := B₁.length + 1 - w.length; let K₂ := B₂.length + 1 - w.length
  let K₁₂ := (B₁ ++ B₂).length + 1 - w.length
  let S₁ := (Finset.range K₁).filter fun j ↦ (B₁.drop j).take w.length = w
  let S₂ := (Finset.range K₂).filter fun j ↦ (B₂.drop j).take w.length = w
  let S₁₂ := (Finset.range K₁₂).filter fun j ↦ ((B₁ ++ B₂).drop j).take w.length = w
  let S₂_shift := S₂.map (addLeftEmbedding B₁.length)
  have hdisj : Disjoint S₁ S₂_shift := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    have hjK₁ := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
    rcases Finset.mem_map.mp hj₂ with ⟨k, _, rfl⟩; change B₁.length + k < K₁ at hjK₁; omega
  have hsub : S₁ ∪ S₂_shift ⊆ S₁₂ := fun j hj ↦ by
    rcases Finset.mem_union.mp hj with hj₁ | hj₂
    · obtain ⟨hjr, htake⟩ := Finset.mem_filter.mp hj₁; have hjK₁ := Finset.mem_range.mp hjr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [K₁₂]; omega), ?_⟩
      rwa [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    · rcases Finset.mem_map.mp hj₂ with ⟨k, hk, rfl⟩
      obtain ⟨hkr, htake⟩ := Finset.mem_filter.mp hk; have hkK₂ := Finset.mem_range.mp hkr
      change B₁.length + k ∈ S₁₂
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [K₁₂]; omega), ?_⟩
      rw [List.drop_append, show B₁.length + k - B₁.length = k by omega,
        show B₁.drop (B₁.length + k) = [] from List.drop_eq_nil_of_le (by omega),
        List.nil_append, htake]
  have hsdiff : S₁₂ \ (S₁ ∪ S₂_shift) ⊆ Finset.Ico K₁ B₁.length := fun j hj ↦ by
    obtain ⟨hj₁₂, hjnot⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hjr, htake⟩ := Finset.mem_filter.mp hj₁₂; have hjK₁₂ := Finset.mem_range.mp hjr
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      apply hjnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩))
      rwa [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)] at htake
    · by_contra hgeB₁; push Not at hgeB₁
      apply hjnot (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j - B₁.length,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [K₁₂] at hjK₁₂; omega), ?_⟩,
        by change B₁.length + (j - B₁.length) = j; omega⟩))
      rwa [List.drop_append, show B₁.drop j = [] from List.drop_eq_nil_of_le hgeB₁,
        List.nil_append] at htake
  have hge : wordOccCountList w B₁ + wordOccCountList w B₂ ≤ wordOccCountList w (B₁ ++ B₂) := by
    rw [wordOccCountList_eq_of_ne_nil hw, wordOccCountList_eq_of_ne_nil hw,
      wordOccCountList_eq_of_ne_nil hw]
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hcard
  have hle : wordOccCountList w (B₁ ++ B₂) ≤
      wordOccCountList w B₁ + wordOccCountList w B₂ + w.length := by
    rw [wordOccCountList_eq_of_ne_nil hw, wordOccCountList_eq_of_ne_nil hw,
      wordOccCountList_eq_of_ne_nil hw]
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hcard
    have hrem := (Finset.card_le_card hsdiff).trans (by rw [Nat.card_Ico]; omega : _ ≤ w.length)
    change S₁₂.card ≤ S₁.card + S₂.card + w.length; omega
  have h₁ : (wordOccCountList w B₁ : ℝ) + (wordOccCountList w B₂ : ℝ) ≤
      (wordOccCountList w (B₁ ++ B₂) : ℝ) := by exact_mod_cast hge
  have h₂ : (wordOccCountList w (B₁ ++ B₂) : ℝ) ≤
      (wordOccCountList w B₁ : ℝ) + (wordOccCountList w B₂ : ℝ) + (w.length : ℝ) := by
    exact_mod_cast hle
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) w.length], by linarith⟩

/-- Iterated block-concatenation bound for `wordOccCountList` across `Bs : List (List A)`. -/
theorem abs_wordOccCountList_flatten_sub_sum_le (w : List A) (Bs : List (List A)) :
    |(wordOccCountList w Bs.flatten : ℝ) - ((Bs.map (wordOccCountList w)).sum : ℝ)| ≤
      (Bs.length : ℝ) * (w.length : ℝ) := by
  induction Bs with
  | nil =>
    by_cases hw : w = []; · subst hw; simp
    rw [List.flatten_nil, wordOccCountList_eq_zero_of_lt
      (by simpa using List.length_pos_iff.mpr hw)]; simp
  | cons B Bs ih =>
    rw [List.flatten_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_add, Nat.cast_one]
    have happ := abs_wordOccCountList_append_sub_le w B Bs.flatten
    rw [show (wordOccCountList w (B ++ Bs.flatten) : ℝ) -
          ((wordOccCountList w B : ℝ) + ((Bs.map (wordOccCountList w)).sum : ℝ)) =
        ((wordOccCountList w (B ++ Bs.flatten) : ℝ) - (wordOccCountList w B : ℝ) -
          (wordOccCountList w Bs.flatten : ℝ)) +
        ((wordOccCountList w Bs.flatten : ℝ) - ((Bs.map (wordOccCountList w)).sum : ℝ)) by ring]
    exact (abs_add_le _ _).trans (by linarith)

/-- Hamming perturbation bound: for `v.length = v'.length` and `1 ≤ w.length`,
`|(wordOccCountList w v : ℝ) - (wordOccCountList w v' : ℝ)| ≤ w.length * hammingCount v v'`. -/
theorem abs_wordOccCountList_sub_le_mul_hammingCount {w v v' : List A}
    (hlen : v.length = v'.length) (hw : 1 ≤ w.length) :
    |(wordOccCountList w v : ℝ) - (wordOccCountList w v' : ℝ)| ≤
      (w.length : ℝ) * (hammingCount v v' : ℝ) := by
  classical
  have hw_ne : w ≠ [] := List.length_pos_iff.mp (by omega)
  have hbound : ∀ u₁ u₂ : List A, u₁.length = u₂.length →
      wordOccCountList w u₁ ≤ wordOccCountList w u₂ + w.length * hammingCount u₁ u₂ := by
    intro u₁ u₂ hu_len
    let K := u₁.length + 1 - w.length
    let S₁ := (Finset.range K).filter fun j ↦ (u₁.drop j).take w.length = w
    let S₂ := (Finset.range K).filter fun j ↦ (u₂.drop j).take w.length = w
    let D := (Finset.range u₁.length).filter fun p ↦ u₁[p]? ≠ u₂[p]?
    have hsdiff : S₁ \ S₂ ⊆ D.biUnion fun p ↦ Finset.Ico (p + 1 - w.length) (p + 1) := fun j hj ↦ by
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨hjr, htake₁⟩ := Finset.mem_filter.mp hj₁; have hjK := Finset.mem_range.mp hjr
      have hex_k : ∃ k : Fin w.length, u₁[j + k.val]? ≠ u₂[j + k.val]? := by
        by_contra hall; push Not at hall
        refine hj₂ (Finset.mem_filter.mpr ⟨hjr, (List.ext_getElem (by simp; omega) fun k hk₁ _ ↦ ?_
          : (u₁.drop j).take w.length = (u₂.drop j).take w.length).symm.trans htake₁⟩)
        have heqk := hall ⟨k, by simp at hk₁; omega⟩
        rw [List.getElem?_eq_getElem (by simp at hk₁; omega),
          List.getElem?_eq_getElem (by simp at hk₁; omega), Option.some.injEq] at heqk
        simpa [List.getElem_take, List.getElem_drop] using heqk
      obtain ⟨⟨k, hkw⟩, hk_ne⟩ := hex_k
      exact Finset.mem_biUnion.mpr ⟨j + k, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hk_ne⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have hcard_sdiff : (S₁ \ S₂).card ≤ w.length * D.card :=
      (Finset.card_le_card hsdiff).trans <| Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum (g := fun _ ↦ w.length) fun _ _ ↦ by rw [Nat.card_Ico]; omega).trans
          (by simp [mul_comm])
    have hcard_le : S₁.card ≤ S₂.card + (S₁ \ S₂).card := by
      have := Finset.card_sdiff_add_card_inter S₁ S₂
      have := Finset.card_le_card (Finset.inter_subset_right : S₁ ∩ S₂ ⊆ S₂); omega
    rw [wordOccCountList_eq_of_ne_nil hw_ne, wordOccCountList_eq_of_ne_nil hw_ne,
      show u₂.length + 1 - w.length = K by rw [← hu_len],
      show hammingCount u₁ u₂ = D.card by rw [hammingCount_def, ← hu_len, min_self]]
    exact hcard_le.trans (Nat.add_le_add_left hcard_sdiff _)
  have h12 : (wordOccCountList w v : ℝ) ≤
      (wordOccCountList w v' : ℝ) + (w.length : ℝ) * (hammingCount v v' : ℝ) := by
    exact_mod_cast hbound v v' hlen
  have h21 : (wordOccCountList w v' : ℝ) ≤
      (wordOccCountList w v : ℝ) + (w.length : ℝ) * (hammingCount v v' : ℝ) := by
    have := hbound v' v hlen.symm; rw [hammingCount_comm v' v] at this; exact_mod_cast this
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end WordOccurrenceBounds

namespace Subshift
section QuasiRegularAndGeneric
variable {A : Type*} [TopologicalSpace A]
/-- The **quasi-regular set** `Q(X)` of points `x : X` where empirical word frequencies converge. -/
def quasiRegularSet (X : Subshift A ℕ) : Set X :=
  {x : X | ∀ w ∈ prefixLanguage (X : Set (ℕ → A)),
    ∃ r : ℝ, Tendsto (fun N : ℕ ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) atTop (𝓝 r)}

/-- Definitional expansion of `Subshift.quasiRegularSet`. -/
theorem quasiRegularSet_def (X : Subshift A ℕ) : X.quasiRegularSet =
    {x : X | ∀ w ∈ prefixLanguage (X : Set (ℕ → A)),
      ∃ r : ℝ, Tendsto (fun N : ℕ ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) atTop (𝓝 r)} := rfl

/-- Membership characterization for `Subshift.quasiRegularSet`. -/
@[simp, grind =] theorem mem_quasiRegularSet_iff {X : Subshift A ℕ} {x : X} :
    x ∈ X.quasiRegularSet ↔ ∀ w ∈ prefixLanguage (X : Set (ℕ → A)),
      ∃ r : ℝ, Tendsto (fun N : ℕ ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) atTop (𝓝 r) :=
          Iff.rfl

/-- Unconditional all-words characterization of `X.quasiRegularSet`. -/
theorem mem_quasiRegularSet_iff_forall_list {X : Subshift A ℕ} {x : X} :
    x ∈ X.quasiRegularSet ↔ ∀ w : List A,
      ∃ r : ℝ, Tendsto (fun N : ℕ ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) atTop (𝓝 r) := by
  refine ⟨fun hx w ↦ ?_, fun hx w _ ↦ hx w⟩
  by_cases hw : w ∈ prefixLanguage (X : Set (ℕ → A)); · exact hx w hw
  refine ⟨0, tendsto_const_nhds.congr' <| Filter.Eventually.of_forall fun N ↦ ?_⟩
  have hzero : wordOccCountSeq w x.val N = 0 := by
    classical
    rw [wordOccCountSeq_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ hjw ↦ hw ⟨shift j x.val, X.mapsTo j x.property, hjw⟩
  simp [hzero]

/-- The set `G_ν` of **`ν`-generic points** of `X : Subshift A ℕ` with respect to `ν : Measure X`.
-/
def genericPoints (X : Subshift A ℕ) [MeasurableSpace X] (ν : Measure X) : Set X :=
  {x : X | ∀ w : List A, Tendsto (fun N : ℕ ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) atTop
    (𝓝 (ν.real (X.subshiftCylinder w)))}

/-- Definitional expansion of `Subshift.genericPoints`. -/
theorem genericPoints_def (X : Subshift A ℕ) [MeasurableSpace X] (ν : Measure X) :
    X.genericPoints ν = {x : X | ∀ w : List A,
      Tendsto (fun N : ℕ ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) atTop
        (𝓝 (ν.real (X.subshiftCylinder w)))} := rfl

/-- Membership characterization for `X.genericPoints ν`. -/
@[simp, grind =] theorem mem_genericPoints_iff {X : Subshift A ℕ} [MeasurableSpace X]
    {ν : Measure X} {x : X} : x ∈ X.genericPoints ν ↔ ∀ w : List A,
      Tendsto (fun N : ℕ ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) atTop
        (𝓝 (ν.real (X.subshiftCylinder w))) := Iff.rfl

/-- All-words membership characterization for `X.genericPoints ν`. -/
theorem mem_genericPoints_iff_forall_list {X : Subshift A ℕ} [MeasurableSpace X]
    {ν : Measure X} {x : X} : x ∈ X.genericPoints ν ↔ ∀ w : List A,
      Tendsto (fun N : ℕ ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) atTop
        (𝓝 (ν.real (X.subshiftCylinder w))) := Iff.rfl

/-- Under `[IsProbabilityMeasure ν]`, `x ∈ X.genericPoints ν` holds iff empirical frequencies
converge to `ν.real [w]_X` for all non-empty admissible words `w ∈ prefixLanguage X`. -/
theorem mem_genericPoints_iff_forall_nonempty_admissible {X : Subshift A ℕ} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {x : X} :
    x ∈ X.genericPoints ν ↔ ∀ w ∈ prefixLanguage (X : Set (ℕ → A)), w ≠ [] →
      Tendsto (fun N : ℕ ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) atTop
        (𝓝 (ν.real (X.subshiftCylinder w))) := by
  refine ⟨fun hx w _ _ ↦ hx w, fun hx w ↦ ?_⟩
  by_cases hw_nil : w = []
  · subst hw_nil; rw [subshiftCylinder_nil, probReal_univ]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  · by_cases hw_mem : w ∈ prefixLanguage (X : Set (ℕ → A)); · exact hx w hw_mem hw_nil
    rw [subshiftCylinder_eq_empty_iff.mpr hw_mem, measureReal_empty]
    refine tendsto_const_nhds.congr' <| Filter.Eventually.of_forall fun N ↦ ?_
    have hzero : wordOccCountSeq w x.val N = 0 := by
      classical
      rw [wordOccCountSeq_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ hjw ↦ hw_mem ⟨shift j x.val, X.mapsTo j x.property, hjw⟩
    simp [hzero]

/-- Every `ν`-generic point is quasi-regular: `X.genericPoints ν ⊆ X.quasiRegularSet`. -/
theorem genericPoints_subset_quasiRegularSet (X : Subshift A ℕ) [MeasurableSpace X]
    (ν : Measure X) : X.genericPoints ν ⊆ X.quasiRegularSet :=
  fun _ hx w _ ↦ ⟨ν.real (X.subshiftCylinder w), hx w⟩

/-- Over a discrete alphabet `A`, `x ↦ (wordOccCountSeq w x.1 N : ℝ) / (N : ℝ)` is continuous. -/
theorem continuous_wordOccCountSeq_div [DiscreteTopology A] (X : Subshift A ℕ) (w : List A)
    (N : ℕ) : Continuous (fun x : X ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ContinuousAt.congr_of_eventuallyEq
    (continuousAt_const : ContinuousAt (fun _ : X ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)) x) ?_
  filter_upwards [(X.isOpen_subshiftCylinder (prefixWord x.val (N + w.length))).mem_nhds (by simp)]
    with y hy
  rw [mem_subshiftCylinder_iff, length_prefixWord] at hy
  rw [wordOccCountSeq_eq_of_prefixWord_eq hy]

/-- Over a countable discrete alphabet `A`, `X.quasiRegularSet` is $\boldsymbol{\Pi}^0_3(X)$. -/
theorem isBoldfacePi0_three_quasiRegularSet [DiscreteTopology A] [Countable A]
    (X : Subshift A ℕ) : PaperLib.Descriptive.IsBoldfacePi0 3 X.quasiRegularSet := by
  let f : List A → ℕ → X → ℝ := fun w N x ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)
  have hf_cont : ∀ w N, Continuous (f w N) := fun w N ↦ X.continuous_wordOccCountSeq_div w N
  have hconv_iff : ∀ (w : List A) (x : X), (∃ r : ℝ, Tendsto (f w · x) atTop (𝓝 r)) ↔
      ∀ k : ℕ, ∃ M : ℕ, ∀ n m : ℕ, M ≤ n → M ≤ m → |f w n x - f w m x| ≤ 1 / ((k : ℝ) + 1) :=
    fun w x ↦ ⟨fun ⟨r, hr⟩ k ↦ by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hr (1 / (2 * ((k : ℝ) + 1))) (by positivity)
      refine ⟨M, fun n m hn hm ↦ ?_⟩
      have hn' := hM n hn; have hm' := hM m hm; rw [Real.dist_eq] at hn' hm'
      have htri : |f w n x - f w m x| ≤ |f w n x - r| + |f w m x - r| := by
        simpa [sub_sub_sub_cancel_right] using abs_sub (f w n x - r) (f w m x - r)
      have hhalf : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
        field_simp; ring
      linarith,
    fun hcauchy ↦ cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hlt : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hε]; linarith
      obtain ⟨M, hM⟩ := hcauchy k
      exact ⟨M, fun n hn m hm ↦ by rw [Real.dist_eq]; exact (hM n m hn hm).trans_lt hlt⟩⟩
  have hset_eq : X.quasiRegularSet = ⋂ w : List A, ⋂ k : ℕ, ⋃ M : ℕ, ⋂ n : ℕ, ⋂ m : ℕ,
      if M ≤ n ∧ M ≤ m then {x : X | |f w n x - f w m x| ≤ 1 / ((k : ℝ) + 1)} else Set.univ := by
    ext x; rw [mem_quasiRegularSet_iff_forall_list]; simp only [mem_iInter, mem_iUnion]
    refine forall_congr' fun w ↦ (hconv_iff w x).trans <| forall_congr' fun k ↦
      exists_congr fun M ↦ forall_congr' fun n ↦ forall_congr' fun m ↦ ?_
    by_cases h : M ≤ n ∧ M ≤ m
    · rw [ite_eq_left h]; exact ⟨fun hmn ↦ hmn h.1 h.2, fun hle _ _ ↦ hle⟩
    · rw [ite_eq_right h]; exact ⟨fun _ ↦ trivial, fun _ hn hm ↦ False.elim (h ⟨hn, hm⟩)⟩
  rw [hset_eq]
  refine PaperLib.Descriptive.IsBoldfacePi0.iInter fun w ↦
    PaperLib.Descriptive.IsBoldfacePi0.iInter_nat fun k ↦
      (PaperLib.Descriptive.IsBoldfaceSigma0.iUnion_nat fun M ↦
        (PaperLib.Descriptive.IsBoldfacePi0.iInter_nat fun n ↦
          PaperLib.Descriptive.IsBoldfacePi0.iInter_nat fun m ↦ ?_).isBoldfaceSigma0_succ
      ).isBoldfacePi0_succ
  by_cases h : M ≤ n ∧ M ≤ m
  · rw [ite_eq_left h, PaperLib.Descriptive.isBoldfacePi0_one_iff]
    exact isClosed_le (((hf_cont w n).sub (hf_cont w m)).abs) continuous_const
  · rw [ite_eq_right h]; exact PaperLib.Descriptive.IsBoldfacePi0.univ

/-- Over a countable discrete alphabet `A`, `X.genericPoints ν` is $\boldsymbol{\Pi}^0_3(X)$. -/
theorem isBoldfacePi0_three_genericPoints [DiscreteTopology A] [Countable A]
    (X : Subshift A ℕ) [MeasurableSpace X] (ν : Measure X) :
    PaperLib.Descriptive.IsBoldfacePi0 3 (X.genericPoints ν) := by
  let f : List A → ℕ → X → ℝ := fun w N x ↦ (wordOccCountSeq w x.val N : ℝ) / (N : ℝ)
  have hf_cont : ∀ w N, Continuous (f w N) := fun w N ↦ X.continuous_wordOccCountSeq_div w N
  have htend_iff : ∀ (w : List A) (x : X),
      Tendsto (f w · x) atTop (𝓝 (ν.real (X.subshiftCylinder w))) ↔
        ∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
          |f w N x - ν.real (X.subshiftCylinder w)| ≤ 1 / ((k : ℝ) + 1) := fun w x ↦ by
    rw [Metric.tendsto_atTop]; refine ⟨fun h k ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨M, hM⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨M, fun N hN ↦ by rw [← Real.dist_eq]; exact (hM N hN).le⟩
    · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hlt : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hε]; linarith
      obtain ⟨M, hM⟩ := h k
      exact ⟨M, fun N hN ↦ by rw [Real.dist_eq]; exact (hM N hN).trans_lt hlt⟩
  have hset_eq : X.genericPoints ν = ⋂ w : List A, ⋂ k : ℕ, ⋃ M : ℕ, ⋂ N : ℕ,
      if M ≤ N then {x : X | |f w N x - ν.real (X.subshiftCylinder w)| ≤ 1 / ((k : ℝ) + 1)}
      else Set.univ := by
    ext x; rw [mem_genericPoints_iff_forall_list]; simp only [mem_iInter, mem_iUnion]
    refine forall_congr' fun w ↦ (htend_iff w x).trans <| forall_congr' fun k ↦
      exists_congr fun M ↦ forall_congr' fun N ↦ ?_
    by_cases h : M ≤ N
    · rw [ite_eq_left h]; exact ⟨fun hN ↦ hN h, fun hle _ ↦ hle⟩
    · rw [ite_eq_right h]; exact ⟨fun _ ↦ trivial, fun _ hMN ↦ False.elim (h hMN)⟩
  rw [hset_eq]
  refine PaperLib.Descriptive.IsBoldfacePi0.iInter fun w ↦
    PaperLib.Descriptive.IsBoldfacePi0.iInter_nat fun k ↦
      (PaperLib.Descriptive.IsBoldfaceSigma0.iUnion_nat fun M ↦
        (PaperLib.Descriptive.IsBoldfacePi0.iInter_nat fun N ↦ ?_).isBoldfaceSigma0_succ
      ).isBoldfacePi0_succ
  by_cases h : M ≤ N
  · rw [ite_eq_left h, PaperLib.Descriptive.isBoldfacePi0_one_iff]
    exact isClosed_le (((hf_cont w N).sub continuous_const).abs) continuous_const
  · rw [ite_eq_right h]; exact PaperLib.Descriptive.IsBoldfacePi0.univ
end QuasiRegularAndGeneric

/-! ### 4. Measure uniqueness on cylinders and specification-cycle approximation -/

section MeasureUniqueness
private lemma isPiSystem_subshiftCylinders {A : Type*} [TopologicalSpace A] (X : Subshift A ℕ) :
    IsPiSystem ({s : Set X | ∃ w : List A, s = X.subshiftCylinder w} ∪ {∅}) := by
  rintro s₁ (⟨u, rfl⟩ | rfl) s₂ (⟨v, rfl⟩ | rfl) _
  · rw [X.subshiftCylinder_inter u v]
    classical
    split_ifs <;> [exact Or.inl ⟨v, rfl⟩; exact Or.inl ⟨u, rfl⟩; exact Or.inr rfl]
  · simp
  · simp
  · simp

private lemma borel_eq_generateFrom_subshiftCylinders {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] (X : Subshift A ℕ) :
    borel X = MeasurableSpace.generateFrom
      ({s : Set X | ∃ w : List A, s = X.subshiftCylinder w} ∪ {∅}) := by
  have : SecondCountableTopology A := DiscreteTopology.secondCountableTopology_of_countable
  have : SecondCountableTopology (ℕ → A) := inferInstance
  have : SecondCountableTopology X := Subtype.secondCountableTopology (X : Set (ℕ → A))
  have hbasis : IsTopologicalBasis {s : Set X | ∃ w : List A, s = X.subshiftCylinder w} := by
    refine isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨w, rfl⟩; exact X.isOpen_subshiftCylinder w) fun x U hxU hU_open ↦ ?_
    obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU_open
    obtain ⟨W, ⟨y, n, rfl⟩, hxW, hWV⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ A).exists_subset_of_mem_open
        (show x ∈ Subtype.val ⁻¹' V from hVU ▸ hxU) hV_open
    refine ⟨X.subshiftCylinder (PiNat.res y n).reverse, ⟨_, rfl⟩, ?_, ?_⟩
    · rwa [subshiftCylinder_eq_preimage_wordCylinder, mem_preimage, PiNat.wordCylinder_reverse_res]
    · rw [← hVU, subshiftCylinder_eq_preimage_wordCylinder, PiNat.wordCylinder_reverse_res]
      exact preimage_mono hWV
  rw [hbasis.borel_eq_generateFrom]
  refine le_antisymm (MeasurableSpace.generateFrom_mono subset_union_left)
    (MeasurableSpace.generateFrom_le ?_)
  rintro s (hs | rfl); · exact MeasurableSpace.measurableSet_generateFrom hs
  exact @MeasurableSet.empty X (MeasurableSpace.generateFrom _)

/-- **Measure uniqueness on non-empty admissible symbolic cylinders**: distinct Borel probability
measures `μ ≠ ν` on `X : Subshift A ℕ` disagree on `[w]_X` for some non-empty admissible word `w`.
-/
theorem exists_nonempty_list_measure_subshiftCylinder_ne {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] (X : Subshift A ℕ) [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≠ ν) :
    ∃ w : List A, w ≠ [] ∧ w ∈ prefixLanguage (X : Set (ℕ → A)) ∧
      μ.real (X.subshiftCylinder w) ≠ ν.real (X.subshiftCylinder w) := by
  by_contra hall; push Not at hall; apply hμν
  refine ext_of_generate_finite ({s : Set X | ∃ w : List A, s = X.subshiftCylinder w} ∪ {∅})
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_subshiftCylinders X))
    (isPiSystem_subshiftCylinders X) ?_ (by rw [measure_univ, measure_univ])
  rintro s (⟨w, rfl⟩ | rfl)
  · by_cases hw_nil : w = []; · subst hw_nil; rw [subshiftCylinder_nil, measure_univ, measure_univ]
    by_cases hw_mem : w ∈ prefixLanguage (X : Set (ℕ → A))
    · exact (measureReal_eq_measureReal_iff).mp (hall w hw_nil hw_mem)
    · rw [subshiftCylinder_eq_empty_iff.mpr hw_mem, measure_empty, measure_empty]
  · simp
end MeasureUniqueness

section SpecCycleApproximation
private lemma restrictShift_iterate_nat {A : Type*} [TopologicalSpace A]
    (X : Subshift A ℕ) (j : ℕ) (x : X) : (X.restrictShift 1)^[j] x = X.restrictShift j x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, ← X.restrictShift_add]

private lemma hasSum_measureReal_subshiftCylinder_length {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] (X : Subshift A ℕ) [MeasurableSpace X] [BorelSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (M : ℕ) :
    HasSum (fun v : {v : List A // v.length = M} ↦ ρ.real (X.subshiftCylinder v.val)) 1 := by
  have htsum : ∑' v : {v : List A // v.length = M}, ρ (X.subshiftCylinder v.val) = 1 := by
    rw [← measure_iUnion (X.pairwise_disjoint_subshiftCylinder_length M)
      (fun v ↦ X.measurableSet_subshiftCylinder v.val), X.iUnion_subshiftCylinder_length M,
      measure_univ]
  have htoReal := ENNReal.hasSum_toReal (htsum ▸ ENNReal.one_ne_top)
  rwa [← ENNReal.tsum_toReal_eq fun v ↦ measure_ne_top ρ _, htsum, ENNReal.toReal_one] at htoReal

private lemma abs_sum_measureReal_mul_wordOccCountList_sub_le {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (X : Subshift A ℕ) [MeasurableSpace X] [BorelSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] (hmp : MeasurePreserving (X.restrictShift 1) ρ ρ)
    {w : List A} (hw : w ≠ []) {M : ℕ} (hwM : w.length ≤ M)
    (S : Finset {v : List A // v.length = M}) {δ₁ : ℝ}
    (hS_mass : 1 - δ₁ ≤ ∑ v ∈ S, ρ.real (X.subshiftCylinder v.val)) :
    |(∑ v ∈ S, ρ.real (X.subshiftCylinder v.val) * (wordOccCountList w v.val : ℝ)) -
        ((M + 1 - w.length : ℕ) : ℝ) * ρ.real (X.subshiftCylinder w)| ≤
      ((M + 1 - w.length : ℕ) : ℝ) * δ₁ := by
  classical
  have hw_pos : 1 ≤ w.length := List.length_pos_iff.mpr hw
  let K : ℕ := M + 1 - w.length; let U : Set X := ⋃ v ∈ S, X.subshiftCylinder v.val
  have hU_meas : MeasurableSet U :=
    S.measurableSet_biUnion fun v _ ↦ X.measurableSet_subshiftCylinder v.val
  have hcompl_le : ρ.real Uᶜ ≤ δ₁ := by
    rw [measureReal_compl hU_meas, probReal_univ, measureReal_biUnion_finset
      (fun u _ v _ huv ↦ (X.pairwise_disjoint_subshiftCylinder_length M) huv)
      (fun v _ ↦ X.measurableSet_subshiftCylinder v.val)]; linarith
  have hj_eq : ∀ j ∈ Finset.range K, ∑ v ∈ S, ρ.real (X.subshiftCylinder v.val) *
      (if (v.val.drop j).take w.length = w then (1 : ℝ) else 0) =
        ρ.real ((X.restrictShift j ⁻¹' X.subshiftCylinder w) ∩ U) := fun j hj ↦ by
    have hjM : j + w.length ≤ M := by have := Finset.mem_range.mp hj; omega
    have hinter : (X.restrictShift j ⁻¹' X.subshiftCylinder w) ∩ U =
        ⋃ v ∈ S.filter (fun v ↦ (v.val.drop j).take w.length = w), X.subshiftCylinder v.val := by
      ext x; simp only [U, mem_inter_iff, mem_preimage, mem_subshiftCylinder_iff, coe_restrictShift,
        mem_iUnion, Finset.mem_filter]
      exact ⟨fun ⟨hxw, v, hvS, hxv⟩ ↦ ⟨v, ⟨hvS,
          (drop_take_eq_prefixWord_of_prefixWord_eq hxv
              (by rw [v.property]; exact hjM)).trans hxw⟩, hxv⟩,
        fun ⟨v, ⟨hvS, htake⟩, hxv⟩ ↦ ⟨(drop_take_eq_prefixWord_of_prefixWord_eq hxv
          (by rw [v.property]; exact hjM)).symm.trans htake, v, hvS, hxv⟩⟩
    rw [hinter, measureReal_biUnion_finset
      (fun u _ v _ huv ↦ (X.pairwise_disjoint_subshiftCylinder_length M) huv)
      (fun v _ ↦ X.measurableSet_subshiftCylinder v.val), Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  have hsum_swap : ∑ v ∈ S, ρ.real (X.subshiftCylinder v.val) * (wordOccCountList w v.val : ℝ) =
      ∑ j ∈ Finset.range K, ρ.real ((X.restrictShift j ⁻¹' X.subshiftCylinder w) ∩ U) := by
    trans ∑ v ∈ S, ∑ j ∈ Finset.range K,
      ρ.real (X.subshiftCylinder v.val) * (if (v.val.drop j).take w.length = w then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum, wordOccCountList_eq_of_ne_nil hw]; congr 2
      rw [v.property, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl hj_eq
  have hj_inv : ∀ j : ℕ,
      ρ.real (X.restrictShift j ⁻¹' X.subshiftCylinder w) = ρ.real (X.subshiftCylinder w) :=
    fun j ↦ by
      rw [← funext (restrictShift_iterate_nat X j)]
      exact (hmp.iterate j).measureReal_preimage
        (X.measurableSet_subshiftCylinder w).nullMeasurableSet
  rw [hsum_swap]
  have hK_mul : (K : ℝ) * ρ.real (X.subshiftCylinder w) =
      ∑ j ∈ Finset.range K, ρ.real (X.restrictShift j ⁻¹' X.subshiftCylinder w) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hj_inv j, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change |∑ j ∈ Finset.range K, ρ.real ((X.restrictShift j ⁻¹' X.subshiftCylinder w) ∩ U) -
      (K : ℝ) * ρ.real (X.subshiftCylinder w)| ≤ (K : ℝ) * δ₁
  rw [hK_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ δ₁) fun j _ ↦ ?_).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  let Aj := X.restrictShift j ⁻¹' X.subshiftCylinder w
  have hAj_meas : MeasurableSet Aj :=
    (X.measurableSet_subshiftCylinder w).preimage (X.continuous_restrictShift j).measurable
  have hsplit : ρ.real Aj = ρ.real (Aj ∩ U) + ρ.real (Aj ∩ Uᶜ) := by
    rw [← measureReal_union (disjoint_compl_right.inter_left' Aj |>.inter_right' Aj)
      (hAj_meas.inter hU_meas.compl), inter_union_compl]
  rw [show ρ.real (Aj ∩ U) - ρ.real Aj = -ρ.real (Aj ∩ Uᶜ) by linarith, abs_neg,
    abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono inter_subset_right).trans hcompl_le

private lemma exists_glued_cycle_of_blocks {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℕ} {G : Set (List A)} {ε : ℝ} {M : ℕ}
    (hglue : ∀ u ∈ G, ∀ v ∈ prefixLanguage (X : Set (ℕ → A)), v.length = M →
      ∃ s v' : List A, v'.length = v.length ∧ (s.length : ℝ) ≤ ε * (v.length : ℝ) ∧
        normHammingDist v v' < ε ∧ u ++ s ++ v' ∈ G)
    (Vs : List (List A))
    (hVs_mem : ∀ v ∈ Vs, v ∈ prefixLanguage (X : Set (ℕ → A)) ∧ v.length = M) :
    ∀ u ∈ G, ∃ B : List A,
      Vs.length * M ≤ B.length ∧ (B.length : ℝ) ≤ (Vs.length : ℝ) * (1 + ε) * (M : ℝ) ∧
      u ++ B ∈ G ∧ ∀ w : List A, w ≠ [] →
        |(wordOccCountList w B : ℝ) - ((Vs.map (wordOccCountList w)).sum : ℝ)| ≤
          (Vs.length : ℝ) * (2 * (w.length : ℝ) + ε * (M : ℝ) * ((w.length : ℝ) + 1)) := by
  induction Vs with
  | nil =>
    intro u hu; refine ⟨[], by simp, by simp, by simpa using hu, fun w hw ↦ ?_⟩
    rw [wordOccCountList_eq_zero_of_lt (by simpa using List.length_pos_iff.mpr hw)]; simp
  | cons v Vs ih =>
    intro u hu; obtain ⟨hvL, hvM⟩ := hVs_mem v List.mem_cons_self
    obtain ⟨s, v', hv'_len, hs_len, hdist, husv'⟩ := hglue u hu v hvL hvM
    rw [hvM] at hv'_len hs_len
    obtain ⟨B₀, hB₀_ge, hB₀_le, huB₀, hB₀_occ⟩ :=
      ih (fun v₁ hv₁ ↦ hVs_mem v₁ (List.mem_cons_of_mem v hv₁)) (u ++ s ++ v') husv'
    refine ⟨s ++ v' ++ B₀, ?_, ?_, by simpa [List.append_assoc] using huB₀, fun w hw ↦ ?_⟩
    · simp only [List.length_cons, List.length_append, hv'_len, add_mul, one_mul]; omega
    · simp only [List.length_cons, List.length_append, hv'_len]; push_cast; linarith
    · have hw_pos : 1 ≤ w.length := List.length_pos_iff.mpr hw
      have hham : (hammingCount v v' : ℝ) ≤ ε * (M : ℝ) := by
        rcases eq_or_ne M 0 with rfl | hM_ne
        · rw [List.length_eq_zero_iff.mp hvM]
          have := hammingCount_le_length_left ([] : List A) v'; simp at this; simp [this]
        · rw [normHammingDist_def, hvM,
            div_lt_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM_ne))] at hdist; exact hdist.le
      have happ₁ := abs_wordOccCountList_append_sub_le w (s ++ v') B₀
      have happ₂ := abs_wordOccCountList_append_sub_le w s v'
      have hs_nn : |(wordOccCountList w s : ℝ)| ≤ ε * (M : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.cast_le.mpr (wordOccCountList_le_length w s)).trans hs_len
      have hv_diff : |(wordOccCountList w v' : ℝ) - (wordOccCountList w v : ℝ)| ≤
          (w.length : ℝ) * (ε * (M : ℝ)) := by
        rw [abs_sub_comm]
        exact (abs_wordOccCountList_sub_le_mul_hammingCount (hvM.trans hv'_len.symm) hw_pos).trans
          (mul_le_mul_of_nonneg_left hham (Nat.cast_nonneg _))
      have hih_w := hB₀_occ w hw
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        show (wordOccCountList w (s ++ v' ++ B₀) : ℝ) -
            ((wordOccCountList w v : ℝ) + ((Vs.map (wordOccCountList w)).sum : ℝ)) =
          ((wordOccCountList w (s ++ v' ++ B₀) : ℝ) - (wordOccCountList w (s ++ v') : ℝ) -
            (wordOccCountList w B₀ : ℝ)) +
          ((wordOccCountList w (s ++ v') : ℝ) - (wordOccCountList w s : ℝ) -
            (wordOccCountList w v' : ℝ)) + (wordOccCountList w s : ℝ) +
          ((wordOccCountList w v' : ℝ) - (wordOccCountList w v : ℝ)) +
          ((wordOccCountList w B₀ : ℝ) - ((Vs.map (wordOccCountList w)).sum : ℝ)) by ring]
      have ht₂ := (abs_add_le _ _).trans (add_le_add happ₁ happ₂)
      have ht₃ := (abs_add_le _ _).trans (add_le_add ht₂ hs_nn)
      have ht₄ := (abs_add_le _ _).trans (add_le_add ht₃ hv_diff)
      exact (abs_add_le _ _).trans ((add_le_add ht₄ hih_w).trans (by nlinarith))

private lemma abs_glued_freq_sub_weighted_avg_le {A : Type*} {B w : List A}
    {K_blk M W_max : ℕ} {ε η Sig : ℝ}
    (hK_pos : 1 ≤ K_blk) (hM_pos : 1 ≤ M) (hw_le_W : w.length ≤ W_max) (hε_pos : 0 < ε)
    (hW_div_M : (3 * (W_max : ℝ)) / (M : ℝ) ≤ η / 8) (hε_bound : ε * ((W_max : ℝ) + 2) ≤ η / 8)
    (hB_ge : K_blk * M ≤ B.length) (hB_le : (B.length : ℝ) ≤ (K_blk : ℝ) * (1 + ε) * (M : ℝ))
    (hSig_nonneg : 0 ≤ Sig) (hSig_le_KM : Sig ≤ (K_blk : ℝ) * (M : ℝ))
    (hB_occ : |(wordOccCountList w B : ℝ) - Sig| ≤
      (K_blk : ℝ) * (2 * (w.length : ℝ) + ε * (M : ℝ) * ((w.length : ℝ) + 1))) :
    |(wordOccCountList w B : ℝ) / (B.length : ℝ) - Sig / ((K_blk : ℝ) * (M : ℝ))| ≤ η / 2 := by
  have hK_pos_real : (0 : ℝ) < (K_blk : ℝ) := Nat.cast_pos.mpr hK_pos
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hKM_pos_real : (0 : ℝ) < (K_blk : ℝ) * (M : ℝ) := mul_pos hK_pos_real hM_pos_real
  have hB_ge_KM_real : (K_blk : ℝ) * (M : ℝ) ≤ (B.length : ℝ) := by exact_mod_cast hB_ge
  have hB_pos_real : (0 : ℝ) < (B.length : ℝ) := hKM_pos_real.trans_le hB_ge_KM_real
  have hnum₁ : |(wordOccCountList w B : ℝ) - Sig| ≤
      (K_blk : ℝ) * (2 * (W_max : ℝ) + ε * (M : ℝ) * ((W_max : ℝ) + 1)) := by
    have hwW : (w.length : ℝ) ≤ (W_max : ℝ) := Nat.cast_le.mpr hw_le_W
    have hεM_nn : 0 ≤ ε * (M : ℝ) := mul_nonneg hε_pos.le hM_pos_real.le
    exact hB_occ.trans (mul_le_mul_of_nonneg_left (by nlinarith) hK_pos_real.le)
  have hdiv₁ : |((wordOccCountList w B : ℝ) - Sig) / (B.length : ℝ)| ≤
      (2 * (W_max : ℝ)) / (M : ℝ) + ε * ((W_max : ℝ) + 1) := by
    rw [abs_div, abs_of_pos hB_pos_real]
    exact (div_le_div₀ (by positivity) hnum₁ hKM_pos_real hB_ge_KM_real).trans_eq
      (by field_simp [hK_pos_real.ne', hM_pos_real.ne'])
  have hlen_diff : |(K_blk : ℝ) * (M : ℝ) - (B.length : ℝ)| ≤ ε * ((K_blk : ℝ) * (M : ℝ)) :=
    abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ ε * ((K_blk : ℝ) * (M : ℝ)) by positivity]⟩
  have hdiv₂ : |Sig * ((K_blk : ℝ) * (M : ℝ) - (B.length : ℝ)) /
      ((B.length : ℝ) * ((K_blk : ℝ) * (M : ℝ)))| ≤ ε := by
    rw [abs_div, abs_mul, abs_of_nonneg hSig_nonneg, abs_of_pos (mul_pos hB_pos_real hKM_pos_real),
      div_le_iff₀ (mul_pos hB_pos_real hKM_pos_real)]
    exact (mul_le_mul hSig_le_KM hlen_diff (abs_nonneg _) hKM_pos_real.le).trans
      (by nlinarith [hB_ge_KM_real, hKM_pos_real.le, hε_pos.le])
  rw [show (wordOccCountList w B : ℝ) / (B.length : ℝ) - Sig / ((K_blk : ℝ) * (M : ℝ)) =
      ((wordOccCountList w B : ℝ) - Sig) / (B.length : ℝ) +
        Sig * ((K_blk : ℝ) * (M : ℝ) - (B.length : ℝ)) /
          ((B.length : ℝ) * ((K_blk : ℝ) * (M : ℝ))) by
    field_simp [hB_pos_real.ne', hKM_pos_real.ne']; ring]
  have h2W : (2 * (W_max : ℝ)) / (M : ℝ) ≤ η / 8 :=
    (by gcongr; linarith : (2 * (W_max : ℝ)) / (M : ℝ) ≤ (3 * (W_max : ℝ)) / (M : ℝ)).trans
      hW_div_M
  have hη_nn : 0 ≤ η := by linarith [hε_bound, show 0 ≤ ε * ((W_max : ℝ) + 2) by positivity]
  have hquarter : ((2 * (W_max : ℝ)) / (M : ℝ) + ε * ((W_max : ℝ) + 1)) + ε ≤ η / 4 := by
    linarith [h2W, hε_bound]
  exact (abs_add_le _ _).trans ((add_le_add hdiv₁ hdiv₂).trans (hquarter.trans (by linarith)))

private lemma abs_weighted_avg_sub_measureReal_le {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (X : Subshift A ℕ) [MeasurableSpace X] [BorelSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] (hmp : MeasurePreserving (X.restrictShift 1) ρ ρ)
    {M W_max D : ℕ} (hM_pos : 1 ≤ M) (hD_pos : (0 : ℝ) < (D : ℝ))
    (S : Finset {v : List A // v.length = M}) (c : {v : List A // v.length = M} → ℕ)
    {δ₁ η : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le_eta : δ₁ ≤ η / 16)
    (hS_div_D_eta : (S.card : ℝ) / (D : ℝ) ≤ η / 32)
    (hW_div_M : (3 * (W_max : ℝ)) / (M : ℝ) ≤ η / 8)
    (hS_mass : 1 - δ₁ ≤ ∑ v ∈ S, ρ.real (X.subshiftCylinder v.val))
    (hc_le : ∀ v, (c v : ℝ) ≤ (D : ℝ) * ρ.real (X.subshiftCylinder v.val))
    (hc_gt : ∀ v, (D : ℝ) * ρ.real (X.subshiftCylinder v.val) - 1 ≤ (c v : ℝ))
    (hK_pos : 1 ≤ ∑ v ∈ S, c v) (hK_div_le_one : ((∑ v ∈ S, c v : ℕ) : ℝ) / (D : ℝ) ≤ 1)
    (hK_div_ge : 1 - δ₁ - (S.card : ℝ) / (D : ℝ) ≤ ((∑ v ∈ S, c v : ℕ) : ℝ) / (D : ℝ))
    {w : List A} (hw_ne : w ≠ []) (hw_le_W : w.length ≤ W_max) (hw_lt_M : w.length < M) :
    |((∑ v ∈ S, c v * wordOccCountList w v.val : ℕ) : ℝ) /
        (((∑ v ∈ S, c v : ℕ) : ℝ) * (M : ℝ)) - ρ.real (X.subshiftCylinder w)| ≤ η / 2 := by
  let K_blk : ℕ := ∑ v ∈ S, c v
  let Sig : ℝ := ((∑ v ∈ S, c v * wordOccCountList w v.val : ℕ) : ℝ)
  let E_S : ℝ := ∑ v ∈ S, ρ.real (X.subshiftCylinder v.val) * (wordOccCountList w v.val : ℝ)
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hK_pos_real : (0 : ℝ) < (K_blk : ℝ) := Nat.cast_pos.mpr hK_pos
  have hKM_pos_real : (0 : ℝ) < (K_blk : ℝ) * (M : ℝ) := mul_pos hK_pos_real hM_pos_real
  have hSig_le_KM : Sig ≤ (K_blk : ℝ) * (M : ℝ) := by
    have hnat : ∑ v ∈ S, c v * wordOccCountList w v.val ≤ K_blk * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ ↦
        Nat.mul_le_mul_left (c v) ((wordOccCountList_le_length w v.val).trans v.property.le)
    simpa only [Sig, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hSig_DM : |Sig / ((D : ℝ) * (M : ℝ)) - E_S / (M : ℝ)| ≤ (S.card : ℝ) / (D : ℝ) := by
    have hSig_div_D : |Sig / (D : ℝ) - E_S| ≤ (M : ℝ) * ((S.card : ℝ) / (D : ℝ)) := by
      have hrew : Sig / (D : ℝ) - E_S = ∑ v ∈ S, (((c v : ℝ) / (D : ℝ) -
          ρ.real (X.subshiftCylinder v.val)) * (wordOccCountList w v.val : ℝ)) := by
        simp only [Sig, E_S, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hrew]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ (1 / (D : ℝ)) * (M : ℝ)) fun v _ ↦ ?_).trans
          (by rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl)
      rw [abs_mul, abs_of_nonneg (a := (wordOccCountList w v.val : ℝ)) (Nat.cast_nonneg _)]
      have hcv_abs : |(c v : ℝ) / (D : ℝ) - ρ.real (X.subshiftCylinder v.val)| ≤ 1 / (D : ℝ) := by
        have hmul : |(c v : ℝ) - (D : ℝ) * ρ.real (X.subshiftCylinder v.val)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hc_gt v], by linarith [hc_le v]⟩
        rw [← show ((c v : ℝ) - (D : ℝ) * ρ.real (X.subshiftCylinder v.val)) / (D : ℝ) =
          (c v : ℝ) / (D : ℝ) - ρ.real (X.subshiftCylinder v.val) by field_simp [hD_pos.ne'],
          abs_div, abs_of_pos hD_pos]
        exact div_le_div_of_nonneg_right hmul hD_pos.le
      exact mul_le_mul hcv_abs
        (Nat.cast_le.mpr ((wordOccCountList_le_length w v.val).trans v.property.le))
        (Nat.cast_nonneg _) (by positivity)
    rwa [show Sig / ((D : ℝ) * (M : ℝ)) - E_S / (M : ℝ) = (Sig / (D : ℝ) - E_S) / (M : ℝ) by
      field_simp [hD_pos.ne', hM_pos_real.ne'], abs_div, abs_of_pos hM_pos_real,
      div_le_iff₀ hM_pos_real, mul_comm]
  have hES_div_M :
      |E_S / (M : ℝ) - ρ.real (X.subshiftCylinder w)| ≤ δ₁ + (W_max : ℝ) / (M : ℝ) := by
    have htrunc := abs_sum_measureReal_mul_wordOccCountList_sub_le X hmp hw_ne hw_lt_M.le S hS_mass
    let K_M : ℕ := M + 1 - w.length
    have hw_pos : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
    have hKM_add : K_M + w.length = M + 1 := by omega
    have hKM_eq : (K_M : ℝ) - (M : ℝ) = 1 - (w.length : ℝ) := by
      have hreal : (K_M : ℝ) + (w.length : ℝ) = (M : ℝ) + 1 := by exact_mod_cast hKM_add
      linarith
    have hM_sub_KM : |(K_M : ℝ) - (M : ℝ)| ≤ (W_max : ℝ) := by
      rw [hKM_eq, abs_le]
      have hw1 : (1 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hw_pos
      have hwW : (w.length : ℝ) ≤ (W_max : ℝ) := Nat.cast_le.mpr hw_le_W
      exact ⟨by linarith, by linarith⟩
    have hρ_le_one : ρ.real (X.subshiftCylinder w) ≤ 1 :=
      probReal_univ (μ := ρ) ▸ measureReal_mono (subset_univ _)
    rw [show E_S / (M : ℝ) - ρ.real (X.subshiftCylinder w) =
        (E_S - (K_M : ℝ) * ρ.real (X.subshiftCylinder w)) / (M : ℝ) +
          (((K_M : ℝ) - (M : ℝ)) * ρ.real (X.subshiftCylinder w)) / (M : ℝ) by
      field_simp [hM_pos_real.ne']; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hM_pos_real, div_le_iff₀ hM_pos_real, mul_comm δ₁]
      exact htrunc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ₁_pos.le)
    · rw [abs_div, abs_mul, abs_of_pos hM_pos_real, abs_of_nonneg measureReal_nonneg]
      gcongr; exact (mul_le_of_le_one_right (abs_nonneg _) hρ_le_one).trans hM_sub_KM
  have hSig_KD : |Sig / ((K_blk : ℝ) * (M : ℝ)) - Sig / ((D : ℝ) * (M : ℝ))| ≤
      δ₁ + (S.card : ℝ) / (D : ℝ) := by
    have hKD_diff : |1 - (K_blk : ℝ) / (D : ℝ)| ≤ δ₁ + (S.card : ℝ) / (D : ℝ) := by
      rw [abs_of_nonneg (by linarith [hK_div_le_one])]; linarith [hK_div_ge]
    rw [show Sig / ((K_blk : ℝ) * (M : ℝ)) - Sig / ((D : ℝ) * (M : ℝ)) =
        (Sig / ((K_blk : ℝ) * (M : ℝ))) * (1 - (K_blk : ℝ) / (D : ℝ)) by
          field_simp [hK_pos_real.ne', hD_pos.ne', hM_pos_real.ne'],
      abs_mul, abs_of_nonneg (a := Sig / ((K_blk : ℝ) * (M : ℝ))) (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hKM_pos_real).mpr hSig_le_KM)).trans
      hKD_diff
  change |Sig / ((K_blk : ℝ) * (M : ℝ)) - ρ.real (X.subshiftCylinder w)| ≤ η / 2
  rw [show Sig / ((K_blk : ℝ) * (M : ℝ)) - ρ.real (X.subshiftCylinder w) =
      (Sig / ((K_blk : ℝ) * (M : ℝ)) - Sig / ((D : ℝ) * (M : ℝ))) +
        (Sig / ((D : ℝ) * (M : ℝ)) - E_S / (M : ℝ)) +
        (E_S / (M : ℝ) - ρ.real (X.subshiftCylinder w)) by ring]
  have hW1 : (W_max : ℝ) / (M : ℝ) ≤ η / 8 :=
    (by gcongr; linarith : (W_max : ℝ) / (M : ℝ) ≤ (3 * (W_max : ℝ)) / (M : ℝ)).trans hW_div_M
  have ht₂ := (abs_add_le _ _).trans (add_le_add hSig_KD hSig_DM)
  exact ((abs_add_le _ _).trans (add_le_add ht₂ hES_div_M)).trans
    (by linarith [hδ₁_le_eta, hS_div_D_eta, hW1, hδ₁_pos])

/-- **Specification-cycle frequency approximation lemma**: over a countable discrete alphabet `A`,
if `X : Subshift A ℕ` satisfies `X.HasRightFeebleSpecificationOn G` and `ρ` is a
`X.restrictShift 1`-invariant Borel probability measure on `X`, then for every finite family `F` of
non-empty words, accuracy `η > 0`, and minimum length `L_min ≥ 1`, there exists `L_max ≥ L_min`
such that every `u ∈ G` extends by some `B` with `L_min ≤ B.length ≤ L_max`, `u ++ B ∈ G`, and
empirical frequencies within `η` of `ρ.real (X.subshiftCylinder w)` for all `w ∈ F`. -/
theorem exists_spec_cycle_of_measurePreserving {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Countable A] (X : Subshift A ℕ) {G : Set (List A)}
    (hspec : X.HasRightFeebleSpecificationOn G) [MeasurableSpace X] [BorelSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] (hmp : MeasurePreserving (X.restrictShift 1) ρ ρ)
    (F : Finset (List A)) (hF : ∀ w ∈ F, w ≠ []) {η : ℝ} (hη : 0 < η) {L_min : ℕ}
    (hL_min : 1 ≤ L_min) :
    ∃ L_max : ℕ, L_min ≤ L_max ∧ ∀ u ∈ G, ∃ B : List A,
      L_min ≤ B.length ∧ B.length ≤ L_max ∧ u ++ B ∈ G ∧
      ∀ w ∈ F, |(wordOccCountList w B : ℝ) / (B.length : ℝ) -
        ρ.real (X.subshiftCylinder w)| ≤ η := by
  classical
  rcases hspec with ⟨_, _, _, hG_glue⟩
  let W_max : ℕ := F.sup List.length + 1
  have hw_le_W : ∀ w ∈ F, w.length ≤ W_max := fun w hw ↦
    (Finset.le_sup (f := List.length) hw).trans (Nat.le_succ _)
  let ε : ℝ := min (1 / 2) (η / (8 * ((W_max : ℝ) + 2)))
  have hε_pos : 0 < ε := by positivity
  have hε_bound : ε * ((W_max : ℝ) + 2) ≤ η / 8 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  obtain ⟨N_ε, hN_ε⟩ := hG_glue ε hε_pos
  obtain ⟨M₀, hM₀_gt⟩ := exists_nat_gt ((24 * (W_max : ℝ)) / η)
  let M : ℕ := max (max N_ε L_min) (max W_max M₀ + 1)
  have hM_ge_N : N_ε ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_ge_Lmin : L_min ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM_gt_W : W_max < M :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (le_max_right _ _)
  have hM_gt_M₀ : M₀ < M :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) (le_max_right _ _)
  have hM_pos : 1 ≤ M := le_trans hL_min hM_ge_Lmin
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hW_div_M : (3 * (W_max : ℝ)) / (M : ℝ) ≤ η / 8 := by
    have h1 := (div_lt_iff₀ hη).mp (hM₀_gt.trans (Nat.cast_lt.mpr hM_gt_M₀))
    rw [div_le_iff₀ hM_pos_real]; linarith
  let δ₁ : ℝ := min (1 / 4) (η / 16)
  have hδ₁_pos : 0 < δ₁ := by positivity
  obtain ⟨S₀, hS₀_all⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (hasSum_measureReal_subshiftCylinder_length X ρ M)).1 (1 - δ₁) (by linarith))
  let S : Finset {v : List A // v.length = M} :=
    S₀.filter fun v ↦ 0 < ρ.real (X.subshiftCylinder v.val)
  have hS_mass_gt : 1 - δ₁ < ∑ v ∈ S, ρ.real (X.subshiftCylinder v.val) := by
    have hzero : ∑ v ∈ S₀.filter (fun v ↦ ¬ 0 < ρ.real (X.subshiftCylinder v.val)),
        ρ.real (X.subshiftCylinder v.val) = 0 := Finset.sum_eq_zero fun v hv ↦
      le_antisymm (not_lt.mp (Finset.mem_filter.mp hv).2) measureReal_nonneg
    linarith [hS₀_all S₀ le_rfl, Finset.sum_filter_add_sum_filter_not S₀
      (fun v : {v : List A // v.length = M} ↦ 0 < ρ.real (X.subshiftCylinder v.val))
      (fun v ↦ ρ.real (X.subshiftCylinder v.val))]
  have hS_mass_le_one : ∑ v ∈ S, ρ.real (X.subshiftCylinder v.val) ≤ 1 := by
    rw [← measureReal_biUnion_finset
      (fun u _ v _ huv ↦ (X.pairwise_disjoint_subshiftCylinder_length M) huv)
      (fun v _ ↦ X.measurableSet_subshiftCylinder v.val), ← probReal_univ (μ := ρ)]
    exact measureReal_mono (subset_univ _)
  obtain ⟨D₀, hD₀_gt⟩ := exists_nat_gt ((32 * (S.card : ℝ)) / η)
  let D : ℕ := max D₀ (4 * S.card) + 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hS_div_D_quarter : (S.card : ℝ) / (D : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hD_pos]
    have : (4 : ℝ) * (S.card : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (le_max_right D₀ (4 * S.card)).trans (Nat.le_succ _)
    linarith
  have hS_div_D_eta : (S.card : ℝ) / (D : ℝ) ≤ η / 32 := by
    have hgt : (32 * (S.card : ℝ)) / η < (D : ℝ) :=
      hD₀_gt.trans (Nat.cast_lt.mpr (Nat.lt_succ_of_le (le_max_left _ _)))
    rw [div_lt_iff₀ hη] at hgt; rw [div_le_iff₀ hD_pos]; linarith
  let c : {v : List A // v.length = M} → ℕ := fun v ↦
    Nat.floor ((D : ℝ) * ρ.real (X.subshiftCylinder v.val))
  have hc_le : ∀ v, (c v : ℝ) ≤ (D : ℝ) * ρ.real (X.subshiftCylinder v.val) := fun v ↦
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  have hc_gt : ∀ v, (D : ℝ) * ρ.real (X.subshiftCylinder v.val) - 1 ≤ (c v : ℝ) := fun v ↦ by
    linarith [Nat.lt_floor_add_one ((D : ℝ) * ρ.real (X.subshiftCylinder v.val))]
  let K_blk : ℕ := ∑ v ∈ S, c v
  have hK_div_le_one : (K_blk : ℝ) / (D : ℝ) ≤ 1 := by
    rw [div_le_one hD_pos, show (K_blk : ℝ) = ∑ v ∈ S, (c v : ℝ) from Nat.cast_sum S c]
    exact (Finset.sum_le_sum fun v _ ↦ hc_le v).trans <|
      (Finset.mul_sum _ _ _).symm.trans_le (by nlinarith)
  have hK_div_ge : 1 - δ₁ - (S.card : ℝ) / (D : ℝ) ≤ (K_blk : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hD_pos, show (1 - δ₁ - (S.card : ℝ) / (D : ℝ)) * (D : ℝ) =
      (D : ℝ) * (1 - δ₁) - (S.card : ℝ) by field_simp]
    have h1 := Finset.sum_le_sum fun v (_ : v ∈ S) ↦ hc_gt v
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Nat.cast_sum] at h1
    nlinarith [hS_mass_gt.le]
  have hK_pos : 1 ≤ K_blk := by
    by_contra hK0
    have hhalf : (1 / 2 : ℝ) ≤ (K_blk : ℝ) / (D : ℝ) := by linarith [min_le_left (1 / 4) (η / 16)]
    rw [show K_blk = 0 by omega, Nat.cast_zero, zero_div] at hhalf; linarith
  have htoList_sum : ∀ g : {v : List A // v.length = M} → ℕ,
      (S.toList.map g).sum = ∑ v ∈ S, g v := fun g ↦ by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  let Vs : List (List A) := S.toList.flatMap fun v ↦ List.replicate (c v) v.val
  have hVs_len : Vs.length = K_blk := by
    simp only [Vs, List.length_flatMap, List.length_replicate]; exact htoList_sum c
  have hVs_mem : ∀ u_blk ∈ Vs, u_blk ∈ prefixLanguage (X : Set (ℕ → A)) ∧ u_blk.length = M := by
    intro u_blk hu_blk; rcases List.mem_flatMap.mp hu_blk with ⟨v, hv_list, hv_rep⟩
    rw [List.eq_of_mem_replicate hv_rep]
    exact ⟨X.subshiftCylinder_nonempty_iff.mp
      (nonempty_of_measureReal_ne_zero (Finset.mem_filter.mp (Finset.mem_toList.mp hv_list)).2.ne'),
      v.property⟩
  have hVs_occ : ∀ w : List A,
      (Vs.map (wordOccCountList w)).sum = ∑ v ∈ S, c v * wordOccCountList w v.val := fun w ↦ by
    have hmap : ∀ L : List {v : List A // v.length = M},
        (((L.flatMap fun v ↦ List.replicate (c v) v.val).map (wordOccCountList w)).sum) =
          (L.map fun v ↦ c v * wordOccCountList w v.val).sum := fun L ↦ by
      induction L with
      | nil => simp
      | cons v L ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons, ih]
    rw [hmap S.toList, htoList_sum]
  refine ⟨2 * K_blk * M, hM_ge_Lmin.trans ((one_mul M).symm.trans_le
    (Nat.mul_le_mul_right M (by omega))), fun u huG ↦ ?_⟩
  obtain ⟨B, hB_ge, hB_le_real, huBG, hB_occ⟩ := exists_glued_cycle_of_blocks
    (fun u₁ hu₁ v₁ hv₁L hv₁M ↦ hN_ε u₁ hu₁ v₁ hv₁L (hv₁M ▸ hM_ge_N)) Vs hVs_mem u huG
  rw [hVs_len] at hB_ge hB_le_real hB_occ
  have hB_ge_Lmin : L_min ≤ B.length :=
    hM_ge_Lmin.trans (((one_mul M).symm.trans_le (Nat.mul_le_mul_right M hK_pos)).trans hB_ge)
  have hB_le_Lmax : B.length ≤ 2 * K_blk * M := Nat.cast_le (α := ℝ).mp (by
    push_cast; nlinarith [hB_le_real, min_le_left (1 / 2) (η / (8 * ((W_max : ℝ) + 2))),
      Nat.cast_pos (α := ℝ).mpr hK_pos, hM_pos_real])
  refine ⟨B, hB_ge_Lmin, hB_le_Lmax, huBG, fun w hwF ↦ ?_⟩
  let Sig : ℝ := ((∑ v ∈ S, c v * wordOccCountList w v.val : ℕ) : ℝ)
  have hSig_le_KM : Sig ≤ (K_blk : ℝ) * (M : ℝ) := by
    have hnat : ∑ v ∈ S, c v * wordOccCountList w v.val ≤ K_blk * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ ↦
        Nat.mul_le_mul_left (c v) ((wordOccCountList_le_length w v.val).trans v.property.le)
    simpa only [Sig, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
  have herr₁ := abs_glued_freq_sub_weighted_avg_le hK_pos hM_pos (hw_le_W w hwF) hε_pos
    hW_div_M hε_bound hB_ge hB_le_real (Nat.cast_nonneg _) hSig_le_KM
    (by simpa only [Sig, hVs_occ w] using hB_occ w (hF w hwF))
  have herr₂ := abs_weighted_avg_sub_measureReal_le X hmp hM_pos hD_pos S c hδ₁_pos
    (min_le_right _ _) hS_div_D_eta hW_div_M hS_mass_gt.le hc_le hc_gt hK_pos hK_div_le_one
    hK_div_ge (hF w hwF) (hw_le_W w hwF) (lt_of_le_of_lt (hw_le_W w hwF) hM_gt_W)
  rw [show (wordOccCountList w B : ℝ) / (B.length : ℝ) - ρ.real (X.subshiftCylinder w) =
      ((wordOccCountList w B : ℝ) / (B.length : ℝ) - Sig / ((K_blk : ℝ) * (M : ℝ))) +
        (Sig / ((K_blk : ℝ) * (M : ℝ)) - ρ.real (X.subshiftCylinder w)) by ring]
  exact (abs_add_le _ _).trans (by linarith)
end SpecCycleApproximation
end Subshift
end SymbolicDynamics.FullShift
