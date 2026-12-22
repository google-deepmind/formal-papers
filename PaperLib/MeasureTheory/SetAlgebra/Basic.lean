module

public import Mathlib.Basic.Real.Pointwise
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Order.Lattice.Submodular

/-!
# Set Algebras: Boundedness, Sup-Norm, Submodularity, and Measurable Partitions

This module provides foundational infrastructure for real-valued set functions on a set algebra
`(α, ℬ)` (`MeasureTheory.IsSetAlgebra ℬ`) and finite algebra-measurable partitions via Mathlib's
`Finpartition S`:

- **Indexed finite partitions**: `Finpartition.ofIndexed`, `Finpartition.mem_ofIndexed_parts`, and
  `Finpartition.sum_parts_ofIndexed`, constructing a `Finpartition S` from an indexed finite
  family of pairwise disjoint sets with empty parts discarded.
- **Boundedness and sup-norm on a family**: `MeasureTheory.IsBoundedOn` and
  `MeasureTheory.supNormOn`, closure under algebraic operations and restriction, finite-domain
  automatic boundedness (`MeasureTheory.isBoundedOn_of_finite`,
  `MeasureTheory.isBoundedOn_univ_of_finite`), and guarded supremum bounds.
- **Modularity hierarchy and monotonicity bridges**: `MeasureTheory.IsSubmodularOn`,
  `MeasureTheory.IsSupermodularOn`, `MeasureTheory.IsModularOn`, and
  `MeasureTheory.IsModularPair`, closure properties, bridge to `TauCeti.IsSubmodular`, finite
  singleton diminishing-returns characterization (`isSubmodularOn_univ_iff_singleton_insert`), and
  `MonotoneOn` / `AntitoneOn` bridges.
- **Finite algebra partitions**: `MeasureTheory.IsAlgebraPartition` on `Finpartition S`,
  closure under `empty`, `indiscrete`, `⊤`, `⊓`, `bind`, `restrict`, `avoid`, coarsening, and
  `Finpartition.ofIndexed`.

## Main declarations

- `Finpartition.ofIndexed`, `Finpartition.mem_ofIndexed_parts`, `Finpartition.sum_parts_ofIndexed`.
- `MeasureTheory.isSetAlgebra_univ`, `MeasureTheory.IsSetAlgebra.nonempty`,
  `MeasureTheory.IsBoundedOn`, `MeasureTheory.isBoundedOn_def`, `MeasureTheory.isBoundedOn_iff`,
  `MeasureTheory.isBoundedOn_of_finite`, `MeasureTheory.isBoundedOn_univ_of_finite`,
  `MeasureTheory.supNormOn`, `MeasureTheory.supNormOn_def`, `MeasureTheory.supNormOn_nonneg`,
  `MeasureTheory.abs_le_supNormOn`, `MeasureTheory.supNormOn_le`,
  `MeasureTheory.supNormOn_univ_eq_finset_sup'`.
- `MeasureTheory.IsSubmodularOn`, `MeasureTheory.IsSupermodularOn`, `MeasureTheory.IsModularOn`,
  `MeasureTheory.IsModularPair`, `MeasureTheory.isSubmodularOn_univ_iff_tauCeti`,
  `MeasureTheory.isSubmodularOn_univ_iff_singleton_insert`,
  `MeasureTheory.monotoneOn_neg_iff`, `MeasureTheory.antitoneOn_neg_iff`,
  `MeasureTheory.monotoneOn_add_const_iff`, `MeasureTheory.antitoneOn_add_const_iff`,
  `MeasureTheory.monotoneOn_smul_of_nonneg`, `MeasureTheory.antitoneOn_smul_of_nonneg`,
  `MeasureTheory.monotoneOn_add`, `MeasureTheory.antitoneOn_add`.
- `MeasureTheory.IsAlgebraPartition`, `MeasureTheory.isAlgebraPartition_def`,
  `MeasureTheory.isAlgebraPartition_iff`, `MeasureTheory.isAlgebraPartition_ofIndexed`.

## Formalization notes

None.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz, *Monotonic
  Decompositions of Submodular Set Functions*, arXiv:2406.04728 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Set Finset
open scoped Pointwise

namespace Finpartition

/-- Constructs a `Finpartition S` from a finite index set `I` and pairwise disjoint subsets
`Q i` whose union equals `S`, discarding empty parts. -/
noncomputable def ofIndexed {α ι : Type*} (I : Finset ι) (Q : ι → Set α)
    (hdisj : (I : Set ι).PairwiseDisjoint Q) {S : Set α}
    (hcov : (⋃ i ∈ I, Q i) = S) : Finpartition S :=
  Finpartition.ofErase (I.image Q)
    (by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro A hA B hB hAB
      rw [Finset.mem_coe, Finset.mem_image] at hA hB
      obtain ⟨i, hi, rfl⟩ := hA
      obtain ⟨j, hj, rfl⟩ := hB
      exact hdisj hi hj fun hij ↦ hAB (congrArg Q hij))
    (by
      rw [Finset.sup_image, Finset.sup_set_eq_biUnion]
      simpa using hcov)

/-- Membership in the parts of `Finpartition.ofIndexed`. -/
@[simp]
theorem mem_ofIndexed_parts {α ι : Type*} (I : Finset ι) (Q : ι → Set α)
    (hdisj : (I : Set ι).PairwiseDisjoint Q) {S : Set α}
    (hcov : (⋃ i ∈ I, Q i) = S) {A : Set α} :
    A ∈ (Finpartition.ofIndexed I Q hdisj hcov).parts ↔ A ≠ ∅ ∧ ∃ i ∈ I, Q i = A := by
  simp [Finpartition.ofIndexed, Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_image]

/-- Summing a function vanishing on `∅` over `(Finpartition.ofIndexed I Q hdisj hcov).parts` equals
summing over `i ∈ I`. -/
theorem sum_parts_ofIndexed {α ι M : Type*} [AddCommMonoid M] (I : Finset ι) (Q : ι → Set α)
    (hdisj : (I : Set ι).PairwiseDisjoint Q) {S : Set α}
    (hcov : (⋃ i ∈ I, Q i) = S) {φ : Set α → M} (h0 : φ ∅ = 0) :
    ∑ A ∈ (Finpartition.ofIndexed I Q hdisj hcov).parts, φ A = ∑ i ∈ I, φ (Q i) := by
  classical
  have hpart : (Finpartition.ofIndexed I Q hdisj hcov).parts =
      (I.filter (fun i ↦ Q i ≠ ∅)).image Q := by
    ext A
    simp only [mem_ofIndexed_parts, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hAne, i, hi, rfl⟩
      exact ⟨i, ⟨hi, hAne⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hne⟩, rfl⟩
      exact ⟨hne, i, hi, rfl⟩
  rw [hpart, Finset.sum_image]
  · rw [← Finset.sum_filter_add_sum_filter_not I (fun i ↦ Q i ≠ ∅)]
    have hz : ∑ i ∈ I.filter (fun i ↦ ¬ Q i ≠ ∅), φ (Q i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, not_not] at hi
        rw [hi.2, h0]
    rw [hz, add_zero]
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
    by_contra hne
    have hdj : Disjoint (Q i) (Q j) := hdisj hi.1 hj.1 hne
    rw [hij, disjoint_self] at hdj
    exact hj.2 hdj

end Finpartition

namespace MeasureTheory

/-! ### 1. Boundedness and Sup-Norm on Set Families -/

section Bounded

variable {α : Type*}

/-- The power set `Set.univ : Set (Set α)` is a set algebra. -/
theorem isSetAlgebra_univ : IsSetAlgebra (Set.univ : Set (Set α)) where
  empty_mem := Set.mem_univ ∅
  compl_mem _ _ := Set.mem_univ _
  union_mem _ _ _ _ := Set.mem_univ _

/-- Every set algebra is nonempty because it contains `∅`. -/
theorem IsSetAlgebra.nonempty {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) : ℬ.Nonempty :=
  ⟨∅, hℬ.empty_mem⟩

/-- A real-valued set function `φ` is *bounded on `ℬ`* if `|φ X|` has a uniform upper bound on
`ℬ`. -/
def IsBoundedOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Prop :=
  ∃ b : ℝ, ∀ X ∈ ℬ, |φ X| ≤ b

/-- Definitional unfolding of `MeasureTheory.IsBoundedOn`. -/
theorem isBoundedOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsBoundedOn ℬ φ = (∃ b : ℝ, ∀ X ∈ ℬ, |φ X| ≤ b) := rfl

/-- Logical characterization of `MeasureTheory.IsBoundedOn`. -/
@[simp, grind =]
theorem isBoundedOn_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsBoundedOn ℬ φ ↔ ∃ b : ℝ, ∀ X ∈ ℬ, |φ X| ≤ b := Iff.rfl

/-- Boundedness on `ℬ` is equivalent to having a nonnegative uniform bound on `|φ X|`. -/
theorem isBoundedOn_iff_exists_nonneg {ℬ : Set (Set α)} {φ : Set α → ℝ} :
    IsBoundedOn ℬ φ ↔ ∃ b : ℝ, 0 ≤ b ∧ ∀ X ∈ ℬ, |φ X| ≤ b := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨max b 0, le_max_right b 0, fun X hX ↦ (hb X hX).trans (le_max_left b 0)⟩
  · rintro ⟨b, _, hb⟩
    exact ⟨b, hb⟩

/-- Boundedness of `φ` on `ℬ` gives `BddAbove ((fun X ↦ |φ X|) '' ℬ)`. -/
theorem IsBoundedOn.bddAbove {ℬ : Set (Set α)} {φ : Set α → ℝ} (h : IsBoundedOn ℬ φ) :
    BddAbove ((fun X ↦ |φ X|) '' ℬ) := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by rintro _ ⟨X, hX, rfl⟩; exact hb X hX⟩

/-- Boundedness passes to subfamilies. -/
theorem IsBoundedOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ : Set α → ℝ}
    (h : IsBoundedOn ℬ₂ φ) : IsBoundedOn ℬ₁ φ :=
  let ⟨b, hb⟩ := h
  ⟨b, fun X hX ↦ hb X (hsub hX)⟩

/-- Every set function is bounded on the empty family. -/
theorem isBoundedOn_empty (φ : Set α → ℝ) : IsBoundedOn ∅ φ :=
  ⟨0, fun _ hX ↦ False.elim (notMem_empty _ hX)⟩

/-- Constant set functions are bounded on every family. -/
theorem isBoundedOn_const (ℬ : Set (Set α)) (c : ℝ) : IsBoundedOn ℬ (fun _ ↦ c) :=
  ⟨|c|, fun _ _ ↦ le_rfl⟩

/-- The zero set function is bounded on every family. -/
theorem isBoundedOn_zero (ℬ : Set (Set α)) : IsBoundedOn ℬ (0 : Set α → ℝ) :=
  ⟨0, fun _ _ ↦ by simp⟩

/-- Negation preserves boundedness on `ℬ`. -/
theorem IsBoundedOn.neg {ℬ : Set (Set α)} {φ : Set α → ℝ} (h : IsBoundedOn ℬ φ) :
    IsBoundedOn ℬ (-φ) :=
  let ⟨b, hb⟩ := h
  ⟨b, fun X hX ↦ by simpa only [Pi.neg_apply, abs_neg] using hb X hX⟩

/-- Negation equivalence for boundedness on `ℬ`. -/
theorem isBoundedOn_neg_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsBoundedOn ℬ (-φ) ↔ IsBoundedOn ℬ φ :=
  ⟨fun h ↦ by simpa using h.neg, IsBoundedOn.neg⟩

/-- Sums of bounded set functions on `ℬ` are bounded on `ℬ`. -/
theorem IsBoundedOn.add {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsBoundedOn ℬ φ) (hψ : IsBoundedOn ℬ ψ) : IsBoundedOn ℬ (φ + ψ) := by
  obtain ⟨b₁, hb₁⟩ := hφ
  obtain ⟨b₂, hb₂⟩ := hψ
  exact ⟨b₁ + b₂, fun X hX ↦ (abs_add_le (φ X) (ψ X)).trans (add_le_add (hb₁ X hX) (hb₂ X hX))⟩

/-- Differences of bounded set functions on `ℬ` are bounded on `ℬ`. -/
theorem IsBoundedOn.sub {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsBoundedOn ℬ φ) (hψ : IsBoundedOn ℬ ψ) : IsBoundedOn ℬ (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Scalar multiples of bounded set functions on `ℬ` are bounded on `ℬ`. -/
theorem IsBoundedOn.smul {ℬ : Set (Set α)} (c : ℝ) {φ : Set α → ℝ}
    (h : IsBoundedOn ℬ φ) : IsBoundedOn ℬ (c • φ) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨|c| * b, fun X hX ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb X hX) (abs_nonneg c)

/-- Every set function on a finite type is bounded on every family of sets. -/
theorem isBoundedOn_of_finite [Finite α] (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsBoundedOn ℬ φ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact ⟨(Finset.univ : Finset (Set α)).sup' Finset.univ_nonempty (fun X ↦ |φ X|),
    fun X _ ↦ Finset.le_sup' (fun X : Set α ↦ |φ X|) (Finset.mem_univ X)⟩

/-- Every set function on a finite type is bounded on `Set.univ`. -/
theorem isBoundedOn_univ_of_finite [Finite α] (φ : Set α → ℝ) :
    IsBoundedOn Set.univ φ :=
  isBoundedOn_of_finite Set.univ φ

/-- The supremum norm `‖φ‖` of `φ : Set α → ℝ` over `ℬ`. Guarded by `IsBoundedOn ℬ φ`. -/
noncomputable def supNormOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : ℝ :=
  sSup ((fun X ↦ |φ X|) '' ℬ)

/-- Definitional unfolding of `MeasureTheory.supNormOn`. -/
theorem supNormOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    supNormOn ℬ φ = sSup ((fun X ↦ |φ X|) '' ℬ) := rfl

/-- `MeasureTheory.supNormOn` is nonnegative. -/
theorem supNormOn_nonneg (ℬ : Set (Set α)) (φ : Set α → ℝ) : 0 ≤ supNormOn ℬ φ :=
  Real.sSup_nonneg <| by rintro _ ⟨X, _, rfl⟩; exact abs_nonneg (φ X)

/-- The supremum norm on the empty family is `0`. -/
@[simp]
theorem supNormOn_empty (φ : Set α → ℝ) : supNormOn ∅ φ = 0 := by
  simp [supNormOn_def]

/-- The supremum norm of the zero function is `0`. -/
@[simp]
theorem supNormOn_zero (ℬ : Set (Set α)) : supNormOn ℬ (0 : Set α → ℝ) = 0 := by
  rw [supNormOn_def]
  exact le_antisymm (Real.sSup_le (by rintro _ ⟨X, _, rfl⟩; simp) le_rfl) (supNormOn_nonneg ℬ 0)

/-- Pointwise bound `|φ X| ≤ supNormOn ℬ φ` for `X ∈ ℬ` when `φ` is bounded on `ℬ`. -/
theorem abs_le_supNormOn {ℬ : Set (Set α)} {φ : Set α → ℝ} (hbdd : IsBoundedOn ℬ φ)
    {X : Set α} (hX : X ∈ ℬ) : |φ X| ≤ supNormOn ℬ φ :=
  le_csSup hbdd.bddAbove (Set.mem_image_of_mem _ hX)

/-- Upper bound on `supNormOn ℬ φ` when `ℬ` is nonempty. -/
theorem supNormOn_le {ℬ : Set (Set α)} (hℬ : ℬ.Nonempty) {φ : Set α → ℝ} {b : ℝ}
    (hb : ∀ X ∈ ℬ, |φ X| ≤ b) : supNormOn ℬ φ ≤ b :=
  csSup_le (hℬ.image _) (by rintro _ ⟨X, hX, rfl⟩; exact hb X hX)

/-- Upper bound on `supNormOn ℬ φ` by a nonnegative constant, without requiring `ℬ.Nonempty`. -/
theorem supNormOn_le_of_nonneg {ℬ : Set (Set α)} {φ : Set α → ℝ} {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ X ∈ ℬ, |φ X| ≤ b) : supNormOn ℬ φ ≤ b :=
  Real.sSup_le (by rintro _ ⟨X, hX, rfl⟩; exact hb X hX) hb0

/-- Monotonicity of `MeasureTheory.supNormOn` with respect to the domain family, assuming
boundedness on the larger family. -/
theorem supNormOn_mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ : Set α → ℝ}
    (hbdd : IsBoundedOn ℬ₂ φ) : supNormOn ℬ₁ φ ≤ supNormOn ℬ₂ φ :=
  supNormOn_le_of_nonneg (supNormOn_nonneg ℬ₂ φ) fun _ hX ↦ abs_le_supNormOn hbdd (hsub hX)

/-- Negation preserves `MeasureTheory.supNormOn`. -/
@[simp]
theorem supNormOn_neg (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    supNormOn ℬ (-φ) = supNormOn ℬ φ := by
  simp only [supNormOn_def, Pi.neg_apply, abs_neg]

/-- Positive homogeneity of `MeasureTheory.supNormOn` under scalar multiplication. -/
theorem supNormOn_smul (ℬ : Set (Set α)) (c : ℝ) (φ : Set α → ℝ) :
    supNormOn ℬ (c • φ) = |c| * supNormOn ℬ φ := by
  have himg : (fun X ↦ |(c • φ) X|) '' ℬ = |c| • ((fun X ↦ |φ X|) '' ℬ) := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, Pi.smul_apply, smul_eq_mul, abs_mul]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨|φ X|, ⟨X, hX, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      exact ⟨X, hX, rfl⟩
  rw [supNormOn_def, supNormOn_def, himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Triangle inequality for `MeasureTheory.supNormOn` of bounded set functions. -/
theorem supNormOn_add_le {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsBoundedOn ℬ φ) (hψ : IsBoundedOn ℬ ψ) :
    supNormOn ℬ (φ + ψ) ≤ supNormOn ℬ φ + supNormOn ℬ ψ := by
  refine supNormOn_le_of_nonneg (add_nonneg (supNormOn_nonneg ℬ φ) (supNormOn_nonneg ℬ ψ)) ?_
  intro X hX
  exact (abs_add_le (φ X) (ψ X)).trans
    (add_le_add (abs_le_supNormOn hφ hX) (abs_le_supNormOn hψ hX))

/-- Triangle inequality for `MeasureTheory.supNormOn` of differences of bounded set functions. -/
theorem supNormOn_sub_le {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsBoundedOn ℬ φ) (hψ : IsBoundedOn ℬ ψ) :
    supNormOn ℬ (φ - ψ) ≤ supNormOn ℬ φ + supNormOn ℬ ψ := by
  simpa only [sub_eq_add_neg, supNormOn_neg] using supNormOn_add_le hφ hψ.neg

/-- `supNormOn` of a constant function on a nonempty family equals `|c|`. -/
theorem supNormOn_const {ℬ : Set (Set α)} (hℬ : ℬ.Nonempty) (c : ℝ) :
    supNormOn ℬ (fun _ ↦ c) = |c| :=
  le_antisymm (supNormOn_le hℬ fun _ _ ↦ le_rfl)
    (let ⟨_, hX⟩ := hℬ; abs_le_supNormOn (isBoundedOn_const ℬ c) hX)

/-- A bounded set function has `supNormOn ℬ φ = 0` iff it vanishes identically on `ℬ`. -/
theorem supNormOn_eq_zero_iff {ℬ : Set (Set α)} {φ : Set α → ℝ} (hbdd : IsBoundedOn ℬ φ) :
    supNormOn ℬ φ = 0 ↔ ∀ X ∈ ℬ, φ X = 0 := by
  constructor
  · intro h0 X hX
    have hle : |φ X| ≤ 0 := h0 ▸ abs_le_supNormOn hbdd hX
    exact abs_nonpos_iff.mp hle
  · intro hz
    exact le_antisymm (supNormOn_le_of_nonneg le_rfl fun X hX ↦ by simp [hz X hX])
      (supNormOn_nonneg ℬ φ)

/-- On a finite type, `supNormOn Set.univ φ` equals the finite maximum `Finset.univ.sup'`. -/
theorem supNormOn_univ_eq_finset_sup' [Fintype α] (φ : Set α → ℝ) :
    supNormOn Set.univ φ =
      (Finset.univ : Finset (Set α)).sup' Finset.univ_nonempty (fun X ↦ |φ X|) := by
  apply le_antisymm
  · exact supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦
      Finset.le_sup' (fun X : Set α ↦ |φ X|) (Finset.mem_univ X)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun X _ ↦ ?_
    exact abs_le_supNormOn (isBoundedOn_univ_of_finite φ) (Set.mem_univ X)

end Bounded

/-! ### 2. Submodularity, Supermodularity, Modularity, and Monotonicity Bridges -/

section Modularity

variable {α : Type*}

/-- A set function `φ : Set α → ℝ` is *submodular on `ℬ`* if
`φ (A ∪ B) + φ (A ∩ B) ≤ φ A + φ B` for all `A, B ∈ ℬ`. -/
def IsSubmodularOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Prop :=
  ∀ ⦃A : Set α⦄, A ∈ ℬ → ∀ ⦃B : Set α⦄, B ∈ ℬ → φ (A ∪ B) + φ (A ∩ B) ≤ φ A + φ B

/-- Definitional unfolding of `MeasureTheory.IsSubmodularOn`. -/
theorem isSubmodularOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsSubmodularOn ℬ φ =
      (∀ ⦃A : Set α⦄, A ∈ ℬ → ∀ ⦃B : Set α⦄, B ∈ ℬ → φ (A ∪ B) + φ (A ∩ B) ≤ φ A + φ B) := rfl

/-- Logical characterization of `MeasureTheory.IsSubmodularOn`. -/
@[simp, grind =]
theorem isSubmodularOn_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsSubmodularOn ℬ φ ↔
      ∀ ⦃A : Set α⦄, A ∈ ℬ → ∀ ⦃B : Set α⦄, B ∈ ℬ → φ (A ∪ B) + φ (A ∩ B) ≤ φ A + φ B := Iff.rfl

/-- A set function `φ : Set α → ℝ` is *supermodular on `ℬ`* if
`φ A + φ B ≤ φ (A ∪ B) + φ (A ∩ B)` for all `A, B ∈ ℬ`. -/
def IsSupermodularOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Prop :=
  ∀ ⦃A : Set α⦄, A ∈ ℬ → ∀ ⦃B : Set α⦄, B ∈ ℬ → φ A + φ B ≤ φ (A ∪ B) + φ (A ∩ B)

/-- Definitional unfolding of `MeasureTheory.IsSupermodularOn`. -/
theorem isSupermodularOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsSupermodularOn ℬ φ =
      (∀ ⦃A : Set α⦄, A ∈ ℬ → ∀ ⦃B : Set α⦄, B ∈ ℬ → φ A + φ B ≤ φ (A ∪ B) + φ (A ∩ B)) := rfl

/-- Logical characterization of `MeasureTheory.IsSupermodularOn`. -/
@[simp, grind =]
theorem isSupermodularOn_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsSupermodularOn ℬ φ ↔
      ∀ ⦃A : Set α⦄, A ∈ ℬ → ∀ ⦃B : Set α⦄, B ∈ ℬ → φ A + φ B ≤ φ (A ∪ B) + φ (A ∩ B) := Iff.rfl

/-- A set function `φ : Set α → ℝ` is *modular on `ℬ`* if
`φ (A ∪ B) + φ (A ∩ B) = φ A + φ B` for all `A, B ∈ ℬ`. -/
def IsModularOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Prop :=
  ∀ ⦃A : Set α⦄, A ∈ ℬ → ∀ ⦃B : Set α⦄, B ∈ ℬ → φ (A ∪ B) + φ (A ∩ B) = φ A + φ B

/-- Definitional unfolding of `MeasureTheory.IsModularOn`. -/
theorem isModularOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsModularOn ℬ φ =
      (∀ ⦃A : Set α⦄, A ∈ ℬ → ∀ ⦃B : Set α⦄, B ∈ ℬ → φ (A ∪ B) + φ (A ∩ B) = φ A + φ B) := rfl

/-- Logical characterization of `MeasureTheory.IsModularOn`. -/
@[simp, grind =]
theorem isModularOn_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsModularOn ℬ φ ↔
      ∀ ⦃A : Set α⦄, A ∈ ℬ → ∀ ⦃B : Set α⦄, B ∈ ℬ → φ (A ∪ B) + φ (A ∩ B) = φ A + φ B := Iff.rfl

/-- A set function `φ : Set α → ℝ` is *modular on a pair `(A, B)`* if
`φ (A ∪ B) + φ (A ∩ B) = φ A + φ B`. -/
def IsModularPair (φ : Set α → ℝ) (A B : Set α) : Prop :=
  φ (A ∪ B) + φ (A ∩ B) = φ A + φ B

/-- Definitional unfolding of `MeasureTheory.IsModularPair`. -/
theorem isModularPair_def (φ : Set α → ℝ) (A B : Set α) :
    IsModularPair φ A B = (φ (A ∪ B) + φ (A ∩ B) = φ A + φ B) := rfl

/-- Logical characterization of `MeasureTheory.IsModularPair`. -/
@[simp, grind =]
theorem isModularPair_iff (φ : Set α → ℝ) (A B : Set α) :
    IsModularPair φ A B ↔ φ (A ∪ B) + φ (A ∩ B) = φ A + φ B := Iff.rfl

/-- Applying `MeasureTheory.IsSubmodularOn` to a pair of sets in `ℬ`. -/
theorem IsSubmodularOn.apply {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsSubmodularOn ℬ φ) {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ) :
    φ (A ∪ B) + φ (A ∩ B) ≤ φ A + φ B := h hA hB

/-- Applying `MeasureTheory.IsSupermodularOn` to a pair of sets in `ℬ`. -/
theorem IsSupermodularOn.apply {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsSupermodularOn ℬ φ) {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ) :
    φ A + φ B ≤ φ (A ∪ B) + φ (A ∩ B) := h hA hB

/-- Applying `MeasureTheory.IsModularOn` to a pair of sets in `ℬ`. -/
theorem IsModularOn.apply {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsModularOn ℬ φ) {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ) :
    φ (A ∪ B) + φ (A ∩ B) = φ A + φ B := h hA hB

/-- Submodularity restricts to subfamilies. -/
theorem IsSubmodularOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ : Set α → ℝ}
    (h : IsSubmodularOn ℬ₂ φ) : IsSubmodularOn ℬ₁ φ :=
  fun _ hA _ hB ↦ h (hsub hA) (hsub hB)

/-- Supermodularity restricts to subfamilies. -/
theorem IsSupermodularOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ : Set α → ℝ}
    (h : IsSupermodularOn ℬ₂ φ) : IsSupermodularOn ℬ₁ φ :=
  fun _ hA _ hB ↦ h (hsub hA) (hsub hB)

/-- Modularity restricts to subfamilies. -/
theorem IsModularOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ : Set α → ℝ}
    (h : IsModularOn ℬ₂ φ) : IsModularOn ℬ₁ φ :=
  fun _ hA _ hB ↦ h (hsub hA) (hsub hB)

/-- Every modular function on `ℬ` is submodular on `ℬ`. -/
theorem IsModularOn.isSubmodularOn {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsModularOn ℬ φ) : IsSubmodularOn ℬ φ :=
  fun _ hA _ hB ↦ (h hA hB).le

/-- Every modular function on `ℬ` is supermodular on `ℬ`. -/
theorem IsModularOn.isSupermodularOn {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsModularOn ℬ φ) : IsSupermodularOn ℬ φ :=
  fun _ hA _ hB ↦ (h hA hB).ge

/-- Extracting `MeasureTheory.IsModularPair` from `MeasureTheory.IsModularOn`. -/
theorem IsModularOn.isModularPair {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsModularOn ℬ φ) {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ) :
    IsModularPair φ A B := h hA hB

/-- A set function is modular on `ℬ` iff it is both submodular and supermodular on `ℬ`. -/
theorem isModularOn_iff_isSubmodularOn_and_isSupermodularOn (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsModularOn ℬ φ ↔ IsSubmodularOn ℬ φ ∧ IsSupermodularOn ℬ φ :=
  ⟨fun h ↦ ⟨h.isSubmodularOn, h.isSupermodularOn⟩,
    fun ⟨h₁, h₂⟩ _ hA _ hB ↦ le_antisymm (h₁ hA hB) (h₂ hA hB)⟩

/-- Symmetry of `MeasureTheory.IsModularPair`. -/
theorem isModularPair_comm {φ : Set α → ℝ} {A B : Set α} :
    IsModularPair φ A B ↔ IsModularPair φ B A := by
  simp only [isModularPair_iff, union_comm, inter_comm, add_comm]

/-- Every nested pair `A ⊆ B` is modular for any set function. -/
theorem isModularPair_of_subset (φ : Set α → ℝ) {A B : Set α} (hAB : A ⊆ B) :
    IsModularPair φ A B := by
  simp [isModularPair_iff, Set.union_eq_right.mpr hAB, Set.inter_eq_left.mpr hAB, add_comm]

/-- Every constant set function is modular on every family. -/
theorem isModularOn_const (ℬ : Set (Set α)) (c : ℝ) : IsModularOn ℬ (fun _ ↦ c) :=
  fun _ _ _ _ ↦ rfl

/-- Every constant set function is submodular on every family. -/
theorem isSubmodularOn_const (ℬ : Set (Set α)) (c : ℝ) : IsSubmodularOn ℬ (fun _ ↦ c) :=
  (isModularOn_const ℬ c).isSubmodularOn

/-- Every constant set function is supermodular on every family. -/
theorem isSupermodularOn_const (ℬ : Set (Set α)) (c : ℝ) : IsSupermodularOn ℬ (fun _ ↦ c) :=
  (isModularOn_const ℬ c).isSupermodularOn

/-- Submodularity on `ℬ` is closed under addition. -/
theorem IsSubmodularOn.add {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsSubmodularOn ℬ φ) (hψ : IsSubmodularOn ℬ ψ) : IsSubmodularOn ℬ (φ + ψ) := by
  intro A hA B hB
  have h1 := hφ hA hB
  have h2 := hψ hA hB
  simp only [Pi.add_apply]
  linarith

/-- Supermodularity on `ℬ` is closed under addition. -/
theorem IsSupermodularOn.add {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsSupermodularOn ℬ φ) (hψ : IsSupermodularOn ℬ ψ) : IsSupermodularOn ℬ (φ + ψ) := by
  intro A hA B hB
  have h1 := hφ hA hB
  have h2 := hψ hA hB
  simp only [Pi.add_apply]
  linarith

/-- Modularity on `ℬ` is closed under addition. -/
theorem IsModularOn.add {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsModularOn ℬ φ) (hψ : IsModularOn ℬ ψ) : IsModularOn ℬ (φ + ψ) := by
  intro A hA B hB
  have h1 := hφ hA hB
  have h2 := hψ hA hB
  simp only [Pi.add_apply]
  linarith

/-- Negation flips submodularity to supermodularity. -/
theorem IsSubmodularOn.neg {ℬ : Set (Set α)} {φ : Set α → ℝ} (h : IsSubmodularOn ℬ φ) :
    IsSupermodularOn ℬ (-φ) := fun _ hA _ hB ↦ by
  have h1 := h hA hB
  simp only [Pi.neg_apply]
  linarith

/-- Negation flips supermodularity to submodularity. -/
theorem IsSupermodularOn.neg {ℬ : Set (Set α)} {φ : Set α → ℝ} (h : IsSupermodularOn ℬ φ) :
    IsSubmodularOn ℬ (-φ) := fun _ hA _ hB ↦ by
  have h1 := h hA hB
  simp only [Pi.neg_apply]
  linarith

/-- Negation preserves modularity. -/
theorem IsModularOn.neg {ℬ : Set (Set α)} {φ : Set α → ℝ} (h : IsModularOn ℬ φ) :
    IsModularOn ℬ (-φ) := fun _ hA _ hB ↦ by
  have h1 := h hA hB
  simp only [Pi.neg_apply]
  linarith

/-- Modularity on `ℬ` is closed under subtraction. -/
theorem IsModularOn.sub {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : IsModularOn ℬ φ) (hψ : IsModularOn ℬ ψ) : IsModularOn ℬ (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- `-φ` is supermodular on `ℬ` iff `φ` is submodular on `ℬ`. -/
theorem isSupermodularOn_neg_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsSupermodularOn ℬ (-φ) ↔ IsSubmodularOn ℬ φ :=
  ⟨fun h ↦ by simpa using h.neg, IsSubmodularOn.neg⟩

/-- `-φ` is submodular on `ℬ` iff `φ` is supermodular on `ℬ`. -/
theorem isSubmodularOn_neg_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsSubmodularOn ℬ (-φ) ↔ IsSupermodularOn ℬ φ :=
  ⟨fun h ↦ by simpa using h.neg, IsSupermodularOn.neg⟩

/-- `-φ` is modular on `ℬ` iff `φ` is modular on `ℬ`. -/
theorem isModularOn_neg_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsModularOn ℬ (-φ) ↔ IsModularOn ℬ φ :=
  ⟨fun h ↦ by simpa using h.neg, IsModularOn.neg⟩

/-- Submodularity on `ℬ` is closed under nonnegative scalar multiplication. -/
theorem IsSubmodularOn.smul {ℬ : Set (Set α)} {c : ℝ} (hc : 0 ≤ c) {φ : Set α → ℝ}
    (h : IsSubmodularOn ℬ φ) : IsSubmodularOn ℬ (c • φ) := fun _ hA _ hB ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h hA hB) hc

/-- Supermodularity on `ℬ` is closed under nonnegative scalar multiplication. -/
theorem IsSupermodularOn.smul {ℬ : Set (Set α)} {c : ℝ} (hc : 0 ≤ c) {φ : Set α → ℝ}
    (h : IsSupermodularOn ℬ φ) : IsSupermodularOn ℬ (c • φ) := fun _ hA _ hB ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h hA hB) hc

/-- Modularity on `ℬ` is closed under arbitrary scalar multiplication. -/
theorem IsModularOn.smul {ℬ : Set (Set α)} (c : ℝ) {φ : Set α → ℝ}
    (h : IsModularOn ℬ φ) : IsModularOn ℬ (c • φ) := fun _ hA _ hB ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, h hA hB]

/-- Shifting a set function by a constant preserves submodularity on `ℬ`. -/
theorem IsSubmodularOn.add_const {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsSubmodularOn ℬ φ) (c : ℝ) : IsSubmodularOn ℬ (fun X ↦ φ X + c) := by
  intro A hA B hB
  have h1 := h hA hB
  dsimp only
  linarith

/-- Shifting a set function by a constant preserves supermodularity on `ℬ`. -/
theorem IsSupermodularOn.add_const {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsSupermodularOn ℬ φ) (c : ℝ) : IsSupermodularOn ℬ (fun X ↦ φ X + c) := by
  intro A hA B hB
  have h1 := h hA hB
  dsimp only
  linarith

/-- Shifting a set function by a constant preserves modularity on `ℬ`. -/
theorem IsModularOn.add_const {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsModularOn ℬ φ) (c : ℝ) : IsModularOn ℬ (fun X ↦ φ X + c) := by
  intro A hA B hB
  have h1 := h hA hB
  dsimp only
  linarith

/-- Additivity of a modular function with `φ ∅ = 0` on disjoint sets in `ℬ`. -/
theorem IsModularOn.disjoint_union_eq {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (h : IsModularOn ℬ φ) (h0 : φ ∅ = 0) {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ)
    (hdj : Disjoint A B) : φ (A ∪ B) = φ A + φ B := by
  have hm := h hA hB
  rw [hdj.inter_eq, h0, add_zero] at hm
  exact hm

/-- If a sum `φ₁ + φ₂` of two submodular functions on `ℬ` is modular on a pair `(A, B)` whose
union and intersection lie in `ℬ`, then both `φ₁` and `φ₂` are modular on `(A, B)`. -/
theorem IsModularPair.of_add_of_isSubmodularOn {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h₁ : IsSubmodularOn ℬ φ₁) (h₂ : IsSubmodularOn ℬ φ₂)
    (heq : ∀ X ∈ ℬ, φ X = φ₁ X + φ₂ X) {A B : Set α}
    (hA : A ∈ ℬ) (hB : B ∈ ℬ) (hABu : A ∪ B ∈ ℬ) (hABi : A ∩ B ∈ ℬ)
    (hm : IsModularPair φ A B) :
    IsModularPair φ₁ A B ∧ IsModularPair φ₂ A B := by
  have s1 := h₁ hA hB
  have s2 := h₂ hA hB
  have hm' : φ (A ∪ B) + φ (A ∩ B) = φ A + φ B := hm
  rw [heq (A ∪ B) hABu, heq (A ∩ B) hABi, heq A hA, heq B hB] at hm'
  simp only [isModularPair_iff]
  exact ⟨by linarith, by linarith⟩

/-- Global submodularity on `Set.univ` coincides with `TauCeti.IsSubmodular`. -/
theorem isSubmodularOn_univ_iff_tauCeti (φ : Set α → ℝ) :
    IsSubmodularOn Set.univ φ ↔ TauCeti.IsSubmodular φ := by
  rw [isSubmodularOn_iff, TauCeti.isSubmodular_def]
  constructor
  · intro h A B
    exact h (Set.mem_univ A) (Set.mem_univ B)
  · intro h A _ B _
    exact h A B

private lemma finset_diminishing_of_singleton_insert {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ}
    (hf : ∀ X : Finset α, ∀ u ∉ X, ∀ v ∉ X, u ≠ v →
      f (insert u (insert v X)) + f X ≤ f (insert u X) + f (insert v X)) :
    ∀ ⦃X Y : Finset α⦄ {u : α}, X ⊆ Y → u ∉ Y →
      f (insert u Y) + f X ≤ f Y + f (insert u X) := by
  intro X Y u hXY huY
  have main : ∀ n : ℕ, ∀ Y : Finset α, #(Y \ X) = n → X ⊆ Y → u ∉ Y →
      f (insert u Y) + f X ≤ f Y + f (insert u X) := by
    intro n
    induction n with
    | zero =>
      intro Y hn hXY _
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
      obtain rfl := Finset.Subset.antisymm hXY hn
      rw [add_comm]
    | succ k ih =>
      intro Y hn hXY huY
      have hne : (Y \ X).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      rw [Finset.mem_sdiff] at hv
      let Y' := Y.erase v
      have hXY' : X ⊆ Y' := Finset.subset_erase.mpr ⟨hXY, hv.2⟩
      have huY' : u ∉ Y' := fun h ↦ huY (Finset.erase_subset v Y h)
      have hvY' : v ∉ Y' := Finset.notMem_erase v Y
      have huv : u ≠ v := fun h ↦ huY (h ▸ hv.1)
      have hcard : #(Y' \ X) = k := by
        have hsd : Y' \ X = (Y \ X).erase v := by
          ext w
          simp [Y', Finset.mem_sdiff, Finset.mem_erase, and_assoc]
        rw [hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hv), hn]
        omega
      have hih := ih Y' hcard hXY' huY'
      have hstep := hf Y' u huY' v hvY' huv
      have hins : insert v Y' = Y := Finset.insert_erase hv.1
      rw [hins] at hstep
      linarith
  exact main #(Y \ X) Y rfl hXY huY

private lemma finset_submodular_of_singleton_insert {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ}
    (hf : ∀ X : Finset α, ∀ u ∉ X, ∀ v ∉ X, u ≠ v →
      f (insert u (insert v X)) + f X ≤ f (insert u X) + f (insert v X)) :
    ∀ A B : Finset α, f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
  have hdim := finset_diminishing_of_singleton_insert hf
  have main : ∀ n : ℕ, ∀ A B : Finset α, #(B \ A) = n →
      f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
    intro n
    induction n with
    | zero =>
      intro A B hn
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
      rw [Finset.union_eq_left.mpr hn, Finset.inter_eq_right.mpr hn]
    | succ k ih =>
      intro A B hn
      have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne
      rw [Finset.mem_sdiff] at hu
      let B' := B.erase u
      have hcard : #(B' \ A) = k := by
        have hsd : B' \ A = (B \ A).erase u := by
          ext w
          simp [B', Finset.mem_sdiff, Finset.mem_erase, and_assoc]
        rw [hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hu), hn]
        omega
      have hih := ih A B' hcard
      have hB' : B' ⊆ A ∪ B' := Finset.subset_union_right
      have huAB' : u ∉ A ∪ B' := by
        simp [B', hu.2]
      have hstep := hdim hB' huAB'
      have h1 : insert u B' = B := Finset.insert_erase hu.1
      have h2 : insert u (A ∪ B') = A ∪ B := by
        rw [← Finset.union_insert, h1]
      have h3 : A ∩ B' = A ∩ B := by
        ext x
        simp only [Finset.mem_inter, B', Finset.mem_erase, ne_eq]
        constructor
        · rintro ⟨hxA, _, hxB⟩; exact ⟨hxA, hxB⟩
        · rintro ⟨hxA, hxB⟩; exact ⟨hxA, fun hxu ↦ hu.2 (hxu ▸ hxA), hxB⟩
      rw [h1, h2] at hstep
      rw [h3] at hih
      linarith
  intro A B
  exact main #(B \ A) A B rfl

/-- On a finite ground type, global submodularity on `Set.univ` is equivalent to the singleton
diminishing-returns condition. -/
theorem isSubmodularOn_univ_iff_singleton_insert [Finite α] (φ : Set α → ℝ) :
    IsSubmodularOn Set.univ φ ↔
      ∀ X : Set α, ∀ u ∉ X, ∀ v ∉ X, u ≠ v →
        φ (insert u (insert v X)) + φ X ≤ φ (insert u X) + φ (insert v X) := by
  constructor
  · intro h X u _ v _ huv_ne
    have hs := h (Set.mem_univ (insert u X)) (Set.mem_univ (insert v X))
    have hu : (insert u X) ∪ (insert v X) = insert u (insert v X) := by
      ext x; simp [or_left_comm]
    have hi : X ⊆ (insert u X) ∩ (insert v X) :=
      Set.subset_inter (Set.subset_insert u X) (Set.subset_insert v X)
    have hieq : (insert u X) ∩ (insert v X) = X := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) hi
      rcases hx with ⟨rfl | hx1, h2⟩
      · rcases h2 with huv | hx2
        · exfalso; exact huv_ne huv
        · exact hx2
      · exact hx1
    rwa [hu, hieq] at hs
  · intro h A _ B _
    classical
    have : Fintype α := Fintype.ofFinite α
    let f : Finset α → ℝ := fun S ↦ φ (S : Set α)
    have hf : ∀ X : Finset α, ∀ u ∉ X, ∀ v ∉ X, u ≠ v →
        f (insert u (insert v X)) + f X ≤ f (insert u X) + f (insert v X) := by
      intro X u hu v hv huv
      simpa only [f, Finset.coe_insert] using h (X : Set α) u hu v hv huv
    have hfin := finset_submodular_of_singleton_insert hf A.toFinset B.toFinset
    simpa only [f, Finset.coe_union, Finset.coe_inter, Set.coe_toFinset] using hfin

/-- Negating a function exchanges `MonotoneOn` and `AntitoneOn`. -/
theorem monotoneOn_neg_iff (φ : Set α → ℝ) (ℬ : Set (Set α)) :
    MonotoneOn (-φ) ℬ ↔ AntitoneOn φ ℬ :=
  ⟨fun h _ hA _ hB hAB ↦ neg_le_neg_iff.mp (h hA hB hAB),
   fun h _ hA _ hB hAB ↦ neg_le_neg_iff.mpr (h hA hB hAB)⟩

/-- Negating a function exchanges `AntitoneOn` and `MonotoneOn`. -/
theorem antitoneOn_neg_iff (φ : Set α → ℝ) (ℬ : Set (Set α)) :
    AntitoneOn (-φ) ℬ ↔ MonotoneOn φ ℬ :=
  ⟨fun h _ hA _ hB hAB ↦ neg_le_neg_iff.mp (h hA hB hAB),
   fun h _ hA _ hB hAB ↦ neg_le_neg_iff.mpr (h hA hB hAB)⟩

/-- Shifting by a constant preserves and reflects `MonotoneOn`. -/
theorem monotoneOn_add_const_iff (φ : Set α → ℝ) (ℬ : Set (Set α)) (c : ℝ) :
    MonotoneOn (fun X ↦ φ X + c) ℬ ↔ MonotoneOn φ ℬ :=
  ⟨fun h _ hA _ hB hAB ↦ (add_le_add_iff_right c).mp (h hA hB hAB),
   fun h _ hA _ hB hAB ↦ (add_le_add_iff_right c).mpr (h hA hB hAB)⟩

/-- Shifting by a constant preserves and reflects `AntitoneOn`. -/
theorem antitoneOn_add_const_iff (φ : Set α → ℝ) (ℬ : Set (Set α)) (c : ℝ) :
    AntitoneOn (fun X ↦ φ X + c) ℬ ↔ AntitoneOn φ ℬ :=
  ⟨fun h _ hA _ hB hAB ↦ (add_le_add_iff_right c).mp (h hA hB hAB),
   fun h _ hA _ hB hAB ↦ (add_le_add_iff_right c).mpr (h hA hB hAB)⟩

/-- Nonnegative scalar multiplication preserves `MonotoneOn`. -/
theorem monotoneOn_smul_of_nonneg {ℬ : Set (Set α)} {c : ℝ} (hc : 0 ≤ c) {φ : Set α → ℝ}
    (h : MonotoneOn φ ℬ) : MonotoneOn (c • φ) ℬ := fun _ hA _ hB hAB ↦
  mul_le_mul_of_nonneg_left (h hA hB hAB) hc

/-- Nonnegative scalar multiplication preserves `AntitoneOn`. -/
theorem antitoneOn_smul_of_nonneg {ℬ : Set (Set α)} {c : ℝ} (hc : 0 ≤ c) {φ : Set α → ℝ}
    (h : AntitoneOn φ ℬ) : AntitoneOn (c • φ) ℬ := fun _ hA _ hB hAB ↦
  mul_le_mul_of_nonneg_left (h hA hB hAB) hc

/-- Pointwise sum preserves `MonotoneOn`. -/
theorem monotoneOn_add {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : MonotoneOn φ ℬ) (hψ : MonotoneOn ψ ℬ) : MonotoneOn (φ + ψ) ℬ :=
  fun _ hA _ hB hAB ↦ add_le_add (hφ hA hB hAB) (hψ hA hB hAB)

/-- Pointwise sum preserves `AntitoneOn`. -/
theorem antitoneOn_add {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (hφ : AntitoneOn φ ℬ) (hψ : AntitoneOn ψ ℬ) : AntitoneOn (φ + ψ) ℬ :=
  fun _ hA _ hB hAB ↦ add_le_add (hφ hA hB hAB) (hψ hA hB hAB)

/-- An increasing set function vanishing at `∅` is nonnegative on `ℬ` when `∅ ∈ ℬ`. -/
theorem MonotoneOn.nonneg_of_empty_eq_zero {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (hmono : MonotoneOn φ ℬ) (hmem : ∅ ∈ ℬ) (h0 : φ ∅ = 0) {X : Set α} (hX : X ∈ ℬ) :
    0 ≤ φ X :=
  h0 ▸ hmono hmem hX (Set.empty_subset X)

/-- A decreasing set function vanishing at `∅` is nonpositive on `ℬ` when `∅ ∈ ℬ`. -/
theorem AntitoneOn.nonpos_of_empty_eq_zero {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (hanti : AntitoneOn φ ℬ) (hmem : ∅ ∈ ℬ) (h0 : φ ∅ = 0) {X : Set α} (hX : X ∈ ℬ) :
    φ X ≤ 0 :=
  h0 ▸ hanti hmem hX (Set.empty_subset X)

end Modularity

/-! ### 3. Finite Measurable Partitions -/

section MeasurablePartition

variable {α : Type*}

/-- A finite partition `P : Finpartition S` is *measurable* with respect to `ℬ` if all of its
parts belong to `ℬ`. -/
def IsAlgebraPartition (ℬ : Set (Set α)) {S : Set α} (P : Finpartition S) : Prop :=
  ∀ A ∈ P.parts, A ∈ ℬ

/-- Definitional unfolding of `MeasureTheory.IsAlgebraPartition`. -/
theorem isAlgebraPartition_def (ℬ : Set (Set α)) {S : Set α} (P : Finpartition S) :
    IsAlgebraPartition ℬ P = (∀ A ∈ P.parts, A ∈ ℬ) := rfl

/-- Logical characterization of `MeasureTheory.IsAlgebraPartition`. -/
@[simp, grind =]
theorem isAlgebraPartition_iff (ℬ : Set (Set α)) {S : Set α} (P : Finpartition S) :
    IsAlgebraPartition ℬ P ↔ ∀ A ∈ P.parts, A ∈ ℬ := Iff.rfl

/-- Every part of a measurable partition belongs to `ℬ`. -/
theorem IsAlgebraPartition.mem {ℬ : Set (Set α)} {S : Set α} {P : Finpartition S}
    (hP : IsAlgebraPartition ℬ P) {A : Set α} (hA : A ∈ P.parts) : A ∈ ℬ := hP A hA

/-- Measurability of a finite partition passes to larger set families. -/
theorem IsAlgebraPartition.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ₁ P) : IsAlgebraPartition ℬ₂ P :=
  fun _ hA ↦ hsub (hP _ hA)

/-- The empty partition of `∅` is measurable for every family `ℬ`. -/
theorem isAlgebraPartition_empty (ℬ : Set (Set α)) :
    IsAlgebraPartition ℬ (Finpartition.empty (Set α)) := by
  intro A hA
  simp at hA

/-- The indiscrete partition of a nonempty set `S ∈ ℬ` is measurable. -/
theorem isAlgebraPartition_indiscrete {ℬ : Set (Set α)} {S : Set α}
    (hS : S ≠ ∅) (hSℬ : S ∈ ℬ) :
    IsAlgebraPartition ℬ (Finpartition.indiscrete hS) := by
  intro A hA
  rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hA
  exact hA ▸ hSℬ

/-- The coarsest partition `⊤ : Finpartition S` is measurable whenever `S ∈ ℬ`. -/
theorem isAlgebraPartition_top {ℬ : Set (Set α)} {S : Set α} (hSℬ : S ∈ ℬ) :
    IsAlgebraPartition ℬ (⊤ : Finpartition S) := by
  intro A hA
  rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset S hA)]
  exact hSℬ

/-- The coarsest partition `⊤ : Finpartition Set.univ` is measurable for every set algebra `ℬ`. -/
theorem isAlgebraPartition_top_univ {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) :
    IsAlgebraPartition ℬ (⊤ : Finpartition (Set.univ : Set α)) :=
  isAlgebraPartition_top hℬ.univ_mem

/-- The common refinement `P ⊓ Q` of two measurable partitions is measurable. -/
theorem IsAlgebraPartition.inf {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P Q : Finpartition S} (hP : IsAlgebraPartition ℬ P) (hQ : IsAlgebraPartition ℬ Q) :
    IsAlgebraPartition ℬ (P ⊓ Q) := by
  intro R hR
  rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hR
  obtain ⟨_, ⟨A, B⟩, hAB, rfl⟩ := hR
  rw [Finset.mem_product] at hAB
  exact hℬ.inter_mem (hP _ hAB.1) (hQ _ hAB.2)

/-- Juxtaposing measurable subpartitions `Q A` of each part `A ∈ P.parts` produces a measurable
partition `P.bind Q`. -/
theorem IsAlgebraPartition.bind {ℬ : Set (Set α)} {S : Set α} {P : Finpartition S}
    {Q : ∀ A ∈ P.parts, Finpartition A} (hQ : ∀ A hA, IsAlgebraPartition ℬ (Q A hA)) :
    IsAlgebraPartition ℬ (P.bind Q) := by
  intro B hB
  obtain ⟨A, hA, hBA⟩ := Finpartition.mem_bind.mp hB
  exact hQ A hA B hBA

/-- Restricting a measurable partition `P : Finpartition S` to a measurable subset `T ⊆ S` yields
a measurable partition. -/
theorem IsAlgebraPartition.restrict {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S T : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) (hT : T ∈ ℬ) (hTS : T ⊆ S) :
    IsAlgebraPartition ℬ (P.restrict hTS) := by
  intro R hR
  rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hR
  obtain ⟨_, A, hA, rfl⟩ := hR
  exact hℬ.inter_mem (hP _ hA) hT

/-- Cutting out a measurable set `T` from a measurable partition via `P.avoid T` yields a
measurable partition. -/
theorem IsAlgebraPartition.avoid {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {T : Set α} (hT : T ∈ ℬ) :
    IsAlgebraPartition ℬ (P.avoid T) := by
  intro R hR
  rw [Finpartition.mem_avoid] at hR
  obtain ⟨A, hA, _, rfl⟩ := hR
  exact hℬ.sdiff_mem (hP _ hA) hT

/-- Any coarsening `P` of a measurable partition `Q ≤ P` is measurable when `ℬ` is a set
algebra. -/
theorem IsAlgebraPartition.of_le {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {Q P : Finpartition S} (hQP : Q ≤ P) (hQ : IsAlgebraPartition ℬ Q) :
    IsAlgebraPartition ℬ P := by
  classical
  intro A hA
  have hAeq : A = ⋃ B ∈ Q.parts.filter (· ⊆ A), B := by
    ext x
    constructor
    · intro hx
      have hxS : x ∈ S := P.le hA hx
      rw [← Q.sup_parts, Finset.sup_set_eq_biUnion] at hxS
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hxS
      obtain ⟨A', hA', hBA'⟩ := hQP hB
      have hAA' : A = A' := P.disjoint.elim hA hA' (Set.not_disjoint_iff.mpr ⟨x, hx, hBA' hxB⟩)
      exact Set.mem_iUnion₂.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hAA' ▸ hBA'⟩, hxB⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hB).2 hxB
  rw [hAeq]
  exact hℬ.biUnion_mem _ fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1

/-- An indexed partition `Finpartition.ofIndexed I Q hdisj hcov` is measurable when every `Q i` is
in `ℬ`. -/
theorem isAlgebraPartition_ofIndexed {ℬ : Set (Set α)} {ι : Type*} (I : Finset ι)
    (Q : ι → Set α) (hdisj : (I : Set ι).PairwiseDisjoint Q) {S : Set α}
    (hcov : (⋃ i ∈ I, Q i) = S) (hQ : ∀ i ∈ I, Q i ∈ ℬ) :
    IsAlgebraPartition ℬ (Finpartition.ofIndexed I Q hdisj hcov) := by
  intro A hA
  obtain ⟨_, i, hi, rfl⟩ := (Finpartition.mem_ofIndexed_parts I Q hdisj hcov).mp hA
  exact hQ i hi

end MeasurablePartition

end MeasureTheory
