module

public import PaperLib.MeasureTheory.SetAlgebra.PartitionQuotient

/-!
# Monotonic Decompositions and Extremal Decomposition Norms

This module formalizes monotonic sum- and difference-decompositions of real-valued set functions
on a set algebra `(α, ℬ)`, bounded decomposition predicates, finite-domain existence theorems, and
the extremal decomposition quantities `‖φ‖_+` and `‖φ‖_-`:

- **Monotonic sum-decompositions**: `MeasureTheory.IsSumDecompOn` (`φ = φ₁ + φ₂` on `ℬ` with `φ₁`
  increasing submodular, `φ₂` decreasing submodular, and `φ₁ ∅ = φ₂ ∅ = 0`), implying `φ ∅ = 0`,
  `IsSubmodularOn ℬ φ`, and `φ ≤ φ₁` on `ℬ`, with closure under addition, nonnegative scaling,
  restriction, and partition quotients.
- **Monotonic diff-decompositions**: `MeasureTheory.IsDiffDecompOn` (`φ = φ₁ - φ₂` on `ℬ` with
  both `φ₁, φ₂` increasing submodular and vanishing at `∅`, without requiring `φ` to be
  submodular), with closure under addition, negation, subtraction, nonnegative scaling,
  restriction, and partition quotients.
- **`c`-bounded decompositions**: `MeasureTheory.IsCBoundedSumDecompOn` and
  `MeasureTheory.IsCBoundedDiffDecompOn`, linking `supNormOn ℬ φᵢ ≤ c * supNormOn ℬ φ` to
  boundedness of `φ` and partition-quotient bounds.
- **Finite-domain existence**: `MeasureTheory.exists_isSumDecompOn_of_finite` (for submodular `φ`
  with `φ ∅ = 0`) and `MeasureTheory.exists_isDiffDecompOn_of_finite` (for arbitrary `φ` with
  `φ ∅ = 0` via the strictly submodular quadratic cardinality compensator).
- **Extremal decomposition norms**: `MeasureTheory.sumDecompMin` (`‖φ‖_+`) and
  `MeasureTheory.diffDecompMin` (`‖φ‖_-`) with `BddBelow`, nonnegativity, guarded `sInf` bounds,
  and positive homogeneity.

## Main declarations

- `MeasureTheory.IsSumDecompOn`, `MeasureTheory.isSumDecompOn_def`,
  `MeasureTheory.isSumDecompOn_iff`, `MeasureTheory.IsSumDecompOn.isSubmodularOn`,
  `MeasureTheory.IsSumDecompOn.partitionQuotient`.
- `MeasureTheory.IsDiffDecompOn`, `MeasureTheory.isDiffDecompOn_def`,
  `MeasureTheory.isDiffDecompOn_iff`, `MeasureTheory.IsDiffDecompOn.neg`,
  `MeasureTheory.IsDiffDecompOn.sub`, `MeasureTheory.IsDiffDecompOn.partitionQuotient`.
- `MeasureTheory.IsCBoundedSumDecompOn`, `MeasureTheory.isCBoundedSumDecompOn_def`,
  `MeasureTheory.isCBoundedSumDecompOn_iff`, `MeasureTheory.IsCBoundedDiffDecompOn`,
  `MeasureTheory.isCBoundedDiffDecompOn_def`, `MeasureTheory.isCBoundedDiffDecompOn_iff`.
- `MeasureTheory.exists_isSumDecompOn_of_finite`,
  `MeasureTheory.exists_isDiffDecompOn_of_finite`.
- `MeasureTheory.sumDecompMin`, `MeasureTheory.sumDecompMin_def`,
  `MeasureTheory.sumDecompMin_le_of_isSumDecompOn`, `MeasureTheory.le_sumDecompMin_of_forall`,
  `MeasureTheory.sumDecompMin_smul_of_nonneg`.
- `MeasureTheory.diffDecompMin`, `MeasureTheory.diffDecompMin_def`,
  `MeasureTheory.diffDecompMin_le_of_isDiffDecompOn`, `MeasureTheory.le_diffDecompMin_of_forall`,
  `MeasureTheory.diffDecompMin_smul_of_nonneg`.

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

namespace MeasureTheory

variable {α : Type*}

/-! ### Monotonic Sum-Decompositions -/

/-- A *monotonic sum-decomposition* `φ = φ₁ + φ₂` on `ℬ`: `φ₁` is increasing submodular, `φ₂` is
decreasing submodular, and `φ₁ ∅ = φ₂ ∅ = 0`. -/
def IsSumDecompOn (ℬ : Set (Set α)) (φ φ₁ φ₂ : Set α → ℝ) : Prop :=
  IsSubmodularOn ℬ φ₁ ∧ IsSubmodularOn ℬ φ₂ ∧ MonotoneOn φ₁ ℬ ∧ AntitoneOn φ₂ ℬ ∧
    φ₁ ∅ = 0 ∧ φ₂ ∅ = 0 ∧ ∀ X ∈ ℬ, φ X = φ₁ X + φ₂ X

/-- Definitional unfolding of `MeasureTheory.IsSumDecompOn`. -/
theorem isSumDecompOn_def (ℬ : Set (Set α)) (φ φ₁ φ₂ : Set α → ℝ) :
    IsSumDecompOn ℬ φ φ₁ φ₂ =
      (IsSubmodularOn ℬ φ₁ ∧ IsSubmodularOn ℬ φ₂ ∧ MonotoneOn φ₁ ℬ ∧ AntitoneOn φ₂ ℬ ∧
        φ₁ ∅ = 0 ∧ φ₂ ∅ = 0 ∧ ∀ X ∈ ℬ, φ X = φ₁ X + φ₂ X) := rfl

/-- Logical characterization of `MeasureTheory.IsSumDecompOn`. -/
@[simp, grind =]
theorem isSumDecompOn_iff (ℬ : Set (Set α)) (φ φ₁ φ₂ : Set α → ℝ) :
    IsSumDecompOn ℬ φ φ₁ φ₂ ↔
      IsSubmodularOn ℬ φ₁ ∧ IsSubmodularOn ℬ φ₂ ∧ MonotoneOn φ₁ ℬ ∧ AntitoneOn φ₂ ℬ ∧
        φ₁ ∅ = 0 ∧ φ₂ ∅ = 0 ∧ ∀ X ∈ ℬ, φ X = φ₁ X + φ₂ X := Iff.rfl

theorem IsSumDecompOn.isSubmodularOn_fst {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) : IsSubmodularOn ℬ φ₁ := h.1

theorem IsSumDecompOn.isSubmodularOn_snd {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) : IsSubmodularOn ℬ φ₂ := h.2.1

theorem IsSumDecompOn.monotoneOn_fst {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) : MonotoneOn φ₁ ℬ := h.2.2.1

theorem IsSumDecompOn.antitoneOn_snd {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) : AntitoneOn φ₂ ℬ := h.2.2.2.1

theorem IsSumDecompOn.fst_empty {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) : φ₁ ∅ = 0 := h.2.2.2.2.1

theorem IsSumDecompOn.snd_empty {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) : φ₂ ∅ = 0 := h.2.2.2.2.2.1

theorem IsSumDecompOn.apply {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) {X : Set α} (hX : X ∈ ℬ) : φ X = φ₁ X + φ₂ X :=
  h.2.2.2.2.2.2 X hX

/-- A function admitting a monotonic sum-decomposition on `ℬ` with `∅ ∈ ℬ` satisfies `φ ∅ = 0`. -/
theorem IsSumDecompOn.empty_eq_zero {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) (h0 : ∅ ∈ ℬ) : φ ∅ = 0 := by
  rw [h.apply h0, h.fst_empty, h.snd_empty, add_zero]

/-- Any function admitting a monotonic sum-decomposition on a set algebra `ℬ` is submodular on
`ℬ`. -/
theorem IsSumDecompOn.isSubmodularOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ φ₁ φ₂ : Set α → ℝ} (h : IsSumDecompOn ℬ φ φ₁ φ₂) : IsSubmodularOn ℬ φ := by
  intro A hA B hB
  rw [h.apply (hℬ.union_mem hA hB), h.apply (hℬ.inter_mem hA hB), h.apply hA, h.apply hB]
  exact h.isSubmodularOn_fst.add h.isSubmodularOn_snd hA hB

/-- In a monotonic sum-decomposition, the increasing component majorizes `φ` on `ℬ`. -/
theorem IsSumDecompOn.le_fst {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) (h0 : ∅ ∈ ℬ) {X : Set α} (hX : X ∈ ℬ) : φ X ≤ φ₁ X := by
  have h2 : φ₂ X ≤ 0 := AntitoneOn.nonpos_of_empty_eq_zero h.antitoneOn_snd h0 h.snd_empty hX
  rw [h.apply hX]
  linarith

/-- Monotonic sum-decompositions restrict to subfamilies. -/
theorem IsSumDecompOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ₂ φ φ₁ φ₂) : IsSumDecompOn ℬ₁ φ φ₁ φ₂ :=
  ⟨h.isSubmodularOn_fst.mono hsub, h.isSubmodularOn_snd.mono hsub, h.monotoneOn_fst.mono hsub,
    h.antitoneOn_snd.mono hsub, h.fst_empty, h.snd_empty, fun _ hX ↦ h.apply (hsub hX)⟩

/-- Sums of monotonic sum-decompositions are monotonic sum-decompositions. -/
theorem IsSumDecompOn.add {ℬ : Set (Set α)} {φ φ₁ φ₂ ψ ψ₁ ψ₂ : Set α → ℝ}
    (hφ : IsSumDecompOn ℬ φ φ₁ φ₂) (hψ : IsSumDecompOn ℬ ψ ψ₁ ψ₂) :
    IsSumDecompOn ℬ (φ + ψ) (φ₁ + ψ₁) (φ₂ + ψ₂) :=
  ⟨hφ.isSubmodularOn_fst.add hψ.isSubmodularOn_fst,
    hφ.isSubmodularOn_snd.add hψ.isSubmodularOn_snd,
    monotoneOn_add hφ.monotoneOn_fst hψ.monotoneOn_fst,
    antitoneOn_add hφ.antitoneOn_snd hψ.antitoneOn_snd,
    by simp [hφ.fst_empty, hψ.fst_empty],
    by simp [hφ.snd_empty, hψ.snd_empty],
    fun X hX ↦ by simp only [Pi.add_apply, hφ.apply hX, hψ.apply hX]; ring⟩

/-- Nonnegative scalar multiples preserve monotonic sum-decompositions. -/
theorem IsSumDecompOn.smul {ℬ : Set (Set α)} {c : ℝ} (hc : 0 ≤ c) {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) :
    IsSumDecompOn ℬ (c • φ) (c • φ₁) (c • φ₂) :=
  ⟨h.isSubmodularOn_fst.smul hc, h.isSubmodularOn_snd.smul hc,
    monotoneOn_smul_of_nonneg hc h.monotoneOn_fst,
    antitoneOn_smul_of_nonneg hc h.antitoneOn_snd,
    by simp [h.fst_empty], by simp [h.snd_empty],
    fun X hX ↦ by simp only [Pi.smul_apply, smul_eq_mul, h.apply hX, mul_add]⟩

/-- Pulling back a monotonic sum-decomposition along a measurable partition yields a monotonic
sum-decomposition of the quotient. -/
theorem IsSumDecompOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsSumDecompOn ℬ φ φ₁ φ₂) :
    IsSumDecompOn Set.univ (partitionQuotient P φ) (partitionQuotient P φ₁)
      (partitionQuotient P φ₂) :=
  ⟨h.isSubmodularOn_fst.partitionQuotient hℬ hP,
    h.isSubmodularOn_snd.partitionQuotient hℬ hP,
    MonotoneOn.partitionQuotient hℬ hP h.monotoneOn_fst,
    AntitoneOn.partitionQuotient hℬ hP h.antitoneOn_snd,
    partitionQuotient_empty P h.fst_empty, partitionQuotient_empty P h.snd_empty,
    fun A _ ↦ h.apply (partitionLift_mem hℬ hP A)⟩

/-! ### Monotonic Diff-Decompositions -/

/-- A *monotonic diff-decomposition* `φ = φ₁ - φ₂` on `ℬ`: both `φ₁` and `φ₂` are increasing
submodular and `φ₁ ∅ = φ₂ ∅ = 0`. Note that `φ` need not be submodular. -/
def IsDiffDecompOn (ℬ : Set (Set α)) (φ φ₁ φ₂ : Set α → ℝ) : Prop :=
  IsSubmodularOn ℬ φ₁ ∧ IsSubmodularOn ℬ φ₂ ∧ MonotoneOn φ₁ ℬ ∧ MonotoneOn φ₂ ℬ ∧
    φ₁ ∅ = 0 ∧ φ₂ ∅ = 0 ∧ ∀ X ∈ ℬ, φ X = φ₁ X - φ₂ X

/-- Definitional unfolding of `MeasureTheory.IsDiffDecompOn`. -/
theorem isDiffDecompOn_def (ℬ : Set (Set α)) (φ φ₁ φ₂ : Set α → ℝ) :
    IsDiffDecompOn ℬ φ φ₁ φ₂ =
      (IsSubmodularOn ℬ φ₁ ∧ IsSubmodularOn ℬ φ₂ ∧ MonotoneOn φ₁ ℬ ∧ MonotoneOn φ₂ ℬ ∧
        φ₁ ∅ = 0 ∧ φ₂ ∅ = 0 ∧ ∀ X ∈ ℬ, φ X = φ₁ X - φ₂ X) := rfl

/-- Logical characterization of `MeasureTheory.IsDiffDecompOn`. -/
@[simp, grind =]
theorem isDiffDecompOn_iff (ℬ : Set (Set α)) (φ φ₁ φ₂ : Set α → ℝ) :
    IsDiffDecompOn ℬ φ φ₁ φ₂ ↔
      IsSubmodularOn ℬ φ₁ ∧ IsSubmodularOn ℬ φ₂ ∧ MonotoneOn φ₁ ℬ ∧ MonotoneOn φ₂ ℬ ∧
        φ₁ ∅ = 0 ∧ φ₂ ∅ = 0 ∧ ∀ X ∈ ℬ, φ X = φ₁ X - φ₂ X := Iff.rfl

theorem IsDiffDecompOn.isSubmodularOn_fst {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) : IsSubmodularOn ℬ φ₁ := h.1

theorem IsDiffDecompOn.isSubmodularOn_snd {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) : IsSubmodularOn ℬ φ₂ := h.2.1

theorem IsDiffDecompOn.monotoneOn_fst {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) : MonotoneOn φ₁ ℬ := h.2.2.1

theorem IsDiffDecompOn.monotoneOn_snd {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) : MonotoneOn φ₂ ℬ := h.2.2.2.1

theorem IsDiffDecompOn.fst_empty {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) : φ₁ ∅ = 0 := h.2.2.2.2.1

theorem IsDiffDecompOn.snd_empty {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) : φ₂ ∅ = 0 := h.2.2.2.2.2.1

theorem IsDiffDecompOn.apply {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) {X : Set α} (hX : X ∈ ℬ) : φ X = φ₁ X - φ₂ X :=
  h.2.2.2.2.2.2 X hX

/-- A function admitting a monotonic diff-decomposition on `ℬ` with `∅ ∈ ℬ` satisfies `φ ∅ = 0`. -/
theorem IsDiffDecompOn.empty_eq_zero {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) (h0 : ∅ ∈ ℬ) : φ ∅ = 0 := by
  rw [h.apply h0, h.fst_empty, h.snd_empty, sub_zero]

/-- In a monotonic diff-decomposition, the first component majorizes `φ` on `ℬ`. -/
theorem IsDiffDecompOn.le_fst {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) (h0 : ∅ ∈ ℬ) {X : Set α} (hX : X ∈ ℬ) : φ X ≤ φ₁ X := by
  have h2 : 0 ≤ φ₂ X := MonotoneOn.nonneg_of_empty_eq_zero h.monotoneOn_snd h0 h.snd_empty hX
  rw [h.apply hX]
  linarith

/-- Monotonic diff-decompositions restrict to subfamilies. -/
theorem IsDiffDecompOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ₂ φ φ₁ φ₂) : IsDiffDecompOn ℬ₁ φ φ₁ φ₂ :=
  ⟨h.isSubmodularOn_fst.mono hsub, h.isSubmodularOn_snd.mono hsub, h.monotoneOn_fst.mono hsub,
    h.monotoneOn_snd.mono hsub, h.fst_empty, h.snd_empty, fun _ hX ↦ h.apply (hsub hX)⟩

/-- Sums of monotonic diff-decompositions are monotonic diff-decompositions. -/
theorem IsDiffDecompOn.add {ℬ : Set (Set α)} {φ φ₁ φ₂ ψ ψ₁ ψ₂ : Set α → ℝ}
    (hφ : IsDiffDecompOn ℬ φ φ₁ φ₂) (hψ : IsDiffDecompOn ℬ ψ ψ₁ ψ₂) :
    IsDiffDecompOn ℬ (φ + ψ) (φ₁ + ψ₁) (φ₂ + ψ₂) :=
  ⟨hφ.isSubmodularOn_fst.add hψ.isSubmodularOn_fst,
    hφ.isSubmodularOn_snd.add hψ.isSubmodularOn_snd,
    monotoneOn_add hφ.monotoneOn_fst hψ.monotoneOn_fst,
    monotoneOn_add hφ.monotoneOn_snd hψ.monotoneOn_snd,
    by simp [hφ.fst_empty, hψ.fst_empty],
    by simp [hφ.snd_empty, hψ.snd_empty],
    fun X hX ↦ by simp only [Pi.add_apply, hφ.apply hX, hψ.apply hX]; ring⟩

/-- Negating a monotonic diff-decomposition swaps its two components. -/
theorem IsDiffDecompOn.neg {ℬ : Set (Set α)} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) : IsDiffDecompOn ℬ (-φ) φ₂ φ₁ :=
  ⟨h.isSubmodularOn_snd, h.isSubmodularOn_fst, h.monotoneOn_snd, h.monotoneOn_fst,
    h.snd_empty, h.fst_empty, fun X hX ↦ by simp [h.apply hX]⟩

/-- Differences of monotonic diff-decompositions are monotonic diff-decompositions. -/
theorem IsDiffDecompOn.sub {ℬ : Set (Set α)} {φ φ₁ φ₂ ψ ψ₁ ψ₂ : Set α → ℝ}
    (hφ : IsDiffDecompOn ℬ φ φ₁ φ₂) (hψ : IsDiffDecompOn ℬ ψ ψ₁ ψ₂) :
    IsDiffDecompOn ℬ (φ - ψ) (φ₁ + ψ₂) (φ₂ + ψ₁) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Nonnegative scalar multiples preserve monotonic diff-decompositions. -/
theorem IsDiffDecompOn.smul {ℬ : Set (Set α)} {c : ℝ} (hc : 0 ≤ c) {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) :
    IsDiffDecompOn ℬ (c • φ) (c • φ₁) (c • φ₂) :=
  ⟨h.isSubmodularOn_fst.smul hc, h.isSubmodularOn_snd.smul hc,
    monotoneOn_smul_of_nonneg hc h.monotoneOn_fst,
    monotoneOn_smul_of_nonneg hc h.monotoneOn_snd,
    by simp [h.fst_empty], by simp [h.snd_empty],
    fun X hX ↦ by simp only [Pi.smul_apply, smul_eq_mul, h.apply hX, mul_sub]⟩

/-- Pulling back a monotonic diff-decomposition along a measurable partition yields a monotonic
diff-decomposition of the quotient. -/
theorem IsDiffDecompOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsDiffDecompOn ℬ φ φ₁ φ₂) :
    IsDiffDecompOn Set.univ (partitionQuotient P φ) (partitionQuotient P φ₁)
      (partitionQuotient P φ₂) :=
  ⟨h.isSubmodularOn_fst.partitionQuotient hℬ hP,
    h.isSubmodularOn_snd.partitionQuotient hℬ hP,
    MonotoneOn.partitionQuotient hℬ hP h.monotoneOn_fst,
    MonotoneOn.partitionQuotient hℬ hP h.monotoneOn_snd,
    partitionQuotient_empty P h.fst_empty, partitionQuotient_empty P h.snd_empty,
    fun A _ ↦ h.apply (partitionLift_mem hℬ hP A)⟩

/-! ### `c`-Bounded Decompositions -/

/-- A `c`-bounded monotonic sum-decomposition on `ℬ`. -/
def IsCBoundedSumDecompOn (ℬ : Set (Set α)) (c : ℝ) (φ φ₁ φ₂ : Set α → ℝ) : Prop :=
  IsSumDecompOn ℬ φ φ₁ φ₂ ∧ IsBoundedOn ℬ φ₁ ∧ IsBoundedOn ℬ φ₂ ∧
    supNormOn ℬ φ₁ ≤ c * supNormOn ℬ φ ∧ supNormOn ℬ φ₂ ≤ c * supNormOn ℬ φ

/-- Definitional unfolding of `MeasureTheory.IsCBoundedSumDecompOn`. -/
theorem isCBoundedSumDecompOn_def (ℬ : Set (Set α)) (c : ℝ) (φ φ₁ φ₂ : Set α → ℝ) :
    IsCBoundedSumDecompOn ℬ c φ φ₁ φ₂ =
      (IsSumDecompOn ℬ φ φ₁ φ₂ ∧ IsBoundedOn ℬ φ₁ ∧ IsBoundedOn ℬ φ₂ ∧
        supNormOn ℬ φ₁ ≤ c * supNormOn ℬ φ ∧ supNormOn ℬ φ₂ ≤ c * supNormOn ℬ φ) := rfl

/-- Logical characterization of `MeasureTheory.IsCBoundedSumDecompOn`. -/
@[simp, grind =]
theorem isCBoundedSumDecompOn_iff (ℬ : Set (Set α)) (c : ℝ) (φ φ₁ φ₂ : Set α → ℝ) :
    IsCBoundedSumDecompOn ℬ c φ φ₁ φ₂ ↔
      IsSumDecompOn ℬ φ φ₁ φ₂ ∧ IsBoundedOn ℬ φ₁ ∧ IsBoundedOn ℬ φ₂ ∧
        supNormOn ℬ φ₁ ≤ c * supNormOn ℬ φ ∧ supNormOn ℬ φ₂ ≤ c * supNormOn ℬ φ := Iff.rfl

/-- A function with a `c`-bounded sum-decomposition on `ℬ` is bounded on `ℬ`. -/
theorem IsCBoundedSumDecompOn.isBoundedOn {ℬ : Set (Set α)} {c : ℝ} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsCBoundedSumDecompOn ℬ c φ φ₁ φ₂) : IsBoundedOn ℬ φ := by
  rw [isBoundedOn_iff]
  obtain ⟨b₁, hb₁⟩ := h.2.1
  obtain ⟨b₂, hb₂⟩ := h.2.2.1
  refine ⟨b₁ + b₂, fun X hX ↦ ?_⟩
  rw [h.1.apply hX]
  exact (abs_add_le (φ₁ X) (φ₂ X)).trans (add_le_add (hb₁ X hX) (hb₂ X hX))

/-- Monotonicity of `MeasureTheory.IsCBoundedSumDecompOn` in the constant `c`. -/
theorem IsCBoundedSumDecompOn.mono_c {ℬ : Set (Set α)} {c c' : ℝ} (hcc' : c ≤ c')
    {φ φ₁ φ₂ : Set α → ℝ} (h : IsCBoundedSumDecompOn ℬ c φ φ₁ φ₂) :
    IsCBoundedSumDecompOn ℬ c' φ φ₁ φ₂ :=
  ⟨h.1, h.2.1, h.2.2.1,
    h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hcc' (supNormOn_nonneg ℬ φ)),
    h.2.2.2.2.trans (mul_le_mul_of_nonneg_right hcc' (supNormOn_nonneg ℬ φ))⟩

/-- Positive homogeneity of `MeasureTheory.IsCBoundedSumDecompOn`. -/
theorem IsCBoundedSumDecompOn.smul {ℬ : Set (Set α)} {c a : ℝ} (ha : 0 ≤ a)
    {φ φ₁ φ₂ : Set α → ℝ} (h : IsCBoundedSumDecompOn ℬ c φ φ₁ φ₂) :
    IsCBoundedSumDecompOn ℬ c (a • φ) (a • φ₁) (a • φ₂) := by
  refine ⟨h.1.smul ha, h.2.1.smul a, h.2.2.1.smul a, ?_, ?_⟩
  · rw [supNormOn_smul, supNormOn_smul, abs_of_nonneg ha]
    nlinarith [h.2.2.2.1]
  · rw [supNormOn_smul, supNormOn_smul, abs_of_nonneg ha]
    nlinarith [h.2.2.2.2]

/-- Pulling back a `c`-bounded sum-decomposition to a measurable partition preserves the `c`-bound
against `supNormOn ℬ φ`. -/
theorem IsCBoundedSumDecompOn.partitionQuotient_bound {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {S : Set α} {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {c : ℝ}
    {φ φ₁ φ₂ : Set α → ℝ} (h : IsCBoundedSumDecompOn ℬ c φ φ₁ φ₂) :
    supNormOn Set.univ (partitionQuotient P φ₁) ≤ c * supNormOn ℬ φ ∧
      supNormOn Set.univ (partitionQuotient P φ₂) ≤ c * supNormOn ℬ φ :=
  ⟨(supNormOn_partitionQuotient_le hℬ hP h.2.1).trans h.2.2.2.1,
   (supNormOn_partitionQuotient_le hℬ hP h.2.2.1).trans h.2.2.2.2⟩

/-- A `c`-bounded monotonic diff-decomposition on `ℬ`. -/
def IsCBoundedDiffDecompOn (ℬ : Set (Set α)) (c : ℝ) (φ φ₁ φ₂ : Set α → ℝ) : Prop :=
  IsDiffDecompOn ℬ φ φ₁ φ₂ ∧ IsBoundedOn ℬ φ₁ ∧ IsBoundedOn ℬ φ₂ ∧
    supNormOn ℬ φ₁ ≤ c * supNormOn ℬ φ ∧ supNormOn ℬ φ₂ ≤ c * supNormOn ℬ φ

/-- Definitional unfolding of `MeasureTheory.IsCBoundedDiffDecompOn`. -/
theorem isCBoundedDiffDecompOn_def (ℬ : Set (Set α)) (c : ℝ) (φ φ₁ φ₂ : Set α → ℝ) :
    IsCBoundedDiffDecompOn ℬ c φ φ₁ φ₂ =
      (IsDiffDecompOn ℬ φ φ₁ φ₂ ∧ IsBoundedOn ℬ φ₁ ∧ IsBoundedOn ℬ φ₂ ∧
        supNormOn ℬ φ₁ ≤ c * supNormOn ℬ φ ∧ supNormOn ℬ φ₂ ≤ c * supNormOn ℬ φ) := rfl

/-- Logical characterization of `MeasureTheory.IsCBoundedDiffDecompOn`. -/
@[simp, grind =]
theorem isCBoundedDiffDecompOn_iff (ℬ : Set (Set α)) (c : ℝ) (φ φ₁ φ₂ : Set α → ℝ) :
    IsCBoundedDiffDecompOn ℬ c φ φ₁ φ₂ ↔
      IsDiffDecompOn ℬ φ φ₁ φ₂ ∧ IsBoundedOn ℬ φ₁ ∧ IsBoundedOn ℬ φ₂ ∧
        supNormOn ℬ φ₁ ≤ c * supNormOn ℬ φ ∧ supNormOn ℬ φ₂ ≤ c * supNormOn ℬ φ := Iff.rfl

/-- A function with a `c`-bounded diff-decomposition on `ℬ` is bounded on `ℬ`. -/
theorem IsCBoundedDiffDecompOn.isBoundedOn {ℬ : Set (Set α)} {c : ℝ} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsCBoundedDiffDecompOn ℬ c φ φ₁ φ₂) : IsBoundedOn ℬ φ := by
  rw [isBoundedOn_iff]
  obtain ⟨b₁, hb₁⟩ := h.2.1
  obtain ⟨b₂, hb₂⟩ := h.2.2.1
  refine ⟨b₁ + b₂, fun X hX ↦ ?_⟩
  rw [h.1.apply hX]
  exact (abs_sub (φ₁ X) (φ₂ X)).trans (add_le_add (hb₁ X hX) (hb₂ X hX))

/-- Monotonicity of `MeasureTheory.IsCBoundedDiffDecompOn` in the constant `c`. -/
theorem IsCBoundedDiffDecompOn.mono_c {ℬ : Set (Set α)} {c c' : ℝ} (hcc' : c ≤ c')
    {φ φ₁ φ₂ : Set α → ℝ} (h : IsCBoundedDiffDecompOn ℬ c φ φ₁ φ₂) :
    IsCBoundedDiffDecompOn ℬ c' φ φ₁ φ₂ :=
  ⟨h.1, h.2.1, h.2.2.1,
    h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hcc' (supNormOn_nonneg ℬ φ)),
    h.2.2.2.2.trans (mul_le_mul_of_nonneg_right hcc' (supNormOn_nonneg ℬ φ))⟩

/-- Negating a `c`-bounded diff-decomposition preserves `c`-boundedness. -/
theorem IsCBoundedDiffDecompOn.neg {ℬ : Set (Set α)} {c : ℝ} {φ φ₁ φ₂ : Set α → ℝ}
    (h : IsCBoundedDiffDecompOn ℬ c φ φ₁ φ₂) :
    IsCBoundedDiffDecompOn ℬ c (-φ) φ₂ φ₁ :=
  ⟨h.1.neg, h.2.2.1, h.2.1,
    by simpa [supNormOn_neg] using h.2.2.2.2,
    by simpa [supNormOn_neg] using h.2.2.2.1⟩

/-- Positive homogeneity of `MeasureTheory.IsCBoundedDiffDecompOn`. -/
theorem IsCBoundedDiffDecompOn.smul {ℬ : Set (Set α)} {c a : ℝ} (ha : 0 ≤ a)
    {φ φ₁ φ₂ : Set α → ℝ} (h : IsCBoundedDiffDecompOn ℬ c φ φ₁ φ₂) :
    IsCBoundedDiffDecompOn ℬ c (a • φ) (a • φ₁) (a • φ₂) := by
  refine ⟨h.1.smul ha, h.2.1.smul a, h.2.2.1.smul a, ?_, ?_⟩
  · rw [supNormOn_smul, supNormOn_smul, abs_of_nonneg ha]
    nlinarith [h.2.2.2.1]
  · rw [supNormOn_smul, supNormOn_smul, abs_of_nonneg ha]
    nlinarith [h.2.2.2.2]

/-- Pulling back a `c`-bounded diff-decomposition to a measurable partition preserves the `c`-bound
against `supNormOn ℬ φ`. -/
theorem IsCBoundedDiffDecompOn.partitionQuotient_bound {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {S : Set α} {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {c : ℝ}
    {φ φ₁ φ₂ : Set α → ℝ} (h : IsCBoundedDiffDecompOn ℬ c φ φ₁ φ₂) :
    supNormOn Set.univ (partitionQuotient P φ₁) ≤ c * supNormOn ℬ φ ∧
      supNormOn Set.univ (partitionQuotient P φ₂) ≤ c * supNormOn ℬ φ :=
  ⟨(supNormOn_partitionQuotient_le hℬ hP h.2.1).trans h.2.2.2.1,
   (supNormOn_partitionQuotient_le hℬ hP h.2.2.1).trans h.2.2.2.2⟩

/-! ### Finite-Domain Existence of Decompositions -/

/-- On a finite ground type, every submodular function on `ℬ` with `φ ∅ = 0` admits a monotonic
sum-decomposition. -/
theorem exists_isSumDecompOn_of_finite [Finite α] {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) :
    ∃ φ₁ φ₂ : Set α → ℝ, IsSumDecompOn ℬ φ φ₁ φ₂ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let c : ℝ := 2 * supNormOn ℬ φ
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (supNormOn_nonneg ℬ φ)
  have hbdd : IsBoundedOn ℬ φ := isBoundedOn_of_finite ℬ φ
  let cardR : Set α → ℝ := fun X ↦ (X.toFinset.card : ℝ)
  have hcard_mod : IsModularOn Set.univ cardR := by
    rw [isModularOn_iff]
    intro A _ B _
    simp only [cardR, Set.toFinset_union, Set.toFinset_inter]
    exact_mod_cast Finset.card_union_add_card_inter A.toFinset B.toFinset
  let φ₁ : Set α → ℝ := fun X ↦ φ X + c * cardR X
  let φ₂ : Set α → ℝ := fun X ↦ -(c * cardR X)
  refine ⟨φ₁, φ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hsub.add ((hcard_mod.smul c).isSubmodularOn.mono (Set.subset_univ ℬ))
  · exact (hcard_mod.smul c).neg.isSubmodularOn.mono (Set.subset_univ ℬ)
  · intro X hX Y hY hXY
    by_cases heq : X = Y
    · subst heq; exact le_rfl
    · have hss : X.toFinset ⊂ Y.toFinset :=
        Set.toFinset_ssubset_toFinset.mpr (ssubset_iff_subset_ne.mpr ⟨hXY, heq⟩)
      have hcard_lt : X.toFinset.card + 1 ≤ Y.toFinset.card := Finset.card_lt_card hss
      have hdiff_card : (1 : ℝ) ≤ cardR Y - cardR X := by
        have h1 : (X.toFinset.card : ℝ) + 1 ≤ (Y.toFinset.card : ℝ) := by exact_mod_cast hcard_lt
        dsimp only [cardR]
        linarith
      have hphi : φ X - φ Y ≤ c := by
        have hx := (abs_le.mp (abs_le_supNormOn hbdd hX)).2
        have hy := (abs_le.mp (abs_le_supNormOn hbdd hY)).1
        linarith
      have hc_mul : c ≤ c * (cardR Y - cardR X) := le_mul_of_one_le_right hc hdiff_card
      dsimp only [φ₁]
      linarith
  · intro X _ Y _ hXY
    have hcard_le : cardR X ≤ cardR Y := by
      dsimp only [cardR]
      exact_mod_cast Finset.card_le_card (Set.toFinset_subset_toFinset.mpr hXY)
    dsimp only [φ₂]
    linarith [mul_le_mul_of_nonneg_left hcard_le hc]
  · simp [φ₁, cardR, h0]
  · simp [φ₂, cardR]
  · intro X _; simp [φ₁, φ₂]

/-- On a finite ground type, every set function `φ` with `φ ∅ = 0` admits a monotonic
diff-decomposition (even without assuming submodularity). -/
theorem exists_isDiffDecompOn_of_finite [Finite α] (ℬ : Set (Set α)) {φ : Set α → ℝ}
    (h0 : φ ∅ = 0) :
    ∃ φ₁ φ₂ : Set α → ℝ, IsDiffDecompOn ℬ φ φ₁ φ₂ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let n : ℝ := (Fintype.card α : ℝ)
  let c : ℝ := 2 * supNormOn Set.univ φ + 1
  have hc : 0 < c := by linarith [supNormOn_nonneg Set.univ φ]
  have hbdd : IsBoundedOn Set.univ φ := isBoundedOn_univ_of_finite φ
  let s : Set α → Finset α := fun X ↦ Finset.univ.filter (· ∈ X)
  have hs_sub : ∀ {X Y : Set α}, X ⊆ Y → s X ⊆ s Y := fun hXY w hw ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hXY hw
  have hs_ssub : ∀ {X Y : Set α}, X ⊂ Y → s X ⊂ s Y := by
    intro X Y hXY
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hs_sub hXY.1, fun heq ↦ hXY.ne ?_⟩
    ext w
    have := Finset.ext_iff.mp heq w
    simpa [s] using this
  let g : Set α → ℝ := fun X ↦
    c * ((2 * n + 1) * ((s X).card : ℝ) - ((s X).card : ℝ) ^ 2)
  have hg_mono : ∀ ⦃X Y : Set α⦄, X ⊂ Y → 2 * c ≤ g Y - g X := by
    intro X Y hXY
    have hss : s X ⊂ s Y := hs_ssub hXY
    have hlt : (s X).card + 1 ≤ (s Y).card := Finset.card_lt_card hss
    have hyn : (s Y).card ≤ Fintype.card α := Finset.card_le_univ _
    have hxR : ((s X).card : ℝ) + 1 ≤ ((s Y).card : ℝ) := by exact_mod_cast hlt
    have hyR : ((s Y).card : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hyn
    have hfactor : g Y - g X = c * (((s Y).card : ℝ) - ((s X).card : ℝ)) *
        (2 * n + 1 - (((s Y).card : ℝ) + ((s X).card : ℝ))) := by
      dsimp only [g]; ring
    rw [hfactor]
    have h1 : 1 ≤ ((s Y).card : ℝ) - ((s X).card : ℝ) := by linarith
    have h2 : 2 ≤ 2 * n + 1 - (((s Y).card : ℝ) + ((s X).card : ℝ)) := by linarith
    have hprod : 2 ≤ (((s Y).card : ℝ) - ((s X).card : ℝ)) *
        (2 * n + 1 - (((s Y).card : ℝ) + ((s X).card : ℝ))) := by nlinarith
    rw [mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hprod hc.le]
  have hg_sub : ∀ A B : Set α, ¬ A ⊆ B → ¬ B ⊆ A →
      2 * c ≤ g A + g B - (g (A ∪ B) + g (A ∩ B)) := by
    intro A B hnAB hnBA
    have hne1 : (s (A \ B)).Nonempty := by
      obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp (mt Set.sdiff_eq_empty.mp hnAB)
      exact ⟨w, by simpa [s] using hw⟩
    have hne2 : (s (B \ A)).Nonempty := by
      obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp (mt Set.sdiff_eq_empty.mp hnBA)
      exact ⟨w, by simpa [s] using hw⟩
    have hs_sdiff1 : s (A \ B) = s A \ s B := by ext w; simp [s]
    have hs_sdiff2 : s (B \ A) = s B \ s A := by ext w; simp [s]
    have hs_inter : s (A ∩ B) = s A ∩ s B := by ext w; simp [s]
    have hs_union : s (A ∪ B) = s A ∪ s B := by ext w; simp [s]
    let x : ℝ := ((s A \ s B).card : ℝ)
    let y : ℝ := ((s B \ s A).card : ℝ)
    let z : ℝ := ((s A ∩ s B).card : ℝ)
    have hx1 : 1 ≤ x := by
      dsimp only [x]
      have hp : 1 ≤ (s A \ s B).card := Finset.card_pos.mpr (hs_sdiff1 ▸ hne1)
      exact_mod_cast hp
    have hy1 : 1 ≤ y := by
      dsimp only [y]
      have hp : 1 ≤ (s B \ s A).card := Finset.card_pos.mpr (hs_sdiff2 ▸ hne2)
      exact_mod_cast hp
    have hA_card : ((s A).card : ℝ) = x + z := by
      have h1 := Finset.card_sdiff_add_card_inter (s A) (s B)
      dsimp only [x, z]; exact_mod_cast h1.symm
    have hB_card : ((s B).card : ℝ) = y + z := by
      have h1 := Finset.card_sdiff_add_card_inter (s B) (s A)
      rw [Finset.inter_comm] at h1
      dsimp only [y, z]; exact_mod_cast h1.symm
    have hU_card : ((s A ∪ s B).card : ℝ) = x + y + z := by
      have h1 := Finset.card_union_add_card_inter (s A) (s B)
      have h1R : ((s A ∪ s B).card : ℝ) + z = ((s A).card : ℝ) + ((s B).card : ℝ) := by
        dsimp only [z]; exact_mod_cast h1
      linarith
    have hid : g A + g B - (g (A ∪ B) + g (A ∩ B)) = 2 * c * (x * y) := by
      dsimp only [g]
      rw [hs_union, hs_inter, hA_card, hB_card, hU_card]
      ring
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ x * y by nlinarith) hc.le]
  let φ₁ : Set α → ℝ := fun X ↦ φ X + g X
  refine ⟨φ₁, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSubmodularOn_iff]
    intro A _ B _
    by_cases hAB : A ⊆ B
    · simp only [φ₁, Set.union_eq_right.mpr hAB, Set.inter_eq_left.mpr hAB, add_comm]
      exact le_rfl
    · by_cases hBA : B ⊆ A
      · simp only [φ₁, Set.union_eq_left.mpr hBA, Set.inter_eq_right.mpr hBA]
        linarith
      · have hg_gap := hg_sub A B hAB hBA
        have hb1 := (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ (A ∪ B)))).2
        have hb2 := (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ (A ∩ B)))).2
        have hb3 := (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ A))).1
        have hb4 := (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ B))).1
        dsimp only [φ₁, c] at hg_gap ⊢
        linarith
  · rw [isSubmodularOn_iff]
    intro A _ B _
    by_cases hAB : A ⊆ B
    · simp only [Set.union_eq_right.mpr hAB, Set.inter_eq_left.mpr hAB, add_comm]; exact le_rfl
    · by_cases hBA : B ⊆ A
      · simp only [Set.union_eq_left.mpr hBA, Set.inter_eq_right.mpr hBA]; linarith
      · linarith [hg_sub A B hAB hBA]
  · intro X _ Y _ hXY
    by_cases heq : X = Y
    · subst heq; exact le_rfl
    · have hg_gap := hg_mono (ssubset_iff_subset_ne.mpr ⟨hXY, heq⟩)
      have hx := (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ X))).2
      have hy := (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ Y))).1
      dsimp only [φ₁, c] at hg_gap ⊢
      linarith
  · intro X _ Y _ hXY
    by_cases heq : X = Y
    · subst heq; exact le_rfl
    · linarith [hg_mono (ssubset_iff_subset_ne.mpr ⟨hXY, heq⟩)]
  · simp [φ₁, g, s, h0]
  · simp [g, s]
  · intro X _; simp [φ₁]

/-! ### Extremal Decomposition Norms -/

/-- Optimal upper value
`‖φ‖_+ := inf { φ₁(univ) | φ = φ₁ + φ₂ is a monotonic sum-decomposition }`. -/
noncomputable def sumDecompMin (ℬ : Set (Set α)) (φ : Set α → ℝ) : ℝ :=
  sInf ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
    {p | IsSumDecompOn ℬ φ p.1 p.2})

/-- Definitional unfolding of `MeasureTheory.sumDecompMin`. -/
theorem sumDecompMin_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    sumDecompMin ℬ φ =
      sInf ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
        {p | IsSumDecompOn ℬ φ p.1 p.2}) := rfl

/-- The image set defining `MeasureTheory.sumDecompMin` is bounded below by `0` on a set
algebra. -/
theorem bddBelow_sumDecompMin_image {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    BddBelow ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
      {p | IsSumDecompOn ℬ φ p.1 p.2}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨φ₁, φ₂⟩, h, rfl⟩
  exact MonotoneOn.nonneg_of_empty_eq_zero h.monotoneOn_fst hℬ.empty_mem h.fst_empty hℬ.univ_mem

/-- `MeasureTheory.sumDecompMin` is nonnegative on every set algebra. -/
theorem nonneg_sumDecompMin {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    0 ≤ sumDecompMin ℬ φ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨⟨φ₁, φ₂⟩, h, rfl⟩
  exact MonotoneOn.nonneg_of_empty_eq_zero h.monotoneOn_fst hℬ.empty_mem h.fst_empty hℬ.univ_mem

/-- Any monotonic sum-decomposition bounds `sumDecompMin ℬ φ` from above by `φ₁ Set.univ`. -/
theorem sumDecompMin_le_of_isSumDecompOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ φ₁ φ₂ : Set α → ℝ} (h : IsSumDecompOn ℬ φ φ₁ φ₂) :
    sumDecompMin ℬ φ ≤ φ₁ Set.univ :=
  csInf_le (bddBelow_sumDecompMin_image hℬ φ) ⟨(φ₁, φ₂), h, rfl⟩

/-- Guarded lower bound for `MeasureTheory.sumDecompMin` requiring existence of at least one
decomposition. -/
theorem le_sumDecompMin_of_forall {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (hne : ∃ φ₁ φ₂, IsSumDecompOn ℬ φ φ₁ φ₂) {b : ℝ}
    (hb : ∀ φ₁ φ₂, IsSumDecompOn ℬ φ φ₁ φ₂ → b ≤ φ₁ Set.univ) :
    b ≤ sumDecompMin ℬ φ := by
  obtain ⟨φ₁, φ₂, h⟩ := hne
  exact le_csInf ⟨φ₁ Set.univ, ⟨(φ₁, φ₂), h, rfl⟩⟩
    (by rintro _ ⟨⟨ψ₁, ψ₂⟩, hψ, rfl⟩; exact hb ψ₁ ψ₂ hψ)

/-- On a set algebra, `φ Set.univ ≤ sumDecompMin ℬ φ` whenever a decomposition exists. -/
theorem le_sumDecompMin {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hne : ∃ φ₁ φ₂, IsSumDecompOn ℬ φ φ₁ φ₂) : φ Set.univ ≤ sumDecompMin ℬ φ :=
  le_sumDecompMin_of_forall hne fun _ _ h ↦ h.le_fst hℬ.empty_mem hℬ.univ_mem

/-- Positive homogeneity of `MeasureTheory.sumDecompMin` under nonnegative scaling. -/
theorem sumDecompMin_smul_of_nonneg {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {c : ℝ}
    (hc : 0 ≤ c) (φ : Set α → ℝ) :
    sumDecompMin ℬ (c • φ) = c * sumDecompMin ℬ φ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, zero_mul]
    exact le_antisymm
      (sumDecompMin_le_of_isSumDecompOn hℬ
        ⟨isSubmodularOn_const ℬ 0, isSubmodularOn_const ℬ 0,
         monotoneOn_const, antitoneOn_const, rfl, rfl, fun _ _ ↦ by simp⟩)
      (nonneg_sumDecompMin hℬ 0)
  · have himg : (fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
          {p | IsSumDecompOn ℬ (c • φ) p.1 p.2} =
        c • ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
          {p | IsSumDecompOn ℬ φ p.1 p.2}) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨ψ₁, ψ₂, hψ, rfl⟩
        have hinv : IsSumDecompOn ℬ φ (c⁻¹ • ψ₁) (c⁻¹ • ψ₂) := by
          simpa only [inv_smul_smul₀ hc_pos.ne'] using hψ.smul (inv_nonneg.mpr hc)
        refine ⟨(c⁻¹ • ψ₁) Set.univ, ⟨c⁻¹ • ψ₁, c⁻¹ • ψ₂, hinv, rfl⟩, ?_⟩
        simp [mul_inv_cancel_left₀ hc_pos.ne']
      · rintro ⟨_, ⟨φ₁, φ₂, hφ, rfl⟩, rfl⟩
        exact ⟨c • φ₁, c • φ₂, hφ.smul hc, rfl⟩
    rw [sumDecompMin_def, sumDecompMin_def, himg, Real.sInf_smul_of_nonneg hc, smul_eq_mul]

/-- Optimal upper value
`‖φ‖_- := inf { φ₁(univ) | φ = φ₁ - φ₂ is a monotonic diff-decomposition }`. -/
noncomputable def diffDecompMin (ℬ : Set (Set α)) (φ : Set α → ℝ) : ℝ :=
  sInf ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
    {p | IsDiffDecompOn ℬ φ p.1 p.2})

/-- Definitional unfolding of `MeasureTheory.diffDecompMin`. -/
theorem diffDecompMin_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    diffDecompMin ℬ φ =
      sInf ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
        {p | IsDiffDecompOn ℬ φ p.1 p.2}) := rfl

/-- The image set defining `MeasureTheory.diffDecompMin` is bounded below by `0` on a set
algebra. -/
theorem bddBelow_diffDecompMin_image {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    BddBelow ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
      {p | IsDiffDecompOn ℬ φ p.1 p.2}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨φ₁, φ₂⟩, h, rfl⟩
  exact MonotoneOn.nonneg_of_empty_eq_zero h.monotoneOn_fst hℬ.empty_mem h.fst_empty hℬ.univ_mem

/-- `MeasureTheory.diffDecompMin` is nonnegative on every set algebra. -/
theorem nonneg_diffDecompMin {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    0 ≤ diffDecompMin ℬ φ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨⟨φ₁, φ₂⟩, h, rfl⟩
  exact MonotoneOn.nonneg_of_empty_eq_zero h.monotoneOn_fst hℬ.empty_mem h.fst_empty hℬ.univ_mem

/-- Any monotonic diff-decomposition bounds `diffDecompMin ℬ φ` from above by `φ₁ Set.univ`. -/
theorem diffDecompMin_le_of_isDiffDecompOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ φ₁ φ₂ : Set α → ℝ} (h : IsDiffDecompOn ℬ φ φ₁ φ₂) :
    diffDecompMin ℬ φ ≤ φ₁ Set.univ :=
  csInf_le (bddBelow_diffDecompMin_image hℬ φ) ⟨(φ₁, φ₂), h, rfl⟩

/-- Guarded lower bound for `MeasureTheory.diffDecompMin` requiring existence of at least one
decomposition. -/
theorem le_diffDecompMin_of_forall {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (hne : ∃ φ₁ φ₂, IsDiffDecompOn ℬ φ φ₁ φ₂) {b : ℝ}
    (hb : ∀ φ₁ φ₂, IsDiffDecompOn ℬ φ φ₁ φ₂ → b ≤ φ₁ Set.univ) :
    b ≤ diffDecompMin ℬ φ := by
  obtain ⟨φ₁, φ₂, h⟩ := hne
  exact le_csInf ⟨φ₁ Set.univ, ⟨(φ₁, φ₂), h, rfl⟩⟩
    (by rintro _ ⟨⟨ψ₁, ψ₂⟩, hψ, rfl⟩; exact hb ψ₁ ψ₂ hψ)

/-- On a set algebra, `φ Set.univ ≤ diffDecompMin ℬ φ` whenever a decomposition exists. -/
theorem le_diffDecompMin {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hne : ∃ φ₁ φ₂, IsDiffDecompOn ℬ φ φ₁ φ₂) : φ Set.univ ≤ diffDecompMin ℬ φ :=
  le_diffDecompMin_of_forall hne fun _ _ h ↦ h.le_fst hℬ.empty_mem hℬ.univ_mem

/-- Positive homogeneity of `MeasureTheory.diffDecompMin` under nonnegative scaling. -/
theorem diffDecompMin_smul_of_nonneg {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {c : ℝ}
    (hc : 0 ≤ c) (φ : Set α → ℝ) :
    diffDecompMin ℬ (c • φ) = c * diffDecompMin ℬ φ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, zero_mul]
    exact le_antisymm
      (diffDecompMin_le_of_isDiffDecompOn hℬ
        ⟨isSubmodularOn_const ℬ 0, isSubmodularOn_const ℬ 0,
         monotoneOn_const, monotoneOn_const, rfl, rfl, fun _ _ ↦ by simp⟩)
      (nonneg_diffDecompMin hℬ 0)
  · have himg : (fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
          {p | IsDiffDecompOn ℬ (c • φ) p.1 p.2} =
        c • ((fun p : (Set α → ℝ) × (Set α → ℝ) ↦ p.1 Set.univ) ''
          {p | IsDiffDecompOn ℬ φ p.1 p.2}) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨ψ₁, ψ₂, hψ, rfl⟩
        have hinv : IsDiffDecompOn ℬ φ (c⁻¹ • ψ₁) (c⁻¹ • ψ₂) := by
          simpa only [inv_smul_smul₀ hc_pos.ne'] using hψ.smul (inv_nonneg.mpr hc)
        refine ⟨(c⁻¹ • ψ₁) Set.univ, ⟨c⁻¹ • ψ₁, c⁻¹ • ψ₂, hinv, rfl⟩, ?_⟩
        simp [mul_inv_cancel_left₀ hc_pos.ne']
      · rintro ⟨_, ⟨φ₁, φ₂, hφ, rfl⟩, rfl⟩
        exact ⟨c • φ₁, c • φ₂, hφ.smul hc, rfl⟩
    rw [diffDecompMin_def, diffDecompMin_def, himg, Real.sInf_smul_of_nonneg hc, smul_eq_mul]

end MeasureTheory
