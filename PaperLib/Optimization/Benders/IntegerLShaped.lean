module

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Integer L-Shaped Cuts, Monotone Cuts, and Finite Cutting-Plane Termination

Optimization infrastructure over `ℝ` for binary two-stage integer L-shaped methods
(Laporte–Louveaux 1993) and finite cutting-plane convergence:

1. **Binary Hamming gap & directional exclusion sums**: `binaryHammingDist`,
   `binaryUpperExclusionSum`, and `binaryLowerExclusionSum` on `ι → ℝ` (`[Fintype ι]`),
   establishing nonnegativity on `[0, 1]^ι`, exact zero characterization, Balas binary no-good
   and dominance exclusion thresholds (`1 ≤ ...`), and the exact partition identity
   `binaryUpperExclusionSum w₀ w + binaryLowerExclusionSum w₀ w = binaryHammingDist w₀ w`.
2. **Laporte–Louveaux integer L-shaped & monotone optimality cuts**: `integerOptimalityCut` and
   `monotoneOptimalityCut`, exactness at `w₀`, strict cut dominance
   `integerOptimalityCut ≤ monotoneOptimalityCut` on `[0, 1]^ι`, and Benders cut validity
   (`IsBendersCut`) for general bounded binary recourse and antitone binary recourse.
3. **Finite convergence of binary integer L-shaped loops**: finiteness of
   `{w : ι → ℝ | IsBinaryVec w}`, the cardinality bound `≤ 2 ^ Fintype.card ι`, and finite
   termination with global optimality certifying non-repetition of non-terminal iterates
   (`integerLShaped_finite_termination`).
4. **Finite polyhedral extreme points & abstract cutting-plane termination**: finiteness of
   `Set.extremePoints ℝ (A.halfspacePolyhedron b)` via active-constraint injectivity, finiteness
   over finite unions of half-space polyhedra, and finite termination of abstract cutting-plane
   loops over any finite cut pool (`cuttingPlane_finite_termination`).
5. **Non-vacuity & sharpness witnesses on `Fin 2 → ℝ`**: positive and negative witnesses for
   `one_le_binaryHammingDist_iff` and `one_le_binaryUpperExclusionSum_iff`, strict dominance of the
   monotone cut over the integer L-shaped cut, and a concrete 2D polyhedron `extremePoints`
   witness.

## Main declarations

- **Binary Hamming & exclusion sums**: `binaryHammingDist`, `binaryHammingDist_def`,
  `binaryHammingDist_apply`, `binaryHammingDist_self_of_isBinaryVec`,
  `binaryHammingDist_nonneg`, `binaryHammingDist_eq_zero_iff`, `one_le_binaryHammingDist_iff`,
  `binaryUpperExclusionSum`, `binaryUpperExclusionSum_def`, `binaryUpperExclusionSum_apply`,
  `binaryUpperExclusionSum_nonneg`, `one_le_binaryUpperExclusionSum_iff`,
  `binaryUpperExclusionSum_le_binaryHammingDist`, `binaryLowerExclusionSum`,
  `binaryLowerExclusionSum_def`, `binaryLowerExclusionSum_apply`,
  `binaryLowerExclusionSum_nonneg`, `one_le_binaryLowerExclusionSum_iff`,
  `binaryLowerExclusionSum_le_binaryHammingDist`,
  `binaryUpperExclusionSum_add_lowerExclusionSum_eq`.
- **Integer L-shaped & monotone optimality cuts**: `integerOptimalityCut`,
  `integerOptimalityCut_def`, `integerOptimalityCut_apply`, `integerOptimalityCut_self`,
  `integerOptimalityCut_le_of_ne`, `isBendersCut_integerOptimalityCut`, `monotoneOptimalityCut`,
  `monotoneOptimalityCut_def`, `monotoneOptimalityCut_apply`, `monotoneOptimalityCut_self`,
  `integerOptimalityCut_le_monotoneOptimalityCut`, `isBendersCut_monotoneOptimalityCut`.
- **Finite binary L-shaped convergence**: `finite_isBinaryVec`, `ncard_isBinaryVec_le`,
  `integerLShaped_finite_termination`.
- **Finite polyhedral vertices & cutting-plane termination**:
  `finite_extremePoints_halfspacePolyhedron`, `finite_extremePoints_iUnion_halfspacePolyhedron`,
  `cuttingPlane_finite_termination`.
- **Non-vacuity & sharpness witnesses**:
  `exists_nontrivial_one_le_binaryHammingDist_pos_neg`,
  `exists_nontrivial_one_le_binaryUpperExclusionSum_pos_neg`,
  `exists_nontrivial_integerOptimalityCut_lt_monotoneOptimalityCut`,
  `exists_nontrivial_extremePoints_halfspacePolyhedron`.
-/

@[expose] public section

namespace Optimization

open PaperLib.Optimization (IsBendersCut)

/-! ### 1. Binary Hamming gap and directional exclusion sums -/

section BinaryExclusion

variable {ι : Type*} [Fintype ι]

/-- The continuous binary Hamming gap (no-good cut functional) from `w₀` to `w : ι → ℝ`,
defined as `∑ i, (if w₀ i = 1 then 1 - w i else w i)`. -/
noncomputable def binaryHammingDist (w₀ w : ι → ℝ) : ℝ :=
  ∑ i : ι, @ite ℝ (w₀ i = 1) (Classical.propDecidable _) (1 - w i) (w i)

lemma binaryHammingDist_def (w₀ w : ι → ℝ) :
    binaryHammingDist w₀ w =
      ∑ i : ι, @ite ℝ (w₀ i = 1) (Classical.propDecidable _) (1 - w i) (w i) := rfl

@[simp, grind =] lemma binaryHammingDist_apply (w₀ w : ι → ℝ) :
    binaryHammingDist w₀ w =
      ∑ i : ι, @ite ℝ (w₀ i = 1) (Classical.propDecidable _) (1 - w i) (w i) := rfl

/-- At any binary vector `w₀`, the Hamming gap `binaryHammingDist w₀ w₀` vanishes. -/
theorem binaryHammingDist_self_of_isBinaryVec {w₀ : ι → ℝ} (hw₀ : IsBinaryVec w₀) :
    binaryHammingDist w₀ w₀ = 0 := by
  rw [binaryHammingDist_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · rw [h, sub_self]
  · exact (isBinaryVec_iff.mp hw₀ i).eq_zero_of_ne_one h

/-- On the unit hypercube `[0, 1]^ι`, `binaryHammingDist w₀ w` is nonnegative for any
`w₀ : ι → ℝ`. -/
theorem binaryHammingDist_nonneg (w₀ : ι → ℝ) {w : ι → ℝ} (hw : IsUnitIntervalVec w) :
    0 ≤ binaryHammingDist w₀ w := by
  rw [binaryHammingDist_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · linarith [(hw i).2]
  · exact (hw i).1

/-- For a binary reference vector `w₀` and `w ∈ [0, 1]^ι`, `binaryHammingDist w₀ w = 0` if and
only if `w = w₀`. -/
theorem binaryHammingDist_eq_zero_iff {w₀ w : ι → ℝ}
    (hw₀ : IsBinaryVec w₀) (hw : IsUnitIntervalVec w) :
    binaryHammingDist w₀ w = 0 ↔ w = w₀ := by
  refine ⟨fun hZero ↦ ?_, fun hEq ↦ by rw [hEq, binaryHammingDist_self_of_isBinaryVec hw₀]⟩
  rw [binaryHammingDist_apply, Finset.sum_eq_zero_iff_of_nonneg] at hZero
  · ext i
    have hi := hZero i (Finset.mem_univ i)
    split_ifs at hi with h1
    · linarith
    · rw [(isBinaryVec_iff.mp hw₀ i).eq_zero_of_ne_one h1]
      exact hi
  · intro i _
    split_ifs
    · linarith [(hw i).2]
    · exact (hw i).1

/-- Balas binary no-good cut characterization: for binary vectors `w₀` and `w`,
`1 ≤ binaryHammingDist w₀ w` if and only if `w ≠ w₀`. -/
theorem one_le_binaryHammingDist_iff {w₀ w : ι → ℝ}
    (hw₀ : IsBinaryVec w₀) (hw : IsBinaryVec w) :
    1 ≤ binaryHammingDist w₀ w ↔ w ≠ w₀ := by
  refine ⟨fun hGe hEq ↦ ?_, fun hNe ↦ ?_⟩
  · rw [hEq, binaryHammingDist_self_of_isBinaryVec hw₀] at hGe
    linarith
  · have hEx : ∃ i : ι, w i ≠ w₀ i := by
      by_contra hAll
      push Not at hAll
      exact hNe (funext hAll)
    rcases hEx with ⟨i₀, hi₀⟩
    rw [binaryHammingDist_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : ι ↦
        @ite ℝ (w₀ i = 1) (Classical.propDecidable _) (1 - w i) (w i))
      (fun i _ ↦ by
        split_ifs
        · linarith [(isBinaryVec_iff.mp hw i).le_one]
        · exact (isBinaryVec_iff.mp hw i).nonneg) (Finset.mem_univ i₀))
    split_ifs with h1
    · have hw0 : w i₀ = 0 := (isBinaryVec_iff.mp hw i₀).eq_zero_of_ne_one (h1 ▸ hi₀)
      rw [hw0, sub_zero]
    · have hw₀0 : w₀ i₀ = 0 := (isBinaryVec_iff.mp hw₀ i₀).eq_zero_of_ne_one h1
      have hw1 : w i₀ = 1 := (isBinaryVec_iff.mp hw i₀).eq_one_of_ne_zero (hw₀0 ▸ hi₀)
      rw [hw1]

/-- The binary upper-exclusion sum `∑ i, (if w₀ i = 1 then 1 - w i else 0)`. -/
noncomputable def binaryUpperExclusionSum (w₀ w : ι → ℝ) : ℝ :=
  ∑ i : ι, @ite ℝ (w₀ i = 1) (Classical.propDecidable _) (1 - w i) 0

lemma binaryUpperExclusionSum_def (w₀ w : ι → ℝ) :
    binaryUpperExclusionSum w₀ w =
      ∑ i : ι, @ite ℝ (w₀ i = 1) (Classical.propDecidable _) (1 - w i) 0 := rfl

@[simp, grind =] lemma binaryUpperExclusionSum_apply (w₀ w : ι → ℝ) :
    binaryUpperExclusionSum w₀ w =
      ∑ i : ι, @ite ℝ (w₀ i = 1) (Classical.propDecidable _) (1 - w i) 0 := rfl

/-- Whenever `w ≤ 1` coordinatewise, `binaryUpperExclusionSum w₀ w` is nonnegative. -/
theorem binaryUpperExclusionSum_nonneg (w₀ : ι → ℝ) {w : ι → ℝ} (hw : w ≤ 1) :
    0 ≤ binaryUpperExclusionSum w₀ w := by
  rw [binaryUpperExclusionSum_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact sub_nonneg.mpr (hw i)
  · exact le_rfl

/-- For binary vectors `w₀` and `w`, `1 ≤ binaryUpperExclusionSum w₀ w` if and only if
`¬ (w₀ ≤ w)`. -/
theorem one_le_binaryUpperExclusionSum_iff {w₀ w : ι → ℝ}
    (hw₀ : IsBinaryVec w₀) (hw : IsBinaryVec w) :
    1 ≤ binaryUpperExclusionSum w₀ w ↔ ¬ (w₀ ≤ w) := by
  refine ⟨fun hGe hLe ↦ ?_, fun hNotLe ↦ ?_⟩
  · have hZero : binaryUpperExclusionSum w₀ w = 0 := by
      rw [binaryUpperExclusionSum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with h1
      · have hwi : w i = 1 := le_antisymm (isBinaryVec_iff.mp hw i).le_one (h1 ▸ hLe i)
        rw [hwi, sub_self]
      · rfl
    linarith
  · have hEx : ∃ i : ι, w i < w₀ i := by
      by_contra hAll
      push Not at hAll
      exact hNotLe hAll
    rcases hEx with ⟨i₀, hi₀⟩
    rw [binaryUpperExclusionSum_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : ι ↦
        @ite ℝ (w₀ i = 1) (Classical.propDecidable _) (1 - w i) 0)
      (fun i _ ↦ by
        split_ifs
        · linarith [(isBinaryVec_iff.mp hw i).le_one]
        · exact le_rfl) (Finset.mem_univ i₀))
    have h1 : w₀ i₀ = 1 := (isBinaryVec_iff.mp hw₀ i₀).eq_one_of_ne_zero fun h0 ↦ by
      linarith [(isBinaryVec_iff.mp hw i₀).nonneg]
    have hw0 : w i₀ = 0 :=
      (isBinaryVec_iff.mp hw i₀).eq_zero_of_ne_one fun h1' ↦ by linarith [h1, h1']
    split_ifs
    · rw [hw0, sub_zero]

/-- Whenever `0 ≤ w` coordinatewise, `binaryUpperExclusionSum w₀ w ≤ binaryHammingDist w₀ w`. -/
theorem binaryUpperExclusionSum_le_binaryHammingDist (w₀ : ι → ℝ) {w : ι → ℝ} (hw : 0 ≤ w) :
    binaryUpperExclusionSum w₀ w ≤ binaryHammingDist w₀ w := by
  rw [binaryUpperExclusionSum_apply, binaryHammingDist_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hw i

/-- The binary lower-exclusion sum `∑ i, (if w₀ i = 0 then w i else 0)`. -/
noncomputable def binaryLowerExclusionSum (w₀ w : ι → ℝ) : ℝ :=
  ∑ i : ι, @ite ℝ (w₀ i = 0) (Classical.propDecidable _) (w i) 0

lemma binaryLowerExclusionSum_def (w₀ w : ι → ℝ) :
    binaryLowerExclusionSum w₀ w =
      ∑ i : ι, @ite ℝ (w₀ i = 0) (Classical.propDecidable _) (w i) 0 := rfl

@[simp, grind =] lemma binaryLowerExclusionSum_apply (w₀ w : ι → ℝ) :
    binaryLowerExclusionSum w₀ w =
      ∑ i : ι, @ite ℝ (w₀ i = 0) (Classical.propDecidable _) (w i) 0 := rfl

/-- Whenever `0 ≤ w` coordinatewise, `binaryLowerExclusionSum w₀ w` is nonnegative. -/
theorem binaryLowerExclusionSum_nonneg (w₀ : ι → ℝ) {w : ι → ℝ} (hw : 0 ≤ w) :
    0 ≤ binaryLowerExclusionSum w₀ w := by
  rw [binaryLowerExclusionSum_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact hw i
  · exact le_rfl

/-- If `0 ≤ w` and `w ≤ w₀`, then `binaryLowerExclusionSum w₀ w = 0`. -/
theorem binaryLowerExclusionSum_eq_zero_of_le {w₀ w : ι → ℝ} (hw : 0 ≤ w) (hle : w ≤ w₀) :
    binaryLowerExclusionSum w₀ w = 0 := by
  rw [binaryLowerExclusionSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with h0
  · exact le_antisymm (h0 ▸ hle i) (hw i)
  · rfl

/-- For binary vectors `w₀` and `w`, `1 ≤ binaryLowerExclusionSum w₀ w` if and only if
`¬ (w ≤ w₀)`. -/
theorem one_le_binaryLowerExclusionSum_iff {w₀ w : ι → ℝ}
    (hw₀ : IsBinaryVec w₀) (hw : IsBinaryVec w) :
    1 ≤ binaryLowerExclusionSum w₀ w ↔ ¬ (w ≤ w₀) := by
  refine ⟨fun hGe hLe ↦ ?_, fun hNotLe ↦ ?_⟩
  · rw [binaryLowerExclusionSum_eq_zero_of_le
      (fun i ↦ (isBinaryVec_iff.mp hw i).nonneg) hLe] at hGe
    linarith
  · have hEx : ∃ i : ι, w₀ i < w i := by
      by_contra hAll
      push Not at hAll
      exact hNotLe hAll
    rcases hEx with ⟨i₀, hi₀⟩
    rw [binaryLowerExclusionSum_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : ι ↦
        @ite ℝ (w₀ i = 0) (Classical.propDecidable _) (w i) 0)
      (fun i _ ↦ by
        split_ifs
        · exact (isBinaryVec_iff.mp hw i).nonneg
        · exact le_rfl) (Finset.mem_univ i₀))
    have h0 : w₀ i₀ = 0 := (isBinaryVec_iff.mp hw₀ i₀).eq_zero_of_ne_one fun h1 ↦ by
      linarith [(isBinaryVec_iff.mp hw i₀).le_one]
    have hw1 : w i₀ = 1 :=
      (isBinaryVec_iff.mp hw i₀).eq_one_of_ne_zero fun h0' ↦ by linarith [h0, h0']
    split_ifs
    · rw [hw1]

/-- On `[0, 1]^ι`, `binaryLowerExclusionSum w₀ w ≤ binaryHammingDist w₀ w`. -/
theorem binaryLowerExclusionSum_le_binaryHammingDist (w₀ : ι → ℝ) {w : ι → ℝ}
    (hw : IsUnitIntervalVec w) :
    binaryLowerExclusionSum w₀ w ≤ binaryHammingDist w₀ w := by
  rw [binaryLowerExclusionSum_apply, binaryHammingDist_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h0 h1
  · linarith [h0, h1]
  · exact le_rfl
  · linarith [(hw i).2]
  · exact (hw i).1

/-- For a binary reference vector `w₀`, the upper and lower exclusion sums partition the binary
Hamming gap: `binaryUpperExclusionSum w₀ w + binaryLowerExclusionSum w₀ w = binaryHammingDist w₀ w`.
-/
theorem binaryUpperExclusionSum_add_lowerExclusionSum_eq {w₀ : ι → ℝ}
    (hw₀ : IsBinaryVec w₀) (w : ι → ℝ) :
    binaryUpperExclusionSum w₀ w + binaryLowerExclusionSum w₀ w = binaryHammingDist w₀ w := by
  rw [binaryUpperExclusionSum_apply, binaryLowerExclusionSum_apply, binaryHammingDist_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hw₀ i with h0 | h1
  · simp [h0]
  · simp [h1]

end BinaryExclusion

/-! ### 2. Laporte–Louveaux integer L-shaped and monotone optimality cuts -/

section LShapedCuts

variable {ι : Type*} [Fintype ι]

/-- Laporte–Louveaux integer L-shaped optimality cut at binary point `w₀` with recourse value `Φ₀`
and global lower bound `L`: `w ↦ Φ₀ - (Φ₀ - L) * binaryHammingDist w₀ w`. -/
noncomputable def integerOptimalityCut (w₀ : ι → ℝ) (Φ₀ L : ℝ) (w : ι → ℝ) : ℝ :=
  Φ₀ - (Φ₀ - L) * binaryHammingDist w₀ w

lemma integerOptimalityCut_def (w₀ : ι → ℝ) (Φ₀ L : ℝ) (w : ι → ℝ) :
    integerOptimalityCut w₀ Φ₀ L w = Φ₀ - (Φ₀ - L) * binaryHammingDist w₀ w := rfl

@[simp, grind =] lemma integerOptimalityCut_apply (w₀ : ι → ℝ) (Φ₀ L : ℝ) (w : ι → ℝ) :
    integerOptimalityCut w₀ Φ₀ L w = Φ₀ - (Φ₀ - L) * binaryHammingDist w₀ w := rfl

/-- At a binary reference point `w₀`, the integer L-shaped optimality cut evaluates to `Φ₀`. -/
theorem integerOptimalityCut_self {w₀ : ι → ℝ} (hw₀ : IsBinaryVec w₀) (Φ₀ L : ℝ) :
    integerOptimalityCut w₀ Φ₀ L w₀ = Φ₀ := by
  rw [integerOptimalityCut_apply, binaryHammingDist_self_of_isBinaryVec hw₀, mul_zero, sub_zero]

/-- At any binary vector `w ≠ w₀`, provided `L ≤ Φ₀`, the integer L-shaped optimality cut relaxes
to at most `L`. -/
theorem integerOptimalityCut_le_of_ne {w₀ w : ι → ℝ} (hw₀ : IsBinaryVec w₀) (hw : IsBinaryVec w)
    (hne : w ≠ w₀) {Φ₀ L : ℝ} (hL : L ≤ Φ₀) :
    integerOptimalityCut w₀ Φ₀ L w ≤ L := by
  have hDist : 1 ≤ binaryHammingDist w₀ w :=
    (one_le_binaryHammingDist_iff hw₀ hw).mpr hne
  have hDiff : 0 ≤ Φ₀ - L := sub_nonneg.mpr hL
  rw [integerOptimalityCut_apply]
  nlinarith

/-- Validity of the Laporte–Louveaux integer L-shaped optimality cut: if `W ⊆ {w | IsBinaryVec w}`,
`IsBinaryVec w₀`, `L ≤ Φ w₀`, and `L ≤ Φ w` for all `w ∈ W`, then `integerOptimalityCut w₀ (Φ w₀) L`
is a valid Benders cut for `Φ` on `W`. -/
theorem isBendersCut_integerOptimalityCut {W : Set (ι → ℝ)} {Φ : (ι → ℝ) → ℝ}
    {w₀ : ι → ℝ} {L : ℝ} (hW : W ⊆ {w | IsBinaryVec w}) (hw₀ : IsBinaryVec w₀)
    (hL₀ : L ≤ Φ w₀) (hL : ∀ w ∈ W, L ≤ Φ w) :
    IsBendersCut W Φ (integerOptimalityCut w₀ (Φ w₀) L) := by
  intro w hw
  by_cases heq : w = w₀
  · rw [heq, integerOptimalityCut_self hw₀]
  · exact le_trans (integerOptimalityCut_le_of_ne hw₀ (hW hw) heq hL₀) (hL w hw)

/-- Monotone integer L-shaped optimality cut at reference point `w₀` with recourse value `Φ₀` and
global lower bound `L`: `w ↦ Φ₀ - (Φ₀ - L) * binaryLowerExclusionSum w₀ w`. -/
noncomputable def monotoneOptimalityCut (w₀ : ι → ℝ) (Φ₀ L : ℝ) (w : ι → ℝ) : ℝ :=
  Φ₀ - (Φ₀ - L) * binaryLowerExclusionSum w₀ w

lemma monotoneOptimalityCut_def (w₀ : ι → ℝ) (Φ₀ L : ℝ) (w : ι → ℝ) :
    monotoneOptimalityCut w₀ Φ₀ L w = Φ₀ - (Φ₀ - L) * binaryLowerExclusionSum w₀ w := rfl

@[simp, grind =] lemma monotoneOptimalityCut_apply (w₀ : ι → ℝ) (Φ₀ L : ℝ) (w : ι → ℝ) :
    monotoneOptimalityCut w₀ Φ₀ L w = Φ₀ - (Φ₀ - L) * binaryLowerExclusionSum w₀ w := rfl

/-- At the reference point `w₀`, the monotone optimality cut evaluates to `Φ₀`. -/
theorem monotoneOptimalityCut_self (w₀ : ι → ℝ) (Φ₀ L : ℝ) :
    monotoneOptimalityCut w₀ Φ₀ L w₀ = Φ₀ := by
  have hZero : binaryLowerExclusionSum w₀ w₀ = 0 := by
    rw [binaryLowerExclusionSum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h0
    · exact h0
    · rfl
  rw [monotoneOptimalityCut_apply, hZero, mul_zero, sub_zero]

/-- On `[0, 1]^ι` whenever `L ≤ Φ₀`, the monotone optimality cut dominates (is at least as tight
as) the standard Laporte–Louveaux integer L-shaped cut. -/
theorem integerOptimalityCut_le_monotoneOptimalityCut (w₀ : ι → ℝ) {w : ι → ℝ}
    (hw : IsUnitIntervalVec w) {Φ₀ L : ℝ} (hL : L ≤ Φ₀) :
    integerOptimalityCut w₀ Φ₀ L w ≤ monotoneOptimalityCut w₀ Φ₀ L w := by
  have hSum : binaryLowerExclusionSum w₀ w ≤ binaryHammingDist w₀ w :=
    binaryLowerExclusionSum_le_binaryHammingDist w₀ hw
  have hDiff : 0 ≤ Φ₀ - L := sub_nonneg.mpr hL
  rw [integerOptimalityCut_apply, monotoneOptimalityCut_apply]
  linarith [mul_le_mul_of_nonneg_left hSum hDiff]

/-- Validity of the monotone optimality cut for antitone binary recourse: if
`W ⊆ {w | IsBinaryVec w}`, `IsBinaryVec w₀`, `L ≤ Φ w₀`, `L ≤ Φ w` on `W`, and `Φ` is antitone
at `w₀` on `W` (`w ≤ w₀ → Φ w₀ ≤ Φ w`), then `monotoneOptimalityCut w₀ (Φ w₀) L` is a valid
Benders cut for `Φ` on `W`. -/
theorem isBendersCut_monotoneOptimalityCut {W : Set (ι → ℝ)} {Φ : (ι → ℝ) → ℝ}
    {w₀ : ι → ℝ} {L : ℝ} (hW : W ⊆ {w | IsBinaryVec w}) (hw₀ : IsBinaryVec w₀)
    (hL₀ : L ≤ Φ w₀) (hL : ∀ w ∈ W, L ≤ Φ w) (hAnti : ∀ w ∈ W, w ≤ w₀ → Φ w₀ ≤ Φ w) :
    IsBendersCut W Φ (monotoneOptimalityCut w₀ (Φ w₀) L) := by
  intro w hw
  have hwBin : IsBinaryVec w := hW hw
  by_cases hle : w ≤ w₀
  · have hZero : binaryLowerExclusionSum w₀ w = 0 :=
      binaryLowerExclusionSum_eq_zero_of_le (fun i ↦ (isBinaryVec_iff.mp hwBin i).nonneg) hle
    rw [monotoneOptimalityCut_apply, hZero, mul_zero, sub_zero]
    exact hAnti w hw hle
  · have hGe : 1 ≤ binaryLowerExclusionSum w₀ w :=
      (one_le_binaryLowerExclusionSum_iff hw₀ hwBin).mpr hle
    have hDiff : 0 ≤ Φ w₀ - L := sub_nonneg.mpr hL₀
    rw [monotoneOptimalityCut_apply]
    have hCutLe : Φ w₀ - (Φ w₀ - L) * binaryLowerExclusionSum w₀ w ≤ L := by nlinarith
    exact le_trans hCutLe (hL w hw)

end LShapedCuts

/-! ### 3. Finite convergence of binary integer L-shaped loops -/

section FiniteBinaryConvergence

/-- On any finite coordinate index type `ι`, the set `{w : ι → ℝ | IsBinaryVec w}` of binary
vectors is finite. -/
theorem finite_isBinaryVec (ι : Type*) [Finite ι] :
    {w : ι → ℝ | IsBinaryVec w}.Finite := by
  have hEq : {w : ι → ℝ | IsBinaryVec w} = {w | ∀ i : ι, w i ∈ ({0, 1} : Set ℝ)} := by
    ext w
    simp [isBinaryVec_iff, isBinary_iff]
  rw [hEq]
  exact Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0

/-- The number of binary vectors in `ι → ℝ` is at most `2 ^ Fintype.card ι`. -/
theorem ncard_isBinaryVec_le (ι : Type*) [Fintype ι] :
    {w : ι → ℝ | IsBinaryVec w}.ncard ≤ 2 ^ Fintype.card ι := by
  classical
  let φ : (ι → ℝ) → (ι → Bool) := fun w i ↦ decide (w i = 1)
  have hInj : Set.InjOn φ {w : ι → ℝ | IsBinaryVec w} := by
    intro w₁ hw₁ w₂ hw₂ hEq
    ext i
    have hi : decide (w₁ i = 1) = decide (w₂ i = 1) := congrFun hEq i
    by_cases h1 : w₁ i = 1
    · have h2 : w₂ i = 1 := by simpa [h1] using hi
      rw [h1, h2]
    · have hw₁0 : w₁ i = 0 := (isBinaryVec_iff.mp hw₁ i).eq_zero_of_ne_one h1
      have h2 : w₂ i ≠ 1 := by simpa [h1] using hi
      have hw₂0 : w₂ i = 0 := (isBinaryVec_iff.mp hw₂ i).eq_zero_of_ne_one h2
      rw [hw₁0, hw₂0]
  have hCard : (Set.univ : Set (ι → Bool)).ncard = 2 ^ Fintype.card ι := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
  rw [← hCard]
  exact Set.ncard_le_ncard_of_injOn φ (fun _ _ ↦ Set.mem_univ _) hInj (Set.toFinite _)

/-- Finite termination of abstract binary integer L-shaped loops: if a sequence `(w t, θ t)` lies
in a binary domain `W ⊆ {x | IsBinaryVec x}`, solves a valid relaxation of `c + Φ` over `W_feas`
at each step, permanently excludes infeasible iterates (`w t ∉ W_feas`), and enforces
`Φ (w t) ≤ θ s` on all future visits `w s = w t` (`s > t`) after any subproblem gap
`θ t < Φ (w t)`, then:
1. no binary iterate repeats across non-terminal steps (`¬ (w t ∈ W_feas ∧ Φ (w t) ≤ θ t)`);
2. the set of non-terminal steps is finite of cardinality at most `W.ncard ≤ 2 ^ Fintype.card ι`;
3. termination occurs at some `T ≤ W.ncard` with `w T ∈ W_feas` and `Φ (w T) ≤ θ T`;
4. every terminated iterate `w T` globally minimizes `x ↦ c x + Φ x` on `W_feas`. -/
theorem integerLShaped_finite_termination {ι : Type*} [Fintype ι]
    {W W_feas : Set (ι → ℝ)} {c Φ : (ι → ℝ) → ℝ}
    {w : ℕ → ι → ℝ} {θ : ℕ → ℝ}
    (hW : W ⊆ {x | IsBinaryVec x})
    (hwMem : ∀ t, w t ∈ W)
    (hMasterMin : ∀ t, ∀ x ∈ W_feas, c (w t) + θ t ≤ c x + Φ x)
    (hFeasCut : ∀ t, w t ∉ W_feas → ∀ s, t < s → w s ≠ w t)
    (hOptCut : ∀ t, w t ∈ W_feas → θ t < Φ (w t) →
      ∀ s, t < s → w s = w t → Φ (w t) ≤ θ s) :
    let nonterm : Set ℕ := {t | ¬ (w t ∈ W_feas ∧ Φ (w t) ≤ θ t)}
    Set.InjOn w nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ W.ncard ∧
      W.ncard ≤ 2 ^ Fintype.card ι ∧
      (∃ T ≤ W.ncard, w T ∈ W_feas ∧ Φ (w T) ≤ θ T ∧
        IsMinOn (fun x ↦ c x + Φ x) W_feas (w T)) ∧
      (∀ T, w T ∈ W_feas → Φ (w T) ≤ θ T →
        IsMinOn (fun x ↦ c x + Φ x) W_feas (w T)) := by
  intro nonterm
  have hInj : Set.InjOn w nonterm := by
    intro s hs t ht hEq
    rcases lt_trichotomy s t with hst | rfl | hts
    · exfalso
      by_cases hsFeas : w s ∈ W_feas
      · have hsGap : θ s < Φ (w s) := lt_of_not_ge fun hGe ↦ hs ⟨hsFeas, hGe⟩
        have hTight : Φ (w s) ≤ θ t := hOptCut s hsFeas hsGap t hst hEq.symm
        exact ht ⟨hEq ▸ hsFeas, hEq ▸ hTight⟩
      · exact hFeasCut s hsFeas t hst hEq.symm
    · rfl
    · exfalso
      by_cases htFeas : w t ∈ W_feas
      · have htGap : θ t < Φ (w t) := lt_of_not_ge fun hGe ↦ ht ⟨htFeas, hGe⟩
        have hTight : Φ (w t) ≤ θ s := hOptCut t htFeas htGap s hts hEq
        exact hs ⟨hEq.symm ▸ htFeas, hEq.symm ▸ hTight⟩
      · exact hFeasCut t htFeas s hts hEq
  have hWFin : W.Finite := (finite_isBinaryVec ι).subset hW
  have hNontermFin : nonterm.Finite := hWFin.of_injOn (fun t _ ↦ hwMem t) hInj
  have hNcard : nonterm.ncard ≤ W.ncard :=
    Set.ncard_le_ncard_of_injOn w (fun t _ ↦ hwMem t) hInj hWFin
  have hWCard : W.ncard ≤ 2 ^ Fintype.card ι :=
    le_trans (Set.ncard_le_ncard hW (finite_isBinaryVec ι)) (ncard_isBinaryVec_le ι)
  have hOpt : ∀ T, w T ∈ W_feas → Φ (w T) ≤ θ T →
      IsMinOn (fun x ↦ c x + Φ x) W_feas (w T) := by
    intro T _ hPhiLe x hx
    exact le_trans (add_le_add_right hPhiLe (c (w T))) (hMasterMin T x hx)
  have hEx : ∃ T ≤ W.ncard, w T ∈ W_feas ∧ Φ (w T) ≤ θ T ∧
      IsMinOn (fun x ↦ c x + Φ x) W_feas (w T) := by
    by_contra hNo
    push Not at hNo
    have hSub : (Finset.range (W.ncard + 1) : Set ℕ) ⊆ nonterm := by
      intro t ht
      have htLe : t ≤ W.ncard := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp ht))
      intro ⟨hFeas, hLe⟩
      exact hNo t htLe hFeas hLe (hOpt t hFeas hLe)
    have hCardLe : (Finset.range (W.ncard + 1) : Set ℕ).ncard ≤ nonterm.ncard :=
      Set.ncard_le_ncard hSub hNontermFin
    rw [Set.ncard_coe_finset, Finset.card_range] at hCardLe
    omega
  exact ⟨hInj, hNontermFin, hNcard, hWCard, hEx, hOpt⟩

end FiniteBinaryConvergence

/-! ### 4. Finite extreme points of polyhedra and abstract cutting-plane termination -/

section PolyhedralExtremeAndCuttingPlane

/-- Every half-space polyhedron `A.halfspacePolyhedron b` defined by finitely many linear
inequalities in `n → ℝ` has finitely many extreme points, proved by injecting extreme points into
their active constraint subsets `Set m`. -/
theorem finite_extremePoints_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (Set.extremePoints ℝ (A.halfspacePolyhedron b)).Finite := by
  let active : (n → ℝ) → Set m := fun x ↦ {i : m | A.mulVec x i = b i}
  have hInj : Set.InjOn active (Set.extremePoints ℝ (A.halfspacePolyhedron b)) := by
    intro x hx y hy hAct
    have hxProp := (Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hx).2
    have hDiffZero : x - y = 0 := by
      refine hxProp (x - y) fun i hi ↦ ?_
      have hiY : A.mulVec y i = b i := by
        have hMem : i ∈ active x := hi
        rw [hAct] at hMem
        exact hMem
      rw [Matrix.mulVec_sub, Pi.sub_apply, hi, hiY, sub_self]
    exact sub_eq_zero.mp hDiffZero
  exact (Set.toFinite _).of_injOn (fun _ _ ↦ Set.mem_univ _) hInj

/-- Any finite union of extreme-point sets of half-space polyhedra is finite. -/
theorem finite_extremePoints_iUnion_halfspacePolyhedron {κ n : Type*} {m : κ → Type*}
    [Finite κ] [∀ k, Finite (m k)] [Fintype n]
    (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) :
    (⋃ k : κ, Set.extremePoints ℝ ((A k).halfspacePolyhedron (b k))).Finite :=
  Set.finite_iUnion fun k ↦ finite_extremePoints_halfspacePolyhedron (A k) (b k)

/-- Abstract finite cutting-plane termination: over any finite pool of candidate cuts `C : Set γ`,
if a sequence `(x t, θ t, c t)` satisfies `eval (c s) (x t) ≤ θ t` for every prior non-terminated
step `s < t` and `c t ∈ C ∧ θ t < eval (c t) (x t)` whenever step `t` has not terminated, then
active cut indices on non-terminated steps are pairwise distinct, bounding the number of
non-terminated steps by `C.ncard` and certifying termination by step `C.ncard`. -/
theorem cuttingPlane_finite_termination {X γ : Type*} {C : Set γ} (hC : C.Finite)
    (eval : γ → X → ℝ) (x : ℕ → X) (θ : ℕ → ℝ) (c : ℕ → γ) (done : ℕ → Prop)
    (hCut : ∀ s t, s < t → ¬ done s → eval (c s) (x t) ≤ θ t)
    (hStep : ∀ t, ¬ done t → c t ∈ C ∧ θ t < eval (c t) (x t)) :
    let nonterm : Set ℕ := {t | ¬ done t}
    Set.InjOn c nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ C.ncard ∧
      ∃ T ≤ C.ncard, done T := by
  intro nonterm
  have hInj : Set.InjOn c nonterm := by
    intro s hs t ht hEq
    rcases lt_trichotomy s t with hst | rfl | hts
    · exfalso
      have hLe : eval (c s) (x t) ≤ θ t := hCut s t hst hs
      have hLt : θ t < eval (c t) (x t) := (hStep t ht).2
      rw [hEq] at hLe
      linarith
    · rfl
    · exfalso
      have hLe : eval (c t) (x s) ≤ θ s := hCut t s hts ht
      have hLt : θ s < eval (c s) (x s) := (hStep s hs).2
      rw [hEq] at hLt
      linarith
  have hFin : nonterm.Finite := hC.of_injOn (fun t ht ↦ (hStep t ht).1) hInj
  have hNcard : nonterm.ncard ≤ C.ncard :=
    Set.ncard_le_ncard_of_injOn c (fun t ht ↦ (hStep t ht).1) hInj hC
  have hEx : ∃ T ≤ C.ncard, done T := by
    by_contra hNo
    push Not at hNo
    have hSub : (Finset.range (C.ncard + 1) : Set ℕ) ⊆ nonterm := by
      intro t ht
      exact hNo t (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp ht)))
    have hCardLe : (Finset.range (C.ncard + 1) : Set ℕ).ncard ≤ nonterm.ncard :=
      Set.ncard_le_ncard hSub hFin
    rw [Set.ncard_coe_finset, Finset.card_range] at hCardLe
    omega
  exact ⟨hInj, hFin, hNcard, hEx⟩

end PolyhedralExtremeAndCuttingPlane

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative non-vacuity witnesses on `Fin 2 → ℝ` for
`one_le_binaryHammingDist_iff`. -/
theorem exists_nontrivial_one_le_binaryHammingDist_pos_neg :
    (∃ w₀ w : Fin 2 → ℝ, IsBinaryVec w₀ ∧ IsBinaryVec w ∧ w ≠ w₀ ∧
      1 ≤ binaryHammingDist w₀ w) ∧
    (∃ w₀ w : Fin 2 → ℝ, IsBinaryVec w₀ ∧ IsBinaryVec w ∧ ¬ (w ≠ w₀) ∧
      ¬ (1 ≤ binaryHammingDist w₀ w)) := by
  let w₀ : Fin 2 → ℝ := ![0, 1]
  let w₁ : Fin 2 → ℝ := ![1, 1]
  have hw₀ : IsBinaryVec w₀ := fun i ↦ by fin_cases i <;> simp [w₀]
  have hw₁ : IsBinaryVec w₁ := fun i ↦ by fin_cases i <;> simp [w₁]
  have hNe : w₁ ≠ w₀ := by
    intro hEq
    have h0 := congrFun hEq 0
    norm_num [w₀, w₁] at h0
  refine ⟨⟨w₀, w₁, hw₀, hw₁, hNe, (one_le_binaryHammingDist_iff hw₀ hw₁).mpr hNe⟩,
    ⟨w₀, w₀, hw₀, hw₀, not_not.mpr rfl, ?_⟩⟩
  rw [binaryHammingDist_self_of_isBinaryVec hw₀]
  norm_num

/-- Positive and negative non-vacuity witnesses on `Fin 2 → ℝ` for
`one_le_binaryUpperExclusionSum_iff`. -/
theorem exists_nontrivial_one_le_binaryUpperExclusionSum_pos_neg :
    (∃ w₀ w : Fin 2 → ℝ, IsBinaryVec w₀ ∧ IsBinaryVec w ∧ ¬ (w₀ ≤ w) ∧
      1 ≤ binaryUpperExclusionSum w₀ w) ∧
    (∃ w₀ w : Fin 2 → ℝ, IsBinaryVec w₀ ∧ IsBinaryVec w ∧ w₀ ≤ w ∧
      ¬ (1 ≤ binaryUpperExclusionSum w₀ w)) := by
  let w₀ : Fin 2 → ℝ := ![1, 0]
  let wLo : Fin 2 → ℝ := ![0, 0]
  let wHi : Fin 2 → ℝ := ![1, 1]
  have hw₀ : IsBinaryVec w₀ := fun i ↦ by fin_cases i <;> simp [w₀]
  have hwLo : IsBinaryVec wLo := fun i ↦ by fin_cases i <;> simp [wLo]
  have hwHi : IsBinaryVec wHi := fun i ↦ by fin_cases i <;> simp [wHi]
  have hNotLe : ¬ (w₀ ≤ wLo) := fun hLe ↦ by
    have h0 : w₀ 0 ≤ wLo 0 := hLe 0
    norm_num [w₀, wLo] at h0
  have hLe : w₀ ≤ wHi := fun i ↦ by fin_cases i <;> norm_num [w₀, wHi]
  refine ⟨⟨w₀, wLo, hw₀, hwLo, hNotLe, (one_le_binaryUpperExclusionSum_iff hw₀ hwLo).mpr hNotLe⟩,
    ⟨w₀, wHi, hw₀, hwHi, hLe, ?_⟩⟩
  rw [one_le_binaryUpperExclusionSum_iff hw₀ hwHi]
  exact not_not.mpr hLe

/-- Concrete strict-dominance witness on `Fin 2 → ℝ`: at `w₀ = (1, 1)` and `w = (1, 0) ≤ w₀`,
with `Φ₀ = 5` and `L = 1`, the monotone optimality cut strictly dominates the Laporte–Louveaux
integer L-shaped optimality cut (`1 < 5`). -/
theorem exists_nontrivial_integerOptimalityCut_lt_monotoneOptimalityCut :
    ∃ (w₀ w : Fin 2 → ℝ) (Φ₀ L : ℝ),
      IsBinaryVec w₀ ∧ IsBinaryVec w ∧ w ≤ w₀ ∧ w ≠ w₀ ∧ L < Φ₀ ∧
      integerOptimalityCut w₀ Φ₀ L w < monotoneOptimalityCut w₀ Φ₀ L w := by
  let w₀ : Fin 2 → ℝ := ![1, 1]
  let w : Fin 2 → ℝ := ![1, 0]
  have hw₀ : IsBinaryVec w₀ := fun i ↦ by fin_cases i <;> simp [w₀]
  have hw : IsBinaryVec w := fun i ↦ by fin_cases i <;> simp [w]
  have hLe : w ≤ w₀ := fun i ↦ by fin_cases i <;> norm_num [w₀, w]
  have hNe : w ≠ w₀ := fun hEq ↦ by
    have h1 := congrFun hEq 1
    norm_num [w₀, w] at h1
  have hHam : binaryHammingDist w₀ w = 1 := by
    rw [binaryHammingDist_apply, Fin.sum_univ_two]
    norm_num [w₀, w]
  have hLow : binaryLowerExclusionSum w₀ w = 0 := by
    rw [binaryLowerExclusionSum_apply, Fin.sum_univ_two]
    norm_num [w₀, w]
  refine ⟨w₀, w, 5, 1, hw₀, hw, hLe, hNe, by norm_num, ?_⟩
  rw [integerOptimalityCut_apply, monotoneOptimalityCut_apply, hHam, hLow]
  norm_num

/-- Concrete 2D polyhedron `extremePoints` witness on `Fin 2 → ℝ`: for the orthant cone
`{x | x 0 ≤ 1 ∧ x 1 ≤ 1}`, `(1, 1)` is an extreme point, `(0, 1)` is feasible but not an extreme
point, and the extreme-point set is finite. -/
theorem exists_nontrivial_extremePoints_halfspacePolyhedron :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x y : Fin 2 → ℝ),
      x ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b) ∧
      y ∈ A.halfspacePolyhedron b ∧
      y ∉ Set.extremePoints ℝ (A.halfspacePolyhedron b) ∧
      (Set.extremePoints ℝ (A.halfspacePolyhedron b)).Finite := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let b : Fin 2 → ℝ := ![1, 1]
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![0, 1]
  have hMul (z : Fin 2 → ℝ) : A.mulVec z = z := by
    ext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
  have hxMem : x ∈ A.halfspacePolyhedron b := by
    rw [Matrix.mem_halfspacePolyhedron_iff, hMul x]
  have hyMem : y ∈ A.halfspacePolyhedron b := by
    rw [Matrix.mem_halfspacePolyhedron_iff, hMul y]
    intro i
    fin_cases i <;> norm_num [y, b]
  have hxExt : x ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b) := by
    rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff]
    refine ⟨hxMem, fun w hw ↦ ?_⟩
    ext i
    have hActive : A.mulVec x i = b i := by rw [hMul x]
    have hwActive := hw i hActive
    simpa [hMul w] using hwActive
  have hyNotExt : y ∉ Set.extremePoints ℝ (A.halfspacePolyhedron b) := by
    rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff]
    rintro ⟨_, hw⟩
    let d : Fin 2 → ℝ := ![1, 0]
    have hdZero : d = 0 := hw d fun i hi ↦ by
      change A.mulVec y i = b i at hi
      rw [hMul y] at hi
      fin_cases i
      · norm_num [y, b] at hi
      · change A.mulVec d 1 = 0
        rw [hMul d]
        rfl
    have h0 := congrFun hdZero 0
    norm_num [d] at h0
  exact ⟨A, b, x, y, hxExt, hyMem, hyNotExt, finite_extremePoints_halfspacePolyhedron A b⟩

end Witnesses

end Optimization
