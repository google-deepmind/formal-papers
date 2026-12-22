module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Big-$M$ Linearizations of Interval Partition Overlap Fractions

Exact interval overlap lengths, overlap fractions across a monotone partition
`B : Fin (F + 1) → ℝ`, and Big-$M$ mixed-integer linear programming (MILP) formulations over `ℝ`.

## Main declarations

- **Exact interval overlap length and fraction**: `Optimization.exactOverlapLen`,
  `Optimization.exactOverlapFraction`, `Optimization.exactOverlapLen_nonneg`,
  `Optimization.exactOverlapLen_comm`, `Optimization.exactOverlapLen_le_sub`,
  `Optimization.exactOverlapLen_eq_zero_of_le_left`,
  `Optimization.exactOverlapLen_eq_zero_of_le_right`,
  `Optimization.exactOverlapLen_eq_sub_of_subset`, `Optimization.exactOverlapLen_eq_sub_max_min`,
  `Optimization.sum_exactOverlapLen_partition`, `Optimization.exactOverlapFraction_nonneg`,
  `Optimization.exactOverlapFraction_le_one`, `Optimization.sum_exactOverlapFraction_partition`.
- **Big-$M$ MILP interval-partition overlap linearization**:
  `Optimization.SatisfiesIntervalOverlapBigM`,
  `Optimization.SatisfiesIntervalOverlapBigM.mono_bigM`,
  `Optimization.SatisfiesIntervalOverlapBigM.mul_le_exactOverlapLen`,
  `Optimization.SatisfiesIntervalOverlapBigM.le_exactOverlapFraction`,
  `Optimization.eq_exactOverlapFraction_of_core`,
  `Optimization.SatisfiesIntervalOverlapBigM.eq_exactOverlapFraction`,
  `Optimization.SatisfiesIntervalOverlapBigM.phi_eq_one_of_overlap_pos`,
  `Optimization.SatisfiesIntervalOverlapBigM.phi_eq_zero_of_disjoint`,
  `Optimization.satisfiesIntervalOverlapBigM_canonical`,
  `Optimization.exists_satisfiesIntervalOverlapBigM`.
- **Non-vacuity and sharpness witnesses**: nontrivial `Fin 2` and `Fin 3` feasibility witnesses,
  boundary non-uniqueness of the binary activation vector `φ`, and sharpness counterexamples for
  dropping `ρ f ≤ φ f`, binary integrality `IsBinary (φ f)` (LP relaxation gap), the frame upper
  bound, the unit-sum conservation constraint, the Big-$M$ upper bound `B (Fin.last F) ≤ M`, and
  the nonnegativity lower bound `0 ≤ B 0`.

## References

* Oliver Rise Thomsen, Magnus Vilhelm Barrett Levinsen, Dario Pacino, Line Blander Reinhardt,
  *RoRo stowage planning: a systematic study of mathematical formulations*, arXiv:2610.36879
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Exact overlap length and fraction on real intervals -/

section ExactOverlap

/-- Exact overlap length `max 0 (min b d - max a c)` between real intervals `[a, b]` and
`[c, d]`. -/
noncomputable def exactOverlapLen (a b c d : ℝ) : ℝ :=
  max 0 (min b d - max a c)

lemma exactOverlapLen_def (a b c d : ℝ) :
    exactOverlapLen a b c d = max 0 (min b d - max a c) := rfl

/-- Exact overlap length is always nonnegative. -/
theorem exactOverlapLen_nonneg (a b c d : ℝ) : 0 ≤ exactOverlapLen a b c d :=
  le_max_left 0 _

/-- Exact overlap length is symmetric in the two intervals `[a, b]` and `[c, d]`. -/
theorem exactOverlapLen_comm (a b c d : ℝ) :
    exactOverlapLen a b c d = exactOverlapLen c d a b := by
  rw [exactOverlapLen_def, exactOverlapLen_def, min_comm, max_comm a c]

@[simp, grind =]
lemma exactOverlapLen_eq_zero_iff (a b c d : ℝ) :
    exactOverlapLen a b c d = 0 ↔ min b d ≤ max a c := by
  rw [exactOverlapLen_def, max_eq_left_iff, sub_nonpos]

@[simp, grind =]
lemma exactOverlapLen_pos_iff (a b c d : ℝ) :
    0 < exactOverlapLen a b c d ↔ max a c < min b d := by
  rw [exactOverlapLen_def, lt_max_iff]
  simp [sub_pos]

@[simp, grind =]
lemma exactOverlapLen_self (a b : ℝ) :
    exactOverlapLen a b a b = max 0 (b - a) := by
  rw [exactOverlapLen_def, min_self, max_self]

/-- The overlap length of `[a, b]` with any `[c, d]` is at most `b - a` whenever `a ≤ b`. -/
theorem exactOverlapLen_le_sub {a b : ℝ} (hab : a ≤ b) (c d : ℝ) :
    exactOverlapLen a b c d ≤ b - a := by
  rw [exactOverlapLen_def]
  exact max_le (sub_nonneg.mpr hab) (sub_le_sub (min_le_left b d) (le_max_left a c))

/-- The overlap length of `[a, b]` with `[c, d]` is at most `d - c` whenever `c ≤ d`. -/
theorem exactOverlapLen_le_right_sub {c d : ℝ} (hcd : c ≤ d) (a b : ℝ) :
    exactOverlapLen a b c d ≤ d - c := by
  rw [exactOverlapLen_comm]
  exact exactOverlapLen_le_sub hcd a b

/-- If `b ≤ c`, then `[a, b]` lies to the left of `[c, d]` and their overlap length is `0`. -/
theorem exactOverlapLen_eq_zero_of_le_left {a b c d : ℝ} (h : b ≤ c) :
    exactOverlapLen a b c d = 0 :=
  (exactOverlapLen_eq_zero_iff a b c d).mpr ((min_le_left b d).trans (h.trans (le_max_right a c)))

/-- If `d ≤ a`, then `[c, d]` lies to the left of `[a, b]` and their overlap length is `0`. -/
theorem exactOverlapLen_eq_zero_of_le_right {a b c d : ℝ} (h : d ≤ a) :
    exactOverlapLen a b c d = 0 :=
  (exactOverlapLen_eq_zero_iff a b c d).mpr ((min_le_right b d).trans (h.trans (le_max_left a c)))

/-- If `b ≤ a`, the interval `[a, b]` is degenerate/empty and has overlap length `0`. -/
theorem exactOverlapLen_eq_zero_of_empty_left {a b : ℝ} (h : b ≤ a) (c d : ℝ) :
    exactOverlapLen a b c d = 0 :=
  (exactOverlapLen_eq_zero_iff a b c d).mpr ((min_le_left b d).trans (h.trans (le_max_left a c)))

/-- If `d ≤ c`, the interval `[c, d]` is degenerate/empty and has overlap length `0`. -/
theorem exactOverlapLen_eq_zero_of_empty_right {c d : ℝ} (h : d ≤ c) (a b : ℝ) :
    exactOverlapLen a b c d = 0 := by
  rw [exactOverlapLen_comm]
  exact exactOverlapLen_eq_zero_of_empty_left h a b

/-- If `a ≤ b` and `[a, b] ⊆ [c, d]` (i.e. `c ≤ a` and `b ≤ d`), the overlap length is `b - a`. -/
theorem exactOverlapLen_eq_sub_of_subset {a b c d : ℝ}
    (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) :
    exactOverlapLen a b c d = b - a := by
  rw [exactOverlapLen_def, min_eq_left hbd, max_eq_left hca, max_eq_right (sub_nonneg.mpr hab)]

/-- If `c ≤ d` and `[c, d] ⊆ [a, b]` (i.e. `a ≤ c` and `d ≤ b`), the overlap length is `d - c`. -/
theorem exactOverlapLen_eq_right_sub_of_subset {a b c d : ℝ}
    (hcd : c ≤ d) (hac : a ≤ c) (hdb : d ≤ b) :
    exactOverlapLen a b c d = d - c := by
  rw [exactOverlapLen_comm]
  exact exactOverlapLen_eq_sub_of_subset hcd hac hdb

/-- Clamped-difference identity: whenever `a ≤ b` and `c ≤ d`, the overlap length equals the
difference of the clamped endpoints `max a (min b d) - max a (min b c)`. -/
theorem exactOverlapLen_eq_sub_max_min {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    exactOverlapLen a b c d = max a (min b d) - max a (min b c) := by
  rcases le_or_gt d a with hda | had
  · have hca : c ≤ a := hcd.trans hda
    rw [exactOverlapLen_eq_zero_of_le_right hda,
      min_eq_right (hda.trans hab), max_eq_left hda,
      min_eq_right (hca.trans hab), max_eq_left hca, sub_self]
  · rcases le_or_gt b c with hbc | hcb
    · have hbd : b ≤ d := hbc.trans hcd
      rw [exactOverlapLen_eq_zero_of_le_left hbc,
        min_eq_left hbd, min_eq_left hbc, sub_self]
    · have h1 : a ≤ min b d := le_min hab had.le
      have h2 : min b c = c := min_eq_right hcb.le
      have h3 : max a c ≤ min b d := max_le h1 (le_min hcb.le hcd)
      rw [exactOverlapLen_def, max_eq_right (sub_nonneg.mpr h3), max_eq_right h1, h2]

private lemma fin_sum_sub_castSucc {F : ℕ} (g : Fin (F + 1) → ℝ) :
    ∑ f : Fin F, (g f.succ - g f.castSucc) = g (Fin.last F) - g 0 := by
  induction F with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun k ↦ g k.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero, Fin.succ_last] at hih ⊢
    linarith

/-- Partition conservation for overlap lengths: if `B : Fin (F + 1) → ℝ` is monotone with
`B 0 ≤ a ≤ b ≤ B (Fin.last F)`, then the exact overlap lengths of `[a, b]` across the partition
cells `[B f.castSucc, B f.succ]` sum to `b - a`. -/
theorem sum_exactOverlapLen_partition {F : ℕ} {a b : ℝ} {B : Fin (F + 1) → ℝ}
    (hB : Monotone B) (hB0 : B 0 ≤ a) (hab : a ≤ b) (hBF : b ≤ B (Fin.last F)) :
    ∑ f : Fin F, exactOverlapLen a b (B f.castSucc) (B f.succ) = b - a := by
  have hterm : ∀ f : Fin F, exactOverlapLen a b (B f.castSucc) (B f.succ) =
      max a (min b (B f.succ)) - max a (min b (B f.castSucc)) := fun f ↦
    exactOverlapLen_eq_sub_max_min hab (hB (Fin.castSucc_le_succ f))
  simp_rw [hterm]
  rw [fin_sum_sub_castSucc (fun k ↦ max a (min b (B k))),
    min_eq_left hBF, max_eq_right hab,
    min_eq_right (hB0.trans hab), max_eq_left hB0]

/-- Fraction of `[a, b]` overlapping `[c, d]`, defined as `exactOverlapLen a b c d / (b - a)`.
Intended for `a < b`. -/
noncomputable def exactOverlapFraction (a b c d : ℝ) : ℝ :=
  exactOverlapLen a b c d / (b - a)

lemma exactOverlapFraction_def (a b c d : ℝ) :
    exactOverlapFraction a b c d = exactOverlapLen a b c d / (b - a) := rfl

/-- For `a < b`, the overlap fraction is nonnegative. -/
theorem exactOverlapFraction_nonneg {a b : ℝ} (hab : a < b) (c d : ℝ) :
    0 ≤ exactOverlapFraction a b c d :=
  div_nonneg (exactOverlapLen_nonneg a b c d) (sub_nonneg.mpr hab.le)

/-- For `a < b`, the overlap fraction is at most `1`. -/
theorem exactOverlapFraction_le_one {a b : ℝ} (hab : a < b) (c d : ℝ) :
    exactOverlapFraction a b c d ≤ 1 :=
  (div_le_one (sub_pos.mpr hab)).mpr (exactOverlapLen_le_sub hab.le c d)

/-- For `a < b`, the overlap fraction lies in `[0, 1]`. -/
theorem exactOverlapFraction_mem_Icc {a b : ℝ} (hab : a < b) (c d : ℝ) :
    exactOverlapFraction a b c d ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨exactOverlapFraction_nonneg hab c d, exactOverlapFraction_le_one hab c d⟩

/-- Multiplying the overlap fraction by `b - a` recovers the overlap length whenever `a < b`. -/
theorem mul_exactOverlapFraction {a b : ℝ} (hab : a < b) (c d : ℝ) :
    (b - a) * exactOverlapFraction a b c d = exactOverlapLen a b c d := by
  rw [exactOverlapFraction_def, mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]

/-- For `a < b`, the overlap fraction vanishes if and only if `min b d ≤ max a c`. -/
theorem exactOverlapFraction_eq_zero_iff {a b : ℝ} (hab : a < b) (c d : ℝ) :
    exactOverlapFraction a b c d = 0 ↔ min b d ≤ max a c := by
  rw [exactOverlapFraction_def, div_eq_zero_iff, exactOverlapLen_eq_zero_iff]
  exact or_iff_left (sub_ne_zero.mpr hab.ne')

/-- For `a < b`, the overlap fraction is strictly positive if and only if `max a c < min b d`. -/
theorem exactOverlapFraction_pos_iff {a b : ℝ} (hab : a < b) (c d : ℝ) :
    0 < exactOverlapFraction a b c d ↔ max a c < min b d := by
  rw [exactOverlapFraction_def, div_pos_iff_of_pos_right (sub_pos.mpr hab),
    exactOverlapLen_pos_iff]

/-- If `b ≤ c`, the overlap fraction is `0`. -/
theorem exactOverlapFraction_eq_zero_of_le_left {a b c d : ℝ} (h : b ≤ c) :
    exactOverlapFraction a b c d = 0 := by
  rw [exactOverlapFraction_def, exactOverlapLen_eq_zero_of_le_left h, zero_div]

/-- If `d ≤ a`, the overlap fraction is `0`. -/
theorem exactOverlapFraction_eq_zero_of_le_right {a b c d : ℝ} (h : d ≤ a) :
    exactOverlapFraction a b c d = 0 := by
  rw [exactOverlapFraction_def, exactOverlapLen_eq_zero_of_le_right h, zero_div]

/-- If `a < b` and `[a, b] ⊆ [c, d]`, the overlap fraction equals `1`. -/
theorem exactOverlapFraction_eq_one_of_subset {a b c d : ℝ}
    (hab : a < b) (hca : c ≤ a) (hbd : b ≤ d) :
    exactOverlapFraction a b c d = 1 := by
  rw [exactOverlapFraction_def, exactOverlapLen_eq_sub_of_subset hab.le hca hbd,
    div_self (sub_ne_zero.mpr hab.ne')]

/-- Partition conservation for overlap fractions: if `B : Fin (F + 1) → ℝ` is monotone with
`B 0 ≤ a < b ≤ B (Fin.last F)`, then the exact overlap fractions of `[a, b]` across the partition
cells `[B f.castSucc, B f.succ]` sum to `1`. -/
theorem sum_exactOverlapFraction_partition {F : ℕ} {a b : ℝ} {B : Fin (F + 1) → ℝ}
    (hB : Monotone B) (hB0 : B 0 ≤ a) (hab : a < b) (hBF : b ≤ B (Fin.last F)) :
    ∑ f : Fin F, exactOverlapFraction a b (B f.castSucc) (B f.succ) = 1 := by
  simp_rw [exactOverlapFraction_def]
  rw [← Finset.sum_div, sum_exactOverlapLen_partition hB hB0 hab.le hBF,
    div_self (sub_ne_zero.mpr hab.ne')]

end ExactOverlap

/-! ### Big-$M$ MILP linearization of interval-partition overlap fractions -/

section IntervalOverlapBigM

/-- Big-$M$ MILP linearization of the overlap fractions `ρ f` of an interval `[a, b]` across the
cells `[B f.castSucc, B f.succ]` of a partition `B : Fin (F + 1) → ℝ`, using binary activation
indicators `φ f ∈ {0, 1}` and overlap start points `r f ≥ 0`. -/
def SatisfiesIntervalOverlapBigM {F : ℕ} (a b : ℝ) (B : Fin (F + 1) → ℝ) (M : ℝ)
    (φ r ρ : Fin F → ℝ) : Prop :=
  (∀ f : Fin F, IsBinary (φ f) ∧ 0 ≤ r f ∧ 0 ≤ ρ f ∧
    B f.castSucc * φ f ≤ r f ∧ a - M * (1 - φ f) ≤ r f ∧
    r f + (b - a) * ρ f ≤ B f.succ + M * (1 - φ f) ∧
    r f + (b - a) * ρ f ≤ b + M * (1 - φ f) ∧
    r f ≤ M * φ f ∧ ρ f ≤ φ f) ∧
  ∑ f : Fin F, ρ f = 1

lemma satisfiesIntervalOverlapBigM_def {F : ℕ} (a b : ℝ) (B : Fin (F + 1) → ℝ) (M : ℝ)
    (φ r ρ : Fin F → ℝ) :
    SatisfiesIntervalOverlapBigM a b B M φ r ρ =
      ((∀ f : Fin F, IsBinary (φ f) ∧ 0 ≤ r f ∧ 0 ≤ ρ f ∧
        B f.castSucc * φ f ≤ r f ∧ a - M * (1 - φ f) ≤ r f ∧
        r f + (b - a) * ρ f ≤ B f.succ + M * (1 - φ f) ∧
        r f + (b - a) * ρ f ≤ b + M * (1 - φ f) ∧
        r f ≤ M * φ f ∧ ρ f ≤ φ f) ∧
      ∑ f : Fin F, ρ f = 1) := rfl

@[simp, grind =]
lemma satisfiesIntervalOverlapBigM_iff {F : ℕ} (a b : ℝ) (B : Fin (F + 1) → ℝ) (M : ℝ)
    (φ r ρ : Fin F → ℝ) :
    SatisfiesIntervalOverlapBigM a b B M φ r ρ ↔
      (∀ f : Fin F, IsBinary (φ f) ∧ 0 ≤ r f ∧ 0 ≤ ρ f ∧
        B f.castSucc * φ f ≤ r f ∧ a - M * (1 - φ f) ≤ r f ∧
        r f + (b - a) * ρ f ≤ B f.succ + M * (1 - φ f) ∧
        r f + (b - a) * ρ f ≤ b + M * (1 - φ f) ∧
        r f ≤ M * φ f ∧ ρ f ≤ φ f) ∧
      ∑ f : Fin F, ρ f = 1 := Iff.rfl

/-- Increasing the Big-$M$ constant preserves `SatisfiesIntervalOverlapBigM`. -/
theorem SatisfiesIntervalOverlapBigM.mono_bigM {F : ℕ} {a b M M' : ℝ} {B : Fin (F + 1) → ℝ}
    {φ r ρ : Fin F → ℝ} (h : SatisfiesIntervalOverlapBigM a b B M φ r ρ) (hM : M ≤ M') :
    SatisfiesIntervalOverlapBigM a b B M' φ r ρ := by
  refine ⟨fun f ↦ ?_, h.2⟩
  obtain ⟨hbin, hr0, hρ0, hBr, har, hBsucc, hb, hrM, hρφ⟩ := h.1 f
  have h1 : M * (1 - φ f) ≤ M' * (1 - φ f) :=
    mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hbin.le_one)
  have h2 : M * φ f ≤ M' * φ f := mul_le_mul_of_nonneg_right hM hbin.nonneg
  exact ⟨hbin, hr0, hρ0, hBr, by linarith, by linarith, by linarith, hrM.trans h2, hρφ⟩

/-- On any inactive cell (`φ f = 0`), both the overlap start `r f` and fraction `ρ f` vanish. -/
theorem SatisfiesIntervalOverlapBigM.eq_zero_of_phi_eq_zero {F : ℕ} {a b M : ℝ}
    {B : Fin (F + 1) → ℝ} {φ r ρ : Fin F → ℝ}
    (h : SatisfiesIntervalOverlapBigM a b B M φ r ρ) {f : Fin F} (hφ : φ f = 0) :
    r f = 0 ∧ ρ f = 0 := by
  obtain ⟨_, hr0, hρ0, _, _, _, _, hrM, hρφ⟩ := h.1 f
  rw [hφ, mul_zero] at hrM
  rw [hφ] at hρφ
  exact ⟨le_antisymm hrM hr0, le_antisymm hρφ hρ0⟩

private lemma core_mul_le_exactOverlapLen {a b c d M φ r ρ : ℝ}
    (hab : a ≤ b) (hbin : IsBinary φ) (hcr : c * φ ≤ r) (har : a - M * (1 - φ) ≤ r)
    (hd : r + (b - a) * ρ ≤ d + M * (1 - φ)) (hb : r + (b - a) * ρ ≤ b + M * (1 - φ))
    (hρφ : ρ ≤ φ) :
    (b - a) * ρ ≤ exactOverlapLen a b c d := by
  rcases hbin with rfl | rfl
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hρφ).trans
      (exactOverlapLen_nonneg a b c d)
  · simp only [mul_one, sub_self, mul_zero, sub_zero, add_zero] at hcr har hd hb
    have hlo : max a c ≤ r := max_le har hcr
    have hhi : r + (b - a) * ρ ≤ min b d := le_min hb hd
    rw [exactOverlapLen_def]
    exact le_trans (by linarith) (le_max_right 0 _)

/-- Pointwise length upper bound: under `a ≤ b`, every feasible Big-$M$ tuple satisfies
`(b - a) * ρ f ≤ exactOverlapLen a b (B f.castSucc) (B f.succ)`. -/
theorem SatisfiesIntervalOverlapBigM.mul_le_exactOverlapLen {F : ℕ} {a b M : ℝ}
    {B : Fin (F + 1) → ℝ} {φ r ρ : Fin F → ℝ}
    (hab : a ≤ b) (h : SatisfiesIntervalOverlapBigM a b B M φ r ρ) (f : Fin F) :
    (b - a) * ρ f ≤ exactOverlapLen a b (B f.castSucc) (B f.succ) := by
  obtain ⟨hbin, _, _, hBr, har, hBsucc, hb, _, hρφ⟩ := h.1 f
  exact core_mul_le_exactOverlapLen hab hbin hBr har hBsucc hb hρφ

/-- Pointwise fraction upper bound: under `a < b`, every feasible Big-$M$ tuple satisfies
`ρ f ≤ exactOverlapFraction a b (B f.castSucc) (B f.succ)`. -/
theorem SatisfiesIntervalOverlapBigM.le_exactOverlapFraction {F : ℕ} {a b M : ℝ}
    {B : Fin (F + 1) → ℝ} {φ r ρ : Fin F → ℝ}
    (hab : a < b) (h : SatisfiesIntervalOverlapBigM a b B M φ r ρ) (f : Fin F) :
    ρ f ≤ exactOverlapFraction a b (B f.castSucc) (B f.succ) := by
  rw [exactOverlapFraction_def, le_div_iff₀' (sub_pos.mpr hab)]
  exact h.mul_le_exactOverlapLen hab.le f

/-- Core soundness theorem (redundancy of `0 ≤ r f`, `0 ≤ ρ f`, and `r f ≤ M * φ f` for fraction
identification): assuming only binary `φ`, the four endpoint Big-$M$ inequalities, `ρ f ≤ φ f`,
and `∑ f, ρ f = 1` over a covering monotone partition `B 0 ≤ a < b ≤ B (Fin.last F)`, every
fraction `ρ f` must equal `exactOverlapFraction a b (B f.castSucc) (B f.succ)` (and is therefore
automatically nonnegative). -/
theorem eq_exactOverlapFraction_of_core {F : ℕ} {a b M : ℝ} {B : Fin (F + 1) → ℝ}
    {φ r ρ : Fin F → ℝ} (hab : a < b) (hB : Monotone B) (hB0 : B 0 ≤ a)
    (hBF : b ≤ B (Fin.last F))
    (hcore : ∀ f : Fin F, IsBinary (φ f) ∧ B f.castSucc * φ f ≤ r f ∧
      a - M * (1 - φ f) ≤ r f ∧ r f + (b - a) * ρ f ≤ B f.succ + M * (1 - φ f) ∧
      r f + (b - a) * ρ f ≤ b + M * (1 - φ f) ∧ ρ f ≤ φ f)
    (hsum : ∑ f : Fin F, ρ f = 1) (f : Fin F) :
    ρ f = exactOverlapFraction a b (B f.castSucc) (B f.succ) := by
  have hle : ∀ g ∈ Finset.univ, ρ g ≤ exactOverlapFraction a b (B g.castSucc) (B g.succ) := by
    intro g _
    obtain ⟨hbin, hBr, har, hBsucc, hb, hρφ⟩ := hcore g
    rw [exactOverlapFraction_def, le_div_iff₀' (sub_pos.mpr hab)]
    exact core_mul_le_exactOverlapLen hab.le hbin hBr har hBsucc hb hρφ
  have hsum_eq : ∑ g : Fin F, ρ g =
      ∑ g : Fin F, exactOverlapFraction a b (B g.castSucc) (B g.succ) := by
    rw [hsum, sum_exactOverlapFraction_partition hB hB0 hab hBF]
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq f (Finset.mem_univ f)

/-- Soundness / Exact Identification Theorem: if `B : Fin (F + 1) → ℝ` is monotone with
`B 0 ≤ a < b ≤ B (Fin.last F)` and `(φ, r, ρ)` satisfies `SatisfiesIntervalOverlapBigM a b B M`,
then `ρ f = exactOverlapFraction a b (B f.castSucc) (B f.succ)` for every cell `f : Fin F`,
regardless of `M` or the sign of `B 0`. -/
theorem SatisfiesIntervalOverlapBigM.eq_exactOverlapFraction {F : ℕ} {a b M : ℝ}
    {B : Fin (F + 1) → ℝ} {φ r ρ : Fin F → ℝ}
    (hab : a < b) (hB : Monotone B) (hB0 : B 0 ≤ a) (hBF : b ≤ B (Fin.last F))
    (h : SatisfiesIntervalOverlapBigM a b B M φ r ρ) (f : Fin F) :
    ρ f = exactOverlapFraction a b (B f.castSucc) (B f.succ) :=
  eq_exactOverlapFraction_of_core hab hB hB0 hBF
    (fun g ↦ by
      obtain ⟨hbin, _, _, hBr, har, hBsucc, hb, _, hρφ⟩ := h.1 g
      exact ⟨hbin, hBr, har, hBsucc, hb, hρφ⟩)
    h.2 f

/-- Every cell with strictly positive overlap with `[a, b]` must have its indicator active
(`φ f = 1`). -/
theorem SatisfiesIntervalOverlapBigM.phi_eq_one_of_overlap_pos {F : ℕ} {a b M : ℝ}
    {B : Fin (F + 1) → ℝ} {φ r ρ : Fin F → ℝ}
    (hab : a < b) (hB : Monotone B) (hB0 : B 0 ≤ a) (hBF : b ≤ B (Fin.last F))
    (h : SatisfiesIntervalOverlapBigM a b B M φ r ρ) {f : Fin F}
    (hpos : 0 < exactOverlapLen a b (B f.castSucc) (B f.succ)) :
    φ f = 1 := by
  obtain ⟨hbin, _, _, _, _, _, _, _, hρφ⟩ := h.1 f
  have hρpos : 0 < ρ f := by
    rw [h.eq_exactOverlapFraction hab hB hB0 hBF f, exactOverlapFraction_def]
    exact div_pos hpos (sub_pos.mpr hab)
  exact hbin.eq_one_of_ne_zero fun h0 ↦ by linarith

/-- Every cell strictly disjoint from `[a, b]` (`B f.succ < a` or `b < B f.castSucc`) must have
its indicator inactive (`φ f = 0`) whenever `a ≤ b`. -/
theorem SatisfiesIntervalOverlapBigM.phi_eq_zero_of_disjoint {F : ℕ} {a b M : ℝ}
    {B : Fin (F + 1) → ℝ} {φ r ρ : Fin F → ℝ}
    (hab : a ≤ b) (h : SatisfiesIntervalOverlapBigM a b B M φ r ρ) {f : Fin F}
    (hdisj : B f.succ < a ∨ b < B f.castSucc) :
    φ f = 0 := by
  obtain ⟨hbin, _, hρ0, hBr, har, hBsucc, hb, _, _⟩ := h.1 f
  refine hbin.eq_zero_of_ne_one fun h1 ↦ ?_
  rw [h1] at hBr har hBsucc hb
  simp only [mul_one, sub_self, mul_zero, sub_zero, add_zero] at hBr har hBsucc hb
  have hmul : 0 ≤ (b - a) * ρ f := mul_nonneg (sub_nonneg.mpr hab) hρ0
  rcases hdisj with hlt | hlt <;> linarith

/-- Explicit canonical feasibility construction: under `0 ≤ B 0 ≤ a < b ≤ B (Fin.last F) ≤ M`
and `Monotone B`, activating `φ f = 1` on cells of strictly positive overlap with start point
`r f = max a (B f.castSucc)` and fraction `ρ f = exactOverlapFraction a b (B f.castSucc) (B f.succ)`
satisfies `SatisfiesIntervalOverlapBigM a b B M`. -/
theorem satisfiesIntervalOverlapBigM_canonical {F : ℕ} {a b M : ℝ} {B : Fin (F + 1) → ℝ}
    (hab : a < b) (hB : Monotone B) (hB0_nonneg : 0 ≤ B 0)
    (hB0 : B 0 ≤ a) (hBF : b ≤ B (Fin.last F)) (hBM : B (Fin.last F) ≤ M) :
    SatisfiesIntervalOverlapBigM a b B M
      (fun f ↦ if 0 < exactOverlapLen a b (B f.castSucc) (B f.succ) then 1 else 0)
      (fun f ↦ if 0 < exactOverlapLen a b (B f.castSucc) (B f.succ) then max a (B f.castSucc)
        else 0)
      (fun f ↦ exactOverlapFraction a b (B f.castSucc) (B f.succ)) := by
  refine ⟨fun f ↦ ?_, sum_exactOverlapFraction_partition hB hB0 hab hBF⟩
  have hBc_le : B f.castSucc ≤ B (Fin.last F) := hB (Fin.le_last f.castSucc)
  have hBs_nonneg : 0 ≤ B f.succ := hB0_nonneg.trans (hB (Fin.zero_le f.succ))
  have ha_nonneg : 0 ≤ a := hB0_nonneg.trans hB0
  have ha_le_M : a ≤ M := (hab.le.trans hBF).trans hBM
  have hM_nonneg : 0 ≤ M := ha_nonneg.trans ha_le_M
  dsimp only
  split_ifs with hpos
  · have hlt : max a (B f.castSucc) < min b (B f.succ) :=
      (exactOverlapLen_pos_iff a b (B f.castSucc) (B f.succ)).mp hpos
    have hmul : (b - a) * exactOverlapFraction a b (B f.castSucc) (B f.succ) =
        min b (B f.succ) - max a (B f.castSucc) := by
      rw [mul_exactOverlapFraction hab, exactOverlapLen_def,
        max_eq_right (sub_nonneg.mpr hlt.le)]
    refine ⟨isBinary_one, ha_nonneg.trans (le_max_left a _),
      exactOverlapFraction_nonneg hab _ _, ?_, ?_, ?_, ?_, ?_,
      exactOverlapFraction_le_one hab _ _⟩
    · simp only [mul_one]; exact le_max_right a (B f.castSucc)
    · simp only [sub_self, mul_zero, sub_zero]; exact le_max_left a (B f.castSucc)
    · simp only [sub_self, mul_zero, add_zero]
      rw [hmul, add_sub_cancel]; exact min_le_right b (B f.succ)
    · simp only [sub_self, mul_zero, add_zero]
      rw [hmul, add_sub_cancel]; exact min_le_left b (B f.succ)
    · simp only [mul_one]; exact max_le ha_le_M (hBc_le.trans hBM)
  · have hzero : exactOverlapLen a b (B f.castSucc) (B f.succ) = 0 :=
      le_antisymm (not_lt.mp hpos) (exactOverlapLen_nonneg a b _ _)
    have hρ0 : exactOverlapFraction a b (B f.castSucc) (B f.succ) = 0 := by
      rw [exactOverlapFraction_def, hzero, zero_div]
    rw [hρ0]
    refine ⟨isBinary_zero, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, le_rfl⟩
    · simp
    · simp only [sub_zero, mul_one, sub_nonpos]; exact ha_le_M
    · simp only [mul_zero, add_zero, sub_zero, mul_one]; linarith
    · simp only [mul_zero, add_zero, sub_zero, mul_one]; linarith
    · simp

/-- Completeness Theorem: if `B : Fin (F + 1) → ℝ` is monotone with
`0 ≤ B 0 ≤ a < b ≤ B (Fin.last F) ≤ M`, then there exists `(φ, r, ρ)` satisfying
`SatisfiesIntervalOverlapBigM a b B M φ r ρ`. -/
theorem exists_satisfiesIntervalOverlapBigM {F : ℕ} {a b M : ℝ} {B : Fin (F + 1) → ℝ}
    (hab : a < b) (hB : Monotone B) (hB0_nonneg : 0 ≤ B 0)
    (hB0 : B 0 ≤ a) (hBF : b ≤ B (Fin.last F)) (hBM : B (Fin.last F) ≤ M) :
    ∃ φ r ρ : Fin F → ℝ, SatisfiesIntervalOverlapBigM a b B M φ r ρ :=
  ⟨_, _, _, satisfiesIntervalOverlapBigM_canonical hab hB hB0_nonneg hB0 hBF hBM⟩

end IntervalOverlapBigM

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Nontrivial `Fin 2` feasibility witness: `[1 / 2, 2]` across partition `B = ![0, 1, 3]` with
`M = 3` has exact overlap fractions `1 / 3` and `2 / 3`. -/
theorem satisfiesIntervalOverlapBigM_fin2_witness :
    SatisfiesIntervalOverlapBigM (1 / 2) 2 ![0, 1, 3] 3 ![1, 1] ![1 / 2, 1] ![1 / 3, 2 / 3] ∧
      exactOverlapFraction (1 / 2) 2 0 1 = 1 / 3 ∧
      exactOverlapFraction (1 / 2) 2 1 3 = 2 / 3 := by
  refine ⟨⟨fun f ↦ ?_, ?_⟩, ?_, ?_⟩
  · fin_cases f <;> norm_num [isBinary_iff]
  · rw [Fin.sum_univ_two]; norm_num
  · rw [exactOverlapFraction_def, exactOverlapLen_def]; norm_num
  · rw [exactOverlapFraction_def, exactOverlapLen_def]; norm_num

/-- Nontrivial `Fin 3` feasibility, non-uniqueness of `φ` at boundary-touching zero-overlap cells,
and negative satisfaction witness: for `[1, 3]` across `B = ![0, 1, 2, 3]` and `M = 4`, both
`φ = ![0, 1, 1], r = ![0, 1, 2]` and `φ = ![1, 1, 1], r = ![1, 1, 2]` satisfy
`SatisfiesIntervalOverlapBigM` with the unique overlap fractions `ρ = ![0, 1 / 2, 1 / 2]`, while
`(![0, 0, 0], ![0, 0, 0], ![1, 0, 0])` does not. -/
theorem satisfiesIntervalOverlapBigM_fin3_witnesses :
    SatisfiesIntervalOverlapBigM 1 3 ![0, 1, 2, 3] 4
      ![0, 1, 1] ![0, 1, 2] ![0, 1 / 2, 1 / 2] ∧
    SatisfiesIntervalOverlapBigM 1 3 ![0, 1, 2, 3] 4
      ![1, 1, 1] ![1, 1, 2] ![0, 1 / 2, 1 / 2] ∧
    ¬ SatisfiesIntervalOverlapBigM 1 3 ![0, 1, 2, 3] 4
      ![0, 0, 0] ![0, 0, 0] ![1, 0, 0] := by
  refine ⟨⟨fun f ↦ ?_, ?_⟩, ⟨fun f ↦ ?_, ?_⟩, ?_⟩
  · fin_cases f <;> norm_num [isBinary_iff]
  · rw [Fin.sum_univ_three]; norm_num
  · fin_cases f <;> norm_num [isBinary_iff]
  · rw [Fin.sum_univ_three]; norm_num
  · intro h
    have h0 := (h.1 0).2.2.2.2.2.2.2.2
    norm_num at h0

/-- Sharpness of `ρ f ≤ φ f`: dropping `ρ f ≤ φ f` allows `φ = ![0, 0, 0]`, `r = ![0, 0, 0]`,
`ρ = ![1, 0, 0]` to satisfy every remaining constraint on `[1, 3]` across `B = ![0, 1, 2, 3]` with
`M = 4`, even though `ρ 0 = 1 ≠ 0` and `ρ 1 = 0 ≠ 1 / 2`. -/
theorem sharpness_drop_rho_le_phi :
    let B : Fin 4 → ℝ := ![0, 1, 2, 3]
    let φ : Fin 3 → ℝ := ![0, 0, 0]
    let r : Fin 3 → ℝ := ![0, 0, 0]
    let ρ : Fin 3 → ℝ := ![1, 0, 0]
    (∀ f : Fin 3, IsBinary (φ f) ∧ 0 ≤ r f ∧ 0 ≤ ρ f ∧
      B f.castSucc * φ f ≤ r f ∧ 1 - 4 * (1 - φ f) ≤ r f ∧
      r f + (3 - 1) * ρ f ≤ B f.succ + 4 * (1 - φ f) ∧
      r f + (3 - 1) * ρ f ≤ 3 + 4 * (1 - φ f) ∧
      r f ≤ 4 * φ f) ∧
    ∑ f : Fin 3, ρ f = 1 ∧
    ρ 0 ≠ exactOverlapFraction 1 3 (B (0 : Fin 3).castSucc) (B (0 : Fin 3).succ) ∧
    ρ 1 ≠ exactOverlapFraction 1 3 (B (1 : Fin 3).castSucc) (B (1 : Fin 3).succ) := by
  refine ⟨fun f ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases f <;> norm_num [isBinary_iff]
  · rw [Fin.sum_univ_three]; norm_num
  · rw [exactOverlapFraction_def, exactOverlapLen_def]; norm_num
  · rw [exactOverlapFraction_def, exactOverlapLen_def]; norm_num

/-- Sharpness of binary integrality `IsBinary (φ f)` (LP relaxation gap): relaxing `φ f ∈ {0, 1}`
to `φ f ∈ [0, 1]` allows `φ = ![1 / 2, 1 / 2, 0]`, `r = ![0, 1, 0]`, `ρ = ![1 / 2, 1 / 2, 0]` to
satisfy every linear constraint on `[1, 3]` across `B = ![0, 1, 2, 3]` with `M = 4`, even though
`ρ 0 = 1 / 2 ≠ 0` and `ρ 2 = 0 ≠ 1 / 2`. -/
theorem sharpness_lp_relaxation_gap :
    let B : Fin 4 → ℝ := ![0, 1, 2, 3]
    let φ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let r : Fin 3 → ℝ := ![0, 1, 0]
    let ρ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    (∀ f : Fin 3, 0 ≤ φ f ∧ φ f ≤ 1 ∧ 0 ≤ r f ∧ 0 ≤ ρ f ∧
      B f.castSucc * φ f ≤ r f ∧ 1 - 4 * (1 - φ f) ≤ r f ∧
      r f + (3 - 1) * ρ f ≤ B f.succ + 4 * (1 - φ f) ∧
      r f + (3 - 1) * ρ f ≤ 3 + 4 * (1 - φ f) ∧
      r f ≤ 4 * φ f ∧ ρ f ≤ φ f) ∧
    ∑ f : Fin 3, ρ f = 1 ∧
    ρ 0 ≠ exactOverlapFraction 1 3 (B (0 : Fin 3).castSucc) (B (0 : Fin 3).succ) ∧
    ρ 2 ≠ exactOverlapFraction 1 3 (B (2 : Fin 3).castSucc) (B (2 : Fin 3).succ) := by
  refine ⟨fun f ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases f <;> norm_num
  · rw [Fin.sum_univ_three]; norm_num
  · rw [exactOverlapFraction_def, exactOverlapLen_def]; norm_num
  · rw [exactOverlapFraction_def, exactOverlapLen_def]; norm_num

/-- Sharpness of the cell upper bound `r f + (b - a) * ρ f ≤ B f.succ + M * (1 - φ f)`: dropping
it allows `φ = ![0, 1, 0]`, `r = ![0, 1, 0]`, `ρ = ![0, 1, 0]` to satisfy every remaining
constraint on `[1, 3]` across `B = ![0, 1, 2, 3]` with `M = 4`, yet `ρ 1 = 1 ≠ 1 / 2`. -/
theorem sharpness_drop_cell_upper_bound :
    let B : Fin 4 → ℝ := ![0, 1, 2, 3]
    let φ : Fin 3 → ℝ := ![0, 1, 0]
    let r : Fin 3 → ℝ := ![0, 1, 0]
    let ρ : Fin 3 → ℝ := ![0, 1, 0]
    (∀ f : Fin 3, IsBinary (φ f) ∧ 0 ≤ r f ∧ 0 ≤ ρ f ∧
      B f.castSucc * φ f ≤ r f ∧ 1 - 4 * (1 - φ f) ≤ r f ∧
      r f + (3 - 1) * ρ f ≤ 3 + 4 * (1 - φ f) ∧
      r f ≤ 4 * φ f ∧ ρ f ≤ φ f) ∧
    ∑ f : Fin 3, ρ f = 1 ∧
    ρ 1 ≠ exactOverlapFraction 1 3 (B (1 : Fin 3).castSucc) (B (1 : Fin 3).succ) := by
  refine ⟨fun f ↦ ?_, ?_, ?_⟩
  · fin_cases f <;> norm_num [isBinary_iff]
  · rw [Fin.sum_univ_three]; norm_num
  · rw [exactOverlapFraction_def, exactOverlapLen_def]; norm_num

/-- Sharpness of unit-sum conservation `∑ f, ρ f = 1`: dropping it allows the identically zero
tuple `(0, 0, 0)` to satisfy all per-cell Big-$M$ constraints on `[1, 3]` across
`B = ![0, 1, 2, 3]` with `M = 4`, yet `ρ 1 = 0 ≠ 1 / 2`. -/
theorem sharpness_drop_sum_eq_one :
    let B : Fin 4 → ℝ := ![0, 1, 2, 3]
    let φ : Fin 3 → ℝ := ![0, 0, 0]
    let r : Fin 3 → ℝ := ![0, 0, 0]
    let ρ : Fin 3 → ℝ := ![0, 0, 0]
    (∀ f : Fin 3, IsBinary (φ f) ∧ 0 ≤ r f ∧ 0 ≤ ρ f ∧
      B f.castSucc * φ f ≤ r f ∧ 1 - 4 * (1 - φ f) ≤ r f ∧
      r f + (3 - 1) * ρ f ≤ B f.succ + 4 * (1 - φ f) ∧
      r f + (3 - 1) * ρ f ≤ 3 + 4 * (1 - φ f) ∧
      r f ≤ 4 * φ f ∧ ρ f ≤ φ f) ∧
    ρ 1 ≠ exactOverlapFraction 1 3 (B (1 : Fin 3).castSucc) (B (1 : Fin 3).succ) := by
  refine ⟨fun f ↦ ?_, ?_⟩
  · fin_cases f <;> norm_num [isBinary_iff]
  · rw [exactOverlapFraction_def, exactOverlapLen_def]; norm_num

/-- Sharpness of `B (Fin.last F) ≤ M` for completeness: on `[0, 2]` across `B = ![0, 1, 2]` with
`M = 1 / 2 < 2`, no `(φ, r, ρ)` satisfies `SatisfiesIntervalOverlapBigM`. -/
theorem sharpness_bigM_too_small :
    ¬ ∃ φ r ρ : Fin 2 → ℝ, SatisfiesIntervalOverlapBigM 0 2 ![0, 1, 2] (1 / 2) φ r ρ := by
  rintro ⟨φ, r, ρ, h⟩
  have hB : Monotone (![0, 1, 2] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hφ1 : φ 1 = 1 := by
    refine h.phi_eq_one_of_overlap_pos (by norm_num) hB (by norm_num) (by norm_num) ?_
    rw [exactOverlapLen_pos_iff]; norm_num
  obtain ⟨_, _, _, hBr, _, _, _, hrM, _⟩ := h.1 1
  rw [hφ1] at hBr hrM
  norm_num at hBr hrM
  linarith

/-- Sharpness of `0 ≤ B 0` for completeness: on `[-2, -1]` across `B = ![-2, -1, 0]` with `M = 1`,
every hypothesis of completeness holds except `0 ≤ B 0`, yet `SatisfiesIntervalOverlapBigM` is
infeasible. -/
theorem sharpness_negative_breakpoint_infeasible :
    ¬ ∃ φ r ρ : Fin 2 → ℝ, SatisfiesIntervalOverlapBigM (-2) (-1) ![-2, -1, 0] 1 φ r ρ := by
  rintro ⟨φ, r, ρ, h⟩
  have hB : Monotone (![-2, -1, 0] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hφ0 : φ 0 = 1 := by
    refine h.phi_eq_one_of_overlap_pos (by norm_num) hB (by norm_num) (by norm_num) ?_
    rw [exactOverlapLen_pos_iff]; norm_num
  have hρ0 : ρ 0 = 1 := by
    rw [h.eq_exactOverlapFraction (by norm_num) hB (by norm_num) (by norm_num) 0,
      exactOverlapFraction_def, exactOverlapLen_def]
    norm_num
  obtain ⟨_, hr0, _, _, _, hBsucc, _, _, _⟩ := h.1 0
  rw [hφ0, hρ0] at hBsucc
  norm_num at hBsucc
  linarith

end Witnesses

end Optimization
