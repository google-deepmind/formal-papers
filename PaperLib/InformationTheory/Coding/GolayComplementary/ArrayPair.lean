module

public import PaperLib.InformationTheory.Coding.GolayComplementary.Basic
public import PaperLib.InformationTheory.Coding.ComplementaryCode.Basic

/-!
# Two-Dimensional Aperiodic Correlation, Golay Complementary Array Pairs, and Zero Correlation Zones

Two-dimensional aperiodic correlation measures the overlap of complex `M × N` arrays
`A, B : Matrix (Fin M) (Fin N) ℂ` under non-cyclic integer row and column shifts `(τ₁, τ₂) : ℤ × ℤ`,
truncating out-of-range indices rather than wrapping modulo `M` and `N`. A pair `(A, B)` of
unimodular `M × N` complex arrays is a *Golay complementary array pair* (GCAP) if the sum of their
two-dimensional aperiodic autocorrelations vanishes at every non-zero shift `(τ₁, τ₂) ≠ (0, 0)`.

Two GCAPs `(A, B)` and `(C, D)` of the same order `M × N` are *Golay array mates* if the sum of
their two-dimensional aperiodic cross-correlations vanishes identically at all shifts
`(τ₁, τ₂) : ℤ × ℤ`. Every GCAP `(A, B)` admits the canonical mate
`(overleftarrow{B^*}, -overleftarrow{A^*})` obtained by reversing rows and columns and taking
complex conjugates. Combining aperiodicity with two-dimensional periodic correlation yields GCAPs
with a rectangular or square *two-dimensional periodic zero correlation zone* (ZCZ) around `(0, 0)`.

## Main declarations

* `PaperLib.Matrix.aperiodicCrossCorr2D`, `PaperLib.Matrix.aperiodicAutoCorr2D`: two-dimensional
  aperiodic cross-correlation and autocorrelation on `Matrix (Fin M) (Fin N) ℂ`, with
  shifted-window expansions, vanishing outside `|τ₁| < M` and `|τ₂| < N`, conjugate reflection
  symmetry, zero-lag Frobenius energy, transpose invariance, and reversal-conjugation symmetry.
* `PaperLib.Matrix.periodicCrossCorr2D_transpose`, `PaperLib.Matrix.periodicAutoCorr2D_transpose`:
  transpose invariance of two-dimensional periodic correlation.
* `PaperLib.InformationTheory.GolayComplementary.IsUnimodularArray`: entrywise unit-modulus
  predicate on `Matrix (Fin M) (Fin N) ℂ`.
* `PaperLib.InformationTheory.GolayComplementary.IsGolayComplementaryArrayPair`: two-dimensional
  Golay complementary array pairs, reduction to `IsGolayComplementaryPair` when `M = 1`, and
  transpose invariance.
* `PaperLib.InformationTheory.GolayComplementary.IsGolayArrayMate`,
  `PaperLib.InformationTheory.GolayComplementary.arrayReverseConj`,
  `PaperLib.InformationTheory.GolayComplementary.isGolayArrayMate_reverseConj`: Golay array mates
  and the canonical reverse-conjugate mate `(overleftarrow{B^*}, -overleftarrow{A^*})`.
* `PaperLib.InformationTheory.GolayComplementary.IsGolayComplementaryArrayPairRectZCZ`,
  `PaperLib.InformationTheory.GolayComplementary.IsGolayComplementaryArrayPairZCZ`,
  `PaperLib.InformationTheory.GolayComplementary.IsGolayComplementaryPairZCZ`: two-dimensional and
  one-dimensional Golay complementary pairs/arrays with periodic zero correlation zones.

## References

* C.-C. Tseng and C. L. Liu, *Complementary sets of sequences*, IEEE Trans. Inform. Theory **18**
  (1972), no. 5, 644–652, doi:10.1109/TIT.1972.1054860.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  Amsterdam, 1977, ISBN 0-444-85193-3.
* J. Jedwab and M. G. Parker, *Golay complementary array pairs*, Des. Codes Cryptogr. **44**
  (2007), no. 1–3, 209–216, doi:10.1007/s10623-007-9088-z.
* Zhi Gu, Zhengchun Zhou, Avik Ranjan Adhikary, Yanghe Feng, Pingzhi Fan, *New Constructions of
  Golay Complementary Pair/Array with Large Zero Correlation Zone*, arXiv:2108.05657 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open scoped BigOperators

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma sum_fin_shift_pos {M : ℕ} {τ : ℤ} (h₀ : 0 ≤ τ) (hM : τ < (M : ℤ))
    (f : Fin M → Fin M → ℂ) :
    (∑ i : Fin M, ∑ i' : Fin M, if (i' : ℤ) = (i : ℤ) + τ then f i i' else 0) =
      ∑ i : Fin (M - τ.toNat), f ⟨i.val, by omega⟩ ⟨i.val + τ.toNat, by omega⟩ := by
  have hinner_pos : ∀ i : Fin M, ∀ h : i.val + τ.toNat < M,
      (∑ i' : Fin M, if (i' : ℤ) = (i : ℤ) + τ then f i i' else 0) =
        f i ⟨i.val + τ.toNat, h⟩ := by
    intro i h
    let i₀ : Fin M := ⟨i.val + τ.toNat, h⟩
    rw [Finset.sum_eq_single i₀]
    · have heq : ((i₀ : Fin M) : ℤ) = (i : ℤ) + τ := by
        dsimp only [i₀]
        omega
      rw [ite_eq_left heq]
    · intro i' _ hne
      have hne' : i'.val ≠ i.val + τ.toNat := fun h' ↦ hne (Fin.ext h')
      have hdiff : (i' : ℤ) ≠ (i : ℤ) + τ := by omega
      rw [ite_eq_right hdiff]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  have hinner_neg : ∀ i : Fin M, ¬ (i.val + τ.toNat < M) →
      (∑ i' : Fin M, if (i' : ℤ) = (i : ℤ) + τ then f i i' else 0) = 0 := by
    intro i h
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    have hi' : i'.val < M := i'.isLt
    have hdiff : (i' : ℤ) ≠ (i : ℤ) + τ := by omega
    rw [ite_eq_right hdiff]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M))
    (fun i : Fin M ↦ i.val + τ.toNat < M)]
  have hzero :
      (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ (i.val + τ.toNat < M)),
        ∑ i' : Fin M, if (i' : ℤ) = (i : ℤ) + τ then f i i' else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hinner_neg i (Finset.mem_filter.mp hi).2
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin M)) ?_ ?_ ?_ ?_
  · intro i _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hi_lt⟩
    exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    have hik : (⟨i.val, by omega⟩ : Fin M).val + τ.toNat < M := by
      dsimp only
      omega
    exact (hinner_pos ⟨i.val, by omega⟩ hik).symm

private lemma sum_fin_shift_neg {M : ℕ} {τ : ℤ} (hM : -(M : ℤ) < τ) (h₀ : τ < 0)
    (f : Fin M → Fin M → ℂ) :
    (∑ i : Fin M, ∑ i' : Fin M, if (i' : ℤ) = (i : ℤ) + τ then f i i' else 0) =
      ∑ i' : Fin (M - (-τ).toNat), f ⟨i'.val + (-τ).toNat, by omega⟩ ⟨i'.val, by omega⟩ := by
  rw [Finset.sum_comm]
  have hrew : ∀ i' : Fin M,
      (∑ i : Fin M, if (i' : ℤ) = (i : ℤ) + τ then f i i' else 0) =
        ∑ i : Fin M, if (i : ℤ) = (i' : ℤ) + (-τ) then f i i' else 0 := by
    intro i'
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : (i' : ℤ) = (i : ℤ) + τ ↔ (i : ℤ) = (i' : ℤ) + (-τ) := by omega
    by_cases hc : (i' : ℤ) = (i : ℤ) + τ
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc (hiff.mpr h))]
  simp_rw [hrew]
  exact sum_fin_shift_pos (by omega) (by omega) (fun i' i ↦ f i i')

private lemma sum4_swap_pairs {M N : ℕ} (f : Fin M → Fin N → Fin M → Fin N → ℂ) :
    (∑ i : Fin M, ∑ j : Fin N, ∑ i' : Fin M, ∑ j' : Fin N, f i j i' j') =
      ∑ i' : Fin M, ∑ j' : Fin N, ∑ i : Fin M, ∑ j : Fin N, f i j i' j' := by
  simp only [← Fintype.sum_prod_type' (γ := ℂ)]
  exact Fintype.sum_equiv
    { toFun := fun p : Fin M × Fin N × Fin M × Fin N ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1)
      invFun := fun p : Fin M × Fin N × Fin M × Fin N ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    (fun p : Fin M × Fin N × Fin M × Fin N ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p : Fin M × Fin N × Fin M × Fin N ↦ f p.2.2.1 p.2.2.2 p.1 p.2.1)
    fun _ ↦ rfl

end PrivateHelpers

/-! ### Two-Dimensional Aperiodic Correlation -/

section Aperiodic2D

variable {M N : ℕ}

/-- Two-dimensional aperiodic cross-correlation
$C_{\mathcal{A}, \mathcal{B}}(\tau_1, \tau_2) =
\sum_{i' = i + \tau_1,\, j' = j + \tau_2} A_{i,j}\,\overline{B_{i',j'}}$
of two `M × N` complex matrices `A` and `B` at integer shifts `(τ₁, τ₂) : ℤ × ℤ`. -/
def aperiodicCrossCorr2D (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) : ℂ :=
  ∑ i : Fin M, ∑ j : Fin N, ∑ i' : Fin M, ∑ j' : Fin N,
    if (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂ then A i j * star (B i' j') else 0

/-- Function-level definitional formula for `PaperLib.Matrix.aperiodicCrossCorr2D`. -/
theorem aperiodicCrossCorr2D_def (A B : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicCrossCorr2D A B = fun τ₁ τ₂ : ℤ ↦
      ∑ i : Fin M, ∑ j : Fin N, ∑ i' : Fin M, ∑ j' : Fin N,
        if (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂ then
          A i j * star (B i' j')
        else 0 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Matrix.aperiodicCrossCorr2D`. -/
@[grind =]
theorem aperiodicCrossCorr2D_apply (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D A B τ₁ τ₂ =
      ∑ i : Fin M, ∑ j : Fin N, ∑ i' : Fin M, ∑ j' : Fin N,
        if (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂ then
          A i j * star (B i' j')
        else 0 := by
  rfl

/-- Two-dimensional aperiodic autocorrelation $C_{\mathcal{A}}(\tau_1, \tau_2)$ of an `M × N`
complex array. -/
def aperiodicAutoCorr2D (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) : ℂ :=
  aperiodicCrossCorr2D A A τ₁ τ₂

/-- Function-level definitional formula for `PaperLib.Matrix.aperiodicAutoCorr2D`. -/
theorem aperiodicAutoCorr2D_def (A : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicAutoCorr2D A = aperiodicCrossCorr2D A A := by rfl

/-- Pointwise evaluation of `PaperLib.Matrix.aperiodicAutoCorr2D`. -/
theorem aperiodicAutoCorr2D_apply (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D A τ₁ τ₂ = aperiodicCrossCorr2D A A τ₁ τ₂ := by rfl

/-- Factoring `PaperLib.Matrix.aperiodicCrossCorr2D` into separated row and column indicator
sums. -/
theorem aperiodicCrossCorr2D_eq_sep_sum (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D A B τ₁ τ₂ =
      ∑ i : Fin M, ∑ i' : Fin M, if (i' : ℤ) = (i : ℤ) + τ₁ then
        ∑ j : Fin N, ∑ j' : Fin N, if (j' : ℤ) = (j : ℤ) + τ₂ then A i j * star (B i' j') else 0
      else 0 := by
  rw [aperiodicCrossCorr2D_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  by_cases h₁ : (i' : ℤ) = (i : ℤ) + τ₁
  · simp [h₁]
  · simp [h₁]

/-- Two-dimensional aperiodic cross-correlation vanishes when `|τ₁| ≥ M`. -/
theorem aperiodicCrossCorr2D_eq_zero_of_le_left (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ : ℤ} (hτ₁ : (M : ℤ) ≤ |τ₁|) (τ₂ : ℤ) :
    aperiodicCrossCorr2D A B τ₁ τ₂ = 0 := by
  rw [aperiodicCrossCorr2D_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
  have hi : (i : ℤ) < M := Nat.cast_lt.mpr i.isLt
  have hi' : (i' : ℤ) < M := Nat.cast_lt.mpr i'.isLt
  have hne : ¬ ((i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂) := by
    rintro ⟨h1, _⟩
    rcases le_abs.mp hτ₁ with hpos | hneg <;> omega
  simp [hne]

/-- Two-dimensional aperiodic cross-correlation vanishes when `|τ₂| ≥ N`. -/
theorem aperiodicCrossCorr2D_eq_zero_of_le_right (A B : Matrix (Fin M) (Fin N) ℂ)
    (τ₁ : ℤ) {τ₂ : ℤ} (hτ₂ : (N : ℤ) ≤ |τ₂|) :
    aperiodicCrossCorr2D A B τ₁ τ₂ = 0 := by
  rw [aperiodicCrossCorr2D_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
  have hj : (j : ℤ) < N := Nat.cast_lt.mpr j.isLt
  have hj' : (j' : ℤ) < N := Nat.cast_lt.mpr j'.isLt
  have hne : ¬ ((i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂) := by
    rintro ⟨_, h2⟩
    rcases le_abs.mp hτ₂ with hpos | hneg <;> omega
  simp [hne]

/-- Shifted-window expansion of `PaperLib.Matrix.aperiodicCrossCorr2D` in the quadrant
`0 ≤ τ₁ < M` and `0 ≤ τ₂ < N`. -/
theorem aperiodicCrossCorr2D_of_nonneg_nonneg (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (h₁₀ : 0 ≤ τ₁) (h₁M : τ₁ < (M : ℤ)) (h₂₀ : 0 ≤ τ₂) (h₂N : τ₂ < (N : ℤ)) :
    aperiodicCrossCorr2D A B τ₁ τ₂ =
      ∑ i : Fin (M - τ₁.toNat), ∑ j : Fin (N - τ₂.toNat),
        A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
          star (B ⟨i.val + τ₁.toNat, by omega⟩ ⟨j.val + τ₂.toNat, by omega⟩) := by
  rw [aperiodicCrossCorr2D_eq_sep_sum]
  rw [sum_fin_shift_pos h₁₀ h₁M]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_fin_shift_pos h₂₀ h₂N
    (fun j j' ↦ A ⟨i.val, by omega⟩ j * star (B ⟨i.val + τ₁.toNat, by omega⟩ j'))

/-- Shifted-window expansion of `PaperLib.Matrix.aperiodicCrossCorr2D` in the quadrant
`-M < τ₁ < 0` and `0 ≤ τ₂ < N`. -/
theorem aperiodicCrossCorr2D_of_neg_nonneg (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (h₁M : -(M : ℤ) < τ₁) (h₁₀ : τ₁ < 0) (h₂₀ : 0 ≤ τ₂) (h₂N : τ₂ < (N : ℤ)) :
    aperiodicCrossCorr2D A B τ₁ τ₂ =
      ∑ i : Fin (M - (-τ₁).toNat), ∑ j : Fin (N - τ₂.toNat),
        A ⟨i.val + (-τ₁).toNat, by omega⟩ ⟨j.val, by omega⟩ *
          star (B ⟨i.val, by omega⟩ ⟨j.val + τ₂.toNat, by omega⟩) := by
  rw [aperiodicCrossCorr2D_eq_sep_sum]
  rw [sum_fin_shift_neg h₁M h₁₀]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_fin_shift_pos h₂₀ h₂N
    (fun j j' ↦ A ⟨i.val + (-τ₁).toNat, by omega⟩ j * star (B ⟨i.val, by omega⟩ j'))

/-- Shifted-window expansion of `PaperLib.Matrix.aperiodicCrossCorr2D` in the quadrant
`0 ≤ τ₁ < M` and `-N < τ₂ < 0`. -/
theorem aperiodicCrossCorr2D_of_nonneg_neg (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (h₁₀ : 0 ≤ τ₁) (h₁M : τ₁ < (M : ℤ)) (h₂N : -(N : ℤ) < τ₂) (h₂₀ : τ₂ < 0) :
    aperiodicCrossCorr2D A B τ₁ τ₂ =
      ∑ i : Fin (M - τ₁.toNat), ∑ j : Fin (N - (-τ₂).toNat),
        A ⟨i.val, by omega⟩ ⟨j.val + (-τ₂).toNat, by omega⟩ *
          star (B ⟨i.val + τ₁.toNat, by omega⟩ ⟨j.val, by omega⟩) := by
  rw [aperiodicCrossCorr2D_eq_sep_sum]
  rw [sum_fin_shift_pos h₁₀ h₁M]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_fin_shift_neg h₂N h₂₀
    (fun j j' ↦ A ⟨i.val, by omega⟩ j * star (B ⟨i.val + τ₁.toNat, by omega⟩ j'))

/-- Shifted-window expansion of `PaperLib.Matrix.aperiodicCrossCorr2D` in the quadrant
`-M < τ₁ < 0` and `-N < τ₂ < 0`. -/
theorem aperiodicCrossCorr2D_of_neg_neg (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (h₁M : -(M : ℤ) < τ₁) (h₁₀ : τ₁ < 0) (h₂N : -(N : ℤ) < τ₂) (h₂₀ : τ₂ < 0) :
    aperiodicCrossCorr2D A B τ₁ τ₂ =
      ∑ i : Fin (M - (-τ₁).toNat), ∑ j : Fin (N - (-τ₂).toNat),
        A ⟨i.val + (-τ₁).toNat, by omega⟩ ⟨j.val + (-τ₂).toNat, by omega⟩ *
          star (B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
  rw [aperiodicCrossCorr2D_eq_sep_sum]
  rw [sum_fin_shift_neg h₁M h₁₀]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_fin_shift_neg h₂N h₂₀
    (fun j j' ↦ A ⟨i.val + (-τ₁).toNat, by omega⟩ j * star (B ⟨i.val, by omega⟩ j'))

/-- Four-branch piecewise shifted-window characterization of `PaperLib.Matrix.aperiodicCrossCorr2D`
for `-M < τ₁ < M` and `-N < τ₂ < N`. -/
theorem aperiodicCrossCorr2D_eq_sum_window (A B : Matrix (Fin M) (Fin N) ℂ)
    {τ₁ τ₂ : ℤ} (h₁M : -(M : ℤ) < τ₁) (h₁M' : τ₁ < (M : ℤ))
    (h₂N : -(N : ℤ) < τ₂) (h₂N' : τ₂ < (N : ℤ)) :
    aperiodicCrossCorr2D A B τ₁ τ₂ =
      if h₁ : 0 ≤ τ₁ then
        if h₂ : 0 ≤ τ₂ then
          ∑ i : Fin (M - τ₁.toNat), ∑ j : Fin (N - τ₂.toNat),
            A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
              star (B ⟨i.val + τ₁.toNat, by omega⟩ ⟨j.val + τ₂.toNat, by omega⟩)
        else
          ∑ i : Fin (M - τ₁.toNat), ∑ j : Fin (N - (-τ₂).toNat),
            A ⟨i.val, by omega⟩ ⟨j.val + (-τ₂).toNat, by omega⟩ *
              star (B ⟨i.val + τ₁.toNat, by omega⟩ ⟨j.val, by omega⟩)
      else
        if h₂ : 0 ≤ τ₂ then
          ∑ i : Fin (M - (-τ₁).toNat), ∑ j : Fin (N - τ₂.toNat),
            A ⟨i.val + (-τ₁).toNat, by omega⟩ ⟨j.val, by omega⟩ *
              star (B ⟨i.val, by omega⟩ ⟨j.val + τ₂.toNat, by omega⟩)
        else
          ∑ i : Fin (M - (-τ₁).toNat), ∑ j : Fin (N - (-τ₂).toNat),
            A ⟨i.val + (-τ₁).toNat, by omega⟩ ⟨j.val + (-τ₂).toNat, by omega⟩ *
              star (B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
  split_ifs with h₁ h₂ h₃
  · exact aperiodicCrossCorr2D_of_nonneg_nonneg A B h₁ h₁M' h₂ h₂N'
  · exact aperiodicCrossCorr2D_of_nonneg_neg A B h₁ h₁M' h₂N (not_le.mp h₂)
  · exact aperiodicCrossCorr2D_of_neg_nonneg A B h₁M (not_le.mp h₁) h₃ h₂N'
  · exact aperiodicCrossCorr2D_of_neg_neg A B h₁M (not_le.mp h₁) h₂N (not_le.mp h₃)

/-- Two-dimensional aperiodic cross-correlation with `0` on the left vanishes identically. -/
@[simp]
theorem aperiodicCrossCorr2D_zero_left (B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D 0 B τ₁ τ₂ = 0 := by
  simp [aperiodicCrossCorr2D_apply]

/-- Two-dimensional aperiodic cross-correlation with `0` on the right vanishes identically. -/
@[simp]
theorem aperiodicCrossCorr2D_zero_right (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D A 0 τ₁ τ₂ = 0 := by
  simp [aperiodicCrossCorr2D_apply]

/-- Additivity of `PaperLib.Matrix.aperiodicCrossCorr2D` in its first matrix argument. -/
theorem aperiodicCrossCorr2D_add_left (A₁ A₂ B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D (A₁ + A₂) B τ₁ τ₂ =
      aperiodicCrossCorr2D A₁ B τ₁ τ₂ + aperiodicCrossCorr2D A₂ B τ₁ τ₂ := by
  rw [aperiodicCrossCorr2D_apply, aperiodicCrossCorr2D_apply, aperiodicCrossCorr2D_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  split_ifs
  · rw [Matrix.add_apply, add_mul]
  · rw [add_zero]

/-- Additivity of `PaperLib.Matrix.aperiodicCrossCorr2D` in its second matrix argument. -/
theorem aperiodicCrossCorr2D_add_right (A B₁ B₂ : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D A (B₁ + B₂) τ₁ τ₂ =
      aperiodicCrossCorr2D A B₁ τ₁ τ₂ + aperiodicCrossCorr2D A B₂ τ₁ τ₂ := by
  rw [aperiodicCrossCorr2D_apply, aperiodicCrossCorr2D_apply, aperiodicCrossCorr2D_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  split_ifs
  · rw [Matrix.add_apply, star_add, mul_add]
  · rw [add_zero]

/-- Complex linearity of `PaperLib.Matrix.aperiodicCrossCorr2D` in its first matrix argument. -/
theorem aperiodicCrossCorr2D_smul_left (c : ℂ) (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D (c • A) B τ₁ τ₂ = c * aperiodicCrossCorr2D A B τ₁ τ₂ := by
  simp only [aperiodicCrossCorr2D_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    mul_ite, mul_zero, Finset.mul_sum]

/-- Conjugate linearity of `PaperLib.Matrix.aperiodicCrossCorr2D` in its second matrix argument. -/
theorem aperiodicCrossCorr2D_smul_right (c : ℂ) (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D A (c • B) τ₁ τ₂ = star c * aperiodicCrossCorr2D A B τ₁ τ₂ := by
  simp only [aperiodicCrossCorr2D_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    mul_ite, mul_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  split_ifs with h
  · ring
  · rfl

/-- Conjugate reflection symmetry of two-dimensional aperiodic cross-correlation:
$C_{\mathcal{A}, \mathcal{B}}(-\tau_1, -\tau_2) =
\overline{C_{\mathcal{B}, \mathcal{A}}(\tau_1, \tau_2)}$. -/
theorem aperiodicCrossCorr2D_neg (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D A B (-τ₁) (-τ₂) = star (aperiodicCrossCorr2D B A τ₁ τ₂) := by
  rw [aperiodicCrossCorr2D_apply, aperiodicCrossCorr2D_apply, star_sum, sum4_swap_pairs]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  have hiff : (i' : ℤ) = (i : ℤ) + (-τ₁) ∧ (j' : ℤ) = (j₀ : ℤ) + (-τ₂) ↔
      (i : ℤ) = (i' : ℤ) + τ₁ ∧ (j₀ : ℤ) = (j' : ℤ) + τ₂ := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  by_cases hc : (i' : ℤ) = (i : ℤ) + (-τ₁) ∧ (j' : ℤ) = (j₀ : ℤ) + (-τ₂)
  · rw [ite_eq_left hc]
    symm
    rw [ite_eq_left (hiff.mp hc), star_mul', star_star, mul_comm]
  · rw [ite_eq_right hc]
    symm
    rw [ite_eq_right (fun h ↦ hc (hiff.mpr h)), star_zero]

/-- Conjugate reflection symmetry of two-dimensional aperiodic autocorrelation:
$C_{\mathcal{A}}(-\tau_1, -\tau_2) = \overline{C_{\mathcal{A}}(\tau_1, \tau_2)}$. -/
theorem aperiodicAutoCorr2D_neg (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D A (-τ₁) (-τ₂) = star (aperiodicAutoCorr2D A τ₁ τ₂) :=
  aperiodicCrossCorr2D_neg A A τ₁ τ₂

/-- Zero-shift two-dimensional aperiodic cross-correlation equals the Frobenius inner product. -/
theorem aperiodicCrossCorr2D_zero (A B : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicCrossCorr2D A B 0 0 = ∑ i : Fin M, ∑ j : Fin N, A i j * star (B i j) := by
  rw [aperiodicCrossCorr2D_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [add_zero, and_self, ↓reduceIte]
    · intro j' _ hne
      have hne' : j'.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      have hdiff : ¬ ((j' : ℤ) = (j : ℤ) + 0) := by omega
      simp only [hdiff, and_false, ↓reduceIte]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne' : i'.val ≠ i.val := fun h ↦ hne (Fin.ext h)
    have hdiff : ¬ ((i' : ℤ) = (i : ℤ) + 0) := by omega
    simp only [hdiff, false_and, ↓reduceIte]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Zero-shift two-dimensional aperiodic autocorrelation equals the squared Frobenius norm. -/
theorem aperiodicAutoCorr2D_zero (A : Matrix (Fin M) (Fin N) ℂ) :
    aperiodicAutoCorr2D A 0 0 = ∑ i : Fin M, ∑ j : Fin N, ((‖A i j‖ : ℝ) : ℂ) ^ 2 := by
  rw [aperiodicAutoCorr2D_apply, aperiodicCrossCorr2D_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact mul_star_eq_ofReal_norm_sq (A i j)

/-- Zero-shift two-dimensional aperiodic autocorrelation of a unimodular array equals `M * N`. -/
theorem aperiodicAutoCorr2D_zero_of_norm_eq_one {A : Matrix (Fin M) (Fin N) ℂ}
    (hA : ∀ i j, ‖A i j‖ = 1) :
    aperiodicAutoCorr2D A 0 0 = (M * N : ℂ) := by
  rw [aperiodicAutoCorr2D_zero]
  have hterm : ∀ i : Fin M, ∀ j : Fin N, ((‖A i j‖ : ℝ) : ℂ) ^ 2 = 1 := fun i j ↦ by
    rw [hA i j]
    simp
  simp [hterm]

/-- Transpose invariance of two-dimensional aperiodic cross-correlation. -/
theorem aperiodicCrossCorr2D_transpose (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D A.transpose B.transpose τ₁ τ₂ = aperiodicCrossCorr2D A B τ₂ τ₁ := by
  rw [aperiodicCrossCorr2D_apply, aperiodicCrossCorr2D_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  simp only [Matrix.transpose_apply, and_comm]

/-- Transpose invariance of two-dimensional aperiodic autocorrelation. -/
theorem aperiodicAutoCorr2D_transpose (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D A.transpose τ₁ τ₂ = aperiodicAutoCorr2D A τ₂ τ₁ :=
  aperiodicCrossCorr2D_transpose A A τ₁ τ₂

/-- Transpose invariance of two-dimensional periodic cross-correlation. -/
theorem periodicCrossCorr2D_transpose [NeZero M] [NeZero N]
    (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicCrossCorr2D A.transpose B.transpose τ₁ τ₂ =
      periodicCrossCorr2D A B τ₂ τ₁ := by
  rw [periodicCrossCorr2D_apply, periodicCrossCorr2D_apply, Finset.sum_comm]
  rfl

/-- Transpose invariance of two-dimensional periodic autocorrelation. -/
theorem periodicAutoCorr2D_transpose [NeZero M] [NeZero N]
    (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    periodicAutoCorr2D A.transpose τ₁ τ₂ =
      periodicAutoCorr2D A τ₂ τ₁ := by
  rw [periodicAutoCorr2D_apply, periodicAutoCorr2D_apply]
  exact periodicCrossCorr2D_transpose A A τ₁ τ₂

/-- Negating the first matrix negates two-dimensional aperiodic cross-correlation. -/
theorem aperiodicCrossCorr2D_neg_left (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D (-A) B τ₁ τ₂ = -aperiodicCrossCorr2D A B τ₁ τ₂ := by
  have h : (-A) = (-1 : ℂ) • A := by ext; simp
  rw [h, aperiodicCrossCorr2D_smul_left, neg_one_mul]

/-- Negating the second matrix negates two-dimensional aperiodic cross-correlation. -/
theorem aperiodicCrossCorr2D_neg_right (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D A (-B) τ₁ τ₂ = -aperiodicCrossCorr2D A B τ₁ τ₂ := by
  have h : (-B) = (-1 : ℂ) • B := by ext; simp
  rw [h, aperiodicCrossCorr2D_smul_right, star_neg, star_one, neg_one_mul]

/-- Negating a matrix preserves two-dimensional aperiodic autocorrelation. -/
theorem aperiodicAutoCorr2D_neg_array (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D (-A) τ₁ τ₂ = aperiodicAutoCorr2D A τ₁ τ₂ := by
  rw [aperiodicAutoCorr2D_apply, aperiodicAutoCorr2D_apply, aperiodicCrossCorr2D_neg_left,
    aperiodicCrossCorr2D_neg_right, neg_neg]

/-- One-row (`1 × N`) two-dimensional aperiodic cross-correlation reduces to one-dimensional
`PaperLib.InformationTheory.GolayComplementary.aperiodicCrossCorr`. -/
theorem aperiodicCrossCorr2D_one_row (a b : Fin N → ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D (_root_.Matrix.of fun (_ : Fin 1) j ↦ a j)
      (_root_.Matrix.of fun (_ : Fin 1) j ↦ b j) τ₁ τ₂ =
      if τ₁ = 0 then InformationTheory.GolayComplementary.aperiodicCrossCorr a b τ₂ else 0 := by
  rw [aperiodicCrossCorr2D_apply]
  simp only [Fin.sum_univ_one, Fin.val_zero, _root_.Matrix.of_apply]
  by_cases h₁ : τ₁ = 0
  · subst h₁
    rw [ite_eq_left rfl]
    have hrow :
        (∑ j : Fin N, ∑ j' : Fin N,
          if ((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + 0 ∧ (j' : ℤ) = (j : ℤ) + τ₂ then
            a j * star (b j')
          else 0) =
        ∑ j : Fin N, ∑ j' : Fin N,
          if (j' : ℤ) = (j : ℤ) + τ₂ then a j * star (b j') else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      simp
    rw [hrow]
    by_cases h₂ : 0 ≤ τ₂ ∧ τ₂ < (N : ℤ)
    · rw [InformationTheory.GolayComplementary.aperiodicCrossCorr_of_nonneg a b h₂.1 h₂.2]
      rw [sum_fin_shift_pos h₂.1 h₂.2 (fun j j' ↦ a j * star (b j'))]
      have habs : τ₂.natAbs = τ₂.toNat := by omega
      refine Finset.sum_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin (N - τ₂.natAbs)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ ?_)
      congr 3
      exact Fin.ext (by dsimp only; omega)
    · by_cases h₂neg : -(N : ℤ) < τ₂ ∧ τ₂ < 0
      · rw [InformationTheory.GolayComplementary.aperiodicCrossCorr_of_neg a b h₂neg.1 h₂neg.2]
        rw [sum_fin_shift_neg h₂neg.1 h₂neg.2 (fun j j' ↦ a j * star (b j'))]
        have habs : τ₂.natAbs = (-τ₂).toNat := by omega
        refine Finset.sum_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin (N - τ₂.natAbs)))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ ↦ ?_)
        congr 2
        exact Fin.ext (by dsimp only; omega)
      · have hle : (N : ℤ) ≤ |τ₂| := by
          rcases lt_or_ge τ₂ 0 with hneg | hnonneg
          · have : τ₂ ≤ -(N : ℤ) := by omega
            rw [abs_of_neg hneg]
            omega
          · have : (N : ℤ) ≤ τ₂ := by omega
            rw [abs_of_nonneg hnonneg]
            exact this
        rw [InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_zero_of_abs_le a b hle]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
        have hj : (j : ℤ) < N := Nat.cast_lt.mpr j.isLt
        have hj' : (j' : ℤ) < N := Nat.cast_lt.mpr j'.isLt
        have hne : (j' : ℤ) ≠ (j : ℤ) + τ₂ := by
          rcases le_abs.mp hle with hpos | hneg <;> omega
        rw [ite_eq_right hne]
  · rw [ite_eq_right h₁]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne : ¬ (((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂) := by
      rintro ⟨h0, _⟩
      omega
    rw [ite_eq_right hne]

end Aperiodic2D

end PaperLib.Matrix

namespace PaperLib.InformationTheory.GolayComplementary

open scoped BigOperators

/-! ### Unimodular Arrays, Golay Complementary Array Pairs, and Array Mates -/

section ArrayPair

variable {M N : ℕ}

/-- An `M × N` complex array `A` is *unimodular* if every entry has unit modulus `‖A i j‖ = 1`. -/
def IsUnimodularArray (A : Matrix (Fin M) (Fin N) ℂ) : Prop :=
  ∀ i : Fin M, ∀ j : Fin N, ‖A i j‖ = 1

/-- Definitional equation for `IsUnimodularArray`. -/
theorem isUnimodularArray_def (A : Matrix (Fin M) (Fin N) ℂ) :
    IsUnimodularArray A = ∀ i : Fin M, ∀ j : Fin N, ‖A i j‖ = 1 := by
  rfl

/-- Characterization of `IsUnimodularArray`. -/
theorem isUnimodularArray_iff {A : Matrix (Fin M) (Fin N) ℂ} :
    IsUnimodularArray A ↔ ∀ i : Fin M, ∀ j : Fin N, ‖A i j‖ = 1 := by
  rfl

/-- Negating a unimodular array preserves unimodularity. -/
theorem IsUnimodularArray.neg {A : Matrix (Fin M) (Fin N) ℂ} (hA : IsUnimodularArray A) :
    IsUnimodularArray (-A) := fun i j ↦ by
  rw [Matrix.neg_apply, norm_neg]
  exact hA i j

/-- Transposing a unimodular array preserves unimodularity. -/
theorem IsUnimodularArray.transpose {A : Matrix (Fin M) (Fin N) ℂ} (hA : IsUnimodularArray A) :
    IsUnimodularArray A.transpose := fun i j ↦ hA j i

/-- A pair `(A, B)` of `M × N` complex arrays is a *Golay complementary array pair* (GCAP) if
both arrays are unimodular and their two-dimensional aperiodic autocorrelations sum to `0` at every
non-zero shift `(τ₁, τ₂) ≠ (0, 0)`. -/
def IsGolayComplementaryArrayPair (A B : Matrix (Fin M) (Fin N) ℂ) : Prop :=
  IsUnimodularArray A ∧ IsUnimodularArray B ∧
    ∀ τ₁ τ₂ : ℤ, (τ₁, τ₂) ≠ (0, 0) →
      Matrix.aperiodicAutoCorr2D A τ₁ τ₂ + Matrix.aperiodicAutoCorr2D B τ₁ τ₂ = 0

/-- Definitional equation for `IsGolayComplementaryArrayPair`. -/
theorem isGolayComplementaryArrayPair_def (A B : Matrix (Fin M) (Fin N) ℂ) :
    IsGolayComplementaryArrayPair A B =
      (IsUnimodularArray A ∧ IsUnimodularArray B ∧
        ∀ τ₁ τ₂ : ℤ, (τ₁, τ₂) ≠ (0, 0) →
          Matrix.aperiodicAutoCorr2D A τ₁ τ₂ + Matrix.aperiodicAutoCorr2D B τ₁ τ₂ = 0) := by
  rfl

/-- Characterization of `IsGolayComplementaryArrayPair`. -/
theorem isGolayComplementaryArrayPair_iff {A B : Matrix (Fin M) (Fin N) ℂ} :
    IsGolayComplementaryArrayPair A B ↔
      IsUnimodularArray A ∧ IsUnimodularArray B ∧
        ∀ τ₁ τ₂ : ℤ, (τ₁, τ₂) ≠ (0, 0) →
          Matrix.aperiodicAutoCorr2D A τ₁ τ₂ + Matrix.aperiodicAutoCorr2D B τ₁ τ₂ = 0 := by
  rfl

/-- Transposing both arrays of a GCAP yields a GCAP of size `N × M`. -/
theorem IsGolayComplementaryArrayPair.transpose {A B : Matrix (Fin M) (Fin N) ℂ}
    (h : IsGolayComplementaryArrayPair A B) :
    IsGolayComplementaryArrayPair A.transpose B.transpose := by
  refine ⟨h.1.transpose, h.2.1.transpose, fun τ₁ τ₂ hne ↦ ?_⟩
  rw [Matrix.aperiodicAutoCorr2D_transpose, Matrix.aperiodicAutoCorr2D_transpose]
  exact h.2.2 τ₂ τ₁ (fun h0 ↦ hne (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)))

/-- A `1 × N` GCAP reduces to a unimodular one-dimensional Golay complementary pair. -/
theorem isGolayComplementaryArrayPair_one_row_iff (a b : Fin N → ℂ) :
    IsGolayComplementaryArrayPair (_root_.Matrix.of fun (_ : Fin 1) j ↦ a j)
      (_root_.Matrix.of fun (_ : Fin 1) j ↦ b j) ↔
      IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧ IsGolayComplementaryPair a b := by
  rw [isGolayComplementaryArrayPair_iff, isGolayComplementaryPair_iff, isConstantUnitNorm_iff,
    isConstantUnitNorm_iff]
  refine ⟨fun ⟨ha, hb, hcorr⟩ ↦ ?_, fun ⟨ha, hb, hcorr⟩ ↦ ?_⟩
  · refine ⟨fun j ↦ ha ⟨0, Nat.zero_lt_one⟩ j, fun j ↦ hb ⟨0, Nat.zero_lt_one⟩ j, fun τ hτ ↦ ?_⟩
    have h0 := hcorr 0 τ (by simp [hτ])
    simpa only [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicCrossCorr2D_one_row,
      ↓reduceIte, aperiodicAutoCorr_apply] using h0
  · refine ⟨fun _ j ↦ ha j, fun _ j ↦ hb j, fun τ₁ τ₂ hne ↦ ?_⟩
    rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
      Matrix.aperiodicCrossCorr2D_one_row, Matrix.aperiodicCrossCorr2D_one_row]
    by_cases h₁ : τ₁ = 0
    · subst h₁
      have h₂ : τ₂ ≠ 0 := fun h ↦ hne (Prod.ext rfl h)
      simpa only [↓reduceIte, aperiodicAutoCorr_apply] using hcorr τ₂ h₂
    · simp [h₁]

/-- Two GCAPs `(A, B)` and `(C, D)` of size `M × N` are *Golay array mates* if the sum of their
two-dimensional aperiodic cross-correlations vanishes at every shift `(τ₁, τ₂) : ℤ × ℤ`. -/
def IsGolayArrayMate (A B C D : Matrix (Fin M) (Fin N) ℂ) : Prop :=
  IsGolayComplementaryArrayPair A B ∧ IsGolayComplementaryArrayPair C D ∧
    ∀ τ₁ τ₂ : ℤ,
      Matrix.aperiodicCrossCorr2D A C τ₁ τ₂ + Matrix.aperiodicCrossCorr2D B D τ₁ τ₂ = 0

/-- Definitional equation for `IsGolayArrayMate`. -/
theorem isGolayArrayMate_def (A B C D : Matrix (Fin M) (Fin N) ℂ) :
    IsGolayArrayMate A B C D =
      (IsGolayComplementaryArrayPair A B ∧ IsGolayComplementaryArrayPair C D ∧
        ∀ τ₁ τ₂ : ℤ,
          Matrix.aperiodicCrossCorr2D A C τ₁ τ₂ + Matrix.aperiodicCrossCorr2D B D τ₁ τ₂ = 0) := by
  rfl

/-- Characterization of `IsGolayArrayMate`. -/
theorem isGolayArrayMate_iff {A B C D : Matrix (Fin M) (Fin N) ℂ} :
    IsGolayArrayMate A B C D ↔
      IsGolayComplementaryArrayPair A B ∧ IsGolayComplementaryArrayPair C D ∧
        ∀ τ₁ τ₂ : ℤ,
          Matrix.aperiodicCrossCorr2D A C τ₁ τ₂ + Matrix.aperiodicCrossCorr2D B D τ₁ τ₂ = 0 := by
  rfl

/-- Transposing all four arrays preserves the Golay array mate relation. -/
theorem IsGolayArrayMate.transpose {A B C D : Matrix (Fin M) (Fin N) ℂ}
    (h : IsGolayArrayMate A B C D) :
    IsGolayArrayMate A.transpose B.transpose C.transpose D.transpose := by
  refine ⟨h.1.transpose, h.2.1.transpose, fun τ₁ τ₂ ↦ ?_⟩
  rw [Matrix.aperiodicCrossCorr2D_transpose, Matrix.aperiodicCrossCorr2D_transpose]
  exact h.2.2 τ₂ τ₁

/-- Two-dimensional reversal-conjugation $\overleftarrow{\mathcal{A}^*}$ defined by
$(\overleftarrow{\mathcal{A}^*})_{i, j} = \overline{A_{M - 1 - i, N - 1 - j}}$. -/
def arrayReverseConj (A : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun i j ↦ star (A (Fin.rev i) (Fin.rev j))

/-- Definitional equation for `arrayReverseConj`. -/
theorem arrayReverseConj_def (A : Matrix (Fin M) (Fin N) ℂ) :
    arrayReverseConj A = Matrix.of fun i j ↦ star (A (Fin.rev i) (Fin.rev j)) := by
  rfl

/-- Pointwise evaluation of `arrayReverseConj`. -/
@[simp, grind =]
theorem arrayReverseConj_apply (A : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) (j : Fin N) :
    arrayReverseConj A i j = star (A (Fin.rev i) (Fin.rev j)) := by
  rfl

/-- Reversal-conjugation preserves unimodularity. -/
theorem IsUnimodularArray.reverseConj {A : Matrix (Fin M) (Fin N) ℂ} (hA : IsUnimodularArray A) :
    IsUnimodularArray (arrayReverseConj A) := fun i j ↦ by
  rw [arrayReverseConj_apply, norm_star]
  exact hA (Fin.rev i) (Fin.rev j)

/-- Reversal-conjugation swaps the order of two-dimensional aperiodic cross-correlation. -/
theorem aperiodicCrossCorr2D_arrayReverseConj (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    Matrix.aperiodicCrossCorr2D (arrayReverseConj A) (arrayReverseConj B) τ₁ τ₂ =
      Matrix.aperiodicCrossCorr2D B A τ₁ τ₂ := by
  rw [Matrix.aperiodicCrossCorr2D_apply, Matrix.aperiodicCrossCorr2D_apply]
  conv_rhs => rw [Matrix.sum4_swap_pairs]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i' ↦ ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j' ↦ ?_
  change (if (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂ then
      arrayReverseConj A i j * star (arrayReverseConj B i' j') else 0) =
    if (i.rev : ℤ) = (i'.rev : ℤ) + τ₁ ∧ (j.rev : ℤ) = (j'.rev : ℤ) + τ₂ then
      B i'.rev j'.rev * star (A i.rev j.rev) else 0
  rw [arrayReverseConj_apply, arrayReverseConj_apply, star_star]
  have hiff : (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂ ↔
      (i.rev : ℤ) = (i'.rev : ℤ) + τ₁ ∧ (j.rev : ℤ) = (j'.rev : ℤ) + τ₂ := by
    have hi : i.val < M := i.isLt
    have hi' : i'.val < M := i'.isLt
    have hj : j.val < N := j.isLt
    have hj' : j'.val < N := j'.isLt
    simp only [Fin.val_rev]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  by_cases hc : (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂
  · rw [ite_eq_left hc]
    symm
    rw [ite_eq_left (hiff.mp hc), mul_comm]
  · rw [ite_eq_right hc]
    symm
    rw [ite_eq_right (fun h ↦ hc (hiff.mpr h))]

/-- Reversal-conjugation preserves two-dimensional aperiodic autocorrelation. -/
theorem aperiodicAutoCorr2D_arrayReverseConj (A : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    Matrix.aperiodicAutoCorr2D (arrayReverseConj A) τ₁ τ₂ =
      Matrix.aperiodicAutoCorr2D A τ₁ τ₂ :=
  aperiodicCrossCorr2D_arrayReverseConj A A τ₁ τ₂

/-- If `(A, B)` is a GCAP, then `(overleftarrow{B^*}, -overleftarrow{A^*})` is also a GCAP. -/
theorem isGolayComplementaryArrayPair_reverseConj {A B : Matrix (Fin M) (Fin N) ℂ}
    (h : IsGolayComplementaryArrayPair A B) :
    IsGolayComplementaryArrayPair (arrayReverseConj B) (-arrayReverseConj A) := by
  refine ⟨h.2.1.reverseConj, h.1.reverseConj.neg, fun τ₁ τ₂ hne ↦ ?_⟩
  rw [Matrix.aperiodicAutoCorr2D_neg_array, aperiodicAutoCorr2D_arrayReverseConj,
    aperiodicAutoCorr2D_arrayReverseConj, add_comm]
  exact h.2.2 τ₁ τ₂ hne

/-- Symmetry of two-dimensional aperiodic cross-correlation with `arrayReverseConj`. -/
theorem aperiodicCrossCorr2D_self_arrayReverseConj (A B : Matrix (Fin M) (Fin N) ℂ) (τ₁ τ₂ : ℤ) :
    Matrix.aperiodicCrossCorr2D A (arrayReverseConj B) τ₁ τ₂ =
      Matrix.aperiodicCrossCorr2D B (arrayReverseConj A) τ₁ τ₂ := by
  rw [Matrix.aperiodicCrossCorr2D_apply, Matrix.aperiodicCrossCorr2D_apply, Matrix.sum4_swap_pairs]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i' ↦ ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j' ↦ ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  change (if (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂ then
      A i j * star (arrayReverseConj B i' j') else 0) =
    if (i.rev : ℤ) = (i'.rev : ℤ) + τ₁ ∧ (j.rev : ℤ) = (j'.rev : ℤ) + τ₂ then
      B i'.rev j'.rev * star (arrayReverseConj A i.rev j.rev) else 0
  rw [arrayReverseConj_apply, arrayReverseConj_apply, star_star, star_star,
    Fin.rev_rev, Fin.rev_rev]
  have hiff : (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂ ↔
      (i.rev : ℤ) = (i'.rev : ℤ) + τ₁ ∧ (j.rev : ℤ) = (j'.rev : ℤ) + τ₂ := by
    have hi : i.val < M := i.isLt
    have hi' : i'.val < M := i'.isLt
    have hj : j.val < N := j.isLt
    have hj' : j'.val < N := j'.isLt
    simp only [Fin.val_rev]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  by_cases hc : (i' : ℤ) = (i : ℤ) + τ₁ ∧ (j' : ℤ) = (j : ℤ) + τ₂
  · rw [ite_eq_left hc]
    symm
    rw [ite_eq_left (hiff.mp hc), mul_comm]
  · rw [ite_eq_right hc]
    symm
    rw [ite_eq_right (fun h ↦ hc (hiff.mpr h))]

/-- If `(A, B)` is a GCAP of size `M × N`, then `(overleftarrow{B^*}, -overleftarrow{A^*})` is a
Golay array mate of `(A, B)`. -/
theorem isGolayArrayMate_reverseConj {A B : Matrix (Fin M) (Fin N) ℂ}
    (h : IsGolayComplementaryArrayPair A B) :
    IsGolayArrayMate A B (arrayReverseConj B) (-arrayReverseConj A) := by
  refine ⟨h, isGolayComplementaryArrayPair_reverseConj h, fun τ₁ τ₂ ↦ ?_⟩
  rw [Matrix.aperiodicCrossCorr2D_neg_right, aperiodicCrossCorr2D_self_arrayReverseConj,
    add_neg_cancel]

/-! ### Two-Dimensional and One-Dimensional GCAPs with Periodic ZCZ -/

/-- A GCAP `(A, B)` of size `M × N` (`M, N ≥ 1`) has rectangular two-dimensional periodic zero
correlation zone `Z₁ × Z₂` if `R_A(τ₁, τ₂) = R_B(τ₁, τ₂) = 0` for `|τ₁| < Z₁`, `|τ₂| < Z₂`,
`(τ₁, τ₂) ≠ (0, 0)`, and `R_{A, B}(τ₁, τ₂) = 0` for `|τ₁| < Z₁`, `|τ₂| < Z₂`. -/
def IsGolayComplementaryArrayPairRectZCZ [NeZero M] [NeZero N] (Z₁ Z₂ : ℕ)
    (A B : Matrix (Fin M) (Fin N) ℂ) : Prop :=
  IsGolayComplementaryArrayPair A B ∧
    (∀ τ₁ τ₂ : ℤ, |τ₁| < (Z₁ : ℤ) → |τ₂| < (Z₂ : ℤ) → (τ₁, τ₂) ≠ (0, 0) →
      Matrix.periodicAutoCorr2D A τ₁ τ₂ = 0 ∧ Matrix.periodicAutoCorr2D B τ₁ τ₂ = 0) ∧
    (∀ τ₁ τ₂ : ℤ, |τ₁| < (Z₁ : ℤ) → |τ₂| < (Z₂ : ℤ) →
      Matrix.periodicCrossCorr2D A B τ₁ τ₂ = 0)

/-- Definitional equation for `IsGolayComplementaryArrayPairRectZCZ`. -/
theorem isGolayComplementaryArrayPairRectZCZ_def [NeZero M] [NeZero N] (Z₁ Z₂ : ℕ)
    (A B : Matrix (Fin M) (Fin N) ℂ) :
    IsGolayComplementaryArrayPairRectZCZ Z₁ Z₂ A B =
      (IsGolayComplementaryArrayPair A B ∧
        (∀ τ₁ τ₂ : ℤ, |τ₁| < (Z₁ : ℤ) → |τ₂| < (Z₂ : ℤ) → (τ₁, τ₂) ≠ (0, 0) →
          Matrix.periodicAutoCorr2D A τ₁ τ₂ = 0 ∧ Matrix.periodicAutoCorr2D B τ₁ τ₂ = 0) ∧
        (∀ τ₁ τ₂ : ℤ, |τ₁| < (Z₁ : ℤ) → |τ₂| < (Z₂ : ℤ) →
          Matrix.periodicCrossCorr2D A B τ₁ τ₂ = 0)) := by
  rfl

/-- Characterization of `IsGolayComplementaryArrayPairRectZCZ`. -/
theorem isGolayComplementaryArrayPairRectZCZ_iff [NeZero M] [NeZero N] {Z₁ Z₂ : ℕ}
    {A B : Matrix (Fin M) (Fin N) ℂ} :
    IsGolayComplementaryArrayPairRectZCZ Z₁ Z₂ A B ↔
      IsGolayComplementaryArrayPair A B ∧
        (∀ τ₁ τ₂ : ℤ, |τ₁| < (Z₁ : ℤ) → |τ₂| < (Z₂ : ℤ) → (τ₁, τ₂) ≠ (0, 0) →
          Matrix.periodicAutoCorr2D A τ₁ τ₂ = 0 ∧ Matrix.periodicAutoCorr2D B τ₁ τ₂ = 0) ∧
        (∀ τ₁ τ₂ : ℤ, |τ₁| < (Z₁ : ℤ) → |τ₂| < (Z₂ : ℤ) →
          Matrix.periodicCrossCorr2D A B τ₁ τ₂ = 0) := by
  rfl

/-- An `(M × N, Zmin)`-GCAP: a GCAP `(A, B)` with square two-dimensional periodic ZCZ
`Zmin × Zmin`. -/
def IsGolayComplementaryArrayPairZCZ [NeZero M] [NeZero N] (Zmin : ℕ)
    (A B : Matrix (Fin M) (Fin N) ℂ) : Prop :=
  IsGolayComplementaryArrayPairRectZCZ Zmin Zmin A B

/-- Definitional equation for `IsGolayComplementaryArrayPairZCZ`. -/
theorem isGolayComplementaryArrayPairZCZ_def [NeZero M] [NeZero N] (Zmin : ℕ)
    (A B : Matrix (Fin M) (Fin N) ℂ) :
    IsGolayComplementaryArrayPairZCZ Zmin A B =
      IsGolayComplementaryArrayPairRectZCZ Zmin Zmin A B := by
  rfl

/-- Transposing a GCAP with rectangular ZCZ `Z₁ × Z₂` yields a GCAP with rectangular ZCZ
`Z₂ × Z₁`. -/
theorem IsGolayComplementaryArrayPairRectZCZ.transpose [NeZero M] [NeZero N] {Z₁ Z₂ : ℕ}
    {A B : Matrix (Fin M) (Fin N) ℂ}
    (h : IsGolayComplementaryArrayPairRectZCZ Z₁ Z₂ A B) :
    IsGolayComplementaryArrayPairRectZCZ Z₂ Z₁ A.transpose B.transpose := by
  refine ⟨h.1.transpose, fun τ₁ τ₂ h₁ h₂ hne ↦ ?_, fun τ₁ τ₂ h₁ h₂ ↦ ?_⟩
  · rw [Matrix.periodicAutoCorr2D_transpose, Matrix.periodicAutoCorr2D_transpose]
    exact h.2.1 τ₂ τ₁ h₂ h₁ (fun h0 ↦ hne (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)))
  · rw [Matrix.periodicCrossCorr2D_transpose]
    exact h.2.2 τ₂ τ₁ h₂ h₁

/-- Monotonicity of `IsGolayComplementaryArrayPairRectZCZ` in the zone dimensions. -/
theorem IsGolayComplementaryArrayPairRectZCZ.mono [NeZero M] [NeZero N] {Z₁ Z₂ Z₁' Z₂' : ℕ}
    (h₁ : Z₁' ≤ Z₁) (h₂ : Z₂' ≤ Z₂) {A B : Matrix (Fin M) (Fin N) ℂ}
    (h : IsGolayComplementaryArrayPairRectZCZ Z₁ Z₂ A B) :
    IsGolayComplementaryArrayPairRectZCZ Z₁' Z₂' A B := by
  refine ⟨h.1, fun τ₁ τ₂ hτ₁ hτ₂ hne ↦ h.2.1 τ₁ τ₂ ?_ ?_ hne,
    fun τ₁ τ₂ hτ₁ hτ₂ ↦ h.2.2 τ₁ τ₂ ?_ ?_⟩ <;> omega

/-- An `(N, Zmin)`-GCP: a unimodular one-dimensional Golay complementary pair `(a, b)` of length
`N ≥ 1` whose periodic autocorrelations vanish for `0 < |τ| < Zmin` and whose periodic
cross-correlation vanishes for `|τ| < Zmin`. -/
def IsGolayComplementaryPairZCZ [NeZero N] (Zmin : ℕ) (a b : Fin N → ℂ) : Prop :=
  IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧ IsGolayComplementaryPair a b ∧
    (∀ τ : ℤ, |τ| < (Zmin : ℤ) → τ ≠ 0 →
      (∑ j : Fin N, a j * star (a (PaperLib.Fin.cyclicShift j τ))) = 0 ∧
      (∑ j : Fin N, b j * star (b (PaperLib.Fin.cyclicShift j τ))) = 0) ∧
    (∀ τ : ℤ, |τ| < (Zmin : ℤ) →
      (∑ j : Fin N, a j * star (b (PaperLib.Fin.cyclicShift j τ))) = 0)

/-- Definitional equation for `IsGolayComplementaryPairZCZ`. -/
theorem isGolayComplementaryPairZCZ_def [NeZero N] (Zmin : ℕ) (a b : Fin N → ℂ) :
    IsGolayComplementaryPairZCZ Zmin a b =
      (IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧ IsGolayComplementaryPair a b ∧
        (∀ τ : ℤ, |τ| < (Zmin : ℤ) → τ ≠ 0 →
          (∑ j : Fin N, a j * star (a (PaperLib.Fin.cyclicShift j τ))) = 0 ∧
          (∑ j : Fin N, b j * star (b (PaperLib.Fin.cyclicShift j τ))) = 0) ∧
        (∀ τ : ℤ, |τ| < (Zmin : ℤ) →
          (∑ j : Fin N, a j * star (b (PaperLib.Fin.cyclicShift j τ))) = 0)) := by
  rfl

/-- A `1 × N` GCAP with rectangular ZCZ `1 × Zmin` reduces to a one-dimensional `(N, Zmin)`-GCP. -/
theorem isGolayComplementaryArrayPairRectZCZ_one_row_iff [NeZero N] (Zmin : ℕ)
    (a b : Fin N → ℂ) :
    IsGolayComplementaryArrayPairRectZCZ 1 Zmin
      (Matrix.of fun (_ : Fin 1) j ↦ a j)
      (Matrix.of fun (_ : Fin 1) j ↦ b j) ↔
      IsGolayComplementaryPairZCZ Zmin a b := by
  rw [isGolayComplementaryArrayPairRectZCZ_iff, isGolayComplementaryPairZCZ_def,
    isGolayComplementaryArrayPair_one_row_iff]
  simp only [Matrix.periodicAutoCorr2D_apply, Matrix.periodicCrossCorr2D_apply,
    Fin.sum_univ_one, Matrix.of_apply]
  refine ⟨fun ⟨hgcp, hauto, hcross⟩ ↦ ⟨hgcp.1, hgcp.2.1, hgcp.2.2, ?_, ?_⟩,
    fun ⟨ha, hb, hgcp, hauto, hcross⟩ ↦ ⟨⟨ha, hb, hgcp⟩, ?_, ?_⟩⟩
  · intro τ hτ hne
    exact hauto 0 τ (by simp) hτ (by simp [hne])
  · intro τ hτ
    exact hcross 0 τ (by simp) hτ
  · intro τ₁ τ₂ h₁ h₂ hne
    have hτ₁ : τ₁ = 0 := by
      have habs : -1 < τ₁ ∧ τ₁ < 1 := abs_lt.mp (by simpa using h₁)
      omega
    subst hτ₁
    have hτ₂ : τ₂ ≠ 0 := fun h ↦ hne (Prod.ext rfl h)
    exact hauto τ₂ h₂ hτ₂
  · intro τ₁ τ₂ h₁ h₂
    have hτ₁ : τ₁ = 0 := by
      have habs : -1 < τ₁ ∧ τ₁ < 1 := abs_lt.mp (by simpa using h₁)
      omega
    subst hτ₁
    exact hcross τ₂ h₂

end ArrayPair

end PaperLib.InformationTheory.GolayComplementary
