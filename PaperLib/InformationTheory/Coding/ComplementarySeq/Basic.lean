module

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Aperiodic Correlation and Complementary Sequence Families

This module develops the foundational theory of aperiodic correlation functions, complementary
sequence families, and modular phase-coded sequences on `Fin L → ℂ` in namespace
`PaperLib.InformationTheory.ComplementarySeq`.

## Main definitions

* `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr`: aperiodic cross-correlation
  and autocorrelation on `Fin L → ℂ`.
* `PaperLib.InformationTheory.ComplementarySeq.IsGolayComplementarySet`,
  `PaperLib.InformationTheory.ComplementarySeq.IsGolayComplementaryPair`,
  `PaperLib.InformationTheory.ComplementarySeq.IsMultipleShiftComplementarySet`,
  `PaperLib.InformationTheory.ComplementarySeq.IsTypeIIZComplementarySet`: Golay, multiple-shift,
  and type-II Z-complementary sequence family predicates.
* `PaperLib.InformationTheory.ComplementarySeq.phaseCode`: modular phase-coded sequence over
  `ZMod lam` via `ZMod.stdAddChar`.
* `PaperLib.InformationTheory.ComplementarySeq.golayPairTwo`: canonical length-`2` Golay
  complementary pair `((1, 1), (1, -1))`.

## Main results

* `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_eq_double_sum`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_of_nonneg`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_of_neg`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_of_le_abs`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_neg`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr_neg`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_zero_eq_sum`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr_zero_eq_sum_norm_sq`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr_zero_of_norm_eq_one`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_add_left`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_add_right`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_smul_left`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr_smul_right`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr_star`: algebraic representations,
  conjugate reflection symmetry, zero-lag energy, and sesquilinearity.
* `PaperLib.InformationTheory.ComplementarySeq.isMultipleShiftComplementarySet_one_iff`,
  `PaperLib.InformationTheory.ComplementarySeq.isMultipleShiftComplementarySet_iff_pos`,
  `PaperLib.InformationTheory.ComplementarySeq.isTypeIIZComplementarySet_iff_pos`,
  `PaperLib.InformationTheory.ComplementarySeq.isTypeIIZComplementarySet_of_forall_gt`,
  `PaperLib.InformationTheory.ComplementarySeq.IsMultipleShiftComplementarySet.star`,
  `PaperLib.InformationTheory.ComplementarySeq.IsGolayComplementarySet.star`: positive-shift
  criteria, `S = 1` reduction, and conjugation invariance.
* `PaperLib.InformationTheory.ComplementarySeq.norm_phaseCode`,
  `PaperLib.InformationTheory.ComplementarySeq.phaseCode_mul_star`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr_phaseCode_of_nonneg`,
  `PaperLib.InformationTheory.ComplementarySeq.stdAddChar_natCast_div_mul`,
  `PaperLib.InformationTheory.ComplementarySeq.sum_stdAddChar_intCast_mul_eq_zero`: unit-modulus
  phase codes and root-of-unity orthogonality.
* `PaperLib.InformationTheory.ComplementarySeq.isGolayComplementaryPair_golayPairTwo`,
  `PaperLib.InformationTheory.ComplementarySeq.not_isGolayComplementaryPair_const_one`: length-`2`
  positive and negative benchmark witnesses.

## References

* M. J. E. Golay, *Complementary series*, IRE Trans. Inform. Theory **7** (1961), no. 2, 82–87,
  doi:10.1109/TIT.1961.1057620.
* C.-C. Tseng and C. L. Liu, *Complementary sets of sequences*, IEEE Trans. Inform. Theory **18**
  (1972), no. 5, 644–652, doi:10.1109/TIT.1972.1054860.
* S. W. Golomb and G. Gong, *Signal Design for Good Correlation: For Wireless Communication,
  Cryptography, and Radar*, Cambridge University Press, 2005, ISBN 978-0-521-82104-9,
  doi:10.1017/CBO9780511546907.
* Abhishek Roy, Sudhan Majhi, *Direct Constructions of Multiple Shift Complementary Sets of
  Flexible Lengths*, arXiv:2305.04698 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory.ComplementarySeq

/-! ### Private Complex Norm and Character Helpers -/

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hnorm : ‖ZMod.stdAddChar a‖ = 1 := (ZMod.stdAddChar (N := N)).norm_apply a
  have hne : ZMod.stdAddChar a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  apply mul_left_cancel₀ hne
  have hmul : ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
    rw [mul_star_eq_ofReal_norm_sq, hnorm]
    simp
  rw [hmul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

end PrivateHelpers

/-! ### Aperiodic Cross-Correlation and Autocorrelation -/

section AperiodicCorrelation

/-- Aperiodic cross-correlation $\rho(\mathbf{a}, \mathbf{b})(\tau)$ of two complex sequences
`a b : Fin L → ℂ` at integer lag `τ : ℤ`. -/
def aperiodicCrossCorr {L : ℕ} (a b : Fin L → ℂ) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ < L then
    ∑ i : Fin L, if hi : i.val + τ.toNat < L then a i * star (b ⟨i.val + τ.toNat, hi⟩) else 0
  else if -(L : ℤ) < τ ∧ τ < 0 then
    ∑ i : Fin L,
      if hi : i.val + (-τ).toNat < L then a ⟨i.val + (-τ).toNat, hi⟩ * star (b i) else 0
  else
    0

/-- Function-level definitional formula for
`PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr`. -/
theorem aperiodicCrossCorr_def {L : ℕ} (a b : Fin L → ℂ) :
    aperiodicCrossCorr a b = fun τ : ℤ ↦
      if 0 ≤ τ ∧ τ < L then
        ∑ i : Fin L, if hi : i.val + τ.toNat < L then a i * star (b ⟨i.val + τ.toNat, hi⟩) else 0
      else if -(L : ℤ) < τ ∧ τ < 0 then
        ∑ i : Fin L,
          if hi : i.val + (-τ).toNat < L then a ⟨i.val + (-τ).toNat, hi⟩ * star (b i) else 0
      else
        0 := by rfl

/-- Pointwise evaluation formula for
`PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr`. -/
@[simp, grind =]
theorem aperiodicCrossCorr_apply {L : ℕ} (a b : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a b τ =
      if 0 ≤ τ ∧ τ < L then
        ∑ i : Fin L, if hi : i.val + τ.toNat < L then a i * star (b ⟨i.val + τ.toNat, hi⟩) else 0
      else if -(L : ℤ) < τ ∧ τ < 0 then
        ∑ i : Fin L,
          if hi : i.val + (-τ).toNat < L then a ⟨i.val + (-τ).toNat, hi⟩ * star (b i) else 0
      else
        0 := by rfl

/-- Aperiodic autocorrelation $\rho(\mathbf{a})(\tau) = \rho(\mathbf{a}, \mathbf{a})(\tau)$ of a
complex sequence `a : Fin L → ℂ` at integer lag `τ : ℤ`. -/
def aperiodicAutoCorr {L : ℕ} (a : Fin L → ℂ) (τ : ℤ) : ℂ :=
  aperiodicCrossCorr a a τ

/-- Function-level definitional formula for
`PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr`. -/
theorem aperiodicAutoCorr_def {L : ℕ} (a : Fin L → ℂ) :
    aperiodicAutoCorr a = aperiodicCrossCorr a a := by rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr` in terms
of `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr`. -/
@[grind =]
theorem aperiodicAutoCorr_apply {L : ℕ} (a : Fin L → ℂ) (τ : ℤ) :
    aperiodicAutoCorr a τ = aperiodicCrossCorr a a τ := by rfl

/-- Double-sum representation of `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr`:
$\rho(\mathbf{a}, \mathbf{b})(\tau) = \sum_{i, j} \mathbf{1}_{\{j - i = \tau\}} a_i \overline{b_j}$.
-/
theorem aperiodicCrossCorr_eq_double_sum {L : ℕ} (a b : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a b τ =
      ∑ i : Fin L, ∑ j : Fin L, if (j : ℤ) - (i : ℤ) = τ then a i * star (b j) else 0 := by
  rw [aperiodicCrossCorr_apply]
  split_ifs with hpos hneg
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · have hj₀ : ∀ j : Fin L, ((j : ℤ) - (i : ℤ) = τ) ↔ j = ⟨i.val + τ.toNat, hi⟩ :=
        fun j ↦ by
          rw [Fin.ext_iff]
          dsimp
          omega
      simp [hj₀]
    · symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (j : ℤ) - (i : ℤ) ≠ τ := by omega
      simp [hne]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · have hi₀ : ∀ i : Fin L, ((j : ℤ) - (i : ℤ) = τ) ↔ i = ⟨j.val + (-τ).toNat, hj⟩ :=
        fun i ↦ by
          rw [Fin.ext_iff]
          dsimp
          omega
      simp [hi₀]
    · symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (j : ℤ) - (i : ℤ) ≠ τ := by omega
      simp [hne]
  · symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (j : ℤ) - (i : ℤ) ≠ τ := by omega
    simp [hne]

/-- `Finset.range` summation formula for
`PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr` at non-negative lags `0 ≤ τ`. -/
theorem aperiodicCrossCorr_of_nonneg {L : ℕ} (a b : Fin L → ℂ) {τ : ℤ} (hτ : 0 ≤ τ) :
    aperiodicCrossCorr a b τ =
      ∑ i ∈ Finset.range (L - τ.toNat),
        if hi : i + τ.toNat < L then
          a ⟨i, Nat.lt_of_add_right_lt hi⟩ * star (b ⟨i + τ.toNat, hi⟩)
        else 0 := by
  rw [aperiodicCrossCorr_apply]
  split_ifs with hpos hneg
  · let g : ℕ → ℂ := fun i ↦
      if hi : i + τ.toNat < L then
        a ⟨i, Nat.lt_of_add_right_lt hi⟩ * star (b ⟨i + τ.toNat, hi⟩)
      else 0
    change ∑ i : Fin L, g i.val = ∑ i ∈ Finset.range (L - τ.toNat), g i
    rw [Fin.sum_univ_eq_sum_range g]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le L τ.toNat)) fun i _ hi_not ↦ ?_
    have hi_ge : L - τ.toNat ≤ i := by
      rw [Finset.mem_range, not_lt] at hi_not
      exact hi_not
    have hnot : ¬ (i + τ.toNat < L) := by omega
    simp [g, hnot]
  · omega
  · have hsub : L - τ.toNat = 0 := by omega
    rw [hsub, Finset.range_zero, Finset.sum_empty]

/-- `Finset.range` summation formula for
`PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr` at negative lags `τ < 0`. -/
theorem aperiodicCrossCorr_of_neg {L : ℕ} (a b : Fin L → ℂ) {τ : ℤ} (hτ : τ < 0) :
    aperiodicCrossCorr a b τ =
      ∑ i ∈ Finset.range (L - (-τ).toNat),
        if hi : i + (-τ).toNat < L then
          a ⟨i + (-τ).toNat, hi⟩ * star (b ⟨i, Nat.lt_of_add_right_lt hi⟩)
        else 0 := by
  rw [aperiodicCrossCorr_apply]
  split_ifs with hpos hneg
  · omega
  · let g : ℕ → ℂ := fun i ↦
      if hi : i + (-τ).toNat < L then
        a ⟨i + (-τ).toNat, hi⟩ * star (b ⟨i, Nat.lt_of_add_right_lt hi⟩)
      else 0
    change ∑ i : Fin L, g i.val = ∑ i ∈ Finset.range (L - (-τ).toNat), g i
    rw [Fin.sum_univ_eq_sum_range g]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le L (-τ).toNat))
      fun i _ hi_not ↦ ?_
    have hi_ge : L - (-τ).toNat ≤ i := by
      rw [Finset.mem_range, not_lt] at hi_not
      exact hi_not
    have hnot : ¬ (i + (-τ).toNat < L) := by omega
    simp [g, hnot]
  · have hsub : L - (-τ).toNat = 0 := by omega
    rw [hsub, Finset.range_zero, Finset.sum_empty]

/-- Vanishing of `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr` whenever `(L : ℤ)
≤ |τ|`. -/
theorem aperiodicCrossCorr_of_le_abs {L : ℕ} (a b : Fin L → ℂ) {τ : ℤ} (hτ : (L : ℤ) ≤ |τ|) :
    aperiodicCrossCorr a b τ = 0 := by
  rw [aperiodicCrossCorr_apply]
  rcases le_abs.mp hτ with hτL | hτL <;> split_ifs <;> first | rfl | omega

/-- Vanishing of `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr` whenever `(L : ℤ) ≤
|τ|`. -/
theorem aperiodicAutoCorr_of_le_abs {L : ℕ} (a : Fin L → ℂ) {τ : ℤ} (hτ : (L : ℤ) ≤ |τ|) :
    aperiodicAutoCorr a τ = 0 :=
  aperiodicCrossCorr_of_le_abs a a hτ

/-- Conjugate reflection symmetry of
`PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr`: $\rho(\mathbf{a},
\mathbf{b})(-\tau) = \overline{\rho(\mathbf{b}, \mathbf{a})(\tau)}$. -/
theorem aperiodicCrossCorr_neg {L : ℕ} (a b : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a b (-τ) = star (aperiodicCrossCorr b a τ) := by
  rw [aperiodicCrossCorr_eq_double_sum, aperiodicCrossCorr_eq_double_sum, star_sum,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : (i : ℤ) - (j : ℤ) = -τ
  · have h2 : (j : ℤ) - (i : ℤ) = τ := by omega
    simp [h1, h2, star_mul', mul_comm]
  · have h2 : (j : ℤ) - (i : ℤ) ≠ τ := by omega
    simp [h1, h2]

/-- Conjugate reflection symmetry of
`PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr`: $\rho(\mathbf{a})(-\tau) =
\overline{\rho(\mathbf{a})(\tau)}$. -/
theorem aperiodicAutoCorr_neg {L : ℕ} (a : Fin L → ℂ) (τ : ℤ) :
    aperiodicAutoCorr a (-τ) = star (aperiodicAutoCorr a τ) :=
  aperiodicCrossCorr_neg a a τ

/-- Zero-lag evaluation of `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr`:
$\rho(\mathbf{a}, \mathbf{b})(0) = \sum_{i = 0}^{L - 1} a_i \overline{b_i}$. -/
theorem aperiodicCrossCorr_zero_eq_sum {L : ℕ} (a b : Fin L → ℂ) :
    aperiodicCrossCorr a b 0 = ∑ i : Fin L, a i * star (b i) := by
  rw [aperiodicCrossCorr_apply]
  split_ifs with hpos hneg
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · omega
  · have hL : L = 0 := by omega
    subst hL
    simp

/-- Zero-lag evaluation of `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr` as the
$\ell^2$ energy $\sum_{i = 0}^{L - 1} \|a_i\|^2$. -/
theorem aperiodicAutoCorr_zero_eq_sum_norm_sq {L : ℕ} (a : Fin L → ℂ) :
    aperiodicAutoCorr a 0 = ∑ i : Fin L, ((‖a i‖ : ℝ) : ℂ) ^ 2 := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_zero_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_star_eq_ofReal_norm_sq (a i)

/-- Zero-lag autocorrelation of a sequence with entrywise unit norm `‖a i‖ = 1` equals `L`. -/
theorem aperiodicAutoCorr_zero_of_norm_eq_one {L : ℕ} (a : Fin L → ℂ)
    (ha : ∀ i : Fin L, ‖a i‖ = 1) :
    aperiodicAutoCorr a 0 = L := by
  rw [aperiodicAutoCorr_zero_eq_sum_norm_sq]
  have h1 : ∀ i : Fin L, ((‖a i‖ : ℝ) : ℂ) ^ 2 = 1 := fun i ↦ by
    rw [ha i]
    simp
  simp [h1]

/-- Aperiodic cross-correlation with `0` on the left vanishes identically. -/
@[simp]
theorem aperiodicCrossCorr_zero_left {L : ℕ} (b : Fin L → ℂ) :
    aperiodicCrossCorr 0 b = 0 := by
  ext τ
  rw [aperiodicCrossCorr_eq_double_sum]
  simp

/-- Aperiodic cross-correlation with `0` on the right vanishes identically. -/
@[simp]
theorem aperiodicCrossCorr_zero_right {L : ℕ} (a : Fin L → ℂ) :
    aperiodicCrossCorr a 0 = 0 := by
  ext τ
  rw [aperiodicCrossCorr_eq_double_sum]
  simp

/-- Additivity of `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr` in its first
sequence argument. -/
theorem aperiodicCrossCorr_add_left {L : ℕ} (a₁ a₂ b : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr (a₁ + a₂) b τ =
      aperiodicCrossCorr a₁ b τ + aperiodicCrossCorr a₂ b τ := by
  simp only [aperiodicCrossCorr_eq_double_sum, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Additivity of `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr` in its second
sequence argument. -/
theorem aperiodicCrossCorr_add_right {L : ℕ} (a b₁ b₂ : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a (b₁ + b₂) τ =
      aperiodicCrossCorr a b₁ τ + aperiodicCrossCorr a b₂ τ := by
  simp only [aperiodicCrossCorr_eq_double_sum, Pi.add_apply, star_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Complex linearity of `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr` in its
first sequence argument. -/
theorem aperiodicCrossCorr_smul_left {L : ℕ} (c : ℂ) (a b : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr (c • a) b τ = c * aperiodicCrossCorr a b τ := by
  simp only [aperiodicCrossCorr_eq_double_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Conjugate-linear homogeneity of `PaperLib.InformationTheory.ComplementarySeq.aperiodicCrossCorr`
in its second sequence argument. -/
theorem aperiodicCrossCorr_smul_right {L : ℕ} (c : ℂ) (a b : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a (c • b) τ = star c * aperiodicCrossCorr a b τ := by
  simp only [aperiodicCrossCorr_eq_double_sum, Pi.smul_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Pointwise complex conjugation conjugates
`PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr`. -/
theorem aperiodicAutoCorr_star {L : ℕ} (a : Fin L → ℂ) (τ : ℤ) :
    aperiodicAutoCorr (fun i ↦ star (a i)) τ = star (aperiodicAutoCorr a τ) := by
  simp only [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_double_sum, star_sum, star_star]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [star_mul', star_star, mul_comm]
  · simp

end AperiodicCorrelation

/-! ### Complementary Sequence Sets and Pairs -/

section ComplementarySets

/-- An $M$-tuple `A : Fin M → Fin L → ℂ` of complex sequences of length `L` is a Golay
complementary set (GCS) if the sum of their aperiodic autocorrelations vanishes at every non-zero
integer lag `τ ≠ 0`. -/
def IsGolayComplementarySet {M L : ℕ} (A : Fin M → Fin L → ℂ) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0

/-- Definitional unfolding equation for
`PaperLib.InformationTheory.ComplementarySeq.IsGolayComplementarySet`. -/
theorem isGolayComplementarySet_def {M L : ℕ} (A : Fin M → Fin L → ℂ) :
    IsGolayComplementarySet A =
      ∀ τ : ℤ, τ ≠ 0 → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := by rfl

/-- Logical equivalence characterizing
`PaperLib.InformationTheory.ComplementarySeq.IsGolayComplementarySet`. -/
@[grind =]
theorem isGolayComplementarySet_iff {M L : ℕ} {A : Fin M → Fin L → ℂ} :
    IsGolayComplementarySet A ↔
      ∀ τ : ℤ, τ ≠ 0 → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := by rfl

/-- A pair `(a, b)` of complex sequences of length `L` is a Golay complementary pair (GCP) if
`(a, b)` forms a $2$-sequence Golay complementary set. -/
def IsGolayComplementaryPair {L : ℕ} (a b : Fin L → ℂ) : Prop :=
  IsGolayComplementarySet (Fin.cases a (fun _ ↦ b) : Fin 2 → Fin L → ℂ)

/-- Definitional unfolding equation for
`PaperLib.InformationTheory.ComplementarySeq.IsGolayComplementaryPair`. -/
theorem isGolayComplementaryPair_def {L : ℕ} (a b : Fin L → ℂ) :
    IsGolayComplementaryPair a b =
      IsGolayComplementarySet (Fin.cases a (fun _ ↦ b) : Fin 2 → Fin L → ℂ) := by rfl

/-- Characterization of `PaperLib.InformationTheory.ComplementarySeq.IsGolayComplementaryPair` via
the sum of the two autocorrelations at every non-zero integer lag `τ ≠ 0`. -/
@[grind =]
theorem isGolayComplementaryPair_iff {L : ℕ} {a b : Fin L → ℂ} :
    IsGolayComplementaryPair a b ↔
      ∀ τ : ℤ, τ ≠ 0 → aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0 := by
  rw [isGolayComplementaryPair_def, isGolayComplementarySet_iff]
  have h0 : Fin.cases (motive := fun _ ↦ Fin L → ℂ) a (fun _ ↦ b) 0 = a :=
    @Fin.cases_zero 1 (fun _ ↦ Fin L → ℂ) a (fun _ ↦ b)
  have h1 : Fin.cases (motive := fun _ ↦ Fin L → ℂ) a (fun _ ↦ b) 1 = b :=
    @Fin.cases_succ 1 (fun _ ↦ Fin L → ℂ) a (fun _ ↦ b) 0
  simp [Fin.sum_univ_two, h0, h1]

/-- An $M$-tuple `A : Fin M → Fin L → ℂ` is an $(M, L, S)$-multiple shift complementary set (MSCS)
if `0 < S` and the sum of the aperiodic autocorrelations vanishes at every non-zero integer lag
divisible by `S`. -/
def IsMultipleShiftComplementarySet (M L S : ℕ) (A : Fin M → Fin L → ℂ) : Prop :=
  0 < S ∧ ∀ τ : ℤ, τ ≠ 0 → (S : ℤ) ∣ τ → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0

/-- Definitional unfolding equation for
`PaperLib.InformationTheory.ComplementarySeq.IsMultipleShiftComplementarySet`. -/
theorem isMultipleShiftComplementarySet_def (M L S : ℕ) (A : Fin M → Fin L → ℂ) :
    IsMultipleShiftComplementarySet M L S A =
      (0 < S ∧ ∀ τ : ℤ, τ ≠ 0 → (S : ℤ) ∣ τ →
        ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0) := by rfl

/-- Logical equivalence characterizing
`PaperLib.InformationTheory.ComplementarySeq.IsMultipleShiftComplementarySet`. -/
@[grind =]
theorem isMultipleShiftComplementarySet_iff {M L S : ℕ} {A : Fin M → Fin L → ℂ} :
    IsMultipleShiftComplementarySet M L S A ↔
      0 < S ∧ ∀ τ : ℤ, τ ≠ 0 → (S : ℤ) ∣ τ →
        ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := by rfl

/-- An $M$-tuple `A : Fin M → Fin L → ℂ` is a type-II $(M, L, Z)$-Z-complementary set (ZCS) if
`0 < Z` and the sum of the aperiodic autocorrelations vanishes for all integer lags `τ` in the
tail zero-correlation zone `L - Z < |τ| < L`. -/
def IsTypeIIZComplementarySet (M L Z : ℕ) (A : Fin M → Fin L → ℂ) : Prop :=
  0 < Z ∧ ∀ τ : ℤ, ((L : ℤ) - (Z : ℤ) < |τ| ∧ |τ| < (L : ℤ)) →
    ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0

/-- Definitional unfolding equation for
`PaperLib.InformationTheory.ComplementarySeq.IsTypeIIZComplementarySet`. -/
theorem isTypeIIZComplementarySet_def (M L Z : ℕ) (A : Fin M → Fin L → ℂ) :
    IsTypeIIZComplementarySet M L Z A =
      (0 < Z ∧ ∀ τ : ℤ, ((L : ℤ) - (Z : ℤ) < |τ| ∧ |τ| < (L : ℤ)) →
        ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0) := by rfl

/-- Logical equivalence characterizing
`PaperLib.InformationTheory.ComplementarySeq.IsTypeIIZComplementarySet`. -/
@[grind =]
theorem isTypeIIZComplementarySet_iff {M L Z : ℕ} {A : Fin M → Fin L → ℂ} :
    IsTypeIIZComplementarySet M L Z A ↔
      0 < Z ∧ ∀ τ : ℤ, ((L : ℤ) - (Z : ℤ) < |τ| ∧ |τ| < (L : ℤ)) →
        ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := by rfl

/-- An $(M, L, 1)$-multiple shift complementary set is equivalent to an $(M, L)$-Golay
complementary set. -/
theorem isMultipleShiftComplementarySet_one_iff {M L : ℕ} {A : Fin M → Fin L → ℂ} :
    IsMultipleShiftComplementarySet M L 1 A ↔ IsGolayComplementarySet A := by
  rw [isMultipleShiftComplementarySet_iff, isGolayComplementarySet_iff]
  simp

private lemma sum_aperiodicAutoCorr_eq_zero_of_neg {M L : ℕ} (A : Fin M → Fin L → ℂ) (τ : ℤ)
    (h : ∑ i : Fin M, aperiodicAutoCorr (A i) (-τ) = 0) :
    ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := by
  have hconj : ∑ i : Fin M, aperiodicAutoCorr (A i) τ =
      star (∑ i : Fin M, aperiodicAutoCorr (A i) (-τ)) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← aperiodicAutoCorr_neg, neg_neg]
  rw [hconj, h, star_zero]

/-- Positive-lag characterization of
`PaperLib.InformationTheory.ComplementarySeq.IsMultipleShiftComplementarySet`: it
suffices to check integer lags `0 < τ < L` divisible by `S`. -/
theorem isMultipleShiftComplementarySet_iff_pos {M L S : ℕ} {A : Fin M → Fin L → ℂ} :
    IsMultipleShiftComplementarySet M L S A ↔
      0 < S ∧ ∀ τ : ℤ, 0 < τ → τ < L → (S : ℤ) ∣ τ →
        ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := by
  rw [isMultipleShiftComplementarySet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h τ hτ₀ _ hdvd ↦ h τ hτ₀.ne' hdvd, ?_⟩
  intro h τ hτ hdvd
  by_cases hle : (L : ℤ) ≤ |τ|
  · exact Finset.sum_eq_zero fun i _ ↦ aperiodicAutoCorr_of_le_abs (A i) hle
  · rw [not_le, abs_lt] at hle
    rcases lt_or_gt_of_ne hτ with hneg | hpos
    · exact sum_aperiodicAutoCorr_eq_zero_of_neg A τ
        (h (-τ) (by omega) (by omega) (dvd_neg.mpr hdvd))
    · exact h τ hpos hle.2 hdvd

/-- Positive-lag characterization of
`PaperLib.InformationTheory.ComplementarySeq.IsTypeIIZComplementarySet` for `Z ≤ L`: it suffices to
check positive integer lags `τ > 0` with `L - Z < τ < L`. -/
theorem isTypeIIZComplementarySet_iff_pos {M L Z : ℕ} {A : Fin M → Fin L → ℂ} (hZ : Z ≤ L) :
    IsTypeIIZComplementarySet M L Z A ↔
      0 < Z ∧ ∀ τ : ℤ, 0 < τ → ((L : ℤ) - (Z : ℤ) < τ ∧ τ < (L : ℤ)) →
        ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := by
  rw [isTypeIIZComplementarySet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h τ hτ₀ hbounds ↦ h τ ?_, ?_⟩
  · have habs : |τ| = τ := abs_of_pos hτ₀
    simpa [habs] using hbounds
  · intro h τ hbounds
    have hτ_pos : 0 < |τ| := by omega
    have hτ_ne : τ ≠ 0 := abs_pos.mp hτ_pos
    rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
    · have habs : |τ| = -τ := abs_of_neg hneg
      have hbounds' : (L : ℤ) - (Z : ℤ) < -τ ∧ -τ < (L : ℤ) := by simpa [habs] using hbounds
      exact sum_aperiodicAutoCorr_eq_zero_of_neg A τ (h (-τ) (by omega) hbounds')
    · have habs : |τ| = τ := abs_of_pos hpos
      exact h τ hpos (by simpa [habs] using hbounds)

/-- Sufficient condition for `PaperLib.InformationTheory.ComplementarySeq.IsTypeIIZComplementarySet`
from vanishing of the autocorrelation sum for all integer lags `τ > L - Z`. -/
theorem isTypeIIZComplementarySet_of_forall_gt {M L Z : ℕ} {A : Fin M → Fin L → ℂ}
    (hZ : 0 < Z)
    (h : ∀ τ : ℤ, (L : ℤ) - (Z : ℤ) < τ → ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0) :
    IsTypeIIZComplementarySet M L Z A := by
  refine ⟨hZ, fun τ hbounds ↦ ?_⟩
  rcases le_or_gt 0 τ with hnonneg | hneg
  · have habs : |τ| = τ := abs_of_nonneg hnonneg
    exact h τ (by simpa [habs] using hbounds.1)
  · have habs : |τ| = -τ := abs_of_neg hneg
    have hgt : (L : ℤ) - (Z : ℤ) < -τ := by simpa [habs] using hbounds.1
    exact sum_aperiodicAutoCorr_eq_zero_of_neg A τ (h (-τ) hgt)

/-- Pointwise complex conjugation preserves
`PaperLib.InformationTheory.ComplementarySeq.IsMultipleShiftComplementarySet`.
-/
theorem IsMultipleShiftComplementarySet.star {M L S : ℕ} {A : Fin M → Fin L → ℂ}
    (hA : IsMultipleShiftComplementarySet M L S A) :
    IsMultipleShiftComplementarySet M L S (fun i j ↦ Star.star (A i j)) := by
  refine ⟨hA.1, fun τ hτ hdvd ↦ ?_⟩
  simp_rw [aperiodicAutoCorr_star, ← star_sum, hA.2 τ hτ hdvd, star_zero]

/-- Pointwise complex conjugation preserves
`PaperLib.InformationTheory.ComplementarySeq.IsGolayComplementarySet`. -/
theorem IsGolayComplementarySet.star {M L : ℕ} {A : Fin M → Fin L → ℂ}
    (hA : IsGolayComplementarySet A) :
    IsGolayComplementarySet (fun i j ↦ Star.star (A i j)) := by
  intro τ hτ
  simp_rw [aperiodicAutoCorr_star, ← star_sum, hA τ hτ, star_zero]

end ComplementarySets

/-! ### Phase-Coded Sequences and Modular Roots of Unity -/

section PhaseCodes

/-- Phase-coded complex sequence `i ↦ ZMod.stdAddChar (f i)` associated to `f : Fin L → ZMod lam`.
-/
noncomputable def phaseCode (lam : ℕ) [NeZero lam] {L : ℕ} (f : Fin L → ZMod lam)
    (i : Fin L) : ℂ :=
  ZMod.stdAddChar (f i)

/-- Function-level definitional formula for `PaperLib.InformationTheory.ComplementarySeq.phaseCode`.
-/
theorem phaseCode_def (lam : ℕ) [NeZero lam] {L : ℕ} (f : Fin L → ZMod lam) :
    phaseCode lam f = fun i : Fin L ↦ ZMod.stdAddChar (f i) := by rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.phaseCode`. -/
@[simp, grind =]
theorem phaseCode_apply (lam : ℕ) [NeZero lam] {L : ℕ} (f : Fin L → ZMod lam) (i : Fin L) :
    phaseCode lam f i = ZMod.stdAddChar (f i) := by rfl

/-- Every entry of `PaperLib.InformationTheory.ComplementarySeq.phaseCode` has unit modulus. -/
theorem norm_phaseCode (lam : ℕ) [NeZero lam] {L : ℕ} (f : Fin L → ZMod lam) (i : Fin L) :
    ‖phaseCode lam f i‖ = 1 := by
  rw [phaseCode_apply]
  exact (ZMod.stdAddChar (N := lam)).norm_apply (f i)

/-- Conjugate product identity `phaseCode lam f j * star (phaseCode lam f k) =
ZMod.stdAddChar (f j - f k)`. -/
theorem phaseCode_mul_star (lam : ℕ) [NeZero lam] {L : ℕ} (f : Fin L → ZMod lam) (j k : Fin L) :
    phaseCode lam f j * star (phaseCode lam f k) = ZMod.stdAddChar (f j - f k) := by
  rw [phaseCode_apply, phaseCode_apply, star_stdAddChar, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

/-- Non-negative lag autocorrelation formula for
`PaperLib.InformationTheory.ComplementarySeq.phaseCode`: for `0 ≤ τ`,
$\rho(\psi_\lambda(\mathbf{f}))(\tau) = \sum_{k = 0}^{L - 1 - \tau} \omega_\lambda^{f_k - f_{k +
\tau}}$. -/
theorem aperiodicAutoCorr_phaseCode_of_nonneg (lam : ℕ) [NeZero lam] {L : ℕ}
    (f : Fin L → ZMod lam) {τ : ℤ} (hτ : 0 ≤ τ) :
    aperiodicAutoCorr (phaseCode lam f) τ =
      ∑ k ∈ Finset.range (L - τ.toNat),
        if hk : k + τ.toNat < L then
          ZMod.stdAddChar (f ⟨k, Nat.lt_of_add_right_lt hk⟩ - f ⟨k + τ.toNat, hk⟩)
        else 0 := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ hτ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · exact phaseCode_mul_star lam f ⟨k, Nat.lt_of_add_right_lt hk⟩ ⟨k + τ.toNat, hk⟩
  · rfl

/-- Subgroup character reduction: when `p ∣ lam`, evaluating `ZMod.stdAddChar (N := lam)` at
`(lam / p) * x` equals `ZMod.stdAddChar (N := p)` at `x`. -/
theorem stdAddChar_natCast_div_mul {lam p : ℕ} [NeZero lam] [NeZero p]
    (hp : p ∣ lam) (x : ℤ) :
    ZMod.stdAddChar (N := lam) (((lam / p : ℕ) * x : ℤ) : ZMod lam) =
      ZMod.stdAddChar (N := p) (x : ZMod p) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hdiv : (lam : ℂ) = ((lam / p : ℕ) : ℂ) * (p : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hp).symm
  have hlam_ne : (lam : ℂ) ≠ 0 := NeZero.ne (lam : ℂ)
  have hp_ne : (p : ℂ) ≠ 0 := NeZero.ne (p : ℂ)
  have hdiv_ne : ((lam / p : ℕ) : ℂ) ≠ 0 := by
    rw [hdiv] at hlam_ne
    exact left_ne_zero_of_mul hlam_ne
  have hnum : (((lam / p : ℕ) * x : ℤ) : ℂ) = ((lam / p : ℕ) : ℂ) * (x : ℂ) := by
    rw [Int.cast_mul, Int.cast_natCast]
  congr 1
  rw [hnum, hdiv]
  field_simp

/-- Prime-modulus character orthogonality: for a prime `p` and an integer `d` not divisible by
`p`, the sum of `ZMod.stdAddChar (N := p) (d * γ)` over `γ : Fin p` vanishes. -/
theorem sum_stdAddChar_intCast_mul_eq_zero {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) :
    ∑ γ : Fin p, ZMod.stdAddChar (N := p) ((d * (γ : ℤ) : ℤ) : ZMod p) = 0 := by
  let e : Fin p ≃ ZMod p :=
    ⟨fun γ ↦ (γ.val : ZMod p), fun x ↦ ⟨x.val, x.val_lt⟩,
      fun γ ↦ Fin.ext (ZMod.val_natCast_of_lt γ.isLt),
      fun x ↦ ZMod.natCast_zmod_val x⟩
  have hsum : (∑ γ : Fin p, ZMod.stdAddChar (N := p) ((d * (γ : ℤ) : ℤ) : ZMod p)) =
      ∑ x : ZMod p, ZMod.stdAddChar (N := p) ((d : ZMod p) * x) := by
    refine Fintype.sum_equiv e _ _ fun γ ↦ ?_
    dsimp [e]
    push_cast
    rfl
  rw [hsum]
  have hcop : Nat.Coprime d.natAbs p :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦ hd (Int.natCast_dvd.mpr h)).symm
  have hunit : IsUnit (d.natAbs : ZMod p) := (ZMod.isUnit_iff_coprime d.natAbs p).mpr hcop
  have hnt : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  have hne_abs : (d.natAbs : ZMod p) ≠ 0 := @IsUnit.ne_zero _ _ hnt _ hunit
  have ht : (d : ZMod p) ≠ 0 := by
    rcases Int.natAbs_eq d with h | h
    · have h' : (d : ZMod p) = (d.natAbs : ZMod p) := by
        simpa using congrArg (Int.cast : ℤ → ZMod p) h
      rw [h']
      exact hne_abs
    · have h' : (d : ZMod p) = -(d.natAbs : ZMod p) := by
        simpa using congrArg (Int.cast : ℤ → ZMod p) h
      rw [h']
      exact neg_ne_zero.mpr hne_abs
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ht)

end PhaseCodes

/-! ### Concrete Length-`2` Benchmark Witnesses -/

section Witnesses

/-- Canonical length-`2` Golay complementary pair `((1, 1), (1, -1))` in
`(Fin 2 → ℂ) × (Fin 2 → ℂ)`. -/
def golayPairTwo : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (fun _ ↦ 1, fun i ↦ if i = 0 then 1 else -1)

/-- Definitional unfolding equation for `PaperLib.InformationTheory.ComplementarySeq.golayPairTwo`.
-/
theorem golayPairTwo_def :
    golayPairTwo = (fun _ : Fin 2 ↦ (1 : ℂ), fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1) := by
  rfl

/-- Pointwise evaluation of the first sequence in
`PaperLib.InformationTheory.ComplementarySeq.golayPairTwo`. -/
@[simp, grind =]
theorem golayPairTwo_fst_apply (i : Fin 2) :
    golayPairTwo.1 i = 1 := by rfl

/-- Pointwise evaluation of the second sequence in
`PaperLib.InformationTheory.ComplementarySeq.golayPairTwo`. -/
@[simp, grind =]
theorem golayPairTwo_snd_apply (i : Fin 2) :
    golayPairTwo.2 i = if i = 0 then 1 else -1 := by rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.golayPairTwo`. -/
theorem golayPairTwo_apply (i : Fin 2) :
    golayPairTwo.1 i = 1 ∧ golayPairTwo.2 i = if i = 0 then 1 else -1 :=
  ⟨rfl, rfl⟩

private lemma aperiodicAutoCorr_golayPairTwo_fst_one :
    aperiodicAutoCorr golayPairTwo.1 1 = 1 := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega)]
  have hsub : 2 - (1 : ℤ).toNat = 1 := by decide
  rw [hsub, Finset.sum_range_one]
  simp

private lemma aperiodicAutoCorr_golayPairTwo_snd_one :
    aperiodicAutoCorr golayPairTwo.2 1 = -1 := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega)]
  have hsub : 2 - (1 : ℤ).toNat = 1 := by decide
  rw [hsub, Finset.sum_range_one]
  have h01 : (⟨0 + (1 : ℤ).toNat, by omega⟩ : Fin 2) = 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  split_ifs with h
  · rw [h01]
    simp [h10]
  · exact absurd (by omega) h

/-- The length-`2` pair `PaperLib.InformationTheory.ComplementarySeq.golayPairTwo` (`((1, 1), (1,
-1))`) is a Golay complementary pair. -/
theorem isGolayComplementaryPair_golayPairTwo :
    IsGolayComplementaryPair golayPairTwo.1 golayPairTwo.2 := by
  rw [isGolayComplementaryPair_iff]
  intro τ hτ
  by_cases hle : (2 : ℤ) ≤ |τ|
  · rw [aperiodicAutoCorr_of_le_abs golayPairTwo.1 hle,
      aperiodicAutoCorr_of_le_abs golayPairTwo.2 hle, add_zero]
  · rw [not_le, abs_lt] at hle
    have hcases : τ = 1 ∨ τ = -1 := by omega
    rcases hcases with rfl | rfl
    · rw [aperiodicAutoCorr_golayPairTwo_fst_one, aperiodicAutoCorr_golayPairTwo_snd_one,
        add_neg_cancel]
    · have hneg1 : (-1 : ℤ) = -(1 : ℤ) := rfl
      rw [hneg1, aperiodicAutoCorr_neg, aperiodicAutoCorr_neg,
        aperiodicAutoCorr_golayPairTwo_fst_one, aperiodicAutoCorr_golayPairTwo_snd_one]
      simp

/-- The constant-one pair `(fun _ : Fin 2 ↦ (1 : ℂ), fun _ : Fin 2 ↦ (1 : ℂ))` is not a Golay
complementary pair. -/
theorem not_isGolayComplementaryPair_const_one :
    ¬ IsGolayComplementaryPair (fun _ : Fin 2 ↦ (1 : ℂ)) (fun _ : Fin 2 ↦ (1 : ℂ)) := by
  rw [isGolayComplementaryPair_iff]
  intro h
  have h1 := h 1 (by decide)
  have ha : aperiodicAutoCorr (fun _ : Fin 2 ↦ (1 : ℂ)) 1 = 1 := by
    rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega)]
    have hsub : 2 - (1 : ℤ).toNat = 1 := by decide
    rw [hsub, Finset.sum_range_one]
    simp
  rw [ha] at h1
  norm_num at h1

end Witnesses

end PaperLib.InformationTheory.ComplementarySeq
