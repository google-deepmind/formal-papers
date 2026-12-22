module

public import PaperLib.Combinatorics.LegendrePair.Autocorrelation
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Quaternary Legendre Pairs, Normalization, Spectral Characterization, and the Gray Reduction

Algebraic, Fourier-analytic, and combinatorial theory of quaternary Legendre pairs over
`GaussianInt` (`ℤ[i]`) on finite cyclic groups `ZMod ℓ`:

1. **Fourth roots of unity, quaternary digits, norm-`2` associates, and the pointwise Gray map**
   (`GaussianInt.ofQuatDigit`, `GaussianInt.ofSignPair`, `GaussianInt.graySignPos`,
   `GaussianInt.graySignNeg`): characterization of `unitary GaussianInt` as `{1, i, -1, -i}`,
   coordinate-sum parity, complex `w ^ 4 = 1` bridge, associate reduction of norm-`2` elements to
   `1 + i`, `ZMod 4` digit bijection, and the pointwise Gray bijection on `{1, -1} × {1, -1}`.
2. **Quaternary Legendre pairs, equivalences, normalization, spectral characterization, and
   midpoint equation** (`ZMod.IsQuaternaryLegendrePair`, `ZMod.QLPEquiv`): complex bridge,
   equivalence invariance, zero-shift and sum-norm identities, Kotsireas–Winterhof even-length and
   odd-length normalizations, Wiener–Khinchin spectral characterization with zero-frequency
   sharpness, and the midpoint quadratic Diophantine equation on `ZMod (2 * m)`.
3. **Sequence Gray map, supplementary difference equivalence, and four-row compression**
   (`ZMod.ofSignPairSeq`, `ZMod.grayRowPos`, `ZMod.grayRowNeg`, `ZMod.qlpTwoA`, `ZMod.qlpTwoB`):
   Gray autocorrelation expansion, binary quadruple criterion with an asymmetric `ZMod 3` witness,
   symmetric four-row reduction, equivalence with reversible supplementary difference families,
   even/odd index Gray row sums, four-row divisor compression, and the length-`2` witness.

## Main declarations

* `GaussianInt.mem_unitary_iff_norm_eq_one`, `GaussianInt.mem_unitary_iff`,
  `GaussianInt.toComplex_pow_four_eq_one_iff`, `Complex.pow_four_eq_one_iff_exists_gaussianInt`,
  `GaussianInt.norm_eq_two_iff`, `GaussianInt.exists_mul_eq_one_add_I_of_norm_eq_two`,
  `GaussianInt.ofQuatDigit`, `GaussianInt.surjective_ofQuatDigit`, `GaussianInt.ofSignPair`,
  `GaussianInt.graySignPos`, `GaussianInt.graySignNeg`
* `ZMod.IsQuaternaryLegendrePair`, `ZMod.exists_isQuaternaryLegendrePair_iff_complex`,
  `ZMod.QLPEquiv`, `ZMod.QLPEquiv.equivalence`, `ZMod.QLPEquiv.isQuaternaryLegendrePair_iff`,
  `ZMod.IsQuaternaryLegendrePair.norm_sum_add_norm_sum`,
  `ZMod.IsQuaternaryLegendrePair.exists_qlpEquiv_normalized_even`,
  `ZMod.IsQuaternaryLegendrePair.exists_qlpEquiv_normalized_odd`
* `ZMod.periodicAutocorr_add_eq_neg_two_iff_powerSpectralDensity`,
  `ZMod.exists_complex_psd_eq_without_paf_eq`,
  `ZMod.isQuaternaryLegendrePair_iff_powerSpectralDensity`,
  `ZMod.IsQuaternaryLegendrePair.midpoint_diophantine_eq`
* `ZMod.ofSignPairSeq`, `ZMod.grayRowPos`, `ZMod.grayRowNeg`,
  `ZMod.toComplex_periodicAutocorr_ofSignPairSeq`,
  `ZMod.isQuaternaryLegendrePair_ofSignPairSeq_iff`,
  `ZMod.exists_asymmetric_four_row_paf_not_qlp`,
  `ZMod.isQuaternaryLegendrePair_ofSignPairSeq_iff_of_even`,
  `ZMod.isQuaternaryLegendrePair_normalized_iff_isSupplementaryDifferenceFamily`,
  `ZMod.sum_periodicAutocorr_halfCompress_eq_neg_div`, `ZMod.sum_sq_halfCompress_eq`,
  `ZMod.qlpTwoA`, `ZMod.qlpTwoB`, `ZMod.isQuaternaryLegendrePair_two`

## References

* Nikita Lebedev, *Quaternary Legendre Pairs of Lengths 42, 46, 52, 58, 66, 72, and 80*,
  arXiv:2609.04589 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset ZMod

namespace GaussianInt

/-- An element `z : GaussianInt` belongs to `unitary GaussianInt` if and only if `z.norm = 1`. -/
theorem mem_unitary_iff_norm_eq_one {z : GaussianInt} :
    z ∈ unitary GaussianInt ↔ z.norm = 1 :=
  Zsqrtd.norm_eq_one_iff_mem_unitary.symm

/-- Explicit enumeration of the fourth roots of unity $\mu_4 = \{1, i, -1, -i\}$ in `ℤ[i]`. -/
theorem mem_unitary_iff {z : GaussianInt} :
    z ∈ unitary GaussianInt ↔ z = 1 ∨ z = ⟨0, 1⟩ ∨ z = -1 ∨ z = ⟨0, -1⟩ := by
  rw [mem_unitary_iff_norm_eq_one]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> decide⟩
  rcases z with ⟨a, b⟩; intro hn
  have hnorm : a * a + b * b = 1 := by simpa [Zsqrtd.norm] using hn
  have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;>
    rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl <;> revert hnorm <;> decide

/-- Every `z ∈ unitary GaussianInt` has odd coordinate sum `z.re + z.im`. -/
theorem odd_re_add_im_of_mem_unitary {z : GaussianInt} (hz : z ∈ unitary GaussianInt) :
    Odd (z.re + z.im) := by
  rcases mem_unitary_iff.mp hz with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

/-- For `z : GaussianInt`, `(z : ℂ) ^ 4 = 1` holds if and only if `z ∈ unitary GaussianInt`. -/
theorem toComplex_pow_four_eq_one_iff {z : GaussianInt} :
    (z : ℂ) ^ 4 = 1 ↔ z ∈ unitary GaussianInt := by
  rw [mem_unitary_iff]
  constructor
  · intro h4
    have hnsq : (z.norm : ℝ) ^ 4 = 1 := by rw [intCast_real_norm, ← map_pow, h4, map_one]
    have hnsqZ : z.norm ^ 4 = 1 := by exact_mod_cast hnsq
    have hnn : 0 ≤ z.norm := norm_nonneg z
    have hge : 1 ≤ z.norm := by
      by_contra!; obtain h0 : z.norm = 0 := by omega
      rw [h0] at hnsqZ; norm_num at hnsqZ
    have hle : z.norm ≤ 1 := by
      by_contra!; have h2 : 4 ≤ z.norm ^ 2 := by nlinarith
      nlinarith
    exact mem_unitary_iff.mp (mem_unitary_iff_norm_eq_one.mpr (by omega))
  · rintro (rfl | rfl | rfl | rfl)
    · norm_num [toComplex_one]
    · simp [toComplex_def]
    · norm_num [toComplex_neg, toComplex_one]
    · rw [toComplex_def']; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_add]
      calc (-1 * Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num

/-- Characterization of `{w ∈ ℂ | w ^ 4 = 1}` as the complex image of `unitary GaussianInt`. -/
theorem _root_.Complex.pow_four_eq_one_iff_exists_gaussianInt {w : ℂ} :
    w ^ 4 = 1 ↔ ∃ z ∈ unitary GaussianInt, (z : ℂ) = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨z, hz, hzw⟩ ↦ hzw ▸ toComplex_pow_four_eq_one_iff.mpr hz⟩
  have hfac : (w - 1) * (w + 1) * (w - Complex.I) * (w + Complex.I) = 0 := by
    calc (w - 1) * (w + 1) * (w - Complex.I) * (w + Complex.I)
        = (w ^ 2 - 1) * (w ^ 2 - Complex.I ^ 2) := by ring
      _ = w ^ 4 - 1 := by rw [Complex.I_sq]; ring
      _ = 0 := sub_eq_zero.mpr hw
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨1, mem_unitary_iff.mpr (Or.inl rfl), by rw [toComplex_one, sub_eq_zero.mp h1]⟩
      · refine ⟨-1, mem_unitary_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        rw [toComplex_neg, toComplex_one, eq_neg_of_add_eq_zero_left h2]
    · refine ⟨⟨0, 1⟩, mem_unitary_iff.mpr (Or.inr (Or.inl rfl)), ?_⟩
      rw [sub_eq_zero.mp h3]; simp [toComplex_def]
  · refine ⟨⟨0, -1⟩, mem_unitary_iff.mpr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
    rw [eq_neg_of_add_eq_zero_left h4]; simp [toComplex_def]

/-- Explicit enumeration of the norm-`2` elements `{±1 ± i}` in `GaussianInt`. -/
theorem norm_eq_two_iff {z : GaussianInt} :
    z.norm = 2 ↔ z = ⟨1, 1⟩ ∨ z = ⟨-1, 1⟩ ∨ z = ⟨-1, -1⟩ ∨ z = ⟨1, -1⟩ := by
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> decide⟩
  rcases z with ⟨a, b⟩; intro hn
  have hnorm : a * a + b * b = 2 := by simpa [Zsqrtd.norm] using hn
  have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;>
    rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl <;> revert hnorm <;> decide

/-- Every norm-`2` Gaussian integer scales to `⟨1, 1⟩ = 1 + i` under `unitary GaussianInt`. -/
theorem exists_mul_eq_one_add_I_of_norm_eq_two {z : GaussianInt} (hz : z.norm = 2) :
    ∃ u ∈ unitary GaussianInt, u * z = ⟨1, 1⟩ := by
  rcases norm_eq_two_iff.mp hz with rfl | rfl | rfl | rfl
  · exact ⟨1, mem_unitary_iff.mpr (Or.inl rfl), by decide⟩
  · exact ⟨⟨0, -1⟩, mem_unitary_iff.mpr (Or.inr (Or.inr (Or.inr rfl))), by decide⟩
  · exact ⟨-1, mem_unitary_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
  · exact ⟨⟨0, 1⟩, mem_unitary_iff.mpr (Or.inr (Or.inl rfl)), by decide⟩

/-- Quaternary digit map $\delta : \mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}[i]$, `d ↦ i ^ d.val`. -/
def ofQuatDigit (d : ZMod 4) : GaussianInt := ⟨0, 1⟩ ^ d.val

theorem ofQuatDigit_def (d : ZMod 4) : ofQuatDigit d = ⟨0, 1⟩ ^ d.val := rfl

@[simp, grind =] theorem ofQuatDigit_zero : ofQuatDigit 0 = 1 := rfl

@[simp, grind =] theorem ofQuatDigit_one : ofQuatDigit 1 = ⟨0, 1⟩ := rfl

@[simp, grind =] theorem ofQuatDigit_two : ofQuatDigit 2 = -1 := by decide

@[simp, grind =] theorem ofQuatDigit_three : ofQuatDigit 3 = ⟨0, -1⟩ := by decide

/-- Every quaternary digit `ofQuatDigit d` belongs to `unitary GaussianInt`. -/
theorem ofQuatDigit_mem_unitary (d : ZMod 4) : ofQuatDigit d ∈ unitary GaussianInt := by
  rw [mem_unitary_iff]; fin_cases d <;> decide

private lemma zmod_four_cases (d : ZMod 4) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  have hlt := d.val_lt
  rcases (by omega : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3) with h | h | h | h <;>
    (rw [← ZMod.natCast_zmod_val d, h]; simp)

/-- `GaussianInt.ofQuatDigit` bijects `ZMod 4` onto `unitary GaussianInt`. -/
theorem surjective_ofQuatDigit :
    ∀ z ∈ unitary GaussianInt, ∃! d : ZMod 4, ofQuatDigit d = z := by
  intro z hz; rcases mem_unitary_iff.mp hz with rfl | rfl | rfl | rfl
  · refine ⟨0, ofQuatDigit_zero, fun d hd ↦ ?_⟩
    rcases zmod_four_cases d with rfl | rfl | rfl | rfl <;> revert hd <;> decide
  · refine ⟨1, ofQuatDigit_one, fun d hd ↦ ?_⟩
    rcases zmod_four_cases d with rfl | rfl | rfl | rfl <;> revert hd <;> decide
  · refine ⟨2, ofQuatDigit_two, fun d hd ↦ ?_⟩
    rcases zmod_four_cases d with rfl | rfl | rfl | rfl <;> revert hd <;> decide
  · refine ⟨3, ofQuatDigit_three, fun d hd ↦ ?_⟩
    rcases zmod_four_cases d with rfl | rfl | rfl | rfl <;> revert hd <;> decide

/-- Pointwise Gray map $\Gamma(u, v) = \frac{u + v}{2} + i \frac{u - v}{2}$ into `GaussianInt`. -/
def ofSignPair (u v : ℤ) : GaussianInt := ⟨(u + v) / 2, (u - v) / 2⟩

theorem ofSignPair_def (u v : ℤ) : ofSignPair u v = ⟨(u + v) / 2, (u - v) / 2⟩ := rfl

/-- First inverse Gray coordinate $\rho_+(z) = \mathrm{re}(z) + \mathrm{im}(z)$. -/
def graySignPos (z : GaussianInt) : ℤ := z.re + z.im

theorem graySignPos_def (z : GaussianInt) : graySignPos z = z.re + z.im := rfl

/-- Second inverse Gray coordinate $\rho_-(z) = \mathrm{re}(z) - \mathrm{im}(z)$. -/
def graySignNeg (z : GaussianInt) : ℤ := z.re - z.im

theorem graySignNeg_def (z : GaussianInt) : graySignNeg z = z.re - z.im := rfl

/-- For `u, v ∈ {1, -1}`, `ofSignPair u v` belongs to `unitary GaussianInt`. -/
theorem ofSignPair_mem_unitary {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    ofSignPair u v ∈ unitary GaussianInt := by
  rw [mem_unitary_iff]; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

/-- Complex embedding formula for `GaussianInt.ofSignPair` on `{1, -1} × {1, -1}`. -/
theorem toComplex_ofSignPair {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    ((ofSignPair u v : GaussianInt) : ℂ) = ((u + v : ℂ) / 2) + Complex.I * ((u - v : ℂ) / 2) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    (rw [ofSignPair_def, toComplex_def']; norm_num)

/-- For `z ∈ unitary GaussianInt`, `graySignPos z` lies in `{1, -1}`. -/
theorem graySignPos_eq_one_or_neg_one {z : GaussianInt} (hz : z ∈ unitary GaussianInt) :
    graySignPos z = 1 ∨ graySignPos z = -1 := by
  rcases mem_unitary_iff.mp hz with rfl | rfl | rfl | rfl <;> decide

/-- For `z ∈ unitary GaussianInt`, `graySignNeg z` lies in `{1, -1}`. -/
theorem graySignNeg_eq_one_or_neg_one {z : GaussianInt} (hz : z ∈ unitary GaussianInt) :
    graySignNeg z = 1 ∨ graySignNeg z = -1 := by
  rcases mem_unitary_iff.mp hz with rfl | rfl | rfl | rfl <;> decide

/-- Right-inverse law for the pointwise Gray map on `unitary GaussianInt`. -/
theorem ofSignPair_graySign {z : GaussianInt} (hz : z ∈ unitary GaussianInt) :
    ofSignPair (graySignPos z) (graySignNeg z) = z := by
  rcases mem_unitary_iff.mp hz with rfl | rfl | rfl | rfl <;> decide

/-- First left-inverse law for the pointwise Gray map on `{1, -1} × {1, -1}`. -/
theorem graySignPos_ofSignPair {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    graySignPos (ofSignPair u v) = u := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

/-- Second left-inverse law for the pointwise Gray map on `{1, -1} × {1, -1}`. -/
theorem graySignNeg_ofSignPair {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    graySignNeg (ofSignPair u v) = v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

end GaussianInt

namespace ZMod

private lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (⟨⟨Zsqrtd.re, Zsqrtd.re_zero⟩, Zsqrtd.re_add⟩ : GaussianInt →+ ℤ) f s

private lemma im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum (⟨⟨Zsqrtd.im, Zsqrtd.im_zero⟩, Zsqrtd.im_add⟩ : GaussianInt →+ ℤ) f s

private lemma one_ne_zero_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : (1 : ZMod ℓ) ≠ 0 := by
  intro h10
  have hval : (1 : ZMod ℓ).val = 0 := by rw [h10, val_zero]
  rw [val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval; omega

section EquivRelation

variable {ℓ : ℕ}

/-- Standard quaternary-Legendre-pair equivalence relation on pairs of quaternary sequences
`(ZMod ℓ → GaussianInt) × (ZMod ℓ → GaussianInt)`. -/
inductive QLPEquiv :
    (ZMod ℓ → GaussianInt) × (ZMod ℓ → GaussianInt) →
      (ZMod ℓ → GaussianInt) × (ZMod ℓ → GaussianInt) → Prop
  /-- Reflexivity of `ZMod.QLPEquiv`. -/
  | refl (P : (ZMod ℓ → GaussianInt) × (ZMod ℓ → GaussianInt)) : QLPEquiv P P
  /-- Symmetry of `ZMod.QLPEquiv`. -/
  | symm {P Q} : QLPEquiv P Q → QLPEquiv Q P
  /-- Transitivity of `ZMod.QLPEquiv`. -/
  | trans {P Q R} : QLPEquiv P Q → QLPEquiv Q R → QLPEquiv P R
  /-- Swapping `(A, B) ↦ (B, A)`. -/
  | swap (A B : ZMod ℓ → GaussianInt) : QLPEquiv (A, B) (B, A)
  /-- Independent cyclic translations `(A, B) ↦ (j ↦ A (j + a), j ↦ B (j + b))`. -/
  | translate (a b : ZMod ℓ) (A B : ZMod ℓ → GaussianInt) :
      QLPEquiv (A, B) (fun j ↦ A (j + a), fun j ↦ B (j + b))
  /-- Independent left scalings by fourth roots of unity `u, v ∈ unitary GaussianInt`. -/
  | mul_unitary {u v : GaussianInt} (hu : u ∈ unitary GaussianInt) (hv : v ∈ unitary GaussianInt)
      (A B : ZMod ℓ → GaussianInt) :
      QLPEquiv (A, B) (fun j ↦ u * A j, fun j ↦ v * B j)
  /-- Simultaneous unit decimation `(A, B) ↦ (j ↦ A (c * j), j ↦ B (c * j))`. -/
  | decimate (c : (ZMod ℓ)ˣ) (A B : ZMod ℓ → GaussianInt) :
      QLPEquiv (A, B) (fun j ↦ A ((c : ZMod ℓ) * j), fun j ↦ B ((c : ZMod ℓ) * j))
  /-- Simultaneous entrywise conjugation `(A, B) ↦ (j ↦ star (A j), j ↦ star (B j))`. -/
  | conj_pair (A B : ZMod ℓ → GaussianInt) :
      QLPEquiv (A, B) (fun j ↦ star (A j), fun j ↦ star (B j))
  /-- Conjugate-reversal of the first sequence `(A, B) ↦ (j ↦ star (A (-j)), B)`. -/
  | conj_rev_left (A B : ZMod ℓ → GaussianInt) : QLPEquiv (A, B) (fun j ↦ star (A (-j)), B)
  /-- Conjugate-reversal of the second sequence `(A, B) ↦ (A, j ↦ star (B (-j)))`. -/
  | conj_rev_right (A B : ZMod ℓ → GaussianInt) : QLPEquiv (A, B) (A, fun j ↦ star (B (-j)))

/-- `ZMod.QLPEquiv` is an equivalence relation on pairs of sequences `ZMod ℓ → GaussianInt`. -/
theorem QLPEquiv.equivalence : Equivalence (@QLPEquiv ℓ) :=
  ⟨QLPEquiv.refl, QLPEquiv.symm, QLPEquiv.trans⟩

end EquivRelation

section QuaternaryLegendrePair

variable {ℓ : ℕ} [NeZero ℓ]

/-- Two sequences `A B : ZMod ℓ → GaussianInt` form a quaternary Legendre pair of length `ℓ` if
all entries lie in `unitary GaussianInt` and `PAF(A, k) + PAF(B, k) = -2` for all `k ≠ 0`. -/
def IsQuaternaryLegendrePair (A B : ZMod ℓ → GaussianInt) : Prop :=
  (∀ j, A j ∈ unitary GaussianInt) ∧ (∀ j, B j ∈ unitary GaussianInt) ∧
    ∀ k : ZMod ℓ, k ≠ 0 → Function.periodicAutocorr A k + Function.periodicAutocorr B k = -2

theorem isQuaternaryLegendrePair_def (A B : ZMod ℓ → GaussianInt) :
    IsQuaternaryLegendrePair A B =
      ((∀ j, A j ∈ unitary GaussianInt) ∧ (∀ j, B j ∈ unitary GaussianInt) ∧
        ∀ k : ZMod ℓ, k ≠ 0 →
          Function.periodicAutocorr A k + Function.periodicAutocorr B k = -2) := rfl

@[simp, grind =]
theorem isQuaternaryLegendrePair_iff {A B : ZMod ℓ → GaussianInt} :
    IsQuaternaryLegendrePair A B ↔
      (∀ j, A j ∈ unitary GaussianInt) ∧ (∀ j, B j ∈ unitary GaussianInt) ∧
        ∀ k : ZMod ℓ, k ≠ 0 →
          Function.periodicAutocorr A k + Function.periodicAutocorr B k = -2 := Iff.rfl

/-- Left unitarity projection for `ZMod.IsQuaternaryLegendrePair`. -/
theorem IsQuaternaryLegendrePair.mem_unitary_left {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) (j : ZMod ℓ) : A j ∈ unitary GaussianInt := h.1 j

/-- Right unitarity projection for `ZMod.IsQuaternaryLegendrePair`. -/
theorem IsQuaternaryLegendrePair.mem_unitary_right {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) (j : ZMod ℓ) : B j ∈ unitary GaussianInt := h.2.1 j

/-- Off-origin periodic autocorrelation sum `-2` for `ZMod.IsQuaternaryLegendrePair`. -/
theorem IsQuaternaryLegendrePair.periodicAutocorr_add_eq {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) {k : ZMod ℓ} (hk : k ≠ 0) :
    Function.periodicAutocorr A k + Function.periodicAutocorr B k = -2 := h.2.2 k hk

/-- Swapping `(A, B)` to `(B, A)` preserves `ZMod.IsQuaternaryLegendrePair`. -/
theorem IsQuaternaryLegendrePair.swap {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) : IsQuaternaryLegendrePair B A :=
  ⟨h.mem_unitary_right, h.mem_unitary_left, fun _ hk ↦ by
    rw [add_comm, h.periodicAutocorr_add_eq hk]⟩

private lemma toComplex_periodicAutocorr (X : ZMod ℓ → GaussianInt) (k : ZMod ℓ) :
    ((Function.periodicAutocorr X k : GaussianInt) : ℂ) =
      Function.periodicAutocorr (fun j ↦ (X j : ℂ)) k :=
  Function.map_periodicAutocorr GaussianInt.toComplex
    (fun r ↦ by simpa only [Complex.star_def] using GaussianInt.toComplex_star r) X k

/-- Complex characterization of `ZMod.IsQuaternaryLegendrePair` via fourth-root and complex
autocorrelation conditions. -/
theorem isQuaternaryLegendrePair_iff_toComplex {A B : ZMod ℓ → GaussianInt} :
    IsQuaternaryLegendrePair A B ↔
      (∀ j, (A j : ℂ) ^ 4 = 1) ∧ (∀ j, (B j : ℂ) ^ 4 = 1) ∧
        ∀ k : ZMod ℓ, k ≠ 0 →
          Function.periodicAutocorr (fun j ↦ (A j : ℂ)) k +
            Function.periodicAutocorr (fun j ↦ (B j : ℂ)) k = -2 := by
  rw [isQuaternaryLegendrePair_iff]
  refine ⟨fun ⟨hA, hB, hpaf⟩ ↦ ⟨fun j ↦ GaussianInt.toComplex_pow_four_eq_one_iff.mpr (hA j),
      fun j ↦ GaussianInt.toComplex_pow_four_eq_one_iff.mpr (hB j), fun k hk ↦ ?_⟩,
    fun ⟨hA, hB, hpaf⟩ ↦ ⟨fun j ↦ GaussianInt.toComplex_pow_four_eq_one_iff.mp (hA j),
      fun j ↦ GaussianInt.toComplex_pow_four_eq_one_iff.mp (hB j), fun k hk ↦ ?_⟩⟩
  · rw [← toComplex_periodicAutocorr, ← toComplex_periodicAutocorr, ← GaussianInt.toComplex_add,
      hpaf k hk]
    simp [GaussianInt.toComplex_def]
  · refine GaussianInt.toComplex_inj.mp ?_
    rw [GaussianInt.toComplex_add, toComplex_periodicAutocorr, toComplex_periodicAutocorr,
      hpaf k hk]
    simp [GaussianInt.toComplex_def]

/-- Complex sequences `Ac Bc : ZMod ℓ → ℂ` satisfy `Ac j ^ 4 = 1`, `Bc j ^ 4 = 1`, and
`PAF(Ac, k) + PAF(Bc, k) = -2` (`k ≠ 0`) if and only if they extend scalars from a quaternary
Legendre pair over `GaussianInt`. -/
theorem exists_isQuaternaryLegendrePair_iff_complex {Ac Bc : ZMod ℓ → ℂ} :
    ((∀ j, Ac j ^ 4 = 1) ∧ (∀ j, Bc j ^ 4 = 1) ∧
      ∀ k : ZMod ℓ, k ≠ 0 → Function.periodicAutocorr Ac k + Function.periodicAutocorr Bc k = -2) ↔
      ∃ A B : ZMod ℓ → GaussianInt,
        IsQuaternaryLegendrePair A B ∧ (fun j ↦ (A j : ℂ)) = Ac ∧ (fun j ↦ (B j : ℂ)) = Bc := by
  constructor
  · rintro ⟨hAc, hBc, hpaf⟩
    choose A _ hAeq using fun j ↦ Complex.pow_four_eq_one_iff_exists_gaussianInt.mp (hAc j)
    choose B _ hBeq using fun j ↦ Complex.pow_four_eq_one_iff_exists_gaussianInt.mp (hBc j)
    refine ⟨A, B, isQuaternaryLegendrePair_iff_toComplex.mpr ?_, funext hAeq, funext hBeq⟩
    simp_rw [hAeq, hBeq]; exact ⟨hAc, hBc, hpaf⟩
  · rintro ⟨A, B, hAB, rfl, rfl⟩; exact isQuaternaryLegendrePair_iff_toComplex.mp hAB

private lemma isQLP_translate (a b : ZMod ℓ) {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) :
    IsQuaternaryLegendrePair (fun j ↦ A (j + a)) (fun j ↦ B (j + b)) :=
  ⟨fun j ↦ h.1 (j + a), fun j ↦ h.2.1 (j + b), fun _ hk ↦ by
    rw [Function.periodicAutocorr_translate, Function.periodicAutocorr_translate, h.2.2 _ hk]⟩

private lemma isQLP_mul {u v : GaussianInt} (hu : u ∈ unitary GaussianInt)
    (hv : v ∈ unitary GaussianInt) {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) :
    IsQuaternaryLegendrePair (fun j ↦ u * A j) (fun j ↦ v * B j) :=
  ⟨fun j ↦ Submonoid.mul_mem _ hu (h.1 j), fun j ↦ Submonoid.mul_mem _ hv (h.2.1 j), fun _ hk ↦ by
    rw [Function.periodicAutocorr_mul_left_of_mem_unitary hu,
      Function.periodicAutocorr_mul_left_of_mem_unitary hv, h.2.2 _ hk]⟩

private lemma isQLP_decimate (c : (ZMod ℓ)ˣ) {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) :
    IsQuaternaryLegendrePair (fun j ↦ A ((c : ZMod ℓ) * j)) (fun j ↦ B ((c : ZMod ℓ) * j)) := by
  let e : ZMod ℓ ≃+ ZMod ℓ :=
    { toFun := fun j ↦ (c : ZMod ℓ) * j, invFun := fun j ↦ (↑c⁻¹ : ZMod ℓ) * j
      left_inv := fun j ↦ by simp [← mul_assoc]
      right_inv := fun j ↦ by simp [← mul_assoc]
      map_add' := fun x y ↦ mul_add (c : ZMod ℓ) x y }
  refine ⟨fun _ ↦ h.1 _, fun _ ↦ h.2.1 _, fun k hk ↦ ?_⟩
  change Function.periodicAutocorr (A ∘ e) k + Function.periodicAutocorr (B ∘ e) k = -2
  rw [Function.periodicAutocorr_comp_addEquiv, Function.periodicAutocorr_comp_addEquiv]
  exact h.2.2 _ fun h0 ↦ hk (e.injective (h0.trans (map_zero e).symm))

private lemma isQLP_conj {A B : ZMod ℓ → GaussianInt} (h : IsQuaternaryLegendrePair A B) :
    IsQuaternaryLegendrePair (fun j ↦ star (A j)) (fun j ↦ star (B j)) :=
  ⟨fun j ↦ Unitary.star_mem (h.1 j), fun j ↦ Unitary.star_mem (h.2.1 j), fun _ hk ↦ by
    rw [Function.periodicAutocorr_star, Function.periodicAutocorr_star, ← star_add, h.2.2 _ hk]
    decide⟩

private lemma isQLP_conj_rev_left {A B : ZMod ℓ → GaussianInt} (h : IsQuaternaryLegendrePair A B) :
    IsQuaternaryLegendrePair (fun j ↦ star (A (-j))) B :=
  ⟨fun j ↦ Unitary.star_mem (h.1 (-j)), h.2.1, fun _ hk ↦ by
    rw [Function.periodicAutocorr_star_neg, h.2.2 _ hk]⟩

private lemma isQLP_conj_rev_right {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) :
    IsQuaternaryLegendrePair A (fun j ↦ star (B (-j))) :=
  ⟨h.1, fun j ↦ Unitary.star_mem (h.2.1 (-j)), fun _ hk ↦ by
    rw [Function.periodicAutocorr_star_neg, h.2.2 _ hk]⟩

/-- `ZMod.QLPEquiv` preserves and reflects `ZMod.IsQuaternaryLegendrePair`. -/
theorem QLPEquiv.isQuaternaryLegendrePair_iff
    {P Q : (ZMod ℓ → GaussianInt) × (ZMod ℓ → GaussianInt)} (h : QLPEquiv P Q) :
    IsQuaternaryLegendrePair P.1 P.2 ↔ IsQuaternaryLegendrePair Q.1 Q.2 := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | swap => exact ⟨IsQuaternaryLegendrePair.swap, IsQuaternaryLegendrePair.swap⟩
  | translate a b =>
    exact ⟨isQLP_translate a b, fun h' ↦ by
      simpa only [neg_add_cancel_right] using isQLP_translate (-a) (-b) h'⟩
  | mul_unitary hu hv =>
    refine ⟨isQLP_mul hu hv, fun h' ↦ ?_⟩
    have hu' : ∀ a : GaussianInt, star _ * (_ * a) = a := fun a ↦ by
      rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
    have hv' : ∀ b : GaussianInt, star _ * (_ * b) = b := fun b ↦ by
      rw [← mul_assoc, Unitary.star_mul_self_of_mem hv, one_mul]
    simpa only [hu', hv'] using isQLP_mul (Unitary.star_mem hu) (Unitary.star_mem hv) h'
  | decimate c =>
    refine ⟨isQLP_decimate c, fun h' ↦ ?_⟩
    have hc : ∀ j : ZMod ℓ, (c : ZMod ℓ) * ((↑c⁻¹ : ZMod ℓ) * j) = j := fun j ↦ by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    simpa only [hc] using isQLP_decimate c⁻¹ h'
  | conj_pair =>
    exact ⟨isQLP_conj, fun h' ↦ by simpa only [star_star] using isQLP_conj h'⟩
  | conj_rev_left =>
    exact ⟨isQLP_conj_rev_left, fun h' ↦ by
      simpa only [neg_neg, star_star] using isQLP_conj_rev_left h'⟩
  | conj_rev_right =>
    exact ⟨isQLP_conj_rev_right, fun h' ↦ by
      simpa only [neg_neg, star_star] using isQLP_conj_rev_right h'⟩

/-- Zero-shift periodic autocorrelation `PAF(A, 0) = ℓ` for a quaternary Legendre pair. -/
theorem IsQuaternaryLegendrePair.periodicAutocorr_zero_left {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) : Function.periodicAutocorr A 0 = ℓ := by
  rw [Function.periodicAutocorr_zero_of_mem_unitary h.mem_unitary_left, ZMod.card]

/-- Zero-shift periodic autocorrelation `PAF(B, 0) = ℓ` for a quaternary Legendre pair. -/
theorem IsQuaternaryLegendrePair.periodicAutocorr_zero_right {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) : Function.periodicAutocorr B 0 = ℓ :=
  h.swap.periodicAutocorr_zero_left

/-- Combined zero-shift periodic autocorrelation `PAF(A, 0) + PAF(B, 0) = 2 * ℓ`. -/
theorem IsQuaternaryLegendrePair.periodicAutocorr_zero_add {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) :
    Function.periodicAutocorr A 0 + Function.periodicAutocorr B 0 = 2 * ℓ := by
  rw [h.periodicAutocorr_zero_left, h.periodicAutocorr_zero_right, two_mul]

private lemma sum_erase_zero_eq_const {R : Type*} [Ring R] {f : ZMod ℓ → R} {c : R}
    (hf : ∀ x : ZMod ℓ, x ≠ 0 → f x = c) :
    (∑ x ∈ (Finset.univ : Finset (ZMod ℓ)).erase 0, f x) = ((ℓ : R) - 1) * c := by
  rw [Finset.sum_congr rfl fun x hx ↦ hf x (Finset.mem_erase.mp hx).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod ℓ)), Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_sub NeZero.one_le, Nat.cast_one]

/-- Total-sum norm identity $N(\sum_j A(j)) + N(\sum_j B(j)) = 2$ for a quaternary Legendre pair. -/
theorem IsQuaternaryLegendrePair.norm_sum_add_norm_sum {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) : (∑ j, A j).norm + (∑ j, B j).norm = 2 := by
  refine Int.cast_injective (α := GaussianInt) ?_
  rw [Int.cast_add, Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_eq_mul_conj,
    ← Function.sum_periodicAutocorr, ← Function.sum_periodicAutocorr, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ)), h.periodicAutocorr_zero_add,
    sum_erase_zero_eq_const (fun _ hk ↦ h.periodicAutocorr_add_eq hk), Int.cast_ofNat]
  ring

/-- Complex squared-modulus form $|\sum_j A(j)|^2 + |\sum_j B(j)|^2 = 2$. -/
theorem IsQuaternaryLegendrePair.normSq_sum_add_normSq_sum {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) :
    Complex.normSq (∑ j, (A j : ℂ)) + Complex.normSq (∑ j, (B j : ℂ)) = 2 := by
  rw [← map_sum GaussianInt.toComplex, ← map_sum GaussianInt.toComplex,
    ← GaussianInt.intCast_real_norm, ← GaussianInt.intCast_real_norm]
  exact_mod_cast h.norm_sum_add_norm_sum

private lemma cast_zmod_two_norm_sum_of_mem_unitary {X : ZMod ℓ → GaussianInt}
    (hX : ∀ j, X j ∈ unitary GaussianInt) :
    (((∑ j, X j).norm : ℤ) : ZMod 2) = (ℓ : ZMod 2) := by
  have hsq : ∀ b : ZMod 2, b * b = b := fun b ↦ by fin_cases b <;> rfl
  have hn : (∑ j, X j).norm = (∑ j, X j).re * (∑ j, X j).re + (∑ j, X j).im * (∑ j, X j).im := by
    simp [Zsqrtd.norm]
  have hterm : ∀ j : ZMod ℓ, ((((X j).re + (X j).im : ℤ)) : ZMod 2) = 1 := fun j ↦ by
    obtain ⟨k, hk⟩ := GaussianInt.odd_re_add_im_of_mem_unitary (hX j)
    rw [hk]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [hn, Int.cast_add, Int.cast_mul, Int.cast_mul, hsq, hsq, ← Int.cast_add, re_sum, im_sum,
    ← Finset.sum_add_distrib, Int.cast_sum, Finset.sum_congr rfl fun j _ ↦ hterm j,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one]

/-- Kotsireas–Winterhof even-length normalization: when `ℓ` is even, every quaternary Legendre
pair `(A, B)` is `ZMod.QLPEquiv`-equivalent to `(A', B')` with `∑ j, A' j = 0` and
`∑ j, B' j = ⟨1, 1⟩`. -/
theorem IsQuaternaryLegendrePair.exists_qlpEquiv_normalized_even {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) (heven : Even ℓ) :
    ∃ A' B', QLPEquiv (A, B) (A', B') ∧ IsQuaternaryLegendrePair A' B' ∧
      (∑ j, A' j) = 0 ∧ (∑ j, B' j) = ⟨1, 1⟩ := by
  have hdvd : (2 : ℤ) ∣ (∑ j, A j).norm := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      cast_zmod_two_norm_sum_of_mem_unitary h.mem_unitary_left]
    obtain ⟨m, rfl⟩ := heven
    rw [Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  obtain ⟨k, hk⟩ := hdvd
  have hsum := h.norm_sum_add_norm_sum
  have hnnA := GaussianInt.norm_nonneg (∑ j, A j)
  have hnnB := GaussianInt.norm_nonneg (∑ j, B j)
  rcases (by omega : ((∑ j, A j).norm = 0 ∧ (∑ j, B j).norm = 2) ∨
      ((∑ j, A j).norm = 2 ∧ (∑ j, B j).norm = 0)) with ⟨hA0, hB2⟩ | ⟨hA2, hB0⟩
  · obtain ⟨v, hv, hvB⟩ := GaussianInt.exists_mul_eq_one_add_I_of_norm_eq_two hB2
    have hqlp := QLPEquiv.mul_unitary (Submonoid.one_mem _) hv A B
    exact ⟨_, _, hqlp, hqlp.isQuaternaryLegendrePair_iff.mp h,
      by simp only [one_mul, GaussianInt.norm_eq_zero.mp hA0], by rw [← Finset.mul_sum, hvB]⟩
  · obtain ⟨v, hv, hvA⟩ := GaussianInt.exists_mul_eq_one_add_I_of_norm_eq_two hA2
    have hqlp := (QLPEquiv.swap A B).trans (QLPEquiv.mul_unitary (Submonoid.one_mem _) hv B A)
    exact ⟨_, _, hqlp, hqlp.isQuaternaryLegendrePair_iff.mp h,
      by simp only [one_mul, GaussianInt.norm_eq_zero.mp hB0], by rw [← Finset.mul_sum, hvA]⟩

/-- Kotsireas–Winterhof odd-length normalization: when `ℓ` is odd, every quaternary Legendre pair
`(A, B)` is `ZMod.QLPEquiv`-equivalent to `(A', B')` with `∑ j, A' j = 1` and `∑ j, B' j = 1`. -/
theorem IsQuaternaryLegendrePair.exists_qlpEquiv_normalized_odd {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) (hodd : Odd ℓ) :
    ∃ A' B', QLPEquiv (A, B) (A', B') ∧ IsQuaternaryLegendrePair A' B' ∧
      (∑ j, A' j) = 1 ∧ (∑ j, B' j) = 1 := by
  have hndvd : ¬ (2 : ℤ) ∣ (∑ j, A j).norm := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      cast_zmod_two_norm_sum_of_mem_unitary h.mem_unitary_left]
    obtain ⟨m, rfl⟩ := hodd
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul,
      zero_add]; decide
  have hrem : (∑ j, A j).norm % 2 ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
  have hsum := h.norm_sum_add_norm_sum
  have hnnA := GaussianInt.norm_nonneg (∑ j, A j)
  have hnnB := GaussianInt.norm_nonneg (∑ j, B j)
  have h1 : (∑ j, A j).norm = 1 ∧ (∑ j, B j).norm = 1 := by omega
  have huA := GaussianInt.mem_unitary_iff_norm_eq_one.mpr h1.1
  have huB := GaussianInt.mem_unitary_iff_norm_eq_one.mpr h1.2
  have hqlp := QLPEquiv.mul_unitary (Unitary.star_mem huA) (Unitary.star_mem huB) A B
  exact ⟨_, _, hqlp, hqlp.isQuaternaryLegendrePair_iff.mp h,
    by rw [← Finset.mul_sum, Unitary.star_mul_self_of_mem huA],
    by rw [← Finset.mul_sum, Unitary.star_mul_self_of_mem huB]⟩

/-- Power-spectral characterization on `ZMod ℓ`: for complex sequences `Ac Bc : ZMod ℓ → ℂ` with
`PAF(Ac, 0) + PAF(Bc, 0) = 2 * ℓ`, `∀ k ≠ 0, PAF(Ac, k) + PAF(Bc, k) = -2` holds if and only if
`Complex.normSq (∑ j, Ac j) + Complex.normSq (∑ j, Bc j) = 2` and every `s ≠ 0` satisfies
`powerSpectralDensity Ac s + powerSpectralDensity Bc s = 2 * ℓ + 2`. -/
theorem periodicAutocorr_add_eq_neg_two_iff_powerSpectralDensity {Ac Bc : ZMod ℓ → ℂ}
    (h0 : Function.periodicAutocorr Ac 0 + Function.periodicAutocorr Bc 0 = 2 * (ℓ : ℂ)) :
    (∀ k : ZMod ℓ, k ≠ 0 →
      Function.periodicAutocorr Ac k + Function.periodicAutocorr Bc k = -2) ↔
      Complex.normSq (∑ j, Ac j) + Complex.normSq (∑ j, Bc j) = 2 ∧
        ∀ s : ZMod ℓ, s ≠ 0 →
          powerSpectralDensity Ac s + powerSpectralDensity Bc s = 2 * (ℓ : ℝ) + 2 := by
  let F : ZMod ℓ → ℂ := fun k ↦ Function.periodicAutocorr Ac k + Function.periodicAutocorr Bc k
  let G : ZMod ℓ → ℂ := fun k ↦ if k = 0 then 2 * (ℓ : ℂ) else -2
  have hFG_iff : (∀ k : ZMod ℓ, k ≠ 0 → F k = -2) ↔ F = G := by
    refine ⟨fun h ↦ funext fun k ↦ ?_,
      fun h k hk ↦ by simpa only [G, hk, ↓reduceIte] using congrFun h k⟩
    by_cases hk : k = 0
    · subst hk; simpa only [F, G, ↓reduceIte] using h0
    · simp only [G, hk, ↓reduceIte]; exact h k hk
  have hdftF : ∀ s : ZMod ℓ,
      𝓕 F s = ((powerSpectralDensity Ac s + powerSpectralDensity Bc s : ℝ) : ℂ) := fun s ↦ by
    change 𝓕 (Function.periodicAutocorr Ac + Function.periodicAutocorr Bc) s = _
    rw [map_add, Pi.add_apply, dft_periodicAutocorr, dft_periodicAutocorr, Complex.ofReal_add]
  have hdftG_zero : 𝓕 G 0 = (2 : ℂ) := by
    rw [dft_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ))]
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
    rw [sum_erase_zero_eq_const (c := (-2 : ℂ)) (fun x hx ↦ by simp [G, hx])]
    simp only [G, ↓reduceIte]; ring
  have hdftG_ne : ∀ s : ZMod ℓ, s ≠ 0 → 𝓕 G s = 2 * (ℓ : ℂ) + 2 := fun s hs ↦ by
    rw [dft_apply]
    have hsplit : ∀ k : ZMod ℓ, (stdAddChar (-(k * s)) : ℂ) • G k =
        (if k = 0 then 2 * (ℓ : ℂ) + 2 else 0) - 2 * (stdAddChar ((-s) * k) : ℂ) := fun k ↦ by
      rw [smul_eq_mul, show -(k * s) = (-s) * k by ring]
      by_cases hk : k = 0
      · subst hk; simp only [G, ↓reduceIte, mul_zero, AddChar.map_zero_eq_one]; ring
      · simp only [G, hk, ↓reduceIte]; ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ 0]
    have hchar : (∑ k : ZMod ℓ, (stdAddChar ((-s) * k) : ℂ)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar ℓ (neg_ne_zero.mpr hs))
    simp only [Finset.mem_univ, ↓reduceIte, hchar, mul_zero, sub_zero]
  rw [hFG_iff, ← dft.injective.eq_iff, funext_iff]
  refine ⟨fun h ↦ ⟨?_, fun s hs ↦ ?_⟩, fun ⟨hsum0, hpsd⟩ s ↦ ?_⟩
  · have h0' := h 0
    rw [hdftF 0, hdftG_zero, powerSpectralDensity_zero, powerSpectralDensity_zero] at h0'
    exact_mod_cast h0'
  · have hs' := h s; rw [hdftF s, hdftG_ne s hs] at hs'; exact_mod_cast hs'
  · by_cases hs : s = 0
    · subst hs
      rw [hdftF 0, hdftG_zero, powerSpectralDensity_zero, powerSpectralDensity_zero, hsum0]
      norm_num
    · rw [hdftF s, hdftG_ne s hs, hpsd s hs]; push_cast; rfl

/-- Zero-frequency sharpness for `ZMod.periodicAutocorr_add_eq_neg_two_iff_powerSpectralDensity`
at `ℓ ≥ 2`. -/
theorem exists_complex_psd_eq_without_paf_eq (hℓ : 2 ≤ ℓ) :
    ∃ Ac Bc : ZMod ℓ → ℂ,
      (∀ s : ZMod ℓ, s ≠ 0 →
        powerSpectralDensity Ac s + powerSpectralDensity Bc s = 2 * (ℓ : ℝ) + 2) ∧
        ∃ k : ZMod ℓ, k ≠ 0 ∧
          Function.periodicAutocorr Ac k + Function.periodicAutocorr Bc k ≠ -2 := by
  let c : ℝ := Real.sqrt (2 * (ℓ : ℝ) + 2)
  let Ac : ZMod ℓ → ℂ := fun j ↦ if j = 0 then (c : ℂ) else 0
  let Bc : ZMod ℓ → ℂ := fun _ ↦ 0
  have h1ne := one_ne_zero_of_two_le hℓ
  refine ⟨Ac, Bc, fun s _ ↦ ?_, 1, h1ne, ?_⟩
  · have hdftA : posDFT Ac s = (c : ℂ) := by
      rw [posDFT_apply]
      simp [Ac, mul_ite, Finset.sum_ite_eq' Finset.univ (0 : ZMod ℓ)]
    have hdftB : posDFT Bc s = 0 := by simp [Bc, posDFT_apply]
    rw [powerSpectralDensity_apply, powerSpectralDensity_apply, hdftA, hdftB, map_zero, add_zero,
      Complex.normSq_ofReal, ← sq]
    exact Real.sq_sqrt (by positivity)
  · have hpafA : Function.periodicAutocorr Ac 1 = 0 := by
      rw [Function.periodicAutocorr_apply]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      by_cases hg : g = 0 <;> simp [Ac, hg, h1ne]
    have hpafB : Function.periodicAutocorr Bc 1 = 0 := by simp [Bc, Function.periodicAutocorr_apply]
    rw [hpafA, hpafB, add_zero]; norm_num

/-- Unconditional spectral characterization of `ZMod.IsQuaternaryLegendrePair` for sequences taking
values in `unitary GaussianInt`. -/
theorem isQuaternaryLegendrePair_iff_powerSpectralDensity {A B : ZMod ℓ → GaussianInt}
    (hA : ∀ j, A j ∈ unitary GaussianInt) (hB : ∀ j, B j ∈ unitary GaussianInt) :
    IsQuaternaryLegendrePair A B ↔
      ∀ s : ZMod ℓ, s ≠ 0 →
        powerSpectralDensity (fun j ↦ (A j : ℂ)) s +
          powerSpectralDensity (fun j ↦ (B j : ℂ)) s = 2 * (ℓ : ℝ) + 2 := by
  let Ac : ZMod ℓ → ℂ := fun j ↦ (A j : ℂ)
  let Bc : ZMod ℓ → ℂ := fun j ↦ (B j : ℂ)
  have hAc4 : ∀ j, Ac j ^ 4 = 1 := fun j ↦ GaussianInt.toComplex_pow_four_eq_one_iff.mpr (hA j)
  have hBc4 : ∀ j, Bc j ^ 4 = 1 := fun j ↦ GaussianInt.toComplex_pow_four_eq_one_iff.mpr (hB j)
  have h0 : Function.periodicAutocorr Ac 0 + Function.periodicAutocorr Bc 0 = 2 * (ℓ : ℂ) := by
    rw [← toComplex_periodicAutocorr, ← toComplex_periodicAutocorr,
      Function.periodicAutocorr_zero_of_mem_unitary hA,
      Function.periodicAutocorr_zero_of_mem_unitary hB, ZMod.card, map_natCast]
    ring
  rw [isQuaternaryLegendrePair_iff_toComplex]
  change (∀ j, Ac j ^ 4 = 1) ∧ (∀ j, Bc j ^ 4 = 1) ∧
      (∀ k : ZMod ℓ, k ≠ 0 → Function.periodicAutocorr Ac k + Function.periodicAutocorr Bc k = -2) ↔
    ∀ s : ZMod ℓ, s ≠ 0 → powerSpectralDensity Ac s + powerSpectralDensity Bc s = 2 * (ℓ : ℝ) + 2
  rw [and_iff_right hAc4, and_iff_right hBc4,
    periodicAutocorr_add_eq_neg_two_iff_powerSpectralDensity h0]
  refine ⟨And.right, fun hpsd ↦ ⟨?_, hpsd⟩⟩
  have hnsqA : ∀ j, Complex.normSq (Ac j) = 1 := fun j ↦ by
    rw [← GaussianInt.intCast_real_norm, GaussianInt.mem_unitary_iff_norm_eq_one.mp (hA j),
      Int.cast_one]
  have hnsqB : ∀ j, Complex.normSq (Bc j) = 1 := fun j ↦ by
    rw [← GaussianInt.intCast_real_norm, GaussianInt.mem_unitary_iff_norm_eq_one.mp (hB j),
      Int.cast_one]
  have hparseval : (∑ s : ZMod ℓ, (powerSpectralDensity Ac s + powerSpectralDensity Bc s)) =
      2 * (ℓ : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, sum_powerSpectralDensity, sum_powerSpectralDensity]
    simp only [hnsqA, hnsqB, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one]; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ)),
    powerSpectralDensity_zero, powerSpectralDensity_zero,
    sum_erase_zero_eq_const hpsd] at hparseval
  linarith

/-- Every quaternary Legendre pair satisfies `PSD(A, s) + PSD(B, s) = 2 * ℓ + 2` for `s ≠ 0`. -/
theorem IsQuaternaryLegendrePair.powerSpectralDensity_add_eq {A B : ZMod ℓ → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) {s : ZMod ℓ} (hs : s ≠ 0) :
    powerSpectralDensity (fun j ↦ (A j : ℂ)) s + powerSpectralDensity (fun j ↦ (B j : ℂ)) s =
      2 * (ℓ : ℝ) + 2 :=
  (isQuaternaryLegendrePair_iff_powerSpectralDensity h.mem_unitary_left h.mem_unitary_right).mp h
    s hs

end QuaternaryLegendrePair

section MidpointDiophantine

variable {m : ℕ} [NeZero m]

/-- Midpoint `ZMod.posDFT` evaluation on `ZMod (2 * m)` when `∑ j, A j = 0`. -/
theorem posDFT_midpoint_of_sum_eq_zero {A : ZMod (2 * m) → GaussianInt}
    (hA0 : (∑ j, A j) = 0) :
    posDFT (fun j ↦ (A j : ℂ)) (m : ZMod (2 * m)) =
      2 * ((evenIndexSum m A : GaussianInt) : ℂ) := by
  have hev : evenIndexSum m (fun j ↦ (A j : ℂ)) = ((evenIndexSum m A : GaussianInt) : ℂ) :=
    evenIndexSum_map GaussianInt.toComplex.toAddMonoidHom m A
  have hsum : (∑ j, (A j : ℂ)) = 0 := by
    rw [← map_sum GaussianInt.toComplex A Finset.univ, hA0, GaussianInt.toComplex_zero]
  rw [posDFT_midpoint, hev, hsum, sub_zero]

/-- Midpoint `ZMod.posDFT` evaluation on `ZMod (2 * m)` when `∑ j, B j = ⟨1, 1⟩`. -/
theorem posDFT_midpoint_of_sum_eq_one_add_I {B : ZMod (2 * m) → GaussianInt}
    (hB0 : (∑ j, B j) = ⟨1, 1⟩) :
    posDFT (fun j ↦ (B j : ℂ)) (m : ZMod (2 * m)) =
      2 * ((evenIndexSum m B : GaussianInt) : ℂ) - (1 + Complex.I) := by
  have hev : evenIndexSum m (fun j ↦ (B j : ℂ)) = ((evenIndexSum m B : GaussianInt) : ℂ) :=
    evenIndexSum_map GaussianInt.toComplex.toAddMonoidHom m B
  have hsum : (∑ j, (B j : ℂ)) = 1 + Complex.I := by
    rw [← map_sum GaussianInt.toComplex B Finset.univ, hB0, GaussianInt.toComplex_def']; simp
  rw [posDFT_midpoint, hev, hsum]

/-- Midpoint `ZMod.powerSpectralDensity` formula when `∑ j, A j = 0`. -/
theorem powerSpectralDensity_midpoint_of_sum_eq_zero {A : ZMod (2 * m) → GaussianInt}
    (hA0 : (∑ j, A j) = 0) :
    powerSpectralDensity (fun j ↦ (A j : ℂ)) (m : ZMod (2 * m)) =
      ((4 * ((evenIndexSum m A).re ^ 2 + (evenIndexSum m A).im ^ 2) : ℤ) : ℝ) := by
  rw [powerSpectralDensity_apply, posDFT_midpoint_of_sum_eq_zero hA0, map_mul,
    ← GaussianInt.intCast_real_norm]
  have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  have hn : (evenIndexSum m A).norm = (evenIndexSum m A).re ^ 2 + (evenIndexSum m A).im ^ 2 := by
    simp [Zsqrtd.norm, sq]
  rw [h2, hn]; push_cast; ring

/-- Midpoint `ZMod.powerSpectralDensity` formula when `∑ j, B j = ⟨1, 1⟩`. -/
theorem powerSpectralDensity_midpoint_of_sum_eq_one_add_I {B : ZMod (2 * m) → GaussianInt}
    (hB0 : (∑ j, B j) = ⟨1, 1⟩) :
    powerSpectralDensity (fun j ↦ (B j : ℂ)) (m : ZMod (2 * m)) =
      (((2 * (evenIndexSum m B).re - 1) ^ 2 + (2 * (evenIndexSum m B).im - 1) ^ 2 : ℤ) : ℝ) := by
  rw [powerSpectralDensity_apply, posDFT_midpoint_of_sum_eq_one_add_I hB0,
    GaussianInt.toComplex_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.add_re, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero,
    Complex.one_re, add_zero, Complex.sub_im, Complex.mul_im, Complex.add_im, mul_one,
    Complex.one_im, zero_add]
  push_cast; ring

/-- Exact midpoint Diophantine equation $4(a_r^2 + a_i^2) + (2 b_r - 1)^2 + (2 b_i - 1)^2 = 4m + 2$
for a normalized quaternary Legendre pair on `ZMod (2 * m)`. -/
theorem IsQuaternaryLegendrePair.midpoint_diophantine_eq {A B : ZMod (2 * m) → GaussianInt}
    (h : IsQuaternaryLegendrePair A B) (hA0 : (∑ j, A j) = 0) (hB0 : (∑ j, B j) = ⟨1, 1⟩) :
    4 * ((evenIndexSum m A).re ^ 2 + (evenIndexSum m A).im ^ 2) +
        (2 * (evenIndexSum m B).re - 1) ^ 2 + (2 * (evenIndexSum m B).im - 1) ^ 2 =
      2 * (2 * (m : ℤ)) + 2 := by
  have hm_ne : (m : ZMod (2 * m)) ≠ 0 := fun hm0 ↦ by
    have hle := Nat.le_of_dvd (NeZero.pos m) ((ZMod.natCast_eq_zero_iff m (2 * m)).mp hm0)
    have hmpos := NeZero.pos m; omega
  have hpsd := h.powerSpectralDensity_add_eq hm_ne
  rw [powerSpectralDensity_midpoint_of_sum_eq_zero hA0,
    powerSpectralDensity_midpoint_of_sum_eq_one_add_I hB0] at hpsd
  have hcast : (((4 * ((evenIndexSum m A).re ^ 2 + (evenIndexSum m A).im ^ 2) +
      (2 * (evenIndexSum m B).re - 1) ^ 2 + (2 * (evenIndexSum m B).im - 1) ^ 2 : ℤ)) : ℝ) =
        (((2 * (2 * (m : ℤ)) + 2 : ℤ)) : ℝ) := by push_cast at hpsd ⊢; linarith
  exact_mod_cast hcast

end MidpointDiophantine

section GrayReduction

section Basic

variable {ℓ : ℕ}

/-- Pointwise Gray sequence `Γ(p, q)(j) = ofSignPair (p j) (q j)` on `ZMod ℓ`. -/
def ofSignPairSeq (p q : ZMod ℓ → ℤ) (j : ZMod ℓ) : GaussianInt :=
  GaussianInt.ofSignPair (p j) (q j)

theorem ofSignPairSeq_def (p q : ZMod ℓ → ℤ) :
    ofSignPairSeq p q = fun j ↦ GaussianInt.ofSignPair (p j) (q j) := rfl

@[simp, grind =]
theorem ofSignPairSeq_apply (p q : ZMod ℓ → ℤ) (j : ZMod ℓ) :
    ofSignPairSeq p q j = GaussianInt.ofSignPair (p j) (q j) := rfl

/-- First inverse Gray row `ρ_+(X)(j) = X(j).re + X(j).im` on `ZMod ℓ`. -/
def grayRowPos (X : ZMod ℓ → GaussianInt) (j : ZMod ℓ) : ℤ := GaussianInt.graySignPos (X j)

theorem grayRowPos_def (X : ZMod ℓ → GaussianInt) :
    grayRowPos X = fun j ↦ GaussianInt.graySignPos (X j) := rfl

@[simp, grind =]
theorem grayRowPos_apply (X : ZMod ℓ → GaussianInt) (j : ZMod ℓ) :
    grayRowPos X j = GaussianInt.graySignPos (X j) := rfl

/-- Second inverse Gray row `ρ_-(X)(j) = X(j).re - X(j).im` on `ZMod ℓ`. -/
def grayRowNeg (X : ZMod ℓ → GaussianInt) (j : ZMod ℓ) : ℤ := GaussianInt.graySignNeg (X j)

theorem grayRowNeg_def (X : ZMod ℓ → GaussianInt) :
    grayRowNeg X = fun j ↦ GaussianInt.graySignNeg (X j) := rfl

@[simp, grind =]
theorem grayRowNeg_apply (X : ZMod ℓ → GaussianInt) (j : ZMod ℓ) :
    grayRowNeg X j = GaussianInt.graySignNeg (X j) := rfl

/-- For `{1, -1}`-valued `p, q`, `ofSignPairSeq p q j` belongs to `unitary GaussianInt`. -/
theorem ofSignPairSeq_mem_unitary {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) (j : ZMod ℓ) :
    ofSignPairSeq p q j ∈ unitary GaussianInt :=
  GaussianInt.ofSignPair_mem_unitary (hp j) (hq j)

/-- For `unitary GaussianInt`-valued `X`, `grayRowPos X j` lies in `{1, -1}`. -/
theorem grayRowPos_eq_one_or_neg_one {X : ZMod ℓ → GaussianInt}
    (hX : ∀ j, X j ∈ unitary GaussianInt) (j : ZMod ℓ) :
    grayRowPos X j = 1 ∨ grayRowPos X j = -1 :=
  GaussianInt.graySignPos_eq_one_or_neg_one (hX j)

/-- For `unitary GaussianInt`-valued `X`, `grayRowNeg X j` lies in `{1, -1}`. -/
theorem grayRowNeg_eq_one_or_neg_one {X : ZMod ℓ → GaussianInt}
    (hX : ∀ j, X j ∈ unitary GaussianInt) (j : ZMod ℓ) :
    grayRowNeg X j = 1 ∨ grayRowNeg X j = -1 :=
  GaussianInt.graySignNeg_eq_one_or_neg_one (hX j)

/-- Sequence-level right-inverse law `ofSignPairSeq (grayRowPos X) (grayRowNeg X) = X`. -/
theorem ofSignPairSeq_grayRow {X : ZMod ℓ → GaussianInt} (hX : ∀ j, X j ∈ unitary GaussianInt) :
    ofSignPairSeq (grayRowPos X) (grayRowNeg X) = X :=
  funext fun j ↦ GaussianInt.ofSignPair_graySign (hX j)

/-- First sequence-level left-inverse law `grayRowPos (ofSignPairSeq p q) = p`. -/
theorem grayRowPos_ofSignPairSeq {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) :
    grayRowPos (ofSignPairSeq p q) = p :=
  funext fun j ↦ GaussianInt.graySignPos_ofSignPair (hp j) (hq j)

/-- Second sequence-level left-inverse law `grayRowNeg (ofSignPairSeq p q) = q`. -/
theorem grayRowNeg_ofSignPairSeq {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) :
    grayRowNeg (ofSignPairSeq p q) = q :=
  funext fun j ↦ GaussianInt.graySignNeg_ofSignPair (hp j) (hq j)

/-- `ZMod.grayRowPos` preserves `Function.Even`. -/
theorem even_grayRowPos {X : ZMod ℓ → GaussianInt} (hX : Function.Even X) :
    Function.Even (grayRowPos X) := fun j ↦ by rw [grayRowPos_apply, grayRowPos_apply, hX j]

/-- `ZMod.grayRowNeg` preserves `Function.Even`. -/
theorem even_grayRowNeg {X : ZMod ℓ → GaussianInt} (hX : Function.Even X) :
    Function.Even (grayRowNeg X) := fun j ↦ by rw [grayRowNeg_apply, grayRowNeg_apply, hX j]

/-- `ofSignPairSeq p q` is `Function.Even` if and only if both `p` and `q` are `Function.Even`. -/
theorem even_ofSignPairSeq_iff {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) :
    Function.Even (ofSignPairSeq p q) ↔ Function.Even p ∧ Function.Even q :=
  ⟨fun he ↦ ⟨grayRowPos_ofSignPairSeq hp hq ▸ even_grayRowPos he,
    grayRowNeg_ofSignPairSeq hp hq ▸ even_grayRowNeg he⟩,
   fun ⟨hep, heq⟩ j ↦ by simp only [ofSignPairSeq_apply, hep j, heq j]⟩

end Basic

section AutocorrelationAndSDF

variable {ℓ : ℕ} [NeZero ℓ]

private lemma two_mul_re_ofSignPair_mul_star {u₁ v₁ u₂ v₂ : ℤ}
    (hu₁ : u₁ = 1 ∨ u₁ = -1) (hv₁ : v₁ = 1 ∨ v₁ = -1)
    (hu₂ : u₂ = 1 ∨ u₂ = -1) (hv₂ : v₂ = 1 ∨ v₂ = -1) :
    2 * (GaussianInt.ofSignPair u₁ v₁ * star (GaussianInt.ofSignPair u₂ v₂)).re =
      u₁ * u₂ + v₁ * v₂ := by
  rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
    rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> decide

private lemma two_mul_im_ofSignPair_mul_star {u₁ v₁ u₂ v₂ : ℤ}
    (hu₁ : u₁ = 1 ∨ u₁ = -1) (hv₁ : v₁ = 1 ∨ v₁ = -1)
    (hu₂ : u₂ = 1 ∨ u₂ = -1) (hv₂ : v₂ = 1 ∨ v₂ = -1) :
    2 * (GaussianInt.ofSignPair u₁ v₁ * star (GaussianInt.ofSignPair u₂ v₂)).im =
      u₁ * v₂ - v₁ * u₂ := by
  rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
    rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> decide

/-- Real-part autocorrelation identity $2\, \mathrm{re}(\mathrm{PAF}(\Gamma(p, q), k)) =
\mathrm{PAF}(p, k) + \mathrm{PAF}(q, k)$. -/
theorem two_mul_re_periodicAutocorr_ofSignPairSeq {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) (k : ZMod ℓ) :
    2 * (Function.periodicAutocorr (ofSignPairSeq p q) k).re =
      Function.periodicAutocorr p k + Function.periodicAutocorr q k := by
  rw [Function.periodicAutocorr_apply, re_sum, Finset.mul_sum, Function.periodicAutocorr_apply,
    Function.periodicAutocorr_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [ofSignPairSeq_apply, star_trivial] using
      two_mul_re_ofSignPair_mul_star (hp j) (hq j) (hp (j + k)) (hq (j + k))

/-- Imaginary-part autocorrelation identity $2\, \mathrm{im}(\mathrm{PAF}(\Gamma(p, q), k)) =
C_{p, q}(k) - C_{q, p}(k)$. -/
theorem two_mul_im_periodicAutocorr_ofSignPairSeq {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) (k : ZMod ℓ) :
    2 * (Function.periodicAutocorr (ofSignPairSeq p q) k).im =
      Function.periodicCrossCorr p q k - Function.periodicCrossCorr q p k := by
  rw [Function.periodicAutocorr_apply, im_sum, Finset.mul_sum, Function.periodicCrossCorr_apply,
    Function.periodicCrossCorr_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [ofSignPairSeq_apply, star_trivial] using
      two_mul_im_ofSignPair_mul_star (hp j) (hq j) (hp (j + k)) (hq (j + k))

/-- Complex periodic autocorrelation expansion for `ZMod.ofSignPairSeq p q`. -/
theorem toComplex_periodicAutocorr_ofSignPairSeq {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) (k : ZMod ℓ) :
    ((Function.periodicAutocorr (ofSignPairSeq p q) k : GaussianInt) : ℂ) =
      (((Function.periodicAutocorr p k + Function.periodicAutocorr q k : ℤ) : ℂ) / 2) +
        (Complex.I / 2) *
          ((Function.periodicCrossCorr p q k - Function.periodicCrossCorr q p k : ℤ) : ℂ) := by
  have hre : ((2 * (Function.periodicAutocorr (ofSignPairSeq p q) k).re : ℤ) : ℂ) =
      ((Function.periodicAutocorr p k + Function.periodicAutocorr q k : ℤ) : ℂ) := by
    exact_mod_cast two_mul_re_periodicAutocorr_ofSignPairSeq hp hq k
  have him : ((2 * (Function.periodicAutocorr (ofSignPairSeq p q) k).im : ℤ) : ℂ) =
      ((Function.periodicCrossCorr p q k - Function.periodicCrossCorr q p k : ℤ) : ℂ) := by
    exact_mod_cast two_mul_im_periodicAutocorr_ofSignPairSeq hp hq k
  rw [GaussianInt.toComplex_def]; push_cast at hre him ⊢
  linear_combination (1 / 2 : ℂ) * hre + (Complex.I / 2) * him

/-- Binary quadruple criterion for `IsQuaternaryLegendrePair` on Gray sequences in terms of
four-row autocorrelation sum `-4` and vanishing skew cross-correlation sum. -/
theorem isQuaternaryLegendrePair_ofSignPairSeq_iff {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    IsQuaternaryLegendrePair (ofSignPairSeq p q) (ofSignPairSeq r s) ↔
      ∀ k : ZMod ℓ, k ≠ 0 →
        Function.periodicAutocorr p k + Function.periodicAutocorr q k +
            Function.periodicAutocorr r k + Function.periodicAutocorr s k = -4 ∧
          Function.periodicCrossCorr p q k - Function.periodicCrossCorr q p k +
            Function.periodicCrossCorr r s k - Function.periodicCrossCorr s r k = 0 := by
  rw [isQuaternaryLegendrePair_iff, and_iff_right (ofSignPairSeq_mem_unitary hp hq),
    and_iff_right (ofSignPairSeq_mem_unitary hr hs)]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  rw [Zsqrtd.ext_iff, Zsqrtd.re_add, Zsqrtd.im_add]
  have hre1 := two_mul_re_periodicAutocorr_ofSignPairSeq hp hq k
  have hre2 := two_mul_re_periodicAutocorr_ofSignPairSeq hr hs k
  have him1 := two_mul_im_periodicAutocorr_ofSignPairSeq hp hq k
  have him2 := two_mul_im_periodicAutocorr_ofSignPairSeq hr hs k
  change (_ = (-2 : ℤ) ∧ _ = (0 : ℤ)) ↔ _; omega

/-- Asymmetric sharpness witness on `ZMod 3`: `{1, -1}` rows whose four autocorrelations sum to
`-4` for all `k ≠ 0` yet fail the cross-term condition and do not form a quaternary Legendre
pair. -/
theorem exists_asymmetric_four_row_paf_not_qlp :
    ∃ p q r s : ZMod 3 → ℤ,
      (∀ j, p j = 1 ∨ p j = -1) ∧ (∀ j, q j = 1 ∨ q j = -1) ∧
        (∀ j, r j = 1 ∨ r j = -1) ∧ (∀ j, s j = 1 ∨ s j = -1) ∧
        (∀ k : ZMod 3, k ≠ 0 →
          Function.periodicAutocorr p k + Function.periodicAutocorr q k +
            Function.periodicAutocorr r k + Function.periodicAutocorr s k = -4) ∧
        (∃ k : ZMod 3, k ≠ 0 ∧
          Function.periodicCrossCorr p q k - Function.periodicCrossCorr q p k +
            Function.periodicCrossCorr r s k - Function.periodicCrossCorr s r k ≠ 0) ∧
        ¬ IsQuaternaryLegendrePair (ofSignPairSeq p q) (ofSignPairSeq r s) := by
  let p : ZMod 3 → ℤ := fun j ↦ if j = 2 then -1 else 1
  let q : ZMod 3 → ℤ := fun j ↦ if j = 1 then -1 else 1
  have hp : ∀ j, p j = 1 ∨ p j = -1 := fun j ↦ by fin_cases j <;> decide
  have hq : ∀ j, q j = 1 ∨ q j = -1 := fun j ↦ by fin_cases j <;> decide
  have hpaf : ∀ k : ZMod 3, k ≠ 0 →
      Function.periodicAutocorr p k + Function.periodicAutocorr q k +
        Function.periodicAutocorr p k + Function.periodicAutocorr q k = -4 := fun k hk ↦ by
    fin_cases k <;> [exact False.elim (hk rfl); decide; decide]
  have hcross : Function.periodicCrossCorr p q 1 - Function.periodicCrossCorr q p 1 +
      Function.periodicCrossCorr p q 1 - Function.periodicCrossCorr q p 1 ≠ 0 := by decide
  refine ⟨p, q, p, q, hp, hq, hp, hq, hpaf, ⟨1, by decide, hcross⟩, ?_⟩
  rw [isQuaternaryLegendrePair_ofSignPairSeq_iff hp hq hp hq]
  exact fun h ↦ hcross (h 1 (by decide)).2

/-- Symmetric four-row Gray reduction: when `p, q, r, s` are `Function.Even`, the skew cross-terms
vanish automatically. -/
theorem isQuaternaryLegendrePair_ofSignPairSeq_iff_of_even {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hep : Function.Even p) (heq : Function.Even q)
    (her : Function.Even r) (hes : Function.Even s) :
    IsQuaternaryLegendrePair (ofSignPairSeq p q) (ofSignPairSeq r s) ↔
      ∀ k : ZMod ℓ, k ≠ 0 →
        Function.periodicAutocorr p k + Function.periodicAutocorr q k +
          Function.periodicAutocorr r k + Function.periodicAutocorr s k = -4 := by
  rw [isQuaternaryLegendrePair_ofSignPairSeq_iff hp hq hr hs]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  rw [hep.periodicCrossCorr_comm heq k, her.periodicCrossCorr_comm hes k]; omega

/-- Unnormalized supplementary difference family equivalence for symmetric `{1, -1}` Gray rows on
`ZMod ℓ` (`2 ≤ ℓ`). -/
theorem isQuaternaryLegendrePair_even_iff_exists_sdf (hℓ : 2 ≤ ℓ) {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hep : Function.Even p) (heq : Function.Even q)
    (her : Function.Even r) (hes : Function.Even s) :
    IsQuaternaryLegendrePair (ofSignPairSeq p q) (ofSignPairSeq r s) ↔
      ∃ lam : ℕ,
        #(Finset.negSupportFinset p) + #(Finset.negSupportFinset q) +
            #(Finset.negSupportFinset r) + #(Finset.negSupportFinset s) = ℓ + 1 + lam ∧
          Finset.IsSupplementaryDifferenceFamily
            ![Finset.negSupportFinset p, Finset.negSupportFinset q,
              Finset.negSupportFinset r, Finset.negSupportFinset s]
            ![#(Finset.negSupportFinset p), #(Finset.negSupportFinset q),
              #(Finset.negSupportFinset r), #(Finset.negSupportFinset s)]
            lam := by
  rw [isQuaternaryLegendrePair_ofSignPairSeq_iff_of_even hp hq hr hs hep heq her hes]
  set Dp := Finset.negSupportFinset p; set Dq := Finset.negSupportFinset q
  set Dr := Finset.negSupportFinset r; set Ds := Finset.negSupportFinset s
  have hexp : ∀ k : ZMod ℓ,
      Function.periodicAutocorr p k + Function.periodicAutocorr q k +
          Function.periodicAutocorr r k + Function.periodicAutocorr s k =
        4 * (ℓ : ℤ) - 4 * ((#Dp + #Dq + #Dr + #Ds : ℕ) : ℤ) +
          4 * ((Finset.addDiffCount Dp Dp k + Finset.addDiffCount Dq Dq k +
            Finset.addDiffCount Dr Dr k + Finset.addDiffCount Ds Ds k : ℕ) : ℤ) := fun k ↦ by
    rw [Finset.periodicAutocorr_eq_of_sign hp k, Finset.periodicAutocorr_eq_of_sign hq k,
      Finset.periodicAutocorr_eq_of_sign hr k, Finset.periodicAutocorr_eq_of_sign hs k, ZMod.card]
    push_cast; ring
  have hsum4 : ∀ k : ZMod ℓ,
      (∑ i : Fin 4, Finset.addDiffCount (![Dp, Dq, Dr, Ds] i) (![Dp, Dq, Dr, Ds] i) k) =
        Finset.addDiffCount Dp Dp k + Finset.addDiffCount Dq Dq k +
          Finset.addDiffCount Dr Dr k + Finset.addDiffCount Ds Ds k := fun k ↦ by
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro hpaf
    set lam : ℕ := Finset.addDiffCount Dp Dp 1 + Finset.addDiffCount Dq Dq 1 +
      Finset.addDiffCount Dr Dr 1 + Finset.addDiffCount Ds Ds 1
    have h1 := hpaf 1 (one_ne_zero_of_two_le hℓ); rw [hexp 1] at h1
    have hcards : #Dp + #Dq + #Dr + #Ds = ℓ + 1 + lam := by omega
    refine ⟨lam, hcards, Finset.isSupplementaryDifferenceFamily_iff.mpr ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩⟩
    · fin_cases i <;> rfl
    · have hk' := hpaf k hk; rw [hexp k, hcards] at hk'; rw [hsum4 k]; omega
  · rintro ⟨lam, hcards, hsdf⟩ k hk
    have hdk := hsdf.sum_addDiffCount_eq hk; rw [hsum4 k] at hdk
    rw [hexp k, hcards, hdk]; push_cast; ring

end AutocorrelationAndSDF

section NormalizedEvenAndRowSums

private lemma two_mul_re_sum_ofSignPairSeq {ℓ : ℕ} [NeZero ℓ] {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) :
    2 * (∑ j, ofSignPairSeq p q j).re = (∑ j, p j) + (∑ j, q j) := by
  rw [re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hp j with h1 | h1 <;> rcases hq j with h2 | h2 <;>
    (change 2 * (GaussianInt.ofSignPair (p j) (q j)).re = p j + q j; rw [h1, h2]; decide)

private lemma two_mul_im_sum_ofSignPairSeq {ℓ : ℕ} [NeZero ℓ] {p q : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1) :
    2 * (∑ j, ofSignPairSeq p q j).im = (∑ j, p j) - (∑ j, q j) := by
  rw [im_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hp j with h1 | h1 <;> rcases hq j with h2 | h2 <;>
    (change 2 * (GaussianInt.ofSignPair (p j) (q j)).im = p j - q j; rw [h1, h2]; decide)

private lemma sum_eq_card_negSupportFinset {ℓ : ℕ} [NeZero ℓ] {x : ZMod ℓ → ℤ}
    (hx : ∀ j, x j = 1 ∨ x j = -1) :
    ∑ j, x j = (ℓ : ℤ) - 2 * (#(Finset.negSupportFinset x) : ℤ) := by
  conv_lhs => rw [← Finset.signedIndicatorSeq_negSupportFinset hx]
  rw [Finset.sum_signedIndicatorSeq, ZMod.card]

/-- Equivalence between normalized symmetric Gray-row quaternary Legendre pairs on `ZMod (2 * n)`
and `(2n; (n, n, n - 1, n); 2n - 2)`-supplementary difference families formed by
`(D_p, D_q, D_r, D_s)`. -/
theorem isQuaternaryLegendrePair_normalized_iff_isSupplementaryDifferenceFamily
    {n : ℕ} [NeZero n] {p q r s : ZMod (2 * n) → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hep : Function.Even p) (heq : Function.Even q)
    (her : Function.Even r) (hes : Function.Even s) :
    (IsQuaternaryLegendrePair (ofSignPairSeq p q) (ofSignPairSeq r s) ∧
      (∑ j, ofSignPairSeq p q j) = 0 ∧ (∑ j, ofSignPairSeq r s j) = ⟨1, 1⟩) ↔
      Finset.IsSupplementaryDifferenceFamily
        ![Finset.negSupportFinset p, Finset.negSupportFinset q,
          Finset.negSupportFinset r, Finset.negSupportFinset s]
        ![n, n, n - 1, n] (2 * n - 2) := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have h2n : 2 ≤ 2 * n := by omega
  have hsums_iff :
      ((∑ j, ofSignPairSeq p q j) = 0 ∧ (∑ j, ofSignPairSeq r s j) = ⟨1, 1⟩) ↔
        #(Finset.negSupportFinset p) = n ∧ #(Finset.negSupportFinset q) = n ∧
          #(Finset.negSupportFinset r) = n - 1 ∧ #(Finset.negSupportFinset s) = n := by
    rw [Zsqrtd.ext_iff, Zsqrtd.ext_iff]
    have hre1 := two_mul_re_sum_ofSignPairSeq hp hq
    have him1 := two_mul_im_sum_ofSignPairSeq hp hq
    have hre2 := two_mul_re_sum_ofSignPairSeq hr hs
    have him2 := two_mul_im_sum_ofSignPairSeq hr hs
    rw [sum_eq_card_negSupportFinset hp, sum_eq_card_negSupportFinset hq] at hre1 him1
    rw [sum_eq_card_negSupportFinset hr, sum_eq_card_negSupportFinset hs] at hre2 him2
    change ((_ = (0 : ℤ) ∧ _ = (0 : ℤ)) ∧ _ = (1 : ℤ) ∧ _ = (1 : ℤ)) ↔ _; omega
  rw [isQuaternaryLegendrePair_even_iff_exists_sdf h2n hp hq hr hs hep heq her hes,
    Finset.isSupplementaryDifferenceFamily_iff]
  constructor
  · rintro ⟨⟨lam, htot, hsdf⟩, hnorm⟩
    obtain ⟨hc_p, hc_q, hc_r, hc_s⟩ := hsums_iff.mp hnorm
    obtain rfl : lam = 2 * n - 2 := by omega
    refine ⟨fun i ↦ ?_, fun g hg ↦ hsdf.sum_addDiffCount_eq hg⟩
    fin_cases i <;> assumption
  · rintro ⟨hκ, hdiff⟩
    have hcards : #(Finset.negSupportFinset p) = n ∧ #(Finset.negSupportFinset q) = n ∧
        #(Finset.negSupportFinset r) = n - 1 ∧ #(Finset.negSupportFinset s) = n :=
      ⟨hκ 0, hκ 1, hκ 2, hκ 3⟩
    have hsdf' : Finset.IsSupplementaryDifferenceFamily
        ![Finset.negSupportFinset p, Finset.negSupportFinset q,
          Finset.negSupportFinset r, Finset.negSupportFinset s]
        ![#(Finset.negSupportFinset p), #(Finset.negSupportFinset q),
          #(Finset.negSupportFinset r), #(Finset.negSupportFinset s)] (2 * n - 2) :=
      Finset.isSupplementaryDifferenceFamily_iff.mpr ⟨fun i ↦ by fin_cases i <;> rfl, hdiff⟩
    exact ⟨⟨2 * n - 2, by omega, hsdf'⟩, hsums_iff.mpr hcards⟩

/-- Every reversible `(2n; (n, n, n - 1, n); 2n - 2)`-supplementary difference family
`(Dp, Dq, Dr, Ds)` on `ZMod (2 * n)` yields a normalized symmetric-row quaternary Legendre pair via
`Finset.signedIndicatorSeq`. -/
theorem isQuaternaryLegendrePair_of_isSupplementaryDifferenceFamily {n : ℕ} [NeZero n]
    {Dp Dq Dr Ds : Finset (ZMod (2 * n))}
    (hDp : Dp.IsNegClosed) (hDq : Dq.IsNegClosed) (hDr : Dr.IsNegClosed) (hDs : Ds.IsNegClosed)
    (hsdf : Finset.IsSupplementaryDifferenceFamily ![Dp, Dq, Dr, Ds] ![n, n, n - 1, n]
      (2 * n - 2)) :
    IsQuaternaryLegendrePair
        (ofSignPairSeq Dp.signedIndicatorSeq Dq.signedIndicatorSeq)
        (ofSignPairSeq Dr.signedIndicatorSeq Ds.signedIndicatorSeq) ∧
      (∑ j, ofSignPairSeq Dp.signedIndicatorSeq Dq.signedIndicatorSeq j) = 0 ∧
      (∑ j, ofSignPairSeq Dr.signedIndicatorSeq Ds.signedIndicatorSeq j) = ⟨1, 1⟩ ∧
      Function.Even (ofSignPairSeq Dp.signedIndicatorSeq Dq.signedIndicatorSeq) ∧
      Function.Even (ofSignPairSeq Dr.signedIndicatorSeq Ds.signedIndicatorSeq) := by
  have hep := (Finset.even_signedIndicatorSeq_iff Dp).mpr hDp
  have heq := (Finset.even_signedIndicatorSeq_iff Dq).mpr hDq
  have her := (Finset.even_signedIndicatorSeq_iff Dr).mpr hDr
  have hes := (Finset.even_signedIndicatorSeq_iff Ds).mpr hDs
  have hnorm := (isQuaternaryLegendrePair_normalized_iff_isSupplementaryDifferenceFamily
    Dp.signedIndicatorSeq_eq_one_or_neg_one Dq.signedIndicatorSeq_eq_one_or_neg_one
    Dr.signedIndicatorSeq_eq_one_or_neg_one Ds.signedIndicatorSeq_eq_one_or_neg_one
    hep heq her hes).mpr (by simpa only [Finset.negSupportFinset_signedIndicatorSeq] using hsdf)
  exact ⟨hnorm.1, hnorm.2.1, hnorm.2.2,
    (even_ofSignPairSeq_iff Dp.signedIndicatorSeq_eq_one_or_neg_one
      Dq.signedIndicatorSeq_eq_one_or_neg_one).mpr ⟨hep, heq⟩,
    (even_ofSignPairSeq_iff Dr.signedIndicatorSeq_eq_one_or_neg_one
      Ds.signedIndicatorSeq_eq_one_or_neg_one).mpr ⟨her, hes⟩⟩

private lemma even_odd_gray_hom {m : ℕ} [NeZero m] (f : GaussianInt →+ ℤ)
    (X : ZMod (2 * m) → GaussianInt) :
    (evenIndexSum m (fun j ↦ f (X j)), oddIndexSum m (fun j ↦ f (X j))) =
      (f (evenIndexSum m X), f (∑ j, X j) - f (evenIndexSum m X)) := by
  have hev := evenIndexSum_map f m X
  have htot := evenIndexSum_add_oddIndexSum m (fun j ↦ f (X j))
  rw [← map_sum f X Finset.univ, hev] at htot
  exact Prod.ext hev (by omega)

private def grayPosHom : GaussianInt →+ ℤ :=
  ⟨⟨GaussianInt.graySignPos, rfl⟩, fun a b ↦ by
    simp only [GaussianInt.graySignPos_def, Zsqrtd.re_add, Zsqrtd.im_add]; ring⟩

private def grayNegHom : GaussianInt →+ ℤ :=
  ⟨⟨GaussianInt.graySignNeg, rfl⟩, fun a b ↦ by
    simp only [GaussianInt.graySignNeg_def, Zsqrtd.re_add, Zsqrtd.im_add]; ring⟩

/-- Even-index and odd-index sums of `ZMod.grayRowPos A` on `ZMod (2 * m)` when `∑ j, A j = 0`. -/
theorem evenIndexSum_oddIndexSum_grayRowPos_of_sum_eq_zero {m : ℕ} [NeZero m]
    {A : ZMod (2 * m) → GaussianInt} (hA0 : (∑ j, A j) = 0) :
    (evenIndexSum m (grayRowPos A), oddIndexSum m (grayRowPos A)) =
      ((evenIndexSum m A).re + (evenIndexSum m A).im,
        -(evenIndexSum m A).re - (evenIndexSum m A).im) := by
  have h := even_odd_gray_hom grayPosHom A
  rw [hA0, map_zero] at h
  refine h.trans (Prod.ext rfl ?_)
  change 0 - ((evenIndexSum m A).re + (evenIndexSum m A).im) = _; omega

/-- Even-index and odd-index sums of `ZMod.grayRowNeg A` on `ZMod (2 * m)` when `∑ j, A j = 0`. -/
theorem evenIndexSum_oddIndexSum_grayRowNeg_of_sum_eq_zero {m : ℕ} [NeZero m]
    {A : ZMod (2 * m) → GaussianInt} (hA0 : (∑ j, A j) = 0) :
    (evenIndexSum m (grayRowNeg A), oddIndexSum m (grayRowNeg A)) =
      ((evenIndexSum m A).re - (evenIndexSum m A).im,
        -(evenIndexSum m A).re + (evenIndexSum m A).im) := by
  have h := even_odd_gray_hom grayNegHom A
  rw [hA0, map_zero] at h
  refine h.trans (Prod.ext rfl ?_)
  change 0 - ((evenIndexSum m A).re - (evenIndexSum m A).im) = _; omega

/-- Even-index and odd-index sums of `ZMod.grayRowPos B` on `ZMod (2 * m)` when
`∑ j, B j = ⟨1, 1⟩`. -/
theorem evenIndexSum_oddIndexSum_grayRowPos_of_sum_eq_one_add_I {m : ℕ} [NeZero m]
    {B : ZMod (2 * m) → GaussianInt} (hB0 : (∑ j, B j) = ⟨1, 1⟩) :
    (evenIndexSum m (grayRowPos B), oddIndexSum m (grayRowPos B)) =
      ((evenIndexSum m B).re + (evenIndexSum m B).im,
        2 - (evenIndexSum m B).re - (evenIndexSum m B).im) := by
  have h := even_odd_gray_hom grayPosHom B
  rw [hB0] at h
  exact h.trans (Prod.ext rfl (by change (1 + 1 : ℤ) - (_ + _) = _; omega))

/-- Even-index and odd-index sums of `ZMod.grayRowNeg B` on `ZMod (2 * m)` when
`∑ j, B j = ⟨1, 1⟩`. -/
theorem evenIndexSum_oddIndexSum_grayRowNeg_of_sum_eq_one_add_I {m : ℕ} [NeZero m]
    {B : ZMod (2 * m) → GaussianInt} (hB0 : (∑ j, B j) = ⟨1, 1⟩) :
    (evenIndexSum m (grayRowNeg B), oddIndexSum m (grayRowNeg B)) =
      ((evenIndexSum m B).re - (evenIndexSum m B).im,
        -(evenIndexSum m B).re + (evenIndexSum m B).im) := by
  have h := even_odd_gray_hom grayNegHom B
  rw [hB0] at h
  exact h.trans (Prod.ext rfl (by change (1 - 1 : ℤ) - (_ - _) = _; omega))

end NormalizedEvenAndRowSums

section FourRowCompression

private lemma periodicAutocorr_zero_eq_sum_sq {G R : Type*} [AddCommGroup G] [Fintype G]
    [CommSemiring R] [StarRing R] [TrivialStar R] (X : G → R) :
    Function.periodicAutocorr X 0 = ∑ m : G, X m ^ 2 := by
  rw [Function.periodicAutocorr_zero]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [star_trivial, sq]

variable {ℓ d : ℕ} [NeZero ℓ] [NeZero (ℓ / d)]

private lemma four_mul_sum_periodicAutocorr_halfCompress (hd : d ∣ ℓ)
    (p q r s : ZMod ℓ → ℤ) (k : ZMod (ℓ / d)) :
    4 * (Function.periodicAutocorr (halfCompress hd p) k +
        Function.periodicAutocorr (halfCompress hd q) k +
        Function.periodicAutocorr (halfCompress hd r) k +
        Function.periodicAutocorr (halfCompress hd s) k) =
      ((cyclicPeriodize hd (fun w ↦
        Function.periodicAutocorr p w + Function.periodicAutocorr q w +
          Function.periodicAutocorr r w + Function.periodicAutocorr s w) k : ℤ) : ℚ) := by
  have hlin : 4 * (Function.periodicAutocorr (halfCompress hd p) k +
      Function.periodicAutocorr (halfCompress hd q) k +
      Function.periodicAutocorr (halfCompress hd r) k +
      Function.periodicAutocorr (halfCompress hd s) k) =
        4 * Function.periodicAutocorr (halfCompress hd p) k +
          4 * Function.periodicAutocorr (halfCompress hd q) k +
          4 * Function.periodicAutocorr (halfCompress hd r) k +
          4 * Function.periodicAutocorr (halfCompress hd s) k := by ring
  rw [hlin, four_mul_periodicAutocorr_halfCompress, four_mul_periodicAutocorr_halfCompress,
    four_mul_periodicAutocorr_halfCompress, four_mul_periodicAutocorr_halfCompress]
  simp only [cyclicPeriodize_apply, Finset.sum_add_distrib]; push_cast; ring

private lemma periodicAutocorr_zero_of_sign {x : ZMod ℓ → ℤ} (hx : ∀ j, x j = 1 ∨ x j = -1) :
    Function.periodicAutocorr x 0 = ℓ := by
  rw [Function.periodicAutocorr_zero]
  have h1 : ∀ j : ZMod ℓ, x j * star (x j) = 1 := fun j ↦ by
    rw [star_trivial]; rcases hx j with h | h <;> [rw [h]; rw [h]] <;> norm_num
  simp only [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_one]

/-- Off-origin four-row rational compression identity: for `d ∣ ℓ`, off-origin four-row
autocorrelation sum `-4` compresses to `-d` in `ℚ` on `ZMod (ℓ / d)`. -/
theorem sum_periodicAutocorr_halfCompress_eq_neg_div (hd : d ∣ ℓ) {p q r s : ZMod ℓ → ℤ}
    (hpaf : ∀ w : ZMod ℓ, w ≠ 0 →
      Function.periodicAutocorr p w + Function.periodicAutocorr q w +
        Function.periodicAutocorr r w + Function.periodicAutocorr s w = -4)
    {k : ZMod (ℓ / d)} (hk : k ≠ 0) :
    Function.periodicAutocorr (halfCompress hd p) k +
        Function.periodicAutocorr (halfCompress hd q) k +
        Function.periodicAutocorr (halfCompress hd r) k +
        Function.periodicAutocorr (halfCompress hd s) k = -(d : ℚ) := by
  have h4 := four_mul_sum_periodicAutocorr_halfCompress hd p q r s k
  rw [cyclicPeriodize_apply] at h4
  have hne : ∀ t : Fin d,
      ((k.val : ZMod ℓ) + (t.val : ZMod ℓ) * ((ℓ / d : ℕ) : ZMod ℓ)) ≠ 0 := fun t h0 ↦ by
    let π : ZMod ℓ →+* ZMod (ℓ / d) := castHom (Nat.div_dvd_of_dvd hd) (ZMod (ℓ / d))
    have hπ := congrArg π h0
    simp only [map_zero, map_add, map_mul, map_natCast, natCast_zmod_val, natCast_self,
      mul_zero, add_zero] at hπ
    exact hk hπ
  rw [Finset.sum_congr rfl fun t _ ↦ hpaf _ (hne t), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h4
  push_cast at h4; linarith

/-- Total squared-entry energy $\ell - d + 1$ of the four half-scaled compressed rows on
`ZMod (ℓ / d)`. -/
theorem sum_sq_halfCompress_eq (hd : d ∣ ℓ) {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hpaf : ∀ w : ZMod ℓ, w ≠ 0 →
      Function.periodicAutocorr p w + Function.periodicAutocorr q w +
        Function.periodicAutocorr r w + Function.periodicAutocorr s w = -4) :
    (∑ m : ZMod (ℓ / d),
      (halfCompress hd p m ^ 2 + halfCompress hd q m ^ 2 +
        halfCompress hd r m ^ 2 + halfCompress hd s m ^ 2)) =
      (ℓ : ℚ) - (d : ℚ) + 1 := by
  have hsum_sq : (∑ m : ZMod (ℓ / d),
      (halfCompress hd p m ^ 2 + halfCompress hd q m ^ 2 +
        halfCompress hd r m ^ 2 + halfCompress hd s m ^ 2)) =
      Function.periodicAutocorr (halfCompress hd p) 0 +
        Function.periodicAutocorr (halfCompress hd q) 0 +
        Function.periodicAutocorr (halfCompress hd r) 0 +
        Function.periodicAutocorr (halfCompress hd s) 0 := by
    simp only [periodicAutocorr_zero_eq_sum_sq, Finset.sum_add_distrib]
  rw [hsum_sq]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (NeZero.ne ℓ) hd)
  have hq_pos : 0 < ℓ / d := NeZero.pos (ℓ / d)
  have h4 := four_mul_sum_periodicAutocorr_halfCompress hd p q r s 0
  rw [cyclicPeriodize_apply] at h4
  let t0 : Fin d := ⟨0, hd_pos⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)] at h4
  have ht0 :
      ((0 : ZMod (ℓ / d)).val : ZMod ℓ) + (t0.val : ZMod ℓ) * ((ℓ / d : ℕ) : ZMod ℓ) = 0 := by
    simp [t0]
  have h0val : Function.periodicAutocorr p 0 + Function.periodicAutocorr q 0 +
      Function.periodicAutocorr r 0 + Function.periodicAutocorr s 0 = 4 * (ℓ : ℤ) := by
    rw [periodicAutocorr_zero_of_sign hp, periodicAutocorr_zero_of_sign hq,
      periodicAutocorr_zero_of_sign hr, periodicAutocorr_zero_of_sign hs]; ring
  have hne : ∀ t ∈ (Finset.univ : Finset (Fin d)).erase t0,
      (((0 : ZMod (ℓ / d)).val : ZMod ℓ) + (t.val : ZMod ℓ) * ((ℓ / d : ℕ) : ZMod ℓ)) ≠ 0 := by
    intro t ht h0
    have ht_ne : t.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp ht).1 (Fin.ext hv)
    have ht_pos : 0 < t.val * (ℓ / d) := Nat.mul_pos (Nat.pos_of_ne_zero ht_ne) hq_pos
    have ht_lt : t.val * (ℓ / d) < ℓ := by
      calc t.val * (ℓ / d) < d * (ℓ / d) := Nat.mul_lt_mul_of_pos_right t.isLt hq_pos
        _ = ℓ := Nat.mul_div_cancel' hd
    rw [val_zero, Nat.cast_zero, zero_add, ← Nat.cast_mul] at h0
    have hval := congrArg ZMod.val h0
    rw [val_cast_of_lt ht_lt, val_zero] at hval; omega
  rw [ht0, h0val, Finset.sum_congr rfl fun t ht ↦ hpaf _ (hne t ht), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Int.natCast_sub hd_pos] at h4
  push_cast at h4; linarith

/-- Off-origin four-row integer compression identity when `d` is even. -/
theorem sum_periodicAutocorr_halfIntCompress_eq_neg (hd : d ∣ ℓ) (hd_even : Even d)
    {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hpaf : ∀ w : ZMod ℓ, w ≠ 0 →
      Function.periodicAutocorr p w + Function.periodicAutocorr q w +
        Function.periodicAutocorr r w + Function.periodicAutocorr s w = -4)
    {k : ZMod (ℓ / d)} (hk : k ≠ 0) :
    Function.periodicAutocorr (halfIntCompress hd p) k +
        Function.periodicAutocorr (halfIntCompress hd q) k +
        Function.periodicAutocorr (halfIntCompress hd r) k +
        Function.periodicAutocorr (halfIntCompress hd s) k = -(d : ℤ) := by
  refine Int.cast_injective (α := ℚ) ?_; push_cast
  rw [periodicAutocorr_halfIntCompress_cast hd hd_even hp k,
    periodicAutocorr_halfIntCompress_cast hd hd_even hq k,
    periodicAutocorr_halfIntCompress_cast hd hd_even hr k,
    periodicAutocorr_halfIntCompress_cast hd hd_even hs k]
  exact sum_periodicAutocorr_halfCompress_eq_neg_div hd hpaf hk

/-- Total squared-entry energy $\ell - d + 1$ of the four integer compressed rows when `d` is
even. -/
theorem sum_sq_halfIntCompress_eq (hd : d ∣ ℓ) (hd_even : Even d)
    {p q r s : ZMod ℓ → ℤ}
    (hp : ∀ j, p j = 1 ∨ p j = -1) (hq : ∀ j, q j = 1 ∨ q j = -1)
    (hr : ∀ j, r j = 1 ∨ r j = -1) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hpaf : ∀ w : ZMod ℓ, w ≠ 0 →
      Function.periodicAutocorr p w + Function.periodicAutocorr q w +
        Function.periodicAutocorr r w + Function.periodicAutocorr s w = -4) :
    (∑ m : ZMod (ℓ / d),
      (halfIntCompress hd p m ^ 2 + halfIntCompress hd q m ^ 2 +
        halfIntCompress hd r m ^ 2 + halfIntCompress hd s m ^ 2)) =
      (ℓ : ℤ) - (d : ℤ) + 1 := by
  refine Int.cast_injective (α := ℚ) ?_; push_cast
  have heq : ∀ m : ZMod (ℓ / d),
      (halfIntCompress hd p m : ℚ) ^ 2 + (halfIntCompress hd q m : ℚ) ^ 2 +
          (halfIntCompress hd r m : ℚ) ^ 2 + (halfIntCompress hd s m : ℚ) ^ 2 =
        halfCompress hd p m ^ 2 + halfCompress hd q m ^ 2 +
          halfCompress hd r m ^ 2 + halfCompress hd s m ^ 2 := fun m ↦ by
    rw [cast_halfIntCompress_eq_halfCompress hd hd_even hp m,
      cast_halfIntCompress_eq_halfCompress hd hd_even hq m,
      cast_halfIntCompress_eq_halfCompress hd hd_even hr m,
      cast_halfIntCompress_eq_halfCompress hd hd_even hs m]
  rw [Finset.sum_congr rfl fun m _ ↦ heq m]
  exact sum_sq_halfCompress_eq hd hp hq hr hs hpaf

end FourRowCompression

section LengthTwoWitness

/-- First sequence `A = (1, -1)` of the canonical normalized quaternary Legendre pair on
`ZMod 2`. -/
def qlpTwoA (j : ZMod 2) : GaussianInt := if j = 0 then 1 else -1

theorem qlpTwoA_def : qlpTwoA = fun j : ZMod 2 ↦ if j = 0 then 1 else -1 := rfl

@[simp, grind =]
theorem qlpTwoA_apply (j : ZMod 2) : qlpTwoA j = if j = 0 then 1 else -1 := rfl

/-- Second sequence `B = (1, i)` of the canonical normalized quaternary Legendre pair on
`ZMod 2`. -/
def qlpTwoB (j : ZMod 2) : GaussianInt := if j = 0 then 1 else ⟨0, 1⟩

theorem qlpTwoB_def : qlpTwoB = fun j : ZMod 2 ↦ if j = 0 then 1 else ⟨0, 1⟩ := rfl

@[simp, grind =]
theorem qlpTwoB_apply (j : ZMod 2) : qlpTwoB j = if j = 0 then 1 else ⟨0, 1⟩ := rfl

/-- `(qlpTwoA, qlpTwoB) = ((1, -1), (1, i))` is a quaternary Legendre pair of length `2`. -/
theorem isQuaternaryLegendrePair_two : IsQuaternaryLegendrePair qlpTwoA qlpTwoB := by
  rw [isQuaternaryLegendrePair_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun k hk ↦ ?_⟩
  · fin_cases j <;> rw [GaussianInt.mem_unitary_iff] <;> decide
  · fin_cases j <;> rw [GaussianInt.mem_unitary_iff] <;> decide
  · fin_cases k <;> [exact False.elim (hk rfl); decide]

/-- Total sum of `ZMod.qlpTwoA` equals `0`. -/
theorem sum_qlpTwoA : (∑ j : ZMod 2, qlpTwoA j) = 0 := by decide

/-- Total sum of `ZMod.qlpTwoB` equals `⟨1, 1⟩ = 1 + i`. -/
theorem sum_qlpTwoB : (∑ j : ZMod 2, qlpTwoB j) = ⟨1, 1⟩ := by decide

/-- `ZMod.qlpTwoA` is reflection-invariant (`Function.Even`). -/
theorem even_qlpTwoA : Function.Even qlpTwoA := fun j ↦ by fin_cases j <;> rfl

/-- `ZMod.qlpTwoB` is reflection-invariant (`Function.Even`). -/
theorem even_qlpTwoB : Function.Even qlpTwoB := fun j ↦ by fin_cases j <;> rfl

/-- Reflection-invariance of `grayRowPos qlpTwoA` on `ZMod 2`. -/
theorem even_grayRowPos_qlpTwoA : Function.Even (grayRowPos qlpTwoA) :=
  even_grayRowPos even_qlpTwoA

/-- Reflection-invariance of `grayRowNeg qlpTwoA` on `ZMod 2`. -/
theorem even_grayRowNeg_qlpTwoA : Function.Even (grayRowNeg qlpTwoA) :=
  even_grayRowNeg even_qlpTwoA

/-- Reflection-invariance of `grayRowPos qlpTwoB` on `ZMod 2`. -/
theorem even_grayRowPos_qlpTwoB : Function.Even (grayRowPos qlpTwoB) :=
  even_grayRowPos even_qlpTwoB

/-- Reflection-invariance of `grayRowNeg qlpTwoB` on `ZMod 2`. -/
theorem even_grayRowNeg_qlpTwoB : Function.Even (grayRowNeg qlpTwoB) :=
  even_grayRowNeg even_qlpTwoB

end LengthTwoWitness

end GrayReduction

end ZMod
