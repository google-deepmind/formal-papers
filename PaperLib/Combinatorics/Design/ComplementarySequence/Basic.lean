module

public import PaperLib.Analysis.Fourier.CyclicPlancherel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Autocorrelation, Power Spectral Density, Wiener–Khinchin, and Legendre Pairs

This module develops reusable infrastructure on `ZMod L` (`[NeZero L]`) for periodic
autocorrelation, power spectral density, the discrete Wiener–Khinchin theorem, and binary
Legendre pairs:

1. **Periodic autocorrelation functions (`PaperLib.ZMod.paf`, `PaperLib.ZMod.starPaf`)**:
   $\mathrm{PAF}_a(s) = \sum_{i \in \mathbb{Z}/L\mathbb{Z}} a(i)\,a(i + s)$ over any commutative
   semiring `R` and Hermitian $\mathrm{PAF}^*_a(s) = \sum_{i} a(i)\,\overline{a(i + s)}$ over any
   commutative `Star`-semiring, together with zero-lag square/norm sums, lag symmetry, sequence
   negation, unimodular scaling, conjugation, cyclic translation invariance, ring-homomorphism
   transport, total sum, and `±1`/unit-norm zero-lag evaluations.
2. **Power spectral density (`PaperLib.ZMod.psd`) and the discrete Wiener–Khinchin theorem**:
   $\mathrm{PSD}_a(k) = \|(\mathcal{F} a)(k)\|^2$ for `a : ZMod L → ℂ`, together with nonnegativity,
   zero-frequency evaluation, unimodular scaling, reflection/conjugate symmetry, cyclic translation
   invariance, Parseval spectral sum, and the discrete Wiener–Khinchin identities for complex,
   real, and integer sequences.
3. **Complementary sequences and Legendre pairs (`PaperLib.ZMod.IsComplementaryPAF`,
   `PaperLib.ZMod.IsComplementaryStarPAF`, `PaperLib.ZMod.IsLegendrePair`)**:
   pairs with constant off-zero (Hermitian) PAF sum `c`, binary `±1` Legendre pairs with off-zero
   PAF sum `-2`, unit-norm spectral characterizations, symmetries, sum-of-squares constraint,
   odd-length necessity, and normalization to sum `1`.
4. **Finite-index bridges (`Fin L ≃ ZMod L`) and obstructions**:
   canonical transport identities between `Fin L` sequences and `ZMod L` (`paf_comp_finEquiv_symm`,
   `starPaf_comp_finEquiv_symm`, `dft_comp_finEquiv_symm_neg`, `psd_comp_finEquiv_symm_neg`),
   length-`5` witness sequences (`PaperLib.ZMod.zmodFiveWitnessA`,
   `PaperLib.ZMod.zmodFiveWitnessB`), and even-length impossibility.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.ZMod.paf`, `PaperLib.ZMod.starPaf`: periodic autocorrelation functions on `ZMod L`.
* `PaperLib.ZMod.psd`: power spectral density of a complex sequence `a : ZMod L → ℂ`.
* `PaperLib.ZMod.IsComplementaryPAF`, `PaperLib.ZMod.IsComplementaryStarPAF`: pairs with
  constant off-zero (Hermitian) periodic autocorrelation sum.
* `PaperLib.ZMod.IsLegendrePair`: binary `±1` Legendre pairs with off-zero PAF sum `-2`.
* `PaperLib.ZMod.zmodFiveWitnessA`, `PaperLib.ZMod.zmodFiveWitnessB`: concrete length-`5`
  Legendre pair witness on `ZMod 5`.

## Main results

* `PaperLib.ZMod.paf_def`, `PaperLib.ZMod.paf_apply`, `PaperLib.ZMod.paf_zero`,
  `PaperLib.ZMod.paf_neg`, `PaperLib.ZMod.paf_neg_seq`, `PaperLib.ZMod.paf_cyclicTranslate`,
  `PaperLib.ZMod.paf_map`, `PaperLib.ZMod.paf_intCast`, `PaperLib.ZMod.paf_ofReal`,
  `PaperLib.ZMod.sum_paf`, `PaperLib.ZMod.paf_zero_pmOne`, `PaperLib.ZMod.starPaf_def`,
  `PaperLib.ZMod.starPaf_apply`, `PaperLib.ZMod.starPaf_eq_paf`, `PaperLib.ZMod.starPaf_zero`,
  `PaperLib.ZMod.starPaf_zero_complex`, `PaperLib.ZMod.starPaf_zero_of_norm_eq_one`,
  `PaperLib.ZMod.starPaf_neg`, `PaperLib.ZMod.starPaf_cyclicTranslate`,
  `PaperLib.ZMod.starPaf_conj`, `PaperLib.ZMod.starPaf_smul_of_norm_eq_one`,
  `PaperLib.ZMod.starPaf_map`, `PaperLib.ZMod.sum_starPaf`: periodic autocorrelation identities.
* `PaperLib.ZMod.psd_def`, `PaperLib.ZMod.psd_apply`, `PaperLib.ZMod.psd_nonneg`,
  `PaperLib.ZMod.psd_apply_zero`, `PaperLib.ZMod.psd_ofReal_zero`,
  `PaperLib.ZMod.psd_intCast_zero`, `PaperLib.ZMod.psd_smul`,
  `PaperLib.ZMod.psd_smul_of_norm_eq_one`, `PaperLib.ZMod.psd_neg_eq_psd_star`,
  `PaperLib.ZMod.psd_neg_of_real`, `PaperLib.ZMod.psd_cyclicTranslate`, `PaperLib.ZMod.sum_psd`:
  power spectral density identities on `ZMod L`.
* `PaperLib.ZMod.ofReal_psd_complex_eq_sum_starPaf_stdAddChar`,
  `PaperLib.ZMod.ofReal_psd_complex_eq_sum_starPaf_stdAddChar_neg`,
  `PaperLib.ZMod.ofReal_psd_eq_sum_paf_stdAddChar`,
  `PaperLib.ZMod.ofReal_psd_eq_sum_paf_stdAddChar_neg`, `PaperLib.ZMod.psd_eq_sum_paf_re`,
  `PaperLib.ZMod.psd_eq_sum_paf_cos`, `PaperLib.ZMod.ofReal_psd_intCast_eq_sum_paf_stdAddChar`,
  `PaperLib.ZMod.ofReal_psd_intCast_eq_sum_paf_stdAddChar_neg`,
  `PaperLib.ZMod.psd_intCast_eq_sum_paf_re`, `PaperLib.ZMod.psd_intCast_eq_sum_paf_cos`:
  discrete Wiener–Khinchin theorems.
* `PaperLib.ZMod.IsComplementaryStarPAF.psd_zero_add_psd_zero_of_norm_eq_one`,
  `PaperLib.ZMod.IsComplementaryStarPAF.psd_add_psd_of_norm_eq_one`,
  `PaperLib.ZMod.isComplementaryStarPAF_neg_two_iff_psd`,
  `PaperLib.ZMod.IsLegendrePair.sum_sq_add_sum_sq`,
  `PaperLib.ZMod.IsLegendrePair.sum_eq_one_or_neg_one`, `PaperLib.ZMod.IsLegendrePair.odd_length`,
  `PaperLib.ZMod.IsLegendrePair.exists_sum_eq_one`,
  `PaperLib.ZMod.IsLegendrePair.psd_zero_add_psd_zero`, `PaperLib.ZMod.IsLegendrePair.psd_add_psd`,
  `PaperLib.ZMod.isLegendrePair_iff_psd`: symmetries, parity, normalization, and spectral
  characterizations of complementary and Legendre pairs.
* `PaperLib.ZMod.paf_comp_finEquiv_symm`, `PaperLib.ZMod.starPaf_comp_finEquiv_symm`,
  `PaperLib.ZMod.dft_comp_finEquiv_symm_neg`, `PaperLib.ZMod.dft_comp_finEquiv_symm_neg_nat`,
  `PaperLib.ZMod.psd_comp_finEquiv_symm_neg`, `PaperLib.ZMod.cyclicTranslate_comp_finEquiv_symm`:
  `Fin L ≃ ZMod L` transport bridges.
* `PaperLib.ZMod.sum_zmodFiveWitnessA`, `PaperLib.ZMod.sum_zmodFiveWitnessB`,
  `PaperLib.ZMod.not_exists_isLegendrePair_even`, `PaperLib.ZMod.not_isLegendrePair_const_one`:
  length-`5` witness sums and obstructions.

## References

* Marcel J. E. Golay, *Complementary series*, IRE Transactions on Information Theory, 1961,
  `doi:10.1109/tit.1961.1057620`.
* Richard J. Turyn, *Hadamard matrices, Baumert-Hall units, four-symbol sequences, pulse
  compression, and surface wave encodings*, Journal of Combinatorial Theory, Series A, 1974,
  `doi:10.1016/0097-3165(74)90056-9`.
* Tom Høholdt and Jørn Justesen, *Ternary sequences with perfect periodic autocorrelation
  (Corresp.)*, IEEE Transactions on Information Theory, 1983, `doi:10.1109/tit.1983.1056707`.
* Thomas Beth, Dieter Jungnickel, and Hanfried Lenz, *Design Theory*, Cambridge University Press,
  1999, `doi:10.1017/cbo9780511549533`.
* Tom Høholdt and Jørn Justesen, *A Course in Error-Correcting Codes*, EMS Textbooks in
  Mathematics, EMS Press, 2004, `doi:10.4171/001`.
* Ilias Kotsireas, Christoph Koutschan, Dursun Bulutoglu, David Arquette, Jonathan Turner, et
  al., *Legendre pairs of lengths $\ell\equiv0$ (mod 5)*, arXiv:2111.02105 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ZMod

namespace PaperLib.ZMod

open _root_.ZMod

/-! ### Periodic Autocorrelation Function (`PaperLib.ZMod.paf`) -/

section PAF

variable {L : ℕ} [NeZero L]

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Periodic autocorrelation function (PAF) of a sequence `a : ZMod L → R` at lag `s : ZMod L`,
defined by $\mathrm{PAF}_a(s) = \sum_{i \in \mathbb{Z}/L\mathbb{Z}} a(i)\,a(i + s)$. -/
def paf (a : ZMod L → R) (s : ZMod L) : R :=
  ∑ i : ZMod L, a i * a (i + s)

/-- Function-level definitional formula for `PaperLib.ZMod.paf`. -/
theorem paf_def (a : ZMod L → R) :
    paf a = fun s ↦ ∑ i : ZMod L, a i * a (i + s) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ZMod.paf`. -/
@[grind =]
theorem paf_apply (a : ZMod L → R) (s : ZMod L) :
    paf a s = ∑ i : ZMod L, a i * a (i + s) := by rfl

/-- Evaluating the periodic autocorrelation at lag `0` yields the sum of squares of the
sequence entries. -/
theorem paf_zero (a : ZMod L → R) : paf a 0 = ∑ i : ZMod L, a i ^ 2 := by
  simp only [paf_apply, add_zero, sq]

/-- Periodic autocorrelation is an even function of the lag: `paf a (-s) = paf a s`. -/
theorem paf_neg (a : ZMod L → R) (s : ZMod L) : paf a (-s) = paf a s := by
  rw [paf_apply, paf_apply]
  refine Fintype.sum_equiv (Equiv.addRight (-s)) _ _ fun i ↦ ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right, mul_comm]

/-- Cyclic translation leaves the periodic autocorrelation unchanged:
`paf (cyclicTranslate m a) s = paf a s`. -/
theorem paf_cyclicTranslate (m : ZMod L) (a : ZMod L → R) (s : ZMod L) :
    paf (cyclicTranslate m a) s = paf a s := by
  rw [paf_apply, paf_apply]
  refine Fintype.sum_equiv (Equiv.subRight m) _ _ fun i ↦ ?_
  simp only [cyclicTranslate_apply, Equiv.subRight_apply]
  rw [sub_add_eq_add_sub]

/-- Periodic autocorrelation commutes with ring homomorphisms. -/
theorem paf_map {S : Type*} [CommSemiring S] (f : R →+* S) (a : ZMod L → R) (s : ZMod L) :
    paf (fun i ↦ f (a i)) s = f (paf a s) := by
  simp only [paf_apply, map_sum, map_mul]

/-- Summing `paf a s` over all lags `s : ZMod L` equals `(∑ i, a i) ^ 2`. -/
theorem sum_paf (a : ZMod L → R) :
    ∑ s : ZMod L, paf a s = (∑ i : ZMod L, a i) ^ 2 := by
  simp only [paf_apply]
  rw [Finset.sum_comm]
  have hrow (i : ZMod L) :
      ∑ s : ZMod L, a i * a (i + s) = a i * ∑ j : ZMod L, a j := by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft i) _ _ fun s ↦ rfl
  simp_rw [hrow, ← Finset.sum_mul, sq]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Negating the sequence preserves the periodic autocorrelation: `paf (-a) s = paf a s`. -/
theorem paf_neg_seq (a : ZMod L → R) (s : ZMod L) : paf (-a) s = paf a s := by
  simp only [paf_apply, Pi.neg_apply, neg_mul_neg]

/-- Periodic autocorrelation commutes with integer-to-ring coercion. -/
theorem paf_intCast (a : ZMod L → ℤ) (s : ZMod L) :
    paf (fun i ↦ (a i : R)) s = ((paf a s : ℤ) : R) :=
  paf_map (Int.castRingHom R) a s

/-- For any `±1`-valued sequence `a : ZMod L → R`, the zero-lag periodic autocorrelation equals
`(L : R)`. -/
theorem paf_zero_pmOne {a : ZMod L → R} (ha : ∀ i : ZMod L, a i = 1 ∨ a i = -1) :
    paf a 0 = (L : R) := by
  rw [paf_zero]
  have hsq (i : ZMod L) : a i ^ 2 = 1 := by
    rcases ha i with hi | hi <;> simp [hi]
  simp [hsq, _root_.ZMod.card]

end CommRing

/-- Periodic autocorrelation commutes with real-to-complex coercion. -/
theorem paf_ofReal (a : ZMod L → ℝ) (s : ZMod L) :
    paf (fun i ↦ (a i : ℂ)) s = ((paf a s : ℝ) : ℂ) :=
  paf_map Complex.ofRealHom a s

end PAF

/-! ### Hermitian Periodic Autocorrelation Function (`PaperLib.ZMod.starPaf`) -/

section StarPAF

variable {L : ℕ} [NeZero L]

section CommSemiring

variable {R : Type*} [CommSemiring R] [Star R]

/-- Hermitian periodic autocorrelation function (star-PAF) of `a : ZMod L → R` at lag
`s : ZMod L`, defined by $\sum_{i \in \mathbb{Z}/L\mathbb{Z}} a(i)\,\overline{a(i + s)}$. -/
def starPaf (a : ZMod L → R) (s : ZMod L) : R :=
  ∑ i : ZMod L, a i * star (a (i + s))

/-- Function-level definitional formula for `PaperLib.ZMod.starPaf`. -/
theorem starPaf_def (a : ZMod L → R) :
    starPaf a = fun s ↦ ∑ i : ZMod L, a i * star (a (i + s)) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ZMod.starPaf`. -/
@[grind =]
theorem starPaf_apply (a : ZMod L → R) (s : ZMod L) :
    starPaf a s = ∑ i : ZMod L, a i * star (a (i + s)) := by rfl

/-- Over a trivial-star semiring, `starPaf` agrees with `paf`. -/
theorem starPaf_eq_paf [TrivialStar R] (a : ZMod L → R) (s : ZMod L) :
    starPaf a s = paf a s := by
  simp only [starPaf_apply, paf_apply, star_trivial]

/-- Evaluating `starPaf` at lag `0` yields `∑ i, a i * star (a i)`. -/
theorem starPaf_zero (a : ZMod L → R) : starPaf a 0 = ∑ i : ZMod L, a i * star (a i) := by
  simp only [starPaf_apply, add_zero]

/-- Cyclic translation leaves `starPaf` unchanged:
`starPaf (cyclicTranslate m a) s = starPaf a s`. -/
theorem starPaf_cyclicTranslate (m : ZMod L) (a : ZMod L → R) (s : ZMod L) :
    starPaf (cyclicTranslate m a) s = starPaf a s := by
  rw [starPaf_apply, starPaf_apply]
  refine Fintype.sum_equiv (Equiv.subRight m) _ _ fun i ↦ ?_
  simp only [cyclicTranslate_apply, Equiv.subRight_apply]
  rw [sub_add_eq_add_sub]

/-- `starPaf` commutes with star-preserving ring homomorphisms. -/
theorem starPaf_map {S : Type*} [CommSemiring S] [Star S] (f : R →+* S)
    (hf : ∀ x, f (star x) = star (f x)) (a : ZMod L → R) (s : ZMod L) :
    starPaf (fun i ↦ f (a i)) s = f (starPaf a s) := by
  simp only [starPaf_apply, map_sum, map_mul, hf]

end CommSemiring

section StarRing

variable {R : Type*} [CommSemiring R] [StarRing R]

/-- Hermitian periodic autocorrelation satisfies conjugate lag symmetry:
`starPaf a (-s) = star (starPaf a s)`. -/
theorem starPaf_neg (a : ZMod L → R) (s : ZMod L) :
    starPaf a (-s) = star (starPaf a s) := by
  rw [starPaf_apply, starPaf_apply, star_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-s)) _ _ fun i ↦ ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right, star_mul, star_star]

/-- Conjugating a sequence conjugates its Hermitian periodic autocorrelation. -/
theorem starPaf_conj (a : ZMod L → R) (s : ZMod L) :
    starPaf (star a) s = star (starPaf a s) := by
  simp only [starPaf_apply, Pi.star_apply, star_sum, star_mul, star_star, mul_comm]

/-- Summing `starPaf a s` over all lags `s : ZMod L` equals `(∑ i, a i) * star (∑ i, a i)`. -/
theorem sum_starPaf (a : ZMod L → R) :
    ∑ s : ZMod L, starPaf a s = (∑ i : ZMod L, a i) * star (∑ i : ZMod L, a i) := by
  simp only [starPaf_apply]
  rw [Finset.sum_comm, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  exact congrArg (a i * ·) (Fintype.sum_equiv (Equiv.addLeft i) _ _ fun s ↦ rfl)

end StarRing

/-- For a complex sequence `a : ZMod L → ℂ`, `starPaf a 0 = ∑ i, (‖a i‖ : ℂ) ^ 2`. -/
theorem starPaf_zero_complex (a : ZMod L → ℂ) :
    starPaf a 0 = ∑ i : ZMod L, (‖a i‖ : ℂ) ^ 2 := by
  rw [starPaf_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- For a unit-norm complex sequence `a : ZMod L → ℂ`, `starPaf a 0 = (L : ℂ)`. -/
theorem starPaf_zero_of_norm_eq_one {a : ZMod L → ℂ} (ha : ∀ i : ZMod L, ‖a i‖ = 1) :
    starPaf a 0 = (L : ℂ) := by
  simp [starPaf_zero_complex, ha, _root_.ZMod.card]

/-- Scaling by a unit-norm complex scalar preserves `starPaf`. -/
theorem starPaf_smul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (a : ZMod L → ℂ) (s : ZMod L) :
    starPaf (u • a) s = starPaf a s := by
  simp only [starPaf_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hu1 : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
      Complex.ofReal_one]
  calc
    u * a i * (star u * star (a (i + s))) = (u * star u) * (a i * star (a (i + s))) := by ring
    _ = a i * star (a (i + s)) := by rw [hu1, one_mul]

end StarPAF

/-! ### Power Spectral Density (`PaperLib.ZMod.psd`) and Discrete Wiener–Khinchin Theorem -/

section PSD

variable {L : ℕ} [NeZero L]

/-- Power spectral density (PSD) of a complex signal `a : ZMod L → ℂ` at frequency `k : ZMod L`,
defined by $\mathrm{PSD}_a(k) = \|(\mathcal{F} a)(k)\|^2$. -/
noncomputable def psd (a : ZMod L → ℂ) (k : ZMod L) : ℝ :=
  ‖𝓕 a k‖ ^ 2

/-- Function-level definitional formula for `PaperLib.ZMod.psd`. -/
theorem psd_def (a : ZMod L → ℂ) : psd a = fun k ↦ ‖𝓕 a k‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `PaperLib.ZMod.psd`. -/
@[grind =]
theorem psd_apply (a : ZMod L → ℂ) (k : ZMod L) : psd a k = ‖𝓕 a k‖ ^ 2 := by rfl

/-- Power spectral density is nonnegative. -/
theorem psd_nonneg (a : ZMod L → ℂ) (k : ZMod L) : 0 ≤ psd a k :=
  sq_nonneg _

/-- At frequency `0`, the power spectral density equals the squared norm of the sequence sum. -/
theorem psd_apply_zero (a : ZMod L → ℂ) : psd a 0 = ‖∑ i : ZMod L, a i‖ ^ 2 := by
  rw [psd_apply, dft_apply_zero]

/-- For a real-valued sequence, the zero-frequency PSD equals `(∑ i, a i) ^ 2`. -/
theorem psd_ofReal_zero (a : ZMod L → ℝ) :
    psd (fun i ↦ (a i : ℂ)) 0 = (∑ i : ZMod L, a i) ^ 2 := by
  rw [psd_apply_zero, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For an integer-valued sequence, the zero-frequency PSD equals
`((∑ i, a i : ℤ) : ℝ) ^ 2`. -/
theorem psd_intCast_zero (a : ZMod L → ℤ) :
    psd (fun i ↦ (a i : ℂ)) 0 = ((∑ i : ZMod L, a i : ℤ) : ℝ) ^ 2 := by
  simpa using psd_ofReal_zero (fun i ↦ (a i : ℝ))

/-- Cyclic translation leaves the power spectral density unchanged:
`psd (cyclicTranslate m a) k = psd a k`. -/
theorem psd_cyclicTranslate (m : ZMod L) (a : ZMod L → ℂ) (k : ZMod L) :
    psd (cyclicTranslate m a) k = psd a k := by
  rw [psd_apply, psd_apply, dft_cyclicTranslate, smul_eq_mul, norm_mul,
    (stdAddChar (N := L)).norm_apply, one_mul]

/-- Scaling a complex signal by `u : ℂ` scales its power spectral density by `‖u‖ ^ 2`. -/
theorem psd_smul (u : ℂ) (a : ZMod L → ℂ) (k : ZMod L) :
    psd (u • a) k = ‖u‖ ^ 2 * psd a k := by
  rw [psd_apply, psd_apply, dft.map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Scaling a complex signal by a unit-norm scalar leaves its power spectral density
unchanged. -/
theorem psd_smul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (a : ZMod L → ℂ) (k : ZMod L) :
    psd (u • a) k = psd a k := by
  rw [psd_smul, hu, one_pow, one_mul]

/-- Frequency negation reverses conjugation on power spectral density:
`psd a (-k) = psd (star a) k`. -/
theorem psd_neg_eq_psd_star (a : ZMod L → ℂ) (k : ZMod L) :
    psd a (-k) = psd (star a) k := by
  rw [psd_apply, psd_apply]
  have hdft : 𝓕 a (-k) = star (𝓕 (star a) k) := by
    rw [dft_apply, dft_apply, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_mul, Pi.star_apply, star_mul', star_star, mul_neg, neg_neg]
    have hch : stdAddChar (j * k) = star (stdAddChar (-(j * k))) := by
      rw [Complex.star_def, AddChar.map_neg_eq_conj, Complex.conj_conj]
    rw [hch, mul_comm]
  rw [hdft, norm_star]

/-- Total spectral energy equals `L` times the $\ell^2$ energy of `a` (Parseval–Plancherel). -/
theorem sum_psd (a : ZMod L → ℂ) :
    ∑ k : ZMod L, psd a k = (L : ℝ) * ∑ i : ZMod L, ‖a i‖ ^ 2 := by
  simpa only [psd_apply] using sum_norm_dft_sq_eq a

/-- **Discrete Wiener–Khinchin theorem** (standard character form) for complex `a : ZMod L → ℂ`:
the complexified PSD at `k` equals $\sum_s \mathrm{PAF}^*_a(s)\,e^{2\pi i s k / L}$. -/
theorem ofReal_psd_complex_eq_sum_starPaf_stdAddChar (a : ZMod L → ℂ) (k : ZMod L) :
    ((psd a k : ℝ) : ℂ) = ∑ s : ZMod L, starPaf a s * stdAddChar (s * k) := by
  rw [psd_apply, Complex.ofReal_pow, ← Complex.mul_conj', dft_apply]
  have hconj (j : ZMod L) :
      starRingEnd ℂ (stdAddChar (-(j * k)) * a j) = stdAddChar (j * k) * star (a j) := by
    rw [map_mul, AddChar.map_neg_eq_conj, Complex.conj_conj, Complex.star_def]
  simp only [smul_eq_mul, map_sum, hconj, Finset.sum_mul_sum]
  have hterm (j : ZMod L) :
      (∑ i : ZMod L, stdAddChar (-(j * k)) * a j * (stdAddChar (i * k) * star (a i))) =
        ∑ s : ZMod L, (a j * star (a (j + s))) * stdAddChar (s * k) := by
    refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun i ↦ ?_
    simp only [Equiv.subRight_apply, add_sub_cancel]
    have hadd : stdAddChar (-(j * k)) * stdAddChar (i * k) = stdAddChar ((i - j) * k) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc
      stdAddChar (-(j * k)) * a j * (stdAddChar (i * k) * star (a i))
          = (a j * star (a i)) * (stdAddChar (-(j * k)) * stdAddChar (i * k)) := by ring
      _ = (a j * star (a i)) * stdAddChar ((i - j) * k) := by rw [hadd]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, ← starPaf_apply]

/-- **Discrete Wiener–Khinchin theorem** (negative-character DFT form) for complex
`a : ZMod L → ℂ`: the complexified PSD at `k` equals
$\sum_s \overline{\mathrm{PAF}^*_a(s)}\,e^{-2\pi i s k / L}$. -/
theorem ofReal_psd_complex_eq_sum_starPaf_stdAddChar_neg (a : ZMod L → ℂ) (k : ZMod L) :
    ((psd a k : ℝ) : ℂ) = ∑ s : ZMod L, star (starPaf a s) * stdAddChar (-(s * k)) := by
  rw [ofReal_psd_complex_eq_sum_starPaf_stdAddChar]
  refine Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ fun s ↦ ?_
  simp only [Equiv.neg_apply, starPaf_neg, star_star, neg_mul, neg_neg]

/-- **Discrete Wiener–Khinchin theorem** (standard character form) for `a : ZMod L → ℝ`:
the complexified PSD at `k` equals $\sum_s \mathrm{PAF}_a(s)\,e^{2\pi i s k / L}$. -/
theorem ofReal_psd_eq_sum_paf_stdAddChar (a : ZMod L → ℝ) (k : ZMod L) :
    ((psd (fun i ↦ (a i : ℂ)) k : ℝ) : ℂ) =
      ∑ s : ZMod L, ((paf a s : ℝ) : ℂ) * stdAddChar (s * k) := by
  rw [psd_apply, Complex.ofReal_pow, ← Complex.mul_conj', dft_apply]
  have hconj (j : ZMod L) :
      starRingEnd ℂ (stdAddChar (-(j * k)) * (a j : ℂ)) = stdAddChar (j * k) * (a j : ℂ) := by
    rw [map_mul, AddChar.map_neg_eq_conj, Complex.conj_conj, Complex.conj_ofReal]
  simp only [smul_eq_mul, map_sum, hconj, Finset.sum_mul_sum]
  have hterm (i : ZMod L) :
      (∑ j : ZMod L, stdAddChar (-(i * k)) * (a i : ℂ) * (stdAddChar (j * k) * (a j : ℂ))) =
        ∑ s : ZMod L, ((a i : ℂ) * (a (i + s) : ℂ)) * stdAddChar (s * k) := by
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
    simp only [Equiv.subRight_apply, add_sub_cancel]
    have hadd : stdAddChar (-(i * k)) * stdAddChar (j * k) = stdAddChar ((j - i) * k) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc
      stdAddChar (-(i * k)) * (a i : ℂ) * (stdAddChar (j * k) * (a j : ℂ))
          = (a i : ℂ) * (a j : ℂ) * (stdAddChar (-(i * k)) * stdAddChar (j * k)) := by ring
      _ = (a i : ℂ) * (a j : ℂ) * stdAddChar ((j - i) * k) := by rw [hadd]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, ← paf_ofReal, paf_apply]

/-- **Discrete Wiener–Khinchin theorem** (negative-character DFT form) for `a : ZMod L → ℝ`:
the complexified PSD at `k` equals $\sum_s \mathrm{PAF}_a(s)\,e^{-2\pi i s k / L}$. -/
theorem ofReal_psd_eq_sum_paf_stdAddChar_neg (a : ZMod L → ℝ) (k : ZMod L) :
    ((psd (fun i ↦ (a i : ℂ)) k : ℝ) : ℂ) =
      ∑ s : ZMod L, ((paf a s : ℝ) : ℂ) * stdAddChar (-(s * k)) := by
  rw [ofReal_psd_eq_sum_paf_stdAddChar]
  refine Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ fun s ↦ ?_
  simp only [Equiv.neg_apply, paf_neg, neg_mul, neg_neg]

/-- Reflection symmetry of the power spectral density for real sequences:
`psd (fun i ↦ (a i : ℂ)) (-k) = psd (fun i ↦ (a i : ℂ)) k`. -/
theorem psd_neg_of_real (a : ZMod L → ℝ) (k : ZMod L) :
    psd (fun i ↦ (a i : ℂ)) (-k) = psd (fun i ↦ (a i : ℂ)) k := by
  apply Complex.ofReal_injective
  rw [ofReal_psd_eq_sum_paf_stdAddChar, ofReal_psd_eq_sum_paf_stdAddChar_neg]
  simp only [mul_neg]

/-- **Discrete Wiener–Khinchin theorem** (real-part character form) for `a : ZMod L → ℝ`:
$\mathrm{PSD}_a(k) = \sum_s \mathrm{PAF}_a(s)\,\mathrm{Re}(\chi(sk))$. -/
theorem psd_eq_sum_paf_re (a : ZMod L → ℝ) (k : ZMod L) :
    psd (fun i ↦ (a i : ℂ)) k =
      ∑ s : ZMod L, paf a s * (stdAddChar (s * k) : ℂ).re := by
  have h := congrArg Complex.re (ofReal_psd_eq_sum_paf_stdAddChar a k)
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] using h

/-- **Discrete Wiener–Khinchin theorem** (cosine form) for `a : ZMod L → ℝ`:
$\mathrm{PSD}_a(k) = \sum_s \mathrm{PAF}_a(s)\,\cos(2\pi s k / L)$. -/
theorem psd_eq_sum_paf_cos (a : ZMod L → ℝ) (k : ZMod L) :
    psd (fun i ↦ (a i : ℂ)) k =
      ∑ s : ZMod L, paf a s * Real.cos (2 * Real.pi * (s.val : ℝ) * (k.val : ℝ) / L) := by
  rw [psd_eq_sum_paf_re]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hsk : s * k = (((s.val : ℤ) * (k.val : ℤ) : ℤ) : ZMod L) := by
    push_cast
    rw [natCast_zmod_val, natCast_zmod_val]
  rw [hsk, stdAddChar_coe]
  have harg :
      (2 * ↑Real.pi * Complex.I * (((s.val : ℤ) * (k.val : ℤ) : ℤ) : ℂ) / (L : ℂ)) =
        (((2 * Real.pi * (s.val : ℝ) * (k.val : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- **Discrete Wiener–Khinchin theorem** (standard character form) for an integer sequence
`a : ZMod L → ℤ`. -/
theorem ofReal_psd_intCast_eq_sum_paf_stdAddChar (a : ZMod L → ℤ) (k : ZMod L) :
    ((psd (fun i ↦ (a i : ℂ)) k : ℝ) : ℂ) =
      ∑ s : ZMod L, ((paf a s : ℤ) : ℂ) * stdAddChar (s * k) := by
  have h := ofReal_psd_eq_sum_paf_stdAddChar (fun i ↦ (a i : ℝ)) k
  simpa only [Complex.ofReal_intCast, paf_intCast] using h

/-- **Discrete Wiener–Khinchin theorem** (negative-character DFT form) for an integer sequence
`a : ZMod L → ℤ`. -/
theorem ofReal_psd_intCast_eq_sum_paf_stdAddChar_neg (a : ZMod L → ℤ) (k : ZMod L) :
    ((psd (fun i ↦ (a i : ℂ)) k : ℝ) : ℂ) =
      ∑ s : ZMod L, ((paf a s : ℤ) : ℂ) * stdAddChar (-(s * k)) := by
  have h := ofReal_psd_eq_sum_paf_stdAddChar_neg (fun i ↦ (a i : ℝ)) k
  simpa only [Complex.ofReal_intCast, paf_intCast] using h

/-- **Discrete Wiener–Khinchin theorem** (real-part character form) for an integer sequence
`a : ZMod L → ℤ`. -/
theorem psd_intCast_eq_sum_paf_re (a : ZMod L → ℤ) (k : ZMod L) :
    psd (fun i ↦ (a i : ℂ)) k =
      ∑ s : ZMod L, ((paf a s : ℤ) : ℝ) * (stdAddChar (s * k) : ℂ).re := by
  have h := psd_eq_sum_paf_re (fun i ↦ (a i : ℝ)) k
  simpa only [Complex.ofReal_intCast, paf_intCast] using h

/-- **Discrete Wiener–Khinchin theorem** (cosine form) for an integer sequence
`a : ZMod L → ℤ`. -/
theorem psd_intCast_eq_sum_paf_cos (a : ZMod L → ℤ) (k : ZMod L) :
    psd (fun i ↦ (a i : ℂ)) k =
      ∑ s : ZMod L,
        ((paf a s : ℤ) : ℝ) * Real.cos (2 * Real.pi * (s.val : ℝ) * (k.val : ℝ) / L) := by
  have h := psd_eq_sum_paf_cos (fun i ↦ (a i : ℝ)) k
  simpa only [Complex.ofReal_intCast, paf_intCast] using h

end PSD

/-! ### Complementary Sequences and Legendre Pairs -/

section LegendrePair

variable {L : ℕ} [NeZero L]

section ComplementaryPAF

variable {R : Type*} [CommRing R]

/-- Two sequences `A, B : ZMod L → R` have complementary periodic autocorrelation with
constant off-zero sum `c` if `paf A s + paf B s = c` for every nonzero lag `s ≠ 0`. -/
@[expose] def IsComplementaryPAF (A B : ZMod L → R) (c : R) : Prop :=
  ∀ s : ZMod L, s ≠ 0 → paf A s + paf B s = c

/-- Definitional formula for `PaperLib.ZMod.IsComplementaryPAF`. -/
theorem isComplementaryPAF_def (A B : ZMod L → R) (c : R) :
    IsComplementaryPAF A B c = ∀ s : ZMod L, s ≠ 0 → paf A s + paf B s = c := rfl

/-- Characterization of `PaperLib.ZMod.IsComplementaryPAF`. -/
@[grind =]
theorem isComplementaryPAF_iff (A B : ZMod L → R) (c : R) :
    IsComplementaryPAF A B c ↔ ∀ s : ZMod L, s ≠ 0 → paf A s + paf B s = c := Iff.rfl

/-- Symmetry in `(A, B)` of `PaperLib.ZMod.IsComplementaryPAF`. -/
theorem IsComplementaryPAF.symm {A B : ZMod L → R} {c : R} (h : IsComplementaryPAF A B c) :
    IsComplementaryPAF B A c :=
  fun s hs ↦ add_comm (paf B s) (paf A s) ▸ h s hs

/-- Negating the first sequence preserves `PaperLib.ZMod.IsComplementaryPAF`. -/
theorem IsComplementaryPAF.neg_left {A B : ZMod L → R} {c : R} (h : IsComplementaryPAF A B c) :
    IsComplementaryPAF (-A) B c :=
  fun s hs ↦ by rw [paf_neg_seq]; exact h s hs

/-- Negating the second sequence preserves `PaperLib.ZMod.IsComplementaryPAF`. -/
theorem IsComplementaryPAF.neg_right {A B : ZMod L → R} {c : R} (h : IsComplementaryPAF A B c) :
    IsComplementaryPAF A (-B) c :=
  fun s hs ↦ by rw [paf_neg_seq]; exact h s hs

/-- Cyclically translating the first sequence preserves `PaperLib.ZMod.IsComplementaryPAF`. -/
theorem IsComplementaryPAF.cyclicTranslate_left {A B : ZMod L → R} {c : R}
    (h : IsComplementaryPAF A B c) (m : ZMod L) :
    IsComplementaryPAF (cyclicTranslate m A) B c :=
  fun s hs ↦ by rw [paf_cyclicTranslate]; exact h s hs

/-- Cyclically translating the second sequence preserves `PaperLib.ZMod.IsComplementaryPAF`. -/
theorem IsComplementaryPAF.cyclicTranslate_right {A B : ZMod L → R} {c : R}
    (h : IsComplementaryPAF A B c) (m : ZMod L) :
    IsComplementaryPAF A (cyclicTranslate m B) c :=
  fun s hs ↦ by rw [paf_cyclicTranslate]; exact h s hs

end ComplementaryPAF

section ComplementaryStarPAF

variable {R : Type*} [CommRing R] [Star R]

/-- Two sequences `A, B : ZMod L → R` have complementary Hermitian periodic autocorrelation with
constant off-zero sum `c` if `starPaf A s + starPaf B s = c` for every nonzero lag `s ≠ 0`. -/
@[expose] def IsComplementaryStarPAF (A B : ZMod L → R) (c : R) : Prop :=
  ∀ s : ZMod L, s ≠ 0 → starPaf A s + starPaf B s = c

/-- Definitional formula for `PaperLib.ZMod.IsComplementaryStarPAF`. -/
theorem isComplementaryStarPAF_def (A B : ZMod L → R) (c : R) :
    IsComplementaryStarPAF A B c = ∀ s : ZMod L, s ≠ 0 → starPaf A s + starPaf B s = c := rfl

/-- Characterization of `PaperLib.ZMod.IsComplementaryStarPAF`. -/
@[grind =]
theorem isComplementaryStarPAF_iff (A B : ZMod L → R) (c : R) :
    IsComplementaryStarPAF A B c ↔ ∀ s : ZMod L, s ≠ 0 → starPaf A s + starPaf B s = c :=
  Iff.rfl

/-- Symmetry in `(A, B)` of `PaperLib.ZMod.IsComplementaryStarPAF`. -/
theorem IsComplementaryStarPAF.symm {A B : ZMod L → R} {c : R}
    (h : IsComplementaryStarPAF A B c) : IsComplementaryStarPAF B A c :=
  fun s hs ↦ add_comm (starPaf B s) (starPaf A s) ▸ h s hs

/-- Cyclically translating the first sequence preserves `PaperLib.ZMod.IsComplementaryStarPAF`. -/
theorem IsComplementaryStarPAF.cyclicTranslate_left {A B : ZMod L → R} {c : R}
    (h : IsComplementaryStarPAF A B c) (m : ZMod L) :
    IsComplementaryStarPAF (cyclicTranslate m A) B c :=
  fun s hs ↦ by rw [starPaf_cyclicTranslate]; exact h s hs

/-- Cyclically translating the second sequence preserves `PaperLib.ZMod.IsComplementaryStarPAF`. -/
theorem IsComplementaryStarPAF.cyclicTranslate_right {A B : ZMod L → R} {c : R}
    (h : IsComplementaryStarPAF A B c) (m : ZMod L) :
    IsComplementaryStarPAF A (cyclicTranslate m B) c :=
  fun s hs ↦ by rw [starPaf_cyclicTranslate]; exact h s hs

/-- Scaling the first complex sequence by a unit-norm scalar preserves
`PaperLib.ZMod.IsComplementaryStarPAF`. -/
theorem IsComplementaryStarPAF.smul_left {u : ℂ} (hu : ‖u‖ = 1) {A B : ZMod L → ℂ} {c : ℂ}
    (h : IsComplementaryStarPAF A B c) : IsComplementaryStarPAF (u • A) B c :=
  fun s hs ↦ by rw [starPaf_smul_of_norm_eq_one hu]; exact h s hs

/-- Scaling the second complex sequence by a unit-norm scalar preserves
`PaperLib.ZMod.IsComplementaryStarPAF`. -/
theorem IsComplementaryStarPAF.smul_right {u : ℂ} (hu : ‖u‖ = 1) {A B : ZMod L → ℂ} {c : ℂ}
    (h : IsComplementaryStarPAF A B c) : IsComplementaryStarPAF A (u • B) c :=
  fun s hs ↦ by rw [starPaf_smul_of_norm_eq_one hu]; exact h s hs

/-- At frequency `0`, the sum of the PSDs of a unit-norm `-2`-complementary Hermitian pair equals
`2`. -/
theorem IsComplementaryStarPAF.psd_zero_add_psd_zero_of_norm_eq_one {A B : ZMod L → ℂ}
    (hA : ∀ i, ‖A i‖ = 1) (hB : ∀ i, ‖B i‖ = 1) (h : IsComplementaryStarPAF A B (-2)) :
    psd A 0 + psd B 0 = 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, psd_apply_zero, psd_apply_zero, Complex.ofReal_pow, Complex.ofReal_pow,
    ← Complex.mul_conj', ← Complex.mul_conj', ← Complex.star_def, ← sum_starPaf, ← sum_starPaf,
    ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase Finset.univ (fun s : ZMod L ↦ starPaf A s + starPaf B s)
    (Finset.mem_univ (0 : ZMod L))]
  have hzero : starPaf A 0 + starPaf B 0 = 2 * (L : ℂ) := by
    rw [starPaf_zero_of_norm_eq_one hA, starPaf_zero_of_norm_eq_one hB]
    ring
  have hoff :
      ∑ s ∈ Finset.univ.erase (0 : ZMod L), (starPaf A s + starPaf B s) =
        ∑ _s ∈ Finset.univ.erase (0 : ZMod L), (-2 : ℂ) :=
    Finset.sum_congr rfl fun s hs ↦ h s (Finset.ne_of_mem_erase hs)
  rw [hzero, hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod L)),
    Finset.card_univ, _root_.ZMod.card, nsmul_eq_mul, Nat.cast_sub NeZero.one_le, Nat.cast_one]
  push_cast
  ring

/-- At every nonzero frequency `k ≠ 0`, the sum of the PSDs of a unit-norm `-2`-complementary
Hermitian pair equals `2 * (L : ℝ) + 2`. -/
theorem IsComplementaryStarPAF.psd_add_psd_of_norm_eq_one {A B : ZMod L → ℂ}
    (hA : ∀ i, ‖A i‖ = 1) (hB : ∀ i, ‖B i‖ = 1) (h : IsComplementaryStarPAF A B (-2))
    {k : ZMod L} (hk : k ≠ 0) :
    psd A k + psd B k = 2 * (L : ℝ) + 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ofReal_psd_complex_eq_sum_starPaf_stdAddChar_neg,
    ofReal_psd_complex_eq_sum_starPaf_stdAddChar_neg, ← Finset.sum_add_distrib]
  have hsum_eq :
      ∑ s : ZMod L,
          (star (starPaf A s) * stdAddChar (-(s * k)) +
            star (starPaf B s) * stdAddChar (-(s * k))) =
        ∑ s : ZMod L, star (starPaf A s + starPaf B s) * stdAddChar (-(s * k)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [star_add, add_mul]
  rw [hsum_eq, ← Finset.add_sum_erase Finset.univ
    (fun s : ZMod L ↦ star (starPaf A s + starPaf B s) * stdAddChar (-(s * k)))
    (Finset.mem_univ (0 : ZMod L))]
  have hzero : star (starPaf A 0 + starPaf B 0) * stdAddChar (-(0 * k)) = 2 * (L : ℂ) := by
    rw [starPaf_zero_of_norm_eq_one hA, starPaf_zero_of_norm_eq_one hB, zero_mul, neg_zero,
      AddChar.map_zero_eq_one, mul_one, star_add, star_natCast]
    ring
  have hoff :
      ∑ s ∈ Finset.univ.erase (0 : ZMod L),
          star (starPaf A s + starPaf B s) * stdAddChar (-(s * k)) =
        (-2 : ℂ) * ∑ s ∈ Finset.univ.erase (0 : ZMod L), stdAddChar (s * (-k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [h s (Finset.ne_of_mem_erase hs), mul_neg]
    simp
  have hchar_sum : ∑ s : ZMod L, (stdAddChar (s * (-k)) : ℂ) = 0 := by
    rw [AddChar.sum_mulShift (-k) (isPrimitive_stdAddChar L)]
    simp [hk]
  have herase : ∑ s ∈ Finset.univ.erase (0 : ZMod L), (stdAddChar (s * (-k)) : ℂ) = -1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun s : ZMod L ↦ (stdAddChar (s * (-k)) : ℂ))
      (Finset.mem_univ (0 : ZMod L))
    rw [zero_mul, AddChar.map_zero_eq_one, hchar_sum] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  rw [hzero, hoff, herase]
  push_cast
  ring

/-- Spectral characterization of unit-norm `-2`-complementary Hermitian pairs:
`IsComplementaryStarPAF A B (-2)` holds if and only if `psd A k + psd B k = 2 * L + 2` at every
nonzero frequency `k ≠ 0`. -/
theorem isComplementaryStarPAF_neg_two_iff_psd {A B : ZMod L → ℂ}
    (hA : ∀ i, ‖A i‖ = 1) (hB : ∀ i, ‖B i‖ = 1) :
    IsComplementaryStarPAF A B (-2) ↔
      ∀ k : ZMod L, k ≠ 0 → psd A k + psd B k = 2 * (L : ℝ) + 2 := by
  refine ⟨fun h k hk ↦ h.psd_add_psd_of_norm_eq_one hA hB hk, fun hpsd ↦ ?_⟩
  have hsum_psd : psd A 0 + psd B 0 = 2 := by
    have htot : ∑ k : ZMod L, (psd A k + psd B k) = 2 * (L : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib, sum_psd, sum_psd]
      have hnA : ∑ i : ZMod L, ‖A i‖ ^ 2 = (L : ℝ) := by simp [hA, _root_.ZMod.card]
      have hnB : ∑ i : ZMod L, ‖B i‖ ^ 2 = (L : ℝ) := by simp [hB, _root_.ZMod.card]
      rw [hnA, hnB]
      ring
    rw [← Finset.add_sum_erase Finset.univ (fun k : ZMod L ↦ psd A k + psd B k)
      (Finset.mem_univ (0 : ZMod L))] at htot
    have hoff :
        ∑ k ∈ Finset.univ.erase (0 : ZMod L), (psd A k + psd B k) =
          ∑ _k ∈ Finset.univ.erase (0 : ZMod L), (2 * (L : ℝ) + 2) :=
      Finset.sum_congr rfl fun k hk ↦ hpsd k (Finset.ne_of_mem_erase hk)
    rw [hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod L)),
      Finset.card_univ, _root_.ZMod.card, nsmul_eq_mul, Nat.cast_sub NeZero.one_le,
      Nat.cast_one] at htot
    linarith
  let f : ZMod L → ℂ := fun t ↦ star (starPaf A t + starPaf B t)
  let g : ZMod L → ℂ := fun t ↦ if t = 0 then 2 * (L : ℂ) else (-2 : ℂ)
  have hdft_f (k : ZMod L) : 𝓕 f k = if k = 0 then (2 : ℂ) else 2 * (L : ℂ) + 2 := by
    have h1 : 𝓕 f k = ((psd A k + psd B k : ℝ) : ℂ) := by
      rw [dft_apply, Complex.ofReal_add, ofReal_psd_complex_eq_sum_starPaf_stdAddChar_neg,
        ofReal_psd_complex_eq_sum_starPaf_stdAddChar_neg, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [f, smul_eq_mul, star_add]
      ring
    rw [h1]
    split_ifs with hk
    · subst hk; exact_mod_cast hsum_psd
    · exact_mod_cast hpsd k hk
  have hdft_g (k : ZMod L) : 𝓕 g k = if k = 0 then (2 : ℂ) else 2 * (L : ℂ) + 2 := by
    have hg_split (t : ZMod L) :
        g t = (2 * (L : ℂ) + 2) * (Pi.single (0 : ZMod L) (1 : ℂ) : ZMod L → ℂ) t - 2 := by
      by_cases ht : t = 0 <;> simp [g, ht]
    have hconst : 𝓕 (fun _ : ZMod L ↦ (1 : ℂ)) k = if k = 0 then (L : ℂ) else 0 := by
      rw [dft_apply]
      have hmul (t : ZMod L) :
          (stdAddChar (-(t * k)) : ℂ) • (1 : ℂ) = stdAddChar (t * (-k)) := by
        rw [smul_eq_mul, mul_one, mul_neg]
      simp_rw [hmul, AddChar.sum_mulShift (-k) (isPrimitive_stdAddChar L), _root_.ZMod.card]
      by_cases hk : k = 0 <;> simp [hk]
    have hdft_g' : 𝓕 g k = (2 * (L : ℂ) + 2) * 𝓕 (Pi.single (0 : ZMod L) (1 : ℂ)) k -
        2 * 𝓕 (fun _ : ZMod L ↦ (1 : ℂ)) k := by
      rw [dft_apply, dft_apply, dft_apply]
      simp_rw [hg_split, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hdft_g', dft_delta, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, hconst]
    split_ifs <;> ring
  have hfg : f = g := dft.injective (funext fun k ↦ (hdft_f k).trans (hdft_g k).symm)
  intro s hs
  have hfs := congrFun hfg s
  simp only [f, g, hs, ↓reduceIte] at hfs
  have hstar := congrArg star hfs
  simpa using hstar

end ComplementaryStarPAF

/-- A Legendre pair of length `L` is a pair of `±1`-valued sequences `A, B : ZMod L → ℤ`
whose off-zero periodic autocorrelations sum identically to `-2`. -/
@[expose] def IsLegendrePair (A B : ZMod L → ℤ) : Prop :=
  (∀ i, A i = 1 ∨ A i = -1) ∧ (∀ i, B i = 1 ∨ B i = -1) ∧ IsComplementaryPAF A B (-2)

/-- Definitional formula for `PaperLib.ZMod.IsLegendrePair`. -/
theorem isLegendrePair_def (A B : ZMod L → ℤ) :
    IsLegendrePair A B =
      ((∀ i, A i = 1 ∨ A i = -1) ∧ (∀ i, B i = 1 ∨ B i = -1) ∧
        IsComplementaryPAF A B (-2)) := rfl

/-- Characterization of `PaperLib.ZMod.IsLegendrePair`. -/
@[grind =]
theorem isLegendrePair_iff (A B : ZMod L → ℤ) :
    IsLegendrePair A B ↔
      (∀ i, A i = 1 ∨ A i = -1) ∧ (∀ i, B i = 1 ∨ B i = -1) ∧
        IsComplementaryPAF A B (-2) := Iff.rfl

/-- Swapping the two sequences of a Legendre pair yields a Legendre pair. -/
theorem IsLegendrePair.swap {A B : ZMod L → ℤ} (h : IsLegendrePair A B) :
    IsLegendrePair B A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Negating the first sequence of a Legendre pair yields a Legendre pair. -/
theorem IsLegendrePair.neg_left {A B : ZMod L → ℤ} (h : IsLegendrePair A B) :
    IsLegendrePair (-A) B :=
  ⟨fun i ↦ by rcases h.1 i with hi | hi <;> simp [hi], h.2.1, h.2.2.neg_left⟩

/-- Negating the second sequence of a Legendre pair yields a Legendre pair. -/
theorem IsLegendrePair.neg_right {A B : ZMod L → ℤ} (h : IsLegendrePair A B) :
    IsLegendrePair A (-B) :=
  ⟨h.1, fun i ↦ by rcases h.2.1 i with hi | hi <;> simp [hi], h.2.2.neg_right⟩

/-- Cyclically translating the first sequence of a Legendre pair yields a Legendre pair. -/
theorem IsLegendrePair.cyclicTranslate_left {A B : ZMod L → ℤ} (h : IsLegendrePair A B)
    (m : ZMod L) : IsLegendrePair (cyclicTranslate m A) B :=
  ⟨fun i ↦ by rw [cyclicTranslate_apply]; exact h.1 (i - m), h.2.1,
    h.2.2.cyclicTranslate_left m⟩

/-- Cyclically translating the second sequence of a Legendre pair yields a Legendre pair. -/
theorem IsLegendrePair.cyclicTranslate_right {A B : ZMod L → ℤ} (h : IsLegendrePair A B)
    (m : ZMod L) : IsLegendrePair A (cyclicTranslate m B) :=
  ⟨h.1, fun i ↦ by rw [cyclicTranslate_apply]; exact h.2.1 (i - m),
    h.2.2.cyclicTranslate_right m⟩

/-- The total sums of any Legendre pair satisfy `(∑ i, A i) ^ 2 + (∑ i, B i) ^ 2 = 2`. -/
theorem IsLegendrePair.sum_sq_add_sum_sq {A B : ZMod L → ℤ} (h : IsLegendrePair A B) :
    (∑ i : ZMod L, A i) ^ 2 + (∑ i : ZMod L, B i) ^ 2 = 2 := by
  rw [← sum_paf A, ← sum_paf B, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase Finset.univ (fun s ↦ paf A s + paf B s) (Finset.mem_univ (0 : ZMod L))]
  have hzero : paf A 0 + paf B 0 = (L : ℤ) + (L : ℤ) := by
    rw [paf_zero_pmOne h.1, paf_zero_pmOne h.2.1]
  have hoff :
      ∑ s ∈ Finset.univ.erase (0 : ZMod L), (paf A s + paf B s) =
        ∑ _s ∈ Finset.univ.erase (0 : ZMod L), (-2 : ℤ) :=
    Finset.sum_congr rfl fun s hs ↦ h.2.2 s (Finset.ne_of_mem_erase hs)
  rw [hzero, hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod L)),
    Finset.card_univ, _root_.ZMod.card, nsmul_eq_mul, Nat.cast_sub NeZero.one_le, Nat.cast_one]
  ring

/-- Each sequence in a Legendre pair has total sum equal to `1` or `-1`. -/
theorem IsLegendrePair.sum_eq_one_or_neg_one {A B : ZMod L → ℤ} (h : IsLegendrePair A B) :
    (∑ i : ZMod L, A i = 1 ∨ ∑ i : ZMod L, A i = -1) ∧
      (∑ i : ZMod L, B i = 1 ∨ ∑ i : ZMod L, B i = -1) := by
  have hsq := h.sum_sq_add_sum_sq
  set x : ℤ := ∑ i : ZMod L, A i
  set y : ℤ := ∑ i : ZMod L, B i
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg y]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg x]
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hsq
    have hy0 : y = -1 ∨ y = 0 ∨ y = 1 := by omega
    rcases hy0 with hy' | hy' | hy' <;> (rw [hy'] at hsq; norm_num at hsq)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hsq
    have hx0' : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    rcases hx0' with hx' | hx' | hx' <;> (rw [hx'] at hsq; norm_num at hsq)
  omega

/-- Any length admitting a Legendre pair is odd. -/
theorem IsLegendrePair.odd_length {A B : ZMod L → ℤ} (h : IsLegendrePair A B) : Odd L := by
  have hdvd : (2 : ℤ) ∣ ∑ i : ZMod L, (A i - 1) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases h.1 i with hi | hi <;> simp [hi]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, _root_.ZMod.card, nsmul_eq_mul,
    mul_one] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hsumA := h.sum_eq_one_or_neg_one.1
  rcases hsumA with ha | ha <;> exact Nat.odd_iff.mpr (by omega)

/-- Any Legendre pair can be sign-normalized (by negating `A` and/or `B`) to a Legendre pair
whose sequences both have sum `1`. -/
theorem IsLegendrePair.exists_sum_eq_one {A B : ZMod L → ℤ} (h : IsLegendrePair A B) :
    ∃ A' B' : ZMod L → ℤ,
      IsLegendrePair A' B' ∧ (∑ i : ZMod L, A' i = 1) ∧ (∑ i : ZMod L, B' i = 1) := by
  obtain ⟨hA, hB⟩ := h.sum_eq_one_or_neg_one
  rcases hA with hA1 | hA1 <;> rcases hB with hB1 | hB1
  · exact ⟨A, B, h, hA1, hB1⟩
  · refine ⟨A, -B, h.neg_right, hA1, ?_⟩
    simp [Finset.sum_neg_distrib, hB1]
  · refine ⟨-A, B, h.neg_left, ?_, hB1⟩
    simp [Finset.sum_neg_distrib, hA1]
  · refine ⟨-A, -B, h.neg_left.neg_right, ?_, ?_⟩
    · simp [Finset.sum_neg_distrib, hA1]
    · simp [Finset.sum_neg_distrib, hB1]

/-- At frequency `0`, the sum of the PSDs of a Legendre pair equals `2`. -/
theorem IsLegendrePair.psd_zero_add_psd_zero {A B : ZMod L → ℤ} (h : IsLegendrePair A B) :
    psd (fun i ↦ (A i : ℂ)) 0 + psd (fun i ↦ (B i : ℂ)) 0 = 2 := by
  rw [psd_intCast_zero, psd_intCast_zero]
  have hsq : (((∑ i : ZMod L, A i) ^ 2 + (∑ i : ZMod L, B i) ^ 2 : ℤ) : ℝ) = 2 := by
    exact_mod_cast h.sum_sq_add_sum_sq
  simpa only [Int.cast_add, Int.cast_pow] using hsq

/-- At every nonzero frequency `k ≠ 0`, the sum of the PSDs of a Legendre pair equals
`2 * (L : ℝ) + 2`. -/
theorem IsLegendrePair.psd_add_psd {A B : ZMod L → ℤ} (h : IsLegendrePair A B)
    {k : ZMod L} (hk : k ≠ 0) :
    psd (fun i ↦ (A i : ℂ)) k + psd (fun i ↦ (B i : ℂ)) k = 2 * (L : ℝ) + 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ofReal_psd_intCast_eq_sum_paf_stdAddChar,
    ofReal_psd_intCast_eq_sum_paf_stdAddChar, ← Finset.sum_add_distrib]
  have hsum_eq :
      ∑ s : ZMod L,
          (((paf A s : ℤ) : ℂ) * stdAddChar (s * k) +
            ((paf B s : ℤ) : ℂ) * stdAddChar (s * k)) =
        ∑ s : ZMod L, ((paf A s + paf B s : ℤ) : ℂ) * stdAddChar (s * k) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    push_cast
    ring
  rw [hsum_eq, ← Finset.add_sum_erase Finset.univ
    (fun s : ZMod L ↦ ((paf A s + paf B s : ℤ) : ℂ) * stdAddChar (s * k))
    (Finset.mem_univ (0 : ZMod L))]
  have hzero : ((paf A 0 + paf B 0 : ℤ) : ℂ) * stdAddChar (0 * k) = 2 * (L : ℂ) := by
    rw [paf_zero_pmOne h.1, paf_zero_pmOne h.2.1, zero_mul, AddChar.map_zero_eq_one, mul_one]
    push_cast
    ring
  have hoff :
      ∑ s ∈ Finset.univ.erase (0 : ZMod L),
          ((paf A s + paf B s : ℤ) : ℂ) * stdAddChar (s * k) =
        (-2 : ℂ) * ∑ s ∈ Finset.univ.erase (0 : ZMod L), stdAddChar (s * k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [h.2.2 s (Finset.ne_of_mem_erase hs)]
    push_cast
    rfl
  have hchar_sum : ∑ s : ZMod L, (stdAddChar (s * k) : ℂ) = 0 := by
    rw [AddChar.sum_mulShift k (isPrimitive_stdAddChar L)]
    simp [hk]
  have herase : ∑ s ∈ Finset.univ.erase (0 : ZMod L), (stdAddChar (s * k) : ℂ) = -1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun s : ZMod L ↦ (stdAddChar (s * k) : ℂ))
      (Finset.mem_univ (0 : ZMod L))
    rw [zero_mul, AddChar.map_zero_eq_one, hchar_sum] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  rw [hzero, hoff, herase]
  push_cast
  ring

/-- Spectral characterization of Legendre pairs: `±1` sequences `A, B : ZMod L → ℤ` satisfying
`(∑ i, A i) ^ 2 + (∑ i, B i) ^ 2 = 2` form a Legendre pair if and only if
`psd A k + psd B k = 2 * L + 2` at every nonzero frequency `k ≠ 0`. -/
theorem isLegendrePair_iff_psd {A B : ZMod L → ℤ}
    (hA : ∀ i, A i = 1 ∨ A i = -1) (hB : ∀ i, B i = 1 ∨ B i = -1)
    (hsum : (∑ i : ZMod L, A i) ^ 2 + (∑ i : ZMod L, B i) ^ 2 = 2) :
    IsLegendrePair A B ↔
      ∀ k : ZMod L, k ≠ 0 →
        psd (fun i ↦ (A i : ℂ)) k + psd (fun i ↦ (B i : ℂ)) k = 2 * (L : ℝ) + 2 := by
  refine ⟨fun h k hk ↦ h.psd_add_psd hk, fun hpsd ↦ ⟨hA, hB, fun s hs ↦ ?_⟩⟩
  let f : ZMod L → ℂ := fun t ↦ ((paf A t + paf B t : ℤ) : ℂ)
  let g : ZMod L → ℂ := fun t ↦ if t = 0 then 2 * (L : ℂ) else (-2 : ℂ)
  have hdft_f (k : ZMod L) : 𝓕 f k = if k = 0 then (2 : ℂ) else 2 * (L : ℂ) + 2 := by
    have h1 : 𝓕 f k = ((psd (fun i ↦ (A i : ℂ)) k + psd (fun i ↦ (B i : ℂ)) k : ℝ) : ℂ) := by
      rw [dft_apply, Complex.ofReal_add, ofReal_psd_intCast_eq_sum_paf_stdAddChar_neg,
        ofReal_psd_intCast_eq_sum_paf_stdAddChar_neg, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [f, smul_eq_mul]
      push_cast
      ring
    rw [h1]
    split_ifs with hk
    · subst hk
      rw [psd_intCast_zero, psd_intCast_zero]
      have hsumR : (((∑ i : ZMod L, A i) ^ 2 + (∑ i : ZMod L, B i) ^ 2 : ℤ) : ℂ) = 2 := by
        exact_mod_cast hsum
      simpa using hsumR
    · exact_mod_cast hpsd k hk
  have hdft_g (k : ZMod L) : 𝓕 g k = if k = 0 then (2 : ℂ) else 2 * (L : ℂ) + 2 := by
    have hg_split (t : ZMod L) :
        g t = (2 * (L : ℂ) + 2) * (Pi.single (0 : ZMod L) (1 : ℂ) : ZMod L → ℂ) t - 2 := by
      by_cases ht : t = 0 <;> simp [g, ht]
    have hconst : 𝓕 (fun _ : ZMod L ↦ (1 : ℂ)) k = if k = 0 then (L : ℂ) else 0 := by
      rw [dft_apply]
      have hmul (t : ZMod L) :
          (stdAddChar (-(t * k)) : ℂ) • (1 : ℂ) = stdAddChar (t * (-k)) := by
        rw [smul_eq_mul, mul_one, mul_neg]
      simp_rw [hmul, AddChar.sum_mulShift (-k) (isPrimitive_stdAddChar L), _root_.ZMod.card]
      by_cases hk : k = 0 <;> simp [hk]
    have hdft_g' : 𝓕 g k = (2 * (L : ℂ) + 2) * 𝓕 (Pi.single (0 : ZMod L) (1 : ℂ)) k -
        2 * 𝓕 (fun _ : ZMod L ↦ (1 : ℂ)) k := by
      rw [dft_apply, dft_apply, dft_apply]
      simp_rw [hg_split, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hdft_g', dft_delta, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, hconst]
    split_ifs <;> ring
  have hfg : f = g := dft.injective (funext fun k ↦ (hdft_f k).trans (hdft_g k).symm)
  have hfs := congrFun hfg s
  simp only [f, g, hs, ↓reduceIte] at hfs
  exact Int.cast_injective (α := ℂ) (by simpa using hfs)

end LegendrePair

/-! ### `Fin L ≃ ZMod L` Transport Bridges -/

section FinEquivBridges

variable {L : ℕ} [NeZero L]

private lemma finEquiv_eq_natCast (k : Fin L) : finEquiv L k = (k.val : ZMod L) := by
  cases L with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact (natCast_zmod_val (n := m + 1) k).symm

/-- Transport of `PaperLib.ZMod.paf` along `ZMod.finEquiv L : Fin L ≃+* ZMod L`. -/
theorem paf_comp_finEquiv_symm {R : Type*} [CommSemiring R] (a : Fin L → R) (s : Fin L) :
    paf (fun x : ZMod L ↦ a ((finEquiv L).symm x)) (finEquiv L s) =
      ∑ k : Fin L, a k * a (k + s) := by
  rw [paf_apply]
  refine Fintype.sum_equiv (finEquiv L).symm.toEquiv _ _ fun x ↦ ?_
  simp [map_add]

/-- Transport of `PaperLib.ZMod.starPaf` along `ZMod.finEquiv L : Fin L ≃+* ZMod L`. -/
theorem starPaf_comp_finEquiv_symm {R : Type*} [CommSemiring R] [Star R] (a : Fin L → R)
    (s : Fin L) :
    starPaf (fun x : ZMod L ↦ a ((finEquiv L).symm x)) (finEquiv L s) =
      ∑ k : Fin L, a k * star (a (k + s)) := by
  rw [starPaf_apply]
  refine Fintype.sum_equiv (finEquiv L).symm.toEquiv _ _ fun x ↦ ?_
  simp [map_add]

/-- Transport of `ZMod.cyclicTranslate` along `ZMod.finEquiv L : Fin L ≃+* ZMod L`. -/
theorem cyclicTranslate_comp_finEquiv_symm {α : Type*} (a : Fin L → α) (m j : Fin L) :
    cyclicTranslate (finEquiv L m) (fun x : ZMod L ↦ a ((finEquiv L).symm x)) (finEquiv L j) =
      a (j - m) := by
  rw [cyclicTranslate_apply, ← map_sub, RingEquiv.symm_apply_apply]

/-- Transport of `ZMod.dft` at negated frequency `-(finEquiv L s)` to the positive-exponent
DFT on `Fin L → ℂ`. -/
theorem dft_comp_finEquiv_symm_neg (a : Fin L → ℂ) (s : Fin L) :
    𝓕 (fun x : ZMod L ↦ a ((finEquiv L).symm x)) (-(finEquiv L s)) =
      ∑ k : Fin L,
        a k * Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (s.val : ℂ)) / (L : ℂ)) := by
  rw [dft_apply]
  refine Fintype.sum_equiv (finEquiv L).symm.toEquiv _ _ fun x ↦ ?_
  change stdAddChar (-(((finEquiv L).symm x).val |> fun _ ↦ x * -(finEquiv L s))) •
      a ((finEquiv L).symm x) = _
  rw [smul_eq_mul, mul_comm (stdAddChar _)]
  congr 1
  have hx : x = finEquiv L ((finEquiv L).symm x) := ((finEquiv L).apply_symm_apply x).symm
  conv_lhs => rw [hx, finEquiv_eq_natCast, finEquiv_eq_natCast]
  have hcast : -((((finEquiv L).symm x).val : ZMod L) * -(s.val : ZMod L)) =
      ((((((finEquiv L).symm x).val * s.val : ℕ) : ℤ)) : ZMod L) := by
    simp [mul_neg, neg_neg]
  rw [hcast, stdAddChar_coe]
  push_cast
  rfl

/-- Transport of `ZMod.dft` at negated natural frequency `-(s : ZMod L)` to the root-of-unity
DFT on `Fin L → ℂ`. -/
theorem dft_comp_finEquiv_symm_neg_nat (a : Fin L → ℂ) (s : ℕ) :
    𝓕 (fun x : ZMod L ↦ a ((finEquiv L).symm x)) (-(s : ZMod L)) =
      ∑ j : Fin L, a j * Complex.exp (2 * Real.pi * Complex.I / (L : ℂ)) ^ (j.val * s) := by
  rw [dft_apply]
  refine (Fintype.sum_equiv (finEquiv L).toEquiv _ _ fun j ↦ ?_).symm
  change a j * Complex.exp (2 * Real.pi * Complex.I / (L : ℂ)) ^ (j.val * s) =
    stdAddChar (-(finEquiv L j * -(s : ZMod L))) • a ((finEquiv L).symm (finEquiv L j))
  rw [RingEquiv.symm_apply_apply, smul_eq_mul, mul_comm (stdAddChar _)]
  congr 1
  rw [finEquiv_eq_natCast]
  have hcast : -((j.val : ZMod L) * -(s : ZMod L)) = (((j.val * s : ℕ) : ℤ) : ZMod L) := by
    simp [mul_neg, neg_neg]
  rw [hcast, stdAddChar_coe, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Transport of `PaperLib.ZMod.psd` at negated frequency `-(finEquiv L s)` to the squared norm
of the positive-exponent DFT on `Fin L → ℂ`. -/
theorem psd_comp_finEquiv_symm_neg (a : Fin L → ℂ) (s : Fin L) :
    psd (fun x : ZMod L ↦ a ((finEquiv L).symm x)) (-(finEquiv L s)) =
      ‖∑ k : Fin L,
        a k * Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (s.val : ℂ)) / (L : ℂ))‖ ^
          2 := by
  rw [psd_apply, dft_comp_finEquiv_symm_neg]

end FinEquivBridges

/-! ### Concrete Witnesses and Even-Length Obstruction -/

section Witnesses

/-- First sequence `[-1, -1, 1, 1, 1]` of the length-`5` Legendre pair witness on `ZMod 5`. -/
def zmodFiveWitnessA (i : ZMod 5) : ℤ :=
  if i = 0 ∨ i = 1 then -1 else 1

/-- Definitional formula for `PaperLib.ZMod.zmodFiveWitnessA`. -/
theorem zmodFiveWitnessA_def :
    zmodFiveWitnessA = fun i : ZMod 5 ↦ if i = 0 ∨ i = 1 then (-1 : ℤ) else 1 := by rfl

/-- Pointwise evaluation formula for `PaperLib.ZMod.zmodFiveWitnessA`. -/
@[grind =]
theorem zmodFiveWitnessA_apply (i : ZMod 5) :
    zmodFiveWitnessA i = if i = 0 ∨ i = 1 then -1 else 1 := by rfl

/-- Second sequence `[-1, 1, -1, 1, 1]` of the length-`5` Legendre pair witness on `ZMod 5`. -/
def zmodFiveWitnessB (i : ZMod 5) : ℤ :=
  if i = 0 ∨ i = 2 then -1 else 1

/-- Definitional formula for `PaperLib.ZMod.zmodFiveWitnessB`. -/
theorem zmodFiveWitnessB_def :
    zmodFiveWitnessB = fun i : ZMod 5 ↦ if i = 0 ∨ i = 2 then (-1 : ℤ) else 1 := by rfl

/-- Pointwise evaluation formula for `PaperLib.ZMod.zmodFiveWitnessB`. -/
@[grind =]
theorem zmodFiveWitnessB_apply (i : ZMod 5) :
    zmodFiveWitnessB i = if i = 0 ∨ i = 2 then -1 else 1 := by rfl

/-- `(PaperLib.ZMod.zmodFiveWitnessA, PaperLib.ZMod.zmodFiveWitnessB)` is a Legendre pair on
`ZMod 5`. -/
private theorem isLegendrePair_zmodFiveWitness :
    IsLegendrePair zmodFiveWitnessA zmodFiveWitnessB := by
  rw [isLegendrePair_iff, isComplementaryPAF_iff]
  simp only [paf_apply, zmodFiveWitnessA_apply, zmodFiveWitnessB_apply]
  decide

/-- The first length-`5` Legendre witness sequence has entry sum `1`. -/
theorem sum_zmodFiveWitnessA : ∑ i : ZMod 5, zmodFiveWitnessA i = 1 := by
  simp only [zmodFiveWitnessA_apply]
  decide

/-- The second length-`5` Legendre witness sequence has entry sum `1`. -/
theorem sum_zmodFiveWitnessB : ∑ i : ZMod 5, zmodFiveWitnessB i = 1 := by
  simp only [zmodFiveWitnessB_apply]
  decide

/-- No Legendre pair exists of even length. -/
theorem not_exists_isLegendrePair_even {L : ℕ} [NeZero L] (hL : Even L) :
    ¬ ∃ A B : ZMod L → ℤ, IsLegendrePair A B := by
  rintro ⟨A, B, h⟩
  exact Nat.not_even_iff_odd.mpr h.odd_length hL

/-- Constant-`1` sequences do not form a Legendre pair whenever `1 < L`. -/
theorem not_isLegendrePair_const_one {L : ℕ} [NeZero L] (hL : 1 < L) :
    ¬ IsLegendrePair (fun _ : ZMod L ↦ (1 : ℤ)) (fun _ : ZMod L ↦ (1 : ℤ)) := by
  intro h
  have hsq := h.sum_sq_add_sum_sq
  simp only [Finset.sum_const, Finset.card_univ, _root_.ZMod.card, nsmul_eq_mul, mul_one] at hsq
  have : (2 : ℤ) ≤ L := by exact_mod_cast hL
  nlinarith

end Witnesses

end PaperLib.ZMod
