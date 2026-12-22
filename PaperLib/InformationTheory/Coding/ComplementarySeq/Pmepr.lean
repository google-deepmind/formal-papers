module

public import PaperLib.InformationTheory.Coding.ComplementarySeq.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# OFDM Complex Envelope and PMEPR Upper Bounds

This module develops the continuous-time orthogonal frequency division multiplexing (OFDM)
complex envelope, instantaneous-to-average power ratio (IAPR), peak-to-mean envelope power ratio
(PMEPR), Parseval-type autocorrelation expansions, and universal PMEPR upper bounds for multiple
shift complementary sets (MSCSs) and Golay complementary sets (GCSs) in namespace
`PaperLib.InformationTheory.ComplementarySeq`.

## Main definitions

* `PaperLib.InformationTheory.ComplementarySeq.ofdmEnvelope`,
  `PaperLib.InformationTheory.ComplementarySeq.iapr`,
  `PaperLib.InformationTheory.ComplementarySeq.pmepr`,
  `PaperLib.InformationTheory.ComplementarySeq.setPmepr`: OFDM complex envelope,
  instantaneous-to-average power ratio, single-sequence PMEPR, and family PMEPR.
* `PaperLib.InformationTheory.ComplementarySeq.freqModSeq`: frequency-modulated companion sequence
  family for MSCS Parseval cancellation.

## Main results

* `PaperLib.InformationTheory.ComplementarySeq.ofdmEnvelope_phaseCode`,
  `PaperLib.InformationTheory.ComplementarySeq.nonempty_iapr`,
  `PaperLib.InformationTheory.ComplementarySeq.bddAbove_iapr`,
  `PaperLib.InformationTheory.ComplementarySeq.iapr_le_pmepr`,
  `PaperLib.InformationTheory.ComplementarySeq.pmepr_le`,
  `PaperLib.InformationTheory.ComplementarySeq.pmepr_le_setPmepr`,
  `PaperLib.InformationTheory.ComplementarySeq.setPmepr_le`: basic analytic API for IAPR and PMEPR.
* `PaperLib.InformationTheory.ComplementarySeq.norm_ofdmEnvelope_sq_eq_sum_aperiodicAutoCorr`,
  `PaperLib.InformationTheory.ComplementarySeq.norm_ofdmEnvelope_sq_eq_re_sum`: Parseval
  autocorrelation expansions of instantaneous OFDM envelope power.
* `PaperLib.InformationTheory.ComplementarySeq.freqModSeq_zero`,
  `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr_freqModSeq`,
  `PaperLib.InformationTheory.ComplementarySeq.sum_norm_ofdmEnvelope_sq_freqModSeq`: autocorrelation
  modulation law and total envelope energy conservation.
* `pmepr_le_of_isMultipleShiftComplementarySet_of_energy_le` (in namespace
  `PaperLib.InformationTheory.ComplementarySeq`),
  `PaperLib.InformationTheory.ComplementarySeq.pmepr_le_of_isMultipleShiftComplementarySet`,
  `PaperLib.InformationTheory.ComplementarySeq.setPmepr_le_of_isMultipleShiftComplementarySet`,
  `PaperLib.InformationTheory.ComplementarySeq.pmepr_le_of_two_mscs`,
  `PaperLib.InformationTheory.ComplementarySeq.pmepr_le_of_isGolayComplementarySet`,
  `PaperLib.InformationTheory.ComplementarySeq.setPmepr_le_of_isGolayComplementarySet`,
  `PaperLib.InformationTheory.ComplementarySeq.pmepr_le_of_isGolayComplementaryPair`: universal
  PMEPR upper bounds for MSCSs, GCSs, and GCPs, with tightness on `golayPairTwo`.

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

/-! ### Private Complex Exponential and Character Helpers -/

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma norm_exp_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * x)‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_two_pi_I_mul (x : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * x)) =
      Complex.exp (-(2 * Real.pi * Complex.I * x)) := by
  change starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * x)) = _
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  rw [← Complex.exp_conj, map_mul, map_mul, map_mul, h2, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  ring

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

private lemma sum_stdAddChar_neg_mul_eq_zero (S : ℕ) [NeZero S] {τ : ℤ}
    (hτ : ¬ (S : ℤ) ∣ τ) :
    ∑ u : Fin S, ZMod.stdAddChar (N := S) ((-(τ * (u : ℤ)) : ℤ) : ZMod S) = 0 := by
  let e : Fin S ≃ ZMod S :=
    ⟨fun u ↦ (u.val : ZMod S), fun y ↦ ⟨y.val, y.val_lt⟩,
      fun u ↦ Fin.ext (ZMod.val_natCast_of_lt u.isLt),
      fun y ↦ ZMod.natCast_zmod_val y⟩
  have hsum :
      (∑ u : Fin S, ZMod.stdAddChar (N := S) ((-(τ * (u : ℤ)) : ℤ) : ZMod S)) =
        ∑ y : ZMod S, ZMod.stdAddChar (N := S) (((-τ : ℤ) : ZMod S) * y) := by
    refine Fintype.sum_equiv e _ _ fun u ↦ ?_
    dsimp [e]
    push_cast
    rw [neg_mul]
  rw [hsum]
  have hne : ((-τ : ℤ) : ZMod S) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
    exact hτ
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar S hne)

end PrivateHelpers

/-! ### OFDM Complex Envelope, IAPR, and PMEPR -/

section EnvelopeAndPmepr

/-- Continuous-time OFDM complex envelope $P_{\mathbf{a}}(f, \Delta f, t) =
\sum_{j = 0}^{L - 1} a_j \exp(2\pi i (f + j\,\Delta f) t)$ of `a : Fin L → ℂ`. -/
noncomputable def ofdmEnvelope {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ) : ℂ :=
  ∑ j : Fin L, a j * Complex.exp (2 * Real.pi * Complex.I * ((f + (j : ℝ) * df) * t))

/-- Function-level definitional formula for
`PaperLib.InformationTheory.ComplementarySeq.ofdmEnvelope`. -/
theorem ofdmEnvelope_def {L : ℕ} (a : Fin L → ℂ) :
    ofdmEnvelope a = fun f df t : ℝ ↦
      ∑ j : Fin L, a j * Complex.exp (2 * Real.pi * Complex.I * ((f + (j : ℝ) * df) * t)) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.ofdmEnvelope`. -/
@[simp, grind =]
theorem ofdmEnvelope_apply {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ) :
    ofdmEnvelope a f df t =
      ∑ j : Fin L, a j * Complex.exp (2 * Real.pi * Complex.I * ((f + (j : ℝ) * df) * t)) := by
  rfl

/-- The OFDM complex envelope of the zero sequence vanishes identically. -/
@[simp]
theorem ofdmEnvelope_zero_seq {L : ℕ} :
    ofdmEnvelope (0 : Fin L → ℂ) = 0 := by
  ext f df t
  simp

/-- At `t = 0`, the OFDM complex envelope equals the sum of the sequence entries. -/
theorem ofdmEnvelope_zero_time {L : ℕ} (a : Fin L → ℂ) (f df : ℝ) :
    ofdmEnvelope a f df 0 = ∑ j : Fin L, a j := by
  simp

/-- Specialization of `PaperLib.InformationTheory.ComplementarySeq.ofdmEnvelope` to modular
phase-coded sequences `PaperLib.InformationTheory.ComplementarySeq.phaseCode`. -/
theorem ofdmEnvelope_phaseCode (lam : ℕ) [NeZero lam] {L : ℕ}
    (x : Fin L → ZMod lam) (f df t : ℝ) :
    ofdmEnvelope (phaseCode lam x) f df t =
      ∑ j : Fin L, Complex.exp
        (2 * Real.pi * Complex.I * (((x j).val : ℝ) / lam + (f + (j : ℝ) * df) * t)) := by
  rw [ofdmEnvelope_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hx : phaseCode lam x j =
      Complex.exp (2 * Real.pi * Complex.I * ((x j).val : ℂ) / lam) := by
    simp [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rw [hx, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Instantaneous-to-average power ratio $\mathrm{IAPR}_{\mathbf{a}}(f, \Delta f, t) =
|P_{\mathbf{a}}(f, \Delta f, t)|^2 / L$ of `a : Fin L → ℂ`, adopting the standard
unit-average-subcarrier-power normalization (so `L` equals the mean envelope power for unimodular
sequences or codebooks of average energy `L`). -/
noncomputable def iapr {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ) : ℝ :=
  ‖ofdmEnvelope a f df t‖ ^ 2 / (L : ℝ)

/-- Function-level definitional formula for `PaperLib.InformationTheory.ComplementarySeq.iapr`. -/
theorem iapr_def {L : ℕ} (a : Fin L → ℂ) :
    iapr a = fun f df t : ℝ ↦ ‖ofdmEnvelope a f df t‖ ^ 2 / (L : ℝ) := by rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.iapr`. -/
@[simp, grind =]
theorem iapr_apply {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ) :
    iapr a f df t = ‖ofdmEnvelope a f df t‖ ^ 2 / (L : ℝ) := by rfl

/-- Non-negativity of `PaperLib.InformationTheory.ComplementarySeq.iapr`. -/
theorem iapr_nonneg {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ) :
    0 ≤ iapr a f df t := by
  rw [iapr_apply]
  positivity

/-- Peak-to-mean envelope power ratio
$\mathrm{PMEPR}(\mathbf{a}, f, \Delta f) =
\sup\{\mathrm{IAPR}_{\mathbf{a}}(f, \Delta f, t) : t \in \mathbb{R},\;
0 \le \Delta f\,t \le 1\}$, under the unit-average-subcarrier-power normalization of
`PaperLib.InformationTheory.ComplementarySeq.iapr` (dividing by `L`, the mean envelope power for
unimodular sequences or codebooks of average energy `L`). -/
noncomputable def pmepr {L : ℕ} (a : Fin L → ℂ) (f df : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ iapr a f df t) '' {t : ℝ | 0 ≤ df * t ∧ df * t ≤ 1})

/-- Function-level definitional formula for `PaperLib.InformationTheory.ComplementarySeq.pmepr`. -/
theorem pmepr_def {L : ℕ} (a : Fin L → ℂ) :
    pmepr a = fun f df : ℝ ↦
      sSup ((fun t : ℝ ↦ iapr a f df t) ''
        {t : ℝ | 0 ≤ df * t ∧ df * t ≤ 1}) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.pmepr`. -/
@[grind =]
theorem pmepr_apply {L : ℕ} (a : Fin L → ℂ) (f df : ℝ) :
    pmepr a f df =
      sSup ((fun t : ℝ ↦ iapr a f df t) '' {t : ℝ | 0 ≤ df * t ∧ df * t ≤ 1}) := by rfl

/-- The IAPR image over `{t : ℝ | 0 ≤ df * t ∧ df * t ≤ 1}` is always non-empty, as witnessed by
`t = 0`. -/
theorem nonempty_iapr {L : ℕ} (a : Fin L → ℂ) (f df : ℝ) :
    ((fun t : ℝ ↦ iapr a f df t) '' {t : ℝ | 0 ≤ df * t ∧ df * t ≤ 1}).Nonempty :=
  ⟨iapr a f df 0, 0, ⟨by simp, by simp⟩, rfl⟩

/-- Triangle-inequality upper bound `‖ofdmEnvelope a f df t‖ ≤ ∑ j, ‖a j‖`. -/
theorem norm_ofdmEnvelope_le {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ) :
    ‖ofdmEnvelope a f df t‖ ≤ ∑ j : Fin L, ‖a j‖ := by
  rw [ofdmEnvelope_apply]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * ((f + (j : ℝ) * df) * t)) =
        Complex.exp (2 * Real.pi * Complex.I * (((f + (j : ℝ) * df) * t : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [norm_mul, hexp, norm_exp_two_pi_I_mul, mul_one]

/-- Pointwise upper bound `iapr a f df t ≤ (∑ j, ‖a j‖) ^ 2 / L`. -/
theorem iapr_le_sum_norm_sq {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ) :
    iapr a f df t ≤ (∑ j : Fin L, ‖a j‖) ^ 2 / (L : ℝ) := by
  rw [iapr_apply]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_ofdmEnvelope_le a f df t) 2

/-- The IAPR image over `{t : ℝ | 0 ≤ df * t ∧ df * t ≤ 1}` is bounded above by
`(∑ j, ‖a j‖) ^ 2 / L`. -/
theorem bddAbove_iapr {L : ℕ} (a : Fin L → ℂ) (f df : ℝ) :
    BddAbove ((fun t : ℝ ↦ iapr a f df t) '' {t : ℝ | 0 ≤ df * t ∧ df * t ≤ 1}) := by
  refine ⟨(∑ j : Fin L, ‖a j‖) ^ 2 / (L : ℝ), ?_⟩
  rintro _ ⟨t, _, rfl⟩
  exact iapr_le_sum_norm_sq a f df t

/-- Supremum introduction for `PaperLib.InformationTheory.ComplementarySeq.pmepr`: every `t`
satisfying `0 ≤ df * t ∧ df * t ≤ 1` satisfies `iapr a f df t ≤ pmepr a f df`. -/
theorem iapr_le_pmepr {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ)
    (ht₀ : 0 ≤ df * t) (ht₁ : df * t ≤ 1) :
    iapr a f df t ≤ pmepr a f df := by
  rw [pmepr_apply]
  exact le_csSup (bddAbove_iapr a f df) ⟨t, ⟨ht₀, ht₁⟩, rfl⟩

/-- Supremum elimination for `PaperLib.InformationTheory.ComplementarySeq.pmepr`: any uniform upper
bound `B` on `iapr a f df t` for `0 ≤ df * t ≤ 1` bounds `pmepr a f df ≤ B`. -/
theorem pmepr_le {L : ℕ} (a : Fin L → ℂ) (f df B : ℝ)
    (hB : ∀ t : ℝ, 0 ≤ df * t → df * t ≤ 1 → iapr a f df t ≤ B) :
    pmepr a f df ≤ B := by
  rw [pmepr_apply]
  refine csSup_le (nonempty_iapr a f df) ?_
  rintro _ ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  exact hB t ht₀ ht₁

/-- Non-negativity of `PaperLib.InformationTheory.ComplementarySeq.pmepr`. -/
theorem pmepr_nonneg {L : ℕ} (a : Fin L → ℂ) (f df : ℝ) :
    0 ≤ pmepr a f df :=
  le_trans (iapr_nonneg a f df 0) (iapr_le_pmepr a f df 0 (by simp) (by simp))

/-- Trivial triangle-inequality upper bound `pmepr a f df ≤ (∑ j, ‖a j‖) ^ 2 / L`. -/
theorem pmepr_le_sum_norm_sq {L : ℕ} (a : Fin L → ℂ) (f df : ℝ) :
    pmepr a f df ≤ (∑ j : Fin L, ‖a j‖) ^ 2 / (L : ℝ) :=
  pmepr_le a f df _ fun t _ _ ↦ iapr_le_sum_norm_sq a f df t

/-- Family PMEPR $\mathrm{PMEPR}(\mathcal{A}, f, \Delta f) =
\sup_{0 \le i < M} \mathrm{PMEPR}(\mathbf{a}_i, f, \Delta f)$ of `A : Fin M → Fin L → ℂ`. -/
noncomputable def setPmepr {M L : ℕ} (A : Fin M → Fin L → ℂ) (f df : ℝ) : ℝ :=
  ⨆ i : Fin M, pmepr (A i) f df

/-- Function-level definitional formula for `PaperLib.InformationTheory.ComplementarySeq.setPmepr`.
-/
theorem setPmepr_def {M L : ℕ} (A : Fin M → Fin L → ℂ) :
    setPmepr A = fun f df : ℝ ↦ ⨆ i : Fin M, pmepr (A i) f df := by rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.setPmepr`. -/
@[grind =]
theorem setPmepr_apply {M L : ℕ} (A : Fin M → Fin L → ℂ) (f df : ℝ) :
    setPmepr A f df = ⨆ i : Fin M, pmepr (A i) f df := by rfl

/-- Each constituent sequence PMEPR `pmepr (A i) f df` is bounded above by `setPmepr A f df`. -/
theorem pmepr_le_setPmepr {M L : ℕ} (A : Fin M → Fin L → ℂ) (f df : ℝ) (i : Fin M) :
    pmepr (A i) f df ≤ setPmepr A f df := by
  rw [setPmepr_apply]
  exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun j : Fin M ↦ pmepr (A j) f df)) i

/-- Upper bound for `PaperLib.InformationTheory.ComplementarySeq.setPmepr` from a non-negative bound
`B` holding for every constituent sequence `A i`. -/
theorem setPmepr_le {M L : ℕ} (A : Fin M → Fin L → ℂ) (f df B : ℝ)
    (hB : 0 ≤ B) (hA : ∀ i : Fin M, pmepr (A i) f df ≤ B) :
    setPmepr A f df ≤ B := by
  rw [setPmepr_apply]
  exact Real.iSup_le hA hB

/-- Upper bound for `PaperLib.InformationTheory.ComplementarySeq.setPmepr` when `0 < M` from an
upper bound `B` holding for every constituent sequence `A i`. -/
theorem setPmepr_le_of_pos {M L : ℕ} (hM : 0 < M) (A : Fin M → Fin L → ℂ) (f df B : ℝ)
    (hA : ∀ i : Fin M, pmepr (A i) f df ≤ B) :
    setPmepr A f df ≤ B :=
  setPmepr_le A f df B (le_trans (pmepr_nonneg (A ⟨0, hM⟩) f df) (hA ⟨0, hM⟩)) hA

/-- Non-negativity of `PaperLib.InformationTheory.ComplementarySeq.setPmepr`. -/
theorem setPmepr_nonneg {M L : ℕ} (A : Fin M → Fin L → ℂ) (f df : ℝ) :
    0 ≤ setPmepr A f df := by
  rw [setPmepr_apply]
  exact Real.iSup_nonneg fun i ↦ pmepr_nonneg (A i) f df

end EnvelopeAndPmepr

/-! ### Autocorrelation Expansion of Instantaneous Envelope Power -/

section ParsevalExpansion

/-- Complex-valued Parseval identity expressing `((‖ofdmEnvelope a f df t‖ ^ 2 : ℝ) : ℂ)` as the
Fourier polynomial of `PaperLib.InformationTheory.ComplementarySeq.aperiodicAutoCorr a` over
`Finset.Ioo (-L) L`. -/
theorem ofReal_norm_ofdmEnvelope_sq {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ) :
    ((‖ofdmEnvelope a f df t‖ ^ 2 : ℝ) : ℂ) =
      ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        aperiodicAutoCorr a τ * Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t)) := by
  have hcast : ((‖ofdmEnvelope a f df t‖ ^ 2 : ℝ) : ℂ) =
      ((‖ofdmEnvelope a f df t‖ : ℝ) : ℂ) ^ 2 := by
    push_cast
    rfl
  rw [hcast, ← mul_star_eq_ofReal_norm_sq, ofdmEnvelope_apply, Finset.sum_mul]
  have hLhs :
      (∑ j : Fin L,
        a j * Complex.exp (2 * Real.pi * Complex.I * ((f + (j : ℝ) * df) * t)) *
          star (∑ l : Fin L,
            a l * Complex.exp (2 * Real.pi * Complex.I * ((f + (l : ℝ) * df) * t)))) =
        ∑ j : Fin L, ∑ l : Fin L,
          a j * star (a l) *
            Complex.exp (-2 * Real.pi * Complex.I * ((((l : ℤ) - (j : ℤ) : ℤ) : ℝ) * df * t)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hexp_star :
        star (Complex.exp (2 * Real.pi * Complex.I * ((f + (l : ℝ) * df) * t))) =
          Complex.exp (-(2 * Real.pi * Complex.I * ((f + (l : ℝ) * df) * t))) := by
      have harg :
          Complex.exp (2 * Real.pi * Complex.I * ((f + (l : ℝ) * df) * t)) =
            Complex.exp (2 * Real.pi * Complex.I * (((f + (l : ℝ) * df) * t : ℝ) : ℂ)) := by
        push_cast
        rfl
      rw [harg, star_exp_two_pi_I_mul]
      push_cast
      rfl
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * ((f + (j : ℝ) * df) * t)) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((f + (l : ℝ) * df) * t))) =
          Complex.exp
            (-2 * Real.pi * Complex.I * ((((l : ℤ) - (j : ℤ) : ℤ) : ℝ) * df * t)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [star_mul, hexp_star]
    calc
      a j * Complex.exp (2 * Real.pi * Complex.I * ((f + (j : ℝ) * df) * t)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * ((f + (l : ℝ) * df) * t))) * star (a l))
        = a j * star (a l) *
            (Complex.exp (2 * Real.pi * Complex.I * ((f + (j : ℝ) * df) * t)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((f + (l : ℝ) * df) * t)))) := by
          ring
      _ = a j * star (a l) *
            Complex.exp
              (-2 * Real.pi * Complex.I * ((((l : ℤ) - (j : ℤ) : ℤ) : ℝ) * df * t)) := by
          rw [hexp]
  rw [hLhs]
  symm
  calc
    ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        aperiodicAutoCorr a τ * Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t))
      = ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
          (∑ j : Fin L, ∑ l : Fin L,
            if (l : ℤ) - (j : ℤ) = τ then a j * star (a l) else 0) *
            Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t)) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_double_sum]
    _ = ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), ∑ j : Fin L, ∑ l : Fin L,
          if (l : ℤ) - (j : ℤ) = τ then
            a j * star (a l) * Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t))
          else 0 := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ j : Fin L, ∑ l : Fin L, ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
          if (l : ℤ) - (j : ℤ) = τ then
            a j * star (a l) * Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t))
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j : Fin L, ∑ l : Fin L,
          a j * star (a l) *
            Complex.exp (-2 * Real.pi * Complex.I * ((((l : ℤ) - (j : ℤ) : ℤ) : ℝ) * df * t)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have hmem : (l : ℤ) - (j : ℤ) ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ) :=
          Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        symm
        simp [hmem]

/-- Autocorrelation expansion of instantaneous OFDM envelope power:
$|P_{\mathbf{a}}(f, \Delta f, t)|^2 =
\mathrm{Re}\!\left(\sum_{\tau = -(L - 1)}^{L - 1} \rho(\mathbf{a})(\tau)
\exp(-2\pi i \tau\,\Delta f\,t)\right)$. -/
theorem norm_ofdmEnvelope_sq_eq_sum_aperiodicAutoCorr {L : ℕ} (a : Fin L → ℂ) (f df t : ℝ) :
    ‖ofdmEnvelope a f df t‖ ^ 2 =
      (∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        aperiodicAutoCorr a τ *
          Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t))).re := by
  have hre := congrArg Complex.re (ofReal_norm_ofdmEnvelope_sq a f df t)
  rwa [Complex.ofReal_re] at hre

private lemma sum_Ioo_neg_eq_zero_add_pos_add_neg {L : ℕ} (hL : 0 < L) (g : ℤ → ℝ) :
    ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), g τ =
      g 0 + (∑ k ∈ Finset.Ico 1 L, g (k : ℤ) + ∑ k ∈ Finset.Ico 1 L, g (-(k : ℤ))) := by
  let posImg : Finset ℤ := (Finset.Ico 1 L).image (fun k : ℕ ↦ (k : ℤ))
  let negImg : Finset ℤ := (Finset.Ico 1 L).image (fun k : ℕ ↦ -(k : ℤ))
  have hdisj_pn : Disjoint posImg negImg := by
    rw [Finset.disjoint_left]
    intro τ hpos hneg
    rcases Finset.mem_image.mp hpos with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hneg with ⟨k₂, hk₂, hEq⟩
    rw [Finset.mem_Ico] at hk₁ hk₂
    omega
  have hnot_pos : (0 : ℤ) ∉ posImg := by
    rw [Finset.mem_image]
    rintro ⟨k, hk, hEq⟩
    rw [Finset.mem_Ico] at hk
    omega
  have hnot_neg : (0 : ℤ) ∉ negImg := by
    rw [Finset.mem_image]
    rintro ⟨k, hk, hEq⟩
    rw [Finset.mem_Ico] at hk
    omega
  have hnot_zero : (0 : ℤ) ∉ posImg ∪ negImg :=
    Finset.notMem_union.mpr ⟨hnot_pos, hnot_neg⟩
  have hpart : Finset.Ioo (-(L : ℤ)) (L : ℤ) = insert (0 : ℤ) (posImg ∪ negImg) := by
    ext τ
    simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico, posImg, negImg]
    constructor
    · rintro ⟨hlo, hhi⟩
      rcases lt_trichotomy τ 0 with hneg | rfl | hpos
      · right
        right
        refine ⟨(-τ).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left
        rfl
      · right
        left
        refine ⟨τ.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨hk₁, hkL⟩, rfl⟩ | ⟨k, ⟨hk₁, hkL⟩, rfl⟩) <;> omega
  rw [hpart, Finset.sum_insert hnot_zero, Finset.sum_union hdisj_pn]
  congr 1
  congr 1
  · exact Finset.sum_image fun k₁ _ k₂ _ hEq ↦ Nat.cast_injective hEq
  · exact Finset.sum_image fun k₁ _ k₂ _ hEq ↦ Nat.cast_injective (neg_injective hEq)

/-- Folded real-part autocorrelation expansion of instantaneous OFDM envelope power for `0 < L`:
$|P_{\mathbf{a}}(f, \Delta f, t)|^2 = \mathrm{Re}(\rho(\mathbf{a})(0)) +
2 \sum_{k = 1}^{L - 1} \mathrm{Re}\!\left(\rho(\mathbf{a})(k)\exp(-2\pi i k\,\Delta f\,t)\right)$.
-/
theorem norm_ofdmEnvelope_sq_eq_re_sum {L : ℕ} (hL : 0 < L) (a : Fin L → ℂ) (f df t : ℝ) :
    ‖ofdmEnvelope a f df t‖ ^ 2 =
      (aperiodicAutoCorr a 0).re +
        2 * ∑ k ∈ Finset.Ico 1 L,
          (aperiodicAutoCorr a k *
            Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) * df * t))).re := by
  rw [norm_ofdmEnvelope_sq_eq_sum_aperiodicAutoCorr, Complex.re_sum]
  let g : ℤ → ℂ := fun τ ↦
    aperiodicAutoCorr a τ * Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t))
  change ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), (g τ).re = _
  rw [sum_Ioo_neg_eq_zero_add_pos_add_neg hL (fun τ ↦ (g τ).re)]
  have hg0 : (g 0).re = (aperiodicAutoCorr a 0).re := by
    simp [g]
  have hgneg : ∀ k : ℕ, (g (-(k : ℤ))).re = (g (k : ℤ)).re := by
    intro k
    have hconj : g (-(k : ℤ)) = star (g (k : ℤ)) := by
      dsimp [g]
      rw [aperiodicAutoCorr_neg, map_mul]
      congr 1
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      rw [map_natCast]
      ring
    rw [hconj]
    exact Complex.conj_re (g (k : ℤ))
  rw [hg0]
  have hsum_neg :
      ∑ k ∈ Finset.Ico 1 L, (g (-(k : ℤ))).re = ∑ k ∈ Finset.Ico 1 L, (g (k : ℤ)).re :=
    Finset.sum_congr rfl fun k _ ↦ hgneg k
  rw [hsum_neg, ← two_mul]
  rfl

end ParsevalExpansion

/-! ### Frequency-Modulated Companion Family and MSCS PMEPR Bounds -/

section MscsPmeprBounds

/-- Frequency-modulated companion sequence $a_j^u = a_j\,\zeta^{j u}$ where
$\zeta = \exp(2\pi i / S)$. -/
noncomputable def freqModSeq (S : ℕ) [NeZero S] {L : ℕ} (a : Fin L → ℂ)
    (u : Fin S) (j : Fin L) : ℂ :=
  a j * ZMod.stdAddChar (N := S) (((j : ℤ) * (u : ℤ) : ℤ) : ZMod S)

/-- Function-level definitional formula for
`PaperLib.InformationTheory.ComplementarySeq.freqModSeq`. -/
theorem freqModSeq_def (S : ℕ) [NeZero S] {L : ℕ} (a : Fin L → ℂ) (u : Fin S) :
    freqModSeq S a u = fun j : Fin L ↦
      a j * ZMod.stdAddChar (N := S) (((j : ℤ) * (u : ℤ) : ℤ) : ZMod S) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.ComplementarySeq.freqModSeq`. -/
@[simp, grind =]
theorem freqModSeq_apply (S : ℕ) [NeZero S] {L : ℕ} (a : Fin L → ℂ) (u : Fin S) (j : Fin L) :
    freqModSeq S a u j =
      a j * ZMod.stdAddChar (N := S) (((j : ℤ) * (u : ℤ) : ℤ) : ZMod S) := by
  rfl

/-- Entrywise modulus is invariant under `PaperLib.InformationTheory.ComplementarySeq.freqModSeq`.
-/
theorem norm_freqModSeq (S : ℕ) [NeZero S] {L : ℕ} (a : Fin L → ℂ) (u : Fin S) (j : Fin L) :
    ‖freqModSeq S a u j‖ = ‖a j‖ := by
  rw [freqModSeq_apply, norm_mul, (ZMod.stdAddChar (N := S)).norm_apply, mul_one]

/-- The `u = 0` member of `PaperLib.InformationTheory.ComplementarySeq.freqModSeq` is the original
sequence `a`. -/
@[simp]
theorem freqModSeq_zero (S : ℕ) [NeZero S] {L : ℕ} (a : Fin L → ℂ) :
    freqModSeq S a 0 = a := by
  ext j
  simp

/-- Constructor-form zero-shift identity `freqModSeq S a ⟨0, hS⟩ = a`. -/
theorem freqModSeq_mk_zero (S : ℕ) [NeZero S] {L : ℕ} (a : Fin L → ℂ) (hS : 0 < S) :
    freqModSeq S a ⟨0, hS⟩ = a := by
  ext j
  simp

/-- Aperiodic autocorrelation of `PaperLib.InformationTheory.ComplementarySeq.freqModSeq`:
$\rho(\mathbf{a}^u)(\tau) = \rho(\mathbf{a})(\tau)\,\zeta^{-\tau u}$. -/
theorem aperiodicAutoCorr_freqModSeq (S : ℕ) [NeZero S] {L : ℕ} (a : Fin L → ℂ)
    (u : Fin S) (τ : ℤ) :
    aperiodicAutoCorr (freqModSeq S a u) τ =
      aperiodicAutoCorr a τ * ZMod.stdAddChar (N := S) ((-(τ * (u : ℤ)) : ℤ) : ZMod S) := by
  rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_double_sum,
    aperiodicCrossCorr_eq_double_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [freqModSeq_apply, freqModSeq_apply, star_mul', star_stdAddChar,
      mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    have hmod :
        ((((i : ℤ) * (u : ℤ) : ℤ) : ZMod S) + -(((j : ℤ) * (u : ℤ) : ℤ) : ZMod S)) =
          ((-(τ * (u : ℤ)) : ℤ) : ZMod S) := by
      have hint : (i : ℤ) * (u : ℤ) - (j : ℤ) * (u : ℤ) = -(τ * (u : ℤ)) := by
        rw [← h]
        ring
      have hcast := congrArg (Int.cast : ℤ → ZMod S) hint
      simpa [sub_eq_add_neg] using hcast
    rw [hmod]
  · simp

private lemma ofReal_re_aperiodicAutoCorr_zero {L : ℕ} (a : Fin L → ℂ) :
    ((aperiodicAutoCorr a 0).re : ℂ) = aperiodicAutoCorr a 0 := by
  have h0 : aperiodicAutoCorr a 0 = (((∑ j : Fin L, ‖a j‖ ^ 2 : ℝ) : ℂ)) := by
    rw [aperiodicAutoCorr_zero_eq_sum_norm_sq]
    push_cast
    rfl
  rw [h0, Complex.ofReal_re]

/-- Real part of the zero-lag autocorrelation equals the $\ell^2$ energy `∑ j, ‖a j‖ ^ 2`. -/
theorem re_aperiodicAutoCorr_zero_eq_sum_norm_sq {L : ℕ} (a : Fin L → ℂ) :
    (aperiodicAutoCorr a 0).re = ∑ j : Fin L, ‖a j‖ ^ 2 := by
  have h1 : aperiodicAutoCorr a 0 = (((∑ j : Fin L, ‖a j‖ ^ 2 : ℝ) : ℂ)) := by
    rw [aperiodicAutoCorr_zero_eq_sum_norm_sq]
    push_cast
    rfl
  rw [h1, Complex.ofReal_re]

/-- Parseval conservation identity for an $(M, L, S)$-multiple shift complementary set:
$\sum_{i = 0}^{M - 1} \sum_{u = 0}^{S - 1} |P_{\mathbf{a}_i^u}(f, \Delta f, t)|^2 =
S \sum_{i = 0}^{M - 1} \mathrm{Re}(\rho(\mathbf{a}_i)(0))$. -/
theorem sum_norm_ofdmEnvelope_sq_freqModSeq {M L S : ℕ} [NeZero S] (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : IsMultipleShiftComplementarySet M L S A) (f df t : ℝ) :
    ∑ i : Fin M, ∑ u : Fin S, ‖ofdmEnvelope (freqModSeq S (A i) u) f df t‖ ^ 2 =
      (S : ℝ) * ∑ i : Fin M, (aperiodicAutoCorr (A i) 0).re := by
  have hA_iff := isMultipleShiftComplementarySet_iff.mp hA
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [ofReal_norm_ofdmEnvelope_sq, aperiodicAutoCorr_freqModSeq]
  have hswap :
      (∑ i : Fin M, ∑ u : Fin S, ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        aperiodicAutoCorr (A i) τ * ZMod.stdAddChar (N := S) ((-(τ * (u : ℤ)) : ℤ) : ZMod S) *
          Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t))) =
        ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
          (∑ i : Fin M, aperiodicAutoCorr (A i) τ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t)) *
            (∑ u : Fin S, ZMod.stdAddChar (N := S) ((-(τ * (u : ℤ)) : ℤ) : ZMod S)) := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin S)))
      (t := Finset.Ioo (-(L : ℤ)) (L : ℤ))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  rw [hswap]
  have hzero_term :
      (∑ i : Fin M, aperiodicAutoCorr (A i) 0) *
        Complex.exp (-2 * Real.pi * Complex.I * (((0 : ℤ) : ℝ) * df * t)) *
        (∑ u : Fin S, ZMod.stdAddChar (N := S) ((-((0 : ℤ) * (u : ℤ)) : ℤ) : ZMod S)) =
        (∑ i : Fin M, aperiodicAutoCorr (A i) 0) * (S : ℂ) := by
    simp
  have hsingle :
      (∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        (∑ i : Fin M, aperiodicAutoCorr (A i) τ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((τ : ℝ) * df * t)) *
          (∑ u : Fin S, ZMod.stdAddChar (N := S) ((-(τ * (u : ℤ)) : ℤ) : ZMod S))) =
        (∑ i : Fin M, aperiodicAutoCorr (A i) 0) * (S : ℂ) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · exact hzero_term
    · intro τ _ hτ
      by_cases hdvd : (S : ℤ) ∣ τ
      · have hzero : ∑ i : Fin M, aperiodicAutoCorr (A i) τ = 0 := hA_iff.2 τ hτ hdvd
        rw [hzero]
        simp
      · have hzero :
            ∑ u : Fin S, ZMod.stdAddChar (N := S) ((-(τ * (u : ℤ)) : ℤ) : ZMod S) = 0 :=
          sum_stdAddChar_neg_mul_eq_zero S hdvd
        rw [hzero]
        simp
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
  rw [hsingle]
  simp_rw [ofReal_re_aperiodicAutoCorr_zero]
  ring

/-- Universal PMEPR upper bound for $(M, L, S)$-multiple shift complementary sets under a total
energy bound $\sum_{i = 0}^{M - 1} \sum_{j = 0}^{L - 1} |a_{i,j}|^2 \le M L$: every constituent
sequence satisfies $\mathrm{PMEPR}(\mathbf{a}_i, f, \Delta f) \le M S$. -/
theorem pmepr_le_of_isMultipleShiftComplementarySet_of_energy_le {M L S : ℕ} (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : IsMultipleShiftComplementarySet M L S A)
    (henergy : ∑ i : Fin M, ∑ j : Fin L, ‖A i j‖ ^ 2 ≤ (M * L : ℝ))
    (f df : ℝ) (i : Fin M) :
    pmepr (A i) f df ≤ (M * S : ℝ) := by
  have hA_iff := isMultipleShiftComplementarySet_iff.mp hA
  refine pmepr_le (A i) f df (M * S : ℝ) fun t _ _ ↦ ?_
  rw [iapr_apply]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [div_le_iff₀ hL_pos]
  have hS : NeZero S := ⟨hA_iff.1.ne'⟩
  have hterm :
      ‖ofdmEnvelope (A i) f df t‖ ^ 2 ≤
        ∑ u : Fin S, ‖ofdmEnvelope (freqModSeq S (A i) u) f df t‖ ^ 2 := by
    have h0 :
        ‖ofdmEnvelope (A i) f df t‖ ^ 2 =
          ‖ofdmEnvelope (freqModSeq S (A i) 0) f df t‖ ^ 2 := by
      rw [freqModSeq_zero]
    rw [h0]
    exact Finset.single_le_sum
      (f := fun u : Fin S ↦ ‖ofdmEnvelope (freqModSeq S (A i) u) f df t‖ ^ 2)
      (fun u _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin S))
  have hsum_i :
      (∑ u : Fin S, ‖ofdmEnvelope (freqModSeq S (A i) u) f df t‖ ^ 2) ≤
        ∑ i' : Fin M, ∑ u : Fin S, ‖ofdmEnvelope (freqModSeq S (A i') u) f df t‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun i' : Fin M ↦ ∑ u : Fin S, ‖ofdmEnvelope (freqModSeq S (A i') u) f df t‖ ^ 2)
      (fun i' _ ↦ Finset.sum_nonneg fun u _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hparseval := sum_norm_ofdmEnvelope_sq_freqModSeq hL hA f df t
  have henergy' :
      (S : ℝ) * ∑ i' : Fin M, (aperiodicAutoCorr (A i') 0).re ≤ (M * S : ℝ) * (L : ℝ) := by
    simp_rw [re_aperiodicAutoCorr_zero_eq_sum_norm_sq]
    have hmul := mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg S)
    have hcast : (S : ℝ) * (M * L : ℝ) = (M * S : ℝ) * (L : ℝ) := by
      ring
    exact hmul.trans_eq hcast
  exact (hterm.trans hsum_i).trans (hparseval.le.trans henergy')

/-- Universal PMEPR upper bound for unimodular $(M, L, S)$-multiple shift complementary sets:
whenever $|a_{i,j}| = 1$ for all $i, j$, every constituent sequence satisfies
$\mathrm{PMEPR}(\mathbf{a}_i, f, \Delta f) \le M S$. -/
theorem pmepr_le_of_isMultipleShiftComplementarySet {M L S : ℕ} (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : IsMultipleShiftComplementarySet M L S A)
    (hca : ∀ i : Fin M, ∀ j : Fin L, ‖A i j‖ = 1) (f df : ℝ) (i : Fin M) :
    pmepr (A i) f df ≤ (M * S : ℝ) := by
  refine pmepr_le_of_isMultipleShiftComplementarySet_of_energy_le hL hA ?_ f df i
  have h1 : ∀ i' : Fin M, ∀ j : Fin L, ‖A i' j‖ ^ 2 = 1 := fun i' j ↦ by
    rw [hca i' j, one_pow]
  simp [h1]

/-- Family PMEPR upper bound $\mathrm{PMEPR}(\mathcal{A}, f, \Delta f) \le M S$ for a unimodular
$(M, L, S)$-multiple shift complementary set with $M, L \ge 1$. -/
theorem setPmepr_le_of_isMultipleShiftComplementarySet {M L S : ℕ} (hM : 0 < M) (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : IsMultipleShiftComplementarySet M L S A)
    (hca : ∀ i : Fin M, ∀ j : Fin L, ‖A i j‖ = 1) (f df : ℝ) :
    setPmepr A f df ≤ (M * S : ℝ) :=
  setPmepr_le_of_pos hM A f df (M * S : ℝ) fun i ↦
    pmepr_le_of_isMultipleShiftComplementarySet hL hA hca f df i

/-- Specialization of the MSCS PMEPR upper bound to two-sequence families ($M = 2$):
$\mathrm{PMEPR}(\mathbf{a}_i, f, \Delta f) \le 2 S$. -/
theorem pmepr_le_of_two_mscs {L S : ℕ} (hL : 0 < L)
    {A : Fin 2 → Fin L → ℂ} (hA : IsMultipleShiftComplementarySet 2 L S A)
    (hca : ∀ i : Fin 2, ∀ j : Fin L, ‖A i j‖ = 1) (f df : ℝ) (i : Fin 2) :
    pmepr (A i) f df ≤ (2 * S : ℝ) := by
  simpa using pmepr_le_of_isMultipleShiftComplementarySet hL hA hca f df i

/-- Specialization of the MSCS PMEPR upper bound to Golay complementary sets ($S = 1$):
$\mathrm{PMEPR}(\mathbf{a}_i, f, \Delta f) \le M$. -/
theorem pmepr_le_of_isGolayComplementarySet {M L : ℕ} (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : IsGolayComplementarySet A)
    (hca : ∀ i : Fin M, ∀ j : Fin L, ‖A i j‖ = 1) (f df : ℝ) (i : Fin M) :
    pmepr (A i) f df ≤ (M : ℝ) := by
  have hA' : IsMultipleShiftComplementarySet M L 1 A :=
    isMultipleShiftComplementarySet_one_iff.mpr hA
  simpa using pmepr_le_of_isMultipleShiftComplementarySet hL hA' hca f df i

/-- Family PMEPR upper bound $\mathrm{PMEPR}(\mathcal{A}, f, \Delta f) \le M$ for a unimodular
$(M, L)$-Golay complementary set with $M, L \ge 1$. -/
theorem setPmepr_le_of_isGolayComplementarySet {M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : IsGolayComplementarySet A)
    (hca : ∀ i : Fin M, ∀ j : Fin L, ‖A i j‖ = 1) (f df : ℝ) :
    setPmepr A f df ≤ (M : ℝ) :=
  setPmepr_le_of_pos hM A f df (M : ℝ) fun i ↦
    pmepr_le_of_isGolayComplementarySet hL hA hca f df i

/-- Componentwise PMEPR upper bound $\le 2$ for a unimodular Golay complementary pair `(a, b)`
of length `L ≥ 1`. -/
theorem pmepr_le_of_isGolayComplementaryPair {L : ℕ} (hL : 0 < L)
    {a b : Fin L → ℂ} (hpair : IsGolayComplementaryPair a b)
    (ha : ∀ j : Fin L, ‖a j‖ = 1) (hb : ∀ j : Fin L, ‖b j‖ = 1) (f df : ℝ) :
    pmepr a f df ≤ 2 ∧ pmepr b f df ≤ 2 := by
  let A : Fin 2 → Fin L → ℂ := Fin.cases a (fun _ ↦ b)
  have hA : IsGolayComplementarySet A := by
    rw [isGolayComplementarySet_iff]
    intro τ hτ
    have h0 : A 0 = a := @Fin.cases_zero 1 (fun _ ↦ Fin L → ℂ) a (fun _ ↦ b)
    have h1 : A 1 = b := @Fin.cases_succ 1 (fun _ ↦ Fin L → ℂ) a (fun _ ↦ b) 0
    simp [Fin.sum_univ_two, h0, h1, isGolayComplementaryPair_iff.mp hpair τ hτ]
  have hca : ∀ i : Fin 2, ∀ j : Fin L, ‖A i j‖ = 1 := by
    intro i j
    fin_cases i
    · exact ha j
    · exact hb j
  have h0 : A 0 = a := @Fin.cases_zero 1 (fun _ ↦ Fin L → ℂ) a (fun _ ↦ b)
  have h1 : A 1 = b := @Fin.cases_succ 1 (fun _ ↦ Fin L → ℂ) a (fun _ ↦ b) 0
  have hbnd0 := pmepr_le_of_isGolayComplementarySet hL hA hca f df 0
  have hbnd1 := pmepr_le_of_isGolayComplementarySet hL hA hca f df 1
  rw [h0] at hbnd0
  rw [h1] at hbnd1
  norm_num at hbnd0 hbnd1
  exact ⟨hbnd0, hbnd1⟩

/-- Tightness benchmark on `PaperLib.InformationTheory.ComplementarySeq.golayPairTwo`: the first
sequence `(1, 1)` attains `pmepr golayPairTwo.1 f df = 2` for all `f, df : ℝ`. -/
theorem pmepr_golayPairTwo_fst_eq_two (f df : ℝ) :
    pmepr golayPairTwo.1 f df = 2 := by
  have ha : ∀ j : Fin 2, ‖golayPairTwo.1 j‖ = 1 := fun j ↦ by simp
  have hb : ∀ j : Fin 2, ‖golayPairTwo.2 j‖ = 1 := fun j ↦ by
    fin_cases j <;> simp
  have hle : pmepr golayPairTwo.1 f df ≤ 2 :=
    (pmepr_le_of_isGolayComplementaryPair (by decide)
      isGolayComplementaryPair_golayPairTwo ha hb f df).1
  have hge : (2 : ℝ) ≤ pmepr golayPairTwo.1 f df := by
    have hiapr : iapr golayPairTwo.1 f df 0 = 2 := by
      rw [iapr_apply, ofdmEnvelope_zero_time]
      simp
      norm_num
    rw [← hiapr]
    exact iapr_le_pmepr golayPairTwo.1 f df 0 (by simp) (by simp)
  exact le_antisymm hle hge

/-- Benchmark upper bound on the second sequence `(1, -1)` of
`PaperLib.InformationTheory.ComplementarySeq.golayPairTwo`. -/
theorem pmepr_golayPairTwo_snd_le_two (f df : ℝ) :
    pmepr golayPairTwo.2 f df ≤ 2 := by
  have ha : ∀ j : Fin 2, ‖golayPairTwo.1 j‖ = 1 := fun j ↦ by simp
  have hb : ∀ j : Fin 2, ‖golayPairTwo.2 j‖ = 1 := fun j ↦ by
    fin_cases j <;> simp
  exact (pmepr_le_of_isGolayComplementaryPair (by decide)
    isGolayComplementaryPair_golayPairTwo ha hb f df).2

end MscsPmeprBounds

end PaperLib.InformationTheory.ComplementarySeq
