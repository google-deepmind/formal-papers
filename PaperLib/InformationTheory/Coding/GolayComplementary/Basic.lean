module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Aperiodic Correlation, Complex OFDM Envelopes, and Golay Complementary Sets

Aperiodic correlation measures the overlap of finite complex sequences of length `L : ℕ` under
non-cyclic integer time shifts `τ : ℤ`, truncating out-of-range indices rather than wrapping
modulo `L`. While no single constant-unit-norm sequence of length `L ≥ 2` has vanishing aperiodic
autocorrelation at all non-zero lags, finite sets and indexed families of sequences---called
*Golay complementary sets* (GCSs), *Golay complementary families*, and *Golay complementary pairs*
(GCPs) when of size `2`---can achieve exact cancellation of their summed aperiodic
autocorrelations at every non-zero lag `τ ≠ 0`.

Via the trigonometric-polynomial expansion of the squared modulus of the complex orthogonal
frequency-division multiplexing (OFDM) envelope, exact aperiodic autocorrelation cancellation
yields a constant total instantaneous envelope power across the entire set or family, bounding the
peak-to-mean envelope power ratio (PMEPR) of every constituent sequence by the set or family size.

## Main declarations

* `PaperLib.InformationTheory.GolayComplementary.aperiodicCrossCorr`,
  `PaperLib.InformationTheory.GolayComplementary.aperiodicAutoCorr`: aperiodic cross-correlation
  and autocorrelation on `Fin L → ℂ`, with double-sum `ite` expansion, conjugate reflection
  symmetry, and zero-lag `ℓ²` energy identity.
* `PaperLib.InformationTheory.GolayComplementary.phaseRoot`,
  `PaperLib.InformationTheory.GolayComplementary.IsConstantUnitNorm`,
  `PaperLib.InformationTheory.GolayComplementary.IsQarySequence`: `q`-th root-of-unity phase
  characters on `ZMod q`, unit modulus, additive character multiplicativity, conjugate inversion,
  character orthogonality
  `PaperLib.InformationTheory.GolayComplementary.sum_phaseRoot_mul_eq_zero`, and `q`-ary phase
  sequence predicates.
* `PaperLib.InformationTheory.GolayComplementary.IsGolayComplementarySet`,
  `PaperLib.InformationTheory.GolayComplementary.IsQaryGolayComplementarySet`,
  `PaperLib.InformationTheory.GolayComplementary.IsGolayComplementaryFamily`,
  `PaperLib.InformationTheory.GolayComplementary.IsQaryGolayComplementaryFamily`,
  `PaperLib.InformationTheory.GolayComplementary.IsGolayComplementaryPair`: Golay complementary
  sets, `q`-ary GCSs, indexed families, pairs, positive-lag reductions, and constant-fiber /
  injective image descent.
* `PaperLib.InformationTheory.GolayComplementary.ofdmEnvelope`,
  `PaperLib.InformationTheory.GolayComplementary.pmepr`,
  `PaperLib.InformationTheory.GolayComplementary.norm_sq_ofdmEnvelope_eq`,
  `PaperLib.InformationTheory.GolayComplementary.pmepr_le_of_isGolayComplementarySet`,
  `PaperLib.InformationTheory.GolayComplementary.pmepr_le_of_isGolayComplementaryFamily`,
  `PaperLib.InformationTheory.GolayComplementary.pmepr_le_of_isQaryGolayComplementarySet`
  (and the total-power identities `sum_norm_sq_ofdmEnvelope_eq_of_isGolayComplementarySet` and
  `sum_norm_sq_ofdmEnvelope_eq_of_isGolayComplementaryFamily` in namespace
  `PaperLib.InformationTheory.GolayComplementary`): complex OFDM envelope energy expansion,
  total-power conservation, and the Davis--Jedwab PMEPR upper bounds.
* `PaperLib.InformationTheory.GolayComplementary.golayPairFourA`,
  `PaperLib.InformationTheory.GolayComplementary.golayPairFourB`,
  `PaperLib.InformationTheory.GolayComplementary.isGolayComplementaryPair_golayPairFour`,
  `PaperLib.InformationTheory.GolayComplementary.isQaryGolayComplementarySet_golayPairFour`,
  `PaperLib.InformationTheory.GolayComplementary.pmepr_golayPairFourA_le`,
  `PaperLib.InformationTheory.GolayComplementary.not_isGolayComplementaryPair_const_one`: concrete
  length-`4` binary GCP and non-GCP witnesses.

## References

* M. J. E. Golay, *Complementary series*, IRE Trans. Inform. Theory **7** (1961), no. 2, 82–87,
  doi:10.1109/TIT.1961.1057620.
* C.-C. Tseng and C. L. Liu, *Complementary sets of sequences*, IEEE Trans. Inform. Theory **18**
  (1972), no. 5, 644–652, doi:10.1109/TIT.1972.1054860.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  Amsterdam, 1977, ISBN 0-444-85193-3.
* J. A. Davis and J. Jedwab, *Peak-to-mean power control in OFDM, Golay complementary sequences,
  and Reed–Muller codes*, IEEE Trans. Inform. Theory **45** (1999), no. 7, 2397–2417,
  doi:10.1109/18.796380.
* Abhishek Roy, Sudhan Majhi, Subhabrata Paul, *Systematic Construction of Golay Complementary
  Sets of Arbitrary Lengths and Alphabet Sizes*, arXiv:2405.01421 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.InformationTheory.GolayComplementary

open scoped BigOperators

/-! ### Private Complex Norm and Sum Helpers -/

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma star_stdAddChar_apply {q : ℕ} [NeZero q] (k : ZMod q) :
    star (ZMod.stdAddChar k) = ZMod.stdAddChar (-k) := by
  have hnorm : ‖ZMod.stdAddChar k‖ = 1 := (ZMod.stdAddChar (N := q)).norm_apply k
  have hne : ZMod.stdAddChar k ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmul : ZMod.stdAddChar k * star (ZMod.stdAddChar k) = 1 := by
    rw [mul_star_eq_ofReal_norm_sq, hnorm]
    simp
  apply mul_left_cancel₀ hne
  rw [hmul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma sum_fin_sub_eq_sum_ite {L : ℕ} (k : ℕ) (f : Fin L → Fin L → ℂ) :
    (∑ i : Fin (L - k), f ⟨i.val, by omega⟩ ⟨i.val + k, by omega⟩) =
      ∑ u : Fin L, ∑ v : Fin L, if (v.val : ℤ) - (u.val : ℤ) = (k : ℤ) then f u v else 0 := by
  have hinner_pos : ∀ u : Fin L, ∀ h : u.val + k < L,
      (∑ v : Fin L, if (v.val : ℤ) - (u.val : ℤ) = (k : ℤ) then f u v else 0) =
        f u ⟨u.val + k, h⟩ := by
    intro u h
    let v₀ : Fin L := ⟨u.val + k, h⟩
    rw [Finset.sum_eq_single v₀]
    · simp [v₀]
    · intro v _ hne
      have hv₀ : (v₀.val : ℤ) = (u.val : ℤ) + (k : ℤ) := by simp [v₀]
      have hdiff : (v.val : ℤ) - (u.val : ℤ) ≠ (k : ℤ) := by
        intro heq
        exact hne (Fin.ext (by omega))
      simp [hdiff]
    · intro hv₀
      exact absurd (Finset.mem_univ v₀) hv₀
  have hinner_neg : ∀ u : Fin L, ¬ (u.val + k < L) →
      (∑ v : Fin L, if (v.val : ℤ) - (u.val : ℤ) = (k : ℤ) then f u v else 0) = 0 := by
    intro u h
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hv : v.val < L := v.isLt
    have hdiff : (v.val : ℤ) - (u.val : ℤ) ≠ (k : ℤ) := by omega
    simp [hdiff]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin L))
    (fun u : Fin L ↦ u.val + k < L)]
  have hzero :
      (∑ u ∈ Finset.univ.filter (fun u : Fin L ↦ ¬ (u.val + k < L)),
        ∑ v : Fin L, if (v.val : ℤ) - (u.val : ℤ) = (k : ℤ) then f u v else 0) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hinner_neg u (Finset.mem_filter.mp hu).2
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin L)) ?_ ?_ ?_ ?_
  · intro i _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, hu_lt⟩
    exact ⟨⟨u.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    have hik : (⟨i.val, by omega⟩ : Fin L).val + k < L := by
      dsimp only
      omega
    exact (hinner_pos ⟨i.val, by omega⟩ hik).symm

end PrivateHelpers

/-! ### Aperiodic Cross-Correlation and Autocorrelation -/

section AperiodicCorrelation

/-- Aperiodic cross-correlation $\rho(\mathbf{a}, \mathbf{b})(\tau)$ of two length-`L` complex
sequences `a, b : Fin L → ℂ` at integer shift `τ : ℤ`, equal to
$\sum_{i=0}^{L - 1 - \tau} a_i \overline{b_{i+\tau}}$ for `0 ≤ τ < L`,
$\sum_{i=0}^{L - 1 + \tau} a_{i-\tau} \overline{b_i}$ for `-L < τ < 0`, and `0` otherwise. -/
def aperiodicCrossCorr {L : ℕ} (a b : Fin L → ℂ) (τ : ℤ) : ℂ :=
  if h₁ : 0 ≤ τ ∧ τ < (L : ℤ) then
    ∑ i : Fin (L - τ.natAbs), a ⟨i.val, by omega⟩ * star (b ⟨i.val + τ.natAbs, by omega⟩)
  else if h₂ : -(L : ℤ) < τ ∧ τ < 0 then
    ∑ i : Fin (L - τ.natAbs), a ⟨i.val + τ.natAbs, by omega⟩ * star (b ⟨i.val, by omega⟩)
  else
    0

/-- Function-level definitional equation for `aperiodicCrossCorr`. -/
theorem aperiodicCrossCorr_def {L : ℕ} (a b : Fin L → ℂ) :
    aperiodicCrossCorr a b = fun τ : ℤ ↦
      if h₁ : 0 ≤ τ ∧ τ < (L : ℤ) then
        ∑ i : Fin (L - τ.natAbs), a ⟨i.val, by omega⟩ * star (b ⟨i.val + τ.natAbs, by omega⟩)
      else if h₂ : -(L : ℤ) < τ ∧ τ < 0 then
        ∑ i : Fin (L - τ.natAbs), a ⟨i.val + τ.natAbs, by omega⟩ * star (b ⟨i.val, by omega⟩)
      else
        0 := by
  rfl

/-- Pointwise evaluation formula for `aperiodicCrossCorr`. -/
@[simp, grind =]
theorem aperiodicCrossCorr_apply {L : ℕ} (a b : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a b τ =
      if h₁ : 0 ≤ τ ∧ τ < (L : ℤ) then
        ∑ i : Fin (L - τ.natAbs), a ⟨i.val, by omega⟩ * star (b ⟨i.val + τ.natAbs, by omega⟩)
      else if h₂ : -(L : ℤ) < τ ∧ τ < 0 then
        ∑ i : Fin (L - τ.natAbs), a ⟨i.val + τ.natAbs, by omega⟩ * star (b ⟨i.val, by omega⟩)
      else
        0 := by
  rfl

/-- Evaluation of `aperiodicCrossCorr a b τ` at non-negative shifts `0 ≤ τ < L`. -/
theorem aperiodicCrossCorr_of_nonneg {L : ℕ} (a b : Fin L → ℂ) {τ : ℤ}
    (h0 : 0 ≤ τ) (hL : τ < L) :
    aperiodicCrossCorr a b τ =
      ∑ i : Fin (L - τ.natAbs), a ⟨i.val, by omega⟩ * star (b ⟨i.val + τ.natAbs, by omega⟩) := by
  simp only [aperiodicCrossCorr_apply, h0, hL, and_self, ↓reduceDIte]

/-- Evaluation of `aperiodicCrossCorr a b τ` at negative shifts `-L < τ < 0`. -/
theorem aperiodicCrossCorr_of_neg {L : ℕ} (a b : Fin L → ℂ) {τ : ℤ}
    (hL : -(L : ℤ) < τ) (h0 : τ < 0) :
    aperiodicCrossCorr a b τ =
      ∑ i : Fin (L - τ.natAbs), a ⟨i.val + τ.natAbs, by omega⟩ * star (b ⟨i.val, by omega⟩) := by
  have hnot : ¬ (0 ≤ τ ∧ τ < (L : ℤ)) := by omega
  simp only [aperiodicCrossCorr_apply, hnot, ↓reduceDIte, hL, h0, and_self]

/-- Vanishing of `aperiodicCrossCorr a b τ` when `L ≤ τ`. -/
theorem aperiodicCrossCorr_eq_zero_of_le {L : ℕ} (a b : Fin L → ℂ) {τ : ℤ}
    (hL : (L : ℤ) ≤ τ) :
    aperiodicCrossCorr a b τ = 0 := by
  rw [aperiodicCrossCorr_apply, dite_eq_right (fun h ↦ absurd h.2 (not_lt.mpr hL)),
    dite_eq_right (fun h ↦ by omega)]

/-- Vanishing of `aperiodicCrossCorr a b τ` when `τ ≤ -L`. -/
theorem aperiodicCrossCorr_eq_zero_of_le_neg {L : ℕ} (a b : Fin L → ℂ) {τ : ℤ}
    (hL : τ ≤ -(L : ℤ)) :
    aperiodicCrossCorr a b τ = 0 := by
  rw [aperiodicCrossCorr_apply, dite_eq_right (fun h ↦ by omega),
    dite_eq_right (fun h ↦ absurd h.1 (not_lt.mpr hL))]

/-- Vanishing of `aperiodicCrossCorr a b τ` when `L ≤ |τ|`. -/
theorem aperiodicCrossCorr_eq_zero_of_abs_le {L : ℕ} (a b : Fin L → ℂ) {τ : ℤ}
    (hL : (L : ℤ) ≤ |τ|) :
    aperiodicCrossCorr a b τ = 0 := by
  rcases le_total 0 τ with h0 | h0
  · exact aperiodicCrossCorr_eq_zero_of_le a b (abs_of_nonneg h0 ▸ hL)
  · exact aperiodicCrossCorr_eq_zero_of_le_neg a b (by linarith [abs_of_nonpos h0])

/-- Double-sum Kronecker representation of `aperiodicCrossCorr a b τ` over all index pairs
`(u, v) : Fin L × Fin L` satisfying `(v : ℤ) - (u : ℤ) = τ`. -/
theorem aperiodicCrossCorr_eq_sum_ite {L : ℕ} (a b : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a b τ =
      ∑ u : Fin L, ∑ v : Fin L, if (v.val : ℤ) - (u.val : ℤ) = τ then a u * star (b v) else 0 := by
  by_cases h₁ : 0 ≤ τ ∧ τ < (L : ℤ)
  · rw [aperiodicCrossCorr_of_nonneg a b h₁.1 h₁.2]
    have hτ : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg h₁.1).symm
    have hsum := sum_fin_sub_eq_sum_ite τ.natAbs (fun u v ↦ a u * star (b v))
    refine hsum.trans (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_)
    rw [← hτ]
  · by_cases h₂ : -(L : ℤ) < τ ∧ τ < 0
    · rw [aperiodicCrossCorr_of_neg a b h₂.1 h₂.2, Finset.sum_comm]
      have hτ : -τ = (τ.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos h₂.2.le).symm
      have hsum := sum_fin_sub_eq_sum_ite τ.natAbs (fun v u ↦ a u * star (b v))
      refine hsum.trans (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_)
      have hiff : ((u.val : ℤ) - (v.val : ℤ) = (τ.natAbs : ℤ)) ↔
          ((v.val : ℤ) - (u.val : ℤ) = τ) := by omega
      simp only [hiff]
    · have hout : (L : ℤ) ≤ τ ∨ τ ≤ -(L : ℤ) := by omega
      rcases hout with hge | hle
      · rw [aperiodicCrossCorr_eq_zero_of_le a b hge]
        refine (Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_).symm
        have hne : (v.val : ℤ) - (u.val : ℤ) ≠ τ := by omega
        simp [hne]
      · rw [aperiodicCrossCorr_eq_zero_of_le_neg a b hle]
        refine (Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_).symm
        have hne : (v.val : ℤ) - (u.val : ℤ) ≠ τ := by omega
        simp [hne]

/-- Conjugate reflection symmetry of aperiodic cross-correlation:
`aperiodicCrossCorr a b (-τ) = star (aperiodicCrossCorr b a τ)`. -/
theorem aperiodicCrossCorr_neg {L : ℕ} (a b : Fin L → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a b (-τ) = star (aperiodicCrossCorr b a τ) := by
  rw [aperiodicCrossCorr_eq_sum_ite, aperiodicCrossCorr_eq_sum_ite, star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hiff : ((v.val : ℤ) - (u.val : ℤ) = -τ) ↔ ((u.val : ℤ) - (v.val : ℤ) = τ) := by omega
  split_ifs with h1 h2 h2
  · rw [star_mul', star_star, mul_comm]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact (star_zero (ℂ)).symm

/-- Aperiodic autocorrelation $\rho(\mathbf{a})(\tau) = \rho(\mathbf{a}, \mathbf{a})(\tau)$ of a
length-`L` complex sequence `a : Fin L → ℂ`. -/
def aperiodicAutoCorr {L : ℕ} (a : Fin L → ℂ) (τ : ℤ) : ℂ :=
  aperiodicCrossCorr a a τ

/-- Function-level definitional equation for `aperiodicAutoCorr`. -/
theorem aperiodicAutoCorr_def {L : ℕ} (a : Fin L → ℂ) :
    aperiodicAutoCorr a = aperiodicCrossCorr a a := by
  rfl

/-- Pointwise evaluation formula for `aperiodicAutoCorr`. -/
@[simp, grind =]
theorem aperiodicAutoCorr_apply {L : ℕ} (a : Fin L → ℂ) (τ : ℤ) :
    aperiodicAutoCorr a τ = aperiodicCrossCorr a a τ := by
  rfl

/-- Conjugate reflection symmetry of aperiodic autocorrelation:
`aperiodicAutoCorr a (-τ) = star (aperiodicAutoCorr a τ)`. -/
theorem aperiodicAutoCorr_neg {L : ℕ} (a : Fin L → ℂ) (τ : ℤ) :
    aperiodicAutoCorr a (-τ) = star (aperiodicAutoCorr a τ) :=
  aperiodicCrossCorr_neg a a τ

/-- Zero-lag aperiodic autocorrelation equals the `ℓ²` energy
$\sum_{i=0}^{L-1} \|a_i\|^2$. -/
theorem aperiodicAutoCorr_zero {L : ℕ} (a : Fin L → ℂ) :
    aperiodicAutoCorr a 0 = ∑ i : Fin L, ((‖a i‖ : ℝ) : ℂ) ^ 2 := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hite : (∑ v : Fin L, if (v.val : ℤ) - (u.val : ℤ) = 0 then a u * star (a v) else 0) =
      a u * star (a u) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu
      have hne : (v.val : ℤ) - (u.val : ℤ) ≠ 0 := by
        intro h
        exact hvu (Fin.ext (by omega))
      simp [hne]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  rw [hite, mul_star_eq_ofReal_norm_sq]

end AperiodicCorrelation

/-! ### Phase Characters and Sequence Predicates -/

section PhaseCharacters

/-- The `q`-th root-of-unity phase character $\zeta_q^k = \exp(2\pi i \tilde{k} / q)$ for
`k : ZMod q` with canonical representative `k.val : ℕ`. -/
noncomputable def phaseRoot (q : ℕ) (k : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ))

/-- Function-level definitional equation for `phaseRoot`. -/
theorem phaseRoot_def (q : ℕ) :
    phaseRoot q = fun k : ZMod q ↦
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `phaseRoot`. -/
@[simp, grind =]
theorem phaseRoot_apply (q : ℕ) (k : ZMod q) :
    phaseRoot q k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ)) := by
  rfl

/-- Every value of `phaseRoot q k` has unit complex norm for all `q : ℕ`. -/
@[simp↓]
theorem norm_phaseRoot (q : ℕ) (k : ZMod q) : ‖phaseRoot q k‖ = 1 := by
  rw [phaseRoot_apply]
  have hexp : (2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ)) =
      ((2 * Real.pi * (k.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma phaseRoot_eq_stdAddChar {q : ℕ} [NeZero q] (k : ZMod q) :
    phaseRoot q k = ZMod.stdAddChar k := by
  rw [phaseRoot_apply]
  have hk : ((k.val : ℤ) : ZMod q) = k := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  nth_rw 2 [← hk]
  rw [ZMod.stdAddChar_coe]
  push_cast
  rfl

/-- Multiplicativity of `phaseRoot q` under addition in `ZMod q` when `[NeZero q]`. -/
theorem phaseRoot_add {q : ℕ} [NeZero q] (k₁ k₂ : ZMod q) :
    phaseRoot q (k₁ + k₂) = phaseRoot q k₁ * phaseRoot q k₂ := by
  rw [phaseRoot_eq_stdAddChar, phaseRoot_eq_stdAddChar, phaseRoot_eq_stdAddChar,
    AddChar.map_add_eq_mul]

/-- Complex conjugation negates the exponent of `phaseRoot q` when `[NeZero q]`. -/
theorem star_phaseRoot {q : ℕ} [NeZero q] (k : ZMod q) :
    star (phaseRoot q k) = phaseRoot q (-k) := by
  rw [phaseRoot_eq_stdAddChar, phaseRoot_eq_stdAddChar, star_stdAddChar_apply]

/-- Conjugate-product law `phaseRoot q k₁ * star (phaseRoot q k₂) = phaseRoot q (k₁ - k₂)`
when `[NeZero q]`. -/
theorem phaseRoot_mul_star {q : ℕ} [NeZero q] (k₁ k₂ : ZMod q) :
    phaseRoot q k₁ * star (phaseRoot q k₂) = phaseRoot q (k₁ - k₂) := by
  rw [star_phaseRoot, ← phaseRoot_add, sub_eq_add_neg]

/-- Orthogonality of `phaseRoot q` along non-zero multiples `k ↦ phaseRoot q (k * r)` on
`ZMod q` when `[NeZero q]` and `r ≠ 0`. -/
theorem sum_phaseRoot_mul_eq_zero {q : ℕ} [NeZero q] {r : ZMod q} (hr : r ≠ 0) :
    ∑ k : ZMod q, phaseRoot q (k * r) = 0 := by
  simp_rw [phaseRoot_eq_stdAddChar, mul_comm _ r]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hr)

/-- Evaluation of `phaseRoot 2` at `0 : ZMod 2`. -/
theorem phaseRoot_two_zero : phaseRoot 2 0 = 1 := by
  rw [phaseRoot_apply]
  simp

/-- Evaluation of `phaseRoot 2` at `1 : ZMod 2`. -/
theorem phaseRoot_two_one : phaseRoot 2 1 = -1 := by
  rw [phaseRoot_apply, ZMod.val_one]
  have hexp : 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_pi_mul_I]

/-- A complex sequence `a : Fin L → ℂ` has constant unit norm if `‖a i‖ = 1` for every
`i : Fin L`. -/
def IsConstantUnitNorm {L : ℕ} (a : Fin L → ℂ) : Prop :=
  ∀ i : Fin L, ‖a i‖ = 1

/-- Definitional unfolding equation for `IsConstantUnitNorm`. -/
theorem isConstantUnitNorm_def {L : ℕ} (a : Fin L → ℂ) :
    IsConstantUnitNorm a = ∀ i : Fin L, ‖a i‖ = 1 := by
  rfl

/-- Pointwise norm characterization of `IsConstantUnitNorm`. -/
@[grind =]
theorem isConstantUnitNorm_iff {L : ℕ} {a : Fin L → ℂ} :
    IsConstantUnitNorm a ↔ ∀ i : Fin L, ‖a i‖ = 1 :=
  Iff.rfl

/-- Every constant-unit-norm sequence of length `L` has zero-lag aperiodic autocorrelation equal to
`(L : ℂ)`. -/
theorem IsConstantUnitNorm.aperiodicAutoCorr_zero {L : ℕ} {a : Fin L → ℂ}
    (ha : IsConstantUnitNorm a) :
    aperiodicAutoCorr a 0 = (L : ℂ) := by
  rw [PaperLib.InformationTheory.GolayComplementary.aperiodicAutoCorr_zero]
  have h1 : ∀ i : Fin L, ((‖a i‖ : ℝ) : ℂ) ^ 2 = 1 := fun i ↦ by
    rw [ha i]
    simp
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]

/-- A complex sequence `a : Fin L → ℂ` is a `q`-ary phase sequence if every entry `a i` has the
form `phaseRoot q k` for some `k : ZMod q`. -/
def IsQarySequence (q L : ℕ) (a : Fin L → ℂ) : Prop :=
  ∀ i : Fin L, ∃ k : ZMod q, a i = phaseRoot q k

/-- Definitional unfolding equation for `IsQarySequence`. -/
theorem isQarySequence_def (q L : ℕ) (a : Fin L → ℂ) :
    IsQarySequence q L a = ∀ i : Fin L, ∃ k : ZMod q, a i = phaseRoot q k := by
  rfl

/-- Logical characterization of `IsQarySequence`. -/
@[grind =]
theorem isQarySequence_iff {q L : ℕ} {a : Fin L → ℂ} :
    IsQarySequence q L a ↔ ∀ i : Fin L, ∃ k : ZMod q, a i = phaseRoot q k :=
  Iff.rfl

/-- Every `q`-ary phase sequence has constant unit norm. -/
theorem IsQarySequence.isConstantUnitNorm {q L : ℕ} {a : Fin L → ℂ}
    (ha : IsQarySequence q L a) :
    IsConstantUnitNorm a := by
  intro i
  obtain ⟨k, hk⟩ := ha i
  rw [hk, norm_phaseRoot]

end PhaseCharacters

/-! ### Golay Complementary Sets, Families, and Pairs -/

section GolayComplementary

private lemma sum_aperiodicAutoCorr_eq_zero_iff_pos {ι : Type*} {L : ℕ}
    (s : Finset ι) (f : ι → Fin L → ℂ) :
    (∀ τ : ℤ, τ ≠ 0 → ∑ x ∈ s, aperiodicAutoCorr (f x) τ = 0) ↔
      (∀ τ : ℕ, 0 < τ → τ < L → ∑ x ∈ s, aperiodicAutoCorr (f x) τ = 0) := by
  constructor
  · intro h τ hτ0 _
    exact h (τ : ℤ) (Int.natCast_ne_zero.mpr hτ0.ne')
  · intro h τ hτ
    rcases lt_trichotomy τ 0 with _ | rfl | _
    · have hpos' : 0 < τ.natAbs := Int.natAbs_pos.mpr hτ
      have hneg_eq : τ = -(τ.natAbs : ℤ) := by omega
      rw [hneg_eq]
      simp_rw [aperiodicAutoCorr_neg, ← star_sum]
      rcases lt_or_ge τ.natAbs L with hlt | hle
      · rw [h τ.natAbs hpos' hlt, star_zero]
      · have hzero : ∀ x ∈ s, aperiodicAutoCorr (f x) (τ.natAbs : ℤ) = 0 := fun x _ ↦
          aperiodicCrossCorr_eq_zero_of_le (f x) (f x) (Int.ofNat_le.mpr hle)
        rw [Finset.sum_eq_zero hzero, star_zero]
    · exact absurd rfl hτ
    · have hpos' : 0 < τ.natAbs := Int.natAbs_pos.mpr hτ
      have hpos_eq : τ = (τ.natAbs : ℤ) := by omega
      rw [hpos_eq]
      rcases lt_or_ge τ.natAbs L with hlt | hle
      · exact h τ.natAbs hpos' hlt
      · exact Finset.sum_eq_zero fun x _ ↦
          aperiodicCrossCorr_eq_zero_of_le (f x) (f x) (Int.ofNat_le.mpr hle)

/-- A finite set `C : Finset (Fin L → ℂ)` is a *Golay complementary set* (GCS) if the sum of
aperiodic autocorrelations of its members vanishes at every non-zero shift `τ ≠ 0`. -/
def IsGolayComplementarySet {L : ℕ} (C : Finset (Fin L → ℂ)) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → ∑ a ∈ C, aperiodicAutoCorr a τ = 0

/-- Definitional unfolding equation for `IsGolayComplementarySet`. -/
theorem isGolayComplementarySet_def {L : ℕ} (C : Finset (Fin L → ℂ)) :
    IsGolayComplementarySet C = ∀ τ : ℤ, τ ≠ 0 → ∑ a ∈ C, aperiodicAutoCorr a τ = 0 := by
  rfl

/-- Logical characterization of `IsGolayComplementarySet`. -/
@[grind =]
theorem isGolayComplementarySet_iff {L : ℕ} {C : Finset (Fin L → ℂ)} :
    IsGolayComplementarySet C ↔ ∀ τ : ℤ, τ ≠ 0 → ∑ a ∈ C, aperiodicAutoCorr a τ = 0 :=
  Iff.rfl

/-- Positive-shift reduction for `IsGolayComplementarySet`: a finite set `C` is a GCS if and only
if the summed aperiodic autocorrelation vanishes at all positive lags `0 < τ < L`. -/
theorem isGolayComplementarySet_iff_pos {L : ℕ} {C : Finset (Fin L → ℂ)} :
    IsGolayComplementarySet C ↔
      ∀ τ : ℕ, 0 < τ → τ < L → ∑ a ∈ C, aperiodicAutoCorr a τ = 0 :=
  sum_aperiodicAutoCorr_eq_zero_iff_pos C id

/-- A finite set `C : Finset (Fin L → ℂ)` is a `(q, M, L)`-Golay complementary set if `C.card = M`,
every sequence in `C` is a `q`-ary phase sequence, and `C` is a Golay complementary set. -/
def IsQaryGolayComplementarySet (q M L : ℕ) (C : Finset (Fin L → ℂ)) : Prop :=
  C.card = M ∧ (∀ a ∈ C, IsQarySequence q L a) ∧ IsGolayComplementarySet C

/-- Definitional unfolding equation for `IsQaryGolayComplementarySet`. -/
theorem isQaryGolayComplementarySet_def (q M L : ℕ) (C : Finset (Fin L → ℂ)) :
    IsQaryGolayComplementarySet q M L C =
      (C.card = M ∧ (∀ a ∈ C, IsQarySequence q L a) ∧ IsGolayComplementarySet C) := by
  rfl

/-- Logical characterization of `IsQaryGolayComplementarySet`. -/
@[grind =]
theorem isQaryGolayComplementarySet_iff {q M L : ℕ} {C : Finset (Fin L → ℂ)} :
    IsQaryGolayComplementarySet q M L C ↔
      C.card = M ∧ (∀ a ∈ C, IsQarySequence q L a) ∧ IsGolayComplementarySet C :=
  Iff.rfl

/-- Projection from `IsQaryGolayComplementarySet` to `IsGolayComplementarySet`. -/
theorem IsQaryGolayComplementarySet.isGolayComplementarySet {q M L : ℕ}
    {C : Finset (Fin L → ℂ)} (hC : IsQaryGolayComplementarySet q M L C) :
    IsGolayComplementarySet C :=
  hC.2.2

/-- Every sequence in a `(q, M, L)`-Golay complementary set has constant unit norm. -/
theorem IsQaryGolayComplementarySet.isConstantUnitNorm {q M L : ℕ}
    {C : Finset (Fin L → ℂ)} (hC : IsQaryGolayComplementarySet q M L C)
    {a : Fin L → ℂ} (ha : a ∈ C) :
    IsConstantUnitNorm a :=
  (hC.2.1 a ha).isConstantUnitNorm

/-- A finite indexed family `C : ι → Fin L → ℂ` (`[Fintype ι]`) is a *Golay complementary family*
if `∑ γ : ι, aperiodicAutoCorr (C γ) τ = 0` for all `τ ≠ 0`. -/
def IsGolayComplementaryFamily {L : ℕ} {ι : Type*} [Fintype ι] (C : ι → Fin L → ℂ) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → ∑ γ : ι, aperiodicAutoCorr (C γ) τ = 0

/-- Definitional unfolding equation for `IsGolayComplementaryFamily`. -/
theorem isGolayComplementaryFamily_def {L : ℕ} {ι : Type*} [Fintype ι] (C : ι → Fin L → ℂ) :
    IsGolayComplementaryFamily C = ∀ τ : ℤ, τ ≠ 0 → ∑ γ : ι, aperiodicAutoCorr (C γ) τ = 0 := by
  rfl

/-- Logical characterization of `IsGolayComplementaryFamily`. -/
@[grind =]
theorem isGolayComplementaryFamily_iff {L : ℕ} {ι : Type*} [Fintype ι] {C : ι → Fin L → ℂ} :
    IsGolayComplementaryFamily C ↔ ∀ τ : ℤ, τ ≠ 0 → ∑ γ : ι, aperiodicAutoCorr (C γ) τ = 0 :=
  Iff.rfl

/-- Positive-shift reduction for `IsGolayComplementaryFamily`. -/
theorem isGolayComplementaryFamily_iff_pos {L : ℕ} {ι : Type*} [Fintype ι] {C : ι → Fin L → ℂ} :
    IsGolayComplementaryFamily C ↔
      ∀ τ : ℕ, 0 < τ → τ < L → ∑ γ : ι, aperiodicAutoCorr (C γ) τ = 0 :=
  sum_aperiodicAutoCorr_eq_zero_iff_pos Finset.univ C

/-- Constant-fiber image descent for Golay complementary families: if every fiber
`Finset.univ.filter (fun γ ↦ C γ = a)` over `Finset.univ.image C` has positive cardinality `d`,
then `IsGolayComplementaryFamily C` implies `IsGolayComplementarySet (Finset.univ.image C)` and
`d * (Finset.univ.image C).card = Fintype.card ι`. -/
theorem isGolayComplementarySet_image_of_const_fiber {L : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Fin L → ℂ} {d : ℕ} (hd : 0 < d)
    (hfiber : ∀ a ∈ Finset.univ.image C, (Finset.univ.filter fun γ ↦ C γ = a).card = d)
    (hC : IsGolayComplementaryFamily C) :
    IsGolayComplementarySet (Finset.univ.image C) ∧
      d * (Finset.univ.image C).card = Fintype.card ι := by
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · have hpart : ∑ γ : ι, aperiodicAutoCorr (C γ) τ =
        ∑ a ∈ Finset.univ.image C,
          ∑ γ ∈ Finset.univ with C γ = a, aperiodicAutoCorr (C γ) τ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := C)
        (fun γ _ ↦ Finset.mem_image_of_mem C (Finset.mem_univ γ))]
    have hfib_sum : ∀ a ∈ Finset.univ.image C,
        (∑ γ ∈ Finset.univ with C γ = a, aperiodicAutoCorr (C γ) τ) =
          (d : ℂ) * aperiodicAutoCorr a τ := by
      intro a ha
      have hcongr : (∑ γ ∈ Finset.univ with C γ = a, aperiodicAutoCorr (C γ) τ) =
          ∑ _γ ∈ Finset.univ with C _γ = a, aperiodicAutoCorr a τ :=
        Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]
      rw [hcongr, Finset.sum_const, hfiber a ha, nsmul_eq_mul]
    have hmul : (d : ℂ) * ∑ a ∈ Finset.univ.image C, aperiodicAutoCorr a τ = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl hfib_sum, ← hpart]
      exact hC τ hτ
    exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
  · have hcard : Fintype.card ι =
        ∑ a ∈ Finset.univ.image C, (Finset.univ.filter fun γ ↦ C γ = a).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (fun γ _ ↦ Finset.mem_image_of_mem C (Finset.mem_univ γ))]
    rw [hcard, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Injective image descent for Golay complementary families: if `C : ι → Fin L → ℂ` is injective
and a Golay complementary family, then `Finset.univ.image C` is a Golay complementary set. -/
theorem isGolayComplementarySet_image_of_injective {L : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Fin L → ℂ} (hinj : Function.Injective C)
    (hC : IsGolayComplementaryFamily C) :
    IsGolayComplementarySet (Finset.univ.image C) := by
  refine (isGolayComplementarySet_image_of_const_fiber Nat.one_pos ?_ hC).1
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨γ, -, rfl⟩
  have hfilt : (Finset.univ.filter fun γ' ↦ C γ' = C γ) = {γ} := by
    ext γ'
    simp [hinj.eq_iff]
  rw [hfilt, Finset.card_singleton]

/-- A finite indexed family `C : ι → Fin L → ℂ` (`[Fintype ι]`) is a `q`-ary Golay complementary
family if every member `C γ` is a `q`-ary phase sequence and `C` is a Golay complementary
family. -/
def IsQaryGolayComplementaryFamily (q L : ℕ) {ι : Type*} [Fintype ι]
    (C : ι → Fin L → ℂ) : Prop :=
  (∀ γ : ι, IsQarySequence q L (C γ)) ∧ IsGolayComplementaryFamily C

/-- Definitional unfolding equation for `IsQaryGolayComplementaryFamily`. -/
theorem isQaryGolayComplementaryFamily_def (q L : ℕ) {ι : Type*} [Fintype ι]
    (C : ι → Fin L → ℂ) :
    IsQaryGolayComplementaryFamily q L C =
      ((∀ γ : ι, IsQarySequence q L (C γ)) ∧ IsGolayComplementaryFamily C) := by
  rfl

/-- Logical characterization of `IsQaryGolayComplementaryFamily`. -/
@[grind =]
theorem isQaryGolayComplementaryFamily_iff {q L : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Fin L → ℂ} :
    IsQaryGolayComplementaryFamily q L C ↔
      (∀ γ : ι, IsQarySequence q L (C γ)) ∧ IsGolayComplementaryFamily C :=
  Iff.rfl

/-- Constant-fiber image descent for `q`-ary Golay complementary families: if `C` is a `q`-ary
Golay complementary family whose fibers over `Finset.univ.image C` all have positive cardinality
`d` and `d * M = Fintype.card ι`, then `Finset.univ.image C` is a `(q, M, L)`-Golay
complementary set. -/
theorem isQaryGolayComplementarySet_image_of_const_fiber {q M L : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Fin L → ℂ} {d : ℕ} (hd : 0 < d) (hM : d * M = Fintype.card ι)
    (hfiber : ∀ a ∈ Finset.univ.image C, (Finset.univ.filter fun γ ↦ C γ = a).card = d)
    (hC : IsQaryGolayComplementaryFamily q L C) :
    IsQaryGolayComplementarySet q M L (Finset.univ.image C) := by
  obtain ⟨hset, hcard⟩ := isGolayComplementarySet_image_of_const_fiber hd hfiber hC.2
  refine ⟨Nat.eq_of_mul_eq_mul_left hd (hcard.trans hM.symm), fun a ha ↦ ?_, hset⟩
  rcases Finset.mem_image.mp ha with ⟨γ, -, rfl⟩
  exact hC.1 γ

/-- Injective image descent for `q`-ary Golay complementary families: if `C : ι → Fin L → ℂ` is
injective and a `q`-ary Golay complementary family, then `Finset.univ.image C` is a
`(q, Fintype.card ι, L)`-Golay complementary set. -/
theorem isQaryGolayComplementarySet_image_of_injective {q L : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Fin L → ℂ} (hinj : Function.Injective C)
    (hC : IsQaryGolayComplementaryFamily q L C) :
    IsQaryGolayComplementarySet q (Fintype.card ι) L (Finset.univ.image C) :=
  ⟨Finset.card_image_of_injective Finset.univ hinj, fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨γ, -, rfl⟩
    exact hC.1 γ, isGolayComplementarySet_image_of_injective hinj hC.2⟩

/-- Two length-`L` complex sequences `a, b : Fin L → ℂ` form a *Golay complementary pair* (GCP) if
`aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0` for all `τ ≠ 0`. -/
def IsGolayComplementaryPair {L : ℕ} (a b : Fin L → ℂ) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0

/-- Definitional unfolding equation for `IsGolayComplementaryPair`. -/
theorem isGolayComplementaryPair_def {L : ℕ} (a b : Fin L → ℂ) :
    IsGolayComplementaryPair a b =
      ∀ τ : ℤ, τ ≠ 0 → aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0 := by
  rfl

/-- Logical characterization of `IsGolayComplementaryPair`. -/
@[grind =]
theorem isGolayComplementaryPair_iff {L : ℕ} {a b : Fin L → ℂ} :
    IsGolayComplementaryPair a b ↔
      ∀ τ : ℤ, τ ≠ 0 → aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0 :=
  Iff.rfl

/-- Positive-shift reduction for `IsGolayComplementaryPair`. -/
theorem isGolayComplementaryPair_iff_pos {L : ℕ} {a b : Fin L → ℂ} :
    IsGolayComplementaryPair a b ↔
      ∀ τ : ℕ, 0 < τ → τ < L → aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0 := by
  have h := sum_aperiodicAutoCorr_eq_zero_iff_pos (Finset.univ : Finset (Fin 2))
    (fun i ↦ if i = 0 then a else b)
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff] at h
  exact h

/-- A pair `(a, b)` is a Golay complementary pair if and only if the `Fin 2`-indexed family
`![a, b]` is a Golay complementary family. -/
theorem isGolayComplementaryFamily_fin_two {L : ℕ} (a b : Fin L → ℂ) :
    IsGolayComplementaryFamily ![a, b] ↔ IsGolayComplementaryPair a b := by
  simp only [IsGolayComplementaryFamily, IsGolayComplementaryPair, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Distinct members of a Golay complementary pair form a `2`-element Golay complementary set. -/
theorem IsGolayComplementaryPair.isGolayComplementarySet {L : ℕ} {a b : Fin L → ℂ}
    (hp : IsGolayComplementaryPair a b) (hab : a ≠ b) :
    IsGolayComplementarySet {a, b} := by
  intro τ hτ
  rw [Finset.sum_pair hab]
  exact hp τ hτ

end GolayComplementary

/-! ### Complex OFDM Envelopes and PMEPR Upper Bounds -/

section OFDMEnvelope

/-- Complex OFDM envelope
$S_{\mathbf{a}}(t) = \sum_{i=0}^{L-1} a_i \exp(2\pi i (f_0 + i\,\Delta f)\,t)$ at time `t : ℝ`
with carrier frequency `f₀ : ℝ` and subcarrier spacing `df : ℝ`. -/
noncomputable def ofdmEnvelope {L : ℕ} (f₀ df : ℝ) (a : Fin L → ℂ) (t : ℝ) : ℂ :=
  ∑ i : Fin L, a i * Complex.exp (2 * Real.pi * Complex.I * (f₀ + (i.val : ℝ) * df) * t)

/-- Function-level definitional equation for `ofdmEnvelope`. -/
theorem ofdmEnvelope_def {L : ℕ} (f₀ df : ℝ) (a : Fin L → ℂ) :
    ofdmEnvelope f₀ df a = fun t : ℝ ↦
      ∑ i : Fin L, a i * Complex.exp (2 * Real.pi * Complex.I * (f₀ + (i.val : ℝ) * df) * t) := by
  rfl

/-- Pointwise evaluation formula for `ofdmEnvelope`. -/
@[simp, grind =]
theorem ofdmEnvelope_apply {L : ℕ} (f₀ df : ℝ) (a : Fin L → ℂ) (t : ℝ) :
    ofdmEnvelope f₀ df a t =
      ∑ i : Fin L, a i * Complex.exp (2 * Real.pi * Complex.I * (f₀ + (i.val : ℝ) * df) * t) := by
  rfl

/-- Trigonometric-polynomial expansion of the squared modulus `‖ofdmEnvelope f₀ df a t‖ ^ 2`
in terms of the aperiodic autocorrelation `aperiodicAutoCorr a τ`. -/
theorem norm_sq_ofdmEnvelope_eq {L : ℕ} (f₀ df : ℝ) (a : Fin L → ℂ) (t : ℝ) :
    ((‖ofdmEnvelope f₀ df a t‖ ^ 2 : ℝ) : ℂ) =
      aperiodicAutoCorr a 0 +
        ∑ τ ∈ (Finset.Ioo (-(L : ℤ)) (L : ℤ)).erase 0,
          aperiodicAutoCorr a τ *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ)) := by
  have hnorm : ((‖ofdmEnvelope f₀ df a t‖ ^ 2 : ℝ) : ℂ) =
      ofdmEnvelope f₀ df a t * star (ofdmEnvelope f₀ df a t) := by
    rw [mul_star_eq_ofReal_norm_sq]
    push_cast
    rfl
  rw [hnorm, ofdmEnvelope_apply, star_sum, Finset.sum_mul]
  let E : Fin L → ℂ := fun i ↦
    Complex.exp (2 * Real.pi * Complex.I * (f₀ + (i.val : ℝ) * df) * t)
  have hexp_mul : ∀ u v : Fin L,
      E u * star (E v) =
        Complex.exp (-2 * Real.pi * Complex.I * (((v.val : ℤ) - (u.val : ℤ) : ℤ) : ℂ) *
          (df : ℂ) * (t : ℂ)) := by
    intro u v
    change Complex.exp _ * starRingEnd ℂ (Complex.exp _) = _
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hdouble :
      (∑ u : Fin L, a u * E u * ∑ v : Fin L, star (a v * E v)) =
      ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
        aperiodicAutoCorr a τ *
          Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ)) := by
    have h1 :
        (∑ u : Fin L, a u * E u * ∑ v : Fin L, star (a v * E v)) =
        ∑ u : Fin L, ∑ v : Fin L, (a u * star (a v)) *
          Complex.exp (-2 * Real.pi * Complex.I * (((v.val : ℤ) - (u.val : ℤ) : ℤ) : ℂ) *
            (df : ℂ) * (t : ℂ)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [star_mul', ← hexp_mul u v]
      ring
    have h2 :
        (∑ u : Fin L, ∑ v : Fin L, (a u * star (a v)) *
          Complex.exp (-2 * Real.pi * Complex.I * (((v.val : ℤ) - (u.val : ℤ) : ℤ) : ℂ) *
            (df : ℂ) * (t : ℂ))) =
        ∑ τ ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
          (∑ u : Fin L, ∑ v : Fin L,
            if (v.val : ℤ) - (u.val : ℤ) = τ then a u * star (a v) else 0) *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ)) := by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm (s := Finset.Ioo (-(L : ℤ)) (L : ℤ)) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.Ioo (-(L : ℤ)) (L : ℤ)) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hmem : (v.val : ℤ) - (u.val : ℤ) ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ) :=
        Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single ((v.val : ℤ) - (u.val : ℤ))
        (fun τ _ hne ↦ ite_eq_right fun h ↦ absurd h hne.symm)
        (fun hnot ↦ absurd hmem hnot), ite_eq_left rfl]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite]
  rw [hdouble]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hzero : aperiodicAutoCorr a 0 = 0 := by
      rw [aperiodicAutoCorr_zero]
      simp
    rw [hzero, zero_add]
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioo_self, Finset.erase_empty,
      Finset.sum_empty]
  · have hmem0 : (0 : ℤ) ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ) :=
      Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem0]
    simp

private lemma sum_norm_sq_ofdmEnvelope_eq_of_sum_autoCorr {L : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → Fin L → ℂ)
    (hca : ∀ x ∈ s, IsConstantUnitNorm (g x))
    (hsum : ∀ τ : ℤ, τ ≠ 0 → ∑ x ∈ s, aperiodicAutoCorr (g x) τ = 0)
    (f₀ df t : ℝ) :
    ∑ x ∈ s, ‖ofdmEnvelope f₀ df (g x) t‖ ^ 2 = (s.card : ℝ) * (L : ℝ) := by
  have hC : (∑ x ∈ s, ((‖ofdmEnvelope f₀ df (g x) t‖ ^ 2 : ℝ) : ℂ)) =
      (s.card : ℂ) * (L : ℂ) := by
    simp_rw [norm_sq_ofdmEnvelope_eq, Finset.sum_add_distrib]
    have hzero_lag : (∑ x ∈ s, aperiodicAutoCorr (g x) 0) = (s.card : ℂ) * (L : ℂ) := by
      have hterm : ∀ x ∈ s, aperiodicAutoCorr (g x) 0 = (L : ℂ) := fun x hx ↦
        (hca x hx).aperiodicAutoCorr_zero
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hnonzero_lag :
        (∑ x ∈ s, ∑ τ ∈ (Finset.Ioo (-(L : ℤ)) (L : ℤ)).erase 0,
          aperiodicAutoCorr (g x) τ *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      rw [← Finset.sum_mul, hsum τ (Finset.ne_of_mem_erase hτ), zero_mul]
    rw [hzero_lag, hnonzero_lag, add_zero]
  exact_mod_cast hC

/-- Total instantaneous OFDM envelope power across a constant-unit-norm Golay complementary set `C`
is identically `C.card * L`. -/
theorem sum_norm_sq_ofdmEnvelope_eq_of_isGolayComplementarySet {L : ℕ}
    {C : Finset (Fin L → ℂ)} (hca : ∀ a ∈ C, IsConstantUnitNorm a)
    (hC : IsGolayComplementarySet C) (f₀ df t : ℝ) :
    ∑ a ∈ C, ‖ofdmEnvelope f₀ df a t‖ ^ 2 = (C.card : ℝ) * (L : ℝ) :=
  sum_norm_sq_ofdmEnvelope_eq_of_sum_autoCorr C id hca hC f₀ df t

/-- Total instantaneous OFDM envelope power across a constant-unit-norm Golay complementary family
`C : ι → Fin L → ℂ` is identically `Fintype.card ι * L`. -/
theorem sum_norm_sq_ofdmEnvelope_eq_of_isGolayComplementaryFamily {L : ℕ}
    {ι : Type*} [Fintype ι] {C : ι → Fin L → ℂ}
    (hca : ∀ γ : ι, IsConstantUnitNorm (C γ))
    (hC : IsGolayComplementaryFamily C) (f₀ df t : ℝ) :
    ∑ γ : ι, ‖ofdmEnvelope f₀ df (C γ) t‖ ^ 2 = (Fintype.card ι : ℝ) * (L : ℝ) :=
  sum_norm_sq_ofdmEnvelope_eq_of_sum_autoCorr Finset.univ C (fun γ _ ↦ hca γ) hC f₀ df t

/-- Peak-to-mean envelope power ratio (PMEPR) of a sequence `a : Fin L → ℂ` with carrier frequency
`f₀ : ℝ` and subcarrier spacing `df : ℝ`. -/
noncomputable def pmepr {L : ℕ} (f₀ df : ℝ) (a : Fin L → ℂ) : ℝ :=
  sSup {x : ℝ | ∃ t : ℝ, 0 ≤ df * t ∧ df * t ≤ 1 ∧ x = ‖ofdmEnvelope f₀ df a t‖ ^ 2 / (L : ℝ)}

/-- Definitional unfolding equation for `pmepr`. -/
theorem pmepr_def {L : ℕ} (f₀ df : ℝ) (a : Fin L → ℂ) :
    pmepr f₀ df a =
      sSup {x : ℝ | ∃ t : ℝ, 0 ≤ df * t ∧ df * t ≤ 1 ∧
        x = ‖ofdmEnvelope f₀ df a t‖ ^ 2 / (L : ℝ)} := by
  rfl

private lemma pmepr_le_of_pointwise_bound {L : ℕ} (f₀ df : ℝ) (a : Fin L → ℂ) (B : ℝ)
    (hB : ∀ t : ℝ, ‖ofdmEnvelope f₀ df a t‖ ^ 2 / (L : ℝ) ≤ B) :
    pmepr f₀ df a ≤ B := by
  rw [pmepr_def]
  refine csSup_le ⟨‖ofdmEnvelope f₀ df a 0‖ ^ 2 / (L : ℝ), 0, by simp, by simp, rfl⟩ ?_
  rintro x ⟨t, _, _, rfl⟩
  exact hB t

/-- Davis--Jedwab PMEPR upper bound for Golay complementary sets: for `0 < L`, every member `a` of
a constant-unit-norm GCS `C` satisfies `pmepr f₀ df a ≤ C.card`. -/
theorem pmepr_le_of_isGolayComplementarySet {L : ℕ} (hL : 0 < L)
    {C : Finset (Fin L → ℂ)} (hca : ∀ b ∈ C, IsConstantUnitNorm b)
    (hC : IsGolayComplementarySet C) (f₀ df : ℝ) {a : Fin L → ℂ} (ha : a ∈ C) :
    pmepr f₀ df a ≤ (C.card : ℝ) := by
  refine pmepr_le_of_pointwise_bound f₀ df a (C.card : ℝ) fun t ↦ ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hL)]
  calc
    ‖ofdmEnvelope f₀ df a t‖ ^ 2 ≤ ∑ b ∈ C, ‖ofdmEnvelope f₀ df b t‖ ^ 2 :=
      Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖ofdmEnvelope f₀ df b t‖) ha
    _ = (C.card : ℝ) * (L : ℝ) :=
      sum_norm_sq_ofdmEnvelope_eq_of_isGolayComplementarySet hca hC f₀ df t

/-- Davis--Jedwab PMEPR upper bound for Golay complementary families: for `0 < L`, every member
`C γ` of a constant-unit-norm Golay complementary family `C : ι → Fin L → ℂ` satisfies
`pmepr f₀ df (C γ) ≤ Fintype.card ι`. -/
theorem pmepr_le_of_isGolayComplementaryFamily {L : ℕ} (hL : 0 < L)
    {ι : Type*} [Fintype ι] {C : ι → Fin L → ℂ}
    (hca : ∀ γ' : ι, IsConstantUnitNorm (C γ'))
    (hC : IsGolayComplementaryFamily C) (f₀ df : ℝ) (γ : ι) :
    pmepr f₀ df (C γ) ≤ (Fintype.card ι : ℝ) := by
  refine pmepr_le_of_pointwise_bound f₀ df (C γ) (Fintype.card ι : ℝ) fun t ↦ ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hL)]
  calc
    ‖ofdmEnvelope f₀ df (C γ) t‖ ^ 2 ≤ ∑ γ' : ι, ‖ofdmEnvelope f₀ df (C γ') t‖ ^ 2 :=
      Finset.single_le_sum (fun γ' _ ↦ sq_nonneg ‖ofdmEnvelope f₀ df (C γ') t‖)
        (Finset.mem_univ γ)
    _ = (Fintype.card ι : ℝ) * (L : ℝ) :=
      sum_norm_sq_ofdmEnvelope_eq_of_isGolayComplementaryFamily hca hC f₀ df t

/-- Davis--Jedwab PMEPR upper bound for `(q, M, L)`-Golay complementary sets: for `0 < L`, every
member `a` of a `(q, M, L)`-GCS satisfies `pmepr f₀ df a ≤ M`. -/
theorem pmepr_le_of_isQaryGolayComplementarySet {q M L : ℕ} (hL : 0 < L)
    {C : Finset (Fin L → ℂ)} (hC : IsQaryGolayComplementarySet q M L C)
    (f₀ df : ℝ) {a : Fin L → ℂ} (ha : a ∈ C) :
    pmepr f₀ df a ≤ (M : ℝ) := by
  rw [← hC.1]
  exact pmepr_le_of_isGolayComplementarySet hL (fun b hb ↦ hC.isConstantUnitNorm hb)
    hC.isGolayComplementarySet f₀ df ha

end OFDMEnvelope

/-! ### Concrete Length-`4` Binary Witnesses -/

section Witnesses

/-- First sequence `(1, 1, 1, -1)` of the standard length-`4` binary Golay complementary pair. -/
def golayPairFourA : Fin 4 → ℂ :=
  ![1, 1, 1, -1]

/-- Definitional unfolding equation for `golayPairFourA`. -/
theorem golayPairFourA_def : golayPairFourA = ![1, 1, 1, -1] := by
  rfl

/-- Pointwise evaluation formula for `golayPairFourA`. -/
@[simp, grind =]
theorem golayPairFourA_apply (i : Fin 4) : golayPairFourA i = ![1, 1, 1, -1] i := by
  rfl

/-- Second sequence `(1, 1, -1, 1)` of the standard length-`4` binary Golay complementary pair. -/
def golayPairFourB : Fin 4 → ℂ :=
  ![1, 1, -1, 1]

/-- Definitional unfolding equation for `golayPairFourB`. -/
theorem golayPairFourB_def : golayPairFourB = ![1, 1, -1, 1] := by
  rfl

/-- Pointwise evaluation formula for `golayPairFourB`. -/
@[simp, grind =]
theorem golayPairFourB_apply (i : Fin 4) : golayPairFourB i = ![1, 1, -1, 1] i := by
  rfl

/-- `golayPairFourA` is a binary (`2`-ary) phase sequence of length `4`. -/
theorem isQarySequence_golayPairFourA : IsQarySequence 2 4 golayPairFourA := by
  intro i
  have h0 : golayPairFourA 0 = phaseRoot 2 0 := by rw [phaseRoot_two_zero]; rfl
  have h1 : golayPairFourA 1 = phaseRoot 2 0 := by rw [phaseRoot_two_zero]; rfl
  have h2 : golayPairFourA 2 = phaseRoot 2 0 := by rw [phaseRoot_two_zero]; rfl
  have h3 : golayPairFourA 3 = phaseRoot 2 1 := by rw [phaseRoot_two_one]; rfl
  fin_cases i
  · exact ⟨0, h0⟩
  · exact ⟨0, h1⟩
  · exact ⟨0, h2⟩
  · exact ⟨1, h3⟩

/-- `golayPairFourB` is a binary (`2`-ary) phase sequence of length `4`. -/
theorem isQarySequence_golayPairFourB : IsQarySequence 2 4 golayPairFourB := by
  intro i
  have h0 : golayPairFourB 0 = phaseRoot 2 0 := by rw [phaseRoot_two_zero]; rfl
  have h1 : golayPairFourB 1 = phaseRoot 2 0 := by rw [phaseRoot_two_zero]; rfl
  have h2 : golayPairFourB 2 = phaseRoot 2 1 := by rw [phaseRoot_two_one]; rfl
  have h3 : golayPairFourB 3 = phaseRoot 2 0 := by rw [phaseRoot_two_zero]; rfl
  fin_cases i
  · exact ⟨0, h0⟩
  · exact ⟨0, h1⟩
  · exact ⟨1, h2⟩
  · exact ⟨0, h3⟩

private lemma golayPairFourA_ne_golayPairFourB : golayPairFourA ≠ golayPairFourB := by
  intro h
  have h2 := congr_fun h 2
  norm_num [golayPairFourA_apply, golayPairFourB_apply] at h2

/-- `(golayPairFourA, golayPairFourB)` is a Golay complementary pair of length `4`. -/
theorem isGolayComplementaryPair_golayPairFour :
    IsGolayComplementaryPair golayPairFourA golayPairFourB := by
  rw [isGolayComplementaryPair_iff_pos]
  intro τ _ hτ4
  interval_cases τ
  · have hA : aperiodicAutoCorr golayPairFourA (1 : ℕ) = 1 := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp [Fin.sum_univ_three]
    have hB : aperiodicAutoCorr golayPairFourB (1 : ℕ) = -1 := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp [Fin.sum_univ_three]
    rw [hA, hB, add_neg_cancel]
  · have hA : aperiodicAutoCorr golayPairFourA (2 : ℕ) = 0 := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp [Fin.sum_univ_two]
    have hB : aperiodicAutoCorr golayPairFourB (2 : ℕ) = 0 := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp [Fin.sum_univ_two]
    rw [hA, hB, add_zero]
  · have hA : aperiodicAutoCorr golayPairFourA (3 : ℕ) = -1 := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp
    have hB : aperiodicAutoCorr golayPairFourB (3 : ℕ) = 1 := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp
    rw [hA, hB, neg_add_cancel]

/-- `{golayPairFourA, golayPairFourB}` is a `(2, 2, 4)`-Golay complementary set. -/
theorem isQaryGolayComplementarySet_golayPairFour :
    IsQaryGolayComplementarySet 2 2 4 {golayPairFourA, golayPairFourB} := by
  refine ⟨Finset.card_pair golayPairFourA_ne_golayPairFourB, ?_,
    isGolayComplementaryPair_golayPairFour.isGolayComplementarySet golayPairFourA_ne_golayPairFourB⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact isQarySequence_golayPairFourA
  · rw [Finset.mem_singleton.mp ha']
    exact isQarySequence_golayPairFourB

/-- The length-`4` Golay sequence `golayPairFourA` has PMEPR at most `2` for every carrier
frequency `f₀` and subcarrier spacing `df`. -/
theorem pmepr_golayPairFourA_le (f₀ df : ℝ) :
    pmepr f₀ df golayPairFourA ≤ 2 := by
  have h := pmepr_le_of_isQaryGolayComplementarySet (by decide : 0 < 4)
    isQaryGolayComplementarySet_golayPairFour f₀ df (Finset.mem_insert_self _ _)
  simpa using h

/-- The length-`4` Golay sequence `golayPairFourB` has PMEPR at most `2` for every carrier
frequency `f₀` and subcarrier spacing `df`. -/
theorem pmepr_golayPairFourB_le (f₀ df : ℝ) :
    pmepr f₀ df golayPairFourB ≤ 2 := by
  have h := pmepr_le_of_isQaryGolayComplementarySet (by decide : 0 < 4)
    isQaryGolayComplementarySet_golayPairFour f₀ df
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simpa using h

/-- At lag `1`, the all-ones sequence `Function.const (Fin 4) (1 : ℂ)` has aperiodic
autocorrelation `3`. -/
theorem aperiodicAutoCorr_const_one_four_one :
    aperiodicAutoCorr (Function.const (Fin 4) (1 : ℂ)) 1 = 3 := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
  simp

/-- The all-ones sequence `Function.const (Fin 4) (1 : ℂ)` does not form a Golay complementary
pair with itself. -/
theorem not_isGolayComplementaryPair_const_one :
    ¬ IsGolayComplementaryPair
      (Function.const (Fin 4) (1 : ℂ)) (Function.const (Fin 4) (1 : ℂ)) := by
  intro h
  have h1 := h 1 (by decide)
  rw [aperiodicAutoCorr_const_one_four_one] at h1
  norm_num at h1

end Witnesses

end PaperLib.InformationTheory.GolayComplementary
