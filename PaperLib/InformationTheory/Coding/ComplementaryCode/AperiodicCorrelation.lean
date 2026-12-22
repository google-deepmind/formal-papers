module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Aperiodic Correlation, Z-Complementary Code Sets, and Envelope Power Bounds

On finite complex sequences $\mathbf{a}, \mathbf{b} \in \mathbb{C}^N$ (`Fin N → ℂ`) and complex
matrix codebooks $C_0, \dots, C_{K-1} \in \mathbb{C}^{M \times N}$ (`Matrix (Fin M) (Fin N) ℂ`),
aperiodic correlation sums vanish for all integer shifts $\lvert \tau \rvert \ge N$ and support
zero-correlation zones (ZCZ) either near zero lag (type-I ZCCS) or near the boundary shifts
$\lvert \tau \rvert \in (N - Z, N)$ (type-II ZCCS), specializing to Complete Complementary Codes
(CCC) when $K = M$ and $Z = N$.

## Main declarations

* `PaperLib.InformationTheory.aperiodicCrossCorr`, `PaperLib.InformationTheory.aperiodicAutoCorr`:
  aperiodic cross-correlation sum (ACCS) and aperiodic auto-correlation sum (AACS) on `Fin N → ℂ`.
* `PaperLib.InformationTheory.codeCrossCorr`, `PaperLib.InformationTheory.codeAutoCorr`: matrix
  ACCS and AACS on `Matrix (Fin M) (Fin N) ℂ`, with conjugate symmetry, zero-lag energy, row phase
  invariance, and row permutation invariance.
* `PaperLib.InformationTheory.IsTypeIZCCS`, `PaperLib.InformationTheory.IsTypeIIZCCS`,
  `PaperLib.InformationTheory.IsCompleteComplementaryCode`,
  `PaperLib.InformationTheory.isCompleteComplementaryCode_iff_isTypeIIZCCS`: type-I ZCCS, type-II
  ZCCS, and Complete Complementary Code predicates and their CCC equivalence.
* `PaperLib.InformationTheory.multicarrierSignal`, `PaperLib.InformationTheory.envelopePower`,
  `PaperLib.InformationTheory.sequenceEnergy`, `PaperLib.InformationTheory.pmepr`,
  `PaperLib.InformationTheory.IsGolayComplementarySet`: multi-carrier OFDM signal, instantaneous
  envelope power, peak-to-mean envelope power ratio (PMEPR), and Golay complementary sets (GCS).
* `PaperLib.InformationTheory.envelopePower_eq_sum_aperiodicAutoCorr`,
  `PaperLib.InformationTheory.pmepr_le_sum_norm_aperiodicAutoCorr`,
  `PaperLib.InformationTheory.pmepr_le_one_add_two_mul_sum_norm_aperiodicAutoCorr`,
  `PaperLib.InformationTheory.pmepr_le_card_of_mem_isGolayComplementarySet`: trigonometric
  polynomial expansion, Davis–Jedwab AACS PMEPR bound, and the GCS PMEPR upper bound
  $\mathrm{PMEPR} \le p$.

## References

* Rajen Kumar, Prashant Kumar Srivastava, Sudhan Majhi, *A Construction of Arbitrarily Large
  Type-II $Z$ Complementary Code Set*, arXiv:2305.01290 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Private Complex Norm and Exponential Helpers -/

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [mul_star_eq_ofReal_norm_sq, hz]
  simp

private lemma norm_exp_two_pi_mul_I (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma star_exp_two_pi_mul_I (x : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ)) := by
  change starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ))
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma exp_two_pi_mul_I_sub (j k : ℤ) (t : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (t : ℂ)) := by
  have h1 : 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
      2 * Real.pi * Complex.I * (((k : ℝ) * t : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 : 2 * Real.pi * Complex.I * (((-(k : ℝ) * t : ℝ)) : ℂ) =
      2 * Real.pi * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (t : ℂ) := by
    push_cast
    ring
  rw [h1, star_exp_two_pi_mul_I]
  have h3 : -((k : ℝ) * t) = -(k : ℝ) * t := by ring
  rw [h3, h2, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end PrivateHelpers

/-! ### Aperiodic Correlation of Sequences and Matrix Codes -/

section AperiodicCorrelation

/-- Aperiodic cross-correlation sum (ACCS) $\mathcal{C}_{\mathbf{a}, \mathbf{b}}(\tau)$ of two
length-$N$ complex sequences $\mathbf{a}, \mathbf{b} \in \mathbb{C}^N$ at integer shift
$\tau \in \mathbb{Z}$. -/
def aperiodicCrossCorr {N : ℕ} (a b : Fin N → ℂ) (τ : ℤ) : ℂ :=
  if 0 ≤ τ then
    ∑ i : Fin N,
      if h : i.val + τ.natAbs < N then a ⟨i.val + τ.natAbs, h⟩ * star (b i) else 0
  else
    ∑ i : Fin N,
      if h : i.val + τ.natAbs < N then a i * star (b ⟨i.val + τ.natAbs, h⟩) else 0

/-- Definitional formula for `PaperLib.InformationTheory.aperiodicCrossCorr`. -/
theorem aperiodicCrossCorr_def {N : ℕ} (a b : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a b τ =
      if 0 ≤ τ then
        ∑ i : Fin N,
          if h : i.val + τ.natAbs < N then a ⟨i.val + τ.natAbs, h⟩ * star (b i) else 0
      else
        ∑ i : Fin N,
          if h : i.val + τ.natAbs < N then a i * star (b ⟨i.val + τ.natAbs, h⟩) else 0 := by
  rw [aperiodicCrossCorr]

/-- Evaluation of `PaperLib.InformationTheory.aperiodicCrossCorr` at non-negative shift
$\tau \ge 0$. -/
theorem aperiodicCrossCorr_of_nonneg {N : ℕ} (a b : Fin N → ℂ) {τ : ℤ} (hτ : 0 ≤ τ) :
    aperiodicCrossCorr a b τ =
      ∑ i : Fin N,
        if h : i.val + τ.natAbs < N then a ⟨i.val + τ.natAbs, h⟩ * star (b i) else 0 :=
  ite_eq_left hτ

/-- Evaluation of `PaperLib.InformationTheory.aperiodicCrossCorr` at negative shift $\tau < 0$. -/
theorem aperiodicCrossCorr_of_neg {N : ℕ} (a b : Fin N → ℂ) {τ : ℤ} (hτ : τ < 0) :
    aperiodicCrossCorr a b τ =
      ∑ i : Fin N,
        if h : i.val + τ.natAbs < N then a i * star (b ⟨i.val + τ.natAbs, h⟩) else 0 :=
  ite_eq_right (not_le.mpr hτ)

/-- Representation of `PaperLib.InformationTheory.aperiodicCrossCorr` as a sum over all index pairs
$(j, k) \in \{0, \dots, N - 1\}^2$ satisfying $j - k = \tau$. -/
theorem aperiodicCrossCorr_eq_sum_diffPairs {N : ℕ} (a b : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a b τ =
      ∑ jk ∈ Finset.univ.filter (fun jk : Fin N × Fin N ↦ (jk.1 : ℤ) - (jk.2 : ℤ) = τ),
        a jk.1 * star (b jk.2) := by
  have hprod :
      (∑ jk ∈ Finset.univ.filter (fun jk : Fin N × Fin N ↦ (jk.1 : ℤ) - (jk.2 : ℤ) = τ),
        a jk.1 * star (b jk.2)) =
      ∑ j : Fin N, ∑ k : Fin N,
        if (j : ℤ) - (k : ℤ) = τ then a j * star (b k) else 0 := by
    rw [Finset.sum_filter]
    exact Fintype.sum_prod_type
      (fun jk : Fin N × Fin N ↦ if (jk.1 : ℤ) - (jk.2 : ℤ) = τ then a jk.1 * star (b jk.2) else 0)
  rw [hprod]
  by_cases hτ : 0 ≤ τ
  · rw [aperiodicCrossCorr_of_nonneg a b hτ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val + τ.natAbs < N
    · rw [dite_eq_left hk]
      have hterm : ∀ j : Fin N,
          (if (j : ℤ) - (k : ℤ) = τ then a j * star (b k) else 0) =
          if j = ⟨k.val + τ.natAbs, hk⟩ then a ⟨k.val + τ.natAbs, hk⟩ * star (b k) else 0 := by
        intro j
        by_cases hj : j = ⟨k.val + τ.natAbs, hk⟩
        · subst hj
          have heq : ((⟨k.val + τ.natAbs, hk⟩ : Fin N) : ℤ) - (k : ℤ) = τ := by
            simp only
            omega
          rw [ite_eq_left heq, ite_eq_left rfl]
        · have hne : (j : ℤ) - (k : ℤ) ≠ τ := by
            intro heq
            apply hj
            ext
            simp only
            omega
          rw [ite_eq_right hne, ite_eq_right hj]
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _)]
    · rw [dite_eq_right hk]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j.val < N := j.isLt
      exact ite_eq_right (fun heq ↦ by omega)
  · have hτlt : τ < 0 := lt_of_not_ge hτ
    rw [aperiodicCrossCorr_of_neg a b hτlt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val + τ.natAbs < N
    · rw [dite_eq_left hj]
      have hterm : ∀ k : Fin N,
          (if (j : ℤ) - (k : ℤ) = τ then a j * star (b k) else 0) =
          if k = ⟨j.val + τ.natAbs, hj⟩ then a j * star (b ⟨j.val + τ.natAbs, hj⟩) else 0 := by
        intro k
        by_cases hk : k = ⟨j.val + τ.natAbs, hj⟩
        · subst hk
          have heq : (j : ℤ) - ((⟨j.val + τ.natAbs, hj⟩ : Fin N) : ℤ) = τ := by
            simp only
            omega
          rw [ite_eq_left heq, ite_eq_left rfl]
        · have hne : (j : ℤ) - (k : ℤ) ≠ τ := by
            intro heq
            apply hk
            ext
            simp only
            omega
          rw [ite_eq_right hne, ite_eq_right hk]
      rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _)]
    · rw [dite_eq_right hj]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : k.val < N := k.isLt
      exact ite_eq_right (fun heq ↦ by omega)

/-- Vanishing of `PaperLib.InformationTheory.aperiodicCrossCorr` outside
$\lvert \tau \rvert < N$. -/
theorem aperiodicCrossCorr_eq_zero_of_le {N : ℕ} (a b : Fin N → ℂ) {τ : ℤ}
    (hτ : (N : ℤ) ≤ |τ|) : aperiodicCrossCorr a b τ = 0 := by
  rw [aperiodicCrossCorr_eq_sum_diffPairs]
  refine Finset.sum_eq_zero fun jk hjk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjk
  exfalso
  have hj : jk.1.val < N := jk.1.isLt
  have hk : jk.2.val < N := jk.2.isLt
  rcases le_abs'.mp hτ with hpos | hneg <;> omega

/-- Conjugate reflection symmetry $\mathcal{C}_{\mathbf{a}, \mathbf{b}}(-\tau) =
\overline{\mathcal{C}_{\mathbf{b}, \mathbf{a}}(\tau)}$. -/
theorem aperiodicCrossCorr_neg {N : ℕ} (a b : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr a b (-τ) = star (aperiodicCrossCorr b a τ) := by
  rw [aperiodicCrossCorr_eq_sum_diffPairs, aperiodicCrossCorr_eq_sum_diffPairs]
  change _ = starRingEnd ℂ _
  rw [map_sum]
  refine Finset.sum_bij
    (fun (jk : Fin N × Fin N) _ ↦ (jk.2, jk.1))
    (fun jk hjk ↦ ?_)
    (fun jk₁ _ jk₂ _ heq ↦ ?_)
    (fun jk hjk ↦ ?_)
    (fun jk _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjk ⊢
    omega
  · ext
    · exact congrArg (Fin.val ∘ Prod.snd) heq
    · exact congrArg (Fin.val ∘ Prod.fst) heq
  · refine ⟨(jk.2, jk.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjk ⊢
    omega
  · change a jk.1 * starRingEnd ℂ (b jk.2) =
      starRingEnd ℂ (b jk.2 * starRingEnd ℂ (a jk.1))
    rw [map_mul, Complex.conj_conj, mul_comm]

/-- Aperiodic cross-correlation at zero shift $\tau = 0$ is the standard $\ell^2$ inner product
$\sum_{i = 0}^{N - 1} a_i \overline{b_i}$. -/
@[simp, grind =]
theorem aperiodicCrossCorr_zero {N : ℕ} (a b : Fin N → ℂ) :
    aperiodicCrossCorr a b 0 = ∑ i : Fin N, a i * star (b i) := by
  rw [aperiodicCrossCorr_of_nonneg a b (le_refl 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Int.natAbs_zero, add_zero, i.isLt, ↓reduceDIte, Fin.eta]

/-- Aperiodic auto-correlation sum (AACS) $\mathcal{C}_{\mathbf{a}}(\tau) :=
\mathcal{C}_{\mathbf{a}, \mathbf{a}}(\tau)$ of a complex sequence $\mathbf{a} \in \mathbb{C}^N$. -/
def aperiodicAutoCorr {N : ℕ} (a : Fin N → ℂ) (τ : ℤ) : ℂ :=
  aperiodicCrossCorr a a τ

/-- Definitional formula for `PaperLib.InformationTheory.aperiodicAutoCorr`. -/
theorem aperiodicAutoCorr_def {N : ℕ} (a : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr a τ = aperiodicCrossCorr a a τ := by
  rw [aperiodicAutoCorr]

/-- Reduction of `PaperLib.InformationTheory.aperiodicAutoCorr` to
`PaperLib.InformationTheory.aperiodicCrossCorr`. -/
@[simp, grind =]
theorem aperiodicAutoCorr_apply {N : ℕ} (a : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr a τ = aperiodicCrossCorr a a τ := by
  rw [aperiodicAutoCorr]

/-- Conjugate reflection symmetry $\mathcal{C}_{\mathbf{a}}(-\tau) =
\overline{\mathcal{C}_{\mathbf{a}}(\tau)}$. -/
theorem aperiodicAutoCorr_neg {N : ℕ} (a : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr a (-τ) = star (aperiodicAutoCorr a τ) :=
  aperiodicCrossCorr_neg a a τ

/-- Zero-lag AACS equals the total $\ell^2$ sequence energy
$\sum_{i = 0}^{N - 1} \lvert a_i \rvert^2$. -/
theorem aperiodicAutoCorr_zero {N : ℕ} (a : Fin N → ℂ) :
    aperiodicAutoCorr a 0 = ∑ i : Fin N, ((‖a i‖ : ℝ) : ℂ) ^ 2 := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_zero]
  refine Finset.sum_congr rfl fun i _ ↦ mul_star_eq_ofReal_norm_sq (a i)

/-- Zero-lag AACS of a unimodular sequence of length $N$ equals $N$. -/
theorem aperiodicAutoCorr_zero_of_norm_eq_one {N : ℕ} {a : Fin N → ℂ}
    (ha : ∀ i : Fin N, ‖a i‖ = 1) : aperiodicAutoCorr a 0 = (N : ℂ) := by
  rw [aperiodicAutoCorr_zero]
  simp [ha]

/-- Matrix aperiodic cross-correlation sum (ACCS)
$\mathcal{C}(C_1, C_2)(\tau) := \sum_{\nu = 0}^{M - 1} \mathcal{C}_{(C_1)_\nu, (C_2)_\nu}(\tau)$
for two $M \times N$ complex matrices $C_1, C_2$. -/
def codeCrossCorr {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) : ℂ :=
  ∑ ν : Fin M, aperiodicCrossCorr (C₁ ν) (C₂ ν) τ

/-- Definitional formula for `PaperLib.InformationTheory.codeCrossCorr`. -/
theorem codeCrossCorr_def {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    codeCrossCorr C₁ C₂ τ = ∑ ν : Fin M, aperiodicCrossCorr (C₁ ν) (C₂ ν) τ := by
  rw [codeCrossCorr]

/-- Evaluation of `PaperLib.InformationTheory.codeCrossCorr` as a sum over row sequences. -/
@[simp, grind =]
theorem codeCrossCorr_apply {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    codeCrossCorr C₁ C₂ τ = ∑ ν : Fin M, aperiodicCrossCorr (C₁ ν) (C₂ ν) τ := by
  rw [codeCrossCorr]

/-- Matrix aperiodic auto-correlation sum (AACS) $\mathcal{C}(C)(\tau) := \mathcal{C}(C, C)(\tau)$
for an $M \times N$ complex matrix $C$. -/
def codeAutoCorr {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) : ℂ :=
  codeCrossCorr C C τ

/-- Definitional formula for `PaperLib.InformationTheory.codeAutoCorr`. -/
theorem codeAutoCorr_def {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    codeAutoCorr C τ = codeCrossCorr C C τ := by
  rw [codeAutoCorr]

/-- Reduction of `PaperLib.InformationTheory.codeAutoCorr` to
`PaperLib.InformationTheory.codeCrossCorr`. -/
@[simp, grind =]
theorem codeAutoCorr_apply {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    codeAutoCorr C τ = codeCrossCorr C C τ := by
  rw [codeAutoCorr]

/-- Vanishing of `PaperLib.InformationTheory.codeCrossCorr` outside $\lvert \tau \rvert < N$. -/
theorem codeCrossCorr_eq_zero_of_le {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) {τ : ℤ}
    (hτ : (N : ℤ) ≤ |τ|) : codeCrossCorr C₁ C₂ τ = 0 := by
  rw [codeCrossCorr_apply]
  exact Finset.sum_eq_zero fun ν _ ↦ aperiodicCrossCorr_eq_zero_of_le (C₁ ν) (C₂ ν) hτ

/-- Conjugate reflection symmetry $\mathcal{C}(C_1, C_2)(-\tau) =
\overline{\mathcal{C}(C_2, C_1)(\tau)}$. -/
theorem codeCrossCorr_neg {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    codeCrossCorr C₁ C₂ (-τ) = star (codeCrossCorr C₂ C₁ τ) := by
  simp only [codeCrossCorr_apply, aperiodicCrossCorr_neg]
  change _ = starRingEnd ℂ _
  rw [map_sum]
  rfl

/-- Conjugate reflection symmetry $\mathcal{C}(C)(-\tau) = \overline{\mathcal{C}(C)(\tau)}$. -/
theorem codeAutoCorr_neg {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    codeAutoCorr C (-τ) = star (codeAutoCorr C τ) :=
  codeCrossCorr_neg C C τ

/-- Zero-lag matrix AACS equals the Frobenius energy
$\sum_{\nu = 0}^{M - 1} \sum_{i = 0}^{N - 1} \lvert C_{\nu, i} \rvert^2$. -/
theorem codeAutoCorr_zero {M N : ℕ} (C : Matrix (Fin M) (Fin N) ℂ) :
    codeAutoCorr C 0 = ∑ ν : Fin M, ∑ i : Fin N, ((‖C ν i‖ : ℝ) : ℂ) ^ 2 := by
  rw [codeAutoCorr_apply, codeCrossCorr_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ aperiodicAutoCorr_zero (C ν)

/-- Zero-lag matrix AACS of a unimodular $M \times N$ code matrix equals $N M$. -/
theorem codeAutoCorr_zero_of_norm_eq_one {M N : ℕ} {C : Matrix (Fin M) (Fin N) ℂ}
    (hC : ∀ (ν : Fin M) (i : Fin N), ‖C ν i‖ = 1) :
    codeAutoCorr C 0 = (N : ℂ) * (M : ℂ) := by
  rw [codeAutoCorr_apply, codeCrossCorr_apply]
  have hrow : ∀ ν : Fin M, aperiodicCrossCorr (C ν) (C ν) 0 = (N : ℂ) :=
    fun ν ↦ aperiodicAutoCorr_zero_of_norm_eq_one (hC ν)
  simp [hrow, mul_comm]

/-- Multiplying each row $\nu$ of both $C_1$ and $C_2$ by a unimodular scalar $u_\nu$ preserves
`PaperLib.InformationTheory.codeCrossCorr` at every shift $\tau \in \mathbb{Z}$. -/
theorem codeCrossCorr_mul_rowPhase {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ)
    {u : Fin M → ℂ} (hu : ∀ ν : Fin M, ‖u ν‖ = 1) (τ : ℤ) :
    codeCrossCorr (Matrix.of fun ν i ↦ u ν * C₁ ν i)
      (Matrix.of fun ν i ↦ u ν * C₂ ν i) τ = codeCrossCorr C₁ C₂ τ := by
  simp only [codeCrossCorr_apply, aperiodicCrossCorr_eq_sum_diffPairs, Matrix.of_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun jk _ ↦ ?_
  have h1 : u ν * C₁ ν jk.1 * star (u ν * C₂ ν jk.2) =
      (u ν * star (u ν)) * (C₁ ν jk.1 * star (C₂ ν jk.2)) := by
    rw [star_mul]
    ring
  rw [h1, mul_star_eq_one_of_norm_eq_one (hu ν), one_mul]

/-- Permuting rows of both $C_1$ and $C_2$ by $\sigma \in S_M$ preserves
`PaperLib.InformationTheory.codeCrossCorr` at every shift $\tau \in \mathbb{Z}$. -/
theorem codeCrossCorr_reindex_row {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin M)) (τ : ℤ) :
    codeCrossCorr (Matrix.of fun ν i ↦ C₁ (σ ν) i)
      (Matrix.of fun ν i ↦ C₂ (σ ν) i) τ = codeCrossCorr C₁ C₂ τ := by
  simp only [codeCrossCorr_apply]
  exact Fintype.sum_equiv σ
    (fun ν ↦ aperiodicCrossCorr ((Matrix.of fun r c ↦ C₁ (σ r) c) ν)
      ((Matrix.of fun r c ↦ C₂ (σ r) c) ν) τ)
    (fun ν ↦ aperiodicCrossCorr (C₁ ν) (C₂ ν) τ)
    (fun ν ↦ by rfl)

end AperiodicCorrelation

/-! ### Type-I ZCCS, Type-II ZCCS, and Complete Complementary Codes -/

section ZCCSAndCCC

/-- A family $\mathbf{C} = \{C_0, \dots, C_{K-1}\}$ of $K$ complex $M \times N$ matrices is a
type-I $(K, M, Z, N)$-ZCCS if $\mathcal{C}(C_s, C_t)(0) = N M \cdot \delta_{s, t}$ and
$\mathcal{C}(C_s, C_t)(\tau) = 0$ for all $1 \le \lvert \tau \rvert < Z$. -/
def IsTypeIZCCS (K M Z N : ℕ) (C : Fin K → Matrix (Fin M) (Fin N) ℂ) : Prop :=
  (∀ s t : Fin K, codeCrossCorr (C s) (C t) 0 = if s = t then (N : ℂ) * (M : ℂ) else 0) ∧
    (∀ (s t : Fin K) (τ : ℤ), 1 ≤ |τ| → |τ| < (Z : ℤ) → codeCrossCorr (C s) (C t) τ = 0)

/-- Definitional characterization of `PaperLib.InformationTheory.IsTypeIZCCS`. -/
theorem isTypeIZCCS_def (K M Z N : ℕ) (C : Fin K → Matrix (Fin M) (Fin N) ℂ) :
    IsTypeIZCCS K M Z N C ↔
      (∀ s t : Fin K, codeCrossCorr (C s) (C t) 0 = if s = t then (N : ℂ) * (M : ℂ) else 0) ∧
        (∀ (s t : Fin K) (τ : ℤ),
          1 ≤ |τ| → |τ| < (Z : ℤ) → codeCrossCorr (C s) (C t) τ = 0) :=
  Iff.rfl

/-- A family $\mathbf{C} = \{C_0, \dots, C_{K-1}\}$ of $K$ complex $M \times N$ matrices is a
type-II $(K, M, Z, N)$-ZCCS if $\mathcal{C}(C_s, C_t)(0) = N M \cdot \delta_{s, t}$ and
$\mathcal{C}(C_s, C_t)(\tau) = 0$ for all $N - Z < \lvert \tau \rvert < N$. -/
def IsTypeIIZCCS (K M Z N : ℕ) (C : Fin K → Matrix (Fin M) (Fin N) ℂ) : Prop :=
  (∀ s t : Fin K, codeCrossCorr (C s) (C t) 0 = if s = t then (N : ℂ) * (M : ℂ) else 0) ∧
    (∀ (s t : Fin K) (τ : ℤ),
      (N : ℤ) - (Z : ℤ) < |τ| → |τ| < (N : ℤ) → codeCrossCorr (C s) (C t) τ = 0)

/-- Definitional characterization of `PaperLib.InformationTheory.IsTypeIIZCCS`. -/
theorem isTypeIIZCCS_def (K M Z N : ℕ) (C : Fin K → Matrix (Fin M) (Fin N) ℂ) :
    IsTypeIIZCCS K M Z N C ↔
      (∀ s t : Fin K, codeCrossCorr (C s) (C t) 0 = if s = t then (N : ℂ) * (M : ℂ) else 0) ∧
        (∀ (s t : Fin K) (τ : ℤ),
          (N : ℤ) - (Z : ℤ) < |τ| → |τ| < (N : ℤ) → codeCrossCorr (C s) (C t) τ = 0) :=
  Iff.rfl

/-- Reduction of `PaperLib.InformationTheory.IsTypeIIZCCS` ZCZ vanishing to strictly positive shifts
$0 < \tau < N$ via conjugate reflection symmetry when $Z \le N$. -/
theorem isTypeIIZCCS_of_pos {K M Z N : ℕ} (hZN : Z ≤ N)
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ}
    (hzero : ∀ s t : Fin K,
      codeCrossCorr (C s) (C t) 0 = if s = t then (N : ℂ) * (M : ℂ) else 0)
    (hpos : ∀ (s t : Fin K) (τ : ℤ),
      0 < τ → (N : ℤ) - (Z : ℤ) < τ → τ < (N : ℤ) → codeCrossCorr (C s) (C t) τ = 0) :
    IsTypeIIZCCS K M Z N C := by
  refine ⟨hzero, fun s t τ hlow hhigh ↦ ?_⟩
  rcases lt_trichotomy τ 0 with hneg | rfl | hgt
  · have hposTau : 0 < -τ := neg_pos.mpr hneg
    have habs : |τ| = -τ := abs_of_neg hneg
    rw [habs] at hlow hhigh
    have hnegCorr := hpos t s (-τ) hposTau hlow hhigh
    have hsym : codeCrossCorr (C s) (C t) τ = star (codeCrossCorr (C t) (C s) (-τ)) := by
      have h := codeCrossCorr_neg (C s) (C t) (-τ)
      rw [neg_neg] at h
      exact h
    rw [hsym, hnegCorr, star_zero]
  · exfalso
    simp only [abs_zero] at hlow
    omega
  · have habs : |τ| = τ := abs_of_pos hgt
    rw [habs] at hlow hhigh
    exact hpos s t τ hgt hlow hhigh

/-- Congruence transfer of `PaperLib.InformationTheory.IsTypeIIZCCS` across equal dimensions and
entrywise-equal code families. -/
theorem isTypeIIZCCS_congr {K K' M M' Z Z' N N' : ℕ}
    (hK : K = K') (hM : M = M') (hZ : Z = Z') (hN : N = N')
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {C' : Fin K' → Matrix (Fin M') (Fin N') ℂ}
    (hC : ∀ (s : Fin K) (ν : Fin M) (i : Fin N),
      C s ν i = C' ⟨s.val, hK ▸ s.isLt⟩ ⟨ν.val, hM ▸ ν.isLt⟩ ⟨i.val, hN ▸ i.isLt⟩) :
    IsTypeIIZCCS K M Z N C ↔ IsTypeIIZCCS K' M' Z' N' C' := by
  subst hK hM hZ hN
  have hmat : C = C' := by
    ext s ν i
    exact hC s ν i
  rw [hmat]

/-- A family $\mathbf{C} = \{C_0, \dots, C_{K-1}\}$ of $K$ complex $M \times N$ matrices is a
$(K, M, N)$-Complete Complementary Code (CCC) if $K = M$ and $\mathcal{C}(C_s, C_t)(\tau)$ equals
$N K$ when $s = t$ and $\tau = 0$, and $0$ for all other $(s, t, \tau)$. -/
def IsCompleteComplementaryCode (K M N : ℕ) (C : Fin K → Matrix (Fin M) (Fin N) ℂ) : Prop :=
  K = M ∧ ∀ (s t : Fin K) (τ : ℤ),
    codeCrossCorr (C s) (C t) τ = if s = t ∧ τ = 0 then (N : ℂ) * (K : ℂ) else 0

/-- Definitional characterization of `PaperLib.InformationTheory.IsCompleteComplementaryCode`. -/
theorem isCompleteComplementaryCode_def (K M N : ℕ) (C : Fin K → Matrix (Fin M) (Fin N) ℂ) :
    IsCompleteComplementaryCode K M N C ↔
      K = M ∧ ∀ (s t : Fin K) (τ : ℤ),
        codeCrossCorr (C s) (C t) τ = if s = t ∧ τ = 0 then (N : ℂ) * (K : ℂ) else 0 :=
  Iff.rfl

/-- A $(K, K, N)$-Complete Complementary Code is equivalent to a type-II $(K, K, N, N)$-ZCCS. -/
theorem isCompleteComplementaryCode_iff_isTypeIIZCCS (K N : ℕ)
    (C : Fin K → Matrix (Fin K) (Fin N) ℂ) :
    IsCompleteComplementaryCode K K N C ↔ IsTypeIIZCCS K K N N C := by
  rw [isCompleteComplementaryCode_def, isTypeIIZCCS_def]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨fun s t ↦ ?_, fun s t τ hlow _ ↦ ?_⟩
    · simpa using h s t 0
    · have hne : ¬ (s = t ∧ τ = 0) := by
        rintro ⟨_, rfl⟩
        simp at hlow
      rw [h s t τ, ite_eq_right hne]
  · rintro ⟨hzero, hzcz⟩
    refine ⟨rfl, fun s t τ ↦ ?_⟩
    by_cases hτ0 : τ = 0
    · subst hτ0
      simpa using hzero s t
    · have hne : ¬ (s = t ∧ τ = 0) := fun h ↦ hτ0 h.2
      rw [ite_eq_right hne]
      by_cases hlt : |τ| < (N : ℤ)
      · have habs : 0 < |τ| := abs_pos.mpr hτ0
        exact hzcz s t τ (by omega) hlt
      · exact codeCrossCorr_eq_zero_of_le (C s) (C t) (not_lt.mp hlt)

/-- Congruence transfer of `PaperLib.InformationTheory.IsCompleteComplementaryCode` across equal
dimensions and entrywise-equal code families. -/
theorem isCompleteComplementaryCode_congr {K K' M M' N N' : ℕ}
    (hK : K = K') (hM : M = M') (hN : N = N')
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {C' : Fin K' → Matrix (Fin M') (Fin N') ℂ}
    (hC : ∀ (s : Fin K) (ν : Fin M) (i : Fin N),
      C s ν i = C' ⟨s.val, hK ▸ s.isLt⟩ ⟨ν.val, hM ▸ ν.isLt⟩ ⟨i.val, hN ▸ i.isLt⟩) :
    IsCompleteComplementaryCode K M N C ↔ IsCompleteComplementaryCode K' M' N' C' := by
  subst hK hM hN
  have hmat : C = C' := by
    ext s ν i
    exact hC s ν i
  rw [hmat]

end ZCCSAndCCC

/-! ### Multi-Carrier Signal, PMEPR, and Golay Complementary Sets -/

section MulticarrierAndPMEPR

/-- Normalized multi-carrier OFDM time-domain signal
$s_{\mathbf{a}}(t) := \sum_{j = 0}^{M - 1} a_j e^{2\pi i j t}$ of $\mathbf{a} \in \mathbb{C}^M$. -/
noncomputable def multicarrierSignal {M : ℕ} (a : Fin M → ℂ) (t : ℝ) : ℂ :=
  ∑ j : Fin M, a j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))

/-- Definitional formula for `PaperLib.InformationTheory.multicarrierSignal`. -/
theorem multicarrierSignal_def {M : ℕ} (a : Fin M → ℂ) (t : ℝ) :
    multicarrierSignal a t =
      ∑ j : Fin M, a j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ)) := by
  rw [multicarrierSignal]

/-- Evaluation of `PaperLib.InformationTheory.multicarrierSignal`. -/
@[simp, grind =]
theorem multicarrierSignal_apply {M : ℕ} (a : Fin M → ℂ) (t : ℝ) :
    multicarrierSignal a t =
      ∑ j : Fin M, a j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ)) := by
  rw [multicarrierSignal]

/-- Instantaneous envelope power $P_{\mathbf{a}}(t) := \lvert s_{\mathbf{a}}(t) \rvert^2$ of
$\mathbf{a} \in \mathbb{C}^M$. -/
noncomputable def envelopePower {M : ℕ} (a : Fin M → ℂ) (t : ℝ) : ℝ :=
  Complex.normSq (multicarrierSignal a t)

/-- Definitional formula for `PaperLib.InformationTheory.envelopePower`. -/
theorem envelopePower_def {M : ℕ} (a : Fin M → ℂ) (t : ℝ) :
    envelopePower a t = Complex.normSq (multicarrierSignal a t) := by
  rw [envelopePower]

/-- Expression of `PaperLib.InformationTheory.envelopePower` as `‖multicarrierSignal a t‖ ^ 2`. -/
theorem envelopePower_eq_norm_sq {M : ℕ} (a : Fin M → ℂ) (t : ℝ) :
    envelopePower a t = ‖multicarrierSignal a t‖ ^ 2 := by
  rw [envelopePower_def, Complex.normSq_eq_norm_sq]

/-- Non-negativity of `PaperLib.InformationTheory.envelopePower`. -/
theorem envelopePower_nonneg {M : ℕ} (a : Fin M → ℂ) (t : ℝ) :
    0 ≤ envelopePower a t := by
  rw [envelopePower_eq_norm_sq]
  exact sq_nonneg _

/-- Unit-periodicity $P_{\mathbf{a}}(t + 1) = P_{\mathbf{a}}(t)$ of the instantaneous envelope
power. -/
theorem envelopePower_add_one {M : ℕ} (a : Fin M → ℂ) (t : ℝ) :
    envelopePower a (t + 1) = envelopePower a t := by
  rw [envelopePower_def, envelopePower_def]
  congr 1
  simp only [multicarrierSignal_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have harg : 2 * Real.pi * Complex.I * (j : ℂ) * ((t + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) + (j : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Integer-shift invariance $P_{\mathbf{a}}(t + n) = P_{\mathbf{a}}(t)$ for $n \in \mathbb{Z}$. -/
theorem envelopePower_add_intCast {M : ℕ} (a : Fin M → ℂ) (t : ℝ) (n : ℤ) :
    envelopePower a (t + (n : ℝ)) = envelopePower a t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : t + (((k : ℤ) + 1 : ℤ) : ℝ) = (t + ((k : ℤ) : ℝ)) + 1 := by
      push_cast
      ring
    rw [h, envelopePower_add_one, ih]
  | pred k ih =>
    have h : t + ((- (k : ℤ) : ℤ) : ℝ) = (t + ((-(k : ℤ) - 1 : ℤ) : ℝ)) + 1 := by
      push_cast
      ring
    rw [← ih, h, envelopePower_add_one]

/-- Total $\ell^2$ sequence energy $E(\mathbf{a}) := \sum_{j = 0}^{M - 1} \lvert a_j \rvert^2$. -/
noncomputable def sequenceEnergy {M : ℕ} (a : Fin M → ℂ) : ℝ :=
  ∑ j : Fin M, ‖a j‖ ^ 2

/-- Definitional formula for `PaperLib.InformationTheory.sequenceEnergy`. -/
theorem sequenceEnergy_def {M : ℕ} (a : Fin M → ℂ) :
    sequenceEnergy a = ∑ j : Fin M, ‖a j‖ ^ 2 := by
  rw [sequenceEnergy]

/-- Total $\ell^2$ energy of a length-$M$ unimodular sequence equals $M$. -/
theorem sequenceEnergy_eq_of_norm_eq_one {M : ℕ} {a : Fin M → ℂ} (ha : ∀ j : Fin M, ‖a j‖ = 1) :
    sequenceEnergy a = (M : ℝ) := by
  rw [sequenceEnergy_def]
  simp [ha]

/-- Peak-to-mean envelope power ratio $\mathrm{PMEPR}(\mathbf{a}) :=
E(\mathbf{a})^{-1} \sup_{t \in \mathbb{R}} P_{\mathbf{a}}(t)$. -/
noncomputable def pmepr {M : ℕ} (a : Fin M → ℂ) : ℝ :=
  sSup (Set.range (envelopePower a)) / sequenceEnergy a

/-- Definitional formula for `PaperLib.InformationTheory.pmepr`. -/
theorem pmepr_def {M : ℕ} (a : Fin M → ℂ) :
    pmepr a = sSup (Set.range (envelopePower a)) / sequenceEnergy a := by
  rw [pmepr]

/-- Boundedness above of $\{P_{\mathbf{a}}(t) \mid t \in \mathbb{R}\}$. -/
theorem bddAbove_range_envelopePower {M : ℕ} (a : Fin M → ℂ) :
    BddAbove (Set.range (envelopePower a)) := by
  refine ⟨(∑ j : Fin M, ‖a j‖) ^ 2, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [envelopePower_eq_norm_sq]
  have hle : ‖multicarrierSignal a t‖ ≤ ∑ j : Fin M, ‖a j‖ := by
    rw [multicarrierSignal_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) =
          2 * Real.pi * Complex.I * (((j : ℝ) * t : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg]
      exact norm_exp_two_pi_mul_I ((j : ℝ) * t)
    rw [norm_mul, hexp, mul_one]
  exact sq_le_sq' (by linarith [norm_nonneg (multicarrierSignal a t)]) hle

/-- Equality of $\sup_{t \in [0, 1)} P_{\mathbf{a}}(t)$ and
$\sup_{t \in \mathbb{R}} P_{\mathbf{a}}(t)$ by unit-periodicity of $P_{\mathbf{a}}$. -/
theorem sSup_envelopePower_Ico_eq_range {M : ℕ} (a : Fin M → ℂ) :
    sSup (envelopePower a '' Set.Ico (0 : ℝ) 1) = sSup (Set.range (envelopePower a)) := by
  congr 1
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
  have ht : t = Int.fract t + (⌊t⌋ : ℝ) := (Int.fract_add_floor t).symm
  conv_rhs => rw [ht]
  exact (envelopePower_add_intCast a (Int.fract t) ⌊t⌋).symm

/-- Equivalence of `PaperLib.InformationTheory.pmepr` with the $[0, 1)$ fundamental-period supremum
formula $E(\mathbf{a})^{-1} \sup_{t \in [0, 1)} P_{\mathbf{a}}(t)$. -/
theorem pmepr_eq_sSup_Ico {M : ℕ} (a : Fin M → ℂ) :
    pmepr a = sSup (envelopePower a '' Set.Ico (0 : ℝ) 1) / sequenceEnergy a := by
  rw [pmepr_def, sSup_envelopePower_Ico_eq_range]

/-- Upper bound on `PaperLib.InformationTheory.pmepr` from a uniform bound $P_{\mathbf{a}}(t) \le B$
whenever $E(\mathbf{a}) > 0$. -/
theorem pmepr_le_of_envelopePower_le {M : ℕ} {a : Fin M → ℂ} {B : ℝ}
    (hE : 0 < sequenceEnergy a) (hB : ∀ t : ℝ, envelopePower a t ≤ B) :
    pmepr a ≤ B / sequenceEnergy a := by
  rw [pmepr_def]
  refine div_le_div_of_nonneg_right ?_ hE.le
  exact csSup_le (Set.range_nonempty (envelopePower a)) (by rintro _ ⟨t, rfl⟩; exact hB t)

/-- Lower bound on `PaperLib.InformationTheory.pmepr` from a single time sample $t \in \mathbb{R}$
whenever $E(\mathbf{a}) > 0$. -/
theorem div_sequenceEnergy_le_pmepr {M : ℕ} {a : Fin M → ℂ} (hE : 0 < sequenceEnergy a)
    (t : ℝ) : envelopePower a t / sequenceEnergy a ≤ pmepr a := by
  rw [pmepr_def]
  exact div_le_div_of_nonneg_right
    (le_csSup (bddAbove_range_envelopePower a) (Set.mem_range_self t)) hE.le

/-- A finite family $\{\mathbf{a}^{(0)}, \dots, \mathbf{a}^{(p - 1)}\}$ of $p \ge 1$ sequences in
$\mathbb{C}^M$ is a Golay complementary set (GCS) if $\sum_{m = 0}^{p - 1}
\mathcal{C}_{\mathbf{a}^{(m)}}(\tau) = 0$ for all non-zero integer shifts $\tau \neq 0$. -/
def IsGolayComplementarySet (p M : ℕ) (A : Fin p → Fin M → ℂ) : Prop :=
  1 ≤ p ∧ ∀ τ : ℤ, τ ≠ 0 → ∑ m : Fin p, aperiodicAutoCorr (A m) τ = 0

/-- Definitional characterization of `PaperLib.InformationTheory.IsGolayComplementarySet`. -/
theorem isGolayComplementarySet_def (p M : ℕ) (A : Fin p → Fin M → ℂ) :
    IsGolayComplementarySet p M A ↔
      1 ≤ p ∧ ∀ τ : ℤ, τ ≠ 0 → ∑ m : Fin p, aperiodicAutoCorr (A m) τ = 0 :=
  Iff.rfl

/-- Trigonometric polynomial expansion of the instantaneous envelope power:
$P_{\mathbf{a}}(t) = \sum_{\tau = -(M - 1)}^{M - 1}
\mathcal{C}_{\mathbf{a}}(\tau) e^{2\pi i \tau t}$
for all $M \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem envelopePower_eq_sum_aperiodicAutoCorr {M : ℕ} (a : Fin M → ℂ) (t : ℝ) :
    ((envelopePower a t : ℝ) : ℂ) =
      ∑ τ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        aperiodicAutoCorr a τ *
          Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (t : ℂ)) := by
  rw [envelopePower_def, ← Complex.mul_conj]
  simp only [multicarrierSignal_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  have hprod :
      (∑ x : Fin M, ∑ i : Fin M,
        a i * Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (t : ℂ)) *
          starRingEnd ℂ (a x * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ)))) =
      ∑ jk : Fin M × Fin M,
        a jk.1 * Complex.exp (2 * Real.pi * Complex.I * (jk.1 : ℂ) * (t : ℂ)) *
          starRingEnd ℂ
            (a jk.2 * Complex.exp (2 * Real.pi * Complex.I * (jk.2 : ℂ) * (t : ℂ))) := by
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun jk : Fin M × Fin M ↦
      a jk.1 * Complex.exp (2 * Real.pi * Complex.I * (jk.1 : ℂ) * (t : ℂ)) *
        starRingEnd ℂ
          (a jk.2 * Complex.exp (2 * Real.pi * Complex.I * (jk.2 : ℂ) * (t : ℂ))))).symm
  rw [hprod]
  have hmaps : ∀ jk ∈ (Finset.univ : Finset (Fin M × Fin M)),
      (jk.1 : ℤ) - (jk.2 : ℤ) ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
    intro jk _
    simp only [Finset.mem_Icc]
    have h1 : jk.1.val < M := jk.1.isLt
    have h2 : jk.2.val < M := jk.2.isLt
    omega
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin M × Fin M)))
    (t := Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1))
    (g := fun jk : Fin M × Fin M ↦ (jk.1 : ℤ) - (jk.2 : ℤ))
    (f := fun jk : Fin M × Fin M ↦
      a jk.1 * Complex.exp (2 * Real.pi * Complex.I * (jk.1 : ℂ) * (t : ℂ)) *
        starRingEnd ℂ
          (a jk.2 * Complex.exp (2 * Real.pi * Complex.I * (jk.2 : ℂ) * (t : ℂ))))
    hmaps]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_diffPairs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun jk hjk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjk
  rw [map_mul, ← hjk]
  change a jk.1 * Complex.exp (2 * Real.pi * Complex.I * (jk.1 : ℂ) * (t : ℂ)) *
      (star (a jk.2) * star (Complex.exp (2 * Real.pi * Complex.I * (jk.2 : ℂ) * (t : ℂ)))) =
    a jk.1 * star (a jk.2) *
      Complex.exp (2 * Real.pi * Complex.I * (((jk.1 : ℤ) - (jk.2 : ℤ) : ℤ) : ℂ) * (t : ℂ))
  rw [mul_mul_mul_comm]
  congr 1
  exact exp_two_pi_mul_I_sub jk.1 jk.2 t

/-- Pointwise triangle-inequality envelope power bound
$P_{\mathbf{a}}(t) \le \sum_{\tau = -(M - 1)}^{M - 1}
\lvert \mathcal{C}_{\mathbf{a}}(\tau) \rvert$. -/
theorem envelopePower_le_sum_norm_aperiodicAutoCorr {M : ℕ} (a : Fin M → ℂ) (t : ℝ) :
    envelopePower a t ≤
      ∑ τ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), ‖aperiodicAutoCorr a τ‖ := by
  have hnorm : envelopePower a t = ‖((envelopePower a t : ℝ) : ℂ)‖ := by
    rw [Complex.norm_of_nonneg (envelopePower_nonneg a t)]
  rw [hnorm, envelopePower_eq_sum_aperiodicAutoCorr a t]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (t : ℂ))‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I * (τ : ℂ) * (t : ℂ) =
        2 * Real.pi * Complex.I * (((τ : ℝ) * t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact norm_exp_two_pi_mul_I ((τ : ℝ) * t)
  rw [norm_mul, hexp, mul_one]

/-- Davis–Jedwab AACS bound on PMEPR for unimodular sequences $\mathbf{a} \in \mathbb{C}^M$:
$\mathrm{PMEPR}(\mathbf{a}) \le \frac{1}{M} \sum_{\tau = -(M - 1)}^{M - 1}
\lvert \mathcal{C}_{\mathbf{a}}(\tau) \rvert$. -/
theorem pmepr_le_sum_norm_aperiodicAutoCorr {M : ℕ} (hM : 1 ≤ M) {a : Fin M → ℂ}
    (ha : ∀ j : Fin M, ‖a j‖ = 1) :
    pmepr a ≤
      (∑ τ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), ‖aperiodicAutoCorr a τ‖) / (M : ℝ) := by
  have hE : sequenceEnergy a = (M : ℝ) := sequenceEnergy_eq_of_norm_eq_one ha
  have hEpos : 0 < sequenceEnergy a := by
    rw [hE]
    exact Nat.cast_pos.mpr hM
  rw [← hE]
  exact pmepr_le_of_envelopePower_le hEpos (envelopePower_le_sum_norm_aperiodicAutoCorr a)

/-- Symmetric Davis–Jedwab AACS bound on PMEPR for unimodular sequences
$\mathbf{a} \in \mathbb{C}^M$:
$\mathrm{PMEPR}(\mathbf{a}) \le 1 + \frac{2}{M} \sum_{\tau = 1}^{M - 1}
\lvert \mathcal{C}_{\mathbf{a}}(\tau) \rvert$. -/
theorem pmepr_le_one_add_two_mul_sum_norm_aperiodicAutoCorr {M : ℕ} (hM : 1 ≤ M)
    {a : Fin M → ℂ} (ha : ∀ j : Fin M, ‖a j‖ = 1) :
    pmepr a ≤
      1 + 2 * (∑ τ ∈ Finset.Icc (1 : ℤ) ((M : ℤ) - 1), ‖aperiodicAutoCorr a τ‖) / (M : ℝ) := by
  have hbase := pmepr_le_sum_norm_aperiodicAutoCorr hM ha
  have hsplit :
      (∑ τ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), ‖aperiodicAutoCorr a τ‖) =
        (M : ℝ) + 2 * ∑ τ ∈ Finset.Icc (1 : ℤ) ((M : ℤ) - 1), ‖aperiodicAutoCorr a τ‖ := by
    have hdisj1 : Disjoint (Finset.Icc (-(M : ℤ) + 1) (-1))
        (insert (0 : ℤ) (Finset.Icc (1 : ℤ) ((M : ℤ) - 1))) := by
      rw [Finset.disjoint_left]
      intro τ h1 h2
      simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2
      omega
    have hunion : Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) =
        Finset.Icc (-(M : ℤ) + 1) (-1) ∪
          insert (0 : ℤ) (Finset.Icc (1 : ℤ) ((M : ℤ) - 1)) := by
      ext τ
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]
      omega
    have hnegSum : (∑ τ ∈ Finset.Icc (-(M : ℤ) + 1) (-1), ‖aperiodicAutoCorr a τ‖) =
        ∑ τ ∈ Finset.Icc (1 : ℤ) ((M : ℤ) - 1), ‖aperiodicAutoCorr a τ‖ := by
      refine Finset.sum_bij (fun τ _ ↦ -τ)
        (fun τ hτ ↦ by simp only [Finset.mem_Icc] at hτ ⊢; omega)
        (fun τ₁ _ τ₂ _ h12 ↦ by omega)
        (fun τ hτ ↦ ⟨-τ, by simp only [Finset.mem_Icc] at hτ ⊢; omega, by omega⟩)
        (fun τ _ ↦ by
          have hsym : aperiodicAutoCorr a τ = star (aperiodicAutoCorr a (-τ)) := by
            simpa using aperiodicAutoCorr_neg a (-τ)
          rw [hsym, norm_star])
    have hzero : ‖aperiodicAutoCorr a 0‖ = (M : ℝ) := by
      rw [aperiodicAutoCorr_zero_of_norm_eq_one ha, Complex.norm_natCast]
    rw [hunion, Finset.sum_union hdisj1, Finset.sum_insert (fun h0 ↦ by
      simp only [Finset.mem_Icc] at h0; omega), hnegSum, hzero]
    ring
  rw [hsplit] at hbase
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hring : ((M : ℝ) +
      2 * ∑ τ ∈ Finset.Icc (1 : ℤ) ((M : ℤ) - 1), ‖aperiodicAutoCorr a τ‖) / (M : ℝ) =
      1 + 2 * (∑ τ ∈ Finset.Icc (1 : ℤ) ((M : ℤ) - 1), ‖aperiodicAutoCorr a τ‖) / (M : ℝ) := by
    field_simp
  linarith

/-- Golay complementary set PMEPR bound: every unimodular sequence in a $p$-sequence Golay
complementary set has $\mathrm{PMEPR}(\mathbf{a}^{(m)}) \le p$. -/
theorem pmepr_le_card_of_mem_isGolayComplementarySet {p M : ℕ} (hM : 1 ≤ M)
    {A : Fin p → Fin M → ℂ} (hGCS : IsGolayComplementarySet p M A)
    (hA : ∀ (m : Fin p) (j : Fin M), ‖A m j‖ = 1) (m : Fin p) :
    pmepr (A m) ≤ (p : ℝ) := by
  have hsum : ∀ t : ℝ, ∑ m' : Fin p, envelopePower (A m') t = (p : ℝ) * (M : ℝ) := by
    intro t
    have hcomplex : ∑ m' : Fin p, ((envelopePower (A m') t : ℝ) : ℂ) =
        ((p : ℝ) : ℂ) * ((M : ℝ) : ℂ) := by
      simp_rw [envelopePower_eq_sum_aperiodicAutoCorr]
      rw [Finset.sum_comm]
      have hterm : ∀ τ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          (∑ m' : Fin p, aperiodicAutoCorr (A m') τ *
            Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (t : ℂ))) =
          if τ = 0 then ((p : ℝ) : ℂ) * ((M : ℝ) : ℂ) else 0 := by
        intro τ _
        rw [← Finset.sum_mul]
        by_cases hτ0 : τ = 0
        · subst hτ0
          have h0 : (∑ m' : Fin p, aperiodicAutoCorr (A m') 0) =
              ((p : ℝ) : ℂ) * ((M : ℝ) : ℂ) := by
            rw [Finset.sum_congr rfl (fun m' _ ↦ aperiodicAutoCorr_zero_of_norm_eq_one (hA m'))]
            simp
          rw [ite_eq_left rfl, h0]
          simp
        · rw [ite_eq_right hτ0, hGCS.2 τ hτ0, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
        simp only [Finset.mem_Icc]
        omega
      exact ite_eq_left h0mem
    have hre := congrArg Complex.re hcomplex
    simpa [Complex.ofReal_sum] using hre
  have hpoint : ∀ t : ℝ, envelopePower (A m) t ≤ (p : ℝ) * (M : ℝ) := by
    intro t
    rw [← hsum t]
    exact Finset.single_le_sum (fun m' _ ↦ envelopePower_nonneg (A m') t) (Finset.mem_univ m)
  have hE : sequenceEnergy (A m) = (M : ℝ) := sequenceEnergy_eq_of_norm_eq_one (hA m)
  have hEpos : 0 < sequenceEnergy (A m) := by
    rw [hE]
    exact Nat.cast_pos.mpr hM
  have hle := pmepr_le_of_envelopePower_le hEpos hpoint
  rw [hE] at hle
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsimp : (p : ℝ) * (M : ℝ) / (M : ℝ) = (p : ℝ) := by field_simp
  linarith

end MulticarrierAndPMEPR

end PaperLib.InformationTheory
