/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.TimeSeries.WhiteNoise

/-!
# Wide-Sense Cyclostationary Processes and Gladyshev Polyphase Lifting

This module develops the discrete-time second-order theory of complex-valued wide-sense
cyclostationary (WSCS) stochastic processes, joint multi-channel cyclostationarity, least common
multiple period composition for mutually uncorrelated families, and Gladyshev's polyphase vector
wide-sense stationary (WSS) lifting equivalence under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.complexMean`, `ProbabilityTheory.complexCrossCorr`,
  `ProbabilityTheory.complexAutoCorr`: complex mean, sesquilinear cross-correlation, and
  autocorrelation functions on `ℤ → Ω → ℂ`.
- `ProbabilityTheory.IsComplexWSCS`, `ProbabilityTheory.HasMinCyclostationaryPeriod`,
  `ProbabilityTheory.IsComplexWSS`: wide-sense cyclostationarity of period `T`, minimal
  cyclostationary period, and complex wide-sense stationarity.
- `ProbabilityTheory.IsJointlyCyclostationary`: joint wide-sense cyclostationarity of an indexed
  family of complex processes.
- `ProbabilityTheory.IsVectorWSS`, `ProbabilityTheory.vectorLagCorr`,
  `ProbabilityTheory.polyphaseVec`: vector wide-sense stationarity, matrix lag-correlation, and
  Gladyshev's `T`-component polyphase vector lift.
- `ProbabilityTheory.periodTwoModulatedRademacher`: period-`2` deterministically modulated
  Rademacher coordinate process on `ℤ → Bool`.

## Main results

- `ProbabilityTheory.integrable_mul_star_of_memLp`, `ProbabilityTheory.complexCrossCorr_swap`,
  `ProbabilityTheory.complexAutoCorr_swap`, `ProbabilityTheory.complexAutoCorr_self_im_eq_zero`,
  `ProbabilityTheory.complexAutoCorr_self_re_nonneg`: second-order integrability, conjugate
  symmetry, and diagonal real nonnegativity.
- `ProbabilityTheory.IsComplexWSCS.of_dvd`, `ProbabilityTheory.IsComplexWSCS.gcd`,
  `ProbabilityTheory.HasMinCyclostationaryPeriod.unique`,
  `ProbabilityTheory.HasMinCyclostationaryPeriod.dvd`,
  `ProbabilityTheory.isComplexWSCS_one_iff_isComplexWSS`,
  `ProbabilityTheory.hasMinCyclostationaryPeriod_one_iff_isComplexWSS`,
  `ProbabilityTheory.IsComplexWSS.isComplexWSCS_mul_periodic`: period divisibility and GCD closure,
  minimal-period uniqueness and divisibility, period-`1` stationarity equivalence, and periodic
  modulation.
- `ProbabilityTheory.isJointlyCyclostationary_lcm_of_uncorrelated`,
  `ProbabilityTheory.isJointlyCyclostationary_fintype_lcm_of_uncorrelated`: least common multiple
  period composition for mutually uncorrelated cyclostationary families.
- `ProbabilityTheory.IsVectorWSS.conjTranspose_vectorLagCorr_neg`,
  `ProbabilityTheory.posSemidef_vectorLagCorr_zero`,
  `ProbabilityTheory.IsVectorWSS.posSemidef_vectorLagCorr_zero`,
  `ProbabilityTheory.isJointlyCyclostationary_iff_isVectorWSS_polyphase`,
  `ProbabilityTheory.isComplexWSCS_iff_isVectorWSS_polyphaseVec`: Hermitian lag symmetry, lag-zero
  Gram positive semidefiniteness, and Gladyshev's joint and scalar polyphase lifting equivalences.
- `ProbabilityTheory.IsWhiteNoise.isComplexWSS_ofReal`,
  `ProbabilityTheory.hasMinCyclostationaryPeriod_two_periodTwoModulatedRademacher`,
  `ProbabilityTheory.exists_nontrivial_hasMinCyclostationaryPeriod_two`: complexification of weak
  white noise and concrete nontrivial probability-space witness with minimal period strictly `2`.

## References

- E. G. Gladyshev, *Periodically correlated random sequences*, Soviet Mathematics Doklady **2**
  (1961), 385–388.
- W. A. Gardner, *Statistical Spectral Analysis: A Nonprobabilistic Theory*, Prentice-Hall,
  Englewood Cliffs, NJ, 1988.
- P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer,
  New York, 1991, `doi:10.1007/978-1-4419-0320-4`.
- W. A. Gardner, A. Napolitano, and L. Paura, *Cyclostationarity: Half a century of research*,
  Signal Processing **86** (2006), no. 4, 639–697, `doi:10.1016/j.sigpro.2005.06.016`.
- H. L. Hurd and A. Miamee, *Periodically Correlated Random Sequences: Spectral Theory and
  Practice*, John Wiley & Sons, Hoboken, NJ, 2007, `doi:10.1002/9780470182833`.
* Harish Doddi, Deepjyoti Deka, Murti V. Salapaka, *Topology Learning of unknown Networked
  Linear Dynamical System excited by Cyclostationary inputs*, arXiv:2009.12667 (2020) (source
  licensed under CC BY 4.0).
-/

public section

open ComplexConjugate Finset MeasureTheory
open scoped ComplexOrder ENNReal Matrix NNReal ProbabilityTheory

namespace ProbabilityTheory

section ComplexMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Mean function $m_x(t) = \int_\Omega x_t(\omega)\,d\mu(\omega)$ of a complex process. -/
@[expose] noncomputable def complexMean (x : ℤ → Ω → ℂ) (μ : Measure Ω) (t : ℤ) : ℂ :=
  ∫ ω, x t ω ∂μ

/-- Unapplied definitional equality for `ProbabilityTheory.complexMean`. -/
theorem complexMean_def (x : ℤ → Ω → ℂ) (μ : Measure Ω) :
    complexMean x μ = fun t ↦ ∫ ω, x t ω ∂μ := rfl

@[simp, grind =]
theorem complexMean_apply (x : ℤ → Ω → ℂ) (μ : Measure Ω) (t : ℤ) :
    complexMean x μ t = ∫ ω, x t ω ∂μ := rfl

/-- Sesquilinear cross-correlation $R_{xy}(s, t) = \int_\Omega x_s(\omega)\,\overline{y_t(\omega)}
\,d\mu(\omega)$ of two complex processes. -/
@[expose] noncomputable def complexCrossCorr (x y : ℤ → Ω → ℂ) (μ : Measure Ω) (s t : ℤ) : ℂ :=
  ∫ ω, x s ω * star (y t ω) ∂μ

/-- Unapplied definitional equality for `ProbabilityTheory.complexCrossCorr`. -/
theorem complexCrossCorr_def (x y : ℤ → Ω → ℂ) (μ : Measure Ω) :
    complexCrossCorr x y μ = fun s t ↦ ∫ ω, x s ω * star (y t ω) ∂μ := rfl

@[simp, grind =]
theorem complexCrossCorr_apply (x y : ℤ → Ω → ℂ) (μ : Measure Ω) (s t : ℤ) :
    complexCrossCorr x y μ s t = ∫ ω, x s ω * star (y t ω) ∂μ := rfl

/-- Autocorrelation $R_x(s, t) = \int_\Omega x_s(\omega)\,\overline{x_t(\omega)}\,d\mu(\omega)$. -/
@[expose] noncomputable def complexAutoCorr (x : ℤ → Ω → ℂ) (μ : Measure Ω) (s t : ℤ) : ℂ :=
  complexCrossCorr x x μ s t

/-- Unapplied definitional equality for `ProbabilityTheory.complexAutoCorr`. -/
theorem complexAutoCorr_def (x : ℤ → Ω → ℂ) (μ : Measure Ω) :
    complexAutoCorr x μ = complexCrossCorr x x μ := rfl

@[simp, grind =]
theorem complexAutoCorr_apply (x : ℤ → Ω → ℂ) (μ : Measure Ω) (s t : ℤ) :
    complexAutoCorr x μ s t = ∫ ω, x s ω * star (x t ω) ∂μ := rfl

/-- If $x_s, y_t \in L^2(\mu)$, then $\omega \mapsto x_s(\omega)\,\overline{y_t(\omega)}$ is
Bochner integrable with respect to $\mu$. -/
theorem integrable_mul_star_of_memLp {x y : ℤ → Ω → ℂ} {μ : Measure Ω} {s t : ℤ}
    (hx : MemLp (x s) 2 μ) (hy : MemLp (y t) 2 μ) :
    Integrable (fun ω ↦ x s ω * star (y t ω)) μ :=
  hx.integrable_mul hy.star

/-- Conjugate symmetry $R_{yx}(t, s) = \overline{R_{xy}(s, t)}$ of complex cross-correlation. -/
theorem complexCrossCorr_swap (x y : ℤ → Ω → ℂ) (μ : Measure Ω) (s t : ℤ) :
    complexCrossCorr y x μ t s = star (complexCrossCorr x y μ s t) := by
  simp only [complexCrossCorr_apply, Complex.star_def, ← integral_conj]
  congr with ω
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- Conjugate symmetry $R_x(t, s) = \overline{R_x(s, t)}$ of complex autocorrelation. -/
theorem complexAutoCorr_swap (x : ℤ → Ω → ℂ) (μ : Measure Ω) (s t : ℤ) :
    complexAutoCorr x μ t s = star (complexAutoCorr x μ s t) :=
  complexCrossCorr_swap x x μ s t

private theorem im_integral_mul_star_self (f : Ω → ℂ) (μ : Measure Ω) :
    RCLike.im (∫ ω, f ω * star (f ω) ∂μ) = 0 := by
  change (∫ ω, f ω * star (f ω) ∂μ).im = 0
  have hconj : star (∫ ω, f ω * star (f ω) ∂μ) = ∫ ω, f ω * star (f ω) ∂μ := by
    simp only [Complex.star_def, ← integral_conj]
    congr with ω
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have him := congrArg Complex.im hconj
  simpa only [Complex.star_def, Complex.conj_im, neg_eq_self] using him

private theorem re_integral_mul_star_self_nonneg (f : Ω → ℂ) (μ : Measure Ω) :
    0 ≤ RCLike.re (∫ ω, f ω * star (f ω) ∂μ) := by
  by_cases hint : Integrable (fun ω ↦ f ω * star (f ω)) μ
  · change 0 ≤ (∫ ω, f ω * star (f ω) ∂μ).re
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_nonneg fun ω ↦ ?_
    change 0 ≤ (f ω * star (f ω)).re
    rw [Complex.star_def, Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg (f ω)
  · rw [integral_undef hint, map_zero]

/-- Diagonal complex autocorrelation values have vanishing imaginary part. -/
theorem complexAutoCorr_self_im_eq_zero (x : ℤ → Ω → ℂ) (μ : Measure Ω) (t : ℤ) :
    RCLike.im (complexAutoCorr x μ t t) = 0 :=
  im_integral_mul_star_self (x t) μ

/-- Diagonal complex autocorrelation values have nonnegative real part. -/
theorem complexAutoCorr_self_re_nonneg (x : ℤ → Ω → ℂ) (μ : Measure Ω) (t : ℤ) :
    0 ≤ RCLike.re (complexAutoCorr x μ t t) :=
  re_integral_mul_star_self_nonneg (x t) μ

end ComplexMoments

section Cyclostationary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Wide-sense cyclostationarity (WSCS) of period $T > 0$: $L^2(\mu)$ coordinates and period-$T$
shift invariance of both `complexMean` and `complexAutoCorr`. -/
@[expose] def IsComplexWSCS (T : ℕ) (x : ℤ → Ω → ℂ) (μ : Measure Ω) : Prop :=
  0 < T ∧ (∀ t : ℤ, MemLp (x t) 2 μ) ∧
    (∀ t : ℤ, complexMean x μ (t + T) = complexMean x μ t) ∧
    (∀ s t : ℤ, complexAutoCorr x μ (s + T) (t + T) = complexAutoCorr x μ s t)

/-- Unapplied definitional equality for `ProbabilityTheory.IsComplexWSCS`. -/
theorem isComplexWSCS_def (T : ℕ) (x : ℤ → Ω → ℂ) (μ : Measure Ω) :
    IsComplexWSCS T x μ = (0 < T ∧ (∀ t : ℤ, MemLp (x t) 2 μ) ∧
      (∀ t : ℤ, complexMean x μ (t + T) = complexMean x μ t) ∧
      (∀ s t : ℤ, complexAutoCorr x μ (s + T) (t + T) = complexAutoCorr x μ s t)) := rfl

@[simp, grind =]
theorem isComplexWSCS_iff {T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω} :
    IsComplexWSCS T x μ ↔ 0 < T ∧ (∀ t : ℤ, MemLp (x t) 2 μ) ∧
      (∀ t : ℤ, complexMean x μ (t + T) = complexMean x μ t) ∧
      (∀ s t : ℤ, complexAutoCorr x μ (s + T) (t + T) = complexAutoCorr x μ s t) := Iff.rfl

/-- Positivity of the cyclostationary period $T > 0$. -/
theorem IsComplexWSCS.pos {T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : IsComplexWSCS T x μ) : 0 < T := h.1

/-- Coordinate $L^2(\mu)$ membership for a wide-sense cyclostationary process. -/
theorem IsComplexWSCS.memLp {T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : IsComplexWSCS T x μ) (t : ℤ) : MemLp (x t) 2 μ := h.2.1 t

/-- Period-$T$ invariance of the mean of a wide-sense cyclostationary process. -/
theorem IsComplexWSCS.mean_periodic {T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : IsComplexWSCS T x μ) (t : ℤ) :
    complexMean x μ (t + T) = complexMean x μ t := h.2.2.1 t

/-- Period-$T$ invariance of the autocorrelation of a wide-sense cyclostationary process. -/
theorem IsComplexWSCS.autoCorr_periodic {T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : IsComplexWSCS T x μ) (s t : ℤ) :
    complexAutoCorr x μ (s + T) (t + T) = complexAutoCorr x μ s t := h.2.2.2 s t

private theorem periodic_add_int_mul {α : Type*} {f : ℤ → α} {T : ℕ}
    (hf : ∀ t : ℤ, f (t + T) = f t) (t k : ℤ) : f (t + k * T) = f t := by
  simpa [Int.cast_id] using Function.Periodic.int_mul hf k t

private theorem biperiodic_add_int_mul {α : Type*} {g : ℤ → ℤ → α} {T : ℕ}
    (hg : ∀ s t : ℤ, g (s + T) (t + T) = g s t) (s t k : ℤ) :
    g (s + k * T) (t + k * T) = g s t := by
  have h1 : ∀ u : ℤ, g (u + (s - t) + T) (u + T) = g (u + (s - t)) u :=
    fun u ↦ hg (u + (s - t)) u
  have hshift := periodic_add_int_mul (f := fun u ↦ g (u + (s - t)) u)
    (fun u ↦ by simpa [add_right_comm] using h1 u) t k
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hshift

/-- Invariance of `complexMean` under arbitrary integer multiples $k T$ of the period. -/
theorem IsComplexWSCS.mean_add_zsmul {T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : IsComplexWSCS T x μ) (t k : ℤ) :
    complexMean x μ (t + k * T) = complexMean x μ t :=
  periodic_add_int_mul h.mean_periodic t k

/-- Invariance of `complexAutoCorr` under simultaneous shifts by integer multiples $k T$. -/
theorem IsComplexWSCS.autoCorr_add_zsmul {T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : IsComplexWSCS T x μ) (s t k : ℤ) :
    complexAutoCorr x μ (s + k * T) (t + k * T) = complexAutoCorr x μ s t :=
  biperiodic_add_int_mul h.autoCorr_periodic s t k

/-- Period divisibility closure for wide-sense cyclostationary processes. -/
theorem IsComplexWSCS.of_dvd {T₁ T₂ : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : IsComplexWSCS T₁ x μ) (hdvd : T₁ ∣ T₂) (hT₂ : 0 < T₂) :
    IsComplexWSCS T₂ x μ := by
  rcases hdvd with ⟨k, rfl⟩
  refine ⟨hT₂, h.memLp, fun t ↦ ?_, fun s t ↦ ?_⟩
  · simpa [Nat.cast_mul, mul_comm] using h.mean_add_zsmul t k
  · simpa [Nat.cast_mul, mul_comm] using h.autoCorr_add_zsmul s t k

/-- Greatest common divisor closure of cyclostationary periods. -/
theorem IsComplexWSCS.gcd {T₁ T₂ : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h₁ : IsComplexWSCS T₁ x μ) (h₂ : IsComplexWSCS T₂ x μ) :
    IsComplexWSCS (Nat.gcd T₁ T₂) x μ := by
  have hbez := Nat.gcd_eq_gcd_ab T₁ T₂
  have hshift (u : ℤ) : u + (Nat.gcd T₁ T₂ : ℤ) =
      (u + Nat.gcdA T₁ T₂ * (T₁ : ℤ)) + Nat.gcdB T₁ T₂ * (T₂ : ℤ) := by linarith
  refine ⟨Nat.gcd_pos_of_pos_left T₂ h₁.pos, h₁.memLp, fun t ↦ ?_, fun s t ↦ ?_⟩
  · rw [hshift t, h₂.mean_add_zsmul, h₁.mean_add_zsmul]
  · rw [hshift s, hshift t, h₂.autoCorr_add_zsmul, h₁.autoCorr_add_zsmul]

/-- Minimal cyclostationary period: $T$ is a cyclostationary period and no $0 < T' < T$ is. -/
@[expose] def HasMinCyclostationaryPeriod (T : ℕ) (x : ℤ → Ω → ℂ) (μ : Measure Ω) : Prop :=
  IsComplexWSCS T x μ ∧ ∀ T' : ℕ, 0 < T' → T' < T → ¬ IsComplexWSCS T' x μ

/-- Unapplied definitional equality for `ProbabilityTheory.HasMinCyclostationaryPeriod`. -/
theorem hasMinCyclostationaryPeriod_def (T : ℕ) (x : ℤ → Ω → ℂ) (μ : Measure Ω) :
    HasMinCyclostationaryPeriod T x μ =
      (IsComplexWSCS T x μ ∧ ∀ T' : ℕ, 0 < T' → T' < T → ¬ IsComplexWSCS T' x μ) := rfl

@[simp, grind =]
theorem hasMinCyclostationaryPeriod_iff {T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω} :
    HasMinCyclostationaryPeriod T x μ ↔
      IsComplexWSCS T x μ ∧ ∀ T' : ℕ, 0 < T' → T' < T → ¬ IsComplexWSCS T' x μ := Iff.rfl

/-- A process with minimal cyclostationary period $T$ is cyclostationary with period $T$. -/
theorem HasMinCyclostationaryPeriod.isComplexWSCS {T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : HasMinCyclostationaryPeriod T x μ) : IsComplexWSCS T x μ := h.1

/-- Uniqueness of the minimal cyclostationary period. -/
theorem HasMinCyclostationaryPeriod.unique {T₁ T₂ : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (h₁ : HasMinCyclostationaryPeriod T₁ x μ) (h₂ : HasMinCyclostationaryPeriod T₂ x μ) :
    T₁ = T₂ := by
  rcases lt_trichotomy T₁ T₂ with hlt | rfl | hgt
  · exact False.elim (h₂.2 T₁ h₁.1.pos hlt h₁.1)
  · rfl
  · exact False.elim (h₁.2 T₂ h₂.1.pos hgt h₂.1)

/-- The minimal cyclostationary period divides every cyclostationary period of $x$. -/
theorem HasMinCyclostationaryPeriod.dvd {T₀ T : ℕ} {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hmin : HasMinCyclostationaryPeriod T₀ x μ) (hT : IsComplexWSCS T x μ) : T₀ ∣ T := by
  have hgcd : IsComplexWSCS (Nat.gcd T₀ T) x μ := hmin.1.gcd hT
  rcases lt_or_eq_of_le (Nat.gcd_le_left T hmin.1.pos) with hlt | heq
  · exact False.elim (hmin.2 (Nat.gcd T₀ T) hgcd.pos hlt hgcd)
  · exact heq ▸ Nat.gcd_dvd_right T₀ T

/-- Complex wide-sense stationarity (WSS): $L^2(\mu)$ coordinates, constant mean, and lag-only
autocorrelation $R_x(s, t) = R_x(s - t, 0)$. -/
@[expose] def IsComplexWSS (x : ℤ → Ω → ℂ) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, MemLp (x t) 2 μ) ∧ (∀ t : ℤ, complexMean x μ t = complexMean x μ 0) ∧
    (∀ s t : ℤ, complexAutoCorr x μ s t = complexAutoCorr x μ (s - t) 0)

/-- Unapplied definitional equality for `ProbabilityTheory.IsComplexWSS`. -/
theorem isComplexWSS_def (x : ℤ → Ω → ℂ) (μ : Measure Ω) :
    IsComplexWSS x μ = ((∀ t : ℤ, MemLp (x t) 2 μ) ∧
      (∀ t : ℤ, complexMean x μ t = complexMean x μ 0) ∧
      (∀ s t : ℤ, complexAutoCorr x μ s t = complexAutoCorr x μ (s - t) 0)) := rfl

@[simp, grind =]
theorem isComplexWSS_iff {x : ℤ → Ω → ℂ} {μ : Measure Ω} :
    IsComplexWSS x μ ↔ (∀ t : ℤ, MemLp (x t) 2 μ) ∧
      (∀ t : ℤ, complexMean x μ t = complexMean x μ 0) ∧
      (∀ s t : ℤ, complexAutoCorr x μ s t = complexAutoCorr x μ (s - t) 0) := Iff.rfl

/-- Wide-sense cyclostationarity with period $1$ is equivalent to complex WSS. -/
theorem isComplexWSCS_one_iff_isComplexWSS {x : ℤ → Ω → ℂ} {μ : Measure Ω} :
    IsComplexWSCS 1 x μ ↔ IsComplexWSS x μ := by
  constructor
  · intro h
    refine ⟨h.memLp, fun t ↦ by simpa using h.mean_add_zsmul 0 t, fun s t ↦ ?_⟩
    simpa [sub_add_cancel] using h.autoCorr_add_zsmul (s - t) 0 t
  · rintro ⟨hL2, hmean, hcorr⟩
    refine ⟨Nat.one_pos, hL2, fun t ↦ by rw [hmean (t + (1 : ℕ)), hmean t], fun s t ↦ ?_⟩
    rw [hcorr (s + (1 : ℕ)) (t + (1 : ℕ)), hcorr s t, add_sub_add_right_eq_sub]

/-- Having minimal cyclostationary period $1$ is equivalent to complex WSS. -/
theorem hasMinCyclostationaryPeriod_one_iff_isComplexWSS {x : ℤ → Ω → ℂ} {μ : Measure Ω} :
    HasMinCyclostationaryPeriod 1 x μ ↔ IsComplexWSS x μ := by
  rw [hasMinCyclostationaryPeriod_iff, isComplexWSCS_one_iff_isComplexWSS]
  exact and_iff_left fun T' hpos hlt ↦ by omega

/-- Multiplying a complex WSS process by a $T$-periodic deterministic sequence yields a period-$T$
wide-sense cyclostationary process. -/
theorem IsComplexWSS.isComplexWSCS_mul_periodic {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hx : IsComplexWSS x μ) {T : ℕ} (hT : 0 < T) {c : ℤ → ℂ}
    (hc : ∀ t : ℤ, c (t + T) = c t) :
    IsComplexWSCS T (fun t ω ↦ c t * x t ω) μ := by
  rcases hx with ⟨hL2, hmean, hcorr⟩
  have hm : ∀ u : ℤ, complexMean (fun n ω ↦ c n * x n ω) μ u = c u * complexMean x μ u := by
    intro u
    rw [complexMean_apply, integral_const_mul, complexMean_apply]
  have hcorr_mod : ∀ s t : ℤ, complexAutoCorr (fun n ω ↦ c n * x n ω) μ s t =
      (c s * star (c t)) * complexAutoCorr x μ s t := by
    intro s t
    simp only [complexAutoCorr_apply, ← integral_const_mul]
    congr with ω; rw [star_mul']; ring
  refine ⟨hT, fun t ↦ (hL2 t).const_mul (c t), fun t ↦ ?_, fun s t ↦ ?_⟩
  · rw [hm (t + T), hm t, hc t, hmean (t + T), hmean t]
  · rw [hcorr_mod, hcorr_mod, hc s, hc t, hcorr (s + T) (t + T), hcorr s t,
      add_sub_add_right_eq_sub]

end Cyclostationary

section JointCyclostationary

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Joint wide-sense cyclostationarity of an indexed family $x : \iota \to \mathbb{Z} \to \Omega
\to \mathbb{C}$ with period $T > 0$. -/
@[expose] def IsJointlyCyclostationary (T : ℕ) (x : ι → ℤ → Ω → ℂ) (μ : Measure Ω) : Prop :=
  0 < T ∧ (∀ i t, MemLp (x i t) 2 μ) ∧
    (∀ i t, complexMean (x i) μ (t + T) = complexMean (x i) μ t) ∧
    (∀ i j s t, complexCrossCorr (x i) (x j) μ (s + T) (t + T) =
      complexCrossCorr (x i) (x j) μ s t)

/-- Unapplied definitional equality for `ProbabilityTheory.IsJointlyCyclostationary`. -/
theorem isJointlyCyclostationary_def (T : ℕ) (x : ι → ℤ → Ω → ℂ) (μ : Measure Ω) :
    IsJointlyCyclostationary T x μ = (0 < T ∧ (∀ i t, MemLp (x i t) 2 μ) ∧
      (∀ i t, complexMean (x i) μ (t + T) = complexMean (x i) μ t) ∧
      (∀ i j s t, complexCrossCorr (x i) (x j) μ (s + T) (t + T) =
        complexCrossCorr (x i) (x j) μ s t)) := rfl

@[simp, grind =]
theorem isJointlyCyclostationary_iff {T : ℕ} {x : ι → ℤ → Ω → ℂ} {μ : Measure Ω} :
    IsJointlyCyclostationary T x μ ↔ 0 < T ∧ (∀ i t, MemLp (x i t) 2 μ) ∧
      (∀ i t, complexMean (x i) μ (t + T) = complexMean (x i) μ t) ∧
      (∀ i j s t, complexCrossCorr (x i) (x j) μ (s + T) (t + T) =
        complexCrossCorr (x i) (x j) μ s t) := Iff.rfl

/-- Every marginal channel $x_i$ of a jointly cyclostationary family is cyclostationary. -/
theorem IsJointlyCyclostationary.isComplexWSCS {T : ℕ} {x : ι → ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : IsJointlyCyclostationary T x μ) (i : ι) : IsComplexWSCS T (x i) μ :=
  ⟨h.1, h.2.1 i, h.2.2.1 i, h.2.2.2 i i⟩

/-- Period divisibility closure for jointly wide-sense cyclostationary families. -/
theorem IsJointlyCyclostationary.of_dvd {T₁ T₂ : ℕ} {x : ι → ℤ → Ω → ℂ} {μ : Measure Ω}
    (h : IsJointlyCyclostationary T₁ x μ) (hdvd : T₁ ∣ T₂) (hT₂ : 0 < T₂) :
    IsJointlyCyclostationary T₂ x μ := by
  rcases hdvd with ⟨k, rfl⟩
  refine ⟨hT₂, h.2.1, fun i t ↦ ((h.isComplexWSCS i).of_dvd ⟨k, rfl⟩ hT₂).mean_periodic t,
    fun i j s t ↦ ?_⟩
  simpa [Nat.cast_mul, mul_comm] using biperiodic_add_int_mul (h.2.2.2 i j) s t k

private theorem finset_lcm_pos_of_pos (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) : 0 < s.lcm period := by
  refine Nat.pos_of_ne_zero ?_
  rw [Finset.lcm_ne_zero_iff]
  exact fun i hi ↦ (hpos i hi).ne'

/-- Mutually uncorrelated cyclostationary processes indexed by a finite set $s$ are jointly
cyclostationary with period $\mathrm{lcm}_{i \in s} T_i$. -/
theorem isJointlyCyclostationary_lcm_of_uncorrelated (s : Finset ι) (period : ι → ℕ)
    {x : ι → ℤ → Ω → ℂ} {μ : Measure Ω}
    (hcyc : ∀ i ∈ s, IsComplexWSCS (period i) (x i) μ)
    (huncorr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ t₁ t₂ : ℤ, complexCrossCorr (x i) (x j) μ t₁ t₂ = 0) :
    IsJointlyCyclostationary (s.lcm period) (fun i : s ↦ x i.val) μ := by
  have hlcm_pos : 0 < s.lcm period :=
    finset_lcm_pos_of_pos s period fun i hi ↦ (hcyc i hi).pos
  have hmarg : ∀ i : s, IsComplexWSCS (s.lcm period) (x i.val) μ := fun i ↦
    (hcyc i.val i.property).of_dvd (Finset.dvd_lcm i.property) hlcm_pos
  refine ⟨hlcm_pos, fun i ↦ (hmarg i).memLp, fun i ↦ (hmarg i).mean_periodic,
    fun i j t₁ t₂ ↦ ?_⟩
  classical
  by_cases hij : i.val = j.val
  · have heq : i = j := Subtype.ext hij
    subst heq
    exact (hmarg i).autoCorr_periodic t₁ t₂
  · rw [huncorr i.val i.property j.val j.property hij, huncorr i.val i.property j.val j.property
      hij]

/-- Finite-index specialization of `isJointlyCyclostationary_lcm_of_uncorrelated`. -/
theorem isJointlyCyclostationary_fintype_lcm_of_uncorrelated [Fintype ι] (period : ι → ℕ)
    {x : ι → ℤ → Ω → ℂ} {μ : Measure Ω}
    (hcyc : ∀ i : ι, IsComplexWSCS (period i) (x i) μ)
    (huncorr : ∀ i j : ι, i ≠ j → ∀ t₁ t₂ : ℤ, complexCrossCorr (x i) (x j) μ t₁ t₂ = 0) :
    IsJointlyCyclostationary (Finset.univ.lcm period) x μ := by
  have h := isJointlyCyclostationary_lcm_of_uncorrelated (Finset.univ : Finset ι) period
    (fun i _ ↦ hcyc i) (fun i _ j _ hij ↦ huncorr i j hij)
  exact ⟨h.1, fun i ↦ h.2.1 ⟨i, Finset.mem_univ i⟩, fun i ↦ h.2.2.1 ⟨i, Finset.mem_univ i⟩,
    fun i j ↦ h.2.2.2 ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩⟩

end JointCyclostationary

section GladyshevLifting

variable {α ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Vector wide-sense stationarity of $X : \mathbb{Z} \to \Omega \to (\alpha \to \mathbb{C})$. -/
@[expose] def IsVectorWSS (X : ℤ → Ω → (α → ℂ)) (μ : Measure Ω) : Prop :=
  (∀ a k, MemLp (fun ω ↦ X k ω a) 2 μ) ∧
    (∀ a k, complexMean (fun n ω ↦ X n ω a) μ k = complexMean (fun n ω ↦ X n ω a) μ 0) ∧
    (∀ a b k₁ k₂, complexCrossCorr (fun n ω ↦ X n ω a) (fun n ω ↦ X n ω b) μ k₁ k₂ =
      complexCrossCorr (fun n ω ↦ X n ω a) (fun n ω ↦ X n ω b) μ (k₁ - k₂) 0)

/-- Unapplied definitional equality for `ProbabilityTheory.IsVectorWSS`. -/
theorem isVectorWSS_def (X : ℤ → Ω → (α → ℂ)) (μ : Measure Ω) :
    IsVectorWSS X μ = ((∀ a k, MemLp (fun ω ↦ X k ω a) 2 μ) ∧
      (∀ a k, complexMean (fun n ω ↦ X n ω a) μ k = complexMean (fun n ω ↦ X n ω a) μ 0) ∧
      (∀ a b k₁ k₂, complexCrossCorr (fun n ω ↦ X n ω a) (fun n ω ↦ X n ω b) μ k₁ k₂ =
        complexCrossCorr (fun n ω ↦ X n ω a) (fun n ω ↦ X n ω b) μ (k₁ - k₂) 0)) := rfl

@[simp, grind =]
theorem isVectorWSS_iff {X : ℤ → Ω → (α → ℂ)} {μ : Measure Ω} :
    IsVectorWSS X μ ↔ (∀ a k, MemLp (fun ω ↦ X k ω a) 2 μ) ∧
      (∀ a k, complexMean (fun n ω ↦ X n ω a) μ k = complexMean (fun n ω ↦ X n ω a) μ 0) ∧
      (∀ a b k₁ k₂, complexCrossCorr (fun n ω ↦ X n ω a) (fun n ω ↦ X n ω b) μ k₁ k₂ =
        complexCrossCorr (fun n ω ↦ X n ω a) (fun n ω ↦ X n ω b) μ (k₁ - k₂) 0) := Iff.rfl

/-- Matrix lag-$\tau$ correlation $R_X(\tau)_{a,b} = R_{X(\cdot)(a), X(\cdot)(b)}(\tau, 0)$. -/
@[expose] noncomputable def vectorLagCorr (X : ℤ → Ω → (α → ℂ)) (μ : Measure Ω) (τ : ℤ) :
    Matrix α α ℂ :=
  Matrix.of fun a b ↦ complexCrossCorr (fun n ω ↦ X n ω a) (fun n ω ↦ X n ω b) μ τ 0

/-- Unapplied definitional equality for `ProbabilityTheory.vectorLagCorr`. -/
theorem vectorLagCorr_def (X : ℤ → Ω → (α → ℂ)) (μ : Measure Ω) (τ : ℤ) :
    vectorLagCorr X μ τ =
      Matrix.of fun a b ↦ complexCrossCorr (fun n ω ↦ X n ω a) (fun n ω ↦ X n ω b) μ τ 0 := rfl

@[simp, grind =]
theorem vectorLagCorr_apply (X : ℤ → Ω → (α → ℂ)) (μ : Measure Ω) (τ : ℤ) (a b : α) :
    vectorLagCorr X μ τ a b =
      complexCrossCorr (fun n ω ↦ X n ω a) (fun n ω ↦ X n ω b) μ τ 0 := rfl

/-- Conjugate-transpose lag symmetry $R_X(-\tau)^H = R_X(\tau)$ for a vector WSS process. -/
theorem IsVectorWSS.conjTranspose_vectorLagCorr_neg {X : ℤ → Ω → (α → ℂ)} {μ : Measure Ω}
    (hX : IsVectorWSS X μ) (τ : ℤ) :
    (vectorLagCorr X μ (-τ))ᴴ = vectorLagCorr X μ τ := by
  ext a b
  rw [Matrix.conjTranspose_apply, vectorLagCorr_apply, vectorLagCorr_apply,
    ← complexCrossCorr_swap, hX.2.2 a b 0 (-τ), zero_sub, neg_neg]

/-- Gram positive semidefiniteness of the lag-$0$ correlation matrix $R_X(0)$ whenever all
time-$0$ components belong to $L^2(\mu)$. -/
theorem posSemidef_vectorLagCorr_zero {X : ℤ → Ω → (α → ℂ)} {μ : Measure Ω}
    (hL2 : ∀ a : α, MemLp (fun ω ↦ X 0 ω a) 2 μ) :
    (vectorLagCorr X μ 0).PosSemidef := by
  refine ⟨?_, fun v ↦ ?_⟩
  · -- Step 1: Verify Hermitian symmetry of the lag-0 correlation matrix.
    ext a b
    rw [Matrix.conjTranspose_apply, vectorLagCorr_apply, vectorLagCorr_apply,
      ← complexCrossCorr_swap]
  · -- Step 2: Express the quadratic form as the integral of `Z * star Z` and conclude `≥ 0`.
    let Z : Ω → ℂ := fun ω ↦ v.sum fun a va ↦ star va * X 0 ω a
    have hterm (a b : α) : (fun ω ↦ (star (v a) * X 0 ω a) * (v b * star (X 0 ω b))) =
        fun ω ↦ (star (v a) * v b) * (X 0 ω a * star (X 0 ω b)) := by ext ω; ring
    have hint (a b : α) :
        Integrable (fun ω ↦ (star (v a) * X 0 ω a) * (v b * star (X 0 ω b))) μ := by
      rw [hterm a b]
      exact ((hL2 a).integrable_mul (hL2 b).star).const_mul (star (v a) * v b)
    have hform : (v.sum fun a va ↦ v.sum fun b vb ↦
        star va * vectorLagCorr X μ 0 a b * vb) = ∫ ω, Z ω * star (Z ω) ∂μ := by
      simp only [Finsupp.sum, vectorLagCorr_apply, complexCrossCorr_apply, Z]
      have hrow : ∀ a ∈ v.support,
          ∑ b ∈ v.support, star (v a) * (∫ ω, X 0 ω a * star (X 0 ω b) ∂μ) * v b =
          ∫ ω, ∑ b ∈ v.support, (star (v a) * X 0 ω a) * (v b * star (X 0 ω b)) ∂μ := by
        intro a _
        rw [integral_finsetSum _ fun b _ ↦ hint a b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hterm a b, integral_const_mul]; ring
      rw [Finset.sum_congr rfl hrow,
        ← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
      congr with ω
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [star_mul', star_star]
    rw [hform, Complex.nonneg_iff]
    exact ⟨re_integral_mul_star_self_nonneg Z μ, (im_integral_mul_star_self Z μ).symm⟩

/-- For any vector WSS process over an index type $\alpha$, $R_X(0)$ is positive semidefinite. -/
theorem IsVectorWSS.posSemidef_vectorLagCorr_zero {X : ℤ → Ω → (α → ℂ)}
    {μ : Measure Ω} (hX : IsVectorWSS X μ) : (vectorLagCorr X μ 0).PosSemidef :=
  ProbabilityTheory.posSemidef_vectorLagCorr_zero fun a ↦ hX.1 a 0

/-- Gladyshev's $T$-component polyphase vector process $X_k(\omega)(p) = x_{k T + p}(\omega)$ for
$p \in \mathrm{Fin}\,T$. -/
@[expose] def polyphaseVec (T : ℕ) (x : ℤ → Ω → ℂ) (k : ℤ) (ω : Ω) (p : Fin T) : ℂ :=
  x (k * T + p) ω

/-- Unapplied definitional equality for `ProbabilityTheory.polyphaseVec`. -/
theorem polyphaseVec_def (T : ℕ) (x : ℤ → Ω → ℂ) :
    polyphaseVec T x = fun k ω (p : Fin T) ↦ x (k * T + p) ω := rfl

@[simp, grind =]
theorem polyphaseVec_apply (T : ℕ) (x : ℤ → Ω → ℂ) (k : ℤ) (ω : Ω) (p : Fin T) :
    polyphaseVec T x k ω p = x (k * T + p) ω := rfl

private def modPhase {T : ℕ} (hT : 0 < T) (t : ℤ) : Fin T :=
  ⟨(t % (T : ℤ)).toNat, by
    have hpos : (0 : ℤ) < T := Int.natCast_pos.mpr hT
    have hnonneg : 0 ≤ t % (T : ℤ) := Int.emod_nonneg t hpos.ne'
    have hlt : t % (T : ℤ) < T := Int.emod_lt_of_pos t hpos
    omega⟩

private theorem div_mul_add_modPhase {T : ℕ} (hT : 0 < T) (t : ℤ) :
    (t / (T : ℤ)) * (T : ℤ) + ((modPhase hT t : ℕ) : ℤ) = t := by
  have hpos : (0 : ℤ) < T := Int.natCast_pos.mpr hT
  have htoNat : ((modPhase hT t : ℕ) : ℤ) = t % (T : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg t hpos.ne')
  have hdiv := Int.mul_ediv_add_emod t (T : ℤ)
  linarith

private theorem modPhase_add_period {T : ℕ} (hT : 0 < T) (t : ℤ) :
    modPhase hT (t + T) = modPhase hT t := by
  ext; simp [modPhase, Int.add_emod_right]

private theorem ediv_add_period {T : ℕ} (hT : 0 < T) (t : ℤ) :
    (t + (T : ℤ)) / (T : ℤ) = t / (T : ℤ) + 1 := by
  have hpos : (T : ℤ) ≠ 0 := (Int.natCast_pos.mpr hT).ne'
  exact (Int.add_ediv_of_dvd_right (dvd_refl (T : ℤ))).trans (by simp [Int.ediv_self hpos])

/-- Joint multi-channel Gladyshev lifting equivalence: for $T > 0$, an $\iota$-indexed family $x$
is jointly WSCS with period $T$ if and only if $(k, \omega) \mapsto (i, p) \mapsto
x_i(k T + p)(\omega)$ is vector WSS. -/
theorem isJointlyCyclostationary_iff_isVectorWSS_polyphase {T : ℕ} (hT : 0 < T)
    {x : ι → ℤ → Ω → ℂ} {μ : Measure Ω} :
    IsJointlyCyclostationary T x μ ↔
      IsVectorWSS (fun k ω (ip : ι × Fin T) ↦ x ip.1 (k * T + ip.2) ω) μ := by
  constructor
  · -- Step 1: Forward direction — period-`T` shift invariance yields vector WSS of the lift.
    intro hx
    refine ⟨fun ip k ↦ hx.2.1 ip.1 (k * T + ip.2), fun ip k ↦ ?_, fun ip jq k₁ k₂ ↦ ?_⟩
    · simp only [complexMean_apply]
      have hk : k * (T : ℤ) + (ip.2 : ℤ) = (ip.2 : ℤ) + k * (T : ℤ) := by ring
      have h0 : (0 : ℤ) * (T : ℤ) + (ip.2 : ℤ) = (ip.2 : ℤ) := by ring
      rw [hk, h0]
      exact (hx.isComplexWSCS ip.1).mean_add_zsmul ip.2 k
    · change complexCrossCorr (x ip.1) (x jq.1) μ (k₁ * T + ip.2) (k₂ * T + jq.2) =
        complexCrossCorr (x ip.1) (x jq.1) μ ((k₁ - k₂) * T + ip.2) (0 * T + jq.2)
      have hk1 : k₁ * (T : ℤ) + (ip.2 : ℤ) =
          ((k₁ - k₂) * (T : ℤ) + (ip.2 : ℤ)) + k₂ * (T : ℤ) := by ring
      have hk2 : k₂ * (T : ℤ) + (jq.2 : ℤ) =
          ((0 : ℤ) * (T : ℤ) + (jq.2 : ℤ)) + k₂ * (T : ℤ) := by ring
      rw [hk1, hk2]
      exact biperiodic_add_int_mul (hx.2.2.2 ip.1 jq.1) _ _ k₂
  · -- Step 2: Converse — decompose timestamps by Euclidean division by `T`.
    rintro ⟨hL2, hmean, hcorr⟩
    refine ⟨hT, fun i t ↦ ?_, fun i t ↦ ?_, fun i j s t ↦ ?_⟩
    · rw [← div_mul_add_modPhase hT t]
      exact hL2 (i, modPhase hT t) (t / T)
    · conv_lhs => rw [← div_mul_add_modPhase hT (t + T)]
      conv_rhs => rw [← div_mul_add_modPhase hT t]
      rw [modPhase_add_period hT t]
      change complexMean (fun n ω ↦ x i (n * T + modPhase hT t) ω) μ ((t + T) / T) =
        complexMean (fun n ω ↦ x i (n * T + modPhase hT t) ω) μ (t / T)
      rw [hmean (i, modPhase hT t) ((t + T) / T), hmean (i, modPhase hT t) (t / T)]
    · conv_lhs => rw [← div_mul_add_modPhase hT (s + T), ← div_mul_add_modPhase hT (t + T)]
      conv_rhs => rw [← div_mul_add_modPhase hT s, ← div_mul_add_modPhase hT t]
      rw [modPhase_add_period hT s, modPhase_add_period hT t,
        ediv_add_period hT s, ediv_add_period hT t]
      change complexCrossCorr (fun n ω ↦ x i (n * T + modPhase hT s) ω)
          (fun n ω ↦ x j (n * T + modPhase hT t) ω) μ (s / T + 1) (t / T + 1) =
        complexCrossCorr (fun n ω ↦ x i (n * T + modPhase hT s) ω)
          (fun n ω ↦ x j (n * T + modPhase hT t) ω) μ (s / T) (t / T)
      rw [hcorr (i, modPhase hT s) (j, modPhase hT t) (s / T + 1) (t / T + 1),
        hcorr (i, modPhase hT s) (j, modPhase hT t) (s / T) (t / T),
        show s / (T : ℤ) + 1 - (t / (T : ℤ) + 1) = s / (T : ℤ) - t / (T : ℤ) by ring]

/-- Gladyshev's scalar polyphase lifting equivalence: for $T > 0$, $x$ is WSCS with period $T$ if
and only if `polyphaseVec T x` is vector WSS. -/
theorem isComplexWSCS_iff_isVectorWSS_polyphaseVec {T : ℕ} (hT : 0 < T)
    {x : ℤ → Ω → ℂ} {μ : Measure Ω} :
    IsComplexWSCS T x μ ↔ IsVectorWSS (polyphaseVec T x) μ := by
  have hj := isJointlyCyclostationary_iff_isVectorWSS_polyphase (ι := Unit) hT
    (x := fun _ ↦ x) (μ := μ)
  have hL : IsComplexWSCS T x μ ↔ IsJointlyCyclostationary T (fun _ : Unit ↦ x) μ := by
    simp [isComplexWSCS_iff, isJointlyCyclostationary_iff]
  have hR : IsVectorWSS (fun k ω (ip : Unit × Fin T) ↦ x (k * T + ip.2) ω) μ ↔
      IsVectorWSS (polyphaseVec T x) μ := by
    simp [isVectorWSS_iff, Prod.forall, polyphaseVec_apply]
  exact hL.trans (hj.trans hR)

end GladyshevLifting

section PeriodTwoWitness

/-- Complexifying any real weak white-noise process on a probability space produces a complex
wide-sense stationary process. -/
theorem IsWhiteNoise.isComplexWSS_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hε : IsWhiteNoise ε σSq μ) : IsComplexWSS (fun t ω ↦ (ε t ω : ℂ)) μ := by
  have hL2 : ∀ t : ℤ, MemLp (fun ω ↦ (ε t ω : ℂ)) 2 μ := fun t ↦
    Complex.ofRealCLM.comp_memLp' (hε.memLp t)
  have hmean0 : ∀ t : ℤ, complexMean (fun n ω ↦ (ε n ω : ℂ)) μ t = 0 := fun t ↦ by
    simp only [complexMean_apply, integral_complex_ofReal, hε.integral_eq_zero t,
      Complex.ofReal_zero]
  have hcorr : ∀ s t : ℤ,
      complexAutoCorr (fun n ω ↦ (ε n ω : ℂ)) μ s t = if s = t then (σSq : ℂ) else 0 := by
    intro s t
    simp only [complexAutoCorr_apply, Complex.star_def, Complex.conj_ofReal]
    by_cases hst : s = t
    · subst hst
      have hsq : (fun ω ↦ (ε s ω : ℂ) * (ε s ω : ℂ)) = fun ω ↦ (((ε s ω) ^ 2 : ℝ) : ℂ) := by
        ext ω; push_cast; ring
      simp only [↓reduceIte, hsq, integral_complex_ofReal, hε.integral_sq_eq s]
    · have hmul : (fun ω ↦ (ε s ω : ℂ) * (ε t ω : ℂ)) = fun ω ↦ ((ε s ω * ε t ω : ℝ) : ℂ) := by
        ext ω; push_cast; ring
      simp only [hst, ↓reduceIte, hmul, integral_complex_ofReal, hε.integral_mul_eq_zero hst,
        Complex.ofReal_zero]
  refine ⟨hL2, fun t ↦ by rw [hmean0 t, hmean0 0], fun s t ↦ ?_⟩
  rw [hcorr s t, hcorr (s - t) 0]
  simp only [sub_eq_zero]

/-- Period-$2$ deterministically modulated Rademacher coordinate process on `ℤ → Bool`. -/
@[expose] def periodTwoModulatedRademacher (t : ℤ) (ω : ℤ → Bool) : ℂ :=
  (if Even t then (2 : ℂ) else (1 : ℂ)) * (rademacherCoordProcess t ω : ℂ)

/-- Unapplied definitional equality for `ProbabilityTheory.periodTwoModulatedRademacher`. -/
theorem periodTwoModulatedRademacher_def :
    periodTwoModulatedRademacher = fun (t : ℤ) (ω : ℤ → Bool) ↦
      (if Even t then (2 : ℂ) else (1 : ℂ)) * (rademacherCoordProcess t ω : ℂ) := rfl

@[simp, grind =]
theorem periodTwoModulatedRademacher_apply (t : ℤ) (ω : ℤ → Bool) :
    periodTwoModulatedRademacher t ω =
      (if Even t then (2 : ℂ) else (1 : ℂ)) * (rademacherCoordProcess t ω : ℂ) := rfl

/-- `periodTwoModulatedRademacher` is wide-sense cyclostationary with period $2$. -/
theorem isComplexWSCS_two_periodTwoModulatedRademacher :
    IsComplexWSCS 2 periodTwoModulatedRademacher
      (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) := by
  rw [periodTwoModulatedRademacher_def]
  refine isWhiteNoise_rademacherCoordProcess.isComplexWSS_ofReal.isComplexWSCS_mul_periodic
    (by decide : 0 < 2) fun t ↦ ?_
  have heven : Even (t + ((2 : ℕ) : ℤ)) ↔ Even t := by simp
  simp only [heven]

/-- `periodTwoModulatedRademacher` is not wide-sense cyclostationary with period $1$. -/
theorem not_isComplexWSCS_one_periodTwoModulatedRademacher :
    ¬ IsComplexWSCS 1 periodTwoModulatedRademacher
        (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  intro h1
  have hper := h1.autoCorr_periodic 0 0
  have hsq : ∀ (t : ℤ) (ω : ℤ → Bool),
      (rademacherCoordProcess t ω : ℂ) * star (rademacherCoordProcess t ω : ℂ) = 1 := by
    intro t ω; rw [rademacherCoordProcess_apply]; cases ω t <;> simp
  have h0 : complexAutoCorr periodTwoModulatedRademacher μ 0 0 = 4 := by
    simp only [complexAutoCorr_apply, periodTwoModulatedRademacher_apply, Even.zero, ↓reduceIte]
    have hpt : (fun ω : ℤ → Bool ↦ (2 * (rademacherCoordProcess 0 ω : ℂ)) *
        star (2 * (rademacherCoordProcess 0 ω : ℂ))) = fun _ ↦ (4 : ℂ) := by
      ext ω
      have hmul : (2 * (rademacherCoordProcess 0 ω : ℂ)) *
          star (2 * (rademacherCoordProcess 0 ω : ℂ)) = (2 * star (2 : ℂ)) *
          ((rademacherCoordProcess 0 ω : ℂ) * star (rademacherCoordProcess 0 ω : ℂ)) := by
        rw [star_mul']; ring
      rw [hmul, hsq 0 ω]; norm_num
    rw [hpt, integral_const, probReal_univ, one_smul]
  have h1_val :
      complexAutoCorr periodTwoModulatedRademacher μ (0 + (1 : ℕ)) (0 + (1 : ℕ)) = 1 := by
    simp only [Nat.cast_one, zero_add, complexAutoCorr_apply, periodTwoModulatedRademacher_apply,
      Int.not_even_one, ↓reduceIte, one_mul, hsq 1, integral_const, probReal_univ, one_smul]
  rw [h0, h1_val] at hper
  norm_num at hper

/-- `periodTwoModulatedRademacher` has minimal cyclostationary period strictly equal to $2$. -/
theorem hasMinCyclostationaryPeriod_two_periodTwoModulatedRademacher :
    HasMinCyclostationaryPeriod 2 periodTwoModulatedRademacher
      (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) := by
  refine ⟨isComplexWSCS_two_periodTwoModulatedRademacher, fun T' hpos hlt ↦ ?_⟩
  obtain rfl : T' = 1 := by omega
  exact not_isComplexWSCS_one_periodTwoModulatedRademacher

/-- Existential non-vacuity witness: there exists a nontrivial probability space and a
discrete-time complex process having minimal cyclostationary period strictly equal to $2$. -/
theorem exists_nontrivial_hasMinCyclostationaryPeriod_two :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (x : ℤ → Ω → ℂ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧ HasMinCyclostationaryPeriod 2 x μ :=
  ⟨ℤ → Bool, inferInstance, Measure.infinitePi (Function.const ℤ fairCoinMeasure),
    periodTwoModulatedRademacher, inferInstance, inferInstance,
    hasMinCyclostationaryPeriod_two_periodTwoModulatedRademacher⟩

end PeriodTwoWitness

end ProbabilityTheory
