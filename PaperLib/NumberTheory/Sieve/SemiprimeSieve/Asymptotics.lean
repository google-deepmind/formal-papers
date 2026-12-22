module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Functionals
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.NumberTheory.Sieve.CompositeConductorBV
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.MinorantEquidistribution
import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveProof
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Bombieri--Vinogradov, Motohashi, and Sono Sieve Asymptotics for $E_2$-Numbers

This module establishes unconditional base cases, hypothesis-sharpness counterexamples, the
dyadic prime Bombieri--Vinogradov theorem at level $1/2$ (`bombieri_vinogradov_primes_half` and
`bombieri_vinogradov_primes_of_le_half`), Motohashi's Bombieri--Vinogradov theorem for sifted
$E_2$-minorants at level $1/2$ (`motohashi_bombieri_vinogradov_semiprime_half` and
`motohashi_bombieri_vinogradov_semiprime_of_le_half`), and Sono's multidimensional finite-loss
asymptotic sieve evaluation for $E_2$-numbers (`sono_sieve_asymptotic`) together with its
positivity consequence (`eventually_sonoSieveSum_pos`), all strictly under standard Lean axioms.

## Main declarations

- Unconditional base cases, sharpness counterexamples, prime $\mathrm{BV}$, Motohashi $E_2$
  $\mathrm{BV}$, and Sono's sieve asymptotic (all under standard Lean axioms):
  `PaperLib.SemiprimeSieve.bombieriVinogradovPrimes_of_nonpos`,
  `PaperLib.SemiprimeSieve.bombieriVinogradovSemiprime_of_nonpos`,
  `PaperLib.SemiprimeSieve.sono_sieve_asymptotic_zero`,
  `PaperLib.SemiprimeSieve.not_isAdmissibleTuple_zero_one`,
  `PaperLib.SemiprimeSieve.not_exists_coprime_two_zero_one`,
  `PaperLib.SemiprimeSieve.not_bombieriVinogradovPrimes_of_four_le`,
  `PaperLib.SemiprimeSieve.bombieri_vinogradov_primes_half`,
  `PaperLib.SemiprimeSieve.bombieri_vinogradov_primes_of_le_half`,
  `PaperLib.SemiprimeSieve.motohashi_bombieri_vinogradov_semiprime_half`,
  `PaperLib.SemiprimeSieve.motohashi_bombieri_vinogradov_semiprime_of_le_half`,
  `PaperLib.SemiprimeSieve.sono_sieve_asymptotic`,
  `PaperLib.SemiprimeSieve.eventually_sonoSieveSum_pos`.

## References

- E. Bombieri (1965), *On the large sieve*, Mathematika **12**, 201--225.
- A. I. Vinogradov (1965), *The density hypothesis for Dirichlet $L$-series*, Izv. Akad. Nauk SSSR
  Ser. Mat. **29**, 903--934.
- Y. Motohashi (1976), *An induction principle for the generalization of Bombieri's prime number
  theorem*, Proc. Japan Acad. **52**, 273--275.
- K. Sono (2020), *Small gaps between the set of products of at most two primes*, J. Math. Soc.
  Japan **72**, 81--118.
-/

public section

open Filter Finset Topology PaperLib.NumberTheory.Sieve SemiprimeSieve
open scoped ContDiff DirichletCharacter

namespace PaperLib.SemiprimeSieve

/-! ### Unconditional base cases and hypothesis-sharpness counterexamples -/

private lemma nonpos_bv_bound {θ ε B : ℝ} (hθ : θ ≤ 0) (hε : 0 < ε) {N : ℕ} (hN : 2 ≤ N)
    (f : ℕ → ℝ) :
    ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (θ - ε)⌋₊, f q ≤ 1 * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  rw [Nat.floor_eq_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith only [hθ, hε])),
    Finset.Icc_eq_empty_of_lt one_pos, Finset.sum_empty]
  have : 0 < Real.log (N : ℝ) := Real.log_pos hN1; positivity

/-- Unconditional base case: for every nonpositive level $\theta \le 0$,
`SemiprimeSieve.BombieriVinogradovPrimes θ` holds under standard Lean axioms because the modulus
range $1 \le q \le \lfloor N^{\theta - \varepsilon} \rfloor_+$ is empty for $N \ge 2$ and
$\varepsilon > 0$. -/
theorem bombieriVinogradovPrimes_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    BombieriVinogradovPrimes θ := by
  rw [bombieriVinogradovPrimes_iff]
  exact fun _ hε _ _ ↦ ⟨1, zero_lt_one, fun _ hN ↦ nonpos_bv_bound hθ hε hN _⟩

/-- Unconditional base case: for every nonpositive level $\theta \le 0$,
`SemiprimeSieve.BombieriVinogradovSemiprime θ` holds under standard Lean axioms. -/
theorem bombieriVinogradovSemiprime_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    BombieriVinogradovSemiprime θ := by
  rw [bombieriVinogradovSemiprime_iff]
  exact fun _ _ _ _ hε _ _ ↦ ⟨1, zero_lt_one, fun _ hN ↦ nonpos_bv_bound hθ hε hN _⟩

/-- Unconditional base case: when the sieve profile $F$ vanishes identically, Sono's asymptotic
identity holds unconditionally under standard Lean axioms with both sides equal to $0$. -/
theorem sono_sieve_asymptotic_zero {k : ℕ} (h : Fin k → ℤ) (θ η δ : ℝ) (ν₀ : ℕ → ℤ) (ρ : ℕ) :
    Tendsto
      (fun N : ℕ ↦ sonoSieveSum h θ η δ (ν₀ N) ρ N 0 / sonoNormFactor k θ δ N)
      atTop
      (𝓝 (sonoFunctionalE k (θ - 2 * δ) η 0 -
        ((ρ : ℝ) * (θ - 2 * δ) / 2) * sonoIntegralI k 0)) := by
  simp only [sonoSieveSum_zero, zero_div, sonoFunctionalE_zero, sonoIntegralI_zero, mul_zero,
    sub_zero]
  exact tendsto_const_nhds

/-- Hypothesis-sharpness witness: the consecutive pair $h = (0, 1)$ is not admissible because it
covers both residue classes modulo $2$. -/
theorem not_isAdmissibleTuple_zero_one : ¬ IsAdmissibleTuple (![0, 1] : Fin 2 → ℤ) := by
  rw [isAdmissibleTuple_iff]
  rintro ⟨-, hmod⟩
  exact absurd (hmod 2 Nat.prime_two) (by decide)

/-- Hypothesis-sharpness witness for admissibility: for the non-admissible pair $h = (0, 1)$, no
integer $\nu_0 \in \mathbb{Z}$ makes both $\nu_0 + 0$ and $\nu_0 + 1$ coprime to $2$. -/
theorem not_exists_coprime_two_zero_one :
    ¬ ∃ ν₀ : ℤ, ∀ m : Fin 2, IsCoprime (ν₀ + ![0, 1] m) (2 : ℤ) := by
  rintro ⟨ν₀, hcop⟩
  have h0 : ¬ (2 : ℤ) ∣ ν₀ := (Nat.prime_iff_prime_int.mp Nat.prime_two).coprime_iff_not_dvd.mp
    (by simpa using (hcop 0).symm)
  have h1 : ¬ (2 : ℤ) ∣ (ν₀ + 1) :=
    (Nat.prime_iff_prime_int.mp Nat.prime_two).coprime_iff_not_dvd.mp
    (by simpa using (hcop 1).symm)
  omega

/-- Hypothesis-sharpness counterexample for the Bombieri--Vinogradov level bound: for
$\theta \ge 4$, `SemiprimeSieve.BombieriVinogradovPrimes θ` is false because every prime modulus
$q \in (4p, p^3]$ isolates a prime $p \in [p, 2p)$ in its own residue class with
$\pi^\flat(p; q, p) = 1$ while $\pi^\flat(p)/\varphi(q) \le 1/4$. -/
theorem not_bombieriVinogradovPrimes_of_four_le {θ : ℝ} (hθ : 4 ≤ θ) :
    ¬ BombieriVinogradovPrimes θ := by
  intro hbv_θ
  obtain ⟨C, hC_pos, hbound⟩ :=
    (bombieriVinogradovPrimes_iff 4).mp (BombieriVinogradovPrimes.mono hθ hbv_θ)
      1 zero_lt_one 1 zero_lt_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨p, hp_ge, hp_prime⟩ :=
    Nat.exists_infinite_primes (max 32 (⌈(16 * C + 48) / Real.log 2⌉₊ + 32))
  have hp32 : 32 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hspec := hbound p (by omega : 2 ≤ p)
  rw [show ((p : ℝ) ^ (4 - 1 : ℝ)) = ((p ^ 3 : ℕ) : ℝ) by norm_num,
    Nat.floor_natCast, Real.rpow_one] at hspec
  let S : Finset ℕ := (Finset.Ioc (4 * p) (p ^ 3)).filter Nat.Prime
  have hS_sub : S ⊆ Finset.Icc 1 (p ^ 3) := fun q hq ↦ by
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.mp hmem
    exact Finset.mem_Icc.mpr ⟨by omega, hq2⟩
  have hterm_ge : ∀ q ∈ S,
      (3 / 4 : ℝ) ≤ ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiFlatDiscrepancy p q := by
    intro q hq
    obtain ⟨hq_ioc, hq_prime⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_lo, _⟩ := Finset.mem_Ioc.mp hq_ioc
    rw [show (ArithmeticFunction.moebius q : ℝ) ^ 2 = 1 by
      rw [ArithmeticFunction.moebius_apply_prime hq_prime]; norm_num, one_mul]
    have hdisc := abs_piFlatMod_sub_le_maxPiFlatDiscrepancy p hq_prime.one_lt.le
      ((Nat.coprime_primes hp_prime hq_prime).mpr (by omega)).isCoprime
    have hmod_eq : piFlatMod p q (p : ℤ) = 1 := by
      rw [piFlatMod_def]
      have hset :
          (Finset.Ico p (2 * p)).filter (fun r : ℕ ↦ r.Prime ∧ (r : ℤ) ≡ (p : ℤ) [ZMOD q]) =
            {p} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
        refine ⟨fun ⟨⟨hr1, hr2⟩, _, hcong⟩ ↦ ?_,
          fun h ↦ by subst h; exact ⟨⟨le_rfl, by omega⟩, hp_prime, .refl _⟩⟩
        rcases Int.modEq_iff_dvd.mp hcong with ⟨k, hk⟩
        have hk0 : k = 0 := by rcases lt_trichotomy k 0 with _ | rfl | _ <;> nlinarith
        rw [hk0, mul_zero] at hk; omega
      rw [hset, Finset.card_singleton]
    have hflat_le : piFlat p ≤ p := by
      rw [piFlat_def]
      exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Ico]; omega)
    have hphi_ge : 4 * p ≤ q.totient := by rw [Nat.totient_prime hq_prime]; omega
    have hquot_le : (piFlat p : ℝ) / (q.totient : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < q.totient))]
      have h1 : (piFlat p : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hflat_le
      have h2 : 4 * (p : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast hphi_ge
      linarith only [h1, h2]
    rw [hmod_eq, Nat.cast_one] at hdisc
    exact le_trans (by rw [abs_of_nonneg (by linarith only [hquot_le])]; linarith only [hquot_le])
      hdisc
  have hsum_ge : (3 / 4 : ℝ) * (S.card : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 (p ^ 3),
        ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiFlatDiscrepancy p q :=
    (show (3 / 4 : ℝ) * (S.card : ℝ) = ∑ _ ∈ S, (3 / 4 : ℝ) by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]).trans_le
      ((Finset.sum_le_sum hterm_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun q _ _ ↦
        mul_nonneg (sq_nonneg _) (maxPiFlatDiscrepancy_nonneg p q)))
  have hcard_ge : (Nat.primeCounting (p ^ 3) : ℝ) - (4 * (p : ℝ)) ≤ (S.card : ℝ) := by
    have hsplit : S = ((Finset.Iic (p ^ 3)).filter Nat.Prime) \
        ((Finset.Iic (4 * p)).filter Nat.Prime) := by
      ext q; simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Iic]
      refine ⟨fun ⟨⟨h1, h2⟩, hpq⟩ ↦ ⟨⟨h2, hpq⟩, fun ⟨h3, _⟩ ↦ by omega⟩,
        fun ⟨⟨h2, hpq⟩, hn⟩ ↦ ⟨⟨by by_contra hle; exact hn ⟨by omega, hpq⟩, h2⟩, hpq⟩⟩
    have hpi_p3 : ((Finset.Iic (p ^ 3)).filter Nat.Prime).card = Nat.primeCounting (p ^ 3) := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range]
      exact ⟨fun ⟨h1, hpq⟩ ↦ ⟨by omega, hpq⟩, fun ⟨h1, hpq⟩ ↦ ⟨by omega, hpq⟩⟩
    have hpi_4p : ((Finset.Iic (4 * p)).filter Nat.Prime).card ≤ 4 * p :=
      (Finset.card_le_card fun q hq ↦ by
        obtain ⟨hle, hpr⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_Ioc.mpr ⟨hpr.pos, Finset.mem_Iic.mp hle⟩).trans_eq (by simp)
    have hsub_card := Nat.sub_le_iff_le_add.mp (hsplit ▸ Finset.le_card_sdiff _ _)
    have hnat : Nat.primeCounting (p ^ 3) ≤ S.card + 4 * p := by omega
    have hr : (Nat.primeCounting (p ^ 3) : ℝ) ≤ (S.card : ℝ) + 4 * (p : ℝ) := by exact_mod_cast hnat
    linarith only [hr]
  have hcheb := Chebyshev.pi_ge_of_four_le (n := p ^ 3)
    (le_trans (by decide : 4 ≤ 32 ^ 3) (Nat.pow_le_pow_left hp32 3))
  rw [show Real.log ((p ^ 3 : ℕ) : ℝ) = 3 * Real.log (p : ℝ) by
      rw [Nat.cast_pow, Real.log_pow]; ring,
    Nat.cast_pow] at hcheb
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlogp_le : Real.log (p : ℝ) ≤ (p : ℝ) :=
    (Real.log_le_sub_one_of_pos hp_pos).trans (by linarith)
  have hp_ge_B : ((16 * C + 48) / Real.log 2 : ℝ) < (p : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr (le_trans (le_max_right _ _) hp_ge)
    push_cast at h
    linarith only [h, Nat.le_ceil ((16 * C + 48) / Real.log 2)]
  have hmul_log : (3 / 4 : ℝ) * ((p : ℝ) ^ 3 * Real.log 2 / 3 - 4 * (p : ℝ) * Real.log (p : ℝ)) ≤
      C * (p : ℝ) := by
    have h1 : (p : ℝ) ^ 3 * Real.log 2 / 3 ≤
        (Nat.primeCounting (p ^ 3) : ℝ) * Real.log (p : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hcheb hlogp_pos.le
      have heq : (p : ℝ) ^ 3 * Real.log 2 / (3 * Real.log (p : ℝ)) * Real.log (p : ℝ) =
          (p : ℝ) ^ 3 * Real.log 2 / 3 := by field_simp [hlogp_pos.ne']
      linarith only [hm, heq]
    have h2 := mul_le_mul_of_nonneg_right hcard_ge hlogp_pos.le
    have h3 : (3 / 4 : ℝ) * ((S.card : ℝ) * Real.log (p : ℝ)) ≤ C * (p : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right (hsum_ge.trans hspec) hlogp_pos.le
      rw [div_mul_cancel₀ _ hlogp_pos.ne'] at hm; linarith only [hm]
    linarith only [h1, h2, h3]
  have hcub : 16 * (C * (p : ℝ) ^ 2) + 48 * (p : ℝ) ^ 2 < (p : ℝ) ^ 3 * Real.log 2 := by
    have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hlog2).mp hp_ge_B) (sq_pos_of_pos hp_pos)
    linarith only [hm]
  have hplog : (p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hlogp_le, hp_pos]
  have hcp : C * (p : ℝ) ≤ C * (p : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      nlinarith only [hp1]) hC_pos.le
  linarith only [hmul_log, hcub, hplog, hcp, mul_nonneg hC_pos.le (sq_nonneg (p : ℝ)),
    sq_nonneg (p : ℝ)]

/-! ### Unconditional Bombieri--Vinogradov theorem for primes (standard Lean axioms) -/

private lemma piFlatMod_eq_primeCountingMod_sub {N q : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    (piFlatMod N q a : ℝ) =
      (Nat.primeCountingMod ((2 * N - 1 : ℕ) : ℝ) q a : ℝ) -
        (Nat.primeCountingMod ((N - 1 : ℕ) : ℝ) q a : ℝ) := by
  have hsub :
      (Finset.Icc 1 (N - 1)).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)]) ⊆
        (Finset.Icc 1 (2 * N - 1)).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)]) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega))
  have hsdiff :
      (Finset.Ico N (2 * N)).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)]) =
        (Finset.Icc 1 (2 * N - 1)).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)]) \
          (Finset.Icc 1 (N - 1)).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)]) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hpN, hp2N⟩, hp, hmod⟩ ↦
        ⟨⟨⟨hp.one_le, by omega⟩, hp, hmod⟩, fun ⟨⟨_, hle⟩, _⟩ ↦ by omega⟩,
      fun ⟨⟨⟨_, hp2N⟩, hp, hmod⟩, hnot⟩ ↦ ?_⟩
    refine ⟨⟨?_, by omega⟩, hp, hmod⟩
    by_contra! hlt
    exact hnot ⟨⟨hp.one_le, by omega⟩, hp, hmod⟩
  have hnat :
      piFlatMod N q a =
        Nat.primeCountingMod ((2 * N - 1 : ℕ) : ℝ) q a -
          Nat.primeCountingMod ((N - 1 : ℕ) : ℝ) q a := by
    rw [piFlatMod_def, Nat.primeCountingMod_def, Nat.primeCountingMod_def,
      Nat.floor_natCast, Nat.floor_natCast, hsdiff, Finset.card_sdiff_of_subset hsub]
  have hle :
      Nat.primeCountingMod ((N - 1 : ℕ) : ℝ) q a ≤
        Nat.primeCountingMod ((2 * N - 1 : ℕ) : ℝ) q a := by
    rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def,
      Nat.floor_natCast, Nat.floor_natCast]
    exact Finset.card_le_card hsub
  rw [hnat, Nat.cast_sub hle]

private lemma piFlat_eq_piFlatMod_one (N : ℕ) : piFlat N = piFlatMod N 1 1 := by
  rw [piFlat_def, piFlatMod_def]; congr 1; ext p; simp [Int.ModEq]

private lemma maxPiFlatDiscrepancy_le_of_three_le {N q : ℕ} (hN : 3 ≤ N) (hq : 1 ≤ q) :
    let x : ℝ := ((2 * N - 1 : ℕ) : ℝ)
    let y : ℝ := ((N - 1 : ℕ) : ℝ)
    maxPiFlatDiscrepancy N q ≤
      2 * Nat.maxPrimeCountingLiModErrorInterval x q +
        (|(Nat.primeCountingMod x 1 1 : ℝ) -
            TauCeti.Real.logIntegral x / ((1 : ℕ).totient : ℝ)| +
          |(Nat.primeCountingMod y 1 1 : ℝ) -
            TauCeti.Real.logIntegral y / ((1 : ℕ).totient : ℝ)|) *
          (q.totient : ℝ)⁻¹ := by
  intro x y
  have hy2 : 2 ≤ y := by dsimp [y]; exact_mod_cast (by omega : 2 ≤ N - 1)
  have hyx : y ≤ x := by dsimp [x, y]; exact_mod_cast (by omega : N - 1 ≤ 2 * N - 1)
  have hx2 : 2 ≤ x := hy2.trans hyx
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  set B_q : ℝ :=
    2 * Nat.maxPrimeCountingLiModErrorInterval x q +
      (|(Nat.primeCountingMod x 1 1 : ℝ) -
          TauCeti.Real.logIntegral x / ((1 : ℕ).totient : ℝ)| +
        |(Nat.primeCountingMod y 1 1 : ℝ) -
          TauCeti.Real.logIntegral y / ((1 : ℕ).totient : ℝ)|) *
        (q.totient : ℝ)⁻¹
  have hB_nn : 0 ≤ B_q := by have := Nat.maxPrimeCountingLiModErrorInterval_nonneg x q; positivity
  rw [maxPiFlatDiscrepancy_def, ← Real.coe_toNNReal B_q hB_nn, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
  have ha_cop : IsCoprime (a : ℤ) (q : ℤ) := (Finset.mem_filter.mp ha).2.isCoprime
  have hEx := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    hx2 le_rfl hq ha_cop
  have hEy := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    hy2 hyx hq ha_cop
  have h1 : 1 ≤ N := by omega
  let Ex : ℝ :=
    (Nat.primeCountingMod x q a : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)
  let Ey : ℝ :=
    (Nat.primeCountingMod y q a : ℝ) - TauCeti.Real.logIntegral y / (q.totient : ℝ)
  let Sx : ℝ :=
    (Nat.primeCountingMod x 1 1 : ℝ) - TauCeti.Real.logIntegral x / ((1 : ℕ).totient : ℝ)
  let Sy : ℝ :=
    (Nat.primeCountingMod y 1 1 : ℝ) - TauCeti.Real.logIntegral y / ((1 : ℕ).totient : ℝ)
  have hid :
      (piFlatMod N q (a : ℤ) : ℝ) - (piFlat N : ℝ) / (q.totient : ℝ) =
        (Ex - Ey) - (Sx - Sy) / (q.totient : ℝ) := by
    dsimp [Ex, Ey, Sx, Sy]
    rw [piFlatMod_eq_primeCountingMod_sub h1 a, piFlat_eq_piFlatMod_one,
      piFlatMod_eq_primeCountingMod_sub h1 1]
    simp only [Nat.cast_one, div_one]
    field_simp [htot_pos.ne']; ring
  calc
    |(piFlatMod N q (a : ℤ) : ℝ) - (piFlat N : ℝ) / (q.totient : ℝ)|
      = |(Ex - Ey) - (Sx - Sy) / (q.totient : ℝ)| := by rw [hid]
    _ ≤ |Ex - Ey| + |(Sx - Sy) / (q.totient : ℝ)| :=
          abs_sub (Ex - Ey) ((Sx - Sy) / (q.totient : ℝ))
    _ = |Ex - Ey| + |Sx - Sy| / (q.totient : ℝ) := by rw [abs_div, abs_of_pos htot_pos]
    _ ≤ (|Ex| + |Ey|) + (|Sx| + |Sy|) * (q.totient : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          exact add_le_add (abs_sub Ex Ey)
            (mul_le_mul_of_nonneg_right (abs_sub Sx Sy) (inv_nonneg.mpr htot_pos.le))
    _ ≤ B_q := by dsimp [B_q, Ex, Ey, Sx, Sy] at *; linarith

private lemma maxPiFlatDiscrepancy_le_self (N q : ℕ) :
    maxPiFlatDiscrepancy N q ≤ (N : ℝ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [maxPiFlatDiscrepancy_zero]; exact Nat.cast_nonneg _
  rw [maxPiFlatDiscrepancy_def, ← Real.coe_toNNReal (N : ℝ) (Nat.cast_nonneg N), NNReal.coe_le_coe]
  refine Finset.sup_le fun a _ ↦ Real.toNNReal_le_toNNReal ?_
  have hpi : piFlat N ≤ N := by
    rw [piFlat_def]; exact (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Ico]; omega)
  have hmod : piFlatMod N q a ≤ N := by
    rw [piFlatMod_def]; exact (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Ico]; omega)
  have hqdiv : (piFlat N : ℝ) / (q.totient : ℝ) ≤ (N : ℝ) :=
    (_root_.div_le_self (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.totient_pos.mpr hq))).trans (Nat.cast_le.mpr hpi)
  rw [abs_le]
  have hmod_r : (piFlatMod N q a : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmod
  have hnn : (0 : ℝ) ≤ (piFlat N : ℝ) / (q.totient : ℝ) := by positivity
  constructor <;> linarith only [hmod_r, hqdiv, hnn]

private lemma moebius_sq_le_one_real (q : ℕ) : (ArithmeticFunction.moebius q : ℝ) ^ 2 ≤ 1 := by
  have hreal : (ArithmeticFunction.moebius q : ℝ) ^ 2 =
      ((ArithmeticFunction.moebius q : ℤ) ^ 2 : ℤ) := by push_cast; rfl
  rw [hreal, ArithmeticFunction.moebius_sq]; split_ifs <;> norm_num

private lemma small_N_fallback {N₀ N : ℕ} {ε B : ℝ} (hN2 : 2 ≤ N) (hN₀ : 2 ≤ N₀)
    (hN_le : N ≤ N₀) (hε : 0 < ε) (hB : 0 < B) {g : ℕ → ℝ}
    (hg_nn : ∀ q, 0 ≤ g q) (hg_le : ∀ q, g q ≤ (N : ℝ)) :
    (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
      ((ArithmeticFunction.moebius q : ℝ) ^ 2) * g q) ≤
        (((Real.log (N₀ : ℝ)) ^ B / 2) * ((N₀ : ℝ) ^ 2) + 1) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hN_le_N₀ : (N : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hN_le
  have hQ_le_N₀ : (⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊ : ℝ) ≤ (N₀ : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (by positivity) _)).trans
      (((Real.rpow_le_rpow_of_exponent_le hN1.le
        (by linarith only [hε] : (1 / 2 - ε : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)).trans hN_le_N₀)
  have hsum_small :
      (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
        ((ArithmeticFunction.moebius q : ℝ) ^ 2) * g q) ≤ (N₀ : ℝ) ^ 2 := by
    calc (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
            ((ArithmeticFunction.moebius q : ℝ) ^ 2) * g q)
        ≤ ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, g q :=
          Finset.sum_le_sum fun q _ ↦ mul_le_of_le_one_left (hg_nn q) (moebius_sq_le_one_real q)
      _ ≤ ((Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊).card : ℝ) * (N₀ : ℝ) :=
          (Finset.sum_le_sum fun q _ ↦ (hg_le q).trans hN_le_N₀).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (N₀ : ℝ) * (N₀ : ℝ) :=
          mul_le_mul_of_nonneg_right (by simpa using hQ_le_N₀) (Nat.cast_nonneg N₀)
      _ = (N₀ : ℝ) ^ 2 := by ring
  have hN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
  have hdiv_lb : 2 / (Real.log (N₀ : ℝ)) ^ B ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ B :=
    div_le_div₀ (by positivity) (by exact_mod_cast hN2) (Real.rpow_pos_of_pos hlogN_pos B)
      (Real.rpow_le_rpow hlogN_pos.le (Real.log_le_log (by positivity) hN_le_N₀) hB.le)
  let C_small : ℝ := ((Real.log (N₀ : ℝ)) ^ B / 2) * ((N₀ : ℝ) ^ 2) + 1
  calc (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
          ((ArithmeticFunction.moebius q : ℝ) ^ 2) * g q)
      ≤ (N₀ : ℝ) ^ 2 := hsum_small
    _ ≤ C_small * (2 / (Real.log (N₀ : ℝ)) ^ B) := by
        dsimp [C_small]
        have heq : (((Real.log (N₀ : ℝ)) ^ B / 2) * ((N₀ : ℝ) ^ 2)) *
            (2 / (Real.log (N₀ : ℝ)) ^ B) = (N₀ : ℝ) ^ 2 := by
          field_simp [(Real.rpow_pos_of_pos hN₀_pos B).ne']
        linarith only [heq, show (0 : ℝ) ≤ 2 / (Real.log (N₀ : ℝ)) ^ B by positivity]
    _ ≤ C_small * ((N : ℝ) / (Real.log (N : ℝ)) ^ B) :=
        mul_le_mul_of_nonneg_left hdiv_lb (by positivity)
    _ = C_small * (N : ℝ) / (Real.log (N : ℝ)) ^ B := mul_div_assoc' _ _ _

/-- **Bombieri--Vinogradov theorem for dyadic prime counts at level $1/2$**
(Bombieri 1965, *Mathematika* 12, 201--225, Theorem 4; A. I. Vinogradov 1965, *Izv. Akad. Nauk SSSR
Ser. Mat.* 29, 903--934; in the dyadic squarefree-modulus normalization of K. Sono 2020, *J. Math.
Soc. Japan* 72, 81--118, eq. (1.12)), proved unconditionally under standard Lean axioms from
full-moduli Bombieri--Vinogradov (`Nat.exists_bombieri_vinogradov_primeCountingMod`) and
Siegel--Walfisz (`Nat.exists_abs_primeCountingMod_sub_logIntegral_le`). -/
theorem bombieri_vinogradov_primes_half : BombieriVinogradovPrimes (1 / 2) := by
  rw [bombieriVinogradovPrimes_iff]
  intro ε hε B hB
  obtain ⟨B₁, hB₁, C₁, hC₁, hBV⟩ := Nat.exists_bombieri_vinogradov_primeCountingMod B hB
  obtain ⟨c₃, hc₃, hSW_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C₂, hC₂, hSW⟩ := hSW_all 1 one_pos
  obtain ⟨K, hK, hK_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le
      (c₃ / Real.sqrt 2) (B + 1) (by positivity)
  obtain ⟨X₀, hX₀, hlog_thr⟩ :=
    Real.exists_threshold_rpow_log_le B₁ (min ε (1 / 4)) (lt_min hε (by norm_num))
  let N₀ : ℕ := max 16 ⌈X₀⌉₊
  let C_big : ℝ := 4 * C₁ + 72 * C₂ * K
  let C_small : ℝ := ((Real.log (N₀ : ℝ)) ^ B / 2) * ((N₀ : ℝ) ^ 2) + 1
  refine ⟨max C_big C_small, lt_max_of_lt_left (by positivity), fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hsum_drop :
      (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
        ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiFlatDiscrepancy N q) ≤
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, maxPiFlatDiscrepancy N q :=
    Finset.sum_le_sum fun q _ ↦
      mul_le_of_le_one_left (maxPiFlatDiscrepancy_nonneg N q) (moebius_sq_le_one_real q)
  by_cases hbig : N₀ ≤ N
  · have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hbig
    have hN16r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hX₀_le_N : X₀ ≤ (N : ℝ) :=
      (Nat.le_ceil X₀).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hbig))
    let x : ℝ := ((2 * N - 1 : ℕ) : ℝ)
    let y : ℝ := ((N - 1 : ℕ) : ℝ)
    have hx_eq : x = 2 * (N : ℝ) - 1 := by
      dsimp [x]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hy_eq : y = (N : ℝ) - 1 := by
      dsimp [y]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hNx : (N : ℝ) ≤ x := by linarith only [hN16r, hx_eq]
    have hx_le_2N : x ≤ 2 * (N : ℝ) := by linarith only [hx_eq]
    have hy2 : 2 ≤ y := by linarith only [hN16r, hy_eq]
    have hyx : y ≤ x := by linarith only [hN16r, hx_eq, hy_eq]
    have hx2 : 2 ≤ x := hy2.trans hyx
    have hx_X₀ : X₀ ≤ x := hX₀_le_N.trans hNx
    have hx1 : 1 ≤ x := by linarith only [hx2]
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx2])
    have hlogx_B₁ : (Real.log x) ^ B₁ ≤ x ^ min ε (1 / 4) := hlog_thr x hx_X₀
    have hQ_bv : (N : ℝ) ^ (1 / 2 - ε) ≤ Real.sqrt x / (Real.log x) ^ B₁ := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B₁), Real.sqrt_eq_rpow]
      rcases le_or_gt (1 / 2 - ε) 0 with hle0 | hpos0
      · have hNrpow : (N : ℝ) ^ (1 / 2 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hN1.le hle0
        have hmin_le : x ^ min ε (1 / 4) ≤ x ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 ((min_le_right _ _).trans (by norm_num))
        calc (N : ℝ) ^ (1 / 2 - ε) * (Real.log x) ^ B₁
            ≤ 1 * (Real.log x) ^ B₁ := mul_le_mul_of_nonneg_right hNrpow (by positivity)
          _ = (Real.log x) ^ B₁ := one_mul _
          _ ≤ x ^ min ε (1 / 4) := hlogx_B₁
          _ ≤ x ^ (1 / 2 : ℝ) := hmin_le
      · have hNrpow : (N : ℝ) ^ (1 / 2 - ε) ≤ x ^ (1 / 2 - ε) :=
          Real.rpow_le_rpow (by positivity) hNx hpos0.le
        have hexp_le : (1 / 2 - ε) + min ε (1 / 4) ≤ (1 / 2 : ℝ) := by
          linarith only [min_le_left ε (1 / 4)]
        calc (N : ℝ) ^ (1 / 2 - ε) * (Real.log x) ^ B₁
            ≤ x ^ (1 / 2 - ε) * x ^ min ε (1 / 4) :=
              mul_le_mul hNrpow hlogx_B₁ (by positivity) (by positivity)
          _ = x ^ ((1 / 2 - ε) + min ε (1 / 4)) :=
              (Real.rpow_add (by linarith only [hx2] : 0 < x) (1 / 2 - ε) (min ε (1 / 4))).symm
          _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
    let Sx : ℝ :=
      |(Nat.primeCountingMod x 1 1 : ℝ) - TauCeti.Real.logIntegral x / ((1 : ℕ).totient : ℝ)|
    let Sy : ℝ :=
      |(Nat.primeCountingMod y 1 1 : ℝ) - TauCeti.Real.logIntegral y / ((1 : ℕ).totient : ℝ)|
    have hsum_split :
        (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, maxPiFlatDiscrepancy N q) ≤
          2 * (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
              Nat.maxPrimeCountingLiModErrorInterval x q) +
            (Sx + Sy) * ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, (q.totient : ℝ)⁻¹ := by
      calc (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, maxPiFlatDiscrepancy N q)
          ≤ ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
              (2 * Nat.maxPrimeCountingLiModErrorInterval x q + (Sx + Sy) * (q.totient : ℝ)⁻¹) :=
            Finset.sum_le_sum fun q hq ↦
              maxPiFlatDiscrepancy_le_of_three_le (by omega) (Finset.mem_Icc.mp hq).left
        _ = 2 * (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
                Nat.maxPrimeCountingLiModErrorInterval x q) +
              (Sx + Sy) * ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, (q.totient : ℝ)⁻¹ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have ht1 :
        2 * (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
            Nat.maxPrimeCountingLiModErrorInterval x q) ≤
          4 * C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
      have hbv := hBV x hx2 ((N : ℝ) ^ (1 / 2 - ε)) hQ_bv
      have hdiv_le : C₁ * x / (Real.log x) ^ B ≤ C₁ * (2 * (N : ℝ)) / (Real.log (N : ℝ)) ^ B :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx_le_2N hC₁.le)
          (Real.rpow_pos_of_pos hlogN_pos B)
          (Real.rpow_le_rpow hlogN_pos.le (Real.log_le_log (by linarith only [hN1]) hNx) hB.le)
      have hmul2 := mul_le_mul_of_nonneg_left (hbv.trans hdiv_le) zero_le_two
      linarith only [hmul2, show 2 * (C₁ * (2 * (N : ℝ)) / (Real.log (N : ℝ)) ^ B) =
        4 * C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ B by ring]
    have hsqrtN_le_y : Real.sqrt (N : ℝ) ≤ y :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hy2], by nlinarith only [hN16r, hy_eq]⟩
    have hlogy_ge_one : 1 ≤ Real.log y := by
      have h3y : Real.exp 1 ≤ y :=
        Real.exp_one_lt_three.le.trans (by linarith only [hN16r, hy_eq])
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3y
    have hlogN_ge_one : 1 ≤ Real.log (N : ℝ) :=
      hlogy_ge_one.trans (Real.log_le_log (by linarith only [hy2]) (by linarith only [hy_eq]))
    have hlogx_ge_one : 1 ≤ Real.log x :=
      hlogy_ge_one.trans (Real.log_le_log (by linarith only [hy2]) hyx)
    have hsqrt_log_y : Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 2 ≤ Real.sqrt (Real.log y) := by
      have hlog_div : Real.log (N : ℝ) / 2 ≤ Real.log y := by
        rw [← Real.log_sqrt (by positivity)]
        exact Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsqrtN_le_y
      rw [← Real.sqrt_div hlogN_pos.le]
      exact Real.sqrt_le_sqrt hlog_div
    have hsqrt_log_x : Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 2 ≤ Real.sqrt (Real.log x) :=
      hsqrt_log_y.trans (Real.sqrt_le_sqrt (Real.log_le_log (by linarith only [hy2]) hyx))
    have hSW_bd : ∀ {z M : ℝ}, 2 ≤ z → z ≤ M → 1 ≤ Real.log z →
        Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 2 ≤ Real.sqrt (Real.log z) →
        |(Nat.primeCountingMod z 1 1 : ℝ) - TauCeti.Real.logIntegral z / ((1 : ℕ).totient : ℝ)| ≤
          C₂ * M * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ))) :=
      fun {z M} hz2 hzM hlogz hsqz ↦ by
        have hsw := hSW z hz2 1 le_rfl (by simpa [Real.rpow_one] using hlogz) 1 isCoprime_one_left
        have hexp : Real.exp (-c₃ * Real.sqrt (Real.log z)) ≤
            Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ))) :=
          Real.exp_le_exp.mpr (by
            have hm := mul_le_mul_of_nonneg_left hsqz hc₃.le
            linarith only [hm, show c₃ * (Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 2) =
              (c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ)) by ring])
        exact hsw.trans (mul_le_mul (mul_le_mul_of_nonneg_left hzM hC₂.le) hexp
          (Real.exp_pos _).le (mul_nonneg hC₂.le (by linarith only [hz2, hzM])))
    have hSx_bd : Sx ≤ C₂ * (2 * (N : ℝ)) *
        Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ))) :=
      hSW_bd hx2 hx_le_2N hlogx_ge_one hsqrt_log_x
    have hSy_bd : Sy ≤ C₂ * (N : ℝ) *
        Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ))) :=
      hSW_bd hy2 (by linarith only [hy_eq]) hlogy_ge_one hsqrt_log_y
    have htot_sum :
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, (q.totient : ℝ)⁻¹ ≤ 24 * Real.log (N : ℝ) := by
      have h1 := Nat.sum_Icc_inv_totient_le ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊
      rcases Nat.eq_zero_or_pos ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊ with h0 | hQ_pos
      · rw [h0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]; positivity
      · have hQ_le_N : (⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊ : ℝ) ≤ (N : ℝ) :=
          (Nat.floor_le (Real.rpow_nonneg (by positivity) _)).trans
            ((Real.rpow_le_rpow_of_exponent_le hN1.le
              (by linarith only [hε] : (1 / 2 - ε : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
        linarith only [h1, hlogN_ge_one, Real.log_le_log (Nat.cast_pos.mpr hQ_pos) hQ_le_N]
    have hK_N : Real.log (N : ℝ) * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ))) ≤
        K / (Real.log (N : ℝ)) ^ B := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos B)]
      calc Real.log (N : ℝ) * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ))) *
            (Real.log (N : ℝ)) ^ B
          = (Real.log (N : ℝ)) ^ (B + 1) *
              Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ))) := by
            rw [Real.rpow_add hlogN_pos, Real.rpow_one]; ring
        _ ≤ K := hK_bd (N : ℝ) (by linarith only [hN16r])
    have ht2 : (Sx + Sy) * ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, (q.totient : ℝ)⁻¹ ≤
        72 * C₂ * K * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
      have hS_sum : Sx + Sy ≤
          3 * C₂ * (N : ℝ) * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ))) := by
        linarith
      calc _ ≤ (3 * C₂ * (N : ℝ) * Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ)))) *
            (24 * Real.log (N : ℝ)) :=
          mul_le_mul hS_sum htot_sum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 72 * C₂ * (N : ℝ) * (Real.log (N : ℝ) *
            Real.exp (-(c₃ / Real.sqrt 2) * Real.sqrt (Real.log (N : ℝ)))) := by ring
        _ ≤ 72 * C₂ * (N : ℝ) * (K / (Real.log (N : ℝ)) ^ B) :=
            mul_le_mul_of_nonneg_left hK_N (by positivity)
        _ = 72 * C₂ * K * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring
    calc (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
          ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiFlatDiscrepancy N q)
        ≤ ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, maxPiFlatDiscrepancy N q := hsum_drop
      _ ≤ 2 * (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
            Nat.maxPrimeCountingLiModErrorInterval x q) +
          (Sx + Sy) * ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, (q.totient : ℝ)⁻¹ := hsum_split
      _ ≤ C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
          dsimp [C_big]
          linarith [show (4 * C₁ + 72 * C₂ * K) * (N : ℝ) / (Real.log (N : ℝ)) ^ B =
            4 * C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ B +
              72 * C₂ * K * (N : ℝ) / (Real.log (N : ℝ)) ^ B by ring]
      _ ≤ max C_big C_small * (N : ℝ) / (Real.log (N : ℝ)) ^ B :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N)) (by positivity)
  · push Not at hbig
    have hfb := small_N_fallback hN (by omega : 2 ≤ N₀) hbig.le hε hB
      (maxPiFlatDiscrepancy_nonneg N) (maxPiFlatDiscrepancy_le_self N)
    exact hfb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg N)) (by positivity))

/-- Unconditional prime Bombieri--Vinogradov distribution $\mathrm{BV}[\theta, \mathcal{P}]$ for
every $\theta \le 1/2$, proved under standard Lean axioms. -/
theorem bombieri_vinogradov_primes_of_le_half {θ : ℝ} (hθ : θ ≤ 1 / 2) :
    BombieriVinogradovPrimes θ :=
  BombieriVinogradovPrimes.mono hθ bombieri_vinogradov_primes_half

/-! ### Unconditional Motohashi theorem for $E_2$-minorants (standard Lean axioms) -/

private lemma nat_log_two_add_two_le {N n : ℕ} (hN16 : 16 ≤ N) (hn : n ≤ 4 * N) :
    ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 5 * Real.log (N : ℝ) := by
  have hexp2 : Real.exp 2 ≤ (N : ℝ) := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 : (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    have hN16r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith only [hN16r, h1, h2]
  have hlogN2 : 2 ≤ Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hexp2
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.log_zero_right, zero_add, Nat.cast_ofNat]; linarith only [hlogN2]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (N : ℝ) ^ 2 := by
    have hnat : 2 ^ Nat.log 2 n ≤ N ^ 2 :=
      (Nat.pow_log_le_self 2 hn_pos.ne').trans (hn.trans (by nlinarith only [hN16]))
    exact_mod_cast hnat
  have hmul : (Nat.log 2 n : ℝ) * Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h1
  push_cast; nlinarith only [hmul, hlog2, hlogN2]

private lemma four_le_floor_sqrt {N : ℕ} (hN16 : 16 ≤ N) : 4 ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ :=
  Nat.le_floor <| by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have hN16r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    push_cast; linarith only [hN16r]

private lemma log_floor_sqrt_ge {N : ℕ} (hN16 : 16 ≤ N) :
    (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) := by
  let L₀ : ℕ := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hL₀_4 : 4 ≤ L₀ := four_le_floor_sqrt hN16
  have hL₀_4r : (4 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀_4
  have hN_le : (N : ℝ) ≤ (L₀ : ℝ) ^ 3 := by
    have h1 : (N : ℝ) ^ (1 / 2 : ℝ) < (L₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hcub : (4 : ℝ) * (L₀ : ℝ) ^ 2 ≤ (L₀ : ℝ) ^ 3 := by
      nlinarith only [hL₀_4r, sq_nonneg (L₀ : ℝ)]
    nlinarith only [hL₀_4r, h1, hsq, hcub, Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 2 : ℝ)]
  have hlog_le : Real.log (N : ℝ) ≤ 3 * Real.log (L₀ : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hN_le
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  linarith only [hlog_le]

private lemma exp6_le_bounds {N : ℕ} (hNexp6 : Real.exp 6 ≤ (N : ℝ)) :
    16 ≤ N ∧ 6 ≤ Real.log (N : ℝ) ∧ 4 ≤ ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
  have h16 : (16 : ℝ) ≤ Real.exp 6 := by
    calc (16 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
      _ = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
  have hN16 : 16 ≤ N := by exact_mod_cast h16.trans hNexp6
  have hlog6 : 6 ≤ Real.log (N : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 6) hNexp6
  exact ⟨hN16, hlog6, four_le_floor_sqrt hN16⟩

private lemma sum_Icc_inv_totient_bilinearBetaSum_le
    {N Q : ℕ} (hNexp6 : Real.exp 6 ≤ (N : ℝ)) (hQ1 : 1 ≤ Q) (hQN : Q ≤ N)
    {η ε B C_sw2 c₃ K_sw : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 4) (_hε : 0 < ε) (hB : 0 < B)
    (hC_sw2 : 0 < C_sw2) (hc₃ : 0 < c₃) (hQ_rpow : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ε))
    (hSW : ∀ (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ (B + 6) →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C_sw2 * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
    (hK_sw : (Real.log (N : ℝ)) ^ (3 * B + 14) *
      Real.exp (-(c₃ / Real.sqrt 3) * Real.sqrt (Real.log (N : ℝ))) ≤ K_sw)
    (hlog_thr : (Real.log (N : ℝ)) ^ (B + 9) ≤ (N : ℝ) ^ (min (η / 2) ε)) :
    (∑ q ∈ Finset.Icc 2 Q, (q.totient : ℝ)⁻¹ *
      ∑ d ∈ q.divisors.erase 1,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          (‖bilinearBetaSum N η χ (2 * N)‖ + ‖bilinearBetaSum N η χ N‖)) ≤
      (128 * C_sw2 * K_sw + 5120000 * 3 ^ (B + 6) + 4480000) *
        (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  obtain ⟨hN16, hlogN6, hL₀_4⟩ := exp6_le_bounds hNexp6
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by linarith only [hlogN6]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN6]
  let L₀ : ℕ := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hlogL₀_ge : (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log (L₀ : ℝ) := log_floor_sqrt_ge hN16
  have hlogL₀_2 : 2 ≤ Real.log (L₀ : ℝ) := by linarith only [hlogN6, hlogL₀_ge]
  have hlogL₀_le_N : Real.log (L₀ : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < L₀)) <|
      (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  let f (d : ℕ) : ℝ :=
    ∑ χ ∈ prim d, (‖bilinearBetaSum N η χ (2 * N)‖ + ‖bilinearBetaSum N η χ N‖)
  have hf_nn : ∀ d, 0 ≤ f d := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hdiv_sum :
      (∑ q ∈ Finset.Icc 2 Q, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, f d) ≤
        4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * f d :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
      fun _ _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hf_nn _)).trans
      (Chebyshev.sum_Icc_inv_totient_sum_divisors_erase_one_le hQ1 hf_nn)
  let B_sw : ℝ := B + 6
  have hB_sw_pos : 0 < B_sw := by positivity
  have hL_pow_2 : 2 ≤ (Real.log (L₀ : ℝ)) ^ B_sw := by
    have h1 : (2 : ℝ) ^ (6 : ℝ) ≤ (Real.log (L₀ : ℝ)) ^ B_sw :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2)
        (by dsimp [B_sw]; linarith)).trans
        (Real.rpow_le_rpow (by positivity) hlogL₀_2 hB_sw_pos.le)
    linarith [show (2 : ℝ) ^ (6 : ℝ) = 64 by norm_num]
  let P₀ : ℕ := ⌊(Real.log (L₀ : ℝ)) ^ B_sw⌋₊
  have hP₀_1 : 1 ≤ P₀ :=
    Nat.le_floor (by simpa using (by linarith : (1 : ℝ) ≤ (Real.log (L₀ : ℝ)) ^ B_sw))
  have hP₀_le : (P₀ : ℝ) ≤ (Real.log (L₀ : ℝ)) ^ B_sw := Nat.floor_le (by positivity)
  have hP₀_ge_N : (1 / (2 * 3 ^ B_sw)) * (Real.log (N : ℝ)) ^ B_sw ≤ (P₀ : ℝ) := by
    have hP₀_ge : (1 / 2 : ℝ) * (Real.log (L₀ : ℝ)) ^ B_sw ≤ (P₀ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Real.log (L₀ : ℝ)) ^ B_sw)]
    have h3 : ((1 / 3 : ℝ) * Real.log (N : ℝ)) ^ B_sw ≤ (Real.log (L₀ : ℝ)) ^ B_sw :=
      Real.rpow_le_rpow (by positivity) hlogL₀_ge hB_sw_pos.le
    rw [Real.mul_rpow (by positivity) hlogN_pos.le, one_div, Real.inv_rpow (by norm_num)] at h3
    nlinarith [show (1 / (2 * (3 : ℝ) ^ B_sw)) * (Real.log (N : ℝ)) ^ B_sw =
      (1 / 2 : ℝ) * (((3 : ℝ) ^ B_sw)⁻¹ * (Real.log (N : ℝ)) ^ B_sw) by ring]
  have hQ_log : 4 * (1 + Real.log (Q : ℝ)) ≤ 8 * Real.log (N : ℝ) := by
    linarith [Real.log_le_log (Nat.cast_pos.mpr hQ1) (Nat.cast_le.mpr hQN)]
  have hsm :
      ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
        16 * C_sw2 * (P₀ : ℝ) ^ 2 * (N : ℝ) * Real.log (N : ℝ) *
          Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ))) := by
    have hper : ∀ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
        16 * C_sw2 * (P₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) *
          Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ))) := fun d hd ↦ by
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_P₀ : d ≤ P₀ := (Finset.mem_Icc.mp hd).2.trans (min_le_right _ _)
      have hd_L₀ : (d : ℝ) ≤ (Real.log (L₀ : ℝ)) ^ B_sw := (Nat.cast_le.mpr hd_P₀).trans hP₀_le
      have hchi : ∀ χ ∈ prim d, ‖bilinearBetaSum N η χ (2 * N)‖ + ‖bilinearBetaSum N η χ N‖ ≤
          16 * C_sw2 * (P₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) *
            Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ))) := fun χ hχ ↦ by
        have : NeZero d := ⟨by omega⟩
        have hχ_ne : χ ≠ 1 := fun h1 ↦ by
          have hc1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
          rw [(DirichletCharacter.isPrimitive_def χ).mp (Finset.mem_filter.mp hχ).2] at hc1; omega
        have hb2N := norm_bilinearBetaSum_le_sw (η := η) hN16 (by omega : N ≤ 2 * N) le_rfl
          hB_sw_pos hC_sw2 hc₃ hSW hd2 hχ_ne hd_L₀
        have hbN := norm_bilinearBetaSum_le_sw (η := η) hN16 le_rfl (by omega : N ≤ 2 * N)
          hB_sw_pos hC_sw2 hc₃ hSW hd2 hχ_ne hd_L₀
        have hd_r : (d : ℝ) ≤ (P₀ : ℝ) := Nat.cast_le.mpr hd_P₀
        exact ((add_le_add hb2N hbN).trans_eq (by ring) :
          _ ≤ 16 * C_sw2 * (d : ℝ) * (N : ℝ) * Real.log (N : ℝ) *
            Real.exp (-c₃ * Real.sqrt (Real.log (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ)))).trans
          (by gcongr)
      calc (d.totient : ℝ)⁻¹ * f d
          ≤ ((d.totient : ℝ)⁻¹ * ((prim d).card : ℝ)) * _ := by
            dsimp [f]; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by simpa using Finset.sum_le_sum hchi) (by positivity)
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right
            (Chebyshev.inv_totient_mul_card_primitive_le_one (by omega : 1 ≤ d)) (by positivity)
        _ = _ := one_mul _
    have hcard : ((Finset.Icc 2 (min Q P₀)).card : ℝ) ≤ (P₀ : ℝ) :=
      Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega)
    calc ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d
        ≤ ((Finset.Icc 2 (min Q P₀)).card : ℝ) *
            (16 * C_sw2 * (P₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) *
              Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ)))) :=
          (Finset.sum_le_sum hper).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (P₀ : ℝ) *
            (16 * C_sw2 * (P₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) *
              Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 16 * C_sw2 * (P₀ : ℝ) ^ 2 * (N : ℝ) * Real.log (N : ℝ) *
            Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ))) := by ring
  have hsm_outer :
      4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d ≤
        128 * C_sw2 * K_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    have hP₀_N : (P₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ B_sw :=
      hP₀_le.trans (Real.rpow_le_rpow (by positivity) hlogL₀_le_N hB_sw_pos.le)
    have hexp_le : Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ))) ≤
        Real.exp (-(c₃ / Real.sqrt 3) * Real.sqrt (Real.log (N : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 3 ≤ Real.sqrt (Real.log (L₀ : ℝ)) := by
        rw [← Real.sqrt_div hlogN_pos.le]
        exact Real.sqrt_le_sqrt (by linarith [(show Real.log (N : ℝ) / 3 =
          (1 / 3 : ℝ) * Real.log (N : ℝ) by ring)])
      nlinarith [(show c₃ / Real.sqrt 3 * Real.sqrt (Real.log (N : ℝ)) =
        c₃ * (Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 3) by ring)]
    have hpow_tot : (Real.log (N : ℝ)) ^ B * ((P₀ : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 *
        Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ)))) ≤ K_sw := by
      have hP2 : (P₀ : ℝ) ^ 2 ≤ ((Real.log (N : ℝ)) ^ B_sw) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hP₀_N 2
      have hrp : (Real.log (N : ℝ)) ^ B * (((Real.log (N : ℝ)) ^ B_sw) ^ 2 *
          (Real.log (N : ℝ)) ^ 2) = (Real.log (N : ℝ)) ^ (3 * B + 14) := by
        rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ B_sw) 2, ← Real.rpow_mul hlogN_pos.le,
          ← Real.rpow_natCast (Real.log (N : ℝ)) 2, ← Real.rpow_add hlogN_pos,
          ← Real.rpow_add hlogN_pos]
        congr 1; dsimp [B_sw]; ring
      calc _ ≤ (Real.log (N : ℝ)) ^ B * (((Real.log (N : ℝ)) ^ B_sw) ^ 2 *
              (Real.log (N : ℝ)) ^ 2 *
              Real.exp (-(c₃ / Real.sqrt 3) * Real.sqrt (Real.log (N : ℝ)))) := by gcongr
        _ = (Real.log (N : ℝ)) ^ (3 * B + 14) *
              Real.exp (-(c₃ / Real.sqrt 3) * Real.sqrt (Real.log (N : ℝ))) := by
            rw [← mul_assoc, hrp]
        _ ≤ K_sw := hK_sw
    calc 4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d
        ≤ (8 * Real.log (N : ℝ)) * (16 * C_sw2 * (P₀ : ℝ) ^ 2 * (N : ℝ) * Real.log (N : ℝ) *
            Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ)))) :=
          mul_le_mul hQ_log hsm (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 128 * C_sw2 * (N : ℝ) * ((P₀ : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 *
            Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ)))) := by ring
      _ ≤ 128 * C_sw2 * (N : ℝ) * (K_sw / (Real.log (N : ℝ)) ^ B) := by
          gcongr
          exact (le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos B)).mpr (by linarith [hpow_tot])
      _ = 128 * C_sw2 * K_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring
  let δ := min (η / 2) ε
  have hδ_eta : δ ≤ η / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε := min_le_right _ _
  let M_min : ℕ := ⌊(N : ℝ) ^ η⌋₊
  let M_star : ℕ := ⌈2 * (N : ℝ) ^ (1 - η)⌉₊
  have hMmin_pos : 1 ≤ M_min := Nat.le_floor (by simpa using Real.one_le_rpow hN1 hη₀.le)
  have hMmin_le : (M_min : ℝ) ≤ (N : ℝ) ^ η := Nat.floor_le (by positivity)
  have hMstar_ge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (M_star : ℝ) :=
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 / 2 : ℝ) ≤ 1 - η)).trans
      (by linarith [Real.rpow_pos_of_pos hN_pos (1 - η)])).trans (Nat.le_ceil _)
  have hMstar_lt : 2 * (N : ℝ) ^ (1 - η) < (M_star : ℝ) + 1 :=
    (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hMstar_le_4N : M_star ≤ 4 * N := by
    have h1 : (M_star : ℝ) < 2 * (N : ℝ) ^ (1 - η) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (N : ℝ) ^ (1 - η) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hη₀])).trans_eq (Real.rpow_one _)
    exact_mod_cast (by linarith only [h1, h2, hN1] : (M_star : ℝ) ≤ 4 * (N : ℝ))
  have hMstar_le_3rpow : (M_star : ℝ) ≤ 3 * (N : ℝ) ^ (1 - η) := by
    have h1 : (M_star : ℝ) < 2 * (N : ℝ) ^ (1 - η) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ (N : ℝ) ^ (1 - η) := Real.one_le_rpow hN1 (by linarith only [hη₁])
    linarith only [h1, h2]
  have hX_ls : ∀ X : ℕ, N ≤ X → X ≤ 2 * N →
      ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖bilinearBetaSum N η χ X‖ ≤
        40000 * (Real.log (N : ℝ)) ^ 4 * (2 * (N : ℝ) / (P₀ : ℝ) + 7 * (N : ℝ) ^ (1 - δ)) :=
    fun X _ hX2N ↦ by
      have hls :
          ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ *
            ∑ χ ∈ prim d, ‖bilinearBetaSum N η χ X‖ ≤
          64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) *
            (((Nat.log 2 X + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ)) *
            ((X : ℝ) / (P₀ : ℝ) + 2 * Real.sqrt ((X : ℝ) * (M_star : ℝ)) +
              (Q : ℝ) * Real.sqrt (X : ℝ)) :=
        sum_Ioc_inv_totient_norm_bilinearBetaSum_le (Q := Q) (X := X)
          hP₀_1 hMmin_pos hMmin_le hMstar_ge hMstar_lt
      have hl1 := nat_log_two_add_two_le hN16 hMstar_le_4N
      have hl2 := nat_log_two_add_two_le hN16 (by omega : X ≤ 4 * N)
      have hl3 : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 5 * Real.log (N : ℝ) :=
        (Nat.cast_le.mpr (by omega : Nat.log 2 Q + 1 ≤ Nat.log 2 Q + 2)).trans
          (nat_log_two_add_two_le hN16 (by omega : Q ≤ 4 * N))
      have hpref : 64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) *
          (((Nat.log 2 X + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ)) ≤
            40000 * (Real.log (N : ℝ)) ^ 4 :=
        (by gcongr : _ ≤ 64 * (5 * Real.log (N : ℝ)) * ((5 * Real.log (N : ℝ)) ^ 2 *
          (5 * Real.log (N : ℝ)))).trans_eq (by ring)
      have hX_r : (X : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hX2N
      have h1_err : (X : ℝ) / (P₀ : ℝ) ≤ 2 * (N : ℝ) / (P₀ : ℝ) := by gcongr
      have h2_err : 2 * Real.sqrt ((X : ℝ) * (M_star : ℝ)) ≤ 5 * (N : ℝ) ^ (1 - δ) := by
        have hprod : (X : ℝ) * (M_star : ℝ) ≤ 6 * (N : ℝ) ^ (2 - η) := by
          calc (X : ℝ) * (M_star : ℝ) ≤ (2 * (N : ℝ)) * (3 * (N : ℝ) ^ (1 - η)) := by gcongr
            _ = 6 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - η)) := by rw [Real.rpow_one]; ring
            _ = 6 * (N : ℝ) ^ (2 - η) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
        have hsq : Real.sqrt ((X : ℝ) * (M_star : ℝ)) ≤ 2.5 * (N : ℝ) ^ (1 - η / 2) := by
          have h6 : Real.sqrt 6 ≤ 2.5 := by rw [Real.sqrt_le_iff]; norm_num
          calc Real.sqrt ((X : ℝ) * (M_star : ℝ)) ≤ Real.sqrt (6 * (N : ℝ) ^ (2 - η)) :=
                Real.sqrt_le_sqrt hprod
            _ = Real.sqrt 6 * ((N : ℝ) ^ (2 - η)) ^ (1 / 2 : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ (2 - η))]
            _ = Real.sqrt 6 * (N : ℝ) ^ (1 - η / 2) := by
                rw [← Real.rpow_mul hN_pos.le]; congr 2; ring
            _ ≤ 2.5 * (N : ℝ) ^ (1 - η / 2) := by gcongr
        have hpow := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 1 - η / 2 ≤ 1 - δ)
        linarith only [hsq, mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2.5)]
      have h3_err : (Q : ℝ) * Real.sqrt (X : ℝ) ≤ 2 * (N : ℝ) ^ (1 - δ) := by
        have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        have hsqX : Real.sqrt (X : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          calc Real.sqrt (X : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt hX_r
            _ = Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
            _ ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        calc (Q : ℝ) * Real.sqrt (X : ℝ)
            ≤ (N : ℝ) ^ (1 / 2 - ε) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
          _ = 2 * ((N : ℝ) ^ (1 / 2 - ε) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * (N : ℝ) ^ (1 - ε) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
          _ ≤ 2 * (N : ℝ) ^ (1 - δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) zero_le_two
      exact hls.trans (mul_le_mul hpref (by linarith only [h1_err, h2_err, h3_err])
        (by positivity) (by positivity))
  have hlg :
      ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d ≤
        80000 * (Real.log (N : ℝ)) ^ 4 * (2 * (N : ℝ) / (P₀ : ℝ) + 7 * (N : ℝ) ^ (1 - δ)) := by
    have hsplit_f :
        ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d =
          (∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ *
            ∑ χ ∈ prim d, ‖bilinearBetaSum N η χ (2 * N)‖) +
          (∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ *
            ∑ χ ∈ prim d, ‖bilinearBetaSum N η χ N‖) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by dsimp [f]; rw [← mul_add, ← Finset.sum_add_distrib]
    rw [hsplit_f]
    linarith [hX_ls (2 * N) (by omega) le_rfl, hX_ls N le_rfl (by omega)]
  have hlg_outer :
      4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d ≤
        (5120000 * 3 ^ B_sw + 4480000) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    have hP₀_div : (Real.log (N : ℝ)) ^ 5 / (P₀ : ℝ) ≤ 2 * 3 ^ B_sw / (Real.log (N : ℝ)) ^ B := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (P₀ : ℝ)) (Real.rpow_pos_of_pos hlogN_pos B)]
      have h5B : (Real.log (N : ℝ)) ^ 5 * (Real.log (N : ℝ)) ^ B ≤ (Real.log (N : ℝ)) ^ B_sw := by
        rw [← Real.rpow_natCast (Real.log (N : ℝ)) 5, ← Real.rpow_add hlogN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hlogN1 (by dsimp [B_sw]; linarith)
      have hPmul : (Real.log (N : ℝ)) ^ B_sw ≤ (P₀ : ℝ) * (2 * 3 ^ B_sw) := by
        have h := mul_le_mul_of_nonneg_right hP₀_ge_N (by positivity : 0 ≤ 2 * (3 : ℝ) ^ B_sw)
        have heq : 1 / (2 * (3 : ℝ) ^ B_sw) * (Real.log (N : ℝ)) ^ B_sw * (2 * (3 : ℝ) ^ B_sw) =
            (Real.log (N : ℝ)) ^ B_sw := by field_simp
        linarith
      linarith
    have hpow5B :
        (Real.log (N : ℝ)) ^ 5 * (N : ℝ) ^ (1 - δ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos B)]
      have h1 : (Real.log (N : ℝ)) ^ 5 * (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) ^ δ := by
        rw [← Real.rpow_natCast (Real.log (N : ℝ)) 5, ← Real.rpow_add hlogN_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hlogN1 (by push_cast; linarith)).trans hlog_thr
      calc (Real.log (N : ℝ)) ^ 5 * (N : ℝ) ^ (1 - δ) * (Real.log (N : ℝ)) ^ B
          = ((Real.log (N : ℝ)) ^ 5 * (Real.log (N : ℝ)) ^ B) * (N : ℝ) ^ (1 - δ) := by ring
        _ ≤ (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) := by gcongr
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
    have hterm1 : (8 * Real.log (N : ℝ)) *
        (80000 * (Real.log (N : ℝ)) ^ 4 * (2 * (N : ℝ) / (P₀ : ℝ))) ≤
        5120000 * 3 ^ B_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
      calc _ = 1280000 * (N : ℝ) * ((Real.log (N : ℝ)) ^ 5 / (P₀ : ℝ)) := by ring
        _ ≤ 1280000 * (N : ℝ) * (2 * 3 ^ B_sw / (Real.log (N : ℝ)) ^ B) := by gcongr
        _ = 2560000 * 3 ^ B_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring
        _ ≤ 5120000 * 3 ^ B_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
            have : (0 : ℝ) ≤ 3 ^ B_sw := by positivity
            gcongr; norm_num
    have hterm2 : (8 * Real.log (N : ℝ)) *
        (80000 * (Real.log (N : ℝ)) ^ 4 * (7 * (N : ℝ) ^ (1 - δ))) ≤
        4480000 * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
      calc _ = 4480000 * ((Real.log (N : ℝ)) ^ 5 * (N : ℝ) ^ (1 - δ)) := by ring
        _ ≤ 4480000 * ((N : ℝ) / (Real.log (N : ℝ)) ^ B) := by gcongr
        _ = _ := by ring
    calc 4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d
        ≤ (8 * Real.log (N : ℝ)) *
            (80000 * (Real.log (N : ℝ)) ^ 4 * (2 * (N : ℝ) / (P₀ : ℝ) + 7 * (N : ℝ) ^ (1 - δ))) :=
          mul_le_mul hQ_log hlg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (8 * Real.log (N : ℝ)) *
              (80000 * (Real.log (N : ℝ)) ^ 4 * (2 * (N : ℝ) / (P₀ : ℝ))) +
            (8 * Real.log (N : ℝ)) *
              (80000 * (Real.log (N : ℝ)) ^ 4 * (7 * (N : ℝ) ^ (1 - δ))) := by ring
      _ ≤ 5120000 * 3 ^ B_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ B +
            4480000 * (N : ℝ) / (Real.log (N : ℝ)) ^ B := add_le_add hterm1 hterm2
      _ = (5120000 * 3 ^ B_sw + 4480000) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring
  have hsplit_sum :
      ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * f d ≤
        (∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d) +
          ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d := by
    have hsub : Finset.Icc 2 Q ⊆ Finset.Icc 2 (min Q P₀) ∪ Finset.Ioc P₀ Q := fun d hd ↦ by
      obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      by_cases hle : d ≤ P₀
      · exact Or.inl ⟨hd1, le_min hd2 hle⟩
      · exact Or.inr ⟨not_le.mp hle, hd2⟩
    have hdisj : Disjoint (Finset.Icc 2 (min Q P₀)) (Finset.Ioc P₀ Q) :=
      Finset.disjoint_left.mpr fun d hd1 hd2 ↦ by
        have := (Finset.mem_Icc.mp hd1).right; have := (Finset.mem_Ioc.mp hd2).left; omega
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
      mul_nonneg (by positivity) (hf_nn d)
  calc ∑ q ∈ Finset.Icc 2 Q, (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors.erase 1, f d
      ≤ 4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * f d := hdiv_sum
    _ ≤ 4 * (1 + Real.log (Q : ℝ)) *
          ((∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d) +
            ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d) :=
        mul_le_mul_of_nonneg_left hsplit_sum (by positivity)
    _ = 4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Icc 2 (min Q P₀), (d.totient : ℝ)⁻¹ * f d +
          4 * (1 + Real.log (Q : ℝ)) * ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ * f d := by ring
    _ ≤ 128 * C_sw2 * K_sw * (N : ℝ) / (Real.log (N : ℝ)) ^ B +
          (5120000 * 3 ^ B_sw + 4480000) * (N : ℝ) / (Real.log (N : ℝ)) ^ B :=
        add_le_add hsm_outer hlg_outer
    _ = (128 * C_sw2 * K_sw + 5120000 * 3 ^ (B + 6) + 4480000) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ B := by dsimp [B_sw]; ring

private lemma sum_Icc_inv_totient_correction_le
    {N Q : ℕ} (hNexp6 : Real.exp 6 ≤ (N : ℝ)) (hQ1 : 1 ≤ Q) (hQN : Q ≤ N)
    {η ε B C_sw1 c_sw : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 4) (hε : 0 < ε) (_hB : 0 < B)
    (hC_sw1 : 0 < C_sw1) (hc_sw : 0 < c_sw) (hQ_rpow : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ε))
    (hSW_psi : ∀ (x : ℝ), 3 ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ (2 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖Chebyshev.psiTwist χ x‖ ≤ C_sw1 * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    (hlog_thr : (Real.log (N : ℝ)) ^ (B + 9) ≤ (N : ℝ) ^ (min (η / 2) ε)) :
    (∑ q ∈ Finset.Icc 2 Q, (q.totient : ℝ)⁻¹ *
      ∑ d ∈ q.divisors.erase 1,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          ∑ p₁ ∈ q.primeFactors.filter
              (fun p₁ ↦ ¬ p₁ ∣ d ∧ (N : ℝ) ^ η < (p₁ : ℝ) ∧
                (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)),
            ‖∑ p₂ ∈ (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter
                Nat.Prime,
              χ (p₂ : ZMod d)‖) ≤
      (73728 * (C_sw1 + 2 + 3 * (2 ^ 20 : ℝ))) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  obtain ⟨hN16, hlogN6, hL₀_4⟩ := exp6_le_bounds hNexp6
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by linarith only [hlogN6]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN6]
  let M₀ : ℕ := ⌊(N : ℝ) ^ η⌋₊
  let L₀ : ℕ := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hM₀_1 : 1 ≤ M₀ := Nat.le_floor (by simpa using Real.one_le_rpow hN1 hη₀.le)
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  let H (p₁ d : ℕ) : ℝ :=
    ∑ χ ∈ prim d,
      ‖∑ p₂ ∈ (Finset.Ioc (max (N / p₁) L₀) (2 * N / p₁)).filter Nat.Prime, χ (p₂ : ZMod d)‖
  have hH_nn : ∀ p₁ d, 0 ≤ H p₁ d := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let P_q (q d : ℕ) : Finset ℕ :=
    q.primeFactors.filter (fun p₁ ↦ ¬ p₁ ∣ d ∧ (N : ℝ) ^ η < (p₁ : ℝ) ∧
      (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
  have hrewrite :
      (∑ q ∈ Finset.Icc 2 Q, (q.totient : ℝ)⁻¹ *
        ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d, ∑ p₁ ∈ P_q q d,
          ‖∑ p₂ ∈ (Finset.Ioc (max (N / p₁) L₀) (2 * N / p₁)).filter Nat.Prime, χ (p₂ : ZMod d)‖) =
        ∑ q ∈ Finset.Icc 2 Q, ∑ d ∈ q.divisors.erase 1, ∑ p₁ ∈ P_q q d,
          (q.totient : ℝ)⁻¹ * H p₁ d := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [Finset.sum_comm, Finset.mul_sum]
  rw [hrewrite]
  let S_L := (Finset.Icc 2 Q).sigma fun q ↦ (q.divisors.erase 1).sigma fun d ↦ P_q q d
  let S_R := (Finset.Ioc M₀ L₀).sigma fun p₁ ↦ (Finset.Icc 2 (Q / p₁)).sigma fun d ↦ Finset.Icc 1 Q
  let φ : (Σ _q : ℕ, Σ _d : ℕ, ℕ) → (Σ _p₁ : ℕ, Σ _d : ℕ, ℕ) :=
    fun x ↦ ⟨x.2.2, ⟨x.2.1, x.1 / (x.2.2 * x.2.1)⟩⟩
  have hmaps : ∀ x ∈ S_L, φ x ∈ S_R := fun x hx ↦ by
    rcases Finset.mem_sigma.mp hx with ⟨hqI, hdp⟩
    rcases Finset.mem_sigma.mp hdp with ⟨hd_mem, hp_mem⟩
    rcases Finset.mem_Icc.mp hqI with ⟨hq2, hqQ⟩
    have hd_ne1 := (Finset.mem_erase.mp hd_mem).1
    have hd_div := (Finset.mem_erase.mp hd_mem).2
    have hp_mem' := Finset.mem_filter.mp hp_mem
    have hp_pr : x.2.2.Prime := Nat.prime_of_mem_primeFactors hp_mem'.1
    have hmul_dvd : x.2.2 * x.2.1 ∣ x.1 :=
      (hp_pr.coprime_iff_not_dvd.mpr hp_mem'.2.1).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp_mem'.1) (Nat.dvd_of_mem_divisors hd_div)
    have hdm : x.2.2 * x.2.1 ≤ Q := (Nat.le_of_dvd (by omega) hmul_dvd).trans hqQ
    have h2_d : 2 ≤ x.2.1 := by have := Nat.pos_of_mem_divisors hd_div; omega
    simp only [φ, S_R, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨⟨(Nat.floor_lt (by positivity)).mpr hp_mem'.2.2.1, Nat.le_floor hp_mem'.2.2.2⟩,
      ⟨h2_d, (Nat.le_div_iff_mul_le hp_pr.pos).mpr (mul_comm x.2.1 x.2.2 ▸ hdm)⟩,
      Nat.div_pos (Nat.le_of_dvd (by omega) hmul_dvd)
        (mul_pos hp_pr.pos (Nat.pos_of_mem_divisors hd_div)), (Nat.div_le_self _ _).trans hqQ⟩
  have hinj : Set.InjOn φ (S_L : Set (Σ _q : ℕ, Σ _d : ℕ, ℕ)) := by
    rintro ⟨q₁, d₁, p₁⟩ hx₁ ⟨q₂, d₂, p₂⟩ hx₂ heq
    have hd₁ := Nat.dvd_of_mem_divisors
      (Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).2).1).2
    have hd₂ := Nat.dvd_of_mem_divisors
      (Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).2).1).2
    have hp₁_m := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).2).2
    have hp₂_m := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).2).2
    have hm₁ : p₁ * d₁ ∣ q₁ := ((Nat.prime_of_mem_primeFactors hp₁_m.1).coprime_iff_not_dvd.mpr
      hp₁_m.2.1).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp₁_m.1) hd₁
    have hm₂ : p₂ * d₂ ∣ q₂ := ((Nat.prime_of_mem_primeFactors hp₂_m.1).coprime_iff_not_dvd.mpr
      hp₂_m.2.1).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp₂_m.1) hd₂
    have ep : p₁ = p₂ := congrArg Sigma.fst heq; subst ep
    have heq2 : (⟨d₁, q₁ / (p₁ * d₁)⟩ : Σ _ : ℕ, ℕ) = ⟨d₂, q₂ / (p₁ * d₂)⟩ :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    have ed : d₁ = d₂ := congrArg Sigma.fst heq2; subst ed
    have em : q₁ / (p₁ * d₁) = q₂ / (p₁ * d₁) := eq_of_heq (Sigma.ext_iff.mp heq2).2
    have eq_q : q₁ = q₂ := by rw [← Nat.mul_div_cancel' hm₁, em, Nat.mul_div_cancel' hm₂]
    subst eq_q; rfl
  have hpt_le : ∀ x ∈ S_L, (x.1.totient : ℝ)⁻¹ * H x.2.2 x.2.1 ≤
      2 * ((φ x).1 : ℝ)⁻¹ * ((φ x).2.1.totient : ℝ)⁻¹ * ((φ x).2.2.totient : ℝ)⁻¹ *
        H (φ x).1 (φ x).2.1 := fun x hx ↦ by
    rcases Finset.mem_sigma.mp hx with ⟨hqI, hdp⟩
    rcases Finset.mem_sigma.mp hdp with ⟨hd_mem, hp_mem⟩
    have hq2 : 2 ≤ x.1 := (Finset.mem_Icc.mp hqI).1
    have hd_div := (Finset.mem_erase.mp hd_mem).2
    have hp_m := Finset.mem_filter.mp hp_mem
    have hp_pr := Nat.prime_of_mem_primeFactors hp_m.1
    have hmul_dvd : x.2.2 * x.2.1 ∣ x.1 :=
      (hp_pr.coprime_iff_not_dvd.mpr hp_m.2.1).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp_m.1) (Nat.dvd_of_mem_divisors hd_div)
    let m := x.1 / (x.2.2 * x.2.1)
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hmul_dvd)
      (mul_pos hp_pr.pos (Nat.pos_of_mem_divisors hd_div))
    have htot_lb : x.2.2.totient * x.2.1.totient * m.totient ≤ x.1.totient := by
      rw [show x.1 = x.2.2 * (x.2.1 * m) from by rw [← mul_assoc]; exact
        (Nat.mul_div_cancel' hmul_dvd).symm, mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.totient_super_multiplicative x.2.1 m)).trans
        (Nat.totient_super_multiplicative _ _)
    have hp_tot : x.snd.snd ≤ 2 * x.snd.snd.totient := by
      rw [Nat.totient_prime hp_pr]; have := hp_pr.two_le; omega
    have htp_pos : (0 : ℝ) < (x.snd.snd.totient : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hp_pr.pos)
    have htot_pos : (0 : ℝ) < (x.snd.snd.totient : ℝ) * x.snd.fst.totient * m.totient := by
      have := Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd_div)
      have := Nat.totient_pos.mpr hm1; positivity
    have h1 : (x.fst.totient : ℝ)⁻¹ ≤
        (x.snd.snd.totient : ℝ)⁻¹ * (x.snd.fst.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ := by
      rw [← mul_inv, ← mul_inv]; exact inv_anti₀ htot_pos (by exact_mod_cast htot_lb)
    have h2 : (x.snd.snd.totient : ℝ)⁻¹ ≤ 2 * (x.snd.snd : ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ htp_pos, mul_assoc, mul_comm _ (x.snd.snd.totient : ℝ),
        ← mul_assoc, le_mul_inv_iff₀ (Nat.cast_pos.mpr hp_pr.pos), one_mul]
      exact_mod_cast hp_tot
    dsimp [φ]; exact mul_le_mul_of_nonneg_right (h1.trans (by gcongr)) (hH_nn _ _)
  have hL_to_R :
      (∑ q ∈ Finset.Icc 2 Q, ∑ d ∈ q.divisors.erase 1, ∑ p₁ ∈ P_q q d,
          (q.totient : ℝ)⁻¹ * H p₁ d) ≤
        2 * (∑ m ∈ Finset.Icc 1 Q, (m.totient : ℝ)⁻¹) *
          ∑ p₁ ∈ Finset.Ioc M₀ L₀, (p₁ : ℝ)⁻¹ *
            ∑ d ∈ Finset.Icc 2 (Q / p₁), (d.totient : ℝ)⁻¹ * H p₁ d := by
    have hRHS_eq :
        (∑ y ∈ S_R, 2 * (y.1 : ℝ)⁻¹ * (y.2.1.totient : ℝ)⁻¹ * (y.2.2.totient : ℝ)⁻¹ * H y.1 y.2.1) =
          2 * (∑ m ∈ Finset.Icc 1 Q, (m.totient : ℝ)⁻¹) *
            ∑ p₁ ∈ Finset.Ioc M₀ L₀, (p₁ : ℝ)⁻¹ *
              ∑ d ∈ Finset.Icc 2 (Q / p₁), (d.totient : ℝ)⁻¹ * H p₁ d := by
      dsimp only [S_R]; rw [Finset.sum_sigma]; simp_rw [Finset.sum_sigma]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    calc _ = ∑ x ∈ S_L, (x.1.totient : ℝ)⁻¹ * H x.2.2 x.2.1 := by
          dsimp only [S_L]; symm; rw [Finset.sum_sigma]
          exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_sigma _ _ _
      _ ≤ ∑ x ∈ S_L, 2 * ((φ x).1 : ℝ)⁻¹ * ((φ x).2.1.totient : ℝ)⁻¹ *
            ((φ x).2.2.totient : ℝ)⁻¹ * H (φ x).1 (φ x).2.1 := Finset.sum_le_sum hpt_le
      _ = ∑ y ∈ S_L.image φ, 2 * (y.1 : ℝ)⁻¹ * (y.2.1.totient : ℝ)⁻¹ *
            (y.2.2.totient : ℝ)⁻¹ * H y.1 y.2.1 :=
          (Finset.sum_image (f := fun y : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦
            2 * (y.1 : ℝ)⁻¹ * (y.2.1.totient : ℝ)⁻¹ * (y.2.2.totient : ℝ)⁻¹ * H y.1 y.2.1)
            (fun x hx y hy h ↦ hinj hx hy h)).symm
      _ ≤ ∑ y ∈ S_R, 2 * (y.1 : ℝ)⁻¹ * (y.2.1.totient : ℝ)⁻¹ *
            (y.2.2.totient : ℝ)⁻¹ * H y.1 y.2.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hmaps x hx)
            fun _ _ _ ↦ by positivity
      _ = _ := hRHS_eq
  let C₀ : ℝ := C_sw1 + 2 + 3 * (2 ^ 20 : ℝ)
  have hinner_p₁ : ∀ p₁ ∈ Finset.Ioc M₀ L₀,
      ∑ d ∈ Finset.Icc 2 (Q / p₁), (d.totient : ℝ)⁻¹ * H p₁ d ≤
        768 * C₀ * (N : ℝ) * (p₁ : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ 7 := fun p₁ hp₁ ↦ by
    rcases Finset.mem_Ioc.mp hp₁ with ⟨hp₁_lo, hp₁_hi⟩
    have hp₁_pos : 0 < p₁ := lt_of_le_of_lt (Nat.zero_le M₀) hp₁_lo
    have hp₁_2 : 2 ≤ p₁ := by
      have h1 : (N : ℝ) ^ η < (p₁ : ℝ) := (Nat.floor_lt (by positivity)).mp hp₁_lo
      have h2 : (1 : ℝ) < (N : ℝ) ^ η :=
        Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) hη₀
      exact Nat.succ_le_of_lt (Nat.one_lt_cast.mp (h2.trans h1))
    let L := max (N / p₁) L₀
    let U := 2 * N / p₁
    have hL3 : 3 ≤ L := le_trans (by omega : 3 ≤ L₀) (le_max_right _ _)
    have hp₁_sq : (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      (Nat.cast_le.mpr hp₁_hi).trans (Nat.floor_le (by positivity))
    have hLU : L ≤ U := by
      refine max_le (Nat.div_le_div_right (by omega)) ?_
      rw [Nat.le_div_iff_mul_le hp₁_pos]
      have h1 : (L₀ : ℝ) * (p₁ : ℝ) ≤ (N : ℝ) :=
        (mul_le_mul (Nat.floor_le (by positivity)) hp₁_sq (by positivity) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hN_pos, add_halves, Real.rpow_one])
      exact (by exact_mod_cast h1 : L₀ * p₁ ≤ N).trans (by omega)
    have hDL : ((Q / p₁ : ℕ) : ℝ) ≤ Real.sqrt (L : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hQ_sq : (Q : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact hQ_rpow.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hε]))
      have hD_le : ((Q / p₁ : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / (p₁ : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr hp₁_pos)).mpr
          ((by exact_mod_cast Nat.div_mul_le_self Q p₁ : ((Q / p₁ : ℕ) : ℝ) * (p₁ : ℝ) ≤ Q).trans
            hQ_sq)
      have hD_sq : ((Q / p₁ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) / (2 * (p₁ : ℝ)) := by
        have hp₁_2r : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_2
        calc ((Q / p₁ : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt (N : ℝ) / (p₁ : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hD_le 2
          _ = (N : ℝ) / ((p₁ : ℝ) * (p₁ : ℝ)) := by rw [div_pow, Real.sq_sqrt hN_pos.le, sq]
          _ ≤ (N : ℝ) / (2 * (p₁ : ℝ)) := by gcongr
      have hN_div_ge : (N : ℝ) / (2 * (p₁ : ℝ)) ≤ ((N / p₁ : ℕ) : ℝ) := by
        have hlt : (N : ℝ) / (p₁ : ℝ) - 1 < ((N / p₁ : ℕ) : ℝ) := by
          have h2 : (N : ℝ) < (((N / p₁ : ℕ) : ℝ) + 1) * (p₁ : ℝ) := by
            have h := Nat.cast_lt (α := ℝ).mpr (Nat.lt_mul_div_succ N hp₁_pos)
            push_cast at h; nlinarith only [h]
          linarith only [(div_lt_iff₀ (Nat.cast_pos.mpr hp₁_pos)).mpr h2]
        have h4N : 4 ≤ Real.sqrt (N : ℝ) :=
          (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by
            have hN16r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
            linarith only [hN16r])
        have hp₁_sqrt : (p₁ : ℝ) ≤ Real.sqrt (N : ℝ) := by rwa [Real.sqrt_eq_rpow]
        have hge2 : (2 : ℝ) ≤ (N : ℝ) / (2 * (p₁ : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith only [h4N, hp₁_sqrt, Real.mul_self_sqrt hN_pos.le, Nat.cast_nonneg (α := ℝ) p₁]
        linarith only [hlt, hge2, show (N : ℝ) / (p₁ : ℝ) = 2 * ((N : ℝ) / (2 * (p₁ : ℝ))) by ring]
      exact hD_sq.trans (hN_div_ge.trans (Nat.cast_le.mpr (le_max_left (N / p₁) L₀)))
    have habel : ∑ d ∈ Finset.Icc 2 (Q / p₁), (d.totient : ℝ)⁻¹ * H p₁ d ≤
        3 * C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 := by
      simpa [H, prim, C₀, L, U] using
        sum_Icc_inv_totient_sum_Ioc_prime_le hC_sw1 hc_sw hSW_psi hL3 hLU hDL
    have hU_le : (U : ℝ) ≤ 2 * (N : ℝ) * (p₁ : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr hp₁_pos)]
      exact_mod_cast Nat.div_mul_le_self (2 * N) p₁
    have hU3 : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 3 ≤ U)
    have hlogU_le : Real.log (U : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ N))
      have hU2N : (U : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.div_le_self (2 * N) p₁
      calc Real.log (U : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
            Real.log_le_log (by linarith only [hU3]) hU2N
        _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul two_ne_zero hN_pos.ne'
        _ ≤ 2 * Real.log (N : ℝ) := by linarith only [hlog2]
    have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by linarith only [hU3])
    calc _ ≤ 3 * C₀ * (2 * (N : ℝ) * (p₁ : ℝ)⁻¹) * (2 * Real.log (N : ℝ)) ^ 7 :=
          habel.trans (by gcongr)
      _ = 768 * C₀ * (N : ℝ) * (p₁ : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ 7 := by ring
  have hp₁_sum :
      ∑ p₁ ∈ Finset.Ioc M₀ L₀, (p₁ : ℝ)⁻¹ *
          ∑ d ∈ Finset.Icc 2 (Q / p₁), (d.totient : ℝ)⁻¹ * H p₁ d ≤
        1536 * C₀ * (N : ℝ) ^ (1 - η) * (Real.log (N : ℝ)) ^ 7 := by
    have hinv_sq : ∑ p₁ ∈ Finset.Ioc M₀ L₀, ((p₁ : ℝ) ^ 2)⁻¹ ≤ 2 * (N : ℝ) ^ (-η) := by
      have hge : (1 / 2 : ℝ) * (N : ℝ) ^ η ≤ (M₀ : ℝ) := by
        have hM₀_r : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_1
        linarith only [Nat.lt_floor_add_one ((N : ℝ) ^ η), hM₀_r]
      calc ∑ p₁ ∈ Finset.Ioc M₀ L₀, ((p₁ : ℝ) ^ 2)⁻¹ ≤ (M₀ : ℝ)⁻¹ := sum_Ioc_inv_sq_le hM₀_1
        _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ η)⁻¹ := inv_anti₀ (by positivity) hge
        _ = 2 * (N : ℝ) ^ (-η) := by rw [Real.rpow_neg hN_pos.le, mul_inv]; ring
    calc _ ≤ ∑ p₁ ∈ Finset.Ioc M₀ L₀,
            (p₁ : ℝ)⁻¹ * (768 * C₀ * (N : ℝ) * (p₁ : ℝ)⁻¹ * (Real.log (N : ℝ)) ^ 7) :=
          Finset.sum_le_sum fun p₁ hp₁ ↦
            mul_le_mul_of_nonneg_left (hinner_p₁ p₁ hp₁) (by positivity)
      _ = (768 * C₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ 7) *
            ∑ p₁ ∈ Finset.Ioc M₀ L₀, ((p₁ : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p₁ _ ↦ by rw [sq, mul_inv]; ring
      _ ≤ (768 * C₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ 7) * (2 * (N : ℝ) ^ (-η)) :=
          mul_le_mul_of_nonneg_left hinv_sq (by positivity)
      _ = 1536 * C₀ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-η)) * (Real.log (N : ℝ)) ^ 7 := by
          rw [Real.rpow_one]; ring
      _ = 1536 * C₀ * (N : ℝ) ^ (1 - η) * (Real.log (N : ℝ)) ^ 7 := by
          rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
  have htot_Q : 2 * ∑ m ∈ Finset.Icc 1 Q, (m.totient : ℝ)⁻¹ ≤ 48 * Real.log (N : ℝ) := by
    have := Nat.sum_Icc_inv_totient_le Q
    have := Real.log_le_log (Nat.cast_pos.mpr hQ1) (Nat.cast_le.mpr hQN)
    linarith
  have hpow8 : (N : ℝ) ^ (1 - η) * (Real.log (N : ℝ)) ^ 8 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    let δ := min (η / 2) ε
    have hδη : δ ≤ η := (min_le_left _ _).trans (by linarith)
    have hNpow : (N : ℝ) ^ (1 - η) ≤ (N : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos B)]
    have hlog8B : (Real.log (N : ℝ)) ^ 8 * (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) ^ δ := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) 8, ← Real.rpow_add hlogN_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hlogN1 (by push_cast; linarith)).trans hlog_thr
    calc (N : ℝ) ^ (1 - η) * (Real.log (N : ℝ)) ^ 8 * (Real.log (N : ℝ)) ^ B
        ≤ (N : ℝ) ^ (1 - δ) * ((Real.log (N : ℝ)) ^ 8 * (Real.log (N : ℝ)) ^ B) := by
          rw [mul_assoc]; gcongr
      _ ≤ (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ := by gcongr
      _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
  calc _ ≤ 2 * (∑ m ∈ Finset.Icc 1 Q, (m.totient : ℝ)⁻¹) *
            ∑ p₁ ∈ Finset.Ioc M₀ L₀, (p₁ : ℝ)⁻¹ *
              ∑ d ∈ Finset.Icc 2 (Q / p₁), (d.totient : ℝ)⁻¹ * H p₁ d := hL_to_R
    _ ≤ (48 * Real.log (N : ℝ)) * (1536 * C₀ * (N : ℝ) ^ (1 - η) * (Real.log (N : ℝ)) ^ 7) :=
        mul_le_mul htot_Q hp₁_sum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = 73728 * C₀ * ((N : ℝ) ^ (1 - η) * (Real.log (N : ℝ)) ^ 8) := by ring
    _ ≤ 73728 * C₀ * ((N : ℝ) / (Real.log (N : ℝ)) ^ B) := by gcongr
    _ = 73728 * (C_sw1 + 2 + 3 * (2 ^ 20 : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
        dsimp [C₀]; ring

/-- **Motohashi's Bombieri--Vinogradov theorem for sifted $E_2$-minorants at level $1/2$**
(Y. Motohashi 1976, *Proc. Japan Acad.* 52, 273--275, Theorem; specialized to the sifted
$E_2$-minorant $\beta_{N,\eta}$ in K. Sono 2020, *J. Math. Soc. Japan* 72, 81--118,
eqs. (1.10)--(1.11)), proved unconditionally under standard Lean axioms. -/
theorem motohashi_bombieri_vinogradov_semiprime_half : BombieriVinogradovSemiprime (1 / 2) := by
  rw [bombieriVinogradovSemiprime_def]
  intro η hη₀ hη₁ ε hε B hB
  rcases le_or_gt (1 / 2 : ℝ) ε with hε_big | hε_small
  · refine ⟨1, zero_lt_one, fun N hN ↦ ?_⟩
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    rcases eq_or_lt_of_le hε_big with hε_eq | hε_gt
    · have hfl : ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊ = 1 := by
        rw [← hε_eq, sub_self, Real.rpow_zero, Nat.floor_one]
      rw [hfl, Finset.Icc_self, Finset.sum_singleton, maxPiBetaDiscrepancy_one, mul_zero]
      positivity
    · have hfl : ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith only [hε_gt]))
      rw [hfl, Finset.Icc_eq_empty_of_lt one_pos, Finset.sum_empty]
      positivity
  obtain ⟨c_sw, hc_sw, hSW_psi_all⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound_abs
  obtain ⟨C_sw1, hC_sw1, hSW_psi⟩ := hSW_psi_all 2 (by norm_num)
  obtain ⟨c₃, hc₃, hSW_pi_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C_sw2, hC_sw2, hSW_pi⟩ := hSW_pi_all (B + 6) (by positivity)
  obtain ⟨K_sw, hK_sw_pos, hK_sw_bd⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le
      (c₃ / Real.sqrt 3) (3 * B + 14) (by positivity)
  obtain ⟨X₀, hX₀, hlog_thr⟩ :=
    Real.exists_threshold_rpow_log_le (B + 9) (min (η / 2) ε) (lt_min (by positivity) hε)
  let N₀ : ℕ := max (max 16 ⌈Real.exp 6⌉₊) ⌈X₀⌉₊
  let C_big : ℝ :=
    (128 * C_sw2 * K_sw + 5120000 * 3 ^ (B + 6) + 4480000) +
      73728 * (C_sw1 + 2 + 3 * (2 ^ 20 : ℝ))
  let C_small : ℝ := ((Real.log (N₀ : ℝ)) ^ B / 2) * ((N₀ : ℝ) ^ 2) + 1
  refine ⟨max C_big C_small, lt_max_of_lt_left (by positivity), fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hsum_drop :
      (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊,
        ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiBetaDiscrepancy N η q) ≤
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊, maxPiBetaDiscrepancy N η q :=
    Finset.sum_le_sum fun q _ ↦
      mul_le_of_le_one_left (maxPiBetaDiscrepancy_nonneg N η q) (moebius_sq_le_one_real q)
  by_cases hbig : N₀ ≤ N
  · have hNexp6 : Real.exp 6 ≤ (N : ℝ) :=
      (Nat.le_ceil (Real.exp 6)).trans
        (Nat.cast_le.mpr ((le_max_right 16 _).trans ((le_max_left _ _).trans hbig)))
    have hX₀_le : X₀ ≤ (N : ℝ) :=
      (Nat.le_ceil X₀).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hbig))
    let Q := ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊
    have hQ1 : 1 ≤ Q :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1.le (by linarith only [hε_small]))
    have hQ_rpow : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ε) := Nat.floor_le (by positivity)
    have hQ_lt : (Q : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) :=
      hQ_rpow.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN1 (by linarith only [hε]))
    have hQN : Q ≤ N := by
      exact_mod_cast hQ_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hN1.le
        (by linarith only [hε] : (1 / 2 - ε : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    have hIcc1 : Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit_one :
        ∑ q ∈ Finset.Icc 1 Q, maxPiBetaDiscrepancy N η q =
          ∑ q ∈ Finset.Icc 2 Q, maxPiBetaDiscrepancy N η q := by
      rw [hIcc1, Finset.sum_insert (by simp), maxPiBetaDiscrepancy_one, zero_add]
    obtain ⟨hN16, -, -⟩ := exp6_le_bounds hNexp6
    have hK_N := hK_sw_bd (N : ℝ) (by
      have hN16r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      linarith only [hN16r])
    have hthr_N := hlog_thr (N : ℝ) hX₀_le
    have hB1 := sum_Icc_inv_totient_bilinearBetaSum_le hNexp6 hQ1 hQN hη₀ hη₁ hε hB hC_sw2 hc₃
      hQ_rpow hSW_pi hK_N hthr_N
    have hB2 := sum_Icc_inv_totient_correction_le hNexp6 hQ1 hQN hη₀ hη₁ hε hB hC_sw1 hc_sw
      hQ_rpow hSW_psi hthr_N
    calc (∑ q ∈ Finset.Icc 1 Q,
            ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiBetaDiscrepancy N η q)
        ≤ ∑ q ∈ Finset.Icc 1 Q, maxPiBetaDiscrepancy N η q := hsum_drop
      _ = ∑ q ∈ Finset.Icc 2 Q, maxPiBetaDiscrepancy N η q := hsplit_one
      _ ≤ (∑ q ∈ Finset.Icc 2 Q, (q.totient : ℝ)⁻¹ * _) +
            (∑ q ∈ Finset.Icc 2 Q, (q.totient : ℝ)⁻¹ * _) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun q hq ↦ maxPiBetaDiscrepancy_le_sum_divisors_primitive
            hN (by have := (Finset.mem_Icc.mp hq).1; omega)
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans_lt hQ_lt)
      _ ≤ (128 * C_sw2 * K_sw + 5120000 * 3 ^ (B + 6) + 4480000) *
              (N : ℝ) / (Real.log (N : ℝ)) ^ B +
            (73728 * (C_sw1 + 2 + 3 * (2 ^ 20 : ℝ))) * (N : ℝ) / (Real.log (N : ℝ)) ^ B :=
          add_le_add hB1 hB2
      _ = C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by dsimp [C_big]; ring
      _ ≤ max C_big C_small * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by gcongr; exact le_max_left _ _
  · push Not at hbig
    have hfb := small_N_fallback hN (le_trans (by omega : 2 ≤ 16)
      (le_trans (le_max_left _ _) (le_max_left _ _))) hbig.le hε hB
      (maxPiBetaDiscrepancy_nonneg N η) (maxPiBetaDiscrepancy_le_self N η)
    exact hfb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg N)) (by positivity))

/-- **Sono's multidimensional sieve asymptotic evaluation for $E_2$-numbers**
(K. Sono 2020, *J. Math. Soc. Japan* 72, 81--118, Section 6, eq. (6.3), combining Propositions 3.1,
3.7, and 5.4): under $\mathrm{BV}[\theta, \mathcal{P}]$ and $\mathrm{BV}[\theta, E_2]$ for
$0 < \theta \le 1$, for every $k \ge 2$, admissible $k$-tuple $h$, support loss
$0 < \delta < \theta / 2$, prime cutoff $0 < \eta < \min\{1/4, \theta/2 - \delta\}$, cluster
threshold $\rho \in \mathbb{N}$, smooth profile $F$ supported on $\mathcal{R}_k$, and $W$-trick
coprime residue sequence $\nu_0$, the normalized sifted sum converges as $N \to \infty$ to
$\mathcal{E}_{k,\eta,\theta - 2\delta}(F) - \frac{\rho(\theta - 2\delta)}{2} I_k(F)$. -/
theorem sono_sieve_asymptotic
    {k : ℕ} (hk : 2 ≤ k) {h : Fin k → ℤ} (hh : IsAdmissibleTuple h)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hbvP : BombieriVinogradovPrimes θ) (hbvE : BombieriVinogradovSemiprime θ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2 - δ))
    (ρ : ℕ) {F : (Fin k → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk k → F u = 0)
    {ν₀ : ℕ → ℤ} (hν₀ : ∀ N m, IsCoprime (ν₀ N + h m) (wTrickModulus N : ℤ)) :
    Tendsto
      (fun N : ℕ ↦ sonoSieveSum h θ η δ (ν₀ N) ρ N F / sonoNormFactor k θ δ N)
      atTop
      (𝓝 (sonoFunctionalE k (θ - 2 * δ) η F -
        ((ρ : ℝ) * (θ - 2 * δ) / 2) * sonoIntegralI k F)) :=
  sono_sieve_asymptotic_proved hk hh hθ₀ hθ₁ hbvP hbvE hδ₀ hδ₁ hη₀ hη₁ ρ hF_smooth hF_supp hν₀

/-! ### Standard corollaries -/

/-- Unconditional $E_2$-minorant Bombieri--Vinogradov distribution $\mathrm{BV}[\theta, E_2]$ for
every $\theta \le 1/2$, proved under standard Lean axioms. -/
theorem motohashi_bombieri_vinogradov_semiprime_of_le_half {θ : ℝ} (hθ : θ ≤ 1 / 2) :
    BombieriVinogradovSemiprime θ :=
  BombieriVinogradovSemiprime.mono hθ motohashi_bombieri_vinogradov_semiprime_half

/-- Finite-loss positivity consequence of `PaperLib.SemiprimeSieve.sono_sieve_asymptotic`: when
the $\theta' = \theta - 2\delta$ leading coefficient is strictly positive, `sonoSieveSum` is
strictly positive for all sufficiently large $N$. -/
theorem eventually_sonoSieveSum_pos
    {k : ℕ} (hk : 2 ≤ k) {h : Fin k → ℤ} (hh : IsAdmissibleTuple h)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hbvP : BombieriVinogradovPrimes θ) (hbvE : BombieriVinogradovSemiprime θ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < min (1 / 4) (θ / 2 - δ))
    (ρ : ℕ) {F : (Fin k → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk k → F u = 0)
    {ν₀ : ℕ → ℤ} (hν₀ : ∀ N m, IsCoprime (ν₀ N + h m) (wTrickModulus N : ℤ))
    (hpos : 0 < sonoFunctionalE k (θ - 2 * δ) η F -
      ((ρ : ℝ) * (θ - 2 * δ) / 2) * sonoIntegralI k F) :
    ∀ᶠ N : ℕ in atTop, 0 < sonoSieveSum h θ η δ (ν₀ N) ρ N F := by
  have htend := sono_sieve_asymptotic hk hh hθ₀ hθ₁ hbvP hbvE hδ₀ hδ₁ hη₀ hη₁ ρ hF_smooth hF_supp
    hν₀
  filter_upwards [(tendsto_order.mp htend).1 0 hpos, eventually_ge_atTop 2] with N hquot hN2
  have hnorm : 0 < sonoNormFactor k θ δ N := sonoNormFactor_pos k hN2 hδ₀ (by linarith)
  exact (div_pos_iff_of_pos_right hnorm).mp hquot

end PaperLib.SemiprimeSieve
