module

public import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Defs

import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.Sieve.CompositeConductorBV
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Bilinear Dispersion and Abel-Summation Estimates for Sifted $E_2$-Minorants

This module provides the bilinear decomposition, character orthogonality, small-conductor
Siegel--Walfisz estimate, and discrete Abel-summation dispersion estimates for Sono's sifted
$E_2$-minorant $\beta_{N,\eta}$ used to prove Motohashi's Bombieri--Vinogradov theorem at level
$1/2$ (`PaperLib.SemiprimeSieve.motohashi_bombieri_vinogradov_semiprime_half`) under standard Lean
axioms.

## Main definitions

- `PaperLib.NumberTheory.Sieve.alphaBeta1`, `PaperLib.NumberTheory.Sieve.betaBeta2`:
  bilinear prime-indicator factors on $(N^\eta, N^{1/2}]$ and $(N^{1/2}, 2N^{1-\eta}]$.
- `PaperLib.NumberTheory.Sieve.bilinearBetaSum`: character-twisted hyperbolic bilinear sum
  $\sum_{m k \le X} \alpha_1(m) \beta_2(k) \chi(mk)$.

## Main results

- `PaperLib.NumberTheory.Sieve.maxPiBetaDiscrepancy_le_self`: elementary trivial bound
  $\Delta_\beta(N, \eta; q) \le N$.
- `PaperLib.NumberTheory.Sieve.sum_Ioc_inv_sq_le`: telescoping reciprocal-square tail bound
  $\sum_{m = M + 1}^N m^{-2} \le M^{-1}$.
- `PaperLib.NumberTheory.Sieve.maxPiBetaDiscrepancy_le_sum_divisors_primitive`: conductor
  factorization of $\Delta_\beta(N, \eta; q)$ into primitive bilinear sums and $p_1 \mid q$
  correction sums.
- `PaperLib.NumberTheory.Sieve.norm_bilinearBetaSum_le_sw`: Siegel--Walfisz bound for
  `bilinearBetaSum` at small conductors
  $2 \le d \le (\log \lfloor N^{1/2} \rfloor_+)^{B_{\mathrm{sw}}}$.
- `PaperLib.NumberTheory.Sieve.sum_Icc_inv_totient_sum_Ioc_prime_le`: discrete Abel summation
  against the composite-modulus Vaughan bound for prime character sums.

## References

- Y. Motohashi (1976), *An induction principle for the generalization of Bombieri's prime number
  theorem*, Proc. Japan Acad. **52**, 273--275.
- K. Sono (2020), *Small gaps between the set of products of at most two primes*, J. Math. Soc.
  Japan **72**, 81--118, eqs. (1.10)--(1.11).
* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (CC BY 4.0).
-/

public section

open Filter Finset
open SemiprimeSieve
open scoped DirichletCharacter

namespace PaperLib.NumberTheory.Sieve

/-! ### Elementary discrepancy, bilinear weights, and reciprocal-square bounds -/

/-- Elementary bound $\Delta_\beta(N, \eta; q) \le N$ for Sono's sifted $E_2$-minorant. -/
theorem maxPiBetaDiscrepancy_le_self (N : ℕ) (η : ℝ) (q : ℕ) :
    maxPiBetaDiscrepancy N η q ≤ (N : ℝ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [maxPiBetaDiscrepancy_zero]; exact Nat.cast_nonneg _
  rw [maxPiBetaDiscrepancy_def, ← Real.coe_toNNReal (N : ℝ) (Nat.cast_nonneg N), NNReal.coe_le_coe]
  refine Finset.sup_le fun a _ ↦ Real.toNNReal_le_toNNReal ?_
  have hcard : (Finset.Ioc N (2 * N)).card = N := by simp [Nat.card_Ioc]; omega
  have hmod_le : piBetaMod N η q a ≤ (N : ℝ) := by
    rw [piBetaMod_def]
    calc ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD q]),
          sonoMinorant N η n
        ≤ ∑ _n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) ≡ (a : ℤ) [ZMOD q]),
            (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ sonoMinorant_le_one N η n
      _ ≤ ∑ _n ∈ Finset.Ioc N (2 * N), (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
      _ = (N : ℝ) := by simp [hcard]
  have hcop_nn : 0 ≤ piBetaCoprime N η q := by
    rw [piBetaCoprime_def]
    exact Finset.sum_nonneg fun n _ ↦ sonoMinorant_nonneg N η n
  have hcop_le : piBetaCoprime N η q ≤ (N : ℝ) := by
    rw [piBetaCoprime_def]
    calc ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime q), sonoMinorant N η n
        ≤ ∑ _n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime q), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ sonoMinorant_le_one N η n
      _ ≤ ∑ _n ∈ Finset.Ioc N (2 * N), (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
      _ = (N : ℝ) := by simp [hcard]
  have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq)
  have hqdiv_le : piBetaCoprime N η q / (q.totient : ℝ) ≤ (N : ℝ) :=
    (_root_.div_le_self hcop_nn htot1).trans hcop_le
  have hmod_nn : 0 ≤ piBetaMod N η q a := by
    rw [piBetaMod_def]
    exact Finset.sum_nonneg fun n _ ↦ sonoMinorant_nonneg N η n
  have hqdiv_nn : 0 ≤ piBetaCoprime N η q / (q.totient : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Telescoping reciprocal-square tail bound $\sum_{m = M + 1}^N m^{-2} \le M^{-1}$ for $M \ge 1$.
-/
theorem sum_Ioc_inv_sq_le {M N : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Ioc M N, ((m : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by
  rcases le_or_gt N M with hNM | hMN
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hNM), Finset.sum_empty]; positivity
  have hle : ∀ K : ℕ, M ≤ K →
      ∑ m ∈ Finset.Ioc M K, ((m : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ - (K : ℝ)⁻¹ := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk]
      have hk1 : 1 ≤ k := hM.trans hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have heq : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ = ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        rw [heq]
        refine inv_anti₀ (mul_pos hk_pos hk1_pos) ?_
        rw [sq]
        have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        exact mul_le_mul_of_nonneg_right hkk1 hk1_pos.le
      linarith
  exact (hle N hMN.le).trans (sub_le_self _ (by positivity))

/-- First prime-indicator factor $\alpha_1(m)$ supported on primes $N^\eta < m \le N^{1/2}$. -/
noncomputable def alphaBeta1 (N : ℕ) (η : ℝ) (m : ℕ) : ℂ := by
  classical
  exact if m.Prime ∧ (N : ℝ) ^ η < (m : ℝ) ∧ (m : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) then 1 else 0

/-- Second prime-indicator factor $\beta_2(k)$ supported on primes $N^{1/2} < k \le 2 N^{1-\eta}$.
-/
noncomputable def betaBeta2 (N : ℕ) (η : ℝ) (k : ℕ) : ℂ := by
  classical
  exact if k.Prime ∧ (N : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) ∧ (k : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η) then 1 else 0

/-- Character-twisted hyperbolic bilinear sum
$\sum_{m k \le X} \alpha_1(m) \beta_2(k) \chi(m k)$. -/
@[expose]
noncomputable def bilinearBetaSum (N : ℕ) (η : ℝ) {d : ℕ}
    (χ : DirichletCharacter ℂ d) (X : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 X,
    ∑ k ∈ (Finset.Icc 1 X).filter (fun k ↦ m * k ≤ X),
      alphaBeta1 N η m * betaBeta2 N η k * χ ((m * k : ℕ) : ZMod d)

/-- Vanishing of `alphaBeta1` at $m = 0$. -/
@[simp]
theorem alphaBeta1_zero (N : ℕ) (η : ℝ) : alphaBeta1 N η 0 = 0 := by
  simp [alphaBeta1, Nat.not_prime_zero]

/-- Vanishing of `alphaBeta1` at $m = 1$. -/
@[simp]
theorem alphaBeta1_one (N : ℕ) (η : ℝ) : alphaBeta1 N η 1 = 0 := by
  simp [alphaBeta1, Nat.not_prime_one]

/-- Vanishing of `betaBeta2` at $k = 0$. -/
@[simp]
theorem betaBeta2_zero (N : ℕ) (η : ℝ) : betaBeta2 N η 0 = 0 := by
  simp [betaBeta2, Nat.not_prime_zero]

/-- Vanishing of `betaBeta2` at $k = 1$. -/
@[simp]
theorem betaBeta2_one (N : ℕ) (η : ℝ) : betaBeta2 N η 1 = 0 := by
  simp [betaBeta2, Nat.not_prime_one]

/-- Vanishing of `bilinearBetaSum` at cutoff $X = 0$. -/
@[simp]
theorem bilinearBetaSum_zero (N : ℕ) (η : ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d) :
    bilinearBetaSum N η χ 0 = 0 := by
  simp [bilinearBetaSum]

/-- Support vanishing of `alphaBeta1` outside $(M_{\min}, M_*]$. -/
theorem alphaBeta1_eq_zero_of_le_or_gt {N : ℕ} {η : ℝ} {M_min M_star : ℕ}
    (hMmin : (M_min : ℝ) ≤ (N : ℝ) ^ η)
    (hMstar : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (M_star : ℝ)) :
    ∀ m : ℕ, m ≤ M_min ∨ M_star < m → alphaBeta1 N η m = 0 := by
  intro m hm
  dsimp [alphaBeta1]
  rw [ite_eq_right]
  rintro ⟨_, hm_gt, hm_le⟩
  rcases hm with hm1 | hm2
  · have : (m : ℝ) ≤ (M_min : ℝ) := by exact_mod_cast hm1
    linarith
  · have : (M_star : ℝ) < (m : ℝ) := by exact_mod_cast hm2
    linarith

/-- Support vanishing of `betaBeta2` above $M_*$. -/
theorem betaBeta2_eq_zero_of_gt {N : ℕ} {η : ℝ} {M_star : ℕ}
    (hMstar : 2 * (N : ℝ) ^ (1 - η) < (M_star : ℝ) + 1) :
    ∀ k : ℕ, M_star < k → betaBeta2 N η k = 0 := by
  intro k hk
  dsimp [betaBeta2]
  rw [ite_eq_right]
  rintro ⟨_, _, hk_le⟩
  have hk_ge : (M_star : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Linear cumulative $L^2$ bound for `alphaBeta1` with constant $1$. -/
theorem sum_Icc_norm_alphaBeta1_sq_le (N : ℕ) (η : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ‖alphaBeta1 N η m‖ ^ 2 ≤ (1 : ℝ) * (M : ℝ) := by
  calc ∑ m ∈ Finset.Icc 1 M, ‖alphaBeta1 N η m‖ ^ 2
      ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
        dsimp [alphaBeta1]; split_ifs <;> norm_num
    _ = (1 : ℝ) * (M : ℝ) := by simp [Nat.card_Icc]

/-- Linear cumulative $L^2$ bound for `betaBeta2` with constant $1$. -/
theorem sum_Icc_norm_betaBeta2_sq_le (N : ℕ) (η : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ‖betaBeta2 N η k‖ ^ 2 ≤ (1 : ℝ) * (K : ℝ) := by
  calc ∑ k ∈ Finset.Icc 1 K, ‖betaBeta2 N η k‖ ^ 2
      ≤ ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        dsimp [betaBeta2]; split_ifs <;> norm_num
    _ = (1 : ℝ) * (K : ℝ) := by simp [Nat.card_Icc]

/-- Composite-modulus large-sieve bound for `bilinearBetaSum` over primitive characters of
conductors in $(P_0, Q]$. -/
theorem sum_Ioc_inv_totient_norm_bilinearBetaSum_le
    {N P₀ Q X M_min M_star : ℕ} {η : ℝ}
    (hP₀ : 1 ≤ P₀) (hMmin_pos : 1 ≤ M_min)
    (hMmin_le : (M_min : ℝ) ≤ (N : ℝ) ^ η)
    (hMstar_ge : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (M_star : ℝ))
    (hMstar_lt : 2 * (N : ℝ) ^ (1 - η) < (M_star : ℝ) + 1) :
    ∑ d ∈ Finset.Ioc P₀ Q, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive,
        ‖bilinearBetaSum N η χ X‖ ≤
      64 * ((Nat.log 2 M_star + 2 : ℕ) : ℝ) *
        (((Nat.log 2 X + 2 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ)) *
        ((X : ℝ) / (P₀ : ℝ) + 2 * Real.sqrt ((X : ℝ) * (M_star : ℝ)) +
          (Q : ℝ) * Real.sqrt (X : ℝ)) := by
  simpa [bilinearBetaSum, mul_one, Real.sqrt_one] using
    LargeSieve.compositeModulus_globalBilinear_le (N := X) (P₀ := P₀) (Q₀ := Q)
      hP₀ hMmin_pos (alphaBeta1 N η) (betaBeta2 N η) zero_le_one zero_le_one
      (alphaBeta1_eq_zero_of_le_or_gt hMmin_le hMstar_ge) (betaBeta2_eq_zero_of_gt hMstar_lt)
      (fun M _ ↦ sum_Icc_norm_alphaBeta1_sq_le N η M)
      (fun K _ ↦ sum_Icc_norm_betaBeta2_sq_le N η K)

/-! ### Character orthogonality and conductor reduction of $\Delta_\beta$ -/

private lemma star_dirichletCharacter_eq_inv_of_isUnit {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) {y : ZMod m} (hy : IsUnit y) :
    star (ψ y) = ψ y⁻¹ := by
  have hnorm : ‖ψ y‖ = 1 := by
    have hpow : (ψ y) ^ Fintype.card (ZMod m)ˣ = 1 := by
      rw [← map_pow, ← hy.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
        map_one]
    exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero
  have hne : ψ y ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (ψ y) * ψ y = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]; norm_num
  have h2 : ψ y⁻¹ * ψ y = 1 := by rw [← map_mul, ZMod.inv_mul_of_unit y hy, map_one]
  exact h1.trans h2.symm

private lemma sum_range_coprime_dirichletCharacter_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) :
    ∑ b ∈ (Finset.range d).filter (·.Coprime d), χ (b : ZMod d) = 0 := by
  have : NeZero d := ⟨by omega⟩
  have hzero : ∑ x : ZMod d, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have hrange : (∑ x : ZMod d, χ x) = ∑ b ∈ Finset.range d, χ (b : ZMod d) := by
    symm
    refine Finset.sum_bij (fun b _ ↦ (b : ZMod d)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_range] at hb₁ hb₂
      have hval := congr_arg ZMod.val heq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] using hval
    · intro x _
      refine ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), by simp⟩
  rw [hrange] at hzero
  rw [← hzero]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot ↦ ?_
  have hncop : ¬ b.Coprime d := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hc⟩)
  exact MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime b d).mp hncop)

private lemma piBetaMod_sub_div_totient_eq {N : ℕ} {η : ℝ} {q : ℕ} (hq : 1 ≤ q)
    [DecidableEq (DirichletCharacter ℂ q)]
    {a : ℕ} (ha : a ∈ (Finset.range q).filter (·.Coprime q)) :
    ((piBetaMod N η q a - piBetaCoprime N η q / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          star (χ (a : ZMod q)) *
            ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χ (n : ZMod q) := by
  have : NeZero q := ⟨by omega⟩
  have ha_unit : IsUnit (a : ZMod q) :=
    (ZMod.isUnit_iff_coprime a q).mpr (Finset.mem_filter.mp ha).2
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htot_c_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
  have horth :
      ∑ χ : DirichletCharacter ℂ q,
          star (χ (a : ZMod q)) *
            ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χ (n : ZMod q) =
        (q.totient : ℂ) * (piBetaMod N η q a : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (n : ℕ) :
        ∑ χ : DirichletCharacter ℂ q,
            star (χ (a : ZMod q)) * ((sonoMinorant N η n : ℂ) * χ (n : ZMod q)) =
          if (n : ℤ) ≡ (a : ℤ) [ZMOD q] then
            (q.totient : ℂ) * (sonoMinorant N η n : ℂ)
          else 0 := by
      calc ∑ χ : DirichletCharacter ℂ q,
              star (χ (a : ZMod q)) * ((sonoMinorant N η n : ℂ) * χ (n : ZMod q))
          = (sonoMinorant N η n : ℂ) *
              ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [star_dirichletCharacter_eq_inv_of_isUnit χ ha_unit]; ring
        _ = (sonoMinorant N η n : ℂ) *
              (if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) := by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod q)]
        _ = if (n : ℤ) ≡ (a : ℤ) [ZMOD q] then
              (q.totient : ℂ) * (sonoMinorant N η n : ℂ)
            else 0 := by
            have hmod_iff : ((n : ℤ) ≡ (a : ℤ) [ZMOD q]) ↔ (a : ZMod q) = (n : ZMod q) := by
              rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast, eq_comm]
            by_cases hm : (n : ℤ) ≡ (a : ℤ) [ZMOD q]
            · simp only [hm, ↓reduceIte, hmod_iff.mp hm, mul_comm]
            · simp only [hm, ↓reduceIte, mt hmod_iff.mpr hm, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.mul_sum, piBetaMod_def, Complex.ofReal_sum]
  have herase :
      (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 =
        (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) := by
    ext χ; simp
  have hsplit :
      (∑ χ : DirichletCharacter ℂ q,
          star (χ (a : ZMod q)) *
            ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χ (n : ZMod q)) =
        (piBetaCoprime N η q : ℂ) +
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            star (χ (a : ZMod q)) *
              ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χ (n : ZMod q) := by
    rw [← herase,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
      MulChar.one_apply ha_unit, star_one, one_mul]
    congr 1
    rw [piBetaCoprime_def, Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : n.Coprime q
    · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
      simp [hcop, MulChar.one_apply hu]
    · have hnu : ¬ IsUnit (n : ZMod q) := mt (ZMod.isUnit_iff_coprime n q).mp hcop
      simp [hcop, MulChar.map_nonunit _ hnu]
  have hpi : (piBetaMod N η q a : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ((piBetaCoprime N η q : ℂ) +
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            star (χ (a : ZMod q)) *
              ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χ (n : ZMod q)) := by
    rw [← hsplit, horth, inv_mul_cancel_left₀ htot_c_ne]
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, hpi]
  field_simp [htot_c_ne]
  ring

private lemma isSonoMinorantNumber_unique_factors {N : ℕ}
    {p₁ p₂ p₁' p₂' : ℕ} (hp₁ : p₁.Prime) (_hp₂ : p₂.Prime)
    (hp₁' : p₁'.Prime) (hp₂' : p₂'.Prime)
    (h1 : (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)) (_h2 : (N : ℝ) ^ (1 / 2 : ℝ) < (p₂ : ℝ))
    (h1' : (p₁' : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)) (h2' : (N : ℝ) ^ (1 / 2 : ℝ) < (p₂' : ℝ))
    (heq : p₁ * p₂ = p₁' * p₂') :
    p₁ = p₁' ∧ p₂ = p₂' := by
  have hdvd : p₁ ∣ p₁' * p₂' := heq ▸ dvd_mul_right p₁ p₂
  rcases hp₁.dvd_mul.mp hdvd with h | h
  · have hpp : p₁ = p₁' := ((Nat.dvd_prime hp₁').mp h).resolve_left hp₁.ne_one
    subst hpp
    exact ⟨rfl, Nat.mul_left_cancel hp₁.pos heq⟩
  · have hpp : p₁ = p₂' := ((Nat.dvd_prime hp₂').mp h).resolve_left hp₁.ne_one
    subst hpp
    linarith

private lemma beta2_le_of_mul_le {N : ℕ} (hN : 1 ≤ N) {η : ℝ} {m k : ℕ}
    (hm_gt : (N : ℝ) ^ η < (m : ℝ)) (hmk : m * k ≤ 2 * N) :
    (k : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_eta_pos : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos hN_pos η
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans hN_eta_pos hm_gt
  have hmk_r : (m : ℝ) * (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hmk
  calc (k : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr (by linarith)
    _ ≤ 2 * (N : ℝ) / (N : ℝ) ^ η := by gcongr
    _ = 2 * (N : ℝ) ^ (1 - η) := by
        rw [mul_div_assoc, Real.rpow_sub hN_pos, Real.rpow_one, div_eq_mul_inv]

private lemma sum_Ioc_sonoMinorant_mul_f_eq {N : ℕ} (hN : 2 ≤ N) {η : ℝ}
    (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * f n =
      (∑ m ∈ Finset.Icc 1 (2 * N),
        ∑ k ∈ (Finset.Icc 1 (2 * N)).filter (fun k ↦ m * k ≤ 2 * N),
          alphaBeta1 N η m * betaBeta2 N η k * f (m * k)) -
      (∑ m ∈ Finset.Icc 1 N,
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ m * k ≤ N),
          alphaBeta1 N η m * betaBeta2 N η k * f (m * k)) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let S (X : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter
      (fun p : ℕ × ℕ ↦
        p.1 * p.2 ≤ X ∧ p.1.Prime ∧ p.2.Prime ∧
          (N : ℝ) ^ η < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
          (N : ℝ) ^ (1 / 2 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η))
  have hS_eq (X : ℕ) :
      (∑ m ∈ Finset.Icc 1 X,
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k ↦ m * k ≤ X),
          alphaBeta1 N η m * betaBeta2 N η k * f (m * k)) =
        ∑ p ∈ S X, f (p.1 * p.2) := by
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine (Finset.sum_subset ?_ ?_).symm.trans (Finset.sum_congr rfl fun p hp ↦ ?_)
    · intro p hp; simp only [S, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    · intro p hp hnot
      simp only [Finset.mem_filter] at hp
      simp only [S, Finset.mem_filter, hp.1, hp.2, true_and, not_and] at hnot
      have hzero : alphaBeta1 N η p.1 * betaBeta2 N η p.2 = 0 := by
        dsimp [alphaBeta1, betaBeta2]
        by_cases h1 : p.1.Prime ∧ (N : ℝ) ^ η < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)
        · have h2 : ¬ (p.2.Prime ∧ (N : ℝ) ^ (1 / 2 : ℝ) < (p.2 : ℝ) ∧
              (p.2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η)) := fun h2 ↦
            hnot h1.1 h2.1 h1.2.1 h1.2.2 h2.2.1 h2.2.2
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      simp [hzero]
    · simp only [S, Finset.mem_filter] at hp
      have h1 : alphaBeta1 N η p.1 = 1 := by
        dsimp [alphaBeta1]
        split_ifs with h
        · rfl
        · exact absurd ⟨hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩ h
      have h2 : betaBeta2 N η p.2 = 1 := by
        dsimp [betaBeta2]
        split_ifs with h
        · rfl
        · exact absurd ⟨hp.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩ h
      rw [h1, h2, one_mul, one_mul]
  rw [hS_eq (2 * N), hS_eq N]
  have hsub_S : S N ⊆ S (2 * N) := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, by omega⟩, ⟨hp.1.2.1, by omega⟩⟩, by omega, hp.2.2⟩
  rw [← Finset.sum_sdiff_eq_sub hsub_S]
  have hbij :
      ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * f n =
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (IsSonoMinorantNumber N η), f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sonoMinorant_def]
    split_ifs <;> simp
  rw [hbij]
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [Finset.mem_sdiff, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hgt : N < p.1 * p.2 := by
      by_contra hle; push Not at hle
      exact hp.2 ⟨⟨⟨hp.1.1.1.1, by have := hp.1.1.2.1; nlinarith⟩,
        ⟨hp.1.1.2.1, by have := hp.1.1.1.1; nlinarith⟩⟩, hle, hp.1.2.2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hp.1.2.1⟩, ?_⟩
    rw [isSonoMinorantNumber_iff]
    exact ⟨p.1, p.2, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2.1,
      hp.1.2.2.2.2.2.2.1, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sdiff, S, Finset.mem_filter] at hp₁ hp₂
    have ⟨e1, e2⟩ := isSonoMinorantNumber_unique_factors hp₁.1.2.2.1 hp₁.1.2.2.2.1
      hp₂.1.2.2.1 hp₂.1.2.2.2.1 hp₁.1.2.2.2.2.2.1 hp₁.1.2.2.2.2.2.2.1
      hp₂.1.2.2.2.2.2.1 hp₂.1.2.2.2.2.2.2.1 heq
    exact Prod.ext e1 e2
  · intro n hn
    obtain ⟨hn_ioc, hmin⟩ := Finset.mem_filter.mp hn
    rw [isSonoMinorantNumber_iff] at hmin
    obtain ⟨p₁, p₂, hp₁, hp₂, h1, h2, h3, rfl⟩ := hmin
    rw [Finset.mem_Ioc] at hn_ioc
    have hp₁_le : p₁ ≤ 2 * N := by have : 1 ≤ p₂ := hp₂.one_le; nlinarith [hn_ioc.2]
    have hp₂_le : p₂ ≤ 2 * N := by have : 1 ≤ p₁ := hp₁.one_le; nlinarith [hn_ioc.2]
    have hp₂_ub : (p₂ : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η) := beta2_le_of_mul_le hN1 h1 hn_ioc.2
    refine ⟨(p₁, p₂), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hp₁.one_le, hp₁_le⟩, ⟨hp₂.one_le, hp₂_le⟩⟩,
        hn_ioc.2, hp₁, hp₂, h1, h2, h3, hp₂_ub⟩
    · simp only [S, Finset.mem_filter]; intro hbad; exact absurd hn_ioc.1 (not_lt.mpr hbad.2.1)

private lemma sum_Ioc_sonoMinorant_mul_char_eq {N : ℕ} (hN : 2 ≤ N) {η : ℝ}
    {q : ℕ} (hq : 1 ≤ q) (hq_lt : (q : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ))
    (χ : DirichletCharacter ℂ q) :
    ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χ (n : ZMod q) =
      (bilinearBetaSum N η χ.primitiveCharacter (2 * N) -
          bilinearBetaSum N η χ.primitiveCharacter N) -
        ∑ p₁ ∈ q.primeFactors.filter
            (fun p₁ ↦ ¬ p₁ ∣ χ.conductor ∧ (N : ℝ) ^ η < (p₁ : ℝ) ∧
              (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)),
          χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
            ∑ p₂ ∈ (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter
                Nat.Prime,
              χ.primitiveCharacter (p₂ : ZMod χ.conductor) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let d := χ.conductor
  let χs := χ.primitiveCharacter
  have h1 :
      ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χ (n : ZMod q) =
        ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χs (n : ZMod d) -
          ∑ n ∈ Finset.Ioc N (2 * N),
            (sonoMinorant N η n : ℂ) * (χs (n : ZMod d) - χ (n : ZMod q)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [h1, sum_Ioc_sonoMinorant_mul_f_eq hN (fun n ↦ χs (n : ZMod d))]
  simp only [bilinearBetaSum]
  congr 1
  let P_q : Finset ℕ := q.primeFactors.filter
    (fun p₁ ↦ ¬ p₁ ∣ d ∧ (N : ℝ) ^ η < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
  let S_err :=
    P_q.sigma fun p₁ ↦
      (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter Nat.Prime
  have hsum_err :
      ∑ p₁ ∈ P_q,
          χs (p₁ : ZMod d) *
            ∑ p₂ ∈ (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter
                Nat.Prime,
              χs (p₂ : ZMod d) =
        ∑ p ∈ S_err, χs ((p.1 * p.2 : ℕ) : ZMod d) := by
    have hmul : ∀ p₁ ∈ P_q,
        χs (p₁ : ZMod d) *
          ∑ p₂ ∈ (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter
              Nat.Prime,
            χs (p₂ : ZMod d) =
          ∑ p₂ ∈ (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter
              Nat.Prime,
            χs ((p₁ * p₂ : ℕ) : ZMod d) := fun p₁ _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [Nat.cast_mul, map_mul]
    rw [Finset.sum_congr rfl hmul]
    dsimp only [S_err]
    exact Finset.sum_sigma' P_q
      (fun p₁ ↦ (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter Nat.Prime)
      (fun p₁ p₂ ↦ χs ((p₁ * p₂ : ℕ) : ZMod d))
  rw [hsum_err]
  classical
  have hfilter_n :
      ∑ n ∈ Finset.Ioc N (2 * N),
          (sonoMinorant N η n : ℂ) * (χs (n : ZMod d) - χ (n : ZMod q)) =
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter
            (fun n ↦ IsSonoMinorantNumber N η n ∧ ¬ n.Coprime q),
          χs (n : ZMod d) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sonoMinorant_def]
    by_cases hmin : IsSonoMinorantNumber N η n
    · by_cases hcop : n.Coprime q
      · have hcopZ : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        have hchar : χs (n : ZMod d) = χ (n : ZMod q) := by
          simpa [d, χs] using χ.primitiveCharacter_apply_of_isCoprime hcopZ
        simp only [eq_true hmin, eq_true hcop, not_true_eq_false, and_false, ↓reduceIte, hchar,
          sub_self, mul_zero]
      · have hnotZ : ¬ IsCoprime (n : ℤ) (q : ℤ) := mt Nat.isCoprime_iff_coprime.mp hcop
        have hχ0 : χ (n : ZMod q) = 0 := by
          simpa using (DirichletCharacter.apply_eq_zero_iff χ (n : ℤ)).mpr hnotZ
        simp only [eq_true hmin, eq_false hcop, not_false_eq_true, and_self, ↓reduceIte, hχ0,
          sub_zero, Complex.ofReal_one, one_mul]
    · simp only [eq_false hmin, false_and, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  rw [hfilter_n]
  have hS_split :
      (∑ p ∈ S_err, χs ((p.1 * p.2 : ℕ) : ZMod d)) =
        ∑ p ∈ S_err.filter (fun p ↦ p.1 * p.2 ∈ Finset.Ioc N (2 * N)),
          χs ((p.1 * p.2 : ℕ) : ZMod d) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    exfalso; apply hnot
    refine Finset.mem_filter.mpr ⟨hp, ?_⟩
    rcases Finset.mem_sigma.mp hp with ⟨hp₁, hp₂⟩
    have hp₁_pos : 0 < p.1 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₁).1).pos
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1 with ⟨hlo, hhi⟩
    have hgt1 : N / p.1 < p.2 := lt_of_le_of_lt (le_max_left _ _) hlo
    have hgt : N < p.1 * p.2 := by
      by_contra hle; push Not at hle
      exact absurd ((Nat.le_div_iff_mul_le hp₁_pos).mpr (by linarith)) (not_le.mpr hgt1)
    exact Finset.mem_Ioc.mpr ⟨hgt, mul_comm p.2 p.1 ▸ (Nat.le_div_iff_mul_le hp₁_pos).mp hhi⟩
  rw [hS_split]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
  · intro p hp _
    rcases Finset.mem_filter.mp hp with ⟨hpS, hp_ioc⟩
    rcases Finset.mem_sigma.mp hpS with ⟨hp₁, hp₂⟩
    have hp₁_mem := Finset.mem_filter.mp hp₁
    have hp₁_pr : p.1.Prime := Nat.prime_of_mem_primeFactors hp₁_mem.1
    have hp₁_dvd : p.1 ∣ q := Nat.dvd_of_mem_primeFactors hp₁_mem.1
    have hp₂_mem := Finset.mem_filter.mp hp₂
    have hp₂_gt : (N : ℝ) ^ (1 / 2 : ℝ) < (p.2 : ℝ) :=
      (Nat.floor_lt (by positivity)).mp
        (lt_of_le_of_lt (le_max_right _ _) (Finset.mem_Ioc.mp hp₂_mem.1).1)
    have hnotcop : ¬ (p.1 * p.2).Coprime q := fun hcop ↦ by
      have hc1 : p.1.Coprime q := hcop.coprime_dvd_left (dvd_mul_right p.1 p.2)
      exact absurd (Nat.dvd_gcd dvd_rfl hp₁_dvd) (by rw [hc1]; exact hp₁_pr.not_dvd_one)
    refine Finset.mem_filter.mpr ⟨hp_ioc, ?_, hnotcop⟩
    rw [isSonoMinorantNumber_iff]
    exact ⟨p.1, p.2, hp₁_pr, hp₂_mem.2, hp₁_mem.2.2.1, hp₁_mem.2.2.2, hp₂_gt, rfl⟩
  · intro p₁ hp₁ _ p₂ hp₂ _ heq
    rcases Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1 with ⟨ha₁, hb₁⟩
    rcases Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1 with ⟨ha₂, hb₂⟩
    have h1_mem := Finset.mem_filter.mp ha₁
    have h2_mem := Finset.mem_filter.mp ha₂
    have hb1_mem := Finset.mem_filter.mp hb₁
    have hb2_mem := Finset.mem_filter.mp hb₂
    have hgt1 : (N : ℝ) ^ (1 / 2 : ℝ) < (p₁.2 : ℝ) :=
      (Nat.floor_lt (by positivity)).mp
        (lt_of_le_of_lt (le_max_right _ _) (Finset.mem_Ioc.mp hb1_mem.1).1)
    have hgt2 : (N : ℝ) ^ (1 / 2 : ℝ) < (p₂.2 : ℝ) :=
      (Nat.floor_lt (by positivity)).mp
        (lt_of_le_of_lt (le_max_right _ _) (Finset.mem_Ioc.mp hb2_mem.1).1)
    have ⟨e1, e2⟩ := isSonoMinorantNumber_unique_factors
      (Nat.prime_of_mem_primeFactors h1_mem.1) hb1_mem.2
      (Nat.prime_of_mem_primeFactors h2_mem.1) hb2_mem.2
      h1_mem.2.2.2 hgt1 h2_mem.2.2.2 hgt2 heq
    exact Sigma.ext e1 (heq_of_eq e2)
  · intro n hn hnz
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hmin, hnotcop⟩
    rw [isSonoMinorantNumber_iff] at hmin
    obtain ⟨p₁, p₂, hp₁, hp₂, h1, h2, h3, rfl⟩ := hmin
    have hp₂_gt_q : q < p₂ := by exact_mod_cast lt_trans hq_lt h3
    have hp₂_cop : p₂.Coprime q :=
      (hp₂.coprime_iff_not_dvd).mpr fun hdvd ↦
        absurd (Nat.le_of_dvd hq hdvd) (not_le.mpr hp₂_gt_q)
    have hp₁_dvd_q : p₁ ∣ q := hp₁.dvd_iff_not_coprime.mpr fun hc ↦ hnotcop (hc.mul_left hp₂_cop)
    have hp₁_not_dvd_d : ¬ p₁ ∣ d := fun hdvd ↦ by
      have hnu : ¬ IsUnit (p₁ : ZMod d) :=
        mt (ZMod.isUnit_iff_coprime p₁ d).mp fun hc ↦ (hp₁.coprime_iff_not_dvd.mp hc) hdvd
      exact hnz (by rw [Nat.cast_mul, map_mul, MulChar.map_nonunit χs hnu, zero_mul])
    have hn_ioc' := Finset.mem_Ioc.mp hn_ioc
    have hp₂_gt1 : N / p₁ < p₂ := by
      by_contra hle; push Not at hle
      linarith [(Nat.le_div_iff_mul_le hp₁.pos).mp hle, hn_ioc'.1, mul_comm p₁ p₂]
    have hp₂_gt2 : ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < p₂ := (Nat.floor_lt (by positivity)).mpr h3
    have hp₂_le : p₂ ≤ 2 * N / p₁ :=
      (Nat.le_div_iff_mul_le hp₁.pos).mpr (by linarith [hn_ioc'.2, mul_comm p₁ p₂])
    refine ⟨⟨p₁, p₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, hn_ioc⟩, hnz, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp₁, hp₁_dvd_q, by omega⟩,
        hp₁_not_dvd_d, h1, h2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hp₂_gt1 hp₂_gt2, hp₂_le⟩, hp₂⟩

/-- Conductor factorization of `maxPiBetaDiscrepancy N η q` into primitive `bilinearBetaSum`
terms and $p_1 \mid q$ correction sums. -/
theorem maxPiBetaDiscrepancy_le_sum_divisors_primitive {N : ℕ} (hN : 2 ≤ N) {η : ℝ}
    {q : ℕ} (hq : 1 ≤ q) (hq_lt : (q : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ)) :
    maxPiBetaDiscrepancy N η q ≤
      (q.totient : ℝ)⁻¹ *
        (∑ d ∈ q.divisors.erase 1,
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            (‖bilinearBetaSum N η χ (2 * N)‖ + ‖bilinearBetaSum N η χ N‖)) +
      (q.totient : ℝ)⁻¹ *
        (∑ d ∈ q.divisors.erase 1,
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ∑ p₁ ∈ q.primeFactors.filter
                (fun p₁ ↦ ¬ p₁ ∣ d ∧ (N : ℝ) ^ η < (p₁ : ℝ) ∧
                  (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)),
              ‖∑ p₂ ∈ (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter
                  Nat.Prime,
                χ (p₂ : ZMod d)‖) := by
  have : NeZero q := ⟨by omega⟩
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  let S := (q.divisors.erase 1).sigma prim
  let g (d : ℕ) (χs : DirichletCharacter ℂ d) : ℝ :=
    (‖bilinearBetaSum N η χs (2 * N)‖ + ‖bilinearBetaSum N η χs N‖) +
      ∑ p₁ ∈ q.primeFactors.filter
          (fun p₁ ↦ ¬ p₁ ∣ d ∧ (N : ℝ) ^ η < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)),
        ‖∑ p₂ ∈ (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter
            Nat.Prime,
          χs (p₂ : ZMod d)‖
  let R₁ : ℝ := ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d,
    (‖bilinearBetaSum N η χ (2 * N)‖ + ‖bilinearBetaSum N η χ N‖)
  let R₂ : ℝ := ∑ d ∈ q.divisors.erase 1, ∑ χ ∈ prim d,
    ∑ p₁ ∈ q.primeFactors.filter
        (fun p₁ ↦ ¬ p₁ ∣ d ∧ (N : ℝ) ^ η < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)),
      ‖∑ p₂ ∈ (Finset.Ioc (max (N / p₁) ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊) (2 * N / p₁)).filter
          Nat.Prime,
        χ (p₂ : ZMod d)‖
  have hRHS_nn : 0 ≤ (q.totient : ℝ)⁻¹ * R₁ + (q.totient : ℝ)⁻¹ * R₂ := by
    refine add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) ?_)
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [maxPiBetaDiscrepancy_def, ← Real.coe_toNNReal _ hRHS_nn, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
  classical
  have hdiff_c := piBetaMod_sub_div_totient_eq (N := N) (η := η) hq ha
  have hnorm := congr_arg norm hdiff_c
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hnorm
  rw [hnorm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr htot_pos.le)
  let Φ : DirichletCharacter ℂ q → Σ d : ℕ, DirichletCharacter ℂ d :=
    fun χ ↦ ⟨χ.conductor, χ.primitiveCharacter⟩
  let lift : (Σ d : ℕ, DirichletCharacter ℂ d) → DirichletCharacter ℂ q :=
    fun p ↦ if hd : p.1 ∣ q then DirichletCharacter.changeLevel hd p.2 else 1
  have hlift : Function.LeftInverse lift Φ := fun χ ↦ by
    simp only [lift, Φ, χ.conductor_dvd_level, ↓reduceDIte,
      DirichletCharacter.changeLevel_primitiveCharacter]
  let E₁ := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  have hmap_sub : E₁.image Φ ⊆ S := by
    rintro p hp
    obtain ⟨χ, hχ_mem, rfl⟩ := Finset.mem_image.mp hp
    have hcond_ne1 : χ.conductor ≠ 1 :=
      mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (Finset.mem_filter.mp hχ_mem).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hcond_ne1,
      Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  have hpt : ∀ χ ∈ E₁,
      ‖star (χ (a : ZMod q)) *
          ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χ (n : ZMod q)‖ ≤
        g χ.conductor χ.primitiveCharacter := fun χ _ ↦ by
    rw [norm_mul, norm_star]
    refine (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans ?_
    rw [sum_Ioc_sonoMinorant_mul_char_eq hN hq hq_lt χ]
    refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
  calc ‖∑ χ ∈ E₁,
          star (χ (a : ZMod q)) *
            ∑ n ∈ Finset.Ioc N (2 * N), (sonoMinorant N η n : ℂ) * χ (n : ZMod q)‖
      ≤ ∑ χ ∈ E₁, g χ.conductor χ.primitiveCharacter :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
    _ = ∑ p ∈ E₁.image Φ, g p.1 p.2 :=
        (Finset.sum_image (f := fun p : Σ d : ℕ, DirichletCharacter ℂ d ↦ g p.1 p.2)
          fun _ _ _ _ h ↦ hlift.injective h).symm
    _ ≤ ∑ p ∈ S, g p.1 p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun p _ _ ↦ by dsimp [g]; positivity
    _ = R₁ + R₂ := by
        dsimp only [S]
        rw [← Finset.sum_sigma']
        simp only [R₁, R₂, g, Finset.sum_add_distrib]

/-! ### Small-conductor Siegel--Walfisz and Abel-summation dispersion bounds -/

private lemma norm_sum_Ioc_prime_dirichletCharacter_le_sw {d : ℕ} (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {C_sw c₃ : ℝ} (hC_sw : 0 < C_sw)
    (hc₃ : 0 < c₃) {B_sw : ℝ} (hB_sw : 0 < B_sw)
    (hSW : ∀ (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B_sw →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C_sw * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
    {L U : ℕ} (hL2 : 2 ≤ L) (hLU : L ≤ U) (hdL : (d : ℝ) ≤ (Real.log (L : ℝ)) ^ B_sw) :
    ‖∑ p ∈ (Finset.Ioc L U).filter Nat.Prime, χ (p : ZMod d)‖ ≤
      2 * (d : ℝ) * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hL_r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hU_r : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hL2.trans hLU
  have hLU_r : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hLU
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (L : ℝ) ≤ Real.log (U : ℝ) := Real.log_le_log (by linarith) hLU_r
  have hdU : (d : ℝ) ≤ (Real.log (U : ℝ)) ^ B_sw :=
    hdL.trans (Real.rpow_le_rpow hlogL_pos.le hlog_le hB_sw.le)
  let R := (Finset.range d).filter (·.Coprime d)
  have hcop_eq :
      ∑ p ∈ (Finset.Ioc L U).filter Nat.Prime, χ (p : ZMod d) =
        ∑ p ∈ (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p.Coprime d), χ (p : ZMod d) := by
    symm
    refine Finset.sum_subset (fun p hp ↦ by
      simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩) fun p hp hnot ↦ ?_
    simp only [Finset.mem_filter] at hp
    have hncop : ¬ p.Coprime d := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hp.1, hp.2, hc⟩)
    exact MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime p d).mp hncop)
  have hgroup :
      ∑ p ∈ (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p.Coprime d), χ (p : ZMod d) =
        ∑ b ∈ R, χ (b : ZMod d) *
          (((Nat.primeCountingMod (U : ℝ) d b : ℝ) -
              (Nat.primeCountingMod (L : ℝ) d b : ℝ) : ℝ) : ℂ) := by
    have hpart :
        ∑ p ∈ (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p.Coprime d), χ (p : ZMod d) =
          ∑ b ∈ R, ∑ _p ∈ (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p % d = b),
            χ (b : ZMod d) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ p % d)
        (f := fun p ↦ χ (p : ZMod d))
        (s := (Finset.Ioc L U).filter (fun p ↦ p.Prime ∧ p.Coprime d)) (t := R)]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        refine Finset.sum_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
        · intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.1.2.1, hp.2⟩
        · intro p hp
          simp only [Finset.mem_filter] at hp
          have hb_cop : (p % d).Coprime d := by rw [hp.2.2]; exact (Finset.mem_filter.mp hb).2
          have hp_cop : p.Coprime d := by
            rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
            exact hb_cop
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1, hp.2.1, hp_cop⟩,
            hp.2.2⟩, rfl⟩
        · intro p hp
          simp only [Finset.mem_filter] at hp
          congr 1; rw [← hp.2]; simp
      · intro p hp
        simp only [Finset.mem_filter] at hp
        have hmod_cop : (p % d).Coprime d := by
          have h := hp.2.2
          rwa [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p (by omega)), hmod_cop⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hb_lt : b < d := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hsub :
        (Finset.Icc (1 : ℕ) L).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) [ZMOD d]) ⊆
          (Finset.Icc (1 : ℕ) U).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) [ZMOD d]) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hLU)
    have hsdiff :
        (Finset.Ioc L U).filter (fun p : ℕ ↦ p.Prime ∧ p % d = b) =
          (Finset.Icc (1 : ℕ) U).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) [ZMOD d]) \
            (Finset.Icc (1 : ℕ) L).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (b : ℤ) [ZMOD d]) := by
      ext p
      have hmod_iff : ((p : ℤ) ≡ (b : ℤ) [ZMOD d]) ↔ p % d = b := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb_lt]
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Icc, hmod_iff]
      constructor
      · rintro ⟨⟨hpL, hpU⟩, hp, hmod⟩
        exact ⟨⟨⟨by omega, hpU⟩, hp, hmod⟩, fun ⟨⟨_, hle⟩, _⟩ ↦ by omega⟩
      · rintro ⟨⟨⟨hp1, hpU⟩, hp, hmod⟩, hnot⟩
        exact ⟨⟨by by_contra hle; exact hnot ⟨⟨hp1, by omega⟩, hp, hmod⟩, hpU⟩, hp, hmod⟩
    have hcard_eq :
        ((Finset.Ioc L U).filter (fun p : ℕ ↦ p.Prime ∧ p % d = b)).card =
          Nat.primeCountingMod (U : ℝ) d b - Nat.primeCountingMod (L : ℝ) d b := by
      rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def, Nat.floor_natCast, Nat.floor_natCast,
        hsdiff, Finset.card_sdiff_of_subset hsub]
    have hle_cnt :
        Nat.primeCountingMod (L : ℝ) d b ≤ Nat.primeCountingMod (U : ℝ) d b := by
      rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def, Nat.floor_natCast, Nat.floor_natCast]
      exact Finset.card_le_card hsub
    rw [hcard_eq, Nat.cast_sub hle_cnt]
    norm_cast
  have hzero : ∑ b ∈ R, χ (b : ZMod d) = 0 := sum_range_coprime_dirichletCharacter_eq_zero hd1 hχ
  let li_diff : ℂ :=
    ((TauCeti.Real.logIntegral (U : ℝ) / (d.totient : ℝ) -
      TauCeti.Real.logIntegral (L : ℝ) / (d.totient : ℝ) : ℝ) : ℂ)
  have hshift :
      (∑ b ∈ R, χ (b : ZMod d) *
          (((Nat.primeCountingMod (U : ℝ) d b : ℝ) -
              (Nat.primeCountingMod (L : ℝ) d b : ℝ) : ℝ) : ℂ)) =
        ∑ b ∈ R, χ (b : ZMod d) *
          ((((Nat.primeCountingMod (U : ℝ) d b : ℝ) -
                TauCeti.Real.logIntegral (U : ℝ) / (d.totient : ℝ)) -
              ((Nat.primeCountingMod (L : ℝ) d b : ℝ) -
                TauCeti.Real.logIntegral (L : ℝ) / (d.totient : ℝ)) : ℝ) : ℂ) := by
    have hzero_mul : ∑ b ∈ R, χ (b : ZMod d) * li_diff = 0 := by
      rw [← Finset.sum_mul, hzero, zero_mul]
    rw [← sub_zero (∑ b ∈ R, _), ← hzero_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [li_diff, Complex.ofReal_sub]; ring
  rw [hcop_eq, hgroup, hshift]
  have hterm_bd : ∀ b ∈ R,
      ‖χ (b : ZMod d) *
          ((((Nat.primeCountingMod (U : ℝ) d b : ℝ) -
                TauCeti.Real.logIntegral (U : ℝ) / (d.totient : ℝ)) -
              ((Nat.primeCountingMod (L : ℝ) d b : ℝ) -
                TauCeti.Real.logIntegral (L : ℝ) / (d.totient : ℝ)) : ℝ) : ℂ)‖ ≤
        2 * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) := fun b hb ↦ by
    have hb_cop : IsCoprime (b : ℤ) (d : ℤ) := (Finset.mem_filter.mp hb).2.isCoprime
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans ?_
    refine (abs_sub _ _).trans ?_
    have hEU := hSW (U : ℝ) hU_r d hd1 hdU b hb_cop
    have hEL := hSW (L : ℝ) hL_r d hd1 hdL b hb_cop
    have hexp_le : Real.exp (-c₃ * Real.sqrt (Real.log (U : ℝ))) ≤
        Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hlog_le) (by linarith))
    have hEU' : C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (U : ℝ))) ≤
        C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hEL' : C_sw * (L : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) ≤
        C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) := by gcongr
    linarith
  have hcardR : (R.card : ℝ) ≤ (d : ℝ) :=
    Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (Finset.card_range d))
  calc ‖∑ b ∈ R, χ (b : ZMod d) * _‖
      ≤ ∑ b ∈ R, ‖χ (b : ZMod d) * _‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ R, (2 * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ)))) :=
        Finset.sum_le_sum hterm_bd
    _ = (R.card : ℝ) * (2 * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ)))) := by
        simp
    _ ≤ (d : ℝ) * (2 * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = 2 * (d : ℝ) * C_sw * (U : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L : ℝ))) := by ring

/-- Siegel--Walfisz bound for `bilinearBetaSum` at small conductors
$2 \le d \le (\log \lfloor N^{1/2}\rfloor_+)^{B_{\mathrm{sw}}}$. -/
theorem norm_bilinearBetaSum_le_sw {N X d : ℕ} (hN16 : 16 ≤ N) (hNX : N ≤ X) (hX2N : X ≤ 2 * N)
    {η : ℝ} {B_sw C_sw c₃ : ℝ} (hB_sw : 0 < B_sw) (hC_sw : 0 < C_sw) (hc₃ : 0 < c₃)
    (hSW : ∀ (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B_sw →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C_sw * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
    (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1)
    (hdL : (d : ℝ) ≤ (Real.log (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ)) ^ B_sw) :
    ‖bilinearBetaSum N η χ X‖ ≤
      8 * (d : ℝ) * C_sw * (N : ℝ) * Real.log (N : ℝ) *
        Real.exp (-c₃ * Real.sqrt (Real.log (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ))) := by
  classical
  let L₀ : ℕ := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊
  have hL₀_4 : 4 ≤ L₀ := by
    refine Nat.le_floor ?_
    rw [← Real.sqrt_eq_rpow]
    calc (4 : ℝ) = Real.sqrt (16 : ℝ) := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hN16)
  have hL₀_2 : 2 ≤ L₀ := by omega
  have hL₀_le_N : L₀ ≤ N := by
    have h1 : (L₀ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact_mod_cast h1.trans h2
  have hsum_eq :
      bilinearBetaSum N η χ X =
        ∑ m ∈ (Finset.Icc 1 L₀).filter (fun m : ℕ ↦ m.Prime ∧ (N : ℝ) ^ η < (m : ℝ)),
          χ (m : ZMod d) *
            ∑ k ∈ (Finset.Ioc L₀ (X / m)).filter Nat.Prime, χ (k : ZMod d) := by
    rw [bilinearBetaSum]
    have h1 :
        ∑ m ∈ Finset.Icc 1 X,
            ∑ k ∈ (Finset.Icc 1 X).filter (fun k ↦ m * k ≤ X),
              alphaBeta1 N η m * betaBeta2 N η k * χ ((m * k : ℕ) : ZMod d) =
          ∑ m ∈ (Finset.Icc 1 L₀).filter (fun m : ℕ ↦ m.Prime ∧ (N : ℝ) ^ η < (m : ℝ)),
            ∑ k ∈ (Finset.Icc 1 X).filter (fun k ↦ m * k ≤ X),
              alphaBeta1 N η m * betaBeta2 N η k * χ ((m * k : ℕ) : ZMod d) := by
      symm
      refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_Icc] at hm
        exact Finset.mem_Icc.mpr ⟨hm.1.1, hm.1.2.trans (hL₀_le_N.trans hNX)⟩
      · rw [Finset.mem_Icc] at hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hnot
        have hα0 : alphaBeta1 N η m = 0 := by
          dsimp [alphaBeta1]
          rw [ite_eq_right]
          rintro ⟨hm_pr, hm_gt, hm_le⟩
          exact hnot ⟨⟨hm.1, Nat.le_floor hm_le⟩, hm_pr, hm_gt⟩
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hα0]
    rw [h1]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_mem := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
    have hα1 : alphaBeta1 N η m = 1 := by
      dsimp [alphaBeta1]
      have hm_le : (m : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hm_mem.1).2).trans (Nat.floor_le (by positivity))
      simp only [hm_mem.2.1, hm_mem.2.2, hm_le, and_self, ↓reduceIte]
    have hinner :
        (∑ k ∈ (Finset.Icc 1 X).filter (fun k ↦ m * k ≤ X),
            alphaBeta1 N η m * betaBeta2 N η k * χ ((m * k : ℕ) : ZMod d)) =
          ∑ k ∈ (Finset.Ioc L₀ (X / m)).filter Nat.Prime, χ (m : ZMod d) * χ (k : ZMod d) := by
      have hfilt_eq :
          (Finset.Icc 1 X).filter (fun k ↦ m * k ≤ X ∧ betaBeta2 N η k ≠ 0) =
            (Finset.Ioc L₀ (X / m)).filter Nat.Prime := by
        ext k
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        dsimp only [betaBeta2]
        constructor
        · rintro ⟨⟨_, _⟩, hmk, hk_ne⟩
          split_ifs at hk_ne with hk
          · have hk_gt : L₀ < k := (Nat.floor_lt (by positivity)).mpr hk.2.1
            have hk_le : k ≤ X / m := (Nat.le_div_iff_mul_le hm1).mpr (mul_comm k m ▸ hmk)
            exact ⟨⟨hk_gt, hk_le⟩, hk.1⟩
          · exact absurd rfl hk_ne
        · rintro ⟨⟨hk_gt, hk_le⟩, hk_pr⟩
          have hmk : m * k ≤ X := mul_comm k m ▸ (Nat.le_div_iff_mul_le hm1).mp hk_le
          have hkX : k ≤ X := (Nat.le_mul_of_pos_left k hm1).trans hmk
          have hk_r : (N : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) := (Nat.floor_lt (by positivity)).mp hk_gt
          have hk_ub : (k : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η) :=
            beta2_le_of_mul_le (by omega) hm_mem.2.2 (hmk.trans hX2N)
          refine ⟨⟨hk_pr.one_le, hkX⟩, hmk, ?_⟩
          simp only [hk_pr, hk_r, hk_ub, and_self, ↓reduceIte, ne_eq, one_ne_zero,
            not_false_eq_true]
      calc ∑ k ∈ (Finset.Icc 1 X).filter (fun k ↦ m * k ≤ X),
              alphaBeta1 N η m * betaBeta2 N η k * χ ((m * k : ℕ) : ZMod d)
          = ∑ k ∈ (Finset.Icc 1 X).filter (fun k ↦ m * k ≤ X ∧ betaBeta2 N η k ≠ 0),
              alphaBeta1 N η m * betaBeta2 N η k * χ ((m * k : ℕ) : ZMod d) := by
            symm
            refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
            · simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩
            · simp only [Finset.mem_filter] at hk hnot
              have hb0 : betaBeta2 N η k = 0 := by
                by_contra hne; exact hnot ⟨hk.1, hk.2, hne⟩
              simp [hb0]
        _ = ∑ k ∈ (Finset.Ioc L₀ (X / m)).filter Nat.Prime,
              χ (m : ZMod d) * χ (k : ZMod d) := by
            rw [hfilt_eq]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_mem := Finset.mem_filter.mp hk
            have hk_r : (N : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) :=
              (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hk_mem.1).1
            have hmk : m * k ≤ 2 * N :=
              (mul_comm k m ▸ (Nat.le_div_iff_mul_le hm1).mp (Finset.mem_Ioc.mp hk_mem.1).2).trans
                hX2N
            have hk_ub : (k : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η) :=
              beta2_le_of_mul_le (by omega) hm_mem.2.2 hmk
            have hβ1 : betaBeta2 N η k = 1 := by
              dsimp [betaBeta2]; simp only [hk_mem.2, hk_r, hk_ub, and_self, ↓reduceIte]
            rw [hα1, hβ1, one_mul, one_mul, Nat.cast_mul, map_mul]
    rw [hinner, Finset.mul_sum]
  rw [hsum_eq]
  have hterm : ∀ m ∈ (Finset.Icc 1 L₀).filter (fun m : ℕ ↦ m.Prime ∧ (N : ℝ) ^ η < (m : ℝ)),
      ‖χ (m : ZMod d) * ∑ k ∈ (Finset.Ioc L₀ (X / m)).filter Nat.Prime, χ (k : ZMod d)‖ ≤
        4 * (d : ℝ) * C_sw * (N : ℝ) * (m : ℝ)⁻¹ *
          Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ))) := fun m hm ↦ by
    have hm_mem := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
    have hm_le_L₀ : m ≤ L₀ := (Finset.mem_Icc.mp hm_mem.1).2
    have hL₀_le_U : L₀ ≤ X / m := by
      rw [Nat.le_div_iff_mul_le hm1]
      have h1 : (L₀ : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
        calc (L₀ : ℝ) * (m : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul (Nat.floor_le (by positivity))
                ((Nat.cast_le.mpr hm_le_L₀).trans (Nat.floor_le (by positivity)))
                (by positivity) (by positivity)
          _ = (N : ℝ) := by
              rw [← Real.rpow_add (by positivity), add_halves, Real.rpow_one]
      exact (by exact_mod_cast h1 : L₀ * m ≤ N).trans hNX
    have hsw := norm_sum_Ioc_prime_dirichletCharacter_le_sw hd hχ hC_sw hc₃ hB_sw hSW
      hL₀_2 hL₀_le_U hdL
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans ?_
    refine hsw.trans ?_
    have hdiv_le : ((X / m : ℕ) : ℝ) ≤ 2 * (N : ℝ) * (m : ℝ)⁻¹ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      rw [← div_eq_mul_inv, le_div_iff₀ hm_pos]
      exact_mod_cast (Nat.div_mul_le_self X m).trans hX2N
    calc 2 * (d : ℝ) * C_sw * ((X / m : ℕ) : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ)))
        ≤ 2 * (d : ℝ) * C_sw * (2 * (N : ℝ) * (m : ℝ)⁻¹) *
            Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ))) := by gcongr
      _ = 4 * (d : ℝ) * C_sw * (N : ℝ) * (m : ℝ)⁻¹ *
            Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ))) := by ring
  have hinv_sum :
      ∑ m ∈ (Finset.Icc 1 L₀).filter (fun m : ℕ ↦ m.Prime ∧ (N : ℝ) ^ η < (m : ℝ)), (m : ℝ)⁻¹ ≤
        2 * Real.log (N : ℝ) := by
    have h1 :
        ∑ m ∈ (Finset.Icc 1 L₀).filter (fun m : ℕ ↦ m.Prime ∧ (N : ℝ) ^ η < (m : ℝ)), (m : ℝ)⁻¹ ≤
          ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans hL₀_le_N⟩)
        fun _ _ _ ↦ by positivity
    have h2 : ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) :=
      (Nat.sum_Icc_inv_le_log_add_one (by omega : 1 ≤ N)).trans_eq (add_comm _ _)
    have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
      have : Real.exp 1 ≤ (N : ℝ) :=
        Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ N))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    linarith
  calc ‖∑ m ∈ (Finset.Icc 1 L₀).filter (fun m : ℕ ↦ m.Prime ∧ (N : ℝ) ^ η < (m : ℝ)), _‖
      ≤ ∑ m ∈ (Finset.Icc 1 L₀).filter (fun m : ℕ ↦ m.Prime ∧ (N : ℝ) ^ η < (m : ℝ)), _ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ (Finset.Icc 1 L₀).filter (fun m : ℕ ↦ m.Prime ∧ (N : ℝ) ^ η < (m : ℝ)),
          (4 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ)))) *
            (m : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun m hm ↦ (hterm m hm).trans_eq (by ring)
    _ = (4 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ)))) *
          ∑ m ∈ (Finset.Icc 1 L₀).filter (fun m : ℕ ↦ m.Prime ∧ (N : ℝ) ^ η < (m : ℝ)),
            (m : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ (4 * (d : ℝ) * C_sw * (N : ℝ) * Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ)))) *
          (2 * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hinv_sum (by positivity)
    _ = 8 * (d : ℝ) * C_sw * (N : ℝ) * Real.log (N : ℝ) *
          Real.exp (-c₃ * Real.sqrt (Real.log (L₀ : ℝ))) := by ring

private noncomputable def thetaTwist {d : ℕ} (χ : DirichletCharacter ℂ d) (k : ℕ) : ℂ :=
  ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ (p : ZMod d)

private lemma norm_thetaTwist_sub_psiTwist_le {d : ℕ} (hd : 1 ≤ d)
    (χ : DirichletCharacter ℂ d) {k : ℕ} (hk : 2 ≤ k) :
    ‖thetaTwist χ k - Chebyshev.psiTwist χ (k : ℝ)‖ ≤
      2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  have hIoc_eq : Finset.Ioc 0 k = {1} ∪ Finset.Icc 2 k := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hpsi_split :
      Chebyshev.psiTwist χ (k : ℝ) =
        ∑ n ∈ Finset.Icc 2 k, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) := by
    rw [Chebyshev.psiTwist_def, Nat.floor_natCast, hIoc_eq,
      Finset.sum_union (by simp), Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one]
    simp
  have htheta_eq :
      thetaTwist χ k =
        ∑ n ∈ Finset.Icc 2 k, ((if n.Prime then Real.log (n : ℝ) else 0 : ℝ) : ℂ) *
          χ (n : ZMod d) := by
    rw [thetaTwist, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp
  rw [hpsi_split, htheta_eq, ← Finset.sum_sub_distrib]
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hsub_le :
      ∑ n ∈ Finset.Icc 2 k,
          ‖((if n.Prime then Real.log (n : ℝ) else 0) -
              ArithmeticFunction.vonMangoldt n : ℝ)‖ ≤
        2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
    have hpt : ∀ n ∈ Finset.Icc 2 k,
        ‖(if n.Prime then Real.log (n : ℝ) else 0) - ArithmeticFunction.vonMangoldt n‖ =
          ArithmeticFunction.vonMangoldt n - (if n.Prime then Real.log (n : ℝ) else 0) := by
      intro n _
      by_cases hpr : n.Prime
      · simp [hpr, ArithmeticFunction.vonMangoldt_apply_prime hpr]
      · simp [hpr, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ∑ n ∈ Finset.Icc 2 k,
            ‖(if n.Prime then Real.log (n : ℝ) else 0) - ArithmeticFunction.vonMangoldt n‖
        = ∑ n ∈ Finset.Icc 2 k,
            (ArithmeticFunction.vonMangoldt n - (if n.Prime then Real.log (n : ℝ) else 0)) :=
          Finset.sum_congr rfl hpt
      _ = (∑ n ∈ Finset.Icc 2 k, ArithmeticFunction.vonMangoldt n) -
            ∑ n ∈ (Finset.Icc 2 k).filter Nat.Prime, Real.log (n : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_filter]
      _ = Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
          have h01 : Finset.Icc 0 k = {0, 1} ∪ Finset.Icc 2 k := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]; omega
          have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 k) := by
            rw [Finset.disjoint_left]; intro n hn; simp only [Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_Icc] at hn ⊢; omega
          rw [h01, Finset.sum_union hdisj, Finset.sum_pair (by omega),
            ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one, zero_add,
            zero_add, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
          have hemp : ({0, 1} : Finset ℕ).filter Nat.Prime = ∅ := by decide
          rw [hemp, Finset.sum_empty, zero_add]
      _ ≤ 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := Chebyshev.psi_sub_theta_le hk_r
  calc ‖∑ n ∈ Finset.Icc 2 k,
          (((if n.Prime then Real.log (n : ℝ) else 0 : ℝ) : ℂ) * χ (n : ZMod d) -
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d))‖
      ≤ ∑ n ∈ Finset.Icc 2 k,
          ‖(((if n.Prime then Real.log (n : ℝ) else 0 : ℝ) : ℂ) -
              (ArithmeticFunction.vonMangoldt n : ℂ)) * χ (n : ZMod d)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [← sub_mul]
    _ ≤ ∑ n ∈ Finset.Icc 2 k,
          ‖(if n.Prime then Real.log (n : ℝ) else 0) - ArithmeticFunction.vonMangoldt n‖ := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
        exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    _ ≤ 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := hsub_le

private lemma sum_Icc_prime_dirichletCharacter_eq_abel {d : ℕ} (χ : DirichletCharacter ℂ d)
    {K : ℕ} (hK : 2 ≤ K) :
    ∑ p ∈ (Finset.Icc 2 K).filter Nat.Prime, χ (p : ZMod d) =
      thetaTwist χ K * ((Real.log (K : ℝ))⁻¹ : ℂ) +
        ∑ k ∈ Finset.Ico 2 K,
          thetaTwist χ k * (((Real.log (k : ℝ))⁻¹ -
            (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.Ico_self, Finset.sum_empty, add_zero]
    rw [Finset.sum_filter, Finset.sum_singleton, thetaTwist, Finset.Icc_self,
      Finset.sum_filter, Finset.sum_singleton]
    simp only [Nat.prime_two, ↓reduceIte]
    have hlog2_ne : (Real.log (2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos one_lt_two).ne'
    push_cast
    rw [mul_assoc, mul_comm (χ _), ← mul_assoc, mul_inv_cancel₀ hlog2_ne, one_mul]
  | succ k hk ih =>
    have hstep_sum :
        (∑ p ∈ (Finset.Icc 2 (k + 1)).filter Nat.Prime, χ (p : ZMod d)) =
          (∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, χ (p : ZMod d)) +
            (if (k + 1).Prime then χ ((k + 1 : ℕ) : ZMod d) else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Icc_succ_top (by omega)]
    have hstep_theta :
        thetaTwist χ (k + 1) =
          thetaTwist χ k +
            (if (k + 1).Prime then (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) * χ ((k + 1 : ℕ) : ZMod d)
              else 0) := by
      rw [thetaTwist, thetaTwist, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_Icc_succ_top (by omega)]
    have hlog_ne : (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
    have hterm_eq :
        (if (k + 1).Prime then χ ((k + 1 : ℕ) : ZMod d) else 0) =
          (thetaTwist χ (k + 1) - thetaTwist χ k) *
            ((Real.log ((k + 1 : ℕ) : ℝ))⁻¹ : ℂ) := by
      rw [hstep_theta, add_sub_cancel_left]
      split_ifs
      · push_cast at hlog_ne ⊢
        rw [mul_assoc, mul_comm (χ _), ← mul_assoc, mul_inv_cancel₀ hlog_ne, one_mul]
      · simp
    rw [hstep_sum, ih, Finset.sum_Ico_succ_top hk, hterm_eq]
    push_cast
    ring

private lemma sum_Ioc_prime_dirichletCharacter_eq_abel {d : ℕ} (χ : DirichletCharacter ℂ d)
    {L U : ℕ} (hL : 2 ≤ L) (hLU : L ≤ U) :
    ∑ p ∈ (Finset.Ioc L U).filter Nat.Prime, χ (p : ZMod d) =
      thetaTwist χ U * ((Real.log (U : ℝ))⁻¹ : ℂ) -
        thetaTwist χ L * ((Real.log (L : ℝ))⁻¹ : ℂ) +
        ∑ k ∈ Finset.Ico L U,
          thetaTwist χ k * (((Real.log (k : ℝ))⁻¹ -
            (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  have hsub : (Finset.Icc 2 L).filter Nat.Prime ⊆ (Finset.Icc 2 U).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hLU)
  have hfilt :
      (Finset.Ioc L U).filter Nat.Prime =
        (Finset.Icc 2 U).filter Nat.Prime \ (Finset.Icc 2 L).filter Nat.Prime := by
    ext n; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨by omega, h2⟩, hp⟩, fun ⟨⟨_, hle⟩, _⟩ ↦ by omega⟩
    · rintro ⟨⟨⟨_, h2⟩, hp⟩, hnot⟩
      exact ⟨⟨by by_contra hle; exact hnot ⟨⟨by omega, by omega⟩, hp⟩, h2⟩, hp⟩
  rw [hfilt, Finset.sum_sdiff_eq_sub hsub,
    sum_Icc_prime_dirichletCharacter_eq_abel χ (hL.trans hLU),
    sum_Icc_prime_dirichletCharacter_eq_abel χ hL]
  have hsub_co : Finset.Ico 2 L ⊆ Finset.Ico 2 U := Finset.Ico_subset_Ico_right hLU
  have hsdiff_co : Finset.Ico L U = Finset.Ico 2 U \ Finset.Ico 2 L := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_sdiff]; omega
  rw [hsdiff_co, Finset.sum_sdiff_eq_sub hsub_co]
  ring

private lemma sum_Ico_inv_log_sub_succ {L U : ℕ} (hLU : L ≤ U) :
    ∑ k ∈ Finset.Ico L U, ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) =
      (Real.log (L : ℝ))⁻¹ - (Real.log (U : ℝ))⁻¹ := by
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

/-- Discrete Abel summation bound for $\varphi(d)^{-1}$-weighted primitive prime character sums
$\sum_{d=2}^D \varphi(d)^{-1} \sum_{\chi \bmod d}^* \|\sum_{L < p \le U} \chi(p)\|$ when
$D \le \sqrt{L}$. -/
theorem sum_Icc_inv_totient_sum_Ioc_prime_le
    {C_sw c_sw : ℝ} (hC_sw : 0 < C_sw) (hc_sw : 0 < c_sw)
    (hSW : ∀ (x : ℝ), 3 ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ (2 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖Chebyshev.psiTwist χ x‖ ≤ C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)))
    {D L U : ℕ} (hL3 : 3 ≤ L) (hLU : L ≤ U) (hDL : (D : ℝ) ≤ Real.sqrt (L : ℝ)) :
    ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive,
        ‖∑ p ∈ (Finset.Ioc L U).filter Nat.Prime, χ (p : ZMod d)‖ ≤
      3 * (C_sw + 2 + 3 * (2 ^ 20 : ℝ)) * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 := by
  let prim (d : ℕ) :=
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  have hL2 : 2 ≤ L := by omega
  have hL_r : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
  have hU_r : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hL3.trans hLU
  have hlogL1 : 1 ≤ Real.log (L : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hL_r)
  have hlogU1 : 1 ≤ Real.log (U : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hU_r)
  let C₀ : ℝ := C_sw + 2 + 3 * (2 ^ 20 : ℝ)
  have hC₀_pos : 0 < C₀ := by positivity
  have hk_bd : ∀ k : ℕ, L ≤ k → k ≤ U →
      ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ k‖ ≤
        C₀ * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 := fun k hkL _ ↦ by
    have hk3 : 3 ≤ k := hL3.trans hkL
    have hk2 : 2 ≤ k := by omega
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hlogk1 : 1 ≤ Real.log (k : ℝ) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hk_r)
    have hDk : (D : ℝ) ≤ Real.sqrt (k : ℝ) :=
      hDL.trans (Real.sqrt_le_sqrt (by exact_mod_cast hkL))
    let P₀ : ℕ := max 1 ⌊(Real.log (k : ℝ)) ^ (2 : ℝ)⌋₊
    have hP₀_1 : 1 ≤ P₀ := le_max_left _ _
    have hP₀_le : (P₀ : ℝ) ≤ (Real.log (k : ℝ)) ^ (2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Real.log (k : ℝ)) ^ (2 : ℝ) := Real.one_le_rpow hlogk1 (by norm_num)
      dsimp only [P₀]
      rcases max_choice 1 ⌊(Real.log (k : ℝ)) ^ (2 : ℝ)⌋₊ with hmax | hmax
      · rw [hmax, Nat.cast_one]; exact h1
      · rw [hmax]; exact Nat.floor_le (by positivity)
    have hsplit_D : Finset.Icc 2 D ⊆ Finset.Icc 2 (min D P₀) ∪ Finset.Ioc P₀ D := by
      intro d hd; rw [Finset.mem_Icc] at hd
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      by_cases hle : d ≤ P₀
      · left; exact ⟨hd.1, le_min hd.2 hle⟩
      · right; exact ⟨not_le.mp hle, hd.2⟩
    have hdiff_bd :
        ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ prim d, ‖thetaTwist χ k - Chebyshev.psiTwist χ (k : ℝ)‖ ≤
          2 * (k : ℝ) * Real.log (k : ℝ) := by
      have h1 : ∀ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ prim d, ‖thetaTwist χ k - Chebyshev.psiTwist χ (k : ℝ)‖ ≤
          2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := fun d hd ↦ by
        have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
        calc (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ k - Chebyshev.psiTwist χ (k : ℝ)‖
            ≤ (d.totient : ℝ)⁻¹ * ∑ _χ ∈ prim d, (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun χ _ ↦ norm_thetaTwist_sub_psiTwist_le hd1 χ hk2)
                (by positivity)
          _ = ((d.totient : ℝ)⁻¹ * ((prim d).card : ℝ)) *
                (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by simp; ring
          _ ≤ 1 * (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (Chebyshev.inv_totient_mul_card_primitive_le_one hd1) (by positivity)
          _ = 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := one_mul _
      have hcardD : ((Finset.Icc 2 D).card : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 D).card ≤ D)
      calc ∑ d ∈ Finset.Icc 2 D, _
          ≤ ∑ _d ∈ Finset.Icc 2 D, (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) :=
            Finset.sum_le_sum h1
        _ = ((Finset.Icc 2 D).card : ℝ) * (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by simp
        _ ≤ Real.sqrt (k : ℝ) * (2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (hcardD.trans hDk) (by positivity)
        _ = 2 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * Real.log (k : ℝ) := by ring
        _ = 2 * (k : ℝ) * Real.log (k : ℝ) := by rw [Real.mul_self_sqrt (by positivity)]
    let fψ (d : ℕ) : ℝ := (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖Chebyshev.psiTwist χ (k : ℝ)‖
    have hfψ_nn : ∀ d, 0 ≤ fψ d := fun _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hsm : ∑ d ∈ Finset.Icc 2 (min D P₀), fψ d ≤ C_sw * (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
      have hper : ∀ d ∈ Finset.Icc 2 (min D P₀), fψ d ≤ C_sw * (k : ℝ) := fun d hd ↦ by
        have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd1 : 1 ≤ d := by omega
        have hd_P₀ : (d : ℝ) ≤ (Real.log (k : ℝ)) ^ (2 : ℝ) :=
          (Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans (min_le_right _ _))).trans hP₀_le
        have : NeZero d := ⟨by omega⟩
        have hchi : ∀ χ ∈ prim d, ‖Chebyshev.psiTwist χ (k : ℝ)‖ ≤ C_sw * (k : ℝ) :=
          fun χ hχ ↦ by
            have hprim := (Finset.mem_filter.mp hχ).2
            have hχ_ne : χ ≠ 1 := fun h1 ↦ by
              have hc1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
              rw [(DirichletCharacter.isPrimitive_def χ).mp hprim] at hc1; omega
            exact (hSW (k : ℝ) hk_r d hd_P₀ χ hχ_ne).trans
              (mul_le_of_le_one_right (by positivity)
                (Real.exp_le_one_iff.mpr
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_sw.le) (Real.sqrt_nonneg _))))
        calc fψ d ≤ ((d.totient : ℝ)⁻¹ * ((prim d).card : ℝ)) * (C_sw * (k : ℝ)) := by
              dsimp [fψ]; rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa using Finset.sum_le_sum hchi
          _ ≤ 1 * (C_sw * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (Chebyshev.inv_totient_mul_card_primitive_le_one hd1) (by positivity)
          _ = C_sw * (k : ℝ) := one_mul _
      have hcardP : ((Finset.Icc 2 (min D P₀)).card : ℝ) ≤ (Real.log (k : ℝ)) ^ (2 : ℝ) :=
        (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega :
          (Finset.Icc 2 (min D P₀)).card ≤ P₀)).trans hP₀_le
      calc ∑ d ∈ Finset.Icc 2 (min D P₀), fψ d
          ≤ ∑ _d ∈ Finset.Icc 2 (min D P₀), (C_sw * (k : ℝ)) := Finset.sum_le_sum hper
        _ = ((Finset.Icc 2 (min D P₀)).card : ℝ) * (C_sw * (k : ℝ)) := by simp
        _ ≤ (Real.log (k : ℝ)) ^ (2 : ℝ) * (C_sw * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardP (by positivity)
        _ = C_sw * (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by norm_cast; ring
    have hlg : ∑ d ∈ Finset.Ioc P₀ D, fψ d ≤
        3 * (2 ^ 20 : ℝ) * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 := by
      refine (Chebyshev.sum_Ioc_primitive_psiTwist_le hk_r hP₀_1 hDk).trans ?_
      have h1 : (k : ℝ) / (P₀ : ℝ) ≤ (k : ℝ) :=
        div_le_self (by positivity) (by exact_mod_cast hP₀_1)
      have h2 : (k : ℝ) ^ (19 / 20 : ℝ) ≤ (k : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by linarith : (1 : ℝ) ≤ (k : ℝ)) (by norm_num : (19 / 20 : ℝ) ≤ 1)
      have h3 : (D : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) :=
        (mul_le_mul_of_nonneg_right hDk (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (by positivity))
      have hsum3 : (k : ℝ) / (P₀ : ℝ) + (k : ℝ) ^ (19 / 20 : ℝ) +
          (D : ℝ) * Real.sqrt (k : ℝ) ≤ 3 * (k : ℝ) := by linarith
      calc (2 ^ 20 : ℝ) * ((k : ℝ) / (P₀ : ℝ) + (k : ℝ) ^ (19 / 20 : ℝ) +
              (D : ℝ) * Real.sqrt (k : ℝ)) * (Real.log (k : ℝ)) ^ 7
          ≤ (2 ^ 20 : ℝ) * (3 * (k : ℝ)) * (Real.log (k : ℝ)) ^ 7 := by gcongr
        _ = 3 * (2 ^ 20 : ℝ) * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 := by ring
    have hpsi_tot : ∑ d ∈ Finset.Icc 2 D, fψ d ≤
        (C_sw + 3 * (2 ^ 20 : ℝ)) * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 := by
      have hunion_le :
          (∑ d ∈ Finset.Icc 2 (min D P₀) ∪ Finset.Ioc P₀ D, fψ d) ≤
            (∑ d ∈ Finset.Icc 2 (min D P₀), fψ d) + ∑ d ∈ Finset.Ioc P₀ D, fψ d := by
        have hi := Finset.sum_union_inter (s₁ := Finset.Icc 2 (min D P₀)) (s₂ := Finset.Ioc P₀ D)
          (f := fψ)
        have hnn := Finset.sum_nonneg (s := Finset.Icc 2 (min D P₀) ∩ Finset.Ioc P₀ D)
          fun d _ ↦ hfψ_nn d
        linarith
      calc ∑ d ∈ Finset.Icc 2 D, fψ d
          ≤ ∑ d ∈ Finset.Icc 2 (min D P₀) ∪ Finset.Ioc P₀ D, fψ d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsplit_D fun d _ _ ↦ hfψ_nn d
        _ ≤ (∑ d ∈ Finset.Icc 2 (min D P₀), fψ d) + ∑ d ∈ Finset.Ioc P₀ D, fψ d := hunion_le
        _ ≤ C_sw * (k : ℝ) * (Real.log (k : ℝ)) ^ 2 +
              3 * (2 ^ 20 : ℝ) * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 := add_le_add hsm hlg
        _ ≤ C_sw * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 +
              3 * (2 ^ 20 : ℝ) * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 := by
            have h27 : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 7 :=
              pow_le_pow_right₀ hlogk1 (by decide : 2 ≤ 7)
            gcongr
        _ = (C_sw + 3 * (2 ^ 20 : ℝ)) * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 := by ring
    have htri : ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ k‖ ≤
        (∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ prim d, ‖thetaTwist χ k - Chebyshev.psiTwist χ (k : ℝ)‖) +
          ∑ d ∈ Finset.Icc 2 D, fψ d := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      dsimp [fψ]; rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ ↦ ?_) (by positivity)
      simpa [sub_add_cancel] using norm_add_le
        (thetaTwist χ k - Chebyshev.psiTwist χ (k : ℝ)) (Chebyshev.psiTwist χ (k : ℝ))
    have hlog_pow17 : Real.log (k : ℝ) ≤ (Real.log (k : ℝ)) ^ 7 := by
      simpa using pow_le_pow_right₀ hlogk1 (by decide : 1 ≤ 7)
    calc ∑ d ∈ Finset.Icc 2 D, _
        ≤ 2 * (k : ℝ) * Real.log (k : ℝ) +
            (C_sw + 3 * (2 ^ 20 : ℝ)) * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 :=
          htri.trans (add_le_add hdiff_bd hpsi_tot)
      _ ≤ 2 * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 +
            (C_sw + 3 * (2 ^ 20 : ℝ)) * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 := by gcongr
      _ = C₀ * (k : ℝ) * (Real.log (k : ℝ)) ^ 7 := by dsimp [C₀]; ring
  have habel_norm : ∀ {d : ℕ} (χ : DirichletCharacter ℂ d),
      ‖∑ p ∈ (Finset.Ioc L U).filter Nat.Prime, χ (p : ZMod d)‖ ≤
        ‖thetaTwist χ U‖ * (Real.log (U : ℝ))⁻¹ +
          ‖thetaTwist χ L‖ * (Real.log (L : ℝ))⁻¹ +
          ∑ k ∈ Finset.Ico L U,
            ‖thetaTwist χ k‖ * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) :=
    fun {d} χ ↦ by
      rw [sum_Ioc_prime_dirichletCharacter_eq_abel χ hL2 hLU]
      refine (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ((norm_sum_le _ _).trans ?_))
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkL : L ≤ k := (Finset.mem_Ico.mp hk).1
        have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        have hsub_nn : 0 ≤ (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ :=
          sub_nonneg.mpr (inv_anti₀ hlk (Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
            (by exact_mod_cast Nat.le_succ k)))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsub_nn]
  have hS1 : ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ prim d, ‖thetaTwist χ U‖ * (Real.log (U : ℝ))⁻¹ ≤
      C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 := by
    have heq : ∀ d ∈ Finset.Icc 2 D,
        (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ U‖ * (Real.log (U : ℝ))⁻¹ =
          ((d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ U‖) * (Real.log (U : ℝ))⁻¹ :=
      fun d _ ↦ by rw [← Finset.sum_mul]; ring
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (hk_bd U hLU le_rfl) (by positivity)).trans
      (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hlogU1))
  have hS2 : ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ prim d, ‖thetaTwist χ L‖ * (Real.log (L : ℝ))⁻¹ ≤
      C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 := by
    have heq : ∀ d ∈ Finset.Icc 2 D,
        (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ L‖ * (Real.log (L : ℝ))⁻¹ =
          ((d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ L‖) * (Real.log (L : ℝ))⁻¹ :=
      fun d _ ↦ by rw [← Finset.sum_mul]; ring
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul]
    have hL_bd := (mul_le_mul_of_nonneg_right (hk_bd L le_rfl hLU) (by positivity)).trans
      (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hlogL1))
    exact hL_bd.trans (by gcongr)
  have hS3 : ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ∑ k ∈ Finset.Ico L U,
      ‖thetaTwist χ k‖ * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) ≤
      C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 := by
    have hswap :
        (∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ∑ k ∈ Finset.Ico L U,
            ‖thetaTwist χ k‖ * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹)) =
          ∑ k ∈ Finset.Ico L U,
            ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) *
              ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ k‖ := by
      have h1 : ∀ d ∈ Finset.Icc 2 D,
          (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ∑ k ∈ Finset.Ico L U,
              ‖thetaTwist χ k‖ * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) =
            ∑ k ∈ Finset.Ico L U,
              ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) *
                ((d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ k‖) := fun d _ ↦ by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
    rw [hswap]
    have hstep : ∀ k ∈ Finset.Ico L U,
        ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) *
          (∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ‖thetaTwist χ k‖) ≤
          ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) *
            (C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7) := fun k hk ↦ by
      rcases Finset.mem_Ico.mp hk with ⟨hkL, hkU⟩
      have hk1 : 1 ≤ k := by have := hL3; omega
      have hlk : 0 < Real.log (k : ℝ) :=
        Real.log_pos (by have := hL3; exact_mod_cast (by omega : 1 < k))
      have hsub_nn : 0 ≤ (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ :=
        sub_nonneg.mpr (inv_anti₀ hlk (Real.log_le_log (by exact_mod_cast hk1)
          (by exact_mod_cast Nat.le_succ k)))
      have hlog_le : Real.log (k : ℝ) ≤ Real.log (U : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hkU.le)
      refine mul_le_mul_of_nonneg_left ((hk_bd k hkL hkU.le).trans ?_) hsub_nn
      have hlog_k_nn : 0 ≤ Real.log (k : ℝ) := hlk.le
      gcongr
    calc ∑ k ∈ Finset.Ico L U, _
        ≤ ∑ k ∈ Finset.Ico L U, ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) *
            (C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7) := Finset.sum_le_sum hstep
      _ = ((Real.log (L : ℝ))⁻¹ - (Real.log (U : ℝ))⁻¹) *
            (C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7) := by
          rw [← Finset.sum_mul, sum_Ico_inv_log_sub_succ hLU]
      _ ≤ 1 * (C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (Real.log (L : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlogL1
          have h2 : 0 ≤ (Real.log (U : ℝ))⁻¹ := by positivity
          linarith
      _ = C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 := one_mul _
  have htot : ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ prim d, ‖∑ p ∈ (Finset.Ioc L U).filter Nat.Prime, χ (p : ZMod d)‖ ≤
      (∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ prim d, ‖thetaTwist χ U‖ * (Real.log (U : ℝ))⁻¹) +
        (∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ prim d, ‖thetaTwist χ L‖ * (Real.log (L : ℝ))⁻¹) +
        ∑ d ∈ Finset.Icc 2 D, (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim d, ∑ k ∈ Finset.Ico L U,
          ‖thetaTwist χ k‖ * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ ↦ habel_norm χ) (by positivity)
  calc ∑ d ∈ Finset.Icc 2 D, _
      ≤ C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 + C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 +
          C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 := htot.trans (add_le_add (add_le_add hS1 hS2) hS3)
    _ = 3 * C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ 7 := by ring

end PaperLib.NumberTheory.Sieve
