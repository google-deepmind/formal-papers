module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import PaperLib.NumberTheory.SteinhausMultiplicative.UniformShellLower
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Selberg's Uniform Sathe–Selberg Bounds on Homogeneous $\Omega$-Shells

This module establishes Selberg's uniform two-sided counting bounds for the homogeneous
prime-factor shells $N_\Omega(m, x) = \{1 \le n \le \lfloor x \rfloor : \Omega(n) = m\}$
(`SteinhausMultiplicative.omegaShell m x`) across the full subcritical range
$1 \le m \le (2 - \delta)\log\log x$ ($\delta \in (0, 2)$) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SteinhausMultiplicative.uniform_selberg_omega_shell_bounds`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Real

namespace SteinhausMultiplicative

private lemma exp_one_lt_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : Real.exp 1 < Real.log x := by
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact (show Real.exp 1 < Real.log 16 by
    rw [hlog16]; linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]).trans_le
    (Real.log_le_log (by positivity) hx)

private lemma one_lt_log_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    1 < Real.log (Real.log x) := by
  simpa only [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_log_of_sixteen_le hx)

private lemma landau_scale_pos (m : ℕ) {x : ℝ} (hx : 16 ≤ x) :
    0 < x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ) := by
  have hlog : 0 < Real.log x := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hx)
  have hll : 0 < Real.log (Real.log x) := zero_lt_one.trans (one_lt_log_log_of_sixteen_le hx)
  have hfac : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-! ### 1. Odd $\Omega$-Shells, Dyadic Decomposition, and Uniform Upper Bound -/

private def oddOmegaSet (j N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun d ↦ Odd d ∧ ArithmeticFunction.cardFactors d = j

private lemma mem_oddOmegaSet {j N d : ℕ} :
    d ∈ oddOmegaSet j N ↔ 1 ≤ d ∧ d ≤ N ∧ Odd d ∧ ArithmeticFunction.cardFactors d = j := by
  simp only [oddOmegaSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private def oddPrimesLE (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).erase 2

private lemma mem_oddPrimesLE {N p : ℕ} :
    p ∈ oddPrimesLE N ↔ p ≤ N ∧ p.Prime ∧ p ≠ 2 := by
  rw [oddPrimesLE, Finset.mem_erase, Nat.mem_primesLE]; tauto

private lemma sum_Icc_two_mul_two_pow_div_pow_le {p M : ℕ} (hp3 : 3 ≤ p) :
    ∑ a ∈ Finset.Icc 2 M, (a : ℝ) * (2 : ℝ) ^ (a - 1) / (p : ℝ) ^ a ≤ 24 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have htel : ∀ K : ℕ, ∑ k ∈ Finset.range K, (((k : ℝ) + 2) * (2 / 3 : ℝ) ^ k) =
      12 - (3 * (K : ℝ) + 12) * (2 / 3 : ℝ) ^ K := by
    intro K; induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ']; push_cast; ring
  rcases lt_or_ge M 2 with hM | hM
  · rw [Finset.Icc_eq_empty (not_le.mpr hM), Finset.sum_empty]; positivity
  · have himg : Finset.Icc 2 M = (Finset.range (M - 1)).image (· + 2) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun h ↦ ⟨a - 2, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
    calc ∑ a ∈ Finset.Icc 2 M, (a : ℝ) * (2 : ℝ) ^ (a - 1) / (p : ℝ) ^ a
        = ∑ k ∈ Finset.range (M - 1),
            ((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) / (p : ℝ) ^ (k + 2) := by
          rw [himg, Finset.sum_image fun _ _ _ _ h ↦ by omega]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
      _ ≤ ∑ k ∈ Finset.range (M - 1),
            (2 / (p : ℝ) ^ 2) * (((k : ℝ) + 2) * (2 / 3 : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h2p_le : 2 / (p : ℝ) ≤ 2 / 3 :=
            div_le_div_of_nonneg_left zero_le_two (by norm_num) (by exact_mod_cast hp3)
          have hpow := pow_le_pow_left₀ (by positivity) h2p_le k
          have hrew : ((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) / (p : ℝ) ^ (k + 2) =
              (2 / (p : ℝ) ^ 2) * (((k : ℝ) + 2) * (2 / (p : ℝ)) ^ k) := by
            push_cast; rw [pow_succ, pow_add, div_pow]; field_simp [hp_pos.ne']
          rw [hrew]; gcongr
      _ = (2 / (p : ℝ) ^ 2) * ∑ k ∈ Finset.range (M - 1), (((k : ℝ) + 2) * (2 / 3 : ℝ) ^ k) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / (p : ℝ) ^ 2) * 12 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have htail_nn : 0 ≤ (3 * ((M - 1 : ℕ) : ℝ) + 12) * (2 / 3 : ℝ) ^ (M - 1) := by
            positivity
          rw [htel (M - 1)]; linarith
      _ = 24 / (p : ℝ) ^ 2 := by ring

private lemma sum_Icc_two_mul_div_pow_le {p M : ℕ} (hp3 : 3 ≤ p) :
    ∑ a ∈ Finset.Icc 2 M, (a : ℝ) / (p : ℝ) ^ a ≤ 24 / (p : ℝ) ^ 2 := by
  refine (Finset.sum_le_sum fun a _ ↦ ?_).trans (sum_Icc_two_mul_two_pow_div_pow_le hp3)
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg a) (one_le_pow₀ one_le_two)) (by positivity)

private lemma odd_ordCompl_split {d p j N : ℕ} (hd : d ∈ oddOmegaSet j N)
    (hp : p ∈ d.primeFactors) :
    d.factorization p + ArithmeticFunction.cardFactors (ordCompl[p] d) = j ∧
      ordCompl[p] d ∈ oddOmegaSet (j - d.factorization p) N ∧ p ∈ oddPrimesLE N := by
  obtain ⟨hd1, hdN, hodd, hΩ⟩ := mem_oddOmegaSet.mp hd
  obtain ⟨hp_pr, hpd, hd0⟩ := Nat.mem_primeFactors.mp hp
  have hp_ne2 : p ≠ 2 := fun h2 ↦ by
    subst h2; exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hpd)
  have hmul : p ^ (d.factorization p) * ordCompl[p] d = d := Nat.ordProj_mul_ordCompl_eq_self d p
  have hb_pos : 1 ≤ ordCompl[p] d := Nat.ordCompl_pos p hd0
  have hodd_b : Odd (ordCompl[p] d) := (Nat.odd_mul.mp (hmul ▸ hodd)).2
  have hΩ_add : d.factorization p + ArithmeticFunction.cardFactors (ordCompl[p] d) = j := by
    have hc := ArithmeticFunction.cardFactors_mul
      (pow_ne_zero (d.factorization p) hp_pr.ne_zero) (by omega : ordCompl[p] d ≠ 0)
    rw [hmul, hΩ, ArithmeticFunction.cardFactors_apply_prime_pow hp_pr] at hc; exact hc.symm
  exact ⟨hΩ_add, mem_oddOmegaSet.mpr ⟨hb_pos, (Nat.ordCompl_le d p).trans hdN, hodd_b, by omega⟩,
    mem_oddPrimesLE.mpr ⟨(Nat.le_of_dvd hd1 hpd).trans hdN, hp_pr, hp_ne2⟩⟩

private lemma sigma_factorization_inj {S : Finset ((d : ℕ) × (fun _ : ℕ ↦ ℕ) d)} :
    ∀ x₁ ∈ S, ∀ x₂ ∈ S,
      x₁.2 = x₂.2 → x₁.1.factorization x₁.2 = x₂.1.factorization x₂.2 →
      ordCompl[x₁.2] x₁.1 = ordCompl[x₂.2] x₂.1 → x₁ = x₂ := by
  rintro ⟨d₁, p₁⟩ _ ⟨d₂, p₂⟩ _ hp_eq ha_eq hb_eq
  dsimp only at hp_eq ha_eq hb_eq
  subst hp_eq
  have hm₁ := Nat.ordProj_mul_ordCompl_eq_self d₁ p₁
  have hm₂ := Nat.ordProj_mul_ordCompl_eq_self d₂ p₁
  have hd_eq : d₁ = d₂ := by rw [← hm₁, ← hm₂, hb_eq, ha_eq]
  ext <;> [exact hd_eq; rfl]

private lemma factorial_mul_sum_oddOmegaSet_inv_le (N : ℕ) {C : ℝ} (hC : 48 ≤ C) :
    ∀ j : ℕ, (j : ℝ) ≤ 2 * ((∑ p ∈ oddPrimesLE N, (p : ℝ)⁻¹) + C) →
      (j.factorial : ℝ) * ∑ d ∈ oddOmegaSet j N, (d : ℝ)⁻¹ ≤
        ((∑ p ∈ oddPrimesLE N, (p : ℝ)⁻¹) + C) ^ j := by
  set P_odd := ∑ p ∈ oddPrimesLE N, (p : ℝ)⁻¹
  set Q := P_odd + C
  have hP_nn : 0 ≤ P_odd := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hQ_pos : 0 < Q := by dsimp [Q]; linarith
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjQ
    rcases eq_zero_or_pos j with rfl | hj1
    · rcases eq_zero_or_pos N with rfl | hN
      · simp [oddOmegaSet]
      · have hset : oddOmegaSet 0 N = {1} := by
          ext d; simp only [mem_oddOmegaSet, Finset.mem_singleton,
            ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]
          exact ⟨fun ⟨hd1, _, _, h01⟩ ↦ by omega,
            by rintro rfl; exact ⟨le_rfl, hN, odd_one, Or.inr rfl⟩⟩
        simp [hset]
    · set Sig := (oddOmegaSet j N).sigma (fun d ↦ d.primeFactors)
      have hlhs : (j : ℝ) * ∑ d ∈ oddOmegaSet j N, (d : ℝ)⁻¹ =
          ∑ x ∈ Sig, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        obtain ⟨_, _, _, hΩ⟩ := mem_oddOmegaSet.mp hd
        have hsum : (j : ℝ) = ∑ p ∈ d.primeFactors, (d.factorization p : ℝ) := by
          rw [← hΩ, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
            Nat.support_factorization, Nat.cast_sum]
        rw [hsum, Finset.sum_mul]
      set Sig₁ := Sig.filter (fun x ↦ x.1.factorization x.2 = 1)
      set Sig₂ := Sig.filter (fun x ↦ ¬x.1.factorization x.2 = 1)
      have hsplit : ∑ x ∈ Sig, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ =
          ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ +
          ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ :=
        (Finset.sum_filter_add_sum_filter_not Sig (fun x ↦ x.1.factorization x.2 = 1) _).symm
      have hSig₁_le : ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ ≤
          P_odd * ∑ b ∈ oddOmegaSet (j - 1) N, (b : ℝ)⁻¹ := by
        let ψ₁ : (d : ℕ) × (fun _ ↦ ℕ) d → ℕ × ℕ := fun x ↦ (ordCompl[x.2] x.1, x.2)
        set T₁ := oddOmegaSet (j - 1) N ×ˢ oddPrimesLE N
        have hmaps₁ : ∀ x ∈ Sig₁, ψ₁ x ∈ T₁ := by
          rintro ⟨d, p⟩ hx
          obtain ⟨hx_sig, ha1⟩ := Finset.mem_filter.mp hx
          obtain ⟨hd_mem, hp_mem⟩ := Finset.mem_sigma.mp hx_sig
          obtain ⟨_, hbm, hpm⟩ := odd_ordCompl_split hd_mem hp_mem
          have hsub : j - d.factorization p = j - 1 := by
            have ha1' : d.factorization p = 1 := ha1
            rw [ha1']
          rw [hsub] at hbm
          exact Finset.mem_product.mpr ⟨hbm, hpm⟩
        have hinj₁ : ∀ x₁ ∈ Sig₁, ∀ x₂ ∈ Sig₁, ψ₁ x₁ = ψ₁ x₂ → x₁ = x₂ := by
          rintro x₁ h₁ x₂ h₂ heq
          obtain ⟨hb_eq, hp_eq⟩ := Prod.mk.inj heq
          exact sigma_factorization_inj x₁ h₁ x₂ h₂ hp_eq
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hb_eq
        let g₁ : ℕ × ℕ → ℝ := fun bp ↦ (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹
        calc ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹
            = ∑ x ∈ Sig₁, g₁ (ψ₁ x) := Finset.sum_congr rfl fun ⟨d, p⟩ hx ↦ by
                have ha1 : d.factorization p = 1 := (Finset.mem_filter.mp hx).2
                have hmul_nat : p * ordCompl[p] d = d := by
                  have h0 := Nat.ordProj_mul_ordCompl_eq_self d p
                  conv_lhs at h0 => lhs; rw [ha1, pow_one]
                  exact h0
                have hmul : (d : ℝ) = (p : ℝ) * ((ordCompl[p] d : ℕ) : ℝ) := by
                  exact_mod_cast hmul_nat.symm
                dsimp only [g₁, ψ₁]
                calc (d.factorization p : ℝ) * (d : ℝ)⁻¹
                    = 1 * ((p : ℝ) * ((ordCompl[p] d : ℕ) : ℝ))⁻¹ := by
                      conv_lhs => lhs; rw [ha1, Nat.cast_one]
                      conv_lhs => rhs; rw [hmul]
                  _ = ((ordCompl[p] d : ℕ) : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
                      rw [one_mul, mul_inv, mul_comm]
          _ = ∑ bp ∈ Sig₁.image ψ₁, g₁ bp := (Finset.sum_image hinj₁).symm
          _ ≤ ∑ bp ∈ T₁, g₁ bp :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps₁)
                fun _ _ _ ↦ by positivity
          _ = P_odd * ∑ b ∈ oddOmegaSet (j - 1) N, (b : ℝ)⁻¹ := by
              dsimp only [T₁, P_odd, g₁]
              rw [Finset.sum_product, mul_comm, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [Finset.mul_sum]
      have hSig₂_le : ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ ≤
          ∑ a ∈ Finset.Icc 2 j,
            ((a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
              ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹ := by
        let ψ₂ : (d : ℕ) × (fun _ ↦ ℕ) d → ℕ × ℕ × ℕ :=
          fun x ↦ (x.1.factorization x.2, x.2, ordCompl[x.2] x.1)
        set T₂ := (Finset.Icc 2 j).biUnion fun a ↦
          ({a} : Finset ℕ) ×ˢ (oddPrimesLE N ×ˢ oddOmegaSet (j - a) N)
        have hmem_T₂ : ∀ a p b : ℕ, (a, p, b) ∈ T₂ ↔
            a ∈ Finset.Icc 2 j ∧ p ∈ oddPrimesLE N ∧ b ∈ oddOmegaSet (j - a) N :=
          fun a p b ↦ by simp [T₂]
        have hmaps₂ : ∀ x ∈ Sig₂, ψ₂ x ∈ T₂ := by
          rintro ⟨d, p⟩ hx
          obtain ⟨hx_sig, ha_ne1⟩ := Finset.mem_filter.mp hx
          dsimp only at hx_sig ha_ne1
          obtain ⟨hd_mem, hp_mem⟩ := Finset.mem_sigma.mp hx_sig
          obtain ⟨_, hpd, hd0⟩ := Nat.mem_primeFactors.mp hp_mem
          have ha1 : 1 ≤ d.factorization p :=
            ((Nat.prime_of_mem_primeFactors hp_mem).dvd_iff_one_le_factorization hd0).mp hpd
          obtain ⟨hΩ_add, hbm, hpm⟩ := odd_ordCompl_split hd_mem hp_mem
          dsimp only at hΩ_add
          have ha2 : 2 ≤ d.factorization p := by omega
          have haj : d.factorization p ≤ j := by omega
          exact (hmem_T₂ _ _ _).mpr ⟨Finset.mem_Icc.mpr ⟨ha2, haj⟩, hpm, hbm⟩
        have hinj₂ : ∀ x₁ ∈ Sig₂, ∀ x₂ ∈ Sig₂, ψ₂ x₁ = ψ₂ x₂ → x₁ = x₂ := by
          rintro x₁ h₁ x₂ h₂ heq
          have ha_eq : x₁.1.factorization x₁.2 = x₂.1.factorization x₂.2 := (Prod.mk.inj heq).1
          have heq2 := (Prod.mk.inj heq).2
          have hp_eq : x₁.2 = x₂.2 := (Prod.mk.inj heq2).1
          have hb_eq : ordCompl[x₁.2] x₁.1 = ordCompl[x₂.2] x₂.1 := (Prod.mk.inj heq2).2
          exact sigma_factorization_inj x₁ h₁ x₂ h₂ hp_eq ha_eq hb_eq
        let g₂ : ℕ × ℕ × ℕ → ℝ :=
          fun apb ↦ (apb.1 : ℝ) * (1 / (apb.2.1 : ℝ) ^ apb.1) * (apb.2.2 : ℝ)⁻¹
        have hT₂_sum : ∑ z ∈ T₂, g₂ z = ∑ a ∈ Finset.Icc 2 j,
            ((a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
              ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹ := by
          simp only [T₂]; rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_product]
            simp only [g₂, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
          · intro a₁ _ a₂ _ hne
            refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
            exact (Finset.mem_singleton.mp (Finset.mem_product.mp hz₁).1).symm.trans
              (Finset.mem_singleton.mp (Finset.mem_product.mp hz₂).1)
        calc ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹
            = ∑ x ∈ Sig₂, g₂ (ψ₂ x) := Finset.sum_congr rfl fun ⟨d, p⟩ _ ↦ by
                have hmul_nat : p ^ (d.factorization p) * ordCompl[p] d = d :=
                  Nat.ordProj_mul_ordCompl_eq_self d p
                dsimp only [g₂, ψ₂]
                calc (d.factorization p : ℝ) * (d : ℝ)⁻¹
                    = (d.factorization p : ℝ) *
                        ((p : ℝ) ^ (d.factorization p) * ((ordCompl[p] d : ℕ) : ℝ))⁻¹ := by
                      congr 2
                      exact_mod_cast hmul_nat.symm
                  _ = (d.factorization p : ℝ) * (1 / (p : ℝ) ^ (d.factorization p)) *
                        ((ordCompl[p] d : ℕ) : ℝ)⁻¹ := by
                      rw [mul_inv, one_div]; ring
          _ = ∑ z ∈ Sig₂.image ψ₂, g₂ z := (Finset.sum_image hinj₂).symm
          _ ≤ ∑ z ∈ T₂, g₂ z :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps₂)
                fun _ _ _ ↦ by positivity
          _ = _ := hT₂_sum
      have hfac_eq : (j.factorial : ℝ) = ((j - 1).factorial : ℝ) * (j : ℝ) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1; simp [Nat.factorial_succ, mul_comm]
      have hterm₁ : ((j - 1).factorial : ℝ) * (P_odd * ∑ b ∈ oddOmegaSet (j - 1) N, (b : ℝ)⁻¹) ≤
          P_odd * Q ^ (j - 1) := by
        have ih₁ := ih (j - 1) (by omega)
          ((by exact_mod_cast Nat.sub_le j 1 : ((j - 1 : ℕ) : ℝ) ≤ j).trans hjQ)
        nlinarith [show ((j - 1).factorial : ℝ) * (P_odd * ∑ b ∈ oddOmegaSet (j - 1) N, (b : ℝ)⁻¹) =
          P_odd * (((j - 1).factorial : ℝ) * ∑ b ∈ oddOmegaSet (j - 1) N, (b : ℝ)⁻¹) by ring]
      have hterm₂ : ((j - 1).factorial : ℝ) * (∑ a ∈ Finset.Icc 2 j,
            ((a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
              ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹) ≤ 48 * Q ^ (j - 1) := by
        rw [Finset.mul_sum]
        have hle_each : ∀ a ∈ Finset.Icc 2 j,
            ((j - 1).factorial : ℝ) * (((a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
              ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹) ≤
            (∑ p ∈ oddPrimesLE N, (a : ℝ) * (2 : ℝ) ^ (a - 1) / (p : ℝ) ^ a) * Q ^ (j - 1) := by
          intro a ha
          obtain ⟨ha2, haj⟩ := Finset.mem_Icc.mp ha
          have ih_a := ih (j - a) (by omega)
            ((by exact_mod_cast Nat.sub_le j a : ((j - a : ℕ) : ℝ) ≤ j).trans hjQ)
          have hfac_ratio :
              ((j - 1).factorial : ℝ) ≤ ((2 * Q) ^ (a - 1)) * ((j - a).factorial : ℝ) := by
            have hnat_fac : ∀ r m : ℕ, (m + r).factorial ≤ (m + r) ^ r * m.factorial := by
              intro r; induction r with
              | zero => intro m; simp
              | succ r' ihr =>
                intro m
                calc (m + (r' + 1)).factorial
                    = (m + r' + 1) * (m + r').factorial := Nat.factorial_succ _
                  _ ≤ (m + r' + 1) * ((m + r') ^ r' * m.factorial) :=
                      Nat.mul_le_mul_left _ (ihr m)
                  _ ≤ (m + r' + 1) * ((m + r' + 1) ^ r' * m.factorial) :=
                      Nat.mul_le_mul_left _
                        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r'))
                  _ = (m + (r' + 1)) ^ (r' + 1) * m.factorial := by
                      rw [show m + (r' + 1) = m + r' + 1 by omega, pow_succ']; ring
            have h1 := hnat_fac (a - 1) (j - a)
            rw [show j - a + (a - 1) = j - 1 by omega] at h1
            have hj_le_2Q : ((j - 1 : ℕ) : ℝ) ≤ 2 * Q :=
              (by exact_mod_cast Nat.sub_le j 1 : ((j - 1 : ℕ) : ℝ) ≤ j).trans hjQ
            exact (by exact_mod_cast h1 : ((j - 1).factorial : ℝ) ≤
              ((j - 1 : ℕ) : ℝ) ^ (a - 1) * ((j - a).factorial : ℝ)).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hj_le_2Q _)
                (Nat.cast_nonneg _))
          have hQ_pow : Q ^ (a - 1) * Q ^ (j - a) = Q ^ (j - 1) := by
            rw [← pow_add, show a - 1 + (j - a) = j - 1 by omega]
          have hsum_nn : 0 ≤ (a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a) :=
            mul_nonneg (Nat.cast_nonneg a) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          have hcomb_b : ((j - 1).factorial : ℝ) * ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹ ≤
              (2 * Q) ^ (a - 1) * Q ^ (j - a) := by
            have h1 := mul_le_mul_of_nonneg_right hfac_ratio
              (Finset.sum_nonneg fun _ _ ↦ by positivity :
                0 ≤ ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹)
            have h2 := mul_le_mul_of_nonneg_left ih_a
              (pow_nonneg (by positivity : 0 ≤ 2 * Q) (a - 1))
            linarith
          calc ((j - 1).factorial : ℝ) * (((a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
                  ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹)
              = ((a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
                  (((j - 1).factorial : ℝ) * ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹) := by ring
            _ ≤ ((a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
                  ((2 * Q) ^ (a - 1) * Q ^ (j - a)) := mul_le_mul_of_nonneg_left hcomb_b hsum_nn
            _ = ((a : ℝ) * (2 : ℝ) ^ (a - 1) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
                  (Q ^ (a - 1) * Q ^ (j - a)) := by rw [mul_pow]; ring
            _ = (∑ p ∈ oddPrimesLE N, (a : ℝ) * (2 : ℝ) ^ (a - 1) / (p : ℝ) ^ a) *
                  Q ^ (j - 1) := by
                rw [hQ_pow, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        calc ∑ a ∈ Finset.Icc 2 j, ((j - 1).factorial : ℝ) *
                (((a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
                  ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹)
            ≤ ∑ a ∈ Finset.Icc 2 j,
                (∑ p ∈ oddPrimesLE N, (a : ℝ) * (2 : ℝ) ^ (a - 1) / (p : ℝ) ^ a) *
                  Q ^ (j - 1) :=
              Finset.sum_le_sum hle_each
          _ = (∑ p ∈ oddPrimesLE N,
                ∑ a ∈ Finset.Icc 2 j, (a : ℝ) * (2 : ℝ) ^ (a - 1) / (p : ℝ) ^ a) *
                  Q ^ (j - 1) := by
              rw [← Finset.sum_mul, Finset.sum_comm]
          _ ≤ (∑ p ∈ oddPrimesLE N, 24 / (p : ℝ) ^ 2) * Q ^ (j - 1) := by
              refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) (by positivity)
              have hp2 := (mem_oddPrimesLE.mp hp).2.1.two_le
              have hpne := (mem_oddPrimesLE.mp hp).2.2
              exact sum_Icc_two_mul_two_pow_div_pow_le (by omega)
          _ ≤ 48 * Q ^ (j - 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h1 : ∑ p ∈ oddPrimesLE N, 24 / (p : ℝ) ^ 2 =
                  24 * ∑ p ∈ oddPrimesLE N, ((p : ℝ) ^ 2)⁻¹ := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              have h2 : ∑ p ∈ oddPrimesLE N, ((p : ℝ) ^ 2)⁻¹ ≤
                  ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.erase_subset (2 : ℕ) (Nat.primesLE N)) fun _ _ _ ↦ by positivity
              linarith [ArithmeticFunction.sum_primesLE_inv_sq_le_two N]
      have hQ_pow1 : Q * Q ^ (j - 1) = Q ^ j := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1; simp [pow_succ']
      calc (j.factorial : ℝ) * ∑ d ∈ oddOmegaSet j N, (d : ℝ)⁻¹
          = ((j - 1).factorial : ℝ) * ((j : ℝ) * ∑ d ∈ oddOmegaSet j N, (d : ℝ)⁻¹) := by
            rw [hfac_eq]; ring
        _ ≤ ((j - 1).factorial : ℝ) * (P_odd * ∑ b ∈ oddOmegaSet (j - 1) N, (b : ℝ)⁻¹ +
              ∑ a ∈ Finset.Icc 2 j, ((a : ℝ) * ∑ p ∈ oddPrimesLE N, (1 / (p : ℝ) ^ a)) *
                ∑ b ∈ oddOmegaSet (j - a) N, (b : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith [hlhs, hsplit, hSig₁_le, hSig₂_le])
              (Nat.cast_nonneg _)
        _ ≤ P_odd * Q ^ (j - 1) + 48 * Q ^ (j - 1) := by rw [mul_add]; linarith
        _ ≤ P_odd * Q ^ (j - 1) + C * Q ^ (j - 1) := by
            gcongr
        _ = Q ^ j := by dsimp [Q]; rw [← add_mul, hQ_pow1]

private lemma sum_oddOmegaSet_log_le {j : ℕ} {z C₂ : ℝ} (hz : 3 ≤ z)
    (hC₂ : ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ C₂) :
    ∑ d ∈ oddOmegaSet j ⌊z⌋₊, Real.log (d : ℝ) ≤
      Real.log 4 * z * (∑ b ∈ oddOmegaSet (j - 1) ⌊z⌋₊, (b : ℝ)⁻¹) + 24 * C₂ * z := by
  have hz_pos : 0 < z := by linarith
  set Sig := (oddOmegaSet j ⌊z⌋₊).sigma (fun d ↦ d.primeFactors)
  have hlhs : ∑ d ∈ oddOmegaSet j ⌊z⌋₊, Real.log (d : ℝ) =
      ∑ x ∈ Sig, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := by have := (mem_oddOmegaSet.mp hd).1; omega
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
    · exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  set Sig₁ := Sig.filter (fun x ↦ x.1.factorization x.2 = 1)
  set Sig₂ := Sig.filter (fun x ↦ ¬x.1.factorization x.2 = 1)
  have hsplit : ∑ x ∈ Sig, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) =
      ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) +
      ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not Sig (fun x ↦ x.1.factorization x.2 = 1) _).symm
  have hSig₁_le : ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) ≤
      Real.log 4 * z * ∑ b ∈ oddOmegaSet (j - 1) ⌊z⌋₊, (b : ℝ)⁻¹ := by
    set T₁ := (oddOmegaSet (j - 1) ⌊z⌋₊).sigma (fun b ↦ Nat.primesLE ⌊z / (b : ℝ)⌋₊)
    let φ₁ : (d : ℕ) × (fun _ ↦ ℕ) d → (b : ℕ) × (fun _ ↦ ℕ) b :=
      fun x ↦ ⟨ordCompl[x.2] x.1, x.2⟩
    have hmaps₁ : ∀ x ∈ Sig₁, φ₁ x ∈ T₁ := by
      rintro ⟨d, p⟩ hx
      obtain ⟨hx_sig, ha1⟩ := Finset.mem_filter.mp hx
      obtain ⟨hd_mem, hp_mem⟩ := Finset.mem_sigma.mp hx_sig
      obtain ⟨_, hdz, _, _⟩ := mem_oddOmegaSet.mp hd_mem
      obtain ⟨hp_pr, _, hd0⟩ := Nat.mem_primeFactors.mp hp_mem
      obtain ⟨_, hbm, _⟩ := odd_ordCompl_split hd_mem hp_mem
      have hsub : j - d.factorization p = j - 1 := by
        have ha1' : d.factorization p = 1 := ha1
        rw [ha1']
      rw [hsub] at hbm
      have hmul_nat : p * ordCompl[p] d = d := by
        have h0 := Nat.ordProj_mul_ordCompl_eq_self d p
        conv_lhs at h0 => lhs; rw [ha1, pow_one]
        exact h0
      have hb_pos : 1 ≤ ordCompl[p] d := Nat.ordCompl_pos p hd0
      have hmul : (p : ℝ) * ((ordCompl[p] d : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hmul_nat
      have hp_le_zb : p ≤ ⌊z / ((ordCompl[p] d : ℕ) : ℝ)⌋₊ := by
        rw [Nat.le_floor_iff (by positivity),
          le_div_iff₀ (Nat.cast_pos.mpr hb_pos)]
        exact hmul.trans_le ((Nat.le_floor_iff hz_pos.le).mp hdz)
      exact Finset.mem_sigma.mpr ⟨hbm, Nat.mem_primesLE.mpr ⟨hp_le_zb, hp_pr⟩⟩
    have hinj₁ : ∀ x₁ ∈ Sig₁, ∀ x₂ ∈ Sig₁, φ₁ x₁ = φ₁ x₂ → x₁ = x₂ := by
      rintro x₁ h₁ x₂ h₂ heq
      obtain ⟨hb_eq, hp_eq⟩ := Sigma.mk.inj_iff.mp heq
      exact sigma_factorization_inj x₁ h₁ x₂ h₂ (eq_of_heq hp_eq)
        ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hb_eq
    let g₁ : (b : ℕ) × (fun _ ↦ ℕ) b → ℝ := fun bp ↦ Real.log (bp.2 : ℝ)
    calc ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ)
        = ∑ x ∈ Sig₁, g₁ (φ₁ x) := Finset.sum_congr rfl fun ⟨d, p⟩ hx ↦ by
            simp [g₁, φ₁, (Finset.mem_filter.mp hx).2]
      _ = ∑ bp ∈ Sig₁.image φ₁, g₁ bp := (Finset.sum_image hinj₁).symm
      _ ≤ ∑ bp ∈ T₁, g₁ bp :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps₁)
            fun ⟨b, p⟩ hbp _ ↦ Real.log_nonneg
              (by exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sigma.mp hbp).2).one_le)
      _ = ∑ b ∈ oddOmegaSet (j - 1) ⌊z⌋₊, Chebyshev.theta (z / (b : ℝ)) := by
          simp only [T₁, g₁, Finset.sum_sigma, Chebyshev.theta_eq_sum_primesLE]
      _ ≤ ∑ b ∈ oddOmegaSet (j - 1) ⌊z⌋₊, Real.log 4 * (z / (b : ℝ)) :=
          Finset.sum_le_sum fun b _ ↦
            Chebyshev.theta_le_log4_mul_x (div_nonneg hz_pos.le (Nat.cast_nonneg b))
      _ = Real.log 4 * z * ∑ b ∈ oddOmegaSet (j - 1) ⌊z⌋₊, (b : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hSig₂_le : ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) ≤ 24 * C₂ * z := by
    let ψ₂ : (d : ℕ) × (fun _ ↦ ℕ) d → ℕ × ℕ × ℕ :=
      fun x ↦ (x.2, x.1.factorization x.2, ordCompl[x.2] x.1)
    set T₂ := (oddPrimesLE ⌊z⌋₊).biUnion fun p ↦ ({p} : Finset ℕ) ×ˢ
      ((Finset.Icc 2 ⌊z⌋₊).biUnion fun a ↦ ({a} : Finset ℕ) ×ˢ Finset.Icc 1 ⌊z / (p : ℝ) ^ a⌋₊)
    have hmem_T₂ : ∀ p a b : ℕ, (p, a, b) ∈ T₂ ↔
        p ∈ oddPrimesLE ⌊z⌋₊ ∧ a ∈ Finset.Icc 2 ⌊z⌋₊ ∧ b ∈ Finset.Icc 1 ⌊z / (p : ℝ) ^ a⌋₊ :=
      fun p a b ↦ by simp [T₂]
    have hmaps₂ : ∀ x ∈ Sig₂, ψ₂ x ∈ T₂ := by
      rintro ⟨d, p⟩ hx
      obtain ⟨hx_sig, ha_ne1⟩ := Finset.mem_filter.mp hx
      dsimp only at hx_sig ha_ne1
      obtain ⟨hd_mem, hp_mem⟩ := Finset.mem_sigma.mp hx_sig
      obtain ⟨hd1, hdz, _, _⟩ := mem_oddOmegaSet.mp hd_mem
      obtain ⟨hp_pr, hpd, hd0⟩ := Nat.mem_primeFactors.mp hp_mem
      obtain ⟨_, _, hpm⟩ := odd_ordCompl_split hd_mem hp_mem
      set a := d.factorization p; set b := ordCompl[p] d
      have ha1 : 1 ≤ a := (hp_pr.dvd_iff_one_le_factorization hd0).mp hpd
      have ha2 : 2 ≤ a := by omega
      have haz : a ≤ ⌊z⌋₊ := by
        have hlt : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
        have hpow_le : 2 ^ a ≤ d := (Nat.pow_le_pow_left hp_pr.two_le a).trans
          (Nat.le_of_dvd hd1 (Nat.ordProj_dvd d p))
        exact hlt.trans (hpow_le.trans hdz)
      have hbz : b ≤ ⌊z / (p : ℝ) ^ a⌋₊ := by
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (pow_pos (by exact_mod_cast hp_pr.pos) a)]
        have hmul_nat : b * p ^ a = d := mul_comm (p ^ a) b ▸ Nat.ordProj_mul_ordCompl_eq_self d p
        have hmul_real : (b : ℝ) * (p : ℝ) ^ a = (d : ℝ) := by rw [← hmul_nat]; push_cast; rfl
        exact hmul_real.trans_le ((Nat.le_floor_iff hz_pos.le).mp hdz)
      exact (hmem_T₂ p a b).mpr ⟨hpm, Finset.mem_Icc.mpr ⟨ha2, haz⟩,
        Finset.mem_Icc.mpr ⟨Nat.ordCompl_pos p hd0, hbz⟩⟩
    have hinj₂ : ∀ x₁ ∈ Sig₂, ∀ x₂ ∈ Sig₂, ψ₂ x₁ = ψ₂ x₂ → x₁ = x₂ := by
      rintro x₁ h₁ x₂ h₂ heq
      have hp_eq : x₁.2 = x₂.2 := (Prod.mk.inj heq).1
      have heq2 := (Prod.mk.inj heq).2
      have ha_eq : x₁.1.factorization x₁.2 = x₂.1.factorization x₂.2 := (Prod.mk.inj heq2).1
      have hb_eq : ordCompl[x₁.2] x₁.1 = ordCompl[x₂.2] x₂.1 := (Prod.mk.inj heq2).2
      exact sigma_factorization_inj x₁ h₁ x₂ h₂ hp_eq ha_eq hb_eq
    let g₂ : ℕ × ℕ × ℕ → ℝ := fun pab ↦ (pab.2.1 : ℝ) * Real.log (pab.1 : ℝ)
    have hT₂_sum : ∑ w ∈ T₂, g₂ w ≤
        z * ∑ p ∈ oddPrimesLE ⌊z⌋₊, Real.log (p : ℝ) * (24 / (p : ℝ) ^ 2) := by
      simp only [T₂]; rw [Finset.sum_biUnion]
      · refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
        have hp_pr := (mem_oddPrimesLE.mp hp).2.1
        have hp_ne := (mem_oddPrimesLE.mp hp).2.2
        have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
        rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_biUnion]
        · have hinner : ∑ a ∈ Finset.Icc 2 ⌊z⌋₊,
              ∑ ab ∈ ({a} : Finset ℕ) ×ˢ Finset.Icc 1 ⌊z / (p : ℝ) ^ a⌋₊, g₂ (p, ab) ≤
              ∑ a ∈ Finset.Icc 2 ⌊z⌋₊, Real.log (p : ℝ) * z * ((a : ℝ) / (p : ℝ) ^ a) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [Finset.sum_product, Finset.sum_singleton]
            have hconst : ∑ _ ∈ Finset.Icc 1 ⌊z / (p : ℝ) ^ a⌋₊, g₂ (p, a, 0) =
                (⌊z / (p : ℝ) ^ a⌋₊ : ℝ) * ((a : ℝ) * Real.log (p : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            have hcongr : ∑ y ∈ Finset.Icc 1 ⌊z / (p : ℝ) ^ a⌋₊, g₂ (p, a, y) =
                ∑ _ ∈ Finset.Icc 1 ⌊z / (p : ℝ) ^ a⌋₊, g₂ (p, a, 0) :=
              Finset.sum_congr rfl fun _ _ ↦ rfl
            rw [hcongr, hconst]
            have hnn : 0 ≤ (a : ℝ) * Real.log (p : ℝ) :=
              mul_nonneg (Nat.cast_nonneg a) (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))
            exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hnn).trans_eq
              (by ring)
          calc ∑ a ∈ Finset.Icc 2 ⌊z⌋₊,
                  ∑ ab ∈ ({a} : Finset ℕ) ×ˢ Finset.Icc 1 ⌊z / (p : ℝ) ^ a⌋₊, g₂ (p, ab)
              ≤ Real.log (p : ℝ) * z * ∑ a ∈ Finset.Icc 2 ⌊z⌋₊, (a : ℝ) / (p : ℝ) ^ a :=
                hinner.trans_eq (Finset.mul_sum _ _ _).symm
            _ ≤ Real.log (p : ℝ) * z * (24 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
                (sum_Icc_two_mul_div_pow_le hp3)
                (mul_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_le)) hz_pos.le)
            _ = z * (Real.log (p : ℝ) * (24 / (p : ℝ) ^ 2)) := by ring
        · intro a₁ _ a₂ _ hne
          refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
          exact (Finset.mem_singleton.mp (Finset.mem_product.mp hu₁).1).symm.trans
            (Finset.mem_singleton.mp (Finset.mem_product.mp hu₂).1)
      · intro p₁ _ p₂ _ hne
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
        exact (Finset.mem_singleton.mp (Finset.mem_product.mp hu₁).1).symm.trans
          (Finset.mem_singleton.mp (Finset.mem_product.mp hu₂).1)
    calc ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ)
        = ∑ x ∈ Sig₂, g₂ (ψ₂ x) := rfl
      _ = ∑ w ∈ Sig₂.image ψ₂, g₂ w := (Finset.sum_image hinj₂).symm
      _ ≤ ∑ w ∈ T₂, g₂ w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps₂)
            fun ⟨p, a, b⟩ hw _ ↦ mul_nonneg (Nat.cast_nonneg a)
              (Real.log_nonneg
                (by exact_mod_cast (mem_oddPrimesLE.mp ((hmem_T₂ p a b).mp hw).1).2.1.one_le))
      _ ≤ z * ∑ p ∈ oddPrimesLE ⌊z⌋₊, Real.log (p : ℝ) * (24 / (p : ℝ) ^ 2) := hT₂_sum
      _ = 24 * z * ∑ p ∈ oddPrimesLE ⌊z⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 24 * z * ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun p hp _ ↦ div_nonneg
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
              (by positivity))
            (by positivity)
      _ ≤ 24 * C₂ * z := by
          linarith [mul_le_mul_of_nonneg_left (hC₂ ⌊z⌋₊) (by positivity : 0 ≤ 24 * z)]
  linarith

private lemma card_oddOmegaSet_le {j : ℕ} (hj1 : 1 ≤ j) {z x B C₂ : ℝ}
    (hz_ge : Real.sqrt x ≤ z) (hzx : z ≤ x) (hx_ge : 4096 ≤ x) (hlogx_64 : 64 ≤ Real.log x)
    (hB0 : 0 ≤ B)
    (hB : ∀ t : ℝ, 3 ≤ t → |(∑ p ∈ Nat.primesLE ⌊t⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log t)| ≤ B)
    (hL_40000 : 40000 ≤ Real.log (Real.log x)) (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ C₂)
    (hj_le : (j : ℝ) ≤ 2 * Real.log (Real.log x)) :
    ((oddOmegaSet j ⌊z⌋₊).card : ℝ) ≤
      (4 + 60 * C₂ + 4 * Real.exp (2 * (2 * B + 50))) *
        (z / Real.log z * (Real.log (Real.log x)) ^ (j - 1) / ((j - 1).factorial : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  have hz64 : 64 ≤ z := by
    have h64 : (64 : ℝ) = Real.sqrt 4096 := by
      rw [show (4096 : ℝ) = (64 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact (h64.trans_le (Real.sqrt_le_sqrt hx_ge)).trans hz_ge
  have hz_pos : 0 < z := by linarith
  have hlogz_ge : Real.log x / 2 ≤ Real.log z := by
    rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hz_ge
  have hlogz_ge32 : 32 ≤ Real.log z := by linarith
  have hlogz_pos : 0 < Real.log z := by linarith
  set L := Real.log (Real.log x)
  have hL_pos : 0 < L := by linarith
  set cut := z / (Real.log z) ^ 2
  have hcut_pos : 0 < cut := div_pos hz_pos (sq_pos_of_pos hlogz_pos)
  have hlog_cut : Real.log z / 2 ≤ Real.log cut := by
    rw [Real.log_div hz_pos.ne' (sq_pos_of_pos hlogz_pos).ne', Real.log_pow]
    have hllz : Real.log (Real.log z) ≤ Real.log z / 4 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hlogz_pos (by norm_num : (0 : ℝ) < 8))
      rw [Real.log_div hlogz_pos.ne' (by norm_num)] at h
      have hl8 : Real.log 8 ≤ 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        norm_num; linarith [Real.log_two_lt_d9]
      linarith
    norm_num; linarith
  have hc_extra_nn : 0 ≤ 60 * C₂ + 4 * Real.exp (2 * (2 * B + 50)) := by positivity
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have hsub_pr : oddOmegaSet 1 ⌊z⌋₊ ⊆ Nat.primesLE ⌊z⌋₊ := fun d hd ↦
      let ⟨_, hdz, _, hΩ⟩ := mem_oddOmegaSet.mp hd
      Nat.mem_primesLE.mpr ⟨hdz, ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩ⟩
    set A := (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ≤ cut)
    set B_hi := (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ ¬(p : ℝ) ≤ cut)
    have hA_le : (A.card : ℝ) ≤ z / Real.log z := by
      have hA_sub : A ⊆ Finset.Icc 1 ⌊cut⌋₊ := fun p hp ↦ Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le,
         (Nat.le_floor_iff hcut_pos.le).mpr (Finset.mem_filter.mp hp).2⟩
      calc (A.card : ℝ) ≤ (⌊cut⌋₊ : ℝ) := by
            simpa using (Nat.cast_le.mpr (Finset.card_le_card hA_sub) :
              (A.card : ℝ) ≤ ((Finset.Icc 1 ⌊cut⌋₊).card : ℝ))
        _ ≤ cut := Nat.floor_le hcut_pos.le
        _ ≤ z / Real.log z := div_le_div_of_nonneg_left hz_pos.le hlogz_pos
            (by nlinarith : Real.log z ≤ (Real.log z) ^ 2)
    have hB_le : (B_hi.card : ℝ) ≤ 3 * (z / Real.log z) := by
      have h1 : (B_hi.card : ℝ) * Real.log cut ≤ Chebyshev.theta z := by
        calc (B_hi.card : ℝ) * Real.log cut = ∑ _ ∈ B_hi, Real.log cut := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ B_hi, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp ↦
              Real.log_le_log hcut_pos (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
          _ ≤ Chebyshev.theta z := by
              rw [Chebyshev.theta_eq_sum_primesLE]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦
                Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
      have hl4 : Real.log 4 ≤ 3 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num; linarith [Real.log_two_lt_d9]
      have hth :=
        (Chebyshev.theta_le_log4_mul_x hz_pos.le).trans (mul_le_mul_of_nonneg_right hl4 hz_pos.le)
      have h2 := (mul_le_mul_of_nonneg_left hlog_cut (Nat.cast_nonneg _)).trans (h1.trans hth)
      rw [← le_div_iff₀ (half_pos hlogz_pos)] at h2
      linarith [show (3 / 2 : ℝ) * z / (Real.log z / 2) = 3 * (z / Real.log z) by ring]
    have hcard_pr : ((oddOmegaSet 1 ⌊z⌋₊).card : ℝ) ≤ 4 * (z / Real.log z) := by
      have h1 : ((oddOmegaSet 1 ⌊z⌋₊).card : ℝ) ≤ ((Nat.primesLE ⌊z⌋₊).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_pr)
      have h2 : ((Nat.primesLE ⌊z⌋₊).card : ℝ) = (A.card : ℝ) + (B_hi.card : ℝ) := by
        exact_mod_cast
          (Finset.card_filter_add_card_filter_not (fun p : ℕ ↦ (p : ℝ) ≤ cut)).symm
      linarith
    exact hcard_pr.trans (mul_le_mul_of_nonneg_right
      (show (4 : ℝ) ≤ 4 + 60 * C₂ + 4 * Real.exp (2 * (2 * B + 50)) by linarith)
      (by positivity))
  · have hj1_pos : 1 ≤ j - 1 := by omega
    have hj1_le_2L : ((j - 1 : ℕ) : ℝ) ≤ 2 * L :=
      (by exact_mod_cast Nat.sub_le j 1 : ((j - 1 : ℕ) : ℝ) ≤ j).trans hj_le
    have hfac_pos : (0 : ℝ) < ((j - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    set M := z / Real.log z * L ^ (j - 1) / ((j - 1).factorial : ℝ)
    have hL_ratio_ge1 : 1 ≤ L ^ (j - 1) / ((j - 1).factorial : ℝ) := by
      have hsL : 200 ≤ √L := by
        rw [show (200 : ℝ) = √40000 by
          rw [show (40000 : ℝ) = (200 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hL_40000
      exact (by linarith : (1 : ℝ) ≤ √L).trans
        (pow_div_factorial_ge_sqrt_of_le_two_mul hL_40000 hj1_pos hj1_le_2L)
    have hM_ge_zlog : z / Real.log z ≤ M := by
      rw [show M = (z / Real.log z) * (L ^ (j - 1) / ((j - 1).factorial : ℝ)) by
        dsimp [M]; ring]
      exact le_mul_of_one_le_right (by positivity) hL_ratio_ge1
    set A := (oddOmegaSet j ⌊z⌋₊).filter (fun d : ℕ ↦ (d : ℝ) ≤ cut)
    set B_hi := (oddOmegaSet j ⌊z⌋₊).filter (fun d : ℕ ↦ ¬(d : ℝ) ≤ cut)
    have hsplit_card : ((oddOmegaSet j ⌊z⌋₊).card : ℝ) = (A.card : ℝ) + (B_hi.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (fun d : ℕ ↦ (d : ℝ) ≤ cut)).symm
    have hA_le : (A.card : ℝ) ≤ M := by
      have hA_sub : A ⊆ Finset.Icc 1 ⌊cut⌋₊ := fun d hd ↦ Finset.mem_Icc.mpr
        ⟨(mem_oddOmegaSet.mp (Finset.mem_filter.mp hd).1).1,
         (Nat.le_floor_iff hcut_pos.le).mpr (Finset.mem_filter.mp hd).2⟩
      calc (A.card : ℝ) ≤ (⌊cut⌋₊ : ℝ) := by
            simpa using (Nat.cast_le.mpr (Finset.card_le_card hA_sub) :
              (A.card : ℝ) ≤ ((Finset.Icc 1 ⌊cut⌋₊).card : ℝ))
        _ ≤ cut := Nat.floor_le hcut_pos.le
        _ ≤ z / Real.log z := div_le_div_of_nonneg_left hz_pos.le hlogz_pos
            (by nlinarith : Real.log z ≤ (Real.log z) ^ 2)
        _ ≤ M := hM_ge_zlog
    set P_odd := ∑ p ∈ oddPrimesLE ⌊z⌋₊, (p : ℝ)⁻¹
    set Q := P_odd + (B + 50)
    have hP_nn : 0 ≤ P_odd := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hQ_pos : 0 < Q := by dsimp [Q]; linarith
    have hP_le : P_odd ≤ L + B := by
      have h1 : P_odd ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 2 (Nat.primesLE ⌊z⌋₊))
          fun _ _ _ ↦ by positivity
      have h2 := (abs_le.mp (hB z (by linarith))).2
      have h3 := Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log hz_pos hzx)
      linarith
    have hQ_ge_L : L ≤ Q := by
      have hmem2 : 2 ∈ Nat.primesLE ⌊z⌋₊ :=
        Nat.mem_primesLE.mpr ⟨Nat.le_floor (by norm_num; linarith), Nat.prime_two⟩
      have herase : P_odd + (2 : ℝ)⁻¹ = ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ :=
        Finset.sum_erase_add (Nat.primesLE ⌊z⌋₊) (fun p ↦ (p : ℝ)⁻¹) hmem2
      have hmert_lo := (abs_le.mp (hB z (by linarith))).1
      have hlogx_pos : 0 < Real.log x :=
        (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le (by linarith))
      have hllz_ge : L - Real.log 2 ≤ Real.log (Real.log z) := by
        have hl := Real.log_le_log (half_pos hlogx_pos) hlogz_ge
        rw [Real.log_div hlogx_pos.ne' two_ne_zero] at hl; exact hl
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      dsimp [Q]; linarith
    have hodd_recip : ∑ b ∈ oddOmegaSet (j - 1) ⌊z⌋₊, (b : ℝ)⁻¹ ≤
        Real.exp (2 * (2 * B + 50)) * (L ^ (j - 1) / ((j - 1).factorial : ℝ)) := by
      have hfac_odd := factorial_mul_sum_oddOmegaSet_inv_le ⌊z⌋₊ (by linarith : 48 ≤ B + 50)
        (j - 1) (hj1_le_2L.trans (by linarith))
      have hQ_le : Q ≤ L * (1 + (2 * B + 50) / L) := by
        rw [show L * (1 + (2 * B + 50) / L) = L + (2 * B + 50) by field_simp [hL_pos.ne']]
        dsimp [Q]; linarith
      have hQ_pow : Q ^ (j - 1) ≤ Real.exp (2 * (2 * B + 50)) * L ^ (j - 1) := by
        calc Q ^ (j - 1)
            ≤ (L * (1 + (2 * B + 50) / L)) ^ (j - 1) := pow_le_pow_left₀ hQ_pos.le hQ_le (j - 1)
          _ = (1 + (2 * B + 50) / L) ^ (j - 1) * L ^ (j - 1) := by rw [mul_pow, mul_comm]
          _ ≤ (Real.exp ((2 * B + 50) / L)) ^ (j - 1) * L ^ (j - 1) := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp ((2 * B + 50) / L)]) _)
              (pow_nonneg hL_pos.le _)
          _ = Real.exp (((j - 1 : ℕ) : ℝ) * ((2 * B + 50) / L)) * L ^ (j - 1) := by
              rw [← Real.exp_natCast_mul]
          _ ≤ Real.exp (2 * (2 * B + 50)) * L ^ (j - 1) := by
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg hL_pos.le _)
              calc ((j - 1 : ℕ) : ℝ) * ((2 * B + 50) / L)
                  ≤ (2 * L) * ((2 * B + 50) / L) := mul_le_mul_of_nonneg_right hj1_le_2L
                      (by positivity)
                _ = 2 * (2 * B + 50) := by field_simp [hL_pos.ne']
      rw [show Real.exp (2 * (2 * B + 50)) * (L ^ (j - 1) / ((j - 1).factorial : ℝ)) =
          (Real.exp (2 * (2 * B + 50)) * L ^ (j - 1)) / ((j - 1).factorial : ℝ) by ring,
        le_div_iff₀ hfac_pos, mul_comm]
      exact hfac_odd.trans hQ_pow
    have hlog_sum := sum_oddOmegaSet_log_le (j := j) (by linarith : 3 ≤ z) hC₂
    have hB_hi_log :
        (B_hi.card : ℝ) * (Real.log z / 2) ≤ ∑ d ∈ oddOmegaSet j ⌊z⌋₊, Real.log (d : ℝ) :=
      calc (B_hi.card : ℝ) * (Real.log z / 2)
          ≤ (B_hi.card : ℝ) * Real.log cut := mul_le_mul_of_nonneg_left hlog_cut (Nat.cast_nonneg _)
        _ = ∑ _ ∈ B_hi, Real.log cut := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ B_hi, Real.log (d : ℝ) := Finset.sum_le_sum fun d hd ↦
            Real.log_le_log hcut_pos (lt_of_not_ge (Finset.mem_filter.mp hd).2).le
        _ ≤ ∑ d ∈ oddOmegaSet j ⌊z⌋₊, Real.log (d : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun d hd _ ↦
              Real.log_nonneg (by exact_mod_cast (mem_oddOmegaSet.mp hd).1)
    have hl4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9]
    have hB_hi_le : (B_hi.card : ℝ) ≤ (4 * Real.exp (2 * (2 * B + 50)) + 48 * C₂) * M := by
      have ht1 : Real.log 4 * z * ∑ b ∈ oddOmegaSet (j - 1) ⌊z⌋₊, (b : ℝ)⁻¹ ≤
          2 * Real.exp (2 * (2 * B + 50)) * (M * Real.log z) :=
        calc Real.log 4 * z * ∑ b ∈ oddOmegaSet (j - 1) ⌊z⌋₊, (b : ℝ)⁻¹
            ≤ 2 * z * (Real.exp (2 * (2 * B + 50)) * (L ^ (j - 1) / ((j - 1).factorial : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hl4 hz_pos.le) hodd_recip
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = 2 * Real.exp (2 * (2 * B + 50)) * (M * Real.log z) := by
              dsimp [M]; field_simp [hlogz_pos.ne', hfac_pos.ne']
      have ht2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hlogz_pos).mp hM_ge_zlog)
        (by positivity : 0 ≤ 24 * C₂)
      have h2 := hB_hi_log.trans (by linarith : ∑ d ∈ oddOmegaSet j ⌊z⌋₊, Real.log (d : ℝ) ≤
        ((4 * Real.exp (2 * (2 * B + 50)) + 48 * C₂) * M) * (Real.log z / 2))
      exact le_of_mul_le_mul_right h2 (half_pos hlogz_pos)
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    calc ((oddOmegaSet j ⌊z⌋₊).card : ℝ)
        = (A.card : ℝ) + (B_hi.card : ℝ) := hsplit_card
      _ ≤ (1 + (4 * Real.exp (2 * (2 * B + 50)) + 48 * C₂)) * M := by linarith
      _ ≤ (4 + 60 * C₂ + 4 * Real.exp (2 * (2 * B + 50))) * M :=
          mul_le_mul_of_nonneg_right (by linarith) hM_nn

private lemma card_omegaShell_le_sum_oddOmegaSet (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (omegaShell m x).card ≤
      ∑ a ∈ Finset.Icc 0 m, (oddOmegaSet (m - a) ⌊x / (2 : ℝ) ^ a⌋₊).card := by
  set T := (Finset.Icc 0 m).biUnion fun a ↦
    (oddOmegaSet (m - a) ⌊x / (2 : ℝ) ^ a⌋₊).image (fun d ↦ 2 ^ a * d)
  have hsub : omegaShell m x ⊆ T := by
    intro n hn
    obtain ⟨hn1, hnx, hΩ⟩ := mem_omegaShell.mp hn
    have hn0 : n ≠ 0 := by omega
    set a := n.factorization 2; set d := ordCompl[2] n
    have hmul : 2 ^ a * d = n := Nat.ordProj_mul_ordCompl_eq_self n 2
    have hd_pos : 1 ≤ d := Nat.ordCompl_pos 2 hn0
    have hodd_d : Odd d := Nat.not_even_iff_odd.mp fun hev ↦
      Nat.not_dvd_ordCompl Nat.prime_two hn0 (even_iff_two_dvd.mp hev)
    have hΩ_add : a + ArithmeticFunction.cardFactors d = m := by
      have hc := ArithmeticFunction.cardFactors_mul (pow_ne_zero a two_ne_zero) (by omega : d ≠ 0)
      rw [hmul, hΩ, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two] at hc; omega
    have hd_le : d ≤ ⌊x / (2 : ℝ) ^ a⌋₊ := by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
      have hmul_comm : d * 2 ^ a = n := by rw [mul_comm]; exact hmul
      have hmul_real : (d : ℝ) * (2 : ℝ) ^ a = (n : ℝ) := by rw [← hmul_comm]; push_cast; rfl
      exact hmul_real.trans_le hnx
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨Nat.zero_le a, by omega⟩,
      Finset.mem_image.mpr ⟨d, mem_oddOmegaSet.mpr ⟨hd_pos, hd_le, hodd_d, by omega⟩, hmul⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))

private lemma pow_div_factorial_shift {L : ℝ} (hL : 0 ≤ L) {k a : ℕ} (hak : a ≤ k)
    {R : ℝ} (hR : 0 ≤ R) (hk : (k : ℝ) ≤ R * L) :
    L ^ (k - a) / ((k - a).factorial : ℝ) ≤ R ^ a * (L ^ k / (k.factorial : ℝ)) := by
  induction a with
  | zero => simp
  | succ b ih =>
    have ih' := ih (Nat.le_of_lt (Nat.lt_of_succ_le hak))
    have hstep : L ^ (k - (b + 1)) / ((k - (b + 1)).factorial : ℝ) ≤
        R * (L ^ (k - b) / ((k - b).factorial : ℝ)) := by
      have hk_sub : k - b = (k - (b + 1)) + 1 := by omega
      have hfac : ((k - b).factorial : ℝ) = ((k - b : ℕ) : ℝ) * ((k - (b + 1)).factorial : ℝ) := by
        rw [hk_sub, Nat.factorial_succ, Nat.cast_mul]
      have hpow : L ^ (k - b) = L * L ^ (k - (b + 1)) := by rw [hk_sub, pow_succ']
      have hkb_le : ((k - b : ℕ) : ℝ) ≤ R * L :=
        (by exact_mod_cast Nat.sub_le k b : ((k - b : ℕ) : ℝ) ≤ k).trans hk
      have hfac0_pos : (0 : ℝ) < ((k - (b + 1)).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hkb_pos : (0 : ℝ) < ((k - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - b)
      rw [hpow, hfac, div_le_iff₀ hfac0_pos]
      have hrew : R * (L * L ^ (k - (b + 1)) /
            (((k - b : ℕ) : ℝ) * ((k - (b + 1)).factorial : ℝ))) *
          ((k - (b + 1)).factorial : ℝ) = (R * L * L ^ (k - (b + 1))) / ((k - b : ℕ) : ℝ) := by
        field_simp [hfac0_pos.ne', hkb_pos.ne']
      rw [hrew, le_div_iff₀ hkb_pos]
      have hmul := mul_le_mul_of_nonneg_right hkb_le (pow_nonneg hL (k - (b + 1)))
      linarith
    calc L ^ (k - (b + 1)) / ((k - (b + 1)).factorial : ℝ)
        ≤ R * (L ^ (k - b) / ((k - b).factorial : ℝ)) := hstep
      _ ≤ R * (R ^ b * (L ^ k / (k.factorial : ℝ))) := mul_le_mul_of_nonneg_left ih' hR
      _ = R ^ (b + 1) * (L ^ k / (k.factorial : ℝ)) := by rw [pow_succ']; ring

private lemma exists_uniform_omegaShell_upper_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ∃ x₂ c₂ : ℝ, 16 ≤ x₂ ∧ 0 < c₂ ∧
      ∀ (x : ℝ) (m : ℕ), x₂ ≤ x → 2 ≤ m → (m : ℝ) ≤ (2 - δ) * Real.log (Real.log x) →
        ((omegaShell m x).card : ℝ) ≤
          c₂ * (x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) /
            ((m - 1).factorial : ℝ)) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := ArithmeticFunction.exists_sum_primesLE_log_div_sq_le
  obtain ⟨B, hB0, hB⟩ := ArithmeticFunction.exists_abs_sum_primesLE_inv_sub_log_log_le
  set C_odd : ℝ := 4 + 60 * C₂ + 4 * Real.exp (2 * (2 * B + 50))
  have hC_odd_pos : 0 < C_odd := by dsimp [C_odd]; positivity
  set r : ℝ := 1 - δ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  set L_min : ℝ := (40000 : ℝ)
  set x₂ : ℝ := max 4096 (Real.exp (max 64 (Real.exp L_min)))
  set c₂ : ℝ := 2 + 4 * C_odd / δ
  refine ⟨x₂, c₂, by dsimp [x₂]; linarith [le_max_left 4096 (Real.exp (max 64 (Real.exp L_min)))],
    by dsimp [c₂]; positivity, fun x m hx hm2 hm_le ↦ ?_⟩
  have hx4096 : 4096 ≤ x := (le_max_left 4096 _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : max 64 (Real.exp L_min) ≤ Real.log x := by
    rw [← Real.log_exp (max 64 (Real.exp L_min))]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right 4096 _).trans hx)
  have hlogx_64 : 64 ≤ Real.log x := (le_max_left 64 _).trans hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  set L := Real.log (Real.log x)
  have hL_40000 : 40000 ≤ L := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) ((le_max_right 64 _).trans hlogx_ge)
  have hL_pos : 0 < L := by linarith
  have hm_le_2L : (m : ℝ) ≤ 2 * L := hm_le.trans (by nlinarith)
  have h2m_le_sqrt : (2 : ℝ) ^ m ≤ √x := by
    have h4L_le_logx : 4 * L ≤ Real.log x := by
      set u := Real.log x
      have hsu_ge8 : 8 ≤ √u := by
        rw [show (8 : ℝ) = √64 by
          rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hlogx_64
      have hlog_su : Real.log √u ≤ √u / 4 + 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by norm_num : (0 : ℝ) < 4))
        rw [Real.log_div (by linarith) (by norm_num)] at h
        have hl4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          norm_num; linarith [Real.log_two_lt_d9]
        linarith
      have hL_eq : L = 2 * Real.log √u := by
        dsimp [L]; rw [show Real.log x = u from rfl]
        conv_lhs => rw [← Real.sq_sqrt hlogx_pos.le]
        rw [Real.log_pow]; norm_num
      nlinarith [Real.mul_self_sqrt hlogx_pos.le]
    rw [← Real.exp_log (pow_pos zero_lt_two m), ← Real.exp_log (Real.sqrt_pos.mpr hx_pos)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_sqrt hx_pos.le]
    nlinarith [Real.log_two_lt_d9]
  set S_main := x / Real.log x * L ^ (m - 1) / ((m - 1).factorial : ℝ)
  have hL_ratio_ge1 : 1 ≤ L ^ (m - 1) / ((m - 1).factorial : ℝ) := by
    have hsL : 200 ≤ √L := by
      rw [show (200 : ℝ) = √40000 by
        rw [show (40000 : ℝ) = (200 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hL_40000
    exact (by linarith : (1 : ℝ) ≤ √L).trans
      (pow_div_factorial_ge_sqrt_of_le_two_mul hL_40000 (by omega)
        ((by exact_mod_cast Nat.sub_le m 1 : ((m - 1 : ℕ) : ℝ) ≤ m).trans hm_le_2L))
  have hS_ge_one : 1 ≤ S_main := by
    have hquot_ge1 : 1 ≤ x / Real.log x := (one_le_div hlogx_pos).mpr
      (by linarith [Real.log_le_sub_one_of_pos hx_pos])
    rw [show S_main = (x / Real.log x) * (L ^ (m - 1) / ((m - 1).factorial : ℝ)) by
      dsimp [S_main]; ring]
    exact one_le_mul_of_one_le_of_one_le hquot_ge1 hL_ratio_ge1
  have hdecomp : ((omegaShell m x).card : ℝ) ≤
      ∑ a ∈ Finset.Icc 0 m, ((oddOmegaSet (m - a) ⌊x / (2 : ℝ) ^ a⌋₊).card : ℝ) := by
    exact_mod_cast card_omegaShell_le_sum_oddOmegaSet m (by linarith)
  have hsplit_top : Finset.Icc 0 m = insert m (Finset.Icc 0 (m - 1)) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit_top, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hdecomp
  have hterm_m : ((oddOmegaSet (m - m) ⌊x / (2 : ℝ) ^ m⌋₊).card : ℝ) ≤ 2 * S_main := by
    rw [Nat.sub_self]
    have hsub1 : oddOmegaSet 0 ⌊x / (2 : ℝ) ^ m⌋₊ ⊆ {1} := fun d hd ↦ by
      obtain ⟨hd1, _, _, h0⟩ := mem_oddOmegaSet.mp hd
      rw [ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one] at h0
      rw [Finset.mem_singleton]; omega
    have hc1 : ((oddOmegaSet 0 ⌊x / (2 : ℝ) ^ m⌋₊).card : ℝ) ≤ 1 := by
      simpa using (Nat.cast_le.mpr (Finset.card_le_card hsub1) :
        ((oddOmegaSet 0 ⌊x / (2 : ℝ) ^ m⌋₊).card : ℝ) ≤ (({1} : Finset ℕ).card : ℝ))
    linarith
  have hterm_rest : ∑ a ∈ Finset.Icc 0 (m - 1),
      ((oddOmegaSet (m - a) ⌊x / (2 : ℝ) ^ a⌋₊).card : ℝ) ≤ (4 * C_odd / δ) * S_main := by
    have heach : ∀ a ∈ Finset.Icc 0 (m - 1),
        ((oddOmegaSet (m - a) ⌊x / (2 : ℝ) ^ a⌋₊).card : ℝ) ≤ (2 * C_odd * r ^ a) * S_main := by
      intro a ha
      obtain ⟨_, ham1⟩ := Finset.mem_Icc.mp ha
      set z := x / (2 : ℝ) ^ a
      have hz_ge_sqrt : √x ≤ z := by
        dsimp [z]; rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left
          ((pow_le_pow_right₀ one_le_two (by omega)).trans h2m_le_sqrt)
          (Real.sqrt_nonneg x)).trans_eq (Real.mul_self_sqrt hx_pos.le)
      have hcard_odd := card_oddOmegaSet_le (by omega : 1 ≤ m - a) hz_ge_sqrt
        (div_le_self hx_pos.le (one_le_pow₀ one_le_two)) hx4096 hlogx_64 hB0 hB hL_40000
        hC₂_pos hC₂ ((by exact_mod_cast Nat.sub_le m a : ((m - a : ℕ) : ℝ) ≤ m).trans hm_le_2L)
      have hlogz_ge : Real.log x / 2 ≤ Real.log z := by
        rw [← Real.log_sqrt hx_pos.le]
        exact Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hz_ge_sqrt
      have hzlogz : z / Real.log z ≤ 2 * (2 : ℝ)⁻¹ ^ a * (x / Real.log x) :=
        (div_le_div_of_nonneg_left (by positivity) (half_pos hlogx_pos) hlogz_ge).trans_eq
          (by dsimp [z]; rw [inv_pow]; field_simp [hlogx_pos.ne'])
      have hshift := pow_div_factorial_shift hL_pos.le ham1 (by linarith : 0 ≤ 2 - δ)
        ((by exact_mod_cast Nat.sub_le m 1 : ((m - 1 : ℕ) : ℝ) ≤ m).trans hm_le)
      rw [← show m - a - 1 = (m - 1) - a by omega] at hshift
      have hr_pow : (2 : ℝ)⁻¹ ^ a * (2 - δ) ^ a = r ^ a := by
        rw [← mul_pow]; congr 1; dsimp [r]; ring
      calc ((oddOmegaSet (m - a) ⌊z⌋₊).card : ℝ)
          ≤ C_odd * ((z / Real.log z) * (L ^ (m - a - 1) / ((m - a - 1).factorial : ℝ))) := by
            rw [← show z / Real.log z * L ^ (m - a - 1) / ((m - a - 1).factorial : ℝ) =
              (z / Real.log z) * (L ^ (m - a - 1) / ((m - a - 1).factorial : ℝ)) by ring]
            exact hcard_odd
        _ ≤ C_odd * ((2 * (2 : ℝ)⁻¹ ^ a * (x / Real.log x)) *
              ((2 - δ) ^ a * (L ^ (m - 1) / ((m - 1).factorial : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hzlogz hshift (by positivity) (by positivity)) hC_odd_pos.le
        _ = (2 * C_odd * r ^ a) * S_main := by
            rw [← hr_pow]; dsimp [S_main]; ring
    have hgeom : ∑ a ∈ Finset.Icc 0 (m - 1), r ^ a ≤ 2 / δ := by
      rw [show Finset.Icc 0 (m - 1) = Finset.range m by
        ext a; simp only [Finset.mem_Icc, Finset.mem_range]; omega, geom_sum_eq hr_lt1.ne]
      have hneg_div : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
        field_simp [sub_ne_zero.mpr hr_lt1.ne, sub_ne_zero.mpr hr_lt1.ne']; ring
      rw [hneg_div, show 1 - r = δ / 2 by dsimp [r]; ring]
      calc (1 - r ^ m) / (δ / 2) ≤ 1 / (δ / 2) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le m]) (half_pos hδ0).le
        _ = 2 / δ := by field_simp [hδ0.ne']
    calc ∑ a ∈ Finset.Icc 0 (m - 1), ((oddOmegaSet (m - a) ⌊x / (2 : ℝ) ^ a⌋₊).card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 0 (m - 1), (2 * C_odd * r ^ a) * S_main := Finset.sum_le_sum heach
      _ = 2 * C_odd * (∑ a ∈ Finset.Icc 0 (m - 1), r ^ a) * S_main := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * C_odd * (2 / δ) * S_main :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by positivity)) (by linarith)
      _ = (4 * C_odd / δ) * S_main := by ring
  calc ((omegaShell m x).card : ℝ)
      ≤ 2 * S_main + (4 * C_odd / δ) * S_main := hdecomp.trans (add_le_add hterm_m hterm_rest)
    _ = c₂ * S_main := by dsimp [c₂]; ring

/-- **Selberg's Uniform Sathe–Selberg Bounds for $\Omega$-Shells**: for every $\delta \in (0, 2)$,
there exist $x_0 \ge 16$ and constants $0 < c_1 \le c_2$ depending only on $\delta$ such that for
all real $x \ge x_0$ and all integers $1 \le m \le (2 - \delta)\log\log x$,
$$c_1 \frac{x}{\log x}\frac{(\log\log x)^{m-1}}{(m-1)!} \le |N_\Omega(m, x)| \le
c_2 \frac{x}{\log x}\frac{(\log\log x)^{m-1}}{(m-1)!}.$$ -/
theorem uniform_selberg_omega_shell_bounds :
    ∀ δ : ℝ, 0 < δ → δ < 2 → ∃ x₀ c₁ c₂ : ℝ, 16 ≤ x₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (x : ℝ) (m : ℕ), x₀ ≤ x → 1 ≤ m →
        (m : ℝ) ≤ (2 - δ) * Real.log (Real.log x) →
          c₁ * (x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) /
            ((m - 1).factorial : ℝ)) ≤ ((omegaShell m x).card : ℝ) ∧
          ((omegaShell m x).card : ℝ) ≤
            c₂ * (x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) /
              ((m - 1).factorial : ℝ)) := by
  intro δ hδ0 hδ2
  obtain ⟨X₁, hX₁16, hm1_bounds⟩ := exists_card_omegaShell_one_bounds
  obtain ⟨x₁, c₁_lo, hx₁16, hc₁_lo_pos, hlo⟩ := exists_uniform_omegaShell_lower_bound
  obtain ⟨x₂, c₂_hi, hx₂16, hc₂_hi_pos, hhi⟩ := exists_uniform_omegaShell_upper_bound hδ0 hδ2
  set x₀ : ℝ := max X₁ (max x₁ x₂)
  set c₁ : ℝ := min (1 / 2) c₁_lo
  set c₂ : ℝ := max (max (3 / 2) c₂_hi) c₁
  have hx₀16 : 16 ≤ x₀ := hX₁16.trans (le_max_left _ _)
  refine ⟨x₀, c₁, c₂, hx₀16, lt_min (by norm_num) hc₁_lo_pos, le_max_right _ _,
    fun x m hx hm1 hm_le ↦ ?_⟩
  have hS_pos := landau_scale_pos m (hx₀16.trans hx)
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one] at hS_pos ⊢
    obtain ⟨h1_lo, h1_hi⟩ := hm1_bounds x ((le_max_left X₁ _).trans hx)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hS_pos.le).trans h1_lo,
      h1_hi.trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hS_pos.le)⟩
  · have hm_le2 : (m : ℝ) ≤ 2 * Real.log (Real.log x) :=
      hm_le.trans (by
        nlinarith [zero_lt_one.trans (one_lt_log_log_of_sixteen_le (hx₀16.trans hx))])
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hS_pos.le).trans
        (hlo x m ((le_max_left x₁ x₂).trans ((le_max_right X₁ _).trans hx)) hm2 hm_le2),
      (hhi x m ((le_max_right x₁ x₂).trans ((le_max_right X₁ _).trans hx)) hm2 hm_le).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hS_pos.le)⟩

end SteinhausMultiplicative

end

end
