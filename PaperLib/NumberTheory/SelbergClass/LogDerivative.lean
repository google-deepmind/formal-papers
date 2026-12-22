/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.SelbergClass.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv

/-!
# Logarithmic Derivative Identities in the Selberg Class

Logarithmic derivative identities for $L$-functions $F$ in the Selberg class $\mathcal{S}$
(Rudnick–Sarnak 1996, *Duke Math. J.* 81, Proposition 2.1):

1. **Prime Euler-product coefficient identification and absolute convergence**
   (`logDerivCoeff_prime_eq_coeff`, `lSeriesSummable_logDerivCoeff`): matching $b_F(p) = a_F(p)$
   at primes by truncated exponential comparison of Dirichlet polynomials and combining the
   Ramanujan bound at primes with the Euler-product bound at higher prime powers to prove absolute
   convergence of $L(b_F, s)$ on $\mathrm{Re}(s) > 1$.
2. **Half-plane logarithmic derivative of $F(s)$**
   (`logDeriv_funVal_eq_neg_LSeries_genVonMangoldt`):
   $F'(s)/F(s) = -L(\Lambda_F, s) = -\sum_{n=1}^\infty \Lambda_F(n) n^{-s}$
   for $\mathrm{Re}(s) > 1$.
3. **Half-plane logarithmic derivative of $\xi_F(s)$**
   (`logDeriv_xiFunction_eq_of_one_lt_re`): explicit decomposition of $\xi_F'(s)/\xi_F(s)$ on
   $\mathrm{Re}(s) > 1$ into pole terms, conductor logarithm, digamma sum, and generalized von
   Mangoldt Dirichlet series.
4. **Functional-equation reflection** (`logDeriv_xiFunction_one_sub_conj`):
   $(\xi_F'/\xi_F)(1 - \overline{s}) = -\overline{(\xi_F'/\xi_F)(s)}$ for all $s \in \mathbb{C}$.

## Main declarations

- `SelbergClass.SelbergLFunction.IsSelbergClass.logDerivCoeff_prime_eq_coeff`
- `SelbergClass.SelbergLFunction.IsSelbergClass.lSeriesSummable_logDerivCoeff`
- `SelbergClass.SelbergLFunction.IsSelbergClass.logDeriv_funVal_eq_neg_LSeries_genVonMangoldt`
- `SelbergClass.SelbergLFunction.IsSelbergClass.logDeriv_xiFunction_eq_of_one_lt_re`
- `SelbergClass.SelbergLFunction.IsSelbergClass.logDeriv_xiFunction_one_sub_conj`

## References

* Michael Farmer, *Strong multiplicity one for the Selberg class*, arXiv:2101.02771 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Real

namespace SelbergClass

namespace SelbergLFunction

private lemma nat_div_cpow_eq {a b : ℕ} (hb : 0 < b) (z : ℂ) :
    ((a : ℂ) / (b : ℂ)) ^ z = (a : ℂ) ^ z / (b : ℂ) ^ z := by
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hcp := congrArg (· ^ z)
    (show ((a : ℝ) : ℂ) = (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) * ((b : ℝ) : ℂ)
      by rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hb0.ne'])
  rw [Complex.ofReal_mul_cpow (div_nonneg (Nat.cast_nonneg a) hb0.le) _ z] at hcp
  simp only [Complex.ofReal_natCast, Complex.ofReal_div] at hcp
  exact eq_div_of_mul_eq
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hb.ne'))) hcp.symm

private lemma tendsto_nat_div_cpow_zero {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun t : ℝ ↦ ((a : ℂ) / (b : ℂ)) ^ (t : ℂ)) atTop (𝓝 0) := by
  have hb_pos : 0 < b := by omega
  have hpos_div : (0 : ℝ) < (a : ℝ) / (b : ℝ) :=
    div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb_pos)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_atTop_of_base_lt_one ((a : ℝ) / (b : ℝ)) (by linarith)
    ((div_lt_one (Nat.cast_pos.mpr hb_pos)).mpr (by exact_mod_cast hab))).congr fun t ↦ ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos_div, Complex.ofReal_re]

private lemma tendsto_finset_nat_div_cpow_zero {a : ℕ} (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ j ∈ s, a < j) (β : ℕ → ℂ) :
    Tendsto (fun t : ℝ ↦ ∑ j ∈ s, β j * ((a : ℂ) / (j : ℂ)) ^ (t : ℂ)) atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih_s =>
    simp_rw [Finset.sum_insert hjs]
    simpa only [mul_zero, add_zero] using
      ((tendsto_nat_div_cpow_zero ha (hs j (Finset.mem_insert_self _ _))).const_mul (β j)).add
        (ih_s fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))

private lemma fin_prod_nat_cpow {k : ℕ} (f : Fin k → ℕ) (z : ℂ) :
    (∏ i : Fin k, (f i : ℂ) ^ z) = ((∏ i : Fin k, f i : ℕ) : ℂ) ^ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, ih (fun i ↦ f i.succ), Fin.prod_univ_succ, Nat.cast_mul,
      ← Complex.ofReal_natCast, Complex.ofReal_mul_cpow (Nat.cast_nonneg _)]

private theorem finset_Icc_dirichlet_poly_coeff_eq {p M : ℕ} (hp : 2 ≤ p) (hpM : p ≤ M)
    {β : ℕ → ℂ} {L : ℂ}
    (hlim : Tendsto (fun t : ℝ ↦
        (p : ℂ) ^ (t : ℂ) * ∑ d ∈ Finset.Icc 1 M, β d * (d : ℂ) ^ (-(t : ℂ)))
      atTop (𝓝 L)) :
    β p = L := by
  have hsplit : ∀ {a : ℕ}, 1 ≤ a → a ≤ M → (∀ j ∈ Finset.Icc 1 (a - 1), β j = 0) →
      ∀ t : ℝ, (a : ℂ) ^ (t : ℂ) * ∑ j ∈ Finset.Icc 1 M, β j * (j : ℂ) ^ (-(t : ℂ)) =
        β a + ∑ j ∈ Finset.Icc (a + 1) M, β j * ((a : ℂ) / (j : ℂ)) ^ (t : ℂ) := by
    intro a ha1 haM hleft t
    rw [Finset.mul_sum,
      show Finset.Icc 1 M = Finset.Icc 1 (a - 1) ∪ insert a (Finset.Icc (a + 1) M) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_insert] at hj1 hj2; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_eq_zero fun j hj ↦ by rw [hleft j hj, zero_mul, mul_zero], zero_add]
    congr 1
    · rw [mul_comm ((a : ℂ) ^ (t : ℂ)), mul_assoc,
        ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)), neg_add_cancel,
        Complex.cpow_zero, mul_one]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have haj : a + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [nat_div_cpow_eq (by omega : 0 < j), Complex.cpow_neg]; ring
  have hzero : ∀ k ≤ p, ∀ d ∈ Finset.Icc 1 M, d < k → β d = 0 := by
    intro k; induction k with
    | zero => intro _ d _ hd; omega
    | succ k ih =>
      intro hk d hd hdk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hdk) with hlt | rfl
      · exact ih (by omega) d hd hlt
      · have hd_mem := Finset.mem_Icc.mp hd
        have hd_pos : 0 < d := hd_mem.1
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hlim0 : Tendsto (fun t : ℝ ↦ ((d : ℂ) / (p : ℂ)) ^ (t : ℂ) *
            ((p : ℂ) ^ (t : ℂ) * ∑ j ∈ Finset.Icc 1 M, β j * (j : ℂ) ^ (-(t : ℂ))))
            atTop (𝓝 0) := by
          simpa using (tendsto_nat_div_cpow_zero hd_pos (by omega : d < p)).mul hlim
        have htail0 := tendsto_finset_nat_div_cpow_zero hd_pos (Finset.Icc (d + 1) M)
          (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega) β
        have hlim_βd : Tendsto (fun t : ℝ ↦ ((d : ℂ) / (p : ℂ)) ^ (t : ℂ) *
            ((p : ℂ) ^ (t : ℂ) * ∑ j ∈ Finset.Icc 1 M, β j * (j : ℂ) ^ (-(t : ℂ))))
            atTop (𝓝 (β d)) := by
          refine ((tendsto_const_nhds (x := β d)).add htail0).congr' ?_ |>.trans (by rw [add_zero])
          refine Filter.Eventually.of_forall fun t ↦ ?_
          dsimp only
          rw [← mul_assoc, nat_div_cpow_eq (by omega : 0 < p),
            div_mul_cancel₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne)),
            hsplit hd_pos (by omega) (fun j hj ↦ by
              have hj_mem := Finset.mem_Icc.mp hj
              exact ih (by omega) j (Finset.mem_Icc.mpr ⟨hj_mem.1, by omega⟩) (by omega)) t]
        exact tendsto_nhds_unique hlim_βd hlim0
  have htail0 := tendsto_finset_nat_div_cpow_zero (by omega : 0 < p) (Finset.Icc (p + 1) M)
    (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega) β
  refine tendsto_nhds_unique ((((tendsto_const_nhds (x := β p)).add htail0).congr fun t ↦ ?_).trans
    (by rw [add_zero])) hlim
  rw [hsplit (by omega : 1 ≤ p) hpM (fun j hj ↦ by
    have hj_mem := Finset.mem_Icc.mp hj
    exact hzero p le_rfl j (Finset.mem_Icc.mpr ⟨hj_mem.1, by omega⟩) (by omega)) t]

private lemma sum_pow_eq_piFinset_prod {s : Finset ℕ} (g : ℕ → ℂ) (k : ℕ) :
    (∑ m ∈ s, g m) ^ k = ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ s), ∏ i : Fin k, g (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, (Fin k → ℕ)) _ ↦
        (Fin.cons p.1 p.2 : Fin (k + 1) → ℕ))
      (fun p hp ↦ Fintype.mem_piFinset.mpr fun i ↦ Fin.cases (Finset.mem_sigma.mp hp).1
        (fun j ↦ Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hp).2 j) i)
      (fun p₁ _ p₂ _ h ↦ by
        have h0 : p₁.1 = p₂.1 := congrFun h 0
        have h2 : p₁.2 = p₂.2 := funext fun j ↦ by simpa using congrFun h j.succ
        cases p₁; cases p₂; subst h0; subst h2; rfl)
      (fun f hf ↦ ⟨⟨f 0, fun j ↦ f j.succ⟩,
        Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mp hf 0,
          Fintype.mem_piFinset.mpr fun (j : Fin k) ↦ Fintype.mem_piFinset.mp hf j.succ⟩,
        by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i⟩)
      (fun p _ ↦ by rw [Fin.prod_univ_succ]; rfl)

private theorem exp_trunc_dirichlet_poly (b : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    ∃ α : ℕ → ℂ, α p = b p ∧ ∀ t : ℝ,
      (∑ k ∈ Finset.range (p + 1),
        (∑ m ∈ Finset.Icc 2 p, b m * (m : ℂ) ^ (-(t : ℂ))) ^ k / (k.factorial : ℂ)) =
      ∑ d ∈ Finset.Icc 1 (p ^ p), α d * (d : ℂ) ^ (-(t : ℂ)) := by
  let M : ℕ := p ^ p
  let α : ℕ → ℂ := fun d ↦ ∑ k ∈ Finset.range (p + 1), ((k.factorial : ℂ))⁻¹ *
    ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 2 p),
      if (∏ i : Fin k, f i) = d then ∏ i : Fin k, b (f i) else 0
  refine ⟨α, ?_, fun t ↦ ?_⟩
  · dsimp only [α]; rw [Finset.sum_eq_single 1]
    · simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Fin.prod_univ_one]
      rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ p)]
      · simp
      · intro f _ hne; have h0 : f 0 ≠ p := fun h ↦ hne (funext fun i ↦ by fin_cases i; exact h)
        simp [h0]
      · exact fun hnot ↦ absurd
          (Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨hp.two_le, le_rfl⟩) hnot
    · intro k hk hk1; rw [Finset.mem_range] at hk
      suffices h0 : ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 2 p),
          (if (∏ i : Fin k, f i) = p then ∏ i : Fin k, b (f i) else 0) = 0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hf_mem := Fintype.mem_piFinset.mp hf
      have hne_p : (∏ i : Fin k, f i) ≠ p := by
        rcases k with _ | _ | m
        · simp [hp.ne_one.symm]
        · exact absurd rfl hk1
        · intro heq
          have h0 : 2 ≤ f 0 := (Finset.mem_Icc.mp (hf_mem 0)).1
          have h1 : 2 ≤ f 1 := (Finset.mem_Icc.mp (hf_mem 1)).1
          have heq' : f 0 * ∏ i : Fin (m + 1), f i.succ = p := by
            simpa only [Fin.prod_univ_succ] using heq
          rcases hp.eq_one_or_self_of_dvd (f 0) ⟨_, heq'.symm⟩ with h | h
          · omega
          · rw [h] at heq'
            have hprod1 : ∏ i : Fin (m + 1), f i.succ = 1 :=
              Nat.eq_of_mul_eq_mul_left hp.pos (by rw [heq', mul_one])
            have hle1 : f 1 ≤ ∏ i : Fin (m + 1), f i.succ := by
              rw [Fin.prod_univ_succ]
              exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ ↦ by
                have := (Finset.mem_Icc.mp (hf_mem i.succ.succ)).1; omega)
            omega
      simp [hne_p]
    · have := hp.pos; exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · dsimp only [α]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    have hSk : (∑ m ∈ Finset.Icc 2 p, b m * (m : ℂ) ^ (-(t : ℂ))) ^ k =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 2 p),
          (∏ i : Fin k, b (f i)) * ((∏ i : Fin k, f i : ℕ) : ℂ) ^ (-(t : ℂ)) := by
      rw [sum_pow_eq_piFinset_prod]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [Finset.prod_mul_distrib, fin_prod_nat_cpow]
    rw [div_eq_inv_mul, hSk, Finset.mul_sum]
    have hterm_eq : ∀ f ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 2 p),
        ((k.factorial : ℂ))⁻¹ *
          ((∏ i : Fin k, b (f i)) * ((∏ i : Fin k, f i : ℕ) : ℂ) ^ (-(t : ℂ))) =
        ∑ d ∈ Finset.Icc 1 M,
          ((k.factorial : ℂ))⁻¹ *
            (if (∏ i : Fin k, f i) = d then ∏ i : Fin k, b (f i) else 0) *
            (d : ℂ) ^ (-(t : ℂ)) := by
      intro f hf; have hf_mem := Fintype.mem_piFinset.mp hf
      have hge : 1 ≤ ∏ i : Fin k, f i :=
        Finset.one_le_prod fun i _ ↦ by have := (Finset.mem_Icc.mp (hf_mem i)).1; omega
      have hle : ∏ i : Fin k, f i ≤ M := by
        calc ∏ i : Fin k, f i ≤ ∏ _ : Fin k, p :=
              Finset.prod_le_prod fun i _ ↦ (Finset.mem_Icc.mp (hf_mem i)).2
          _ = p ^ k := by simp
          _ ≤ M := Nat.pow_le_pow_right hp.pos (by omega)
      rw [Finset.sum_eq_single (∏ i : Fin k, f i)]
      · simp; ring
      · intro d _ hd; simp [hd.symm]
      · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hge, hle⟩) hnot
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [Finset.sum_mul]

private theorem norm_tsum_tail_dirichlet_le {c : ℕ → ℂ} {p : ℕ}
    (hsum2 : Summable fun n : ℕ ↦ ‖c n‖ * (n : ℝ) ^ (-2 : ℝ)) {t : ℝ} (ht : 2 ≤ t) :
    ‖∑' n : ℕ, if p + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0‖ ≤
      (∑' n : ℕ, ‖c n‖ * (n : ℝ) ^ (-2 : ℝ)) * ((p + 1 : ℝ)) ^ (-(t - 2)) := by
  let g : ℕ → ℂ := fun n ↦ if p + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0
  let maj : ℕ → ℝ := fun n ↦ ‖c n‖ * (n : ℝ) ^ (-2 : ℝ) * ((p + 1 : ℝ)) ^ (-(t - 2))
  have hpt : ∀ n : ℕ, ‖g n‖ ≤ maj n := fun n ↦ by
    dsimp only [g, maj]; split_ifs with hn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.neg_re, Complex.ofReal_re]
      have hpow : (n : ℝ) ^ (-t) ≤ (n : ℝ) ^ (-2 : ℝ) * ((p + 1 : ℝ)) ^ (-(t - 2)) := by
        rw [show (n : ℝ) ^ (-t) = (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-(t - 2)) by
          rw [← Real.rpow_add hn_pos]; congr 1; ring]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hn) (by linarith))
          (Real.rpow_nonneg hn_pos.le _)
      calc ‖c n‖ * (n : ℝ) ^ (-t) ≤ ‖c n‖ * ((n : ℝ) ^ (-2 : ℝ) * ((p + 1 : ℝ)) ^ (-(t - 2))) := by
            gcongr
        _ = ‖c n‖ * (n : ℝ) ^ (-2 : ℝ) * ((p + 1 : ℝ)) ^ (-(t - 2)) := by ring
    · simp only [norm_zero]; positivity
  have hsum_maj : Summable maj := hsum2.mul_right _
  have hsum_g : Summable g :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hsum_maj).of_norm
  exact (norm_tsum_le_tsum_norm hsum_g.norm).trans
    ((hsum_g.norm.tsum_le_tsum hpt hsum_maj).trans_eq tsum_mul_right)

private theorem tendsto_dirichlet_coeff_atTop {c : ℕ → ℂ}
    (hsumm : ∀ t : ℝ, 2 ≤ t → LSeriesSummable c (t : ℂ))
    (hsum2 : Summable fun n : ℕ ↦ ‖c n‖ * (n : ℝ) ^ (-2 : ℝ))
    {p : ℕ} (hp : p.Prime) :
    Tendsto (fun t : ℝ ↦ (p : ℂ) ^ (t : ℂ) * (LSeries c (t : ℂ) -
        ∑ d ∈ Finset.Icc 1 (p - 1), c d * (d : ℂ) ^ (-(t : ℂ))))
      atTop (𝓝 (c p)) := by
  set C_a : ℝ := ∑' n : ℕ, ‖c n‖ * (n : ℝ) ^ (-2 : ℝ)
  have hp_pos : 0 < p := hp.pos
  have hsub : ∀ t : ℝ, 2 ≤ t →
      (p : ℂ) ^ (t : ℂ) * (LSeries c (t : ℂ) -
        ∑ d ∈ Finset.Icc 1 (p - 1), c d * (d : ℂ) ^ (-(t : ℂ))) =
      c p + (p : ℂ) ^ (t : ℂ) *
        ∑' n : ℕ, if p + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0 := by
    intro t ht
    let f₀ : ℕ → ℂ := fun n ↦ if n = 0 then 0 else c n * (n : ℂ) ^ (-(t : ℂ))
    have hterm : ∀ n : ℕ, LSeries.term c (t : ℂ) n = f₀ n := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [f₀]
      · simp only [f₀, hn, ↓reduceIte, LSeries.term_of_ne_zero hn, div_eq_mul_inv,
          ← Complex.cpow_neg]
    have hsum' : Summable f₀ := (hsumm t ht).congr hterm
    let ga : ℕ → ℂ := fun n ↦ if p + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0
    have hsum_t : Summable ga := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        dsimp only [f₀, ga]
        split_ifs with hp1 hn0
        · omega
        · exact le_rfl
        · simp
        · simp only [norm_zero, norm_nonneg]) hsum'.norm).of_norm
    rw [LSeries, tsum_congr hterm, ← hsum'.sum_add_tsum_nat_add (p + 1)]
    have hrange : ∑ n ∈ Finset.range (p + 1), f₀ n =
        (∑ d ∈ Finset.Icc 1 (p - 1), c d * (d : ℂ) ^ (-(t : ℂ))) +
          c p * (p : ℂ) ^ (-(t : ℂ)) := by
      have hr0 : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr0, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        show f₀ 0 = 0 by simp [f₀], zero_add,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show f₀ p = c p * (p : ℂ) ^ (-(t : ℂ)) by simp [f₀, hp.ne_zero], add_comm]
      congr 1
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      simp [f₀, hd0]
    have hsub_inner : (∑ n ∈ Finset.range (p + 1), f₀ n) + (∑' k : ℕ, f₀ (k + (p + 1))) -
        (∑ d ∈ Finset.Icc 1 (p - 1), c d * (d : ℂ) ^ (-(t : ℂ))) =
        c p * (p : ℂ) ^ (-(t : ℂ)) + ∑' n : ℕ, ga n := by
      rw [hrange, add_assoc, add_sub_cancel_left, ← hsum_t.sum_add_tsum_nat_add (p + 1),
        Finset.sum_eq_zero fun n hn ↦ by
          have hn' := Finset.mem_range.mp hn
          dsimp only [ga]
          exact ite_eq_right_iff.mpr fun _ ↦ by omega,
        zero_add]
      congr 1
      exact tsum_congr fun k ↦ by
        dsimp only [f₀, ga]
        rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_left_iff.mpr fun _ ↦ by omega]
    change (p : ℂ) ^ (t : ℂ) * ((∑ n ∈ Finset.range (p + 1), f₀ n) +
        (∑' k : ℕ, f₀ (k + (p + 1))) -
        (∑ d ∈ Finset.Icc 1 (p - 1), c d * (d : ℂ) ^ (-(t : ℂ)))) =
      c p + (p : ℂ) ^ (t : ℂ) * ∑' n : ℕ, ga n
    rw [hsub_inner, mul_add, ← mul_assoc, mul_comm ((p : ℂ) ^ (t : ℂ)) (c p), mul_assoc,
      ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero), add_neg_cancel,
      Complex.cpow_zero, mul_one]
  have htail_zero : Tendsto (fun t : ℝ ↦ (p : ℂ) ^ (t : ℂ) *
      ∑' n : ℕ, if p + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦
        C_a * (p : ℝ) ^ (2 : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ (t - 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      rw [norm_norm, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_rpos, Complex.ofReal_re]
      calc (p : ℝ) ^ t *
            ‖∑' n : ℕ, if p + 1 ≤ n then c n * (n : ℂ) ^ (-(t : ℂ)) else 0‖
          ≤ (p : ℝ) ^ t * (C_a * ((p + 1 : ℝ)) ^ (-(t - 2))) :=
            mul_le_mul_of_nonneg_left (norm_tsum_tail_dirichlet_le hsum2 ht) (by positivity)
        _ = C_a * (p : ℝ) ^ (2 : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ (t - 2) := by
            rw [Real.div_rpow hp_rpos.le (by positivity), div_eq_mul_inv,
              ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1),
              show (p : ℝ) ^ t = (p : ℝ) ^ (2 : ℝ) * (p : ℝ) ^ (t - 2) by
                rw [← Real.rpow_add hp_rpos]; congr 1; ring]; ring
    · have hbase_nn : 0 ≤ (p : ℝ) / ((p : ℝ) + 1) :=
        div_nonneg (Nat.cast_nonneg p) (by positivity)
      have h1 := (tendsto_rpow_atTop_of_base_lt_one ((p : ℝ) / ((p : ℝ) + 1))
          (by linarith) (by rw [div_lt_one (by positivity)]; linarith)).comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))
      simpa [Function.comp_def, sub_eq_add_neg] using h1.const_mul (C_a * (p : ℝ) ^ (2 : ℝ))
  refine (((tendsto_const_nhds (x := c p)).add htail_zero).congr' ?_).trans (by rw [add_zero])
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht using (hsub t ht).symm

namespace IsSelbergClass

variable {F : SelbergLFunction}

/-- For `t ≥ 2`, the Euler-product logarithm series `LSeries F.logDerivCoeff (t : ℂ)` converges
absolutely. -/
private theorem lSeriesSummable_logDerivCoeff_of_two_le (hF : F.IsSelbergClass) {t : ℝ}
    (ht : 2 ≤ t) : LSeriesSummable F.logDerivCoeff (t : ℂ) := by
  obtain ⟨θ, hθ, C, hC⟩ := hF.eulerProduct_bound
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hθt : θ - t < -1 := by linarith
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < -(θ - t))).mul_left C₀)).of_norm
  by_cases hn : n = 0
  · subst hn
    simp only [LSeries.term_zero, norm_zero, CharP.cast_eq_zero, neg_sub]
    exact mul_nonneg hC₀ (inv_nonneg.mpr (Real.rpow_nonneg le_rfl _))
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, div_eq_mul_inv, Complex.ofReal_re]
    have h1 := hC n (Nat.one_le_iff_ne_zero.mpr hn)
    have h2 : ‖F.logDerivCoeff n‖ ≤ C₀ * (n : ℝ) ^ θ :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))
    calc ‖F.logDerivCoeff n‖ / (n : ℝ) ^ t
        ≤ (C₀ * (n : ℝ) ^ θ) / (n : ℝ) ^ t :=
          div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hpos.le _)
      _ = C₀ * ((n : ℝ) ^ θ * ((n : ℝ) ^ t)⁻¹) := by rw [div_eq_mul_inv, mul_assoc]
      _ = C₀ * ((n : ℝ) ^ (-(θ - t)))⁻¹ := by
          rw [← Real.rpow_neg hpos.le, ← Real.rpow_add hpos, ← Real.rpow_neg hpos.le]
          congr 2; ring

/-- Helper: the truncated exponential of `∑_{m=2}^p b_F(m) m^{-t}` differs from `F(t)` by
`o(p^{-t})` as `t → +∞`. -/
private theorem tendsto_exp_trunc_sub_funVal_atTop (hF : F.IsSelbergClass) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun t : ℝ ↦ (p : ℂ) ^ (t : ℂ) *
        ((∑ k ∈ Finset.range (p + 1),
          (∑ m ∈ Finset.Icc 2 p, F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ))) ^ k /
            (k.factorial : ℂ)) - F.funVal (t : ℂ)))
      atTop (𝓝 0) := by
  have hb0 : F.logDerivCoeff 0 = 0 := by_contra fun h ↦
    absurd (hF.eulerProduct_support 0 h) not_isPrimePow_zero
  have hb1 : F.logDerivCoeff 1 = 0 := by_contra fun h ↦
    absurd (hF.eulerProduct_support 1 h) not_isPrimePow_one
  let S : ℝ → ℂ := fun t ↦ ∑ m ∈ Finset.Icc 2 p, F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ))
  let R : ℝ → ℂ := fun t ↦
    ∑' m : ℕ, if p + 1 ≤ m then F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ)) else 0
  let P : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.range (p + 1), S t ^ k / (k.factorial : ℂ)
  have hsplit_L : ∀ t : ℝ, 2 ≤ t → LSeries F.logDerivCoeff (t : ℂ) = S t + R t := by
    intro t ht
    have hterm : ∀ m : ℕ, LSeries.term F.logDerivCoeff (t : ℂ) m =
        F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ)) := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [hb0]
      · rw [LSeries.term_of_ne_zero hm, div_eq_mul_inv, ← Complex.cpow_neg]
    have hsum' : Summable fun m : ℕ ↦ F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ)) :=
      (hF.lSeriesSummable_logDerivCoeff_of_two_le ht).congr hterm
    let gR : ℕ → ℂ := fun m ↦ if p + 1 ≤ m then F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ)) else 0
    have hsumR : Summable gR := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by
        dsimp only [gR]; split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _) hsum'.norm).of_norm
    rw [LSeries, tsum_congr hterm, ← hsum'.sum_add_tsum_nat_add (p + 1)]
    have hp_pos : 0 < p := hp.pos
    have hrange : ∑ m ∈ Finset.range (p + 1), F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ)) = S t := by
      have hr : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Icc 2 p)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        hb0, zero_mul, zero_add,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hb1, zero_mul, zero_add]
    change _ = S t + ∑' m : ℕ, gR m
    rw [hrange, ← hsumR.sum_add_tsum_nat_add (p + 1)]
    have hR_fin : ∑ m ∈ Finset.range (p + 1), gR m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm; dsimp only [gR]; simp [show ¬ p + 1 ≤ m by omega]
    have hR_tail : (∑' k : ℕ, F.logDerivCoeff (k + (p + 1)) *
        ((k + (p + 1) : ℕ) : ℂ) ^ (-(t : ℂ))) = ∑' k : ℕ, gR (k + (p + 1)) :=
      tsum_congr fun k ↦ by dsimp only [gR]; simp
    rw [hR_fin, zero_add, hR_tail]
  have hsum2 : Summable fun m : ℕ ↦ ‖F.logDerivCoeff m‖ * (m : ℝ) ^ (-2 : ℝ) :=
    (hF.lSeriesSummable_logDerivCoeff_of_two_le le_rfl).norm.congr fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [hb0]
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [LSeries.term_of_ne_zero hm, norm_div, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, div_eq_mul_inv,
          ← Real.rpow_neg hm_pos.le]
        simp
  set C_R : ℝ := ∑' m : ℕ, ‖F.logDerivCoeff m‖ * (m : ℝ) ^ (-2 : ℝ)
  set C_S : ℝ := ∑ m ∈ Finset.Icc 2 p, ‖F.logDerivCoeff m‖
  have hS_bound : ∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ C_S * (2 : ℝ) ^ (-t) := fun t _ ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos,
        Complex.neg_re, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast hm.1) (by linarith))
        (norm_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C₁ : ℝ := C_S ^ (p + 1) * Real.exp C_S
  set C₂ : ℝ := 2 * Real.exp C_S * C_R * (p : ℝ) ^ (2 : ℝ)
  have hlim_sum : Tendsto (fun t : ℝ ↦
      C₁ * ((p : ℝ) / ((p : ℝ) + 1)) ^ t + C₂ * ((p : ℝ) / ((p : ℝ) + 1)) ^ (t - 2))
      atTop (𝓝 0) := by
    have h1 := tendsto_rpow_atTop_of_base_lt_one ((p : ℝ) / ((p : ℝ) + 1))
      (by have := div_nonneg (Nat.cast_nonneg (α := ℝ) p) (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1)
          linarith)
      (by rw [div_lt_one (by positivity)]; linarith)
    have h2 : Tendsto (fun t : ℝ ↦ ((p : ℝ) / ((p : ℝ) + 1)) ^ (t - 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, sub_eq_add_neg] using
        h1.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))
    simpa only [mul_zero, add_zero] using (h1.const_mul C₁).add (h2.const_mul C₂)
  refine squeeze_zero_norm' ?_ hlim_sum
  filter_upwards [eventually_ge_atTop (max 2 (Real.log (C_R + 1) / Real.log 2 + 2))] with t ht
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hCS_nn : 0 ≤ C_S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR_le1 : ‖R t‖ ≤ 1 := by
    have h1 := norm_tsum_tail_dirichlet_le (p := p) hsum2 ht2
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1), ← div_eq_mul_inv] at h1
    have h2 : Real.log (C_R + 1) / Real.log 2 ≤ t - 2 := by
      have := (le_max_right 2 _).trans ht; linarith
    have h3 : C_R + 1 ≤ ((p + 1 : ℝ)) ^ (t - 2) := by
      calc C_R + 1 = Real.exp (Real.log (C_R + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((t - 2) * Real.log 2) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ (Real.log_pos one_lt_two)).mp h2)
        _ = (2 : ℝ) ^ (t - 2) := by rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
        _ ≤ ((p + 1 : ℝ)) ^ (t - 2) := Real.rpow_le_rpow zero_le_two
            (by have := hp.two_le; exact_mod_cast (by omega : (2 : ℕ) ≤ p + 1)) (by linarith)
    exact h1.trans ((div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mpr (by linarith))
  have hS_le : ‖S t‖ ≤ C_S := (hS_bound t (by linarith)).trans (by
    simpa using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) hCS_nn)
  have hexp_tail : ‖Complex.exp (S t) - P t‖ ≤ C₁ * ((p + 1 : ℝ)) ^ (-t) := by
    have hsum_exp : HasSum (fun k : ℕ ↦ S t ^ k / (k.factorial : ℂ)) (Complex.exp (S t)) := by
      simp [Complex.exp_eq_exp_ℂ, NormedSpace.expSeries_div_hasSum_exp]
    rw [← hsum_exp.tsum_eq, ← (hsum_exp.summable.sum_add_tsum_nat_add (p + 1)),
      add_sub_cancel_left]
    have hsumm_shift :
        Summable fun k : ℕ ↦ ‖S t‖ ^ (k + (p + 1)) / ((k + (p + 1)).factorial : ℝ) :=
      ((Real.summable_pow_div_factorial ‖S t‖).comp_injective
        (add_left_injective (p + 1))).congr fun k ↦ by simp
    calc ‖∑' k : ℕ, S t ^ (k + (p + 1)) / ((k + (p + 1)).factorial : ℂ)‖
        ≤ ∑' k : ℕ, ‖S t‖ ^ (k + (p + 1)) / ((k + (p + 1)).factorial : ℝ) :=
          (norm_tsum_le_tsum_norm (hsumm_shift.congr fun k ↦ by simp)).trans_eq
            (tsum_congr fun k ↦ by rw [norm_div, norm_pow, Complex.norm_natCast])
      _ ≤ ∑' k : ℕ, ‖S t‖ ^ (p + 1) * (‖S t‖ ^ k / (k.factorial : ℝ)) :=
          hsumm_shift.tsum_le_tsum (fun k ↦ by
            rw [pow_add, mul_comm (‖S t‖ ^ k), mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
              (Nat.cast_pos.mpr (Nat.factorial_pos _))
              (Nat.cast_le.mpr (Nat.factorial_le (by omega)))) (by positivity))
            ((Real.summable_pow_div_factorial ‖S t‖).mul_left _)
      _ = ‖S t‖ ^ (p + 1) * Real.exp ‖S t‖ := by
          rw [tsum_mul_left, Real.exp_eq_exp_ℝ,
            ← (NormedSpace.expSeries_div_hasSum_exp ‖S t‖).tsum_eq]
      _ ≤ (C_S * (2 : ℝ) ^ (-t)) ^ (p + 1) * Real.exp C_S :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hS_bound t (by linarith)) _)
            (Real.exp_le_exp.mpr hS_le) (Real.exp_nonneg _) (by positivity)
      _ = C₁ * ((2 : ℝ) ^ (p + 1)) ^ (-t) := by
          dsimp only [C₁]; rw [mul_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-t)), ← Real.rpow_mul zero_le_two]; ring_nf
      _ ≤ C₁ * ((p + 1 : ℝ)) ^ (-t) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast (Nat.lt_two_pow_self (n := p + 1)).le) (by linarith)) (by positivity)
  have hexpR_sub : ‖Complex.exp (R t) - 1‖ ≤ 2 * ‖R t‖ := by
    have := Complex.norm_exp_sub_one_le (x := R t) (by linarith); linarith
  have hL_eq : F.funVal (t : ℂ) = Complex.exp (S t) * Complex.exp (R t) := by
    rw [← hF.eulerProduct_eq (t : ℂ) (by simp; linarith), hsplit_L t ht2, Complex.exp_add]
  have hnorm_diff : ‖P t - F.funVal (t : ℂ)‖ ≤
      C₁ * ((p + 1 : ℝ)) ^ (-t) + 2 * Real.exp C_S * C_R * ((p + 1 : ℝ)) ^ (-(t - 2)) := by
    rw [show P t - F.funVal (t : ℂ) =
      (P t - Complex.exp (S t)) - Complex.exp (S t) * (Complex.exp (R t) - 1) by rw [hL_eq]; ring]
    calc ‖(P t - Complex.exp (S t)) - Complex.exp (S t) * (Complex.exp (R t) - 1)‖
        ≤ ‖Complex.exp (S t) - P t‖ + ‖Complex.exp (S t)‖ * ‖Complex.exp (R t) - 1‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_sub_rev, norm_mul])
      _ ≤ C₁ * ((p + 1 : ℝ)) ^ (-t) +
            Real.exp C_S * (2 * (C_R * ((p + 1 : ℝ)) ^ (-(t - 2)))) :=
          add_le_add hexp_tail (mul_le_mul
            (by rw [Complex.norm_exp]
                exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hS_le))
            (hexpR_sub.trans (mul_le_mul_of_nonneg_left
              (norm_tsum_tail_dirichlet_le (p := p) hsum2 ht2) zero_le_two))
            (norm_nonneg _) (Real.exp_nonneg _))
      _ = C₁ * ((p + 1 : ℝ)) ^ (-t) + 2 * Real.exp C_S * C_R * ((p + 1 : ℝ)) ^ (-(t - 2)) := by
          ring
  rw [norm_norm, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.ofReal_re]
  calc (p : ℝ) ^ t * ‖P t - F.funVal (t : ℂ)‖
      ≤ (p : ℝ) ^ t * (C₁ * ((p + 1 : ℝ)) ^ (-t) +
          2 * Real.exp C_S * C_R * ((p + 1 : ℝ)) ^ (-(t - 2))) := by gcongr
    _ = C₁ * ((p : ℝ) / ((p : ℝ) + 1)) ^ t + C₂ * ((p : ℝ) / ((p : ℝ) + 1)) ^ (t - 2) := by
        dsimp only [C₂]; rw [Real.div_rpow hp_pos.le (by positivity),
          Real.div_rpow hp_pos.le (by positivity), div_eq_mul_inv, div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1),
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1),
          show (p : ℝ) ^ t = (p : ℝ) ^ (2 : ℝ) * (p : ℝ) ^ (t - 2) by
            rw [← Real.rpow_add hp_pos]; congr 1; ring]; ring

/-- At every prime `p`, the Euler-product logarithm coefficient `b_F(p)` coincides with the
Dirichlet coefficient `a_F(p)`. -/
theorem logDerivCoeff_prime_eq_coeff (hF : F.IsSelbergClass) {p : ℕ} (hp : p.Prime) :
    F.logDerivCoeff p = F.coeff p := by
  have hp_pos : 0 < p := hp.pos
  have hp_le_pp : p ≤ p ^ p := (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp_pos hp_pos)
  have hsum_a2 : Summable fun n : ℕ ↦ ‖F.coeff n‖ * (n : ℝ) ^ (-2 : ℝ) :=
    (hF.dirichlet_summable (2 : ℂ) (by simp)).norm.congr fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, div_eq_mul_inv,
          ← Real.rpow_neg hn_pos.le]
        simp
  have hlim_L : Tendsto (fun t : ℝ ↦ (p : ℂ) ^ (t : ℂ) * (F.funVal (t : ℂ) -
      ∑ d ∈ Finset.Icc 1 (p - 1), F.coeff d * (d : ℂ) ^ (-(t : ℂ)))) atTop (𝓝 (F.coeff p)) := by
    refine (tendsto_dirichlet_coeff_atTop
      (fun t ht ↦ hF.dirichlet_summable (t : ℂ) (by simp; linarith)) hsum_a2 hp).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [hF.dirichlet_eq (t : ℂ) (by simp; linarith)]
  obtain ⟨α, hα_p, hP_eq⟩ := exp_trunc_dirichlet_poly F.logDerivCoeff hp
  have hlim_P : Tendsto (fun t : ℝ ↦ (p : ℂ) ^ (t : ℂ) *
      ((∑ k ∈ Finset.range (p + 1),
        (∑ m ∈ Finset.Icc 2 p, F.logDerivCoeff m * (m : ℂ) ^ (-(t : ℂ))) ^ k /
          (k.factorial : ℂ)) -
      ∑ d ∈ Finset.Icc 1 (p - 1), F.coeff d * (d : ℂ) ^ (-(t : ℂ)))) atTop (𝓝 (F.coeff p)) := by
    simpa only [add_zero] using
      (hlim_L.add (hF.tendsto_exp_trunc_sub_funVal_atTop hp)).congr fun t ↦ by ring
  let β : ℕ → ℂ := fun d ↦ α d - if d ≤ p - 1 then F.coeff d else 0
  have hβ_lim : Tendsto (fun t : ℝ ↦
      (p : ℂ) ^ (t : ℂ) * ∑ d ∈ Finset.Icc 1 (p ^ p), β d * (d : ℂ) ^ (-(t : ℂ)))
      atTop (𝓝 (F.coeff p)) := by
    refine hlim_P.congr fun t ↦ ?_; congr 1
    have hQ_eq : ∑ j ∈ Finset.Icc (1 : ℕ) (p - 1), F.coeff j * (j : ℂ) ^ (-(t : ℂ)) =
        ∑ j ∈ Finset.Icc (1 : ℕ) (p ^ p),
          (if j ≤ p - 1 then F.coeff j else 0) * (j : ℂ) ^ (-(t : ℂ)) := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans (Finset.sum_subset (M := ℂ)
        (Finset.Icc_subset_Icc_right ((Nat.sub_le p 1).trans hp_le_pp)) fun j hj_mem hj ↦ ?_)
      · simp [(Finset.mem_Icc.mp hj).2]
      · rw [Finset.mem_Icc] at hj_mem hj
        have hnot : ¬ j ≤ p - 1 := fun hle ↦ hj ⟨hj_mem.1, hle⟩
        simp [hnot]
    rw [hP_eq, hQ_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [β]; ring
  have hp_not : ¬ p ≤ p - 1 := by omega
  simpa [β, hp_not, hα_p] using finset_Icc_dirichlet_poly_coeff_eq hp.two_le hp_le_pp hβ_lim

/-- Norm of `LSeries.term c s n` in terms of `‖c n‖` and `n ^ (-s.re)`. -/
private lemma norm_LSeries_term_eq (c : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    ‖LSeries.term c s n‖ = if n = 0 then 0 else ‖c n‖ * (n : ℝ) ^ (-s.re) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    simp [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]

/-- Absolute convergence of `LSeries F.logDerivCoeff s` on the entire half-plane `1 < s.re`. -/
theorem lSeriesSummable_logDerivCoeff (hF : F.IsSelbergClass) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable F.logDerivCoeff s := by
  set σ : ℝ := s.re
  obtain ⟨C₁, hC₁⟩ := hF.ramanujan ((σ - 1) / 2) (by linarith)
  set C₁' : ℝ := max C₁ 0
  have hsum_prime : Summable fun n : ℕ ↦
      if n.Prime then ‖F.logDerivCoeff n‖ * (n : ℝ) ^ (-σ) else 0 := by
    refine ((Real.summable_nat_rpow_inv.mpr
        (by linarith : 1 < (1 + σ) / 2)).mul_left C₁').of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    split_ifs with hp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.pos
      rw [hF.logDerivCoeff_prime_eq_coeff hp]
      have h1 : ‖F.coeff n‖ ≤ C₁' * (n : ℝ) ^ ((σ - 1) / 2) :=
        (hC₁ n hp.one_lt.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg hn_pos.le _))
      calc ‖F.coeff n‖ * (n : ℝ) ^ (-σ) ≤ (C₁' * (n : ℝ) ^ ((σ - 1) / 2)) * (n : ℝ) ^ (-σ) := by
            gcongr
        _ = C₁' * ((n : ℝ) ^ ((1 + σ) / 2))⁻¹ := by
            rw [mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; congr 2; ring
    · positivity
  obtain ⟨θ, hθ, C₂, hC₂⟩ := hF.eulerProduct_bound
  set θ' : ℝ := max θ 0
  have hθ'_lt : θ' < 1 / 2 := max_lt hθ (by norm_num)
  set C₂' : ℝ := max C₂ 0
  have h2_lt : (2 : ℝ) ^ (θ' - σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (θ' - σ) := sub_pos.mpr h2_lt
  have hsum_pk : Summable fun q : {p : ℕ // p.Prime} × ℕ ↦
      C₂' * ((q.1.val : ℝ) ^ (θ' - σ)) ^ (q.2 + 2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun p ↦ ?_, ?_⟩
    · have hr_lt : (p.val : ℝ) ^ (θ' - σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
      exact (((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left
        (((p.val : ℝ) ^ (θ' - σ)) ^ 2)).congr fun k ↦ by ring).mul_left C₂'
    · refine (((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * (σ - θ'))).subtype _).mul_left
        (C₂' * (1 - (2 : ℝ) ^ (θ' - σ))⁻¹)).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun p ↦ ?_
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
      have hr_lt : (p.val : ℝ) ^ (θ' - σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
      rw [show (∑' k : ℕ, C₂' * ((p.val : ℝ) ^ (θ' - σ)) ^ (k + 2)) =
          C₂' * ((p.val : ℝ) ^ (θ' - σ)) ^ 2 * (1 - (p.val : ℝ) ^ (θ' - σ))⁻¹ by
        rw [show (fun k : ℕ ↦ C₂' * ((p.val : ℝ) ^ (θ' - σ)) ^ (k + 2)) =
            fun k ↦ (C₂' * ((p.val : ℝ) ^ (θ' - σ)) ^ 2) * ((p.val : ℝ) ^ (θ' - σ)) ^ k from
          funext fun k ↦ by ring, tsum_mul_left,
          tsum_geometric_of_lt_one (by positivity) hr_lt, mul_assoc],
        show ((p.val : ℝ) ^ (θ' - σ)) ^ 2 = ((p.val : ℝ) ^ (2 * (σ - θ')))⁻¹ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg hp_pos.le]
          congr 1; push_cast; ring]
      have hinv_le : (1 - (p.val : ℝ) ^ (θ' - σ))⁻¹ ≤ (1 - (2 : ℝ) ^ (θ' - σ))⁻¹ :=
        inv_anti₀ hden_pos (sub_le_sub_left
          (Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast p.property.two_le)
              (by linarith)) 1)
      calc C₂' * ((p.val : ℝ) ^ (2 * (σ - θ')))⁻¹ * (1 - (p.val : ℝ) ^ (θ' - σ))⁻¹
          ≤ C₂' * ((p.val : ℝ) ^ (2 * (σ - θ')))⁻¹ * (1 - (2 : ℝ) ^ (θ' - σ))⁻¹ := by gcongr
        _ = C₂' * (1 - (2 : ℝ) ^ (θ' - σ))⁻¹ * ((p.val : ℝ) ^ (2 * (σ - θ')))⁻¹ := by ring
  let emb : {p : ℕ // p.Prime} × ℕ → ℕ := fun q ↦ q.1.val ^ (q.2 + 2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨p, hp⟩, k⟩ ⟨⟨q, hq⟩, m⟩ h; dsimp only [emb] at h
    obtain rfl : p = q := (hq.eq_one_or_self_of_dvd p
      (hp.dvd_of_dvd_pow (h ▸ dvd_pow_self p (by omega)))).resolve_left hp.ne_one
    obtain rfl : k = m := by have := Nat.pow_right_injective hp.two_le h; omega
    rfl
  let g_ext : ℕ → ℝ := Function.extend emb
    (fun q : {p : ℕ // p.Prime} × ℕ ↦ C₂' * ((q.1.val : ℝ) ^ (θ' - σ)) ^ (q.2 + 2)) (fun _ ↦ 0)
  have hpush : Summable g_ext := by
    rw [← hemb_inj.summable_iff (f := g_ext) (fun n hn ↦ Function.extend_apply' _ _ _ hn)]
    exact hsum_pk.congr fun q ↦ by
      dsimp only [g_ext, Function.comp_apply]; rw [hemb_inj.extend_apply]
  have hsum_high : Summable fun n : ℕ ↦
      if IsPrimePow n ∧ ¬ n.Prime then ‖F.logDerivCoeff n‖ * (n : ℝ) ^ (-σ) else 0 := by
    refine hpush.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    split_ifs with hpp
    · rcases hpp.1 with ⟨p, k, hp_pr, hk0, rfl⟩
      have hp : p.Prime := Nat.prime_iff.mpr hp_pr
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; exact hpp.2 (by simpa using hp)
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      dsimp only [g_ext]
      rw [← show emb ⟨⟨p, hp⟩, m⟩ = p ^ (m + 2) from rfl, hemb_inj.extend_apply]
      have hn_pos : (0 : ℝ) < ((p ^ (m + 2) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
      have h1 : ‖F.logDerivCoeff (p ^ (m + 2))‖ ≤ C₂' * ((p ^ (m + 2) : ℕ) : ℝ) ^ θ' :=
        (hC₂ _ (Nat.one_le_pow _ _ hp.pos)).trans
          ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast Nat.one_le_pow _ _ hp.pos) (le_max_left _ _)) (le_max_right _ _)))
      calc ‖F.logDerivCoeff (p ^ (m + 2))‖ * ((p ^ (m + 2) : ℕ) : ℝ) ^ (-σ)
          ≤ (C₂' * ((p ^ (m + 2) : ℕ) : ℝ) ^ θ') * ((p ^ (m + 2) : ℕ) : ℝ) ^ (-σ) := by gcongr
        _ = C₂' * ((p : ℝ) ^ (θ' - σ)) ^ (m + 2) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ),
              ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast ((p : ℝ) ^ (θ' - σ)),
              ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; push_cast; ring
    · exact (Function.extend_apply' (f := emb) _ (fun _ ↦ 0) n (by
        rintro ⟨q, rfl⟩; refine hpp ⟨(q.1.property.isPrimePow).pow (by omega), fun hpr ↦ ?_⟩
        have heq := (hpr.eq_one_or_self_of_dvd q.1.val (dvd_pow_self _ (by omega))).resolve_left
          q.1.property.ne_one
        have := Nat.pow_right_injective q.1.property.two_le (heq.symm.trans (pow_one q.1.val).symm)
        omega)).ge
  rw [LSeriesSummable]
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hsum_prime.add hsum_high)).of_norm
  rw [norm_LSeries_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  · by_cases h0 : F.logDerivCoeff n = 0
    · simp [hn, h0]
    · have hpp := hF.eulerProduct_support n h0
      by_cases hp : n.Prime <;> simp [hn, hpp, hp, σ]

/-- On the half-plane $\mathrm{Re}(s) > 1$, the logarithmic derivative of $F(s)$ is
$-L(\Lambda_F, s) = -\sum_{n=1}^\infty \Lambda_F(n) n^{-s}$. -/
theorem logDeriv_funVal_eq_neg_LSeries_genVonMangoldt (hF : F.IsSelbergClass) {s : ℂ}
    (hs : 1 < s.re) :
    logDeriv F.funVal s = -LSeries F.genVonMangoldt s := by
  have habs : LSeries.abscissaOfAbsConv F.logDerivCoeff ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
      hF.lSeriesSummable_logDerivCoeff (by simpa using hx)
  have habs_lt : LSeries.abscissaOfAbsConv F.logDerivCoeff < s.re :=
    lt_of_le_of_lt habs (by exact_mod_cast hs)
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq_nhds : F.funVal =ᶠ[𝓝 s] fun z ↦ Complex.exp (LSeries F.logDerivCoeff z) := by
    filter_upwards [hopen.mem_nhds hs] with z hz using (hF.eulerProduct_eq z hz).symm
  have hderiv := LSeries_hasDerivAt habs_lt
  rw [(logDeriv_congr_nhds heq_nhds).eq_of_nhds,
    logDeriv_fun_comp Complex.differentiableAt_exp hderiv.differentiableAt]
  simp only [Complex.logDeriv_exp, Pi.one_apply, one_mul, hderiv.deriv]
  congr 1
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  rw [LSeries.logMul, genVonMangoldt_def, mul_comm,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]

/-- Explicit logarithmic derivative of $\xi_F(s)$ for $\mathrm{Re}(s) > 1$:
$$\frac{\xi_F'(s)}{\xi_F(s)} = \frac{m_F}{s} + \frac{m_F}{s - 1} + \log Q_F +
  \sum_{j=1}^r \lambda_j \psi(\lambda_j s + \mu_j) - L(\Lambda_F, s).$$ -/
theorem logDeriv_xiFunction_eq_of_one_lt_re (hF : F.IsSelbergClass) {s : ℂ} (hs : 1 < s.re) :
    logDeriv F.xiFunction s =
      (F.poleOrder : ℂ) / s + (F.poleOrder : ℂ) / (s - 1) +
        (Real.log F.conductor : ℂ) +
        ∑ j : Fin F.numGamma,
          (F.gammaScale j : ℂ) * Complex.digamma ((F.gammaScale j : ℂ) * s + F.gammaShift j) -
        LSeries F.genVonMangoldt s := by
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq_nhds : F.xiFunction =ᶠ[𝓝 s] F.rawXiFunction := by
    filter_upwards [hopen.mem_nhds hs] with z hz using hF.xiFunction_eq_raw_of_one_lt_re hz
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have : (s - 1).re = 0 := by rw [h, zero_re]
    simp only [sub_re, one_re] at this; linarith
  have hQ : (F.conductor : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF.conductor_pos.ne'
  have hγ_nonpole : ∀ j : Fin F.numGamma, ∀ n : ℕ,
      (F.gammaScale j : ℂ) * s + F.gammaShift j ≠ -(n : ℂ) := fun j n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re, natCast_re] at hre
    have := mul_pos (hF.gammaScale_pos j) (zero_lt_one.trans hs)
    linarith [hF.gammaShift_re_nonneg j, Nat.cast_nonneg (α := ℝ) n]
  have hγ_ne : ∀ j : Fin F.numGamma,
      Complex.Gamma ((F.gammaScale j : ℂ) * s + F.gammaShift j) ≠ 0 := fun j ↦
    Complex.Gamma_ne_zero (hγ_nonpole j)
  have hγ_diff : ∀ j : Fin F.numGamma,
      DifferentiableAt ℂ (fun z ↦ Complex.Gamma ((F.gammaScale j : ℂ) * z + F.gammaShift j)) s :=
    fun j ↦ (Complex.differentiableAt_Gamma _ (hγ_nonpole j)).comp s (by fun_prop)
  have hF_diff : DifferentiableAt ℂ F.funVal s := by
    have habs : LSeries.abscissaOfAbsConv F.coeff ≤ 1 :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
        hF.dirichlet_summable x (by simpa using hx)
    have hmem : s ∈ {z : ℂ | LSeries.abscissaOfAbsConv F.coeff < z.re} :=
      lt_of_le_of_lt habs (by exact_mod_cast hs)
    have hopen_re : IsOpen {z : ℂ | LSeries.abscissaOfAbsConv F.coeff < z.re} := by
      cases LSeries.abscissaOfAbsConv F.coeff using EReal.rec with
      | bot =>
        have : {z : ℂ | (⊥ : EReal) < z.re} = Set.univ := by ext z; simp
        rw [this]; exact isOpen_univ
      | coe r =>
        have : {z : ℂ | (r : EReal) < z.re} = {z : ℂ | r < z.re} := by ext z; simp
        rw [this]; exact isOpen_lt continuous_const Complex.continuous_re
      | top =>
        have : {z : ℂ | (⊤ : EReal) < z.re} = ∅ := by ext z; simp
        rw [this]; exact isOpen_empty
    refine ((LSeries_differentiableOn F.coeff).differentiableAt
      (hopen_re.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hs] with z hz using (hF.dirichlet_eq z hz).symm
  have hγF_diff : DifferentiableAt ℂ F.gammaFactor s := by
    rw [show F.gammaFactor = fun z : ℂ ↦ (F.conductor : ℂ) ^ z *
        ∏ j : Fin F.numGamma, Complex.Gamma ((F.gammaScale j : ℂ) * z + F.gammaShift j) from
      funext F.gammaFactor_def]
    exact (differentiableAt_id.const_cpow (Or.inl hQ)).mul (by fun_prop)
  let f₁ : ℂ → ℂ := fun z ↦ z ^ F.poleOrder
  let f₂ : ℂ → ℂ := fun z ↦ (z - 1) ^ F.poleOrder
  rw [(logDeriv_congr_nhds heq_nhds).eq_of_nhds,
    show F.rawXiFunction = (f₁ * f₂) * (F.gammaFactor * F.funVal) by
      funext z; simp [f₁, f₂, rawXiFunction_def, rawPhiFunction_def, mul_assoc],
    logDeriv_mul (f := f₁ * f₂) (g := F.gammaFactor * F.funVal) s
      (mul_ne_zero (pow_ne_zero F.poleOrder hs0) (pow_ne_zero F.poleOrder hs1))
      (mul_ne_zero (hF.gammaFactor_ne_zero_of_re_pos (zero_lt_one.trans hs))
        (hF.funVal_ne_zero_of_one_lt_re hs)) (by dsimp only [f₁, f₂]; fun_prop)
      (hγF_diff.mul hF_diff),
    logDeriv_mul (f := f₁) (g := f₂) s (pow_ne_zero F.poleOrder hs0) (pow_ne_zero F.poleOrder hs1)
      (by dsimp only [f₁]; fun_prop) (by dsimp only [f₂]; fun_prop),
    logDeriv_mul (f := F.gammaFactor) (g := F.funVal) s
      (hF.gammaFactor_ne_zero_of_re_pos (zero_lt_one.trans hs))
      (hF.funVal_ne_zero_of_one_lt_re hs) hγF_diff hF_diff]
  have hf₁ : logDeriv f₁ s = (F.poleOrder : ℂ) / s := by dsimp only [f₁]; rw [logDeriv_pow]
  have hf₂ : logDeriv f₂ s = (F.poleOrder : ℂ) / (s - 1) := by
    dsimp only [f₂]; rw [logDeriv_fun_pow (by fun_prop) F.poleOrder]; simp [logDeriv_apply]; ring
  have hγ_ld : logDeriv F.gammaFactor s = (Real.log F.conductor : ℂ) +
      ∑ j : Fin F.numGamma,
        (F.gammaScale j : ℂ) * Complex.digamma ((F.gammaScale j : ℂ) * s + F.gammaShift j) := by
    let g₀ : ℂ → ℂ := fun z ↦ (F.conductor : ℂ) ^ z
    let g₁ : ℂ → ℂ := fun z ↦
      ∏ j ∈ Finset.univ, Complex.Gamma ((F.gammaScale j : ℂ) * z + F.gammaShift j)
    rw [show F.gammaFactor = g₀ * g₁ by funext z; simp [g₀, g₁, gammaFactor_def],
      logDeriv_mul (f := g₀) (g := g₁) s (by simp [g₀, hQ])
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hγ_ne j)
        (differentiableAt_id.const_cpow (Or.inl hQ)) (by dsimp only [g₁]; fun_prop)]
    have hg₀ : logDeriv g₀ s = (Real.log F.conductor : ℂ) := by
      dsimp only [g₀]; rw [Complex.logDeriv_const_cpow hQ, Complex.ofReal_log hF.conductor_pos.le]
    have hg₁ : logDeriv g₁ s = ∑ j : Fin F.numGamma,
        (F.gammaScale j : ℂ) * Complex.digamma ((F.gammaScale j : ℂ) * s + F.gammaShift j) := by
      rw [show g₁ = ∏ j ∈ Finset.univ,
            fun z : ℂ ↦ Complex.Gamma ((F.gammaScale j : ℂ) * z + F.gammaShift j) by
          funext z; simp [g₁],
        logDeriv_prod (fun j _ ↦ hγ_ne j) (fun j _ ↦ hγ_diff j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd_aff : HasDerivAt (fun z : ℂ ↦ (F.gammaScale j : ℂ) * z + F.gammaShift j)
          (F.gammaScale j : ℂ) s := by
        simpa only [mul_one] using
          ((hasDerivAt_id' s).const_mul (F.gammaScale j : ℂ)).add_const (F.gammaShift j)
      exact hd_aff.logDeriv_Gamma (hγ_nonpole j)
    rw [hg₀, hg₁]
  rw [hf₁, hf₂, hγ_ld, hF.logDeriv_funVal_eq_neg_LSeries_genVonMangoldt hs]; ring

/-- Functional-equation reflection for the logarithmic derivative of $\xi_F$:
$$(\xi_F'/\xi_F)(1 - \overline{s}) = -\overline{(\xi_F'/\xi_F)(s)}.$$ -/
theorem logDeriv_xiFunction_one_sub_conj (hF : F.IsSelbergClass) {s : ℂ} :
    logDeriv F.xiFunction (1 - starRingEnd ℂ s) = -starRingEnd ℂ (logDeriv F.xiFunction s) := by
  let g : ℂ → ℂ := fun z ↦ starRingEnd ℂ (F.xiFunction (1 - starRingEnd ℂ z))
  have hg_deriv : ∀ z : ℂ, HasDerivAt g
      (-starRingEnd ℂ (deriv F.xiFunction (1 - starRingEnd ℂ z))) z := by
    intro z
    have hd := (hF.xiEntire (1 - starRingEnd ℂ z)).hasDerivAt
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
    intro c hc
    have hev := hd hc
    have hcont : ContinuousAt (fun w : ℂ ↦ 1 - starRingEnd ℂ w) z :=
      continuousAt_const.sub Complex.continuous_conj.continuousAt
    filter_upwards [hcont.tendsto.eventually hev] with w hw
    have h1 : g w - g z - (w - z) • (-starRingEnd ℂ (deriv F.xiFunction (1 - starRingEnd ℂ z))) =
        starRingEnd ℂ (F.xiFunction (1 - starRingEnd ℂ w) - F.xiFunction (1 - starRingEnd ℂ z) -
          ((1 - starRingEnd ℂ w) - (1 - starRingEnd ℂ z)) •
            deriv F.xiFunction (1 - starRingEnd ℂ z)) := by
      simp only [g, smul_eq_mul, map_sub, map_mul, Complex.conj_conj]
      ring
    have h2 : ‖(1 - starRingEnd ℂ w) - (1 - starRingEnd ℂ z)‖ = ‖w - z‖ := by
      have : (1 - starRingEnd ℂ w) - (1 - starRingEnd ℂ z) = -starRingEnd ℂ (w - z) := by
        simp only [map_sub]; ring
      rw [this, norm_neg, Complex.norm_conj]
    rw [h1, Complex.norm_conj]
    simpa only [h2] using hw
  have hfe : F.xiFunction = fun z ↦ F.rootNumber * g z := funext hF.functionalEquation
  have hld : logDeriv F.xiFunction s =
      -starRingEnd ℂ (logDeriv F.xiFunction (1 - starRingEnd ℂ s)) := by
    nth_rw 1 [hfe]
    rw [logDeriv_const_mul s F.rootNumber hF.rootNumber_ne_zero, logDeriv_apply,
      (hg_deriv s).deriv]
    simp only [g, logDeriv_apply, map_div₀, neg_div]
  rw [hld, map_neg, neg_neg, Complex.conj_conj]

end IsSelbergClass

end SelbergLFunction

end SelbergClass
