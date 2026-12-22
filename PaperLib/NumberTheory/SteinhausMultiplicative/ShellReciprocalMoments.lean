module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import PaperLib.NumberTheory.SmoothNumbers.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Reciprocal Moments, Rankin–Mertens Bounds, and Pair Energy on Homogeneous $\Omega$-Shells

This module establishes the multiplicative reciprocal-sum upper bounds, Rankin counting estimates,
and GCD pair-energy estimates for homogeneous total-multiplicity shells
`SteinhausMultiplicative.omegaShell k z` needed for the Bondarenko–Seip homogeneous Steinhaus lower
bound under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Euler-product and inductive reciprocal upper bounds**: multiplicative Euler-product expansion
   `sum_factoredNumbersIcc_pow_cardFactors_div_le`, inductive factorial-weighted reciprocal upper
   bound `factorial_mul_sum_omegaShell_inv_le`, shifted factorial helper `pow_div_factorial_sub_le`,
   and the uniform subcritical estimate `sum_omegaShell_inv_le_of_le_log_log` for
   `k ≤ log log x / (2 e)`.
2. **Rankin counting and GCD pair-energy bounds**: Rankin reciprocal bound
   `sum_omegaShell_inv_rankin_le` with weight `1 / 3`, Chebyshev shell cardinality bound
   `card_omegaShell_le_pow_div_log_rpow` giving `|N_Ω(r, y)| ≪ 3^r y / (log y)^{2/3}`, and the
   convergent dyadic pair-energy bound `sum_omegaShell_pair_max_inv_sq_le`.

## Main declarations

- `SteinhausMultiplicative.sum_factoredNumbersIcc_pow_cardFactors_div_le`
- `SteinhausMultiplicative.factorial_mul_sum_omegaShell_inv_le`
- `SteinhausMultiplicative.pow_div_factorial_sub_le`
- `SteinhausMultiplicative.sum_omegaShell_inv_le_of_le_log_log`
- `SteinhausMultiplicative.sum_omegaShell_inv_rankin_le`
- `SteinhausMultiplicative.card_omegaShell_le_pow_div_log_rpow`
- `SteinhausMultiplicative.sum_omegaShell_pair_max_inv_sq_le`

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

/-! ### 1. Multiplicative Euler-Product and Inductive Reciprocal Upper Bounds -/

/-- Multiplicative Euler-product expansion bounding
`∑ e ∈ Nat.factoredNumbersIcc P H, w ^ Ω(e) / e` for any prime set `P` and `w ≥ 0`. -/
theorem sum_factoredNumbersIcc_pow_cardFactors_div_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (H : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∑ e ∈ Nat.factoredNumbersIcc P H, w ^ ArithmeticFunction.cardFactors e / (e : ℝ) ≤
      ∏ p ∈ P, ∑ j ∈ Finset.range (H + 1), (w / (p : ℝ)) ^ j := by
  classical
  induction P using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : Nat.factoredNumbersIcc ∅ H ⊆ {1} := by
      intro e he
      rw [Nat.mem_factoredNumbersIcc, Finset.subset_empty, Nat.primeFactors_eq_empty] at he
      rcases he.2 with rfl | rfl
      · omega
      · simp
    calc ∑ e ∈ Nat.factoredNumbersIcc ∅ H, w ^ ArithmeticFunction.cardFactors e / (e : ℝ)
        ≤ ∑ e ∈ ({1} : Finset ℕ), w ^ ArithmeticFunction.cardFactors e / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 1 := by simp
  | insert q P hqP ih =>
    have hq : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqP]
    let f : ℕ → ℕ × ℕ := fun e ↦ (e.factorization q, ordCompl[q] e)
    have hf_inj : Set.InjOn f (Nat.factoredNumbersIcc (insert q P) H) := by
      intro e₁ _ e₂ _ hf
      calc e₁ = q ^ (f e₁).1 * (f e₁).2 := (Nat.ordProj_mul_ordCompl_eq_self e₁ q).symm
        _ = q ^ (f e₂).1 * (f e₂).2 := by rw [hf]
        _ = e₂ := Nat.ordProj_mul_ordCompl_eq_self e₂ q
    have hf_sub : (Nat.factoredNumbersIcc (insert q P) H).image f ⊆
        Finset.range (H + 1) ×ˢ Nat.factoredNumbersIcc P H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      rw [Nat.mem_factoredNumbersIcc] at he
      have he0 : e ≠ 0 := by omega
      rw [Finset.mem_product, Finset.mem_range, Nat.mem_factoredNumbersIcc]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · have hlt : e.factorization q < e :=
          (Nat.lt_pow_self hq.one_lt).trans_le (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd e q))
        exact Nat.lt_succ_of_le (hlt.le.trans he.1.2)
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.ordCompl_pos q he0).ne'
      · exact (Nat.div_le_self e _).trans he.1.2
      · intro p hp
        have hp_dvd : p ∣ ordCompl[q] e := Nat.dvd_of_mem_primeFactors hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_e : p ∈ e.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd.trans (Nat.ordCompl_dvd e q), he0⟩
        rcases Finset.mem_insert.mp (he.2 hp_e) with rfl | hpP
        · exact False.elim (Nat.not_dvd_ordCompl hq he0 hp_dvd)
        · exact hpP
    have hterm : ∀ e ∈ Nat.factoredNumbersIcc (insert q P) H,
        w ^ ArithmeticFunction.cardFactors e / (e : ℝ) =
          (w / (q : ℝ)) ^ (f e).1 *
            (w ^ ArithmeticFunction.cardFactors (f e).2 / ((f e).2 : ℝ)) := by
      intro e he
      rw [Nat.mem_factoredNumbersIcc] at he
      have he0 : e ≠ 0 := by omega
      have he_eq : e = q ^ (f e).1 * (f e).2 := (Nat.ordProj_mul_ordCompl_eq_self e q).symm
      have he_cast : (e : ℝ) = (q : ℝ) ^ (f e).1 * ((f e).2 : ℝ) := by exact_mod_cast he_eq
      have hcf : ArithmeticFunction.cardFactors e =
          (f e).1 + ArithmeticFunction.cardFactors (f e).2 := by
        conv_lhs => rw [he_eq]
        rw [ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hq.ne_zero)
          (Nat.ordCompl_pos q he0).ne', ArithmeticFunction.cardFactors_pow,
          ArithmeticFunction.cardFactors_apply_prime hq, mul_one]
      rw [hcf, he_cast, pow_add, div_pow]
      ring
    calc ∑ e ∈ Nat.factoredNumbersIcc (insert q P) H,
            w ^ ArithmeticFunction.cardFactors e / (e : ℝ)
        = ∑ e ∈ Nat.factoredNumbersIcc (insert q P) H,
            ((w / (q : ℝ)) ^ (f e).1 *
              (w ^ ArithmeticFunction.cardFactors (f e).2 / ((f e).2 : ℝ))) :=
          Finset.sum_congr rfl hterm
      _ = ∑ x ∈ (Nat.factoredNumbersIcc (insert q P) H).image f,
            ((w / (q : ℝ)) ^ x.1 * (w ^ ArithmeticFunction.cardFactors x.2 / (x.2 : ℝ))) :=
          (Finset.sum_image
            (f := fun x : ℕ × ℕ ↦ (w / (q : ℝ)) ^ x.1 *
              (w ^ ArithmeticFunction.cardFactors x.2 / (x.2 : ℝ))) hf_inj).symm
      _ ≤ ∑ x ∈ Finset.range (H + 1) ×ˢ Nat.factoredNumbersIcc P H,
            ((w / (q : ℝ)) ^ x.1 * (w ^ ArithmeticFunction.cardFactors x.2 / (x.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ ↦ by positivity
      _ = (∑ j ∈ Finset.range (H + 1), (w / (q : ℝ)) ^ j) *
            ∑ d ∈ Nat.factoredNumbersIcc P H, w ^ ArithmeticFunction.cardFactors d / (d : ℝ) := by
          simp only [Finset.sum_product, ← Finset.sum_mul_sum]
      _ ≤ (∑ j ∈ Finset.range (H + 1), (w / (q : ℝ)) ^ j) *
            ∏ p ∈ P, ∑ j ∈ Finset.range (H + 1), (w / (p : ℝ)) ^ j :=
          mul_le_mul_of_nonneg_left (ih hP') (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma sum_Icc_two_mul_div_pow_le_six {p M : ℕ} (hp2 : 2 ≤ p) :
    ∑ a ∈ Finset.Icc 2 M, (a : ℝ) / (p : ℝ) ^ a ≤ 6 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  set u : ℝ := (p : ℝ)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hp_pos
  have hu_half : u ≤ 1 / 2 := by
    rw [inv_le_comm₀ hp_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      _ ≤ (p : ℝ) := by exact_mod_cast hp2
  have htel : ∀ K : ℕ,
      (1 - u) ^ 2 * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) * u ^ k =
        2 - u - ((K : ℝ) + 2) * u ^ K + ((K : ℝ) + 1) * u ^ (K + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      push_cast
      ring
  have hsum_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, ((k : ℝ) + 2) * u ^ k ≤ 6 := by
    intro K
    have h1u_pos : 0 < 1 - u := by linarith
    have htail_nn : 0 ≤ ((K : ℝ) + 2) * u ^ K - ((K : ℝ) + 1) * u ^ (K + 1) := by
      have hfac : ((K : ℝ) + 2) * u ^ K - ((K : ℝ) + 1) * u ^ (K + 1) =
          u ^ K * (((K : ℝ) + 2) - ((K : ℝ) + 1) * u) := by rw [pow_succ]; ring
      rw [hfac]
      exact mul_nonneg (pow_nonneg hu_pos.le K) (by nlinarith)
    have h1 : (1 - u) ^ 2 * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) * u ^ k ≤ 2 - u := by
      linarith [htel K]
    have h2 : 2 - u ≤ 6 * (1 - u) ^ 2 := by
      have hdiff : 6 * (1 - u) ^ 2 - (2 - u) = (1 - 2 * u) * (4 - 3 * u) := by ring
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 4 - 3 * u)]
    have h3 : (1 - u) ^ 2 * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) * u ^ k ≤ (1 - u) ^ 2 * 6 := by
      linarith
    exact le_of_mul_le_mul_left h3 (sq_pos_of_pos h1u_pos)
  rcases lt_or_ge M 2 with hM | hM
  · rw [Finset.Icc_eq_empty (not_le.mpr hM), Finset.sum_empty]
    positivity
  · have himg : Finset.Icc 2 M = (Finset.range (M - 1)).image (· + 2) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun h ↦ ⟨a - 2, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
    calc ∑ a ∈ Finset.Icc 2 M, (a : ℝ) / (p : ℝ) ^ a
        = ∑ k ∈ Finset.range (M - 1), ((k + 2 : ℕ) : ℝ) / (p : ℝ) ^ (k + 2) := by
          rw [himg, Finset.sum_image fun _ _ _ _ h ↦ by omega]
      _ = u ^ 2 * ∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 2) * u ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [u]
          rw [pow_add, div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow]
          push_cast
          ring
      _ ≤ u ^ 2 * 6 := mul_le_mul_of_nonneg_left (hsum_le (M - 1)) (sq_nonneg u)
      _ = 6 / (p : ℝ) ^ 2 := by dsimp only [u]; rw [inv_pow]; ring

private lemma add_factorial_le_factorial_mul_pow (r t : ℕ) :
    (r + t).factorial ≤ r.factorial * (r + t) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc (r + (t + 1)).factorial
        = (r + t + 1) * (r + t).factorial := Nat.factorial_succ _
      _ ≤ (r + t + 1) * (r.factorial * (r + t) ^ t) := Nat.mul_le_mul_left _ ih
      _ ≤ (r + t + 1) * (r.factorial * (r + t + 1) ^ t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) t))
      _ = r.factorial * (r + (t + 1)) ^ (t + 1) := by
          rw [show r + (t + 1) = r + t + 1 by omega, pow_succ']; ring

private lemma sigma_factorization_inj_shell {S : Finset ((m : ℕ) × (fun _ : ℕ ↦ ℕ) m)} :
    ∀ x₁ ∈ S, ∀ x₂ ∈ S,
      x₁.2 = x₂.2 → x₁.1.factorization x₁.2 = x₂.1.factorization x₂.2 →
      ordCompl[x₁.2] x₁.1 = ordCompl[x₂.2] x₂.1 → x₁ = x₂ := by
  rintro ⟨m₁, p₁⟩ _ ⟨m₂, p₂⟩ _ hp_eq ha_eq hb_eq
  dsimp only at hp_eq ha_eq hb_eq
  subst hp_eq
  have hm₁ := Nat.ordProj_mul_ordCompl_eq_self m₁ p₁
  have hm₂ := Nat.ordProj_mul_ordCompl_eq_self m₂ p₁
  have hm_eq : m₁ = m₂ := by rw [← hm₁, ← hm₂, hb_eq, ha_eq]
  ext <;> [exact hm_eq; rfl]

private lemma omegaShell_ordCompl_split {z : ℝ} {m p k : ℕ} (hm : m ∈ omegaShell k z)
    (hp : p ∈ m.primeFactors) :
    m.factorization p + ArithmeticFunction.cardFactors (ordCompl[p] m) = k ∧
      ordCompl[p] m ∈ omegaShell (k - m.factorization p) z ∧ p ∈ Nat.primesLE ⌊z⌋₊ := by
  obtain ⟨hm1, hmz, hΩ⟩ := mem_omegaShell.mp hm
  obtain ⟨hp_pr, hpm, hm0⟩ := Nat.mem_primeFactors.mp hp
  have hmul : p ^ (m.factorization p) * ordCompl[p] m = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hb_pos : 1 ≤ ordCompl[p] m := Nat.ordCompl_pos p hm0
  have hΩ_add : m.factorization p + ArithmeticFunction.cardFactors (ordCompl[p] m) = k := by
    have hc := ArithmeticFunction.cardFactors_mul
      (pow_ne_zero (m.factorization p) hp_pr.ne_zero) (by omega : ordCompl[p] m ≠ 0)
    rw [hmul, hΩ, ArithmeticFunction.cardFactors_apply_prime_pow hp_pr] at hc
    exact hc.symm
  have hb_le : ((ordCompl[p] m : ℕ) : ℝ) ≤ z :=
    (Nat.cast_le.mpr (Nat.ordCompl_le m p)).trans hmz
  have hp_le_fl : p ≤ ⌊z⌋₊ :=
    Nat.le_floor ((Nat.cast_le.mpr (Nat.le_of_dvd hm1 hpm)).trans hmz)
  exact ⟨hΩ_add, mem_omegaShell.mpr ⟨hb_pos, hb_le, by omega⟩,
    Nat.mem_primesLE.mpr ⟨hp_le_fl, hp_pr⟩⟩

/-- Inductive factorial-weighted reciprocal upper bound on `omegaShell k z`:
whenever `k ≤ ∑_{p ≤ z} 1 / p + 12`, we have
`k! * ∑_{b ∈ N_Ω(k, z)} 1 / b ≤ (∑_{p ≤ z} 1 / p + 12)^k`. -/
theorem factorial_mul_sum_omegaShell_inv_le (z : ℝ) :
    ∀ k : ℕ, (k : ℝ) ≤ (∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹) + 12 →
      (k.factorial : ℝ) * ∑ b ∈ omegaShell k z, (b : ℝ)⁻¹ ≤
        ((∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹) + 12) ^ k := by
  set P := ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹
  set Q := P + 12
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hQ_pos : 0 < Q := by dsimp [Q]; linarith
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkQ
    rcases eq_zero_or_pos k with rfl | hk1
    · rcases lt_or_ge z 1 with hz | hz
      · simp [omegaShell_of_lt_one hz]
      · simp [omegaShell_zero hz]
    · set Sig := (omegaShell k z).sigma fun m ↦ m.primeFactors
      have hlhs : (k : ℝ) * ∑ m ∈ omegaShell k z, (m : ℝ)⁻¹ =
          ∑ x ∈ Sig, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        obtain ⟨_, _, hΩ⟩ := mem_omegaShell.mp hm
        have hsum : (k : ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) := by
          rw [← hΩ, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
            Nat.support_factorization, Nat.cast_sum]
        rw [hsum, Finset.sum_mul]
      set Sig₁ := Sig.filter fun x ↦ x.1.factorization x.2 = 1
      set Sig₂ := Sig.filter fun x ↦ ¬x.1.factorization x.2 = 1
      have hsplit : ∑ x ∈ Sig, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ =
          ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ +
          ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ :=
        (Finset.sum_filter_add_sum_filter_not Sig (fun x ↦ x.1.factorization x.2 = 1) _).symm
      have hSig₁_le : ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ ≤
          P * ∑ b ∈ omegaShell (k - 1) z, (b : ℝ)⁻¹ := by
        let ψ₁ : (m : ℕ) × (fun _ ↦ ℕ) m → ℕ × ℕ := fun x ↦ (ordCompl[x.2] x.1, x.2)
        set T₁ := omegaShell (k - 1) z ×ˢ Nat.primesLE ⌊z⌋₊
        have hmaps₁ : ∀ x ∈ Sig₁, ψ₁ x ∈ T₁ := by
          rintro ⟨m, p⟩ hx
          obtain ⟨hx_sig, ha1⟩ := Finset.mem_filter.mp hx
          obtain ⟨hm_mem, hp_mem⟩ := Finset.mem_sigma.mp hx_sig
          obtain ⟨_, hbm, hpm⟩ := omegaShell_ordCompl_split hm_mem hp_mem
          have h_sub : k - m.factorization p = k - 1 := by rw [show m.factorization p = 1 from ha1]
          rw [h_sub] at hbm
          exact Finset.mem_product.mpr ⟨hbm, hpm⟩
        have hinj₁ : ∀ x₁ ∈ Sig₁, ∀ x₂ ∈ Sig₁, ψ₁ x₁ = ψ₁ x₂ → x₁ = x₂ := by
          rintro x₁ h₁ x₂ h₂ heq
          obtain ⟨hb_eq, hp_eq⟩ := Prod.mk.inj heq
          exact sigma_factorization_inj_shell x₁ h₁ x₂ h₂ hp_eq
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hb_eq
        let g₁ : ℕ × ℕ → ℝ := fun bp ↦ (bp.1 : ℝ)⁻¹ * (bp.2 : ℝ)⁻¹
        calc ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹
            = ∑ x ∈ Sig₁, g₁ (ψ₁ x) := Finset.sum_congr rfl fun ⟨m, p⟩ hx ↦ by
                have ha1 : m.factorization p = 1 := (Finset.mem_filter.mp hx).2
                have hmul_nat : p * ordCompl[p] m = m := by
                  have h0 := Nat.ordProj_mul_ordCompl_eq_self m p
                  conv_lhs at h0 => lhs; rw [ha1, pow_one]
                  exact h0
                have hmul : (m : ℝ) = (p : ℝ) * ((ordCompl[p] m : ℕ) : ℝ) := by
                  exact_mod_cast hmul_nat.symm
                dsimp only [g₁, ψ₁]
                calc (m.factorization p : ℝ) * (m : ℝ)⁻¹
                    = 1 * ((p : ℝ) * ((ordCompl[p] m : ℕ) : ℝ))⁻¹ := by
                      conv_lhs => lhs; rw [ha1, Nat.cast_one]
                      conv_lhs => rhs; rw [hmul]
                  _ = ((ordCompl[p] m : ℕ) : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
                      rw [one_mul, mul_inv, mul_comm]
          _ = ∑ bp ∈ Sig₁.image ψ₁, g₁ bp := (Finset.sum_image hinj₁).symm
          _ ≤ ∑ bp ∈ T₁, g₁ bp :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps₁)
                fun _ _ _ ↦ by positivity
          _ = P * ∑ b ∈ omegaShell (k - 1) z, (b : ℝ)⁻¹ := by
              dsimp only [T₁, P, g₁]
              rw [Finset.sum_product, mul_comm, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [Finset.mul_sum]
      have hSig₂_le : ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹ ≤
          ∑ a ∈ Finset.Icc 2 k,
            ((a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a)) *
              ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹ := by
        let ψ₂ : (m : ℕ) × (fun _ ↦ ℕ) m → ℕ × ℕ × ℕ :=
          fun x ↦ (x.1.factorization x.2, x.2, ordCompl[x.2] x.1)
        set T₂ := (Finset.Icc 2 k).biUnion fun a ↦
          ({a} : Finset ℕ) ×ˢ (Nat.primesLE ⌊z⌋₊ ×ˢ omegaShell (k - a) z)
        have hmem_T₂ : ∀ a p b : ℕ, (a, p, b) ∈ T₂ ↔
            a ∈ Finset.Icc 2 k ∧ p ∈ Nat.primesLE ⌊z⌋₊ ∧ b ∈ omegaShell (k - a) z :=
          fun a p b ↦ by simp [T₂]
        have hmaps₂ : ∀ x ∈ Sig₂, ψ₂ x ∈ T₂ := by
          rintro ⟨m, p⟩ hx
          obtain ⟨hx_sig, ha_ne1⟩ := Finset.mem_filter.mp hx
          dsimp only at hx_sig ha_ne1
          obtain ⟨hm_mem, hp_mem⟩ := Finset.mem_sigma.mp hx_sig
          obtain ⟨hp_pr, hpm, hm0⟩ := Nat.mem_primeFactors.mp hp_mem
          have ha1 : 1 ≤ m.factorization p := (hp_pr.dvd_iff_one_le_factorization hm0).mp hpm
          obtain ⟨hΩ_add, hbm, hpm'⟩ := omegaShell_ordCompl_split hm_mem hp_mem
          dsimp only at hΩ_add
          have ha2 : 2 ≤ m.factorization p := by omega
          have hak : m.factorization p ≤ k := by omega
          exact (hmem_T₂ _ _ _).mpr ⟨Finset.mem_Icc.mpr ⟨ha2, hak⟩, hpm', hbm⟩
        have hinj₂ : ∀ x₁ ∈ Sig₂, ∀ x₂ ∈ Sig₂, ψ₂ x₁ = ψ₂ x₂ → x₁ = x₂ := by
          rintro x₁ h₁ x₂ h₂ heq
          have ha_eq : x₁.1.factorization x₁.2 = x₂.1.factorization x₂.2 := (Prod.mk.inj heq).1
          have heq2 := (Prod.mk.inj heq).2
          have hp_eq : x₁.2 = x₂.2 := (Prod.mk.inj heq2).1
          have hb_eq : ordCompl[x₁.2] x₁.1 = ordCompl[x₂.2] x₂.1 := (Prod.mk.inj heq2).2
          exact sigma_factorization_inj_shell x₁ h₁ x₂ h₂ hp_eq ha_eq hb_eq
        let g₂ : ℕ × ℕ × ℕ → ℝ :=
          fun apb ↦ (apb.1 : ℝ) * (1 / (apb.2.1 : ℝ) ^ apb.1) * (apb.2.2 : ℝ)⁻¹
        have hT₂_sum : ∑ w ∈ T₂, g₂ w = ∑ a ∈ Finset.Icc 2 k,
            ((a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a)) *
              ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹ := by
          simp only [T₂]; rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_product]
            simp only [g₂, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
          · intro a₁ _ a₂ _ hne
            refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
            exact (Finset.mem_singleton.mp (Finset.mem_product.mp hw₁).1).symm.trans
              (Finset.mem_singleton.mp (Finset.mem_product.mp hw₂).1)
        calc ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * (x.1 : ℝ)⁻¹
            = ∑ x ∈ Sig₂, g₂ (ψ₂ x) := Finset.sum_congr rfl fun ⟨m, p⟩ _ ↦ by
                have hmul_nat : p ^ (m.factorization p) * ordCompl[p] m = m :=
                  Nat.ordProj_mul_ordCompl_eq_self m p
                dsimp only [g₂, ψ₂]
                calc (m.factorization p : ℝ) * (m : ℝ)⁻¹
                    = (m.factorization p : ℝ) *
                        ((p : ℝ) ^ (m.factorization p) * ((ordCompl[p] m : ℕ) : ℝ))⁻¹ := by
                      congr 2
                      exact_mod_cast hmul_nat.symm
                  _ = (m.factorization p : ℝ) * (1 / (p : ℝ) ^ (m.factorization p)) *
                        ((ordCompl[p] m : ℕ) : ℝ)⁻¹ := by
                      rw [mul_inv, one_div]; ring
          _ = ∑ w ∈ Sig₂.image ψ₂, g₂ w := (Finset.sum_image hinj₂).symm
          _ ≤ ∑ w ∈ T₂, g₂ w :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps₂)
                fun _ _ _ ↦ by positivity
          _ = _ := hT₂_sum
      have hfac_eq : (k.factorial : ℝ) = ((k - 1).factorial : ℝ) * (k : ℝ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        simp [Nat.factorial_succ, mul_comm]
      have hterm₁ : ((k - 1).factorial : ℝ) * (P * ∑ b ∈ omegaShell (k - 1) z, (b : ℝ)⁻¹) ≤
          P * Q ^ (k - 1) := by
        have ih₁ := ih (k - 1) (by omega)
          ((by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ k).trans hkQ)
        nlinarith [show ((k - 1).factorial : ℝ) * (P * ∑ b ∈ omegaShell (k - 1) z, (b : ℝ)⁻¹) =
          P * (((k - 1).factorial : ℝ) * ∑ b ∈ omegaShell (k - 1) z, (b : ℝ)⁻¹) by ring]
      have hterm₂ : ((k - 1).factorial : ℝ) * (∑ a ∈ Finset.Icc 2 k,
            ((a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a)) *
              ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹) ≤ 12 * Q ^ (k - 1) := by
        rw [Finset.mul_sum]
        have hle_each : ∀ a ∈ Finset.Icc 2 k,
            ((k - 1).factorial : ℝ) * (((a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a)) *
              ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹) ≤
            (∑ p ∈ Nat.primesLE ⌊z⌋₊, (a : ℝ) / (p : ℝ) ^ a) * Q ^ (k - 1) := by
          intro a ha
          obtain ⟨ha2, hak⟩ := Finset.mem_Icc.mp ha
          have ih_a := ih (k - a) (by omega)
            ((by exact_mod_cast Nat.sub_le k a : ((k - a : ℕ) : ℝ) ≤ k).trans hkQ)
          have hfac_ratio :
              ((k - 1).factorial : ℝ) ≤ Q ^ (a - 1) * ((k - a).factorial : ℝ) := by
            have h1 := add_factorial_le_factorial_mul_pow (k - a) (a - 1)
            rw [show k - a + (a - 1) = k - 1 by omega] at h1
            have hk_le_Q : ((k - 1 : ℕ) : ℝ) ≤ Q :=
              (by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ k).trans hkQ
            have h1R : ((k - 1).factorial : ℝ) ≤
                ((k - a).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (a - 1) := by
              exact_mod_cast h1
            calc ((k - 1).factorial : ℝ)
                ≤ ((k - a).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (a - 1) := h1R
              _ ≤ ((k - a).factorial : ℝ) * Q ^ (a - 1) :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_Q _) (Nat.cast_nonneg _)
              _ = Q ^ (a - 1) * ((k - a).factorial : ℝ) := mul_comm _ _
          have hQ_pow : Q ^ (a - 1) * Q ^ (k - a) = Q ^ (k - 1) := by
            rw [← pow_add, show a - 1 + (k - a) = k - 1 by omega]
          have hsum_nn : 0 ≤ (a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a) :=
            mul_nonneg (Nat.cast_nonneg a) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          have hcomb_b : ((k - 1).factorial : ℝ) * ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹ ≤
              Q ^ (a - 1) * Q ^ (k - a) := by
            have h1 := mul_le_mul_of_nonneg_right hfac_ratio
              (Finset.sum_nonneg fun _ _ ↦ by positivity :
                0 ≤ ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹)
            have h2 := mul_le_mul_of_nonneg_left ih_a (pow_nonneg hQ_pos.le (a - 1))
            linarith
          calc ((k - 1).factorial : ℝ) *
                  (((a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a)) *
                    ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹)
              = ((a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a)) *
                  (((k - 1).factorial : ℝ) * ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹) := by ring
            _ ≤ ((a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a)) *
                  (Q ^ (a - 1) * Q ^ (k - a)) := mul_le_mul_of_nonneg_left hcomb_b hsum_nn
            _ = (∑ p ∈ Nat.primesLE ⌊z⌋₊, (a : ℝ) / (p : ℝ) ^ a) * Q ^ (k - 1) := by
                rw [hQ_pow, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        calc ∑ a ∈ Finset.Icc 2 k, ((k - 1).factorial : ℝ) *
                (((a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a)) *
                  ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹)
            ≤ ∑ a ∈ Finset.Icc 2 k,
                (∑ p ∈ Nat.primesLE ⌊z⌋₊, (a : ℝ) / (p : ℝ) ^ a) * Q ^ (k - 1) :=
              Finset.sum_le_sum hle_each
          _ = (∑ p ∈ Nat.primesLE ⌊z⌋₊, ∑ a ∈ Finset.Icc 2 k, (a : ℝ) / (p : ℝ) ^ a) *
                Q ^ (k - 1) := by
              rw [← Finset.sum_mul, Finset.sum_comm]
          _ ≤ (∑ p ∈ Nat.primesLE ⌊z⌋₊, 6 / (p : ℝ) ^ 2) * Q ^ (k - 1) :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun p hp ↦
                sum_Icc_two_mul_div_pow_le_six (Nat.prime_of_mem_primesLE hp).two_le)
                (by positivity)
          _ ≤ 12 * Q ^ (k - 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h1 : ∑ p ∈ Nat.primesLE ⌊z⌋₊, 6 / (p : ℝ) ^ 2 =
                  6 * ∑ p ∈ Nat.primesLE ⌊z⌋₊, ((p : ℝ) ^ 2)⁻¹ := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              linarith [ArithmeticFunction.sum_primesLE_inv_sq_le_two ⌊z⌋₊]
      have hQ_pow1 : Q * Q ^ (k - 1) = Q ^ k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        simp [pow_succ']
      calc (k.factorial : ℝ) * ∑ m ∈ omegaShell k z, (m : ℝ)⁻¹
          = ((k - 1).factorial : ℝ) * ((k : ℝ) * ∑ m ∈ omegaShell k z, (m : ℝ)⁻¹) := by
            rw [hfac_eq]; ring
        _ ≤ ((k - 1).factorial : ℝ) * (P * ∑ b ∈ omegaShell (k - 1) z, (b : ℝ)⁻¹ +
              ∑ a ∈ Finset.Icc 2 k, ((a : ℝ) * ∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 / (p : ℝ) ^ a)) *
                ∑ b ∈ omegaShell (k - a) z, (b : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith [hlhs, hsplit, hSig₁_le, hSig₂_le])
              (Nat.cast_nonneg _)
        _ ≤ P * Q ^ (k - 1) + 12 * Q ^ (k - 1) := by rw [mul_add]; linarith
        _ = Q ^ k := by dsimp [Q]; rw [← add_mul, hQ_pow1]

/-- Shifting a factorial-weighted Poisson weight down by `r ≤ j` under `j ≤ L / (2 e)` gains a
factor `(1 / (2 e)) ^ r`. -/
theorem pow_div_factorial_sub_le {L : ℝ} (hL : 0 < L) {r j : ℕ} (hrj : r ≤ j)
    (hj : (j : ℝ) ≤ L / (2 * Real.exp 1)) :
    L ^ (j - r) / ((j - r).factorial : ℝ) ≤
      (1 / (2 * Real.exp 1)) ^ r * (L ^ j / (j.factorial : ℝ)) := by
  have hfac_j : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
  have hfac_jr : (0 : ℝ) < ((j - r).factorial : ℝ) := Nat.cast_pos.mpr (j - r).factorial_pos
  have hnat : j.factorial ≤ (j - r).factorial * j ^ r := by
    have h := add_factorial_le_factorial_mul_pow (j - r) r
    rwa [Nat.sub_add_cancel hrj] at h
  have hjr_pow : (j.factorial : ℝ) ≤ ((j - r).factorial : ℝ) * (L / (2 * Real.exp 1)) ^ r := by
    have h1 : (j.factorial : ℝ) ≤ ((j - r).factorial : ℝ) * (j : ℝ) ^ r := by exact_mod_cast hnat
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg j) hj r) hfac_jr.le)
  have hL_pow : L ^ j = L ^ (j - r) * L ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hrj]
  rw [div_le_iff₀ hfac_jr]
  calc L ^ (j - r)
      = L ^ (j - r) * ((j.factorial : ℝ) / (j.factorial : ℝ)) := by
        rw [div_self hfac_j.ne', mul_one]
    _ ≤ L ^ (j - r) * ((((j - r).factorial : ℝ) * (L / (2 * Real.exp 1)) ^ r) /
          (j.factorial : ℝ)) := by
        gcongr
    _ = (1 / (2 * Real.exp 1)) ^ r * (L ^ j / (j.factorial : ℝ)) * ((j - r).factorial : ℝ) := by
        rw [hL_pow, div_pow, div_pow, one_pow]
        have hL_ne : L ^ r ≠ 0 := (pow_pos hL r).ne'
        have he_ne : (2 * Real.exp 1) ^ r ≠ 0 := (pow_pos (by positivity) r).ne'
        field_simp [hfac_j.ne', hL_ne, he_ne]

/-- Uniform subcritical reciprocal-sum upper bound on `omegaShell k x`: for all sufficiently large
`x ≥ X_U` and all `k ≤ (log log x) / (2 e)`,
`∑_{b ∈ N_Ω(k, x)} 1 / b ≤ C_U * (log log x)^k / k!`. -/
theorem sum_omegaShell_inv_le_of_le_log_log :
    ∃ X_U C_U : ℝ, 16 ≤ X_U ∧ 0 < C_U ∧
      ∀ (x : ℝ) (k : ℕ), X_U ≤ x →
        (k : ℝ) ≤ Real.log (Real.log x) / (2 * Real.exp 1) →
          ∑ b ∈ omegaShell k x, (b : ℝ)⁻¹ ≤
            C_U * (Real.log (Real.log x)) ^ k / (k.factorial : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := ArithmeticFunction.exists_abs_sum_primesLE_inv_sub_log_log_le
  set L_min := max 1 (2 * B)
  set X_U := max 16 (Real.exp (Real.exp L_min))
  set C_U := Real.exp (9 / Real.exp 1)
  refine ⟨X_U, C_U, le_max_left _ _, Real.exp_pos _, fun x k hx hk ↦ ?_⟩
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hx
  have hx3 : 3 ≤ x := by linarith
  have hL_ge : L_min ≤ Real.log (Real.log x) := by
    have hlogx : Real.exp L_min ≤ Real.log x := by
      rw [← Real.log_exp (Real.exp L_min)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right 16 _).trans hx)
    rw [← Real.log_exp L_min]
    exact Real.log_le_log (Real.exp_pos _) hlogx
  set L := Real.log (Real.log x)
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL_ge
  have hL2B : 2 * B ≤ L := (le_max_right _ _).trans hL_ge
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  set P := ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹
  have hP_lo : L - B ≤ P := by linarith [(abs_le.mp (hB x hx3)).1]
  have hP_hi : P ≤ L + 6 := Nat.sum_primesLE_floor_inv_le (by linarith)
  have hk_P : (k : ℝ) ≤ P + 12 := by
    have h2e_ge2 : (2 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hdiv2 : L / (2 * Real.exp 1) ≤ L / 2 :=
      div_le_div_of_nonneg_left hL_pos.le zero_lt_two h2e_ge2
    linarith [hk.trans hdiv2]
  have hfac := factorial_mul_sum_omegaShell_inv_le x k hk_P
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hQ_pow : (P + 12) ^ k ≤ C_U * L ^ k := by
    have hQ_le : P + 12 ≤ L * (1 + 18 / L) := by
      have : L * (1 + 18 / L) = L + 18 := by field_simp [hL_pos.ne']
      linarith
    have hexp_18 : (1 + 18 / L) ^ k ≤ C_U := by
      have h1 : 1 + 18 / L ≤ Real.exp (18 / L) := by linarith [Real.add_one_le_exp (18 / L)]
      calc (1 + 18 / L) ^ k
          ≤ (Real.exp (18 / L)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (18 / L)) := by rw [← Real.exp_natCast_mul, mul_comm]
        _ ≤ Real.exp (9 / Real.exp 1) := by
            refine Real.exp_le_exp.mpr ?_
            have hk_mul : (k : ℝ) * (18 / L) ≤ (L / (2 * Real.exp 1)) * (18 / L) :=
              mul_le_mul_of_nonneg_right hk (by positivity)
            refine hk_mul.trans_eq ?_
            field_simp [hL_pos.ne', (Real.exp_pos 1).ne']
            ring
    calc (P + 12) ^ k
        ≤ (L * (1 + 18 / L)) ^ k := pow_le_pow_left₀ (by positivity) hQ_le k
      _ = L ^ k * (1 + 18 / L) ^ k := mul_pow _ _ _
      _ ≤ L ^ k * C_U := mul_le_mul_of_nonneg_left hexp_18 (pow_nonneg hL_pos.le k)
      _ = C_U * L ^ k := mul_comm _ _
  rw [le_div_iff₀ hfac_pos, mul_comm _ (k.factorial : ℝ)]
  exact hfac.trans hQ_pow

/-! ### 2. Rankin Counting and GCD Pair-Energy Bounds on Homogeneous Shells -/

/-- Rankin–Mertens reciprocal upper bound on `omegaShell r y` for all `y ≥ 3` and `r ∈ ℕ`:
`∑_{b ∈ N_Ω(r, y)} 1 / b ≤ e^3 * 3^r * (log y)^{1/3}`. -/
theorem sum_omegaShell_inv_rankin_le {y : ℝ} (hy : 3 ≤ y) (r : ℕ) :
    ∑ b ∈ omegaShell r y, (b : ℝ)⁻¹ ≤ Real.exp 3 * 3 ^ r * (Real.log y) ^ ((1 : ℝ) / 3) := by
  set N := ⌊y⌋₊
  set P := Nat.primesLE N
  have hP_prime : ∀ p ∈ P, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primesLE hp
  have hsub : omegaShell r y ⊆ Nat.factoredNumbersIcc P N := fun b hb ↦ by
    obtain ⟨hb1, hby, _⟩ := mem_omegaShell.mp hb
    have hbN : b ≤ N := Nat.le_floor hby
    refine Nat.mem_factoredNumbersIcc.mpr ⟨⟨hb1, hbN⟩, fun p hp ↦ ?_⟩
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hb1 (Nat.dvd_of_mem_primeFactors hp)).trans hbN,
        Nat.prime_of_mem_primeFactors hp⟩
  have hrew : ∑ b ∈ omegaShell r y, (b : ℝ)⁻¹ =
      3 ^ r * ∑ b ∈ omegaShell r y, (1 / 3 : ℝ) ^ ArithmeticFunction.cardFactors b / (b : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [(mem_omegaShell.mp hb).2.2, div_pow, one_pow]
    have h3 : (3 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [h3]
  have heuler := sum_factoredNumbersIcc_pow_cardFactors_div_le P hP_prime N
    (by positivity : (0 : ℝ) ≤ 1 / 3)
  have hgeom : ∏ p ∈ P, ∑ j ∈ Finset.range (N + 1), ((1 / 3 : ℝ) / (p : ℝ)) ^ j ≤
      ∏ p ∈ P, Real.exp ((1 / 3 : ℝ) / (p : ℝ) + 2 * ((1 / 3 : ℝ) / (p : ℝ)) ^ 2) := by
    gcongr with p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    set u := (1 / 3 : ℝ) / (p : ℝ)
    have hu_pos : 0 < u := by positivity
    have hu_half : u ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos two_pos]; linarith
    have h1u : 0 < 1 - u := by linarith
    have hgeom_sum : ∑ j ∈ Finset.range (N + 1), u ^ j ≤ (1 - u)⁻¹ := by
      rw [geom_sum_eq (by linarith : u ≠ 1)]
      have hrew_u : (u ^ (N + 1) - 1) / (u - 1) = (1 - u ^ (N + 1)) / (1 - u) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew_u]
      calc (1 - u ^ (N + 1)) / (1 - u)
          ≤ 1 / (1 - u) := div_le_div_of_nonneg_right
            (by linarith [pow_nonneg hu_pos.le (N + 1)]) h1u.le
        _ = (1 - u)⁻¹ := one_div _
    have hinv_le : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' h1u]
      nlinarith [sq_nonneg u]
    exact hgeom_sum.trans (hinv_le.trans (by linarith [Real.add_one_le_exp (u + 2 * u ^ 2)]))
  rw [← Real.exp_sum] at hgeom
  have hlog_gt1 : 1 < Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_pos : 0 < Real.log y := zero_lt_one.trans hlog_gt1
  have hsum_exp : ∑ p ∈ P, ((1 / 3 : ℝ) / (p : ℝ) + 2 * ((1 / 3 : ℝ) / (p : ℝ)) ^ 2) ≤
      (1 / 3 : ℝ) * Real.log (Real.log y) + 3 := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ p ∈ P, (1 / 3 : ℝ) / (p : ℝ) ≤ (1 / 3 : ℝ) * (Real.log (Real.log y) + 6) := by
      calc ∑ p ∈ P, (1 / 3 : ℝ) / (p : ℝ)
          = (1 / 3 : ℝ) * ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
        _ ≤ (1 / 3 : ℝ) * (Real.log (Real.log y) + 6) :=
            mul_le_mul_of_nonneg_left (Nat.sum_primesLE_floor_inv_le (by linarith)) (by positivity)
    have h2 : ∑ p ∈ P, 2 * ((1 / 3 : ℝ) / (p : ℝ)) ^ 2 ≤ 1 := by
      calc ∑ p ∈ P, 2 * ((1 / 3 : ℝ) / (p : ℝ)) ^ 2
          = (2 / 9 : ℝ) * ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_pow]; ring
        _ ≤ (2 / 9 : ℝ) * 2 := mul_le_mul_of_nonneg_left
            (ArithmeticFunction.sum_primesLE_inv_sq_le_two N) (by positivity)
        _ ≤ 1 := by norm_num
    linarith
  have hexp_le : Real.exp (∑ p ∈ P, ((1 / 3 : ℝ) / (p : ℝ) + 2 * ((1 / 3 : ℝ) / (p : ℝ)) ^ 2)) ≤
      Real.exp 3 * (Real.log y) ^ ((1 : ℝ) / 3) := by
    calc Real.exp (∑ p ∈ P, ((1 / 3 : ℝ) / (p : ℝ) + 2 * ((1 / 3 : ℝ) / (p : ℝ)) ^ 2))
        ≤ Real.exp (3 + (1 / 3 : ℝ) * Real.log (Real.log y)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 3 * Real.exp (Real.log (Real.log y) * ((1 : ℝ) / 3)) := by
          rw [Real.exp_add, mul_comm ((1 : ℝ) / 3)]
      _ = Real.exp 3 * (Real.log y) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_def_of_pos hlog_pos]
  calc ∑ b ∈ omegaShell r y, (b : ℝ)⁻¹
      = 3 ^ r * ∑ b ∈ omegaShell r y, (1 / 3 : ℝ) ^ ArithmeticFunction.cardFactors b / (b : ℝ) :=
        hrew
    _ ≤ 3 ^ r * ∑ e ∈ Nat.factoredNumbersIcc P N,
          (1 / 3 : ℝ) ^ ArithmeticFunction.cardFactors e / (e : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ 3 ^ r * (Real.exp 3 * (Real.log y) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (heuler.trans (hgeom.trans hexp_le)) (by positivity)
    _ = Real.exp 3 * 3 ^ r * (Real.log y) ^ ((1 : ℝ) / 3) := by ring

/-- Chebyshev–Rankin upper bound on homogeneous $\Omega$-shell cardinalities: for all `y ≥ 4` and
`r ∈ ℕ`, `|N_Ω(r, y)| ≤ C_card * 3^r * y / (log y)^{2/3}`. -/
theorem card_omegaShell_le_pow_div_log_rpow :
    ∃ C_card : ℝ, 0 < C_card ∧ ∀ (y : ℝ) (r : ℕ), 4 ≤ y →
      ((omegaShell r y).card : ℝ) ≤ C_card * 3 ^ r * y / (Real.log y) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := ArithmeticFunction.exists_sum_primesLE_log_div_sq_le
  set C_card := max 1 (2 + 2 * Real.log 4 * Real.exp 3 + 12 * C₂)
  refine ⟨C_card, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y r hy ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  have hlog_gt1 : 1 < Real.log y := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hl4 : 1 < Real.log 4 := by
      rw [h4, Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
    exact hl4.trans_le (Real.log_le_log (by norm_num) hy)
  have hlog_pos : 0 < Real.log y := zero_lt_one.trans hlog_gt1
  have hrpow23_pos : 0 < (Real.log y) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hlog_pos _
  have hrpow23_le : (Real.log y) ^ ((2 : ℝ) / 3) ≤ Real.log y := by
    conv_rhs => rw [← Real.rpow_one (Real.log y)]
    exact Real.rpow_le_rpow_of_exponent_le hlog_gt1.le (by norm_num)
  rcases eq_zero_or_pos r with rfl | hr1
  · rw [omegaShell_zero (by linarith), Finset.card_singleton, Nat.cast_one, pow_zero, mul_one]
    have hlog_le_y : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
    have h1 : 1 ≤ y / (Real.log y) ^ ((2 : ℝ) / 3) :=
      (one_le_div hrpow23_pos).mpr (hrpow23_le.trans hlog_le_y)
    calc (1 : ℝ) ≤ y / (Real.log y) ^ ((2 : ℝ) / 3) := h1
      _ ≤ C_card * y / (Real.log y) ^ ((2 : ℝ) / 3) := by
          refine div_le_div_of_nonneg_right ?_ hrpow23_pos.le
          exact le_mul_of_one_le_left hy_pos.le (le_max_left _ _)
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    set A_sm := (omegaShell (s + 1) y).filter fun n : ℕ ↦ (n : ℝ) ≤ √y
    set A_lg := (omegaShell (s + 1) y).filter fun n : ℕ ↦ ¬(n : ℝ) ≤ √y
    have hcard_split : ((omegaShell (s + 1) y).card : ℝ) = (A_sm.card : ℝ) + (A_lg.card : ℝ) := by
      exact_mod_cast
        (Finset.card_filter_add_card_filter_not (fun n : ℕ ↦ (n : ℝ) ≤ √y)).symm
    have hsm_le : (A_sm.card : ℝ) ≤ 2 * y / (Real.log y) ^ ((2 : ℝ) / 3) := by
      have hsub_sm : A_sm ⊆ Finset.Icc 1 ⌊√y⌋₊ := fun n hn ↦ by
        obtain ⟨hn_om, hn_sq⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨(mem_omegaShell.mp hn_om).1, Nat.le_floor hn_sq⟩
      have hA_card : (A_sm.card : ℝ) ≤ √y := by
        calc (A_sm.card : ℝ) ≤ ((Finset.Icc 1 ⌊√y⌋₊).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hsub_sm)
          _ = (⌊√y⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
          _ ≤ √y := Nat.floor_le (Real.sqrt_nonneg y)
      have hlog_le_sqrt : Real.log y ≤ 2 * √y := by
        have hsqrt_pos : 0 < √y := Real.sqrt_pos.mpr hy_pos
        have h1 : Real.log y = 2 * Real.log √y := by rw [Real.log_sqrt hy_pos.le]; ring
        linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      rw [le_div_iff₀ hrpow23_pos]
      calc (A_sm.card : ℝ) * (Real.log y) ^ ((2 : ℝ) / 3)
          ≤ √y * Real.log y :=
            mul_le_mul hA_card hrpow23_le hrpow23_pos.le (Real.sqrt_nonneg y)
        _ ≤ √y * (2 * √y) := mul_le_mul_of_nonneg_left hlog_le_sqrt (Real.sqrt_nonneg y)
        _ = 2 * y := by rw [mul_left_comm, Real.mul_self_sqrt hy_pos.le]
    have hlg_log_le : (A_lg.card : ℝ) * ((1 / 2 : ℝ) * Real.log y) ≤
        ∑ n ∈ omegaShell (s + 1) y, Real.log (n : ℝ) := by
      calc (A_lg.card : ℝ) * ((1 / 2 : ℝ) * Real.log y)
          = ∑ _ ∈ A_lg, Real.log √y := by
            rw [Finset.sum_const, nsmul_eq_mul, Real.log_sqrt hy_pos.le]; ring
        _ ≤ ∑ n ∈ A_lg, Real.log (n : ℝ) := Finset.sum_le_sum fun n hn ↦
            Real.log_le_log (Real.sqrt_pos.mpr hy_pos)
              (lt_of_not_ge (Finset.mem_filter.mp hn).2).le
        _ ≤ ∑ n ∈ omegaShell (s + 1) y, Real.log (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ ↦
              Real.log_nonneg (by exact_mod_cast (mem_omegaShell.mp hn).1)
    set Sig := (omegaShell (s + 1) y).sigma fun n ↦ n.primeFactors
    have hsum_log_eq : ∑ n ∈ omegaShell (s + 1) y, Real.log (n : ℝ) =
        ∑ x ∈ Sig, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by have := (mem_omegaShell.mp hn).1; omega
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
      rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
      · exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    set Sig₁ := Sig.filter fun x ↦ x.1.factorization x.2 = 1
    set Sig₂ := Sig.filter fun x ↦ ¬x.1.factorization x.2 = 1
    have hsig_split : ∑ x ∈ Sig, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) =
        ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) +
        ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not Sig (fun x ↦ x.1.factorization x.2 = 1) _).symm
    have hSig₁_le : ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) ≤
        Real.log 4 * Real.exp 3 * 3 ^ s * y * (Real.log y) ^ ((1 : ℝ) / 3) := by
      set T₁ := (omegaShell s y).sigma fun b ↦ Nat.primesLE ⌊y / (b : ℝ)⌋₊
      let φ₁ : (n : ℕ) × (fun _ ↦ ℕ) n → (b : ℕ) × (fun _ ↦ ℕ) b :=
        fun x ↦ ⟨ordCompl[x.2] x.1, x.2⟩
      have hmaps₁ : ∀ x ∈ Sig₁, φ₁ x ∈ T₁ := by
        rintro ⟨n, p⟩ hx
        obtain ⟨hx_sig, ha1⟩ := Finset.mem_filter.mp hx
        obtain ⟨hn_mem, hp_mem⟩ := Finset.mem_sigma.mp hx_sig
        obtain ⟨_, hny, _⟩ := mem_omegaShell.mp hn_mem
        obtain ⟨hp_pr, _, hn0⟩ := Nat.mem_primeFactors.mp hp_mem
        obtain ⟨_, hbm, _⟩ := omegaShell_ordCompl_split hn_mem hp_mem
        have h_sub : s + 1 - n.factorization p = s := by
          rw [show n.factorization p = 1 from ha1, Nat.add_sub_cancel]
        rw [h_sub] at hbm
        have hmul_nat : p * ordCompl[p] n = n := by
          have h0 := Nat.ordProj_mul_ordCompl_eq_self n p
          conv_lhs at h0 => lhs; rw [ha1, pow_one]
          exact h0
        have hb_pos : 1 ≤ ordCompl[p] n := Nat.ordCompl_pos p hn0
        have hmul : (p : ℝ) * ((ordCompl[p] n : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul_nat
        have hp_le_yb : p ≤ ⌊y / ((ordCompl[p] n : ℕ) : ℝ)⌋₊ := by
          rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hb_pos)]
          exact hmul.trans_le hny
        exact Finset.mem_sigma.mpr ⟨hbm, Nat.mem_primesLE.mpr ⟨hp_le_yb, hp_pr⟩⟩
      have hinj₁ : ∀ x₁ ∈ Sig₁, ∀ x₂ ∈ Sig₁, φ₁ x₁ = φ₁ x₂ → x₁ = x₂ := by
        rintro x₁ h₁ x₂ h₂ heq
        obtain ⟨hb_eq, hp_eq⟩ := Sigma.mk.inj_iff.mp heq
        exact sigma_factorization_inj_shell x₁ h₁ x₂ h₂ (eq_of_heq hp_eq)
          ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hb_eq
      let g₁ : (b : ℕ) × (fun _ ↦ ℕ) b → ℝ := fun bp ↦ Real.log (bp.2 : ℝ)
      calc ∑ x ∈ Sig₁, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ)
          = ∑ x ∈ Sig₁, g₁ (φ₁ x) := Finset.sum_congr rfl fun ⟨n, p⟩ hx ↦ by
              simp [g₁, φ₁, (Finset.mem_filter.mp hx).2]
        _ = ∑ bp ∈ Sig₁.image φ₁, g₁ bp := (Finset.sum_image hinj₁).symm
        _ ≤ ∑ bp ∈ T₁, g₁ bp :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps₁)
              fun ⟨_, p⟩ hbp _ ↦ Real.log_nonneg
                (by exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sigma.mp hbp).2).one_le)
        _ = ∑ b ∈ omegaShell s y, Chebyshev.theta (y / (b : ℝ)) := by
            simp only [T₁, g₁, Finset.sum_sigma, Chebyshev.theta_eq_sum_primesLE]
        _ ≤ ∑ b ∈ omegaShell s y, Real.log 4 * (y / (b : ℝ)) :=
            Finset.sum_le_sum fun b _ ↦
              Chebyshev.theta_le_log4_mul_x (div_nonneg hy_pos.le (Nat.cast_nonneg b))
        _ = Real.log 4 * y * ∑ b ∈ omegaShell s y, (b : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ Real.log 4 * y * (Real.exp 3 * 3 ^ s * (Real.log y) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (sum_omegaShell_inv_rankin_le (by linarith) s)
              (mul_nonneg (Real.log_nonneg (by norm_num)) hy_pos.le)
        _ = Real.log 4 * Real.exp 3 * 3 ^ s * y * (Real.log y) ^ ((1 : ℝ) / 3) := by ring
    have hSig₂_le : ∑ x ∈ Sig₂, (x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ) ≤ 6 * C₂ * y := by
      let ψ₂ : (n : ℕ) × (fun _ ↦ ℕ) n → ℕ × ℕ × ℕ :=
        fun x ↦ (x.2, x.1.factorization x.2, ordCompl[x.2] x.1)
      set T₂ := (Nat.primesLE ⌊y⌋₊).biUnion fun p ↦ ({p} : Finset ℕ) ×ˢ
        ((Finset.Icc 2 ⌊y⌋₊).biUnion fun a ↦ ({a} : Finset ℕ) ×ˢ Finset.Icc 1 ⌊y / (p : ℝ) ^ a⌋₊)
      have hmem_T₂ : ∀ p a b : ℕ, (p, a, b) ∈ T₂ ↔
          p ∈ Nat.primesLE ⌊y⌋₊ ∧ a ∈ Finset.Icc 2 ⌊y⌋₊ ∧ b ∈ Finset.Icc 1 ⌊y / (p : ℝ) ^ a⌋₊ :=
        fun p a b ↦ by simp [T₂]
      have hmaps₂ : ∀ x ∈ Sig₂, ψ₂ x ∈ T₂ := by
        rintro ⟨n, p⟩ hx
        obtain ⟨hx_sig, ha_ne1⟩ := Finset.mem_filter.mp hx
        dsimp only at hx_sig ha_ne1
        obtain ⟨hn_mem, hp_mem⟩ := Finset.mem_sigma.mp hx_sig
        obtain ⟨hn1, hny, _⟩ := mem_omegaShell.mp hn_mem
        obtain ⟨hp_pr, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp_mem
        obtain ⟨_, _, hpm⟩ := omegaShell_ordCompl_split hn_mem hp_mem
        set a := n.factorization p; set b := ordCompl[p] n
        have ha1 : 1 ≤ a := (hp_pr.dvd_iff_one_le_factorization hn0).mp hpn
        have ha2 : 2 ≤ a := by omega
        have hay : a ≤ ⌊y⌋₊ := by
          have hlt : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
          have hpow_le : 2 ^ a ≤ n := (Nat.pow_le_pow_left hp_pr.two_le a).trans
            (Nat.le_of_dvd hn1 (Nat.ordProj_dvd n p))
          exact hlt.trans (hpow_le.trans (Nat.le_floor hny))
        have hby : b ≤ ⌊y / (p : ℝ) ^ a⌋₊ := by
          rw [Nat.le_floor_iff (by positivity),
            le_div_iff₀ (pow_pos (by exact_mod_cast hp_pr.pos) a)]
          have hmul_nat : b * p ^ a = n :=
            mul_comm (p ^ a) b ▸ Nat.ordProj_mul_ordCompl_eq_self n p
          have hmul_real : (b : ℝ) * (p : ℝ) ^ a = (n : ℝ) := by rw [← hmul_nat]; push_cast; rfl
          exact hmul_real.trans_le hny
        exact (hmem_T₂ p a b).mpr ⟨hpm, Finset.mem_Icc.mpr ⟨ha2, hay⟩,
          Finset.mem_Icc.mpr ⟨Nat.ordCompl_pos p hn0, hby⟩⟩
      have hinj₂ : ∀ x₁ ∈ Sig₂, ∀ x₂ ∈ Sig₂, ψ₂ x₁ = ψ₂ x₂ → x₁ = x₂ := by
        rintro x₁ h₁ x₂ h₂ heq
        have hp_eq : x₁.2 = x₂.2 := (Prod.mk.inj heq).1
        have heq2 := (Prod.mk.inj heq).2
        have ha_eq : x₁.1.factorization x₁.2 = x₂.1.factorization x₂.2 := (Prod.mk.inj heq2).1
        have hb_eq : ordCompl[x₁.2] x₁.1 = ordCompl[x₂.2] x₂.1 := (Prod.mk.inj heq2).2
        exact sigma_factorization_inj_shell x₁ h₁ x₂ h₂ hp_eq ha_eq hb_eq
      let g₂ : ℕ × ℕ × ℕ → ℝ := fun pab ↦ (pab.2.1 : ℝ) * Real.log (pab.1 : ℝ)
      have hT₂_sum : ∑ w ∈ T₂, g₂ w ≤
          y * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) * (6 / (p : ℝ) ^ 2) := by
        simp only [T₂]; rw [Finset.sum_biUnion]
        · refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
          have hp_pr := Nat.prime_of_mem_primesLE hp
          rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_biUnion]
          · have hinner : ∑ a ∈ Finset.Icc 2 ⌊y⌋₊,
                ∑ ab ∈ ({a} : Finset ℕ) ×ˢ Finset.Icc 1 ⌊y / (p : ℝ) ^ a⌋₊, g₂ (p, ab) ≤
                ∑ a ∈ Finset.Icc 2 ⌊y⌋₊, Real.log (p : ℝ) * y * ((a : ℝ) / (p : ℝ) ^ a) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [Finset.sum_product, Finset.sum_singleton]
              have hconst : ∑ _ ∈ Finset.Icc 1 ⌊y / (p : ℝ) ^ a⌋₊, g₂ (p, a, 0) =
                  (⌊y / (p : ℝ) ^ a⌋₊ : ℝ) * ((a : ℝ) * Real.log (p : ℝ)) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
              have hcongr : ∑ q ∈ Finset.Icc 1 ⌊y / (p : ℝ) ^ a⌋₊, g₂ (p, a, q) =
                  ∑ _ ∈ Finset.Icc 1 ⌊y / (p : ℝ) ^ a⌋₊, g₂ (p, a, 0) :=
                Finset.sum_congr rfl fun _ _ ↦ rfl
              rw [hcongr, hconst]
              have hnn : 0 ≤ (a : ℝ) * Real.log (p : ℝ) :=
                mul_nonneg (Nat.cast_nonneg a) (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))
              exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hnn).trans_eq
                (by ring)
            calc ∑ a ∈ Finset.Icc 2 ⌊y⌋₊,
                    ∑ ab ∈ ({a} : Finset ℕ) ×ˢ Finset.Icc 1 ⌊y / (p : ℝ) ^ a⌋₊, g₂ (p, ab)
                ≤ Real.log (p : ℝ) * y * ∑ a ∈ Finset.Icc 2 ⌊y⌋₊, (a : ℝ) / (p : ℝ) ^ a :=
                  hinner.trans_eq (Finset.mul_sum _ _ _).symm
              _ ≤ Real.log (p : ℝ) * y * (6 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
                  (sum_Icc_two_mul_div_pow_le_six hp_pr.two_le)
                  (mul_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_le)) hy_pos.le)
              _ = y * (Real.log (p : ℝ) * (6 / (p : ℝ) ^ 2)) := by ring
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
                  (by exact_mod_cast (Nat.prime_of_mem_primesLE ((hmem_T₂ p a b).mp hw).1).one_le))
        _ ≤ y * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) * (6 / (p : ℝ) ^ 2) := hT₂_sum
        _ = 6 * y * ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 6 * C₂ * y := by
            linarith [mul_le_mul_of_nonneg_left (hC₂ ⌊y⌋₊) (by positivity : 0 ≤ 6 * y)]
    have hlog_fac : (Real.log y) ^ ((1 : ℝ) / 3) * (Real.log y) ^ ((2 : ℝ) / 3) = Real.log y := by
      rw [← Real.rpow_add hlog_pos]
      norm_num
    have hlg_le : (A_lg.card : ℝ) ≤
        (2 * Real.log 4 * Real.exp 3 * 3 ^ s + 12 * C₂) * y / (Real.log y) ^ ((2 : ℝ) / 3) := by
      have hsum_bd : (A_lg.card : ℝ) * ((1 / 2 : ℝ) * Real.log y) ≤
          Real.log 4 * Real.exp 3 * 3 ^ s * y * (Real.log y) ^ ((1 : ℝ) / 3) + 6 * C₂ * y := by
        linarith
      have h1 : (A_lg.card : ℝ) ≤
          (2 * Real.log 4 * Real.exp 3 * 3 ^ s * y * (Real.log y) ^ ((1 : ℝ) / 3) +
            12 * C₂ * y) / Real.log y := by
        rw [le_div_iff₀ hlog_pos]; linarith
      have h2 : (2 * Real.log 4 * Real.exp 3 * 3 ^ s * y * (Real.log y) ^ ((1 : ℝ) / 3) +
            12 * C₂ * y) / Real.log y ≤
          (2 * Real.log 4 * Real.exp 3 * 3 ^ s + 12 * C₂) * y / (Real.log y) ^ ((2 : ℝ) / 3) := by
        have ht1 : 2 * Real.log 4 * Real.exp 3 * 3 ^ s * y * (Real.log y) ^ ((1 : ℝ) / 3) /
              Real.log y =
            (2 * Real.log 4 * Real.exp 3 * 3 ^ s) * y / (Real.log y) ^ ((2 : ℝ) / 3) := by
          nth_rw 2 [← hlog_fac]
          have h13_ne : (Real.log y) ^ ((1 : ℝ) / 3) ≠ 0 :=
            (Real.rpow_pos_of_pos hlog_pos _).ne'
          field_simp [h13_ne, hrpow23_pos.ne']
        have ht2 : 12 * C₂ * y / Real.log y ≤ 12 * C₂ * y / (Real.log y) ^ ((2 : ℝ) / 3) :=
          div_le_div_of_nonneg_left (by positivity) hrpow23_pos hrpow23_le
        rw [add_div, ht1]
        linarith [show (2 * Real.log 4 * Real.exp 3 * 3 ^ s) * y / (Real.log y) ^ ((2 : ℝ) / 3) +
            12 * C₂ * y / (Real.log y) ^ ((2 : ℝ) / 3) =
            (2 * Real.log 4 * Real.exp 3 * 3 ^ s + 12 * C₂) * y / (Real.log y) ^ ((2 : ℝ) / 3) by
          ring]
      exact h1.trans h2
    have h3s_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    have h3s_le : (3 : ℝ) ^ s ≤ (3 : ℝ) ^ (s + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ s)
    calc ((omegaShell (s + 1) y).card : ℝ)
        = (A_sm.card : ℝ) + (A_lg.card : ℝ) := hcard_split
      _ ≤ 2 * y / (Real.log y) ^ ((2 : ℝ) / 3) +
            (2 * Real.log 4 * Real.exp 3 * 3 ^ s + 12 * C₂) * y / (Real.log y) ^ ((2 : ℝ) / 3) :=
          add_le_add hsm_le hlg_le
      _ = (2 + (2 * Real.log 4 * Real.exp 3 * 3 ^ s + 12 * C₂)) * y /
            (Real.log y) ^ ((2 : ℝ) / 3) := by ring
      _ ≤ C_card * 3 ^ (s + 1) * y / (Real.log y) ^ ((2 : ℝ) / 3) := by
          refine div_le_div_of_nonneg_right ?_ hrpow23_pos.le
          have hcoeff : 2 + (2 * Real.log 4 * Real.exp 3 * 3 ^ s + 12 * C₂) ≤
              C_card * 3 ^ (s + 1) := by
            have hC_ge : 2 + 2 * Real.log 4 * Real.exp 3 + 12 * C₂ ≤ C_card := le_max_right _ _
            have hl4_nn : 0 ≤ 2 * Real.log 4 * Real.exp 3 :=
              mul_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
                (Real.exp_pos 3).le
            have h1 : 2 + (2 * Real.log 4 * Real.exp 3 * 3 ^ s + 12 * C₂) ≤
                (2 + 2 * Real.log 4 * Real.exp 3 + 12 * C₂) * 3 ^ s := by
              nlinarith
            exact h1.trans (mul_le_mul hC_ge h3s_le (by positivity) (by positivity))
          nlinarith

/-- Convergent dyadic pair-energy bound on `omegaShell r x`: there exists `C_T > 0` such that
for all `x ≥ 1` and all `r ∈ ℕ`,
`∑_{v, w ∈ N_Ω(r, x)} 1 / max(v, w)^2 ≤ C_T * 9^r`. -/
theorem sum_omegaShell_pair_max_inv_sq_le :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ x : ℝ, 1 ≤ x → ∀ r : ℕ,
      ∑ v ∈ omegaShell r x, ∑ w ∈ omegaShell r x, ((max v w : ℝ) ^ 2)⁻¹ ≤ C_T * 9 ^ r := by
  obtain ⟨C_card, hC_card_pos, hcard⟩ := card_omegaShell_le_pow_div_log_rpow
  have hsumm : Summable fun n : ℕ ↦ ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
    simpa using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4 / 3)
  set S43 := ∑' n : ℕ, ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹
  have hS43_nn : 0 ≤ S43 := tsum_nonneg fun _ ↦ by positivity
  set C_T := 9 + 16 * C_card ^ 2 * S43
  refine ⟨C_T, by positivity, fun x hx r ↦ ?_⟩
  rcases eq_zero_or_pos r with rfl | hr1
  · rw [omegaShell_zero hx, Finset.sum_singleton, Finset.sum_singleton, pow_zero, mul_one]
    norm_num; dsimp [C_T]; linarith [show 0 ≤ 16 * C_card ^ 2 * S43 by positivity]
  · have h9_ge1 : (1 : ℝ) ≤ (9 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    set M := ⌊x⌋₊
    set K := Nat.log 2 M
    have hprod_eq :
        ∑ v ∈ omegaShell r x, ∑ w ∈ omegaShell r x, ((max v w : ℝ) ^ 2)⁻¹ =
          ∑ p ∈ omegaShell r x ×ˢ omegaShell r x, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ :=
      (Finset.sum_product (omegaShell r x) (omegaShell r x)
        fun p ↦ ((max p.1 p.2 : ℝ) ^ 2)⁻¹).symm
    rw [hprod_eq]
    set Pairs := omegaShell r x ×ˢ omegaShell r x
    set P_sm := Pairs.filter fun p : ℕ × ℕ ↦ max p.1 p.2 < 4
    set P_lg := Pairs.filter fun p : ℕ × ℕ ↦ ¬max p.1 p.2 < 4
    have hsplit : ∑ p ∈ Pairs, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ =
        ∑ p ∈ P_sm, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ + ∑ p ∈ P_lg, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ :=
      (Finset.sum_filter_add_sum_filter_not Pairs (fun p : ℕ × ℕ ↦ max p.1 p.2 < 4) _).symm
    have hsm_le : ∑ p ∈ P_sm, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ ≤ 9 := by
      have hsub_sm : P_sm ⊆ Finset.Icc 1 3 ×ˢ Finset.Icc 1 3 := by
        rintro ⟨v, w⟩ hp
        obtain ⟨hp_pr, hp_lt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hv, hw⟩ := Finset.mem_product.mp hp_pr
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨(mem_omegaShell.mp hv).1, by omega⟩,
           Finset.mem_Icc.mpr ⟨(mem_omegaShell.mp hw).1, by omega⟩⟩
      calc ∑ p ∈ P_sm, ((max p.1 p.2 : ℝ) ^ 2)⁻¹
          ≤ ∑ _ ∈ P_sm, (1 : ℝ) := Finset.sum_le_sum fun ⟨v, w⟩ hp ↦ by
            obtain ⟨hv, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            have h1 : (1 : ℝ) ≤ max (v : ℝ) (w : ℝ) := by
              exact_mod_cast le_trans (mem_omegaShell.mp hv).1 (le_max_left v w)
            exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
        _ = (P_sm.card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub_sm)
        _ = 9 := by norm_num
    have hlg_le : ∑ p ∈ P_lg, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ ≤ 16 * C_card ^ 2 * S43 * 9 ^ r := by
      let bucket : ℕ → Finset (ℕ × ℕ) :=
        fun t ↦ P_lg.filter fun p ↦ Nat.log 2 (max p.1 p.2) = t
      have hcov : P_lg ⊆ (Finset.Icc 2 K).biUnion bucket := by
        rintro ⟨v, w⟩ hp
        obtain ⟨hp_pr, hp_nlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hv, hw⟩ := Finset.mem_product.mp hp_pr
        have h4_le : 4 ≤ max v w := not_lt.mp hp_nlt
        have hlog_ge2 : 2 ≤ Nat.log 2 (max v w) :=
          Nat.le_log_of_pow_le one_lt_two (show 2 ^ 2 ≤ max v w by omega)
        have hmax_le : max v w ≤ M := max_le (Nat.le_floor (mem_omegaShell.mp hv).2.1)
          (Nat.le_floor (mem_omegaShell.mp hw).2.1)
        have hlog_leK : Nat.log 2 (max v w) ≤ K := Nat.log_mono_right hmax_le
        exact Finset.mem_biUnion.mpr ⟨Nat.log 2 (max v w), Finset.mem_Icc.mpr ⟨hlog_ge2, hlog_leK⟩,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hbucket_le : ∀ t ∈ Finset.Icc 2 K,
          ∑ p ∈ bucket t, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ ≤
            16 * C_card ^ 2 * 9 ^ r * (((t + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
        intro t ht
        have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
        set y := (2 : ℝ) ^ (t + 1)
        have hy4 : 4 ≤ y := by
          dsimp [y]
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ (t + 1) := pow_le_pow_right₀ one_le_two (by omega)
        have hsub_b : bucket t ⊆ omegaShell r y ×ˢ omegaShell r y := by
          rintro ⟨v, w⟩ hp
          obtain ⟨hp_lg, hlog_eq⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp_pr, _⟩ := Finset.mem_filter.mp hp_lg
          obtain ⟨hv, hw⟩ := Finset.mem_product.mp hp_pr
          have hlt_pow : max v w < 2 ^ (t + 1) := by
            rw [← hlog_eq]
            exact Nat.lt_pow_succ_log_self one_lt_two (max v w)
          have hv_y : (v : ℝ) ≤ y := by
            dsimp [y]; exact_mod_cast (le_max_left v w).trans hlt_pow.le
          have hw_y : (w : ℝ) ≤ y := by
            dsimp [y]; exact_mod_cast (le_max_right v w).trans hlt_pow.le
          exact Finset.mem_product.mpr
            ⟨mem_omegaShell.mpr ⟨(mem_omegaShell.mp hv).1, hv_y, (mem_omegaShell.mp hv).2.2⟩,
             mem_omegaShell.mpr ⟨(mem_omegaShell.mp hw).1, hw_y, (mem_omegaShell.mp hw).2.2⟩⟩
        have hterm_le : ∀ p ∈ bucket t, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ ≤ ((2 : ℝ) ^ (2 * t))⁻¹ := by
          rintro ⟨v, w⟩ hp
          obtain ⟨hp_lg, hlog_eq⟩ := Finset.mem_filter.mp hp
          have hmax0 : max v w ≠ 0 := by have := not_lt.mp (Finset.mem_filter.mp hp_lg).2; omega
          have hpow_le : 2 ^ t ≤ max v w := by
            rw [← hlog_eq]
            exact Nat.pow_log_le_self 2 hmax0
          have hsq_le : (2 : ℝ) ^ (2 * t) ≤ (max (v : ℝ) (w : ℝ)) ^ 2 := by
            rw [mul_comm, pow_mul]
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpow_le) 2
          exact inv_anti₀ (by positivity) hsq_le
        have hlog_y_ge : ((t + 1 : ℕ) : ℝ) / 2 ≤ Real.log y := by
          dsimp [y]
          rw [Real.log_pow]
          have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith [show (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) by positivity]
        have hrpow_t1 : (1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
            (Real.log y) ^ ((2 : ℝ) / 3) := by
          have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
          have h1 : (((t + 1 : ℕ) : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (Real.log y) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hlog_y_ge (by positivity)
          have hdiv_rpow : (((t + 1 : ℕ) : ℝ) / 2) ^ ((2 : ℝ) / 3) =
              (2 : ℝ) ^ (-(2 : ℝ) / 3) * ((t + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [div_eq_mul_inv, Real.mul_rpow ht1_pos.le (by positivity),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
            congr 1; ring_nf
          have h2_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          exact (mul_le_mul_of_nonneg_right h2_ge (by positivity)).trans (hdiv_rpow ▸ h1)
        have hcard_y := hcard y r hy4
        have hcard_t : ((omegaShell r y).card : ℝ) ≤
            2 * C_card * 3 ^ r * (2 : ℝ) ^ (t + 1) / ((t + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
          have hrp_pos : 0 < (Real.log y) ^ ((2 : ℝ) / 3) :=
            Real.rpow_pos_of_pos (by linarith [show (0 : ℝ) < ((t + 1 : ℕ) : ℝ) by positivity]) _
          have ht1_rp_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by positivity
          calc ((omegaShell r y).card : ℝ)
              ≤ C_card * 3 ^ r * y / (Real.log y) ^ ((2 : ℝ) / 3) := hcard_y
            _ ≤ C_card * 3 ^ r * (2 : ℝ) ^ (t + 1) /
                  ((1 / 2 : ℝ) * ((t + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hrpow_t1
            _ = 2 * C_card * 3 ^ r * (2 : ℝ) ^ (t + 1) / ((t + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
                ring
        have hsq_card : ((omegaShell r y).card : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * t))⁻¹ ≤
            16 * C_card ^ 2 * 9 ^ r * (((t + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
          have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
          have hrp_sq : (((t + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 =
              ((t + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht1_pos.le]
            norm_num
          have hpow_2t : ((2 : ℝ) ^ (t + 1)) ^ 2 * ((2 : ℝ) ^ (2 * t))⁻¹ = 4 := by
            rw [← pow_mul, show (t + 1) * 2 = 2 * t + 2 by ring, pow_add]
            have h2t_ne : (2 : ℝ) ^ (2 * t) ≠ 0 := by positivity
            field_simp [h2t_ne]; norm_num
          calc ((omegaShell r y).card : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * t))⁻¹
              ≤ (2 * C_card * 3 ^ r * (2 : ℝ) ^ (t + 1) /
                  ((t + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * ((2 : ℝ) ^ (2 * t))⁻¹ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_t 2)
                  (by positivity)
            _ = (4 * C_card ^ 2 * 9 ^ r * (((2 : ℝ) ^ (t + 1)) ^ 2 * ((2 : ℝ) ^ (2 * t))⁻¹)) *
                  (((t + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
                rw [div_pow, hrp_sq, (show (9 : ℝ) ^ r = ((3 : ℝ) ^ r) ^ 2 by
                  rw [← pow_mul, mul_comm, pow_mul]; norm_num)]
                ring
            _ = 16 * C_card ^ 2 * 9 ^ r * (((t + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
                rw [hpow_2t]; ring
        calc ∑ p ∈ bucket t, ((max p.1 p.2 : ℝ) ^ 2)⁻¹
            ≤ ∑ _ ∈ bucket t, ((2 : ℝ) ^ (2 * t))⁻¹ := Finset.sum_le_sum hterm_le
          _ = (bucket t).card * ((2 : ℝ) ^ (2 * t))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((omegaShell r y ×ˢ omegaShell r y).card : ℝ) * ((2 : ℝ) ^ (2 * t))⁻¹ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_b))
                (by positivity)
          _ = ((omegaShell r y).card : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * t))⁻¹ := by
              rw [Finset.card_product, Nat.cast_mul, ← sq]
          _ ≤ 16 * C_card ^ 2 * 9 ^ r * (((t + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := hsq_card
      have htsum_bound : ∑ t ∈ Finset.Icc 2 K, (((t + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ ≤ S43 := by
        let g43 : ℕ → ℝ := fun n ↦ ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹
        calc ∑ t ∈ Finset.Icc 2 K, g43 (t + 1)
            = ∑ n ∈ (Finset.Icc 2 K).image (fun t : ℕ ↦ t + 1), g43 n :=
              (Finset.sum_image fun a _ b _ h ↦ Nat.succ_injective h).symm
          _ ≤ S43 := hsumm.sum_le_tsum _ fun n _ ↦ by positivity
      calc ∑ p ∈ P_lg, ((max p.1 p.2 : ℝ) ^ 2)⁻¹
          ≤ ∑ p ∈ (Finset.Icc 2 K).biUnion bucket, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
        _ = ∑ t ∈ Finset.Icc 2 K, ∑ p ∈ bucket t, ((max p.1 p.2 : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ ?_
            refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
            exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
        _ ≤ ∑ t ∈ Finset.Icc 2 K,
              16 * C_card ^ 2 * 9 ^ r * (((t + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ :=
            Finset.sum_le_sum hbucket_le
        _ = 16 * C_card ^ 2 * 9 ^ r *
              ∑ t ∈ Finset.Icc 2 K, (((t + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3))⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 16 * C_card ^ 2 * 9 ^ r * S43 :=
            mul_le_mul_of_nonneg_left htsum_bound (by positivity)
        _ = 16 * C_card ^ 2 * S43 * 9 ^ r := by ring
    linarith [mul_le_mul_of_nonneg_left h9_ge1 (by positivity : (0 : ℝ) ≤ 9)]

end SteinhausMultiplicative

end

end
