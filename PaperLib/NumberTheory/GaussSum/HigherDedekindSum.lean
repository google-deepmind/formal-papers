module

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import PaperLib.NumberTheory.GaussSum.DedekindSum
public import PaperLib.NumberTheory.Kloosterman.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Data.ZMod.FinEquiv

/-!
# Rademacher's $\Phi$-Function, Higher-Dimensional Dedekind Sums, and Zagier's Cotangent Sums

This module develops Rademacher's modular $\Phi$-function on $\mathrm{SL}_2(\mathbb{Z})$,
its integer-valued evaluation via Dedekind reciprocity, the Kloosterman sum bridge for
$\sum_{a \in (\mathbb{Z}/c\mathbb{Z})^\times} e(12\,s(a, c))$, Apostol–Carlitz generalized
Dedekind sums $s_{i,j}(a, c)$ and $s_m(p, q)$, $(n+1)$-dimensional higher Dedekind sums
$s_{m_0,\dots,m_n}(q; p_0,\dots,p_{n-1})$, Zagier's cotangent Dedekind sums
$d(q; p_0,\dots,p_{n-1})$, and the discrete Fourier–cotangent bridge between
$\widetilde{B}_1(k/q)$, $\cot(\pi k / q)$, and $s_{1,\dots,1}$.

## Main declarations

- `GaussSum.rademacherPhi`, `GaussSum.rademacherPhiInt`, `GaussSum.cast_rademacherPhiInt`,
  `GaussSum.exists_intCast_eq_rademacherPhi`, `GaussSum.twelve_mul_dedekindSum_add_eq_int`,
  `GaussSum.sum_units_stdExp_twelve_mul_dedekindSum_eq_kloostermanSum`,
  `GaussSum.sum_coprime_stdExp_twelve_mul_dedekindSum_eq_kloostermanSum`:
  Rademacher's $\Phi$-function on $\mathrm{SL}_2(\mathbb{Z})$, integrality of $\Phi(A)$, and the
  exponential-sum identification with `Int.kloostermanSum 1 1 c`.
- `GaussSum.apostolCarlitzDedekindSum`, `GaussSum.apostolDedekindSum`,
  `GaussSum.apostolCarlitzDedekindSum_eq_zero_of_odd`,
  `GaussSum.apostolCarlitzDedekindSum_swap_of_mul_modEq_one`,
  `GaussSum.apostolDedekindSum_eq_zero_of_even`:
  two-dimensional Apostol–Carlitz generalized Dedekind sums and parity/inversion symmetries.
- `GaussSum.higherDedekindSum`, `GaussSum.higherDedekindSum_eq_zero_of_odd`,
  `GaussSum.higherDedekindSum_update_add_mul`, `GaussSum.higherDedekindSum_neg`,
  `GaussSum.higherDedekindSum_dim_two_eq_apostolCarlitz`, `GaussSum.higherDedekindSum_dim_two_ones`:
  higher-dimensional generalized Dedekind sums, congruence invariance, and odd-weight vanishing.
- `Rat.periodicBernoulli_one_div_eq_sum_cot_mul_stdExp`,
  `Rat.sum_periodicBernoulli_one_mul_stdExp`, `GaussSum.zagierDedekindSum`,
  `GaussSum.zagierDedekindSum_eq_zero_of_odd`,
  `GaussSum.higherDedekindSum_ones_eq_neg_zagierDedekindSum`,
  `GaussSum.zagierDedekindSum_two_eq_neg_four_mul_dedekindSum`,
  `GaussSum.higherDedekindSum_two_ones_three_one`, `GaussSum.zagierDedekindSum_three_one_one`,
  `GaussSum.higherDedekindSum_two_ones_three_one_ne_literal_zagier`:
  discrete Fourier expansion of $\widetilde{B}_1(k/q)$, Zagier's cotangent sums, exact
  cotangent-to-Dedekind identity, and concrete witnesses.
-/

@[expose] public section

open Finset

namespace GaussSum

/-! ### 1. Rademacher's $\Phi$-function, integrality, and Kloosterman sums -/

section RademacherPhi

/-- Rademacher's modular function $\Phi : \mathrm{SL}_2(\mathbb{Z}) \to \mathbb{Q}$, given by
$b / d$ when $c = 0$ and $\frac{a + d}{c} - 12\,\mathrm{sign}(c)\,s(d, |c|)$ when $c \ne 0$. -/
noncomputable def rademacherPhi (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℚ :=
  if A.val 1 0 = 0 then (A.val 0 1 : ℚ) / (A.val 1 1 : ℚ)
  else ((A.val 0 0 : ℚ) + (A.val 1 1 : ℚ)) / (A.val 1 0 : ℚ) -
    12 * ((A.val 1 0).sign : ℚ) * TauCeti.dedekindSum (A.val 1 1) ((A.val 1 0).natAbs : ℤ)

/-- Definitional unfolding of `GaussSum.rademacherPhi`. -/
theorem rademacherPhi_def (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    rademacherPhi A =
      if A.val 1 0 = 0 then (A.val 0 1 : ℚ) / (A.val 1 1 : ℚ)
      else ((A.val 0 0 : ℚ) + (A.val 1 1 : ℚ)) / (A.val 1 0 : ℚ) -
        12 * ((A.val 1 0).sign : ℚ) *
          TauCeti.dedekindSum (A.val 1 1) ((A.val 1 0).natAbs : ℤ) := rfl

/-- Evaluation of `GaussSum.rademacherPhi` on upper-triangular matrices ($c = 0$). -/
@[simp, grind =]
theorem rademacherPhi_of_eq_zero {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hc : A.val 1 0 = 0) :
    rademacherPhi A = (A.val 0 1 : ℚ) / (A.val 1 1 : ℚ) := by
  simp [rademacherPhi_def, hc]

/-- Evaluation of `GaussSum.rademacherPhi` when $c \ne 0$. -/
theorem rademacherPhi_of_ne_zero {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hc : A.val 1 0 ≠ 0) :
    rademacherPhi A = ((A.val 0 0 : ℚ) + (A.val 1 1 : ℚ)) / (A.val 1 0 : ℚ) -
      12 * ((A.val 1 0).sign : ℚ) * TauCeti.dedekindSum (A.val 1 1) ((A.val 1 0).natAbs : ℤ) := by
  simp [rademacherPhi_def, hc]

/-- Evaluation of `GaussSum.rademacherPhi` when $c > 0$. -/
theorem rademacherPhi_of_pos {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hc : 0 < A.val 1 0) :
    rademacherPhi A = ((A.val 0 0 : ℚ) + (A.val 1 1 : ℚ)) / (A.val 1 0 : ℚ) -
      12 * TauCeti.dedekindSum (A.val 1 1) (A.val 1 0) := by
  rw [rademacherPhi_of_ne_zero hc.ne', Int.sign_eq_one_of_pos hc, Int.cast_one, mul_one,
    Int.natAbs_of_nonneg hc.le]

private lemma sl_det_eq_one (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact A.property

private lemma sl_mul_modEq_one_natAbs (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    A.val 0 0 * A.val 1 1 ≡ 1 [ZMOD ((A.val 1 0).natAbs : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-(A.val 0 1) * (A.val 1 0).sign, ?_⟩
  linear_combination -(sl_det_eq_one A) + A.val 0 1 * Int.sign_mul_natAbs (A.val 1 0)

private lemma dedekindSum_sl_right_eq_left (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    TauCeti.dedekindSum (A.val 1 1) ((A.val 1 0).natAbs : ℤ) =
      TauCeti.dedekindSum (A.val 0 0) ((A.val 1 0).natAbs : ℤ) :=
  (TauCeti.dedekindSum_eq_of_mul_modEq_one (sl_mul_modEq_one_natAbs A)).symm

/-- Evaluation of `GaussSum.rademacherPhi` when $c \ne 0$, written with the upper-left entry
$s(a, |c|)$ via $s(d, |c|) = s(a, |c|)$. -/
theorem rademacherPhi_of_ne_zero_left {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hc : A.val 1 0 ≠ 0) :
    rademacherPhi A = ((A.val 0 0 : ℚ) + (A.val 1 1 : ℚ)) / (A.val 1 0 : ℚ) -
      12 * ((A.val 1 0).sign : ℚ) * TauCeti.dedekindSum (A.val 0 0) ((A.val 1 0).natAbs : ℤ) := by
  rw [rademacherPhi_of_ne_zero hc, dedekindSum_sl_right_eq_left]

/-- Evaluation of `GaussSum.rademacherPhi` when $c > 0$, written with $s(a, c)$. -/
theorem rademacherPhi_of_pos_left {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hc : 0 < A.val 1 0) :
    rademacherPhi A = ((A.val 0 0 : ℚ) + (A.val 1 1 : ℚ)) / (A.val 1 0 : ℚ) -
      12 * TauCeti.dedekindSum (A.val 0 0) (A.val 1 0) := by
  rw [rademacherPhi_of_ne_zero_left hc.ne', Int.sign_eq_one_of_pos hc, Int.cast_one, mul_one,
    Int.natAbs_of_nonneg hc.le]

/-- Projective invariance $\Phi(-A) = \Phi(A)$ on $\mathrm{SL}_2(\mathbb{Z})$. -/
@[simp, grind =]
theorem rademacherPhi_neg (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    rademacherPhi (-A) = rademacherPhi A := by
  have h : (-A).val 0 0 = -A.val 0 0 ∧ (-A).val 0 1 = -A.val 0 1 ∧
      (-A).val 1 0 = -A.val 1 0 ∧ (-A).val 1 1 = -A.val 1 1 := ⟨rfl, rfl, rfl, rfl⟩
  by_cases hc0 : A.val 1 0 = 0
  · rw [rademacherPhi_of_eq_zero (by rw [h.2.2.1, hc0, neg_zero]),
      rademacherPhi_of_eq_zero hc0, h.2.1, h.2.2.2]; push_cast; ring
  · rw [rademacherPhi_of_ne_zero (by rw [h.2.2.1]; exact neg_ne_zero.mpr hc0),
      rademacherPhi_of_ne_zero hc0, h.1, h.2.2.1, h.2.2.2,
      Int.natAbs_neg, TauCeti.dedekindSum_neg, Int.sign_neg]; push_cast; ring

private lemma twelve_mul_mul_dedekindSum_eq_add_add_mul_int (c : ℕ) (hc : 0 < c) :
    ∀ a d : ℤ, a * d ≡ 1 [ZMOD (c : ℤ)] →
      ∃ m : ℤ, 12 * (c : ℚ) * TauCeti.dedekindSum a (c : ℤ) =
        (a : ℚ) + (d : ℚ) + (m : ℚ) * (c : ℚ) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro a d had
    rcases Nat.eq_or_lt_of_le hc with rfl | hc2
    · exact ⟨-(a + d), by simp⟩
    · have hc_pos : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr hc
      let r : ℤ := a % (c : ℤ)
      let q₁ : ℤ := a / (c : ℤ)
      have ha_decomp : a = r + q₁ * (c : ℤ) := by
        linarith [Int.mul_ediv_add_emod a (c : ℤ)]
      have hr_nn : 0 ≤ r := Int.emod_nonneg a hc_pos.ne'
      have hr_lt : r < (c : ℤ) := Int.emod_lt_of_pos a hc_pos
      have hr_ne0 : r ≠ 0 := by
        intro hr0
        have ha_dvd : (c : ℤ) ∣ a := Int.dvd_of_emod_eq_zero hr0
        obtain ⟨t, ht⟩ := had.symm.dvd
        have hdiv : a = (c : ℤ) * (a / (c : ℤ)) := (Int.mul_ediv_cancel' ha_dvd).symm
        have h1 : (c : ℤ) ∣ 1 := ⟨(a / (c : ℤ)) * d - t, by linear_combination -ht + d * hdiv⟩
        have hle : (c : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
        omega
      let a₀ : ℕ := r.toNat
      have ha₀_eq : (a₀ : ℤ) = r := Int.toNat_of_nonneg hr_nn
      have ha₀_pos : 0 < a₀ := by omega
      have ha₀_lt : a₀ < c := by omega
      have had₀ : (a₀ : ℤ) * d ≡ 1 [ZMOD (c : ℤ)] := by
        rw [ha₀_eq]; exact (Int.ModEq.mul_right d (Int.mod_modEq a (c : ℤ))).trans had
      obtain ⟨b, hb⟩ := had₀.symm.dvd
      have hbez : (a₀ : ℤ) * d - b * (c : ℤ) = 1 := by linarith
      have hcop : Nat.Coprime a₀ c :=
        Int.isCoprime_iff_nat_coprime.mp (⟨d, -b, by linarith⟩ : IsCoprime (a₀ : ℤ) (c : ℤ))
      have hca₀ : (c : ℤ) * (-b) ≡ 1 [ZMOD (a₀ : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨d, by linarith⟩
      obtain ⟨m₀, hm₀⟩ := ih a₀ ha₀_lt ha₀_pos (c : ℤ) (-b) hca₀
      have hrec := dedekindSum_reciprocity_nat a₀ c ha₀_pos hc hcop
      have ha₀Q : (a₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha₀_pos.ne'
      have hbezQ : (a₀ : ℚ) * (d : ℚ) - (b : ℚ) * (c : ℚ) = 1 := by exact_mod_cast hbez
      have hm₀c : 12 * (a₀ : ℚ) * (c : ℚ) * TauCeti.dedekindSum (c : ℤ) (a₀ : ℤ) =
          (c : ℚ) ^ 2 - (b : ℚ) * (c : ℚ) + (m₀ : ℚ) * (a₀ : ℚ) * (c : ℚ) := by
        have hm₀' : 12 * (a₀ : ℚ) * TauCeti.dedekindSum (c : ℤ) (a₀ : ℤ) =
            (c : ℚ) - (b : ℚ) + (m₀ : ℚ) * (a₀ : ℚ) := by push_cast at hm₀; linarith
        linear_combination (c : ℚ) * hm₀'
      have hclear : 12 * (a₀ : ℚ) * (c : ℚ) * TauCeti.dedekindSum (a₀ : ℤ) (c : ℤ) =
          (a₀ : ℚ) * ((a₀ : ℚ) + (d : ℚ) - (3 + (m₀ : ℚ)) * (c : ℚ)) := by
        linear_combination hrec - hm₀c - hbezQ
      have ha₀_step : 12 * (c : ℚ) * TauCeti.dedekindSum (a₀ : ℤ) (c : ℤ) =
          (a₀ : ℚ) + (d : ℚ) - (3 + (m₀ : ℚ)) * (c : ℚ) :=
        mul_left_cancel₀ ha₀Q (by linear_combination hclear)
      have ha_eq : a = (a₀ : ℤ) + q₁ * (c : ℤ) := by rw [ha₀_eq]; exact ha_decomp
      have hs_eq : TauCeti.dedekindSum a (c : ℤ) = TauCeti.dedekindSum (a₀ : ℤ) (c : ℤ) := by
        rw [ha_eq, TauCeti.dedekindSum_add_mul_self]
      have haQ : (a : ℚ) = (a₀ : ℚ) + (q₁ : ℚ) * (c : ℚ) := by exact_mod_cast ha_eq
      exact ⟨-(q₁ + 3 + m₀), by rw [hs_eq, ha₀_step, haQ]; push_cast; ring⟩

/-- **Rademacher integrality**: for $c > 0$ and $a d \equiv 1 \pmod c$,
$12\,s(a, c) + \bigl(-(a + d) / c\bigr) \in \mathbb{Z}$. -/
theorem twelve_mul_dedekindSum_add_eq_int {c : ℕ} (hc : 0 < c) {a d : ℤ}
    (had : a * d ≡ 1 [ZMOD (c : ℤ)]) :
    ∃ m : ℤ, 12 * TauCeti.dedekindSum a (c : ℤ) + (-(((a : ℚ) + (d : ℚ)) / (c : ℚ))) =
      (m : ℚ) := by
  obtain ⟨m, hm⟩ := twelve_mul_mul_dedekindSum_eq_add_add_mul_int c hc a d had
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  exact ⟨m, by field_simp; linear_combination hm⟩

/-- Multiplicative additive decomposition $12\,s(a, c) = \frac{a + d}{c} + m$ for $m \in \mathbb{Z}$
when $c > 0$ and $a d \equiv 1 \pmod c$. -/
theorem exists_intCast_eq_twelve_mul_dedekindSum_sub_div {c : ℕ} (hc : 0 < c) {a d : ℤ}
    (had : a * d ≡ 1 [ZMOD (c : ℤ)]) :
    ∃ m : ℤ, 12 * TauCeti.dedekindSum a (c : ℤ) = ((a : ℚ) + (d : ℚ)) / (c : ℚ) + (m : ℚ) := by
  obtain ⟨m, hm⟩ := twelve_mul_dedekindSum_add_eq_int hc had
  exact ⟨m, by linarith⟩

/-- For every $A \in \mathrm{SL}_2(\mathbb{Z})$, Rademacher's $\Phi(A)$ is an integer. -/
theorem exists_intCast_eq_rademacherPhi (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ m : ℤ, (m : ℚ) = rademacherPhi A := by
  by_cases hc0 : A.val 1 0 = 0
  · have hdet : A.val 0 0 * A.val 1 1 = 1 := by
      have := sl_det_eq_one A; rw [hc0, mul_zero, sub_zero] at this; exact this
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact ⟨A.val 0 1, by rw [rademacherPhi_of_eq_zero hc0, hd]; simp⟩
    · exact ⟨-(A.val 0 1), by rw [rademacherPhi_of_eq_zero hc0, hd]; simp [div_neg]⟩
  · have hpos : 0 < (A.val 1 0).natAbs := Int.natAbs_pos.mpr hc0
    obtain ⟨m, hm⟩ := twelve_mul_dedekindSum_add_eq_int hpos (sl_mul_modEq_one_natAbs A)
    have hsign_sq : ((A.val 1 0).sign : ℚ) ^ 2 = 1 := by
      rcases lt_or_gt_of_ne hc0 with hlt | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt]; norm_num
      · rw [Int.sign_eq_one_of_pos hgt]; norm_num
    have hsign_inv : ((A.val 1 0).sign : ℚ)⁻¹ = ((A.val 1 0).sign : ℚ) :=
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hsign_sq)
    have hc_eq : (A.val 1 0 : ℚ) = ((A.val 1 0).sign : ℚ) * ((A.val 1 0).natAbs : ℚ) := by
      have h := congrArg (Int.cast : ℤ → ℚ) (Int.sign_mul_natAbs (A.val 1 0)).symm
      simpa only [Int.cast_mul, Int.cast_natCast] using h
    have h_div : ((A.val 0 0 : ℚ) + (A.val 1 1 : ℚ)) / (A.val 1 0 : ℚ) =
        ((A.val 1 0).sign : ℚ) *
          (((A.val 0 0 : ℚ) + (A.val 1 1 : ℚ)) / ((A.val 1 0).natAbs : ℚ)) := by
      rw [hc_eq, mul_comm, ← div_div, div_eq_mul_inv, hsign_inv, mul_comm]
    refine ⟨-((A.val 1 0).sign * m), ?_⟩
    rw [rademacherPhi_of_ne_zero_left hc0, h_div, Int.cast_neg, Int.cast_mul]
    linear_combination ((A.val 1 0).sign : ℚ) * hm

/-- Integer-valued Rademacher $\Phi$-function $\Phi_{\mathbb{Z}} : \mathrm{SL}_2(\mathbb{Z}) \to
\mathbb{Z}$. -/
noncomputable def rademacherPhiInt (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℤ :=
  (rademacherPhi A).num

/-- Definitional unfolding of `GaussSum.rademacherPhiInt`. -/
theorem rademacherPhiInt_def (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    rademacherPhiInt A = (rademacherPhi A).num := rfl

/-- Coercing `GaussSum.rademacherPhiInt A` to $\mathbb{Q}$ recovers `GaussSum.rademacherPhi A`. -/
@[simp, norm_cast]
theorem cast_rademacherPhiInt (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (rademacherPhiInt A : ℚ) = rademacherPhi A := by
  obtain ⟨m, hm⟩ := exists_intCast_eq_rademacherPhi A
  rw [rademacherPhiInt_def, ← hm, Rat.num_intCast]

/-- Projective invariance $\Phi_{\mathbb{Z}}(-A) = \Phi_{\mathbb{Z}}(A)$. -/
@[simp, grind =]
theorem rademacherPhiInt_neg (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    rademacherPhiInt (-A) = rademacherPhiInt A := by
  apply Int.cast_injective (α := ℚ)
  rw [cast_rademacherPhiInt, cast_rademacherPhiInt, rademacherPhi_neg]

/-- Evaluation of `GaussSum.rademacherPhiInt` on parabolic shear matrices
$\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix}$. -/
theorem rademacherPhiInt_shear (b : ℤ) :
    rademacherPhiInt ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => b
      | 1, 0 => 0
      | 1, 1 => 1, by simp [Matrix.det_fin_two]⟩ = b := by
  let A : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => b | 1, 0 => 0 | 1, 1 => 1, by simp [Matrix.det_fin_two]⟩
  exact Int.cast_injective (α := ℚ) <| (cast_rademacherPhiInt A).trans <| by
    rw [rademacherPhi_of_eq_zero (by rfl)]; simp [A]

/-- Non-trivial witnesses at $c = 3$ and $c = -3$ verifying $\Phi_{\mathbb{Z}}$ on
$\begin{pmatrix} 1 & 1 \\ 3 & 4 \end{pmatrix}$ and
$\begin{pmatrix} 1 & 1 \\ -3 & -2 \end{pmatrix}$ (confirming the $\mathrm{sign}(c)$ convention). -/
theorem rademacherPhiInt_sl_three_witness :
    rademacherPhiInt ⟨Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 3 | 1, 1 => 4,
      by decide⟩ = 1 ∧
    rademacherPhiInt ⟨Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -3 | 1, 1 => -2,
      by decide⟩ = 1 := by
  let A₁ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 3 | 1, 1 => 4, by decide⟩
  let A₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -3 | 1, 1 => -2, by decide⟩
  refine ⟨Int.cast_injective (α := ℚ) <| (cast_rademacherPhiInt A₁).trans ?_,
    Int.cast_injective (α := ℚ) <| (cast_rademacherPhiInt A₂).trans ?_⟩
  · rw [rademacherPhi_of_pos (by decide)]
    have h4 : TauCeti.dedekindSum 4 3 = TauCeti.dedekindSum 1 3 := by
      rw [show (4 : ℤ) = 1 + 1 * 3 by ring, TauCeti.dedekindSum_add_mul_self]
    norm_num [A₁, h4, dedekindSum_one_three]
  · rw [rademacherPhi_of_ne_zero (by decide)]
    have h2 : TauCeti.dedekindSum 2 3 = -TauCeti.dedekindSum 1 3 := by
      rw [show (2 : ℤ) = -1 + 1 * 3 by ring, TauCeti.dedekindSum_add_mul_self,
        TauCeti.dedekindSum_neg]
    have hsign : Int.sign (-3) = -1 := by decide
    norm_num [A₂, h2, hsign, dedekindSum_one_three]

/-- **Kloosterman bridge (unit group form)**: for every $c \ge 1$,
$\sum_{\alpha \in (\mathbb{Z}/c\mathbb{Z})^\times} e(12\,s(\mathrm{val}(\alpha), c)) =
S(1, 1; c)$. -/
theorem sum_units_stdExp_twelve_mul_dedekindSum_eq_kloostermanSum (c : ℕ) [NeZero c] :
    ∑ α : (ZMod c)ˣ,
        CircleMethod.stdExp (12 * (TauCeti.dedekindSum ((α : ZMod c).val : ℤ) (c : ℤ) : ℝ)) =
      Int.kloostermanSum 1 1 c := by
  rw [Int.kloostermanSum_eq_sum]
  refine Fintype.sum_congr _ _ fun α ↦ ?_
  have hc : 0 < c := NeZero.pos c
  have hinv : ((α : ZMod c).val : ℤ) * (((α⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) ≡
      1 [ZMOD (c : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Int.cast_one]
  obtain ⟨m, hm⟩ := exists_intCast_eq_twelve_mul_dedekindSum_sub_div hc hinv
  have hR : 12 * (TauCeti.dedekindSum ((α : ZMod c).val : ℤ) (c : ℤ) : ℝ) =
      ((((α : ZMod c).val : ℤ) + (((α⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℤ) : ℝ) / (c : ℝ) +
        (m : ℝ) := by
    have h1 := congrArg (Rat.cast : ℚ → ℝ) hm; push_cast at h1 ⊢; exact h1
  rw [hR, CircleMethod.stdExp_add_intCast, ← ZMod.stdExpChar_intCast c]
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one, one_mul]

/-- **Kloosterman bridge (`AddChar` form)**: for every $c \ge 1$,
$\sum_{\alpha \in (\mathbb{Z}/c\mathbb{Z})^\times} e(12\,s(\mathrm{val}(\alpha), c)) =
K(\psi_{\mathrm{std}}; 1, 1)$. -/
theorem sum_units_stdExp_twelve_mul_dedekindSum_eq_addChar_kloostermanSum (c : ℕ) [NeZero c] :
    ∑ α : (ZMod c)ˣ,
        CircleMethod.stdExp (12 * (TauCeti.dedekindSum ((α : ZMod c).val : ℤ) (c : ℤ) : ℝ)) =
      AddChar.kloostermanSum ZMod.stdAddChar (1 : ZMod c) 1 := by
  rw [sum_units_stdExp_twelve_mul_dedekindSum_eq_kloostermanSum,
    ← ZMod.kloostermanSum_stdAddChar_eq_intKloostermanSum c 1 1]
  simp only [Int.cast_one]

/-- **Kloosterman bridge (coprime range form)**: for every $c > 0$,
$\sum_{0 \le p < c,\,\gcd(p,c)=1} e(12\,s(p, c)) = S(1, 1; c)$. -/
theorem sum_coprime_stdExp_twelve_mul_dedekindSum_eq_kloostermanSum {c : ℕ} (hc : 0 < c) :
    ∑ p ∈ (Finset.range c).filter (fun p ↦ p.Coprime c),
        CircleMethod.stdExp (12 * (TauCeti.dedekindSum (p : ℤ) (c : ℤ) : ℝ)) =
      Int.kloostermanSum 1 1 c := by
  have : NeZero c := ⟨hc.ne'⟩
  rw [← sum_units_stdExp_twelve_mul_dedekindSum_eq_kloostermanSum c]
  symm
  refine Finset.sum_nbij (fun α : (ZMod c)ˣ ↦ (α : ZMod c).val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro α _
    rw [mem_filter, mem_range]
    exact ⟨ZMod.val_lt _,
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact α.isUnit)⟩
  · intro _ _ _ _ h; exact Units.ext (ZMod.val_injective c h)
  · intro p hp
    rw [mem_coe, mem_filter, mem_range] at hp
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p c).mpr hp.2
    exact ⟨u, mem_coe.mpr (mem_univ _),
      by dsimp only; rw [hu, ZMod.val_natCast, Nat.mod_eq_of_lt hp.1]⟩

end RademacherPhi

/-! ### 2. Apostol–Carlitz and higher-dimensional generalized Dedekind sums -/

section ApostolAndHigherDedekind

/-- Two-dimensional Apostol–Carlitz generalized Dedekind sum
$s_{i, j}(a, c) := \sum_{k=0}^{|c|-1} \widetilde{B}_i(k / |c|)\,\widetilde{B}_j(a k / |c|)$
in $\mathbb{Q}$. -/
noncomputable def apostolCarlitzDedekindSum (i j : ℕ) (a c : ℤ) : ℚ :=
  ∑ k ∈ range c.natAbs,
    Rat.periodicBernoulli i ((k : ℚ) / (c.natAbs : ℚ)) *
      Rat.periodicBernoulli j ((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ))

/-- Definitional unfolding of `GaussSum.apostolCarlitzDedekindSum`. -/
theorem apostolCarlitzDedekindSum_def (i j : ℕ) (a c : ℤ) :
    apostolCarlitzDedekindSum i j a c =
      ∑ k ∈ range c.natAbs,
        Rat.periodicBernoulli i ((k : ℚ) / (c.natAbs : ℚ)) *
          Rat.periodicBernoulli j ((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ)) := rfl

/-- At weight $(1, 1)$, `GaussSum.apostolCarlitzDedekindSum` agrees with `TauCeti.dedekindSum`
at modulus $|c|$. -/
@[simp, grind =]
theorem apostolCarlitzDedekindSum_one_one (a c : ℤ) :
    apostolCarlitzDedekindSum 1 1 a c = TauCeti.dedekindSum a (c.natAbs : ℤ) := by
  rw [apostolCarlitzDedekindSum_def, TauCeti.dedekindSum_def]
  set n : ℕ := c.natAbs
  rcases eq_or_ne n 0 with hn0 | hn0
  · simp [hn0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hrange : range n = insert 0 (Finset.Ioo 0 n) := by
    ext k; simp only [mem_range, mem_insert, mem_Ioo]; omega
  rw [hrange, sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_div, Rat.periodicBernoulli_one_of_fract_eq_zero Int.fract_zero,
    zero_mul, zero_add]
  have hterm : ∀ k ∈ Finset.Ioo 0 n,
      Rat.periodicBernoulli 1 ((k : ℚ) / (n : ℚ)) *
          Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (n : ℚ)) =
        ((k : ℚ) / (n : ℚ)) * Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (n : ℚ)) -
          (1 / 2 : ℚ) * Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (n : ℚ)) := by
    intro k hk
    rcases mem_Ioo.mp hk with ⟨hk0, hkn⟩
    have hfr : Int.fract ((k : ℚ) / (n : ℚ)) = (k : ℚ) / (n : ℚ) :=
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by positivity)).mpr (mod_cast hkn)⟩
    have hfr_ne : Int.fract ((k : ℚ) / (n : ℚ)) ≠ 0 := by rw [hfr]; positivity
    rw [Rat.periodicBernoulli_one, ite_eq_right hfr_ne, hfr]; ring
  rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum]
  have hsum0 : ∑ k ∈ Finset.Ioo 0 n, Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (n : ℚ)) = 0 := by
    have hneg : ∑ k ∈ Finset.Ioo 0 n, Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (n : ℚ)) =
        -(∑ k ∈ Finset.Ioo 0 n, Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (n : ℚ))) := by
      rw [← sum_neg_distrib]
      refine sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Ioo] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [mem_coe, mem_Ioo] at hk₁ hk₂; dsimp only at h; omega
      · intro k hk; rw [mem_coe, mem_Ioo] at hk
        exact ⟨n - k, mem_coe.mpr (mem_Ioo.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro k hk
        rw [mem_Ioo] at hk
        have harg : (a : ℚ) * ((n - k : ℕ) : ℚ) / (n : ℚ) =
            -((a : ℚ) * (k : ℚ) / (n : ℚ)) + (a : ℚ) := by
          rw [Nat.cast_sub hk.2.le]; field_simp; ring
        rw [harg, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_neg]; ring
    linarith
  rw [hsum0, mul_zero, sub_zero]
  refine sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_Ioo] at hk ⊢; exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  · intro _ _ _ _ h; exact Int.ofNat.inj h
  · intro r hr
    rw [mem_coe, mem_Ioo] at hr
    exact ⟨r.toNat, mem_coe.mpr (mem_Ioo.mpr (by omega)), Int.toNat_of_nonneg hr.1.le⟩
  · intro k _
    simp only [Int.cast_natCast, Rat.periodicBernoulli_one, Int.cast_mul]

/-- At modulus $c = 0$, `GaussSum.apostolCarlitzDedekindSum` vanishes. -/
@[simp, grind =]
theorem apostolCarlitzDedekindSum_zero_right (i j : ℕ) (a : ℤ) :
    apostolCarlitzDedekindSum i j a 0 = 0 := by
  simp [apostolCarlitzDedekindSum_def]

/-- Evenness of `GaussSum.apostolCarlitzDedekindSum` in the modulus:
$s_{i, j}(a, -c) = s_{i, j}(a, c)$. -/
@[simp, grind =]
theorem apostolCarlitzDedekindSum_neg_right (i j : ℕ) (a c : ℤ) :
    apostolCarlitzDedekindSum i j a (-c) = apostolCarlitzDedekindSum i j a c := by
  simp [apostolCarlitzDedekindSum_def]

/-- Sign reflection in the numerator: $s_{i, j}(-a, c) = (-1)^j s_{i, j}(a, c)$. -/
@[simp, grind =]
theorem apostolCarlitzDedekindSum_neg_left (i j : ℕ) (a c : ℤ) :
    apostolCarlitzDedekindSum i j (-a) c = (-1) ^ j * apostolCarlitzDedekindSum i j a c := by
  rw [apostolCarlitzDedekindSum_def, apostolCarlitzDedekindSum_def, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hneg : ((-a : ℤ) : ℚ) * (k : ℚ) / (c.natAbs : ℚ) =
      -((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ)) := by push_cast; ring
  rw [hneg, Rat.periodicBernoulli_neg]
  ring

private lemma rat_periodicBernoulli_mul_add_mul_div {r : ℕ} (k : ℕ) (a m c : ℤ) :
    Rat.periodicBernoulli r (((a + m * c : ℤ) : ℚ) * (k : ℚ) / (c.natAbs : ℚ)) =
      Rat.periodicBernoulli r ((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ)) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hcQ : (c.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hc0)
  rcases Int.natAbs_eq c with hc | hc
  · have hc' : (c : ℚ) = (c.natAbs : ℚ) := by simpa using congrArg (Int.cast : ℤ → ℚ) hc
    have hshift : ((a + m * c : ℤ) : ℚ) * (k : ℚ) / (c.natAbs : ℚ) =
        (a : ℚ) * (k : ℚ) / (c.natAbs : ℚ) + ((m * (k : ℤ) : ℤ) : ℚ) := by
      push_cast; rw [hc']; field_simp
    rw [hshift, Rat.periodicBernoulli_add_intCast]
  · have hc' : (c : ℚ) = -(c.natAbs : ℚ) := by simpa using congrArg (Int.cast : ℤ → ℚ) hc
    have hshift : ((a + m * c : ℤ) : ℚ) * (k : ℚ) / (c.natAbs : ℚ) =
        (a : ℚ) * (k : ℚ) / (c.natAbs : ℚ) + ((-m * (k : ℤ) : ℤ) : ℚ) := by
      push_cast; rw [hc']; field_simp
    rw [hshift, Rat.periodicBernoulli_add_intCast]

/-- Periodicity of `GaussSum.apostolCarlitzDedekindSum` modulo $c$:
$s_{i, j}(a + m c, c) = s_{i, j}(a, c)$. -/
@[simp, grind =]
theorem apostolCarlitzDedekindSum_add_mul (i j : ℕ) (a m c : ℤ) :
    apostolCarlitzDedekindSum i j (a + m * c) c = apostolCarlitzDedekindSum i j a c := by
  rw [apostolCarlitzDedekindSum_def, apostolCarlitzDedekindSum_def]
  exact sum_congr rfl fun k _ ↦ by rw [rat_periodicBernoulli_mul_add_mul_div]

/-- Congruence invariance of `GaussSum.apostolCarlitzDedekindSum`:
$a_1 \equiv a_2 \pmod c \implies s_{i, j}(a_1, c) = s_{i, j}(a_2, c)$. -/
theorem apostolCarlitzDedekindSum_congr {i j : ℕ} {a₁ a₂ c : ℤ} (h : a₁ ≡ a₂ [ZMOD c]) :
    apostolCarlitzDedekindSum i j a₁ c = apostolCarlitzDedekindSum i j a₂ c := by
  obtain ⟨m, hm⟩ := h.symm.dvd
  have ha : a₁ = a₂ + m * c := by linarith
  rw [ha, apostolCarlitzDedekindSum_add_mul]

/-- Odd-weight vanishing of Apostol–Carlitz sums: if $i + j$ is odd, then $s_{i, j}(a, c) = 0$. -/
theorem apostolCarlitzDedekindSum_eq_zero_of_odd {i j : ℕ} (hij : Odd (i + j)) (a c : ℤ) :
    apostolCarlitzDedekindSum i j a c = 0 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
  have hcQ : (c.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hneg : apostolCarlitzDedekindSum i j a c =
      (-1) ^ (i + j) * apostolCarlitzDedekindSum i j a c := by
    rw [apostolCarlitzDedekindSum_def, mul_sum]
    let invK : ℕ → ℕ := fun k ↦ if k = 0 then 0 else c.natAbs - k
    refine sum_nbij invK ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk ⊢; dsimp only [invK]; split_ifs <;> omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [mem_coe, mem_range] at hk₁ hk₂; dsimp only [invK] at h; split_ifs at h <;> omega
    · intro k hk
      rw [mem_coe, mem_range] at hk
      exact ⟨invK k, mem_coe.mpr (mem_range.mpr (by dsimp only [invK]; split_ifs <;> omega)),
        by dsimp only [invK]; split_ifs <;> omega⟩
    · intro k hk
      rw [mem_range] at hk; dsimp only [invK]
      split_ifs with hk0
      · subst hk0
        have hi0 : Rat.periodicBernoulli i 0 = (-1) ^ i * Rat.periodicBernoulli i 0 := by
          simpa using Rat.periodicBernoulli_neg i 0
        have hj0 : Rat.periodicBernoulli j 0 = (-1) ^ j * Rat.periodicBernoulli j 0 := by
          simpa using Rat.periodicBernoulli_neg j 0
        simp only [Nat.cast_zero, zero_div, mul_zero]
        conv_lhs => rw [hi0, hj0]
        rw [pow_add]; ring
      · have hcast : ((c.natAbs - k : ℕ) : ℚ) = (c.natAbs : ℚ) - (k : ℚ) := Nat.cast_sub hk.le
        have h1 : ((c.natAbs - k : ℕ) : ℚ) / (c.natAbs : ℚ) =
            -((k : ℚ) / (c.natAbs : ℚ)) + ((1 : ℤ) : ℚ) := by rw [hcast]; field_simp; ring
        have h2 : (a : ℚ) * ((c.natAbs - k : ℕ) : ℚ) / (c.natAbs : ℚ) =
            -((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ)) + (a : ℚ) := by rw [hcast]; field_simp; ring
        rw [h1, h2, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_add_intCast,
          Rat.periodicBernoulli_neg, Rat.periodicBernoulli_neg, pow_add]
        have hi2 : ((-1 : ℚ) ^ i) ^ 2 = 1 := by rw [← pow_mul, Even.neg_one_pow ⟨i, by ring⟩]
        have hj2 : ((-1 : ℚ) ^ j) ^ 2 = 1 := by rw [← pow_mul, Even.neg_one_pow ⟨j, by ring⟩]
        linear_combination -Rat.periodicBernoulli i ((k : ℚ) / (c.natAbs : ℚ)) *
          Rat.periodicBernoulli j ((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ)) *
            (((-1 : ℚ) ^ j) ^ 2 * hi2 + hj2)
  rw [hij.neg_one_pow, neg_one_mul] at hneg; linarith

/-- Modular-inverse weight-swap symmetry for Apostol–Carlitz Dedekind sums: for every
$c \in \mathbb{N}$ and all $a, d \in \mathbb{Z}$ with $a d \equiv 1 \pmod c$,
$s_{i, j}(a, c) = s_{j, i}(d, c)$. -/
theorem apostolCarlitzDedekindSum_swap_of_mul_modEq_one {i j c : ℕ} {a d : ℤ}
    (had : a * d ≡ 1 [ZMOD (c : ℤ)]) :
    apostolCarlitzDedekindSum i j a (c : ℤ) = apostolCarlitzDedekindSum j i d (c : ℤ) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have : NeZero c := ⟨hc0⟩
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  rw [apostolCarlitzDedekindSum_def, apostolCarlitzDedekindSum_def, Int.natAbs_natCast]
  have hd_zmod : (a : ZMod c) * (d : ZMod c) = 1 := by
    have h1 : ((a * d : ℤ) : ZMod c) = ((1 : ℤ) : ZMod c) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr had
    simpa only [Int.cast_mul, Int.cast_one] using h1
  let e : ZMod c ≃ ZMod c :=
    { toFun := fun x ↦ (d : ZMod c) * x
      invFun := fun x ↦ (a : ZMod c) * x
      left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, hd_zmod, one_mul]
      right_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, mul_comm (d : ZMod c), hd_zmod, one_mul] }
  rw [← ZMod.sum_val_eq_sum_range
      (fun k ↦ Rat.periodicBernoulli i ((k : ℚ) / (c : ℚ)) *
        Rat.periodicBernoulli j ((a : ℚ) * (k : ℚ) / (c : ℚ))),
    ← ZMod.sum_val_eq_sum_range
      (fun k ↦ Rat.periodicBernoulli j ((k : ℚ) / (c : ℚ)) *
        Rat.periodicBernoulli i ((d : ℚ) * (k : ℚ) / (c : ℚ))),
    ← e.sum_comp]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  have he_val : ((e x).val : ℤ) ≡ d * (x.val : ℤ) [ZMOD (c : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul]; rfl
  obtain ⟨q₁, hq₁⟩ := he_val.symm.dvd
  have hZ1 : ((e x).val : ℤ) = d * (x.val : ℤ) + (c : ℤ) * q₁ := by linarith
  have hval1 : ((e x).val : ℚ) / (c : ℚ) = (d : ℚ) * (x.val : ℚ) / (c : ℚ) + (q₁ : ℚ) := by
    have hQ : ((e x).val : ℚ) = (d : ℚ) * (x.val : ℚ) + (c : ℚ) * (q₁ : ℚ) := by exact_mod_cast hZ1
    rw [hQ]; field_simp
  obtain ⟨q₂, hq₂⟩ := had.symm.dvd
  have hval2 : (a : ℚ) * ((e x).val : ℚ) / (c : ℚ) =
      (x.val : ℚ) / (c : ℚ) + ((a * q₁ + q₂ * (x.val : ℤ) : ℤ) : ℚ) := by
    have hZ : a * ((e x).val : ℤ) = (x.val : ℤ) + (c : ℤ) * (a * q₁ + q₂ * (x.val : ℤ)) := by
      have h2 : a * d = 1 + (c : ℤ) * q₂ := by linarith
      linear_combination a * hZ1 + (x.val : ℤ) * h2
    have hQ : (a : ℚ) * ((e x).val : ℚ) =
        (x.val : ℚ) + (c : ℚ) * ((a * q₁ + q₂ * (x.val : ℤ) : ℤ) : ℚ) := by exact_mod_cast hZ
    rw [hQ]; field_simp
  rw [hval1, hval2, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_add_intCast, mul_comm]

/-- Apostol's generalized Dedekind sum
$s_m(p, q) := \sum_{k=0}^{|q|-1} \widetilde{B}_1(k / |q|)\,\widetilde{B}_m(p k / |q|)$ in
$\mathbb{Q}$. -/
noncomputable def apostolDedekindSum (m : ℕ) (p q : ℤ) : ℚ :=
  ∑ k ∈ range q.natAbs,
    Rat.periodicBernoulli 1 ((k : ℚ) / (q.natAbs : ℚ)) *
      Rat.periodicBernoulli m ((p : ℚ) * (k : ℚ) / (q.natAbs : ℚ))

/-- Definitional unfolding of `GaussSum.apostolDedekindSum`. -/
theorem apostolDedekindSum_def (m : ℕ) (p q : ℤ) :
    apostolDedekindSum m p q =
      ∑ k ∈ range q.natAbs,
        Rat.periodicBernoulli 1 ((k : ℚ) / (q.natAbs : ℚ)) *
          Rat.periodicBernoulli m ((p : ℚ) * (k : ℚ) / (q.natAbs : ℚ)) := rfl

/-- Identification $s_m(p, q) = s_{1, m}(p, q)$ with `GaussSum.apostolCarlitzDedekindSum`. -/
theorem apostolDedekindSum_eq_apostolCarlitzDedekindSum (m : ℕ) (p q : ℤ) :
    apostolDedekindSum m p q = apostolCarlitzDedekindSum 1 m p q := rfl

/-- At weight $m = 1$, `GaussSum.apostolDedekindSum` reduces to `TauCeti.dedekindSum` at modulus
$|q|$. -/
@[simp, grind =]
theorem apostolDedekindSum_one (p q : ℤ) :
    apostolDedekindSum 1 p q = TauCeti.dedekindSum p (q.natAbs : ℤ) := by
  rw [apostolDedekindSum_eq_apostolCarlitzDedekindSum, apostolCarlitzDedekindSum_one_one]

/-- Vanishing of Apostol's sum $s_m(p, q)$ for every even degree $m$. -/
theorem apostolDedekindSum_eq_zero_of_even {m : ℕ} (hm : Even m) (p q : ℤ) :
    apostolDedekindSum m p q = 0 :=
  apostolCarlitzDedekindSum_eq_zero_of_odd (hm.one_add) p q

/-- Higher-dimensional generalized Dedekind sum of dimension $n + 1$:
$s_{m_0,\dots,m_n}(q; p_0,\dots,p_{n-1}) = \sum_{k \in (\mathbb{Z}/q\mathbb{Z})^n}
\bigl(\prod_{j=0}^{n-1} \widetilde{B}_{m_j}(k_j / q)\bigr)\,
\widetilde{B}_{m_n}\bigl(\sum_{j=0}^{n-1} p_j k_j / q\bigr)$. -/
noncomputable def higherDedekindSum {n : ℕ} (m : Fin (n + 1) → ℕ) (q : ℕ)
    (p : Fin n → ℤ) : ℚ :=
  ∑ k : Fin n → Fin q,
    (∏ j : Fin n, Rat.periodicBernoulli (m j.castSucc) (((k j : ℕ) : ℚ) / (q : ℚ))) *
      Rat.periodicBernoulli (m (Fin.last n))
        (((∑ j : Fin n, p j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ))

/-- Definitional unfolding of `GaussSum.higherDedekindSum`. -/
theorem higherDedekindSum_def {n : ℕ} (m : Fin (n + 1) → ℕ) (q : ℕ) (p : Fin n → ℤ) :
    higherDedekindSum m q p =
      ∑ k : Fin n → Fin q,
        (∏ j : Fin n, Rat.periodicBernoulli (m j.castSucc) (((k j : ℕ) : ℚ) / (q : ℚ))) *
          Rat.periodicBernoulli (m (Fin.last n))
            (((∑ j : Fin n, p j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) := rfl

/-- At modulus $q = 0$ in dimension $\ge 2$, `GaussSum.higherDedekindSum` vanishes. -/
@[simp, grind =]
theorem higherDedekindSum_zero_mod {n : ℕ} (m : Fin (n + 2) → ℕ) (p : Fin (n + 1) → ℤ) :
    higherDedekindSum m 0 p = 0 := by
  simp [higherDedekindSum_def]

/-- One-dimensional specialization ($n = 0$, $q > 0$):
$s_{m_0}(q; \emptyset) = \widetilde{B}_{m_0}(0)$. -/
@[simp, grind =]
theorem higherDedekindSum_dim_one (m : Fin 1 → ℕ) {q : ℕ} (hq : 0 < q) (p : Fin 0 → ℤ) :
    higherDedekindSum m q p = Rat.periodicBernoulli (m 0) 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  simp [higherDedekindSum_def]

/-- Two-dimensional identification with `GaussSum.apostolCarlitzDedekindSum`:
$s_{m_0, m_1}(q; a) = s_{m_0, m_1}(a, q)$. -/
theorem higherDedekindSum_dim_two_eq_apostolCarlitz (m : Fin 2 → ℕ) (q : ℕ) (p : Fin 1 → ℤ) :
    higherDedekindSum m q p = apostolCarlitzDedekindSum (m 0) (m 1) (p 0) (q : ℤ) := by
  rw [higherDedekindSum_def, apostolCarlitzDedekindSum_def, Int.natAbs_natCast]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  let e : (Fin 1 → Fin q) ≃ Fin q := Equiv.funUnique (Fin 1) (Fin q)
  rw [Fintype.sum_equiv e _ (fun a : Fin q ↦
      Rat.periodicBernoulli (m 0) (((a : ℕ) : ℚ) / (q : ℚ)) *
        Rat.periodicBernoulli (m 1) ((p 0 : ℚ) * ((a : ℕ) : ℚ) / (q : ℚ)))
      (fun k ↦ by simp [e, mul_div_assoc]),
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      Rat.periodicBernoulli (m 0) ((k : ℚ) / (q : ℚ)) *
        Rat.periodicBernoulli (m 1) ((p 0 : ℚ) * (k : ℚ) / (q : ℚ)))]

/-- At weight $(1, 1)$, `GaussSum.higherDedekindSum` reduces to `TauCeti.dedekindSum`. -/
@[simp, grind =]
theorem higherDedekindSum_dim_two_ones (q : ℕ) (a : ℤ) :
    higherDedekindSum (fun _ : Fin 2 ↦ 1) q ![a] = TauCeti.dedekindSum a (q : ℤ) := by
  rw [higherDedekindSum_dim_two_eq_apostolCarlitz]; simp

/-- Coordinatewise periodicity modulo $q$: shifting $p_i$ by $r q$ leaves
`GaussSum.higherDedekindSum` unchanged. -/
theorem higherDedekindSum_update_add_mul {n : ℕ} (m : Fin (n + 1) → ℕ) (q : ℕ) (p : Fin n → ℤ)
    (i : Fin n) (r : ℤ) :
    higherDedekindSum m q (Function.update p i (p i + r * (q : ℤ))) = higherDedekindSum m q p := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [higherDedekindSum_def]
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  rw [higherDedekindSum_def, higherDedekindSum_def]
  refine Fintype.sum_congr _ _ fun k ↦ congrArg _ ?_
  have hsum : (∑ j : Fin n, Function.update p i (p i + r * (q : ℤ)) j * ((k j : ℕ) : ℤ)) =
      (∑ j : Fin n, p j * ((k j : ℕ) : ℤ)) + r * ((k i : ℕ) : ℤ) * (q : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i),
      Function.update_self,
      sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]]
    ring
  have hdiv : (((∑ j : Fin n, Function.update p i (p i + r * (q : ℤ)) j *
        ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) =
      ((∑ j : Fin n, p j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ) +
        ((r * ((k i : ℕ) : ℤ) : ℤ) : ℚ) := by rw [hsum]; push_cast; field_simp
  rw [hdiv, Rat.periodicBernoulli_add_intCast]

/-- Congruence invariance of `GaussSum.higherDedekindSum` modulo $q$. -/
theorem higherDedekindSum_congr {n : ℕ} (m : Fin (n + 1) → ℕ) {q : ℕ} {p₁ p₂ : Fin n → ℤ}
    (hp : ∀ i, p₁ i ≡ p₂ i [ZMOD (q : ℤ)]) :
    higherDedekindSum m q p₁ = higherDedekindSum m q p₂ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [show p₁ = p₂ from funext fun i ↦ by simpa [Int.ModEq] using hp i]
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  rw [higherDedekindSum_def, higherDedekindSum_def]
  refine Fintype.sum_congr _ _ fun k ↦ congrArg _ ?_
  have hdvd : (q : ℤ) ∣ ∑ j : Fin n, (p₁ j - p₂ j) * ((k j : ℕ) : ℤ) :=
    Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hp j).symm.dvd _
  obtain ⟨r, hr⟩ := hdvd
  have hZ : ∑ j : Fin n, p₁ j * ((k j : ℕ) : ℤ) =
      (∑ j : Fin n, p₂ j * ((k j : ℕ) : ℤ)) + (q : ℤ) * r := by
    simp only [sub_mul, sum_sub_distrib] at hr; linarith
  have hdiv : (((∑ j : Fin n, p₁ j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) =
      ((∑ j : Fin n, p₂ j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ) + (r : ℚ) := by
    have hQ : ((∑ j : Fin n, p₁ j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) =
        ((∑ j : Fin n, p₂ j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) + (q : ℚ) * (r : ℚ) := by
      exact_mod_cast hZ
    rw [hQ]; field_simp
  rw [hdiv, Rat.periodicBernoulli_add_intCast]

/-- Negating the tuple $p \mapsto -p$ multiplies `GaussSum.higherDedekindSum` by $(-1)^{m_n}$. -/
theorem higherDedekindSum_neg {n : ℕ} (m : Fin (n + 1) → ℕ) (q : ℕ) (p : Fin n → ℤ) :
    higherDedekindSum m q (-p) = (-1) ^ m (Fin.last n) * higherDedekindSum m q p := by
  rw [higherDedekindSum_def, higherDedekindSum_def, mul_sum]
  refine Fintype.sum_congr _ _ fun k ↦ ?_
  have hneg : (((∑ j : Fin n, (-p) j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) =
      -(((∑ j : Fin n, p j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) := by
    simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, Int.cast_neg, neg_div]
  rw [hneg, Rat.periodicBernoulli_neg]; ring

private noncomputable def negFin {q : ℕ} (hq : 0 < q) (x : Fin q) : Fin q :=
  if hx : (x : ℕ) = 0 then ⟨0, hq⟩
  else ⟨q - (x : ℕ), Nat.sub_lt hq (Nat.pos_of_ne_zero hx)⟩

private lemma negFin_involutive {q : ℕ} (hq : 0 < q) : Function.Involutive (negFin hq) := by
  intro x; dsimp only [negFin]
  split_ifs with h1 h2 h3
  · exact Fin.ext h1.symm
  · exact absurd rfl h2
  · exact absurd (Nat.sub_eq_zero_iff_le.mp h3) (not_le.mpr x.isLt)
  · exact Fin.ext (by dsimp; omega)

private lemma negFin_cast_rat {q : ℕ} (hq : 0 < q) (x : Fin q) :
    ∃ z : ℤ, (((negFin hq x : Fin q) : ℕ) : ℚ) / (q : ℚ) =
      -(((x : ℕ) : ℚ) / (q : ℚ)) + (z : ℚ) := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  dsimp only [negFin]
  split_ifs with hx
  · exact ⟨0, by simp [hx]⟩
  · exact ⟨1, by simp only [Nat.cast_sub x.isLt.le, Int.cast_one]; field_simp; ring⟩

private lemma negFin_cast_int {q : ℕ} (hq : 0 < q) (x : Fin q) :
    ∃ z : ℤ, (((negFin hq x : Fin q) : ℕ) : ℤ) = -((x : ℕ) : ℤ) + z * (q : ℤ) := by
  dsimp only [negFin]
  split_ifs with hx
  · exact ⟨0, by simp [hx]⟩
  · exact ⟨1, by dsimp; have := x.isLt; omega⟩

/-- Negating a single parameter $p_i \mapsto -p_i$ multiplies `GaussSum.higherDedekindSum` by
$(-1)^{m_i}$. -/
theorem higherDedekindSum_update_neg {n : ℕ} (m : Fin (n + 1) → ℕ) (q : ℕ) (p : Fin n → ℤ)
    (i : Fin n) :
    higherDedekindSum m q (Function.update p i (-p i)) =
      (-1) ^ m i.castSucc * higherDedekindSum m q p := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have : IsEmpty (Fin n → Fin 0) := ⟨fun k ↦ (k i).elim0⟩
    simp [higherDedekindSum_def]
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  let e : (Fin n → Fin q) ≃ (Fin n → Fin q) :=
    { toFun := fun k ↦ Function.update k i (negFin hq (k i))
      invFun := fun k ↦ Function.update k i (negFin hq (k i))
      left_inv := fun k ↦ by ext j; by_cases hj : j = i <;> simp [hj, negFin_involutive hq (k i)]
      right_inv := fun k ↦ by ext j; by_cases hj : j = i <;> simp [hj, negFin_involutive hq (k i)] }
  rw [higherDedekindSum_def, higherDedekindSum_def, mul_sum]
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  have hek : e k = Function.update k i (negFin hq (k i)) := rfl
  rw [hek]
  obtain ⟨_, hziQ⟩ := negFin_cast_rat hq (k i)
  obtain ⟨ziZ, hziZ⟩ := negFin_cast_int hq (k i)
  have hprod : (∏ j : Fin n, Rat.periodicBernoulli (m j.castSucc)
        (((k j : ℕ) : ℚ) / (q : ℚ))) =
      (-1) ^ m i.castSucc * ∏ j : Fin n, Rat.periodicBernoulli (m j.castSucc)
        (((Function.update k i (negFin hq (k i)) j : ℕ) : ℚ) / (q : ℚ)) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ (mem_univ i),
      Function.update_self, hziQ, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_neg]
    have hrest : (∏ x ∈ univ.erase i, Rat.periodicBernoulli (m x.castSucc)
          (((Function.update k i (negFin hq (k i)) x : ℕ) : ℚ) / (q : ℚ))) =
        ∏ x ∈ univ.erase i, Rat.periodicBernoulli (m x.castSucc) (((k x : ℕ) : ℚ) / (q : ℚ)) :=
      prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
    have hsq : ((-1 : ℚ) ^ m i.castSucc) ^ 2 = 1 := by
      rw [← pow_mul, Even.neg_one_pow ⟨m i.castSucc, by ring⟩]
    rw [hrest]
    linear_combination -Rat.periodicBernoulli (m i.castSucc) (((k i : ℕ) : ℚ) / (q : ℚ)) *
      (∏ x ∈ univ.erase i, Rat.periodicBernoulli (m x.castSucc) (((k x : ℕ) : ℚ) / (q : ℚ))) * hsq
  have hlast : Rat.periodicBernoulli (m (Fin.last n))
        (((∑ j : Fin n, Function.update p i (-p i) j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) =
      Rat.periodicBernoulli (m (Fin.last n))
        (((∑ j : Fin n, p j *
            ((Function.update k i (negFin hq (k i)) j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) := by
    have hsumZ : ∑ j : Fin n, p j * ((Function.update k i (negFin hq (k i)) j : ℕ) : ℤ) =
        (∑ j : Fin n, Function.update p i (-p i) j * ((k j : ℕ) : ℤ)) + (p i * ziZ) * (q : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i),
        Function.update_self, Function.update_self, hziZ]
      have hrest : ∑ x ∈ univ.erase i, p x * ((Function.update k i (negFin hq (k i)) x : ℕ) : ℤ) =
          ∑ x ∈ univ.erase i, Function.update p i (-p i) x * ((k x : ℕ) : ℤ) :=
        sum_congr rfl fun j hj ↦ by
          have hne := (mem_erase.mp hj).1; rw [Function.update_of_ne hne, Function.update_of_ne hne]
      rw [hrest]; ring
    have hdiv : (((∑ j : Fin n, p j *
          ((Function.update k i (negFin hq (k i)) j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) =
        ((∑ j : Fin n, Function.update p i (-p i) j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ) +
          ((p i * ziZ : ℤ) : ℚ) := by rw [hsumZ]; push_cast; field_simp
    rw [hdiv, Rat.periodicBernoulli_add_intCast]
  rw [hprod, hlast]; ring

/-- **Odd-weight vanishing of higher-dimensional Dedekind sums**: if $\sum_{i=0}^n m_i$ is odd,
then `GaussSum.higherDedekindSum m q p = 0`. -/
theorem higherDedekindSum_eq_zero_of_odd {n : ℕ} {m : Fin (n + 1) → ℕ}
    (hm : Odd (∑ i : Fin (n + 1), m i)) (q : ℕ) (p : Fin n → ℤ) :
    higherDedekindSum m q p = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · cases n with
    | zero =>
      rw [Fin.sum_univ_one] at hm
      simp [higherDedekindSum_def, Rat.periodicBernoulli_zero_of_odd hm]
    | succ n => simp
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  let e : (Fin n → Fin q) ≃ (Fin n → Fin q) :=
    Equiv.piCongrRight fun _ ↦ (negFin_involutive hq).toPerm (negFin hq)
  have hneg : higherDedekindSum m q p =
      (-1) ^ (∑ i : Fin (n + 1), m i) * higherDedekindSum m q p := by
    rw [higherDedekindSum_def, mul_sum]
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    have hfac : ∀ j : Fin n,
        Rat.periodicBernoulli (m j.castSucc) (((e k j : ℕ) : ℚ) / (q : ℚ)) =
          (-1) ^ m j.castSucc *
            Rat.periodicBernoulli (m j.castSucc) (((k j : ℕ) : ℚ) / (q : ℚ)) := fun j ↦ by
      obtain ⟨_, hzj⟩ := negFin_cast_rat hq (k j)
      change Rat.periodicBernoulli (m j.castSucc) (((negFin hq (k j) : ℕ) : ℚ) / (q : ℚ)) = _
      rw [hzj, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_neg]
    choose z hz using fun j : Fin n ↦ negFin_cast_int hq (k j)
    have hsumZ : (∑ j : Fin n, p j * ((e k j : ℕ) : ℤ)) =
        -(∑ j : Fin n, p j * ((k j : ℕ) : ℤ)) + (∑ j : Fin n, p j * z j) * (q : ℤ) := by
      simp_rw [show ∀ j, ((e k j : ℕ) : ℤ) = -((k j : ℕ) : ℤ) + z j * (q : ℤ) from hz,
        mul_add, sum_add_distrib, mul_neg, sum_neg_distrib, ← mul_assoc, ← sum_mul]
    have hdiv : (((∑ j : Fin n, p j * ((e k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) =
        -(((∑ j : Fin n, p j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) +
          ((∑ j : Fin n, p j * z j : ℤ) : ℚ) := by rw [hsumZ]; push_cast; field_simp
    have hlast : Rat.periodicBernoulli (m (Fin.last n))
          (((∑ j : Fin n, p j * ((e k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) =
        (-1) ^ m (Fin.last n) * Rat.periodicBernoulli (m (Fin.last n))
          (((∑ j : Fin n, p j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) := by
      rw [hdiv, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_neg]
    have hprod_neg : (∏ j : Fin n,
          Rat.periodicBernoulli (m j.castSucc) (((e k j : ℕ) : ℚ) / (q : ℚ))) =
        (-1) ^ (∑ j : Fin n, m j.castSucc) *
          ∏ j : Fin n, Rat.periodicBernoulli (m j.castSucc) (((k j : ℕ) : ℚ) / (q : ℚ)) := by
      simp_rw [hfac, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [hprod_neg, hlast, Fin.sum_univ_castSucc, pow_add]
    have hsq1 : ((-1 : ℚ) ^ (∑ j : Fin n, m j.castSucc)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, Even.neg_one_pow (even_two_mul _)]
    have hsq2 : ((-1 : ℚ) ^ m (Fin.last n)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, Even.neg_one_pow (even_two_mul _)]
    linear_combination -((∏ j : Fin n, Rat.periodicBernoulli (m j.castSucc)
        (((k j : ℕ) : ℚ) / (q : ℚ))) * Rat.periodicBernoulli (m (Fin.last n))
          (((∑ j : Fin n, p j * ((k j : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ))) *
      (hsq1 * ((-1 : ℚ) ^ m (Fin.last n)) ^ 2 + hsq2)
  rw [hm.neg_one_pow, neg_one_mul] at hneg; linarith

end ApostolAndHigherDedekind

end GaussSum

/-! ### 3. Discrete Fourier cotangent identity and Zagier's Dedekind sums -/

section DiscreteFourierAndZagier

private lemma real_cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

private lemma real_cot_add_int_mul_pi (x : ℝ) (m : ℤ) :
    Real.cot (x + (m : ℝ) * Real.pi) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_int_mul_pi,
    Real.sin_add_int_mul_pi, mul_div_mul_left _ _ (zpow_ne_zero m (by norm_num))]

private lemma stdExp_div_ne_one_of_mem_Ioo {q j : ℕ} (hj : j ∈ Finset.Ioo 0 q) :
    CircleMethod.stdExp ((j : ℝ) / (q : ℝ)) ≠ 1 := by
  rcases mem_Ioo.mp hj with ⟨hj0, hjq⟩
  intro h1
  rw [CircleMethod.stdExp_def] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn' : (((j : ℝ) / (q : ℝ) : ℝ) : ℂ) = (n : ℂ) :=
    mul_left_cancel₀ h2piI (by push_cast at hn ⊢; linear_combination hn)
  have hR : (j : ℝ) / (q : ℝ) = (n : ℝ) := by exact_mod_cast hn'
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnZ0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by rw [← hR]; positivity)
  have hnZ1 : n < 1 := by
    exact_mod_cast (show (n : ℝ) < 1 by rw [← hR, div_lt_one hqR]; exact_mod_cast hjq)
  omega

private lemma mul_sum_range_cast_mul_pow (z : ℂ) (q : ℕ) :
    (1 - z) * ∑ m ∈ range q, (m : ℂ) * z ^ m =
      -(q : ℂ) * z ^ q + z * ∑ m ∈ range q, z ^ m := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, sum_range_succ, mul_add, ih]; push_cast; ring

private lemma complex_I_mul_cot_pi_div_eq {q j : ℕ} (hq : 0 < q) (hj : j ∈ Finset.Ioo 0 q) :
    Complex.I * (Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) =
      -1 - (2 / (q : ℂ)) *
        ∑ m ∈ range q, (m : ℂ) * CircleMethod.stdExp ((j : ℝ) / (q : ℝ)) ^ m := by
  set z : ℂ := CircleMethod.stdExp ((j : ℝ) / (q : ℝ))
  have hz1 : z ≠ 1 := stdExp_div_ne_one_of_mem_Ioo hj
  have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hzq : z ^ q = 1 := by
    dsimp [z]
    rw [← CircleMethod.stdExp_nat_mul, mul_div_cancel₀ _ hqR, CircleMethod.stdExp_natCast]
  have hgeom : ∑ m ∈ range q, z ^ m = 0 := by
    have hmul : (∑ m ∈ range q, z ^ m) * (z - 1) = z ^ q - 1 := geom_sum_mul z q
    rw [hzq, sub_self, mul_eq_zero, sub_eq_zero] at hmul
    exact hmul.resolve_right hz1
  have hmsum : (1 - z) * ∑ m ∈ range q, (m : ℂ) * z ^ m = -(q : ℂ) := by
    rw [mul_sum_range_cast_mul_pow, hzq, hgeom, mul_zero, add_zero, mul_one]
  have hratio : Complex.I * (Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) = (z + 1) / (1 - z) := by
    rw [Complex.ofReal_cot, show ((Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ) =
        (Real.pi : ℂ) * (((j : ℝ) / (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.cot_pi_eq_exp_ratio]
    have hexp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((j : ℝ) / (q : ℝ) : ℝ) : ℂ)) = z := by
      dsimp [z]; rw [CircleMethod.stdExp_def]
    rw [hexp]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
  rw [hratio]; field_simp; linear_combination 2 * hmsum

private lemma sum_range_stdExp_div {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ j ∈ Finset.range q, CircleMethod.stdExp ((j : ℝ) * (a : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [← ZMod.sum_val_eq_sum_range (fun j ↦ CircleMethod.stdExp ((j : ℝ) * (a : ℝ) / (q : ℝ)))]
  have hchar : ∀ x : ZMod q,
      CircleMethod.stdExp ((x.val : ℝ) * (a : ℝ) / (q : ℝ)) =
        ZMod.stdExpChar q ((a : ZMod q) * x) := fun x ↦ by
    rw [show (x.val : ℝ) * (a : ℝ) / (q : ℝ) = ((a * (x.val : ℤ) : ℤ) : ℝ) / (q : ℝ) by
        push_cast; ring, ← ZMod.stdExpChar_intCast q]
    simp [Int.cast_mul]
  simp_rw [hchar]
  exact ZMod.sum_stdExpChar_intCast_mul q a

private lemma sum_Ioo_stdExp_div {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ j ∈ Finset.Ioo 0 q, CircleMethod.stdExp ((j : ℝ) * (a : ℝ) / (q : ℝ)) =
      (if (q : ℤ) ∣ a then (q : ℂ) else 0) - 1 := by
  have hrange : Finset.range q = insert 0 (Finset.Ioo 0 q) := by
    ext j; simp only [mem_range, mem_insert, mem_Ioo]; omega
  have hsum := sum_range_stdExp_div hq a
  rw [hrange, sum_insert (by simp)] at hsum
  simp only [Nat.cast_zero, zero_mul, zero_div, CircleMethod.stdExp_zero] at hsum
  exact eq_sub_of_add_eq' hsum

private lemma sum_range_cast_complex (q : ℕ) :
    ∑ m ∈ range q, (m : ℂ) = (q : ℂ) * ((q : ℂ) - 1) / 2 := by
  induction q with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

namespace Rat

/-- Discrete Fourier cotangent representation of $\widetilde{B}_1(k / q)$: for all $q \ge 1$ and
$k \in \mathbb{Z}$,
$\widetilde{B}_1(k / q) = \frac{i}{2 q} \sum_{j = 1}^{q - 1} \cot(\pi j / q)\,e(j k / q)$. -/
theorem periodicBernoulli_one_div_eq_sum_cot_mul_stdExp {q : ℕ} (hq : 0 < q) (k : ℤ) :
    (Rat.periodicBernoulli 1 ((k : ℚ) / (q : ℚ)) : ℂ) =
      Complex.I / (2 * (q : ℂ)) *
        ∑ j ∈ Finset.Ioo 0 q,
          (Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) *
            CircleMethod.stdExp ((j : ℝ) * (k : ℝ) / (q : ℝ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let r : ℕ := (k % (q : ℤ)).toNat
  have hr_eq : (r : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hqZ.ne')
  have hr_lt : r < q := by have := Int.emod_lt_of_pos k hqZ; omega
  let d : ℤ := k / (q : ℤ)
  have hk_decomp : k = (r : ℤ) + d * (q : ℤ) := by
    have := Int.mul_ediv_add_emod k (q : ℤ); rw [← hr_eq] at this; linarith
  have hLHS : Rat.periodicBernoulli 1 ((k : ℚ) / (q : ℚ)) =
      Rat.periodicBernoulli 1 ((r : ℚ) / (q : ℚ)) := by
    have hdiv : (k : ℚ) / (q : ℚ) = (r : ℚ) / (q : ℚ) + (d : ℚ) := by
      have : (k : ℚ) = (r : ℚ) + (d : ℚ) * (q : ℚ) := by exact_mod_cast hk_decomp
      rw [this]; field_simp
    rw [hdiv, Rat.periodicBernoulli_add_intCast]
  have hexp_shift : ∀ j : ℕ,
      CircleMethod.stdExp ((j : ℝ) * (k : ℝ) / (q : ℝ)) =
        CircleMethod.stdExp ((j : ℝ) * (r : ℝ) / (q : ℝ)) := fun j ↦ by
    have hdiv : (j : ℝ) * (k : ℝ) / (q : ℝ) = (j : ℝ) * (r : ℝ) / (q : ℝ) + ((j : ℤ) * d : ℤ) := by
      have hkR : (k : ℝ) = (r : ℝ) + (d : ℝ) * (q : ℝ) := by exact_mod_cast hk_decomp
      rw [hkR]; push_cast; field_simp
    rw [hdiv, CircleMethod.stdExp_add_intCast]
  rw [hLHS, Finset.sum_congr rfl fun j _ ↦ by rw [hexp_shift j]]
  have hcot : ∀ j ∈ Finset.Ioo 0 q,
      Complex.I * ((Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) *
        CircleMethod.stdExp ((j : ℝ) * (r : ℝ) / (q : ℝ))) =
      -CircleMethod.stdExp ((j : ℝ) * (r : ℝ) / (q : ℝ)) -
        (2 / (q : ℂ)) * ∑ m ∈ range q,
          (m : ℂ) * CircleMethod.stdExp ((j : ℝ) * ((m + r : ℤ) : ℝ) / (q : ℝ)) := by
    intro j hj
    rw [← mul_assoc, complex_I_mul_cot_pi_div_eq hq hj, sub_mul, neg_one_mul,
      mul_assoc (2 / (q : ℂ))]
    congr 2
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add]
    congr 2; push_cast; ring
  have hRHS_rew : Complex.I / (2 * (q : ℂ)) * ∑ j ∈ Finset.Ioo 0 q,
        (Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) *
          CircleMethod.stdExp ((j : ℝ) * (r : ℝ) / (q : ℝ)) =
      (1 / (2 * (q : ℂ))) * (-(∑ j ∈ Finset.Ioo 0 q,
          CircleMethod.stdExp ((j : ℝ) * (r : ℝ) / (q : ℝ))) -
        (2 / (q : ℂ)) * ∑ m ∈ range q, (m : ℂ) *
          ∑ j ∈ Finset.Ioo 0 q, CircleMethod.stdExp ((j : ℝ) * ((m + r : ℤ) : ℝ) / (q : ℝ))) := by
    rw [show Complex.I / (2 * (q : ℂ)) = (1 / (2 * (q : ℂ))) * Complex.I by ring, mul_assoc,
      mul_sum]
    congr 1
    rw [sum_congr rfl hcot, sum_sub_distrib, sum_neg_distrib, ← mul_sum, sum_comm]
    simp_rw [← mul_sum]
  rw [hRHS_rew, show ∑ j ∈ Finset.Ioo 0 q, CircleMethod.stdExp ((j : ℝ) * (r : ℝ) / (q : ℝ)) =
      (if (q : ℤ) ∣ (r : ℤ) then (q : ℂ) else 0) - 1 by simpa using sum_Ioo_stdExp_div hq (r : ℤ)]
  simp_rw [sum_Ioo_stdExp_div hq]
  have hsum_m := sum_range_cast_complex q
  by_cases hr0 : r = 0
  · rw [hr0]
    simp only [Nat.cast_zero, zero_div, Rat.periodicBernoulli_one_of_fract_eq_zero Int.fract_zero,
      Rat.cast_zero, dvd_zero, ↓reduceIte, add_zero]
    have hm_sum : ∑ m ∈ range q, (m : ℂ) * ((if (q : ℤ) ∣ (m : ℤ) then (q : ℂ) else 0) - 1) =
        -(∑ m ∈ range q, (m : ℂ)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [mem_range] at hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hnd : ¬ (q : ℤ) ∣ (m : ℤ) := fun hd ↦ by have := Int.le_of_dvd (by omega) hd; omega
        rw [ite_eq_right hnd]; ring
    rw [hm_sum, hsum_m]; field_simp; ring
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hnd_r : ¬ (q : ℤ) ∣ (r : ℤ) := fun hd ↦ by have := Int.le_of_dvd (by omega) hd; omega
    have hfr_r : Int.fract ((r : ℚ) / (q : ℚ)) = (r : ℚ) / (q : ℚ) :=
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (Nat.cast_pos.mpr hq)).mpr (mod_cast hr_lt)⟩
    have hfr_ne : Int.fract ((r : ℚ) / (q : ℚ)) ≠ 0 := by rw [hfr_r]; positivity
    rw [Rat.periodicBernoulli_one, ite_eq_right hfr_ne, hfr_r]
    have hsplit : ∑ m ∈ range q, (m : ℂ) * (if (q : ℤ) ∣ ((m : ℤ) + (r : ℤ)) then (q : ℂ) else 0) =
        ((q - r : ℕ) : ℂ) * (q : ℂ) := by
      rw [Finset.sum_eq_single (q - r)]
      · have hd : (q : ℤ) ∣ (((q - r : ℕ) : ℤ) + (r : ℤ)) := ⟨1, by omega⟩
        simp [hd]
      · intro m hm hne
        rw [mem_range] at hm
        have hnd : ¬ (q : ℤ) ∣ ((m : ℤ) + (r : ℤ)) := by
          rintro ⟨t, ht⟩; have ht1 : t = 1 := by nlinarith
          subst ht1; omega
        rw [ite_eq_right hnd, mul_zero]
      · exact fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot
    have hm_sum : ∑ m ∈ range q,
          (m : ℂ) * ((if (q : ℤ) ∣ ((m : ℤ) + (r : ℤ)) then (q : ℂ) else 0) - 1) =
        ((q - r : ℕ) : ℂ) * (q : ℂ) - ∑ m ∈ range q, (m : ℂ) := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, hsplit]
    rw [ite_eq_right hnd_r, hm_sum, hsum_m, Nat.cast_sub hr_lt.le]; push_cast; field_simp; ring

/-- Inverse discrete Fourier relation for $\widetilde{B}_1$: for every $q \ge 1$ and
$a \in \mathbb{Z}$,
$\sum_{k=0}^{q-1} \widetilde{B}_1(k/q)\,e(a k / q) = -\frac{i}{2}\cot(\pi a / q)$. -/
theorem sum_periodicBernoulli_one_mul_stdExp {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ k : Fin q,
        (Rat.periodicBernoulli 1 (((k : ℕ) : ℚ) / (q : ℚ)) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * ((k : ℕ) : ℝ) / (q : ℝ))) =
      -(Complex.I / 2) * (Real.cot (Real.pi * (a : ℝ) / (q : ℝ)) : ℂ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hswap : (∑ k : Fin q,
        (Rat.periodicBernoulli 1 (((k : ℕ) : ℚ) / (q : ℚ)) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * ((k : ℕ) : ℝ) / (q : ℝ))) =
      Complex.I / (2 * (q : ℂ)) * ∑ j ∈ Finset.Ioo 0 q,
        (Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) *
          (∑ k ∈ range q, CircleMethod.stdExp ((k : ℝ) * ((j + a : ℤ) : ℝ) / (q : ℝ))) := by
    have hB : ∀ k : Fin q, (Rat.periodicBernoulli 1 (((k : ℕ) : ℚ) / (q : ℚ)) : ℂ) =
        Complex.I / (2 * (q : ℂ)) * ∑ j ∈ Finset.Ioo 0 q,
          (Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) *
            CircleMethod.stdExp ((j : ℝ) * ((k : ℕ) : ℝ) / (q : ℝ)) := fun k ↦ by
      simpa using periodicBernoulli_one_div_eq_sum_cot_mul_stdExp hq ((k : ℕ) : ℤ)
    simp_rw [hB, mul_assoc, ← mul_sum]
    congr 1
    simp_rw [sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∑ j ∈ Finset.Ioo 0 q,
      (Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) *
        CircleMethod.stdExp ((j : ℝ) * (k : ℝ) / (q : ℝ)) *
        CircleMethod.stdExp ((a : ℝ) * (k : ℝ) / (q : ℝ))), sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← CircleMethod.stdExp_add]; congr 2; push_cast; ring
  rw [hswap]
  simp_rw [sum_range_stdExp_div hq]
  by_cases ha : (q : ℤ) ∣ a
  · have hzero : ∑ j ∈ Finset.Ioo 0 q, (Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) *
        (if (q : ℤ) ∣ ((j : ℤ) + a) then (q : ℂ) else 0) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      rcases mem_Ioo.mp hj with ⟨hj0, hjq⟩
      have hnd : ¬ (q : ℤ) ∣ ((j : ℤ) + a) := fun hja ↦ by
        have := Int.le_of_dvd (by omega) (by simpa using dvd_sub hja ha : (q : ℤ) ∣ (j : ℤ)); omega
      rw [ite_eq_right hnd, mul_zero]
    obtain ⟨m, hm⟩ := ha
    have hsin0 : Real.sin (Real.pi * (a : ℝ) / (q : ℝ)) = 0 := by
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have harg : Real.pi * (a : ℝ) / (q : ℝ) = (m : ℝ) * Real.pi := by
        have : (a : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [this]; field_simp
      rw [harg, Real.sin_int_mul_pi]
    rw [hzero, mul_zero, Real.cot_eq_cos_div_sin, hsin0, div_zero, Complex.ofReal_zero, mul_zero]
  · let r : ℕ := ((-a) % (q : ℤ)).toNat
    have hr_eq : (r : ℤ) = (-a) % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg (-a) hqZ.ne')
    have hr_lt : r < q := by have := Int.emod_lt_of_pos (-a) hqZ; omega
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      exact ha (dvd_neg.mp (Int.dvd_of_emod_eq_zero (by rw [← hr_eq, hr0]; rfl)))
    have hq_dvd_ra : (q : ℤ) ∣ ((r : ℤ) + a) := by
      rw [hr_eq]; exact ⟨-((-a) / (q : ℤ)), by linarith [Int.mul_ediv_add_emod (-a) (q : ℤ)]⟩
    have hsum_single : ∑ j ∈ Finset.Ioo 0 q, (Real.cot (Real.pi * (j : ℝ) / (q : ℝ)) : ℂ) *
          (if (q : ℤ) ∣ ((j : ℤ) + a) then (q : ℂ) else 0) =
        (Real.cot (Real.pi * (r : ℝ) / (q : ℝ)) : ℂ) * (q : ℂ) := by
      rw [Finset.sum_eq_single r]
      · rw [ite_eq_left hq_dvd_ra]
      · intro j hj hne
        rcases mem_Ioo.mp hj with ⟨hj0, hjq⟩
        have hnd : ¬ (q : ℤ) ∣ ((j : ℤ) + a) := fun hja ↦ by
          rcases (by simpa [sub_sub_sub_cancel_right] using dvd_sub hja hq_dvd_ra :
            (q : ℤ) ∣ ((j : ℤ) - (r : ℤ))) with ⟨t, ht⟩
          have ht0 : t = 0 := by nlinarith
          subst ht0; omega
        rw [ite_eq_right hnd, mul_zero]
      · exact fun hnot ↦ absurd (mem_Ioo.mpr ⟨hr_pos, hr_lt⟩) hnot
    obtain ⟨m, hm⟩ := hq_dvd_ra
    have hcot_eq : Real.cot (Real.pi * (r : ℝ) / (q : ℝ)) =
        -Real.cot (Real.pi * (a : ℝ) / (q : ℝ)) := by
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have harg : Real.pi * (r : ℝ) / (q : ℝ) =
          -(Real.pi * (a : ℝ) / (q : ℝ)) + (m : ℝ) * Real.pi := by
        have hR : (r : ℝ) + (a : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
        field_simp; linear_combination hR
      rw [harg, real_cot_add_int_mul_pi, real_cot_neg]
    rw [hsum_single, hcot_eq, Complex.ofReal_neg]; field_simp

end Rat

namespace GaussSum

/-- Explicit nonvanishing guard for $\sin(\pi a / q)$ when $q > 0$ and $q \nmid a$. -/
theorem sin_pi_mul_div_ne_zero_of_not_dvd {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : ¬ (q : ℤ) ∣ a) :
    Real.sin (Real.pi * (a : ℝ) / (q : ℝ)) ≠ 0 := by
  rw [ne_eq, Real.sin_eq_zero_iff]
  rintro ⟨m, hm⟩
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h1 := congrArg ((q : ℝ) * ·) hm
  field_simp at h1
  exact ha ⟨m, by exact_mod_cast h1.symm⟩

/-- Explicit nonvanishing guard for $\sin(\pi p k / q)$ when $\gcd(|p|, q) = 1$ and $0 < k < q$. -/
theorem sin_pi_mul_div_ne_zero_of_coprime {q : ℕ} (hq : 0 < q) {p : ℤ}
    (hp : Nat.Coprime p.natAbs q) {k : ℕ} (hk : k ∈ Finset.Ioo 0 q) :
    Real.sin (Real.pi * ((p : ℝ) * (k : ℝ)) / (q : ℝ)) ≠ 0 := by
  rcases mem_Ioo.mp hk with ⟨hk0, hkq⟩
  rw [show Real.pi * ((p : ℝ) * (k : ℝ)) / (q : ℝ) =
      Real.pi * ((p * (k : ℤ) : ℤ) : ℝ) / (q : ℝ) by push_cast; rfl]
  refine sin_pi_mul_div_ne_zero_of_not_dvd hq fun hdvd ↦ ?_
  have hdvdN : q ∣ p.natAbs * k := by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd
  have hle : q ≤ k := Nat.le_of_dvd hk0 (hp.symm.dvd_of_dvd_mul_left hdvdN)
  omega

/-- Zagier's higher-dimensional cotangent Dedekind sum:
$d(q; p_0, \dots, p_{n-1}) := (-1)^{\lfloor n / 2 \rfloor}
\sum_{k=1}^{q-1} \prod_{i=0}^{n-1} \cot(\pi p_i k / q) \in \mathbb{R}$. -/
noncomputable def zagierDedekindSum {n : ℕ} (q : ℕ) (p : Fin n → ℤ) : ℝ :=
  (-1 : ℝ) ^ (n / 2) *
    ∑ k ∈ Finset.Ioo 0 q, ∏ i : Fin n, Real.cot (Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ))

/-- Definitional unfolding of `GaussSum.zagierDedekindSum`. -/
theorem zagierDedekindSum_def {n : ℕ} (q : ℕ) (p : Fin n → ℤ) :
    zagierDedekindSum q p =
      (-1 : ℝ) ^ (n / 2) *
        ∑ k ∈ Finset.Ioo 0 q,
          ∏ i : Fin n, Real.cot (Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ)) := rfl

/-- At $q = 0$, `GaussSum.zagierDedekindSum` vanishes. -/
@[simp, grind =]
theorem zagierDedekindSum_zero_left {n : ℕ} (p : Fin n → ℤ) : zagierDedekindSum 0 p = 0 := by
  simp [zagierDedekindSum_def]

/-- At $q = 1$, `GaussSum.zagierDedekindSum` vanishes. -/
@[simp, grind =]
theorem zagierDedekindSum_one_left {n : ℕ} (p : Fin n → ℤ) : zagierDedekindSum 1 p = 0 := by
  rw [zagierDedekindSum_def, show Finset.Ioo 0 1 = ∅ by decide]; simp

/-- Specialization of `GaussSum.zagierDedekindSum` to `(Fin.snoc p 1 : Fin (n + 1) → ℤ)`, matching
Zagier's $d(q; p_1, \dots, p_{n-1})$. -/
theorem zagierDedekindSum_snoc_one {n : ℕ} (q : ℕ) (p : Fin n → ℤ) :
    zagierDedekindSum q (Fin.snoc p 1) =
      (-1 : ℝ) ^ ((n + 1) / 2) * ∑ k ∈ Finset.Ioo 0 q,
        Real.cot (Real.pi * (k : ℝ) / (q : ℝ)) *
          ∏ j : Fin n, Real.cot (Real.pi * ((p j : ℝ) * (k : ℝ)) / (q : ℝ)) := by
  rw [zagierDedekindSum_def]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]

/-- Coordinatewise periodicity modulo $q$ of `GaussSum.zagierDedekindSum`. -/
theorem zagierDedekindSum_update_add_mul {n : ℕ} (q : ℕ) (p : Fin n → ℤ) (i : Fin n) (r : ℤ) :
    zagierDedekindSum q (Function.update p i (p i + r * (q : ℤ))) = zagierDedekindSum q p := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  rw [zagierDedekindSum_def, zagierDedekindSum_def]
  refine congrArg _ (sum_congr rfl fun k _ ↦ prod_congr rfl fun j _ ↦ ?_)
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]
    have harg : Real.pi * (((p j + r * (q : ℤ) : ℤ) : ℝ) * (k : ℝ)) / (q : ℝ) =
        Real.pi * ((p j : ℝ) * (k : ℝ)) / (q : ℝ) + ((r * (k : ℤ) : ℤ) : ℝ) * Real.pi := by
      push_cast; field_simp
    rw [harg, real_cot_add_int_mul_pi]
  · rw [Function.update_of_ne hj]

/-- Congruence invariance modulo $q$ of `GaussSum.zagierDedekindSum`. -/
theorem zagierDedekindSum_congr {n q : ℕ} {p₁ p₂ : Fin n → ℤ}
    (hp : ∀ i, p₁ i ≡ p₂ i [ZMOD (q : ℤ)]) :
    zagierDedekindSum q p₁ = zagierDedekindSum q p₂ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  rw [zagierDedekindSum_def, zagierDedekindSum_def]
  refine congrArg _ (sum_congr rfl fun k _ ↦ prod_congr rfl fun i _ ↦ ?_)
  obtain ⟨r, hr⟩ := (hp i).symm.dvd
  have harg : Real.pi * ((p₁ i : ℝ) * (k : ℝ)) / (q : ℝ) =
      Real.pi * ((p₂ i : ℝ) * (k : ℝ)) / (q : ℝ) + ((r * (k : ℤ) : ℤ) : ℝ) * Real.pi := by
    have hpR : (p₁ i : ℝ) = (p₂ i : ℝ) + (q : ℝ) * (r : ℝ) := by
      exact_mod_cast (by linarith : p₁ i = p₂ i + (q : ℤ) * r)
    rw [hpR]; push_cast; field_simp
  rw [harg, real_cot_add_int_mul_pi]

/-- Negating a single entry $p_i \mapsto -p_i$ negates `GaussSum.zagierDedekindSum`. -/
theorem zagierDedekindSum_update_neg {n : ℕ} (q : ℕ) (p : Fin n → ℤ) (i : Fin n) :
    zagierDedekindSum q (Function.update p i (-p i)) = -zagierDedekindSum q p := by
  rw [zagierDedekindSum_def, zagierDedekindSum_def, ← mul_neg, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ (mem_univ i),
    Function.update_self,
    prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]]
  rw [show Real.pi * (((-p i : ℤ) : ℝ) * (k : ℝ)) / (q : ℝ) =
      -(Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ)) by push_cast; ring, real_cot_neg, neg_mul]

/-- Negating the tuple $p \mapsto -p$ multiplies `GaussSum.zagierDedekindSum` by $(-1)^n$. -/
theorem zagierDedekindSum_neg {n : ℕ} (q : ℕ) (p : Fin n → ℤ) :
    zagierDedekindSum q (-p) = (-1 : ℝ) ^ n * zagierDedekindSum q p := by
  rw [zagierDedekindSum_def, zagierDedekindSum_def, mul_left_comm]
  refine congrArg _ ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hfac : ∀ i : Fin n, Real.cot (Real.pi * (((-p) i : ℝ) * (k : ℝ)) / (q : ℝ)) =
      (-1 : ℝ) * Real.cot (Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ)) := fun i ↦ by
    rw [Pi.neg_apply, Int.cast_neg,
      show Real.pi * (-(p i : ℝ) * (k : ℝ)) / (q : ℝ) =
        -(Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ)) by ring,
      real_cot_neg, neg_one_mul]
  simp_rw [hfac, prod_mul_distrib, prod_const, card_fin]

/-- Odd-dimension vanishing of Zagier's cotangent sum: for odd $n$, `zagierDedekindSum q p = 0`. -/
theorem zagierDedekindSum_eq_zero_of_odd {n : ℕ} (hn : Odd n) (q : ℕ) (p : Fin n → ℤ) :
    zagierDedekindSum q p = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hneg : ∑ k ∈ Finset.Ioo 0 q,
        ∏ i : Fin n, Real.cot (Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ)) =
      -(∑ k ∈ Finset.Ioo 0 q,
        ∏ i : Fin n, Real.cot (Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ))) := by
    rw [← sum_neg_distrib]
    refine sum_nbij (fun k ↦ q - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Ioo] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [mem_coe, mem_Ioo] at hk₁ hk₂; dsimp only at h; omega
    · intro k hk; rw [mem_coe, mem_Ioo] at hk
      exact ⟨q - k, mem_coe.mpr (mem_Ioo.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro k hk
      rw [mem_Ioo] at hk
      have hfac : ∀ i : Fin n, Real.cot (Real.pi * ((p i : ℝ) * ((q - k : ℕ) : ℝ)) / (q : ℝ)) =
          (-1 : ℝ) * Real.cot (Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ)) := fun i ↦ by
        have harg : Real.pi * ((p i : ℝ) * ((q - k : ℕ) : ℝ)) / (q : ℝ) =
            -(Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ)) + (p i : ℝ) * Real.pi := by
          rw [Nat.cast_sub hk.2.le]; field_simp; ring
        rw [harg, real_cot_add_int_mul_pi, real_cot_neg, neg_one_mul]
      simp_rw [hfac, prod_mul_distrib, prod_const, card_fin, hn.neg_one_pow, neg_one_mul, neg_neg]
  rw [zagierDedekindSum_def, show ∑ k ∈ Finset.Ioo 0 q,
      ∏ i : Fin n, Real.cot (Real.pi * ((p i : ℝ) * (k : ℝ)) / (q : ℝ)) = 0 by linarith, mul_zero]

/-- **Exact Zagier cotangent–Dedekind bridge**: for all $n \in \mathbb{N}$, $q > 0$, and
$p : \mathrm{Fin}\,n \to \mathbb{Z}$,
$s_{1,\dots,1}(q; p_0,\dots,p_{n-1}) = -\frac{1}{2^{n+1} q}\,d(q; p_0,\dots,p_{n-1}, 1)$
(where $\cot(m\pi) = 0$ on integer multiples of $\pi$; whenever $\gcd(|p_j|, q) = 1$, every
denominator $\sin(\pi p_j k / q)$ is nonzero by `GaussSum.sin_pi_mul_div_ne_zero_of_coprime`). -/
theorem higherDedekindSum_ones_eq_neg_zagierDedekindSum {n q : ℕ} (hq : 0 < q) (p : Fin n → ℤ) :
    (higherDedekindSum (fun _ : Fin (n + 1) ↦ 1) q p : ℝ) =
      -(1 / ((2 : ℝ) ^ (n + 1) * (q : ℝ))) * zagierDedekindSum q (Fin.snoc p 1) := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hodd1 : Odd (n + 1) := heven.add_one
    rw [higherDedekindSum_eq_zero_of_odd (by simpa using hodd1),
      zagierDedekindSum_eq_zero_of_odd hodd1]; simp
  · apply Complex.ofReal_injective
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hexp_split : ∀ (r : ℕ) (k : Fin n → Fin q),
        CircleMethod.stdExp ((r : ℝ) * ((∑ j : Fin n, p j * ((k j : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          ∏ j : Fin n,
            CircleMethod.stdExp (((p j * (r : ℤ) : ℤ) : ℝ) * ((k j : ℕ) : ℝ) / (q : ℝ)) := by
      intro r k
      simp_rw [CircleMethod.stdExp_def]
      rw [← Complex.exp_sum]
      congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    have hLHS : ((higherDedekindSum (fun _ : Fin (n + 1) ↦ 1) q p : ℚ) : ℂ) =
        Complex.I / (2 * (q : ℂ)) * ∑ r ∈ Finset.Ioo 0 q,
          (Real.cot (Real.pi * (r : ℝ) / (q : ℝ)) : ℂ) *
            ∏ j : Fin n, (-(Complex.I / 2) *
              (Real.cot (Real.pi * ((p j * (r : ℤ) : ℤ) : ℝ) / (q : ℝ)) : ℂ)) := by
      rw [higherDedekindSum_def]
      simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
      simp_rw [Rat.periodicBernoulli_one_div_eq_sum_cot_mul_stdExp hq,
        mul_left_comm _ (Complex.I / _), ← mul_sum]
      congr 1
      simp_rw [mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun r _ ↦ ?_
      simp_rw [mul_left_comm _ (Real.cot _ : ℂ), ← mul_sum]
      congr 1
      simp_rw [hexp_split r, ← prod_mul_distrib]
      rw [(Fintype.prod_sum fun j (a : Fin q) ↦
        (Rat.periodicBernoulli 1 (((a : ℕ) : ℚ) / (q : ℚ)) : ℂ) *
          CircleMethod.stdExp (((p j * (r : ℤ) : ℤ) : ℝ) * ((a : ℕ) : ℝ) / (q : ℝ))).symm]
      exact prod_congr rfl fun j _ ↦ Rat.sum_periodicBernoulli_one_mul_stdExp hq (p j * (r : ℤ))
    have hpow_I : Complex.I * (-(Complex.I / 2)) ^ n =
        -((-1 : ℂ) ^ ((n + 1) / 2)) / (2 : ℂ) ^ n := by
      have hdiv2 : 2 * ((n + 1) / 2) = n + 1 := Nat.mul_div_cancel' hodd.add_one.two_dvd
      have h_pow : (-Complex.I) ^ (n + 1) = (-1 : ℂ) ^ ((n + 1) / 2) := by
        calc (-Complex.I) ^ (n + 1) = (-Complex.I) ^ (2 * ((n + 1) / 2)) := by rw [hdiv2]
          _ = ((-Complex.I) ^ 2) ^ ((n + 1) / 2) := pow_mul _ _ _
          _ = (-1 : ℂ) ^ ((n + 1) / 2) := by rw [neg_sq, Complex.I_sq]
      rw [show (-(Complex.I / 2) : ℂ) ^ n = (-Complex.I) ^ n / (2 : ℂ) ^ n by
          rw [← neg_div, div_pow], ← mul_div_assoc,
        show Complex.I * (-Complex.I) ^ n = -((-Complex.I) ^ (n + 1)) by rw [pow_succ]; ring, h_pow]
    rw [Complex.ofReal_ratCast, hLHS]
    simp_rw [prod_mul_distrib, prod_const, card_fin]
    rw [zagierDedekindSum_snoc_one]
    have hmove : ∑ r ∈ Finset.Ioo 0 q, (Real.cot (Real.pi * (r : ℝ) / (q : ℝ)) : ℂ) *
          ((-(Complex.I / 2)) ^ n *
            ∏ j : Fin n, (Real.cot (Real.pi * ((p j * (r : ℤ) : ℤ) : ℝ) / (q : ℝ)) : ℂ)) =
        (-(Complex.I / 2)) ^ n * ∑ r ∈ Finset.Ioo 0 q,
          (Real.cot (Real.pi * (r : ℝ) / (q : ℝ)) : ℂ) *
            ∏ j : Fin n, (Real.cot (Real.pi * ((p j : ℝ) * (r : ℝ)) / (q : ℝ)) : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      have hcast : ∀ j : Fin n, ((p j * (r : ℤ) : ℤ) : ℝ) = (p j : ℝ) * (r : ℝ) := fun j ↦ by
        push_cast; rfl
      simp_rw [hcast]; ring
    rw [hmove, ← mul_assoc, show Complex.I / (2 * (q : ℂ)) * (-(Complex.I / 2)) ^ n =
        (Complex.I * (-(Complex.I / 2)) ^ n) / (2 * (q : ℂ)) by ring, hpow_I]
    push_cast
    rw [pow_succ']
    ring_nf

/-- Inverted Zagier cotangent–Dedekind relation: for all $n \in \mathbb{N}$, $q > 0$, and
$p : \mathrm{Fin}\,n \to \mathbb{Z}$,
$d(q; p_0, \dots, p_{n-1}, 1) = -2^{n+1} q\,s_{1,\dots,1}(q; p_0, \dots, p_{n-1})$. -/
theorem zagierDedekindSum_snoc_one_eq_neg_mul_higherDedekindSum {n q : ℕ} (hq : 0 < q)
    (p : Fin n → ℤ) :
    zagierDedekindSum q (Fin.snoc p 1) =
      -((2 : ℝ) ^ (n + 1) * (q : ℝ)) * (higherDedekindSum (fun _ : Fin (n + 1) ↦ 1) q p : ℝ) := by
  have h := higherDedekindSum_ones_eq_neg_zagierDedekindSum hq p
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [h]; field_simp

/-- Classical $2$-dimensional identification $d(q; a, 1) = -4 q\,s(a, q)$ for all $q > 0$ and
$a \in \mathbb{Z}$. -/
theorem zagierDedekindSum_two_eq_neg_four_mul_dedekindSum {q : ℕ} (hq : 0 < q) (a : ℤ) :
    zagierDedekindSum q ![a, 1] = -4 * (q : ℝ) * (TauCeti.dedekindSum a (q : ℤ) : ℝ) := by
  have h := zagierDedekindSum_snoc_one_eq_neg_mul_higherDedekindSum hq ![a]
  have hsnoc : Fin.snoc (![a] : Fin 1 → ℤ) 1 = ![a, 1] := by ext i; fin_cases i <;> rfl
  rw [hsnoc, higherDedekindSum_dim_two_ones] at h
  norm_num at h ⊢; exact h

/-- Concrete evaluation $s_{1, 1}(3; 1) = 1 / 18$. -/
theorem higherDedekindSum_two_ones_three_one :
    higherDedekindSum (fun _ : Fin 2 ↦ 1) 3 ![1] = 1 / 18 := by
  rw [higherDedekindSum_dim_two_ones, Nat.cast_ofNat, dedekindSum_one_three]

/-- Concrete evaluation $d(3; 1, 1) = -2 / 3$. -/
theorem zagierDedekindSum_three_one_one : zagierDedekindSum 3 ![1, 1] = -2 / 3 := by
  have h := zagierDedekindSum_two_eq_neg_four_mul_dedekindSum (q := 3) (by decide) 1
  rw [show ((3 : ℕ) : ℤ) = 3 by rfl, dedekindSum_one_three] at h
  norm_num at h ⊢; linarith

/-- Counterexample refuting the literal extra sign factor $(-1)^{n/2 + 1}$ in
Chae–Jun–Lee Eqs. (9) and (37) at $n = 2, q = 3, p_1 = 1$:
$s_{1,1}(3; 1) = 1/18 \ne -1/18 = \frac{(-1)^{2/2 + 1}}{2^2 \cdot 3} d(3; 1, 1)$. -/
theorem higherDedekindSum_two_ones_three_one_ne_literal_zagier :
    (higherDedekindSum (fun _ : Fin 2 ↦ 1) 3 ![1] : ℝ) ≠
      (-1 : ℝ) ^ (2 / 2 + 1) / ((2 : ℝ) ^ 2 * 3) * zagierDedekindSum 3 ![1, 1] := by
  rw [higherDedekindSum_two_ones_three_one, zagierDedekindSum_three_one_one]
  norm_num

end GaussSum
