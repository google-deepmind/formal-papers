module

public import PaperLib.Analysis.Complex.InnerFunction.BoundaryExtension
public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import PaperLib.Analysis.Complex.InnerFunction.SchurNevanlinnaRecursion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Potapov Normalization and Limit of the Schur–Nevanlinna Transfer Matrix

This module proves the Potapov $J$-unitary normalization and locally uniform convergence of the
Schur–Nevanlinna transfer matrices on the reflected complement
$\Omega = \{z \in \mathbb{C} \mid \forall \zeta \in \overline{\mathrm{range}(a)},\,
\bar\zeta z \ne 1\}$ under standard Lean axioms.

## Main declarations

- `PaperLib.Complex.exists_schurNevanlinna_potapov_limit`: Potapov-normalized finite-level and
  limit Schur–Nevanlinna transfer matrices, bounded holomorphic parameters $(a_H, b_H, c_H, d_H)$,
  one-parameter family $I : \mathbb{T} \to H^\infty_b(B(0, 1))$ with analytic continuation across
  $S(0, 1) \setminus \overline{\mathrm{range}(a)}$, $4\|B_0\|$-approximation bound, and full
  Nevanlinna parametrization.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology Complex
open scoped ComplexConjugate

namespace PaperLib.Complex

/-! ### Lightweight $2 \times 2$ complex matrices and Potapov product convergence -/

section Mat2Tools

private structure Mat2 where
  p : ℂ
  q : ℂ
  r : ℂ
  s : ℂ

private def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩
private def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩
private def Mat2.J : Mat2 := ⟨1, 0, 0, -1⟩
private def Mat2.add (a b : Mat2) : Mat2 := ⟨a.p + b.p, a.q + b.q, a.r + b.r, a.s + b.s⟩
private def Mat2.sub (a b : Mat2) : Mat2 := ⟨a.p - b.p, a.q - b.q, a.r - b.r, a.s - b.s⟩
private def Mat2.smul (c : ℂ) (a : Mat2) : Mat2 := ⟨c * a.p, c * a.q, c * a.r, c * a.s⟩
private def Mat2.mul (a b : Mat2) : Mat2 :=
  ⟨a.p * b.p + a.q * b.r, a.p * b.q + a.q * b.s,
   a.r * b.p + a.s * b.r, a.r * b.q + a.s * b.s⟩
private def Mat2.det (m : Mat2) : ℂ := m.p * m.s - m.q * m.r
private def Mat2.conjTrans (m : Mat2) : Mat2 := ⟨conj m.p, conj m.r, conj m.q, conj m.s⟩
private def Mat2.matNorm (m : Mat2) : ℝ := ‖m.p‖ + ‖m.q‖ + ‖m.r‖ + ‖m.s‖
private def Mat2.mobius (m : Mat2) (ω : ℂ) : ℂ := (m.p * ω + m.q) / (m.r * ω + m.s)

private lemma Mat2.ext_iff {a b : Mat2} :
    a = b ↔ a.p = b.p ∧ a.q = b.q ∧ a.r = b.r ∧ a.s = b.s := by cases a; cases b; simp
private lemma Mat2.mul_assoc_m (a b c : Mat2) : (a.mul b).mul c = a.mul (b.mul c) := by
  rw [Mat2.ext_iff]; simp only [Mat2.mul]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
private lemma Mat2.one_mul_m (a : Mat2) : Mat2.one.mul a = a := by
  rw [Mat2.ext_iff]; simp [Mat2.one, Mat2.mul]
private lemma Mat2.mul_one_m (a : Mat2) : a.mul Mat2.one = a := by
  rw [Mat2.ext_iff]; simp [Mat2.one, Mat2.mul]
private lemma Mat2.mul_sub_m (a b c : Mat2) : a.mul (b.sub c) = (a.mul b).sub (a.mul c) := by
  rw [Mat2.ext_iff]; simp only [Mat2.mul, Mat2.sub]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
private lemma Mat2.det_mul (a b : Mat2) : (a.mul b).det = a.det * b.det := by
  simp only [Mat2.det, Mat2.mul]; ring
private lemma Mat2.conjTrans_mul (a b : Mat2) :
    (a.mul b).conjTrans = b.conjTrans.mul a.conjTrans := by
  rw [Mat2.ext_iff]; simp only [Mat2.conjTrans, Mat2.mul, map_add, map_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
private lemma Mat2.matNorm_nonneg (m : Mat2) : 0 ≤ m.matNorm := by unfold Mat2.matNorm; positivity
private lemma Mat2.matNorm_zero : Mat2.zero.matNorm = 0 := by simp [Mat2.zero, Mat2.matNorm]
private lemma Mat2.matNorm_one : Mat2.one.matNorm = 2 := by simp [Mat2.one, Mat2.matNorm]; norm_num
private lemma Mat2.matNorm_add_le (a b : Mat2) : (a.add b).matNorm ≤ a.matNorm + b.matNorm := by
  simp only [Mat2.matNorm, Mat2.add]
  linarith [norm_add_le a.p b.p, norm_add_le a.q b.q, norm_add_le a.r b.r, norm_add_le a.s b.s]
private lemma Mat2.matNorm_smul (c : ℂ) (a : Mat2) : (a.smul c).matNorm = ‖c‖ * a.matNorm := by
  simp only [Mat2.matNorm, Mat2.smul, norm_mul]; ring
private lemma Mat2.matNorm_mul_le (a b : Mat2) : (a.mul b).matNorm ≤ a.matNorm * b.matNorm := by
  simp only [Mat2.matNorm, Mat2.mul]
  have h1 := (norm_add_le (a.p * b.p) (a.q * b.r)).trans_eq (by rw [norm_mul, norm_mul])
  have h2 := (norm_add_le (a.p * b.q) (a.q * b.s)).trans_eq (by rw [norm_mul, norm_mul])
  have h3 := (norm_add_le (a.r * b.p) (a.s * b.r)).trans_eq (by rw [norm_mul, norm_mul])
  have h4 := (norm_add_le (a.r * b.q) (a.s * b.s)).trans_eq (by rw [norm_mul, norm_mul])
  nlinarith [norm_nonneg a.p, norm_nonneg a.q, norm_nonneg a.r, norm_nonneg a.s,
    norm_nonneg b.p, norm_nonneg b.q, norm_nonneg b.r, norm_nonneg b.s]
private lemma Mat2.norm_entry_le_matNorm (m : Mat2) :
    ‖m.p‖ ≤ m.matNorm ∧ ‖m.q‖ ≤ m.matNorm ∧ ‖m.r‖ ≤ m.matNorm ∧ ‖m.s‖ ≤ m.matNorm := by
  simp only [Mat2.matNorm]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [norm_nonneg m.p, norm_nonneg m.q, norm_nonneg m.r,
    norm_nonneg m.s]

private def Mat2.IsJUnitary (m : Mat2) : Prop :=
  m.conjTrans.mul (Mat2.J.mul m) = Mat2.J ∧ m.mul (Mat2.J.mul m.conjTrans) = Mat2.J

private def Mat2.IsJContractive (m : Mat2) : Prop :=
  (∀ v₁ v₂ : ℂ, ‖m.p * v₁ + m.q * v₂‖ ^ 2 - ‖m.r * v₁ + m.s * v₂‖ ^ 2 ≤
    ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2) ∧
  (∀ v₁ v₂ : ℂ, ‖conj m.p * v₁ + conj m.r * v₂‖ ^ 2 - ‖conj m.q * v₁ + conj m.s * v₂‖ ^ 2 ≤
    ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2)

private lemma Mat2.isJUnitary_one : Mat2.one.IsJUnitary := by
  refine ⟨?_, ?_⟩ <;> rw [Mat2.ext_iff] <;> simp [Mat2.one, Mat2.J, Mat2.mul, Mat2.conjTrans]

private lemma Mat2.isJUnitary_mul {a b : Mat2} (ha : a.IsJUnitary) (hb : b.IsJUnitary) :
    (a.mul b).IsJUnitary := by
  refine ⟨?_, ?_⟩
  · calc (a.mul b).conjTrans.mul (Mat2.J.mul (a.mul b))
        = b.conjTrans.mul ((a.conjTrans.mul (Mat2.J.mul a)).mul b) := by
            rw [Mat2.conjTrans_mul]; simp only [Mat2.mul_assoc_m]
      _ = b.conjTrans.mul (Mat2.J.mul b) := by rw [ha.1]
      _ = Mat2.J := hb.1
  · calc (a.mul b).mul (Mat2.J.mul (a.mul b).conjTrans)
        = a.mul ((b.mul (Mat2.J.mul b.conjTrans)).mul a.conjTrans) := by
            rw [Mat2.conjTrans_mul]; simp only [Mat2.mul_assoc_m]
      _ = a.mul (Mat2.J.mul a.conjTrans) := by rw [hb.2]
      _ = Mat2.J := ha.2

private lemma Mat2.isJContractive_one : Mat2.one.IsJContractive := by
  refine ⟨fun v₁ v₂ ↦ ?_, fun v₁ v₂ ↦ ?_⟩ <;> simp [Mat2.one]

private lemma Mat2.isJContractive_mul {a b : Mat2}
    (ha : a.IsJContractive) (hb : b.IsJContractive) : (a.mul b).IsJContractive := by
  refine ⟨fun v₁ v₂ ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · have h1 := ha.1 (b.p * v₁ + b.q * v₂) (b.r * v₁ + b.s * v₂)
    have h2 := hb.1 v₁ v₂
    have hp : (a.mul b).p * v₁ + (a.mul b).q * v₂ =
        a.p * (b.p * v₁ + b.q * v₂) + a.q * (b.r * v₁ + b.s * v₂) := by simp only [Mat2.mul]; ring
    have hr : (a.mul b).r * v₁ + (a.mul b).s * v₂ =
        a.r * (b.p * v₁ + b.q * v₂) + a.s * (b.r * v₁ + b.s * v₂) := by simp only [Mat2.mul]; ring
    rw [hp, hr]; linarith
  · have h1 := hb.2 (conj a.p * v₁ + conj a.r * v₂) (conj a.q * v₁ + conj a.s * v₂)
    have h2 := ha.2 v₁ v₂
    have hp : conj (a.mul b).p * v₁ + conj (a.mul b).r * v₂ =
        conj b.p * (conj a.p * v₁ + conj a.r * v₂) +
          conj b.r * (conj a.q * v₁ + conj a.s * v₂) := by
      simp only [Mat2.mul, map_add, map_mul]; ring
    have hq : conj (a.mul b).q * v₁ + conj (a.mul b).s * v₂ =
        conj b.q * (conj a.p * v₁ + conj a.r * v₂) +
          conj b.s * (conj a.q * v₁ + conj a.s * v₂) := by
      simp only [Mat2.mul, map_add, map_mul]; ring
    rw [hp, hq]; linarith

private lemma complex_norm_sq_eq_conj_mul (z : ℂ) : (‖z‖ ^ 2 : ℂ) = conj z * z := by
  rw [Complex.conj_mul']

private lemma Mat2.IsJUnitary.quad_eq {m : Mat2} (hm : m.IsJUnitary) (v₁ v₂ : ℂ) :
    ‖m.p * v₁ + m.q * v₂‖ ^ 2 - ‖m.r * v₁ + m.s * v₂‖ ^ 2 = ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2 := by
  rcases Mat2.ext_iff.mp hm.1 with ⟨h11, h12, h21, h22⟩
  simp only [Mat2.conjTrans, Mat2.J, Mat2.mul] at h11 h12 h21 h22
  apply Complex.ofReal_injective; push_cast
  simp only [complex_norm_sq_eq_conj_mul, map_add, map_mul]
  linear_combination (conj v₁ * v₁) * h11 + (conj v₁ * v₂) * h12 +
    (conj v₂ * v₁) * h21 + (conj v₂ * v₂) * h22

private lemma Mat2.IsJUnitary.quad_conj_eq {m : Mat2} (hm : m.IsJUnitary) (v₁ v₂ : ℂ) :
    ‖conj m.p * v₁ + conj m.r * v₂‖ ^ 2 - ‖conj m.q * v₁ + conj m.s * v₂‖ ^ 2 =
      ‖v₁‖ ^ 2 - ‖v₂‖ ^ 2 := by
  rcases Mat2.ext_iff.mp hm.2 with ⟨h11, h12, h21, h22⟩
  simp only [Mat2.conjTrans, Mat2.J, Mat2.mul] at h11 h12 h21 h22
  apply Complex.ofReal_injective; push_cast
  simp only [complex_norm_sq_eq_conj_mul, map_add, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  linear_combination (conj v₁ * v₁) * h11 + (conj v₁ * v₂) * h12 +
    (conj v₂ * v₁) * h21 + (conj v₂ * v₂) * h22

private lemma Mat2.IsJUnitary.isJContractive {m : Mat2} (hm : m.IsJUnitary) : m.IsJContractive :=
  ⟨fun v₁ v₂ ↦ (hm.quad_eq v₁ v₂).le, fun v₁ v₂ ↦ (hm.quad_conj_eq v₁ v₂).le⟩

private lemma Mat2.IsJContractive.one_le_norm_s_sq_sub_norm_r_sq {m : Mat2}
    (hm : m.IsJContractive) : 1 ≤ ‖m.s‖ ^ 2 - ‖m.r‖ ^ 2 := by
  have h := hm.2 0 1
  simp only [mul_zero, zero_add, mul_one, norm_conj, norm_zero, norm_one] at h; linarith

private lemma Mat2.IsJContractive.one_le_norm_s_sq_sub_norm_q_sq {m : Mat2}
    (hm : m.IsJContractive) : 1 ≤ ‖m.s‖ ^ 2 - ‖m.q‖ ^ 2 := by
  have h := hm.1 0 1
  simp only [mul_zero, zero_add, mul_one, norm_zero, norm_one] at h; linarith

private lemma Mat2.IsJContractive.norm_p_le_norm_s {m : Mat2} (hm : m.IsJContractive) :
    ‖m.p‖ ≤ ‖m.s‖ := by
  have h1 := hm.1 1 0
  simp only [mul_one, mul_zero, add_zero, norm_one, norm_zero] at h1
  have h2 := hm.one_le_norm_s_sq_sub_norm_r_sq
  nlinarith [norm_nonneg m.p, norm_nonneg m.s]

private lemma Mat2.IsJContractive.norm_r_lt_norm_s {m : Mat2} (hm : m.IsJContractive) :
    ‖m.r‖ < ‖m.s‖ := by
  have h := hm.one_le_norm_s_sq_sub_norm_r_sq; nlinarith [norm_nonneg m.r, norm_nonneg m.s]

private lemma Mat2.IsJContractive.den_ne_zero {m : Mat2} (hm : m.IsJContractive)
    {ω : ℂ} (hω : ‖ω‖ ≤ 1) : m.r * ω + m.s ≠ 0 := by
  intro h0
  have hle : ‖m.s‖ ≤ ‖m.r‖ := by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg m.r) hω
  linarith [hm.norm_r_lt_norm_s]

private lemma Mat2.IsJContractive.norm_mobius_le_one {m : Mat2} (hm : m.IsJContractive)
    {ω : ℂ} (hω : ‖ω‖ ≤ 1) : ‖m.mobius ω‖ ≤ 1 := by
  have hden : 0 < ‖m.r * ω + m.s‖ := norm_pos_iff.mpr (hm.den_ne_zero hω)
  have hq := hm.1 ω 1
  simp only [mul_one, norm_one, one_pow] at hq
  have hle : ‖m.p * ω + m.q‖ ≤ ‖m.r * ω + m.s‖ := by
    nlinarith [norm_nonneg ω, norm_nonneg (m.p * ω + m.q), hden]
  rw [Mat2.mobius, norm_div]; exact (div_le_one hden).mpr hle

private lemma Mat2.IsJUnitary.norm_s_sq_sub_norm_r_sq {m : Mat2} (hm : m.IsJUnitary) :
    ‖m.s‖ ^ 2 - ‖m.r‖ ^ 2 = 1 := by
  have h := hm.quad_conj_eq 0 1
  simp only [mul_zero, zero_add, mul_one, norm_conj, norm_zero, norm_one] at h; linarith

private lemma Mat2.IsJUnitary.norm_mobius_eq_one {m : Mat2} (hm : m.IsJUnitary)
    {ω : ℂ} (hω : ‖ω‖ = 1) : ‖m.mobius ω‖ = 1 := by
  have hden : 0 < ‖m.r * ω + m.s‖ := norm_pos_iff.mpr (hm.isJContractive.den_ne_zero hω.le)
  have hq := hm.quad_eq ω 1
  simp only [mul_one, hω, norm_one, one_pow, sub_self] at hq
  have heq : ‖m.p * ω + m.q‖ = ‖m.r * ω + m.s‖ := by
    nlinarith [norm_nonneg (m.p * ω + m.q), hden]
  rw [Mat2.mobius, norm_div, heq, div_self hden.ne']

private lemma Mat2.mobius_mul {a b : Mat2} {ω : ℂ} (hb : b.r * ω + b.s ≠ 0) :
    (a.mul b).mobius ω = a.mobius (b.mobius ω) := by
  simp only [Mat2.mobius, Mat2.mul]
  by_cases ha : a.r * ((b.p * ω + b.q) / (b.r * ω + b.s)) + a.s = 0
  · have hden0 : (a.r * b.p + a.s * b.r) * ω + (a.r * b.q + a.s * b.s) = 0 := by
      have h1 := congrArg (· * (b.r * ω + b.s)) ha
      simp only [zero_mul] at h1
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hb] at h1
      linear_combination h1
    rw [ha, hden0, div_zero, div_zero]
  · field_simp [hb, ha]; ring

private lemma Mat2.mobius_sub {m : Mat2} {ω₁ ω₂ : ℂ}
    (h₁ : m.r * ω₁ + m.s ≠ 0) (h₂ : m.r * ω₂ + m.s ≠ 0) :
    m.mobius ω₁ - m.mobius ω₂ =
      m.det * (ω₁ - ω₂) / ((m.r * ω₁ + m.s) * (m.r * ω₂ + m.s)) := by
  simp only [Mat2.mobius, Mat2.det]; rw [div_sub_div _ _ h₁ h₂]; congr 1; ring

private def matProd (E : ℕ → Mat2) : ℕ → Mat2
  | 0 => Mat2.one
  | n + 1 => (matProd E n).mul (Mat2.one.add (E n))

private def matProdRange (E : ℕ → Mat2) (m : ℕ) : ℕ → Mat2
  | 0 => Mat2.one
  | k + 1 => (matProdRange E m k).mul (Mat2.one.add (E (m + k)))

private lemma matProd_add (E : ℕ → Mat2) (m k : ℕ) :
    matProd E (m + k) = (matProd E m).mul (matProdRange E m k) := by
  induction k with
  | zero => simp [matProdRange, Mat2.mul_one_m]
  | succ k ih => rw [← Nat.add_assoc, matProd, matProdRange, ih, Mat2.mul_assoc_m]

private lemma matNorm_matProdRange_sub_one_le (E : ℕ → Mat2) (u : ℕ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hE : ∀ j, (E j).matNorm ≤ u j) (m k : ℕ) :
    ((matProdRange E m k).sub Mat2.one).matNorm ≤
      Real.exp (∑ j ∈ Finset.range k, u (m + j)) - 1 := by
  induction k with
  | zero =>
    have h0 : Mat2.one.sub Mat2.one = Mat2.zero := by
      rw [Mat2.ext_iff]; simp [Mat2.one, Mat2.sub, Mat2.zero]
    simp [matProdRange, h0, Mat2.matNorm_zero]
  | succ k ih =>
    set D := (matProdRange E m k).sub Mat2.one
    have hstep : (matProdRange E m (k + 1)).sub Mat2.one =
        (D.add (E (m + k))).add (D.mul (E (m + k))) := by
      rw [matProdRange, Mat2.ext_iff]; simp only [D, Mat2.mul, Mat2.add, Mat2.sub, Mat2.one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    have hnorm : ((matProdRange E m (k + 1)).sub Mat2.one).matNorm ≤
        D.matNorm + u (m + k) + D.matNorm * u (m + k) := by
      rw [hstep]
      have h1 := Mat2.matNorm_add_le (D.add (E (m + k))) (D.mul (E (m + k)))
      have h2 := Mat2.matNorm_add_le D (E (m + k))
      have h3 := Mat2.matNorm_mul_le D (E (m + k))
      have h4 := hE (m + k)
      nlinarith [Mat2.matNorm_nonneg D]
    have hprod : (D.matNorm + 1) * (1 + u (m + k)) ≤
        Real.exp (∑ j ∈ Finset.range k, u (m + j)) * Real.exp (u (m + k)) :=
      mul_le_mul (by linarith) (by linarith [Real.add_one_le_exp (u (m + k))])
        (by linarith [hu (m + k)]) (Real.exp_pos _).le
    rw [Finset.sum_range_succ, Real.exp_add]; linarith

private lemma matNorm_matProd_le (E : ℕ → Mat2) (u : ℕ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hE : ∀ j, (E j).matNorm ≤ u j) (hsum : Summable u) (m : ℕ) :
    (matProd E m).matNorm ≤ 1 + Real.exp (∑' j, u j) := by
  have heq : matProd E m = ((matProdRange E 0 m).sub Mat2.one).add Mat2.one := by
    have h0 : matProd E m = matProdRange E 0 m := by
      simpa [matProd, Mat2.one_mul_m] using matProd_add E 0 m
    rw [h0, Mat2.ext_iff]; simp [Mat2.add, Mat2.sub]
  have h1 := matNorm_matProdRange_sub_one_le E u hu hE 0 m
  simp only [zero_add] at h1
  have h3 := Mat2.matNorm_add_le ((matProdRange E 0 m).sub Mat2.one) Mat2.one
  rw [← heq, Mat2.matNorm_one] at h3
  linarith [Real.exp_le_exp.mpr (hsum.sum_le_tsum (Finset.range m) fun j _ ↦ hu j)]

private lemma exists_holomorphic_limit_matProd {Ω : Set ℂ} (hΩ : IsOpen Ω) (E : ℕ → ℂ → Mat2)
    (hE_hol : ∀ k, DifferentiableOn ℂ (fun z ↦ (E k z).p) Ω ∧
      DifferentiableOn ℂ (fun z ↦ (E k z).q) Ω ∧
      DifferentiableOn ℂ (fun z ↦ (E k z).r) Ω ∧
      DifferentiableOn ℂ (fun z ↦ (E k z).s) Ω)
    (hE_bd : ∀ K ⊆ Ω, IsCompact K →
      ∃ u : ℕ → ℝ, (∀ k, 0 ≤ u k) ∧ Summable u ∧ ∀ k, ∀ z ∈ K, (E k z).matNorm ≤ u k) :
    ∃ W : ℂ → Mat2,
      (DifferentiableOn ℂ (fun z ↦ (W z).p) Ω ∧ DifferentiableOn ℂ (fun z ↦ (W z).q) Ω ∧
       DifferentiableOn ℂ (fun z ↦ (W z).r) Ω ∧ DifferentiableOn ℂ (fun z ↦ (W z).s) Ω) ∧
      TendstoLocallyUniformlyOn (fun N z ↦ (matProd (fun k ↦ E k z) N).p)
        (fun z ↦ (W z).p) atTop Ω ∧
      TendstoLocallyUniformlyOn (fun N z ↦ (matProd (fun k ↦ E k z) N).q)
        (fun z ↦ (W z).q) atTop Ω ∧
      TendstoLocallyUniformlyOn (fun N z ↦ (matProd (fun k ↦ E k z) N).r)
        (fun z ↦ (W z).r) atTop Ω ∧
      TendstoLocallyUniformlyOn (fun N z ↦ (matProd (fun k ↦ E k z) N).s)
        (fun z ↦ (W z).s) atTop Ω := by
  have hP_hol : ∀ N, DifferentiableOn ℂ (fun z ↦ (matProd (fun k ↦ E k z) N).p) Ω ∧
      DifferentiableOn ℂ (fun z ↦ (matProd (fun k ↦ E k z) N).q) Ω ∧
      DifferentiableOn ℂ (fun z ↦ (matProd (fun k ↦ E k z) N).r) Ω ∧
      DifferentiableOn ℂ (fun z ↦ (matProd (fun k ↦ E k z) N).s) Ω := by
    intro N
    induction N with
    | zero =>
      exact ⟨differentiableOn_const _, differentiableOn_const _,
        differentiableOn_const _, differentiableOn_const _⟩
    | succ N ih =>
      rcases ih with ⟨hp, hq, hr, hs⟩; rcases hE_hol N with ⟨ep, eq, er, es⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [matProd, Mat2.mul, Mat2.add, Mat2.one]
      · exact (hp.mul ((differentiableOn_const 1).add ep)).add
          (hq.mul ((differentiableOn_const 0).add er))
      · exact (hp.mul ((differentiableOn_const 0).add eq)).add
          (hq.mul ((differentiableOn_const 1).add es))
      · exact (hr.mul ((differentiableOn_const 1).add ep)).add
          (hs.mul ((differentiableOn_const 0).add er))
      · exact (hr.mul ((differentiableOn_const 0).add eq)).add
          (hs.mul ((differentiableOn_const 1).add es))
  have hcauchy_on : ∀ K ⊆ Ω, IsCompact K → ∀ ε > 0, ∃ N₀, ∀ m ≥ N₀, ∀ n ≥ m, ∀ z ∈ K,
      ((matProd (fun k ↦ E k z) n).sub (matProd (fun k ↦ E k z) m)).matNorm < ε := by
    intro K hKΩ hKc ε hε
    obtain ⟨u, hu_nn, hu_sum, hE_le⟩ := hE_bd K hKΩ hKc
    set C : ℝ := 1 + Real.exp (∑' j, u j)
    have hC_pos : 0 < C := by positivity
    have htend : Tendsto (fun m ↦ ∑' j, u (m + j)) atTop (𝓝 0) := by
      simpa [add_comm] using tendsto_sum_nat_add u
    have hlim_exp : Tendsto (fun m ↦ C * (Real.exp (∑' j, u (m + j)) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ Real.exp (∑' j, u (m + j)) - 1) atTop (𝓝 (Real.exp 0 - 1)) :=
        (Real.continuous_exp.tendsto 0 |>.comp htend).sub tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := C)).mul h1
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim_exp ε hε
    refine ⟨N₀, fun m hm n hmn z hzK ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hsub : (matProd (fun j ↦ E j z) (m + k)).sub (matProd (fun j ↦ E j z) m) =
        (matProd (fun j ↦ E j z) m).mul ((matProdRange (fun j ↦ E j z) m k).sub Mat2.one) := by
      rw [matProd_add, Mat2.mul_sub_m, Mat2.mul_one_m]
    have hsum_tail : Summable (fun j ↦ u (m + j)) := by
      simpa [add_comm] using (summable_nat_add_iff m).mpr hu_sum
    have h4 : ∑ j ∈ Finset.range k, u (m + j) ≤ ∑' j, u (m + j) :=
      hsum_tail.sum_le_tsum _ fun j _ ↦ hu_nn _
    have htsum_nn : 0 ≤ ∑' j, u (m + j) := tsum_nonneg fun j ↦ hu_nn (m + j)
    have htail_nn : 0 ≤ Real.exp (∑' j, u (m + j)) - 1 := by linarith [Real.one_le_exp htsum_nn]
    have hbd_m := hN₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_pos.le htail_nn)] at hbd_m
    rw [hsub]
    calc ((matProd (fun j ↦ E j z) m).mul
            ((matProdRange (fun j ↦ E j z) m k).sub Mat2.one)).matNorm
        ≤ (matProd (fun j ↦ E j z) m).matNorm *
            ((matProdRange (fun j ↦ E j z) m k).sub Mat2.one).matNorm := Mat2.matNorm_mul_le _ _
      _ ≤ C * (Real.exp (∑' j, u (m + j)) - 1) :=
          mul_le_mul (matNorm_matProd_le _ u hu_nn (fun j ↦ hE_le j z hzK) hu_sum m)
            ((matNorm_matProdRange_sub_one_le _ u hu_nn (fun j ↦ hE_le j z hzK) m k).trans
              (by linarith [Real.exp_le_exp.mpr h4]))
            (Mat2.matNorm_nonneg _) hC_pos.le
      _ < ε := hbd_m
  have hex_entry : ∀ (proj : Mat2 → ℂ)
      (hproj_sub : ∀ a b, ‖proj a - proj b‖ ≤ (a.sub b).matNorm)
      (hproj_hol : ∀ N, DifferentiableOn ℂ (fun z ↦ proj (matProd (fun k ↦ E k z) N)) Ω),
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧
        TendstoLocallyUniformlyOn (fun N z ↦ proj (matProd (fun k ↦ E k z) N)) F atTop Ω := by
    intro proj hproj_sub hproj_hol
    have hpt : ∀ z ∈ Ω, ∃ L : ℂ,
        Tendsto (fun N ↦ proj (matProd (fun k ↦ E k z) N)) atTop (𝓝 L) := fun z hz ↦
      cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := hcauchy_on {z} (singleton_subset_iff.mpr hz) isCompact_singleton ε hε
        refine ⟨N₀, fun m hm n hn ↦ ?_⟩
        rcases le_total m n with hmn | hnm
        · rw [dist_eq_norm, norm_sub_rev]
          exact (hproj_sub _ _).trans_lt (hN₀ m hm n hmn z (mem_singleton z))
        · rw [dist_eq_norm]
          exact (hproj_sub _ _).trans_lt (hN₀ n hn m hnm z (mem_singleton z)))
    classical
    let F : ℂ → ℂ := fun z ↦ if h : z ∈ Ω then (hpt z h).choose else 0
    have hF_pt : ∀ z ∈ Ω, Tendsto (fun N ↦ proj (matProd (fun k ↦ E k z) N)) atTop (𝓝 (F z)) :=
      fun z hz ↦ by simp only [F, hz, ↓reduceDIte]; exact (hpt z hz).choose_spec
    have hloc : TendstoLocallyUniformlyOn
        (fun N z ↦ proj (matProd (fun k ↦ E k z) N)) F atTop Ω := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
      intro K hKΩ hKc; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hcauchy_on K hKΩ hKc (ε / 2) (half_pos hε)
      refine eventually_atTop.mpr ⟨N₀, fun m hm z hzK ↦ ?_⟩
      have hle : dist (F z) (proj (matProd (fun k ↦ E k z) m)) ≤ ε / 2 :=
        le_of_tendsto ((hF_pt z (hKΩ hzK)).dist tendsto_const_nhds)
          (eventually_atTop.mpr ⟨m, fun n hn ↦ by
            rw [dist_eq_norm]; exact ((hproj_sub _ _).trans_lt (hN₀ m hm n hn z hzK)).le⟩)
      linarith
    exact ⟨F, hloc.differentiableOn (Eventually.of_forall hproj_hol) hΩ, hloc⟩
  obtain ⟨Fp, hFp_hol, hFp_lim⟩ := hex_entry Mat2.p
    (fun a b ↦ (Mat2.norm_entry_le_matNorm (a.sub b)).1) (fun N ↦ (hP_hol N).1)
  obtain ⟨Fq, hFq_hol, hFq_lim⟩ := hex_entry Mat2.q
    (fun a b ↦ (Mat2.norm_entry_le_matNorm (a.sub b)).2.1) (fun N ↦ (hP_hol N).2.1)
  obtain ⟨Fr, hFr_hol, hFr_lim⟩ := hex_entry Mat2.r
    (fun a b ↦ (Mat2.norm_entry_le_matNorm (a.sub b)).2.2.1) (fun N ↦ (hP_hol N).2.2.1)
  obtain ⟨Fs, hFs_hol, hFs_lim⟩ := hex_entry Mat2.s
    (fun a b ↦ (Mat2.norm_entry_le_matNorm (a.sub b)).2.2.2) (fun N ↦ (hP_hol N).2.2.2)
  exact ⟨fun z ↦ ⟨Fp z, Fq z, Fr z, Fs z⟩,
    ⟨hFp_hol, hFq_hol, hFr_hol, hFs_hol⟩, hFp_lim, hFq_lim, hFr_lim, hFs_lim⟩

end Mat2Tools

/-! ### $J$-inverses, Weyl-disk bounds, and Potapov factor algebra -/

section PotapovMat2

private def Mat2.jInv (m : Mat2) : Mat2 := Mat2.J.mul (m.conjTrans.mul Mat2.J)
private def Mat2.jForm (m : Mat2) : Mat2 := m.mul (Mat2.J.mul m.conjTrans)
private def schurConst (w : ℂ) : Mat2 :=
  Mat2.smul ((Real.sqrt (1 - ‖w‖ ^ 2) : ℂ)⁻¹) ⟨1, w, conj w, 1⟩
private def diagFactor (b : ℂ) : Mat2 := ⟨b, 0, 0, 1⟩
private def projE11 : Mat2 := ⟨1, 0, 0, 0⟩

private lemma Mat2.J_mul_J : Mat2.J.mul Mat2.J = Mat2.one := by
  rw [Mat2.ext_iff]; simp [Mat2.J, Mat2.one, Mat2.mul]
private lemma Mat2.IsJUnitary.jInv_mul {m : Mat2} (hm : m.IsJUnitary) :
    m.jInv.mul m = Mat2.one := by
  simp only [Mat2.jInv, Mat2.mul_assoc_m]; rw [hm.1, Mat2.J_mul_J]
private lemma Mat2.IsJUnitary.mul_jInv {m : Mat2} (hm : m.IsJUnitary) :
    m.mul m.jInv = Mat2.one := by
  simp only [Mat2.jInv, ← Mat2.mul_assoc_m]; rw [Mat2.mul_assoc_m m, hm.2, Mat2.J_mul_J]
private lemma Mat2.det_jInv (m : Mat2) : m.jInv.det = conj m.det := by
  simp only [Mat2.jInv, Mat2.J, Mat2.conjTrans, Mat2.mul, Mat2.det, map_sub, map_mul]; ring

private lemma Mat2.IsJUnitary.jInv {m : Mat2} (hm : m.IsJUnitary) : m.jInv.IsJUnitary := by
  have hct : m.jInv.conjTrans = Mat2.J.mul (m.mul Mat2.J) := by
    rw [Mat2.ext_iff]; simp only [Mat2.jInv, Mat2.conjTrans, Mat2.J, Mat2.mul, map_add, map_mul,
      map_neg, map_zero, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨?_, ?_⟩
  · calc m.jInv.conjTrans.mul (Mat2.J.mul m.jInv)
        = Mat2.J.mul ((m.mul ((Mat2.J.mul Mat2.J).mul (Mat2.J.mul m.conjTrans))).mul Mat2.J) := by
            rw [hct]; simp only [Mat2.jInv, Mat2.mul_assoc_m]
      _ = Mat2.J := by rw [Mat2.J_mul_J, Mat2.one_mul_m, hm.2, Mat2.J_mul_J, Mat2.mul_one_m]
  · calc m.jInv.mul (Mat2.J.mul m.jInv.conjTrans)
        = Mat2.J.mul ((m.conjTrans.mul ((Mat2.J.mul Mat2.J).mul (Mat2.J.mul m))).mul Mat2.J) := by
            rw [hct]; simp only [Mat2.jInv, Mat2.mul_assoc_m]
      _ = Mat2.J := by rw [Mat2.J_mul_J, Mat2.one_mul_m, hm.1, Mat2.J_mul_J, Mat2.mul_one_m]

private lemma Mat2.IsJUnitary.p_q_eq_det_mul_conj {m : Mat2} (hm : m.IsJUnitary) :
    m.p = m.det * conj m.s ∧ m.q = m.det * conj m.r := by
  let adj : Mat2 := ⟨m.s, -m.q, -m.r, m.p⟩
  have hadj : m.mul adj = Mat2.smul m.det Mat2.one := by
    rw [Mat2.ext_iff]; simp only [adj, Mat2.mul, Mat2.smul, Mat2.one, Mat2.det]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have heq : adj = Mat2.smul m.det m.jInv := by
    rw [← Mat2.one_mul_m adj, ← hm.jInv_mul, Mat2.mul_assoc_m, hadj, Mat2.ext_iff]
    simp only [Mat2.mul, Mat2.smul, Mat2.one]; exact ⟨by ring, by ring, by ring, by ring⟩
  rcases Mat2.ext_iff.mp heq with ⟨_, hq, _, hp⟩
  simp only [adj, Mat2.smul, Mat2.jInv, Mat2.J, Mat2.conjTrans, Mat2.mul] at hq hp
  exact ⟨by linear_combination hp, by linear_combination -hq⟩

private lemma Mat2.IsJContractive.norm_mobius_sub_mobius_le {m : Mat2} (hm : m.IsJContractive)
    {ω₁ ω₂ : ℂ} (h₁ : ‖ω₁‖ ≤ 1) (h₂ : ‖ω₂‖ ≤ 1) :
    ‖m.mobius ω₁ - m.mobius ω₂‖ ≤ 2 * ‖m.det‖ / (‖m.s‖ ^ 2 - ‖m.r‖ ^ 2) := by
  set D : ℝ := ‖m.s‖ ^ 2 - ‖m.r‖ ^ 2; have hD : 0 < D := by
    linarith [hm.one_le_norm_s_sq_sub_norm_r_sq]
  set c : ℂ := (m.q * conj m.s - m.p * conj m.r) / (D : ℂ)
  have hrad : ∀ ω : ℂ, ‖ω‖ ≤ 1 → ‖m.mobius ω - c‖ ≤ ‖m.det‖ / D := fun ω hω ↦ by
    have hden := hm.den_ne_zero hω
    have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    have hD_eq : (D : ℂ) = conj m.s * m.s - conj m.r * m.r := by
      dsimp only [D]; push_cast; simp only [complex_norm_sq_eq_conj_mul]
    have hid : m.mobius ω - c =
      (m.det / (D : ℂ)) * ((conj m.s * ω + conj m.r) / (m.r * ω + m.s)) := by
      simp only [Mat2.mobius, Mat2.det, c]
      rw [div_sub_div _ _ hden hD_ne, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hden hD_ne) (mul_ne_zero hD_ne hden)]
      linear_combination (m.p * ω + m.q) * (D : ℂ) * (m.r * ω + m.s) * hD_eq
    have hdiff_sq : ‖m.r * ω + m.s‖ ^ 2 - ‖conj m.s * ω + conj m.r‖ ^ 2 = D * (1 - ‖ω‖ ^ 2) := by
      apply Complex.ofReal_injective; push_cast
      simp only [hD_eq, complex_norm_sq_eq_conj_mul, map_add, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    rw [hid, norm_mul, norm_div, Complex.norm_of_nonneg hD.le]
    refine mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hD.le) ?_
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
    nlinarith [mul_nonneg hD.le (show 0 ≤ 1 - ‖ω‖ ^ 2 by nlinarith [norm_nonneg ω]),
      norm_nonneg (conj m.s * ω + conj m.r), norm_nonneg (m.r * ω + m.s)]
  calc ‖m.mobius ω₁ - m.mobius ω₂‖ = ‖(m.mobius ω₁ - c) - (m.mobius ω₂ - c)‖ := by ring_nf
    _ ≤ ‖m.mobius ω₁ - c‖ + ‖m.mobius ω₂ - c‖ := norm_sub_le _ _
    _ ≤ ‖m.det‖ / D + ‖m.det‖ / D := add_le_add (hrad ω₁ h₁) (hrad ω₂ h₂)
    _ = 2 * ‖m.det‖ / D := by ring

private lemma Mat2.IsJContractive.norm_mobius_sub_mobius_zero_le {m : Mat2}
    (hm : m.IsJContractive) {ω : ℂ} (hω : ‖ω‖ ≤ 1) : ‖m.mobius ω - m.mobius 0‖ ≤ 2 * ‖m.det‖ :=
  (hm.norm_mobius_sub_mobius_le hω (by simp)).trans
    (div_le_self (by positivity) hm.one_le_norm_s_sq_sub_norm_r_sq)

private lemma schurConst_isJUnitary {w : ℂ} (hw : ‖w‖ < 1) : (schurConst w).IsJUnitary := by
  set c : ℂ := (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ)⁻¹; have hpos : 0 < 1 - ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg w]
  have hc_conj : conj c = c := by simp [c]
  have hc_sq : c * c * (1 - conj w * w) = 1 := by
    rw [show (1 - conj w * w : ℂ) =
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) by rw [Complex.conj_mul']; push_cast; ring,
      show c * c = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ by
        dsimp only [c]; rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
  refine ⟨?_, ?_⟩ <;> rw [show schurConst w =
    Mat2.smul c ⟨1, w, conj w, 1⟩ from rfl, Mat2.ext_iff] <;>
    simp only [Mat2.smul, Mat2.conjTrans, Mat2.J, Mat2.mul, map_mul, map_one, hc_conj,
      RingHomCompTriple.comp_apply, RingHom.id_apply] <;>
    exact ⟨by linear_combination hc_sq, by ring, by ring, by linear_combination -hc_sq⟩

private lemma schurConst_det {w : ℂ} (hw : ‖w‖ < 1) : (schurConst w).det = 1 := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  simp only [schurConst, Mat2.smul, Mat2.det]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne']
  rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le, mul_comm, Complex.conj_mul']; push_cast; ring

private lemma schurConst_norm_bounds {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ((schurConst w).sub Mat2.one).matNorm ≤ 8 * ‖w‖ ∧ (schurConst w).matNorm ≤ 6 := by
  set t : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)
  have ht_ge : 1 / 2 ≤ t := by
    rw [← show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])
  have ht_pos : 0 < t := by linarith
  have ht_le : t ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [norm_nonneg w])
  have hinv_le : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ ht_pos (by norm_num)]; linarith
  have hinv_sub : 0 ≤ t⁻¹ - 1 := by linarith [(one_le_inv₀ ht_pos).mpr ht_le]
  have hinv_sub_le : t⁻¹ - 1 ≤ 2 * ‖w‖ ^ 2 := by
    have hmul : (t⁻¹ - 1) * (t * (1 + t)) = ‖w‖ ^ 2 := by
      rw [show (t⁻¹ - 1) * (t * (1 + t)) = 1 - t ^ 2 by field_simp [ht_pos.ne']; ring,
        Real.sq_sqrt (by nlinarith [norm_nonneg w])]; ring
    have : 1 / 2 ≤ t * (1 + t) := by nlinarith
    nlinarith
  have h1 : ‖(t : ℂ)⁻¹ * 1 - 1‖ = t⁻¹ - 1 := by
    rw [mul_one, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg hinv_sub]
  have h2 : ‖(t : ℂ)⁻¹ * w‖ = t⁻¹ * ‖w‖ := by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg ht_pos.le]
  have h3 : ‖(t : ℂ)⁻¹ * conj w‖ = t⁻¹ * ‖w‖ := by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg ht_pos.le, norm_conj]
  have h4 : ‖(t : ℂ)⁻¹ * 1‖ = t⁻¹ := by rw [mul_one, norm_inv, Complex.norm_of_nonneg ht_pos.le]
  refine ⟨?_, ?_⟩
  · change ‖(t : ℂ)⁻¹ * 1 - 1‖ + ‖(t : ℂ)⁻¹ * w - 0‖ + ‖(t : ℂ)⁻¹ * conj w - 0‖ +
      ‖(t : ℂ)⁻¹ * 1 - 1‖ ≤ 8 * ‖w‖
    rw [sub_zero, sub_zero, h1, h2, h3]; nlinarith [norm_nonneg w]
  · change ‖(t : ℂ)⁻¹ * 1‖ + ‖(t : ℂ)⁻¹ * w‖ + ‖(t : ℂ)⁻¹ * conj w‖ + ‖(t : ℂ)⁻¹ * 1‖ ≤ 6
    rw [h2, h3, h4]; nlinarith [norm_nonneg w]

private lemma diagFactor_isJContractive {b : ℂ} (hb : ‖b‖ ≤ 1) : (diagFactor b).IsJContractive := by
  refine ⟨fun v₁ v₂ ↦ ?_, fun v₁ v₂ ↦ ?_⟩ <;>
    simp only [diagFactor, zero_mul, add_zero, zero_add, one_mul, map_zero, map_one, norm_mul,
      norm_conj] <;>
    nlinarith [mul_le_of_le_one_left (norm_nonneg v₁) hb,
      mul_nonneg (norm_nonneg b) (norm_nonneg v₁), norm_nonneg v₁]

private lemma diagFactor_isJUnitary {b : ℂ} (hb : ‖b‖ = 1) : (diagFactor b).IsJUnitary := by
  have h1 : conj b * b = 1 := by rw [Complex.conj_mul', hb]; norm_num
  refine ⟨?_, ?_⟩ <;> rw [Mat2.ext_iff] <;>
    simp only [diagFactor, Mat2.conjTrans, Mat2.J, Mat2.mul, map_zero, map_one] <;>
    exact ⟨by linear_combination h1, by ring, by ring, by ring⟩

private lemma Mat2.jUnitary_conj_diagFactor {V : Mat2} (hV : V.IsJUnitary) (z : ℂ) :
    V.mul ((diagFactor z).mul V.jInv) =
      Mat2.one.add ((V.mul (projE11.mul V.jInv)).smul (z - 1)) := by
  have hlin : V.mul ((Mat2.one.add (projE11.smul (z - 1))).mul V.jInv) =
      (V.mul V.jInv).add ((V.mul (projE11.mul V.jInv)).smul (z - 1)) := by
    rw [Mat2.ext_iff]; simp only [Mat2.mul, Mat2.add, Mat2.smul, Mat2.one, projE11]
    exact ⟨by ring, by ring, by ring, by ring⟩
  rw [show diagFactor z = Mat2.one.add (projE11.smul (z - 1)) by
    rw [Mat2.ext_iff]; simp [diagFactor, Mat2.one, Mat2.add, Mat2.smul, projE11], hlin, hV.mul_jInv]

private lemma Mat2.jForm_mul_jUnitary (A U : Mat2) (hU : U.IsJUnitary) : (A.mul U).jForm =
    A.jForm := by
  calc (A.mul U).jForm = A.mul ((U.mul (Mat2.J.mul U.conjTrans)).mul A.conjTrans) := by
        simp only [Mat2.jForm, Mat2.conjTrans_mul, Mat2.mul_assoc_m]
    _ = A.jForm := by rw [hU.2]; rfl

private lemma Mat2.jForm_diag_trace_step (M : Mat2) (ρ : ℝ) :
    -(((M.mul (diagFactor (ρ : ℂ))).jForm).p + ((M.mul (diagFactor (ρ : ℂ))).jForm).s).re -
      (-(M.jForm.p + M.jForm.s).re) = (1 - ρ ^ 2) * (‖M.p‖ ^ 2 + ‖M.r‖ ^ 2) := by
  have hid : ((M.jForm.p + M.jForm.s) -
      (((M.mul (diagFactor (ρ : ℂ))).jForm).p + ((M.mul (diagFactor (ρ : ℂ))).jForm).s)) =
      (((1 - ρ ^ 2) * (‖M.p‖ ^ 2 + ‖M.r‖ ^ 2) : ℝ) : ℂ) := by
    simp only [Mat2.jForm, diagFactor, Mat2.J, Mat2.conjTrans, Mat2.mul]
    simp only [map_add, map_mul, map_zero, map_one, Complex.conj_ofReal]
    push_cast; simp only [complex_norm_sq_eq_conj_mul]; ring
  have hre := congrArg Complex.re hid; simp only [Complex.sub_re,
    Complex.ofReal_re] at hre; linarith

private lemma Mat2.jForm_entries_re (M : Mat2) :
    M.jForm.p.re = ‖M.p‖ ^ 2 - ‖M.q‖ ^ 2 ∧ M.jForm.s.re = ‖M.r‖ ^ 2 - ‖M.s‖ ^ 2 := by
  have hp : M.jForm.p = ((‖M.p‖ ^ 2 - ‖M.q‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Mat2.jForm, Mat2.J, Mat2.conjTrans, Mat2.mul]; push_cast
    simp only [complex_norm_sq_eq_conj_mul]; ring
  have hs : M.jForm.s = ((‖M.r‖ ^ 2 - ‖M.s‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Mat2.jForm, Mat2.J, Mat2.conjTrans, Mat2.mul]; push_cast
    simp only [complex_norm_sq_eq_conj_mul]; ring
  exact ⟨by rw [hp, Complex.ofReal_re], by rw [hs, Complex.ofReal_re]⟩

private def Mat2.TendstoM (M : ℕ → Mat2) (L : Mat2) : Prop :=
  Tendsto (fun N ↦ (M N).p) atTop (𝓝 L.p) ∧ Tendsto (fun N ↦ (M N).q) atTop (𝓝 L.q) ∧
  Tendsto (fun N ↦ (M N).r) atTop (𝓝 L.r) ∧ Tendsto (fun N ↦ (M N).s) atTop (𝓝 L.s)

private lemma Mat2.TendstoM.mul {A B : ℕ → Mat2} {L₁ L₂ : Mat2}
    (hA : Mat2.TendstoM A L₁) (hB : Mat2.TendstoM B L₂) :
    Mat2.TendstoM (fun N ↦ (A N).mul (B N)) (L₁.mul L₂) :=
  ⟨(hA.1.mul hB.1).add (hA.2.1.mul hB.2.2.1), (hA.1.mul hB.2.1).add (hA.2.1.mul hB.2.2.2),
   (hA.2.2.1.mul hB.1).add (hA.2.2.2.mul hB.2.2.1),
     (hA.2.2.1.mul hB.2.1).add (hA.2.2.2.mul hB.2.2.2)⟩

private lemma Mat2.TendstoM.conjTrans {A : ℕ → Mat2} {L : Mat2} (hA : Mat2.TendstoM A L) :
    Mat2.TendstoM (fun N ↦ (A N).conjTrans) L.conjTrans :=
  ⟨(continuous_conj.tendsto _).comp hA.1, (continuous_conj.tendsto _).comp hA.2.2.1,
   (continuous_conj.tendsto _).comp hA.2.1, (continuous_conj.tendsto _).comp hA.2.2.2⟩

private lemma Mat2.isJContractive_of_tendsto {M : ℕ → Mat2} {L : Mat2}
    (hM : Mat2.TendstoM M L) (hJc : ∀ N, (M N).IsJContractive) : L.IsJContractive :=
  ⟨fun v₁ v₂ ↦ le_of_tendsto ((((hM.1.mul tendsto_const_nhds).add
      (hM.2.1.mul tendsto_const_nhds)).norm.pow 2).sub (((hM.2.2.1.mul tendsto_const_nhds).add
      (hM.2.2.2.mul tendsto_const_nhds)).norm.pow 2))
        (Eventually.of_forall fun N ↦ (hJc N).1 v₁ v₂),
   fun v₁ v₂ ↦ le_of_tendsto ((((hM.conjTrans.1.mul tendsto_const_nhds).add
      (hM.conjTrans.2.1.mul tendsto_const_nhds)).norm.pow 2).sub
      (((hM.conjTrans.2.2.1.mul tendsto_const_nhds).add
      (hM.conjTrans.2.2.2.mul tendsto_const_nhds)).norm.pow 2))
      (Eventually.of_forall fun N ↦ (hJc N).2 v₁ v₂)⟩

private lemma Mat2.isJUnitary_of_tendsto {M : ℕ → Mat2} {L : Mat2}
    (hM : Mat2.TendstoM M L) (hJu : ∀ N, (M N).IsJUnitary) : L.IsJUnitary := by
  have eqC : ∀ {A : ℕ → Mat2} {X C : Mat2}, Mat2.TendstoM A X → (∀ N, A N = C) → X = C :=
    fun hA hC ↦ Mat2.ext_iff.mpr
      ⟨tendsto_nhds_unique hA.1 (by simp only [hC]; exact tendsto_const_nhds),
       tendsto_nhds_unique hA.2.1 (by simp only [hC]; exact tendsto_const_nhds),
       tendsto_nhds_unique hA.2.2.1 (by simp only [hC]; exact tendsto_const_nhds),
       tendsto_nhds_unique hA.2.2.2 (by simp only [hC]; exact tendsto_const_nhds)⟩
  have hJ : Mat2.TendstoM (fun _ ↦ Mat2.J) Mat2.J :=
    ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  exact ⟨eqC (hM.conjTrans.mul (hJ.mul hM)) fun N ↦ (hJu N).1,
    eqC (hM.mul (hJ.mul hM.conjTrans)) fun N ↦ (hJu N).2⟩

end PotapovMat2

/-! ### Recursive Potapov $J$-unitary normalization and trace-sum convergence -/

section PotapovNormalization

private structure PotapovStep (A0 : ℕ → Mat2) (N : ℕ) where
  U : Mat2
  hU_Ju : U.IsJUnitary
  hU_det : U.det = 1
  hW0_r : ((A0 N).mul U).r = 0
  hW0_s_im : ((A0 N).mul U).s.im = 0
  hW0_s_re : 1 ≤ ((A0 N).mul U).s.re

private def potapovV (U : Mat2) (w : ℂ) : Mat2 := U.jInv.mul (schurConst w)
private def potapovProj (V : Mat2) : Mat2 := V.mul (projE11.mul V.jInv)
private def potapovBeta (V : Mat2) (ρ : ℝ) : ℂ :=
  ((1 - ρ : ℝ) : ℂ) * (V.r * conj V.p) / (1 + ((1 - ρ : ℝ) : ℂ) * (‖V.r‖ ^ 2 : ℂ))
private def potapovRot (V : Mat2) (ρ : ℝ) : Mat2 := schurConst (conj (potapovBeta V ρ))

private lemma potapovProj_entries (V : Mat2) :
    potapovProj V = ⟨(‖V.p‖ ^ 2 : ℂ), -(V.p * conj V.r), V.r * conj V.p, -((‖V.r‖ ^ 2 : ℂ))⟩ := by
  rw [Mat2.ext_iff]; simp only [potapovProj, projE11, Mat2.jInv, Mat2.J, Mat2.conjTrans, Mat2.mul,
    complex_norm_sq_eq_conj_mul]; exact ⟨by ring, by ring, by ring, by ring⟩

private lemma potapovProj_matNorm_le (V : Mat2) : (potapovProj V).matNorm ≤
    2 * (‖V.p‖ ^ 2 + ‖V.r‖ ^ 2) := by
  rw [potapovProj_entries]; simp only [Mat2.matNorm, norm_neg, norm_mul, norm_conj,
    Complex.norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  nlinarith [sq_nonneg (‖V.p‖ - ‖V.r‖)]

private lemma potapovBeta_norm_le {V : Mat2} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ‖potapovBeta V ρ‖ ≤ (1 - ρ ^ 2) * (‖V.p‖ ^ 2 + ‖V.r‖ ^ 2) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden_ge : 1 ≤ 1 + (1 - ρ) * ‖V.r‖ ^ 2 := by nlinarith [sq_nonneg ‖V.r‖]
  rw [potapovBeta, show (1 + ((1 - ρ : ℝ) : ℂ) * (‖V.r‖ ^ 2 : ℂ)) =
      ((1 + (1 - ρ) * ‖V.r‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    norm_div, norm_mul, norm_mul, norm_conj, Complex.norm_of_nonneg h1m.le,
    Complex.norm_of_nonneg (by linarith)]
  exact (div_le_self (by positivity) hden_ge).trans (mul_le_mul (by nlinarith)
    (by nlinarith [sq_nonneg (‖V.p‖ - ‖V.r‖), mul_nonneg (norm_nonneg V.p) (norm_nonneg V.r)])
    (by positivity) (by nlinarith))

private lemma potapovStepNext_aux {A0 : ℕ → Mat2} {wk : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hrec : ∀ k, A0 (k + 1) = (A0 k).mul ((schurConst (wk k)).mul (diagFactor (ρ k : ℂ))))
    (hwk : ∀ k, ‖wk k‖ < 1) (hρ1 : ∀ k, ρ k < 1)
    (hJc : ∀ k, (A0 k).IsJContractive) (k : ℕ) (st : PotapovStep A0 k) :
    let V := potapovV st.U (wk k); let R := potapovRot V (ρ k); let Unext := V.jInv.mul R
    Unext.IsJUnitary ∧ Unext.det = 1 ∧ ((A0 (k + 1)).mul Unext).r = 0 ∧
      ((A0 (k + 1)).mul Unext).s.im = 0 ∧ 1 ≤ ((A0 (k + 1)).mul Unext).s.re := by
  intro V R Unext; set β := potapovBeta V (ρ k)
  have hV_Ju : V.IsJUnitary := Mat2.isJUnitary_mul st.hU_Ju.jInv (schurConst_isJUnitary (hwk k))
  have hV_det : V.det = 1 := by
    simp only [V, potapovV, Mat2.det_mul, Mat2.det_jInv, st.hU_det, map_one,
      schurConst_det (hwk k), one_mul]
  let W0 : Mat2 := (A0 k).mul st.U; let Y : Mat2 := (A0 (k + 1)).mul V.jInv
  have hY_eq : Y = W0.mul (Mat2.one.add ((potapovProj V).smul ((ρ k : ℂ) - 1))) := by
    have h1 : A0 (k + 1) = (W0.mul V).mul (diagFactor (ρ k : ℂ)) := by
      rw [hrec k, show (A0 k).mul ((schurConst (wk k)).mul (diagFactor (ρ k : ℂ))) =
        ((A0 k).mul ((st.U.mul st.U.jInv).mul (schurConst (wk k)))).mul (diagFactor (ρ k : ℂ)) by
        rw [st.hU_Ju.mul_jInv, Mat2.one_mul_m, Mat2.mul_assoc_m]]
      simp only [W0, V, potapovV, Mat2.mul_assoc_m]
    rw [show Y = (A0 (k + 1)).mul V.jInv from rfl, h1, Mat2.mul_assoc_m, Mat2.mul_assoc_m,
      Mat2.jUnitary_conj_diagFactor hV_Ju]; rfl
  set s₀ : ℝ := W0.s.re
  have hW0_s_eq : W0.s = (s₀ : ℂ) := Complex.ext rfl (by simpa using st.hW0_s_im)
  have hY_rs : Y.r = -((s₀ : ℂ) * (((1 - ρ k : ℝ) : ℂ) * (V.r * conj V.p))) ∧
      Y.s = ((s₀ * (1 + (1 - ρ k) * ‖V.r‖ ^ 2) : ℝ) : ℂ) := by
    rw [hY_eq, potapovProj_entries V]; have hWr : W0.r = 0 := st.hW0_r
    simp only [Mat2.mul, Mat2.add, Mat2.smul, Mat2.one, hWr, zero_mul, zero_add]
    rw [hW0_s_eq]; push_cast; exact ⟨by ring, by ring⟩
  have hden_pos : 0 < 1 + (1 - ρ k) * ‖V.r‖ ^ 2 := by
    nlinarith [sub_pos.mpr (hρ1 k), sq_nonneg ‖V.r‖]
  have hYs_pos : 0 < s₀ * (1 + (1 - ρ k) * ‖V.r‖ ^ 2) :=
    mul_pos (by linarith [st.hW0_s_re]) hden_pos
  have hYs_ne : Y.s ≠ 0 := by rw [hY_rs.2]; exact Complex.ofReal_ne_zero.mpr hYs_pos.ne'
  have hβ_eq : β = -Y.r / Y.s := by
    have hWne : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [st.hW0_s_re])
    have hdne : ((1 + (1 - ρ k) * ‖V.r‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    dsimp only [β, potapovBeta]; rw [hY_rs.1, hY_rs.2, show (1 +
      ((1 - ρ k : ℝ) : ℂ) * (‖V.r‖ ^ 2 : ℂ)) =
      ((1 + (1 - ρ k) * ‖V.r‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    push_cast; field_simp [hWne, hdne]
  have hβ_lt : ‖β‖ < 1 := by
    rw [hβ_eq, norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hYs_ne)]
    exact (Mat2.isJContractive_mul (hJc (k + 1)) hV_Ju.jInv.isJContractive).norm_r_lt_norm_s
  have hR_Ju : R.IsJUnitary := schurConst_isJUnitary (by simpa [norm_conj] using hβ_lt)
  have hR_det : R.det = 1 := schurConst_det (by simpa [norm_conj] using hβ_lt)
  have hUnext_Ju : Unext.IsJUnitary := Mat2.isJUnitary_mul hV_Ju.jInv hR_Ju
  have hWnext_eq : (A0 (k + 1)).mul Unext = Y.mul R := by simp only [Unext, Y, Mat2.mul_assoc_m]
  have hWnext_r : ((A0 (k + 1)).mul Unext).r = 0 := by
    rw [hWnext_eq]; simp only [R, potapovRot, schurConst, Mat2.mul, Mat2.smul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have h0 : Y.r + Y.s * β = 0 := by rw [hβ_eq, mul_div_cancel₀ _ hYs_ne]; ring
    linear_combination ((Real.sqrt (1 - ‖conj β‖ ^ 2) : ℂ)⁻¹) * h0
  set sR : ℝ := s₀ * (1 + (1 - ρ k) * ‖V.r‖ ^ 2) * Real.sqrt (1 - ‖β‖ ^ 2)
  have hsR_pos : 0 < sR := mul_pos hYs_pos (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg β]))
  have hWnext_s : ((A0 (k + 1)).mul Unext).s = (sR : ℂ) := by
    rw [hWnext_eq]; have hpos : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
    have h1 : Y.r * conj β + Y.s = Y.s * ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [show Y.r = -(β * Y.s) by rw [hβ_eq, div_mul_cancel₀ _ hYs_ne]; ring]
      push_cast; rw [complex_norm_sq_eq_conj_mul]; ring
    simp only [R, potapovRot, schurConst, Mat2.mul, Mat2.smul, norm_conj]
    rw [show Y.r * ((Real.sqrt (1 - ‖β‖ ^ 2) : ℂ)⁻¹ * conj β) +
          Y.s * ((Real.sqrt (1 - ‖β‖ ^ 2) : ℂ)⁻¹ * 1) =
        (Real.sqrt (1 - ‖β‖ ^ 2) : ℂ)⁻¹ * (Y.r * conj β + Y.s) by ring,
      h1, show ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) = (Real.sqrt (1 - ‖β‖ ^ 2) : ℂ) ^ 2 by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le], hY_rs.2]
    dsimp only [sR]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne']
  have hWnext_s_ge : 1 ≤ ((A0 (k + 1)).mul Unext).s.re := by
    have h1 := (Mat2.isJContractive_mul (hJc (k +
      1)) hUnext_Ju.isJContractive).one_le_norm_s_sq_sub_norm_r_sq
    rw [hWnext_r, norm_zero, zero_pow two_ne_zero, sub_zero, hWnext_s,
      Complex.norm_of_nonneg hsR_pos.le] at h1
    rw [hWnext_s, Complex.ofReal_re]; nlinarith
  exact ⟨hUnext_Ju, by simp only [Unext, Mat2.det_mul, Mat2.det_jInv, hV_det, hR_det, map_one,
    one_mul],
    hWnext_r, by rw [hWnext_s, Complex.ofReal_im], hWnext_s_ge⟩

private def potapovSeq {A0 : ℕ → Mat2} {wk : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hA0_0 : A0 0 = Mat2.one)
    (hrec : ∀ k, A0 (k + 1) = (A0 k).mul ((schurConst (wk k)).mul (diagFactor (ρ k : ℂ))))
    (hwk : ∀ k, ‖wk k‖ < 1) (hρ1 : ∀ k, ρ k < 1)
    (hJc : ∀ k, (A0 k).IsJContractive) : (N : ℕ) → PotapovStep A0 N
  | 0 => { U := Mat2.one, hU_Ju := Mat2.isJUnitary_one, hU_det := by simp [Mat2.one, Mat2.det]
           hW0_r := by simp [hA0_0, Mat2.one, Mat2.mul], hW0_s_im := by
             simp [hA0_0, Mat2.one, Mat2.mul]
           hW0_s_re := by simp [hA0_0, Mat2.one, Mat2.mul] }
  | k + 1 =>
    let st := potapovSeq hA0_0 hrec hwk hρ1 hJc k
    let h := potapovStepNext_aux hrec hwk hρ1 hJc k st
    { U := (potapovV st.U (wk k)).jInv.mul (potapovRot (potapovV st.U (wk k)) (ρ k))
      hU_Ju := h.1, hU_det := h.2.1, hW0_r := h.2.2.1, hW0_s_im := h.2.2.2.1, hW0_s_re :=
        h.2.2.2.2 }

private lemma potapov_matProd_eq {A0 : ℕ → Mat2} {wk : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hwk : ∀ k, ‖wk k‖ < 1) (seq : ∀ N, PotapovStep A0 N)
    (hseq0 : (seq 0).U = Mat2.one)
    (hseqS : ∀ k, (seq (k + 1)).U =
      (potapovV (seq k).U (wk k)).jInv.mul (potapovRot (potapovV (seq k).U (wk k)) (ρ k)))
    {A : ℕ → ℂ → Mat2} {b : ℕ → ℂ → ℂ} (hA_0 : ∀ z, A 0 z = Mat2.one)
    (hA_rec : ∀ k z, A (k + 1) z = (A k z).mul ((schurConst (wk k)).mul (diagFactor (b k z))))
    (N : ℕ) (z : ℂ) :
    (A N z).mul (seq N).U = matProd (fun k ↦
      let V := potapovV (seq k).U (wk k); let R := potapovRot V (ρ k)
      (R.sub Mat2.one).add (((potapovProj V).mul R).smul (b k z - 1))) N := by
  induction N with
  | zero => simp [hA_0, hseq0, Mat2.one_mul_m, matProd]
  | succ k ih =>
    set V := potapovV (seq k).U (wk k); set R := potapovRot V (ρ k)
    have hV_Ju : V.IsJUnitary :=
      Mat2.isJUnitary_mul (seq k).hU_Ju.jInv (schurConst_isJUnitary (hwk k))
    have hstep_fac : Mat2.one.add ((R.sub Mat2.one).add (((potapovProj V).mul R).smul (b k z -
      1))) =
        (V.mul ((diagFactor (b k z)).mul V.jInv)).mul R := by
      rw [Mat2.jUnitary_conj_diagFactor hV_Ju (b k z), show V.mul (projE11.mul V.jInv) =
        potapovProj V from rfl, Mat2.ext_iff]
      simp only [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one]
      exact ⟨by ring, by ring, by ring, by ring⟩
    rw [matProd, ← ih, hstep_fac, hA_rec k z, hseqS k]
    calc ((A k z).mul ((schurConst (wk k)).mul (diagFactor (b k z)))).mul (V.jInv.mul R)
        = ((A k z).mul (((seq k).U.mul (seq k).U.jInv).mul
            ((schurConst (wk k)).mul (diagFactor (b k z))))).mul (V.jInv.mul R) := by
            rw [(seq k).hU_Ju.mul_jInv, Mat2.one_mul_m]
      _ = ((A k z).mul (seq k).U).mul ((V.mul ((diagFactor (b k z)).mul V.jInv)).mul R) := by
            simp only [V, potapovV, Mat2.mul_assoc_m]

private lemma potapov_summable {A0 : ℕ → Mat2} {wk : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hA0_0 : A0 0 = Mat2.one)
    (hrec : ∀ k, A0 (k + 1) = (A0 k).mul ((schurConst (wk k)).mul (diagFactor (ρ k : ℂ))))
    (hwk : ∀ k, ‖wk k‖ < 1) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1)
    (hJc : ∀ k, (A0 k).IsJContractive) (seq : ∀ N, PotapovStep A0 N)
    {C₀ δ₀ : ℝ} (hC₀ : 1 ≤ C₀) (hδ₀ : 0 < δ₀)
    (hbd_sr : ∀ N, ‖(A0 N).s‖ ^ 2 - ‖(A0 N).r‖ ^ 2 ≤ C₀) (hbd_det : ∀ N, δ₀ ≤ ‖(A0 N).det‖) :
    Summable (fun k ↦ (1 - ρ k ^ 2) *
      (‖(potapovV (seq k).U (wk k)).p‖ ^ 2 + ‖(potapovV (seq k).U (wk k)).r‖ ^ 2)) := by
  let tr : ℕ → ℝ := fun N ↦ -(((A0 N).jForm.p + (A0 N).jForm.s).re)
  have htr_0 : tr 0 = 0 := by
    simp [tr, hA0_0, Mat2.jForm, Mat2.one, Mat2.J, Mat2.conjTrans, Mat2.mul]
  have hW0_s_sq : ∀ N, ‖((A0 N).mul (seq N).U).s‖ ^ 2 = ‖(A0 N).s‖ ^ 2 - ‖(A0 N).r‖ ^ 2 :=
    fun N ↦ by
    have hH := congrArg (fun m : Mat2 ↦ m.s.re)
      (Mat2.jForm_mul_jUnitary (A0 N) (seq N).U (seq N).hU_Ju)
    rw [(Mat2.jForm_entries_re _).2, (Mat2.jForm_entries_re _).2, (seq N).hW0_r,
      norm_zero, zero_pow two_ne_zero, zero_sub] at hH; linarith
  have htr_le : ∀ N, tr N ≤ 2 * C₀ := fun N ↦ by
    let W0 := (A0 N).mul (seq N).U; have hreW := Mat2.jForm_entries_re W0
    dsimp only [tr]; rw [← Mat2.jForm_mul_jUnitary (A0 N) (seq N).U (seq N).hU_Ju,
      Complex.add_re, hreW.1, hreW.2, (seq N).hW0_r, norm_zero, zero_pow two_ne_zero]
    linarith [hW0_s_sq N, hbd_sr N,
      (Mat2.isJContractive_mul (hJc N) (seq N).hU_Ju.isJContractive).one_le_norm_s_sq_sub_norm_q_sq,
      sq_nonneg ‖W0.p‖]
  have htr_step : ∀ k, let M := ((A0 k).mul (seq k).U).mul (potapovV (seq k).U (wk k))
      tr (k + 1) - tr k = (1 - ρ k ^ 2) * (‖M.p‖ ^ 2 + ‖M.r‖ ^ 2) := fun k ↦ by
    intro M
    have hV_Ju : (potapovV (seq k).U (wk k)).IsJUnitary :=
      Mat2.isJUnitary_mul (seq k).hU_Ju.jInv (schurConst_isJUnitary (hwk k))
    have hM_jForm : M.jForm = (A0 k).jForm := by
      dsimp only [M]
      rw [Mat2.jForm_mul_jUnitary _ _ hV_Ju, Mat2.jForm_mul_jUnitary _ _ (seq k).hU_Ju]
    have hA_succ : A0 (k + 1) = M.mul (diagFactor (ρ k : ℂ)) := by
      rw [hrec k, show (A0 k).mul ((schurConst (wk k)).mul (diagFactor (ρ k : ℂ))) =
        ((A0 k).mul (((seq k).U.mul (seq k).U.jInv).mul (schurConst (wk k)))).mul
          (diagFactor (ρ k : ℂ)) by rw [(seq k).hU_Ju.mul_jInv, Mat2.one_mul_m, Mat2.mul_assoc_m]]
      simp only [M, potapovV, Mat2.mul_assoc_m]
    dsimp only [tr]; rw [hA_succ, ← hM_jForm]; exact Mat2.jForm_diag_trace_step M (ρ k)
  set pmin : ℝ := δ₀ / Real.sqrt C₀; set M₂ : ℝ := 2 * C₀ / pmin ^ 2 + 1
  have hpmin_pos : 0 < pmin := div_pos hδ₀ (Real.sqrt_pos.mpr (by linarith))
  have hterm_le : ∀ k, let V := potapovV (seq k).U (wk k); let M := ((A0 k).mul (seq k).U).mul V
      ‖V.p‖ ^ 2 + ‖V.r‖ ^ 2 ≤ M₂ * (‖M.p‖ ^ 2 + ‖M.r‖ ^ 2) := fun k ↦ by
    intro V M; set W0 := (A0 k).mul (seq k).U
    have hW0_Jc : W0.IsJContractive := Mat2.isJContractive_mul (hJc k) (seq k).hU_Ju.isJContractive
    have hW0_r : W0.r = 0 := (seq k).hW0_r
    have hW0_s_sq_le : ‖W0.s‖ ^ 2 ≤ C₀ := (hW0_s_sq k).le.trans (hbd_sr k)
    have hW0_s_ge : 1 ≤ ‖W0.s‖ := by
      have h1 := hW0_Jc.one_le_norm_s_sq_sub_norm_r_sq
      rw [hW0_r, norm_zero, zero_pow two_ne_zero, sub_zero] at h1; nlinarith [norm_nonneg W0.s]
    have hW0_q_sq_le : ‖W0.q‖ ^ 2 ≤ C₀ := by
      linarith [hW0_Jc.one_le_norm_s_sq_sub_norm_q_sq, hW0_s_sq_le]
    have hW0_p_ge : pmin ≤ ‖W0.p‖ := by
      have hd : δ₀ ≤ ‖W0.p‖ * ‖W0.s‖ := calc δ₀ ≤ ‖(A0 k).det‖ := hbd_det k
        _ = ‖W0.det‖ := by rw [Mat2.det_mul, (seq k).hU_det, mul_one]
        _ = ‖W0.p‖ * ‖W0.s‖ := by simp only [Mat2.det, hW0_r, mul_zero, sub_zero, norm_mul]
      rw [show pmin = δ₀ / Real.sqrt C₀ from rfl, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      exact hd.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hW0_s_sq_le) (norm_nonneg _))
    have hMr : M.r = W0.s * V.r := by
      change W0.r * V.p + W0.s * V.r = W0.s * V.r; rw [hW0_r, zero_mul, zero_add]
    have hVr_sq : ‖V.r‖ ^ 2 ≤ ‖M.r‖ ^ 2 := by
      have hle : ‖V.r‖ ≤ ‖M.r‖ := by
        rw [hMr, norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) hW0_s_ge
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hVp_lin : pmin * ‖V.p‖ ≤ ‖M.p‖ + ‖W0.q‖ * ‖V.r‖ := by
      have hMp : W0.p * V.p = M.p - W0.q * V.r := by
        have : M.p = W0.p * V.p + W0.q * V.r := rfl; linear_combination -this
      calc pmin * ‖V.p‖ ≤ ‖W0.p‖ * ‖V.p‖ := mul_le_mul_of_nonneg_right hW0_p_ge (norm_nonneg _)
        _ = ‖M.p - W0.q * V.r‖ := by rw [← norm_mul, hMp]
        _ ≤ ‖M.p‖ + ‖W0.q‖ * ‖V.r‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul])
    have hVp_sq : ‖V.p‖ ^ 2 ≤ (2 * C₀ / pmin ^ 2) * (‖M.p‖ ^ 2 + ‖M.r‖ ^ 2) := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hpmin_pos.le (norm_nonneg _)) hVp_lin 2
      have hqV := mul_le_mul hW0_q_sq_le hVr_sq (sq_nonneg _) (by linarith)
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hpmin_pos 2)]
      nlinarith [sq_nonneg (‖M.p‖ - ‖W0.q‖ * ‖V.r‖), sq_nonneg ‖M.p‖]
    dsimp only [M₂]; nlinarith [sq_nonneg ‖M.p‖]
  refine summable_of_sum_range_le (c := M₂ * (2 * C₀))
    (fun k ↦ mul_nonneg (by nlinarith only [hρ0 k, hρ1 k]) (by positivity)) fun N ↦ ?_
  calc ∑ k ∈ Finset.range N, (1 - ρ k ^ 2) *
          (‖(potapovV (seq k).U (wk k)).p‖ ^ 2 + ‖(potapovV (seq k).U (wk k)).r‖ ^ 2)
      ≤ ∑ k ∈ Finset.range N, M₂ * (tr (k + 1) - tr k) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [htr_step k, ← mul_assoc, mul_comm M₂, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hterm_le k) (by nlinarith only [hρ0 k, hρ1 k])
    _ = M₂ * (tr N - tr 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ M₂ * (2 * C₀) := by
      rw [htr_0, sub_zero]; exact mul_le_mul_of_nonneg_left (htr_le N) (by positivity)

end PotapovNormalization

/-! ### Helper lemmas and main Potapov limit theorem -/

section MainTheorem

private def mkUnitHInfty {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyBanachAlg ⟨hf, 1, zero_le_one, hbd⟩

private lemma norm_mkUnitHInfty_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) : ‖mkUnitHInfty hf hbd‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ hbd z.val z.property

private lemma weyl_disk_sr_bound {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1)
    {z₀ : ball (0 : ℂ) 1} (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) (hw_z₀ : w.val z₀ ≠ 0)
    {u₀ : Circle} {b : ℕ → ℂ → ℂ} {A : ℕ → ℂ → Mat2}
    (hb_le : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, ‖b k z‖ ≤ 1)
    (hb_lim : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun N ↦ ∏ k ∈ Finset.range N, b k z) atTop (𝓝 ((u₀ : ℂ) * blaschkeSeqMap 1 a z)))
    (hb_tail : ∀ N, ∃ tail : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ z : ball (0 : ℂ) 1,
      (blaschkeSeqHInfty 1 ha).val z = (∏ k ∈ Finset.range N, b k z.val) * tail.val z)
    (hA_Jc : ∀ N, (A N z₀.val).IsJContractive)
    (hA_det : ∀ N, (A N z₀.val).det = ∏ k ∈ Finset.range N, b k z₀.val)
    (hA_fwd : ∀ N (f : HInftyBanachAlg (ball (0 : ℂ) 1)), ‖f‖ ≤ 1 →
      (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
        ∀ z : ball (0 : ℂ) 1, f.val z - G.val z = (∏ k ∈ Finset.range N, b k z.val) * h.val z) →
      ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
        ∀ z : ball (0 : ℂ) 1, f.val z = (A N z.val).mobius (ω.val z)) (N : ℕ) :
    ‖(A N z₀.val).s‖ ^ 2 - ‖(A N z₀.val).r‖ ^ 2 ≤
      (‖(blaschkeSeqHInfty 1 ha).val z₀ * w.val z₀‖)⁻¹ := by
  have hB0_le : ∀ z : ball (0 : ℂ) 1, ‖(blaschkeSeqHInfty 1 ha).val z‖ ≤ 1 := fun z ↦ by
    have hlim := (hb_lim z.val z.property).norm; rw [norm_mul, Circle.norm_coe, one_mul] at hlim
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        (fun k _ ↦ hb_le k z.val (ball_subset_closedBall z.property)))
  let fP := G + blaschkeSeqHInfty 1 ha * w; let fM := G - blaschkeSeqHInfty 1 ha * w
  have hfP_le : ‖fP‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
    change ‖G.val z + (blaschkeSeqHInfty 1 ha).val z * w.val z‖ ≤ 1
    have h1 := (norm_add_le (G.val z)
      ((blaschkeSeqHInfty 1 ha).val z * w.val z)).trans_eq (by rw [norm_mul])
    nlinarith [hB0_le z, norm_nonneg (w.val z), hGw z]
  have hfM_le : ‖fM‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
    change ‖G.val z - (blaschkeSeqHInfty 1 ha).val z * w.val z‖ ≤ 1
    have h1 := (norm_sub_le (G.val z)
      ((blaschkeSeqHInfty 1 ha).val z * w.val z)).trans_eq (by rw [norm_mul])
    nlinarith [hB0_le z, norm_nonneg (w.val z), hGw z]
  obtain ⟨tail, htail⟩ := hb_tail N
  obtain ⟨ωP, hωP_le, hωP_eq⟩ := hA_fwd N fP hfP_le ⟨tail * w, fun z ↦ by
    change G.val z + (blaschkeSeqHInfty 1 ha).val z * w.val z - G.val z =
      (∏ k ∈ Finset.range N, b k z.val) * (tail.val z * w.val z); rw [htail z]; ring⟩
  obtain ⟨ωM, hωM_le, hωM_eq⟩ := hA_fwd N fM hfM_le ⟨-(tail * w), fun z ↦ by
    change G.val z - (blaschkeSeqHInfty 1 ha).val z * w.val z - G.val z =
      (∏ k ∈ Finset.range N, b k z.val) * (-(tail.val z * w.val z)); rw [htail z]; ring⟩
  have hD_pos : 0 < ‖(A N z₀.val).s‖ ^ 2 - ‖(A N z₀.val).r‖ ^ 2 := by
    linarith [(hA_Jc N).one_le_norm_s_sq_sub_norm_r_sq]
  have hdet_le : ‖(A N z₀.val).det‖ ≤ 1 := by
    rw [hA_det N, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      (fun k _ ↦ hb_le k z₀.val (ball_subset_closedBall z₀.property))
  have h1 : 2 * ‖(blaschkeSeqHInfty 1 ha).val z₀ * w.val z₀‖ ≤
      2 / (‖(A N z₀.val).s‖ ^ 2 - ‖(A N z₀.val).r‖ ^ 2) := by
    calc 2 * ‖(blaschkeSeqHInfty 1 ha).val z₀ * w.val z₀‖
        = ‖(A N z₀.val).mobius (ωP.val z₀) - (A N z₀.val).mobius (ωM.val z₀)‖ := by
          rw [← hωP_eq z₀, ← hωM_eq z₀, show fP.val z₀ - fM.val z₀ =
            (2 : ℂ) * ((blaschkeSeqHInfty 1 ha).val z₀ * w.val z₀) by
            change (G.val z₀ + (blaschkeSeqHInfty 1 ha).val z₀ * w.val z₀) -
              (G.val z₀ - (blaschkeSeqHInfty 1 ha).val z₀ * w.val z₀) = _; ring, norm_mul]; norm_num
      _ ≤ 2 * ‖(A N z₀.val).det‖ / (‖(A N z₀.val).s‖ ^ 2 - ‖(A N z₀.val).r‖ ^ 2) :=
          (hA_Jc N).norm_mobius_sub_mobius_le
            ((BoundedContinuousFunction.norm_coe_le_norm ωP.val z₀).trans hωP_le)
            ((BoundedContinuousFunction.norm_coe_le_norm ωM.val z₀).trans hωM_le)
      _ ≤ 2 / (‖(A N z₀.val).s‖ ^ 2 - ‖(A N z₀.val).r‖ ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) hD_pos.le
  rw [le_div_iff₀ hD_pos] at h1
  rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr (mul_ne_zero hB_z₀ hw_z₀))]; linarith

private lemma potapov_compact_majorant {a : ℕ → ℂ} {z₀ : ball (0 : ℂ) 1} {Ω : Set ℂ}
    {b : ℕ → ℂ → ℂ} {ρ : ℕ → ℝ} {wk : ℕ → ℂ} {U : ℕ → Mat2}
    (hρ : ∀ k, 0 < ρ k ∧ ρ k < 1 ∧ 1 - ‖a k‖ ≤ (4 / (1 - ‖z₀.val‖ ^ 2)) * (1 - ρ k ^ 2))
    (hb_hol : ∀ k, DifferentiableOn ℂ (b k) Ω)
    (hb_comp : ∀ K ⊆ Ω, IsCompact K → ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ᶠ k in atTop, ∀ z ∈ K, ‖b k z - 1‖ ≤ C_K * (1 - ‖a k‖))
    (hsum_pot : Summable (fun k ↦ (1 - ρ k ^ 2) *
      (‖(potapovV (U k) (wk k)).p‖ ^ 2 + ‖(potapovV (U k) (wk k)).r‖ ^ 2)))
    {K : Set ℂ} (hKΩ : K ⊆ Ω) (hKc : IsCompact K) :
    let E : ℕ → ℂ → Mat2 := fun k z ↦
      let V := potapovV (U k) (wk k); let R := potapovRot V (ρ k)
      (R.sub Mat2.one).add (((potapovProj V).mul R).smul (b k z - 1))
    ∃ u : ℕ → ℝ, (∀ k, 0 ≤ u k) ∧ Summable u ∧ ∀ k, ∀ z ∈ K, (E k z).matNorm ≤ u k := by
  intro E; obtain ⟨C_K, hCK_nn, hb_ev⟩ := hb_comp K hKΩ hKc
  let α : ℕ → ℝ := fun k ↦ (1 - ρ k ^ 2) *
    (‖(potapovV (U k) (wk k)).p‖ ^ 2 + ‖(potapovV (U k) (wk k)).r‖ ^ 2)
  have hβ_le_α : ∀ k, ‖potapovBeta (potapovV (U k) (wk k)) (ρ k)‖ ≤ α k := fun k ↦
    potapovBeta_norm_le (hρ k).1 (hρ k).2.1
  have hβ_ev : ∀ᶠ k in atTop, ‖potapovBeta (potapovV (U k) (wk k)) (ρ k)‖ ≤ 1 / 2 :=
    ((Nat.cofinite_eq_atTop ▸ hsum_pot.tendsto_cofinite_zero).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun k hk ↦ (hβ_le_α k).trans hk.le
  have hz0_pos : 0 < 1 - ‖z₀.val‖ ^ 2 := by
    nlinarith [mem_ball_zero_iff.mp z₀.property, norm_nonneg z₀.val]
  set C₁ : ℝ := 8 + 12 * C_K * (4 / (1 - ‖z₀.val‖ ^ 2))
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (show ∀ᶠ k in atTop, ∀ z ∈ K, (E k z).matNorm ≤ C₁ * α k by
    filter_upwards [hb_ev, hβ_ev] with k hbk hβk z hzK
    set V := potapovV (U k) (wk k); set β := potapovBeta V (ρ k); set R := potapovRot V (ρ k)
    have hR_bd := schurConst_norm_bounds (w := conj β) (by simpa [norm_conj] using hβk)
    rw [norm_conj] at hR_bd; change (R.sub Mat2.one).matNorm ≤ 8 * ‖β‖ ∧ R.matNorm ≤ 6 at hR_bd
    have h1 : (E k z).matNorm ≤ (R.sub Mat2.one).matNorm +
        ‖b k z - 1‖ * ((potapovProj V).matNorm * R.matNorm) :=
      (Mat2.matNorm_add_le _ _).trans (by
        rw [Mat2.matNorm_smul]; gcongr; exact Mat2.matNorm_mul_le _ _)
    have hb_le : ‖b k z - 1‖ ≤ C_K * (4 / (1 - ‖z₀.val‖ ^ 2)) * (1 - ρ k ^ 2) :=
      (hbk z hzK).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hρ k).2.2 hCK_nn)
    have hPR : (potapovProj V).matNorm * R.matNorm ≤ 12 * (‖V.p‖ ^ 2 + ‖V.r‖ ^ 2) := by
      nlinarith [potapovProj_matNorm_le V, Mat2.matNorm_nonneg (potapovProj V),
        Mat2.matNorm_nonneg R, hR_bd.2]
    have h1m : 0 ≤ 1 - ρ k ^ 2 := by nlinarith [(hρ k).1, (hρ k).2.1]
    have hprod_le : ‖b k z - 1‖ * ((potapovProj V).matNorm * R.matNorm) ≤
        12 * C_K * (4 / (1 - ‖z₀.val‖ ^ 2)) * α k :=
      (mul_le_mul hb_le hPR (mul_nonneg (Mat2.matNorm_nonneg _) (Mat2.matNorm_nonneg _))
        (by positivity)).trans_eq (by dsimp only [α]; ring)
    dsimp only [C₁]; linarith [hR_bd.1, hβ_le_α k])
  have hM_ex : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, (E k z).matNorm ≤ M := fun k ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ hz ↦ False.elim hz⟩
    · have hb := hb_hol k
      have hcont : ContinuousOn (fun z ↦ (E k z).matNorm) K := by
        simp only [E, Mat2.matNorm, Mat2.add, Mat2.sub, Mat2.smul]
        have hbc := hb.continuousOn.mono hKΩ; fun_prop (disch := assumption)
      obtain ⟨zM, _, hmax⟩ := hKc.exists_isMaxOn hKne hcont
      exact ⟨(E k zM).matNorm, Mat2.matNorm_nonneg _, fun z hz ↦ hmax hz⟩
  classical
  let u : ℕ → ℝ := fun k ↦ if k < N₁ then (hM_ex k).choose else C₁ * α k
  refine ⟨u, fun k ↦ by
      dsimp only [u]; split_ifs
      · exact (hM_ex k).choose_spec.1
      · exact mul_nonneg (by positivity) (mul_nonneg (by nlinarith [(hρ k).1,
        (hρ k).2.1]) (by positivity)),
    (hsum_pot.mul_left C₁).congr_cofinite (Nat.cofinite_eq_atTop ▸ eventually_atTop.mpr ⟨N₁,
      fun k hk ↦ by
      dsimp only [u]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)).symm⟩),
    fun k z hzK ↦ by
      dsimp only [u]; split_ifs with hk
      · exact (hM_ex k).choose_spec.2 z hzK
      · exact hN₁ k (not_lt.mp hk) z hzK⟩

private lemma limit_matrix_nevanlinna_data {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G : HInftyBanachAlg (ball (0 : ℂ) 1)} {z₀ : ball (0 : ℂ) 1}
    (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0) {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sub : ball (0 : ℂ) 1 ∪ (sphere (0 : ℂ) 1 \ closure (Set.range a)) ⊆ Ω)
    {u₀ : Circle} {b : ℕ → ℂ → ℂ} {WN : ℕ → ℂ → Mat2} {W : ℂ → Mat2}
    (hb_lim : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun N ↦ ∏ k ∈ Finset.range N, b k z) atTop (𝓝 ((u₀ : ℂ) * blaschkeSeqMap 1 a z)))
    (hb_tail : ∀ N, ∃ tail : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ z : ball (0 : ℂ) 1,
      (blaschkeSeqHInfty 1 ha).val z = (∏ k ∈ Finset.range N, b k z.val) * tail.val z)
    (hWN_Jc : ∀ N, ∀ z ∈ closedBall (0 : ℂ) 1, (WN N z).IsJContractive)
    (hWN_det : ∀ N z, (WN N z).det = ∏ k ∈ Finset.range N, b k z)
    (hWN_fwd : ∀ N (f : HInftyBanachAlg (ball (0 : ℂ) 1)), ‖f‖ ≤ 1 →
      (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
        ∀ z : ball (0 : ℂ) 1, f.val z - G.val z = (∏ k ∈ Finset.range N, b k z.val) * h.val z) →
      ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
        ∀ z : ball (0 : ℂ) 1, f.val z = (WN N z.val).mobius (ω.val z))
    (hWN_pt : ∀ z ∈ Ω, Mat2.TendstoM (fun N ↦ WN N z) (W z))
    (hW_hol : DifferentiableOn ℂ (fun z ↦ (W z).p) Ω ∧ DifferentiableOn ℂ (fun z ↦ (W z).q) Ω ∧
      DifferentiableOn ℂ (fun z ↦ (W z).r) Ω ∧ DifferentiableOn ℂ (fun z ↦ (W z).s) Ω)
    (hW_Jc : ∀ z ∈ ball (0 : ℂ) 1, (W z).IsJContractive)
    (hW_Ju : ∀ ζ ∈ sphere (0 : ℂ) 1 \ closure (Set.range a), (W ζ).IsJUnitary)
    (hW_R0 : (W z₀.val).r = 0)
    (hG_WN : ∀ N (z : ball (0 : ℂ) 1), ∃ ω : ℂ, ‖ω‖ ≤ 1 ∧ G.val z = (WN N z.val).mobius ω) :
    ∃ (aH bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1))
      (I : Circle → HInftyBanachAlg (ball (0 : ℂ) 1)),
      ‖aH‖ ≤ 1 ∧ ‖bH‖ ≤ 1 ∧ ‖cH‖ ≤ 1 ∧ ‖dH‖ ≤ 1 ∧
      (∀ z : ball (0 : ℂ) 1, (W z.val).s ≠ 0 ∧ aH.val z = ((W z.val).s)⁻¹ ∧
        bH.val z = (W z.val).r / (W z.val).s ∧ cH.val z = (W z.val).q / (W z.val).s ∧
        dH.val z = (W z.val).p / (W z.val).s) ∧
      (∀ z : ball (0 : ℂ) 1, aH.val z ≠ 0 ∧ ‖bH.val z‖ < 1) ∧
      (∀ z : ball (0 : ℂ) 1,
        dH.val z - cH.val z * bH.val z =
          (u₀ : ℂ) * (blaschkeSeqHInfty 1 ha).val z * (aH.val z) ^ 2) ∧
      (∀ lam : Circle, ‖I lam‖ ≤ 1) ∧
      (∀ (lam : Circle) (z : ball (0 : ℂ) 1),
        (I lam).val z = (dH.val z * (lam : ℂ) + cH.val z) / (bH.val z * (lam : ℂ) + 1)) ∧
      (∀ lam : Circle,
        ExtendsAnalyticallyAcross (bcfZeroExtend (I lam).val)
          (sphere (0 : ℂ) 1 \ closure (Set.range a))) ∧
      (∀ (lam : Circle) (z : ball (0 : ℂ) 1),
        ‖(I lam).val z - G.val z‖ ≤ 4 * ‖(blaschkeSeqHInfty 1 ha).val z‖) ∧
      (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), cH - G = blaschkeSeqHInfty 1 ha * h) ∧
      (∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), ‖f‖ ≤ 1 →
        (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), f - G = blaschkeSeqHInfty 1 ha * h) →
        ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
          ∀ z : ball (0 : ℂ) 1,
            f.val z * (bH.val z * ω.val z + 1) = dH.val z * ω.val z + cH.val z) := by
  have hS_ge : ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ ‖(W z).s‖ := fun z hz ↦ by
    nlinarith [(hW_Jc z hz).one_le_norm_s_sq_sub_norm_r_sq, norm_nonneg (W z).s,
      norm_nonneg (W z).r]
  have hS_ne : ∀ z ∈ ball (0 : ℂ) 1, (W z).s ≠ 0 := fun z hz ↦
    norm_ne_zero_iff.mp (by linarith [hS_ge z hz])
  have hW_det : ∀ z ∈ ball (0 : ℂ) 1, (W z).det = (u₀ : ℂ) * blaschkeSeqMap 1 a z := fun z hz ↦ by
    rcases hWN_pt z (hΩ_sub (Or.inl hz)) with ⟨hp, hq, hr, hs⟩
    exact tendsto_nhds_unique (((hp.mul hs).sub (hq.mul hr)).congr fun N ↦ hWN_det N z)
      (hb_lim z hz)
  have hball_sub : ball (0 : ℂ) 1 ⊆ Ω := subset_union_left.trans hΩ_sub
  let aH := mkUnitHInfty ((hW_hol.2.2.2.mono hball_sub).inv hS_ne) fun z hz ↦ by
    change ‖((W z).s)⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hS_ge z hz)
  let bH := mkUnitHInfty ((hW_hol.2.2.1.mono hball_sub).div (hW_hol.2.2.2.mono hball_sub) hS_ne)
    fun z hz ↦ by
      change ‖(W z).r / (W z).s‖ ≤ 1
      rw [norm_div,
        div_le_one (norm_pos_iff.mpr (hS_ne z hz))]; exact (hW_Jc z hz).norm_r_lt_norm_s.le
  let cH := mkUnitHInfty ((hW_hol.2.1.mono hball_sub).div (hW_hol.2.2.2.mono hball_sub) hS_ne)
    fun z hz ↦ by
      change ‖(W z).q / (W z).s‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hS_ne z hz))]
      nlinarith [(hW_Jc z hz).one_le_norm_s_sq_sub_norm_q_sq, norm_nonneg (W z).q,
        norm_nonneg (W z).s]
  let dH := mkUnitHInfty ((hW_hol.1.mono hball_sub).div (hW_hol.2.2.2.mono hball_sub) hS_ne)
    fun z hz ↦ by
      change ‖(W z).p / (W z).s‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hS_ne z hz))]; exact (hW_Jc z hz).norm_p_le_norm_s
  let I : Circle → HInftyBanachAlg (ball (0 : ℂ) 1) := fun lam ↦ mkUnitHInfty
    ((((hW_hol.1.mono hball_sub).mul (differentiableOn_const _)).add
        (hW_hol.2.1.mono hball_sub)).div
      (((hW_hol.2.2.1.mono hball_sub).mul (differentiableOn_const _)).add
        (hW_hol.2.2.2.mono hball_sub))
      (fun z hz ↦ (hW_Jc z hz).den_ne_zero (Circle.norm_coe lam).le))
    (fun z hz ↦ (hW_Jc z hz).norm_mobius_le_one (Circle.norm_coe lam).le)
  have hcG_le : ∀ z : ball (0 : ℂ) 1, ‖cH.val z - G.val z‖ ≤ 2 * ‖(blaschkeSeqHInfty 1 ha).val z‖ :=
    fun z ↦ by
    rcases hWN_pt z.val (hΩ_sub (Or.inl z.property)) with ⟨_, hq, _, hs⟩
    have hlimL : Tendsto (fun N ↦ ‖(WN N z.val).mobius 0 - G.val z‖) atTop
        (𝓝 ‖cH.val z - G.val z‖) := by
      simp_rw [show ∀ N, (WN N z.val).mobius 0 = (WN N z.val).q / (WN N z.val).s from fun N ↦ by
        simp [Mat2.mobius]]
      exact ((hq.div hs (hS_ne z.val z.property)).sub tendsto_const_nhds).norm
    have hlimR : Tendsto (fun N ↦ 2 * ‖∏ k ∈ Finset.range N, b k z.val‖) atTop
        (𝓝 (2 * ‖(blaschkeSeqHInfty 1 ha).val z‖)) := by
      have h1 := (hb_lim z.val z.property).norm; rw [norm_mul, Circle.norm_coe, one_mul] at h1
      exact tendsto_const_nhds.mul h1
    refine le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun N ↦ ?_)
    dsimp only; obtain ⟨ω, hω_le, hG_eq⟩ := hG_WN N z
    rw [hG_eq, norm_sub_rev, ← hWN_det N z.val]
    exact (hWN_Jc N z.val (ball_subset_closedBall z.property)).norm_mobius_sub_mobius_zero_le hω_le
  have hc_mem : ∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), cH - G = blaschkeSeqHInfty 1 ha * h := by
    obtain ⟨h, _, hh⟩ := exists_hInfty_div_of_norm_le_mul
      (isBoundedHolomorphicOn_bcfZeroExtend (cH - G)).1
      (isBoundedHolomorphicOn_bcfZeroExtend (blaschkeSeqHInfty 1 ha)).1
      z₀.property (by rw [bcfZeroExtend_of_mem _ z₀.property]; exact hB_z₀)
      (by norm_num : (0 : ℝ) ≤ 2)
      (fun z hz ↦ by rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]; exact hcG_le ⟨z,
        hz⟩)
    refine ⟨h, Subtype.ext (BoundedContinuousFunction.ext fun z ↦ ?_)⟩
    have h1 := hh z
    rwa [bcfZeroExtend_of_mem _ z.property, bcfZeroExtend_of_mem _ z.property] at h1
  refine ⟨aH, bH, cH, dH, I, norm_mkUnitHInfty_le_one _ _, norm_mkUnitHInfty_le_one _ _,
    norm_mkUnitHInfty_le_one _ _, norm_mkUnitHInfty_le_one _ _,
    fun z ↦ ⟨hS_ne z.val z.property, rfl, rfl, rfl, rfl⟩,
    fun z ↦ ⟨inv_ne_zero (hS_ne z.val z.property), by
      change ‖(W z.val).r / (W z.val).s‖ < 1
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (hS_ne z.val z.property))]
      exact (hW_Jc z.val z.property).norm_r_lt_norm_s⟩,
    fun z ↦ by
      change (W z.val).p / (W z.val).s - (W z.val).q / (W z.val).s * ((W z.val).r / (W z.val).s) =
        (u₀ : ℂ) * blaschkeSeqMap 1 a z.val * ((W z.val).s)⁻¹ ^ 2
      rw [← hW_det z.val z.property]; simp only [Mat2.det]; field_simp [hS_ne z.val z.property],
    fun lam ↦ norm_mkUnitHInfty_le_one _ _,
    fun lam z ↦ by
      change ((W z.val).p * (lam : ℂ) + (W z.val).q) / ((W z.val).r * (lam : ℂ) + (W z.val).s) =
        ((W z.val).p / (W z.val).s * (lam : ℂ) + (W z.val).q / (W z.val).s) /
          ((W z.val).r / (W z.val).s * (lam : ℂ) + 1)
      field_simp [hS_ne z.val z.property],
    fun lam ↦ by
      rw [extendsAnalyticallyAcross_iff]
      refine ⟨Ω ∩ (fun z ↦ (W z).r * (lam : ℂ) + (W z).s) ⁻¹' {0}ᶜ, fun z ↦ (W z).mobius (lam : ℂ),
        ((hW_hol.2.2.1.continuousOn.mul continuousOn_const).add
          hW_hol.2.2.2.continuousOn).isOpen_inter_preimage hΩ_open isOpen_compl_singleton,
        union_subset (fun z hz ↦ ⟨hΩ_sub (Or.inl hz),
          (hW_Jc z hz).den_ne_zero (Circle.norm_coe lam).le⟩)
          (fun ζ hζ ↦ ⟨hΩ_sub (Or.inr hζ),
            (hW_Ju ζ hζ).isJContractive.den_ne_zero (Circle.norm_coe lam).le⟩),
        (((hW_hol.1.mono inter_subset_left).mul (differentiableOn_const _)).add
          (hW_hol.2.1.mono inter_subset_left)).div
          (((hW_hol.2.2.1.mono inter_subset_left).mul (differentiableOn_const _)).add
            (hW_hol.2.2.2.mono inter_subset_left)) fun _ hz ↦ hz.2,
        fun z hz ↦ by rw [bcfZeroExtend_of_mem _ hz]; rfl⟩,
    fun lam z ↦ by
      have hIc : ‖(I lam).val z - cH.val z‖ ≤ 2 * ‖(blaschkeSeqHInfty 1 ha).val z‖ := by
        rw [show (I lam).val z - cH.val z = (W z.val).mobius (lam : ℂ) - (W z.val).mobius 0 by
          change ((W z.val).p * (lam : ℂ) + (W z.val).q) / ((W z.val).r * (lam : ℂ) + (W z.val).s) -
            (W z.val).q / (W z.val).s = _; simp [Mat2.mobius]]
        have h2 := (hW_Jc z.val z.property).norm_mobius_sub_mobius_zero_le (Circle.norm_coe lam).le
        rwa [hW_det z.val z.property, norm_mul, Circle.norm_coe, one_mul] at h2
      calc ‖(I lam).val z - G.val z‖ =
            ‖((I lam).val z - cH.val z) + (cH.val z - G.val z)‖ := by ring_nf
        _ ≤ ‖(I lam).val z - cH.val z‖ + ‖cH.val z - G.val z‖ := norm_add_le _ _
        _ ≤ 4 * ‖(blaschkeSeqHInfty 1 ha).val z‖ := by linarith [hcG_le z],
    hc_mem, fun f hf ⟨h, hh⟩ ↦ ?_⟩
  have hnorm_le : ∀ z ∈ ball (0 : ℂ) 1,
      ‖bcfZeroExtend f.val z * (W z).s - (W z).q‖ ≤ ‖(W z).p - bcfZeroExtend f.val z * (W z).r‖ :=
    fun z hz ↦ by
      rw [bcfZeroExtend_of_mem _ hz]; rcases hWN_pt z (hΩ_sub (Or.inl hz)) with ⟨hp, hq, hr, hs⟩
      refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.mul hs).sub hq).norm)
        ((hp.sub (tendsto_const_nhds.mul hr)).norm) (Eventually.of_forall fun N ↦ ?_)
      dsimp only; obtain ⟨tail, htail⟩ := hb_tail N
      obtain ⟨ωN, hωN_le, hωN_eq⟩ := hWN_fwd N f hf ⟨tail * h, fun w ↦ by
        have h1 : f.val w - G.val w = (blaschkeSeqHInfty 1 ha).val w * h.val w :=
          congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val w) hh
        change f.val w - G.val w = (∏ k ∈ Finset.range N, b k w.val) * (tail.val w * h.val w)
        rw [h1, htail w]; ring⟩
      have hωN_pt : ‖ωN.val ⟨z, hz⟩‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm ωN.val ⟨z, hz⟩).trans hωN_le
      have hmul := congrArg (· * ((WN N z).r * ωN.val ⟨z, hz⟩ + (WN N z).s)) (hωN_eq ⟨z, hz⟩)
      rw [Mat2.mobius,
        div_mul_cancel₀ _ ((hWN_Jc N z (ball_subset_closedBall hz)).den_ne_zero hωN_pt)] at hmul
      rw [show f.val ⟨z, hz⟩ * (WN N z).s - (WN N z).q =
          ((WN N z).p - f.val ⟨z, hz⟩ * (WN N z).r) * ωN.val ⟨z, hz⟩ by linear_combination hmul,
            norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hωN_pt
  have hB_ne_z₀ : (W z₀.val).p - bcfZeroExtend f.val z₀.val * (W z₀.val).r ≠ 0 := by
    rw [hW_R0, mul_zero, sub_zero]; intro hp0
    have hdet := hW_det z₀.val z₀.property
    simp only [Mat2.det, hp0, zero_mul, hW_R0, mul_zero, sub_self] at hdet
    exact mul_ne_zero (Circle.coe_ne_zero u₀) hB_z₀ hdet.symm
  obtain ⟨ω, hω_le, hω_eq⟩ := exists_hInfty_div_of_norm_le_mul
    (((isBoundedHolomorphicOn_bcfZeroExtend f).1.mul (hW_hol.2.2.2.mono hball_sub)).sub
      (hW_hol.2.1.mono hball_sub))
    ((hW_hol.1.mono hball_sub).sub
      ((isBoundedHolomorphicOn_bcfZeroExtend f).1.mul (hW_hol.2.2.1.mono hball_sub)))
    z₀.property hB_ne_z₀ zero_le_one (fun z hz ↦ by rw [one_mul]; exact hnorm_le z hz)
  refine ⟨ω, hω_le, fun z ↦ ?_⟩
  have h1 : f.val z * (W z.val).s - (W z.val).q =
      ((W z.val).p - f.val z * (W z.val).r) * ω.val z := by
    have h0 := hω_eq z; dsimp only [Pi.sub_apply,
      Pi.mul_apply] at h0; rwa [bcfZeroExtend_of_mem _ z.property] at h0
  change f.val z * ((W z.val).r / (W z.val).s * ω.val z + 1) =
    (W z.val).p / (W z.val).s * ω.val z + (W z.val).q / (W z.val).s
  field_simp [hS_ne z.val z.property]; linear_combination h1

/-- **Potapov normalization and limit of the Schur–Nevanlinna transfer matrix**: given a Blaschke
sequence $a : \mathbb{N} \to B(0, 1)$, functions $G, w \in H^\infty_b(B(0, 1))$ with
$\|G\| + \|w\| \le 1$, and a basepoint $z_0 \in B(0, 1)$ with $B_0(z_0) \ne 0$ and $w(z_0) \ne 0$,
constructs the Potapov-normalized finite-level transfer matrices $(P_N, Q_N, R_N, S_N)$ with
$R_N(z_0) = 0$, their locally uniform holomorphic limit $(P, Q, R, S)$ on
$\Omega = \{z \mid \forall \zeta \in \overline{\mathrm{range}(a)},\, \bar\zeta z \ne 1\}$, the
bounded holomorphic parameters $(a_H, b_H, c_H, d_H)$, and the one-parameter family
$I : \mathbb{T} \to H^\infty_b(B(0, 1))$ extending analytically across
$S(0, 1) \setminus \overline{\mathrm{range}(a)}$, approximating $G$ within $4\|B_0\|$, and
parametrizing every contraction $f \in H^\infty_b(B(0, 1))$ with $B_0 \mid (f - G)$. -/
theorem exists_schurNevanlinna_potapov_limit
    {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {G w : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hGw : ∀ z : ball (0 : ℂ) 1, ‖G.val z‖ + ‖w.val z‖ ≤ 1)
    {z₀ : ball (0 : ℂ) 1}
    (hB_z₀ : (blaschkeSeqHInfty 1 ha).val z₀ ≠ 0)
    (hw_z₀ : w.val z₀ ≠ 0) :
    let Ω : Set ℂ := {z : ℂ | ∀ ζ ∈ closure (Set.range a), conj ζ * z ≠ 1}
    ∃ (u₀ : Circle) (b : ℕ → ℂ → ℂ)
      (PN QN RN SN : ℕ → ℂ → ℂ) (P Q R S : ℂ → ℂ)
      (aH bH cH dH : HInftyBanachAlg (ball (0 : ℂ) 1))
      (I : Circle → HInftyBanachAlg (ball (0 : ℂ) 1)),
      IsOpen Ω ∧
      ball (0 : ℂ) 1 ∪ (sphere (0 : ℂ) 1 \ closure (Set.range a)) ⊆ Ω ∧
      (∀ k, ContinuousOn (b k) (closedBall (0 : ℂ) 1) ∧
        (∀ ζ ∈ sphere (0 : ℂ) 1, ‖b k ζ‖ = 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖b k z‖ ≤ 1)) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun N ↦ ∏ k ∈ Finset.range N, b k z) atTop
          (𝓝 ((u₀ : ℂ) * blaschkeSeqMap 1 a z))) ∧
      (∀ N, ∃ tail : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ z : ball (0 : ℂ) 1,
        (blaschkeSeqHInfty 1 ha).val z = (∏ k ∈ Finset.range N, b k z.val) * tail.val z) ∧
      (∀ N, DifferentiableOn ℂ (PN N) Ω ∧ DifferentiableOn ℂ (QN N) Ω ∧
        DifferentiableOn ℂ (RN N) Ω ∧ DifferentiableOn ℂ (SN N) Ω) ∧
      (∀ N, ContinuousOn (PN N) (closedBall (0 : ℂ) 1) ∧
        ContinuousOn (QN N) (closedBall (0 : ℂ) 1) ∧
        ContinuousOn (RN N) (closedBall (0 : ℂ) 1) ∧
        ContinuousOn (SN N) (closedBall (0 : ℂ) 1)) ∧
      (∀ N, RN N z₀.val = 0) ∧
      (∀ N, ∀ ζ ∈ sphere (0 : ℂ) 1,
        ‖SN N ζ‖ ^ 2 - ‖RN N ζ‖ ^ 2 = 1 ∧
        PN N ζ = (∏ k ∈ Finset.range N, b k ζ) * conj (SN N ζ) ∧
        QN N ζ = (∏ k ∈ Finset.range N, b k ζ) * conj (RN N ζ)) ∧
      (∀ N, ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖SN N z‖ ^ 2 - ‖RN N z‖ ^ 2) ∧
      (∀ N z, PN N z * SN N z - QN N z * RN N z = ∏ k ∈ Finset.range N, b k z) ∧
      (∀ N (f : HInftyBanachAlg (ball (0 : ℂ) 1)), ‖f‖ ≤ 1 →
        (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
          ∀ z : ball (0 : ℂ) 1, f.val z - G.val z = (∏ k ∈ Finset.range N, b k z.val) * h.val z) →
        ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
          ∀ z : ball (0 : ℂ) 1,
            f.val z = (PN N z.val * ω.val z + QN N z.val) / (RN N z.val * ω.val z + SN N z.val)) ∧
      (DifferentiableOn ℂ P Ω ∧ DifferentiableOn ℂ Q Ω ∧
        DifferentiableOn ℂ R Ω ∧ DifferentiableOn ℂ S Ω) ∧
      (TendstoLocallyUniformlyOn PN P atTop Ω ∧ TendstoLocallyUniformlyOn QN Q atTop Ω ∧
        TendstoLocallyUniformlyOn RN R atTop Ω ∧ TendstoLocallyUniformlyOn SN S atTop Ω) ∧
      ‖aH‖ ≤ 1 ∧ ‖bH‖ ≤ 1 ∧ ‖cH‖ ≤ 1 ∧ ‖dH‖ ≤ 1 ∧
      (∀ z : ball (0 : ℂ) 1, S z.val ≠ 0 ∧ aH.val z = (S z.val)⁻¹ ∧ bH.val z = R z.val / S z.val ∧
        cH.val z = Q z.val / S z.val ∧ dH.val z = P z.val / S z.val) ∧
      (∀ z : ball (0 : ℂ) 1, aH.val z ≠ 0 ∧ ‖bH.val z‖ < 1) ∧
      (∀ z : ball (0 : ℂ) 1,
        dH.val z - cH.val z * bH.val z =
          (u₀ : ℂ) * (blaschkeSeqHInfty 1 ha).val z * (aH.val z) ^ 2) ∧
      (∀ lam : Circle, ‖I lam‖ ≤ 1) ∧
      (∀ (lam : Circle) (z : ball (0 : ℂ) 1),
        (I lam).val z = (dH.val z * (lam : ℂ) + cH.val z) / (bH.val z * (lam : ℂ) + 1)) ∧
      (∀ lam : Circle,
        ExtendsAnalyticallyAcross (bcfZeroExtend (I lam).val)
          (sphere (0 : ℂ) 1 \ closure (Set.range a))) ∧
      (∀ (lam : Circle) (z : ball (0 : ℂ) 1),
        ‖(I lam).val z - G.val z‖ ≤ 4 * ‖(blaschkeSeqHInfty 1 ha).val z‖) ∧
      (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), cH - G = blaschkeSeqHInfty 1 ha * h) ∧
      (∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), ‖f‖ ≤ 1 →
        (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1), f - G = blaschkeSeqHInfty 1 ha * h) →
        ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
          ∀ z : ball (0 : ℂ) 1,
            f.val z * (bH.val z * ω.val z + 1) = dH.val z * ω.val z + cH.val z) := by
  intro Ω
  obtain ⟨b, ρ, u₀, wk, Ap, Aq, Ar, As, gSeq,
    hΩ_open, hΩ_sub, hρ, hb_props, hb_comp, hb_lim, hb_tail, hwk,
    hA0, hA_rec_e, hA_hol, hA_cont, hA_det, hG_eq, hA_fwd⟩ :=
    exists_schurNevanlinna_finite_recursion ha hGw hB_z₀ hw_z₀
  let A : ℕ → ℂ → Mat2 := fun N z ↦ ⟨Ap N z, Aq N z, Ar N z, As N z⟩
  have hA_zero : ∀ z, A 0 z = Mat2.one := fun z ↦ Mat2.ext_iff.mpr (hA0 z)
  have hA_rec : ∀ k z, A (k + 1) z = (A k z).mul ((schurConst (wk k)).mul (diagFactor (b k z))) :=
    fun k z ↦ by
      rcases hA_rec_e k z with ⟨hp, hq, hr, hs⟩; rw [Mat2.ext_iff]
      simp only [A, schurConst, diagFactor, Mat2.smul, Mat2.mul]
      exact ⟨by rw [hp]; ring, by rw [hq]; ring, by rw [hr]; ring, by rw [hs]; ring⟩
  have hA_Jc : ∀ N, ∀ z ∈ closedBall (0 : ℂ) 1, (A N z).IsJContractive := fun N z hz ↦ by
    induction N with
    | zero => rw [hA_zero z]; exact Mat2.isJContractive_one
    | succ k ih => rw [hA_rec k z]; exact Mat2.isJContractive_mul ih (Mat2.isJContractive_mul
        (schurConst_isJUnitary (hwk k)).isJContractive
        (diagFactor_isJContractive ((hb_props k).2.2.2 z hz)))
  have hA_Ju : ∀ N, ∀ ζ ∈ sphere (0 : ℂ) 1, (A N ζ).IsJUnitary := fun N ζ hζ ↦ by
    induction N with
    | zero => rw [hA_zero ζ]; exact Mat2.isJUnitary_one
    | succ k ih => rw [hA_rec k ζ]; exact Mat2.isJUnitary_mul ih (Mat2.isJUnitary_mul
        (schurConst_isJUnitary (hwk k)) (diagFactor_isJUnitary ((hb_props k).2.2.1 ζ hζ)))
  have hsr_le := weyl_disk_sr_bound ha hGw hB_z₀ hw_z₀ (fun k ↦ (hb_props k).2.2.2) hb_lim hb_tail
    (fun N ↦ hA_Jc N z₀.val (ball_subset_closedBall z₀.property)) (fun N ↦ hA_det N z₀.val) hA_fwd
  let A0 : ℕ → Mat2 := fun N ↦ A N z₀.val
  have hA0_rec : ∀ k, A0 (k + 1) = (A0 k).mul ((schurConst (wk k)).mul (diagFactor (ρ k : ℂ))) :=
    fun k ↦ by dsimp only [A0]; rw [hA_rec k z₀.val, (hρ k).2.2.1]
  have hA0_Jc : ∀ k, (A0 k).IsJContractive := fun k ↦
    hA_Jc k z₀.val (ball_subset_closedBall z₀.property)
  have hdet_ge : ∀ N, ‖(blaschkeSeqHInfty 1 ha).val z₀‖ ≤ ‖(A0 N).det‖ := fun N ↦ by
    have hP : ∀ n, ‖(A0 n).det‖ = ∏ k ∈ Finset.range n, ρ k := fun n ↦ by
      change ‖Ap n z₀.val * As n z₀.val - Aq n z₀.val * Ar n z₀.val‖ = _
      rw [hA_det n z₀.val, norm_prod]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [(hρ k).2.2.1, Complex.norm_of_nonneg (hρ k).1.le]
    have hlim : Tendsto (fun n ↦ ∏ k ∈ Finset.range n,
      ρ k) atTop (𝓝 ‖(blaschkeSeqHInfty 1 ha).val z₀‖) := by
      have h1 := (hb_lim z₀.val z₀.property).norm; rw [norm_mul, Circle.norm_coe, one_mul] at h1
      exact h1.congr fun n ↦ by
        rw [norm_prod]
        exact Finset.prod_congr rfl fun k _ ↦ by
          rw [(hρ k).2.2.1, Complex.norm_of_nonneg (hρ k).1.le]
    have hanti : Antitone (fun n ↦ ∏ k ∈ Finset.range n, ρ k) := antitone_nat_of_succ_le fun n ↦ by
      rw [Finset.prod_range_succ]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun k _ ↦ (hρ k).1.le) (hρ n).2.1.le
    rw [hP N]; exact le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun m hm ↦ hanti hm⟩)
  let seq := potapovSeq (hA_zero z₀.val) hA0_rec hwk (fun k ↦ (hρ k).2.1) hA0_Jc
  have hsum_pot := potapov_summable (hA_zero z₀.val) hA0_rec hwk (fun k ↦ (hρ k).1)
    (fun k ↦ (hρ k).2.1) hA0_Jc seq
    (by linarith [hsr_le 0, (hA0_Jc 0).one_le_norm_s_sq_sub_norm_r_sq])
    (norm_pos_iff.mpr hB_z₀) hsr_le hdet_ge
  let E : ℕ → ℂ → Mat2 := fun k z ↦
    let V := potapovV (seq k).U (wk k); let R := potapovRot V (ρ k)
    (R.sub Mat2.one).add (((potapovProj V).mul R).smul (b k z - 1))
  let WN : ℕ → ℂ → Mat2 := fun N z ↦ (A N z).mul (seq N).U
  have hWN_eq : ∀ N z, WN N z = matProd (fun k ↦ E k z) N := fun N z ↦
    potapov_matProd_eq hwk seq rfl (fun _ ↦ rfl) hA_zero hA_rec N z
  obtain ⟨W, hW_hol, hWp_lim, hWq_lim, hWr_lim, hWs_lim⟩ :=
    exists_holomorphic_limit_matProd hΩ_open E
      (fun k ↦ by
        have hb := (hb_props k).1; simp only [E, Mat2.add, Mat2.sub, Mat2.smul]
        exact ⟨by fun_prop (disch := assumption), by fun_prop (disch := assumption),
          by fun_prop (disch := assumption), by fun_prop (disch := assumption)⟩)
      (fun K hKΩ hKc ↦ potapov_compact_majorant (fun k ↦ ⟨(hρ k).1, (hρ k).2.1, (hρ k).2.2.2⟩)
        (fun k ↦ (hb_props k).1) hb_comp hsum_pot hKΩ hKc)
  have hWN_Jc : ∀ N, ∀ z ∈ closedBall (0 : ℂ) 1, (WN N z).IsJContractive := fun N z hz ↦
    Mat2.isJContractive_mul (hA_Jc N z hz) (seq N).hU_Ju.isJContractive
  have hWN_Ju : ∀ N, ∀ ζ ∈ sphere (0 : ℂ) 1, (WN N ζ).IsJUnitary := fun N ζ hζ ↦
    Mat2.isJUnitary_mul (hA_Ju N ζ hζ) (seq N).hU_Ju
  have hWN_det : ∀ N z, (WN N z).det = ∏ k ∈ Finset.range N, b k z := fun N z ↦ by
    simp only [WN, Mat2.det_mul, (seq N).hU_det, mul_one]; exact hA_det N z
  have hWN_loc :
      TendstoLocallyUniformlyOn (fun N z ↦ (WN N z).p) (fun z ↦ (W z).p) atTop Ω ∧
      TendstoLocallyUniformlyOn (fun N z ↦ (WN N z).q) (fun z ↦ (W z).q) atTop Ω ∧
      TendstoLocallyUniformlyOn (fun N z ↦ (WN N z).r) (fun z ↦ (W z).r) atTop Ω ∧
      TendstoLocallyUniformlyOn (fun N z ↦ (WN N z).s) (fun z ↦ (W z).s) atTop Ω := by
    rw [show (fun N z ↦ (WN N z).p) = (fun N z ↦ (matProd (fun k ↦ E k z) N).p) from
        funext₂ fun N z ↦ congrArg Mat2.p (hWN_eq N z),
      show (fun N z ↦ (WN N z).q) = (fun N z ↦ (matProd (fun k ↦ E k z) N).q) from
        funext₂ fun N z ↦ congrArg Mat2.q (hWN_eq N z),
      show (fun N z ↦ (WN N z).r) = (fun N z ↦ (matProd (fun k ↦ E k z) N).r) from
        funext₂ fun N z ↦ congrArg Mat2.r (hWN_eq N z),
      show (fun N z ↦ (WN N z).s) = (fun N z ↦ (matProd (fun k ↦ E k z) N).s) from
        funext₂ fun N z ↦ congrArg Mat2.s (hWN_eq N z)]
    exact ⟨hWp_lim, hWq_lim, hWr_lim, hWs_lim⟩
  have hWN_pt : ∀ z ∈ Ω, Mat2.TendstoM (fun N ↦ WN N z) (W z) := fun z hz ↦
    ⟨hWN_loc.1.tendsto_at hz, hWN_loc.2.1.tendsto_at hz,
     hWN_loc.2.2.1.tendsto_at hz, hWN_loc.2.2.2.tendsto_at hz⟩
  have hWN_fwd : ∀ N (f : HInftyBanachAlg (ball (0 : ℂ) 1)), ‖f‖ ≤ 1 →
      (∃ h : HInftyBanachAlg (ball (0 : ℂ) 1),
        ∀ z : ball (0 : ℂ) 1, f.val z - G.val z = (∏ k ∈ Finset.range N, b k z.val) * h.val z) →
      ∃ ω : HInftyBanachAlg (ball (0 : ℂ) 1), ‖ω‖ ≤ 1 ∧
        ∀ z : ball (0 : ℂ) 1, f.val z = (WN N z.val).mobius (ω.val z) := fun N f hf hdiv ↦ by
    obtain ⟨ω₀, hω₀_le, hω₀_eq⟩ := hA_fwd N f hf hdiv
    let Uinv := (seq N).U.jInv; have hUinv_Jc := (seq N).hU_Ju.jInv.isJContractive
    have hω₀_pt : ∀ z : ball (0 : ℂ) 1, ‖ω₀.val z‖ ≤ 1 := fun z ↦
      (BoundedContinuousFunction.norm_coe_le_norm ω₀.val z).trans hω₀_le
    let ω := mkUnitHInfty
      ((((differentiableOn_const _).mul (isBoundedHolomorphicOn_bcfZeroExtend ω₀).1).add
          (differentiableOn_const _)).div
        (((differentiableOn_const _).mul (isBoundedHolomorphicOn_bcfZeroExtend ω₀).1).add
          (differentiableOn_const _))
        (fun z hz ↦ by
          change Uinv.r * bcfZeroExtend ω₀.val z + Uinv.s ≠ 0
          rw [bcfZeroExtend_of_mem _ hz]; exact hUinv_Jc.den_ne_zero (hω₀_pt ⟨z, hz⟩)))
      (fun z hz ↦ by
        change ‖Uinv.mobius (bcfZeroExtend ω₀.val z)‖ ≤ 1
        rw [bcfZeroExtend_of_mem _ hz]; exact hUinv_Jc.norm_mobius_le_one (hω₀_pt ⟨z, hz⟩))
    refine ⟨ω, norm_mkUnitHInfty_le_one _ _, fun z ↦ ?_⟩
    rw [show ω.val z = Uinv.mobius (ω₀.val z) by
        change Uinv.mobius (bcfZeroExtend ω₀.val z.val) = _; rw [bcfZeroExtend_of_mem _ z.property],
      ← Mat2.mobius_mul (hUinv_Jc.den_ne_zero (hω₀_pt z)),
      show (WN N z.val).mul Uinv = A N z.val by
        simp only [WN, Uinv, Mat2.mul_assoc_m, (seq N).hU_Ju.mul_jInv, Mat2.mul_one_m]]
    exact hω₀_eq z
  obtain ⟨aH, bH, cH, dH, I, hlim⟩ := limit_matrix_nevanlinna_data ha hB_z₀ hΩ_open hΩ_sub
    hb_lim hb_tail hWN_Jc hWN_det hWN_fwd hWN_pt hW_hol
    (fun z hz ↦ Mat2.isJContractive_of_tendsto (hWN_pt z (hΩ_sub (Or.inl hz)))
      fun N ↦ hWN_Jc N z (ball_subset_closedBall hz))
    (fun ζ hζ ↦ Mat2.isJUnitary_of_tendsto (hWN_pt ζ (hΩ_sub (Or.inr hζ))) fun N ↦ hWN_Ju N ζ hζ.1)
    (tendsto_nhds_unique (hWN_pt z₀.val (hΩ_sub (Or.inl z₀.property))).2.2.1
      (by simp only [show ∀ N, (WN N z₀.val).r =
        0 from fun N ↦ (seq N).hW0_r]; exact tendsto_const_nhds))
    (fun N z ↦ ⟨(seq N).U.jInv.mobius ((gSeq N).val z),
      (seq N).hU_Ju.jInv.isJContractive.norm_mobius_le_one (hG_eq N z).1.le, by
        rw [← Mat2.mobius_mul ((seq N).hU_Ju.jInv.isJContractive.den_ne_zero (hG_eq N z).1.le),
          show (WN N z.val).mul (seq N).U.jInv = A N z.val by
            simp only [WN, Mat2.mul_assoc_m, (seq N).hU_Ju.mul_jInv, Mat2.mul_one_m]]
        exact (hG_eq N z).2⟩)
  exact ⟨u₀, b,
    fun N z ↦ (WN N z).p, fun N z ↦ (WN N z).q, fun N z ↦ (WN N z).r, fun N z ↦ (WN N z).s,
    fun z ↦ (W z).p, fun z ↦ (W z).q, fun z ↦ (W z).r, fun z ↦ (W z).s,
    aH, bH, cH, dH, I, hΩ_open, hΩ_sub,
    fun k ↦ ⟨(hb_props k).2.1, (hb_props k).2.2.1, (hb_props k).2.2.2⟩,
    hb_lim, hb_tail,
    fun N ↦ by
      rcases hA_hol N with ⟨ap, aq, ar, as⟩; simp only [WN, A, Mat2.mul]
      exact ⟨(ap.mul (differentiableOn_const _)).add (aq.mul (differentiableOn_const _)),
        (ap.mul (differentiableOn_const _)).add (aq.mul (differentiableOn_const _)),
        (ar.mul (differentiableOn_const _)).add (as.mul (differentiableOn_const _)),
        (ar.mul (differentiableOn_const _)).add (as.mul (differentiableOn_const _))⟩,
    fun N ↦ by
      rcases hA_cont N with ⟨ap, aq, ar, as⟩; simp only [WN, A, Mat2.mul]
      exact ⟨(ap.mul continuousOn_const).add (aq.mul continuousOn_const),
        (ap.mul continuousOn_const).add (aq.mul continuousOn_const),
        (ar.mul continuousOn_const).add (as.mul continuousOn_const),
        (ar.mul continuousOn_const).add (as.mul continuousOn_const)⟩,
    fun N ↦ (seq N).hW0_r,
    fun N ζ hζ ↦ by
      have hpq := (hWN_Ju N ζ hζ).p_q_eq_det_mul_conj; rw [hWN_det N ζ] at hpq
      exact ⟨(hWN_Ju N ζ hζ).norm_s_sq_sub_norm_r_sq, hpq.1, hpq.2⟩,
    fun N z hz ↦ (hWN_Jc N z hz).one_le_norm_s_sq_sub_norm_r_sq,
    fun N z ↦ hWN_det N z, hWN_fwd, hW_hol, hWN_loc, hlim⟩

end MainTheorem

end PaperLib.Complex

end
