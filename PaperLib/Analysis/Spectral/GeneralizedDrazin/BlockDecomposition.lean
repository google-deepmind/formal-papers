/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.BanachAlgebra
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Block Decompositions and Additive Formulas for Generalized Drazin Inverses

Additive and Peirce-corner decomposition results for generalized (Koliha--Drazin) inverses in
complete normed rings and Banach algebras: the orthogonal-product series formula for $(a + b)^d$
when $a b = 0$, Peirce corner extraction and upper/lower-triangular synthesis for idempotents
with $p x (1 - p) = 0$ or $(1 - p) x p = 0$, the quadratic-nilpotent additive formula when
$a b^2 = 0$ and $a b a = 0$, and opposite-ring dualization.

## Main declarations

* Orthogonal-product sum: `gDrazinInverse_add_of_mul_eq_zero_spec`,
  `IsGDrazinInvertible.add_of_mul_eq_zero`, `gDrazinInverse_add_of_mul_eq_zero`.
* Peirce corner decompositions: `IsGDrazinInvertible.corner_of_mul_one_sub_eq_zero`,
  `IsGDrazinInvertible.corner_of_one_sub_mul_eq_zero`,
  `isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero`,
  `isGDrazinInvertible_of_idempotent_one_sub_mul_eq_zero`.
* Quadratic-nilpotent product sum: `IsGDrazinInvertible.add_of_mul_sq_eq_zero_of_mul_mul_eq_zero`.
* Opposite-ring transfer: `MulOpposite.isQuasinilpotent_op_iff`,
  `MulOpposite.isGDrazinInvertible_op_iff`, `MulOpposite.gDrazinInverse_op`,
  `MulOpposite.gDrazinSpectralIdempotent_op`.

## References

* Huanyin Chen, Marjan Sheibani, *The g-Drazin invertibility in a Banach algebra*,
  arXiv:2203.07568 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

section Helpers

section NormedHelpers

variable {A : Type*} [NormedRing A]

/-- Helper: if $z$ is quasinilpotent and $\|w_n\| \le C R^n$, then $z^n w_n \to 0$. -/
private lemma tendsto_quasinilpotent_pow_mul_zero' {z : A} (hz : IsQuasinilpotent z)
    (w : ℕ → A) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hw : ∀ n : ℕ, ‖w n‖ ≤ C * R ^ n) :
    Tendsto (fun n : ℕ ↦ z ^ n * w n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let ε : ℝ := (2 * (R + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz.tendsto_norm_pow_rpow ε hε_pos
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [inv_pow] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul C))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hdist := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hzn : ‖z ^ n‖ ≤ ε ^ n := by
    have hrpow : (‖z ^ n‖ ^ (n : ℝ)⁻¹) ^ (n : ℝ) ≤ ε ^ (n : ℝ) :=
      Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg n)
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, Real.rpow_natCast] at hrpow
  calc ‖z ^ n * w n‖ ≤ ‖z ^ n‖ * ‖w n‖ := norm_mul_le _ _
    _ ≤ ε ^ n * (C * R ^ n) := mul_le_mul hzn (hw n) (norm_nonneg _) (by positivity)
    _ = C * (ε * R) ^ n := by rw [mul_pow]; ring
    _ ≤ C * (2 ^ n)⁻¹ := by
        rw [← inv_pow]; gcongr; dsimp [ε]
        rw [← one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

/-- Symmetric helper: $w_n z^n \to 0$ when $z$ is quasinilpotent and $\|w_n\| \le C R^n$. -/
private lemma tendsto_mul_quasinilpotent_pow_zero' {z : A} (hz : IsQuasinilpotent z)
    (w : ℕ → A) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hw : ∀ n : ℕ, ‖w n‖ ≤ C * R ^ n) :
    Tendsto (fun n : ℕ ↦ w n * z ^ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let ε : ℝ := (2 * (R + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz.tendsto_norm_pow_rpow ε hε_pos
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [inv_pow] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul C))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hdist := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hzn : ‖z ^ n‖ ≤ ε ^ n := by
    have hrpow : (‖z ^ n‖ ^ (n : ℝ)⁻¹) ^ (n : ℝ) ≤ ε ^ (n : ℝ) :=
      Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg n)
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, Real.rpow_natCast] at hrpow
  calc ‖w n * z ^ n‖ ≤ ‖w n‖ * ‖z ^ n‖ := norm_mul_le _ _
    _ ≤ (C * R ^ n) * ε ^ n := mul_le_mul (hw n) hzn (by positivity) (by positivity)
    _ = C * (R * ε) ^ n := by rw [mul_pow]; ring
    _ ≤ C * (2 ^ n)⁻¹ := by
        rw [← inv_pow]; gcongr; dsimp [ε]
        rw [mul_comm R _, ← one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

/-- Helper: bound `‖a ^ n‖ ≤ max ‖1‖ 1 * ‖a‖ ^ n` in any normed ring. -/
private lemma norm_pow_le_const_mul' (a : A) (n : ℕ) : ‖a ^ n‖ ≤ max ‖(1 : A)‖ 1 * ‖a‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖a ^ (n + 1)‖ = ‖a ^ n * a‖ := by rw [pow_succ]
      _ ≤ ‖a ^ n‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ (max ‖(1 : A)‖ 1 * ‖a‖ ^ n) * ‖a‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg a)
      _ = max ‖(1 : A)‖ 1 * ‖a‖ ^ (n + 1) := by rw [pow_succ]; ring

private lemma norm_m2_topLeft_le (a : A) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    ‖Matrix.of (fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => a | 0, 1 => (0 : A) | 1, 0 => 0 | 1, 1 => 0)‖ ≤ ‖a‖ := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2,
      ‖(Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => a | 0, 1 => (0 : A) | 1, 0 => 0 | 1, 1 => 0)) i j‖₊) ≤ ‖a‖₊ := by
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i <;> simp [Fin.sum_univ_two]
  exact_mod_cast hsup

private lemma norm_m2_botRight_le (a : A) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    ‖Matrix.of (fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (0 : A) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => a)‖ ≤ ‖a‖ := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2,
      ‖(Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (0 : A) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => a)) i j‖₊) ≤ ‖a‖₊ := by
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i <;> simp [Fin.sum_univ_two]
  exact_mod_cast hsup

private lemma norm_m2_entry00_le (M : Matrix (Fin 2) (Fin 2) A) :
    let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
    ‖M 0 0‖ ≤ ‖M‖ := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  change ‖M 0 0‖ ≤ @Norm.norm _ Matrix.linftyOpNormedRing.toNorm M
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M 0 0‖₊ ≤ ∑ j : Fin 2, ‖M 0 j‖₊ := by simp [Fin.sum_univ_two]
  have h2 : (∑ j : Fin 2, ‖M 0 j‖₊) ≤
      Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊ :=
    Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) (Finset.mem_univ (0 : Fin 2))
  exact_mod_cast h1.trans h2

end NormedHelpers

section PureMatrix

variable {A : Type*}

private def m2 (u v w z : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u
    | 0, 1 => v
    | 1, 0 => w
    | 1, 1 => z

private lemma m2_zero_zero (u v w z : A) : m2 u v w z 0 0 = u := rfl

private lemma m2_zero_one (u v w z : A) : m2 u v w z 0 1 = v := rfl

private lemma m2_one_zero (u v w z : A) : m2 u v w z 1 0 = w := rfl

private lemma m2_one_one (u v w z : A) : m2 u v w z 1 1 = z := rfl

private lemma m2_ext {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A}
    (h00 : a₁ = a₂) (h01 : b₁ = b₂) (h10 : c₁ = c₂) (h11 : d₁ = d₂) :
    m2 a₁ b₁ c₁ d₁ = m2 a₂ b₂ c₂ d₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2, h00, h01, h10, h11]

end PureMatrix

section RingMatrix

variable {A : Type*} [Ring A]

private lemma m2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    m2 a₁ b₁ c₁ d₁ * m2 a₂ b₂ c₂ d₂ =
      m2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
         (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma m2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    m2 a₁ b₁ c₁ d₁ - m2 a₂ b₂ c₂ d₂ =
      m2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2]

end RingMatrix

end Helpers

section CompleteNormedRing

variable {A : Type*} [NormedRing A] [CompleteSpace A]

/-- **Additive formula for orthogonal products ($a b = 0$)**: if $a, b \in A^d$ and $a b = 0$,
then $a + b \in A^d$ and $(a + b)^d = \sum_{i=0}^\infty b^i b^\pi (a^d)^{i+1} +
\sum_{i=0}^\infty (b^d)^{i+1} a^i a^\pi$. -/
theorem gDrazinInverse_add_of_mul_eq_zero_spec {a b : A} (ha : IsGDrazinInvertible a)
    (hb : IsGDrazinInvertible b) (hab : a * b = 0) :
    IsGDrazinInverseOf (a + b)
      ((∑' i : ℕ, b ^ i * gDrazinSpectralIdempotent b * gDrazinInverse a ^ (i + 1)) +
       (∑' i : ℕ, gDrazinInverse b ^ (i + 1) * a ^ i * gDrazinSpectralIdempotent a)) := by
  let ad := gDrazinInverse a
  let bd := gDrazinInverse b
  let ap := gDrazinSpectralIdempotent a
  let bp := gDrazinSpectralIdempotent b
  have had := ha.isGDrazinInverseOf_gDrazinInverse
  have hbd := hb.isGDrazinInverseOf_gDrazinInverse
  have hbp_idem : IsIdempotentElem bp := isIdempotentElem_gDrazinSpectralIdempotent b
  have hap_idem : IsIdempotentElem ap := isIdempotentElem_gDrazinSpectralIdempotent a
  have hbp_comm : Commute b bp := commute_gDrazinSpectralIdempotent b
  have hap_comm : Commute a ap := commute_gDrazinSpectralIdempotent a
  have had_b : ad * b = 0 := by
    calc ad * b = (ad * a * ad) * b := by rw [had.2.1]
      _ = ad * (a * (ad * b)) := by simp only [mul_assoc]
      _ = ad * ((a * ad) * b) := by simp only [mul_assoc]
      _ = ad * ((ad * a) * b) := by rw [had.1.eq]
      _ = ad * (ad * (a * b)) := by simp only [mul_assoc]
      _ = 0 := by rw [hab, mul_zero, mul_zero]
  have ha_bd : a * bd = 0 := by
    calc a * bd = a * (bd * b * bd) := by rw [hbd.2.1]
      _ = a * (b * bd * bd) := by rw [hbd.1.eq]
      _ = (a * b) * bd ^ 2 := by rw [sq]; simp only [mul_assoc]
      _ = 0 := by rw [hab, zero_mul]
  have had_bd : ad * bd = 0 := by
    calc ad * bd = (ad * a * ad) * bd := by rw [had.2.1]
      _ = ad * ((a * ad) * bd) := by simp only [mul_assoc]
      _ = ad * ((ad * a) * bd) := by rw [had.1.eq]
      _ = ad * (ad * (a * bd)) := by simp only [mul_assoc]
      _ = 0 := by rw [ha_bd, mul_zero, mul_zero]
  have hap_b : ap * b = b := by
    dsimp [ap]; rw [gDrazinSpectralIdempotent_def, sub_mul, one_mul, mul_assoc, had_b, mul_zero,
      sub_zero]
  have ha_bp : a * bp = a := by
    dsimp [bp]; rw [gDrazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc, hab, zero_mul,
      sub_zero]
  have hbp_pow : ∀ i : ℕ, 1 ≤ i → b ^ i * bp = (b * bp) ^ i := by
    intro i hi
    rw [hbp_comm.mul_pow, ← Nat.sub_add_cancel hi, hbp_idem.pow_succ_eq]
  have hap_pow : ∀ i : ℕ, 1 ≤ i → a ^ i * ap = (a * ap) ^ i := by
    intro i hi
    rw [hap_comm.mul_pow, ← Nat.sub_add_cancel hi, hap_idem.pow_succ_eq]
  have hsum_b_aux : ∀ (R : ℝ), 0 ≤ R → Summable (fun i : ℕ ↦ ‖b ^ i * bp‖ * R ^ i) := by
    intro R hR
    have hqn : IsQuasinilpotent (b * bp) := hb.isQuasinilpotent_mul_gDrazinSpectralIdempotent
    let ε : ℝ := (2 * (R + 1))⁻¹
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hqn.tendsto_norm_pow_rpow ε (by positivity)
    refine Summable.of_norm_bounded_eventually (g := fun i : ℕ ↦ (2⁻¹ : ℝ) ^ i)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    filter_upwards [Nat.cofinite_eq_atTop.symm ▸ eventually_ge_atTop (max N 1)] with i hi
    have hi1 : 1 ≤ i := (le_max_right N 1).trans hi
    have hdist := hN i ((le_max_left N 1).trans hi)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hbi : ‖(b * bp) ^ i‖ ≤ ε ^ i := by
      have hr := Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg i)
      rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one, Real.rpow_natCast] at hr
    rw [Real.norm_of_nonneg (by positivity), hbp_pow i hi1]
    calc ‖(b * bp) ^ i‖ * R ^ i ≤ ε ^ i * R ^ i := mul_le_mul_of_nonneg_right hbi (by positivity)
      _ = (ε * R) ^ i := by rw [mul_pow]
      _ ≤ (2⁻¹ : ℝ) ^ i := by
          gcongr; dsimp [ε]
          rw [← one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hsum_a_aux : ∀ (R : ℝ), 0 ≤ R → Summable (fun i : ℕ ↦ R ^ i * ‖a ^ i * ap‖) := by
    intro R hR
    have hqn : IsQuasinilpotent (a * ap) := ha.isQuasinilpotent_mul_gDrazinSpectralIdempotent
    let ε : ℝ := (2 * (R + 1))⁻¹
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hqn.tendsto_norm_pow_rpow ε (by positivity)
    refine Summable.of_norm_bounded_eventually (g := fun i : ℕ ↦ (2⁻¹ : ℝ) ^ i)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    filter_upwards [Nat.cofinite_eq_atTop.symm ▸ eventually_ge_atTop (max N 1)] with i hi
    have hi1 : 1 ≤ i := (le_max_right N 1).trans hi
    have hdist := hN i ((le_max_left N 1).trans hi)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hai : ‖(a * ap) ^ i‖ ≤ ε ^ i := by
      have hr := Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg i)
      rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one, Real.rpow_natCast] at hr
    rw [Real.norm_of_nonneg (by positivity), hap_pow i hi1]
    calc R ^ i * ‖(a * ap) ^ i‖ ≤ R ^ i * ε ^ i := mul_le_mul_of_nonneg_left hai (by positivity)
      _ = (R * ε) ^ i := by rw [mul_pow]
      _ ≤ (2⁻¹ : ℝ) ^ i := by
          gcongr; dsimp [ε]
          rw [mul_comm R _, ← one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hsum1 : Summable (fun i : ℕ ↦ b ^ i * bp * ad ^ (i + 1)) := by
    refine .of_norm_bounded ((hsum_b_aux ‖ad‖ (norm_nonneg ad)).mul_right ‖ad‖) fun i ↦ ?_
    calc ‖b ^ i * bp * ad ^ (i + 1)‖ ≤ ‖b ^ i * bp‖ * ‖ad ^ (i + 1)‖ := norm_mul_le _ _
      _ ≤ ‖b ^ i * bp‖ * (‖ad‖ ^ i * ‖ad‖) :=
          mul_le_mul_of_nonneg_left ((norm_pow_le' ad (Nat.succ_pos i)).trans_eq (pow_succ ‖ad‖ i))
            (norm_nonneg _)
      _ = ‖b ^ i * bp‖ * ‖ad‖ ^ i * ‖ad‖ := by ring
  have hsum2 : Summable (fun i : ℕ ↦ bd ^ (i + 1) * a ^ i * ap) := by
    refine .of_norm_bounded ((hsum_a_aux ‖bd‖ (norm_nonneg bd)).mul_left ‖bd‖) fun i ↦ ?_
    calc ‖bd ^ (i + 1) * a ^ i * ap‖ = ‖bd ^ (i + 1) * (a ^ i * ap)‖ := by rw [mul_assoc]
      _ ≤ ‖bd ^ (i + 1)‖ * ‖a ^ i * ap‖ := norm_mul_le _ _
      _ ≤ (‖bd‖ * ‖bd‖ ^ i) * ‖a ^ i * ap‖ :=
          mul_le_mul_of_nonneg_right
            ((norm_pow_le' bd (Nat.succ_pos i)).trans_eq (pow_succ' ‖bd‖ i))
            (norm_nonneg _)
      _ = ‖bd‖ * (‖bd‖ ^ i * ‖a ^ i * ap‖) := by ring
  have hsum1_tail : Summable (fun i : ℕ ↦ b ^ (i + 1) * bp * ad ^ (i + 1)) := by
    refine .of_norm_bounded ((hsum_b_aux ‖ad‖ (norm_nonneg ad)).mul_right (‖b‖ * ‖ad‖)) fun i ↦ ?_
    calc ‖b ^ (i + 1) * bp * ad ^ (i + 1)‖
        = ‖b * (b ^ i * bp) * ad ^ (i + 1)‖ := by rw [pow_succ']; simp only [mul_assoc]
      _ ≤ ‖b‖ * ‖b ^ i * bp‖ * ‖ad ^ (i + 1)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖b‖ * ‖b ^ i * bp‖ * (‖ad‖ ^ i * ‖ad‖) :=
          mul_le_mul_of_nonneg_left ((norm_pow_le' ad (Nat.succ_pos i)).trans_eq (pow_succ ‖ad‖ i))
            (by positivity)
      _ = ‖b ^ i * bp‖ * ‖ad‖ ^ i * (‖b‖ * ‖ad‖) := by ring
  have hsum2_tail : Summable (fun i : ℕ ↦ bd ^ (i + 1) * a ^ (i + 1) * ap) := by
    refine .of_norm_bounded ((hsum_a_aux ‖bd‖ (norm_nonneg bd)).mul_left (‖bd‖ * ‖a‖)) fun i ↦ ?_
    calc ‖bd ^ (i + 1) * a ^ (i + 1) * ap‖
        = ‖bd ^ (i + 1) * a * (a ^ i * ap)‖ := by rw [pow_succ' (a : A) i]; simp only [mul_assoc]
      _ ≤ ‖bd ^ (i + 1)‖ * ‖a‖ * ‖a ^ i * ap‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖bd‖ * ‖bd‖ ^ i) * ‖a‖ * ‖a ^ i * ap‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              ((norm_pow_le' bd (Nat.succ_pos i)).trans_eq (pow_succ' ‖bd‖ i))
              (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖bd‖ * ‖a‖ * (‖bd‖ ^ i * ‖a ^ i * ap‖) := by ring
  let S1 := ∑' i : ℕ, b ^ i * bp * ad ^ (i + 1)
  let S2 := ∑' i : ℕ, bd ^ (i + 1) * a ^ i * ap
  let T1 := ∑' i : ℕ, b ^ (i + 1) * bp * ad ^ (i + 1)
  let T2 := ∑' i : ℕ, bd ^ (i + 1) * a ^ (i + 1) * ap
  have hS1_split : S1 = bp * ad + ∑' i : ℕ, b ^ (i + 1) * bp * ad ^ (i + 1 + 1) := by
    dsimp [S1]; rw [hsum1.tsum_eq_zero_add]; simp only [pow_zero, one_mul, zero_add, pow_one]
  have hS2_split : S2 = bd * ap + ∑' i : ℕ, bd ^ (i + 1 + 1) * a ^ (i + 1) * ap := by
    dsimp [S2]; rw [hsum2.tsum_eq_zero_add]; simp only [pow_zero, mul_one, zero_add, pow_one]
  have haS1 : a * S1 = a * ad := by
    have haT1 : a * (∑' i : ℕ, b ^ (i + 1) * bp * ad ^ (i + 1 + 1)) = 0 := by
      have hsum1_shift : Summable (fun i : ℕ ↦ b ^ (i + 1) * bp * ad ^ (i + 1 + 1)) := by
        simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum1
      rw [← hsum1_shift.tsum_mul_left a]
      convert tsum_zero with i
      rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc a b, hab, zero_mul, zero_mul, zero_mul]
    rw [hS1_split, mul_add, haT1, add_zero, ← mul_assoc, ha_bp]
  have hbS1 : b * S1 = T1 := by
    rw [← hsum1.tsum_mul_left b]
    congr 1; ext i; rw [← mul_assoc, ← mul_assoc, ← pow_succ']
  have hS1b : S1 * b = 0 := by
    rw [← hsum1.tsum_mul_right b]
    convert tsum_zero with i
    rw [pow_succ, ← mul_assoc (b ^ i * bp), mul_assoc (b ^ i * bp * ad ^ i) ad b, had_b, mul_zero]
  have hS1a : S1 * a = bp * (a * ad) + T1 := by
    rw [← hsum1.tsum_mul_right a, (hsum1.mul_right a).tsum_eq_zero_add]
    congr 1
    · simp only [zero_add, pow_zero, one_mul, pow_one, mul_assoc]; rw [← had.1.eq]
    · congr 1; ext j
      dsimp [ad]
      calc b ^ (j + 1) * bp * gDrazinInverse a ^ (j + 1 + 1) * a
          = b ^ (j + 1) * bp * (gDrazinInverse a ^ j *
              (gDrazinInverse a * (gDrazinInverse a * a))) := by
              rw [pow_succ (gDrazinInverse a) (j + 1), pow_succ (gDrazinInverse a) j]
              simp only [mul_assoc]
        _ = b ^ (j + 1) * bp * gDrazinInverse a ^ (j + 1) := by
              rw [← had.1.eq, ← mul_assoc (gDrazinInverse a) a (gDrazinInverse a), had.2.1,
                ← pow_succ (gDrazinInverse a) j]
  have haS2 : a * S2 = 0 := by
    rw [← hsum2.tsum_mul_left a]
    convert tsum_zero with i
    rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc a bd, ha_bd, zero_mul, zero_mul, zero_mul]
  have hbS2 : b * S2 = b * bd * ap + T2 := by
    rw [← hsum2.tsum_mul_left b, (hsum2.mul_left b).tsum_eq_zero_add]
    congr 1
    · simp only [zero_add, pow_one, pow_zero, mul_one, mul_assoc]
    · congr 1; ext j
      calc b * (bd ^ (j + 1 + 1) * a ^ (j + 1) * ap)
          = ((b * bd * bd) * bd ^ j) * a ^ (j + 1) * ap := by
              rw [pow_succ' (bd : A) (j + 1), pow_succ' (bd : A) j]; simp only [mul_assoc]
        _ = bd ^ (j + 1) * a ^ (j + 1) * ap := by
              rw [hbd.1.eq, hbd.2.1, ← pow_succ' (bd : A) j]
  have hS2a : S2 * a = T2 := by
    rw [← hsum2.tsum_mul_right a]
    congr 1; ext i
    calc bd ^ (i + 1) * a ^ i * ap * a
        = bd ^ (i + 1) * (a ^ i * (ap * a)) := by simp only [mul_assoc]
      _ = bd ^ (i + 1) * (a ^ i * (a * ap)) := by rw [hap_comm.eq]
      _ = bd ^ (i + 1) * (a ^ (i + 1) * ap) := by rw [pow_succ (a : A) i]; simp only [mul_assoc]
      _ = bd ^ (i + 1) * a ^ (i + 1) * ap := by rw [← mul_assoc]
  have hS2b : S2 * b = b * bd := by
    have hT2b : (∑' i : ℕ, bd ^ (i + 1 + 1) * a ^ (i + 1) * ap) * b = 0 := by
      have hsum2_shift : Summable (fun i : ℕ ↦ bd ^ (i + 1 + 1) * a ^ (i + 1) * ap) := by
        simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum2
      rw [← hsum2_shift.tsum_mul_right b]
      convert tsum_zero with i
      rw [mul_assoc _ ap b, hap_b, pow_succ (a : A) i, ← mul_assoc (bd ^ (i + 1 + 1)),
        mul_assoc (bd ^ (i + 1 + 1) * a ^ i) a b, hab, mul_zero]
    rw [hS2_split, add_mul, hT2b, add_zero, mul_assoc, hap_b, hbd.1.eq]
  have hprod_R : (a + b) * (S1 + S2) = (a * ad + T1) + (b * bd * ap + T2) := by
    rw [mul_add, add_mul, add_mul, haS1, hbS1, haS2, hbS2, zero_add]
  have hprod_L : (S1 + S2) * (a + b) = (bp * (a * ad) + T1) + (T2 + b * bd) := by
    rw [add_mul, mul_add, mul_add, hS1a, hS1b, hS2a, hS2b, add_zero]
  have hcomm : Commute (a + b) (S1 + S2) := by
    have hcancel : a * ad + b * bd * ap = bp * (a * ad) + b * bd := by
      dsimp [ap, bp]; rw [gDrazinSpectralIdempotent_def, gDrazinSpectralIdempotent_def]
      noncomm_ring
    rw [Commute, SemiconjBy, hprod_R, hprod_L]
    have hrearr2 : a * ad + T1 + (b * bd * ap + T2) = (a * ad + b * bd * ap) + (T1 + T2) := by
      abel
    have hrearr3 : bp * (a * ad) + T1 + (T2 + b * bd) = (bp * (a * ad) + b * bd) + (T1 + T2) := by
      abel
    rw [hrearr2, hrearr3, hcancel]
  have hS1_aad : S1 * (a * ad) = S1 := by
    rw [← hsum1.tsum_mul_right (a * ad)]
    congr 1; ext i
    dsimp [ad]
    rw [pow_succ (gDrazinInverse a) i, ← mul_assoc (b ^ i * bp),
      mul_assoc (b ^ i * bp * gDrazinInverse a ^ i) (gDrazinInverse a) (a * gDrazinInverse a),
      ← mul_assoc (gDrazinInverse a) a (gDrazinInverse a), had.2.1]
  have hbbd_S2 : (b * bd) * S2 = S2 := by
    rw [← hsum2.tsum_mul_left (b * bd)]
    congr 1; ext i
    rw [pow_succ' (bd : A) i, ← mul_assoc, ← mul_assoc, ← mul_assoc (b * bd) bd (bd ^ i),
      hbd.1.eq, hbd.2.1]
  have hS1_T1 : S1 * T1 = 0 := by
    rw [← hsum1_tail.tsum_mul_left S1]
    convert tsum_zero with i
    rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc S1 b, hS1b, zero_mul, zero_mul, zero_mul]
  have hS1_bd : S1 * bd = 0 := by
    rw [← hsum1.tsum_mul_right bd]
    convert tsum_zero with i
    rw [pow_succ, ← mul_assoc (b ^ i * bp), mul_assoc _ ad bd, had_bd, mul_zero]
  have hS1_T2 : S1 * T2 = 0 := by
    rw [← hsum2_tail.tsum_mul_left S1]
    convert tsum_zero with i
    rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc S1 bd, hS1_bd,
      zero_mul, zero_mul, zero_mul]
  have haap_S2 : (a * ap) * S2 = 0 := by
    rw [hap_comm.eq, mul_assoc, haS2, mul_zero]
  have haap_S1 : (a * ap) * S1 = 0 := by
    rw [hap_comm.eq, mul_assoc, haS1]
    dsimp [ap, ad]; rw [gDrazinSpectralIdempotent_def, sub_mul, one_mul, mul_assoc,
      ← mul_assoc (gDrazinInverse a) a (gDrazinInverse a), had.2.1, sub_self]
  have hT2_S2 : T2 * S2 = 0 := by
    rw [← hsum2_tail.tsum_mul_right S2]
    convert tsum_zero with i
    rw [pow_succ (a : A) i, ← mul_assoc (bd ^ (i + 1)), mul_assoc _ a ap, mul_assoc _ (a * ap) S2,
      haap_S2, mul_zero]
  have hT2_S1 : T2 * S1 = 0 := by
    rw [← hsum2_tail.tsum_mul_right S1]
    convert tsum_zero with i
    rw [pow_succ (a : A) i, ← mul_assoc (bd ^ (i + 1)), mul_assoc _ a ap, mul_assoc _ (a * ap) S1,
      haap_S1, mul_zero]
  have hbd_S1 : bd * S1 = 0 := by
    rw [← hsum1.tsum_mul_left bd]
    convert tsum_zero with i
    calc bd * (b ^ i * bp * ad ^ (i + 1))
        = (bd * b ^ i) * bp * ad ^ (i + 1) := by simp only [mul_assoc]
      _ = (b ^ i * bd) * bp * ad ^ (i + 1) := by rw [(hbd.1.pow_left i).symm.eq]
      _ = b ^ i * (bd * bp) * ad ^ (i + 1) := by simp only [mul_assoc]
      _ = 0 := by rw [gDrazinInverse_mul_gDrazinSpectralIdempotent, mul_zero, zero_mul]
  have hidem_sum : (S1 + S2) * (a + b) * (S1 + S2) = S1 + S2 := by
    have h1 : S1 * ((a + b) * S1) = S1 := by
      rw [add_mul, haS1, hbS1, mul_add, hS1_aad, hS1_T1, add_zero]
    have h2 : S1 * ((a + b) * S2) = 0 := by
      rw [add_mul, haS2, hbS2, zero_add, mul_add, ← mul_assoc S1 (b * bd), ← mul_assoc S1 b bd,
        hS1b, zero_mul, zero_mul, hS1_T2, add_zero]
    have h3 : (S2 * (a + b)) * S2 = S2 := by
      rw [mul_add, hS2a, hS2b, add_mul, hT2_S2, hbbd_S2, zero_add]
    have h4 : (S2 * (a + b)) * S1 = 0 := by
      rw [mul_add, hS2a, hS2b, add_mul, hT2_S1, mul_assoc b bd S1, hbd_S1, mul_zero, add_zero]
    calc (S1 + S2) * (a + b) * (S1 + S2)
        = S1 * ((a + b) * S1) + S1 * ((a + b) * S2) +
            (S2 * (a + b)) * S1 + (S2 * (a + b)) * S2 := by noncomm_ring
      _ = S1 + 0 + 0 + S2 := by rw [h1, h2, h3, h4]
      _ = S1 + S2 := by abel
  -- Quasinilpotence of `(a + b) - (a + b)^2 * (S1 + S2)` via `u + v` with `v * u = 0`
  let u := b * bp * ap - b * T1
  let v := bp * (a * ap) - T2 * a
  have hdef_split : (a + b) - (a + b) ^ 2 * (S1 + S2) = u + v := by
    have h1 : (a + b) - (a + b) ^ 2 * (S1 + S2) = (a + b) * (1 - (a + b) * (S1 + S2)) := by
      rw [mul_sub, mul_one, sq, mul_assoc]
    have h2 : 1 - (a + b) * (S1 + S2) = bp * ap - T1 - T2 := by
      rw [hprod_R]
      dsimp [ap, bp]
      rw [gDrazinSpectralIdempotent_def, gDrazinSpectralIdempotent_def]
      noncomm_ring
    have ha_bp_ap : a * (bp * ap) = a * ap := by rw [← mul_assoc, ha_bp]
    have ha_T1 : a * T1 = 0 := by
      rw [← hsum1_tail.tsum_mul_left a]
      convert tsum_zero with i
      rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc a b, hab, zero_mul, zero_mul, zero_mul]
    have ha_T2 : a * T2 = 0 := by
      rw [← hsum2_tail.tsum_mul_left a]
      convert tsum_zero with i
      rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc a bd, ha_bd,
        zero_mul, zero_mul, zero_mul]
    have hb_T2 : b * T2 = b * bd * (a * ap) + T2 * a := by
      rw [← hsum2_tail.tsum_mul_left b, (hsum2_tail.mul_left b).tsum_eq_zero_add]
      congr 1
      · simp only [zero_add, pow_one, ← mul_assoc]
      · rw [← hsum2_tail.tsum_mul_right a]; congr 1; ext i
        calc b * (bd ^ (i + 1 + 1) * a ^ (i + 1 + 1) * ap)
            = ((b * bd) * bd ^ (i + 1)) * (a ^ (i + 1) * (a * ap)) := by
                rw [pow_succ' (bd : A) (i + 1), pow_succ (a : A) (i + 1)]; simp only [mul_assoc]
          _ = bd ^ (i + 1) * (a ^ (i + 1) * (ap * a)) := by
                rw [pow_succ' (bd : A) i, ← mul_assoc (b * bd) bd (bd ^ i), hbd.1.eq, hbd.2.1,
                  hap_comm.eq]
          _ = bd ^ (i + 1) * a ^ (i + 1) * ap * a := by simp only [mul_assoc]
    have hcancel_a : a * ap - b * bd * (a * ap) = bp * (a * ap) := by
      dsimp [bp]; rw [gDrazinSpectralIdempotent_def]; noncomm_ring
    rw [h1, h2, add_mul, mul_sub, mul_sub, mul_sub, mul_sub, ha_bp_ap, ha_T1, ha_T2, sub_zero,
      sub_zero, hb_T2, ← mul_assoc b bp ap]
    dsimp [u, v]
    have hrearr : a * ap + (b * bp * ap - b * T1 - (b * bd * (a * ap) + T2 * a)) =
        (b * bp * ap - b * T1) + ((a * ap - b * bd * (a * ap)) - T2 * a) := by noncomm_ring
    rw [hrearr, hcancel_a]
  have hT1_bbp : T1 * (b * bp) = 0 := by
    rw [← hsum1_tail.tsum_mul_right (b * bp)]
    convert tsum_zero with i
    rw [pow_succ (ad : A) i, ← mul_assoc (b ^ (i + 1) * bp),
      mul_assoc (b ^ (i + 1) * bp * ad ^ i) ad (b * bp),
      ← mul_assoc ad b bp, had_b, zero_mul, mul_zero]
  have hu_pow : ∀ n : ℕ, 1 ≤ n → u ^ n = (b * bp) ^ n * (ap - T1) := by
    have hu_fact : u = (b * bp) * (ap - T1) := by
      dsimp [u]
      have hbT1_eq : (b * bp) * T1 = b * T1 := by
        rw [← hsum1_tail.tsum_mul_left (b * bp), ← hsum1_tail.tsum_mul_left b]
        congr 1; ext i
        calc (b * bp) * (b ^ (i + 1) * bp * ad ^ (i + 1))
            = b * (bp * (b ^ (i + 1) * bp)) * ad ^ (i + 1) := by simp only [mul_assoc]
          _ = b * ((b ^ (i + 1) * bp) * bp) * ad ^ (i + 1) := by
              rw [((hbp_comm.pow_left (i + 1)).symm.mul_right (Commute.refl bp)).eq]
          _ = b * (b ^ (i + 1) * (bp * bp)) * ad ^ (i + 1) := by simp only [mul_assoc]
          _ = b * (b ^ (i + 1) * bp * ad ^ (i + 1)) := by rw [hbp_idem.eq]; simp only [mul_assoc]
      rw [mul_sub, hbT1_eq]
    have hstep : (ap - T1) * (b * bp) = b * bp := by
      rw [sub_mul, hT1_bbp, sub_zero, ← mul_assoc, hap_b]
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [hu_fact]
    | succ m hm ih =>
      rw [pow_succ, ih, pow_succ, hu_fact]
      calc (b * bp) ^ m * (ap - T1) * ((b * bp) * (ap - T1))
          = (b * bp) ^ m * ((ap - T1) * (b * bp)) * (ap - T1) := by simp only [mul_assoc]
        _ = (b * bp) ^ m * (b * bp) * (ap - T1) := by rw [hstep]
  have hu_qn : IsQuasinilpotent u := by
    refine (hb.isQuasinilpotent_mul_gDrazinSpectralIdempotent).of_eventually_norm_pow_le
      (C := ‖ap - T1‖) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hu_pow n hn, mul_comm ‖ap - T1‖]
    exact norm_mul_le _ _
  have haap_b : (a * ap) * b = 0 := by rw [mul_assoc, hap_b, hab]
  have haap_T2 : (a * ap) * T2 = 0 := by
    rw [hap_comm.eq, mul_assoc]
    have ha_T2' : a * T2 = 0 := by
      rw [← hsum2_tail.tsum_mul_left a]
      convert tsum_zero with i
      rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc a bd, ha_bd,
        zero_mul, zero_mul, zero_mul]
    rw [ha_T2', mul_zero]
  have hv_pow : ∀ n : ℕ, 1 ≤ n → v ^ n = (bp - T2) * (a * ap) ^ n := by
    have hv_fact : v = (bp - T2) * (a * ap) := by
      dsimp [v]
      rw [sub_mul]
      congr 1
      rw [← mul_assoc T2 a ap, ← hsum2_tail.tsum_mul_right a,
        ← (hsum2_tail.mul_right a).tsum_mul_right ap]
      congr 1; ext i
      calc bd ^ (i + 1) * a ^ (i + 1) * ap * a
          = bd ^ (i + 1) * a ^ (i + 1) * (ap * a) := by simp only [mul_assoc]
        _ = bd ^ (i + 1) * a ^ (i + 1) * (ap * (ap * a)) := by
            rw [← mul_assoc ap ap a, hap_idem.eq]
        _ = bd ^ (i + 1) * a ^ (i + 1) * (ap * (a * ap)) := by rw [hap_comm.eq]
        _ = bd ^ (i + 1) * a ^ (i + 1) * ap * a * ap := by simp only [mul_assoc]
    have hstep : (a * ap) * (bp - T2) = a * ap := by
      have haap_bp : (a * ap) * bp = a * ap := by
        dsimp [bp]; rw [gDrazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc, haap_b,
          zero_mul, sub_zero]
      rw [mul_sub, haap_T2, sub_zero, haap_bp]
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [hv_fact]
    | succ m hm ih =>
      rw [pow_succ', ih, pow_succ', hv_fact]
      calc (bp - T2) * (a * ap) * ((bp - T2) * (a * ap) ^ m)
          = (bp - T2) * ((a * ap) * (bp - T2)) * (a * ap) ^ m := by simp only [mul_assoc]
        _ = (bp - T2) * (a * ap) * (a * ap) ^ m := by rw [hstep]
        _ = (bp - T2) * ((a * ap) * (a * ap) ^ m) := by simp only [mul_assoc]
  have hv_qn : IsQuasinilpotent v := by
    refine (ha.isQuasinilpotent_mul_gDrazinSpectralIdempotent).of_eventually_norm_pow_le
      (C := ‖bp - T2‖) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hv_pow n hn]
    exact norm_mul_le _ _
  have hvu : v * u = 0 := by
    have haap_u : (a * ap) * u = 0 := by
      calc (a * ap) * u = (a * ap * b) * bp * ap - (a * ap * b) * T1 := by
            dsimp [u]; noncomm_ring
        _ = 0 := by rw [haap_b]; noncomm_ring
    rw [← pow_one v, hv_pow 1 le_rfl, pow_one, mul_assoc, haap_u, mul_zero]
  exact ⟨hcomm, hidem_sum, hdef_split ▸ isQuasinilpotent_add_of_mul_eq_zero hu_qn hv_qn hvu⟩

/-- If $a, b \in A^d$ and $a b = 0$, then $a + b \in A^d$. -/
theorem IsGDrazinInvertible.add_of_mul_eq_zero {a b : A} (ha : IsGDrazinInvertible a)
    (hb : IsGDrazinInvertible b) (hab : a * b = 0) : IsGDrazinInvertible (a + b) :=
  ⟨_, gDrazinInverse_add_of_mul_eq_zero_spec ha hb hab⟩

/-- Series formula for $(a + b)^d$ when $a, b \in A^d$ and $a b = 0$. -/
theorem gDrazinInverse_add_of_mul_eq_zero {a b : A} (ha : IsGDrazinInvertible a)
    (hb : IsGDrazinInvertible b) (hab : a * b = 0) :
    gDrazinInverse (a + b) =
      (∑' i : ℕ, b ^ i * gDrazinSpectralIdempotent b * gDrazinInverse a ^ (i + 1)) +
      (∑' i : ℕ, gDrazinInverse b ^ (i + 1) * a ^ i * gDrazinSpectralIdempotent a) :=
  (gDrazinInverse_add_of_mul_eq_zero_spec ha hb hab).eq_gDrazinInverse.symm

omit [CompleteSpace A] in
/-- **Peirce corner extraction (upper-left)**: if $p = p^2$, $p x (1 - p) = 0$, $x \in A^d$, and
$(1 - p) x (1 - p) \in A^d$, then $p x p \in A^d$ with $(p x p)^d = p x^d p$. -/
theorem IsGDrazinInvertible.corner_of_mul_one_sub_eq_zero {p x : A} (hp : IsIdempotentElem p)
    (hpxq : p * x * (1 - p) = 0) (hx : IsGDrazinInvertible x)
    (hx22 : IsGDrazinInvertible ((1 - p) * x * (1 - p))) :
    IsGDrazinInvertible (p * x * p) := by
  let q := 1 - p
  have hq : IsIdempotentElem q := hp.one_sub
  have hpq : p * q = 0 := hp.mul_one_sub_self
  have hqp : q * p = 0 := hp.one_sub_mul_self
  have hp_add_q : p + q = 1 := add_sub_cancel p 1
  let y := gDrazinInverse x
  have hy := hx.isGDrazinInverseOf_gDrazinInverse
  let x22 := q * x * q
  let w := gDrazinInverse x22
  have hx22' : IsGDrazinInvertible x22 := hx22
  have hw : IsGDrazinInverseOf x22 w := hx22'.isGDrazinInverseOf_gDrazinInverse
  have hqw_comm : Commute q w := (hx22'.commute_gDrazinInverse_of_commute (by
    rw [Commute, SemiconjBy]; dsimp [x22]
    calc (q * x * q) * q = q * x * (q * q) := by simp only [mul_assoc]
      _ = q * x * q := by rw [hq.eq]
      _ = (q * q) * x * q := by rw [hq.eq]
      _ = q * (q * x * q) := by simp only [mul_assoc])).symm
  have hw_corner : q * w * q = w := by
    calc q * w * q = q * (w * x22 * w) * q := by rw [hw.2.1]
      _ = (q * w) * x22 * (w * q) := by simp only [mul_assoc]
      _ = (w * q) * x22 * (q * w) := by rw [hqw_comm.eq]
      _ = w * (q * x22 * q) * w := by simp only [mul_assoc]
      _ = w * x22 * w := by
          have hqx22q : q * x22 * q = x22 := by
            dsimp [x22]
            calc q * (q * x * q) * q = (q * q) * x * (q * q) := by simp only [mul_assoc]
              _ = q * x * q := by rw [hq.eq]
          rw [hqx22q]
      _ = w := hw.2.1
  have hqw : q * w = w := by
    calc q * w = q * (q * w * q) := by rw [hw_corner]
      _ = (q * q) * w * q := by simp only [mul_assoc]
      _ = q * w * q := by rw [hq.eq]
      _ = w := hw_corner
  have hxq : x * q = x22 := by
    calc x * q = (p + q) * x * q := by rw [hp_add_q, one_mul]
      _ = p * x * q + q * x * q := by noncomm_ring
      _ = x22 := by dsimp [q, x22] at hpxq ⊢; rw [hpxq, zero_add]
  have hxx22 : x * x22 = x22 ^ 2 := by
    calc x * x22 = (x * q) * x * q := by dsimp [x22]; simp only [mul_assoc]
      _ = x22 * x * q := by rw [hxq]
      _ = x22 * (x * q) := by simp only [mul_assoc]
      _ = x22 ^ 2 := by rw [hxq, sq]
  have hxq_pow : ∀ n : ℕ, 1 ≤ n → x ^ n * q = x22 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simpa using hxq
    | succ m hm ih =>
      rcases m with _ | k
      · omega
      · rw [pow_succ', mul_assoc, ih, pow_succ' x22 k, ← mul_assoc x x22, hxx22, sq, mul_assoc,
          ← pow_succ', ← pow_succ']
  let z := y * x
  have hz_idem : IsIdempotentElem z := by
    dsimp [z]; rw [IsIdempotentElem, ← mul_assoc (y * x) y x, hy.2.1]
  have hxz : Commute x z := by
    dsimp [z]; rw [Commute, SemiconjBy, ← mul_assoc x y x, ← hy.1.eq]
  have hd_pow : ∀ n : ℕ, 1 ≤ n → (x - x ^ 2 * y) ^ n = (1 - z) * x ^ n := by
    intro n hn
    have h1 : x - x ^ 2 * y = (1 - z) * x := by
      dsimp [z, y]
      calc x - x ^ 2 * gDrazinInverse x
          = x - x * (x * gDrazinInverse x) := by rw [sq, mul_assoc]
        _ = x - x * (gDrazinInverse x * x) := by rw [hy.1.eq]
        _ = x - (x * gDrazinInverse x) * x := by rw [mul_assoc]
        _ = x - (gDrazinInverse x * x) * x := by rw [hy.1.eq]
        _ = (1 - gDrazinInverse x * x) * x := by rw [sub_mul, one_mul]
    have hcomm1 : Commute (1 - z) x := (Commute.one_left x).sub_left hxz.symm
    rw [← Nat.sub_add_cancel hn, h1, hcomm1.mul_pow, hz_idem.one_sub.pow_succ_eq]
  have h1mz_x22w : (1 - z) * (x22 * w) = 0 := by
    have hseq : ∀ n : ℕ, 1 ≤ n → (1 - z) * (x22 * w) = (x - x ^ 2 * y) ^ n * w ^ n := by
      intro n hn
      calc (1 - z) * (x22 * w) = (1 - z) * (x22 ^ n * w ^ n) := by
            rw [pow_mul_pow_eq_mul_of_commute_of_mul_self hw.1 hw.2.1 hn]
        _ = (1 - z) * ((x ^ n * q) * w ^ n) := by rw [hxq_pow n hn]
        _ = ((1 - z) * x ^ n) * (q * w ^ n) := by simp only [mul_assoc]
        _ = (x - x ^ 2 * y) ^ n * w ^ n := by
            rw [hd_pow n hn]
            congr 1
            rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn) with ⟨m, rfl⟩
            rw [pow_succ', ← mul_assoc, hqw]
    have ht := tendsto_quasinilpotent_pow_mul_zero' hy.2.2 (fun n ↦ w ^ n)
      (le_trans zero_le_one (le_max_right ‖(1 : A)‖ 1)) (norm_nonneg w)
      (fun n ↦ norm_pow_le_const_mul' w n)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hseq n hn)) ht
  have hpy_x22w : p * y * (x22 * w) = 0 := by
    have hz_x22w : z * (x22 * w) = x22 * w := by
      have h1 : (1 - z) * (x22 * w) = x22 * w - z * (x22 * w) := by noncomm_ring
      rw [h1] at h1mz_x22w
      exact (sub_eq_zero.mp h1mz_x22w).symm
    have hzw : z * w = w := by
      calc z * w = z * (w * x22 * w) := by rw [hw.2.1]
        _ = z * ((x22 * w) * w) := by rw [hw.1.eq]
        _ = (z * (x22 * w)) * w := by simp only [mul_assoc]
        _ = (x22 * w) * w := by rw [hz_x22w]
        _ = w * x22 * w := by rw [hw.1.eq]
        _ = w := hw.2.1
    have hxw : x * w = x22 * w := by
      calc x * w = x * (q * w) := by rw [hqw]
        _ = (x * q) * w := by simp only [mul_assoc]
        _ = x22 * w := by rw [hxq]
    calc p * y * (x22 * w) = p * y * (x * w) := by rw [hxw]
      _ = p * (z * w) := by dsimp [z]; simp only [mul_assoc]
      _ = p * w := by rw [hzw]
      _ = p * (q * w) := by rw [hqw]
      _ = (p * q) * w := by simp only [mul_assoc]
      _ = 0 := by rw [hpq, zero_mul]
  have hpy_rest : p * y * (q - x22 * w) = 0 := by
    have hseq : ∀ n : ℕ, 1 ≤ n →
        p * y * (q - x22 * w) = (p * y ^ (n + 1)) * (x22 - x22 ^ 2 * w) ^ n := by
      intro n hn
      have hypow : y = y ^ (n + 1) * x ^ n := by
        conv_lhs =>
          dsimp [y]
          rw [eq_pow_mul_pow_succ_of_commute_of_mul_self hy.1 hy.2.1 n, (hy.1.pow_pow n (n + 1)).eq]
      calc p * y * (q - x22 * w)
          = p * y ^ (n + 1) * (x ^ n * q - x ^ n * (x22 * w)) := by
            conv_lhs => rw [hypow]
            noncomm_ring
        _ = p * y ^ (n + 1) * (x22 ^ n - x22 ^ n * (x22 * w)) := by
            have hq_e2 : q * (x22 * w) = x22 * w := by
              dsimp [x22]; rw [← mul_assoc q (q * x * q) w, ← mul_assoc q (q * x) q,
                ← mul_assoc q q x, hq.eq]
            have h1 : x ^ n * (x22 * w) = x22 ^ n * (x22 * w) := by
              calc x ^ n * (x22 * w) = x ^ n * (q * (x22 * w)) := by rw [hq_e2]
                _ = (x ^ n * q) * (x22 * w) := by simp only [mul_assoc]
                _ = x22 ^ n * (x22 * w) := by rw [hxq_pow n hn]
            rw [hxq_pow n hn, h1]
        _ = (p * y ^ (n + 1)) * (x22 - x22 ^ 2 * w) ^ n := by
            congr 1
            rw [hw.sub_sq_mul_pow_eq hn]
            noncomm_ring
    have ht := tendsto_mul_quasinilpotent_pow_zero' hw.2.2 (fun n ↦ p * y ^ (n + 1))
      (mul_nonneg (mul_nonneg (norm_nonneg p) (norm_nonneg y))
        (le_trans zero_le_one (le_max_right ‖(1 : A)‖ 1))) (norm_nonneg y)
      (fun n ↦ by
        rw [pow_succ', ← mul_assoc]
        calc ‖p * y * y ^ n‖ ≤ ‖p * y‖ * ‖y ^ n‖ := norm_mul_le _ _
          _ ≤ (‖p‖ * ‖y‖) * (max ‖(1 : A)‖ 1 * ‖y‖ ^ n) :=
              mul_le_mul (norm_mul_le p y) (norm_pow_le_const_mul' y n) (norm_nonneg _)
                (mul_nonneg (norm_nonneg p) (norm_nonneg y))
          _ = (‖p‖ * ‖y‖ * max ‖(1 : A)‖ 1) * ‖y‖ ^ n := by ring)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hseq n hn)) ht
  have hpyq : p * y * q = 0 := by
    have : p * y * q = p * y * (x22 * w) + p * y * (q - x22 * w) := by noncomm_ring
    rw [this, hpy_x22w, hpy_rest, add_zero]
  have hpxq' : p * x * q = 0 := hpxq
  have hpx_eq : p * x = p * x * p := by
    have : p * x * (p + q) = p * x * p + p * x * q := by noncomm_ring
    rw [hp_add_q, mul_one, hpxq', add_zero] at this
    exact this
  have hpy_eq : p * y = p * y * p := by
    have : p * y * (p + q) = p * y * p + p * y * q := by noncomm_ring
    rw [hp_add_q, mul_one, hpyq, add_zero] at this
    exact this
  let x11 := p * x * p
  let y11 := p * y * p
  have hx11_eq : x11 = p * x := hpx_eq.symm
  have hy11_eq : y11 = p * y := hpy_eq.symm
  have hpx_pow : ∀ n : ℕ, 1 ≤ n → (p * x) ^ n = p * x ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      calc (p * x) ^ (m + 1) = (p * x) * (p * x) ^ m := by rw [pow_succ']
        _ = (p * x) * (p * x ^ m) := by rw [ih]
        _ = (p * x * p) * x ^ m := by simp only [mul_assoc]
        _ = (p * x) * x ^ m := by rw [← hpx_eq]
        _ = p * (x * x ^ m) := by simp only [mul_assoc]
        _ = p * x ^ (m + 1) := by rw [← pow_succ']
  have hpy_pow : ∀ n : ℕ, 1 ≤ n → (p * y) ^ n = p * y ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      calc (p * y) ^ (m + 1) = (p * y) * (p * y) ^ m := by rw [pow_succ']
        _ = (p * y) * (p * y ^ m) := by rw [ih]
        _ = (p * y * p) * y ^ m := by simp only [mul_assoc]
        _ = (p * y) * y ^ m := by rw [← hpy_eq]
        _ = p * (y * y ^ m) := by simp only [mul_assoc]
        _ = p * y ^ (m + 1) := by rw [← pow_succ']
  have hpx_pow_p : ∀ n : ℕ, 1 ≤ n → p * x ^ n * p = p * x ^ n := by
    intro n hn
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn) with ⟨m, rfl⟩
    calc p * x ^ (m + 1) * p = (p * x) ^ (m + 1) * p := by rw [hpx_pow (m + 1) hn]
      _ = (p * x) ^ m * (p * x * p) := by rw [pow_succ]; simp only [mul_assoc]
      _ = (p * x) ^ m * (p * x) := by rw [← hpx_eq]
      _ = p * x ^ (m + 1) := by rw [← pow_succ, hpx_pow (m + 1) hn]
  have hcomm11 : Commute x11 y11 := by
    rw [hx11_eq, hy11_eq, Commute, SemiconjBy]
    calc (p * x) * (p * y) = (p * x * p) * y := by simp only [mul_assoc]
      _ = p * (x * y) := by rw [← hpx_eq]; simp only [mul_assoc]
      _ = p * (y * x) := by rw [hy.1.eq]
      _ = (p * y) * x := by simp only [mul_assoc]
      _ = (p * y * p) * x := by conv_lhs => rw [hpy_eq]
      _ = (p * y) * (p * x) := by simp only [mul_assoc]
  have hyxy11 : y11 * x11 * y11 = y11 := by
    rw [hx11_eq, hy11_eq]
    have h1 : (p * x) * (p * y) = (p * x) * y := by
      calc (p * x) * (p * y) = (p * x * p) * y := by simp only [mul_assoc]
        _ = (p * x) * y := by rw [← hpx_eq]
    have h2 : (p * y) * (p * x) = p * y * x := by
      calc (p * y) * (p * x) = (p * y * p) * x := by simp only [mul_assoc]
        _ = p * y * x := by rw [← hpy_eq]
    calc (p * y) * (p * x) * (p * y)
        = (p * y) * ((p * x) * (p * y)) := by simp only [mul_assoc]
      _ = (p * y) * ((p * x) * y) := by rw [h1]
      _ = ((p * y) * (p * x)) * y := by simp only [mul_assoc]
      _ = (p * y * x) * y := by rw [h2]
      _ = p * (y * x * y) := by simp only [mul_assoc]
      _ = p * y := by rw [hy.2.1]
  have hdef11 : x11 - x11 ^ 2 * y11 = p * (x - x ^ 2 * y) * p := by
    have h1 : x11 ^ 2 * y11 = p * (x ^ 2 * y) * p := by
      rw [hx11_eq, hpx_pow 2 (by norm_num)]
      dsimp [y11]
      calc (p * x ^ 2) * (p * y * p)
          = ((p * x ^ 2) * (p * y)) * p := by simp only [mul_assoc]
        _ = ((p * x ^ 2 * p) * y) * p := by simp only [mul_assoc]
        _ = (p * x ^ 2 * y) * p := by rw [hpx_pow_p 2 (by norm_num)]
        _ = p * (x ^ 2 * y) * p := by simp only [mul_assoc]
    rw [h1, hx11_eq, hpx_eq]
    noncomm_ring
  have hd_upper : p * (x - x ^ 2 * y) * (1 - p) = 0 := by
    have hterm : (p * x * p) * y * (x * q) = 0 := by
      rw [hxq]; dsimp [x22]
      calc (p * x * p) * y * (q * x * q)
          = p * x * (p * y * q) * (x * q) := by simp only [mul_assoc]
        _ = 0 := by rw [hpyq]; simp only [mul_zero, zero_mul]
    calc p * (x - x ^ 2 * y) * q
        = p * x * q - p * (x * (x * y)) * q := by noncomm_ring
      _ = 0 - p * (x * (y * x)) * q := by rw [hpxq', hy.1.eq]
      _ = - ((p * x) * y * (x * q)) := by simp only [mul_assoc, zero_sub]
      _ = - ((p * x * p) * y * (x * q)) := by nth_rw 1 [hpx_eq]
      _ = 0 := by rw [hterm, neg_zero]
  have hpd_eq : p * (x - x ^ 2 * y) = p * (x - x ^ 2 * y) * p := by
    have : p * (x - x ^ 2 * y) * (p + q) =
        p * (x - x ^ 2 * y) * p + p * (x - x ^ 2 * y) * q := by noncomm_ring
    rw [hp_add_q, mul_one, hd_upper, add_zero] at this
    exact this
  have hdef11_pow : ∀ n : ℕ, 1 ≤ n → (x11 - x11 ^ 2 * y11) ^ n = p * (x - x ^ 2 * y) ^ n := by
    intro n hn
    rw [hdef11, ← hpd_eq]
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      calc (p * (x - x ^ 2 * y)) ^ (m + 1)
          = (p * (x - x ^ 2 * y)) * (p * (x - x ^ 2 * y)) ^ m := by rw [pow_succ']
        _ = (p * (x - x ^ 2 * y)) * (p * (x - x ^ 2 * y) ^ m) := by rw [ih]
        _ = (p * (x - x ^ 2 * y) * p) * (x - x ^ 2 * y) ^ m := by simp only [mul_assoc]
        _ = (p * (x - x ^ 2 * y)) * (x - x ^ 2 * y) ^ m := by rw [← hpd_eq]
        _ = p * ((x - x ^ 2 * y) * (x - x ^ 2 * y) ^ m) := by simp only [mul_assoc]
        _ = p * (x - x ^ 2 * y) ^ (m + 1) := by rw [← pow_succ']
  have hqn11 : IsQuasinilpotent (x11 - x11 ^ 2 * y11) := by
    refine hy.2.2.of_eventually_norm_pow_le (C := ‖p‖) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hdef11_pow n hn]
    exact norm_mul_le _ _
  exact ⟨y11, hcomm11, hyxy11, hqn11⟩

/-- **Peirce upper-triangular synthesis**: if $p = p^2$, $p x (1 - p) = 0$, $p x p \in A^d$, and
$(1 - p) x (1 - p) \in A^d$, then $x \in A^d$. -/
theorem isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero {p x : A} (hp : IsIdempotentElem p)
    (hpxq : p * x * (1 - p) = 0) (hx11 : IsGDrazinInvertible (p * x * p))
    (hx22 : IsGDrazinInvertible ((1 - p) * x * (1 - p))) :
    IsGDrazinInvertible x := by
  let q := 1 - p
  have hp_add_q : p + q = 1 := add_sub_cancel p 1
  have hxp_inv : IsGDrazinInvertible (x * p) := by
    have heq1 : (x * p) * p = x * p := by rw [mul_assoc, hp.eq]
    have heq2 : p * (x * p) = p * x * p := by rw [mul_assoc]
    rw [← heq1, isGDrazinInvertible_mul_comm, heq2]
    exact hx11
  have horth : (x * p) * (q * x * q) = 0 := by
    calc (x * p) * (q * x * q) = x * (p * q) * (x * q) := by simp only [mul_assoc]
      _ = 0 := by rw [hp.mul_one_sub_self]; simp only [mul_zero, zero_mul]
  have hsum : x * p + q * x * q = x := by
    calc x * p + q * x * q = (p + q) * x * p + q * x * q := by rw [hp_add_q, one_mul]
      _ = p * x * p + q * x * p + (p * x * q + q * x * q) := by
          dsimp [q] at hpxq ⊢; rw [hpxq, zero_add]; noncomm_ring
      _ = (p + q) * x * (p + q) := by noncomm_ring
      _ = x := by rw [hp_add_q, one_mul, mul_one]
  rw [← hsum]
  exact hxp_inv.add_of_mul_eq_zero hx22 horth

omit [CompleteSpace A] in
/-- **Peirce corner extraction (lower-right)**: if $p = p^2$, $(1 - p) x p = 0$, $x \in A^d$, and
$p x p \in A^d$, then $(1 - p) x (1 - p) \in A^d$. -/
theorem IsGDrazinInvertible.corner_of_one_sub_mul_eq_zero {p x : A} (hp : IsIdempotentElem p)
    (hqxp : (1 - p) * x * p = 0) (hx : IsGDrazinInvertible x)
    (hx11 : IsGDrazinInvertible (p * x * p)) :
    IsGDrazinInvertible ((1 - p) * x * (1 - p)) := by
  have h1p : IsIdempotentElem (1 - p) := hp.one_sub
  have hqxp' : (1 - p) * x * (1 - (1 - p)) = 0 := by rwa [sub_sub_cancel]
  have hx11' : IsGDrazinInvertible ((1 - (1 - p)) * x * (1 - (1 - p))) := by rwa [sub_sub_cancel]
  exact hx.corner_of_mul_one_sub_eq_zero h1p hqxp' hx11'

/-- **Peirce lower-triangular synthesis**: if $p = p^2$, $(1 - p) x p = 0$, $p x p \in A^d$, and
$(1 - p) x (1 - p) \in A^d$, then $x \in A^d$. -/
theorem isGDrazinInvertible_of_idempotent_one_sub_mul_eq_zero {p x : A} (hp : IsIdempotentElem p)
    (hqxp : (1 - p) * x * p = 0) (hx11 : IsGDrazinInvertible (p * x * p))
    (hx22 : IsGDrazinInvertible ((1 - p) * x * (1 - p))) :
    IsGDrazinInvertible x := by
  have h1p : IsIdempotentElem (1 - p) := hp.one_sub
  have hqxp' : (1 - p) * x * (1 - (1 - p)) = 0 := by rwa [sub_sub_cancel]
  have hx11' : IsGDrazinInvertible ((1 - (1 - p)) * x * (1 - (1 - p))) := by rwa [sub_sub_cancel]
  exact isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero h1p hqxp' hx22 hx11'

/-- **Additive formula for quadratic-nilpotent products ($a b^2 = 0$ and $a b a = 0$)**:
if $a, b \in A^d$, $a b^2 = 0$, and $a b a = 0$, then $a + b \in A^d$. -/
theorem IsGDrazinInvertible.add_of_mul_sq_eq_zero_of_mul_mul_eq_zero {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b)
    (hab2 : a * b ^ 2 = 0) (haba : a * b * a = 0) :
    IsGDrazinInvertible (a + b) := by
  let : NormedRing (Matrix (Fin 2) (Fin 2) A) := Matrix.linftyOpNormedRing
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
  let ab : A := a * b
  have hab_nil : IsNilpotent ab := ⟨2, by
    dsimp [ab]; rw [sq, ← mul_assoc (a * b) a b, haba, zero_mul]⟩
  have hab_inv : IsGDrazinInvertible ab := ⟨0, IsGDrazinInverseOf.zero_of_isNilpotent hab_nil⟩
  have ha2_ab : IsGDrazinInvertible (a ^ 2 + ab) := by
    rw [add_comm]
    refine hab_inv.add_of_mul_eq_zero ha.pow_two ?_
    dsimp [ab]; rw [sq, ← mul_assoc (a * b) a a, haba, zero_mul]
  let p : Matrix (Fin 2) (Fin 2) A := m2 1 0 0 0
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]; dsimp [p]; rw [m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp
  have h1mp : (1 : Matrix (Fin 2) (Fin 2) A) - p = m2 0 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, m2]
  let H : Matrix (Fin 2) (Fin 2) A := m2 a 1 ab 0
  have hH2_eq : H ^ 2 = m2 (a ^ 2 + ab) a 0 ab := by
    rw [sq]; dsimp [H]; rw [m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp [ab, haba, sq]
  have hH2_lower : (1 - p) * H ^ 2 * p = 0 := by
    rw [hH2_eq, h1mp]; dsimp [p]; rw [m2_mul, m2_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [m2]
  have hsq : ∀ M : Matrix (Fin 2) (Fin 2) A, M ^ 2 = M * M := sq
  have hH2_11 : IsGDrazinInvertible (p * H ^ 2 * p) := by
    have heq : p * H ^ 2 * p = m2 (a ^ 2 + ab) 0 0 0 := by
      rw [hH2_eq]; dsimp [p]; rw [m2_mul, m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp
    rw [heq]
    rcases ha2_ab with ⟨x, hcx, hxax, hqnx⟩
    refine ⟨m2 x 0 0 0, ?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy, m2_mul, m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp [hcx.eq]
    · rw [m2_mul, m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp [hxax]
    · have hbase : m2 (a ^ 2 + ab) 0 0 0 - m2 (a ^ 2 + ab) 0 0 0 ^ 2 * m2 x 0 0 0 =
          m2 (a ^ 2 + ab - (a ^ 2 + ab) ^ 2 * x) 0 0 0 := by
        rw [hsq, m2_mul, m2_mul, m2_sub]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp [sq]
      have hpow : ∀ n : ℕ, 1 ≤ n →
          (m2 (a ^ 2 + ab) 0 0 0 - m2 (a ^ 2 + ab) 0 0 0 ^ 2 * m2 x 0 0 0) ^ n =
            m2 ((a ^ 2 + ab - (a ^ 2 + ab) ^ 2 * x) ^ n) 0 0 0 := by
        intro n hn
        rw [hbase]
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [pow_succ, ih, m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp [← pow_succ]
      refine hqnx.of_eventually_norm_pow_le (C := 1) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hpow n hn, one_mul]
      exact norm_m2_topLeft_le _
  have hH2_22 : IsGDrazinInvertible ((1 - p) * H ^ 2 * (1 - p)) := by
    have heq : (1 - p) * H ^ 2 * (1 - p) = m2 0 0 0 ab := by
      rw [hH2_eq, h1mp]; rw [m2_mul, m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp
    rw [heq]
    refine ⟨0, Commute.zero_right _, by simp, ?_⟩
    rw [mul_zero, sub_zero]
    refine IsNilpotent.isQuasinilpotent ⟨2, ?_⟩
    rw [sq, m2_mul]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [m2, ab, ← mul_assoc (a * b) a b, haba]
  have hH_inv : IsGDrazinInvertible H :=
    isGDrazinInvertible_of_sq (isGDrazinInvertible_of_idempotent_one_sub_mul_eq_zero
      hp hH2_lower hH2_11 hH2_22)
  let K : Matrix (Fin 2) (Fin 2) A := m2 a ab 1 0
  have hK_inv : IsGDrazinInvertible K := by
    let U : Matrix (Fin 2) (Fin 2) A := m2 a 1 1 0
    let V : Matrix (Fin 2) (Fin 2) A := m2 1 0 0 ab
    have hK_eq : K = U * V := by
      dsimp [K, U, V]; rw [m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp
    have hH_eq : H = V * U := by
      dsimp [H, U, V]; rw [m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp
    rw [hK_eq, isGDrazinInvertible_mul_comm, ← hH_eq]
    exact hH_inv
  let L : Matrix (Fin 2) (Fin 2) A := m2 0 0 0 b
  have hL_inv : IsGDrazinInvertible L := by
    rcases hb with ⟨y, hcy, hyby, hqny⟩
    refine ⟨m2 0 0 0 y, ?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy]; dsimp [L]; rw [m2_mul, m2_mul]
      refine m2_ext ?_ ?_ ?_ ?_ <;> simp [hcy.eq]
    · dsimp [L]; rw [m2_mul, m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp [hyby]
    · have hbase : L - L ^ 2 * m2 0 0 0 y = m2 0 0 0 (b - b ^ 2 * y) := by
        rw [hsq]; dsimp [L]; rw [m2_mul, m2_mul, m2_sub]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp [sq]
      have hpow : ∀ n : ℕ, 1 ≤ n →
          (L - L ^ 2 * m2 0 0 0 y) ^ n = m2 0 0 0 ((b - b ^ 2 * y) ^ n) := by
        intro n hn
        rw [hbase]
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [pow_succ, ih, m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp [← pow_succ]
      refine hqny.of_eventually_norm_pow_le (C := 1) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hpow n hn, one_mul]
      exact norm_m2_botRight_le _
  have hKL : K * L = 0 := by
    dsimp [K, L]; rw [m2_mul]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [m2, ab, mul_assoc a b b, ← sq, hab2]
  have hM_inv : IsGDrazinInvertible (K + L) := hK_inv.add_of_mul_eq_zero hL_inv hKL
  let R : Matrix (Fin 2) (Fin 2) A := m2 1 b 0 0
  let C : Matrix (Fin 2) (Fin 2) A := m2 a 0 1 0
  have hCR : C * R = K + L := by
    dsimp [C, R]; rw [m2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [K, L, m2, ab]
  have hRC : R * C = m2 (a + b) 0 0 0 := by
    dsimp [R, C]; rw [m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp
  have hRC_inv : IsGDrazinInvertible (R * C) := by
    rw [isGDrazinInvertible_mul_comm, hCR]; exact hM_inv
  rw [hRC] at hRC_inv
  have h11 : IsGDrazinInvertible (p * m2 (a + b) 0 0 0 * p) := by
    refine hRC_inv.corner_of_mul_one_sub_eq_zero hp ?_ ?_
    · rw [h1mp]; dsimp [p]; rw [m2_mul, m2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [m2]
    · rw [h1mp]
      have h0 : m2 0 0 0 1 * m2 (a + b) 0 0 0 * m2 0 0 0 1 = 0 := by
        rw [m2_mul, m2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [m2]
      rw [h0]; exact isGDrazinInvertible_zero
  have hp_proj : p * m2 (a + b) 0 0 0 * p = m2 (a + b) 0 0 0 := by
    dsimp [p]; rw [m2_mul, m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp
  rw [hp_proj] at h11
  let Q := m2 (a + b) 0 0 0
  let z := gDrazinInverse Q
  have hz : IsGDrazinInverseOf Q z := h11.isGDrazinInverseOf_gDrazinInverse
  have hpQ : Commute p Q := by
    rw [Commute, SemiconjBy]; dsimp [p, Q]; rw [m2_mul, m2_mul]
    refine m2_ext ?_ ?_ ?_ ?_ <;> simp
  have hpz : Commute p z := (h11.commute_gDrazinInverse_of_commute hpQ.symm).symm
  have hz_eq : z = m2 (z 0 0) 0 0 0 := by
    have h1 : p * Q = Q := by dsimp [p, Q]; rw [m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp
    have h2 : p * z * p = z := by
      calc p * z * p = p * (z * Q * z) * p := by rw [hz.2.1]
        _ = (p * z) * Q * (z * p) := by simp only [mul_assoc]
        _ = (z * p) * Q * (p * z) := by rw [hpz.eq]
        _ = z * (p * Q) * (p * z) := by simp only [mul_assoc]
        _ = z * Q * (p * z) := by rw [h1]
        _ = z * (Q * (p * z)) := by simp only [mul_assoc]
        _ = z * ((Q * p) * z) := by simp only [mul_assoc]
        _ = z * ((p * Q) * z) := by rw [hpQ.eq]
        _ = z * Q * z := by rw [h1]; simp only [mul_assoc]
        _ = z := hz.2.1
    rw [← h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [p, m2, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨z 0 0, ?_, ?_, ?_⟩
  · have h := congrFun (congrFun hz.1.eq 0) 0
    simpa [Q, m2, Matrix.mul_apply, Fin.sum_univ_two, Commute, SemiconjBy] using h
  · have h00 := congrFun (congrFun hz.2.1 0) 0
    simpa [Q, m2, Matrix.mul_apply, Fin.sum_univ_two] using h00
  · have hbase : Q - Q ^ 2 * z = m2 (a + b - (a + b) ^ 2 * z 0 0) 0 0 0 := by
      rw [hz_eq, hsq]; dsimp [Q]; rw [m2_mul, m2_mul, m2_sub]
      refine m2_ext ?_ ?_ ?_ ?_ <;> simp [m2, sq]
    have hpow : ∀ n : ℕ, 1 ≤ n →
        (Q - Q ^ 2 * z) ^ n = m2 ((a + b - (a + b) ^ 2 * z 0 0) ^ n) 0 0 0 := by
      intro n hn
      rw [hbase]
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [pow_succ, ih, m2_mul]; refine m2_ext ?_ ?_ ?_ ?_ <;> simp [← pow_succ]
    refine hz.2.2.of_eventually_norm_pow_le (C := 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hpow n hn, one_mul]
    exact norm_m2_entry00_le (m2 ((a + b - (a + b) ^ 2 * z 0 0) ^ n) 0 0 0)

end CompleteNormedRing

section OppositeRing

open MulOpposite

variable {A : Type*} [NormedRing A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- Quasinilpotence is invariant under passage to the opposite normed ring $A^{\mathrm{op}}$. -/
theorem MulOpposite.isQuasinilpotent_op_iff {a : A} :
    IsQuasinilpotent (op a) ↔ IsQuasinilpotent a := by
  simp only [isQuasinilpotent_iff_tendsto_norm_pow_rpow, ← op_pow, norm_op]

omit [CompleteSpace A] in
/-- Generalized Drazin invertibility is invariant under passage to $A^{\mathrm{op}}$. -/
theorem MulOpposite.isGDrazinInvertible_op_iff {a : A} :
    IsGDrazinInvertible (op a) ↔ IsGDrazinInvertible a := by
  constructor
  · rintro ⟨x, hcomm, hxax, hqn⟩
    refine ⟨unop x, ?_, ?_, ?_⟩
    · simpa using hcomm.unop
    · have h1 := congrArg unop hxax
      simpa [mul_assoc] using h1
    · rw [← MulOpposite.isQuasinilpotent_op_iff]
      have hcomm2 : Commute (op a ^ 2) x := hcomm.pow_left 2
      have hop : op (a - a ^ 2 * unop x) = op a - op a ^ 2 * x := by
        rw [op_sub, op_mul, op_pow, op_unop, hcomm2.eq]
      rwa [hop]
  · rintro ⟨x, hcomm, hxax, hqn⟩
    refine ⟨op x, hcomm.op, ?_, ?_⟩
    · have h1 := congrArg op hxax
      simpa [mul_assoc] using h1
    · have hcomm2 : Commute (op a ^ 2) (op x) := hcomm.op.pow_left 2
      have hop : op (a - a ^ 2 * x) = op a - op a ^ 2 * op x := by
        rw [op_sub, op_mul, op_pow, hcomm2.eq]
      rw [← hop]
      exact MulOpposite.isQuasinilpotent_op_iff.mpr hqn

omit [CompleteSpace A] in
/-- The generalized Drazin inverse in $A^{\mathrm{op}}$ satisfies
$(a^{\mathrm{op}})^d = (a^d)^{\mathrm{op}}$. -/
theorem MulOpposite.gDrazinInverse_op (a : A) :
    gDrazinInverse (op a) = op (gDrazinInverse a) := by
  by_cases ha : IsGDrazinInvertible a
  · have h := ha.isGDrazinInverseOf_gDrazinInverse
    have hop : IsGDrazinInverseOf (op a) (op (gDrazinInverse a)) := by
      refine ⟨h.1.op, ?_, ?_⟩
      · have h1 := congrArg op h.2.1; simpa [mul_assoc] using h1
      · have hcomm2 : Commute (op a ^ 2) (op (gDrazinInverse a)) := h.1.op.pow_left 2
        have heq : op (a - a ^ 2 * gDrazinInverse a) =
            op a - op a ^ 2 * op (gDrazinInverse a) := by
          rw [op_sub, op_mul, op_pow, hcomm2.eq]
        rw [← heq]
        exact MulOpposite.isQuasinilpotent_op_iff.mpr h.2.2
    exact hop.eq_gDrazinInverse.symm
  · have hop_not : ¬ IsGDrazinInvertible (op a) :=
      fun h ↦ ha (MulOpposite.isGDrazinInvertible_op_iff.mp h)
    rw [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha,
      gDrazinInverse_eq_zero_of_not_isGDrazinInvertible hop_not, op_zero]

omit [CompleteSpace A] in
/-- The spectral idempotent in $A^{\mathrm{op}}$ satisfies
$(a^{\mathrm{op}})^\pi = (a^\pi)^{\mathrm{op}}$. -/
theorem MulOpposite.gDrazinSpectralIdempotent_op (a : A) :
    gDrazinSpectralIdempotent (op a) = op (gDrazinSpectralIdempotent a) := by
  rw [gDrazinSpectralIdempotent_def, gDrazinSpectralIdempotent_def, MulOpposite.gDrazinInverse_op,
    op_sub, op_one, op_mul, (commute_gDrazinInverse a).op.eq]

end OppositeRing

