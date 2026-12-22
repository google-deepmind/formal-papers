module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Polynomial.Norm
public import TauCeti.Analysis.Polynomial.SupNorm.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Sparse Univariate Sublevel Measure Bounds and Uniform Logarithmic Integrability

Univariate coefficient supremum norm complements on `Polynomial R`, Lawton's degree-independent
sublevel measure bound on `UnitAddCircle` for complex polynomials with at most `K` nonzero terms,
and uniform logarithmic $L^p$-integrability and small-sublevel tail decay on probability spaces
satisfying power-law sublevel estimates.

## Main declarations

* `Polynomial.supNorm_def`, `Polynomial.supNorm_one`, `Polynomial.supNorm_neg`,
  `Polynomial.supNorm_add_le`, `Polynomial.supNorm_sub_le`,
  `Polynomial.supNorm_C_mul`, `Polynomial.supNorm_pos_iff`,
  `Polynomial.norm_eval_fourier_le_card_mul_supNorm`: `Finset.sup` characterization, triangle and
  scalar-homogeneity laws, positivity characterization, and sparse Fourier evaluation bound for
  `Polynomial.supNorm`.
* `Polynomial.lawtonExp`, `Polynomial.lawtonConst`, `Polynomial.volume_real_eval_fourier_le`:
  Lawton's exponent $\alpha_K = 1 / (2^K - 1)$, explicit monotone constant $C_K \ge 1$, and
  **Lawton's sparse univariate sublevel measure bound** (Lawton 1983, Theorem 2).
* `MeasureTheory.sublevelLogLpBound`, `MeasureTheory.sublevelLogTailDelta`,
  `MeasureTheory.measure_eq_zero_of_sublevel`, `MeasureTheory.integrable_abs_log_pow_of_sublevel`,
  `MeasureTheory.integral_abs_log_pow_le_of_sublevel`,
  `MeasureTheory.exists_delta_setIntegral_abs_log_pow_lt`: zero-locus nullity, uniform
  $L^p$-integrability and moment bound, and uniform small-sublevel tail decay for $|\log f|^p$.

## References

* Wayne Aitken, Kimberly Ayers, Hanson Smith, *General Boyd-Lawton Theorems with Multivariable
  Limits*, arXiv:2508.05910 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory AddCircle Real
open scoped ENNReal NNReal

namespace Polynomial

/-! ### Univariate coefficient supremum norm complements -/

section SupNormSeminorm
variable {R : Type*} [SeminormedRing R]

/-- `Finset.sup` formula for `Polynomial.supNorm` over the support of `P`. -/
theorem supNorm_def (P : Polynomial R) :
    P.supNorm = (P.support.sup fun n ↦ ‖P.coeff n‖₊ : ℝ≥0) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn⟩ := P.exists_eq_supNorm
    by_cases hn_mem : n ∈ P.support
    · exact hn ▸ (by exact_mod_cast Finset.le_sup (f := fun k ↦ ‖P.coeff k‖₊) hn_mem)
    · rw [hn, notMem_support_iff.mp hn_mem, norm_zero]; exact NNReal.coe_nonneg _
  · rw [← NNReal.coe_mk P.supNorm P.supNorm_nonneg, NNReal.coe_le_coe]
    exact Finset.sup_le fun n _ ↦ NNReal.coe_le_coe.mp (P.le_supNorm n)

/-- The coefficient supremum norm of `1` equals `1` when `[NormOneClass R]`. -/
theorem supNorm_one [NormOneClass R] : (1 : Polynomial R).supNorm = 1 := by
  rw [← C_1, supNorm_C, norm_one]

/-- Negating a polynomial preserves `Polynomial.supNorm`. -/
theorem supNorm_neg (P : Polynomial R) : (-P).supNorm = P.supNorm := by
  simp [supNorm_def]

/-- Triangle inequality for `Polynomial.supNorm`. -/
theorem supNorm_add_le (P Q : Polynomial R) : (P + Q).supNorm ≤ P.supNorm + Q.supNorm :=
  supNorm_le_iff.mpr fun n ↦ by
    rw [coeff_add]
    exact (norm_add_le _ _).trans (add_le_add (P.le_supNorm n) (Q.le_supNorm n))

/-- Difference triangle inequality for `Polynomial.supNorm`. -/
theorem supNorm_sub_le (P Q : Polynomial R) : (P - Q).supNorm ≤ P.supNorm + Q.supNorm := by
  simpa only [sub_eq_add_neg, supNorm_neg] using supNorm_add_le P (-Q)

/-- Left multiplication by `C c` scales `Polynomial.supNorm` by `‖c‖` when `[NormMulClass R]`. -/
theorem supNorm_C_mul [NormMulClass R] (c : R) (P : Polynomial R) :
    (C c * P).supNorm = ‖c‖ * P.supNorm := by
  refine le_antisymm (supNorm_le_iff.mpr fun n ↦ ?_) ?_
  · rw [coeff_C_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (P.le_supNorm n) (norm_nonneg c)
  · obtain ⟨n, hn⟩ := P.exists_eq_supNorm
    simpa only [coeff_C_mul, norm_mul, ← hn] using (C c * P).le_supNorm n

end SupNormSeminorm

section SupNormNormed
variable {R : Type*} [NormedRing R]

/-- Over a normed ring, `0 < P.supNorm` if and only if `P ≠ 0`. -/
theorem supNorm_pos_iff {P : Polynomial R} : 0 < P.supNorm ↔ P ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, supNorm_eq_zero_iff]
  exact ⟨And.right, fun h ↦ ⟨P.supNorm_nonneg, h⟩⟩

end SupNormNormed

section SparseEval
variable {R : Type*} [SeminormedCommRing R]

/-- Sparse evaluation bound inside the closed unit ball: if `‖z‖ ≤ 1`, then
`‖P.eval z‖ ≤ P.support.card * P.supNorm`. -/
theorem norm_eval_le_card_mul_supNorm_of_norm_le_one (P : Polynomial R) {z : R} (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ P.support.card * P.supNorm := by
  rw [eval_eq_sum, sum_def]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]))
  cases n with
  | zero => simpa using P.le_supNorm 0
  | succ m =>
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left
      (norm_pow_le' z (Nat.succ_pos m)) (norm_nonneg _)).trans
      ((mul_le_mul (P.le_supNorm (m + 1)) (pow_le_one₀ (norm_nonneg z) hz)
        (pow_nonneg (norm_nonneg z) _) P.supNorm_nonneg).trans_eq (mul_one _)))

end SparseEval

/-- Sparse evaluation bound on `UnitAddCircle`:
`‖P.eval (AddCircle.fourier 1 θ)‖ ≤ P.support.card * P.supNorm`. -/
theorem norm_eval_fourier_le_card_mul_supNorm (P : Polynomial ℂ) (θ : UnitAddCircle) :
    ‖P.eval (AddCircle.fourier 1 θ)‖ ≤ P.support.card * P.supNorm :=
  norm_eval_le_card_mul_supNorm_of_norm_le_one P (by rw [AddCircle.fourier_apply, Circle.norm_coe])

/-! ### Lawton exponent and Lawton constant -/

/-- Lawton's sparse sublevel exponent $\alpha_K = 1 / (2^K - 1)$. -/
def lawtonExp (K : ℕ) : ℝ := 1 / ((2 : ℝ) ^ K - 1)

/-- Defining formula for `Polynomial.lawtonExp`. -/
theorem lawtonExp_def (K : ℕ) : lawtonExp K = 1 / ((2 : ℝ) ^ K - 1) := rfl

@[simp, grind =] theorem lawtonExp_one : lawtonExp 1 = 1 := by norm_num [lawtonExp]

/-- For `1 ≤ K`, `0 < lawtonExp K`. -/
theorem lawtonExp_pos {K : ℕ} (hK : 1 ≤ K) : 0 < lawtonExp K := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
    simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hK
  exact one_div_pos.mpr (by linarith)

/-- For `1 ≤ K`, `lawtonExp K ≤ 1`. -/
theorem lawtonExp_le_one {K : ℕ} (hK : 1 ≤ K) : lawtonExp K ≤ 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
    simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hK
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Inductive recurrence `lawtonExp (K + 1) = lawtonExp K / (2 + lawtonExp K)` for `1 ≤ K`. -/
theorem lawtonExp_succ_eq {K : ℕ} (hK : 1 ≤ K) :
    lawtonExp (K + 1) = lawtonExp K / (2 + lawtonExp K) := by
  have h2K : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
    simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hK
  have hden1 : (2 : ℝ) ^ K - 1 ≠ 0 := by linarith
  have hden2 : (2 : ℝ) ^ (K + 1) - 1 ≠ 0 := by rw [pow_succ]; linarith
  have hden3 : 2 + 1 / ((2 : ℝ) ^ K - 1) ≠ 0 := by
    have : 0 < 1 / ((2 : ℝ) ^ K - 1) := one_div_pos.mpr (by linarith)
    linarith
  rw [lawtonExp, lawtonExp, div_eq_div_iff hden2 hden3, one_mul]
  refine mul_left_cancel₀ hden1 ?_
  rw [mul_add, mul_one_div_cancel hden1, ← mul_assoc, mul_one_div_cancel hden1, one_mul, pow_succ]
  ring

/-- Antitonicity of `Polynomial.lawtonExp` on `{K : ℕ | 1 ≤ K}`. -/
theorem lawtonExp_anti {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) :
    lawtonExp K₂ ≤ lawtonExp K₁ := by
  have h2K₁ : (2 : ℝ) ≤ (2 : ℝ) ^ K₁ := by
    simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hK₁
  exact one_div_le_one_div_of_le (by linarith)
    (sub_le_sub_right (pow_le_pow_right₀ one_le_two hK) 1)

/-- Explicit monotone constant $C_K \ge 1$ in Lawton's sparse univariate sublevel bound. -/
def lawtonConst : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | K + 2 =>
    max (lawtonConst (K + 1))
      (((2 : ℝ) ^ (1 + lawtonExp (K + 1)) * lawtonConst (K + 1)) ^
        (1 / (2 + lawtonExp (K + 1))))

@[simp, grind =] theorem lawtonConst_zero : lawtonConst 0 = 1 := rfl

@[simp, grind =] theorem lawtonConst_one : lawtonConst 1 = 1 := rfl

/-- Defining step of `Polynomial.lawtonConst` for `1 ≤ K`. -/
theorem lawtonConst_succ_of_one_le {K : ℕ} (hK : 1 ≤ K) :
    lawtonConst (K + 1) =
      max (lawtonConst K)
        (((2 : ℝ) ^ (1 + lawtonExp K) * lawtonConst K) ^ (1 / (2 + lawtonExp K))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK; rfl

/-- Every `lawtonConst K` is at least `1`. -/
theorem one_le_lawtonConst : ∀ K : ℕ, 1 ≤ lawtonConst K
  | 0 => le_rfl
  | 1 => le_rfl
  | K + 2 => (one_le_lawtonConst (K + 1)).trans (le_max_left _ _)

/-- Monotonicity of `Polynomial.lawtonConst`. -/
theorem lawtonConst_mono : Monotone lawtonConst :=
  monotone_nat_of_le_succ fun K ↦ by cases K with | zero => simp | succ k => exact le_max_left _ _

/-! ### Lawton's sparse univariate sublevel measure bound -/

private lemma fourier_zsmul_eq (d : ℤ) (h : UnitAddCircle) :
    AddCircle.fourier d h = AddCircle.fourier 1 (d • h) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective h
  change AddCircle.fourier d (x : UnitAddCircle) = AddCircle.fourier 1 ((d • x : ℝ) : UnitAddCircle)
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, zsmul_eq_mul]
  congr 1; push_cast; ring

private lemma four_mul_norm_le_norm_fourier_sub_one (ψ : UnitAddCircle) :
    4 * ‖ψ‖ ≤ ‖AddCircle.fourier 1 ψ - 1‖ := by
  let t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) ψ : ℝ)
  have ht_mem := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) ψ).property
  have ht_coe : (t : UnitAddCircle) = ψ :=
    (AddCircle.equivIoc (1 : ℝ) (-(1 / 2))).symm_apply_apply ψ
  have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hnorm : ‖ψ‖ = |t| := by
    rw [← ht_coe, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using ht_abs)]
  have hexp : AddCircle.fourier 1 ψ = Complex.exp (Complex.I * ((2 * π * t : ℝ) : ℂ)) := by
    rw [← ht_coe, AddCircle.fourier_coe_apply]; congr 1; push_cast; ring
  rw [hnorm, hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * t / 2 = π * t by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hpi_abs : |π * t| ≤ π / 2 := by rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos]
  have hjordan := Real.mul_abs_le_abs_sin hpi_abs
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at hjordan
  linarith

private lemma measurePreserving_zsmul_unitAddCircle {d : ℤ} (hd : d ≠ 0) :
    MeasurePreserving (fun h : UnitAddCircle ↦ d • h) volume volume := by
  refine (zsmulAddGroupHom d : UnitAddCircle →+ UnitAddCircle).measurePreserving
    (continuous_zsmul d) (fun x ↦ ?_) rfl
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((t / d : ℝ) : UnitAddCircle), ?_⟩
  change d • ((t / d : ℝ) : UnitAddCircle) = (t : UnitAddCircle)
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_div_cancel₀ t (Int.cast_ne_zero.mpr hd)]

private lemma volume_real_norm_zsmul_le {d : ℤ} (hd : d ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real {h : UnitAddCircle | ‖d • h‖ ≤ δ} ≤ 2 * δ := by
  rw [show {h : UnitAddCircle | ‖d • h‖ ≤ δ} =
      (fun h : UnitAddCircle ↦ d • h) ⁻¹' Metric.closedBall (0 : UnitAddCircle) δ by ext h; simp,
    measureReal_def,
    (measurePreserving_zsmul_unitAddCircle hd).measure_preimage
      measurableSet_closedBall.nullMeasurableSet,
    AddCircle.volume_closedBall (T := 1) δ,
    ENNReal.toReal_ofReal (le_min zero_le_one (by positivity))]
  exact min_le_right 1 (2 * δ)

private lemma coeff_comp_C_mul_X (Q : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    (Q.comp (C c * X)).coeff n = Q.coeff n * c ^ n := by
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => rw [add_comp, coeff_add, coeff_add, h₁, h₂, add_mul]
  | monomial k a =>
    rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [Ne.symm hkn]

private def lawtonDiffPoly (Q : Polynomial ℂ) (m₁ : ℕ) (h : UnitAddCircle) : Polynomial ℂ :=
  C (AddCircle.fourier (-(m₁ : ℤ)) h) * Q.comp (C (AddCircle.fourier 1 h) * X) - Q

private lemma coeff_lawtonDiffPoly (Q : Polynomial ℂ) (m₁ : ℕ) (h : UnitAddCircle) (n : ℕ) :
    (lawtonDiffPoly Q m₁ h).coeff n =
      Q.coeff n * (AddCircle.fourier ((n : ℤ) - (m₁ : ℤ)) h - 1) := by
  rw [lawtonDiffPoly, coeff_sub, coeff_C_mul, coeff_comp_C_mul_X, TauCeti.fourier_one_pow_apply]
  calc
    AddCircle.fourier (-(m₁ : ℤ)) h * (Q.coeff n * AddCircle.fourier (n : ℤ) h) - Q.coeff n
      = Q.coeff n * (AddCircle.fourier (-(m₁ : ℤ)) h * AddCircle.fourier (n : ℤ) h - 1) := by ring
    _ = Q.coeff n * (AddCircle.fourier ((n : ℤ) - (m₁ : ℤ)) h - 1) := by
      rw [← AddCircle.fourier_add, show -(m₁ : ℤ) + (n : ℤ) = (n : ℤ) - (m₁ : ℤ) by ring]

private lemma card_support_lawtonDiffPoly_le {Q : Polynomial ℂ} {m₁ : ℕ} (hm₁ : m₁ ∈ Q.support)
    (h : UnitAddCircle) :
    (lawtonDiffPoly Q m₁ h).support.card ≤ Q.support.card - 1 := by
  have hsub : (lawtonDiffPoly Q m₁ h).support ⊆ Q.support.erase m₁ := fun n hn ↦ by
    rw [mem_support_iff, coeff_lawtonDiffPoly] at hn
    exact Finset.mem_erase.mpr ⟨fun hnm ↦ hn (by simp [hnm]),
      mem_support_iff.mpr fun h0 ↦ hn (by simp [h0])⟩
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hm₁)

private lemma four_mul_le_supNorm_lawtonDiffPoly (Q : Polynomial ℂ) (m₁ m₂ : ℕ)
    (h : UnitAddCircle) :
    4 * ‖Q.coeff m₂‖ * ‖((m₂ : ℤ) - (m₁ : ℤ)) • h‖ ≤ (lawtonDiffPoly Q m₁ h).supNorm := by
  refine (le_of_le_of_eq ?_ (by rw [coeff_lawtonDiffPoly, norm_mul, fourier_zsmul_eq])).trans
    ((lawtonDiffPoly Q m₁ h).le_supNorm m₂)
  rw [mul_comm 4 ‖Q.coeff m₂‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (four_mul_norm_le_norm_fourier_sub_one (((m₂ : ℤ) - (m₁ : ℤ)) • h)) (norm_nonneg _)

private lemma norm_eval_fourier_lawtonDiffPoly_le (Q : Polynomial ℂ) (m₁ : ℕ)
    (θ h : UnitAddCircle) :
    ‖(lawtonDiffPoly Q m₁ h).eval (AddCircle.fourier 1 θ)‖ ≤
      ‖Q.eval (AddCircle.fourier 1 (θ + h))‖ + ‖Q.eval (AddCircle.fourier 1 θ)‖ := by
  rw [lawtonDiffPoly, eval_sub, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    TauCeti.fourier_apply_add 1 θ h, mul_comm (AddCircle.fourier 1 θ) (AddCircle.fourier 1 h)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

private lemma integrable_and_integral_pair_shift {E : Set UnitAddCircle} (hE : MeasurableSet E) :
    Integrable (fun h : UnitAddCircle ↦ volume.real {θ : UnitAddCircle | θ ∈ E ∧ θ + h ∈ E})
        volume ∧
      (∫ h : UnitAddCircle, volume.real {θ : UnitAddCircle | θ ∈ E ∧ θ + h ∈ E}) =
        volume.real E ^ 2 := by
  let S : Set (UnitAddCircle × UnitAddCircle) := {p | p.1 ∈ E ∧ p.1 + p.2 ∈ E}
  have hS : MeasurableSet S :=
    (hE.preimage measurable_fst).inter (hE.preimage (measurable_fst.add measurable_snd))
  let F : UnitAddCircle × UnitAddCircle → ℝ := S.indicator fun _ ↦ 1
  have hF_int : Integrable F ((volume : Measure UnitAddCircle).prod volume) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hslice_θ (θ : UnitAddCircle) :
      ∫ h : UnitAddCircle, F (θ, h) = E.indicator (fun _ ↦ volume.real E) θ := by
    by_cases hθ : θ ∈ E
    · have h1 : (fun h : UnitAddCircle ↦ F (θ, h)) =
          ((θ + ·) ⁻¹' E).indicator fun _ ↦ (1 : ℝ) := by
        ext h; by_cases hh : θ + h ∈ E <;> simp [F, S, hθ, hh]
      rw [h1, integral_indicator_const _ (hE.preimage (measurable_const_add θ)), smul_eq_mul,
        mul_one, Set.indicator_of_mem hθ, measureReal_def, measure_preimage_add, ← measureReal_def]
    · rw [show (fun h : UnitAddCircle ↦ F (θ, h)) = fun _ ↦ (0 : ℝ) by ext h; simp [F, S, hθ],
        integral_zero, Set.indicator_of_notMem hθ]
  have hslice_h (h : UnitAddCircle) :
      ∫ θ : UnitAddCircle, F (θ, h) = volume.real {θ : UnitAddCircle | θ ∈ E ∧ θ + h ∈ E} := by
    have hmeas_h : MeasurableSet {θ : UnitAddCircle | θ ∈ E ∧ θ + h ∈ E} :=
      hE.inter (hE.preimage (measurable_add_const h))
    rw [show (fun θ : UnitAddCircle ↦ F (θ, h)) =
        {θ : UnitAddCircle | θ ∈ E ∧ θ + h ∈ E}.indicator fun _ ↦ (1 : ℝ) by
        ext θ; by_cases hθ : θ ∈ E ∧ θ + h ∈ E <;> simp [F, S, hθ],
      integral_indicator_const _ hmeas_h, smul_eq_mul, mul_one]
  refine ⟨hF_int.integral_prod_right.congr (Filter.Eventually.of_forall hslice_h), ?_⟩
  have h1 := integral_prod F hF_int; have h2 := integral_prod_symm F hF_int
  simp_rw [hslice_θ] at h1; simp_rw [hslice_h] at h2
  rw [← h2, h1, integral_indicator_const _ hE, smul_eq_mul, sq]

private lemma volume_real_eval_fourier_le_one {Q : Polynomial ℂ} (hcard : Q.support.card ≤ 1)
    (hsup : 0 < Q.supNorm) {y : ℝ} (hy : 0 < y) :
    volume.real {θ : UnitAddCircle | ‖Q.eval (AddCircle.fourier 1 θ)‖ ≤ y} ≤
      lawtonConst 1 * (y / Q.supNorm) ^ lawtonExp 1 := by
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Nat.one_le_iff_ne_zero.mpr
    (Finset.card_ne_zero.mpr (support_nonempty.mpr (supNorm_pos_iff.mp hsup)))))
  have hQ_eq : Q = monomial m (Q.coeff m) := by
    ext k; by_cases hkm : k = m
    · subst hkm; simp
    · rw [notMem_support_iff.mp (by simp [hm, hkm]), coeff_monomial, Finsupp.single_apply,
        ite_eq_right hkm]
  have hnorm_eq (θ : UnitAddCircle) : ‖Q.eval (AddCircle.fourier 1 θ)‖ = Q.supNorm := by
    conv_lhs => rw [hQ_eq]
    rw [eval_monomial, norm_mul, norm_pow, AddCircle.fourier_apply, Circle.norm_coe, one_pow,
      mul_one]
    conv_rhs => rw [hQ_eq, supNorm_monomial]
  rw [lawtonConst_one, lawtonExp_one, Real.rpow_one, one_mul]; simp_rw [hnorm_eq]
  rcases lt_or_ge y Q.supNorm with hlt | hge
  · rw [show {θ : UnitAddCircle | Q.supNorm ≤ y} = ∅ by ext θ; simp [not_le.mpr hlt],
      measureReal_empty]
    exact div_nonneg hy.le hsup.le
  · exact (measureReal_mono (Set.subset_univ _)).trans
      (probReal_univ.trans_le ((one_le_div hsup).mpr hge))

/-- **Lawton's sparse univariate sublevel measure bound**: for every `K ≥ 1`, every complex
polynomial `Q` with at most `K` nonzero terms and `0 < Q.supNorm`, and every `y > 0`, the Haar
probability measure on `UnitAddCircle` of `{θ | ‖Q(e^{2πiθ})‖ ≤ y}` is at most
`lawtonConst K * (y / Q.supNorm) ^ lawtonExp K`. -/
theorem volume_real_eval_fourier_le {K : ℕ} (hK : 1 ≤ K) {Q : Polynomial ℂ}
    (hcard : Q.support.card ≤ K) (hsup : 0 < Q.supNorm) {y : ℝ} (hy : 0 < y) :
    MeasureTheory.volume.real {θ : UnitAddCircle | ‖Q.eval (AddCircle.fourier 1 θ)‖ ≤ y} ≤
      lawtonConst K * (y / Q.supNorm) ^ lawtonExp K := by
  induction K, hK using Nat.le_induction generalizing Q y with
  | base => exact volume_real_eval_fourier_le_one hcard hsup hy
  | succ K hK ih =>
    let E : Set UnitAddCircle := {θ : UnitAddCircle | ‖Q.eval (AddCircle.fourier 1 θ)‖ ≤ y}
    have hE_meas : MeasurableSet E :=
      (isClosed_le (Q.continuous.comp (AddCircle.fourier 1).continuous).norm
        continuous_const).measurableSet
    set m : ℝ := volume.real E
    by_cases hcardK : Q.support.card ≤ K
    · rcases le_or_gt Q.supNorm y with hge | hlt
      · exact (measureReal_mono (Set.subset_univ _)).trans (probReal_univ.trans_le
          (one_le_mul_of_one_le_of_one_le (one_le_lawtonConst (K + 1))
            (Real.one_le_rpow ((one_le_div hsup).mpr hge) (lawtonExp_pos (by omega)).le)))
      · have hratio_pos : 0 < y / Q.supNorm := div_pos hy hsup
        exact (ih hcardK hsup hy).trans (mul_le_mul (lawtonConst_mono (Nat.le_succ K))
          (Real.rpow_le_rpow_of_exponent_ge hratio_pos ((div_le_one hsup).mpr hlt.le)
            (lawtonExp_anti hK (Nat.le_succ K)))
          (Real.rpow_nonneg hratio_pos.le _) (zero_le_one.trans (one_le_lawtonConst (K + 1))))
    · have hcard_eq : Q.support.card = K + 1 := by omega
      have hm_nonneg : 0 ≤ m := measureReal_nonneg
      rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
      · rw [← hm0]
        exact mul_nonneg (zero_le_one.trans (one_le_lawtonConst (K + 1)))
          (Real.rpow_nonneg (div_pos hy hsup).le _)
      · obtain ⟨m₂, hm₂_eq⟩ := Q.exists_eq_supNorm
        have hm₂_mem : m₂ ∈ Q.support := mem_support_iff.mpr fun h0 ↦ by
          rw [h0, norm_zero] at hm₂_eq; linarith
        obtain ⟨m₁, hm₁_erase⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hm₂_mem, hcard_eq]; omega : 0 < (Q.support.erase m₂).card)
        obtain ⟨hm₁_ne_m₂, hm₁_mem⟩ := Finset.mem_erase.mp hm₁_erase
        let d : ℤ := (m₂ : ℤ) - (m₁ : ℤ)
        have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hm₁_ne_m₂.symm)
        let B : Set UnitAddCircle := {h : UnitAddCircle | ‖d • h‖ ≤ m / 4}
        have hB_meas : MeasurableSet B :=
          (isClosed_le (continuous_zsmul d).norm continuous_const).measurableSet
        have hB_vol : volume.real B ≤ m / 2 :=
          (volume_real_norm_zsmul_le hd_ne (by positivity)).trans_eq (by ring)
        let αK : ℝ := lawtonExp K
        have hαK_pos : 0 < αK := lawtonExp_pos hK
        have hCK_nonneg : 0 ≤ lawtonConst K := zero_le_one.trans (one_le_lawtonConst K)
        let Cval : ℝ := lawtonConst K * (2 * (y / Q.supNorm)) ^ αK / m ^ αK
        have hCval_nonneg : 0 ≤ Cval := by positivity
        have hslice_bound (h : UnitAddCircle) :
            volume.real {θ : UnitAddCircle | θ ∈ E ∧ θ + h ∈ E} ≤
              B.indicator (fun _ ↦ m) h + Bᶜ.indicator (fun _ ↦ Cval) h := by
          by_cases hhB : h ∈ B
          · rw [Set.indicator_of_mem hhB, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hhB),
              add_zero]
            exact measureReal_mono fun θ hθ ↦ hθ.1
          · rw [Set.indicator_of_notMem hhB, Set.indicator_of_mem (Set.mem_compl hhB), zero_add]
            have hdh_gt : m / 4 < ‖d • h‖ := not_le.mp hhB
            have hR_sup : m * Q.supNorm ≤ (lawtonDiffPoly Q m₁ h).supNorm := by
              have h4 := four_mul_le_supNorm_lawtonDiffPoly Q m₁ m₂ h
              rw [← hm₂_eq] at h4; nlinarith
            have hR_pos : 0 < (lawtonDiffPoly Q m₁ h).supNorm :=
              (mul_pos hm_pos hsup).trans_le hR_sup
            have hR_card : (lawtonDiffPoly Q m₁ h).support.card ≤ K := by
              have hc := card_support_lawtonDiffPoly_le hm₁_mem h; omega
            have hsub_R : {θ : UnitAddCircle | θ ∈ E ∧ θ + h ∈ E} ⊆
                {θ : UnitAddCircle |
                  ‖(lawtonDiffPoly Q m₁ h).eval (AddCircle.fourier 1 θ)‖ ≤ 2 * y} :=
              fun θ ⟨hθ1, hθ2⟩ ↦ by
                dsimp only [E, Set.mem_ofPred_eq] at hθ1 hθ2
                exact (norm_eval_fourier_lawtonDiffPoly_le Q m₁ θ h).trans (by linarith)
            refine (measureReal_mono hsub_R).trans ((ih hR_card hR_pos (by positivity)).trans ?_)
            refine (by gcongr : _ ≤ lawtonConst K * (2 * y / (m * Q.supNorm)) ^ αK).trans_eq ?_
            dsimp only [Cval]
            rw [show 2 * y / (m * Q.supNorm) = 2 * (y / Q.supNorm) / m by ring,
              Real.div_rpow (by positivity) hm_pos.le, mul_div_assoc]
        obtain ⟨hint_lhs, hpair_sq⟩ := integrable_and_integral_pair_shift hE_meas
        have hint_B : Integrable (B.indicator fun _ : UnitAddCircle ↦ m) volume :=
          (integrable_const m).indicator hB_meas
        have hint_Bc : Integrable (Bᶜ.indicator fun _ : UnitAddCircle ↦ Cval) volume :=
          (integrable_const Cval).indicator hB_meas.compl
        have hint_le : m ^ 2 ≤ m * volume.real B + Cval * volume.real Bᶜ := by
          rw [← hpair_sq]
          refine (integral_mono hint_lhs (hint_B.add hint_Bc) hslice_bound).trans_eq ?_
          change (∫ x : UnitAddCircle,
              B.indicator (fun _ ↦ m) x + Bᶜ.indicator (fun _ ↦ Cval) x) = _
          rw [integral_add hint_B hint_Bc, integral_indicator_const _ hB_meas,
            integral_indicator_const _ hB_meas.compl, smul_eq_mul, smul_eq_mul, mul_comm _ m,
            mul_comm _ Cval]
        have hBc_vol : volume.real Bᶜ ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        have hm_sq_half : m ^ 2 / 2 ≤ Cval := by
          nlinarith [mul_le_mul_of_nonneg_left hB_vol hm_pos.le,
            mul_le_mul_of_nonneg_left hBc_vol hCval_nonneg]
        have hm_rpow : m ^ (2 + αK) ≤
            (2 : ℝ) ^ (1 + αK) * lawtonConst K * (y / Q.supNorm) ^ αK := by
          have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hm_pos αK)).mp hm_sq_half
          have hlhs : m ^ (2 + αK) = m ^ 2 * m ^ αK := by
            rw [Real.rpow_add hm_pos 2 αK, Real.rpow_ofNat]
          have hrhs : 2 * (lawtonConst K * (2 * (y / Q.supNorm)) ^ αK) =
              (2 : ℝ) ^ (1 + αK) * lawtonConst K * (y / Q.supNorm) ^ αK := by
            rw [Real.mul_rpow two_pos.le (div_pos hy hsup).le, Real.rpow_add two_pos 1 αK,
              Real.rpow_one]; ring
          linarith
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _) hm_rpow
          (one_div_pos.mpr (by linarith : 0 < 2 + αK)).le
        rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one,
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg two_pos.le _) hCK_nonneg)
            (Real.rpow_nonneg (div_pos hy hsup).le _),
          ← Real.rpow_mul (div_pos hy hsup).le, mul_one_div, ← lawtonExp_succ_eq hK] at hroot
        exact hroot.trans (mul_le_mul_of_nonneg_right
          (by rw [lawtonConst_succ_of_one_le hK]; exact le_max_right _ _)
          (Real.rpow_nonneg (div_pos hy hsup).le _))

end Polynomial

namespace MeasureTheory

/-! ### Uniform logarithmic $L^p$-integrability and tail decay from sublevel bounds -/

/-- Explicit uniform upper bound on $\int_\Omega |\log f|^p\, d\mu$ for a measurable function
$0 \le f \le B$ ($B \ge 1$) on a probability space satisfying $\mu(\{f \le y\}) \le C y^\alpha$. -/
def sublevelLogLpBound (B C α : ℝ) (p : ℕ) : ℝ :=
  (Real.log B) ^ p + C * (1 + 2 * 4 ^ p * (p.factorial : ℝ) / α ^ (p + 1))

/-- Defining formula for `MeasureTheory.sublevelLogLpBound`. -/
theorem sublevelLogLpBound_def (B C α : ℝ) (p : ℕ) :
    sublevelLogLpBound B C α p =
      (Real.log B) ^ p + C * (1 + 2 * 4 ^ p * (p.factorial : ℝ) / α ^ (p + 1)) := rfl

/-- `sublevelLogLpBound B C α p` is nonnegative whenever `1 ≤ B`, `0 ≤ C`, and `0 < α`. -/
theorem sublevelLogLpBound_nonneg {B C α : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hα : 0 < α) (p : ℕ) :
    0 ≤ sublevelLogLpBound B C α p := by
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  rw [sublevelLogLpBound]; positivity

/-- Explicit small-sublevel threshold $\delta \in (0, 1)$ depending only on `(C, α, p, ε)` such
that $\int_{\{f < \delta\}} |\log f|^p\, d\mu < \varepsilon$. -/
def sublevelLogTailDelta (C α : ℝ) (p : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (-((Nat.ceil (4 * 4 ^ p * (p.factorial : ℝ) * C / (α ^ (p + 2) * ε)) + 2 : ℕ) : ℝ))

/-- Defining formula for `MeasureTheory.sublevelLogTailDelta`. -/
theorem sublevelLogTailDelta_def (C α : ℝ) (p : ℕ) (ε : ℝ) :
    sublevelLogTailDelta C α p ε =
      Real.exp
        (-((Nat.ceil (4 * 4 ^ p * (p.factorial : ℝ) * C / (α ^ (p + 2) * ε)) + 2 : ℕ) : ℝ)) :=
  rfl

/-- `sublevelLogTailDelta C α p ε` lies strictly between `0` and `1` for all `C, α, p, ε`. -/
theorem sublevelLogTailDelta_mem_Ioo (C α : ℝ) (p : ℕ) (ε : ℝ) :
    sublevelLogTailDelta C α p ε ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [sublevelLogTailDelta, Set.mem_Ioo]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr (by omega)))⟩

/-- **Zero-locus nullity from power-law sublevel bounds**: if a finite measure `μ` satisfies
`μ.real {ω | f ω ≤ y} ≤ C * y ^ α` for all `y > 0` with `α > 0`, then `μ {ω | f ω = 0} = 0`. -/
theorem measure_eq_zero_of_sublevel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} {C α : ℝ} (hα : 0 < α)
    (hsub : ∀ y > 0, μ.real {ω | f ω ≤ y} ≤ C * y ^ α) :
    μ {ω | f ω = 0} = 0 := by
  have hle_real (k : ℕ) : μ.real {ω | f ω = 0} ≤ C * (((k : ℝ) + 1)⁻¹) ^ α := by
    have hy : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hsub_k : {ω | f ω = 0} ⊆ {ω | f ω ≤ ((k : ℝ) + 1)⁻¹} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le.trans hy.le
    exact (measureReal_mono hsub_k (measure_ne_top μ _)).trans (hsub _ hy)
  have htend : Filter.Tendsto (fun k : ℕ ↦ C * (((k : ℝ) + 1)⁻¹) ^ α)
      Filter.atTop (nhds 0) := by
    simpa [Real.zero_rpow hα.ne', mul_zero] using
      ((Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop.rpow_const (Or.inr hα.le)).const_mul C
  have hreal_zero : μ.real {ω | f ω = 0} = 0 :=
    le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle_real)) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal_zero

private lemma shell_term_le_geometric {α : ℝ} (hα : 0 < α) (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ p * Real.exp (-α * (k : ℝ)) ≤
      (4 ^ p * (p.factorial : ℝ) / α ^ p) * (Real.exp (-α / 2)) ^ k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpow_le : ((k + 1 : ℕ) : ℝ) ^ p ≤ 2 ^ p * (k : ℝ) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) p
  have hexp_fac := Real.pow_div_factorial_le_exp (x := (α / 2) * (k : ℝ)) (by positivity) p
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr p.factorial_pos
  have h1 : (α / 2) ^ p * (k : ℝ) ^ p ≤ (p.factorial : ℝ) * Real.exp (α / 2 * (k : ℝ)) := by
    have hdiv := (div_le_iff₀ hfac_pos).mp hexp_fac; rw [mul_pow] at hdiv; linarith
  have h2 : (k : ℝ) ^ p ≤ (p.factorial : ℝ) / (α / 2) ^ p * Real.exp (α / 2 * (k : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; exact h1
  have hk_pow : 2 ^ p * (k : ℝ) ^ p ≤
      (4 ^ p * (p.factorial : ℝ) / α ^ p) * Real.exp ((α / 2) * (k : ℝ)) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by
      rw [div_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp [hα.ne'])
  refine (mul_le_mul_of_nonneg_right (hpow_le.trans hk_pow) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, ← exp_natCast_mul]; congr 2; ring

private lemma integrableOn_and_setIntegral_le_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} {C α : ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hC : 0 ≤ C) (hα : 0 < α)
    (hsub : ∀ y > 0, μ.real {ω | f ω ≤ y} ≤ C * y ^ α) (p : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn (fun ω ↦ |Real.log (f ω)| ^ p) {ω | f ω ≤ Real.exp (-(N : ℝ))} μ ∧
      (∫ ω in {ω | f ω ≤ Real.exp (-(N : ℝ))}, |Real.log (f ω)| ^ p ∂μ) ≤
        2 * 4 ^ p * (p.factorial : ℝ) * C / α ^ (p + 1) *
          Real.exp (-α * ((N : ℝ) - 1) / 2) := by
  let g : Ω → ℝ := fun ω ↦ |Real.log (f ω)| ^ p
  have hg_meas : Measurable g :=
    (continuous_abs.measurable.comp (Real.measurable_log.comp hf_meas)).pow_const p
  have hg_nonneg (ω : Ω) : 0 ≤ g ω := pow_nonneg (abs_nonneg _) p
  let SN : Set Ω := {ω | f ω ≤ Real.exp (-(N : ℝ))}
  let A : ℕ → Set Ω := fun k ↦
    {ω | Real.exp (-((k + 1 : ℕ) : ℝ)) < f ω ∧ f ω ≤ Real.exp (-((k : ℕ) : ℝ))}
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    (measurableSet_Ioi.preimage hf_meas).inter (measurableSet_Iic.preimage hf_meas)
  have hA_disj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (A (N + m₁)) (A (N + m₂)) := by
    have hlt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → Disjoint (A (N + m₁)) (A (N + m₂)) :=
      fun {m₁ m₂} hlt ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        have hcast : ((N + m₁ + 1 : ℕ) : ℝ) ≤ ((N + m₂ : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        linarith [h1.1, h2.2, Real.exp_le_exp.mpr (by linarith :
          -((N + m₂ : ℕ) : ℝ) ≤ -((N + m₁ + 1 : ℕ) : ℝ))]
    exact fun m₁ m₂ hne ↦ hne.lt_or_gt.elim hlt fun hgt ↦ (hlt hgt).symm
  have hSN_sub : SN ⊆ {ω | f ω = 0} ∪ ⋃ m : ℕ, A (N + m) := fun ω hω ↦ by
    rcases eq_or_lt_of_le (hf_nonneg ω) with h0 | hpos
    · exact Or.inl h0.symm
    · right
      have hlog_le : Real.log (f ω) ≤ -(N : ℝ) := (Real.log_le_iff_le_exp hpos).mpr hω
      let k : ℕ := Nat.floor (-Real.log (f ω))
      refine Set.mem_iUnion.mpr ⟨k - N, ?_⟩
      rw [Nat.add_sub_of_le (Nat.le_floor (by linarith))]
      have hk1 : (k : ℝ) ≤ -Real.log (f ω) :=
        Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
      have hk2 : -Real.log (f ω) < ((k + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (-Real.log (f ω))
      exact ⟨(Real.lt_log_iff_exp_lt hpos).mp (by linarith),
        (Real.log_le_iff_le_exp hpos).mp (by linarith)⟩
  have hA_lint (k : ℕ) :
      ∫⁻ ω in A k, ‖g ω‖ₑ ∂μ ≤
        ENNReal.ofReal (C * (((k + 1 : ℕ) : ℝ) ^ p * Real.exp (-α * (k : ℝ)))) := by
    have hg_A : ∀ ω ∈ A k, ‖g ω‖ₑ ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ p) := fun ω hω ↦ by
      rw [Real.eNorm_eq_ofReal (hg_nonneg ω)]
      have hpos : 0 < f ω := (Real.exp_pos _).trans hω.1
      have hlog_gt : -((k + 1 : ℕ) : ℝ) < Real.log (f ω) := (Real.lt_log_iff_exp_lt hpos).mpr hω.1
      have hlog_le : Real.log (f ω) ≤ 0 :=
        ((Real.log_le_iff_le_exp hpos).mpr hω.2).trans (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
        (by rw [abs_of_nonpos hlog_le]; linarith) p)
    have hsub_k : A k ⊆ {ω | f ω ≤ Real.exp (-((k : ℕ) : ℝ))} := fun _ h ↦ h.2
    have hμ_A : μ (A k) ≤ ENNReal.ofReal (C * Real.exp (-α * (k : ℝ))) :=
      (measure_mono hsub_k).trans ((ofReal_measureReal (measure_ne_top μ _)).symm.trans_le
        ((ENNReal.ofReal_le_ofReal (hsub _ (Real.exp_pos _))).trans_eq
          (by rw [← Real.exp_mul]; ring_nf)))
    exact (setLIntegral_mono' (hA_meas k) hg_A).trans ((by simp :
      ∫⁻ _ω in A k, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ p) ∂μ =
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ p) * μ (A k)).trans_le
      ((by gcongr : _ ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ p) *
        ENNReal.ofReal (C * Real.exp (-α * (k : ℝ)))).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf)))
  let r : ℝ := Real.exp (-α / 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let K₀ : ℝ := C * (4 ^ p * (p.factorial : ℝ) / α ^ p) * r ^ N
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  have hhasSum : HasSum (fun m : ℕ ↦ K₀ * r ^ m) (K₀ / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left K₀
  have hsum_bound : K₀ / (1 - r) ≤
      2 * 4 ^ p * (p.factorial : ℝ) * C / α ^ (p + 1) *
        Real.exp (-α * ((N : ℝ) - 1) / 2) := by
    have hinv_le : 1 / (1 - r) ≤ 2 * Real.exp (α / 2) / α := by
      have hr_inv : r * Real.exp (α / 2) = 1 := by
        dsimp only [r]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [div_le_div_iff₀ (sub_pos.mpr hr1) hα]
      nlinarith [Real.add_one_le_exp (α / 2), Real.exp_pos (α / 2)]
    calc
      K₀ / (1 - r) ≤ K₀ * (2 * Real.exp (α / 2) / α) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_le hK₀_nonneg
      _ = 2 * 4 ^ p * (p.factorial : ℝ) * C / α ^ (p + 1) * (r ^ N * Real.exp (α / 2)) := by
          dsimp only [K₀]; rw [pow_succ]; ring
      _ = 2 * 4 ^ p * (p.factorial : ℝ) * C / α ^ (p + 1) *
            Real.exp (-α * ((N : ℝ) - 1) / 2) := by
          congr 1; dsimp only [r]; rw [← exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  have hSN_lint : ∫⁻ ω in SN, ‖g ω‖ₑ ∂μ ≤
      ENNReal.ofReal
        (2 * 4 ^ p * (p.factorial : ℝ) * C / α ^ (p + 1) *
          Real.exp (-α * ((N : ℝ) - 1) / 2)) := by
    calc
      ∫⁻ ω in SN, ‖g ω‖ₑ ∂μ
        ≤ (∫⁻ ω in {ω | f ω = 0}, ‖g ω‖ₑ ∂μ) + ∫⁻ ω in ⋃ m : ℕ, A (N + m), ‖g ω‖ₑ ∂μ :=
          (lintegral_mono_set hSN_sub).trans (lintegral_union_le _ _ _)
      _ = ∑' m : ℕ, ∫⁻ ω in A (N + m), ‖g ω‖ₑ ∂μ := by
          rw [setLIntegral_measure_zero _ _ (measure_eq_zero_of_sublevel μ hα hsub), zero_add,
            lintegral_iUnion (fun m ↦ hA_meas (N + m)) hA_disj]
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (K₀ * r ^ m) := by
          refine tsum_le_tsum fun m ↦ (hA_lint (N + m)).trans (ENNReal.ofReal_le_ofReal ?_)
          exact (mul_le_mul_of_nonneg_left (shell_term_le_geometric hα p (by omega)) hC).trans_eq
            (by dsimp only [K₀]; rw [pow_add]; ring)
      _ = ENNReal.ofReal (K₀ / (1 - r)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhasSum.summable,
            hhasSum.tsum_eq]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsum_bound
  refine ⟨⟨hg_meas.aestronglyMeasurable, lt_of_le_of_lt hSN_lint ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg)
      hg_meas.aestronglyMeasurable,
    lintegral_congr fun ω ↦ (Real.eNorm_eq_ofReal (hg_nonneg ω)).symm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSN_lint).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma integrableOn_and_setIntegral_le_of_le_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → ℝ} {s : Set Ω} {M : ℝ}
    (hg_meas : Measurable g) (hg_nonneg : ∀ ω, 0 ≤ g ω) (hs : MeasurableSet s)
    (hg_le : ∀ ω ∈ s, g ω ≤ M) :
    IntegrableOn g s μ ∧ (∫ ω in s, g ω ∂μ) ≤ μ.real s * M := by
  have hint : IntegrableOn g s μ :=
    (integrableOn_const (C := M)).mono' hg_meas.aestronglyMeasurable
      ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun ω hω ↦ by
        rw [Real.norm_of_nonneg (hg_nonneg ω)]; exact hg_le ω hω))
  refine ⟨hint, (setIntegral_mono_on hint integrableOn_const hs hg_le).trans_eq ?_⟩
  simp [smul_eq_mul]

private lemma integrable_and_integral_abs_log_pow_le_of_sublevel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} {B C α : ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ B) (hB : 1 ≤ B) (hC : 0 ≤ C) (hα : 0 < α)
    (hsub : ∀ y > 0, μ.real {ω | f ω ≤ y} ≤ C * y ^ α) (p : ℕ) :
    Integrable (fun ω ↦ |Real.log (f ω)| ^ p) μ ∧
      (∫ ω, |Real.log (f ω)| ^ p ∂μ) ≤ sublevelLogLpBound B C α p := by
  let g : Ω → ℝ := fun ω ↦ |Real.log (f ω)| ^ p
  have hg_meas : Measurable g :=
    (continuous_abs.measurable.comp (Real.measurable_log.comp hf_meas)).pow_const p
  have hg_nonneg (ω : Ω) : 0 ≤ g ω := pow_nonneg (abs_nonneg _) p
  obtain ⟨hint_S1, hle_S1⟩ :=
    integrableOn_and_setIntegral_le_exp_neg μ hf_meas hf_nonneg hC hα hsub p le_rfl
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one] at hint_S1 hle_S1
  let A0 : Set Ω := {ω | Real.exp (-1) < f ω ∧ f ω ≤ 1}
  have hA0_meas : MeasurableSet A0 :=
    (measurableSet_Ioi.preimage hf_meas).inter (measurableSet_Iic.preimage hf_meas)
  obtain ⟨hint_A0, hle_A0_raw⟩ :=
    integrableOn_and_setIntegral_le_of_le_const μ hg_meas hg_nonneg hA0_meas
      (M := 1) fun ω hω ↦ by
        have hpos : 0 < f ω := (Real.exp_pos _).trans hω.1
        have hlog_gt : -1 < Real.log (f ω) := (Real.lt_log_iff_exp_lt hpos).mpr hω.1
        have hlog_le : Real.log (f ω) ≤ 0 := Real.log_nonpos hpos.le hω.2
        exact (pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonpos hlog_le]; linarith) p).trans_eq
          (one_pow p)
  have hsub_A0 : A0 ⊆ {ω | f ω ≤ 1} := fun _ h ↦ h.2
  have hle_A0 : ∫ ω in A0, g ω ∂μ ≤ C :=
    hle_A0_raw.trans ((mul_one _).le.trans
      ((measureReal_mono hsub_A0 (measure_ne_top μ _)).trans
        ((hsub 1 zero_lt_one).trans_eq (by simp))))
  let S1 : Set Ω := {ω | f ω ≤ Real.exp (-1)}
  have hS1_meas : MeasurableSet S1 := measurableSet_Iic.preimage hf_meas
  have hdisj_A0_S1 : Disjoint A0 S1 := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.1
  have hunion_le1 : A0 ∪ S1 = {ω | f ω ≤ 1} := by
    ext ω; simp only [A0, S1, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) fun h2 ↦ h2.trans (Real.exp_le_one_iff.mpr (by norm_num)),
      fun h ↦ (lt_or_ge (Real.exp (-1)) (f ω)).imp (fun hgt ↦ ⟨hgt, h⟩) id⟩
  have hint_le1 : IntegrableOn g {ω | f ω ≤ 1} μ := hunion_le1 ▸ hint_A0.union hint_S1
  have hle_le1 : ∫ ω in {ω | f ω ≤ 1}, g ω ∂μ ≤
      C * (1 + 2 * 4 ^ p * (p.factorial : ℝ) / α ^ (p + 1)) := by
    rw [← hunion_le1, setIntegral_union hdisj_A0_S1 hS1_meas hint_A0 hint_S1]
    change ∫ ω in S1, g ω ∂μ ≤ _ at hle_S1
    have hring : C + 2 * 4 ^ p * (p.factorial : ℝ) * C / α ^ (p + 1) =
        C * (1 + 2 * 4 ^ p * (p.factorial : ℝ) / α ^ (p + 1)) := by ring
    linarith
  let U : Set Ω := {ω | 1 < f ω}
  have hU_meas : MeasurableSet U := measurableSet_Ioi.preimage hf_meas
  obtain ⟨hint_U, hle_U_raw⟩ :=
    integrableOn_and_setIntegral_le_of_le_const μ hg_meas hg_nonneg hU_meas
      (M := (Real.log B) ^ p) fun ω (hω : 1 < f ω) ↦ by
        have hlog_nn : 0 ≤ Real.log (f ω) := Real.log_nonneg hω.le
        rw [show g ω = |Real.log (f ω)| ^ p from rfl, abs_of_nonneg hlog_nn]
        exact pow_le_pow_left₀ hlog_nn (Real.log_le_log (zero_lt_one.trans hω) (hf_le ω)) p
  have hle_U : ∫ ω in U, g ω ∂μ ≤ (Real.log B) ^ p :=
    hle_U_raw.trans ((mul_le_mul_of_nonneg_right
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      (pow_nonneg (Real.log_nonneg hB) p)).trans_eq (one_mul _))
  have hdisj_U : Disjoint {ω | f ω ≤ 1} U :=
    Set.disjoint_left.mpr fun _ (h1 : f _ ≤ 1) (h2 : 1 < f _) ↦ not_lt_of_ge h1 h2
  have hunion_univ : {ω | f ω ≤ 1} ∪ U = Set.univ := by ext ω; simp [U, le_or_gt]
  refine ⟨integrableOn_univ.mp (hunion_univ ▸ hint_le1.union hint_U), ?_⟩
  rw [← setIntegral_univ, ← hunion_univ,
    setIntegral_union hdisj_U hU_meas hint_le1 hint_U, sublevelLogLpBound]
  linarith

/-- **Uniform $L^p$-integrability of $\log f$ from power-law sublevel bounds**: if a measurable
function `0 ≤ f ≤ B` (`1 ≤ B`) on a probability space satisfies
`μ.real {ω | f ω ≤ y} ≤ C * y ^ α` for all `y > 0` (`C ≥ 0`, `α > 0`), then
`ω ↦ |Real.log (f ω)| ^ p` is `μ`-integrable for every `p : ℕ`. -/
theorem integrable_abs_log_pow_of_sublevel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {B C α : ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ B) (hB : 1 ≤ B) (hC : 0 ≤ C) (hα : 0 < α)
    (hsub : ∀ y > 0, μ.real {ω | f ω ≤ y} ≤ C * y ^ α) (p : ℕ) :
    Integrable (fun ω ↦ |Real.log (f ω)| ^ p) μ :=
  (integrable_and_integral_abs_log_pow_le_of_sublevel μ hf_meas hf_nonneg hf_le hB hC hα hsub p).1

/-- **Uniform logarithmic $L^p$-moment bound from power-law sublevel bounds**: under the hypotheses
of `integrable_abs_log_pow_of_sublevel`, `(∫ ω, |Real.log (f ω)| ^ p ∂μ) ≤
sublevelLogLpBound B C α p`. -/
theorem integral_abs_log_pow_le_of_sublevel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {B C α : ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_le : ∀ ω, f ω ≤ B) (hB : 1 ≤ B) (hC : 0 ≤ C) (hα : 0 < α)
    (hsub : ∀ y > 0, μ.real {ω | f ω ≤ y} ≤ C * y ^ α) (p : ℕ) :
    (∫ ω, |Real.log (f ω)| ^ p ∂μ) ≤ sublevelLogLpBound B C α p :=
  (integrable_and_integral_abs_log_pow_le_of_sublevel μ hf_meas hf_nonneg hf_le hB hC hα hsub p).2

/-- Universe-polymorphic small-sublevel tail estimate at the explicit threshold
`δ = sublevelLogTailDelta C α p ε ∈ (0, 1)`. -/
theorem setIntegral_abs_log_pow_sublevelLogTailDelta_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (p : ℕ) {ε : ℝ} (hε : 0 < ε) (hf_meas : Measurable f) (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hsub : ∀ y > 0, μ.real {ω | f ω ≤ y} ≤ C * y ^ α) :
    IntegrableOn (fun ω ↦ |Real.log (f ω)| ^ p) {ω | f ω < sublevelLogTailDelta C α p ε} μ ∧
      (∫ ω in {ω | f ω < sublevelLogTailDelta C α p ε}, |Real.log (f ω)| ^ p ∂μ) < ε := by
  let N : ℕ := Nat.ceil (4 * 4 ^ p * (p.factorial : ℝ) * C / (α ^ (p + 2) * ε)) + 2
  obtain ⟨hint_SN, hle_SN⟩ :=
    integrableOn_and_setIntegral_le_exp_neg μ hf_meas hf_nonneg hC hα hsub p (by omega : 1 ≤ N)
  have hsub_set : {ω | f ω < sublevelLogTailDelta C α p ε} ⊆ {ω | f ω ≤ Real.exp (-(N : ℝ))} :=
    fun _ (hω : f _ < sublevelLogTailDelta C α p ε) ↦ show f _ ≤ Real.exp (-(N : ℝ)) from hω.le
  refine ⟨hint_SN.mono_set hsub_set, ((setIntegral_mono_set hint_SN
    (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (abs_nonneg _) p)
    hsub_set.eventuallySubset).trans hle_SN).trans_lt ?_⟩
  let Knum : ℝ := 2 * 4 ^ p * (p.factorial : ℝ) * C / α ^ (p + 1)
  have hceil := Nat.le_ceil (4 * 4 ^ p * (p.factorial : ℝ) * C / (α ^ (p + 2) * ε))
  have hNm1 : 2 * Knum / (α * ε) < (N : ℝ) - 1 := by
    have heq : 2 * Knum / (α * ε) = 4 * 4 ^ p * (p.factorial : ℝ) * C / (α ^ (p + 2) * ε) := by
      dsimp only [Knum]; rw [show p + 2 = (p + 1) + 1 by omega, pow_succ]
      field_simp [hα.ne', hε.ne']; ring
    dsimp only [N]; push_cast; linarith
  have hmul : 2 * Knum < ((N : ℝ) - 1) * (α * ε) := (div_lt_iff₀ (mul_pos hα hε)).mp hNm1
  have hexp_ge : 1 + α * ((N : ℝ) - 1) / 2 ≤ Real.exp (α * ((N : ℝ) - 1) / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (α * ((N : ℝ) - 1) / 2)
  have hlt_exp : Knum < ε * Real.exp (α * ((N : ℝ) - 1) / 2) :=
    (by nlinarith : Knum < ε * (1 + α * ((N : ℝ) - 1) / 2)).trans_le
      (mul_le_mul_of_nonneg_left hexp_ge hε.le)
  have hexp_eq : Knum * Real.exp (-α * ((N : ℝ) - 1) / 2) =
      Knum / Real.exp (α * ((N : ℝ) - 1) / 2) := by
    rw [eq_div_iff (Real.exp_pos _).ne', mul_assoc, ← Real.exp_add]
    ring_nf; rw [Real.exp_zero, mul_one]
  exact hexp_eq.trans_lt ((div_lt_iff₀ (Real.exp_pos _)).mpr hlt_exp)

/-- **Uniform small-sublevel tail decay of $|\log f|^p$**: for any `C ≥ 0`, `α > 0`, `p : ℕ`, and
`ε > 0`, there exists `δ ∈ (0, 1)` depending only on `(C, α, p, ε)` such that for every
probability space `(Ω, μ)` and every measurable `f : Ω → ℝ` satisfying `0 ≤ f` and
`μ.real {ω | f ω ≤ y} ≤ C * y ^ α` for all `y > 0`, `|Real.log (f ·)| ^ p` is integrable on
`{ω | f ω < δ}` and its integral over `{ω | f ω < δ}` is strictly less than `ε`. -/
theorem exists_delta_setIntegral_abs_log_pow_lt.{u} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (p : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ},
        Measurable f → (∀ ω, 0 ≤ f ω) → (∀ y > 0, μ.real {ω | f ω ≤ y} ≤ C * y ^ α) →
          IntegrableOn (fun ω ↦ |Real.log (f ω)| ^ p) {ω | f ω < δ} μ ∧
            (∫ ω in {ω | f ω < δ}, |Real.log (f ω)| ^ p ∂μ) < ε :=
  ⟨sublevelLogTailDelta C α p ε, sublevelLogTailDelta_mem_Ioo C α p ε,
    fun {_} _ μ _ {_} hf_meas hf_nonneg hsub ↦
      setIntegral_abs_log_pow_sublevelLogTailDelta_lt μ hC hα p hε hf_meas hf_nonneg hsub⟩

end MeasureTheory
end
