module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeGaussCompare
public import PaperLib.Probability.RandomMatrixUniversality.EdgeRigidityCore
public import PaperLib.Probability.RandomMatrixUniversality.GoeStrongLaw

import PaperLib.Probability.RandomMatrixUniversality.TraceNormBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Probabilistic Strong Local Law, Rigidity, Dyson Moment Bounds, and Hybrid Local Law

Bridges `StrongLocalLaw`, `EdgeRigidityCore`, `EdgeTruncation`, `EdgeGaussCompare`, and
`DysonCoupling` under standard Lean axioms to supply all concrete probabilistic inputs needed by
`EdgeLindeberg`,
`EdgeGaussCompare`, and `DiscreteDysonEdge`.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
  TauCeti.Probability
open Real (rpow_add rpow_mul rpow_neg rpow_neg_one rpow_natCast rpow_nonneg rpow_one
  rpow_pos_of_pos rpow_le_rpow rpow_le_rpow_of_exponent_le one_le_rpow
  rpow_le_one_of_one_le_of_nonpos rpow_two zero_rpow mul_rpow sqrt_eq_rpow
  sqrt_le_sqrt sqrt_mul sqrt_div sqrt_sq sq_sqrt sqrt_nonneg Gamma Gamma_pos_of_pos)
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

section EdgeRigidityHelpers

private abbrev IsWignerVar {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (c₁ c₂ c₃ : ℝ) :
    Prop :=
  S.IsSymm ∧ (∀ i, 0 ≤ S i i) ∧ (∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N) ∧
  (∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) ∧ (∀ i j : Fin N, S i j ≤ c₂ / N)

private lemma IsWignerVar.nonneg {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hS : IsWignerVar S c₁ c₂ c₃) (i j : Fin N) : 0 ≤ S i j := by
  by_cases h : i = j
  · subst h; exact hS.2.1 i
  · exact (div_nonneg hc₁.le (Nat.cast_nonneg N)).trans (hS.2.2.2.1 i j h)

private lemma rpow_mul_le_of_neg {x C δ α β γ : ℝ} (hx : 0 < x)
    (h : C * x ^ (-α) ≤ δ) (heq : -α + β = γ) : C * x ^ γ ≤ δ * x ^ β := by
  have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le β)
  rwa [mul_assoc, ← Real.rpow_add hx, heq] at hm
private lemma eventually_rpow_neg_le_const {C α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (-α) ≤ δ := by
  have h1 := ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h1; exact h1.eventually (Iic_mem_nhds hδ)
private lemma eventually_rpow_mul_exp_neg_le {C β c γ δ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ β * Real.exp (-c * (N : ℝ) ^ γ) ≤ δ := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β / γ) c hc).comp
    ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop)).const_mul C
  rw [mul_zero] at h1
  refine ((h1.eventually (Iic_mem_nhds hδ)).and (eventually_ge_atTop 1)).mono
    fun N ⟨hN, hN1⟩ ↦ ?_
  simpa [Function.comp_apply, ← rpow_mul (Nat.cast_pos.mpr hN1).le,
    mul_div_cancel₀ β hγ.ne', mul_assoc] using hN
private lemma eventually_log_le_rpow {α : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ α := by
  refine ((tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop hα).bound zero_lt_one)).and (eventually_ge_atTop 1)).mono
    fun N ⟨hN, hN1⟩ ↦ ?_
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hN1)),
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg N) _)] using hN

private lemma eventually_truncGauss_exp_bounds {c₁ b_c B_lo γ_B D : ℝ}
    (hc₁ : 0 < c₁) (hbc : 0 < b_c) (hBlo : 0 < B_lo) (hγB : 0 < γ_B) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧
      ∀ B : ℝ, B_lo * (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B) ≤ B →
        let b : ℝ := b_c / (N : ℝ)
        2 * Real.exp (-B ^ 2 / (2 * b)) ≤ 1 / 2 ∧
        4 * b_c * Real.exp (-B ^ 2 / (4 * b)) ≤ c₁ / 2 ∧
        4 * b_c * (N : ℝ) * Real.exp (-B ^ 2 / (4 * b)) ≤ 1 ∧
        6 * (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * b)) ≤ (1 / 2) * (N : ℝ) ^ (-D) ∧
        (N : ℝ) ^ (-(D + 1)) ≤ (1 / 2) * (N : ℝ) ^ (-D) := by
  set c_e : ℝ := B_lo ^ 2 / (4 * b_c); have hce : 0 < c_e := by dsimp only [c_e]; positivity
  have hγ2 : 0 < 2 * γ_B := by positivity
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hc1h : 0 < c₁ / 2 := by positivity
  refine ((((eventually_rpow_mul_exp_neg_le (C := 2) (β := 0) hce hγ2 hh).and
    (eventually_rpow_mul_exp_neg_le (C := 4 * b_c) (β := 0) hce hγ2 hc1h)).and
    ((eventually_rpow_mul_exp_neg_le (C := 4 * b_c) (β := 1) hce hγ2 zero_lt_one).and
    (eventually_rpow_mul_exp_neg_le (C := 6) (β := D + 2) hce hγ2 hh))).and
    (eventually_ge_atTop 2)).mono ?_
  intro N ⟨⟨⟨he1, he2⟩, ⟨he3, he4⟩⟩, hN2⟩; refine ⟨hN2, ?_⟩; intro B hBlo_B b
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hb_pos : 0 < b := div_pos hbc hNp
  have hBsq : B_lo ^ 2 * (N : ℝ) ^ (-1 + 2 * γ_B) ≤ B ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hBlo_B 2
    rwa [mul_pow, ← rpow_natCast ((N : ℝ) ^ _) 2, ← rpow_mul hNp.le,
      show (-(1 : ℝ) / 2 + γ_B) * (2 : ℕ) = -1 + 2 * γ_B by push_cast; ring] at h
  have hexp4 : Real.exp (-B ^ 2 / (4 * b)) ≤ Real.exp (-c_e * (N : ℝ) ^ (2 * γ_B)) :=
    Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right (neg_le_neg hBsq) (by positivity)).trans_eq
      (by dsimp only [c_e, b]; rw [rpow_add hNp, rpow_neg_one]; field_simp [hbc.ne', hNp.ne']))
  have hexp2 : Real.exp (-B ^ 2 / (2 * b)) ≤ Real.exp (-B ^ 2 / (4 * b)) := by
    refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) (by linarith)
  refine ⟨(mul_le_mul_of_nonneg_left (hexp2.trans hexp4) zero_le_two).trans (by simpa using he1),
    (mul_le_mul_of_nonneg_left hexp4 (by positivity)).trans (by simpa using he2),
    (mul_le_mul_of_nonneg_left hexp4 (by positivity)).trans
      (by simpa [rpow_one] using he3), ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right he4 (rpow_nonneg hNp.le (-D))
    rw [show 6 * (N : ℝ) ^ (D + 2) * Real.exp (-c_e * (N : ℝ) ^ (2 * γ_B)) * (N : ℝ) ^ (-D) =
        6 * ((N : ℝ) ^ (D + 2) * (N : ℝ) ^ (-D)) *
          Real.exp (-c_e * (N : ℝ) ^ (2 * γ_B)) by ring,
      ← rpow_add hNp, show D + 2 + -D = (2 : ℕ) by push_cast; ring, rpow_natCast] at hmul
    exact (mul_le_mul_of_nonneg_left (hexp2.trans hexp4) (by positivity)).trans hmul
  · rw [show -(D + 1) = -1 + -D by ring, rpow_add hNp, rpow_neg_one]
    have hinv : (N : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ zero_lt_two (by exact_mod_cast hN2)
    exact mul_le_mul_of_nonneg_right hinv (rpow_nonneg hNp.le (-D))

private lemma mul_rpow_neg_succ_le {N : ℕ} {k D : ℝ} (hN : 1 ≤ N) (hk : k ≤ N) :
    k * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show -(D + 1) = -1 + -D by ring, Real.rpow_add hNp, Real.rpow_neg_one, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hNp.le (-D))
    (by rw [← div_eq_mul_inv, div_le_one hNp]; exact hk)

private def clampedSymm (B : ℝ) {N : ℕ} (x : GoeUpTri N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  symmMatrixOfCoords fun p ↦ max (-B) (min B (x p))
private lemma norm_clampedSymm_le {N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (x : GoeUpTri N → ℝ) (i j : Fin N) : ‖clampedSymm B x i j‖ ≤ B := by
  have habs (t : ℝ) : |max (-B) (min B t)| ≤ B :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  dsimp only [clampedSymm]; rcases le_or_gt i j with h | h
  · rw [symmMatrixOfCoords_apply_of_le _ h, Complex.norm_real, Real.norm_eq_abs]; exact habs _
  · rw [symmMatrixOfCoords_apply_of_gt _ h, Complex.norm_real, Real.norm_eq_abs]; exact habs _
private lemma ae_clampedSymm_eq {N : ℕ} (ν : GoeUpTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] {B : ℝ} (hB : ∀ p, ∀ᵐ t ∂(ν p), |t| ≤ B) :
    ∀ᵐ x ∂(Measure.pi ν), clampedSymm B x = symmMatrixOfCoords x := by
  filter_upwards [ae_all_iff.mpr fun p : GoeUpTri N ↦
    (measurePreserving_eval ν p).quasiMeasurePreserving.ae (hB p)] with x hx
  dsimp only [clampedSymm]; congr 1; funext p
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hx p); rw [min_eq_right hhi, max_eq_right hlo]

private lemma isAsymptoticWignerMatrix_clampedSymm {N : ℕ} (ν : GoeUpTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] (S : Matrix (Fin N) (Fin N) ℝ) {c₁ c₂ c₃ B : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hB0 : 0 ≤ B)
    (hS_sym : S.IsSymm) (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j, S i j ≤ c₂ / N)
    (hB : ∀ p : GoeUpTri N, ∀ᵐ t ∂(ν p), |t| ≤ B) (hmean : ∀ p, ∫ t, t ∂(ν p) = 0)
    (hvar : ∀ p : GoeUpTri N, ∫ t, t ^ 2 ∂(ν p) = S p.val.1 p.val.2) :
    IsAsymptoticWignerMatrix (clampedSymm B (N := N)) (Measure.pi ν) c₁ c₂ c₃ ∧
    IsRealSymmetricEnsemble (clampedSymm B (N := N)) := by
  have hae := ae_clampedSymm_eq ν hB
  have hcl_m : Measurable (fun t : ℝ ↦ max (-B) (min B t)) :=
    measurable_const.max (measurable_const.min measurable_id)
  have hmeas_entry (i j : Fin N) : Measurable (fun x ↦ clampedSymm B x i j) := by
    dsimp only [clampedSymm]; rcases le_or_gt i j with h | h
    · simp_rw [symmMatrixOfCoords_apply_of_le _ h]
      exact Complex.continuous_ofReal.measurable.comp (hcl_m.comp (measurable_pi_apply _))
    · simp_rw [symmMatrixOfCoords_apply_of_gt _ h]
      exact Complex.continuous_ofReal.measurable.comp (hcl_m.comp (measurable_pi_apply _))
  have hcoord_mom (p : GoeUpTri N) :
      (∫ x, symmMatrixOfCoords x p.val.1 p.val.2 ∂(Measure.pi ν) = 0) ∧
      (∫ x, ‖symmMatrixOfCoords x p.val.1 p.val.2‖ ^ 2 ∂(Measure.pi ν) = S p.val.1 p.val.2) := by
    have hlaw : HasLaw (fun x : GoeUpTri N → ℝ ↦ x p) (ν p) (Measure.pi ν) :=
      ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval ν p).map_eq⟩
    refine ⟨?_, ?_⟩
    · simp_rw [symmMatrixOfCoords_apply_of_le _ p.property]
      have hint : Integrable (id : ℝ → ℝ) (ν p) :=
        Integrable.of_bound aestronglyMeasurable_id B
          (by filter_upwards [hB p] with t ht; simpa [Real.norm_eq_abs] using ht)
      change ∫ x, (Complex.ofReal ∘ fun x : GoeUpTri N → ℝ ↦ x p) x ∂(Measure.pi ν) = 0
      rw [hlaw.integral_comp Complex.continuous_ofReal.aestronglyMeasurable]
      simpa [hmean p] using Complex.ofRealCLM.integral_comp_comm hint
    · simp_rw [symmMatrixOfCoords_apply_of_le _ p.property, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      exact (hlaw.integral_comp (measurable_id.pow_const 2).aestronglyMeasurable).trans (hvar p)
  have hentry_mom (i j : Fin N) : (∫ x, clampedSymm B x i j ∂(Measure.pi ν) = 0) ∧
      (∫ x, ‖clampedSymm B x i j‖ ^ 2 ∂(Measure.pi ν) = S i j) := by
    have h1 : ∫ x, clampedSymm B x i j ∂(Measure.pi ν) =
        ∫ x, symmMatrixOfCoords x i j ∂(Measure.pi ν) :=
      integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
    have h2 : ∫ x, ‖clampedSymm B x i j‖ ^ 2 ∂(Measure.pi ν) =
        ∫ x, ‖symmMatrixOfCoords x i j‖ ^ 2 ∂(Measure.pi ν) :=
      integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
    rw [h1, h2]; rcases le_or_gt i j with h | h
    · exact hcoord_mom ⟨(i, j), h⟩
    · have hc := hcoord_mom ⟨(j, i), h.le⟩
      simp_rw [show ∀ x, symmMatrixOfCoords x i j = symmMatrixOfCoords x j i from fun x ↦ by
        rw [symmMatrixOfCoords_apply_of_gt _ h, symmMatrixOfCoords_apply_of_le _ h.le]]
      exact ⟨hc.1, hc.2.trans (hS_sym.apply i j)⟩
  refine ⟨?_, (isRealSymmetricEnsemble_def _).mpr fun x i j ↦ (isRealSymmetricEnsemble_def _).mp
    (isRealSymmetricEnsemble_symmMatrixOfCoords N) (fun p ↦ max (-B) (min B (x p))) i j⟩
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨hc₁, hc₁₂, hc₃, fun x ↦ symmMatrixOfCoords_isHermitian _, hmeas_entry, ?_,
    fun i j ↦ MemLp.of_bound (hmeas_entry i j).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ norm_clampedSymm_le hB0 x i j),
    fun i j ↦ (hentry_mom i j).1, fun i ↦ by simp_rw [(hentry_mom i _).2]; exact hrow i,
    fun i j hij ↦ by rw [(hentry_mom i j).2]; exact hlb i j hij,
    fun i j ↦ by rw [(hentry_mom i j).2]; exact hub i j⟩
  have hpi := iIndepFun_pi (μ := ν) (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  convert hpi.comp (fun _ : GoeUpTri N ↦ fun t : ℝ ↦ ((max (-B) (min B t) : ℝ) : ℂ))
    (fun _ ↦ Complex.continuous_ofReal.measurable.comp hcl_m) using 2 with p
  ext x; exact symmMatrixOfCoords_apply_of_le _ p.property

private def coordVarianceMatrix {N : ℕ} (ν : GoeUpTri N → Measure ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if h : i ≤ j then ∫ t, t ^ 2 ∂(ν ⟨(i, j), h⟩)
    else ∫ t, t ^ 2 ∂(ν ⟨(j, i), (lt_of_not_ge h).le⟩)
private lemma coordVarianceMatrix_isSymm {N : ℕ} (ν : GoeUpTri N → Measure ℝ) :
    (coordVarianceMatrix ν).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, coordVarianceMatrix]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [dite_eq_right (not_le.mpr hij), dite_eq_left hij.le]
  · rfl
  · rw [dite_eq_left hji.le, dite_eq_right (not_le.mpr hji)]
private lemma coordVarianceMatrix_apply_upper {N : ℕ} (ν : GoeUpTri N → Measure ℝ)
    (p : GoeUpTri N) : coordVarianceMatrix ν p.val.1 p.val.2 = ∫ t, t ^ 2 ∂(ν p) := by
  simp only [coordVarianceMatrix, dite_eq_left p.property]

private lemma wigner_bounds_of_trunc_err {N : ℕ} (hN : 1 ≤ N)
    {S S' : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ d_c b_c b_d B : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hbd : c₂ ≤ b_d) (hS : IsWignerVar S c₁ c₂ c₃)
    (hoff : ∀ i j : Fin N, i ≠ j →
      |S' i j - S i j| ≤ 4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N))))
    (hdiag : ∀ i : Fin N,
      |S' i i - S i i| ≤ d_c / N + 4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N))) ∧
      S' i i ≤ b_d / N + 4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N))))
    (hexp1 : 4 * b_c * Real.exp (-B ^ 2 / (4 * (b_c / N))) ≤ c₁ / 2)
    (hexp2 : 4 * b_c * (N : ℝ) * Real.exp (-B ^ 2 / (4 * (b_c / N))) ≤ 1) :
    (∀ i : Fin N, |∑ j : Fin N, S' i j - 1| ≤ (c₃ + d_c + 1) / N) ∧
    (∀ i j : Fin N, i ≠ j → (c₁ / 2) / N ≤ S' i j) ∧
    (∀ i j : Fin N, S' i j ≤ (b_d + c₂) / N) := by
  have ⟨_, _, hrow, hlb, hub⟩ := hS; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set err : ℝ := 4 * (b_c / (N : ℝ)) * Real.exp (-B ^ 2 / (4 * (b_c / (N : ℝ))))
  have herr1 : err ≤ (c₁ / 2) / N :=
    (le_of_eq (by dsimp only [err]; ring)).trans (div_le_div_of_nonneg_right hexp1 hNp.le)
  have herr2 : (N : ℝ) * err ≤ 1 / N :=
    (le_of_eq (by dsimp only [err]; field_simp [hNp.ne'])).trans
      (div_le_div_of_nonneg_right hexp2 hNp.le)
  have herr_c2 : err ≤ c₂ / N := herr1.trans (div_le_div_of_nonneg_right (by linarith) hNp.le)
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have hsum_diff : |∑ j : Fin N, S' i j - ∑ j : Fin N, S i j| ≤ (d_c + 1) / N := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simpa using (hdiag j).1
        · simpa [hji] using hoff i j (Ne.symm hji) :
        ∑ j : Fin N, |S' i j - S i j| ≤
          ∑ j : Fin N, ((if j = i then d_c / (N : ℝ) else 0) + err)).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [show d_c / (N : ℝ) + 1 / (N : ℝ) = (d_c + 1) / (N : ℝ) by ring]
    have htri := abs_add_le (∑ j, S' i j - ∑ j, S i j) (∑ j, S i j - 1)
    rw [sub_add_sub_cancel] at htri
    linarith [hrow i,
      show (d_c + 1) / (N : ℝ) + c₃ / (N : ℝ) = (c₃ + d_c + 1) / (N : ℝ) by ring]
  · linarith [(abs_le.mp ((hoff i j hij).trans herr1)).1, hlb i j hij,
      show c₁ / (N : ℝ) - (c₁ / 2) / (N : ℝ) = (c₁ / 2) / (N : ℝ) by ring]
  · by_cases hij : i = j
    · subst hij; linarith [(hdiag i).2,
        show b_d / (N : ℝ) + c₂ / (N : ℝ) = (b_d + c₂) / (N : ℝ) by ring]
    · have := div_le_div_of_nonneg_right (by linarith : 2 * c₂ ≤ b_d + c₂) hNp.le
      linarith [(abs_le.mp ((hoff i j hij).trans herr_c2)).2, hub i j,
        show c₂ / (N : ℝ) + c₂ / (N : ℝ) = (2 * c₂) / (N : ℝ) by ring]

private def sllBadEvent (E₀ η₀ ε ζ B : ℝ) (N : ℕ) : Set (GoeUpTri N → ℝ) :=
  {x | ∃ z : ℂ, |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-1 + ε) ≤ z.im ∧ z.im ≤ η₀ ∧
    ((∃ a b : Fin N, (N : ℝ) ^ ζ *
      (Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
        ((N : ℝ) * z.im)⁻¹ + B) <
      ‖(symmMatrixOfCoords x - z • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖) ∨
    (N : ℝ) ^ ζ * (((N : ℝ) * z.im)⁻¹ + B ^ 2 / ‖semicircleStabilityDenom 0 1 z‖) <
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ∨
    (2 < |z.re| ∧ (N : ℝ) ^ ζ * ((((N : ℝ) * (|z.re| - 2))⁻¹) +
        (((N : ℝ) * z.im) ^ 2 * Real.sqrt (|z.re| - 2))⁻¹ +
        B ^ 2 / Real.sqrt (|z.re| - 2)) <
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖))}

private lemma outside_edgeImTrace_and_no_outliers_of_not_bad {N : ℕ} (hN : 1 ≤ N)
    {E₀ η₀ δ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (hB0 : 0 ≤ B)
    (hB : B ≤ (N : ℝ) ^ (-(1 : ℝ) / 2 + δ)) (hη₀ : E₀ ^ ((1 : ℝ) / 4) + 1 ≤ η₀)
    {x : GoeUpTri N → ℝ} (hx_sll : x ∉ sllBadEvent E₀ η₀ (1 / 3) δ B N)
    (hx_norm : ‖symmMatrixOfCoords x‖ ≤ E₀ - 1) :
    (∀ E : ℝ, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E| → |E| ≤ E₀ →
      let η_E : ℝ := (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
      edgeImTrace (symmMatrixOfCoords x) E η_E ≤ 4 * (N : ℝ) ^ (-δ)) ∧
    (4 * (N : ℝ) ^ (-δ) < 1 / 2 → ∀ k : Fin (Fintype.card (Fin N)),
      |(symmMatrixOfCoords_isHermitian x).eigenvalues₀ k| <
        2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ)) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  refine edgeImTrace_le_and_no_outliers_of_outside_law hN (symmMatrixOfCoords_isHermitian x)
    hδ0 hδ1 le_rfl hB0 hB hx_norm ?_
  intro E hElo hEhi; dsimp only
  set η_E : ℝ := (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
  by_contra hgt; push Not at hgt
  have hE2_pos : 0 < |E| - 2 := by linarith [rpow_pos_of_pos hNp (-(2 : ℝ) / 3 + 10 * δ)]
  have hηlo : (N : ℝ) ^ (-1 + (1 : ℝ) / 3) ≤ η_E := by
    have h1 := rpow_le_rpow (by positivity)
      (by linarith : (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E| - 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← rpow_mul hNp.le] at h1
    refine (rpow_le_rpow_of_exponent_le hN1' (show -1 + (1 : ℝ) / 3 ≤
      (-(2 : ℝ) / 3 + 10 * δ) * (1 / 4) + (-(1 : ℝ) / 2 - δ) by linarith)).trans ?_
    rw [rpow_add hNp]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hηhi : η_E ≤ η₀ := by
    have := mul_le_mul (rpow_le_rpow hE2_pos.le (by linarith : |E| - 2 ≤ E₀)
        (by norm_num : (0 : ℝ) ≤ 1 / 4))
      (rpow_le_one_of_one_le_of_nonpos hN1' (by linarith : -(1 : ℝ) / 2 - δ ≤ 0))
      (by positivity) (rpow_nonneg (by linarith [abs_nonneg E]) _)
    dsimp only [η_E]; linarith
  exact hx_sll ⟨⟨E, η_E⟩, hEhi, hηlo, hηhi, Or.inr (Or.inr ⟨by linarith, hgt⟩)⟩
private lemma no_outliers_of_sll_and_op_bad {N : ℕ} (hN2 : 2 ≤ N)
    {P : Measure (GoeUpTri N → ℝ)} [IsProbabilityMeasure P] {E₀ η₀ R δ D : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (hR : R + 1 ≤ E₀)
    (hη₀ : E₀ ^ ((1 : ℝ) / 4) + 1 ≤ η₀) (h4δ : 4 * (N : ℝ) ^ (-δ) < 1 / 2)
    (hbad : P.real (sllBadEvent E₀ η₀ (1 / 3) δ ((N : ℝ) ^ (-(1 : ℝ) / 2 + δ)) N ∪
      {x | R < ‖symmMatrixOfCoords x‖}) ≤ 2 * (N : ℝ) ^ (-(D + 1))) :
    P.real {x | ∃ k : Fin (Fintype.card (Fin N)),
      2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤
        |(symmMatrixOfCoords_isHermitian x).eigenvalues₀ k|} ≤ (N : ℝ) ^ (-D) ∧
    P.real {x | ∃ k : Fin N, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤
      |realSortedEigenvalues (symmRealMatrixOfCoords x) k|} ≤ (N : ℝ) ^ (-D) := by
  have hN1 : 1 ≤ N := by omega
  have h1 : P.real {x | ∃ k : Fin (Fintype.card (Fin N)),
      2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤
        |(symmMatrixOfCoords_isHermitian x).eigenvalues₀ k|} ≤ (N : ℝ) ^ (-D) := by
    refine ((measureReal_mono fun x hx ↦ ?_).trans hbad).trans
      (mul_rpow_neg_succ_le (k := 2) (D := D) hN1 (by exact_mod_cast hN2))
    obtain ⟨k, hk⟩ := hx; by_contra hno; simp only [Set.mem_union, not_or] at hno
    have hnorm : ‖symmMatrixOfCoords x‖ ≤ E₀ - 1 := by
      dsimp only [Set.mem_ofPred_eq] at hno; linarith [not_lt.mp hno.2]
    linarith [(outside_edgeImTrace_and_no_outliers_of_not_bad hN1 hδ0 hδ1 (by positivity) le_rfl
      hη₀ hno.1 hnorm).2 h4δ k]
  refine ⟨h1, (measureReal_mono fun x hx ↦ ?_).trans h1⟩
  obtain ⟨k, hk⟩ := hx; refine ⟨k.cast (Fintype.card_fin N).symm, ?_⟩
  rwa [← show realSortedEigenvalues (symmRealMatrixOfCoords x) k =
      (symmMatrixOfCoords_isHermitian x).eigenvalues₀ (k.cast (Fintype.card_fin N).symm) by
    rw [realSortedEigenvalues_eq_eigenvalues₀ (isHermitian_symmRealMatrixOfCoords x),
      ← isHermitian_map_ofReal_eigenvalues₀_eq (isHermitian_symmRealMatrixOfCoords x)]
    congr 1; exact map_ofReal_symmRealMatrixOfCoords x]

private lemma truncGauss_sll_transfer {N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ B D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hB : 0 < B) (hS : IsWignerVar S c₁ c₂ c₃)
    (htail : 2 * Real.exp (-B ^ 2 / (2 * (c₂ / (N : ℝ)))) ≤ 1 / 2)
    (hexp1 : 4 * c₂ * Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ)))) ≤ c₁ / 2)
    (hexp2 : 4 * c₂ * (N : ℝ) * Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ)))) ≤ 1)
    (htv_bd : 6 * (N : ℝ) ^ 2 * Real.exp (-B ^ 2 / (2 * (c₂ / (N : ℝ)))) ≤
      (1 / 2) * (N : ℝ) ^ (-D))
    (hN_half : (N : ℝ) ^ (-(D + 1)) ≤ (1 / 2) * (N : ℝ) ^ (-D)) :
    let ν : GoeUpTri N → Measure ℝ := fun p ↦ truncGaussMeasure (S p.val.1 p.val.2) B
    let S_tr := coordVarianceMatrix ν
    S_tr.IsSymm ∧ (∀ i, |∑ j, S_tr i j - 1| ≤ (c₃ + 1) / N) ∧
    (∀ i j, i ≠ j → (c₁ / 2) / N ≤ S_tr i j) ∧
    (∀ i j, S_tr i j ≤ (2 * c₂) / N) ∧
    ∀ A, (Measure.pi ν).real A ≤ (N : ℝ) ^ (-(D + 1)) →
      (gaussEnsembleMeasure S).real A ≤ (N : ℝ) ^ (-D) := by
  intro ν S_tr; have ⟨hS_sym, _, _, _, hub⟩ := hS
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hdiff (i j : Fin N) : |S_tr i j - S i j| ≤
      4 * (c₂ / (N : ℝ)) * Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ)))) := by
    have htr (a b : Fin N) :=
      (truncGaussMeasure_moments (div_pos hc₂ hNp) (hS.nonneg hc₁ a b) (hub a b) hB htail).1
    dsimp only [S_tr, coordVarianceMatrix, ν]; split_ifs
    · exact htr i j
    · rw [← hS_sym.apply i j]; exact htr j i
  obtain ⟨hr, hl, hu⟩ := wigner_bounds_of_trunc_err (d_c := 0) hN hc₁ hc₁₂ le_rfl hS
    (fun i j _ ↦ hdiff i j) (fun i ↦ ⟨by simpa using hdiff i i,
      by linarith [(abs_le.mp (hdiff i i)).2, hub i i]⟩) hexp1 hexp2
  refine ⟨coordVarianceMatrix_isSymm ν, fun i ↦ by simpa [add_zero] using hr i, hl,
    fun i j ↦ by simpa [two_mul] using hu i j, fun A htr ↦ ?_⟩
  let A' := toMeasurable (truncGaussEnsembleMeasure S B) A
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable _ A
  have htv := abs_integral_gaussEnsemble_sub_truncGaussEnsemble_le (div_pos hc₂ hNp)
    (fun p ↦ ⟨hS.nonneg hc₁ _ _, hub _ _⟩) hB zero_le_one htail
    (F := A'.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hA'm)
    fun x ↦ by by_cases hx : x ∈ A' <;> simp [hx]
  rw [integral_indicator_const (1 : ℝ) hA'm, integral_indicator_const (1 : ℝ) hA'm,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at htv
  have h1 : (gaussEnsembleMeasure S).real A ≤ (gaussEnsembleMeasure S).real A' :=
    measureReal_mono (subset_toMeasurable _ A)
  have h2 : (truncGaussEnsembleMeasure S B).real A' = (Measure.pi ν).real A := by
    rw [measureReal_def, measureReal_def, measure_toMeasurable, truncGaussEnsembleMeasure_def]
  linarith [(abs_le.mp htv).2]

private lemma goeVarianceMatrix_wigner_props {N : ℕ} (hN : 1 ≤ N) :
    IsWignerVar (goeVarianceMatrix N) 1 2 1 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨by ext i j; simp only [Matrix.transpose_apply, goeVarianceMatrix_apply, eq_comm],
    fun i ↦ by rw [goeVarianceMatrix_apply]; simp only [↓reduceIte]; positivity, fun i ↦ ?_,
    fun i j hij ↦ by rw [goeVarianceMatrix_apply, ite_eq_right hij], fun i j ↦ by
      rw [goeVarianceMatrix_apply]; split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (by norm_num) hNp.le⟩
  have hsum : ∑ j : Fin N, goeVarianceMatrix N i j = 1 + 1 / (N : ℝ) := by
    rw [show ∑ j : Fin N, goeVarianceMatrix N i j =
      ∑ j : Fin N, ((1 : ℝ) / (N : ℝ) + if i = j then 1 / (N : ℝ) else 0) from
      Finset.sum_congr rfl fun j _ ↦ by rw [goeVarianceMatrix_apply]; split_ifs <;> ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]; field_simp [hNp.ne']
  rw [hsum, add_sub_cancel_left, abs_of_pos (div_pos zero_lt_one hNp)]

private lemma ouVarianceMatrix_wigner_props {N : ℕ} (hN : 1 ≤ N)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ t : ℝ} (ht : 0 ≤ t)
    (hS : IsWignerVar S₀ c₁ c₂ c₃) :
    IsWignerVar (ouVarianceMatrix S₀ t) (min c₁ 1) (max c₂ 2) (max c₃ 1) := by
  obtain ⟨hS_sym, hS_diag, hrow, hlb, hub⟩ := hS
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hg_sym, hg_diag, hg_row, hg_lb, hg_ub⟩ := goeVarianceMatrix_wigner_props hN
  have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have h1e : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  have happ (i j : Fin N) : ouVarianceMatrix S₀ t i j =
      Real.exp (-t) * S₀ i j + (1 - Real.exp (-t)) * goeVarianceMatrix N i j := by
    rw [ouVarianceMatrix_def]; simp
  refine ⟨by ext i j; simp only [Matrix.transpose_apply, happ]; rw [hS_sym.apply i j,
      hg_sym.apply i j],
    fun i ↦ by
      rw [happ]; exact add_nonneg (mul_nonneg he (hS_diag i)) (mul_nonneg h1e (hg_diag i)),
    fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have hsum : ∑ j : Fin N, ouVarianceMatrix S₀ t i j - 1 =
        Real.exp (-t) * (∑ j : Fin N, S₀ i j - 1) +
          (1 - Real.exp (-t)) * (∑ j : Fin N, goeVarianceMatrix N i j - 1) := by
      simp_rw [happ]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [hsum]
    have h3 := (abs_add_le (Real.exp (-t) * (∑ j, S₀ i j - 1))
      ((1 - Real.exp (-t)) * (∑ j, goeVarianceMatrix N i j - 1))).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg he, abs_of_nonneg h1e])
    linarith [mul_le_mul_of_nonneg_left ((hrow i).trans
        (div_le_div_of_nonneg_right (le_max_left c₃ 1) hNp.le)) he,
      mul_le_mul_of_nonneg_left ((hg_row i).trans
        (div_le_div_of_nonneg_right (le_max_right c₃ 1) hNp.le)) h1e]
  · rw [happ]
    have h1 := div_le_div_of_nonneg_right (min_le_left c₁ 1) hNp.le
    have h2 := div_le_div_of_nonneg_right (min_le_right c₁ 1) hNp.le
    linarith [mul_le_mul_of_nonneg_left (h1.trans (hlb i j hij)) he,
      mul_le_mul_of_nonneg_left (h2.trans (hg_lb i j hij)) h1e]
  · rw [happ]
    linarith [mul_le_mul_of_nonneg_left ((hub i j).trans
        (div_le_div_of_nonneg_right (le_max_left c₂ 2) hNp.le)) he,
      mul_le_mul_of_nonneg_left ((hg_ub i j).trans
        (div_le_div_of_nonneg_right (le_max_right c₂ 2) hNp.le)) h1e]

private lemma goe_measureReal_preimage_eq (N : ℕ) {E : Set (Matrix (Fin N) (Fin N) ℝ)}
    (hEm : MeasurableSet E) :
    (gaussianMatrixMeasure N).real (goeScaledMatrix N ⁻¹' E) =
      (gaussEnsembleMeasure (goeVarianceMatrix N)).real (symmRealMatrixOfCoords ⁻¹' E) := by
  rw [measureReal_def, ← Measure.map_apply (measurable_goeScaledMatrix N) hEm,
    ← gaussEnsembleMeasure_goe_map_real_eq N,
    Measure.map_apply (continuous_symmRealMatrixOfCoords N).measurable hEm, ← measureReal_def]
private lemma measurableSet_weightedRigidity (N : ℕ) (R : ℝ) :
    MeasurableSet {A : Matrix (Fin N) (Fin N) ℝ | ∀ i : Fin N,
      |realSortedEigenvalues A i - semicircleClassicalLocation N i| ≤
        R / (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3)} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (continuous_abs.measurable.comp
    (((measurable_pi_apply i).comp (measurable_realSortedEigenvalues N)).sub measurable_const))
    measurable_const
private lemma measurableSet_outliers (N : ℕ) (R : ℝ) :
    MeasurableSet {A : Matrix (Fin N) (Fin N) ℝ | ∃ k : Fin N,
      R ≤ |realSortedEigenvalues A k|} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_pi_apply k).comp
      (measurable_realSortedEigenvalues N)))

private lemma twoPoint_coord_moments_and_support {N : ℕ} (hN : 1 ≤ N)
    {S M₃ : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ C₃ : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hC₃ : 0 ≤ C₃) (hS : IsWignerVar S c₁ c₂ c₃)
    (hM₃ : ∀ i j : Fin N, |M₃ i j| ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) :
    let ν : GoeUpTri N → Measure ℝ := fun p ↦
      if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
      else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)
    (∀ p, IsProbabilityMeasure (ν p)) ∧ (∀ p, ∫ t, t ∂(ν p) = 0) ∧
    (∀ p, ∫ t, t ^ 2 ∂(ν p) = S p.val.1 p.val.2) ∧
    (∀ p, ∀ᵐ t ∂(ν p), |t| ≤ (C₃ / c₁ + √c₂) / √(N : ℝ)) := by
  intro ν; obtain ⟨_, hS_diag, _, hlb, hub⟩ := hS
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hS_pos (p : GoeUpTri N) (hne : p.val.1 ≠ p.val.2) : 0 < S p.val.1 p.val.2 :=
    lt_of_lt_of_le (div_pos hc₁ hNp) (hlb p.val.1 p.val.2 hne)
  refine ⟨fun p ↦ by dsimp only [ν]; split_ifs <;> infer_instance,
    fun p ↦ by dsimp only [ν]; split_ifs with h
               · exact (symmTwoPointMeasure_moments (by rw [← h]; exact hS_diag p.val.1)).1
               · exact (twoPointMatchMeasure_moments (hS_pos p h)).1,
    fun p ↦ by dsimp only [ν]; split_ifs with h
               · exact (symmTwoPointMeasure_moments (by rw [← h]; exact hS_diag p.val.1)).2.1
               · exact (twoPointMatchMeasure_moments (hS_pos p h)).2.1, fun p ↦ ?_⟩
  have hsplit : (C₃ / c₁ + √c₂) / √(N : ℝ) = C₃ / c₁ / √(N : ℝ) + √c₂ / √(N : ℝ) := by ring
  have hsqrt_le : √(S p.val.1 p.val.2) ≤ √c₂ / √(N : ℝ) := by
    rw [← sqrt_div hc₂.le]; exact sqrt_le_sqrt (hub p.val.1 p.val.2)
  dsimp only [ν]; split_ifs with h
  · filter_upwards [(symmTwoPointMeasure_moments (by rw [← h]; exact hS_diag p.val.1)).2.2.2] with
      t ht; linarith [show 0 ≤ C₃ / c₁ / √(N : ℝ) by positivity]
  · filter_upwards [(twoPointMatchMeasure_moments (hS_pos p h)).2.2.2] with t ht
    have h2 : |M₃ p.val.1 p.val.2 / S p.val.1 p.val.2| ≤ C₃ / c₁ / √(N : ℝ) := by
      rw [abs_div, abs_of_pos (hS_pos p h)]
      refine (div_le_div₀ (by positivity) (hM₃ p.val.1 p.val.2) (div_pos hc₁ hNp)
        (hlb p.val.1 p.val.2 h)).trans_eq ?_
      rw [sqrt_eq_rpow, div_div, div_eq_div_iff (div_pos hc₁ hNp).ne'
        (mul_pos hc₁ (rpow_pos_of_pos hNp _)).ne']
      have hr : (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ)⁻¹ := by
        rw [← rpow_add hNp, show -(3 : ℝ) / 2 + 1 / 2 = -1 by ring, rpow_neg_one]
      rw [show C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2) * (c₁ * (N : ℝ) ^ ((1 : ℝ) / 2)) =
        C₃ * c₁ * ((N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2)) by ring,
        hr, div_eq_mul_inv]; ring
    linarith
private lemma hybrid_edge_delta_of_kappa {N : ℕ} (hN : 1 ≤ N)
    {κ E₁ E₂ η₁ B ζ δ₁ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hE₁ : |E₁ - 2| ≤ κ) (hE₂ : |E₂ - 2| ≤ κ) (hη_pos : 0 < η₁) (hηhi : η₁ ≤ 1)
    (hδ₁ : (N : ℝ) ^ ζ * (√(2 * √(κ + η₁) / ((N : ℝ) * η₁)) +
      ((N : ℝ) * η₁)⁻¹ + B) ≤ δ₁) :
    |E₁| ≤ 3 ∧ |E₂| ≤ 3 ∧ ∀ E' ∈ ({E₁, E₂} : Finset ℝ), (N : ℝ) ^ ζ *
      (√((resolventTransform (semicircleReal 0 1) (⟨E', η₁⟩ : ℂ)).im /
        ((N : ℝ) * η₁)) + ((N : ℝ) * η₁)⁻¹ + B) ≤ δ₁ := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨abs_le.mpr ⟨by linarith [(abs_le.mp hE₁).1], by linarith [(abs_le.mp hE₁).2]⟩,
    abs_le.mpr ⟨by linarith [(abs_le.mp hE₂).1], by linarith [(abs_le.mp hE₂).2]⟩, ?_⟩
  intro E' hE'
  have hE'κ : |E' - 2| ≤ κ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE'
    rcases hE' with rfl | rfl <;> assumption
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (sqrt_le_sqrt
    (div_le_div_of_nonneg_right
      (im_resolventTransform_semicircleReal_le_two_sqrt_add hκ0 hκ1 hE'κ hη_pos hηhi)
      (by positivity))) le_rfl) le_rfl) (rpow_nonneg hNp.le _)).trans hδ₁
end EdgeRigidityHelpers
/-! ### Part 1: Strong Local Law, Outside-Spectrum Moments, and No-Outliers -/
section Part1StrongLocalAndNoOutliers
variable {c₁ c₂ c₃ : ℝ}

private lemma sll_pi_bounded {φ B₀ E₀ η₀ ε ζ D : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2)
    (hB₀ : 0 < B₀) (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (S : Matrix (Fin N) (Fin N) ℝ) (ν : GoeUpTri N → Measure ℝ)
        [∀ p, IsProbabilityMeasure (ν p)] {B : ℝ},
        S.IsSymm → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        B ≤ B₀ * (N : ℝ) ^ (-φ) → (∀ p, ∀ᵐ t ∂(ν p), |t| ≤ B) →
        (∀ p, ∫ t, t ∂(ν p) = 0) → (∀ p, ∫ t, t ^ 2 ∂(ν p) = S p.val.1 p.val.2) →
        (Measure.pi ν).real (sllBadEvent E₀ η₀ ε ζ B N) ≤ (N : ℝ) ^ (-D) ∧
        (Measure.pi ν).real {x | 8 * √c₂ < ‖symmMatrixOfCoords x‖} ≤
          (N : ℝ) ^ (-D) := by
  obtain ⟨N₁, hN₁⟩ := strong_local_semicircle_law_bounded
    hc₁ hc₁₂ hc₃ hφ0 hφ1 hB₀ hE₀ hη₀ hε0 hε1 hζ hD
  obtain ⟨N₂, hN₂⟩ := measureReal_l2_opNorm_gt_le (hc₁.trans_le hc₁₂) (t := 8 * Real.sqrt c₂)
    (by linarith [Real.sqrt_pos.mpr (hc₁.trans_le hc₁₂)]) hφ0 hB₀.le hD
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro N hN S ν _ B h1 h2 h3 h4 hBle hB h5 h6
  have hB0 : 0 ≤ B := by
    have h0 : 0 < N := (le_max_left 1 _).trans hN
    obtain ⟨t, ht⟩ := (hB ⟨(⟨0, h0⟩, ⟨0, h0⟩), le_rfl⟩).exists; exact (abs_nonneg t).trans ht
  obtain ⟨hW, hr⟩ :=
    isAsymptoticWignerMatrix_clampedSymm ν S hc₁ hc₁₂ hc₃ hB0 h1 h2 h3 h4 hB h5 h6
  have hae := ae_clampedSymm_eq ν hB; have hN12 := (le_max_right 1 (max N₁ N₂)).trans hN
  exact ⟨(measureReal_congr (by
      filter_upwards [hae] with x hx; simp only [sllBadEvent, Set.mem_ofPred_eq, hx])).trans_le
      (hN₁ ((le_max_left N₁ N₂).trans hN12) hW hr hBle (norm_clampedSymm_le hB0)),
    (measureReal_congr (by filter_upwards [hae] with x hx; simp only [hx])).trans_le
      (hN₂ ((le_max_right N₁ N₂).trans hN12) hW hr
        fun x i j ↦ (norm_clampedSymm_le hB0 x i j).trans hBle)⟩
private lemma sll_pi_pure_avg {γ_B B₀ E₀ η₀ ε ζ D : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hγB0 : 0 ≤ γ_B) (hγB1 : γ_B < 1 / 2)
    (hγBζ : 2 * γ_B < ζ) (hB₀ : 0 < B₀) (hE₀ : 0 < E₀) (hη₀ : 0 < η₀)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (S : Matrix (Fin N) (Fin N) ℝ) (ν : GoeUpTri N → Measure ℝ)
        [∀ p, IsProbabilityMeasure (ν p)] {B : ℝ},
        S.IsSymm → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        B ≤ B₀ * (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B) →
        (∀ p, ∀ᵐ t ∂(ν p), |t| ≤ B) → (∀ p, ∫ t, t ∂(ν p) = 0) →
        (∀ p, ∫ t, t ^ 2 ∂(ν p) = S p.val.1 p.val.2) →
        (Measure.pi ν).real
          {x | ∃ z : ℂ, |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-1 + ε) ≤ z.im ∧
            z.im ≤ η₀ ∧ (N : ℝ) ^ ζ / ((N : ℝ) * z.im) <
              ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
                resolventTransform (semicircleReal 0 1) z‖} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₁, hN₁⟩ := strong_local_semicircle_law_bounded_pure_avg hc₁ hc₁₂ hc₃
    hγB0 hγB1 hγBζ hB₀ hE₀ hη₀ hε0 hε1 hD
  refine ⟨max 1 N₁, le_max_left _ _, ?_⟩
  intro N hN S ν _ B h1 h2 h3 h4 hBle hB h5 h6
  have hB0 : 0 ≤ B := by
    have h0 : 0 < N := (le_max_left 1 N₁).trans hN
    obtain ⟨t, ht⟩ := (hB ⟨(⟨0, h0⟩, ⟨0, h0⟩), le_rfl⟩).exists; exact (abs_nonneg t).trans ht
  obtain ⟨hW, hr⟩ :=
    isAsymptoticWignerMatrix_clampedSymm ν S hc₁ hc₁₂ hc₃ hB0 h1 h2 h3 h4 hB h5 h6
  have hae := ae_clampedSymm_eq ν hB
  exact (measureReal_congr (by filter_upwards [hae] with x hx; simp only [hx])).trans_le
    (hN₁ ((le_max_right 1 N₁).trans hN) hW hr hBle (norm_clampedSymm_le hB0))
private lemma twoPoint_sll_and_op_bad_le {C₃ δ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hC₃ : 0 ≤ C₃)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (hD : 0 < D) :
    let E₀ : ℝ := 8 * √c₂ + 1
    let η₀ : ℝ := max 2 (E₀ ^ ((1 : ℝ) / 4) + 1)
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → 4 * (N : ℝ) ^ (-δ) < 1 / 2 ∧
      ∀ {S M₃ : Matrix (Fin N) (Fin N) ℝ}, IsWignerVar S c₁ c₂ c₃ →
        (∀ i j, |M₃ i j| ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) →
        (twoPointEnsembleMeasure S M₃).real
          (sllBadEvent E₀ η₀ (1 / 3) δ ((N : ℝ) ^ (-(1 : ℝ) / 2 + δ)) N ∪
            {x | 8 * √c₂ < ‖symmMatrixOfCoords x‖}) ≤ 2 * (N : ℝ) ^ (-D) := by
  intro E₀ η₀; have hE₀ : 0 < E₀ := by dsimp only [E₀]; positivity
  set C_sup : ℝ := C₃ / c₁ + √c₂
  obtain ⟨N_sll, hN_sll1, hSLL⟩ := sll_pi_bounded hc₁ hc₁₂ hc₃
    (φ := 1 / 4) (by norm_num) (by norm_num) (B₀ := 1) zero_lt_one hE₀
    (lt_of_lt_of_le zero_lt_two (le_max_left _ _)) (ε := 1 / 3) (by norm_num) (by norm_num) hδ0 hD
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    ((eventually_rpow_neg_le_const (C := C_sup) hδ0 zero_lt_one).and
      (eventually_rpow_neg_le_const (C := 4) hδ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨max N_sll N_ev, hN_sll1.trans (le_max_left _ _), fun {N} hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN_sll1.trans ((le_max_left N_sll N_ev).trans hN)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  obtain ⟨hCsup_le, h4δ⟩ := hN_ev N ((le_max_right N_sll N_ev).trans hN)
  refine ⟨by linarith, fun {S M₃} hS hM₃ ↦ ?_⟩
  set B : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + δ)
  have hsup_B : C_sup / √(N : ℝ) ≤ B := by
    rw [sqrt_eq_rpow, div_eq_mul_inv, ← rpow_neg hNp.le, ← neg_div]
    exact (rpow_mul_le_of_neg hNp hCsup_le (by ring)).trans_eq (one_mul _)
  let ν : GoeUpTri N → Measure ℝ := fun q ↦
    if q.val.1 = q.val.2 then symmTwoPointMeasure (S q.val.1 q.val.2)
    else twoPointMatchMeasure (S q.val.1 q.val.2) (M₃ q.val.1 q.val.2)
  obtain ⟨_, hmean, hvar, hsupp⟩ :=
    twoPoint_coord_moments_and_support hN1 hc₁ hc₁₂ hC₃ hS hM₃
  obtain ⟨hbad_sll, hbad_op⟩ := hSLL ((le_max_left N_sll N_ev).trans hN) S ν hS.1 hS.2.2.1
    hS.2.2.2.1 hS.2.2.2.2 (by rw [one_mul]; exact rpow_le_rpow_of_exponent_le hN1' (by linarith))
    (fun q ↦ (hsupp q).mono fun t ht ↦ ht.trans hsup_B) hmean hvar
  rw [twoPointEnsembleMeasure_def]
  have hu := measureReal_union_le (μ := Measure.pi ν) (sllBadEvent E₀ η₀ (1 / 3) δ B N)
    {x | 8 * √c₂ < ‖symmMatrixOfCoords x‖}
  change (Measure.pi ν).real (sllBadEvent E₀ η₀ (1 / 3) δ B N) ≤ _ at hbad_sll; linarith

/-- **Outside-spectrum `edgeImTrace` `L^p` moment bound** for `EdgeLindeberg`. -/
theorem twoPointEnsembleMeasure_edgeImTrace_moment_le {C₃ δ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hC₃ : 0 ≤ C₃)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (p : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S M₃ : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (∀ i j, |M₃ i j| ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) →
        ∀ E : ℝ, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E| →
          |E| ≤ 8 * √c₂ + 1 →
          let η_E : ℝ := (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
          ∫ x, (edgeImTrace (symmMatrixOfCoords x) E η_E) ^ p
              ∂twoPointEnsembleMeasure S M₃ ≤
            ((4 : ℝ) ^ p + 2) * (N : ℝ) ^ (-(p : ℝ) * δ) := by
  set D_sll : ℝ := (p : ℝ) * (1 + δ) + 1
  obtain ⟨N₀, hN₀1, hBad⟩ := twoPoint_sll_and_op_bad_le hc₁ hc₁₂ hc₃ hC₃ hδ0 hδ1
    (D := D_sll) (by dsimp only [D_sll]; positivity)
  refine ⟨N₀, hN₀1, ?_⟩; intro N hN S M₃ h1 h2 h3 h4 h5 hM₃ E hElo hEhi η_E
  have hN1 : 1 ≤ N := hN₀1.trans hN; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hηE_pos : 0 < η_E := mul_pos (rpow_pos_of_pos
    (by linarith [rpow_pos_of_pos hNp (-(2 : ℝ) / 3 + 10 * δ)]) _) (rpow_pos_of_pos hNp _)
  have hGood_compl : (twoPointEnsembleMeasure S M₃).real
      {x | edgeImTrace (symmMatrixOfCoords x) E η_E ≤ 4 * (N : ℝ) ^ (-δ)}ᶜ ≤
      2 * (N : ℝ) ^ (-D_sll) := by
    refine (measureReal_mono fun x hx ↦ ?_).trans ((hBad hN).2 ⟨h1, h2, h3, h4, h5⟩ hM₃)
    by_contra hno; simp only [Set.mem_union, not_or] at hno
    have hnorm : ‖symmMatrixOfCoords x‖ ≤ (8 * √c₂ + 1) - 1 := by
      dsimp only [Set.mem_ofPred_eq] at hno; linarith [not_lt.mp hno.2]
    exact hx ((outside_edgeImTrace_and_no_outliers_of_not_bad hN1 hδ0 hδ1 (by positivity) le_rfl
      (le_max_right _ _) hno.1 hnorm).1 E hElo hEhi)
  have hmom := edgeImTrace_moment_le_of_good_event (P := twoPointEnsembleMeasure S M₃) (p := p)
    symmMatrixOfCoords_isHermitian hηE_pos (by positivity)
    (continuous_edgeImTrace_coords E hηE_pos.ne').aestronglyMeasurable
    (measurableSet_le (continuous_edgeImTrace_coords E hηE_pos.ne').measurable measurable_const)
    (fun _ hx ↦ hx) hGood_compl
  have ht1 : (4 * (N : ℝ) ^ (-δ)) ^ p = (4 : ℝ) ^ p * (N : ℝ) ^ (-(p : ℝ) * δ) := by
    rw [mul_pow, ← rpow_natCast ((N : ℝ) ^ (-δ)) p, ← rpow_mul hNp.le]; congr 2; ring
  have ht2 : (N : ℝ) ^ p * (2 * (N : ℝ) ^ (-D_sll)) ≤ 2 * (N : ℝ) ^ (-(p : ℝ) * δ) := by
    rw [show (N : ℝ) ^ p * (2 * (N : ℝ) ^ (-D_sll)) =
      2 * ((N : ℝ) ^ (p : ℝ) * (N : ℝ) ^ (-D_sll)) by rw [rpow_natCast]; ring,
      ← rpow_add hNp]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hN1' (by dsimp only [D_sll]; linarith)) zero_le_two
  linarith

/-- **No-outliers bound for `twoPointEnsembleMeasure S M₃`**. -/
theorem twoPointEnsembleMeasure_no_outliers {C₃ δ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hC₃ : 0 ≤ C₃)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S M₃ : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (∀ i j, |M₃ i j| ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) →
        (twoPointEnsembleMeasure S M₃).real {x | ∃ k : Fin (Fintype.card (Fin N)),
          2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤
            |(symmMatrixOfCoords_isHermitian x).eigenvalues₀ k|} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₁, hN₁1, hBad⟩ := twoPoint_sll_and_op_bad_le hc₁ hc₁₂ hc₃ hC₃ hδ0 hδ1
    (D := D + 1) (by linarith)
  refine ⟨max N₁ 2, hN₁1.trans (le_max_left _ _), ?_⟩
  intro N hN S M₃ h1 h2 h3 h4 h5 h6
  obtain ⟨h4δ, hbf⟩ := hBad ((le_max_left N₁ 2).trans hN)
  exact (no_outliers_of_sll_and_op_bad ((le_max_right N₁ 2).trans hN) hδ0 hδ1 le_rfl
    (le_max_right _ _) h4δ (hbf ⟨h1, h2, h3, h4, h5⟩ h6)).1

/-- **Strong Local Semicircle Law & coarse operator-norm bound for `gaussEnsembleMeasure S`**. -/
theorem strong_local_semicircle_law_gaussEnsemble {γ_B E₀ η₀ ε ζ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hγB0 : 0 < γ_B)
    (hγB1 : γ_B < 1 / 2) (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        let B : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B)
        (gaussEnsembleMeasure S).real
          {x | ∃ z : ℂ, |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-1 + ε) ≤ z.im ∧
            z.im ≤ η₀ ∧ ((∃ a b : Fin N, (N : ℝ) ^ ζ *
              (√((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
                ((N : ℝ) * z.im)⁻¹ + B) < ‖(symmMatrixOfCoords x - z • 1)⁻¹ a b -
                (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖) ∨
            (N : ℝ) ^ ζ * (((N : ℝ) * z.im)⁻¹ +
                B ^ 2 / ‖semicircleStabilityDenom 0 1 z‖) <
              ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
                resolventTransform (semicircleReal 0 1) z‖ ∨
            (2 < |z.re| ∧ (N : ℝ) ^ ζ * ((((N : ℝ) * (|z.re| - 2))⁻¹) +
                (((N : ℝ) * z.im) ^ 2 * √(|z.re| - 2))⁻¹ + B ^ 2 / √(|z.re| - 2)) <
              ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
                resolventTransform (semicircleReal 0 1) z‖))} ≤ (N : ℝ) ^ (-D) ∧
        (gaussEnsembleMeasure S).real {x | 8 * √(2 * c₂) < ‖symmMatrixOfCoords x‖} ≤
          (N : ℝ) ^ (-D) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨N_sll, hN_sll1, hSLL⟩ := sll_pi_bounded
    (c₁ := c₁ / 2) (c₂ := 2 * c₂) (c₃ := c₃ + 1) (φ := 1 / 2 - γ_B) (B₀ := 1)
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) zero_lt_one
    hE₀ hη₀ hε0 hε1 hζ (D := D + 1) (by linarith)
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    (eventually_truncGauss_exp_bounds (D := D) hc₁ hc₂ zero_lt_one hγB0)
  refine ⟨max N_sll N_ev, hN_sll1.trans (le_max_left _ _), ?_⟩
  intro N hN S h1 h2 h3 h4 h5 B
  obtain ⟨hN2, hB_ev⟩ := hN_ev N ((le_max_right N_sll N_ev).trans hN)
  have hN1 : 1 ≤ N := by omega
  have hBpos : 0 < B := rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _
  obtain ⟨htail, hexp_c1, hexp_row, htv_bd, hN_half⟩ := hB_ev B (by rw [one_mul])
  let ν : GoeUpTri N → Measure ℝ := fun p ↦ truncGaussMeasure (S p.val.1 p.val.2) B
  obtain ⟨hS_tr, hrow_tr, hlb_tr, hub_tr, htrans⟩ := truncGauss_sll_transfer hN1 hc₁ hc₁₂
    hBpos ⟨h1, h2, h3, h4, h5⟩ htail hexp_c1 hexp_row htv_bd hN_half
  have hBle : B ≤ 1 * (N : ℝ) ^ (-(1 / 2 - γ_B)) := by
    rw [one_mul]; exact le_of_eq (by dsimp only [B]; congr 1; ring)
  obtain ⟨htr_sll, htr_op⟩ :=
    hSLL ((le_max_left N_sll N_ev).trans hN) (coordVarianceMatrix ν) ν
      hS_tr hrow_tr hlb_tr hub_tr hBle (fun _ ↦ truncGaussMeasure_ae_abs_le hBpos.le)
      (fun _ ↦ integral_id_truncGaussMeasure _ _)
      (fun p ↦ (coordVarianceMatrix_apply_upper ν p).symm)
  exact ⟨htrans _ htr_sll, htrans _ htr_op⟩

/-- **Pure averaged Strong Local Law for `gaussEnsembleMeasure S`**. -/
theorem strong_local_semicircle_law_gaussEnsemble_pure_avg {E₀ η₀ ε ζ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hE₀ : 0 < E₀)
    (hη₀ : 0 < η₀) (hε0 : 0 < ε) (hε1 : ε < 1) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (gaussEnsembleMeasure S).real
          {x | ∃ z : ℂ, |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-1 + ε) ≤ z.im ∧
            z.im ≤ η₀ ∧ (N : ℝ) ^ ζ / ((N : ℝ) * z.im) <
              ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
                resolventTransform (semicircleReal 0 1) z‖} ≤ (N : ℝ) ^ (-D) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂; set γ_B : ℝ := min (ζ / 4) (1 / 4)
  have hγB0 : 0 < γ_B := lt_min (by positivity) (by norm_num)
  have hγBζ : 2 * γ_B < ζ := by dsimp only [γ_B]; linarith [min_le_left (ζ / 4) (1 / 4)]
  obtain ⟨N_sll, hN_sll1, hSLL⟩ := sll_pi_pure_avg (c₁ := c₁ / 2) (c₂ := 2 * c₂)
    (c₃ := c₃ + 1) (γ_B := γ_B) (B₀ := 1) (by positivity) (by linarith) (by linarith)
    hγB0.le ((min_le_right _ _).trans_lt (by norm_num)) hγBζ zero_lt_one hE₀ hη₀ hε0 hε1
    (D := D + 1) (by linarith)
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    (eventually_truncGauss_exp_bounds (D := D) hc₁ hc₂ zero_lt_one hγB0)
  refine ⟨max N_sll N_ev, hN_sll1.trans (le_max_left _ _), fun {N} hN {S} h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨hN2, hB_ev⟩ := hN_ev N ((le_max_right N_sll N_ev).trans hN)
  have hN1 : 1 ≤ N := by omega
  set B : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B)
  have hBpos : 0 < B := rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _
  obtain ⟨htail, hexp_c1, hexp_row, htv_bd, hN_half⟩ := hB_ev B (by rw [one_mul])
  let ν : GoeUpTri N → Measure ℝ := fun p ↦ truncGaussMeasure (S p.val.1 p.val.2) B
  obtain ⟨hS_tr, hrow_tr, hlb_tr, hub_tr, htrans⟩ := truncGauss_sll_transfer hN1 hc₁ hc₁₂
    hBpos ⟨h1, h2, h3, h4, h5⟩ htail hexp_c1 hexp_row htv_bd hN_half
  exact htrans _ (hSLL ((le_max_left N_sll N_ev).trans hN) (coordVarianceMatrix ν) ν
    hS_tr hrow_tr hlb_tr hub_tr (by rw [one_mul])
    (fun _ ↦ truncGaussMeasure_ae_abs_le hBpos.le) (fun _ ↦ integral_id_truncGaussMeasure _ _)
    (fun p ↦ (coordVarianceMatrix_apply_upper ν p).symm))

/-- **No-outliers bound for `gaussEnsembleMeasure S`**. -/
theorem gaussEnsembleMeasure_no_outliers {δ D : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (gaussEnsembleMeasure S).real
          {x | ∃ k : Fin N, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤
            |realSortedEigenvalues (symmRealMatrixOfCoords x) k|} ≤ (N : ℝ) ^ (-D) := by
  set E₀ : ℝ := max 2 (8 * √(2 * c₂) + 1)
  set η₀ : ℝ := max 2 (E₀ ^ ((1 : ℝ) / 4) + 1)
  obtain ⟨N_sll, hN_sll1, hSLL⟩ := strong_local_semicircle_law_gaussEnsemble hc₁ hc₁₂
    hc₃ (γ_B := δ) (E₀ := E₀) (η₀ := η₀) hδ0 (by linarith only [hδ1])
    (lt_of_lt_of_le zero_lt_two (le_max_left _ _)) (lt_of_lt_of_le zero_lt_two (le_max_left _ _))
    (ε := 1 / 3) (by norm_num) (by norm_num) hδ0 (D := D + 1) (by linarith only [hD])
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    ((eventually_rpow_neg_le_const (C := 4) hδ0 (by norm_num : (0 : ℝ) < 1 / 4)).and
      (eventually_ge_atTop 2))
  refine ⟨max N_sll N_ev, hN_sll1.trans (le_max_left _ _), fun {N} hN {S} h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨h4δ, hN2⟩ := hN_ev N ((le_max_right N_sll N_ev).trans hN)
  obtain ⟨hbad_sll, hbad_op⟩ := hSLL ((le_max_left N_sll N_ev).trans hN) h1 h2 h3 h4 h5
  set B : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + δ)
  have hu := measureReal_union_le (μ := gaussEnsembleMeasure S)
    (sllBadEvent E₀ η₀ (1 / 3) δ B N) {x | 8 * √(2 * c₂) < ‖symmMatrixOfCoords x‖}
  change (gaussEnsembleMeasure S).real (sllBadEvent E₀ η₀ (1 / 3) δ B N) ≤ _ at hbad_sll
  exact (no_outliers_of_sll_and_op_bad hN2 hδ0 hδ1 (le_max_right _ _) (le_max_right _ _)
    (h4δ.trans_lt (by norm_num))
    (hu.trans ((add_le_add hbad_sll hbad_op).trans_eq (two_mul _).symm))).2

/-- **Uniform no-outliers bound for OU-evolved Gaussian ensembles `ouVarianceMatrix S₀ t`**. -/
theorem ouVarianceMatrix_no_outliers {δ D : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S₀ : Matrix (Fin N) (Fin N) ℝ},
        S₀.IsSymm → (∀ i, 0 ≤ S₀ i i) → (∀ i, |∑ j, S₀ i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S₀ i j) → (∀ i j, S₀ i j ≤ c₂ / N) →
        ∀ {t : ℝ}, 0 ≤ t →
          (gaussEnsembleMeasure (ouVarianceMatrix S₀ t)).real {x | ∃ k : Fin N,
            2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤
              |realSortedEigenvalues (symmRealMatrixOfCoords x) k|} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀1, hno⟩ := gaussEnsembleMeasure_no_outliers (c₁ := min c₁ 1)
    (c₂ := max c₂ 2) (c₃ := max c₃ 1) (lt_min hc₁ zero_lt_one)
    ((min_le_left c₁ 1).trans (hc₁₂.trans (le_max_left c₂ 2)))
    (le_max_of_le_left hc₃) hδ0 hδ1 hD
  refine ⟨N₀, hN₀1, fun {N} hN {S₀} h1 h2 h3 h4 h5 {t} ht ↦ ?_⟩
  obtain ⟨a, b, c, d, e⟩ :=
    ouVarianceMatrix_wigner_props (hN₀1.trans hN) ht ⟨h1, h2, h3, h4, h5⟩
  exact hno hN a b c d e

/-- **No-outliers bound for real GOE `goeScaledMatrix N` under `gaussianMatrixMeasure N`**. -/
theorem goeScaledMatrix_no_outliers {δ D : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      (gaussianMatrixMeasure N).real
        {g | ∃ k : Fin N, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤
          |realSortedEigenvalues (goeScaledMatrix N g) k|} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀1, hno⟩ := gaussEnsembleMeasure_no_outliers (c₁ := 1) (c₂ := 2)
    (c₃ := 1) zero_lt_one one_le_two zero_le_one hδ0 hδ1 hD
  refine ⟨N₀, hN₀1, fun {N} hN ↦ ?_⟩
  obtain ⟨a, b, c, d, e⟩ := goeVarianceMatrix_wigner_props (hN₀1.trans hN)
  exact (goe_measureReal_preimage_eq N (measurableSet_outliers N _)).le.trans (hno hN a b c d e)

end Part1StrongLocalAndNoOutliers

/-! ### Part 2: Probabilistic Eigenvalue Rigidity and `dysonRigidityEvent` -/

section Part2ProbabilisticRigidity
variable {c₁ c₂ c₃ : ℝ}

/-- **Probabilistic weighted rigidity and `dysonRigidityEvent` for `gaussEnsembleMeasure S`**. -/
theorem gaussEnsembleMeasure_rigidity_and_dysonRigidityEvent {ε_rig D : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε_rig) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S : Matrix (Fin N) (Fin N) ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (gaussEnsembleMeasure S).real {x | ¬ ∀ i : Fin N,
          |realSortedEigenvalues (symmRealMatrixOfCoords x) i - semicircleClassicalLocation N i| ≤
            (N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig) /
              (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3)} ≤ (N : ℝ) ^ (-D) ∧
        (gaussEnsembleMeasure S).real {x | symmRealMatrixOfCoords x ∉
          dysonRigidityEvent N ((3 * Real.pi) ^ ((2 : ℝ) / 3))
            ((N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig))} ≤ (N : ℝ) ^ (-D) := by
  set θ : ℝ := min (ε_rig / 40) (1 / 120)
  have hθ0 : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ60 : θ < 1 / 60 := (min_le_right _ _).trans_lt (by norm_num)
  have hθ1 : θ < 1 := hθ60.trans (by norm_num)
  have h12θ : 12 * θ < ε_rig := by linarith [min_le_left (ε_rig / 40) (1 / 120)]
  set E₀ : ℝ := max 2 (8 * √(2 * c₂) + 1)
  have hE₀ : 0 < E₀ := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  obtain ⟨N_avg, hN_avg1, hAvg⟩ := strong_local_semicircle_law_gaussEnsemble_pure_avg hc₁
    hc₁₂ hc₃ hE₀ (η₀ := 2) zero_lt_two hθ0 hθ1 hθ0 (D := D + 1) (by linarith)
  obtain ⟨N_op, _, hOp⟩ := strong_local_semicircle_law_gaussEnsemble hc₁ hc₁₂ hc₃
    (γ_B := θ) hθ0 (by linarith) hE₀ (η₀ := 2) zero_lt_two hθ0 hθ1 hθ0
    (D := D + 1) (by linarith)
  obtain ⟨N_no, _, hNo⟩ := gaussEnsembleMeasure_no_outliers hc₁ hc₁₂ hc₃ hθ0 hθ60
    (D := D + 1) (by linarith)
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    ((((eventually_log_le_rpow hθ0).and
      (eventually_rpow_neg_le_const (C := E₀ + 2) hθ0 zero_lt_one)).and
      ((eventually_rpow_neg_le_const (C := 102) hθ0 zero_lt_one).and
      (eventually_rpow_neg_le_const (C := 42) (α := ε_rig - 11 * θ) (by linarith)
        zero_lt_one))).and
      ((eventually_rpow_neg_le_const (C := (3 * Real.pi) ^ ((2 : ℝ) / 3) + 1)
        (α := ε_rig - 10 * θ) (by linarith) zero_lt_one).and (eventually_ge_atTop 3)))
  refine ⟨max (max N_avg N_op) (max N_no N_ev),
    hN_avg1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN S h1 h2 h3 h4 h5
  obtain ⟨⟨⟨hlog, hE2_le⟩, ⟨h102, h42⟩⟩, ⟨h3pi, hN3⟩⟩ :=
    hN_ev N ((le_max_right N_no N_ev).trans ((le_max_right _ _).trans hN))
  have hN1 : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hbad_avg := hAvg ((le_max_left N_avg N_op).trans ((le_max_left _ _).trans hN)) h1 h2 h3 h4 h5
  have hbad_op := (hOp ((le_max_right N_avg N_op).trans ((le_max_left _ _).trans hN))
    h1 h2 h3 h4 h5).2
  have hbad_no := hNo ((le_max_left N_no N_ev).trans ((le_max_right _ _).trans hN)) h1 h2 h3 h4 h5
  set η_min : ℝ := (N : ℝ) ^ (-1 + θ); set M_avg : ℝ := (N : ℝ) ^ θ
  set δ_edge : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * θ)
  have hη_pos : 0 < η_min := rpow_pos_of_pos hNp _
  have hη_le1 : η_min ≤ 1 := rpow_le_one_of_one_le_of_nonpos hN1' (by linarith)
  set K : ℝ := 25 * (M_avg + (N : ℝ) * η_min) * (Real.log (1 / η_min) + E₀ + 2) + 2
  have hK_nn : 0 ≤ K := by
    dsimp only [K]; have := Real.log_nonneg ((one_le_div hη_pos).mpr hη_le1); positivity
  have hK_le : K ≤ (N : ℝ) ^ (3 * θ) := by
    have hNη : (N : ℝ) * η_min = (N : ℝ) ^ θ := by
      dsimp only [η_min]; rw [← Real.rpow_one_add' hNp.le (by linarith)]; congr 1; ring
    have hlog_η : Real.log (1 / η_min) ≤ (N : ℝ) ^ θ := by
      rw [one_div, Real.log_inv, Real.log_rpow hNp]
      exact (by have := Real.log_nonneg hN1'; nlinarith :
        -((-1 + θ) * Real.log (N : ℝ)) ≤ Real.log (N : ℝ)).trans hlog
    have hE2_N : E₀ + 2 ≤ (N : ℝ) ^ θ := by
      simpa using rpow_mul_le_of_neg hNp hE2_le (neg_add_cancel θ)
    have h2θ : (N : ℝ) ^ θ * (N : ℝ) ^ θ = (N : ℝ) ^ (2 * θ) := by
      rw [← rpow_add hNp]; congr 1; ring
    have h1' : K ≤ 102 * (N : ℝ) ^ (2 * θ) := by
      have := one_le_rpow hN1' (by positivity : 0 ≤ 2 * θ)
      dsimp only [K]; rw [hNη]; nlinarith [rpow_nonneg hNp.le θ]
    exact h1'.trans ((rpow_mul_le_of_neg hNp h102 (by ring)).trans_eq (one_mul _))
  have hK1_le : (K + 1) ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ θ := by
    have := one_le_rpow hN1' (by positivity : 0 ≤ 3 * θ)
    refine (rpow_le_rpow (by linarith) (by linarith : K + 1 ≤ 2 * (N : ℝ) ^ (3 * θ))
      (by norm_num)).trans ?_
    rw [mul_rpow zero_le_two (rpow_nonneg hNp.le _), ← rpow_mul hNp.le,
      show 3 * θ * (1 / 3 : ℝ) = θ by ring]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 : ℝ) / 3 ≤ 1)
    exact mul_le_mul_of_nonneg_right h2 (rpow_nonneg hNp.le θ)
  have hrig_rad : 40 * K / (N : ℝ) ^ ((2 : ℝ) / 3) + δ_edge * (K + 1) ^ ((1 : ℝ) / 3) ≤
      (N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig) := by
    have ht1 :
        40 * K / (N : ℝ) ^ ((2 : ℝ) / 3) ≤ 40 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 11 * θ) := by
      rw [div_eq_mul_inv, ← rpow_neg hNp.le, ← neg_div]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by norm_num))
        (rpow_nonneg hNp.le _)).trans ?_
      rw [mul_assoc, ← rpow_add hNp]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hN1' (by linarith)) (by norm_num)
    have ht2 :
        δ_edge * (K + 1) ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 + 11 * θ) := by
      refine (mul_le_mul_of_nonneg_left hK1_le (rpow_nonneg hNp.le _)).trans_eq ?_
      rw [show δ_edge * (2 * (N : ℝ) ^ θ) = 2 * ((N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * θ) *
        (N : ℝ) ^ θ) by dsimp only [δ_edge]; ring, ← rpow_add hNp]; congr 2; ring
    have hs := (rpow_mul_le_of_neg hNp h42 (by ring : -(ε_rig - 11 * θ) +
      (-(2 : ℝ) / 3 + ε_rig) = -(2 : ℝ) / 3 + 11 * θ)).trans_eq (one_mul _)
    linarith
  have hdys_rad : (3 * Real.pi) ^ ((2 : ℝ) / 3) * (K / (N : ℝ)) ^ ((2 : ℝ) / 3) + δ_edge ≤
      (N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig) := by
    have hKN : (K / (N : ℝ)) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * θ) := by
      have h1' : K / (N : ℝ) ≤ (N : ℝ) ^ (-1 + 3 * θ) := by
        rw [div_eq_mul_inv, ← rpow_neg_one]
        exact (mul_le_mul_of_nonneg_right hK_le (rpow_nonneg hNp.le _)).trans_eq
          (by rw [← rpow_add hNp]; congr 1; ring)
      refine (rpow_le_rpow (div_nonneg hK_nn hNp.le) h1' (by norm_num)).trans ?_
      rw [← rpow_mul hNp.le]; exact rpow_le_rpow_of_exponent_le hN1' (by linarith)
    have hs := (rpow_mul_le_of_neg hNp h3pi (by ring : -(ε_rig - 10 * θ) +
      (-(2 : ℝ) / 3 + ε_rig) = -(2 : ℝ) / 3 + 10 * θ)).trans_eq (one_mul _)
    have := mul_le_mul_of_nonneg_left hKN
      (rpow_nonneg (by positivity : (0 : ℝ) ≤ 3 * Real.pi) ((2 : ℝ) / 3))
    dsimp only [δ_edge]; linarith
  let BadAvg : Set (GoeUpTri N → ℝ) :=
    {x | ∃ z : ℂ, |z.re| ≤ E₀ ∧ (N : ℝ) ^ (-1 + θ) ≤ z.im ∧ z.im ≤ 2 ∧
      (N : ℝ) ^ θ / ((N : ℝ) * z.im) <
        ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
          resolventTransform (semicircleReal 0 1) z‖}
  let BadOp : Set (GoeUpTri N → ℝ) := {x | 8 * √(2 * c₂) < ‖symmMatrixOfCoords x‖}
  let BadNo : Set (GoeUpTri N → ℝ) :=
    {x | ∃ k : Fin N, 2 + δ_edge ≤ |realSortedEigenvalues (symmRealMatrixOfCoords x) k|}
  have hgood_impl (x : GoeUpTri N → ℝ) (hx : x ∉ (BadAvg ∪ BadOp) ∪ BadNo) :
      (∀ i : Fin N, |realSortedEigenvalues (symmRealMatrixOfCoords x) i -
          semicircleClassicalLocation N i| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig) /
            (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3)) ∧
      symmRealMatrixOfCoords x ∈ dysonRigidityEvent N ((3 * Real.pi) ^ ((2 : ℝ) / 3))
        ((N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig)) := by
    simp only [Set.mem_union, not_or] at hx; obtain ⟨⟨hno_avg, hno_op⟩, hno_out⟩ := hx
    have hsll_mat : IsStrongLocalLawMatrix ((symmRealMatrixOfCoords x).map Complex.ofReal)
        E₀ η_min M_avg := by
      rw [map_ofReal_symmRealMatrixOfCoords, isStrongLocalLawMatrix_def]
      refine ⟨symmMatrixOfCoords_isHermitian x, ?_, fun E η hE hηlo hηhi ↦ ?_⟩
      · have : 8 * √(2 * c₂) + 1 ≤ E₀ := le_max_right _ _
        dsimp only [BadOp, Set.mem_ofPred_eq] at hno_op; linarith [not_lt.mp hno_op]
      · by_contra hgt; push Not at hgt; exact hno_avg ⟨⟨E, η⟩, hE, hηlo, hηhi, hgt⟩
    have hno_eig (k : Fin (Fintype.card (Fin N))) :
        |(isHermitian_symmRealMatrixOfCoords x).eigenvalues₀ k| ≤ 2 + δ_edge := by
      have hlt : |realSortedEigenvalues (symmRealMatrixOfCoords x)
          (k.cast (Fintype.card_fin N))| < 2 + δ_edge := by
        by_contra hge; push Not at hge; exact hno_out ⟨k.cast (Fintype.card_fin N), hge⟩
      rw [realSortedEigenvalues_eq_eigenvalues₀ (isHermitian_symmRealMatrixOfCoords x)] at hlt
      simpa using hlt.le
    obtain ⟨hrig, hdys⟩ := real_rigidity_and_dysonRigidityEvent_of_strongLocalLaw hN1
      (isHermitian_symmRealMatrixOfCoords x) (le_max_left _ _) hη_pos hη_le1
      (rpow_nonneg hNp.le _) (rpow_nonneg hNp.le _) hsll_mat hno_eig
    refine ⟨fun i ↦ (hrig i).trans (div_le_div_of_nonneg_right hrig_rad (by positivity)), ?_⟩
    rw [mem_dysonRigidityEvent] at hdys ⊢
    intro i j; have := hdys i j; dsimp only [K, M_avg, δ_edge, E₀] at hdys_rad; linarith
  have h3N := mul_rpow_neg_succ_le (k := 3) (D := D) hN1 (by exact_mod_cast hN3)
  have hu : (gaussEnsembleMeasure S).real ((BadAvg ∪ BadOp) ∪ BadNo) ≤ (N : ℝ) ^ (-D) := by
    have hu1 := measureReal_union_le (μ := gaussEnsembleMeasure S) (BadAvg ∪ BadOp) BadNo
    have hu2 := measureReal_union_le (μ := gaussEnsembleMeasure S) BadAvg BadOp; linarith
  exact ⟨(measureReal_mono fun x hx ↦ by by_contra h; exact hx (hgood_impl x h).1).trans hu,
    (measureReal_mono fun x hx ↦ by by_contra h; exact hx (hgood_impl x h).2).trans hu⟩

/-- **Uniform weighted rigidity & `dysonRigidityEvent` for OU-evolved Gaussian ensembles**. -/
theorem ouVarianceMatrix_rigidity_and_dysonRigidityEvent {ε_rig D : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε_rig) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S₀ : Matrix (Fin N) (Fin N) ℝ},
        S₀.IsSymm → (∀ i, 0 ≤ S₀ i i) → (∀ i, |∑ j, S₀ i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S₀ i j) → (∀ i j, S₀ i j ≤ c₂ / N) →
        ∀ {t : ℝ}, 0 ≤ t →
          (gaussEnsembleMeasure (ouVarianceMatrix S₀ t)).real {x | ¬ ∀ i : Fin N,
            |realSortedEigenvalues (symmRealMatrixOfCoords x) i -
              semicircleClassicalLocation N i| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig) /
                (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3)} ≤ (N : ℝ) ^ (-D) ∧
          (gaussEnsembleMeasure (ouVarianceMatrix S₀ t)).real {x | symmRealMatrixOfCoords x ∉
            dysonRigidityEvent N ((3 * Real.pi) ^ ((2 : ℝ) / 3))
              ((N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig))} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀1, hrig⟩ := gaussEnsembleMeasure_rigidity_and_dysonRigidityEvent
    (c₁ := min c₁ 1) (c₂ := max c₂ 2) (c₃ := max c₃ 1) (lt_min hc₁ zero_lt_one)
    ((min_le_left c₁ 1).trans (hc₁₂.trans (le_max_left c₂ 2)))
    (le_max_of_le_left hc₃) hε hD
  refine ⟨N₀, hN₀1, fun {N} hN {S₀} h1 h2 h3 h4 h5 {t} ht ↦ ?_⟩
  obtain ⟨a, b, c, d, e⟩ :=
    ouVarianceMatrix_wigner_props (hN₀1.trans hN) ht ⟨h1, h2, h3, h4, h5⟩
  exact hrig hN a b c d e

/-- **Weighted rigidity & `dysonRigidityEvent` for real GOE `goeScaledMatrix N`**. -/
theorem goeScaledMatrix_rigidity_and_dysonRigidityEvent {ε_rig D : ℝ}
    (hε : 0 < ε_rig) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      (gaussianMatrixMeasure N).real {g | ¬ ∀ i : Fin N,
        |realSortedEigenvalues (goeScaledMatrix N g) i - semicircleClassicalLocation N i| ≤
          (N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig) /
            (semicircleSymmetricRank N i : ℝ) ^ ((1 : ℝ) / 3)} ≤ (N : ℝ) ^ (-D) ∧
      (gaussianMatrixMeasure N).real {g | goeScaledMatrix N g ∉
        dysonRigidityEvent N ((3 * Real.pi) ^ ((2 : ℝ) / 3))
          ((N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig))} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀1, hrig⟩ := gaussEnsembleMeasure_rigidity_and_dysonRigidityEvent
    (c₁ := 1) (c₂ := 2) (c₃ := 1) zero_lt_one one_le_two zero_le_one hε hD
  refine ⟨N₀, hN₀1, fun {N} hN ↦ ?_⟩
  obtain ⟨a, b, c, d, e⟩ := goeVarianceMatrix_wigner_props (hN₀1.trans hN)
  obtain ⟨hr1, hr2⟩ := hrig hN a b c d e
  exact ⟨(goe_measureReal_preimage_eq N (measurableSet_weightedRigidity N _).compl).le.trans hr1,
    (goe_measureReal_preimage_eq N (measurableSet_dysonRigidityEvent N _ _).compl).le.trans hr2⟩

end Part2ProbabilisticRigidity

/-! ### Part 3: Explicit Polynomial `L^p` Operator-Norm Moments and Initial `L^2` Dyson Bound -/
section Part3MomentsAndInitialDysonBound

/-- **Explicit polynomial `p`-th moment bound for `‖symmRealMatrixOfCoords x‖`**. -/
theorem gaussEnsembleMeasure_l2_opNorm_moment_explicit (p : ℕ) {b_c : ℝ} (hb : 0 < b_c) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∀ (S : Matrix (Fin N) (Fin N) ℝ), (∀ i j, 0 ≤ S i j ∧ S i j ≤ b_c / (N : ℝ)) →
        Integrable (fun x : GoeUpTri N → ℝ ↦ ‖symmRealMatrixOfCoords x‖ ^ p)
          (gaussEnsembleMeasure S) ∧
        ∫ x, ‖symmRealMatrixOfCoords x‖ ^ p ∂gaussEnsembleMeasure S ≤
          C_p * (N : ℝ) ^ (p + 2) := by
  set C_p : ℝ := 2 * (2 * √(2 * b_c)) ^ p * Gamma ((p : ℝ) / 2 + 1)
  have hCp : 0 < C_p := by
    have := Gamma_pos_of_pos (by positivity : (0 : ℝ) < (p : ℝ) / 2 + 1)
    dsimp only [C_p]; positivity
  refine ⟨C_p, hCp, fun {N} hN S hS ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set c : ℝ := 2 * √(2 * (N : ℝ) * b_c); have hc : 0 < c := by dsimp only [c]; positivity
  let X : (GoeUpTri N → ℝ) → ℂ :=
    fun x ↦ ((‖symmRealMatrixOfCoords x‖ / c : ℝ) : ℂ)
  have hXm : Measurable X := Complex.continuous_ofReal.measurable.comp
    ((continuous_symmRealMatrixOfCoords N).norm.measurable.div_const c)
  have hsubexp : HasSubexpTail X (gaussEnsembleMeasure S) 2 (2 * (N : ℝ) ^ 2) := by
    rw [hasSubexpTail_def]; refine ⟨zero_lt_two, by positivity, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have h1 : (gaussEnsembleMeasure S).real {x | (0 : ℝ) ≤ ‖X x‖} = 1 := by
        rw [show {x | (0 : ℝ) ≤ ‖X x‖} = univ by ext; simp [norm_nonneg], probReal_univ]
      rw [h1, zero_rpow (by norm_num), neg_zero, Real.exp_zero, mul_one]; nlinarith
    · set R : ℝ := t * √(2 * (N : ℝ) * b_c)
      have hsub : {x : GoeUpTri N → ℝ | t ≤ ‖X x‖} ⊆
          {x : GoeUpTri N → ℝ | R < ‖symmRealMatrixOfCoords x‖} := by
        intro x hx; simp only [Set.mem_ofPred_eq, X, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg _) hc.le), le_div_iff₀ hc] at hx
        have : 0 < R := mul_pos ht_pos (by positivity)
        have : R = t * c / 2 := by dsimp only [R, c]; ring
        change R < ‖symmRealMatrixOfCoords x‖; linarith
      have htail := gaussEnsembleMeasure_l2_opNorm_tail N (div_pos hb hNp) S hS (R := R)
        (by positivity)
      rw [show -R ^ 2 / (2 * (max 1 (N : ℝ)) ^ 2 * (b_c / (N : ℝ))) = -(t ^ (2 : ℝ)) by
        rw [max_eq_right hN1, rpow_two]; dsimp only [R]
        rw [mul_pow, sq_sqrt (by positivity)]; field_simp [hNp.ne', hb.ne']] at htail
      exact (measureReal_mono hsub).trans htail
  have hnorm_eq (x) : ‖symmRealMatrixOfCoords x‖ ^ p = c ^ p * ‖X x‖ ^ p := by
    simp only [X, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hc.le), div_pow]
    field_simp [(pow_pos hc p).ne']
  have hint_X : Integrable (fun x ↦ ‖X x‖ ^ p) (gaussEnsembleMeasure S) := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · exact (hsubexp.memLp_of_nat hXm.aemeasurable p).integrable_norm_pow hp0
  refine ⟨(hint_X.const_mul (c ^ p)).congr (.of_forall fun x ↦ (hnorm_eq x).symm), ?_⟩
  simp_rw [hnorm_eq]; rw [integral_const_mul]
  have hc_le : c ^ p ≤ (2 * √(2 * b_c)) ^ p * (N : ℝ) ^ p := by
    rw [show c = 2 * √(2 * b_c) * √(N : ℝ) by
      dsimp only [c]; rw [show 2 * (N : ℝ) * b_c = 2 * b_c * (N : ℝ) by ring,
        sqrt_mul (by positivity)]; ring, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _)
      ((sqrt_le_sqrt (by nlinarith)).trans_eq (sqrt_sq hNp.le)) p) (by positivity)
  exact (mul_le_mul hc_le (hsubexp.integral_norm_pow_le hXm.aemeasurable p)
    (integral_nonneg fun _ ↦ by positivity) (by positivity)).trans_eq
    (by rw [pow_add]; dsimp only [C_p]; ring)

/-- **Simultaneous polynomial `p`-th moment bound** for OU and GOE ensembles. -/
theorem ouVarianceMatrix_and_goeScaledMatrix_l2_opNorm_moment_explicit (p : ℕ) {c₂ : ℝ}
    (hc₂ : 0 < c₂) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {N : ℕ}, 1 ≤ N →
      (Integrable (fun g ↦ ‖goeScaledMatrix N g‖ ^ p) (gaussianMatrixMeasure N) ∧
        ∫ g, ‖goeScaledMatrix N g‖ ^ p ∂gaussianMatrixMeasure N ≤
          C_p * (N : ℝ) ^ (p + 2)) ∧
      ∀ {S₀ : Matrix (Fin N) (Fin N) ℝ},
        (∀ i j, 0 ≤ S₀ i j ∧ S₀ i j ≤ c₂ / (N : ℝ)) → ∀ {t : ℝ}, 0 ≤ t →
          Integrable (fun x ↦ ‖symmRealMatrixOfCoords x‖ ^ p)
            (gaussEnsembleMeasure (ouVarianceMatrix S₀ t)) ∧
          ∫ x, ‖symmRealMatrixOfCoords x‖ ^ p
            ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ t) ≤ C_p * (N : ℝ) ^ (p + 2) := by
  obtain ⟨C_p, hCp, hmom⟩ := gaussEnsembleMeasure_l2_opNorm_moment_explicit p
    (lt_of_lt_of_le hc₂ (le_max_left _ 2))
  refine ⟨C_p, hCp, fun {N} hN ↦ ⟨?_, fun {S₀} hS₀ {t} ht ↦ ?_⟩⟩
  · have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    obtain ⟨hi, hbd⟩ := hmom hN (goeVarianceMatrix N) fun i j ↦ by
      rw [goeVarianceMatrix_apply]
      exact ⟨by split_ifs <;> positivity, (div_le_div_of_nonneg_right (by split_ifs <;> norm_num)
        hNp.le).trans (div_le_div_of_nonneg_right (le_max_right c₂ 2) hNp.le)⟩
    let f : Matrix (Fin N) (Fin N) ℝ → ℝ := fun A ↦ ‖A‖ ^ p
    have hf : Continuous f := continuous_norm.pow p
    have hi_map := (integrable_map_measure (g := f) hf.aestronglyMeasurable
      (continuous_symmRealMatrixOfCoords N).measurable.aemeasurable).mpr hi
    refine ⟨(integrable_map_measure (g := f) hf.aestronglyMeasurable
      (measurable_goeScaledMatrix N).aemeasurable).mp
      ((gaussEnsembleMeasure_goe_map_real_eq N).symm ▸ hi_map), ?_⟩
    rw [← integral_map (f := f) (measurable_goeScaledMatrix N).aemeasurable hf.aestronglyMeasurable,
      ← gaussEnsembleMeasure_goe_map_real_eq N,
      integral_map (f := f) (continuous_symmRealMatrixOfCoords N).measurable.aemeasurable
        hf.aestronglyMeasurable]
    exact hbd
  · have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine hmom hN (ouVarianceMatrix S₀ t) fun i j ↦ ?_
    obtain ⟨hlo, hhi⟩ := ouVarianceMatrix_bounds ht hS₀ i j
    exact ⟨(le_min le_rfl (div_nonneg zero_le_one hNp.le)).trans hlo, hhi.trans (max_le
      (div_le_div_of_nonneg_right (le_max_left c₂ 2) hNp.le)
      (div_le_div_of_nonneg_right (le_max_right c₂ 2) hNp.le))⟩

/-- **Initial `L^2` Dyson moment bound (`dysonMomentPow 1 64`)** for `DiscreteDysonEdge`. -/
theorem integral_dysonMomentPow_one_64_gauss_goe_le {c₁ c₂ c₃ ε_rig : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε_rig) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {S₀ : Matrix (Fin N) (Fin N) ℝ},
        S₀.IsSymm → (∀ i, 0 ≤ S₀ i i) → (∀ i, |∑ j, S₀ i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S₀ i j) → (∀ i j, S₀ i j ≤ c₂ / N) →
        ∫ p : (GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ),
          dysonMomentPow 1 64 (fun i ↦ realSortedEigenvalues (symmRealMatrixOfCoords p.1) i -
            realSortedEigenvalues (goeScaledMatrix N p.2) i)
          ∂((gaussEnsembleMeasure S₀).prod (gaussianMatrixMeasure N)) ≤
            ((N : ℝ) ^ (-(1 : ℝ) / 2 + ε_rig)) ^ 128 := by
  obtain ⟨N_r1, hN_r1, hRigS⟩ := gaussEnsembleMeasure_rigidity_and_dysonRigidityEvent hc₁
    hc₁₂ hc₃ (ε_rig := ε_rig / 2) (by positivity) (D := 1000) (by norm_num)
  obtain ⟨N_r2, _, hRigG⟩ := goeScaledMatrix_rigidity_and_dysonRigidityEvent
    (ε_rig := ε_rig / 2) (by positivity) (D := 1000) (by norm_num)
  obtain ⟨C_256, hC256, hMom⟩ :=
    ouVarianceMatrix_and_goeScaledMatrix_l2_opNorm_moment_explicit 256 (hc₁.trans_le hc₁₂)
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    ((eventually_rpow_neg_le_const (C := 6) (α := ε_rig / 2) (δ := 1 / 2) (by positivity)
      (by norm_num)).and
    (eventually_rpow_neg_le_const (C := 2 * (4 : ℝ) ^ 64 * √C_256) (α := 243) (δ := 1 / 2)
      (by norm_num) (by norm_num)))
  refine ⟨max (max N_r1 N_r2) N_ev,
    hN_r1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN S₀ h1 h2 h3 h4 h5
  have hS : IsWignerVar S₀ c₁ c₂ c₃ := ⟨h1, h2, h3, h4, h5⟩
  have hN1 : 1 ≤ N := hN_r1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  obtain ⟨h6N, hbadN⟩ := hN_ev N ((le_max_right _ _).trans hN)
  set R_w : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + ε_rig / 2)
  set L : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + ε_rig); set half : ℝ := 1 / 2
  set M_256 : ℝ := C_256 * (N : ℝ) ^ 258; set p_bad : ℝ := (N : ℝ) ^ (-(1000 : ℝ))
  have hp1 := (hRigS ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) h1 h2 h3 h4 h5).1
  have hp2 := (hRigG ((le_max_right _ _).trans ((le_max_left _ _).trans hN))).1
  obtain ⟨⟨hiB, hmB⟩, hMomS⟩ := hMom hN1
  have hMomS0 := hMomS (fun i j ↦ ⟨hS.nonneg hc₁ i j, h5 i j⟩) le_rfl
  rw [ouVarianceMatrix_zero] at hMomS0; obtain ⟨hiA, hmA⟩ := hMomS0
  have hmain := integral_dysonMomentPow_one_64_le_of_good_event hN1
    (continuous_symmRealMatrixOfCoords N).measurable (measurable_goeScaledMatrix N)
    isHermitian_symmRealMatrixOfCoords (isHermitian_goeScaledMatrix N)
    ((measurableSet_weightedRigidity N R_w).preimage
      (continuous_symmRealMatrixOfCoords N).measurable)
    ((measurableSet_weightedRigidity N R_w).preimage (measurable_goeScaledMatrix N))
    (M_256 := M_256) (p_bad := p_bad) (by positivity)
    (fun _ hx ↦ hx) (fun _ hg ↦ hg) hp1 hp2 hiA hiB hmA hmB
  have hL128 : L ^ 128 = (N : ℝ) ^ (-(64 : ℝ) + 128 * ε_rig) := by
    dsimp only [L]; rw [← rpow_natCast, ← rpow_mul hNp.le]; congr 1; push_cast; ring
  have hgood_le : (6 * R_w * (N : ℝ) ^ ((1 : ℝ) / 6)) ^ 128 ≤ half * L ^ 128 := by
    have hbase : 6 * R_w * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ half * L :=
      (le_of_eq (by dsimp only [R_w]; rw [mul_assoc, ← rpow_add hNp]; congr 2; ring)).trans
        (rpow_mul_le_of_neg hNp h6N (by ring :
          -(ε_rig / 2) + (-(1 : ℝ) / 2 + ε_rig) = -(1 : ℝ) / 2 + ε_rig / 2))
    have hpow := pow_le_pow_left₀ (by positivity) hbase 128; rw [mul_pow half L 128] at hpow
    have hhalf : half ^ 128 ≤ half := by dsimp only [half]; norm_num
    exact hpow.trans (mul_le_mul_of_nonneg_right hhalf (pow_nonneg (rpow_nonneg hNp.le _) 128))
  have hbad_le : 2 * (4 * (N : ℝ)) ^ 64 * √(M_256 * p_bad) ≤ half * L ^ 128 := by
    have hsqrt : √(M_256 * p_bad) = √C_256 * (N : ℝ) ^ (-(371 : ℝ)) := by
      dsimp only [M_256, p_bad]
      rw [mul_assoc, ← rpow_natCast (N : ℝ) 258, ← rpow_add hNp,
        show (258 : ℕ) + -(1000 : ℝ) = -(742 : ℝ) by norm_num, sqrt_mul hC256.le,
        sqrt_eq_rpow ((N : ℝ) ^ _), ← rpow_mul hNp.le]; congr 2; norm_num
    have h1' : (N : ℝ) ^ (64 : ℕ) * (N : ℝ) ^ (-(371 : ℝ)) =
        (N : ℝ) ^ (-(243 : ℝ)) * (N : ℝ) ^ (-(64 : ℝ)) := by
      rw [← rpow_natCast (N : ℝ) 64, ← rpow_add hNp, ← rpow_add hNp]; congr 1; norm_num
    set K64 : ℝ := 2 * (4 : ℝ) ^ 64 * √C_256
    rw [hsqrt, mul_pow, hL128, show 2 * ((4 : ℝ) ^ 64 * (N : ℝ) ^ 64) *
        (√C_256 * (N : ℝ) ^ (-(371 : ℝ))) = K64 *
          ((N : ℝ) ^ (64 : ℕ) * (N : ℝ) ^ (-(371 : ℝ))) by dsimp only [K64]; ring, h1',
      show K64 * ((N : ℝ) ^ (-(243 : ℝ)) * (N : ℝ) ^ (-(64 : ℝ))) =
        (K64 * (N : ℝ) ^ (-(243 : ℝ))) * (N : ℝ) ^ (-(64 : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_right hbadN (rpow_nonneg hNp.le _)).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hN1' (by linarith)) (by norm_num))
  dsimp only [half] at hgood_le hbad_le; linarith

end Part3MomentsAndInitialDysonBound

/-! ### Part 4: Hybrid Strong Local Law (`HasHybridStrongLocalLaw`) for `EdgeGaussCompare` -/
section Part4HybridStrongLocalLaw
variable {c₁ c₂ c₃ γ_B φ B_lo B_hi ε ζ D : ℝ}

/-- **General Hybrid Strong Local Law**: lifts `sll_pi_bounded` uniformly over hybrid steps. -/
theorem hasHybridStrongLocalLaw_of_bounded {B₀ E₀ η₀ : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2)
    (hB₀ : 0 < B₀) (hE₀ : 0 < E₀) (hη₀ : 0 < η₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
        [∀ p, IsProbabilityMeasure (μ₁ p)] [∀ p, IsProbabilityMeasure (μ₂ p)]
        (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) {B E₁ E₂ η₁ δ₁ : ℝ},
        B ≤ B₀ * (N : ℝ) ^ (-φ) → |E₁| ≤ E₀ → |E₂| ≤ E₀ →
        (N : ℝ) ^ (-1 + ε) ≤ η₁ → η₁ ≤ η₀ →
        (∀ E' ∈ ({E₁, E₂} : Finset ℝ), (N : ℝ) ^ ζ *
          (√((resolventTransform (semicircleReal 0 1) (⟨E', η₁⟩ : ℂ)).im /
            ((N : ℝ) * η₁)) + ((N : ℝ) * η₁)⁻¹ + B) ≤ δ₁) →
        (∀ p, ∀ᵐ t ∂(μ₁ p), |t| ≤ B) → (∀ p, ∀ᵐ t ∂(μ₂ p), |t| ≤ B) →
        (∀ p, ∫ t, t ∂(μ₁ p) = 0) → (∀ p, ∫ t, t ∂(μ₂ p) = 0) →
        (∀ γ ≤ Fintype.card (GoeUpTri N),
          ∃ S_γ : Matrix (Fin N) (Fin N) ℝ, S_γ.IsSymm ∧
            (∀ p, ∫ t, t ^ 2 ∂(hybridCoordMeasure μ₁ μ₂ e γ p) = S_γ p.val.1 p.val.2) ∧
            (∀ i, |∑ j, S_γ i j - 1| ≤ c₃ / N) ∧
            (∀ i j, i ≠ j → c₁ / N ≤ S_γ i j) ∧ (∀ i j, S_γ i j ≤ c₂ / N)) →
        HasHybridStrongLocalLaw μ₁ μ₂ e E₁ E₂ η₁ δ₁ ((N : ℝ) ^ (-D)) := by
  obtain ⟨N₀, hN₀1, hSLL⟩ :=
    sll_pi_bounded hc₁ hc₁₂ hc₃ hφ0 hφ1 hB₀ hE₀ hη₀ hε0 hε1 hζ hD
  refine ⟨N₀, hN₀1, ?_⟩
  intro N hN μ₁ μ₂ _ _ e B E₁ E₂ η₁ δ₁ hBle hE₁ hE₂ hηlo hηhi hδ₁
    hB₁ hB₂ hm₁ hm₂ hSγ
  rw [hasHybridStrongLocalLaw_def]; intro γ hγ
  let ν := hybridCoordMeasure μ₁ μ₂ e γ
  have _ : ∀ p, IsProbabilityMeasure (ν p) := hybridCoordMeasure_prob μ₁ μ₂ e γ
  obtain ⟨S_γ, hS_sym, hvar, hrow, hlb, hub⟩ := hSγ γ hγ
  have hBν (p : GoeUpTri N) : ∀ᵐ t ∂(ν p), |t| ≤ B := by
    dsimp only [ν]; rw [hybridCoordMeasure_def]; split_ifs <;> [exact hB₂ p; exact hB₁ p]
  have hmν (p : GoeUpTri N) : ∫ t, t ∂(ν p) = 0 := by
    dsimp only [ν]; rw [hybridCoordMeasure_def]; split_ifs <;> [exact hm₂ p; exact hm₁ p]
  have hbad := (hSLL hN S_γ ν hS_sym hrow hlb hub hBle hBν hmν hvar).1
  change (Measure.pi ν).real _ ≤ (N : ℝ) ^ (-D)
  refine (measureReal_mono fun x hx ↦ ?_).trans hbad
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hx; obtain ⟨E', hE'mem, a, b, hgt⟩ := hx
  have hE'abs : |E'| ≤ E₀ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE'mem
    rcases hE'mem with rfl | rfl <;> assumption
  exact ⟨(⟨E', η₁⟩ : ℂ), hE'abs, hηlo, hηhi,
    Or.inl ⟨a, b, (hδ₁ E' hE'mem).trans_lt hgt⟩⟩
private abbrev CoordVarPert {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (k : GoeUpTri N → Measure ℝ) (d_c b_c b_d B : ℝ) : Prop :=
  (∀ p : GoeUpTri N, p.val.1 ≠ p.val.2 →
    |∫ t, t ^ 2 ∂(k p) - S p.val.1 p.val.2| ≤
      4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N)))) ∧
  (∀ i : Fin N,
    |∫ t, t ^ 2 ∂(k ⟨(i, i), le_rfl⟩) - S i i| ≤
      d_c / N + 4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N))) ∧
    ∫ t, t ^ 2 ∂(k ⟨(i, i), le_rfl⟩) ≤
      b_d / N + 4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N))))
private lemma hasHybridStrongLocalLaw_of_trunc_pert {d_c b_c b_d : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hdc : 0 ≤ d_c) (hbc : 0 < b_c)
    (hbd : c₂ ≤ b_d) (hγB0 : 0 < γ_B) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) (hBlo : 0 < B_lo)
    (hBhi : 0 < B_hi) (hε0 : 0 < ε) (hε1 : ε < 1) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (S : Matrix (Fin N) (Fin N) ℝ) (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
        [∀ p, IsProbabilityMeasure (μ₁ p)] [∀ p, IsProbabilityMeasure (μ₂ p)]
        (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) {B κ E₁ E₂ η₁ δ₁ : ℝ},
        IsWignerVar S c₁ c₂ c₃ → B_lo * (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B) ≤ B →
        B ≤ B_hi * (N : ℝ) ^ (-φ) →
        (∀ p, ∀ᵐ t ∂(μ₁ p), |t| ≤ B) → (∀ p, ∀ᵐ t ∂(μ₂ p), |t| ≤ B) →
        (∀ p, ∫ t, t ∂(μ₁ p) = 0) → (∀ p, ∫ t, t ∂(μ₂ p) = 0) →
        (2 * Real.exp (-B ^ 2 / (2 * (b_c / N))) ≤ 1 / 2 →
          CoordVarPert S μ₁ d_c b_c b_d B ∧ CoordVarPert S μ₂ d_c b_c b_d B) →
        0 ≤ κ → κ ≤ 1 → |E₁ - 2| ≤ κ → |E₂ - 2| ≤ κ →
        (N : ℝ) ^ (-1 + ε) ≤ η₁ → η₁ ≤ 1 →
        (N : ℝ) ^ ζ * (√(2 * √(κ + η₁) / ((N : ℝ) * η₁)) +
          ((N : ℝ) * η₁)⁻¹ + B) ≤ δ₁ →
        HasHybridStrongLocalLaw μ₁ μ₂ e E₁ E₂ η₁ δ₁ ((N : ℝ) ^ (-D)) := by
  obtain ⟨N_h, hN_h1, hHyb⟩ := hasHybridStrongLocalLaw_of_bounded (c₁ := c₁ / 2)
    (c₂ := b_d + c₂) (c₃ := c₃ + d_c + 1) (φ := φ) (B₀ := B_hi) (E₀ := 3) (η₀ := 1)
    (by positivity) (by linarith) (by linarith) hφ0 hφ1 hBhi (by norm_num) zero_lt_one
    hε0 hε1 hζ hD
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    (eventually_truncGauss_exp_bounds (D := D) hc₁ hbc hBlo hγB0)
  refine ⟨max N_h N_ev, hN_h1.trans (le_max_left _ _), ?_⟩
  intro N hN S μ₁ μ₂ _ _ e B κ E₁ E₂ η₁ δ₁ hS hB_lo hB_hi hB₁ hB₂ hm₁ hm₂
    hpert hκ0 hκ1 hE₁ hE₂ hηlo hηhi hδ₁
  have hN1 : 1 ≤ N := hN_h1.trans ((le_max_left N_h N_ev).trans hN)
  obtain ⟨_, hB_ev⟩ := hN_ev N ((le_max_right N_h N_ev).trans hN)
  obtain ⟨htail, hexp_c1, hexp_row, _, _⟩ := hB_ev B hB_lo
  obtain ⟨hE1_3, hE2_3, hδ_all⟩ := hybrid_edge_delta_of_kappa hN1 hκ0 hκ1 hE₁ hE₂
    ((rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _).trans_le hηlo) hηhi hδ₁
  obtain ⟨hp1, hp2⟩ := hpert htail
  refine hHyb ((le_max_left N_h N_ev).trans hN) μ₁ μ₂ e hB_hi hE1_3 hE2_3 hηlo hηhi hδ_all
    hB₁ hB₂ hm₁ hm₂ fun γ _ ↦ ?_
  let ν := hybridCoordMeasure μ₁ μ₂ e γ; let S_γ := coordVarianceMatrix ν
  have hoff (i j : Fin N) (hij : i ≠ j) :
      |S_γ i j - S i j| ≤ 4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N))) := by
    have hpt (p : GoeUpTri N) (hne : p.val.1 ≠ p.val.2) :
        |∫ t, t ^ 2 ∂(ν p) - S p.val.1 p.val.2| ≤
          4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N))) := by
      dsimp only [ν]; rw [hybridCoordMeasure_def]; split_ifs
      · exact hp2.1 p hne
      · exact hp1.1 p hne
    dsimp only [S_γ, coordVarianceMatrix]; split_ifs with h
    · exact hpt ⟨(i, j), h⟩ hij
    · rw [← hS.1.apply i j]; exact hpt ⟨(j, i), (lt_of_not_ge h).le⟩ hij.symm
  have hdiag (i : Fin N) :
      |S_γ i i - S i i| ≤ d_c / N + 4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N))) ∧
      S_γ i i ≤ b_d / N + 4 * (b_c / N) * Real.exp (-B ^ 2 / (4 * (b_c / N))) := by
    dsimp only [S_γ, coordVarianceMatrix]; rw [dite_eq_left le_rfl]
    dsimp only [ν]; rw [hybridCoordMeasure_def]; split_ifs <;> [exact hp2.2 i; exact hp1.2 i]
  obtain ⟨hr, hl, hu⟩ :=
    wigner_bounds_of_trunc_err hN1 hc₁ hc₁₂ hbd hS hoff hdiag hexp_c1 hexp_row
  exact ⟨S_γ, coordVarianceMatrix_isSymm ν,
    fun p ↦ (coordVarianceMatrix_apply_upper ν p).symm, hr, hl, hu⟩
/-- **Hybrid Strong Local Law for matching `μ` vs `truncGaussMeasure (S ·) B`**. -/
theorem hasHybridStrongLocalLaw_matching_truncGauss (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hγB0 : 0 < γ_B) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) (hBlo : 0 < B_lo)
    (hBhi : 0 < B_hi) (hε0 : 0 < ε) (hε1 : ε < 1) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (S : Matrix (Fin N) (Fin N) ℝ) (μ : GoeUpTri N → Measure ℝ)
        [∀ p, IsProbabilityMeasure (μ p)] (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N)
        {B κ E₁ E₂ η₁ δ₁ : ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        B_lo * (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B) ≤ B → B ≤ B_hi * (N : ℝ) ^ (-φ) →
        (∀ p, ∀ᵐ t ∂(μ p), |t| ≤ B) → (∀ p, ∫ t, t ∂(μ p) = 0) →
        (∀ p, ∫ t, t ^ 2 ∂(μ p) = S p.val.1 p.val.2) →
        0 ≤ κ → κ ≤ 1 → |E₁ - 2| ≤ κ → |E₂ - 2| ≤ κ →
        (N : ℝ) ^ (-1 + ε) ≤ η₁ → η₁ ≤ 1 →
        (N : ℝ) ^ ζ * (√(2 * √(κ + η₁) / ((N : ℝ) * η₁)) +
          ((N : ℝ) * η₁)⁻¹ + B) ≤ δ₁ →
        HasHybridStrongLocalLaw μ (fun p : GoeUpTri N ↦ truncGaussMeasure (S p.val.1 p.val.2) B)
          e E₁ E₂ η₁ δ₁ ((N : ℝ) ^ (-D)) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨N₀, hN₀1, hP⟩ := hasHybridStrongLocalLaw_of_trunc_pert (d_c := 0) (b_c := c₂)
    (b_d := c₂) hc₁ hc₁₂ hc₃ le_rfl hc₂ le_rfl hγB0 hφ0 hφ1 hBlo hBhi hε0 hε1
    hζ hD
  refine ⟨N₀, hN₀1, ?_⟩
  intro N hN S μ _ e B κ E₁ E₂ η₁ δ₁ h1 h2 h3 h4 h5 hB_lo hB_hi hμB hμ1 hμ2
    hκ0 hκ1 hE₁ hE₂ hηlo hηhi hδ₁
  have hS : IsWignerVar S c₁ c₂ c₃ := ⟨h1, h2, h3, h4, h5⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (hN₀1.trans hN)
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB_lo
  refine hP hN S μ _ e hS hB_lo hB_hi hμB (fun _ ↦ truncGaussMeasure_ae_abs_le hBpos.le) hμ1
    (fun _ ↦ integral_id_truncGaussMeasure _ _) (fun htail ↦ ⟨?_, ?_⟩)
    hκ0 hκ1 hE₁ hE₂ hηlo hηhi hδ₁
  · refine ⟨fun p _ ↦ by rw [hμ2 p, sub_self, abs_zero]; positivity, fun i ↦ ?_⟩
    rw [hμ2 ⟨(i, i), le_rfl⟩, sub_self, abs_zero]
    have he : 0 ≤ 4 * (c₂ / (N : ℝ)) * Real.exp (-B ^ 2 / (4 * (c₂ / (N : ℝ)))) := by
      positivity
    exact ⟨by positivity, by linarith [h5 i i]⟩
  · have htr (p : GoeUpTri N) := (truncGaussMeasure_moments (div_pos hc₂ hNp)
      (hS.nonneg hc₁ _ _) (h5 p.val.1 p.val.2) hBpos htail).1
    exact ⟨fun p _ ↦ htr p, fun i ↦ ⟨by simpa using htr ⟨(i, i), le_rfl⟩,
      by linarith [(abs_le.mp (htr ⟨(i, i), le_rfl⟩)).2, h5 i i]⟩⟩
/-- **Hybrid Strong Local Law for `twoPointEnsembleMeasure S M₃` vs truncated Gaussian**. -/
theorem hasHybridStrongLocalLaw_twoPoint_truncGauss {C₃ : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hC₃ : 0 ≤ C₃) (hγB0 : 0 < γ_B)
    (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) (hBlo : 0 < B_lo) (hBhi : 0 < B_hi)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (S M₃ : Matrix (Fin N) (Fin N) ℝ) (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N)
        {B κ E₁ E₂ η₁ δ₁ : ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (∀ i j, |M₃ i j| ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) →
        B_lo * (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B) ≤ B → B ≤ B_hi * (N : ℝ) ^ (-φ) →
        0 ≤ κ → κ ≤ 1 → |E₁ - 2| ≤ κ → |E₂ - 2| ≤ κ →
        (N : ℝ) ^ (-1 + ε) ≤ η₁ → η₁ ≤ 1 →
        (N : ℝ) ^ ζ * (√(2 * √(κ + η₁) / ((N : ℝ) * η₁)) +
          ((N : ℝ) * η₁)⁻¹ + B) ≤ δ₁ →
        HasHybridStrongLocalLaw
          (fun p : GoeUpTri N ↦ if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
            else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2))
          (fun p : GoeUpTri N ↦ truncGaussMeasure (S p.val.1 p.val.2) B)
          e E₁ E₂ η₁ δ₁ ((N : ℝ) ^ (-D)) := by
  obtain ⟨N₁, hN₁1, hH⟩ := hasHybridStrongLocalLaw_matching_truncGauss hc₁ hc₁₂ hc₃
    hγB0 hφ0 hφ1 hBlo hBhi hε0 hε1 hζ hD
  set C_sup : ℝ := C₃ / c₁ + √c₂
  obtain ⟨N₂, hN₂⟩ :=
    Filter.eventually_atTop.mp (eventually_rpow_neg_le_const (C := C_sup) hγB0 hBlo)
  refine ⟨max N₁ N₂, hN₁1.trans (le_max_left _ _), ?_⟩
  intro N hN S M₃ e B κ E₁ E₂ η₁ δ₁ h1 h2 h3 h4 h5 hM₃ hB_lo hB_hi
    hκ0 hκ1 hE₁ hE₂ hηlo hηhi hδ₁
  have hN1 : 1 ≤ N := hN₁1.trans ((le_max_left N₁ N₂).trans hN)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hCsup : C_sup / √(N : ℝ) ≤ B := by
    rw [sqrt_eq_rpow, div_eq_mul_inv, ← rpow_neg hNp.le, ← neg_div]
    exact (rpow_mul_le_of_neg hNp (hN₂ N ((le_max_right N₁ N₂).trans hN))
      (by ring : -γ_B + (-(1 : ℝ) / 2 + γ_B) = -(1 : ℝ) / 2)).trans hB_lo
  obtain ⟨_, hmean, hvar, hsupp⟩ :=
    twoPoint_coord_moments_and_support hN1 hc₁ hc₁₂ hC₃ ⟨h1, h2, h3, h4, h5⟩ hM₃
  exact hH ((le_max_left N₁ N₂).trans hN) S _ e h1 h2 h3 h4 h5 hB_lo hB_hi
    (fun p ↦ (hsupp p).mono fun t ht ↦ ht.trans hCsup) hmean hvar
    hκ0 hκ1 hE₁ hE₂ hηlo hηhi hδ₁
/-- **Hybrid Strong Local Law for `truncGaussMeasure (S ·) B` vs `diagAdjVariance`**. -/
theorem hasHybridStrongLocalLaw_truncGauss_diagAdj (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hγB0 : 0 < γ_B) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) (hBlo : 0 < B_lo)
    (hBhi : 0 < B_hi) (hε0 : 0 < ε) (hε1 : ε < 1) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (S : Matrix (Fin N) (Fin N) ℝ) (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N)
        {B κ E₁ E₂ η₁ δ₁ : ℝ},
        S.IsSymm → (∀ i, 0 ≤ S i i) → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        B_lo * (N : ℝ) ^ (-(1 : ℝ) / 2 + γ_B) ≤ B → B ≤ B_hi * (N : ℝ) ^ (-φ) →
        0 ≤ κ → κ ≤ 1 → |E₁ - 2| ≤ κ → |E₂ - 2| ≤ κ →
        (N : ℝ) ^ (-1 + ε) ≤ η₁ → η₁ ≤ 1 →
        (N : ℝ) ^ ζ * (√(2 * √(κ + η₁) / ((N : ℝ) * η₁)) +
          ((N : ℝ) * η₁)⁻¹ + B) ≤ δ₁ →
        HasHybridStrongLocalLaw
          (fun p : GoeUpTri N ↦ truncGaussMeasure (S p.val.1 p.val.2) B)
          (fun p : GoeUpTri N ↦ truncGaussMeasure (diagAdjVariance S c₂ c₃ p.val.1 p.val.2) B)
          e E₁ E₂ η₁ δ₁ ((N : ℝ) ^ (-D)) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂; set b_c : ℝ := 2 * c₃ + 4 * c₂
  obtain ⟨N₀, hN₀1, hP⟩ := hasHybridStrongLocalLaw_of_trunc_pert
    (d_c := 2 * c₃ + 3 * c₂) (b_c := b_c) (b_d := b_c) hc₁ hc₁₂ hc₃ (by positivity)
    (by dsimp only [b_c]; positivity) (by dsimp only [b_c]; linarith)
    hγB0 hφ0 hφ1 hBlo hBhi hε0 hε1 hζ hD
  refine ⟨N₀, hN₀1, ?_⟩
  intro N hN S e B κ E₁ E₂ η₁ δ₁ h1 h2 h3 h4 h5 hB_lo hB_hi
    hκ0 hκ1 hE₁ hE₂ hηlo hηhi hδ₁
  have hS : IsWignerVar S c₁ c₂ c₃ := ⟨h1, h2, h3, h4, h5⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (hN₀1.trans hN)
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB_lo
  have hb_pos : 0 < b_c / (N : ℝ) := div_pos (by dsimp only [b_c]; positivity) hNp
  have hS_le_b (i j : Fin N) : S i j ≤ b_c / (N : ℝ) :=
    (h5 i j).trans (div_le_div_of_nonneg_right (by dsimp only [b_c]; linarith) hNp.le)
  set S_adj := diagAdjVariance S c₂ c₃
  have hS_adj_b (i : Fin N) : 0 ≤ S_adj i i ∧ S_adj i i ≤ b_c / (N : ℝ) := by
    obtain ⟨hlo, hhi⟩ := abs_diagAdjVariance_sub_le hc₂ h3 i
    refine ⟨by linarith [h2 i, div_nonneg (mul_nonneg zero_le_two hc₂.le) hNp.le], ?_⟩
    have h1' := (abs_le.mp hhi).2; have h2' := h5 i i; dsimp only [b_c]
    linarith [show (2 * c₃ + 3 * c₂) / (N : ℝ) + c₂ / (N : ℝ) =
      (2 * c₃ + 4 * c₂) / (N : ℝ) by ring]
  refine hP hN S _ _ e hS hB_lo hB_hi (fun _ ↦ truncGaussMeasure_ae_abs_le hBpos.le)
    (fun _ ↦ truncGaussMeasure_ae_abs_le hBpos.le) (fun _ ↦ integral_id_truncGaussMeasure _ _)
    (fun _ ↦ integral_id_truncGaussMeasure _ _) (fun htail ↦ ⟨?_, ?_⟩)
    hκ0 hκ1 hE₁ hE₂ hηlo hηhi hδ₁
  · have htr (p : GoeUpTri N) := (truncGaussMeasure_moments hb_pos
      (hS.nonneg hc₁ _ _) (hS_le_b p.val.1 p.val.2) hBpos htail).1
    refine ⟨fun p _ ↦ htr p, fun i ↦ ⟨?_, ?_⟩⟩
    · have hd : 0 ≤ (2 * c₃ + 3 * c₂) / (N : ℝ) := div_nonneg (by positivity) hNp.le
      linarith [htr ⟨(i, i), le_rfl⟩]
    · linarith [(abs_le.mp (htr ⟨(i, i), le_rfl⟩)).2, hS_le_b i i]
  · refine ⟨fun p hp_ne ↦ ?_, fun i ↦ ?_⟩
    · dsimp only
      rw [show S_adj p.val.1 p.val.2 = S p.val.1 p.val.2 by
        dsimp only [S_adj]; rw [diagAdjVariance_def]; simp [hp_ne]]
      exact (truncGaussMeasure_moments hb_pos (hS.nonneg hc₁ _ _) (hS_le_b _ _) hBpos htail).1
    · have htr_A := (truncGaussMeasure_moments hb_pos (hS_adj_b i).1 (hS_adj_b i).2 hBpos htail).1
      have hadj := (abs_diagAdjVariance_sub_le hc₂ h3 i).2
      have htri := abs_add_le
        (∫ t, t ^ 2 ∂truncGaussMeasure (S_adj i i) B - S_adj i i) (S_adj i i - S i i)
      rw [sub_add_sub_cancel] at htri
      exact ⟨by linarith, by linarith [(abs_le.mp htr_A).2, (hS_adj_b i).2]⟩

end Part4HybridStrongLocalLaw
end ProbabilityTheory
end
