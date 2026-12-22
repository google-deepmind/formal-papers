/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.BernoulliDesign
public import PaperLib.Statistics.HighDimensional.WeightedLasso

import PaperLib.Probability.Concentration.HansonWright.Basic
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Additive Restricted Eigenvalues for Centered Rescaled Bernoulli Matrices

High-probability verification of the additive restricted eigenvalue condition
(`Matrix.HasAdditiveRestrictedEigenvalue`) for the centered, rescaled surrogate Bernoulli
sensing matrix `Matrix.surrogateBernoulliMatrix A q`, derived via sparse $1/4$-sphere nets,
quadratic sub-gamma concentration (`HansonWright.Basic`), and the deterministic RIP-to-additive-REC
bridge (`Matrix.IsRestrictedIsometry.hasAdditiveRestrictedEigenvalue_quarter`):

1. **Fixed unit-vector quadratic form concentration**:
   using `hasSubgaussianMGF_centered_rescaled_bernoulli` (variance proxy `(4 q (1 - q))⁻¹`) and
   `hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF` to control
   `‖surrogateBernoulliMatrix A q *ᵥ u‖₂² - 1` on any unit vector `u`.
2. **Additive REC with high probability**:
   `ProbabilityTheory.bernoulli_surrogateMatrix_additiveREC_tail` (explicit constants `c = 144`,
   `c' = 2`, rate `c'' = q²(1 - q)² / 512`), measurability via countable rational approximation
   (`ProbabilityTheory.bernoulli_surrogateMatrix_additiveREC_prob_gt`), and existential constant
   packaging (`ProbabilityTheory.exists_bernoulli_surrogateMatrix_additiveREC_constants`).
3. **Constructive nontrivial witnesses**:
   explicit `{0, 1}` matrices on `Fin 2 × Fin 2` verifying that the surrogate matrix satisfies
   `HasAdditiveRestrictedEigenvalue` on orthogonal columns and fails on collinear columns
   (`ProbabilityTheory.exists_surrogateBernoulliMatrix_non_vacuous_and_not`).

## Main declarations

* `ProbabilityTheory.bernoulli_surrogateMatrix_additiveREC_tail`,
  `ProbabilityTheory.bernoulli_surrogateMatrix_additiveREC_prob_gt`,
  `ProbabilityTheory.exists_bernoulli_surrogateMatrix_additiveREC_constants`.
* `ProbabilityTheory.exists_surrogateBernoulliMatrix_non_vacuous_and_not`.

## References

* Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade, *Performance Bounds for LASSO
  under Multiplicative Noise: Applications to Pooled RT-PCR Testing*, arXiv:2305.17429 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Additive Restricted Eigenvalue Condition for Centered Bernoulli Matrices -/

section AdditiveRECBernoulli

private lemma exists_superset_card_eq {J : Type*} [Fintype J]
    {S : Finset J} {k : ℕ} (hSk : S.card ≤ k) (hkJ : k ≤ Fintype.card J) :
    ∃ T : Finset J, S ⊆ T ∧ T.card = k := by
  classical
  have hcompl : k - S.card ≤ Sᶜ.card := by
    rw [Finset.card_compl]; omega
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hcompl
  refine ⟨S ∪ U, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun j hjS hjU ↦
    (Finset.mem_compl.mp (hU_sub hjU)) hjS
  rw [Finset.card_union_of_disjoint hdisj, hU_card]
  omega

private lemma abs_bilin_euclidean_le_of_quad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (B : E → E → ℝ) (hB_symm : ∀ x y, B x y = B y x)
    (hB_add_l : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_smul_l : ∀ c x y, B (c • x) y = c * B x y)
    {M : ℝ} {x y : E}
    (hquad : ∀ c₁ c₂ : ℝ, |B (c₁ • x + c₂ • y) (c₁ • x + c₂ • y)| ≤ M * ‖c₁ • x + c₂ • y‖ ^ 2) :
    |B x y| ≤ M * ‖x‖ * ‖y‖ := by
  have hB_zero_l : ∀ z, B 0 z = 0 := fun z ↦ by simpa using hB_smul_l 0 0 z
  have hB_add_r : ∀ w z₁ z₂, B w (z₁ + z₂) = B w z₁ + B w z₂ := fun w z₁ z₂ ↦ by
    rw [hB_symm, hB_add_l, hB_symm z₁, hB_symm z₂]
  have hB_smul_r : ∀ c w z, B w (c • z) = c * B w z := fun c w z ↦ by
    rw [hB_symm, hB_smul_l, hB_symm]
  by_cases hx : x = 0; · subst hx; simp [hB_zero_l]
  by_cases hy : y = 0; · subst hy; rw [hB_symm, hB_zero_l]; simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set a : ℝ := Real.sqrt (‖y‖ / ‖x‖)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hyn hxn)
  have hpol : 4 * B x y =
      B (a • x + a⁻¹ • y) (a • x + a⁻¹ • y) - B (a • x + (-a⁻¹) • y) (a • x + (-a⁻¹) • y) := by
    simp only [hB_add_l, hB_add_r, hB_smul_l, hB_smul_r, hB_symm y x]
    have ha_mul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
    have h1 : a * (a⁻¹ * B x y) = B x y := by rw [← mul_assoc, ha_mul, one_mul]
    have h2 : a⁻¹ * (a * B x y) = B x y := by rw [← mul_assoc, mul_comm a⁻¹, ha_mul, one_mul]
    linarith
  have hpar : ‖a • x + a⁻¹ • y‖ ^ 2 + ‖a • x + (-a⁻¹) • y‖ ^ 2 = 4 * ‖x‖ * ‖y‖ := by
    rw [show a • x + (-a⁻¹) • y = a • x - a⁻¹ • y by rw [neg_smul, sub_eq_add_neg],
      parallelogram_law_with_norm ℝ (a • x) (a⁻¹ • y), norm_smul, norm_smul,
      Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hyn.le hxn.le)]
    field_simp [hxn.ne', hyn.ne']; ring
  have h4 : 4 * |B x y| ≤ 4 * (M * ‖x‖ * ‖y‖) := calc
    4 * |B x y| = |4 * B x y| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ |B (a • x + a⁻¹ • y) (a • x + a⁻¹ • y)| +
          |B (a • x + (-a⁻¹) • y) (a • x + (-a⁻¹) • y)| := by rw [hpol]; exact abs_sub _ _
    _ ≤ M * ‖a • x + a⁻¹ • y‖ ^ 2 + M * ‖a • x + (-a⁻¹) • y‖ ^ 2 :=
          add_le_add (hquad a a⁻¹) (hquad a (-a⁻¹))
    _ = 4 * (M * ‖x‖ * ‖y‖) := by rw [← mul_add, hpar]; ring
  linarith

private lemma unit_sphere_quad_le_of_quarter_cover {m T : Type*} [Fintype m] [Fintype T]
    (M : Matrix m T ℝ) {N : Finset (EuclideanSpace ℝ T)}
    (hN_sub : (N : Set (EuclideanSpace ℝ T)) ⊆ sphere 0 1)
    (hN_cov : IsCover (1 / 4 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ T) 1) N)
    (hnet : ∀ u ∈ N, |PaperLib.Matrix.vecL2NormSq (M *ᵥ u.ofLp) - 1| ≤ 3 / 8)
    (x : EuclideanSpace ℝ T) (hx : ‖x‖ = 1) :
    |PaperLib.Matrix.vecL2NormSq (M *ᵥ x.ofLp) - 1| ≤ 3 / 4 := by
  let B : EuclideanSpace ℝ T → EuclideanSpace ℝ T → ℝ := fun u v ↦
    dotProduct (M *ᵥ u.ofLp) (M *ᵥ v.ofLp) - dotProduct u.ofLp v.ofLp
  let Q : EuclideanSpace ℝ T → ℝ := fun u ↦ B u u
  have hQ_unit : ∀ u : EuclideanSpace ℝ T, ‖u‖ = 1 →
      Q u = PaperLib.Matrix.vecL2NormSq (M *ᵥ u.ofLp) - 1 := fun u hu ↦ by
    have hu_sq : dotProduct u.ofLp u.ofLp = 1 := by
      rw [← PaperLib.Matrix.vecL2NormSq_eq_dotProduct, PaperLib.Matrix.vecL2NormSq_def,
        show ∑ j : T, u.ofLp j ^ 2 = ‖u‖ ^ 2 by
          simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq u).symm, hu, one_pow]
    dsimp only [Q, B]
    rw [← PaperLib.Matrix.vecL2NormSq_eq_dotProduct, hu_sq]
  have hB_symm : ∀ u v, B u v = B v u := fun u v ↦ by simp only [B, dotProduct_comm]
  have hB_add_l : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v := fun u₁ u₂ v ↦ by
    dsimp only [B]
    rw [show (u₁ + u₂).ofLp = u₁.ofLp + u₂.ofLp from rfl, Matrix.mulVec_add, add_dotProduct,
      add_dotProduct]
    ring
  have hB_smul_l : ∀ c u v, B (c • u) v = c * B u v := fun c u v ↦ by
    dsimp only [B]
    have h1 : M *ᵥ (c • u.ofLp) = c • (M *ᵥ u.ofLp) := by
      ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    change dotProduct (M *ᵥ (c • u.ofLp)) (M *ᵥ v.ofLp) - dotProduct (c • u.ofLp) v.ofLp = _
    rw [h1, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  let F : ℝ := ∑ i : m, ∑ j : T, M i j ^ 2
  have hQ_bdd : BddAbove ((fun u ↦ |Q u|) '' sphere (0 : EuclideanSpace ℝ T) 1) := by
    refine ⟨F + 1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hu
    dsimp only; rw [hQ_unit u hu]
    have hMu : PaperLib.Matrix.vecL2NormSq (M *ᵥ u.ofLp) ≤ F := by
      rw [PaperLib.Matrix.vecL2NormSq_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc (M *ᵥ u.ofLp) i ^ 2
          = dotProduct (M i) u.ofLp ^ 2 := rfl
        _ ≤ (Matrix.vecL2Norm (M i) * Matrix.vecL2Norm u.ofLp) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (Matrix.abs_dotProduct_le_vecL2Norm_mul _ _) 2
        _ = (∑ j : T, M i j ^ 2) * (∑ j : T, u.ofLp j ^ 2) := by
            rw [mul_pow, Matrix.sq_vecL2Norm, Matrix.sq_vecL2Norm,
              PaperLib.Matrix.vecL2NormSq_def, PaperLib.Matrix.vecL2NormSq_def]
        _ = ∑ j : T, M i j ^ 2 := by
            have husq : ∑ j : T, u.ofLp j ^ 2 = 1 := by
              simpa [Real.norm_eq_abs, sq_abs, hu] using (EuclideanSpace.norm_sq_eq u).symm
            rw [husq, mul_one]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (PaperLib.Matrix.vecL2NormSq_nonneg _), abs_one]
      linarith)
  set S_img : Set ℝ := (fun u ↦ |Q u|) '' sphere (0 : EuclideanSpace ℝ T) 1
  set Msup : ℝ := sSup S_img
  have hMsup_nn : 0 ≤ Msup := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hQ_le : ∀ u : EuclideanSpace ℝ T, |Q u| ≤ Msup * ‖u‖ ^ 2 := fun u ↦ by
    by_cases hu0 : u = 0
    · subst hu0; simp [Q, B]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let z : EuclideanSpace ℝ T := ‖u‖⁻¹ • u
      have hzn : ‖z‖ = 1 := by simp [z, norm_smul, inv_mul_cancel₀ hun.ne']
      have hQu : Q u = ‖u‖ ^ 2 * Q z := by
        conv_lhs => rw [show u = ‖u‖ • z by simp [z, smul_smul, mul_inv_cancel₀ hun.ne']]
        change B (‖u‖ • z) (‖u‖ • z) = ‖u‖ ^ 2 * B z z
        rw [hB_smul_l, hB_symm z (‖u‖ • z), hB_smul_l, hB_symm z z, sq, mul_assoc]
      rw [hQu, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (le_csSup hQ_bdd ⟨z, mem_sphere_zero_iff_norm.mpr hzn, rfl⟩) (sq_nonneg _)
  have hMsup_le : Msup ≤ 3 / 4 := by
    have hSne : S_img.Nonempty := ⟨|Q x|, x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩
    have hhalf : Msup ≤ 3 / 8 + (1 / 2) * Msup := csSup_le hSne <| by
      rintro _ ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      obtain ⟨v, hvN, huv⟩ := hN_cov.exists_norm_sub_le hu
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub hvN)
      have hdiff : Q u - Q v = B (u - v) (u + v) := by
        change B u u - B v v = B (u - v) (u + v)
        rw [show u - v = u + (-1 : ℝ) • v by rw [neg_one_smul, sub_eq_add_neg],
          hB_add_l, hB_smul_l, hB_symm u (u + v), hB_symm v (u + v),
          hB_add_l, hB_add_l, hB_symm v u]; ring
      have hbilin : |B (u - v) (u + v)| ≤ Msup * ‖u - v‖ * ‖u + v‖ :=
        abs_bilin_euclidean_le_of_quad_le B hB_symm hB_add_l hB_smul_l fun c₁ c₂ ↦ hQ_le _
      have hnorm_diff : ‖u - v‖ ≤ 1 / 4 := by simpa using huv
      have hnorm_sum : ‖u + v‖ ≤ 2 := (norm_add_le u v).trans (by rw [hu1, hv1]; norm_num)
      have hqv : |Q v| ≤ 3 / 8 := by rw [hQ_unit v hv1]; exact hnet v hvN
      have htri : |Q u| - |Q v| ≤ |Q u - Q v| := abs_sub_abs_le_abs_sub (Q u) (Q v)
      have hprod : |Q u - Q v| ≤ (1 / 2) * Msup := by
        rw [hdiff]
        linarith [mul_le_mul (mul_le_mul_of_nonneg_left hnorm_diff hMsup_nn)
          hnorm_sum (norm_nonneg _) (by positivity)]
      linarith
    linarith
  rw [← hQ_unit x hx]
  exact (le_csSup hQ_bdd ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩).trans hMsup_le

private lemma log_nine_lt_four_log_two : Real.log 9 < 4 * Real.log 2 := by
  have h := Real.log_lt_log (by norm_num) (by norm_num : (9 : ℝ) < (2 : ℝ) ^ (4 : ℕ))
  rwa [Real.log_pow, Nat.cast_ofNat] at h

private lemma bernoulli_fixed_unit_vector_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) (hm : 1 ≤ Fintype.card m)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (u : J → ℝ) (hu : PaperLib.Matrix.vecL2NormSq u = 1) {t : ℝ} (ht : 0 ≤ t) :
    let Kq : ℝ := (4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹
    μ.real {ω | 16 * Real.sqrt 2 * Kq * Real.sqrt (t / (Fintype.card m : ℝ)) +
          4 * Kq * (t / (Fintype.card m : ℝ)) <
        |PaperLib.Matrix.vecL2NormSq
            (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ u) - 1|} ≤
      2 * Real.exp (-t) := by
  classical
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let n : ℝ := (Fintype.card m : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hm
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hvar_pos : 0 < (q : ℝ) * (1 - (q : ℝ)) := mul_pos hq0 hq1'
  let s : ℝ := Real.sqrt ((q : ℝ) * (1 - (q : ℝ)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvar_pos
  let Kq_nn : ℝ≥0 := ⟨(4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹, inv_nonneg.mpr (by positivity)⟩
  let ζ : m → J → Ω → ℝ := fun i j ω ↦ (A i j ω - (q : ℝ)) / s
  have hζ_prop : ∀ i j,
      ∫ ω, ζ i j ω ∂μ = 0 ∧ ∫ ω, ζ i j ω ^ 2 ∂μ = 1 ∧
        HasSubgaussianMGF (ζ i j) Kq_nn μ := fun i j ↦
    hasSubgaussianMGF_centered_rescaled_bernoulli hq0 hq1 (hA_law i j)
  let X : m → Ω → ℝ := fun i ω ↦ ∑ j : J, u j * ζ i j ω
  have hX_sg : ∀ i : m, HasSubgaussianMGF (X i) Kq_nn μ := fun i ↦ by
    have hrow : iIndepFun (fun j ω ↦ u j * ζ i j ω) μ :=
      (hA_indep.precomp fun _ _ h ↦ (Prod.mk.inj h).2).comp
        (fun j x ↦ u j * ((x - (q : ℝ)) / s))
        fun _ ↦ measurable_const.mul ((measurable_id.sub measurable_const).div_const s)
    let u_sq : J → ℝ≥0 := fun j ↦ ⟨u j ^ 2, sq_nonneg _⟩
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hrow (s := Finset.univ)
      (c := fun j ↦ u_sq j * Kq_nn)
      fun j _ ↦ (hζ_prop i j).2.2.const_mul (u j)
    have hsum_eq : (∑ j : J, u_sq j * Kq_nn) = Kq_nn := by
      rw [← Finset.sum_mul]
      conv_rhs => rw [← one_mul Kq_nn]
      congr 1
      rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
      change (∑ j : J, u j ^ 2) = 1
      simpa [PaperLib.Matrix.vecL2NormSq_def] using hu
    rwa [hsum_eq] at hsum
  have hX_sq_mean : ∀ i : m, ∫ ω, X i ω ^ 2 ∂μ = 1 := fun i ↦ by
    have hrow : iIndepFun (fun j ω ↦ ζ i j ω) μ :=
      (hA_indep.precomp fun _ _ h ↦ (Prod.mk.inj h).2).comp
        (fun _ x ↦ (x - (q : ℝ)) / s)
        fun _ ↦ (measurable_id.sub measurable_const).div_const s
    have hζ_int : ∀ j, Integrable (ζ i j) μ := fun j ↦
      ((hζ_prop i j).2.2.memLp 1).integrable le_rfl
    have hζ_sq_int : ∀ j, Integrable (fun ω ↦ ζ i j ω ^ 2) μ := fun j ↦
      ((hζ_prop i j).2.2.memLp 2).integrable_sq
    have hquad := integral_quadForm_eq_sum_diag (Matrix.of fun k l : J ↦ u k * u l)
      hrow hζ_int hζ_sq_int fun j ↦ (hζ_prop i j).1
    have hquad_eq : ∀ ω, quadForm (Matrix.of fun k l : J ↦ u k * u l) (fun j ↦ ζ i j) ω =
        X i ω ^ 2 := fun ω ↦ by
      simp only [quadForm_def, Matrix.of_apply, X, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hquad_eq] at hquad
    rw [hquad]
    simp_rw [Matrix.of_apply, fun j ↦ (hζ_prop i j).2.1, mul_one, ← sq]
    simpa only [PaperLib.Matrix.vecL2NormSq_def] using hu
  have hrow_indep : iIndepFun (fun i ω j ↦ A i j ω) μ :=
    iIndepFun_row_of_entrywise hA_indep fun i j ↦ (hA_law i j).aemeasurable
  have hY_meas :
      Measurable (fun v : J → ℝ ↦ (∑ j : J, u j * ((v j - (q : ℝ)) / s)) ^ 2 - 1) := by
    fun_prop
  have hY_indep : iIndepFun (fun i ω ↦ X i ω ^ 2 - 1) μ :=
    hrow_indep.comp (fun _ v ↦ (∑ j : J, u j * ((v j - (q : ℝ)) / s)) ^ 2 - 1) fun _ ↦ hY_meas
  have hY_sg : ∀ i : m,
      HasTwoSidedSubGammaMGF (fun ω ↦ X i ω ^ 2 - 1) (256 * Kq_nn ^ 2) (4 * Kq_nn) μ :=
    fun i ↦ by
      simpa only [hX_sq_mean i] using
        hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF (hX_sg i)
  have hsum_sg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hY_indep (s := Finset.univ)
    (v := fun _ ↦ 256 * Kq_nn ^ 2) (c := fun _ ↦ 4 * Kq_nn) fun i _ ↦ hY_sg i
  have hmono : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i : m, (X i ω ^ 2 - 1))
      ((Fintype.card m : ℝ≥0) * (256 * Kq_nn ^ 2)) (4 * Kq_nn) μ := by
    refine hsum_sg.mono ?_ (Finset.sup_le fun _ _ ↦ le_rfl)
    simp [Finset.sum_const, nsmul_eq_mul]
  have htail := hmono.measureReal_abs_gt_quantile_le ht
  have hnorm_eq : ∀ ω,
      PaperLib.Matrix.vecL2NormSq
          (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ u) - 1 =
        n⁻¹ * ∑ i : m, (X i ω ^ 2 - 1) := fun ω ↦ by
    have hrow_eq : ∀ i : m,
        (Matrix.surrogateBernoulliMatrix (Matrix.of fun r j ↦ A r j ω) q *ᵥ u) i =
          (Real.sqrt n)⁻¹ * X i ω := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.surrogateBernoulliMatrix_apply, Matrix.of_apply,
        X, ζ, s]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (n : ℝ) * (q : ℝ) * (1 - (q : ℝ)) = n * ((q : ℝ) * (1 - (q : ℝ))) by ring,
        Real.sqrt_mul hn_pos.le]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hs_pos.ne']
    rw [PaperLib.Matrix.vecL2NormSq_def]
    simp_rw [hrow_eq, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      mul_one, show n⁻¹ * (Fintype.card m : ℝ) = 1 from inv_mul_cancel₀ hn_pos.ne']
  have hset :
      {ω | 16 * Real.sqrt 2 * (4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹ *
          Real.sqrt (t / (Fintype.card m : ℝ)) +
          4 * (4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹ * (t / (Fintype.card m : ℝ)) <
        |PaperLib.Matrix.vecL2NormSq
            (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ u) - 1|} =
      {ω | Real.sqrt (2 * (((Fintype.card m : ℝ≥0) * (256 * Kq_nn ^ 2) : ℝ≥0) : ℝ) * t) +
        ((4 * Kq_nn : ℝ≥0) : ℝ) * t < |∑ i : m, (X i ω ^ 2 - 1)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hnorm_eq ω, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div, lt_div_iff₀ hn_pos]
    push_cast
    have hsqrt_scale : Real.sqrt (t / n) * n = Real.sqrt (n * t) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']
    have hsqrt_lhs :
        Real.sqrt (2 * (n * (256 * (Kq_nn : ℝ) ^ 2)) * t) =
          16 * Real.sqrt 2 * (Kq_nn : ℝ) * Real.sqrt (n * t) := by
      rw [show 2 * (n * (256 * (Kq_nn : ℝ) ^ 2)) * t =
          (16 * (Kq_nn : ℝ)) ^ 2 * (2 * (n * t)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by norm_num)]
      ring
    change (16 * Real.sqrt 2 * (Kq_nn : ℝ) * Real.sqrt (t / n) +
        4 * (Kq_nn : ℝ) * (t / n)) * n < _ ↔ _
    rw [add_mul, mul_assoc (16 * Real.sqrt 2 * (Kq_nn : ℝ)), hsqrt_scale, hsqrt_lhs,
      mul_assoc (4 * (Kq_nn : ℝ)), div_mul_cancel₀ t hn_pos.ne']
  dsimp only
  rwa [hset]

private lemma bernoulli_additiveREC_thresh_le {qprod n : ℝ} (hq_pos : 0 < qprod)
    (hq_le : qprod ≤ 1 / 4) (hn_pos : 0 < n) :
    let Kq : ℝ := (4 * qprod)⁻¹
    let t : ℝ := qprod ^ 2 * n / 256
    16 * Real.sqrt 2 * Kq * Real.sqrt (t / n) + 4 * Kq * (t / n) ≤ 3 / 8 := by
  intro Kq t
  have hKq_ge : 1 ≤ Kq := by
    dsimp [Kq]; exact one_le_inv_iff₀.mpr ⟨by positivity, by linarith⟩
  have htn : t / n = (4096 * Kq ^ 2)⁻¹ := by
    dsimp [t, Kq]; field_simp [hn_pos.ne', hq_pos.ne']; ring
  have hsqrt_tn : Real.sqrt (t / n) = (64 * Kq)⁻¹ := by
    rw [htn, Real.sqrt_inv, show (4096 : ℝ) * Kq ^ 2 = (64 * Kq) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt_tn, htn]
  have h1 : 16 * Real.sqrt 2 * Kq * (64 * Kq)⁻¹ = Real.sqrt 2 / 4 := by
    field_simp [hq_pos.ne', (zero_lt_one.trans_le hKq_ge).ne']; ring
  have h2 : 4 * Kq * (4096 * Kq ^ 2)⁻¹ ≤ (1 / 1024 : ℝ) := by
    have hKq2 : (4 * Kq) * (4096 * Kq ^ 2)⁻¹ = (1024 * Kq)⁻¹ := by
      field_simp [(zero_lt_one.trans_le hKq_ge).ne']; ring
    rw [hKq2, show (1024 * Kq)⁻¹ = 1 * (1024 * Kq)⁻¹ by ring, mul_inv_le_iff₀ (by positivity)]
    linarith
  have hsqrt2 : Real.sqrt 2 < 383 / 256 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma bernoulli_additiveREC_card_le_one {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) (hm : 1 ≤ Fintype.card m) (hJ : Fintype.card J ≤ 1)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) :
    μ.real {ω | ¬ (Matrix.surrogateBernoulliMatrix
        (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue
          (144 / ((q : ℝ) * (1 - (q : ℝ))) *
            Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))) (1 / 4)} ≤
      2 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) := by
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let n : ℝ := (Fintype.card m : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hm
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  let qprod : ℝ := (q : ℝ) * (1 - (q : ℝ))
  have hvar_pos : 0 < qprod := mul_pos hq0 hq1'
  have hqprod_le : qprod ≤ 1 / 4 := by dsimp [qprod]; nlinarith [sq_nonneg ((q : ℝ) - 1 / 2)]
  let κ₁ : ℝ := 144 / qprod * Real.sqrt (Real.log (Fintype.card J : ℝ) / n)
  let t : ℝ := qprod ^ 2 * n / 256
  have ht_pos : 0 < t := by dsimp [t]; positivity
  rcases Nat.eq_zero_or_pos (Fintype.card J) with hJ0 | hJpos
  · have hEmp : IsEmpty J := Fintype.card_eq_zero_iff.mp hJ0
    have hsub : {ω | ¬ (Matrix.surrogateBernoulliMatrix
        (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue κ₁ (1 / 4)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not,
        Matrix.hasAdditiveRestrictedEigenvalue_iff]
      intro x
      have hx0 : x = 0 := funext fun j ↦ hEmp.elim j
      simp [hx0]
    rw [hsub, measureReal_empty]
    positivity
  · have hJ_eq1 : Fintype.card J = 1 := le_antisymm hJ hJpos
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hJpos
    have : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp hJ
    have hκ1 : κ₁ = 0 := by simp [κ₁, hJ_eq1]
    let e₀ : J → ℝ := fun _ ↦ 1
    have he₀ : PaperLib.Matrix.vecL2NormSq e₀ = 1 := by
      simp [PaperLib.Matrix.vecL2NormSq_def, e₀, hJ_eq1]
    let bad : Set Ω := {ω | 3 / 8 < |PaperLib.Matrix.vecL2NormSq
      (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ e₀) - 1|}
    have hsub : {ω | ¬ (Matrix.surrogateBernoulliMatrix
        (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue κ₁ (1 / 4)} ⊆ bad := by
      intro ω hω
      by_contra hnot
      simp only [bad, Set.mem_ofPred_eq, not_lt] at hnot
      apply hω
      rw [hκ1, Matrix.hasAdditiveRestrictedEigenvalue_iff]
      intro x
      have hx_eq : x = (x j₀) • e₀ := funext fun j ↦ by
        rw [Subsingleton.elim j j₀]; simp [e₀]
      have hsq_low : (1 / 16 : ℝ) * PaperLib.Matrix.vecL2NormSq x ≤
          PaperLib.Matrix.vecL2NormSq
            (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ x) := by
        have hlow_e₀ : 1 / 2 ≤ PaperLib.Matrix.vecL2NormSq
            (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ e₀) := by
          linarith [(abs_sub_le_iff.mp hnot).2]
        have hmul_scale :
            Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ x =
              x j₀ • (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ e₀) := by
          conv_lhs => rw [hx_eq]
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hmul_scale, PaperLib.Matrix.vecL2NormSq_smul,
          show PaperLib.Matrix.vecL2NormSq x = x j₀ ^ 2 by
            conv_lhs => rw [hx_eq]
            rw [PaperLib.Matrix.vecL2NormSq_smul, he₀, mul_one]]
        nlinarith [sq_nonneg (x j₀)]
      have hlow2 : (1 / 4 : ℝ) * Matrix.vecL2Norm x ≤ Matrix.vecL2Norm
          (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ x) := by
        rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def,
          show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
            rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
          ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt hsq_low
      linarith
    have hthresh := bernoulli_additiveREC_thresh_le hvar_pos hqprod_le hn_pos
    have hthresh' :
        16 * Real.sqrt 2 * (4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹ *
            Real.sqrt (t / (Fintype.card m : ℝ)) +
          4 * (4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹ * (t / (Fintype.card m : ℝ)) ≤ 3 / 8 := by
      dsimp only at hthresh
      rwa [show 4 * qprod = 4 * (q : ℝ) * (1 - (q : ℝ)) by dsimp [qprod]; ring] at hthresh
    have htail_e0 := bernoulli_fixed_unit_vector_tail hq0 hq1 hm hA_indep hA_law e₀ he₀ ht_pos.le
    have hbad_le : μ.real bad ≤ 2 * Real.exp (-t) := by
      refine (measureReal_mono ?_).trans htail_e0
      intro ω hω; exact hthresh'.trans_lt hω
    have hexp_le : 2 * Real.exp (-t) ≤ 2 * Real.exp (-(qprod ^ 2 / 512) * n) := by
      gcongr; dsimp [t]; linarith [show 0 ≤ qprod ^ 2 * n by positivity]
    refine (measureReal_mono hsub).trans (hbad_le.trans ?_)
    convert hexp_le using 3
    dsimp [qprod, n]; ring

private lemma bernoulli_additiveREC_rip_of_net {m J : Type*} [Fintype m] [Fintype J]
    [DecidableEq J] (Mω : Matrix m J ℝ) {k : ℕ} (hkJ : k ≤ Fintype.card J)
    (chooseNet : ∀ T : Finset J, Finset (EuclideanSpace ℝ T))
    (hNet_sub : ∀ T : Finset J, (chooseNet T : Set (EuclideanSpace ℝ T)) ⊆ sphere 0 1)
    (hNet_cov : ∀ T : Finset J,
      IsCover (1 / 4 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ T) 1) (chooseNet T))
    (hgood : ∀ T ∈ (Finset.univ : Finset J).powersetCard k, ∀ u ∈ chooseNet T,
      |PaperLib.Matrix.vecL2NormSq (Mω *ᵥ fun j : J ↦ if hj : j ∈ T then u.ofLp ⟨j, hj⟩ else 0) -
        1| ≤
        3 / 8) :
    Mω.IsRestrictedIsometry k (3 / 4) := by
  let embedVec : ∀ T : Finset J, EuclideanSpace ℝ T → J → ℝ := fun T u j ↦
    if hj : j ∈ T then u.ofLp ⟨j, hj⟩ else 0
  rw [Matrix.isRestrictedIsometry_iff]
  refine ⟨by norm_num, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  rcases hv with ⟨S, hScard, hSsupp⟩
  obtain ⟨T, hST, hTcard⟩ := exists_superset_card_eq hScard hkJ
  have hTsupp : ∀ j ∉ T, v j = 0 := fun j hjT ↦ hSsupp j fun hjS ↦ hjT (hST hjS)
  have hTmem : T ∈ (Finset.univ : Finset J).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
  let M_T : Matrix m T ℝ := Matrix.of fun i j ↦ Mω i j.val
  let v_T : EuclideanSpace ℝ T := WithLp.toLp 2 fun j : T ↦ v j.val
  have hvT_sq : ‖v_T‖ ^ 2 = PaperLib.Matrix.vecL2NormSq v := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, PaperLib.Matrix.vecL2NormSq_def]
    rw [← Finset.sum_add_sum_compl T]
    have hcomp : ∑ j ∈ Tᶜ, v j ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [hTsupp j (Finset.mem_compl.mp hj)]; norm_num
    rw [hcomp, add_zero, ← Finset.sum_attach T fun j ↦ v j ^ 2]
    exact (Finset.sum_congr rfl fun j _ ↦ rfl).symm
  have hvT_pos : 0 < ‖v_T‖ := by
    rw [norm_pos_iff]
    intro hz
    apply hv0
    ext j
    by_cases hj : j ∈ T
    · simpa [v_T] using congrArg (fun z : EuclideanSpace ℝ T ↦ z.ofLp ⟨j, hj⟩) hz
    · exact hTsupp j hj
  let x_T : EuclideanSpace ℝ T := ‖v_T‖⁻¹ • v_T
  have hxT_norm : ‖x_T‖ = 1 := by simp [x_T, norm_smul, inv_mul_cancel₀ hvT_pos.ne']
  have hnet_T : ∀ u ∈ chooseNet T, |PaperLib.Matrix.vecL2NormSq (M_T *ᵥ u.ofLp) - 1| ≤ 3 / 8 :=
    fun u hu ↦ by
      have h := hgood T hTmem u hu
      have hmul_eq : M_T *ᵥ u.ofLp = Mω *ᵥ embedVec T u := by
        ext i
        simp only [Matrix.mulVec, dotProduct, M_T, Matrix.of_apply, embedVec]
        rw [← Finset.sum_add_sum_compl T]
        have hcomp : ∑ j ∈ Tᶜ, Mω i j * (if hj : j ∈ T then u.ofLp ⟨j, hj⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_compl.mp hj]
        rw [hcomp, add_zero, ← Finset.sum_attach T fun j ↦
          Mω i j * (if hj : j ∈ T then u.ofLp ⟨j, hj⟩ else 0)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      simpa [hmul_eq, embedVec] using h
  have hx_quad := unit_sphere_quad_le_of_quarter_cover M_T (hNet_sub T) (hNet_cov T)
    hnet_T x_T hxT_norm
  have hM_mul : Mω *ᵥ v = ‖v_T‖ • (M_T *ᵥ x_T.ofLp) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, M_T, Matrix.of_apply,
      x_T, PiLp.smul_apply, Finset.mul_sum]
    rw [← Finset.sum_add_sum_compl T]
    have hcomp : ∑ j ∈ Tᶜ, Mω i j * v j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [hTsupp j (Finset.mem_compl.mp hj)]; norm_num
    rw [hcomp, add_zero, ← Finset.sum_attach T fun j ↦ Mω i j * v j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinj : ‖v_T‖ * (‖v_T‖⁻¹ * v j.val) = v j.val := by
      rw [← mul_assoc, mul_inv_cancel₀ hvT_pos.ne', one_mul]
    simpa [v_T] using by
      calc Mω i j.val * v j.val = Mω i j.val * (‖v_T‖ * (‖v_T‖⁻¹ * v j.val)) := by rw [hinj]
        _ = ‖v_T‖ * (Mω i j.val * (‖v_T‖⁻¹ * v j.val)) := by ring
  rw [hM_mul, PaperLib.Matrix.vecL2NormSq_smul, hvT_sq]
  rcases abs_sub_le_iff.mp hx_quad with ⟨hupp, hlow⟩
  constructor
  · nlinarith [hlow, PaperLib.Matrix.vecL2NormSq_nonneg v]
  · nlinarith [hupp, PaperLib.Matrix.vecL2NormSq_nonneg v]

private lemma bernoulli_additiveREC_kappa1_ge {qprod n : ℝ} {p : ℕ} (hq_pos : 0 < qprod)
    (hn_pos : 0 < n) (hp2 : 2 ≤ p)
    (hs0 : Nat.floor (qprod ^ 2 * n / 256 / (10 * Real.log (p : ℝ))) = 0) :
    1 / 4 ≤ 144 / qprod * Real.sqrt (Real.log (p : ℝ) / n) := by
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hlt1 : qprod ^ 2 * n / 256 / (10 * Real.log (p : ℝ)) < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have h1 : 1 ≤ Nat.floor (qprod ^ 2 * n / 256 / (10 * Real.log (p : ℝ))) := Nat.floor_pos.mpr hge
    omega
  have hprod_lt : qprod ^ 2 * n < 2560 * Real.log (p : ℝ) := by
    rw [div_lt_one (by positivity)] at hlt1; linarith
  have h1_lt : (1 : ℝ) < (2560 / qprod ^ 2) * (Real.log (p : ℝ) / n) := by
    rw [← mul_div_mul_comm, lt_div_iff₀ (by positivity)]; linarith
  have hsqrt_gt : 1 < Real.sqrt (2560 / qprod ^ 2 * (Real.log (p : ℝ) / n)) :=
    (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one h1_lt)
  have hsqrt_eq : Real.sqrt (2560 / qprod ^ 2 * (Real.log (p : ℝ) / n)) =
      Real.sqrt 2560 / qprod * Real.sqrt (Real.log (p : ℝ) / n) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_sq hq_pos.le]
  have hs2560 : Real.sqrt 2560 ≤ 144 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
  have hκ₁_gt : 1 < 144 / qprod * Real.sqrt (Real.log (p : ℝ) / n) := by
    calc (1 : ℝ)
        < Real.sqrt 2560 / qprod * Real.sqrt (Real.log (p : ℝ) / n) := hsqrt_eq ▸ hsqrt_gt
      _ ≤ 144 / qprod * Real.sqrt (Real.log (p : ℝ) / n) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs2560 hq_pos.le)
            (Real.sqrt_nonneg _)
  linarith

private lemma bernoulli_additiveREC_kappa1_le {qprod n : ℝ} {p s_nat : ℕ} (hq_pos : 0 < qprod)
    (hn_pos : 0 < n) (hp2 : 2 ≤ p) (hs_pos : 1 ≤ s_nat)
    (hs_eq : s_nat = Nat.floor (qprod ^ 2 * n / 256 / (10 * Real.log (p : ℝ)))) :
    2 / Real.sqrt s_nat ≤ 144 / qprod * Real.sqrt (Real.log (p : ℝ) / n) := by
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  let t : ℝ := qprod ^ 2 * n / 256
  have hs_ge : t / (10 * Real.log (p : ℝ)) < (s_nat : ℝ) + 1 := by
    rw [hs_eq]; exact Nat.lt_floor_add_one _
  have hs_half : t / (20 * Real.log (p : ℝ)) ≤ s_nat := by
    have h1 : ((s_nat : ℝ) + 1) / 2 ≤ s_nat := by
      have : (1 : ℝ) ≤ s_nat := Nat.one_le_cast.mpr hs_pos
      linarith
    have hdiv : t / (20 * Real.log (p : ℝ)) = (t / (10 * Real.log (p : ℝ))) / 2 := by ring
    linarith
  have hsqrt_le : 2 / Real.sqrt s_nat ≤
      2 / Real.sqrt (qprod ^ 2 * n / (5120 * Real.log (p : ℝ))) := by
    refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) ?_
    refine Real.sqrt_le_sqrt ?_
    calc qprod ^ 2 * n / (5120 * Real.log (p : ℝ))
        = t / (20 * Real.log (p : ℝ)) := by dsimp [t]; ring
      _ ≤ s_nat := hs_half
  have hrhs_eq :
      2 / Real.sqrt (qprod ^ 2 * n / (5120 * Real.log (p : ℝ))) =
        Real.sqrt 20480 / qprod * Real.sqrt (Real.log (p : ℝ) / n) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq_pos.le,
      Real.sqrt_mul (by norm_num), Real.sqrt_div hlogp_pos.le, div_div_eq_mul_div]
    have h20480 : (2 : ℝ) * Real.sqrt 5120 = Real.sqrt 20480 := by
      rw [show (20480 : ℝ) = 2 ^ 2 * 5120 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hsq_log : Real.sqrt (Real.log (p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogp_pos).ne'
    have hsq_n : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    rw [← h20480]
    field_simp [hsq_log, hsq_n, hq_pos.ne']
  have hs20480 : Real.sqrt 20480 ≤ 144 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
  exact hsqrt_le.trans (hrhs_eq.le.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hs20480 hq_pos.le) (Real.sqrt_nonneg _)))

private lemma bernoulli_additiveREC_exp_bound {p k s_nat : ℕ} {qprod n : ℝ}
    (hq_pos : 0 < qprod) (hn_pos : 0 < n) (hp2 : 2 ≤ p) (hk_le_s : k ≤ s_nat)
    (hs_eq : s_nat = Nat.floor (qprod ^ 2 * n / 256 / (10 * Real.log (p : ℝ)))) :
    (9 * (p : ℝ)) ^ k * Real.exp (-(qprod ^ 2 * n / 256)) ≤ Real.exp (-(qprod ^ 2 / 512) * n) := by
  have hp1 : 1 ≤ p := by omega
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  let t : ℝ := qprod ^ 2 * n / 256
  have h9p : (9 * (p : ℝ)) ^ k = Real.exp ((k : ℝ) * Real.log (9 * (p : ℝ))) := by
    rw [exp_natCast_mul, Real.exp_log (by positivity)]
  rw [h9p, ← Real.exp_add, Real.exp_le_exp]
  have hlog_le : Real.log (9 * (p : ℝ)) ≤ 5 * Real.log (p : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hlog2p : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp2)
    linarith [log_nine_lt_four_log_two]
  have hk_mul_le : (k : ℝ) * Real.log (9 * (p : ℝ)) ≤ (s_nat : ℝ) * (5 * Real.log (p : ℝ)) :=
    mul_le_mul (Nat.cast_le.mpr hk_le_s) hlog_le (Real.log_nonneg (by
      have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
      nlinarith)) (Nat.cast_nonneg _)
  have hs_real_le : (s_nat : ℝ) ≤ t / (10 * Real.log (p : ℝ)) := by
    rw [hs_eq]; exact Nat.floor_le (by positivity)
  have h5k_le : (k : ℝ) * Real.log (9 * (p : ℝ)) ≤ t / 2 := by
    calc (k : ℝ) * Real.log (9 * (p : ℝ))
        ≤ (s_nat : ℝ) * (5 * Real.log (p : ℝ)) := hk_mul_le
      _ ≤ (t / (10 * Real.log (p : ℝ))) * (5 * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hs_real_le (by positivity)
      _ = t / 2 := by field_simp [hlogp_pos.ne']; ring
  have ht_half : -t / 2 = -(qprod ^ 2 / 512) * n := by dsimp [t]; ring
  linarith

/-- **Additive restricted eigenvalue condition for centered rescaled Bernoulli sensing matrices**:
if $n = |m| \ge 1$ and $A_{i,j} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Ber}(q)$ with
$0 < q < 1$, then outside an event of probability at most
$2 \exp\!\left(-\frac{q^2 (1 - q)^2}{512} n\right)$, the surrogate matrix
$\tilde{A}$ satisfies `HasAdditiveRestrictedEigenvalue` with $\kappa_2 = 1/4$ and
$$\kappa_1 = \frac{144}{q(1-q)} \sqrt{\frac{\ln |J|}{n}}.$$ -/
theorem bernoulli_surrogateMatrix_additiveREC_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) (hm : 1 ≤ Fintype.card m)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) :
    μ.real {ω | ¬ (Matrix.surrogateBernoulliMatrix
        (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue
          (144 / ((q : ℝ) * (1 - (q : ℝ))) *
            Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))) (1 / 4)} ≤
      2 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) := by
  classical
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let n : ℝ := (Fintype.card m : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hm
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  let qprod : ℝ := (q : ℝ) * (1 - (q : ℝ))
  have hvar_pos : 0 < qprod := mul_pos hq0 hq1'
  have hqprod_le : qprod ≤ 1 / 4 := by dsimp [qprod]; nlinarith [sq_nonneg ((q : ℝ) - 1 / 2)]
  let κ₁ : ℝ := 144 / qprod * Real.sqrt (Real.log (Fintype.card J : ℝ) / n)
  let t : ℝ := qprod ^ 2 * n / 256
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hthresh := bernoulli_additiveREC_thresh_le hvar_pos hqprod_le hn_pos
  have hthresh' :
      16 * Real.sqrt 2 * (4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹ *
          Real.sqrt (t / (Fintype.card m : ℝ)) +
        4 * (4 * (q : ℝ) * (1 - (q : ℝ)))⁻¹ * (t / (Fintype.card m : ℝ)) ≤ 3 / 8 := by
    dsimp only at hthresh
    rwa [show 4 * qprod = 4 * (q : ℝ) * (1 - (q : ℝ)) by dsimp [qprod]; ring] at hthresh
  by_cases hJ1_le : Fintype.card J ≤ 1
  · exact bernoulli_additiveREC_card_le_one hq0 hq1 hm hJ1_le hA_indep hA_law
  have hJ2 : 2 ≤ Fintype.card J := by omega
  let s_nat : ℕ := Nat.floor (t / (10 * Real.log (Fintype.card J : ℝ)))
  by_cases hs0 : s_nat = 0
  · have hκ₁_ge := bernoulli_additiveREC_kappa1_ge hvar_pos hn_pos hJ2 hs0
    have hsub : {ω | ¬ (Matrix.surrogateBernoulliMatrix
        (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue κ₁ (1 / 4)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not,
        Matrix.hasAdditiveRestrictedEigenvalue_iff]
      intro x
      have h1 : (1 / 4 : ℝ) * Matrix.vecL2Norm x ≤ κ₁ * Matrix.vecL2Norm x :=
        mul_le_mul_of_nonneg_right hκ₁_ge (Matrix.vecL2Norm_nonneg _)
      have h2 : κ₁ * Matrix.vecL2Norm x ≤ κ₁ * PaperLib.Matrix.vecL1Norm x :=
        mul_le_mul_of_nonneg_left (Matrix.vecL2Norm_le_vecL1Norm x) (by linarith)
      linarith [Matrix.vecL2Norm_nonneg
        (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ x)]
    rw [hsub, measureReal_empty]
    positivity
  · have hs_pos : 1 ≤ s_nat := Nat.pos_of_ne_zero hs0
    let k : ℕ := min s_nat (Fintype.card J)
    have hk_le_s : k ≤ s_nat := min_le_left _ _
    have hk_le_J : k ≤ Fintype.card J := min_le_right _ _
    let η : ℝ≥0 := (1 / 4 : ℝ≥0)
    let supports := (Finset.univ : Finset J).powersetCard k
    let hNet_exists (T : Finset J) :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ T) (by norm_num : η ≠ 0)
    let chooseNet : ∀ T : Finset J, Finset (EuclideanSpace ℝ T) := fun T ↦
      Classical.choose (hNet_exists T)
    have hNet_spec : ∀ T : Finset J,
        ((chooseNet T : Set (EuclideanSpace ℝ T)) ⊆ sphere 0 1) ∧
        IsCover η (sphere (0 : EuclideanSpace ℝ T) 1) (chooseNet T) ∧
        ((chooseNet T).card : ℝ) ≤ (9 : ℝ) ^ T.card := fun T ↦ by
      have h := Classical.choose_spec (hNet_exists T)
      refine ⟨h.1, h.2.1, ?_⟩
      have hcard : ((chooseNet T).card : ℝ) ≤
          (1 + 2 / (η : ℝ)) ^ Module.finrank ℝ (EuclideanSpace ℝ T) := h.2.2
      simpa only [η, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
        show (1 + 2 / (1 / 4 : ℝ) : ℝ) = 9 by norm_num,
        finrank_euclideanSpace, Fintype.card_coe] using hcard
    let embedVec : ∀ T : Finset J, EuclideanSpace ℝ T → J → ℝ := fun T u j ↦
      if hj : j ∈ T then u.ofLp ⟨j, hj⟩ else 0
    let badPair : (Σ T : Finset J, EuclideanSpace ℝ T) → Set Ω := fun ⟨T, u⟩ ↦
      {ω | 3 / 8 < |PaperLib.Matrix.vecL2NormSq
        (Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q *ᵥ embedVec T u) - 1|}
    let idxSet : Finset (Σ T : Finset J, EuclideanSpace ℝ T) := supports.sigma chooseNet
    have hidx_card : (idxSet.card : ℝ) ≤ (9 * (Fintype.card J : ℝ)) ^ k := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc ∑ T ∈ supports, ((chooseNet T).card : ℝ)
          ≤ ∑ T ∈ supports, (9 : ℝ) ^ T.card :=
            Finset.sum_le_sum fun T _ ↦ (hNet_spec T).2.2
        _ = ∑ _T ∈ supports, (9 : ℝ) ^ k :=
            Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
        _ = ((Nat.choose (Fintype.card J) k : ℕ) : ℝ) * (9 : ℝ) ^ k := by
            simp [supports, Finset.card_powersetCard]
        _ ≤ (Fintype.card J : ℝ) ^ k * (9 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ k) (by positivity)
        _ = (9 * (Fintype.card J : ℝ)) ^ k := by rw [mul_comm, ← mul_pow]
    have hκ₁_bound := bernoulli_additiveREC_kappa1_le hvar_pos hn_pos hJ2 hs_pos rfl
    have hsub : {ω | ¬ (Matrix.surrogateBernoulliMatrix
        (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue κ₁ (1 / 4)} ⊆
        ⋃ p ∈ idxSet, badPair p := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      apply hω
      let Mω : Matrix m J ℝ := Matrix.surrogateBernoulliMatrix (Matrix.of fun i j ↦ A i j ω) q
      have hrip := bernoulli_additiveREC_rip_of_net Mω hk_le_J chooseNet
        (fun T ↦ (hNet_spec T).1) (fun T ↦ (hNet_spec T).2.1)
        fun T hT u hu ↦ not_lt.mp (hnot ⟨T, u⟩ (Finset.mem_sigma.mpr ⟨hT, hu⟩))
      dsimp only [k] at hrip
      by_cases hfull : Fintype.card J ≤ s_nat
      · rw [min_eq_right hfull] at hrip
        have hzero_rec : Mω.HasAdditiveRestrictedEigenvalue 0 (1 / 4) :=
          Matrix.hasAdditiveRestrictedEigenvalue_iff.mpr fun x ↦ by
          have hsp : Matrix.IsSparseVec (Fintype.card J) x :=
            ⟨Finset.univ, Finset.card_univ.le, fun j hj ↦ absurd (Finset.mem_univ j) hj⟩
          have hlow := hrip.lower_bound hsp
          have hsq : (1 / 16 : ℝ) * PaperLib.Matrix.vecL2NormSq x ≤
            PaperLib.Matrix.vecL2NormSq (Mω *ᵥ x) := by
            linarith [PaperLib.Matrix.vecL2NormSq_nonneg x]
          have h2 : (1 / 4 : ℝ) * Matrix.vecL2Norm x ≤ Matrix.vecL2Norm (Mω *ᵥ x) := by
            rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def,
              show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
                rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
              ← Real.sqrt_mul (by norm_num)]
            exact Real.sqrt_le_sqrt hsq
          linarith
        exact hzero_rec.mono (by positivity) le_rfl
      · rw [min_eq_left (by omega)] at hrip
        exact (hrip.hasAdditiveRestrictedEigenvalue_quarter hs_pos (by norm_num)).mono
          hκ₁_bound le_rfl
    have hterm : ∀ p ∈ idxSet, μ.real (badPair p) ≤ 2 * Real.exp (-t) := fun ⟨T, u⟩ hp ↦ by
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp ((hNet_spec T).1 (Finset.mem_sigma.mp hp).2)
      have hembed : PaperLib.Matrix.vecL2NormSq (embedVec T u) = 1 := by
        rw [PaperLib.Matrix.vecL2NormSq_def, ← Finset.sum_add_sum_compl T]
        have hcomp : ∑ j ∈ Tᶜ, embedVec T u j ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
          simp [embedVec, Finset.mem_compl.mp hj]
        have hsumT : ∑ j ∈ T, embedVec T u j ^ 2 = ∑ j : T, u.ofLp j ^ 2 := by
          rw [← Finset.sum_attach T fun j ↦ embedVec T u j ^ 2]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [embedVec, j.property]
        rw [hcomp, add_zero, hsumT]
        simpa [Real.norm_eq_abs, sq_abs, hu1] using (EuclideanSpace.norm_sq_eq u).symm
      have htail := bernoulli_fixed_unit_vector_tail hq0 hq1 hm hA_indep hA_law
        (embedVec T u) hembed ht_pos.le
      refine (measureReal_mono ?_).trans htail
      intro ω hω; exact hthresh'.trans_lt hω
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans
      ((measureReal_biUnion_finset_le idxSet badPair).trans ?_)
    have hexp := bernoulli_additiveREC_exp_bound hvar_pos hn_pos hJ2 hk_le_s rfl
    calc ∑ p ∈ idxSet, μ.real (badPair p)
        ≤ ∑ _p ∈ idxSet, (2 * Real.exp (-t)) := Finset.sum_le_sum hterm
      _ ≤ (9 * (Fintype.card J : ℝ)) ^ k * (2 * Real.exp (-t)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hidx_card (by positivity)
      _ = 2 * ((9 * (Fintype.card J : ℝ)) ^ k * Real.exp (-t)) := by ring
      _ ≤ 2 * Real.exp (-(qprod ^ 2 / 512) * n) := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = 2 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) := by
          congr 2; dsimp [qprod, n]; ring

/-- **High-probability additive REC form** with `c = 144`, `c' = 3`, and `c'' = q²(1-q)² / 512`:
with probability strictly greater than `1 - 3 * exp (-((q(1-q))² / 512) * |m|)`, the surrogate
matrix $\tilde{A}$ satisfies `HasAdditiveRestrictedEigenvalue`. -/
theorem bernoulli_surrogateMatrix_additiveREC_prob_gt {Ω m J : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {q : unitInterval}
    (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1) (hm : 1 ≤ Fintype.card m)
    (hA_indep : iIndepFun (Function.uncurry A) μ)
    (hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) :
    1 - 3 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) <
      μ.real {ω | (Matrix.surrogateBernoulliMatrix
        (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue
          (144 / ((q : ℝ) * (1 - (q : ℝ))) *
            Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))) (1 / 4)} := by
  have : IsProbabilityMeasure μ := hA_indep.isProbabilityMeasure
  let κ₁ : ℝ := 144 / ((q : ℝ) * (1 - (q : ℝ))) *
    Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))
  let A' : m → J → Ω → ℝ := fun i j ↦ (hA_law i j).aemeasurable.mk (A i j)
  have hA'_meas : ∀ i j, Measurable (A' i j) := fun i j ↦ (hA_law i j).aemeasurable.measurable_mk
  have hA_ae : ∀ i j, A i j =ᵐ[μ] A' i j := fun i j ↦ (hA_law i j).aemeasurable.ae_eq_mk
  let good : Set Ω := {ω | (Matrix.surrogateBernoulliMatrix
    (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue κ₁ (1 / 4)}
  let good' : Set Ω := {ω | (Matrix.surrogateBernoulliMatrix
    (Matrix.of fun i j ↦ A' i j ω) q).HasAdditiveRestrictedEigenvalue κ₁ (1 / 4)}
  let D' : Set Ω := ⋂ xq : J → ℚ,
    {ω | (1 / 4 : ℝ) * Matrix.vecL2Norm (fun j ↦ (xq j : ℝ)) - κ₁ *
        PaperLib.Matrix.vecL1Norm (fun j ↦ (xq j : ℝ)) ≤
      Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix
        (Matrix.of fun i j ↦ A' i j ω) q *ᵥ fun j ↦ (xq j : ℝ))}
  have hgood'_eq : good' = D' := by
    ext ω
    simp only [good', D', Set.mem_iInter, Set.mem_ofPred_eq,
      Matrix.hasAdditiveRestrictedEigenvalue_iff]
    refine ⟨fun h xq ↦ h fun j ↦ (xq j : ℝ), fun h x ↦ ?_⟩
    have hcont_norm : Continuous (fun y : J → ℝ ↦
        (1 / 4 : ℝ) * Matrix.vecL2Norm y - κ₁ * PaperLib.Matrix.vecL1Norm y -
          Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix
            (Matrix.of fun i j ↦ A' i j ω) q *ᵥ y)) := by
      have hL2 : Continuous (fun y : J → ℝ ↦ Matrix.vecL2Norm y) := by
        simp_rw [Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def]
        exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_apply j).pow 2)
      have hL1 : Continuous (fun y : J → ℝ ↦ PaperLib.Matrix.vecL1Norm y) := by
        simp only [PaperLib.Matrix.vecL1Norm_def]
        exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_abs.comp (continuous_apply j)
      have hMat : Continuous (fun y : J → ℝ ↦ Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix
          (Matrix.of fun i j ↦ A' i j ω) q *ᵥ y)) := by
        simp only [Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def, Matrix.mulVec, dotProduct]
        exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul (continuous_apply j)).pow 2)
      exact ((continuous_const.mul hL2).sub (continuous_const.mul hL1)).sub hMat
    have hclosed : IsClosed {y : J → ℝ | (1 / 4 : ℝ) * Matrix.vecL2Norm y -
        κ₁ * PaperLib.Matrix.vecL1Norm y - Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix
          (Matrix.of fun i j ↦ A' i j ω) q *ᵥ y) ≤ 0} :=
      isClosed_le hcont_norm continuous_const
    have hdense : DenseRange (fun (xq : J → ℚ) (j : J) ↦ (xq j : ℝ)) :=
      DenseRange.piMap (f := fun _ : J ↦ ((↑) : ℚ → ℝ)) fun _ ↦ Rat.denseRange_cast
    have hx_mem : (1 / 4 : ℝ) * Matrix.vecL2Norm x - κ₁ * PaperLib.Matrix.vecL1Norm x -
        Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix
          (Matrix.of fun i j ↦ A' i j ω) q *ᵥ x) ≤ 0 :=
      hdense.induction_on x hclosed fun xq ↦ by linarith [h xq]
    linarith
  have hD'_meas : MeasurableSet D' := by
    refine MeasurableSet.iInter fun xq ↦ measurableSet_le measurable_const ?_
    simp only [Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def, Matrix.mulVec, dotProduct,
      Matrix.surrogateBernoulliMatrix_apply, Matrix.of_apply]
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      ((Finset.measurable_sum _ fun j _ ↦
        (((hA'_meas i j).sub_const _).div_const _).mul_const _).pow_const 2))
  have hgood'_meas : MeasurableSet good' := hgood'_eq ▸ hD'_meas
  have hgood_ae : good =ᵐ[μ] good' := by
    have hall : ∀ᵐ ω ∂μ, ∀ i j, A i j ω = A' i j ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hA_ae i j
    refine hall.mono fun ω hω ↦ ?_
    have hmat : (Matrix.of fun i j ↦ A i j ω) = Matrix.of fun i j ↦ A' i j ω := by
      ext i j; simp [hω i j]
    simp [good, good', hmat]
  have hgood_real : μ.real good = 1 - μ.real goodᶜ := by
    rw [measureReal_congr hgood_ae, measureReal_congr hgood_ae.compl,
      probReal_compl_eq_one_sub hgood'_meas]
    ring
  have htail : μ.real goodᶜ ≤
      2 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) :=
    bernoulli_surrogateMatrix_additiveREC_tail hq0 hq1 hm hA_indep hA_law
  have hexp_pos : 0 < Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) :=
    Real.exp_pos _
  change 1 - 3 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) <
    μ.real good
  linarith

/-- **Existential constant packaging** matching the parametric additive REC lemma for fixed
Bernoulli density `0 < q < 1`: there exist positive constants `c, c', c'' > 0` such that across
all finite index types `m, J` (`1 ≤ |m|`) and all i.i.d. `Ber(q)` sensing matrices `A`,
`surrogateBernoulliMatrix A q` satisfies `HasAdditiveRestrictedEigenvalue` with probability
strictly larger than `1 - c' * exp (-c'' * |m|)`. -/
theorem exists_bernoulli_surrogateMatrix_additiveREC_constants {q : unitInterval}
    (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1) :
    ∃ c > 0, ∃ c' > 0, ∃ c'' > 0,
      ∀ {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype J] {μ : Measure Ω}
        {A : m → J → Ω → ℝ}, 1 ≤ Fintype.card m →
        iIndepFun (Function.uncurry A) μ →
        (∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) →
        1 - c' * Real.exp (-c'' * (Fintype.card m : ℝ)) <
          μ.real {ω | (Matrix.surrogateBernoulliMatrix
            (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue
              (c / ((q : ℝ) * (1 - (q : ℝ))) *
                Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))) (1 / 4)} :=
  ⟨144, by norm_num, 3, by norm_num, (q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512,
    by have : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1; positivity,
    fun {Ω m J} _ _ _ _ A hm hA_indep hA_law ↦ by
      have h := bernoulli_surrogateMatrix_additiveREC_prob_gt hq0 hq1 hm hA_indep hA_law
      convert h using 4⟩

end AdditiveRECBernoulli

/-! ### 2. Constructive Nontrivial Witnesses -/

section Witnesses

/-- Constructive positive and negative witnesses on `Fin 2 × Fin 2` for `{0, 1}` Bernoulli
realizations at `q = 1 / 2`: the Hadamard binary realization satisfies
`HasAdditiveRestrictedEigenvalue` with parameters from
`bernoulli_surrogateMatrix_additiveREC_tail`, whereas the collinear all-ones binary realization
violates `HasAdditiveRestrictedEigenvalue (1 / 16) (1 / 4)`. -/
theorem exists_surrogateBernoulliMatrix_non_vacuous_and_not :
    let q : ℝ := 1 / 2
    ∃ A_pos A_neg : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, A_pos i j = 0 ∨ A_pos i j = 1) ∧
      (∀ i j, A_neg i j = 0 ∨ A_neg i j = 1) ∧
      (Matrix.surrogateBernoulliMatrix A_pos q).HasAdditiveRestrictedEigenvalue
        (144 / (q * (1 - q)) * Real.sqrt (Real.log (Fintype.card (Fin 2) : ℝ) /
          (Fintype.card (Fin 2) : ℝ))) (1 / 4) ∧
      ¬ (Matrix.surrogateBernoulliMatrix A_neg q).HasAdditiveRestrictedEigenvalue
        (1 / 16) (1 / 4) := by
  let q : ℝ := 1 / 2
  let A_pos : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  let A_neg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨A_pos, A_neg, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A_pos]
  · intro i j
    exact Or.inr rfl
  · rw [Matrix.hasAdditiveRestrictedEigenvalue_iff]
    intro x
    have hden : (Fintype.card (Fin 2) : ℝ) * q * (1 - q) = 1 / 2 := by
      simp [q]; norm_num
    have hnorm : PaperLib.Matrix.vecL2NormSq (Matrix.surrogateBernoulliMatrix A_pos q *ᵥ x) =
        PaperLib.Matrix.vecL2NormSq x := by
      rw [PaperLib.Matrix.vecL2NormSq_def, PaperLib.Matrix.vecL2NormSq_def, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.surrogateBernoulliMatrix_apply,
        A_pos, Matrix.of_apply, hden, Fin.ext_iff, Fin.val_zero, Fin.val_one]
      norm_num
      have hs0 : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs0]
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have hL2_eq : Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix A_pos q *ᵥ x) =
        Matrix.vecL2Norm x := by
      rw [Matrix.vecL2Norm_def, hnorm, Matrix.vecL2Norm_def]
    rw [hL2_eq]
    have hκ₁_nn : 0 ≤ 144 / (q * (1 - q)) *
        Real.sqrt (Real.log (Fintype.card (Fin 2) : ℝ) / (Fintype.card (Fin 2) : ℝ)) := by
      dsimp [q]; positivity
    linarith [mul_nonneg hκ₁_nn (PaperLib.Matrix.vecL1Norm_nonneg x), Matrix.vecL2Norm_nonneg x]
  · rw [Matrix.hasAdditiveRestrictedEigenvalue_iff]
    intro h
    let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else -1
    have hx_spec := h x
    have hmul0 : Matrix.surrogateBernoulliMatrix A_neg q *ᵥ x = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.surrogateBernoulliMatrix_apply,
        A_neg, Matrix.of_apply, Pi.zero_apply, x]
      norm_num
    have hL2_0 : Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix A_neg q *ᵥ x) = 0 := by
      rw [hmul0, Matrix.vecL2Norm_zero]
    have hL2_x : Matrix.vecL2Norm x = Real.sqrt 2 := by
      rw [Matrix.vecL2Norm_def, PaperLib.Matrix.vecL2NormSq_def, Fin.sum_univ_two]
      simp [x]; norm_num
    have hL1_x : PaperLib.Matrix.vecL1Norm x = 2 := by
      rw [PaperLib.Matrix.vecL1Norm_def, Fin.sum_univ_two]
      simp [x]; norm_num
    rw [hL2_0, hL2_x, hL1_x] at hx_spec
    have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

end Witnesses

end ProbabilityTheory
