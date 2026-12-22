module

public import PaperLib.Probability.RandomMatrixUniversality.DysonRepulsion
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Coupled `M`-Step Discrete Ornstein–Uhlenbeck Process

Part 2 of the coupled discrete-time Dyson Brownian motion infrastructure:
- `ouVarianceMatrix`: exact OU variance interpolation `e^{-t} S₀ + (1 - e^{-t}) S_GOE`.
- `CoupledOUSpace N M`, `coupledOUMeasure S₀ M`, `coupledOUH`, `coupledOUW`: finite product space
  carrying initial `H₀ ~ gaussEnsembleMeasure S₀`, initial `W₀ ~ W_GOE`, and `M` i.i.d. GOE
  increments `ΔG_k` rotated by the measurable eigenbases `U_k = measurableEigenbasis H_k` and
  `V_k = measurableEigenbasis W_k`.
- Exact marginal laws (`law_coupledOUH`, `law_coupledOUW`), step independence
  (`indepFun_coupledOU_step`), uniform level repulsion (`coupledOUH_level_repulsion`,
  `coupledOUW_level_repulsion`), almost-sure simple spectrum (`ae_strictAnti_coupledOUH`,
  `ae_strictAnti_coupledOUW`), and uniform subgaussian operator-norm tails and `L^p` moments
  (`coupledOU_l2_opNorm_tails`, `coupledOU_l2_opNorm_moments`).
-/

public section
noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

section GaussianMatrixNormHelpers

private lemma l2_opNorm_le_frobenius {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_sq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤
      (∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ((A *ᵥ x.ofLp) i) ^ 2 ≤ _
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
  have h1 : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2) * ‖x‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hsum_nn]
  exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))

private lemma gaussianReal_abs_gt_le {v b R : ℝ} (hb : 0 < b) (hv0 : 0 ≤ v) (hvb : v ≤ b)
    (hR : 0 ≤ R) :
    (gaussianReal 0 (Real.toNNReal v)).real {t : ℝ | R < |t|} ≤
      2 * Real.exp (-R ^ 2 / (2 * b)) := by
  set μ := gaussianReal 0 (Real.toNNReal v)
  have hpos_tail (s : ℝ) (hs : 0 ≤ s) :
      μ.real {t : ℝ | R < t} ≤ Real.exp (-s * R + v * s ^ 2 / 2) := by
    have hsub : {t : ℝ | R < t} ⊆ {t : ℝ | Real.exp (s * R) ≤ Real.exp (s * t)} := fun t ht ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt ht) hs)
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun t : ℝ ↦ Real.exp (s * t)) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := Real.toNNReal v) s) (Real.exp (s * R))
    have hint : ∫ t, Real.exp (s * t) ∂μ = Real.exp (v * s ^ 2 / 2) := by
      have h0 := congrFun (mgf_id_gaussianReal (μ := 0) (v := Real.toNNReal v)) s
      simpa [mgf, Real.coe_toNNReal _ hv0] using h0
    rw [hint] at hmark
    have hle1 : μ.real {t : ℝ | R < t} ≤ μ.real {t : ℝ | Real.exp (s * R) ≤ Real.exp (s * t)} :=
      measureReal_mono hsub
    have hle2 : μ.real {t : ℝ | Real.exp (s * R) ≤ Real.exp (s * t)} ≤
        Real.exp (v * s ^ 2 / 2) / Real.exp (s * R) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmark
    exact (hle1.trans hle2).trans_eq (by rw [← Real.exp_sub]; congr 1; ring)
  have hneg_tail : μ.real {t : ℝ | R < -t} = μ.real {t : ℝ | R < t} := by
    let neg1 : ℝ → ℝ := fun t ↦ (-1 : ℝ) * t
    have hneg1_m : Measurable neg1 := by fun_prop
    have hmap : μ.map neg1 = μ := by
      dsimp only [neg1]; rw [gaussianReal_map_const_mul]; simp [μ]
    have hset : neg1 ⁻¹' {t : ℝ | R < t} = {t : ℝ | R < -t} := by ext t; simp [neg1]
    have hmeas_lt : MeasurableSet {t : ℝ | R < t} := measurableSet_lt measurable_const measurable_id
    rw [measureReal_def, measureReal_def, ← hset, ← Measure.map_apply hneg1_m hmeas_lt, hmap]
  have hunion : {t : ℝ | R < |t|} ⊆ {t : ℝ | R < t} ∪ {t : ℝ | R < -t} := fun t ht ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at ht ⊢; exact lt_abs.mp ht
  have h1 : μ.real {t : ℝ | R < |t|} ≤ μ.real {t : ℝ | R < t} + μ.real {t : ℝ | R < -t} :=
    (measureReal_mono hunion).trans (measureReal_union_le _ _)
  rw [hneg_tail] at h1
  have ht := hpos_tail (R / b) (div_nonneg hR hb.le)
  have hexp_le : -(R / b) * R + v * (R / b) ^ 2 / 2 ≤ -R ^ 2 / (2 * b) := by
    have hdiff : -(R / b) * R + v * (R / b) ^ 2 / 2 - (-R ^ 2 / (2 * b)) =
        (v - b) * R ^ 2 / (2 * b ^ 2) := by field_simp [hb.ne']; ring
    have hnp : (v - b) * R ^ 2 / (2 * b ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg R))
        (by positivity)
    linarith
  linarith [ht.trans (Real.exp_le_exp.mpr hexp_le)]

private lemma gaussianReal_abs_pow_le {v b : ℝ} (hv0 : 0 ≤ v) (hvb : v ≤ b) (p : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ p) (gaussianReal 0 (Real.toNNReal v)) ∧
      ∫ t, |t| ^ p ∂gaussianReal 0 (Real.toNNReal v) ≤
        (Real.sqrt b) ^ p * ∫ t, |t| ^ p ∂gaussianReal 0 1 := by
  have hint_std : Integrable (fun t : ℝ ↦ |t| ^ p) (gaussianReal 0 1) := by
    by_cases hp : p = 0
    · subst hp; simp
    · have hmem := memLp_id_gaussianReal (μ := 0) (v := 1) (p : ℝ≥0)
      simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow (by positivity)
  let sc : ℝ → ℝ := fun t ↦ Real.sqrt v * t
  let fpow : ℝ → ℝ := fun t ↦ |t| ^ p
  have hsc_m : Measurable sc := by fun_prop
  have hfpow_m : Measurable fpow := by fun_prop
  have hmap : (gaussianReal 0 1).map sc = gaussianReal 0 (Real.toNNReal v) := by
    dsimp only [sc]; rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.eq
    simp [Real.sq_sqrt hv0, Real.coe_toNNReal _ hv0]
  have hint_v : Integrable fpow (gaussianReal 0 (Real.toNNReal v)) := by
    rw [← hmap]
    refine (integrable_map_measure hfpow_m.aestronglyMeasurable hsc_m.aemeasurable).mpr ?_
    have heq : fpow ∘ sc = fun t : ℝ ↦ (Real.sqrt v) ^ p * |t| ^ p := by
      funext t; simp [fpow, sc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_pow]
    rw [heq]; exact hint_std.const_mul _
  refine ⟨hint_v, ?_⟩
  change ∫ t, fpow t ∂gaussianReal 0 (Real.toNNReal v) ≤ _
  rw [← hmap, integral_map hsc_m.aemeasurable hfpow_m.aestronglyMeasurable]
  have heq : (fun t : ℝ ↦ fpow (sc t)) = fun t : ℝ ↦ (Real.sqrt v) ^ p * |t| ^ p := by
    funext t; simp [fpow, sc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_pow]
  rw [heq, integral_const_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg v) (Real.sqrt_le_sqrt hvb) p)
    (integral_nonneg fun _ ↦ by positivity)

end GaussianMatrixNormHelpers

/-- Subgaussian operator-norm tail bound for `gaussEnsembleMeasure S`, uniform over all variance
matrices `S` with `0 ≤ S i j ≤ b`. -/
theorem gaussEnsembleMeasure_l2_opNorm_tail (N : ℕ) {b : ℝ} (hb : 0 < b)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS : ∀ i j : Fin N, 0 ≤ S i j ∧ S i j ≤ b)
    {R : ℝ} (hR : 0 ≤ R) :
    (gaussEnsembleMeasure S).real {x : GoeUpTri N → ℝ | R < ‖symmRealMatrixOfCoords x‖} ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (max 1 (N : ℝ)) ^ 2 * b)) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hempty : {x : GoeUpTri 0 → ℝ | R < ‖symmRealMatrixOfCoords x‖} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h0 : symmRealMatrixOfCoords x = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; exact hR
    rw [hempty, measureReal_empty]; positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hmaxN : max 1 (N : ℝ) = (N : ℝ) := max_eq_right (by exact_mod_cast Nat.pos_of_ne_zero hN0)
  rw [hmaxN]
  have hsub : {x : GoeUpTri N → ℝ | R < ‖symmRealMatrixOfCoords x‖} ⊆
      ⋃ p : Fin N × Fin N,
        {x : GoeUpTri N → ℝ | R / (N : ℝ) < |symmRealMatrixOfCoords x p.1 p.2|} := by
    intro x hx; simp only [Set.mem_ofPred_eq] at hx
    by_contra hall
    have hall' (i j : Fin N) : |symmRealMatrixOfCoords x i j| ≤ R / (N : ℝ) :=
      not_lt.mp fun hlt ↦ hall (Set.mem_iUnion.mpr ⟨(i, j), hlt⟩)
    have hnorm : ‖symmRealMatrixOfCoords x‖ ≤ R := by
      refine (l2_opNorm_le_frobenius _).trans ?_
      have hsum : ∑ i : Fin N, ∑ j : Fin N, (symmRealMatrixOfCoords x i j) ^ 2 ≤ R ^ 2 := by
        calc ∑ i : Fin N, ∑ j : Fin N, (symmRealMatrixOfCoords x i j) ^ 2
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, (R / (N : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall' i j) 2
          _ = (N : ℝ) ^ 2 * (R / (N : ℝ)) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
          _ = R ^ 2 := by field_simp [hNpos.ne']
      exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hR)
    linarith
  have hent (p : Fin N × Fin N) :
      (gaussEnsembleMeasure S).real
        {x : GoeUpTri N → ℝ | R / (N : ℝ) < |symmRealMatrixOfCoords x p.1 p.2|} ≤
        2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * b)) := by
    let q : GoeUpTri N :=
      if h : p.1 ≤ p.2 then ⟨(p.1, p.2), h⟩ else ⟨(p.2, p.1), (lt_of_not_ge h).le⟩
    have hq_eq (x : GoeUpTri N → ℝ) : symmRealMatrixOfCoords x p.1 p.2 = x q := by
      dsimp only [q]; split_ifs with h
      · exact symmRealMatrixOfCoords_apply_of_le x h
      · exact symmRealMatrixOfCoords_apply_of_gt x (lt_of_not_ge h)
    have hlaw : HasLaw (fun x : GoeUpTri N → ℝ ↦ x q)
        (gaussianReal 0 (Real.toNNReal (S q.val.1 q.val.2))) (gaussEnsembleMeasure S) := by
      rw [gaussEnsembleMeasure_def]
      exact (measurePreserving_eval
        (fun p : GoeUpTri N ↦ gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2))) q).hasLaw
    have hset : {x : GoeUpTri N → ℝ | R / (N : ℝ) < |symmRealMatrixOfCoords x p.1 p.2|} =
        (fun x : GoeUpTri N → ℝ ↦ x q) ⁻¹' {t : ℝ | R / (N : ℝ) < |t|} := by
      ext x; simp [Set.mem_ofPred_eq, hq_eq]
    rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply q)
      (measurableSet_lt measurable_const continuous_abs.measurable), hlaw.map_eq, ← measureReal_def]
    refine (gaussianReal_abs_gt_le hb (hS q.val.1 q.val.2).1 (hS q.val.1 q.val.2).2
      (div_nonneg hR hNpos.le)).trans_eq ?_
    congr 2; field_simp [hNpos.ne']
  calc (gaussEnsembleMeasure S).real {x | R < ‖symmRealMatrixOfCoords x‖}
      ≤ (gaussEnsembleMeasure S).real (⋃ p : Fin N × Fin N,
          {x | R / (N : ℝ) < |symmRealMatrixOfCoords x p.1 p.2|}) := measureReal_mono hsub
    _ ≤ ∑ p : Fin N × Fin N, (gaussEnsembleMeasure S).real
          {x | R / (N : ℝ) < |symmRealMatrixOfCoords x p.1 p.2|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : Fin N × Fin N, (2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * b))) :=
        Finset.sum_le_sum fun p _ ↦ hent p
    _ = 2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * b)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

/-- Uniform `p`-th moment bound for `‖symmRealMatrixOfCoords x‖` under `gaussEnsembleMeasure S`,
uniform over all variance matrices `S` with `0 ≤ S i j ≤ b`. -/
theorem gaussEnsembleMeasure_l2_opNorm_moment (N p : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ M_p : ℝ, 0 < M_p ∧ ∀ (S : Matrix (Fin N) (Fin N) ℝ),
      (∀ i j : Fin N, 0 ≤ S i j ∧ S i j ≤ b) →
      Integrable (fun x : GoeUpTri N → ℝ ↦ ‖symmRealMatrixOfCoords x‖ ^ p)
        (gaussEnsembleMeasure S) ∧
      ∫ x, ‖symmRealMatrixOfCoords x‖ ^ p ∂gaussEnsembleMeasure S ≤ M_p := by
  let m_std : ℝ := ∫ t : ℝ, |t| ^ p ∂gaussianReal 0 1
  have hm_std_nn : 0 ≤ m_std := integral_nonneg fun _ ↦ by positivity
  let M_p : ℝ := (max 1 (N : ℝ)) ^ (2 * p + 2) * (Real.sqrt b) ^ p * m_std + 1
  have hMp_pos : 0 < M_p := by dsimp only [M_p]; positivity
  refine ⟨M_p, hMp_pos, fun S hS ↦ ?_⟩
  by_cases hN0 : N = 0
  · subst hN0
    have h0 (x : GoeUpTri 0 → ℝ) : ‖symmRealMatrixOfCoords x‖ ^ p = (0 : ℝ) ^ p := by
      rw [show symmRealMatrixOfCoords x = 0 from Subsingleton.elim _ _, norm_zero]
    simp_rw [h0]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    have h0le : (0 : ℝ) ^ p ≤ 1 := by cases p <;> simp
    have hnn : 0 ≤ (max 1 ((0 : ℕ) : ℝ)) ^ (2 * p + 2) * (Real.sqrt b) ^ p * m_std := by positivity
    dsimp only [M_p]; linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hmaxN : max 1 (N : ℝ) = (N : ℝ) := max_eq_right hN1
  have hpt (x : GoeUpTri N → ℝ) :
      ‖symmRealMatrixOfCoords x‖ ^ p ≤
        ((max 1 (N : ℝ)) ^ 2) ^ p *
          ∑ q : Fin N × Fin N, |symmRealMatrixOfCoords x q.1 q.2| ^ p := by
    have hnorm_le : ‖symmRealMatrixOfCoords x‖ ≤
        ∑ q : Fin N × Fin N, |symmRealMatrixOfCoords x q.1 q.2| := by
      refine (l2_opNorm_le_frobenius _).trans ?_
      rw [Real.sqrt_le_iff]
      refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
      have hsum_eq : ∑ i : Fin N, ∑ j : Fin N, (symmRealMatrixOfCoords x i j) ^ 2 =
          ∑ q : Fin N × Fin N, |symmRealMatrixOfCoords x q.1 q.2| ^ 2 := by
        rw [Fintype.sum_prod_type]; simp_rw [sq_abs]
      rw [hsum_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    by_cases hp : p = 0
    · subst hp
      have hcard_pos : (1 : ℝ) ≤ ((Fintype.card (Fin N × Fin N) : ℕ) : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; nlinarith
      simpa [Finset.sum_const, nsmul_eq_mul] using hcard_pos
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm_le p
    have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
      ⟨(⟨0, Nat.pos_of_ne_zero hN0⟩, ⟨0, Nat.pos_of_ne_zero hN0⟩), Finset.mem_univ _⟩
    obtain ⟨q0, _, hq0⟩ := Finset.exists_max_image Finset.univ
      (fun q : Fin N × Fin N ↦ |symmRealMatrixOfCoords x q.1 q.2|) hne
    have hsum_le : ∑ q : Fin N × Fin N, |symmRealMatrixOfCoords x q.1 q.2| ≤
        (N : ℝ) ^ 2 * |symmRealMatrixOfCoords x q0.1 q0.2| := by
      calc ∑ q : Fin N × Fin N, |symmRealMatrixOfCoords x q.1 q.2|
          ≤ ∑ _q : Fin N × Fin N, |symmRealMatrixOfCoords x q0.1 q0.2| :=
            Finset.sum_le_sum fun q hq ↦ hq0 q hq
        _ = (N : ℝ) ^ 2 * |symmRealMatrixOfCoords x q0.1 q0.2| := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, sq]
    calc ‖symmRealMatrixOfCoords x‖ ^ p
        ≤ ((N : ℝ) ^ 2 * |symmRealMatrixOfCoords x q0.1 q0.2|) ^ p :=
          hpow.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_le p)
      _ = ((max 1 (N : ℝ)) ^ 2) ^ p * |symmRealMatrixOfCoords x q0.1 q0.2| ^ p := by
          rw [mul_pow, hmaxN]
      _ ≤ ((max 1 (N : ℝ)) ^ 2) ^ p *
            ∑ q : Fin N × Fin N, |symmRealMatrixOfCoords x q.1 q.2| ^ p :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun q : Fin N × Fin N ↦
              |symmRealMatrixOfCoords x q.1 q.2| ^ p) (fun _ _ ↦ by positivity)
              (Finset.mem_univ q0)) (by positivity)
  have hterm (q : Fin N × Fin N) :
      Integrable (fun x : GoeUpTri N → ℝ ↦ |symmRealMatrixOfCoords x q.1 q.2| ^ p)
        (gaussEnsembleMeasure S) ∧
      ∫ x, |symmRealMatrixOfCoords x q.1 q.2| ^ p ∂gaussEnsembleMeasure S ≤
        (Real.sqrt b) ^ p * m_std := by
    let r : GoeUpTri N :=
      if h : q.1 ≤ q.2 then ⟨(q.1, q.2), h⟩ else ⟨(q.2, q.1), (lt_of_not_ge h).le⟩
    have hr_eq (x : GoeUpTri N → ℝ) : symmRealMatrixOfCoords x q.1 q.2 = x r := by
      dsimp only [r]; split_ifs with h
      · exact symmRealMatrixOfCoords_apply_of_le x h
      · exact symmRealMatrixOfCoords_apply_of_gt x (lt_of_not_ge h)
    have hlaw : HasLaw (fun x : GoeUpTri N → ℝ ↦ x r)
        (gaussianReal 0 (Real.toNNReal (S r.val.1 r.val.2))) (gaussEnsembleMeasure S) := by
      rw [gaussEnsembleMeasure_def]
      exact (measurePreserving_eval
        (fun p : GoeUpTri N ↦ gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2))) r).hasLaw
    obtain ⟨hi, hbd⟩ := gaussianReal_abs_pow_le (hS r.val.1 r.val.2).1 (hS r.val.1 r.val.2).2 p
    simp_rw [hr_eq]
    have hi' : Integrable (fun x : GoeUpTri N → ℝ ↦ |x r| ^ p) (gaussEnsembleMeasure S) :=
      (integrable_map_measure ((continuous_abs.pow p).measurable.aestronglyMeasurable)
        (measurable_pi_apply r).aemeasurable).mp (hlaw.map_eq ▸ hi)
    refine ⟨hi', ?_⟩
    have hcomp := hlaw.integral_comp (f := fun t : ℝ ↦ |t| ^ p)
      (continuous_abs.pow p).measurable.aestronglyMeasurable
    exact (show ∫ x, |x r| ^ p ∂gaussEnsembleMeasure S = _ from hcomp).le.trans hbd
  have hdom_int : Integrable (fun x : GoeUpTri N → ℝ ↦
      ((max 1 (N : ℝ)) ^ 2) ^ p *
        ∑ q : Fin N × Fin N, |symmRealMatrixOfCoords x q.1 q.2| ^ p) (gaussEnsembleMeasure S) :=
    (integrable_finsetSum Finset.univ fun q _ ↦ (hterm q).1).const_mul _
  have hint_norm : Integrable (fun x : GoeUpTri N → ℝ ↦ ‖symmRealMatrixOfCoords x‖ ^ p)
      (gaussEnsembleMeasure S) :=
    hdom_int.mono' (((continuous_symmRealMatrixOfCoords N).norm.pow p).aestronglyMeasurable)
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt x)
  refine ⟨hint_norm, ?_⟩
  refine (integral_mono hint_norm hdom_int hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ (hterm q).1]
  have hsum_le : ∑ q : Fin N × Fin N,
      ∫ x, |symmRealMatrixOfCoords x q.1 q.2| ^ p ∂gaussEnsembleMeasure S ≤
      (max 1 (N : ℝ)) ^ 2 * ((Real.sqrt b) ^ p * m_std) := by
    calc ∑ q : Fin N × Fin N, ∫ x, |symmRealMatrixOfCoords x q.1 q.2| ^ p ∂gaussEnsembleMeasure S
        ≤ ∑ _q : Fin N × Fin N, ((Real.sqrt b) ^ p * m_std) :=
          Finset.sum_le_sum fun q _ ↦ (hterm q).2
      _ = (N : ℝ) ^ 2 * ((Real.sqrt b) ^ p * m_std) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq]
      _ ≤ (max 1 (N : ℝ)) ^ 2 * ((Real.sqrt b) ^ p * m_std) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg N) (le_max_right 1 (N : ℝ)) 2) (by positivity)
  calc ((max 1 (N : ℝ)) ^ 2) ^ p *
        ∑ q : Fin N × Fin N, ∫ x, |symmRealMatrixOfCoords x q.1 q.2| ^ p ∂gaussEnsembleMeasure S
      ≤ ((max 1 (N : ℝ)) ^ 2) ^ p * ((max 1 (N : ℝ)) ^ 2 * ((Real.sqrt b) ^ p * m_std)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (max 1 (N : ℝ)) ^ (2 * p + 2) * (Real.sqrt b) ^ p * m_std := by
        rw [← pow_mul, ← mul_assoc, ← pow_add]; ring
    _ ≤ M_p := by dsimp only [M_p]; linarith

/-- OU-interpolated variance matrix `e^{-t} • S₀ + (1 - e^{-t}) • goeVarianceMatrix N`. -/
def ouVarianceMatrix {N : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Real.exp (-t) • S₀ + (1 - Real.exp (-t)) • goeVarianceMatrix N

/-- Definitional expansion of `ouVarianceMatrix`. -/
theorem ouVarianceMatrix_def {N : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    ouVarianceMatrix S₀ t = Real.exp (-t) • S₀ + (1 - Real.exp (-t)) • goeVarianceMatrix N := (rfl)

/-- At `t = 0`, `ouVarianceMatrix S₀ 0 = S₀`. -/
@[simp] theorem ouVarianceMatrix_zero {N : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) :
    ouVarianceMatrix S₀ 0 = S₀ := by simp [ouVarianceMatrix_def]

/-- For `S₀ = goeVarianceMatrix N`, `ouVarianceMatrix` is constant in `t`. -/
@[simp] theorem ouVarianceMatrix_goe (N : ℕ) (t : ℝ) :
    ouVarianceMatrix (goeVarianceMatrix N) t = goeVarianceMatrix N := by
  rw [ouVarianceMatrix_def, ← add_smul, add_sub_cancel, one_smul]

/-- Uniform entrywise bounds for `ouVarianceMatrix S₀ t` when `t ≥ 0` and `a ≤ S₀ i j ≤ b`. -/
theorem ouVarianceMatrix_bounds {N : ℕ} {S₀ : Matrix (Fin N) (Fin N) ℝ}
    {a b t : ℝ} (ht : 0 ≤ t) (hS₀ : ∀ i j : Fin N, a ≤ S₀ i j ∧ S₀ i j ≤ b) (i j : Fin N) :
    min a (1 / (N : ℝ)) ≤ ouVarianceMatrix S₀ t i j ∧
      ouVarianceMatrix S₀ t i j ≤ max b (2 / (N : ℝ)) := by
  have he_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1e_nn : 0 ≤ 1 - Real.exp (-t) := by linarith
  have hgoe_lo : 1 / (N : ℝ) ≤ goeVarianceMatrix N i j := by
    rw [goeVarianceMatrix_apply]; split_ifs
    · exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)
    · exact le_rfl
  have hgoe_hi : goeVarianceMatrix N i j ≤ 2 / (N : ℝ) := by
    rw [goeVarianceMatrix_apply]; split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)
  rw [ouVarianceMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
  constructor
  · calc min a (1 / (N : ℝ))
        = Real.exp (-t) * min a (1 / (N : ℝ)) + (1 - Real.exp (-t)) * min a (1 / (N : ℝ)) := by ring
      _ ≤ Real.exp (-t) * S₀ i j + (1 - Real.exp (-t)) * goeVarianceMatrix N i j :=
          add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hS₀ i j).1) he_nn)
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hgoe_lo) h1e_nn)
  · calc Real.exp (-t) * S₀ i j + (1 - Real.exp (-t)) * goeVarianceMatrix N i j
        ≤ Real.exp (-t) * max b (2 / (N : ℝ)) + (1 - Real.exp (-t)) * max b (2 / (N : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left ((hS₀ i j).2.trans (le_max_left _ _)) he_nn)
            (mul_le_mul_of_nonneg_left (hgoe_hi.trans (le_max_right _ _)) h1e_nn)
      _ = max b (2 / (N : ℝ)) := by ring

/-- Probability space carrying initial `H₀` coordinates, initial `W₀` GOE coordinates, and `M`
i.i.d. GOE increment coordinates. -/
abbrev CoupledOUSpace (N M : ℕ) : Type :=
  (GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) × (Fin M → (Fin N × Fin N → ℝ))

/-- Product probability measure on `CoupledOUSpace N M`. -/
def coupledOUMeasure {N : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) (M : ℕ) :
    Measure (CoupledOUSpace N M) :=
  (gaussEnsembleMeasure S₀).prod
    ((gaussianMatrixMeasure N).prod (Measure.pi fun _ : Fin M ↦ gaussianMatrixMeasure N))

/-- Definitional expansion of `coupledOUMeasure`. -/
theorem coupledOUMeasure_def {N : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) (M : ℕ) :
    coupledOUMeasure S₀ M =
      (gaussEnsembleMeasure S₀).prod
        ((gaussianMatrixMeasure N).prod (Measure.pi fun _ : Fin M ↦ gaussianMatrixMeasure N)) :=
  (rfl)

/-- `coupledOUMeasure S₀ M` is a probability measure. -/
instance isProbabilityMeasure_coupledOUMeasure {N : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) (M : ℕ) :
    IsProbabilityMeasure (coupledOUMeasure S₀ M) := by
  rw [coupledOUMeasure_def]; infer_instance

/-- First coupled OU matrix trajectory `H_k` (`k = 0, …, M`) driven by rotated GOE increments. -/
def coupledOUH {N : ℕ} (T : ℝ) (M : ℕ) :
    ℕ → CoupledOUSpace N M → Matrix (Fin N) (Fin N) ℝ
  | 0, ω => symmRealMatrixOfCoords ω.1
  | k + 1, ω =>
    let prev := coupledOUH T M k ω
    if hk : k < M then
      let h := T / (M : ℝ)
      let U := measurableEigenbasis prev
      Real.exp (-h / 2) • prev +
        Real.sqrt (1 - Real.exp (-h)) • (U * goeScaledMatrix N (ω.2.2 ⟨k, hk⟩) * Uᵀ)
    else prev

/-- Second coupled OU matrix trajectory `W_k` (`k = 0, …, M`), stationary GOE driven by the same
eigenbasis-coupled GOE increments `ΔG_k`. -/
def coupledOUW {N : ℕ} (T : ℝ) (M : ℕ) :
    ℕ → CoupledOUSpace N M → Matrix (Fin N) (Fin N) ℝ
  | 0, ω => goeScaledMatrix N ω.2.1
  | k + 1, ω =>
    let prev := coupledOUW T M k ω
    if hk : k < M then
      let h := T / (M : ℝ)
      let V := measurableEigenbasis prev
      Real.exp (-h / 2) • prev +
        Real.sqrt (1 - Real.exp (-h)) • (V * goeScaledMatrix N (ω.2.2 ⟨k, hk⟩) * Vᵀ)
    else prev

/-- Step-zero identity for `coupledOUH`. -/
@[simp] theorem coupledOUH_zero {N : ℕ} (T : ℝ) (M : ℕ) (ω : CoupledOUSpace N M) :
    coupledOUH T M 0 ω = symmRealMatrixOfCoords ω.1 := (rfl)

/-- Step-zero identity for `coupledOUW`. -/
@[simp] theorem coupledOUW_zero {N : ℕ} (T : ℝ) (M : ℕ) (ω : CoupledOUSpace N M) :
    coupledOUW T M 0 ω = goeScaledMatrix N ω.2.1 := (rfl)

/-- Recursive step identity for `coupledOUH` (`k < M`). -/
theorem coupledOUH_succ {N : ℕ} (T : ℝ) {M k : ℕ} (hk : k < M) (ω : CoupledOUSpace N M) :
    coupledOUH T M (k + 1) ω =
      let h := T / (M : ℝ)
      let U := measurableEigenbasis (coupledOUH T M k ω)
      Real.exp (-h / 2) • coupledOUH T M k ω +
        Real.sqrt (1 - Real.exp (-h)) • (U * goeScaledMatrix N (ω.2.2 ⟨k, hk⟩) * Uᵀ) := by
  simp [coupledOUH, hk]

/-- Recursive step identity for `coupledOUW` (`k < M`). -/
theorem coupledOUW_succ {N : ℕ} (T : ℝ) {M k : ℕ} (hk : k < M) (ω : CoupledOUSpace N M) :
    coupledOUW T M (k + 1) ω =
      let h := T / (M : ℝ)
      let V := measurableEigenbasis (coupledOUW T M k ω)
      Real.exp (-h / 2) • coupledOUW T M k ω +
        Real.sqrt (1 - Real.exp (-h)) • (V * goeScaledMatrix N (ω.2.2 ⟨k, hk⟩) * Vᵀ) := by
  simp [coupledOUW, hk]

/-- `coupledOUH T M k ω` is symmetric (`IsHermitian`) for all `k, ω`. -/
theorem isHermitian_coupledOUH {N : ℕ} (T : ℝ) (M : ℕ) :
    ∀ k ω, (coupledOUH (N := N) T M k ω).IsHermitian
  | 0, ω => isHermitian_symmRealMatrixOfCoords ω.1
  | k + 1, ω => by
    by_cases hk : k < M
    · rw [coupledOUH_succ T hk]
      exact ((isHermitian_coupledOUH T M k ω).smul (by simp [IsSelfAdjoint])).add
        ((isHermitian_conj_orthogonal (isHermitian_goeScaledMatrix N _)).smul
          (by simp [IsSelfAdjoint]))
    · simpa [coupledOUH, hk] using isHermitian_coupledOUH T M k ω

/-- `coupledOUW T M k ω` is symmetric (`IsHermitian`) for all `k, ω`. -/
theorem isHermitian_coupledOUW {N : ℕ} (T : ℝ) (M : ℕ) :
    ∀ k ω, (coupledOUW (N := N) T M k ω).IsHermitian
  | 0, ω => isHermitian_goeScaledMatrix N ω.2.1
  | k + 1, ω => by
    by_cases hk : k < M
    · rw [coupledOUW_succ T hk]
      exact ((isHermitian_coupledOUW T M k ω).smul (by simp [IsSelfAdjoint])).add
        ((isHermitian_conj_orthogonal (isHermitian_goeScaledMatrix N _)).smul
          (by simp [IsSelfAdjoint]))
    · simpa [coupledOUW, hk] using isHermitian_coupledOUW T M k ω

section CoupledOULawHelpers

private lemma measurable_const_smul_mat {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {f : Ω → Matrix (Fin N) (Fin N) ℝ} (c : ℝ) (hf : Measurable f) :
    Measurable (fun ω ↦ c • f ω) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_const.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf))

private lemma measurable_ou_step_map {N : ℕ} (h : ℝ) :
    Measurable (fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
      Real.exp (-h / 2) • p.1 +
        Real.sqrt (1 - Real.exp (-h)) •
          (measurableEigenbasis p.1 * goeScaledMatrix N p.2 * (measurableEigenbasis p.1)ᵀ)) := by
  have hU : Measurable fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
      measurableEigenbasis p.1 := (measurable_measurableEigenbasis N).comp measurable_fst
  have hUT : Measurable fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
      (measurableEigenbasis p.1)ᵀ :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hU)
  have hG : Measurable fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
      goeScaledMatrix N p.2 := (measurable_goeScaledMatrix N).comp measurable_snd
  exact (measurable_const_smul_mat _ measurable_fst).add
    (measurable_const_smul_mat _ ((hU.mul hG).mul hUT))

private lemma measurableSet_min_gap_lt (N : ℕ) (δ : ℝ) :
    MeasurableSet {A : Matrix (Fin N) (Fin N) ℝ |
      ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ} := by
  have heq : {A : Matrix (Fin N) (Fin N) ℝ |
      ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ} =
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j),
        {A : Matrix (Fin N) (Fin N) ℝ |
          |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ} := by
    ext A; simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_lt (continuous_abs.measurable.comp
      (((measurable_pi_apply i).comp (measurable_realSortedEigenvalues N)).sub
        ((measurable_pi_apply j).comp (measurable_realSortedEigenvalues N))))
      measurable_const

private lemma ae_strictAnti_of_repulsion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} {X : Ω → Matrix (Fin N) (Fin N) ℝ} {C : ℝ}
    (hrep : ∀ δ : ℝ, 0 < δ → μ.real
      {ω | ∃ i j : Fin N, i ≠ j ∧
        |realSortedEigenvalues (X ω) i - realSortedEigenvalues (X ω) j| < δ} ≤ C * δ ^ 2) :
    ∀ᵐ ω ∂μ, StrictAnti (realSortedEigenvalues (X ω)) := by
  let S := {ω | ¬ StrictAnti (realSortedEigenvalues (X ω))}
  have hnull : μ S = 0 := by
    let B (n : ℕ) : Set Ω :=
      {ω | ∃ i j : Fin N, i ≠ j ∧
        |realSortedEigenvalues (X ω) i - realSortedEigenvalues (X ω) j| <
          1 / ((n + 1 : ℕ) : ℝ)}
    have hsub : S ⊆ ⋂ n : ℕ, B n := by
      intro ω hω; rw [Set.mem_iInter]; intro n
      have hnot : ¬ ∀ i j : Fin N, i < j →
          realSortedEigenvalues (X ω) j < realSortedEigenvalues (X ω) i := hω
      push Not at hnot; obtain ⟨i, j, hij, hge⟩ := hnot
      have hle := realSortedEigenvalues_antitone (X ω) hij.le
      have heq : realSortedEigenvalues (X ω) i = realSortedEigenvalues (X ω) j :=
        le_antisymm hge hle
      exact ⟨i, j, hij.ne, by rw [heq, sub_self, abs_zero]; positivity⟩
    have hle_all (n : ℕ) : μ.real S ≤ C * (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 :=
      (measureReal_mono (hsub.trans (Set.iInter_subset B n))).trans (hrep _ (by positivity))
    have hreal0 : μ.real S = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      by_contra hpos; push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (C / μ.real S))
      have h1 := hle_all n
      have hC_nn : 0 ≤ C := by
        have h0 := hle_all 0
        have : (1 / ((0 + 1 : ℕ) : ℝ)) ^ 2 = 1 := by norm_num
        rw [this, mul_one] at h0; linarith
      have hlt : Real.sqrt (C / μ.real S) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsq : C / μ.real S < ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (div_nonneg hC_nn hpos.le)] at this
      rw [div_lt_iff₀ hpos] at hsq
      have hinv : C * (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 = C / ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
      rw [hinv, le_div_iff₀ (by positivity)] at h1; linarith
    rwa [measureReal_eq_zero_iff (measure_ne_top _ _)] at hreal0
  exact ae_iff.mpr hnull

private lemma coupledOU_inc_law {N M k : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) (hk : k < M) :
    (coupledOUMeasure S₀ M).map (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) =
      gaussianMatrixMeasure N := by
  have hm_ev : Measurable (fun g : Fin M → (Fin N × Fin N → ℝ) ↦ g ⟨k, hk⟩) :=
    measurable_pi_apply (⟨k, hk⟩ : Fin M)
  have hcomp : (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) =
      (fun g : Fin M → (Fin N × Fin N → ℝ) ↦ g ⟨k, hk⟩) ∘ (Prod.snd ∘ Prod.snd) := rfl
  rw [hcomp, ← Measure.map_map hm_ev (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd, coupledOUMeasure_def,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul,
    (measurePreserving_eval (fun _ : Fin M ↦ gaussianMatrixMeasure N) ⟨k, hk⟩).map_eq]

private lemma coupledOU_factors_past {N : ℕ} (T : ℝ) (M : ℕ) :
    ∀ k : ℕ, ∃ (fH fW : (GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) ×
        ({j : Fin M // j.val < k} → (Fin N × Fin N → ℝ)) → Matrix (Fin N) (Fin N) ℝ),
      Measurable fH ∧ Measurable fW ∧
      (∀ ω : CoupledOUSpace N M,
        coupledOUH T M k ω = fH (ω.1, ω.2.1, fun j ↦ ω.2.2 j.val)) ∧
      (∀ ω : CoupledOUSpace N M,
        coupledOUW T M k ω = fW (ω.1, ω.2.1, fun j ↦ ω.2.2 j.val))
  | 0 =>
    ⟨fun p ↦ symmRealMatrixOfCoords p.1, fun p ↦ goeScaledMatrix N p.2.1,
      (continuous_symmRealMatrixOfCoords N).measurable.comp measurable_fst,
      (measurable_goeScaledMatrix N).comp (measurable_fst.comp measurable_snd),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  | k + 1 => by
    obtain ⟨fH, fW, hfH, hfW, heqH, heqW⟩ := coupledOU_factors_past T M k
    let res : ((GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) ×
        ({j : Fin M // j.val < k + 1} → (Fin N × Fin N → ℝ))) →
        ((GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) ×
        ({j : Fin M // j.val < k} → (Fin N × Fin N → ℝ))) :=
      fun p ↦ (p.1, p.2.1, fun j ↦ p.2.2 ⟨j.val, Nat.lt_succ_of_lt j.property⟩)
    have hres_m : Measurable res :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (Measurable.of_eval fun j ↦
          (measurable_pi_apply
              (⟨j.val, Nat.lt_succ_of_lt j.property⟩ : {j : Fin M // j.val < k + 1})).comp
            (measurable_snd.comp measurable_snd)))
    by_cases hk : k < M
    · let h := T / (M : ℝ)
      let inc : ((GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) ×
          ({j : Fin M // j.val < k + 1} → (Fin N × Fin N → ℝ))) → (Fin N × Fin N → ℝ) :=
        fun p ↦ p.2.2 ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
      have hinc_m : Measurable inc :=
        (measurable_pi_apply (⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ : {j : Fin M // j.val < k + 1})).comp
          (measurable_snd.comp measurable_snd)
      let step := fun q : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
        Real.exp (-h / 2) • q.1 +
          Real.sqrt (1 - Real.exp (-h)) •
            (measurableEigenbasis q.1 * goeScaledMatrix N q.2 * (measurableEigenbasis q.1)ᵀ)
      refine ⟨fun p ↦ step (fH (res p), inc p), fun p ↦ step (fW (res p), inc p),
        (measurable_ou_step_map h).comp ((hfH.comp hres_m).prodMk hinc_m),
        (measurable_ou_step_map h).comp ((hfW.comp hres_m).prodMk hinc_m),
        fun ω ↦ by rw [coupledOUH_succ T hk, heqH ω],
        fun ω ↦ by rw [coupledOUW_succ T hk, heqW ω]⟩
    · refine ⟨fH ∘ res, fW ∘ res, hfH.comp hres_m, hfW.comp hres_m,
        fun ω ↦ by simp [coupledOUH, hk, heqH ω, res],
        fun ω ↦ by simp [coupledOUW, hk, heqW ω, res]⟩

private lemma indepFun_past_future_coord {N M k : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) (hk : k < M) :
    IndepFun
      (fun ω : CoupledOUSpace N M ↦ (ω.1, ω.2.1, fun j : {j : Fin M // j.val < k} ↦ ω.2.2 j.val))
      (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) (coupledOUMeasure S₀ M) := by
  let μ := coupledOUMeasure S₀ M
  let X (ω : CoupledOUSpace N M) := (ω.1, ω.2.1, fun j : {j : Fin M // j.val < k} ↦ ω.2.2 j.val)
  let Y (ω : CoupledOUSpace N M) := ω.2.2 ⟨k, hk⟩
  have hXm : Measurable X :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun j ↦ (measurable_pi_apply j.val).comp
        (measurable_snd.comp measurable_snd)))
  have hYm : Measurable Y :=
    (measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_snd.comp measurable_snd)
  rw [indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable]
  let ν_past : Measure ((GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) ×
      ({j : Fin M // j.val < k} → (Fin N × Fin N → ℝ))) :=
    (gaussEnsembleMeasure S₀).prod
      ((gaussianMatrixMeasure N).prod (Measure.pi fun _ : {j : Fin M // j.val < k} ↦
        gaussianMatrixMeasure N))
  let splitG : (Fin M → (Fin N × Fin N → ℝ)) →
      ({j : Fin M // j.val < k} → (Fin N × Fin N → ℝ)) × (Fin N × Fin N → ℝ) :=
    fun g ↦ ((fun j : {j : Fin M // j.val < k} ↦ g j.val), g ⟨k, hk⟩)
  have hsplitG_m : Measurable splitG :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.val).prodMk
      (measurable_pi_apply (⟨k, hk⟩ : Fin M))
  have hpi_split : (Measure.pi fun _ : Fin M ↦ gaussianMatrixMeasure N).map splitG =
      (Measure.pi fun _ : {j : Fin M // j.val < k} ↦ gaussianMatrixMeasure N).prod
        (gaussianMatrixMeasure N) := by
    let p_pred : Fin M → Prop := fun j ↦ j.val < k
    have hmp := measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin M ↦ gaussianMatrixMeasure N) p_pred
    let evalk : ({j : Fin M // ¬ j.val < k} → (Fin N × Fin N → ℝ)) → (Fin N × Fin N → ℝ) :=
      fun h ↦ h ⟨⟨k, hk⟩, not_lt.mpr le_rfl⟩
    have hcomp : splitG = Prod.map id evalk ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ (Fin N × Fin N → ℝ)) p_pred := rfl
    have hevalk_m : Measurable evalk := measurable_pi_apply _
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap hevalk_m)
      (MeasurableEquiv.piEquivPiSubtypeProd _ p_pred).measurable, hmp.map_eq,
      ← Measure.map_prod_map _ _ measurable_id hevalk_m, Measure.map_id,
      (measurePreserving_eval (fun _ : {j : Fin M // ¬ j.val < k} ↦ gaussianMatrixMeasure N)
        ⟨⟨k, hk⟩, not_lt.mpr le_rfl⟩).map_eq]
  have hmap_XY : μ.map (fun ω ↦ (X ω, Y ω)) = ν_past.prod (gaussianMatrixMeasure N) := by
    let rearr : ((GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) ×
        (({j : Fin M // j.val < k} → (Fin N × Fin N → ℝ)) × (Fin N × Fin N → ℝ))) →
        ((GoeUpTri N → ℝ) × (Fin N × Fin N → ℝ) ×
          ({j : Fin M // j.val < k} → (Fin N × Fin N → ℝ))) × (Fin N × Fin N → ℝ) :=
      fun p ↦ ((p.1, p.2.1, p.2.2.1), p.2.2.2)
    have hrearr_m : Measurable rearr := by fun_prop
    have hcomp : (fun ω : CoupledOUSpace N M ↦ (X ω, Y ω)) =
        rearr ∘ Prod.map id (Prod.map id splitG) := rfl
    rw [hcomp, ← Measure.map_map hrearr_m (measurable_id.prodMap (measurable_id.prodMap hsplitG_m))]
    dsimp only [μ]
    rw [coupledOUMeasure_def,
      ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hsplitG_m),
      Measure.map_id, ← Measure.map_prod_map _ _ measurable_id hsplitG_m,
      Measure.map_id, hpi_split]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hrearr_m (hs.prod ht), Measure.prod_apply (hrearr_m (hs.prod ht))]
    have hinner1 (a : GoeUpTri N → ℝ) :
        ((gaussianMatrixMeasure N).prod
          ((Measure.pi fun _ : {j : Fin M // j.val < k} ↦ gaussianMatrixMeasure N).prod
            (gaussianMatrixMeasure N)))
          (Prod.mk a ⁻¹' (rearr ⁻¹' (s ×ˢ t))) =
        ((gaussianMatrixMeasure N).prod
          (Measure.pi fun _ : {j : Fin M // j.val < k} ↦ gaussianMatrixMeasure N))
          (Prod.mk a ⁻¹' s) * (gaussianMatrixMeasure N) t := by
      have hm_sec : MeasurableSet (Prod.mk a ⁻¹' (rearr ⁻¹' (s ×ˢ t))) :=
        measurable_prodMk_left (hrearr_m (hs.prod ht))
      rw [Measure.prod_apply hm_sec, Measure.prod_apply (measurable_prodMk_left hs),
        ← lintegral_mul_const _ (measurable_measure_prodMk_left (measurable_prodMk_left hs))]
      refine lintegral_congr fun b ↦ ?_
      have hsec2 : Prod.mk b ⁻¹' (Prod.mk a ⁻¹' (rearr ⁻¹' (s ×ˢ t))) =
          (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' s)) ×ˢ t := by ext ⟨c, d⟩; simp [rearr]
      rw [hsec2, Measure.prod_prod]
    simp_rw [hinner1]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), ← Measure.prod_apply hs]
  have hmap_X : μ.map X = ν_past := by
    have : X = Prod.fst ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [this, ← Measure.map_map measurable_fst (hXm.prodMk hYm), hmap_XY, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hmap_Y : μ.map Y = gaussianMatrixMeasure N := by
    have : Y = Prod.snd ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [this, ← Measure.map_map measurable_snd (hXm.prodMk hYm), hmap_XY, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [hmap_XY, hmap_X, hmap_Y]

private lemma map_ou_step_orthogonal_invariance {N : ℕ}
    (ν : Measure (Matrix (Fin N) (Fin N) ℝ)) (h : ℝ) :
    (ν.prod (gaussianMatrixMeasure N)).map
        (fun p ↦ Real.exp (-h / 2) • p.1 +
          Real.sqrt (1 - Real.exp (-h)) •
            (measurableEigenbasis p.1 * goeScaledMatrix N p.2 * (measurableEigenbasis p.1)ᵀ)) =
      (ν.prod (gaussianMatrixMeasure N)).map
        (fun p ↦ Real.exp (-h / 2) • p.1 +
          Real.sqrt (1 - Real.exp (-h)) • goeScaledMatrix N p.2) := by
  have hm1 := measurable_ou_step_map (N := N) h
  have hm2 : Measurable (fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
      Real.exp (-h / 2) • p.1 + Real.sqrt (1 - Real.exp (-h)) • goeScaledMatrix N p.2) :=
    (measurable_const_smul_mat _ measurable_fst).add
      (measurable_const_smul_mat _ ((measurable_goeScaledMatrix N).comp measurable_snd))
  ext E hE
  rw [Measure.map_apply hm1 hE, Measure.map_apply hm2 hE,
    Measure.prod_apply (hm1 hE), Measure.prod_apply (hm2 hE)]
  refine lintegral_congr fun A ↦ ?_
  let fA : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun Y ↦ Real.exp (-h / 2) • A + Real.sqrt (1 - Real.exp (-h)) • Y
  have hfA : Measurable fA := measurable_const.add (measurable_const_smul_mat _ measurable_id)
  have h1 : Prod.mk A ⁻¹' ((fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
      Real.exp (-h / 2) • p.1 + Real.sqrt (1 - Real.exp (-h)) •
        (measurableEigenbasis p.1 * goeScaledMatrix N p.2 * (measurableEigenbasis p.1)ᵀ)) ⁻¹' E) =
      (fun g ↦ measurableEigenbasis A * goeScaledMatrix N g * (measurableEigenbasis A)ᵀ) ⁻¹'
        (fA ⁻¹' E) := rfl
  have h2 : Prod.mk A ⁻¹' ((fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
      Real.exp (-h / 2) • p.1 + Real.sqrt (1 - Real.exp (-h)) • goeScaledMatrix N p.2) ⁻¹' E) =
      goeScaledMatrix N ⁻¹' (fA ⁻¹' E) := rfl
  have hm_conj : Measurable (fun g ↦
      measurableEigenbasis A * goeScaledMatrix N g * (measurableEigenbasis A)ᵀ) :=
    (measurable_const.mul (measurable_goeScaledMatrix N)).mul measurable_const
  rw [h1, h2, ← Measure.map_apply hm_conj (hfA hE),
    ← Measure.map_apply (measurable_goeScaledMatrix N) (hfA hE),
    map_conj_goeScaledMatrix N (measurableEigenbasis_mem_orthogonalGroup A)]

private lemma map_ou_step_gaussEnsemble {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : ∀ i j : Fin N, 0 ≤ S i j) {h : ℝ} (hh : 0 ≤ h) :
    (((gaussEnsembleMeasure S).map symmRealMatrixOfCoords).prod
        (gaussianMatrixMeasure N)).map
        (fun p ↦ Real.exp (-h / 2) • p.1 +
          Real.sqrt (1 - Real.exp (-h)) • goeScaledMatrix N p.2) =
      (gaussEnsembleMeasure (Real.exp (-h) • S + (1 - Real.exp (-h)) • goeVarianceMatrix N)).map
        symmRealMatrixOfCoords := by
  have he_nn : 0 ≤ Real.exp (-h) := (Real.exp_pos _).le
  have h1e_nn : 0 ≤ 1 - Real.exp (-h) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -h ≤ 0)]
  set α := Real.exp (-h / 2)
  set β := Real.sqrt (1 - Real.exp (-h))
  have hα_sq : α ^ 2 = Real.exp (-h) := by dsimp only [α]; rw [← exp_natCast_mul]; congr 1; ring
  have hβ_sq : β ^ 2 = 1 - Real.exp (-h) := Real.sq_sqrt h1e_nn
  let addM : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun q ↦ α • q.1 + β • q.2
  have haddM_m : Measurable addM :=
    (measurable_const_smul_mat _ measurable_fst).add (measurable_const_smul_mat _ measurable_snd)
  have hstep1 : (((gaussEnsembleMeasure S).map symmRealMatrixOfCoords).prod
      ((gaussianMatrixMeasure N).map (goeScaledMatrix N))).map addM =
      (((gaussEnsembleMeasure S).map symmRealMatrixOfCoords).prod (gaussianMatrixMeasure N)).map
      (fun p ↦ α • p.1 + β • goeScaledMatrix N p.2) := by
    rw [← Measure.map_id (μ := (gaussEnsembleMeasure S).map symmRealMatrixOfCoords),
      Measure.map_prod_map _ _ measurable_id (measurable_goeScaledMatrix N),
      Measure.map_map haddM_m (measurable_id.prodMap (measurable_goeScaledMatrix N)),
      Measure.map_id]; rfl
  rw [← hstep1, ← gaussEnsembleMeasure_goe_map_real_eq N,
    Measure.map_prod_map _ _ (continuous_symmRealMatrixOfCoords N).measurable
      (continuous_symmRealMatrixOfCoords N).measurable,
    Measure.map_map haddM_m ((continuous_symmRealMatrixOfCoords N).measurable.prodMap
      (continuous_symmRealMatrixOfCoords N).measurable)]
  let linCoord : ℝ × ℝ → ℝ := fun z ↦ α * z.1 + β * z.2
  have hlin_m : Measurable linCoord := by fun_prop
  let xyMap : (GoeUpTri N → ℝ) × (GoeUpTri N → ℝ) → GoeUpTri N → ℝ :=
    fun xy p ↦ linCoord (xy.1 p, xy.2 p)
  have hxy_m : Measurable xyMap :=
    Measurable.of_eval fun p ↦ hlin_m.comp
      (((measurable_pi_apply p).comp measurable_fst).prodMk
        ((measurable_pi_apply p).comp measurable_snd))
  have hcomp : addM ∘ Prod.map symmRealMatrixOfCoords symmRealMatrixOfCoords =
      symmRealMatrixOfCoords ∘ xyMap := by
    funext ⟨x, y⟩; ext i j
    by_cases hij : i ≤ j
    · simp [addM, xyMap, linCoord, symmRealMatrixOfCoords_apply_of_le _ hij]
    · simp [addM, xyMap, linCoord, symmRealMatrixOfCoords_apply_of_gt _ (lt_of_not_ge hij)]
  rw [hcomp, ← Measure.map_map (continuous_symmRealMatrixOfCoords N).measurable hxy_m]
  congr 1
  let μ₁ (p : GoeUpTri N) := gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2))
  let μ₂ (p : GoeUpTri N) := gaussianReal 0 (Real.toNNReal (goeVarianceMatrix N p.val.1 p.val.2))
  let pairMap : (GoeUpTri N → ℝ) × (GoeUpTri N → ℝ) → GoeUpTri N → ℝ × ℝ :=
    fun xy p ↦ (xy.1 p, xy.2 p)
  have hpair_m : Measurable pairMap :=
    Measurable.of_eval fun p ↦ ((measurable_pi_apply p).comp measurable_fst).prodMk
      ((measurable_pi_apply p).comp measurable_snd)
  have hprod_pi : ((Measure.pi μ₁).prod (Measure.pi μ₂)).map pairMap =
      Measure.pi fun p : GoeUpTri N ↦ (μ₁ p).prod (μ₂ p) :=
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (GoeUpTri N) μ₁ μ₂).symm).map_eq
  rw [gaussEnsembleMeasure_def, gaussEnsembleMeasure_def, gaussEnsembleMeasure_def]
  have hlin_pi : Measurable (fun z : GoeUpTri N → ℝ × ℝ ↦ fun p ↦ linCoord (z p)) :=
    Measurable.of_eval fun p ↦ hlin_m.comp (measurable_pi_apply p)
  have hcomp2 : xyMap = (fun z : GoeUpTri N → ℝ × ℝ ↦ fun p ↦ linCoord (z p)) ∘ pairMap := rfl
  rw [hcomp2, ← Measure.map_map hlin_pi hpair_m, hprod_pi,
    Measure.pi_map_pi (f := fun _ : GoeUpTri N ↦ linCoord) (fun _ ↦ hlin_m.aemeasurable)]
  congr 1; funext p
  have hfac : linCoord = (fun z : ℝ × ℝ ↦ z.1 + z.2) ∘
      Prod.map (fun a : ℝ ↦ α * a) (fun b : ℝ ↦ β * b) := rfl
  rw [hfac, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero]
  change (gaussianReal 0 _ ∗ gaussianReal 0 _) = _
  rw [gaussianReal_conv_gaussianReal, zero_add]
  congr 1; apply NNReal.eq
  have hgoe_nn : 0 ≤ goeVarianceMatrix N p.val.1 p.val.2 := by
    rw [goeVarianceMatrix_apply]; split_ifs <;> positivity
  have hcomb_nn :
      0 ≤ Real.exp (-h) * S p.val.1 p.val.2 +
          (1 - Real.exp (-h)) * goeVarianceMatrix N p.val.1 p.val.2 :=
    add_nonneg (mul_nonneg he_nn (hS p.val.1 p.val.2)) (mul_nonneg h1e_nn hgoe_nn)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, hα_sq, hβ_sq,
    Real.coe_toNNReal _ (hS p.val.1 p.val.2), Real.coe_toNNReal _ hgoe_nn,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Real.coe_toNNReal _ hcomb_nn]

end CoupledOULawHelpers

/-- `coupledOUH T M k` is measurable for all `k`. -/
@[fun_prop] theorem measurable_coupledOUH {N : ℕ} (T : ℝ) (M : ℕ) :
    ∀ k, Measurable (coupledOUH (N := N) T M k)
  | 0 => (continuous_symmRealMatrixOfCoords N).measurable.comp measurable_fst
  | k + 1 => by
    by_cases hk : k < M
    · have hcomp : coupledOUH (N := N) T M (k + 1) =
          (fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
            Real.exp (-(T / (M : ℝ)) / 2) • p.1 +
              Real.sqrt (1 - Real.exp (-(T / (M : ℝ)))) •
                (measurableEigenbasis p.1 * goeScaledMatrix N p.2 *
                  (measurableEigenbasis p.1)ᵀ)) ∘
            (fun ω : CoupledOUSpace N M ↦ (coupledOUH T M k ω, ω.2.2 ⟨k, hk⟩)) := by
        funext ω; exact coupledOUH_succ T hk ω
      rw [hcomp]
      exact (measurable_ou_step_map (T / (M : ℝ))).comp ((measurable_coupledOUH T M k).prodMk
        ((measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_snd.comp measurable_snd)))
    · have heq : coupledOUH (N := N) T M (k + 1) = coupledOUH T M k := by
        funext ω; simp [coupledOUH, hk]
      rw [heq]; exact measurable_coupledOUH T M k

/-- `coupledOUW T M k` is measurable for all `k`. -/
@[fun_prop] theorem measurable_coupledOUW {N : ℕ} (T : ℝ) (M : ℕ) :
    ∀ k, Measurable (coupledOUW (N := N) T M k)
  | 0 => (measurable_goeScaledMatrix N).comp (measurable_fst.comp measurable_snd)
  | k + 1 => by
    by_cases hk : k < M
    · have hcomp : coupledOUW (N := N) T M (k + 1) =
          (fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
            Real.exp (-(T / (M : ℝ)) / 2) • p.1 +
              Real.sqrt (1 - Real.exp (-(T / (M : ℝ)))) •
                (measurableEigenbasis p.1 * goeScaledMatrix N p.2 *
                  (measurableEigenbasis p.1)ᵀ)) ∘
            (fun ω : CoupledOUSpace N M ↦ (coupledOUW T M k ω, ω.2.2 ⟨k, hk⟩)) := by
        funext ω; exact coupledOUW_succ T hk ω
      rw [hcomp]
      exact (measurable_ou_step_map (T / (M : ℝ))).comp ((measurable_coupledOUW T M k).prodMk
        ((measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_snd.comp measurable_snd)))
    · have heq : coupledOUW (N := N) T M (k + 1) = coupledOUW T M k := by
        funext ω; simp [coupledOUW, hk]
      rw [heq]; exact measurable_coupledOUW T M k

/-- Step independence: for `k < M`, the current coupled state `(H_k, W_k)` is independent of the
`k`-th GOE increment coordinate `ω.2.2 ⟨k, hk⟩` under `coupledOUMeasure S₀ M`. -/
theorem indepFun_coupledOU_step {N M k : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) (T : ℝ) (hk : k < M) :
    IndepFun (fun ω : CoupledOUSpace N M ↦ (coupledOUH T M k ω, coupledOUW T M k ω))
      (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) (coupledOUMeasure S₀ M) := by
  obtain ⟨fH, fW, hfH, hfW, heqH, heqW⟩ := coupledOU_factors_past (N := N) T M k
  have hcomp : (fun ω : CoupledOUSpace N M ↦ (coupledOUH T M k ω, coupledOUW T M k ω)) =
      (fun p ↦ (fH p, fW p)) ∘
        (fun ω : CoupledOUSpace N M ↦
          (ω.1, ω.2.1, fun j : {j : Fin M // j.val < k} ↦ ω.2.2 j.val)) := by
    funext ω; simp [heqH ω, heqW ω]
  rw [hcomp]
  exact (indepFun_past_future_coord S₀ hk).comp (hfH.prodMk hfW) measurable_id

/-- **Exact marginal law of `coupledOUH T M k`**: for all `k ≤ M`, `H_k` has the exact law of
`symmRealMatrixOfCoords` under `gaussEnsembleMeasure (ouVarianceMatrix S₀ (k * (T / M)))`. -/
theorem law_coupledOUH {N M : ℕ} {S₀ : Matrix (Fin N) (Fin N) ℝ}
    (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j) {T : ℝ} (hT : 0 ≤ T) (hM : 1 ≤ M) :
    ∀ k ≤ M, (coupledOUMeasure S₀ M).map (coupledOUH T M k) =
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ ((k : ℝ) * (T / (M : ℝ))))).map
        symmRealMatrixOfCoords
  | 0, _ => by
    have hcomp : coupledOUH (N := N) T M 0 = symmRealMatrixOfCoords ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (continuous_symmRealMatrixOfCoords N).measurable measurable_fst,
      coupledOUMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
    simp
  | k + 1, hkM => by
    have hk : k < M := Nat.lt_of_succ_le hkM
    have ih := law_coupledOUH hS₀ hT hM k (Nat.le_of_lt hk)
    let h := T / (M : ℝ)
    have hh : 0 ≤ h := div_nonneg hT (Nat.cast_nonneg M)
    have hind : IndepFun (coupledOUH (N := N) T M k)
        (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) (coupledOUMeasure S₀ M) :=
      (indepFun_coupledOU_step S₀ T hk).comp measurable_fst measurable_id
    have hm_k : Measurable (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) :=
      (measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_snd.comp measurable_snd)
    have hpair_law : (coupledOUMeasure S₀ M).map
        (fun ω : CoupledOUSpace N M ↦ (coupledOUH T M k ω, ω.2.2 ⟨k, hk⟩)) =
        ((coupledOUMeasure S₀ M).map (coupledOUH T M k)).prod (gaussianMatrixMeasure N) := by
      have hprod := hind.map_prod_eq_prod_map_map
        (measurable_coupledOUH T M k).aemeasurable hm_k.aemeasurable
      rwa [coupledOU_inc_law S₀ hk] at hprod
    let step : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
      fun p ↦ Real.exp (-h / 2) • p.1 +
        Real.sqrt (1 - Real.exp (-h)) •
          (measurableEigenbasis p.1 * goeScaledMatrix N p.2 * (measurableEigenbasis p.1)ᵀ)
    have hstep_m : Measurable step := measurable_ou_step_map h
    have hcomp : coupledOUH (N := N) T M (k + 1) =
        step ∘ (fun ω : CoupledOUSpace N M ↦ (coupledOUH T M k ω, ω.2.2 ⟨k, hk⟩)) := by
      funext ω; exact coupledOUH_succ T hk ω
    have hSk_nn : ∀ i j : Fin N, 0 ≤ ouVarianceMatrix S₀ ((k : ℝ) * h) i j := fun i j ↦ by
      rw [ouVarianceMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]
      have hgoe_nn : 0 ≤ goeVarianceMatrix N i j := by
        rw [goeVarianceMatrix_apply]; split_ifs <;> positivity
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hS₀ i j))
        (mul_nonneg (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -((k : ℝ) * h) ≤ 0)])
          hgoe_nn)
    rw [hcomp, ← Measure.map_map hstep_m ((measurable_coupledOUH T M k).prodMk hm_k),
      hpair_law, ih, map_ou_step_orthogonal_invariance _ h, map_ou_step_gaussEnsemble hSk_nn hh]
    congr 2
    rw [ouVarianceMatrix_def, ouVarianceMatrix_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hexp : Real.exp (-h) * Real.exp (-((k : ℝ) * h)) = Real.exp (-(((k : ℝ) + 1) * h)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (S₀ i j - goeVarianceMatrix N i j) * hexp

/-- **Exact stationarity of `coupledOUW T M k`**: for every `k ≤ M`, `W_k` has the exact real GOE
law `(gaussianMatrixMeasure N).map (goeScaledMatrix N)`. -/
theorem law_coupledOUW {N M : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hM : 1 ≤ M) :
    ∀ k ≤ M, (coupledOUMeasure S₀ M).map (coupledOUW T M k) =
      (gaussianMatrixMeasure N).map (goeScaledMatrix N)
  | 0, _ => by
    have hcomp : coupledOUW (N := N) T M 0 = goeScaledMatrix N ∘ (Prod.fst ∘ Prod.snd) := rfl
    rw [hcomp,
      ← Measure.map_map (measurable_goeScaledMatrix N) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, coupledOUMeasure_def,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  | k + 1, hkM => by
    have hk : k < M := Nat.lt_of_succ_le hkM
    have ih := law_coupledOUW S₀ hT hM k (Nat.le_of_lt hk)
    let h := T / (M : ℝ)
    have hh : 0 ≤ h := div_nonneg hT (Nat.cast_nonneg M)
    have hind : IndepFun (coupledOUW (N := N) T M k)
        (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) (coupledOUMeasure S₀ M) :=
      (indepFun_coupledOU_step S₀ T hk).comp measurable_snd measurable_id
    have hm_k : Measurable (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) :=
      (measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_snd.comp measurable_snd)
    have hpair_law : (coupledOUMeasure S₀ M).map
        (fun ω : CoupledOUSpace N M ↦ (coupledOUW T M k ω, ω.2.2 ⟨k, hk⟩)) =
        ((coupledOUMeasure S₀ M).map (coupledOUW T M k)).prod (gaussianMatrixMeasure N) := by
      have hprod := hind.map_prod_eq_prod_map_map
        (measurable_coupledOUW T M k).aemeasurable hm_k.aemeasurable
      rwa [coupledOU_inc_law S₀ hk] at hprod
    let step : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
      fun p ↦ Real.exp (-h / 2) • p.1 +
        Real.sqrt (1 - Real.exp (-h)) •
          (measurableEigenbasis p.1 * goeScaledMatrix N p.2 * (measurableEigenbasis p.1)ᵀ)
    have hstep_m : Measurable step := measurable_ou_step_map h
    have hcomp : coupledOUW (N := N) T M (k + 1) =
        step ∘ (fun ω : CoupledOUSpace N M ↦ (coupledOUW T M k ω, ω.2.2 ⟨k, hk⟩)) := by
      funext ω; exact coupledOUW_succ T hk ω
    have hgoe_nn : ∀ i j : Fin N, 0 ≤ goeVarianceMatrix N i j := fun i j ↦ by
      rw [goeVarianceMatrix_apply]; split_ifs <;> positivity
    rw [hcomp, ← Measure.map_map hstep_m ((measurable_coupledOUW T M k).prodMk hm_k),
      hpair_law, ih, ← gaussEnsembleMeasure_goe_map_real_eq N,
      map_ou_step_orthogonal_invariance _ h, map_ou_step_gaussEnsemble hgoe_nn hh,
      ← ouVarianceMatrix_def, ouVarianceMatrix_goe, gaussEnsembleMeasure_goe_map_real_eq N]

/-- Uniform level repulsion for `coupledOUH T M k` across all `k ≤ M` and all `M ≥ 1`. -/
theorem coupledOUH_level_repulsion {N : ℕ} (hN : 1 ≤ N) {S₀ : Matrix (Fin N) (Fin N) ℝ}
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hS₀ : ∀ i j : Fin N, a ≤ S₀ i j ∧ S₀ i j ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 ≤ T → ∀ (M : ℕ), 1 ≤ M → ∀ k ≤ M, ∀ δ : ℝ, 0 < δ →
      (coupledOUMeasure S₀ M).real
        {ω | ∃ i j : Fin N, i ≠ j ∧
          |realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUH T M k ω) j| < δ} ≤
        C * δ ^ 2 := by
  have ha' : 0 < min a (1 / (N : ℝ)) := lt_min ha (div_pos zero_lt_one (Nat.cast_pos.mpr hN))
  have hab' : min a (1 / (N : ℝ)) ≤ max b (2 / (N : ℝ)) :=
    (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  obtain ⟨C, hC, hrep⟩ := gaussEnsembleMeasure_level_repulsion N ha' hab'
  refine ⟨C, hC, fun T hT M hM k hkM δ hδ ↦ ?_⟩
  let E := {A : Matrix (Fin N) (Fin N) ℝ |
    ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ}
  have hE_meas := measurableSet_min_gap_lt N δ
  change (coupledOUMeasure S₀ M).real (coupledOUH T M k ⁻¹' E) ≤ C * δ ^ 2
  rw [measureReal_def, ← Measure.map_apply (measurable_coupledOUH T M k) hE_meas,
    law_coupledOUH (fun i j ↦ ha.le.trans (hS₀ i j).1) hT hM k hkM,
    Measure.map_apply (continuous_symmRealMatrixOfCoords N).measurable hE_meas, ← measureReal_def]
  exact hrep _ (ouVarianceMatrix_bounds (t := (k : ℝ) * (T / (M : ℝ))) (by positivity) hS₀) δ hδ

/-- Uniform level repulsion for `coupledOUW T M k` (exact GOE) across all `k ≤ M` and `M ≥ 1`. -/
theorem coupledOUW_level_repulsion {N : ℕ} (hN : 1 ≤ N) (S₀ : Matrix (Fin N) (Fin N) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 ≤ T → ∀ (M : ℕ), 1 ≤ M → ∀ k ≤ M, ∀ δ : ℝ, 0 < δ →
      (coupledOUMeasure S₀ M).real
        {ω | ∃ i j : Fin N, i ≠ j ∧
          |realSortedEigenvalues (coupledOUW T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) j| < δ} ≤
        C * δ ^ 2 := by
  have ha' : 0 < 1 / (N : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hN)
  have hab' : 1 / (N : ℝ) ≤ 2 / (N : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)
  obtain ⟨C, hC, hrep⟩ := gaussEnsembleMeasure_level_repulsion N ha' hab'
  refine ⟨C, hC, fun T hT M hM k hkM δ hδ ↦ ?_⟩
  let E := {A : Matrix (Fin N) (Fin N) ℝ |
    ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ}
  have hE_meas := measurableSet_min_gap_lt N δ
  change (coupledOUMeasure S₀ M).real (coupledOUW T M k ⁻¹' E) ≤ C * δ ^ 2
  rw [measureReal_def, ← Measure.map_apply (measurable_coupledOUW T M k) hE_meas,
    law_coupledOUW S₀ hT hM k hkM, ← gaussEnsembleMeasure_goe_map_real_eq N,
    Measure.map_apply (continuous_symmRealMatrixOfCoords N).measurable hE_meas, ← measureReal_def]
  exact hrep (goeVarianceMatrix N) (fun i j ↦ by
    rw [goeVarianceMatrix_apply]; split_ifs
    · exact ⟨hab', le_rfl⟩
    · exact ⟨le_rfl, hab'⟩) δ hδ

/-- Almost every `coupledOUH T M k ω` has strictly decreasing (`StrictAnti`) eigenvalues. -/
theorem ae_strictAnti_coupledOUH {N : ℕ} (hN : 1 ≤ N) {S₀ : Matrix (Fin N) (Fin N) ℝ}
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hS₀ : ∀ i j : Fin N, a ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T : ℝ} (hT : 0 ≤ T) {M : ℕ} (hM : 1 ≤ M) {k : ℕ} (hkM : k ≤ M) :
    ∀ᵐ ω ∂coupledOUMeasure S₀ M, StrictAnti (realSortedEigenvalues (coupledOUH T M k ω)) := by
  obtain ⟨_, _, hrep⟩ := coupledOUH_level_repulsion hN ha hab hS₀
  exact ae_strictAnti_of_repulsion (hrep T hT M hM k hkM)

/-- Almost every `coupledOUW T M k ω` has strictly decreasing (`StrictAnti`) eigenvalues. -/
theorem ae_strictAnti_coupledOUW {N : ℕ} (hN : 1 ≤ N) (S₀ : Matrix (Fin N) (Fin N) ℝ)
    {T : ℝ} (hT : 0 ≤ T) {M : ℕ} (hM : 1 ≤ M) {k : ℕ} (hkM : k ≤ M) :
    ∀ᵐ ω ∂coupledOUMeasure S₀ M, StrictAnti (realSortedEigenvalues (coupledOUW T M k ω)) := by
  obtain ⟨_, _, hrep⟩ := coupledOUW_level_repulsion hN S₀
  exact ae_strictAnti_of_repulsion (hrep T hT M hM k hkM)

/-- Uniform operator-norm tail bound for `coupledOUH T M k`, `coupledOUW T M k`, and
`goeScaledMatrix N` (under `gaussianMatrixMeasure N`). -/
theorem coupledOU_l2_opNorm_tails {N : ℕ} (hN : 1 ≤ N) {S₀ : Matrix (Fin N) (Fin N) ℝ}
    {b : ℝ} (hb : 0 < b) (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T : ℝ} (hT : 0 ≤ T) {M : ℕ} (hM : 1 ≤ M) {k : ℕ} (hkM : k ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    let b' := max b (2 / (N : ℝ))
    (coupledOUMeasure S₀ M).real {ω | R < ‖coupledOUH T M k ω‖} ≤
        2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * b')) ∧
      (coupledOUMeasure S₀ M).real {ω | R < ‖coupledOUW T M k ω‖} ≤
        2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * b')) ∧
      (gaussianMatrixMeasure N).real {g | R < ‖goeScaledMatrix N g‖} ≤
        2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * b')) := by
  intro b'
  have hb' : 0 < b' := lt_of_lt_of_le hb (le_max_left _ _)
  have hmaxN : max 1 (N : ℝ) = (N : ℝ) := max_eq_right (by exact_mod_cast hN)
  let E : Set (Matrix (Fin N) (Fin N) ℝ) := {A | R < ‖A‖}
  have hE_m : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  have hgoe_bd : ∀ i j : Fin N, 0 ≤ goeVarianceMatrix N i j ∧ goeVarianceMatrix N i j ≤ b' :=
    fun i j ↦ by
      rw [goeVarianceMatrix_apply]
      refine ⟨by split_ifs <;> positivity, ?_⟩
      exact (div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (Nat.cast_nonneg N)).trans
        (le_max_right _ _)
  have hH_bd : ∀ i j : Fin N,
      0 ≤ ouVarianceMatrix S₀ ((k : ℝ) * (T / (M : ℝ))) i j ∧
      ouVarianceMatrix S₀ ((k : ℝ) * (T / (M : ℝ))) i j ≤ b' := fun i j ↦ by
    obtain ⟨hlo, hhi⟩ := ouVarianceMatrix_bounds (t := (k : ℝ) * (T / (M : ℝ)))
      (by positivity) hS₀ i j
    exact ⟨(le_min le_rfl (by positivity)).trans hlo, hhi⟩
  have hH : (coupledOUMeasure S₀ M).real {ω | R < ‖coupledOUH T M k ω‖} ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * b')) := by
    change (coupledOUMeasure S₀ M).real (coupledOUH T M k ⁻¹' E) ≤ _
    rw [measureReal_def, ← Measure.map_apply (measurable_coupledOUH T M k) hE_m,
      law_coupledOUH (fun i j ↦ (hS₀ i j).1) hT hM k hkM,
      Measure.map_apply (continuous_symmRealMatrixOfCoords N).measurable hE_m, ← measureReal_def]
    change (gaussEnsembleMeasure _).real {x | R < ‖symmRealMatrixOfCoords x‖} ≤ _
    simpa [hmaxN] using gaussEnsembleMeasure_l2_opNorm_tail N hb'
      (ouVarianceMatrix S₀ ((k : ℝ) * (T / (M : ℝ)))) hH_bd hR
  have hG : (gaussianMatrixMeasure N).real {g | R < ‖goeScaledMatrix N g‖} ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * b')) := by
    change (gaussianMatrixMeasure N).real (goeScaledMatrix N ⁻¹' E) ≤ _
    rw [measureReal_def, ← Measure.map_apply (measurable_goeScaledMatrix N) hE_m,
      ← gaussEnsembleMeasure_goe_map_real_eq N,
      Measure.map_apply (continuous_symmRealMatrixOfCoords N).measurable hE_m, ← measureReal_def]
    change (gaussEnsembleMeasure _).real {x | R < ‖symmRealMatrixOfCoords x‖} ≤ _
    simpa [hmaxN] using gaussEnsembleMeasure_l2_opNorm_tail N hb' (goeVarianceMatrix N) hgoe_bd hR
  have hW : (coupledOUMeasure S₀ M).real {ω | R < ‖coupledOUW T M k ω‖} ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * b')) := by
    change (coupledOUMeasure S₀ M).real (coupledOUW T M k ⁻¹' E) ≤ _
    rw [measureReal_def, ← Measure.map_apply (measurable_coupledOUW T M k) hE_m,
      law_coupledOUW S₀ hT hM k hkM, Measure.map_apply (measurable_goeScaledMatrix N) hE_m,
      ← measureReal_def]
    exact hG
  exact ⟨hH, hW, hG⟩

/-- Uniform `p`-th moment bounds for `‖coupledOUH T M k ω‖`, `‖coupledOUW T M k ω‖`, and
`‖goeScaledMatrix N g‖`, uniform across all `k ≤ M` and `M ≥ 1`. -/
theorem coupledOU_l2_opNorm_moments {N : ℕ} (p : ℕ) {S₀ : Matrix (Fin N) (Fin N) ℝ}
    {b : ℝ} (hb : 0 < b) (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b) :
    ∃ M_p : ℝ, 0 < M_p ∧
      (Integrable (fun g ↦ ‖goeScaledMatrix N g‖ ^ p) (gaussianMatrixMeasure N) ∧
        ∫ g, ‖goeScaledMatrix N g‖ ^ p ∂gaussianMatrixMeasure N ≤ M_p) ∧
      ∀ (T : ℝ), 0 ≤ T → ∀ (M : ℕ), 1 ≤ M → ∀ k ≤ M,
        Integrable (fun ω ↦ ‖coupledOUH T M k ω‖ ^ p) (coupledOUMeasure S₀ M) ∧
        ∫ ω, ‖coupledOUH T M k ω‖ ^ p ∂coupledOUMeasure S₀ M ≤ M_p ∧
        Integrable (fun ω ↦ ‖coupledOUW T M k ω‖ ^ p) (coupledOUMeasure S₀ M) ∧
        ∫ ω, ‖coupledOUW T M k ω‖ ^ p ∂coupledOUMeasure S₀ M ≤ M_p := by
  let b' := max b (2 / (N : ℝ))
  have hb' : 0 < b' := lt_of_lt_of_le hb (le_max_left _ _)
  obtain ⟨M_p, hMp, hmom⟩ := gaussEnsembleMeasure_l2_opNorm_moment N p hb'
  have hgoe_bd : ∀ i j : Fin N, 0 ≤ goeVarianceMatrix N i j ∧ goeVarianceMatrix N i j ≤ b' :=
    fun i j ↦ by
      rw [goeVarianceMatrix_apply]
      refine ⟨by split_ifs <;> positivity, ?_⟩
      exact (div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (Nat.cast_nonneg N)).trans
        (le_max_right _ _)
  have hpush {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Matrix (Fin N) (Fin N) ℝ}
      (hXm : Measurable X) {S : Matrix (Fin N) (Fin N) ℝ}
      (hS : ∀ i j : Fin N, 0 ≤ S i j ∧ S i j ≤ b')
      (hlaw : μ.map X = (gaussEnsembleMeasure S).map symmRealMatrixOfCoords) :
      Integrable (fun ω ↦ ‖X ω‖ ^ p) μ ∧ ∫ ω, ‖X ω‖ ^ p ∂μ ≤ M_p := by
    obtain ⟨hi, hbd⟩ := hmom S hS
    have hf_m : AEStronglyMeasurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ ‖A‖ ^ p)
        (μ.map X) := (continuous_norm.pow p).aestronglyMeasurable
    have hi_map : Integrable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ ‖A‖ ^ p)
        ((gaussEnsembleMeasure S).map symmRealMatrixOfCoords) :=
      (integrable_map_measure (continuous_norm.pow p).aestronglyMeasurable
        (continuous_symmRealMatrixOfCoords N).measurable.aemeasurable).mpr hi
    have hi_X : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ :=
      (integrable_map_measure hf_m hXm.aemeasurable).mp (hlaw ▸ hi_map)
    refine ⟨hi_X, ?_⟩
    calc ∫ ω, ‖X ω‖ ^ p ∂μ
        = ∫ A, ‖A‖ ^ p ∂(μ.map X) := (integral_map hXm.aemeasurable hf_m).symm
      _ = ∫ A, ‖A‖ ^ p ∂((gaussEnsembleMeasure S).map symmRealMatrixOfCoords) := by rw [hlaw]
      _ = ∫ x, ‖symmRealMatrixOfCoords x‖ ^ p ∂gaussEnsembleMeasure S :=
          integral_map (continuous_symmRealMatrixOfCoords N).measurable.aemeasurable
            (continuous_norm.pow p).aestronglyMeasurable
      _ ≤ M_p := hbd
  refine ⟨M_p, hMp, hpush (measurable_goeScaledMatrix N) hgoe_bd
      (gaussEnsembleMeasure_goe_map_real_eq N).symm, fun T hT M hM k hkM ↦ ?_⟩
  obtain ⟨hiH, hbH⟩ := hpush (measurable_coupledOUH T M k)
    (fun i j ↦ by
      obtain ⟨hlo, hhi⟩ := ouVarianceMatrix_bounds (t := (k : ℝ) * (T / (M : ℝ)))
        (by positivity) hS₀ i j
      exact ⟨(le_min le_rfl (by positivity)).trans hlo, hhi⟩)
    (law_coupledOUH (fun i j ↦ (hS₀ i j).1) hT hM k hkM)
  obtain ⟨hiW, hbW⟩ := hpush (measurable_coupledOUW T M k) hgoe_bd
    ((law_coupledOUW S₀ hT hM k hkM).trans (gaussEnsembleMeasure_goe_map_real_eq N).symm)
  exact ⟨hiH, hbH, hiW, hbW⟩

end ProbabilityTheory
