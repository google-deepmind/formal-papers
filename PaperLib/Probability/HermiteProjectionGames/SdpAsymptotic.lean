module

public import PaperLib.Probability.HermiteProjectionGames.HermiteGame

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Gaussian.Hermite.MemLp

/-!
# Asymptotic SDP Value of Hermite Projection Games

This file proves the spectral-norm upper bound and asymptotic limit for the semidefinite
programming relaxation value `operatorSdp (hermiteGameOp n c hcb)` of bounded-coefficient Hermite
projection games `A = ∑' k, c k • Π_k` (`ProbabilityTheory.tendsto_operatorSdp_hermiteGame`,
 ), using the Efron–Stein inequality (`TauCeti.Probability.efronStein`) on
multilinear Gaussian chaos tensors.

## References

* Chris Jones, Giulio Malavolta, *The Grothendieck Constant is Strictly Larger than Davie-Reeds'
  Bound*, arXiv:2603.30039 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set Polynomial TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section AsymptoticSdpValue

/-- For every dimension `n`, the SDP value of `hermiteGameOp n c hcb` is at most
`sSup (Set.range fun k ↦ |c k|)`. -/
theorem operatorSdp_hermiteGameOp_le (n : ℕ) (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|)) :
    operatorSdp (hermiteGameOp n c hcb) ≤ sSup (Set.range fun k ↦ |c k|) := by
  let M := sSup (Set.range fun k ↦ |c k|)
  have hM0 : 0 ≤ M := (abs_nonneg (c 0)).trans (le_csSup hcb ⟨0, rfl⟩)
  have hne : (operatorSdpSet (hermiteGameOp n c hcb)).Nonempty := by
    let e := EuclideanSpace.basisFun (Fin 1) ℝ
    have he : ‖e 0‖ = 1 := e.norm_eq_one 0
    exact ⟨_, EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, Fin 1, e.toHilbertBasis,
      fun _ ↦ e 0, fun _ ↦ e 0, measurable_const, measurable_const,
      fun _ ↦ he, fun _ ↦ he, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨H, _, _, _, _, _, ι, b, f, g, hf, hg, hf1, hg1, rfl⟩
  let fMeas : ∀ i : ι, Measurable (fun x ↦ ⟪b i, f x⟫) := fun i ↦ measurable_inner_const (b i) hf
  let gMeas : ∀ i : ι, Measurable (fun x ↦ ⟪b i, g x⟫) := fun i ↦ measurable_inner_const (b i) hg
  let fBdd := abs_inner_orthonormal_le_one b.orthonormal (fun x ↦ (hf1 x).le)
  let gBdd := abs_inner_orthonormal_le_one b.orthonormal (fun x ↦ (hg1 x).le)
  let term : ι → ℝ := fun i ↦
    operatorBilin (hermiteGameOp n c hcb) (fun x ↦ ⟪b i, f x⟫) (fun x ↦ ⟪b i, g x⟫)
      (fMeas i) (fBdd i)
  have hsumm_term : Summable term :=
    (summable_and_tsum_operatorBilin_le b (hermiteGameOp n c hcb) hf hg
      (fun x ↦ (hf1 x).le) (fun x ↦ (hg1 x).le)).1
  refine hsumm_term.tsum_le_of_sum_le fun s ↦ ?_
  let fLp : ι → Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦
    boundedMeasurableToLpTwo n (fun x ↦ ⟪b i, f x⟫) (fMeas i) (fBdd i)
  let gLp : ι → Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦
    boundedMeasurableToLpTwo n (fun x ↦ ⟪b i, g x⟫) (gMeas i) (gBdd i)
  have hterm_eq : ∀ i : ι, term i = ⟪hermiteGame n c hcb (fLp i), gLp i⟫ := fun i ↦
    operatorBilin_hermiteGameOp_eq_hermiteGameVal n c hcb (fMeas i) (fBdd i) (gMeas i) (gBdd i)
  have hsum_fLp : ∑ i ∈ s, ‖fLp i‖ ^ 2 ≤ 1 := by
    have hnorm_eq : ∀ i : ι, ‖fLp i‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin n), ⟪b i, f x⟫ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_boundedMeasurableToLpTwo n (fun x ↦ ⟪b i, f x⟫) (fMeas i)
        (fBdd i)] with x hx
      simp [fLp, hx, sq]
    simp_rw [hnorm_eq]
    have hint_i : ∀ i : ι, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪b i, f x⟫ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
      refine Integrable.of_bound
        ((fMeas i).pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq]
      nlinarith [fBdd i x, abs_nonneg (⟪b i, f x⟫), abs_le.1 (fBdd i x)]
    rw [← integral_finsetSum s fun i _ ↦ hint_i i]
    have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, ⟪b i, f x⟫ ^ 2) ≤ fun _ ↦ (1 : ℝ) :=
      fun x ↦ by
        have hbes := b.orthonormal.sum_inner_products_le (f x) (s := s)
        have hsq1 : ‖f x‖ ^ 2 = 1 := by rw [hf1 x, one_pow]
        simpa [Real.norm_eq_abs, sq_abs, hsq1] using hbes
    exact (integral_mono (integrable_finsetSum s fun i _ ↦ hint_i i) (integrable_const 1)
      hpt).trans_eq (by simp)
  have hsum_gLp : ∑ i ∈ s, ‖gLp i‖ ^ 2 ≤ 1 := by
    have hnorm_eq : ∀ i : ι, ‖gLp i‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin n), ⟪b i, g x⟫ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_boundedMeasurableToLpTwo n (fun x ↦ ⟪b i, g x⟫) (gMeas i)
        (gBdd i)] with x hx
      simp [gLp, hx, sq]
    simp_rw [hnorm_eq]
    have hint_i : ∀ i : ι, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪b i, g x⟫ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
      refine Integrable.of_bound
        ((gMeas i).pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq]
      nlinarith [gBdd i x, abs_nonneg (⟪b i, g x⟫), abs_le.1 (gBdd i x)]
    rw [← integral_finsetSum s fun i _ ↦ hint_i i]
    have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, ⟪b i, g x⟫ ^ 2) ≤ fun _ ↦ (1 : ℝ) :=
      fun x ↦ by
        have hbes := b.orthonormal.sum_inner_products_le (g x) (s := s)
        have hsq1 : ‖g x‖ ^ 2 = 1 := by rw [hg1 x, one_pow]
        simpa [Real.norm_eq_abs, sq_abs, hsq1] using hbes
    exact (integral_mono (integrable_finsetSum s fun i _ ↦ hint_i i) (integrable_const 1)
      hpt).trans_eq (by simp)
  let ub : ι → ℕ → ℝ := fun i k ↦
    (M / 2) * (‖hermiteProj n k (fLp i)‖ ^ 2 + ‖hermiteProj n k (gLp i)‖ ^ 2)
  have hhas_ub : ∀ i : ι, HasSum (ub i) ((M / 2) * (‖fLp i‖ ^ 2 + ‖gLp i‖ ^ 2)) := fun i ↦
    ((hasSum_norm_sq_hermiteProj n (fLp i)).add
      (hasSum_norm_sq_hermiteProj n (gLp i))).mul_left (M / 2)
  have hsumm_term_k : ∀ i : ι,
      Summable (fun k : ℕ ↦ c k * ⟪hermiteProj n k (fLp i), hermiteProj n k (gLp i)⟫) := fun i ↦
    (hasSum_inner_hermiteGame n c hcb (fLp i) (gLp i)).summable
  have hterm_le_ub : ∀ (i : ι) (k : ℕ),
      c k * ⟪hermiteProj n k (fLp i), hermiteProj n k (gLp i)⟫ ≤ ub i k := fun i k ↦ by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hc : |c k| ≤ M := le_csSup hcb ⟨k, rfl⟩
    have hin : |⟪hermiteProj n k (fLp i), hermiteProj n k (gLp i)⟫| ≤
        (‖hermiteProj n k (fLp i)‖ ^ 2 + ‖hermiteProj n k (gLp i)‖ ^ 2) / 2 := by
      have hcs := abs_real_inner_le_norm (hermiteProj n k (fLp i)) (hermiteProj n k (gLp i))
      nlinarith [sq_nonneg (‖hermiteProj n k (fLp i)‖ - ‖hermiteProj n k (gLp i)‖)]
    calc |c k| * |⟪hermiteProj n k (fLp i), hermiteProj n k (gLp i)⟫|
        ≤ M * ((‖hermiteProj n k (fLp i)‖ ^ 2 + ‖hermiteProj n k (gLp i)‖ ^ 2) / 2) :=
          mul_le_mul hc hin (abs_nonneg _) hM0
      _ = ub i k := by simp only [ub]; ring
  have hi_le : ∀ i : ι, term i ≤ (M / 2) * (‖fLp i‖ ^ 2 + ‖gLp i‖ ^ 2) := fun i ↦ by
    rw [hterm_eq i, ← (hasSum_inner_hermiteGame n c hcb (fLp i) (gLp i)).tsum_eq,
      ← (hhas_ub i).tsum_eq]
    exact (hsumm_term_k i).tsum_le_tsum (hterm_le_ub i) (hhas_ub i).summable
  calc ∑ i ∈ s, term i
      ≤ ∑ i ∈ s, (M / 2) * (‖fLp i‖ ^ 2 + ‖gLp i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hi_le i
    _ = (M / 2) * (∑ i ∈ s, ‖fLp i‖ ^ 2 + ∑ i ∈ s, ‖gLp i‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (M / 2) * (1 + 1) := by
        gcongr
    _ = M := by ring

private theorem prod_sq_eq_prod_univ {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) :
    (∏ j ∈ s, x j ^ 2) = ∏ j : Fin n, x j ^ (if j ∈ s then 2 else 0) := by
  have hpf : (∏ j : Fin n, if j ∈ s then x j ^ 2 else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∈ s), x j ^ 2 :=
    (Finset.prod_filter (fun j : Fin n ↦ j ∈ s) (fun j ↦ x j ^ 2)).symm
  have hfil : Finset.univ.filter (fun j : Fin n ↦ j ∈ s) = s := by ext j; simp
  rw [hfil] at hpf
  rw [← hpf]
  exact Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j ∈ s <;> simp [hj]

private theorem integrable_pi_gaussianReal_prod_pow : ∀ (n : ℕ) (q : Fin n → ℕ),
    Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ q i)
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))
  | 0, _ => by simp
  | n + 1, q => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e
        (Measure.pi fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ))
        ((gaussianReal 0 1 : Measure ℝ).prod
          (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) :=
      measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) 0
    have h0 : Integrable (fun t : ℝ ↦ t ^ q 0) (gaussianReal 0 1) := by
      have hm := memLp_eval_gaussianReal 0 1 (Polynomial.X ^ q 0) (p := 2) ENNReal.ofNat_ne_top
      simp only [Polynomial.eval_pow, Polynomial.eval_X] at hm
      exact hm.integrable one_le_two
    have h1 : Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i ^ q i.succ)
        (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) :=
      integrable_pi_gaussianReal_prod_pow n (fun i ↦ q i.succ)
    have hprod : Integrable (fun z : ℝ × (Fin n → ℝ) ↦
        (z.1 ^ q 0) * (∏ i : Fin n, z.2 i ^ q i.succ))
        ((gaussianReal 0 1 : Measure ℝ).prod
          (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) :=
      h0.mul_prod h1
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).2 hprod
    refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_symm_mk, Fin.removeNth_apply, Fin.zero_succAbove, Fin.prod_univ_succ]

private theorem memLp_pi_gaussianReal_prod_pow (n : ℕ) (p : Fin n → ℕ) :
    MemLp (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ p i) 2
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ p i)
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    (Finset.measurable_prod _ fun i _ ↦
      (measurable_pi_apply i).pow_const (p i)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (integrable_pi_gaussianReal_prod_pow n (fun i ↦ 2 * p i)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs, ← Finset.prod_pow, ← pow_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring_nf

private theorem integral_pi_gaussianReal_prod_pow : ∀ (n : ℕ) (p : Fin n → ℕ),
    ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ p i)
      ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) =
      ∏ i : Fin n, ∫ t : ℝ, t ^ p i ∂gaussianReal 0 1
  | 0, _ => by simp
  | n + 1, p => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e
        (Measure.pi fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ))
        ((gaussianReal 0 1 : Measure ℝ).prod
          (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) :=
      measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) 0
    have hcomp : ∫ x : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), x i ^ p i
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) =
        ∫ z : ℝ × (Fin n → ℝ), (z.1 ^ p 0) * (∏ i : Fin n, z.2 i ^ p i.succ)
          ∂((gaussianReal 0 1 : Measure ℝ).prod
            (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) := by
      have h1 := hmp.integral_comp' (fun z : ℝ × (Fin n → ℝ) ↦
        (z.1 ^ p 0) * (∏ i : Fin n, z.2 i ^ p i.succ))
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)) h1
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_symm_mk, Fin.removeNth_apply, Fin.zero_succAbove, Fin.prod_univ_succ]
    rw [hcomp, integral_prod_mul (fun t : ℝ ↦ t ^ p 0)
      (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i ^ p i.succ),
      integral_pi_gaussianReal_prod_pow n (fun i ↦ p i.succ), Fin.prod_univ_succ]

private theorem integral_gaussianReal_sq :
    ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h1 : ‖gaussianHermiteHilbertBasis ℝ 1‖ ^ 2 = 1 := by
    rw [(gaussianHermiteHilbertBasis ℝ).orthonormal.norm_eq_one 1, one_pow]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def] at h1
  have hcongr : ∫ t : ℝ,
      ⟪(gaussianHermiteHilbertBasis ℝ 1) t, (gaussianHermiteHilbertBasis ℝ 1) t⟫
      ∂gaussianReal 0 1 = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussianHermiteHilbertBasis ℝ 1] with t ht
    simp [ht, sq]
  exact hcongr.symm.trans h1

private theorem integral_gaussianReal_pow_four :
    ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h2 : ‖gaussianHermiteHilbertBasis ℝ 2‖ ^ 2 = 1 := by
    rw [(gaussianHermiteHilbertBasis ℝ).orthonormal.norm_eq_one 2, one_pow]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def] at h2
  have hcongr : ∫ t : ℝ,
      ⟪(gaussianHermiteHilbertBasis ℝ 2) t, (gaussianHermiteHilbertBasis ℝ 2) t⟫
      ∂gaussianReal 0 1 =
      ∫ t : ℝ, (1 / 2 : ℝ) * t ^ 4 - t ^ 2 + 1 / 2 ∂gaussianReal 0 1 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussianHermiteHilbertBasis ℝ 2] with t ht
    simp only [RCLike.inner_apply, conj_trivial]
    rw [ht]
    have h2sq : ((√2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    simp only [Polynomial.aeval_def]
    simp
    ring_nf
    rw [h2sq]
    ring
  have hm4 := memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 4) (p := 2) ENNReal.ofNat_ne_top
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hm4
  have hm2 := memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 2) (p := 2) ENNReal.ofNat_ne_top
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hm2
  have hi4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := hm4.integrable one_le_two
  have hi2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := hm2.integrable one_le_two
  have heq : ∫ t : ℝ, (1 / 2 : ℝ) * t ^ 4 - t ^ 2 + 1 / 2 ∂gaussianReal 0 1 =
      (1 / 2 : ℝ) * (∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1) -
        (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1) + 1 / 2 := by
    have h1 := integral_add ((hi4.const_mul (1 / 2 : ℝ)).add hi2.neg)
      (integrable_const (1 / 2 : ℝ))
    have h2' := integral_add (hi4.const_mul (1 / 2 : ℝ)) hi2.neg
    dsimp only [Pi.add_apply, Pi.neg_apply] at h1 h2'
    simp only [sub_eq_add_neg] at h1 ⊢
    rw [h1, h2', integral_neg, integral_const_mul, integral_const]
    simp
  have htot : (1 / 2 : ℝ) * (∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1) -
      (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1) + 1 / 2 = 1 :=
    heq.symm.trans (hcongr.symm.trans h2)
  rw [integral_gaussianReal_sq] at htot
  linarith

private theorem evariance_sq_gaussianReal_le :
    evariance (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) ≤ ENNReal.ofReal 2 := by
  rw [evariance]
  have hint : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := integral_gaussianReal_sq
  simp_rw [hint]
  have hm2 := memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 2) (p := 2) ENNReal.ofNat_ne_top
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hm2
  have hmem : MemLp (fun y : ℝ ↦ y ^ 2 - 1) 2 (gaussianReal 0 1) :=
    hm2.sub (memLp_const 1)
  have hsq : Integrable (fun y : ℝ ↦ ‖y ^ 2 - 1‖ ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hofReal : ∫⁻ y : ℝ, ENNReal.ofReal (‖y ^ 2 - 1‖ ^ 2) ∂gaussianReal 0 1 =
      ENNReal.ofReal (∫ y : ℝ, ‖y ^ 2 - 1‖ ^ 2 ∂gaussianReal 0 1) :=
    (ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun y ↦ sq_nonneg _)).symm
  have hcongr : (fun y : ℝ ↦ ‖y ^ 2 - 1‖ₑ ^ 2) =
      fun y : ℝ ↦ ENNReal.ofReal (‖y ^ 2 - 1‖ ^ 2) := by
    ext y
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hcongr, hofReal]
  have hm4 := memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 4) (p := 2) ENNReal.ofNat_ne_top
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hm4
  have hi4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := hm4.integrable one_le_two
  have hi2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := hm2.integrable one_le_two
  have hi2' : Integrable (fun y : ℝ ↦ 2 * y ^ 2) (gaussianReal 0 1) := hi2.const_mul 2
  have hint_eq : ∫ y : ℝ, ‖y ^ 2 - 1‖ ^ 2 ∂gaussianReal 0 1 = 2 := by
    calc ∫ y : ℝ, ‖y ^ 2 - 1‖ ^ 2 ∂gaussianReal 0 1
        = ∫ y : ℝ, ((y ^ 4 + 1) - 2 * y ^ 2) ∂gaussianReal 0 1 :=
            integral_congr_ae (ae_of_all _ fun y ↦ by simp only [Real.norm_eq_abs, sq_abs]; ring)
      _ = ∫ y : ℝ, (y ^ 4 + 1) ∂gaussianReal 0 1 - ∫ y : ℝ, 2 * y ^ 2 ∂gaussianReal 0 1 :=
            integral_sub (hi4.add (integrable_const 1)) hi2'
      _ = (∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 + ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1) -
            2 * ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 := by
            rw [integral_add hi4 (integrable_const 1), integral_const_mul]
      _ = 2 := by simp [integral_gaussianReal_pow_four, integral_gaussianReal_sq]; norm_num
  rw [hint_eq]

private theorem variance_sq_gaussianReal_le :
    variance (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) ≤ 2 := by
  have hm2 := memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 2) (p := 2) ENNReal.ofNat_ne_top
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hm2
  have hof : ENNReal.ofReal (variance (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1)) =
      evariance (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) :=
    ofReal_variance hm2
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (hof ▸ evariance_sq_gaussianReal_le)

private def insertEraseEquiv {n r : ℕ} (i : Fin n) :
    ↥((Finset.univ.erase i : Finset (Fin n)).powersetCard r) ≃
      ↥(((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).filter (i ∈ ·)) where
  toFun t := ⟨insert i t.val, by
    have ht := Finset.mem_powersetCard.1 t.property
    have hnot : i ∉ t.val := fun hi ↦ (Finset.mem_erase.1 (ht.1 hi)).1 rfl
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
      ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i t.val⟩
    rw [Finset.card_insert_of_notMem hnot, ht.2]⟩
  invFun s := ⟨s.val.erase i, by
    have hs := Finset.mem_filter.1 s.property
    have hcard := (Finset.mem_powersetCard.1 hs.1).2
    refine Finset.mem_powersetCard.2 ⟨Finset.erase_subset_erase i (Finset.subset_univ _), ?_⟩
    rw [Finset.card_erase_of_mem hs.2, hcard, Nat.add_sub_cancel]⟩
  left_inv t := by
    ext j
    have ht := (Finset.mem_powersetCard.1 t.property).1
    by_cases hji : j = i
    · subst hji
      have hnot : j ∉ t.val := fun hi ↦ (Finset.mem_erase.1 (ht hi)).1 rfl
      simp [hnot]
    · simp [hji]
  right_inv s := by
    ext j
    change j ∈ insert i (s.val.erase i) ↔ j ∈ s.val
    rw [Finset.insert_erase (Finset.mem_filter.1 s.property).2]

private theorem card_powersetCard_filter_mem {n r : ℕ} (i : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).filter (i ∈ ·)).card =
      Nat.choose (n - 1) r := by
  have heq : (((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).filter (i ∈ ·)).card =
      ((Finset.univ.erase i : Finset (Fin n)).powersetCard r).card := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr (insertEraseEquiv i)).symm
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)

private noncomputable def chaosAvgSq (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ((Nat.choose n k : ℝ)⁻¹) *
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i ^ 2

private theorem measurable_chaosAvgSq (n k : ℕ) : Measurable (chaosAvgSq n k) := by
  unfold chaosAvgSq
  fun_prop

private theorem memLp_chaosAvgSq (n k : ℕ) : MemLp (chaosAvgSq n k) 2 (stdGaussianPi n) := by
  refine MemLp.const_mul ?_ _
  refine memLp_finsetSum ((Finset.univ : Finset (Fin n)).powersetCard k) fun s _ ↦ ?_
  have heq : (fun x : Fin n → ℝ ↦ ∏ i ∈ s, x i ^ 2) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ (if i ∈ s then 2 else 0) :=
    funext (prod_sq_eq_prod_univ s)
  rw [heq]
  exact memLp_pi_gaussianReal_prod_pow n _

private theorem integral_chaosAvgSq (n k : ℕ) (hkn : k ≤ n) :
    ∫ x : Fin n → ℝ, chaosAvgSq n k x ∂stdGaussianPi n = 1 := by
  unfold chaosAvgSq
  rw [integral_const_mul, integral_finsetSum ((Finset.univ : Finset (Fin n)).powersetCard k)
    fun s _ ↦ by
      have heq : (fun x : Fin n → ℝ ↦ ∏ i ∈ s, x i ^ 2) =
          fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ (if i ∈ s then 2 else 0) :=
        funext (prod_sq_eq_prod_univ s)
      rw [heq]
      exact integrable_pi_gaussianReal_prod_pow n _]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∫ x : Fin n → ℝ, (∏ i ∈ s, x i ^ 2) ∂stdGaussianPi n = 1 := fun s _ ↦ by
    have heq : (fun x : Fin n → ℝ ↦ ∏ i ∈ s, x i ^ 2) =
        fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ (if i ∈ s then 2 else 0) :=
      funext (prod_sq_eq_prod_univ s)
    rw [heq, stdGaussianPi, integral_pi_gaussianReal_prod_pow]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · simp [hi, integral_gaussianReal_sq]
    · simp [hi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_pos.2 (Nat.choose_pos hkn)).ne'

private theorem evariance_chaosAvgSq_update_le (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) :
    ∫⁻ x : Fin n → ℝ, evariance (fun y ↦ chaosAvgSq n k (Function.update x i y)) (gaussianReal 0 1)
        ∂stdGaussianPi n ≤
      ENNReal.ofReal (2 * ((k : ℝ) / (n : ℝ)) ^ 2 * 3 ^ (k - 1)) := by
  let subsets := (Finset.univ : Finset (Fin n)).powersetCard k
  let S_in := subsets.filter (i ∈ ·)
  let S_out := subsets.filter (i ∉ ·)
  let Z : (Fin n → ℝ) → ℝ := fun x ↦
    ((Nat.choose n k : ℝ)⁻¹) * ∑ s ∈ S_in, ∏ j ∈ s.erase i, x j ^ 2
  let C : (Fin n → ℝ) → ℝ := fun x ↦
    ((Nat.choose n k : ℝ)⁻¹) * ∑ s ∈ S_out, ∏ j ∈ s, x j ^ 2
  have hupd : ∀ (x : Fin n → ℝ) (y : ℝ),
      chaosAvgSq n k (Function.update x i y) = C x + Z x * y ^ 2 := fun x y ↦ by
    unfold chaosAvgSq C Z
    have hdisj : Disjoint S_in S_out := Finset.disjoint_filter_filter_not subsets subsets (i ∈ ·)
    have hunion : subsets = S_in ∪ S_out := (Finset.filter_union_filter_not_eq (i ∈ ·) subsets).symm
    conv_lhs => rw [show ((Finset.univ : Finset (Fin n)).powersetCard k) = subsets from rfl,
      hunion, Finset.sum_union hdisj]
    have h1 : ∑ s ∈ S_in, ∏ j ∈ s, Function.update x i y j ^ 2 =
        (∑ s ∈ S_in, ∏ j ∈ s.erase i, x j ^ 2) * y ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hi : i ∈ s := (Finset.mem_filter.1 hs).2
      rw [← Finset.mul_prod_erase s (fun j ↦ Function.update x i y j ^ 2) hi,
        Function.update_self]
      have hprod : ∏ j ∈ s.erase i, Function.update x i y j ^ 2 =
          ∏ j ∈ s.erase i, x j ^ 2 :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
      rw [hprod, mul_comm]
    have h2 : ∑ s ∈ S_out, ∏ j ∈ s, Function.update x i y j ^ 2 =
        ∑ s ∈ S_out, ∏ j ∈ s, x j ^ 2 :=
      Finset.sum_congr rfl fun s hs ↦ Finset.prod_congr rfl fun j hj ↦ by
        have hnot : i ∉ s := (Finset.mem_filter.1 hs).2
        exact congrArg (· ^ 2) (Function.update_of_ne (fun hji : j = i ↦ hnot (hji ▸ hj)) y x)
    rw [h1, h2]
    ring
  have hm2 := memLp_eval_gaussianReal 0 1 (Polynomial.X ^ 2) (p := 2) ENNReal.ofNat_ne_top
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hm2
  have hev_pt : ∀ x : Fin n → ℝ,
      evariance (fun y ↦ chaosAvgSq n k (Function.update x i y)) (gaussianReal 0 1) ≤
        ENNReal.ofReal (2 * Z x ^ 2) := fun x ↦ by
    have hm_upd : MemLp (fun y : ℝ ↦ chaosAvgSq n k (Function.update x i y)) 2
        (gaussianReal 0 1) := by
      simp_rw [hupd x]
      exact (memLp_const (C x)).add (hm2.const_mul (Z x))
    rw [← ofReal_variance hm_upd]
    simp_rw [hupd x]
    rw [variance_const_add (by fun_prop) (C x), variance_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_comm (Z x ^ 2) 2 ▸ mul_le_mul_of_nonneg_left variance_sq_gaussianReal_le (sq_nonneg _)
  have hZ_meas : Measurable Z := by
    unfold Z
    fun_prop
  have hZ_sq_int : Integrable (fun x : Fin n → ℝ ↦ 2 * Z x ^ 2) (stdGaussianPi n) := by
    refine Integrable.const_mul ?_ 2
    have hZ_mem : MemLp Z 2 (stdGaussianPi n) := by
      refine MemLp.const_mul ?_ _
      refine memLp_finsetSum S_in fun s hs ↦ ?_
      have heq : (fun x : Fin n → ℝ ↦ ∏ j ∈ s.erase i, x j ^ 2) =
          fun x : Fin n → ℝ ↦ ∏ j : Fin n, x j ^ (if j ∈ s.erase i then 2 else 0) :=
        funext (prod_sq_eq_prod_univ (s.erase i))
      rw [heq]
      exact memLp_pi_gaussianReal_prod_pow n _
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hZ_mem.aestronglyMeasurable).1 hZ_mem
  have hlin : ∫⁻ x : Fin n → ℝ,
      evariance (fun y ↦ chaosAvgSq n k (Function.update x i y)) (gaussianReal 0 1)
      ∂stdGaussianPi n ≤ ENNReal.ofReal (∫ x : Fin n → ℝ, 2 * Z x ^ 2 ∂stdGaussianPi n) := by
    calc ∫⁻ x : Fin n → ℝ,
          evariance (fun y ↦ chaosAvgSq n k (Function.update x i y)) (gaussianReal 0 1)
          ∂stdGaussianPi n
        ≤ ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (2 * Z x ^ 2) ∂stdGaussianPi n :=
            lintegral_mono hev_pt
      _ = ENNReal.ofReal (∫ x : Fin n → ℝ, 2 * Z x ^ 2 ∂stdGaussianPi n) :=
            (ofReal_integral_eq_lintegral_ofReal hZ_sq_int
              (ae_of_all _ fun x ↦ by positivity)).symm
  refine hlin.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_const_mul]
  have hexp : (fun x : Fin n → ℝ ↦ Z x ^ 2) = fun x : Fin n → ℝ ↦
      ((Nat.choose n k : ℝ)⁻¹) ^ 2 * ∑ s ∈ S_in, ∑ t ∈ S_in,
        (∏ j ∈ s.erase i, x j ^ 2) * (∏ j ∈ t.erase i, x j ^ 2) := by
    ext x
    simp only [Z]
    rw [mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
  have hpair_eq : ∀ s t : Finset (Fin n),
      (fun x : Fin n → ℝ ↦ (∏ j ∈ s.erase i, x j ^ 2) * (∏ j ∈ t.erase i, x j ^ 2)) =
      fun x : Fin n → ℝ ↦ ∏ j : Fin n,
        x j ^ ((if j ∈ s.erase i then 2 else 0) + (if j ∈ t.erase i then 2 else 0)) := by
    intro s t
    ext x
    rw [prod_sq_eq_prod_univ (s.erase i) x, prod_sq_eq_prod_univ (t.erase i) x,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (pow_add _ _ _).symm
  have hpair_le : ∀ s ∈ S_in, ∀ t ∈ S_in,
      ∫ x : Fin n → ℝ, (∏ j ∈ s.erase i, x j ^ 2) * (∏ j ∈ t.erase i, x j ^ 2)
        ∂stdGaussianPi n ≤ (3 : ℝ) ^ (k - 1) := fun s hs t _ ↦ by
    rw [hpair_eq s t, stdGaussianPi, integral_pi_gaussianReal_prod_pow]
    have hfactor : ∀ j : Fin n,
        (∫ u : ℝ, u ^ ((if j ∈ s.erase i then 2 else 0) +
          (if j ∈ t.erase i then 2 else 0)) ∂gaussianReal 0 1) ≤
        if j ∈ s.erase i then (3 : ℝ) else 1 := fun j ↦ by
      by_cases hjs : j ∈ s.erase i <;> by_cases hjt : j ∈ t.erase i
      · simp [hjs, hjt, integral_gaussianReal_pow_four]
      · simp [hjs, hjt, integral_gaussianReal_sq]
      · simp [hjs, hjt, integral_gaussianReal_sq]
      · simp [hjs, hjt]
    have hpos_f : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∫ u : ℝ, u ^ ((if j ∈ s.erase i then 2 else 0) +
          (if j ∈ t.erase i then 2 else 0)) ∂gaussianReal 0 1 := fun j _ ↦ by
      by_cases hjs : j ∈ s.erase i <;> by_cases hjt : j ∈ t.erase i <;>
        simp [hjs, hjt, integral_gaussianReal_pow_four, integral_gaussianReal_sq]
    have hprod_le : ∀ S : Finset (Fin n),
        (∏ j ∈ S, ∫ u : ℝ, u ^ ((if j ∈ s.erase i then 2 else 0) +
          (if j ∈ t.erase i then 2 else 0)) ∂gaussianReal 0 1) ≤
        ∏ j ∈ S, if j ∈ s.erase i then (3 : ℝ) else 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S' ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hpos_rhs : 0 ≤ ∏ j ∈ S', if j ∈ s.erase i then (3 : ℝ) else 1 :=
          Finset.prod_nonneg fun j _ ↦ by split_ifs <;> norm_num
        exact mul_le_mul (hfactor a) ih
          (Finset.prod_nonneg fun j _ ↦ hpos_f j (Finset.mem_univ j))
          (by split_ifs <;> norm_num)
    refine (hprod_le Finset.univ).trans_eq ?_
    have hpf : (∏ j : Fin n, if j ∈ s.erase i then (3 : ℝ) else 1) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∈ s.erase i), (3 : ℝ) :=
      (Finset.prod_filter (fun j : Fin n ↦ j ∈ s.erase i) (fun _ ↦ (3 : ℝ))).symm
    rw [hpf, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_filter.1 hs).2,
      (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hs).1).2]
  have hint_st : ∀ s ∈ S_in, ∀ t ∈ S_in,
      Integrable (fun x : Fin n → ℝ ↦
        (∏ j ∈ s.erase i, x j ^ 2) * (∏ j ∈ t.erase i, x j ^ 2)) (stdGaussianPi n) :=
    fun s _ t _ ↦ by
      rw [hpair_eq s t]
      exact integrable_pi_gaussianReal_prod_pow n _
  have hsum_le : ∑ s ∈ S_in, ∫ x : Fin n → ℝ,
      ∑ t ∈ S_in, (∏ j ∈ s.erase i, x j ^ 2) * (∏ j ∈ t.erase i, x j ^ 2) ∂stdGaussianPi n ≤
      (S_in.card : ℝ) ^ 2 * 3 ^ (k - 1) := by
    calc ∑ s ∈ S_in, ∫ x : Fin n → ℝ,
          ∑ t ∈ S_in, (∏ j ∈ s.erase i, x j ^ 2) * (∏ j ∈ t.erase i, x j ^ 2) ∂stdGaussianPi n
        = ∑ s ∈ S_in, ∑ t ∈ S_in, ∫ x : Fin n → ℝ,
            (∏ j ∈ s.erase i, x j ^ 2) * (∏ j ∈ t.erase i, x j ^ 2) ∂stdGaussianPi n := by
          refine Finset.sum_congr rfl fun s hs ↦
            integral_finsetSum S_in fun t ht ↦ hint_st s hs t ht
      _ ≤ ∑ s ∈ S_in, ∑ _t ∈ S_in, (3 : ℝ) ^ (k - 1) :=
          Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t ht ↦ hpair_le s hs t ht
      _ = (S_in.card : ℝ) ^ 2 * 3 ^ (k - 1) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  have hratio : ((Nat.choose n k : ℝ)⁻¹) * (S_in.card : ℝ) = (k : ℝ) / (n : ℝ) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hk1 |>.trans hkn)
    have hcard : S_in.card = Nat.choose m r := by
      simpa [S_in, subsets] using card_powersetCard_filter_mem i
    have hchooseR : (↑(m + 1) : ℝ) * (Nat.choose m r : ℝ) =
        (Nat.choose (m + 1) (r + 1) : ℝ) * (↑(r + 1) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m r
    rw [hcard]
    have hd_ne : (Nat.choose (m + 1) (r + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.2 (Nat.choose_pos hkn)).ne'
    have hn_ne : (↑(m + 1) : ℝ) ≠ 0 := by positivity
    rw [inv_mul_eq_div, div_eq_div_iff hd_ne hn_ne, mul_comm (Nat.choose m r : ℝ) _,
      mul_comm (↑(r + 1) : ℝ) _]
    exact hchooseR
  have hZ_int_le : ∫ x : Fin n → ℝ, Z x ^ 2 ∂stdGaussianPi n ≤
      ((k : ℝ) / (n : ℝ)) ^ 2 * 3 ^ (k - 1) := by
    rw [hexp, integral_const_mul,
      integral_finsetSum S_in fun s hs ↦ integrable_finsetSum S_in fun t ht ↦ hint_st s hs t ht]
    calc ((Nat.choose n k : ℝ)⁻¹) ^ 2 * ∑ s ∈ S_in, ∫ x : Fin n → ℝ,
          ∑ t ∈ S_in, (∏ j ∈ s.erase i, x j ^ 2) * (∏ j ∈ t.erase i, x j ^ 2) ∂stdGaussianPi n
        ≤ ((Nat.choose n k : ℝ)⁻¹) ^ 2 * ((S_in.card : ℝ) ^ 2 * 3 ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (((Nat.choose n k : ℝ)⁻¹) * (S_in.card : ℝ)) ^ 2 * 3 ^ (k - 1) := by ring
      _ = ((k : ℝ) / (n : ℝ)) ^ 2 * 3 ^ (k - 1) := by rw [hratio]
  nlinarith

private theorem integral_multilinear_chaos_norm_sq_sub_one_le (n k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        (((Nat.choose n k : ℝ)⁻¹) *
          (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i ^ 2) - 1) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      (2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ) := by
  have hes := TauCeti.Probability.efronStein (fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))
    (measurable_chaosAvgSq n k) (memLp_chaosAvgSq n k)
  have hes_tot : evariance (chaosAvgSq n k) (stdGaussianPi n) ≤
      ENNReal.ofReal ((2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ)) := by
    refine hes.trans ?_
    have hsum' : ∑ i : Fin n, ∫⁻ x : Fin n → ℝ,
        evariance (fun y ↦ chaosAvgSq n k (Function.update x i y)) (gaussianReal 0 1)
          ∂stdGaussianPi n ≤
        ∑ _i : Fin n, ENNReal.ofReal (2 * ((k : ℝ) / (n : ℝ)) ^ 2 * 3 ^ (k - 1)) :=
      Finset.sum_le_sum fun i _ ↦ evariance_chaosAvgSq_update_le n k hk1 hkn i
    have hsum'' : (∑ i : Fin n, ∫⁻ x : Fin n → ℝ,
        evariance (fun y ↦ chaosAvgSq n k (Function.update x i y)) (gaussianReal 0 1)
          ∂Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) ≤
        ∑ _i : Fin n, ENNReal.ofReal (2 * ((k : ℝ) / (n : ℝ)) ^ 2 * 3 ^ (k - 1)) :=
      hsum'
    refine hsum''.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkn)).ne'
    field_simp
    exact le_rfl
  have hQ_sub_int : ∫ x : Fin n → ℝ, (chaosAvgSq n k x - 1) ^ 2 ∂stdGaussianPi n ≤
      (2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ) := by
    have hvar_eq : ∫ x : Fin n → ℝ, (chaosAvgSq n k x - 1) ^ 2 ∂stdGaussianPi n =
        variance (chaosAvgSq n k) (stdGaussianPi n) := by
      rw [variance_eq_integral (memLp_chaosAvgSq n k).aemeasurable, integral_chaosAvgSq n k hkn]
    rw [hvar_eq, variance]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hes_tot).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hmp := (measurePreserving_toLp n).symm
  have hcomp := hmp.integral_comp' (g := fun y : Fin n → ℝ ↦ (chaosAvgSq n k y - 1) ^ 2)
  exact hcomp.trans_le hQ_sub_int

private theorem operatorSdp_hermiteGameOp_ge_of_pos (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|)) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      |c k| - (|c k| + sSup (Set.range fun j ↦ |c j|)) *
        (2 * √((2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ)) +
          (2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ)) ≤
        operatorSdp (hermiteGameOp n c hcb) := by
  let M := sSup (Set.range fun j ↦ |c j|)
  have hM0 : 0 ≤ M := (abs_nonneg (c 0)).trans (le_csSup hcb ⟨0, rfl⟩)
  refine eventually_atTop.2 ⟨k, fun n hkn ↦ ?_⟩
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let subsets := (Finset.univ : Finset (Fin n)).powersetCard k
  let d := subsets.card
  have hd_eq : d = Nat.choose n k := by simp [d, subsets]
  have hd_pos : 0 < d := hd_eq ▸ Nat.choose_pos hkn
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  let e : Fin d ≃ subsets := (Fintype.equivFinOfCardEq (Fintype.card_coe subsets)).symm
  let U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 fun j : Fin d ↦ √((d : ℝ)⁻¹) * ∏ i ∈ (e j).val, x i
  have hU_meas : Measurable U := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun j ↦ Measurable.const_mul ?_ _)
    exact Finset.measurable_prod _ fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) := fun x ↦
    if ‖U x‖ ≤ 1 then U x else (‖U x‖⁻¹) • U x
  let σ : ℝ := if 0 ≤ c k then 1 else -1
  have hσ_abs : |σ| = 1 := by by_cases h : 0 ≤ c k <;> simp [σ, h]
  have hσ_mul : c k * σ = |c k| := by
    by_cases h : 0 ≤ c k
    · simp [σ, h, abs_of_nonneg h]
    · simp [σ, h, abs_of_neg (lt_of_not_ge h)]
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) := fun x ↦ σ • F x
  have hF_meas : Measurable F := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ‖U x‖ ≤ 1} :=
      measurableSet_le (continuous_norm.measurable.comp hU_meas) measurable_const
    exact hU_meas.piecewise hset ((continuous_norm.measurable.comp hU_meas).inv.smul hU_meas)
  have hG_meas : Measurable G := hF_meas.const_smul σ
  have hF1 : ∀ x, ‖F x‖ ≤ 1 := fun x ↦ by
    by_cases hx : ‖U x‖ ≤ 1
    · simp [F, hx]
    · have hpos : 0 < ‖U x‖ := lt_of_le_of_lt zero_le_one (lt_of_not_ge hx)
      simp only [F, hx, ↓reduceIte, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ hpos.ne']
  have hG1 : ∀ x, ‖G x‖ ≤ 1 := fun x ↦ by
    simp only [G, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
    exact hF1 x
  have hsdp_sum := sum_operatorBilin_euclidean_le_operatorSdp (hermiteGameOp n c hcb) d
    hF_meas hG_meas hF1 hG1
  let fMeas : ∀ j : Fin d, Measurable (fun x ↦ F x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hF_meas
  let gMeas : ∀ j : Fin d, Measurable (fun x ↦ G x j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hG_meas
  have fBdd : ∀ (j : Fin d) (x : EuclideanSpace ℝ (Fin n)), |F x j| ≤ 1 := fun j x ↦
    (PiLp.norm_apply_le (F x) j).trans (hF1 x)
  have gBdd : ∀ (j : Fin d) (x : EuclideanSpace ℝ (Fin n)), |G x j| ≤ 1 := fun j x ↦
    (PiLp.norm_apply_le (G x) j).trans (hG1 x)
  let F_Lp : Fin d → Lp ℝ 2 γ := fun j ↦
    boundedMeasurableToLpTwo n (fun x ↦ F x j) (fMeas j) (fBdd j)
  let G_Lp : Fin d → Lp ℝ 2 γ := fun j ↦
    boundedMeasurableToLpTwo n (fun x ↦ G x j) (gMeas j) (gBdd j)
  have hG_Lp : ∀ j : Fin d, G_Lp j = σ • F_Lp j := fun j ↦ by
    refine Lp.ext ?_
    filter_upwards [coeFn_boundedMeasurableToLpTwo n (fun x ↦ G x j) (gMeas j) (gBdd j),
      Lp.coeFn_smul σ (F_Lp j),
      coeFn_boundedMeasurableToLpTwo n (fun x ↦ F x j) (fMeas j) (fBdd j)] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    rfl
  let α : subsets → (Fin n → ℕ) := fun s i ↦ if i ∈ s.val then 1 else 0
  have hα_mem : ∀ s : subsets, α s ∈ degreeMultiIndexFinset n k := fun s ↦ by
    rw [mem_degreeMultiIndexFinset_iff]
    simp only [α, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.mem_powersetCard.1 s.property).2
  let U_Lp : Fin d → Lp ℝ 2 γ := fun j ↦
    √((d : ℝ)⁻¹) • stdGaussianHermiteBasis n (α (e j))
  have hU_ae : ∀ j : Fin d, ⇑(U_Lp j) =ᵐ[γ] fun x ↦ U x j := fun j ↦ by
    filter_upwards [Lp.coeFn_smul √((d : ℝ)⁻¹) (stdGaussianHermiteBasis n (α (e j))),
      coeFn_stdGaussianHermiteBasis n (α (e j))] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hprod : (∏ i : Fin n, aeval (x i) (hermite (α (e j) i)) /
        Real.sqrt ((α (e j) i).factorial : ℝ)) = ∏ i ∈ (e j).val, x i := by
      have hsub : (∏ i : Fin n, aeval (x i) (hermite (α (e j) i)) /
          Real.sqrt ((α (e j) i).factorial : ℝ)) =
          ∏ i : Fin n, if i ∈ (e j).val then x i else 1 :=
        Finset.prod_congr rfl fun i _ ↦ by
          by_cases hi : i ∈ (e j).val <;> simp [α, hi]
      have hpf : (∏ i : Fin n, if i ∈ (e j).val then x i else 1) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ (e j).val), x i :=
        (Finset.prod_filter (fun i : Fin n ↦ i ∈ (e j).val) (fun i ↦ x i)).symm
      have hfil : Finset.univ.filter (fun i : Fin n ↦ i ∈ (e j).val) = (e j).val := by
        ext i; simp
      rw [hfil] at hpf
      rw [hsub, hpf]
    rw [hprod]
  have hU_mem : ∀ j : Fin d, U_Lp j ∈ hermiteChaosSubspace n k := fun j ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨α (e j), hα_mem (e j), rfl⟩)
  have hU_proj_eq : ∀ j : Fin d, hermiteProj n k (U_Lp j) = U_Lp j := fun j ↦
    (hermiteChaosSubspace n k).starProjection_eq_self_iff.2 (hU_mem j)
  have hU_proj_ne : ∀ (j : Fin d) {m : ℕ}, m ≠ k → hermiteProj n m (U_Lp j) = 0 := fun j m hmk ↦ by
    have hsq : ‖hermiteProj n m (U_Lp j)‖ ^ 2 = 0 := by
      calc ‖hermiteProj n m (U_Lp j)‖ ^ 2
          = ⟪hermiteProj n m (U_Lp j), hermiteProj n m (U_Lp j)⟫ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪hermiteProj n m (U_Lp j), U_Lp j⟫ :=
            (inner_hermiteProj_eq_inner_self n m (U_Lp j) (U_Lp j)).symm
        _ = ⟪hermiteProj n m (U_Lp j), hermiteProj n k (U_Lp j)⟫ := by rw [hU_proj_eq j]
        _ = 0 := inner_hermiteProj_eq_zero_of_ne n hmk (U_Lp j) (U_Lp j)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  have hU_norm_sq : ∑ j : Fin d, ‖U_Lp j‖ ^ 2 = 1 := by
    have hterm : ∀ j : Fin d, ‖U_Lp j‖ ^ 2 = (d : ℝ)⁻¹ := fun j ↦ by
      rw [norm_smul, (stdGaussianHermiteBasis n).orthonormal.norm_eq_one _, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.2 hd_posR.le)]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd_posR.ne']
  let δ : ℝ := ∑ j : Fin d, ‖F_Lp j - U_Lp j‖ ^ 2
  have hδ_le : δ ≤ (2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ) := by
    have hterm : ∀ j : Fin d, ‖F_Lp j - U_Lp j‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin n), (F x j - U x j) ^ 2 ∂γ := fun j ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F_Lp j) (U_Lp j),
        coeFn_boundedMeasurableToLpTwo n (fun x ↦ F x j) (fMeas j) (fBdd j),
        hU_ae j] with x h1 h2 h3
      have h2' : (F_Lp j) x = F x j := h2
      simp only [h1, Pi.sub_apply, h2', h3, RCLike.inner_apply, conj_trivial, sq]
    have hint_j : ∀ j : Fin d,
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (F x j - U x j) ^ 2) γ := fun j ↦ by
      have hmem : MemLp (F_Lp j - U_Lp j) 2 γ := Lp.memLp _
      have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
      refine hsq.congr ?_
      filter_upwards [Lp.coeFn_sub (F_Lp j) (U_Lp j),
        coeFn_boundedMeasurableToLpTwo n (fun x ↦ F x j) (fMeas j) (fBdd j),
        hU_ae j] with x h1 h2 h3
      have h1' : (F_Lp j - U_Lp j) x = (F_Lp j) x - (U_Lp j) x := h1
      have h2' : (F_Lp j) x = F x j := h2
      have h3' : (U_Lp j) x = U x j := h3
      rw [h1', h2', h3', Real.norm_eq_abs, sq_abs]
    have hpt_le : ∀ x : EuclideanSpace ℝ (Fin n),
        (∑ j : Fin d, (F x j - U x j) ^ 2) ≤
        (((Nat.choose n k : ℝ)⁻¹) * (∑ s ∈ subsets, ∏ i ∈ s, x i ^ 2) - 1) ^ 2 := fun x ↦ by
      have hsum_norm : ∑ j : Fin d, (F x j - U x j) ^ 2 = ‖F x - U x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        rfl
      have hUnorm_sq : ‖U x‖ ^ 2 = ((Nat.choose n k : ℝ)⁻¹) *
          ∑ s ∈ subsets, ∏ i ∈ s, x i ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, ← hd_eq]
        have h1 : ∑ j : Fin d, (U x j) ^ 2 =
            ∑ j : Fin d, (d : ℝ)⁻¹ * ∏ i ∈ (e j).val, x i ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (√((d : ℝ)⁻¹) * ∏ i ∈ (e j).val, x i) ^ 2 =
            (d : ℝ)⁻¹ * ∏ i ∈ (e j).val, x i ^ 2
          rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hd_posR.le), Finset.prod_pow]
        rw [h1, ← Finset.mul_sum, ← Finset.sum_coe_sort subsets]
        exact congrArg ((d : ℝ)⁻¹ * ·)
          (Fintype.sum_equiv e _ (fun s : subsets ↦ ∏ i ∈ s.val, x i ^ 2) (fun _ ↦ rfl))
      rw [hsum_norm, ← hUnorm_sq]
      by_cases hx : ‖U x‖ ≤ 1
      · simp only [F, hx, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        exact sq_nonneg _
      · have hpos : 0 < ‖U x‖ := lt_of_le_of_lt zero_le_one (lt_of_not_ge hx)
        have h1le : 1 ≤ ‖U x‖ := le_of_not_ge hx
        have hsub_u : F x - U x = (‖U x‖⁻¹ - 1) • U x := by
          simp only [F, hx, ↓reduceIte, sub_smul, one_smul]
        have hneg : ‖U x‖⁻¹ - 1 ≤ 0 := sub_nonpos.2 (inv_le_one_of_one_le₀ h1le)
        have hdiff : ‖F x - U x‖ = ‖U x‖ - 1 := by
          rw [hsub_u, norm_smul, Real.norm_of_nonpos hneg]
          have hne : ‖U x‖ ≠ 0 := hpos.ne'
          field_simp
          ring
        have hle : ‖U x‖ - 1 ≤ ‖U x‖ ^ 2 - 1 := by nlinarith
        rw [hdiff]
        exact pow_le_pow_left₀ (sub_nonneg.2 h1le) hle 2
    have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (((Nat.choose n k : ℝ)⁻¹) * (∑ s ∈ subsets, ∏ i ∈ s, x i ^ 2) - 1) ^ 2) γ := by
      have hprob : IsProbabilityMeasure (stdGaussianPi n) := by
        dsimp [stdGaussianPi]; infer_instance
      have hmp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
          γ (stdGaussianPi n) :=
        (measurePreserving_toLp n).symm
      have hmemQ : MemLp (fun x : Fin n → ℝ ↦ chaosAvgSq n k x - 1) 2 (stdGaussianPi n) :=
        (memLp_chaosAvgSq n k).sub (memLp_const 1)
      have hmem' := hmemQ.comp_measurePreserving hmp
      simpa [chaosAvgSq, subsets, Function.comp_def, Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hmem'.aestronglyMeasurable).1 hmem'
    calc δ
        = ∑ j : Fin d, ∫ x : EuclideanSpace ℝ (Fin n), (F x j - U x j) ^ 2 ∂γ :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ∫ x : EuclideanSpace ℝ (Fin n), (∑ j : Fin d, (F x j - U x j) ^ 2) ∂γ :=
            (integral_finsetSum Finset.univ fun j _ ↦ hint_j j).symm
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin n),
            (((Nat.choose n k : ℝ)⁻¹) * (∑ s ∈ subsets, ∏ i ∈ s, x i ^ 2) - 1) ^ 2 ∂γ :=
            integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j) hint_rhs hpt_le
      _ ≤ (2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ) :=
            integral_multilinear_chaos_norm_sq_sub_one_le n k hk hkn
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hoff : ∀ j : Fin d,
      (∑' m : ℕ, if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2) ≤
        ‖F_Lp j - U_Lp j‖ ^ 2 := fun j ↦ by
    have hsumm1 : Summable (fun m : ℕ ↦ ‖hermiteProj n m (F_Lp j - U_Lp j)‖ ^ 2) :=
      (hasSum_norm_sq_hermiteProj n (F_Lp j - U_Lp j)).summable
    have hsumm2 : Summable (fun m : ℕ ↦
        if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) (fun m ↦ ?_)
        hsumm1
      by_cases hmk : m = k
      · simp [hmk]
      · simp only [hmk, ↓reduceIte, map_sub, hU_proj_ne j hmk, sub_zero, le_refl]
    calc (∑' m : ℕ, if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2)
        ≤ ∑' m : ℕ, ‖hermiteProj n m (F_Lp j - U_Lp j)‖ ^ 2 := by
            refine hsumm2.tsum_le_tsum (fun m ↦ ?_) hsumm1
            by_cases hmk : m = k
            · simp [hmk]
            · simp only [hmk, ↓reduceIte, map_sub, hU_proj_ne j hmk, sub_zero, le_refl]
      _ = ‖F_Lp j - U_Lp j‖ ^ 2 := (hasSum_norm_sq_hermiteProj n (F_Lp j - U_Lp j)).tsum_eq
  have hsum_F_lb : 1 - 2 * √δ ≤ ∑ j : Fin d, ‖F_Lp j‖ ^ 2 := by
    have hcs : ∑ j : Fin d, ‖U_Lp j‖ * ‖F_Lp j - U_Lp j‖ ≤ √δ := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun j : Fin d ↦ ‖U_Lp j‖) (fun j : Fin d ↦ ‖F_Lp j - U_Lp j‖)
      simpa [hU_norm_sq, δ] using h1
    have hterm_lb : ∀ j : Fin d,
        ‖U_Lp j‖ ^ 2 - 2 * (‖U_Lp j‖ * ‖F_Lp j - U_Lp j‖) ≤ ‖F_Lp j‖ ^ 2 := fun j ↦ by
      have htri := norm_sub_le (F_Lp j) (F_Lp j - U_Lp j)
      rw [sub_sub_cancel] at htri
      have hposF : 0 ≤ ‖F_Lp j‖ := norm_nonneg _
      have hposU : 0 ≤ ‖U_Lp j‖ := norm_nonneg _
      have hposD : 0 ≤ ‖F_Lp j - U_Lp j‖ := norm_nonneg _
      by_cases hdu : ‖F_Lp j - U_Lp j‖ ≤ ‖U_Lp j‖
      · have hsq : (‖U_Lp j‖ - ‖F_Lp j - U_Lp j‖) ^ 2 ≤ ‖F_Lp j‖ ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.2 hdu) (sub_le_iff_le_add.2 htri) 2
        nlinarith [sq_nonneg ‖F_Lp j - U_Lp j‖]
      · have hlt : ‖U_Lp j‖ < ‖F_Lp j - U_Lp j‖ := lt_of_not_ge hdu
        nlinarith [sq_nonneg ‖F_Lp j‖]
    calc 1 - 2 * √δ
        ≤ ∑ j : Fin d, ‖U_Lp j‖ ^ 2 - 2 * ∑ j : Fin d, ‖U_Lp j‖ * ‖F_Lp j - U_Lp j‖ := by
            rw [hU_norm_sq]
            linarith
      _ = ∑ j : Fin d, (‖U_Lp j‖ ^ 2 - 2 * (‖U_Lp j‖ * ‖F_Lp j - U_Lp j‖)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ j : Fin d, ‖F_Lp j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm_lb j
  have hsum_k_lb : 1 - 2 * √δ - δ ≤ ∑ j : Fin d, ‖hermiteProj n k (F_Lp j)‖ ^ 2 := by
    have hsplit_j : ∀ j : Fin d,
        ‖F_Lp j‖ ^ 2 = ‖hermiteProj n k (F_Lp j)‖ ^ 2 +
          ∑' m : ℕ, if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2 := fun j ↦ by
      have hhas := hasSum_norm_sq_hermiteProj n (F_Lp j)
      have hsplit := hhas.summable.tsum_eq_add_tsum_ite k
      simpa [hhas.tsum_eq] using hsplit
    have hsum_F : ∑ j : Fin d, ‖F_Lp j‖ ^ 2 =
        (∑ j : Fin d, ‖hermiteProj n k (F_Lp j)‖ ^ 2) +
          ∑ j : Fin d, ∑' m : ℕ, if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hsplit_j j
    have hsum_off : (∑ j : Fin d,
        ∑' m : ℕ, if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2) ≤ δ :=
      Finset.sum_le_sum fun j _ ↦ hoff j
    linarith
  have hterm_sdp : ∀ j : Fin d,
      |c k| * ‖hermiteProj n k (F_Lp j)‖ ^ 2 -
        M * (∑' m : ℕ, if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2) ≤
      operatorBilin (hermiteGameOp n c hcb) (fun x ↦ F x j) (fun x ↦ G x j) (fMeas j) (fBdd j) :=
    fun j ↦ by
      have hbilin : operatorBilin (hermiteGameOp n c hcb) (fun x ↦ F x j) (fun x ↦ G x j)
          (fMeas j) (fBdd j) = σ * ⟪hermiteGame n c hcb (F_Lp j), F_Lp j⟫ := by
        rw [operatorBilin_hermiteGameOp_eq_hermiteGameVal n c hcb (fMeas j) (fBdd j) (gMeas j)
          (gBdd j)]
        change ⟪hermiteGame n c hcb (F_Lp j), G_Lp j⟫ = σ * ⟪hermiteGame n c hcb (F_Lp j), F_Lp j⟫
        rw [hG_Lp j, real_inner_smul_right]
      have hterm_eq : ∀ m : ℕ,
          σ * (c m * ⟪hermiteProj n m (F_Lp j), hermiteProj n m (F_Lp j)⟫) =
            (σ * c m) * ‖hermiteProj n m (F_Lp j)‖ ^ 2 := fun m ↦ by
        rw [real_inner_self_eq_norm_sq]
        ring
      have hinner_eq : σ * ⟪hermiteGame n c hcb (F_Lp j), F_Lp j⟫ =
          ∑' m : ℕ, (σ * c m) * ‖hermiteProj n m (F_Lp j)‖ ^ 2 := by
        rw [← (hasSum_inner_hermiteGame n c hcb (F_Lp j) (F_Lp j)).tsum_eq, ← tsum_mul_left]
        exact tsum_congr hterm_eq
      have hsumm0 := (hasSum_inner_hermiteGame n c hcb (F_Lp j) (F_Lp j)).summable.mul_left σ
      have hsumm : Summable (fun m : ℕ ↦ (σ * c m) * ‖hermiteProj n m (F_Lp j)‖ ^ 2) :=
        hsumm0.congr hterm_eq
      rw [hbilin, hinner_eq, hsumm.tsum_eq_add_tsum_ite k]
      have hk_term : (σ * c k) * ‖hermiteProj n k (F_Lp j)‖ ^ 2 =
          |c k| * ‖hermiteProj n k (F_Lp j)‖ ^ 2 := by
        rw [mul_comm σ (c k), hσ_mul]
      have hsumm_ite_sq : Summable (fun m : ℕ ↦
          if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2) := by
        refine Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) (fun m ↦ ?_)
          (hasSum_norm_sq_hermiteProj n (F_Lp j)).summable
        by_cases hmk : m = k
        · simp [hmk]
        · simp only [hmk, ↓reduceIte, le_refl]
      have hsumm_off : Summable (fun m : ℕ ↦
          if m = k then (0 : ℝ) else -M * ‖hermiteProj n m (F_Lp j)‖ ^ 2) := by
        have h1 : (fun m : ℕ ↦ if m = k then (0 : ℝ) else -M * ‖hermiteProj n m (F_Lp j)‖ ^ 2) =
            fun m ↦ (-M) * (if m = k then 0 else ‖hermiteProj n m (F_Lp j)‖ ^ 2) := by
          ext m; split_ifs <;> simp
        exact h1 ▸ hsumm_ite_sq.mul_left (-M)
      have hsumm_ite : Summable (fun m : ℕ ↦
          if m = k then (0 : ℝ) else (σ * c m) * ‖hermiteProj n m (F_Lp j)‖ ^ 2) := by
        refine Summable.of_norm_bounded hsumm.norm fun m ↦ ?_
        by_cases hmk : m = k
        · simp only [hmk, ↓reduceIte, norm_zero]
          positivity
        · simp only [hmk, ↓reduceIte, le_refl]
      have hoff_ge : -M * (∑' m : ℕ, if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2) ≤
          ∑' m : ℕ, if m = k then (0 : ℝ) else (σ * c m) * ‖hermiteProj n m (F_Lp j)‖ ^ 2 := by
        have h1 : -M * (∑' m : ℕ, if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2) =
            ∑' m : ℕ, if m = k then (0 : ℝ) else -M * ‖hermiteProj n m (F_Lp j)‖ ^ 2 := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ by split_ifs <;> ring
        rw [h1]
        refine hsumm_off.tsum_le_tsum (fun m ↦ ?_) hsumm_ite
        by_cases hmk : m = k
        · simp [hmk]
        · simp only [hmk, ↓reduceIte]
          have hcm : -M ≤ σ * c m := by
            have habs : |σ * c m| ≤ M := by
              rw [abs_mul, hσ_abs, one_mul]
              exact le_csSup hcb ⟨m, rfl⟩
            exact (abs_le.1 habs).1
          exact mul_le_mul_of_nonneg_right hcm (sq_nonneg _)
      rw [hk_term]
      linarith
  have hfinal_lb :
      |c k| * (1 - 2 * √δ - δ) - M * δ ≤ operatorSdp (hermiteGameOp n c hcb) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_k_lb (abs_nonneg (c k))
    have h2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hoff j) hM0
    have h12 : |c k| * (1 - 2 * √δ - δ) - M * δ ≤
        |c k| * (∑ j : Fin d, ‖hermiteProj n k (F_Lp j)‖ ^ 2) -
          M * (∑ j : Fin d, ∑' m : ℕ,
            if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2) :=
      sub_le_sub h1 h2
    calc |c k| * (1 - 2 * √δ - δ) - M * δ
        ≤ |c k| * (∑ j : Fin d, ‖hermiteProj n k (F_Lp j)‖ ^ 2) -
            M * (∑ j : Fin d, ∑' m : ℕ,
              if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2) := h12
      _ = ∑ j : Fin d, (|c k| * ‖hermiteProj n k (F_Lp j)‖ ^ 2 -
            M * (∑' m : ℕ, if m = k then (0 : ℝ) else ‖hermiteProj n m (F_Lp j)‖ ^ 2)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ j : Fin d, operatorBilin (hermiteGameOp n c hcb)
            (fun x ↦ F x j) (fun x ↦ G x j) (fMeas j) (fBdd j) :=
            Finset.sum_le_sum fun j _ ↦ hterm_sdp j
      _ ≤ operatorSdp (hermiteGameOp n c hcb) := hsdp_sum
  have herr_mono :
      |c k| - (|c k| + M) *
        (2 * √((2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ)) +
          (2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ)) ≤
      |c k| * (1 - 2 * √δ - δ) - M * δ := by
    set B := (2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)) / (n : ℝ)
    have hsqrt_le : √δ ≤ √B := Real.sqrt_le_sqrt hδ_le
    have h1 : |c k| * (1 - 2 * √B - B) ≤ |c k| * (1 - 2 * √δ - δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg (c k))
    have h2 : M * δ ≤ M * B := mul_le_mul_of_nonneg_left hδ_le hM0
    have h3 : |c k| - (|c k| + M) * (2 * √B + B) =
        |c k| * (1 - 2 * √B - B) - M * B - M * (2 * √B) := by ring
    have h4 : 0 ≤ M * (2 * √B) := mul_nonneg hM0 (mul_nonneg zero_le_two (Real.sqrt_nonneg B))
    linarith
  exact herr_mono.trans hfinal_lb

/-- **Proposition**: For any Hermite projection game
`A = ∑' k, c k • Π_k` with bounded coefficients `hcb`,
`lim_{n → ∞} operatorSdp (hermiteGameOp n c hcb) = sSup (Set.range fun k ↦ |c k|)`. -/
theorem tendsto_operatorSdp_hermiteGame (c : ℕ → ℝ)
    (hcb : BddAbove (Set.range fun k ↦ |c k|)) :
    Tendsto (fun n : ℕ ↦ operatorSdp (hermiteGameOp n c hcb)) atTop
      (𝓝 (sSup (Set.range fun k ↦ |c k|))) := by
  let M := sSup (Set.range fun k ↦ |c k|)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨k, rfl⟩, hk_gt⟩ := exists_lt_of_lt_csSup
    (⟨|c 0|, 0, rfl⟩ : (Set.range fun j : ℕ ↦ |c j|).Nonempty) (by linarith : M - ε / 2 < M)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hub : operatorSdp (hermiteGameOp n c hcb) ≤ M := operatorSdp_hermiteGameOp_le n c hcb
    let σ : ℝ := if 0 ≤ c 0 then 1 else -1
    have hσ_abs : |σ| = 1 := by by_cases h : 0 ≤ c 0 <;> simp [σ, h]
    have hσ_mul : c 0 * σ = |c 0| := by
      by_cases h : 0 ≤ c 0
      · simp [σ, h, abs_of_nonneg h]
      · simp [σ, h, abs_of_neg (lt_of_not_ge h)]
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ σ)
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by
      rw [EuclideanSpace.norm_eq]
      simp [f, hσ_abs]
    have hg1 : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by
      rw [EuclideanSpace.norm_eq]
      simp [g]
    have hsdp := sum_operatorBilin_euclidean_le_operatorSdp (hermiteGameOp n c hcb) 1
      measurable_const measurable_const hf1 hg1
    have hval0 : operatorBilin (hermiteGameOp n c hcb)
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ σ)
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
        measurable_const (fun _ ↦ hσ_abs.le) = |c 0| := by
      rw [operatorBilin_hermiteGameOp_eq_hermiteGameVal n c hcb measurable_const
        (fun _ ↦ hσ_abs.le) measurable_const (fun _ ↦ le_rfl)]
      have hf_eq : boundedMeasurableToLpTwo n (fun _ : EuclideanSpace ℝ (Fin n) ↦ σ)
          measurable_const (fun _ ↦ hσ_abs.le) = σ • stdGaussianHermiteBasis n 0 := by
        refine Lp.ext ?_
        filter_upwards [coeFn_boundedMeasurableToLpTwo n
            (fun _ : EuclideanSpace ℝ (Fin n) ↦ σ) measurable_const (fun _ ↦ hσ_abs.le),
          Lp.coeFn_smul σ (stdGaussianHermiteBasis n 0),
          coeFn_stdGaussianHermiteBasis n 0] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        simp
      have hg_eq : boundedMeasurableToLpTwo n (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
          measurable_const (fun _ ↦ le_rfl) = stdGaussianHermiteBasis n 0 := by
        refine Lp.ext ?_
        filter_upwards [coeFn_boundedMeasurableToLpTwo n
            (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) measurable_const (fun _ ↦ le_rfl),
          coeFn_stdGaussianHermiteBasis n 0] with x h1 h2
        rw [h1, h2]
        simp
      rw [hermiteGameVal_def, hf_eq, hg_eq, map_smul, real_inner_smul_left]
      have hb0_mem : stdGaussianHermiteBasis n 0 ∈ hermiteChaosSubspace n 0 :=
        Submodule.subset_span ⟨0, by simp [mem_degreeMultiIndexFinset_iff], rfl⟩
      have hb0_proj : hermiteProj n 0 (stdGaussianHermiteBasis n 0) =
          stdGaussianHermiteBasis n 0 :=
        (hermiteChaosSubspace n 0).starProjection_eq_self_iff.2 hb0_mem
      have hgame0 : hermiteGame n c hcb (stdGaussianHermiteBasis n 0) =
          c 0 • stdGaussianHermiteBasis n 0 := by
        refine eq_of_forall_hermiteProj_eq fun m ↦ ?_
        rw [hermiteProj_hermiteGame, map_smul]
        by_cases hm0 : m = 0
        · subst hm0
          rw [hb0_proj]
        · have hzero : hermiteProj n m (stdGaussianHermiteBasis n 0) = 0 := by
            have hsq : ‖hermiteProj n m (stdGaussianHermiteBasis n 0)‖ ^ 2 = 0 := by
              calc ‖hermiteProj n m (stdGaussianHermiteBasis n 0)‖ ^ 2
                  = ⟪hermiteProj n m (stdGaussianHermiteBasis n 0),
                      hermiteProj n m (stdGaussianHermiteBasis n 0)⟫ :=
                    (real_inner_self_eq_norm_sq _).symm
                _ = ⟪hermiteProj n m (stdGaussianHermiteBasis n 0),
                      stdGaussianHermiteBasis n 0⟫ :=
                    (inner_hermiteProj_eq_inner_self n m (stdGaussianHermiteBasis n 0)
                      (stdGaussianHermiteBasis n 0)).symm
                _ = ⟪hermiteProj n m (stdGaussianHermiteBasis n 0),
                      hermiteProj n 0 (stdGaussianHermiteBasis n 0)⟫ := by rw [hb0_proj]
                _ = 0 := inner_hermiteProj_eq_zero_of_ne n hm0 _ _
            exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
          rw [hzero, smul_zero, smul_zero]
      rw [hgame0, real_inner_smul_left, real_inner_self_eq_norm_sq,
        (stdGaussianHermiteBasis n).orthonormal.norm_eq_one 0, one_pow, mul_one,
        mul_comm σ (c 0), hσ_mul]
    have hlb : |c 0| ≤ operatorSdp (hermiteGameOp n c hcb) := by
      have hsum1 : (∑ j : Fin 1,
          operatorBilin (hermiteGameOp n c hcb) (fun x ↦ f x j) (fun x ↦ g x j)
            measurable_const
            (fun x ↦ (PiLp.norm_apply_le (f x) j).trans (hf1 x))) =
          operatorBilin (hermiteGameOp n c hcb)
            (fun _ : EuclideanSpace ℝ (Fin n) ↦ σ)
            (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
            measurable_const (fun _ ↦ hσ_abs.le) :=
        Fin.sum_univ_one _
      exact (hval0.symm.trans hsum1.symm).le.trans hsdp
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · let C : ℝ := 2 * (k : ℝ) ^ 2 * 3 ^ (k - 1)
    let err : ℕ → ℝ := fun n ↦ (|c k| + M) * (2 * √(C / (n : ℝ)) + C / (n : ℝ))
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsqrt : Tendsto (fun n : ℕ ↦ √(C / (n : ℝ))) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero] using hdiv.sqrt
      have hinner : Tendsto (fun n : ℕ ↦ 2 * √(C / (n : ℝ)) + C / (n : ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul hsqrt).add hdiv
      have herr_eq : (fun n : ℕ ↦ (|c k| + M) * (2 * √(C / (n : ℝ)) + C / (n : ℝ))) = err :=
        rfl
      exact herr_eq ▸ by simpa only [mul_zero] using tendsto_const_nhds.mul hinner
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 herr_lim (ε / 2) (half_pos hε)
    have hev_err : ∀ᶠ n : ℕ in atTop, err n < ε / 2 :=
      eventually_atTop.2 ⟨N2, fun n hn ↦
        (le_abs_self (err n)).trans_lt (by simpa [Real.dist_eq] using hN2 n hn)⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((operatorSdp_hermiteGameOp_ge_of_pos c hcb hk_pos).and hev_err)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlb_n, herr_n⟩ := hN n hn
    have hub_n : operatorSdp (hermiteGameOp n c hcb) ≤ M := operatorSdp_hermiteGameOp_le n c hcb
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

end AsymptoticSdpValue

end ProbabilityTheory
