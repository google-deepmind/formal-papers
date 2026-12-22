module

public import PaperLib.Analysis.Approximation.HaarSubspace
public import PaperLib.Analysis.Fourier.Summability.Convergence

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# M. Riesz Projection, Periodic Conjugate Operators, and Partial-Sum Operators

This module develops $L^p(\mathrm{AddCircle}\ T)$ Fourier-analytic projection, conjugation, and
partial-sum operator theory on the additive circle `AddCircle T` (`[Fact (0 < T)]`, Haar measure
`haarAddCircle`):

1. **Real Fourier coefficients, trigonometric partial sums, and $L^p$ Fourier uniqueness**:
   `AddCircle.realCosCoeff`, `AddCircle.realSinCoeff`, `AddCircle.realFourierPartialSum`,
   `AddCircle.ofReal_realFourierPartialSum`, and `AddCircle.ext_fourierCoeff_Lp`.
2. **M. Riesz's theorem (`1 < p < ∞`)**: analytic-polynomial even-power vanishing
   (`AddCircle.integral_pow_posTrigPoly_eq_zero`), the $L^{2m}$ real-part inequality
   (`AddCircle.eLpNorm_im_le_of_posTrigPoly`), Riesz--Thorin interpolation and $L^p$--$L^q$ duality,
   the bounded Riesz projection `AddCircle.rieszProjLp`, periodic conjugate operators
   `AddCircle.conjugateLp` and `AddCircle.realConjugateLp`, and uniformly bounded partial-sum
   operators `AddCircle.circlePartialSumLpCLM` and `AddCircle.realFourierPartialSumLp`.

## Main declarations

* `AddCircle.realCosCoeff`, `AddCircle.realSinCoeff`, `AddCircle.realFourierPartialSum`,
  `AddCircle.ofReal_realFourierPartialSum`, `AddCircle.ext_fourierCoeff_Lp`
* `AddCircle.integral_pow_posTrigPoly_eq_zero`, `AddCircle.eLpNorm_im_le_of_posTrigPoly`,
  `AddCircle.rieszProjLp`, `AddCircle.fourierCoeff_rieszProjLp`, `AddCircle.conjugateLp`,
  `AddCircle.fourierCoeff_conjugateLp`, `AddCircle.conjugateLp_comp_self`,
  `AddCircle.realConjugateLp`, `AddCircle.ofReal_realConjugateLp`,
  `AddCircle.circlePartialSumLpCLM`, `AddCircle.exists_norm_circlePartialSumLpCLM_le`,
  `AddCircle.realFourierPartialSumLp`, `AddCircle.exists_norm_realFourierPartialSumLp_le`

## References

* Alexander Kushpel, *Optimal linear approximation and isometric extensions*, arXiv:2402.05475
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal NNReal Topology

namespace AddCircle

/-! ### 1. Real Fourier Coefficients, Partial Sums, and `Lp` Uniqueness -/

section RealFourier
variable {T : ℝ} [hT : Fact (0 < T)]

private lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle T → E} (hf : Continuous f) : Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma eLpNorm_ofReal {f : AddCircle T → ℝ} (hf : AEStronglyMeasurable f haarAddCircle)
    (p : ℝ≥0∞) : eLpNorm (fun x ↦ (f x : ℂ)) p haarAddCircle = eLpNorm f p haarAddCircle :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun _ ↦ by simp)

private lemma eLpNorm_I_mul {f : AddCircle T → ℂ} (hf : AEStronglyMeasurable f haarAddCircle)
    (p : ℝ≥0∞) : eLpNorm (fun x ↦ Complex.I * f x) p haarAddCircle = eLpNorm f p haarAddCircle :=
  eLpNorm_congr_norm_ae (aestronglyMeasurable_const.mul hf) hf
    (Eventually.of_forall fun _ ↦ by simp)

private lemma fourierCoeff_ofReal_add {f g : AddCircle T → ℝ} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) (k : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ ((f + g) x : ℂ)) k =
      fourierCoeff (fun x ↦ (f x : ℂ)) k + fourierCoeff (fun x ↦ (g x : ℂ)) k := by
  rw [show (fun x : AddCircle T ↦ ((f + g) x : ℂ)) = (fun x ↦ (f x : ℂ)) + fun x ↦ (g x : ℂ) by
    ext; simp]
  exact congr_fun (fourierCoeff_add hf.ofReal hg.ofReal) k

private lemma fourierCoeff_ofReal_smul (c : ℝ) (f : AddCircle T → ℝ) (k : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ ((c • f) x : ℂ)) k =
      (c : ℂ) * fourierCoeff (fun x ↦ (f x : ℂ)) k := by
  simpa [Pi.smul_apply, smul_eq_mul] using
    fourierCoeff_const_mul (fun x : AddCircle T ↦ (f x : ℂ)) (c : ℂ) k

/-- The `k`-th real cosine Fourier coefficient `2 * Re (f̂(k))` of `f : AddCircle T → ℝ`. -/
def realCosCoeff (f : AddCircle T → ℝ) (k : ℕ) : ℝ :=
  2 * (fourierCoeff (fun x ↦ (f x : ℂ)) (k : ℤ)).re

theorem realCosCoeff_def (f : AddCircle T → ℝ) (k : ℕ) :
    realCosCoeff f k = 2 * (fourierCoeff (fun x ↦ (f x : ℂ)) (k : ℤ)).re := by rfl

@[simp, grind =] theorem realCosCoeff_zero_fun (k : ℕ) :
    realCosCoeff (0 : AddCircle T → ℝ) k = 0 := by simp [realCosCoeff, fourierCoeff]

/-- The `k`-th real sine Fourier coefficient `-2 * Im (f̂(k))` of `f : AddCircle T → ℝ`. -/
def realSinCoeff (f : AddCircle T → ℝ) (k : ℕ) : ℝ :=
  -2 * (fourierCoeff (fun x ↦ (f x : ℂ)) (k : ℤ)).im

theorem realSinCoeff_def (f : AddCircle T → ℝ) (k : ℕ) :
    realSinCoeff f k = -2 * (fourierCoeff (fun x ↦ (f x : ℂ)) (k : ℤ)).im := by rfl

@[simp, grind =] theorem realSinCoeff_zero (f : AddCircle T → ℝ) : realSinCoeff f 0 = 0 := by
  rw [realSinCoeff, fourierCoeff]
  simp only [Nat.cast_zero, neg_zero, fourier_zero, smul_eq_mul, one_mul]
  by_cases hf : Integrable f haarAddCircle
  · rw [show (∫ t : AddCircle T, (f t : ℂ) ∂haarAddCircle).im = 0 by
      simpa using (Complex.imCLM.integral_comp_comm hf.ofReal).symm, mul_zero]
  · rw [integral_undef fun h ↦ hf (by simpa using Complex.reCLM.integrable_comp h),
      Complex.zero_im, mul_zero]

/-- Almost-everywhere congruence for `AddCircle.realCosCoeff`. -/
theorem realCosCoeff_congr_ae {f g : AddCircle T → ℝ} (hfg : f =ᵐ[haarAddCircle] g) (k : ℕ) :
    realCosCoeff f k = realCosCoeff g k := by
  rw [realCosCoeff, realCosCoeff, congr_fun (fourierCoeff_congr_ae
    (f := fun x ↦ (f x : ℂ)) (g := fun x ↦ (g x : ℂ)) (hfg.mono fun _ h ↦ by simp [h])) (k : ℤ)]

/-- Almost-everywhere congruence for `AddCircle.realSinCoeff`. -/
theorem realSinCoeff_congr_ae {f g : AddCircle T → ℝ} (hfg : f =ᵐ[haarAddCircle] g) (k : ℕ) :
    realSinCoeff f k = realSinCoeff g k := by
  rw [realSinCoeff, realSinCoeff, congr_fun (fourierCoeff_congr_ae
    (f := fun x ↦ (f x : ℂ)) (g := fun x ↦ (g x : ℂ)) (hfg.mono fun _ h ↦ by simp [h])) (k : ℤ)]

/-- Additivity of `AddCircle.realCosCoeff` for Haar-integrable real functions. -/
theorem realCosCoeff_add {f g : AddCircle T → ℝ} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) (k : ℕ) :
    realCosCoeff (f + g) k = realCosCoeff f k + realCosCoeff g k := by
  rw [realCosCoeff, realCosCoeff, realCosCoeff, fourierCoeff_ofReal_add hf hg, Complex.add_re]; ring

/-- Additivity of `AddCircle.realSinCoeff` for Haar-integrable real functions. -/
theorem realSinCoeff_add {f g : AddCircle T → ℝ} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) (k : ℕ) :
    realSinCoeff (f + g) k = realSinCoeff f k + realSinCoeff g k := by
  rw [realSinCoeff, realSinCoeff, realSinCoeff, fourierCoeff_ofReal_add hf hg, Complex.add_im]; ring

/-- Real homogeneity of `AddCircle.realCosCoeff`. -/
theorem realCosCoeff_smul (c : ℝ) (f : AddCircle T → ℝ) (k : ℕ) :
    realCosCoeff (c • f) k = c * realCosCoeff f k := by
  rw [realCosCoeff, realCosCoeff, fourierCoeff_ofReal_smul, Complex.re_ofReal_mul]; ring

/-- Real homogeneity of `AddCircle.realSinCoeff`. -/
theorem realSinCoeff_smul (c : ℝ) (f : AddCircle T → ℝ) (k : ℕ) :
    realSinCoeff (c • f) k = c * realSinCoeff f k := by
  rw [realSinCoeff, realSinCoeff, fourierCoeff_ofReal_smul, Complex.im_ofReal_mul]; ring

end RealFourier

section RealFourierExplicitT
variable (T : ℝ) [Fact (0 < T)]

/-- The `N`-th **real trigonometric Fourier partial sum** (excluding the constant `0`-th term). -/
def realFourierPartialSum (N : ℕ) (f : AddCircle T → ℝ) (x : AddCircle T) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    (realCosCoeff f k * realFourierCos T k x + realSinCoeff f k * realFourierSin T k x)

theorem realFourierPartialSum_def (N : ℕ) (f : AddCircle T → ℝ) :
    realFourierPartialSum T N f = fun x ↦ ∑ k ∈ Finset.Icc 1 N,
      (realCosCoeff f k * realFourierCos T k x + realSinCoeff f k * realFourierSin T k x) := by rfl

@[simp, grind =] theorem realFourierPartialSum_apply (N : ℕ) (f : AddCircle T → ℝ)
    (x : AddCircle T) : realFourierPartialSum T N f x = ∑ k ∈ Finset.Icc 1 N,
      (realCosCoeff f k * realFourierCos T k x + realSinCoeff f k * realFourierSin T k x) := by rfl

end RealFourierExplicitT

section RealFourierProps
variable {T : ℝ} [Fact (0 < T)]

@[grind =] theorem realFourierPartialSum_zero_left (f : AddCircle T → ℝ) (x : AddCircle T) :
    realFourierPartialSum T 0 f x = 0 := by simp

@[fun_prop] theorem continuous_realFourierPartialSum (N : ℕ) (f : AddCircle T → ℝ) :
    Continuous (realFourierPartialSum T N f) := by rw [realFourierPartialSum_def]; fun_prop

private lemma fourierCoeff_ofReal_neg (f : AddCircle T → ℝ) (k : ℤ) :
    fourierCoeff (fun y ↦ (f y : ℂ)) (-k) = conj (fourierCoeff (fun y ↦ (f y : ℂ)) k) := by
  simp only [fourierCoeff, smul_eq_mul, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [map_mul, ← fourier_neg, neg_neg, Complex.conj_ofReal]

private lemma sum_Icc_neg_to_nat {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℤ → M) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N, g m =
      g 0 + ∑ k ∈ Finset.Icc (1 : ℕ) N, (g (k : ℤ) + g (-(k : ℤ))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hL : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hR : Finset.Icc (1 : ℕ) (n + 1) = insert (n + 1) (Finset.Icc (1 : ℕ) n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hL, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      hR, Finset.sum_insert (by simp)]; abel

/-- Complex-valued bridge: `(realFourierPartialSum T N f x : ℂ)` equals
`circlePartialSum N (fun y ↦ (f y : ℂ)) x - fourierCoeff (fun y ↦ (f y : ℂ)) 0`. -/
theorem ofReal_realFourierPartialSum (N : ℕ) (f : AddCircle T → ℝ) (x : AddCircle T) :
    (realFourierPartialSum T N f x : ℂ) =
      circlePartialSum (T := T) N (fun y ↦ (f y : ℂ)) x -
        fourierCoeff (fun y ↦ (f y : ℂ)) 0 := by
  rw [circlePartialSum_apply,
    sum_Icc_neg_to_nat N (fun m ↦ fourier m x • fourierCoeff (fun y ↦ (f y : ℂ)) m)]
  simp only [fourier_zero, smul_eq_mul, one_mul, add_sub_cancel_left,
    realFourierPartialSum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr (M := ℂ) rfl fun k _ ↦ ?_
  rw [fourierCoeff_ofReal_neg f k, fourier_neg]
  simp only [realCosCoeff_def, realSinCoeff_def, realFourierCos_apply, realFourierSin_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Real-part formulation of `AddCircle.ofReal_realFourierPartialSum`. -/
theorem realFourierPartialSum_eq_re_circlePartialSum_sub (N : ℕ) (f : AddCircle T → ℝ)
    (x : AddCircle T) :
    realFourierPartialSum T N f x =
      (circlePartialSum (T := T) N (fun y ↦ (f y : ℂ)) x -
        fourierCoeff (fun y ↦ (f y : ℂ)) 0).re := by
  simpa using congrArg Complex.re (ofReal_realFourierPartialSum N f x)

private lemma fourierCoeff_finset_sum_z {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → ℤ)
    (k : ℤ) :
    fourierCoeff (fun y : AddCircle T ↦ ∑ i ∈ s, c i • fourier (g i) y) k =
      ∑ i ∈ s, if k = g i then c i else 0 := by
  let F : ι → AddCircle T → ℂ := fun i y ↦ c i • fourier (g i) y
  rw [show (fun y : AddCircle T ↦ ∑ i ∈ s, c i • fourier (g i) y) = ∑ i ∈ s, F i by
      ext; simp [F],
    congr_fun (fourierCoeff_sum s F fun i _ ↦ integrable_of_continuous (by fun_prop)) k,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show F i = c i • (fourier (g i) : AddCircle T → ℂ) from rfl,
    fourierCoeff_const_smul, fourierCoeff_fourier, smul_eq_mul]
  by_cases h : k = g i <;> simp [h]

private lemma fourierCoeff_finset_Icc_sum (N : ℕ) (c : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j • fourier j x) k =
      if k ∈ Finset.Icc (-(N : ℤ)) N then c k else 0 := by
  rw [fourierCoeff_finset_sum_z]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ absurd hk h)]; simp [hk]
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]]; simp [hk]

private lemma integral_fourier_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ x : AddCircle T, fourier k x ∂haarAddCircle = 0 := by
  simpa [fourierCoeff, Pi.single_apply, hk.symm] using
    congr_fun (fourierCoeff_fourier (T := T) k) 0

private lemma ae_eq_of_forall_fourierCoeff_eq {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle)
    (h : ∀ k : ℤ, fourierCoeff f k = fourierCoeff g k) : f =ᵐ[haarAddCircle] g := by
  have hfc (k : ℤ) : fourierCoeff (f - g) k = 0 := by
    rw [show f - g = f + (-1 : ℂ) • g by ext; simp [sub_eq_add_neg],
      congr_fun (fourierCoeff_add hf (hg.smul (-1))) k, Pi.add_apply,
      fourierCoeff_const_smul, smul_eq_mul, h k]; ring
  have htend := tendsto_eLpNorm_circleCesaroMean_sub (T := T) le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr (hf.sub hg))
  have hsimp (N : ℕ) : eLpNorm (circleCesaroMean N (f - g) - (f - g)) 1 haarAddCircle =
      eLpNorm (f - g) 1 haarAddCircle := by
    rw [show circleCesaroMean N (f - g) = 0 by ext; rw [circleCesaroMean_eq_sum]; simp [hfc],
      show (0 : AddCircle T → ℂ) - (f - g) = -(f - g) by ext; simp, eLpNorm_neg]
  simp_rw [hsimp] at htend
  exact ((eLpNorm_eq_zero_iff one_ne_zero).mp
    (tendsto_nhds_unique tendsto_const_nhds htend)).mono fun _ hx ↦ sub_eq_zero.mp hx

/-- **Fourier uniqueness on `Lp ℂ p (haarAddCircle (T := T))`** (`1 ≤ p ≤ ∞`). -/
theorem ext_fourierCoeff_Lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {f g : Lp ℂ p (haarAddCircle (T := T))} (h : ∀ k : ℤ, fourierCoeff f k = fourierCoeff g k) :
    f = g :=
  Lp.ext (ae_eq_of_forall_fourierCoeff_eq ((Lp.memLp f).integrable hp.out)
    ((Lp.memLp g).integrable hp.out) h)

end RealFourierProps

/-! ### 2. M. Riesz Theorem, Riesz Projection, Conjugate Function, and Partial-Sum Operators -/

section MRieszTheorem
variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
private lemma exists_posTrigPoly_pow (N : ℕ) (c : ℕ → ℂ) :
    ∀ r : ℕ, 1 ≤ r → ∃ (M : ℕ) (d : ℕ → ℂ), ∀ x : AddCircle T,
      (∑ k ∈ Finset.Icc 1 N, c k • fourier (k : ℤ) x) ^ r =
        ∑ k ∈ Finset.Icc 1 M, d k • fourier (k : ℤ) x := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact ⟨N, c, fun _ ↦ by simp⟩
  | succ r _ ih =>
    obtain ⟨M, d, hd⟩ := ih; let P := Finset.Icc 1 M ×ˢ Finset.Icc 1 N
    refine ⟨M + N, fun n ↦ ∑ p ∈ P, if p.1 + p.2 = n then d p.1 * c p.2 else 0, fun x ↦ ?_⟩
    rw [pow_succ, hd x, Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_eq_mul]
    rw [show (∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 N,
          (d i * fourier (i : ℤ) x) * (c j * fourier (j : ℤ) x)) =
        ∑ p ∈ P, (d p.1 * c p.2) * fourier ((p.1 + p.2 : ℕ) : ℤ) x by
      rw [← Finset.sum_product']
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_add, fourier_add]; ring]
    symm
    calc ∑ n ∈ Finset.Icc 1 (M + N),
          (∑ p ∈ P, if p.1 + p.2 = n then d p.1 * c p.2 else 0) * fourier (n : ℤ) x
        = ∑ p ∈ P, ∑ n ∈ Finset.Icc 1 (M + N),
            if p.1 + p.2 = n then d p.1 * c p.2 * fourier (n : ℤ) x else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      _ = ∑ p ∈ P, d p.1 * c p.2 * fourier ((p.1 + p.2 : ℕ) : ℤ) x :=
          Finset.sum_congr rfl fun p hp ↦ by
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            rw [Finset.sum_ite_eq_of_mem _ _ _ (by rw [Finset.mem_Icc] at h1 h2 ⊢; omega)]

/-- **Analytic polynomial vanishing identity**: for any strictly positive-frequency trigonometric
polynomial `F(x) = ∑ k ∈ Finset.Icc 1 N, c k • fourier (k : ℤ) x` and `m ≥ 1`,
`∫ x, (F x) ^ (2 * m) ∂haarAddCircle = 0`. -/
theorem integral_pow_posTrigPoly_eq_zero (N : ℕ) (c : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x : AddCircle T,
      (∑ k ∈ Finset.Icc 1 N, c k • fourier (k : ℤ) x) ^ (2 * m) ∂haarAddCircle = 0 := by
  obtain ⟨M, d, hd⟩ := exists_posTrigPoly_pow (T := T) N c (2 * m) (by omega)
  simp_rw [hd]
  rw [integral_finsetSum (f := fun k x ↦ d k • fourier (k : ℤ) x) _
    fun _ _ ↦ integrable_of_continuous (by fun_prop)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : (k : ℤ) ≠ 0 := by have := Finset.mem_Icc.mp hk; omega
  simp only [smul_eq_mul, integral_const_mul, integral_fourier_eq_zero hk0, mul_zero]

private lemma eLpNorm_real_pow_toReal {u : AddCircle T → ℝ} (hu : Continuous u) {d : ℕ}
    (hd : 1 ≤ d) :
    eLpNorm u (d : ℝ≥0∞) haarAddCircle =
      ENNReal.ofReal ((∫ x, |u x| ^ d ∂haarAddCircle) ^ (1 / (d : ℝ))) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top d) hu.aestronglyMeasurable, ENNReal.toReal_natCast,
    show ∫⁻ x : AddCircle T, ‖u x‖ₑ ^ (d : ℝ) ∂haarAddCircle =
        ENNReal.ofReal (∫ x, |u x| ^ d ∂haarAddCircle) by
      rw [ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ |u x| ^ d)
        (integrable_of_continuous (by fun_prop)) (Eventually.of_forall fun _ ↦ by positivity)]
      exact lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          (Nat.cast_nonneg _), Real.rpow_natCast],
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]

private lemma cauchy_poly_root_bound {d : ℕ} (hd : 1 ≤ d) {U V C : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hC : 1 ≤ C)
    (hpoly : V ^ d ≤ ∑ j ∈ Finset.range d, ((d.choose j : ℝ)) * U ^ (d - j) * V ^ j)
    (hsum : ∑ j ∈ Finset.range d, (d.choose j : ℝ) ≤ C) : V ≤ C * U := by
  rcases eq_or_lt_of_le hU with rfl | hUpos
  · have hV0 : V ^ d ≤ 0 := hpoly.trans_eq <| Finset.sum_eq_zero fun j hj ↦ by
      have : 0 < d - j := by rw [Finset.mem_range] at hj; omega
      simp [zero_pow this.ne']
    simp [eq_zero_of_pow_eq_zero (le_antisymm hV0 (pow_nonneg hV d))]
  · set t : ℝ := V / U
    have ht_poly : t ^ d ≤ ∑ j ∈ Finset.range d, (d.choose j : ℝ) * t ^ j := by
      rw [show (V / U) ^ d = V ^ d / U ^ d from div_pow V U d, div_le_iff₀ (pow_pos hUpos d)]
      refine hpoly.trans_eq ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hpow : U ^ d = U ^ (d - j) * U ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hj).le]
      dsimp [t]; rw [div_pow, hpow]; field_simp [hUpos.ne']
    refine (div_le_iff₀ hUpos).mp ?_
    rcases le_or_gt t 1 with ht1 | ht1
    · exact ht1.trans hC
    · have hle_d1 : ∑ j ∈ Finset.range d, (d.choose j : ℝ) * t ^ j ≤
          (∑ j ∈ Finset.range d, (d.choose j : ℝ)) * t ^ (d - 1) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : j ≤ d - 1 := by rw [Finset.mem_range] at hj; omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1.le hj1) (Nat.cast_nonneg _)
      have hstep := ht_poly.trans (hle_d1.trans (mul_le_mul_of_nonneg_right hsum (by positivity)))
      rw [show t ^ d = t * t ^ (d - 1) by
        conv_lhs => rw [show d = 1 + (d - 1) by omega]; rw [pow_add, pow_one]] at hstep
      exact le_of_mul_le_mul_right hstep (pow_pos (zero_lt_one.trans ht1) (d - 1))

/-- **M. Riesz $L^{2m}$ real-part inequality for analytic trigonometric polynomials**: for any
`F(x) = ∑ k ∈ Finset.Icc 1 N, c k • fourier (k : ℤ) x` and `m ≥ 1`,
`‖Im F‖_{2m} ≤ 4^m ‖Re F‖_{2m}`. -/
theorem eLpNorm_im_le_of_posTrigPoly (N : ℕ) (c : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    let F : AddCircle T → ℂ := fun x ↦ ∑ k ∈ Finset.Icc 1 N, c k • fourier (k : ℤ) x
    eLpNorm (fun x ↦ (F x).im) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle ≤
      ((4 ^ m : ℕ) : ℝ≥0) * eLpNorm (fun x ↦ (F x).re) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
  intro F
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  set u : AddCircle T → ℝ := fun x ↦ (F x).re; set v : AddCircle T → ℝ := fun x ↦ (F x).im
  have hu_cont : Continuous u := Complex.continuous_re.comp hF_cont
  have hv_cont : Continuous v := Complex.continuous_im.comp hF_cont
  have hre0 : ∫ x : AddCircle T, ((F x) ^ (2 * m)).re ∂haarAddCircle = 0 := by
    rw [show ∫ x, ((F x) ^ (2 * m)).re ∂haarAddCircle = (∫ x, (F x) ^ (2 * m) ∂haarAddCircle).re by
      simpa using Complex.reCLM.integral_comp_comm (integrable_of_continuous (hF_cont.pow (2 * m))),
      integral_pow_posTrigPoly_eq_zero (T := T) N c hm]; simp
  have hexp (x : AddCircle T) : ((F x) ^ (2 * m)).re = ∑ j ∈ Finset.range (2 * m + 1),
      ((2 * m).choose j : ℝ) * (Complex.I ^ j).re * (u x ^ (2 * m - j) * v x ^ j) := by
    rw [show F x = Complex.I * (v x : ℂ) + (u x : ℂ) by apply Complex.ext <;> simp [u, v],
      add_pow, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, show (Complex.I ^ j * (v x : ℂ) ^ j) * ((u x : ℂ) ^ (2 * m - j)) *
        (((2 * m).choose j : ℕ) : ℂ) =
      ((((2 * m).choose j : ℝ) * (u x ^ (2 * m - j) * v x ^ j) : ℝ) : ℂ) * Complex.I ^ j by
        push_cast; ring, Complex.re_ofReal_mul]; ring
  simp_rw [hexp] at hre0
  rw [integral_finsetSum (f := fun j x ↦ ((2 * m).choose j : ℝ) * (Complex.I ^ j).re *
    (u x ^ (2 * m - j) * v x ^ j)) _ fun _ _ ↦ integrable_of_continuous (by fun_prop),
    Finset.sum_range_succ] at hre0
  have hlast : (∫ x : AddCircle T, ((2 * m).choose (2 * m) : ℝ) * (Complex.I ^ (2 * m)).re *
      (u x ^ (2 * m - 2 * m) * v x ^ (2 * m)) ∂haarAddCircle) =
      (-1 : ℝ) ^ m * ∫ x : AddCircle T, |v x| ^ (2 * m) ∂haarAddCircle := by
    have hI : (Complex.I ^ (2 * m)).re = (-1 : ℝ) ^ m := by rw [pow_mul, Complex.I_sq]; norm_cast
    simp_rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, one_mul, hI,
      show ∀ x, v x ^ (2 * m) = |v x| ^ (2 * m) from fun _ ↦ by rw [pow_mul, pow_mul, sq_abs],
      integral_const_mul]
  rw [hlast] at hre0
  set U : ℝ := (∫ x : AddCircle T, |u x| ^ (2 * m) ∂haarAddCircle) ^ (1 / ((2 * m : ℕ) : ℝ))
  set V : ℝ := (∫ x : AddCircle T, |v x| ^ (2 * m) ∂haarAddCircle) ^ (1 / ((2 * m : ℕ) : ℝ))
  have hU_nn : 0 ≤ U := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hV_nn : 0 ≤ V := Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hm0 : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hVm_eq : V ^ (2 * m) = ∫ x : AddCircle T, |v x| ^ (2 * m) ∂haarAddCircle := by
    dsimp [V]; rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      one_div_mul_cancel hm0, Real.rpow_one]
  have hUm_eq : U ^ (2 * m) = ∫ x : AddCircle T, |u x| ^ (2 * m) ∂haarAddCircle := by
    dsimp [U]; rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      one_div_mul_cancel hm0, Real.rpow_one]
  have hterm_le (j : ℕ) (hj : j ∈ Finset.range (2 * m)) :
      |∫ x : AddCircle T, ((2 * m).choose j : ℝ) * (Complex.I ^ j).re *
        (u x ^ (2 * m - j) * v x ^ j) ∂haarAddCircle| ≤
      ((2 * m).choose j : ℝ) * U ^ (2 * m - j) * V ^ j := by
    have hj_lt : j < 2 * m := Finset.mem_range.mp hj
    rw [integral_const_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    have h1 : |(Complex.I ^ j).re| *
        |∫ x : AddCircle T, u x ^ (2 * m - j) * v x ^ j ∂haarAddCircle| ≤
        ∫ x : AddCircle T, |u x| ^ (2 * m - j) * |v x| ^ j ∂haarAddCircle := by
      refine (mul_le_of_le_one_left (abs_nonneg _)
        ((Complex.abs_re_le_norm (Complex.I ^ j)).trans_eq (by simp))).trans ?_
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
        (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]))
    have hholder : ∫ x : AddCircle T, |u x| ^ (2 * m - j) * |v x| ^ j ∂haarAddCircle ≤
        U ^ (2 * m - j) * V ^ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [hUm_eq]
      · set p : ℝ := ((2 * m : ℕ) : ℝ) / ((2 * m - j : ℕ) : ℝ)
        set q : ℝ := ((2 * m : ℕ) : ℝ) / (j : ℝ)
        have hmpos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
        have hsubpos : (0 : ℝ) < (2 * m - j : ℕ) := Nat.cast_pos.mpr (by omega)
        have hjposR : (0 : ℝ) < j := Nat.cast_pos.mpr hjpos
        have hp1 : 1 < p := by
          dsimp [p]; rw [one_lt_div hsubpos]; exact_mod_cast (by omega : 2 * m - j < 2 * m)
        have hpq : p⁻¹ + q⁻¹ = 1 := by
          dsimp [p, q]; rw [inv_div, inv_div, ← add_div,
            show ((2 * m - j : ℕ) : ℝ) + (j : ℝ) = ((2 * m : ℕ) : ℝ) by exact_mod_cast (by omega),
            div_self hmpos.ne']
        have hi := integral_mul_le_Lp_mul_Lq_of_nonneg (f := fun x ↦ |u x| ^ (2 * m - j))
          (g := fun x ↦ |v x| ^ j) (Real.holderConjugate_iff.mpr ⟨hp1, hpq⟩)
          (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ ↦ by positivity)
          ((by fun_prop : Continuous fun x ↦ |u x| ^ (2 * m - j)).memLp_of_hasCompactSupport
            (μ := haarAddCircle) (.of_compactSpace _))
          ((by fun_prop : Continuous fun x ↦ |v x| ^ j).memLp_of_hasCompactSupport
            (μ := haarAddCircle) (.of_compactSpace _))
        rw [show (fun x ↦ (|u x| ^ (2 * m - j)) ^ p) = fun x ↦ |u x| ^ (2 * m) by
              ext; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
                show ((2 * m - j : ℕ) : ℝ) * p = ((2 * m : ℕ) : ℝ) by
                  dsimp [p]; field_simp [hsubpos.ne'], Real.rpow_natCast],
          show (fun x ↦ (|v x| ^ j) ^ q) = fun x ↦ |v x| ^ (2 * m) by
              ext; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
                show (j : ℝ) * q = ((2 * m : ℕ) : ℝ) by dsimp [q]; field_simp [hjposR.ne'],
                Real.rpow_natCast],
          ← hUm_eq, ← hVm_eq, ← Real.rpow_natCast U, ← Real.rpow_mul hU_nn,
          show ((2 * m : ℕ) : ℝ) * (1 / p) = ((2 * m - j : ℕ) : ℝ) by
            dsimp [p]; field_simp [hmpos.ne', hsubpos.ne'], Real.rpow_natCast,
          ← Real.rpow_natCast V, ← Real.rpow_mul hV_nn,
          show ((2 * m : ℕ) : ℝ) * (1 / q) = (j : ℝ) by
            dsimp [q]; field_simp [hmpos.ne', hjposR.ne'], Real.rpow_natCast] at hi
        exact hi
    calc ((2 * m).choose j : ℝ) * (|(Complex.I ^ j).re| *
            |∫ x, u x ^ (2 * m - j) * v x ^ j ∂haarAddCircle|)
        ≤ ((2 * m).choose j : ℝ) * (U ^ (2 * m - j) * V ^ j) :=
          mul_le_mul_of_nonneg_left (h1.trans hholder) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hpoly : V ^ (2 * m) ≤
      ∑ j ∈ Finset.range (2 * m), ((2 * m).choose j : ℝ) * U ^ (2 * m - j) * V ^ j := by
    have heq_neg : (-1 : ℝ) ^ m * (V ^ (2 * m)) = - ∑ j ∈ Finset.range (2 * m),
        ∫ x : AddCircle T, ((2 * m).choose j : ℝ) * (Complex.I ^ j).re *
          (u x ^ (2 * m - j) * v x ^ j) ∂haarAddCircle := by rw [hVm_eq]; linarith
    have habs_lhs : |(-1 : ℝ) ^ m * V ^ (2 * m)| = V ^ (2 * m) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hV_nn _)]
    rw [← habs_lhs, heq_neg, abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
  have hsum_choose : ∑ j ∈ Finset.range (2 * m), ((2 * m).choose j : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by
    have h2 := Nat.sum_range_choose (2 * m); rw [Finset.sum_range_succ] at h2
    have h4 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    exact_mod_cast (by omega : ∑ j ∈ Finset.range (2 * m), (2 * m).choose j ≤ 4 ^ m)
  rw [eLpNorm_real_pow_toReal hv_cont (by omega), eLpNorm_real_pow_toReal hu_cont (by omega),
    ← show ENNReal.ofReal ((4 ^ m : ℕ) : ℝ) = (((4 ^ m : ℕ) : ℝ≥0) : ℝ≥0∞) by simp,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal <| cauchy_poly_root_bound (by omega : 1 ≤ 2 * m) hU_nn hV_nn
    (by exact_mod_cast Nat.one_le_pow m 4 (by norm_num)) hpoly hsum_choose

/-! #### Private $L^2$ Riesz Projection, $L^{2m}$ Extension, Interpolation, and Duality -/

private lemma fourierCoeff_lp_add {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (f g : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (f + g) k = fourierCoeff f k + fourierCoeff g k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_add f g)]
  exact congr_fun (fourierCoeff_add ((Lp.memLp f).integrable hp.out)
    ((Lp.memLp g).integrable hp.out)) k

private lemma fourierCoeff_lp_sub {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (f g : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (f - g) k = fourierCoeff f k - fourierCoeff g k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_sub f g),
    show ⇑f - ⇑g = ⇑f + (-1 : ℂ) • ⇑g by ext; simp [sub_eq_add_neg],
    congr_fun (fourierCoeff_add ((Lp.memLp f).integrable hp.out)
      (((Lp.memLp g).integrable hp.out).smul (-1 : ℂ))) k,
    Pi.add_apply, fourierCoeff_const_smul, smul_eq_mul]; ring

private lemma fourierCoeff_lp_smul {p : ℝ≥0∞} (c : ℂ)
    (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (c • f) k = c * fourierCoeff f k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_smul c f), fourierCoeff_const_smul, smul_eq_mul]

private def fourierCoeffCLM (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (k : ℤ) :
    Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ fourierCoeff f k
      map_add' := fun f g ↦ fourierCoeff_lp_add f g k
      map_smul' := fun c f ↦ by simpa [smul_eq_mul] using fourierCoeff_lp_smul c f k }
    1 fun f ↦ by
      rw [one_mul]; change ‖fourierCoeff f k‖ ≤ ‖f‖; rw [fourierCoeff]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h1 : ∫ a : AddCircle T, ‖fourier (-k) a • f a‖ ∂haarAddCircle =
          ∫ a : AddCircle T, ‖f a‖ ∂haarAddCircle :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul])
      rw [h1, show (∫ x : AddCircle T, ‖f x‖ ∂haarAddCircle) =
          (eLpNorm (f : AddCircle T → ℂ) 1 haarAddCircle).toReal by
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
            ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp f).integrable hp.out),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)], Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le hp.out (f := (f : AddCircle T → ℂ)))

private lemma memℓp_mul_of_norm_le_one (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) : Memℓp (fun k ↦ m k * x k) 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  exact memℓp_gen <| (x.memℓp.summable h2pos).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
    Real.rpow_le_rpow (norm_nonneg _)
      (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm k)) h2pos.le

private def lpDiagCLM (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ m k * x k, memℓp_mul_of_norm_le_one m hm x⟩
      map_add' := fun x y ↦ by ext k; exact mul_add (m k) (x k) (y k)
      map_smul' := fun c x ↦ by ext k; exact mul_left_comm (m k) c (x k) }
    1 fun x ↦ by
      rw [one_mul]; have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      refine lp.norm_le_of_tsum_le h2pos (norm_nonneg x) ?_
      rw [lp.norm_rpow_eq_tsum h2pos x]
      refine Summable.tsum_le_tsum (fun k ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ h2pos.le)
        ((memℓp_mul_of_norm_le_one m hm x).summable h2pos) (x.memℓp.summable h2pos)
      change ‖m k * x k‖ ≤ ‖x k‖; rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hm k)

private def posProjL2 :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  ((@fourierBasis T hT).repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    (lpDiagCLM (fun k ↦ if 0 < k then 1 else 0) (fun k ↦ by split_ifs <;> simp))).comp
      (@fourierBasis T hT).repr.toLinearIsometry.toContinuousLinearMap

private lemma fourierCoeff_posProjL2 (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (posProjL2 f) k = if 0 < k then fourierCoeff f k else 0 := by
  rw [← fourierBasis_repr, ← fourierBasis_repr, posProjL2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ((@fourierBasis T hT).repr ((@fourierBasis T hT).repr.symm
      (lpDiagCLM _ _ ((@fourierBasis T hT).repr f)))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (if 0 < k then (1 : ℂ) else 0) * (@fourierBasis T hT).repr f k = _
  split_ifs <;> simp

private lemma norm_posProjL2_le (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖posProjL2 f‖ ≤ ‖f‖ := by
  rw [posProjL2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ‖(@fourierBasis T hT).repr.symm (lpDiagCLM _ _ ((@fourierBasis T hT).repr f))‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((lpDiagCLM _ _).le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg _)).trans_eq (by rw [one_mul, LinearIsometryEquiv.norm_map])

private lemma eLpNorm_posProj_realPart_trigPoly (N : ℕ) (a : ℕ → ℂ) (c₀ : ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    let u : AddCircle T → ℝ := fun x ↦ (∑ k ∈ Finset.Icc 1 N, a k • fourier (k : ℤ) x).re + c₀
    let F : AddCircle T → ℂ :=
      fun x ↦ ∑ k ∈ Finset.Icc 1 N, ((1 / 2 : ℂ) * a k) • fourier (k : ℤ) x
    eLpNorm F ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle ≤
      (((1 + 4 ^ m : ℕ) : ℝ≥0)) * eLpNorm u ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
  intro u F
  have hm1 : (1 : ℝ≥0∞) ≤ ((2 * m : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
  have hu_cont : Continuous u := by dsimp [u]; fun_prop
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hc₀_le : eLpNorm (fun _ : AddCircle T ↦ c₀) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle ≤
      eLpNorm u ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
    have hc₀_int : c₀ = ∫ x : AddCircle T, u x ∂haarAddCircle := by
      have hintC : Integrable (fun x : AddCircle T ↦
          ∑ k ∈ Finset.Icc 1 N, a k • fourier (k : ℤ) x) haarAddCircle :=
        integrable_of_continuous (by fun_prop)
      dsimp only [u]
      rw [integral_add (f := fun x : AddCircle T ↦
            (∑ k ∈ Finset.Icc 1 N, a k • fourier (k : ℤ) x).re)
          (g := fun _ ↦ c₀) (Complex.reCLM.integrable_comp hintC) (integrable_const c₀),
        integral_const, probReal_univ, one_smul,
        show ∫ x : AddCircle T, (∑ k ∈ Finset.Icc 1 N, a k • fourier (k : ℤ) x).re ∂haarAddCircle =
          (∫ x : AddCircle T, ∑ k ∈ Finset.Icc 1 N, a k • fourier (k : ℤ) x ∂haarAddCircle).re by
          simpa using Complex.reCLM.integral_comp_comm hintC,
        integral_finsetSum (f := fun k x ↦ a k • fourier (k : ℤ) x) _
          fun _ _ ↦ integrable_of_continuous (by fun_prop),
        Finset.sum_eq_zero fun k hk ↦ by
          have hk0 : (k : ℤ) ≠ 0 := by have := Finset.mem_Icc.mp hk; omega
          simp only [smul_eq_mul, integral_const_mul, integral_fourier_eq_zero hk0, mul_zero]]
      simp
    rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero _), measure_univ,
      ENNReal.one_rpow, mul_one, hc₀_int]
    refine (eNorm_integral_le_lintegral_eNorm u).trans ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hu_cont.aestronglyMeasurable]
    simpa using eLpNorm_le_eLpNorm_of_exponent_le hm1 (f := u)
  have hre_le : eLpNorm (fun x ↦ (F x).re) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle ≤
      eLpNorm u ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
    have hfun : (fun x ↦ (F x).re) = (1 / 2 : ℝ) • (u - fun _ ↦ c₀) := by
      ext x
      rw [show F x = (1 / 2 : ℂ) * ∑ k ∈ Finset.Icc 1 N, a k • fourier (k : ℤ) x by
        simp only [F, Finset.mul_sum, smul_eq_mul, mul_assoc], Complex.mul_re]; simp [u]
    rw [hfun, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    have hsub : eLpNorm (u - fun _ ↦ c₀) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle ≤
        2 * eLpNorm u ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle :=
      (eLpNorm_sub_le hm1).trans <| (add_le_add le_rfl hc₀_le).trans_eq (two_mul _).symm
    have hhalf : ENNReal.ofReal (1 / 2) * 2 = 1 := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]; norm_num
    calc ENNReal.ofReal (1 / 2) * eLpNorm (u - fun _ ↦ c₀) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle
        ≤ (ENNReal.ofReal (1 / 2) * 2) * eLpNorm u ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsub bot_le
      _ = eLpNorm u ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by rw [hhalf, one_mul]
  have him_le := eLpNorm_im_le_of_posTrigPoly (T := T) N (fun k ↦ (1 / 2 : ℂ) * a k) hm
  calc eLpNorm F ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle
      = eLpNorm ((fun x ↦ ((F x).re : ℂ)) + (fun x ↦ Complex.I * ((F x).im : ℂ)))
          ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle :=
        congrArg (fun g ↦ eLpNorm g _ _) (by ext; apply Complex.ext <;> simp)
    _ ≤ eLpNorm (fun x ↦ (F x).re) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle +
          eLpNorm (fun x ↦ (F x).im) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle :=
        (eLpNorm_add_le hm1).trans_eq <| by
          rw [eLpNorm_ofReal (f := fun x ↦ (F x).re)
              (Complex.continuous_re.comp hF_cont).aestronglyMeasurable,
            eLpNorm_I_mul (f := fun x ↦ ((F x).im : ℂ))
              (Complex.continuous_ofReal.comp
                (Complex.continuous_im.comp hF_cont)).aestronglyMeasurable,
            eLpNorm_ofReal (f := fun x ↦ (F x).im)
              (Complex.continuous_im.comp hF_cont).aestronglyMeasurable]
    _ ≤ (1 + ((4 ^ m : ℕ) : ℝ≥0)) *
          eLpNorm (fun x ↦ (F x).re) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
        rw [add_mul, one_mul]; exact add_le_add le_rfl him_le
    _ ≤ (((1 + 4 ^ m : ℕ) : ℝ≥0)) * eLpNorm u ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
        rw [← show ((1 + ((4 ^ m : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
          (((1 + 4 ^ m : ℕ) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl]
        exact mul_le_mul_of_nonneg_left hre_le bot_le

private lemma eLpNorm_posProjL2_le_of_even {m : ℕ} (hm : 1 ≤ m)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) (hf : MemLp f ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle) :
    eLpNorm (posProjL2 f) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle ≤
      (((2 * (1 + 4 ^ m) : ℕ) : ℝ≥0)) * eLpNorm f ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
  have hm1 : (1 : ℝ≥0∞) ≤ ((2 * m : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
  set C : ℝ≥0 := ((2 * (1 + 4 ^ m) : ℕ) : ℝ≥0)
  have hpoly (N : ℕ) (c : ℤ → ℂ) :
      let P : AddCircle T → ℂ := fun x ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c k • fourier k x
      have hP_cont : Continuous P := by simp only [P]; fun_prop
      eLpNorm (posProjL2 (ContinuousMap.toLp 2 haarAddCircle ℂ ⟨P, hP_cont⟩))
          ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle ≤
        C * eLpNorm P ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
    intro P hP_cont
    set a_u : ℕ → ℂ := fun k ↦ c (k : ℤ) + conj (c (-(k : ℤ)))
    set a_v : ℕ → ℂ := fun k ↦ -Complex.I * c (k : ℤ) + Complex.I * conj (c (-(k : ℤ)))
    set u : AddCircle T → ℝ := fun x ↦
      (∑ k ∈ Finset.Icc 1 N, a_u k • fourier (k : ℤ) x).re + (c 0).re
    set v : AddCircle T → ℝ := fun x ↦
      (∑ k ∈ Finset.Icc 1 N, a_v k • fourier (k : ℤ) x).re + (c 0).im
    set F_u : AddCircle T → ℂ :=
      fun x ↦ ∑ k ∈ Finset.Icc 1 N, ((1 / 2 : ℂ) * a_u k) • fourier (k : ℤ) x
    set F_v : AddCircle T → ℂ :=
      fun x ↦ ∑ k ∈ Finset.Icc 1 N, ((1 / 2 : ℂ) * a_v k) • fourier (k : ℤ) x
    have hu_eq (x : AddCircle T) : u x = (P x).re := by
      simp only [P, u, a_u]
      rw [sum_Icc_neg_to_nat N (fun k : ℤ ↦ c k • fourier k x), Complex.add_re, Complex.re_sum,
        Complex.re_sum, fourier_zero, smul_eq_mul, mul_one, add_comm]
      exact congrArg (fun z : ℝ ↦ (c 0).re + z) (Finset.sum_congr rfl fun k _ ↦ by
        simp only [fourier_neg, smul_eq_mul, add_mul, Complex.add_re, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]; ring)
    have hv_eq (x : AddCircle T) : v x = (P x).im := by
      simp only [P, v, a_v]
      rw [sum_Icc_neg_to_nat N (fun k : ℤ ↦ c k • fourier k x), Complex.add_im,
        show (∑ k ∈ Finset.Icc 1 N, (c (k : ℤ) • fourier (k : ℤ) x +
          c (-(k : ℤ)) • fourier (-(k : ℤ)) x)).im =
          (-Complex.I * ∑ k ∈ Finset.Icc 1 N, (c (k : ℤ) • fourier (k : ℤ) x +
            c (-(k : ℤ)) • fourier (-(k : ℤ)) x)).re by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im],
        Finset.mul_sum, Complex.re_sum, Complex.re_sum, fourier_zero, smul_eq_mul, mul_one,
        add_comm]
      exact congrArg (fun z : ℝ ↦ (c 0).im + z) (Finset.sum_congr rfl fun k _ ↦ by
        simp only [fourier_neg, smul_eq_mul, add_mul, mul_add, Complex.add_re, Complex.mul_re,
          Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.conj_re, Complex.conj_im]; ring)
    have hF_sum (x : AddCircle T) :
        F_u x + Complex.I * F_v x = ∑ k ∈ Finset.Icc 1 N, c (k : ℤ) • fourier (k : ℤ) x := by
      simp only [F_u, F_v, a_u, a_v, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        linear_combination (-(1 / 2 : ℂ) * (c (k : ℤ) - conj (c (-(k : ℤ)))) * fourier (k : ℤ) x) *
          Complex.I_sq
    have hpos_ae : (posProjL2 (ContinuousMap.toLp 2 haarAddCircle ℂ ⟨P, hP_cont⟩) :
        AddCircle T → ℂ) =ᵐ[haarAddCircle] fun x ↦ F_u x + Complex.I * F_v x := by
      refine ae_eq_of_forall_fourierCoeff_eq ((Lp.memLp _).integrable one_le_two)
        (integrable_of_continuous (by fun_prop)) fun k ↦ ?_
      rw [fourierCoeff_posProjL2,
        fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp haarAddCircle ⟨P, hP_cont⟩),
        show (⇑(⟨P, hP_cont⟩ : C(AddCircle T, ℂ)) : AddCircle T → ℂ) = P from rfl]
      simp_rw [hF_sum]
      have hfc_P : fourierCoeff P k = if k ∈ Finset.Icc (-(N : ℤ)) N then c k else 0 := by
        simp only [P]; rw [fourierCoeff_finset_sum_z]
        by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
        · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ absurd hk h)]
          simp [hk]
        · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]]
          simp [hk]
      have hfc_R : fourierCoeff (fun x : AddCircle T ↦ ∑ j ∈ Finset.Icc 1 N,
          c (j : ℤ) • fourier (j : ℤ) x) k =
          if 0 < k ∧ k ∈ Finset.Icc (-(N : ℤ)) N then c k else 0 := by
        rw [fourierCoeff_finset_sum_z]
        by_cases hk : 0 < k ∧ k ∈ Finset.Icc (-(N : ℤ)) N
        · obtain ⟨hk0, hkN⟩ := hk; have hkN' := Finset.mem_Icc.mp hkN
          have hk_nat : k.toNat ∈ Finset.Icc 1 N := by rw [Finset.mem_Icc]; omega
          rw [Finset.sum_eq_single k.toNat (fun j _ hjk ↦ by simp [show k ≠ (j : ℤ) by omega])
            (fun h ↦ absurd hk_nat h)]
          simp [hk0, hkN, Int.toNat_of_nonneg hk0.le]
        · rw [Finset.sum_eq_zero fun j hj ↦ ?_]
          · exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm
          · have hjN := Finset.mem_Icc.mp hj
            exact ite_eq_right_iff.mpr fun h ↦
              absurd (h ▸ ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) hk
      rw [hfc_P, hfc_R]
      by_cases h1 : 0 < k <;> by_cases h2 : k ∈ Finset.Icc (-(N : ℤ)) N <;> simp [h1, h2]
    have hFu_le := (eLpNorm_posProj_realPart_trigPoly (T := T) N a_u (c 0).re hm).trans <|
      mul_le_mul_of_nonneg_left
        (eLpNorm_mono (f := u) (g := P) (by simp only [u]; fun_prop) fun x ↦ by
          change ‖u x‖ ≤ ‖P x‖; rw [hu_eq x, Real.norm_eq_abs]; exact Complex.abs_re_le_norm (P x))
        bot_le
    have hFv_le := (eLpNorm_posProj_realPart_trigPoly (T := T) N a_v (c 0).im hm).trans <|
      mul_le_mul_of_nonneg_left
        (eLpNorm_mono (f := v) (g := P) (by simp only [v]; fun_prop) fun x ↦ by
          change ‖v x‖ ≤ ‖P x‖; rw [hv_eq x, Real.norm_eq_abs]; exact Complex.abs_im_le_norm (P x))
        bot_le
    rw [eLpNorm_congr_ae hpos_ae]
    calc eLpNorm (fun x ↦ F_u x + Complex.I * F_v x) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle
        ≤ eLpNorm F_u ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle +
            eLpNorm F_v ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle :=
          (eLpNorm_add_le hm1).trans_eq <| by
            rw [eLpNorm_I_mul (by simp only [F_v]; fun_prop : Continuous F_v).aestronglyMeasurable]
      _ ≤ (((1 + 4 ^ m : ℕ) : ℝ≥0)) * eLpNorm P ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle +
            (((1 + 4 ^ m : ℕ) : ℝ≥0)) * eLpNorm P ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle :=
          add_le_add hFu_le hFv_le
      _ = C * eLpNorm P ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by dsimp [C]; push_cast; ring
  have htend : Tendsto (fun n : ℕ ↦ posProjL2 (circleCesaroMeanLp (T := T) 2 (n + 1) f))
      atTop (𝓝 (posProjL2 f)) :=
    ((posProjL2 (T := T)).continuous.tendsto f).comp
      (tendsto_circleCesaroMeanLp (T := T) 2 ENNReal.ofNat_ne_top f |>.comp
        (tendsto_add_atTop_nat 1))
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  calc eLpNorm (posProjL2 f) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle
      ≤ atTop.liminf fun k ↦
          eLpNorm (posProjL2 (circleCesaroMeanLp (T := T) 2 (ns k + 1) f))
            ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
          (Lp.aestronglyMeasurable _) hae
    _ ≤ atTop.liminf fun _ ↦ C * eLpNorm f ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := by
        refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
        set M : ℕ := ns k + 1
        set c : ℤ → ℂ := fun j ↦ ((1 - |(j : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f j
        have hces_eq : circleCesaroMean (T := T) M f =
            fun x ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, c j • fourier j x := by
          ext x; rw [circleCesaroMean_eq_sum, ← Finset.sum_subset Finset.Ioo_subset_Icc_self]
          · exact Finset.sum_congr rfl fun j _ ↦ by simp only [c, smul_eq_mul]; ring
          · intro j hj hnot
            rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ioo] at hnot
            have habs : |(j : ℝ)| = (M : ℝ) := by
              rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast (by omega : j.natAbs = M)
            simp [c, habs]
        have hces_lp : circleCesaroMeanLp (T := T) 2 M f =
            ContinuousMap.toLp 2 haarAddCircle ℂ
              ⟨fun x ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, c j • fourier j x, by fun_prop⟩ := by
          apply Lp.ext
          filter_upwards [coeFn_circleCesaroMeanLp (T := T) 2 M f,
            ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle
              ⟨fun x ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) M, c j • fourier j x, by fun_prop⟩] with x h1 h2
          rw [h1, h2, hces_eq]; rfl
        rw [hces_lp]; refine (hpoly M c).trans ?_
        gcongr; rw [← hces_eq]; exact eLpNorm_circleCesaroMean_le (T := T) hm1 M hf
    _ = C * eLpNorm f ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle := liminf_const _

private lemma exists_eLpNorm_posProjL2_le_of_two_le {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (haarAddCircle (T := T)),
      MemLp f p haarAddCircle →
        eLpNorm (posProjL2 f) p haarAddCircle ≤ C * eLpNorm f p haarAddCircle := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · refine ⟨1, fun f _ ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul]
    have h1 := norm_posProjL2_le (T := T) f; rw [Lp.norm_def, Lp.norm_def] at h1
    exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp h1
  · set m : ℕ := ⌊p.toReal / 2⌋₊ + 1
    have hpm : p < ((2 * m : ℕ) : ℝ≥0∞) := by
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_two.trans hp2_lt).ne' hp_top
      rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_natCast (2 * m)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr <| by
        have hfl := Nat.lt_floor_add_one (p.toReal / 2); push_cast [m]; linarith
    obtain ⟨θ, hθ, hp_inv⟩ := TauCeti.exists_inv_eq_of_mem_Ioo two_ne_zero ⟨hp2_lt, hpm⟩
    set M₁ : ℝ≥0 := ((2 * (1 + 4 ^ m) : ℕ) : ℝ≥0)
    refine ⟨M₁ ^ θ, fun f _ ↦ ?_⟩
    have hsimple (s : SimpleFunc (AddCircle T) ℂ) (hs2 : MemLp s 2 haarAddCircle) :
        eLpNorm (posProjL2 (hs2.toLp s)) p haarAddCircle ≤
          ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm s p haarAddCircle := by
      let S : Submodule ℂ (SimpleFunc (AddCircle T) ℂ) :=
        { carrier := {g | MemLp (g : AddCircle T → ℂ) 2 haarAddCircle}
          add_mem' := fun ha hb ↦ ha.add hb
          zero_mem' := MemLp.zero
          smul_mem' := fun c _ hg ↦ hg.const_smul c }
      let toL2 (g : S) : Lp ℂ 2 (haarAddCircle (T := T)) :=
          g.property.toLp (g.val : AddCircle T → ℂ)
      let T₀ : S →ₗ[ℂ] (AddCircle T →ₘ[haarAddCircle] ℂ) :=
        { toFun := fun g ↦ (posProjL2 (toL2 g) : AddCircle T →ₘ[haarAddCircle] ℂ)
          map_add' := fun a b ↦ by
            have h : toL2 (a + b) = toL2 a + toL2 b := Lp.ext <| by
              filter_upwards [(a.property.add b.property).coeFn_toLp, Lp.coeFn_add (toL2 a)
                  (toL2 b),
                a.property.coeFn_toLp, b.property.coeFn_toLp] with x h1 h2 h3 h4
              rw [h2, Pi.add_apply, h3, h4]; exact h1
            change (posProjL2 (toL2 (a + b)) : AddCircle T →ₘ[haarAddCircle] ℂ) =
              (posProjL2 (toL2 a) : AddCircle T →ₘ[haarAddCircle] ℂ) +
                (posProjL2 (toL2 b) : AddCircle T →ₘ[haarAddCircle] ℂ)
            rw [h, map_add]; rfl
          map_smul' := fun c a ↦ by
            have h : toL2 (c • a) = c • toL2 a := Lp.ext <| by
              filter_upwards [(a.property.const_smul c).coeFn_toLp, Lp.coeFn_smul c (toL2 a),
                a.property.coeFn_toLp] with x h1 h2 h3
              rw [h2, Pi.smul_apply, h3]; exact h1
            change (posProjL2 (toL2 (c • a)) : AddCircle T →ₘ[haarAddCircle] ℂ) =
              c • (posProjL2 (toL2 a) : AddCircle T →ₘ[haarAddCircle] ℂ)
            rw [h, map_smul]; rfl }
      obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
      have hUs (g : SimpleFunc (AddCircle T) ℂ) (hg : MemLp g 2 haarAddCircle) :
          U g = (posProjL2 (hg.toLp g) : AddCircle T →ₘ[haarAddCircle] ℂ) :=
        LinearMap.congr_fun hU ⟨g, hg⟩
      have hint := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top
        (T := U) (μ := haarAddCircle) (ν := haarAddCircle)
        one_le_two (by exact_mod_cast (by omega : 1 ≤ 2 * m)) hθ hp_inv hp_inv hp_top
        (M₀ := 1) (M₁ := M₁)
        (fun g ↦ by
          by_cases hg2 : MemLp g 2 haarAddCircle
          · rw [hUs g hg2, ENNReal.coe_one, one_mul]
            have h1 := norm_posProjL2_le (T := T) (hg2.toLp g)
            rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg2.coeFn_toLp] at h1
            exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) hg2.eLpNorm_ne_top).mp h1
          · rw [show eLpNorm (g : AddCircle T → ℂ) 2 haarAddCircle = ⊤ by
              by_contra h
              exact hg2 ((inhmgELpNorm_eq_eLpNorm one_le_two).trans_lt (lt_top_iff_ne_top.mpr h)),
              ENNReal.coe_one, one_mul]
            exact le_top)
        (fun g ↦ by
          by_cases hg2m : MemLp g ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle
          · have hg2 : MemLp g 2 haarAddCircle :=
              hg2m.mono_exponent (by exact_mod_cast (by omega : 2 ≤ 2 * m))
            rw [hUs g hg2]
            exact (eLpNorm_posProjL2_le_of_even (T := T) (by omega) (hg2.toLp g)
              (hg2m.ae_eq hg2.coeFn_toLp.symm)).trans_eq (by rw [eLpNorm_congr_ae hg2.coeFn_toLp])
          · rw [show eLpNorm (g : AddCircle T → ℂ) ((2 * m : ℕ) : ℝ≥0∞) haarAddCircle = ⊤ by
              by_contra h
              exact hg2m ((inhmgELpNorm_eq_eLpNorm
                (by exact_mod_cast (by omega : 1 ≤ 2 * m))).trans_lt (lt_top_iff_ne_top.mpr h)),
              ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (by positivity : M₁ ≠ 0))]
            exact le_top) s
      rwa [hUs s hs2, NNReal.one_rpow, one_mul] at hint
    exact (posProjL2 (T := T)).continuous.eLpNorm_apply_le_of_forall_simpleFunc
      ENNReal.ofNat_ne_top hsimple f

private lemma inner_posProjL2_self_adjoint (u v : Lp ℂ 2 (haarAddCircle (T := T))) :
    @inner ℂ _ _ (posProjL2 u) v = @inner ℂ _ _ u (posProjL2 v) := by
  rw [((@fourierBasis T hT).repr.inner_map_map _ _).symm,
    ((@fourierBasis T hT).repr.inner_map_map _ _).symm, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  change @inner ℂ _ _ ((@fourierBasis T hT).repr (posProjL2 u) k) ((@fourierBasis T hT).repr v k) =
    @inner ℂ _ _ ((@fourierBasis T hT).repr u k) ((@fourierBasis T hT).repr (posProjL2 v) k)
  rw [fourierBasis_repr, fourierBasis_repr, fourierBasis_repr, fourierBasis_repr,
    fourierCoeff_posProjL2, fourierCoeff_posProjL2, RCLike.inner_apply, RCLike.inner_apply]
  split_ifs <;> simp

private lemma exists_eLpNorm_posProjL2_le_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (haarAddCircle (T := T)),
      MemLp f p haarAddCircle →
        eLpNorm (posProjL2 f) p haarAddCircle ≤ C * eLpNorm f p haarAddCircle := by
  rcases le_or_gt 2 p with hp2 | hp_lt2
  · exact exists_eLpNorm_posProjL2_le_of_two_le (T := T) hp2 hp_top
  · set q : ℝ≥0∞ := p.conjExponent
    have : Fact (1 ≤ p) := ⟨hp1.le⟩
    have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent (p := p) hp1.le
    have hq2 : 2 ≤ q := by
      have hinv_gt : 1 < (p - 1)⁻¹ := ENNReal.one_lt_inv.mpr
        (ENNReal.sub_lt_of_lt_add hp1.le (by simpa [one_add_one_eq_two] using hp_lt2))
      dsimp [q, ENNReal.conjExponent]; rw [← one_add_one_eq_two]
      exact add_le_add le_rfl hinv_gt.le
    have hq_top : q ≠ ∞ := by
      dsimp [q, ENNReal.conjExponent]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp1).ne'⟩
    obtain ⟨C_q, hC_q⟩ := exists_eLpNorm_posProjL2_le_of_two_le (T := T) hq2 hq_top
    refine ⟨C_q, fun f _ ↦ ?_⟩
    have hmem_p := (Lp.memLp (posProjL2 f)).mono_exponent hp_lt2.le
    refine hmem_p.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top
      (q' := q) hp_top fun g hg_q ↦ ?_
    have hg2 : MemLp g 2 haarAddCircle := hg_q.mono_exponent hq2
    let g₂ : Lp ℂ 2 (haarAddCircle (T := T)) := hg2.toLp g
    let sg₂ : Lp ℂ 2 (haarAddCircle (T := T)) := star g₂
    have hsg₂_q : MemLp sg₂ q haarAddCircle :=
      (hg_q.ae_eq hg2.coeFn_toLp.symm).star.ae_eq (Lp.coeFn_star g₂).symm
    have hsg₂_norm : eLpNorm sg₂ q haarAddCircle = eLpNorm g q haarAddCircle :=
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hg_q.aestronglyMeasurable <| by
        filter_upwards [Lp.coeFn_star g₂, hg2.coeFn_toLp] with x h1 h2
        rw [h1, Pi.star_apply, norm_star, h2]
    have hint_eq : ∫ x : AddCircle T, (posProjL2 f) x * g x ∂haarAddCircle =
        ∫ x : AddCircle T, f x * star ((posProjL2 sg₂) x) ∂haarAddCircle := by
      have h1 : ∫ x : AddCircle T, (posProjL2 f) x * g x ∂haarAddCircle =
          @inner ℂ _ _ sg₂ (posProjL2 f) := by
        rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_star g₂, hg2.coeFn_toLp] with x hs hg_ae
        rw [RCLike.inner_apply, hs, Pi.star_apply, hg_ae, mul_comm]; simp; ring
      have h2 : @inner ℂ _ _ (posProjL2 sg₂) f =
          ∫ x : AddCircle T, f x * star ((posProjL2 sg₂) x) ∂haarAddCircle := by
        rw [MeasureTheory.L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [RCLike.inner_apply, RCLike.star_def, mul_comm])
      rw [h1, ← inner_posProjL2_self_adjoint, h2]
    rw [hint_eq]
    have hPsg₂_star : eLpNorm (fun x ↦ star ((posProjL2 sg₂) x)) q haarAddCircle =
        eLpNorm (posProjL2 sg₂) q haarAddCircle :=
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _).star (Lp.aestronglyMeasurable _)
        (Eventually.of_forall fun _ ↦ norm_star _)
    calc ‖∫ x : AddCircle T, f x * star ((posProjL2 sg₂) x) ∂haarAddCircle‖ₑ
        ≤ eLpNorm f p haarAddCircle * eLpNorm (posProjL2 sg₂) q haarAddCircle := by
          rw [← hPsg₂_star]; exact TauCeti.enorm_integral_mul_le
      _ ≤ eLpNorm f p haarAddCircle * (C_q * eLpNorm sg₂ q haarAddCircle) := by
          gcongr; exact hC_q sg₂ hsg₂_q
      _ = ((C_q : ℝ≥0∞) * eLpNorm f p haarAddCircle) * eLpNorm g q haarAddCircle := by
          rw [hsg₂_norm]; ring

end MRieszTheorem

section RieszOperators
variable (T : ℝ) [Fact (0 < T)]

private lemma exists_rieszProjLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ P : Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)),
      ∀ (f : Lp ℂ 2 (haarAddCircle (T := T))) (hf : MemLp f p haarAddCircle),
        (P (hf.toLp f) : AddCircle T → ℂ) =ᵐ[haarAddCircle] posProjL2 f := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_posProjL2_le_of_one_lt (T := T) hp1 hp_top
  exact ⟨LinearMap.strongTypeExtension (posProjL2 (T := T)).toLinearMap C hC,
    LinearMap.strongTypeExtension_apply_of_memLp (posProjL2 (T := T)).toLinearMap C hC hp_top⟩

/-- **M. Riesz projection** `P_+ : Lp ℂ p haarAddCircle →L[ℂ] Lp ℂ p haarAddCircle` (`1 < p < ∞`),
acting as the bounded Fourier multiplier `k ↦ 1_{k > 0}`. -/
def rieszProjLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)) :=
  (exists_rieszProjLp T p hp1 hp_top).choose

end RieszOperators

section RieszOperatorsProps
variable {T : ℝ} [Fact (0 < T)]

/-- Fourier coefficients of `AddCircle.rieszProjLp`. -/
@[simp] theorem fourierCoeff_rieszProjLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (rieszProjLp T p hp1 hp_top f) k = if 0 < k then fourierCoeff f k else 0 := by
  have hd := Lp.dense_setOf_memLp (E := ℂ) (p := p) (μ := haarAddCircle (T := T)) hp_top 2
  have hc1 : Continuous fun u : Lp ℂ p (haarAddCircle (T := T)) ↦
      fourierCoeffCLM (T := T) p k (rieszProjLp T p hp1 hp_top u) :=
    (fourierCoeffCLM (T := T) p k).continuous.comp (rieszProjLp T p hp1 hp_top).continuous
  have hc2 : Continuous fun u : Lp ℂ p (haarAddCircle (T := T)) ↦
      if 0 < k then fourierCoeffCLM (T := T) p k u else 0 := by
    by_cases hk : 0 < k
    · simpa [hk] using (fourierCoeffCLM (T := T) p k).continuous
    · simpa [hk] using
        (continuous_const : Continuous fun _ : Lp ℂ p (haarAddCircle (T := T)) ↦ (0 : ℂ))
  refine congrFun (hd.denseRange_subtypeVal.equalizer hc1 hc2 (funext fun u ↦ ?_)) f
  let up : Lp ℂ p (haarAddCircle (T := T)) := u.val
  have hu2 : MemLp (up : AddCircle T → ℂ) 2 haarAddCircle := u.property
  have hup : MemLp (hu2.toLp (up : AddCircle T → ℂ) : AddCircle T → ℂ) p haarAddCircle :=
    (Lp.memLp up).ae_eq hu2.coeFn_toLp.symm
  have hae := (exists_rieszProjLp T p hp1 hp_top).choose_spec
    (hu2.toLp (up : AddCircle T → ℂ)) hup
  rw [show (exists_rieszProjLp T p hp1 hp_top).choose = rieszProjLp T p hp1 hp_top from rfl,
    show hup.toLp (hu2.toLp (up : AddCircle T → ℂ)) = up from
      Lp.ext (hup.coeFn_toLp.trans hu2.coeFn_toLp)] at hae
  change fourierCoeff (rieszProjLp T p hp1 hp_top up) k =
    if 0 < k then fourierCoeff up k else 0
  rw [fourierCoeff_congr_ae hae, fourierCoeff_posProjL2, fourierCoeff_congr_ae hu2.coeFn_toLp]

/-- Action of `AddCircle.rieszProjLp` on `Lᵖ` Fourier monomials `fourierLp p k`. -/
@[simp] theorem rieszProjLp_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (k : ℤ) :
    rieszProjLp T p hp1 hp_top (fourierLp (T := T) p k) = if 0 < k then fourierLp p k else 0 := by
  refine ext_fourierCoeff_Lp fun j ↦ ?_
  rw [fourierCoeff_rieszProjLp, TauCeti.fourierCoeff_fourierLp]
  by_cases hk : 0 < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), TauCeti.fourierCoeff_fourierLp]
    by_cases hj : j = k <;> simp [hj, hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      fourierCoeff_congr_ae (Lp.coeFn_zero ℂ p haarAddCircle)]
    by_cases hj : j = k
    · subst hj; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]; simp [fourierCoeff]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]; simp [fourierCoeff]

/-- Idempotence of `AddCircle.rieszProjLp`. -/
@[simp] theorem rieszProjLp_idempotent (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (f : Lp ℂ p (haarAddCircle (T := T))) :
    rieszProjLp T p hp1 hp_top (rieszProjLp T p hp1 hp_top f) = rieszProjLp T p hp1 hp_top f :=
  ext_fourierCoeff_Lp fun k ↦ by
    rw [fourierCoeff_rieszProjLp, fourierCoeff_rieszProjLp]; split_ifs <;> rfl

private def meanOpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)) :=
  (fourierCoeffCLM (T := T) p 0).smulRight (fourierLp (T := T) p 0)

private lemma fourierCoeff_meanOpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (meanOpCLM (T := T) p f) k = if k = 0 then fourierCoeff f 0 else 0 := by
  change fourierCoeff (fourierCoeff f 0 • fourierLp (T := T) p 0) k = _
  rw [fourierCoeff_lp_smul, TauCeti.fourierCoeff_fourierLp]; split_ifs <;> simp

private lemma norm_meanOpCLM_le (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] : ‖meanOpCLM (T := T) p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]; change ‖fourierCoeff f 0 • fourierLp (T := T) p 0‖ ≤ ‖f‖
  have hf0_norm : eLpNorm (fourierLp (T := T) p 0 : AddCircle T → ℂ) p haarAddCircle = 1 := by
    rw [eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
          (aestronglyMeasurable_const (b := (1 : ℂ)))
          (by filter_upwards [coeFn_fourierLp (T := T) p 0] with x hx
              rw [hx, fourier_apply, Circle.norm_coe, norm_one]),
        eLpNorm_const _ (zero_lt_one.trans_le hp.out).ne' (IsProbabilityMeasure.ne_zero _),
        measure_univ, ENNReal.one_rpow, mul_one, eNorm_one]
  rw [norm_smul, Lp.norm_def, hf0_norm, ENNReal.toReal_one, mul_one]
  exact ((fourierCoeffCLM (T := T) p 0).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _))

end RieszOperatorsProps

section ConjugateExplicitT
variable (T : ℝ) [Fact (0 < T)]

/-- **Periodic conjugate function (Hilbert transform)** `(-I) • (2 • P_+ - id + P_0)` on
`Lp ℂ p haarAddCircle` (`1 < p < ∞`). -/
def conjugateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)) :=
  (-Complex.I) • ((2 : ℂ) • rieszProjLp T p hp1 hp_top -
    ContinuousLinearMap.id ℂ (Lp ℂ p (haarAddCircle (T := T))) + meanOpCLM (T := T) p)

/-- **Real-valued periodic conjugate operator** on `Lp ℝ p haarAddCircle` (`1 < p < ∞`). -/
def realConjugateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Lp ℝ p (haarAddCircle (T := T)) →L[ℝ] Lp ℝ p (haarAddCircle (T := T)) :=
  (Complex.reCLM.compLpL p (haarAddCircle (T := T))).comp
    (((conjugateLp T p hp1 hp_top).restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL p (haarAddCircle (T := T))))

end ConjugateExplicitT

section ConjugateProps
variable {T : ℝ} [Fact (0 < T)]

/-- Fourier coefficients of `AddCircle.conjugateLp`. -/
@[simp] theorem fourierCoeff_conjugateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (conjugateLp T p hp1 hp_top f) k =
      (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k := by
  change fourierCoeff ((-Complex.I) • ((2 : ℂ) • rieszProjLp T p hp1 hp_top f - f +
    meanOpCLM (T := T) p f)) k = _
  rw [fourierCoeff_lp_smul, fourierCoeff_lp_add, fourierCoeff_lp_sub, fourierCoeff_lp_smul,
    fourierCoeff_rieszProjLp, fourierCoeff_meanOpCLM]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [not_lt.mpr hk.le, hk.ne, Int.sign_eq_neg_one_of_neg hk]
  · simp
  · simp [hk, hk.ne', Int.sign_eq_one_of_pos hk]; ring

/-- Involution identity: `H̃ (H̃ f) = -(f - f̂(0) • e_0)`. -/
theorem conjugateLp_comp_self (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    conjugateLp T p hp1 hp_top (conjugateLp T p hp1 hp_top f) =
      -(f - fourierCoeff f 0 • fourierLp (T := T) p 0) := by
  refine ext_fourierCoeff_Lp fun k ↦ ?_
  rw [fourierCoeff_conjugateLp, fourierCoeff_conjugateLp,
    show -(f - fourierCoeff f 0 • fourierLp (T := T) p 0) =
      (-1 : ℂ) • (f - fourierCoeff f 0 • fourierLp (T := T) p 0) by simp,
    fourierCoeff_lp_smul, fourierCoeff_lp_sub, fourierCoeff_lp_smul,
    TauCeti.fourierCoeff_fourierLp]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [Int.sign_eq_neg_one_of_neg hk, hk.ne]; ring_nf; simp [Complex.I_sq]
  · simp
  · simp [Int.sign_eq_one_of_pos hk, hk.ne']; ring_nf; simp [Complex.I_sq]

/-- Complexification of `AddCircle.realConjugateLp` equals `AddCircle.conjugateLp` applied to
the complexified function (`1 < p < ∞`). -/
theorem ofReal_realConjugateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp ℝ p (haarAddCircle (T := T))) :
    Complex.ofRealCLM.compLpL p (haarAddCircle (T := T)) (realConjugateLp T p hp1 hp_top f) =
      conjugateLp T p hp1 hp_top (Complex.ofRealCLM.compLpL p (haarAddCircle (T := T)) f) := by
  set fℂ : Lp ℂ p (haarAddCircle (T := T)) :=
    Complex.ofRealCLM.compLpL p (haarAddCircle (T := T)) f
  set g : Lp ℂ p (haarAddCircle (T := T)) := conjugateLp T p hp1 hp_top fℂ
  have hfℂ_real : ∀ᵐ x ∂haarAddCircle (T := T), (fℂ x).im = 0 := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx; rw [hx]; simp
  have hstar_eq : star g = g := by
    refine ext_fourierCoeff_Lp fun k ↦ ?_
    rw [Lp.fourierCoeff_star, fourierCoeff_conjugateLp, fourierCoeff_conjugateLp, RCLike.star_def]
    have hfc_star : conj (fourierCoeff fℂ (-k)) = fourierCoeff fℂ k := by
      have h2 : (↑↑(star fℂ) : AddCircle T → ℂ) =ᵐ[haarAddCircle] (fℂ : AddCircle T → ℂ) := by
        filter_upwards [Lp.coeFn_star fℂ, hfℂ_real] with x hs hr
        rw [hs, Pi.star_apply, RCLike.star_def, Complex.conj_eq_iff_im.mpr hr]
      rw [← RCLike.star_def, ← Lp.fourierCoeff_star fℂ k, fourierCoeff_congr_ae h2]
    rw [map_mul, map_mul, map_neg, Complex.conj_I, neg_neg, map_intCast, Int.sign_neg,
      Int.cast_neg, hfc_star]; ring
  have hg_im : ∀ᵐ x ∂haarAddCircle (T := T), (g x).im = 0 := by
    filter_upwards [Lp.coeFn_star g, Lp.ext_iff.mp hstar_eq] with x h1 h2
    exact Complex.conj_eq_iff_im.mp (by simpa [h1, Pi.star_apply, RCLike.star_def] using h2)
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (realConjugateLp T p hp1 hp_top f),
    Complex.reCLM.coeFn_compLpL g, hg_im] with x h1 h2 h3
  rw [h1]
  change ((Complex.reCLM.compLpL p (haarAddCircle (T := T)) g : AddCircle T → ℝ) x : ℂ) =
    (g : AddCircle T → ℂ) x
  rw [h2]
  exact Complex.ext rfl h3.symm

private def modOpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ fourierLp (T := T) ∞ n • f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [TauCeti.coeFn_fourierLp_smul (T := T) n (f + g), Lp.coeFn_add f g,
          Lp.coeFn_add (fourierLp (T := T) ∞ n • f) (fourierLp (T := T) ∞ n • g),
          TauCeti.coeFn_fourierLp_smul (T := T) n f,
          TauCeti.coeFn_fourierLp_smul (T := T) n g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [TauCeti.coeFn_fourierLp_smul (T := T) n (c • f), Lp.coeFn_smul c f,
          Lp.coeFn_smul c (fourierLp (T := T) ∞ n • f),
          TauCeti.coeFn_fourierLp_smul (T := T) n f] with x h1 h2 h3 h4
        change (fourierLp (T := T) ∞ n • (c • f) : Lp ℂ p (haarAddCircle (T := T))) x =
          (c • (fourierLp (T := T) ∞ n • f) : Lp ℂ p (haarAddCircle (T := T))) x
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_left_comm, h3, Pi.smul_apply, smul_eq_mul, h4] }
    1 fun f ↦ by
      rw [one_mul]; change ‖fourierLp (T := T) ∞ n • f‖ ≤ ‖f‖; rw [Lp.norm_def, Lp.norm_def]
      exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
          (by filter_upwards [TauCeti.coeFn_fourierLp_smul (T := T) n f] with x hx
              rw [hx, norm_mul, fourier_apply, Circle.norm_coe, one_mul])).le)

end ConjugateProps

section PartialSumExplicitT
variable (T : ℝ) [Fact (0 < T)]

/-- **Bounded symmetric Fourier partial-sum operator**
`S_N : Lp ℂ p haarAddCircle →L[ℂ] Lp ℂ p haarAddCircle` (`1 < p < ∞`), constructed via modulation
`e_{-(N+1)} P_+ e_{N+1} - e_N P_+ e_{-N}`. -/
def circlePartialSumLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (N : ℕ) :
    Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)) :=
  (modOpCLM (T := T) p (-(N : ℤ) - 1)).comp
    ((rieszProjLp T p hp1 hp_top).comp (modOpCLM (T := T) p ((N : ℤ) + 1))) -
    (modOpCLM (T := T) p (N : ℤ)).comp
      ((rieszProjLp T p hp1 hp_top).comp (modOpCLM (T := T) p (-(N : ℤ))))

/-- **Uniform $L^p$ operator-norm bound for symmetric Fourier partial sums** (`1 < p < ∞`). -/
theorem exists_norm_circlePartialSumLpCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ‖circlePartialSumLpCLM T p hp1 hp_top N‖ ≤ C := by
  refine ⟨2 * ‖rieszProjLp T p hp1 hp_top‖ + 1, by positivity, fun N ↦ ?_⟩
  have hmod (n : ℤ) : ‖modOpCLM (T := T) p n‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hterm (a b : ℤ) : ‖(modOpCLM (T := T) p a).comp
      ((rieszProjLp T p hp1 hp_top).comp (modOpCLM (T := T) p b))‖ ≤
      ‖rieszProjLp T p hp1 hp_top‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (hmod a) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hmod b) (norm_nonneg _))) (norm_nonneg _) zero_le_one).trans_eq
        (by ring)
  exact (norm_sub_le _ _).trans
    (by linarith [hterm (-(N : ℤ) - 1) ((N : ℤ) + 1), hterm (N : ℤ) (-(N : ℤ))])

/-- **Bounded real trigonometric partial-sum operator** on `Lp ℝ p haarAddCircle` (`1 < p < ∞`),
excluding the `0`-th constant mode. -/
def realFourierPartialSumLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (N : ℕ) :
    Lp ℝ p (haarAddCircle (T := T)) →L[ℝ] Lp ℝ p (haarAddCircle (T := T)) :=
  (Complex.reCLM.compLpL p (haarAddCircle (T := T))).comp
    (((circlePartialSumLpCLM T p hp1 hp_top N - meanOpCLM (T := T) p).restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL p (haarAddCircle (T := T))))

/-- **Uniform $L^p$ operator-norm bound for real trigonometric partial sums** (`1 < p < ∞`). -/
theorem exists_norm_realFourierPartialSumLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ‖realFourierPartialSumLp T p hp1 hp_top N‖ ≤ C := by
  obtain ⟨C_S, hCS_pos, hCS⟩ := exists_norm_circlePartialSumLpCLM_le T p hp1 hp_top
  refine ⟨C_S + 1, by linarith, fun N ↦ ?_⟩
  have hre : ‖Complex.reCLM.compLpL p (haarAddCircle (T := T))‖ ≤ 1 :=
    (Complex.reCLM.norm_compLpL_le).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa using Complex.abs_re_le_norm z)
  have hof : ‖Complex.ofRealCLM.compLpL p (haarAddCircle (T := T))‖ ≤ 1 :=
    (Complex.ofRealCLM.norm_compLpL_le).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp)
  have hstep : ‖realFourierPartialSumLp T p hp1 hp_top N‖ ≤
      1 * ((‖circlePartialSumLpCLM T p hp1 hp_top N‖ + ‖meanOpCLM (T := T) p‖) * 1) := by
    dsimp [realFourierPartialSumLp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hre ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
        (norm_nonneg _) zero_le_one)
    refine mul_le_mul ?_ hof (norm_nonneg _) (by positivity)
    exact (norm_sub_le _ _).trans_eq (by
      rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_restrictScalars])
  linarith [hCS N, norm_meanOpCLM_le (T := T) p]

end PartialSumExplicitT

section PartialSumProps
variable {T : ℝ} [Fact (0 < T)]

/-- Fourier coefficients of `AddCircle.circlePartialSumLpCLM` on `[-N, N]`. -/
@[simp] theorem fourierCoeff_circlePartialSumLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (N : ℕ) (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (circlePartialSumLpCLM T p hp1 hp_top N f) k =
      if k ∈ Finset.Icc (-(N : ℤ)) N then fourierCoeff f k else 0 := by
  change fourierCoeff (fourierLp (T := T) ∞ (-(N : ℤ) - 1) •
      rieszProjLp T p hp1 hp_top (fourierLp (T := T) ∞ ((N : ℤ) + 1) • f) -
    fourierLp (T := T) ∞ (N : ℤ) •
      rieszProjLp T p hp1 hp_top (fourierLp (T := T) ∞ (-(N : ℤ)) • f)) k = _
  rw [fourierCoeff_lp_sub, TauCeti.fourierCoeff_fourierLp_smul, fourierCoeff_rieszProjLp,
    TauCeti.fourierCoeff_fourierLp_smul, TauCeti.fourierCoeff_fourierLp_smul,
    fourierCoeff_rieszProjLp, TauCeti.fourierCoeff_fourierLp_smul,
    show k - (-(N : ℤ) - 1) - ((N : ℤ) + 1) = k by ring,
    show k - (N : ℤ) - -(N : ℤ) = k by ring]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.mem_Icc] at *
    split_ifs <;> first | omega | ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Finset.mem_Icc] at *
    split_ifs <;> first | omega | ring

/-- Almost-everywhere evaluation of `AddCircle.circlePartialSumLpCLM` agrees with
`AddCircle.circlePartialSum`. -/
theorem coeFn_circlePartialSumLpCLM (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (N : ℕ) (f : Lp ℂ p (haarAddCircle (T := T))) :
    ⇑(circlePartialSumLpCLM T p hp1 hp_top N f) =ᵐ[haarAddCircle]
      circlePartialSum (T := T) N f := by
  refine ae_eq_of_forall_fourierCoeff_eq ((Lp.memLp _).integrable hp.out)
    (integrable_of_continuous (by rw [circlePartialSum_def]; fun_prop)) fun k ↦ ?_
  rw [fourierCoeff_circlePartialSumLpCLM, circlePartialSum_def,
    show (fun x : AddCircle T ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N, fourier m x • fourierCoeff f m) =
      fun x ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff f m • fourier m x by
        ext x; exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_comm],
    fourierCoeff_finset_sum_z]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ absurd hk h)]; simp [hk]
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]]; simp [hk]

/-- Almost-everywhere evaluation of `AddCircle.realFourierPartialSumLp` agrees with
`AddCircle.realFourierPartialSum`. -/
theorem coeFn_realFourierPartialSumLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (N : ℕ) (f : Lp ℝ p (haarAddCircle (T := T))) :
    ⇑(realFourierPartialSumLp T p hp1 hp_top N f) =ᵐ[haarAddCircle]
      realFourierPartialSum T N f := by
  set fℂ : Lp ℂ p (haarAddCircle (T := T)) :=
    Complex.ofRealCLM.compLpL p (haarAddCircle (T := T)) f
  set g : Lp ℂ p (haarAddCircle (T := T)) :=
    (circlePartialSumLpCLM T p hp1 hp_top N - meanOpCLM (T := T) p) fℂ
  have hfc_eq (k : ℤ) : fourierCoeff fℂ k = fourierCoeff (fun x : AddCircle T ↦ (f x : ℂ)) k :=
    congr_fun (fourierCoeff_congr_ae (Complex.ofRealCLM.coeFn_compLpL f)) k
  filter_upwards [Complex.reCLM.coeFn_compLpL g,
    coeFn_circlePartialSumLpCLM (T := T) p hp1 hp_top N fℂ,
    Lp.coeFn_sub (circlePartialSumLpCLM T p hp1 hp_top N fℂ) (meanOpCLM (T := T) p fℂ),
    Lp.coeFn_smul (fourierCoeff fℂ 0) (fourierLp (T := T) p 0),
    coeFn_fourierLp (T := T) p 0] with x hre hS hsub hsm h0
  rw [realFourierPartialSum_eq_re_circlePartialSum_sub,
    show (realFourierPartialSumLp T p hp1 hp_top N f : AddCircle T → ℝ) x =
      (Complex.reCLM.compLpL p (haarAddCircle (T := T)) g : AddCircle T → ℝ) x from rfl, hre]
  dsimp [g]; rw [sub_apply, hsub, Pi.sub_apply, hS]
  dsimp [meanOpCLM, fourierCoeffCLM]
  rw [hsm, Pi.smul_apply, h0, fourier_zero, smul_eq_mul, mul_one]
  congr 2
  · simp only [circlePartialSum_apply, hfc_eq]
  · exact hfc_eq 0

end PartialSumProps
end AddCircle
