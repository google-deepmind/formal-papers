module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import PaperLib.Analysis.Sobolev.PeriodicBox.Schrodinger
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Classical Spatial Regularity, Laplacian Compatibility, and Space-Time PDEs on Boxes

This module connects the Fourier-coefficient periodic box Sobolev spaces `PeriodicBoxSobolev L s`
with classical differential calculus, the Euclidean Laplacian, and classical space-time PDEs:

1. **Box-character calculus**: every `boxChar a b k` is real-analytic (`ContDiff ℝ N` for all
   `N : WithTop ℕ∞`) with explicit `m`-th Fréchet derivative `iteratedFDeriv_boxChar_apply`,
   coordinate partial derivatives, Laplacian `laplacian_boxChar_comp_equiv`, and Sobolev-weight
   bound `‖iteratedFDeriv ℝ m (boxChar a b k) x‖ ≤ (√d)^m * sobolevWeight (b - a) m k`.
2. **Weighted `ℓ¹` summability and `C^m` / `C^∞` spatial regularity**: for `(d : ℝ) / 2 + t < s`,
   `∑' k, sobolevWeight L t k * ‖u.coeff k‖ ≤ embeddingConst L (s - t) * ‖u‖`. Consequently, for
   `(d : ℝ) / 2 + m < s`, `eval a b u` is `ContDiff ℝ m` with term-by-term `j`-th Fréchet
   derivative (`j ≤ m`), norm bound `(√d)^j * embeddingConst L (s - j) * ‖u‖`, bounded `ℂ`-linear
   evaluation maps `evalCLM` / `iteratedFDerivEvalCLM`, and `C^∞` synthesis (`contDiff_infty_eval`,
   `contDiff_eval_projLift`).
3. **Classical Laplacian and elliptic compatibility**: for `u : PeriodicBoxSobolev (b - a) (r + 2)`
   with `hr : (d : ℝ) / 2 < r`, `eval a b (negLaplacian (b - a) r u) x` equals
   `-∑ j, iteratedFDeriv ℝ 2 (eval a b u) x (fun _ ↦ Pi.single j 1)`,
   `-∑ j, iteratedDeriv 2 (fun t ↦ eval a b u (Function.update x j t)) (x j)`, and the negative
   Euclidean Laplacian `-Δ (eval a b u ∘ EuclideanSpace.equiv (Fin d) ℝ) ((equiv).symm x)`,
   along with classical elliptic regularity for `ofNegLaplacian`.
4. **Smooth periodic converse (`C^m_per ↪ H^m_per` and `C^∞_per = ⋂_s H^s_per`)**: integration by
   parts on `boxDomain a b` gives `boxFourierCoeff a b (fun x ↦ fderiv ℝ f x (Pi.single j 1)) k =
   Complex.I * freq L k j * boxFourierCoeff a b f k`, constructing `ofContDiffPeriodic`, proving
   `‖u‖_{H^{m+1}}² = ‖u‖_{H^m}² + ∑ j, ‖∂_j u‖_{H^m}²`, recovering `eval a b (ofContDiffPeriodic
   ...) = f` for `m > d / 2`, and proving `contDiff_infty_periodic_iff`.
5. **Space-time regularity and classical PDEs**: pointwise time differentiation, joint `HasFDerivAt`
   and `ContDiff ℝ 1` space-time regularity, and classical `C^1_t C^2_x` PDE solutions for
   `schrodinger`, `duhamel`, and abstract Sobolev evolutions.

## Main declarations

* `PeriodicBox.contDiff_boxChar`, `PeriodicBox.iteratedFDeriv_boxChar_apply`,
  `PeriodicBox.fderiv_boxChar_apply`, `PeriodicBox.fderiv_boxChar_single`,
  `PeriodicBox.iteratedFDeriv_boxChar_two_single`,
  `PeriodicBox.sum_iteratedFDeriv_boxChar_two_single`, `PeriodicBox.laplacian_comp_euclideanEquiv`,
  `PeriodicBox.laplacian_boxChar_comp_equiv`, `PeriodicBox.norm_iteratedFDeriv_boxChar_le`,
  `PeriodicBox.sum_abs_freq_le`, `PeriodicBox.norm_iteratedFDeriv_boxChar_le_sobolevWeight`.
* `PeriodicBox.summable_sobolevWeight_mul_norm_coeff`,
  `PeriodicBox.tsum_sobolevWeight_mul_norm_coeff_le`, `PeriodicBox.contDiff_eval`,
  `PeriodicBox.iteratedFDeriv_eval`, `PeriodicBox.iteratedFDeriv_eval_apply`,
  `PeriodicBox.fderiv_eval_apply`, `PeriodicBox.deriv_eval_update`,
  `PeriodicBox.norm_iteratedFDeriv_eval_le`, `PeriodicBox.evalCLM`,
  `PeriodicBox.iteratedFDerivEvalCLM`, `PeriodicBox.contDiff_infty_of_forall_eval`,
  `PeriodicBox.contDiff_infty_eval`, `PeriodicBox.contDiff_eval_projLift`.
* `PeriodicBox.iteratedDeriv_two_eval_update`, `PeriodicBox.sum_iteratedFDeriv_two_eval`,
  `PeriodicBox.eval_negLaplacian_eq_neg_sum_iteratedFDeriv`,
  `PeriodicBox.eval_negLaplacian_eq_neg_sum_iteratedDeriv`,
  `PeriodicBox.eval_negLaplacian_eq_neg_laplacian`, `PeriodicBox.eval_ofNegLaplacian`,
  `PeriodicBox.laplacian_eval_ofNegLaplacian`.
* `PeriodicBox.boxFourierCoeff_fderiv_single_of_periodic`,
  `PeriodicBox.memℓp_boxFourierCoeff_of_contDiff`, `PeriodicBox.ofContDiffPeriodic`,
  `PeriodicBox.norm_sq_ofContDiffPeriodic_succ`, `PeriodicBox.eval_ofContDiffPeriodic`,
  `PeriodicBox.contDiff_infty_periodic_iff`, `PeriodicBox.ofContDiffPeriodic_boxChar`.
* `PeriodicBox.hasDerivAt_eval_of_hasDerivAt`,
  `PeriodicBox.hasDerivWithinAt_eval_of_hasDerivWithinAt`,
  `PeriodicBox.hasDerivAt_iteratedFDeriv_eval`, `PeriodicBox.continuousOn_iteratedFDeriv_eval`,
  `PeriodicBox.hasFDerivAt_uncurry_eval`, `PeriodicBox.contDiff_one_uncurry_eval`,
  `PeriodicBox.hasDerivAt_eval_schrodinger`, `PeriodicBox.schrodinger_classical_pde`,
  `PeriodicBox.contDiff_one_uncurry_eval_schrodinger`,
  `PeriodicBox.classical_pde_of_hasDerivWithinAt`, `PeriodicBox.duhamel_classical_pde`.

## References

* Nemanja Kosovalic, Brian Pigott, *Hopf-Like Bifurcation in a Wave Equation at a Removable
  Singularity*, arXiv:2302.12092 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian

namespace PeriodicBox

/-! ### 1. Smoothness, Exact Derivatives, and Bounds of Box Characters -/

section CharacterCalculus

variable {d : ℕ}

private def boxPhaseCLM (L : Fin d → ℝ) (k : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).comp
    (∑ j : Fin d, freq L k j •
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j)

private theorem boxPhaseCLM_apply (L : Fin d → ℝ) (k : Fin d → ℤ) (v : Fin d → ℝ) :
    boxPhaseCLM L k v = Complex.I * ((∑ j : Fin d, freq L k j * v j : ℝ) : ℂ) := by
  simp [boxPhaseCLM]

private theorem boxChar_eq_mul_exp (a b : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    boxChar a b k x = boxChar a b k 0 * Complex.exp (boxPhaseCLM (fun i ↦ b i - a i) k x) := by
  rw [boxChar_def, boxChar_def, boxPhaseCLM_apply, ← Complex.exp_add]
  congr 1
  have hsum : (∑ j : Fin d, freq (fun i ↦ b i - a i) k j * (x j - a j)) =
      (∑ j : Fin d, freq (fun i ↦ b i - a i) k j * (0 - a j)) +
        (∑ j : Fin d, freq (fun i ↦ b i - a i) k j * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [Pi.zero_apply]
  rw [hsum, Complex.ofReal_add, _root_.mul_add]

private def prodPhaseMLM (M : (Fin d → ℝ) →L[ℝ] ℂ) (m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ (Fin d → ℝ)) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ).compContinuousLinearMap fun _ ↦ M

private theorem prodPhaseMLM_apply (M : (Fin d → ℝ) →L[ℝ] ℂ) (m : ℕ)
    (v : Fin m → (Fin d → ℝ)) : prodPhaseMLM M m v = ∏ r : Fin m, M (v r) := rfl

private theorem prodPhaseMLM_succ (M : (Fin d → ℝ) →L[ℝ] ℂ) (m : ℕ)
    (v : Fin (m + 1) → (Fin d → ℝ)) :
    M (v 0) * prodPhaseMLM M m (Fin.tail v) = prodPhaseMLM M (m + 1) v := by
  rw [prodPhaseMLM_apply, prodPhaseMLM_apply, Fin.prod_univ_succ]
  rfl

private theorem iteratedFDeriv_exp_phase (M : (Fin d → ℝ) →L[ℝ] ℂ) (m : ℕ) (x : Fin d → ℝ) :
    iteratedFDeriv ℝ m (fun y ↦ Complex.exp (M y)) x = Complex.exp (M x) • prodPhaseMLM M m := by
  induction m generalizing x with
  | zero => ext v; simp [prodPhaseMLM_apply]
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hfun : iteratedFDeriv ℝ m (fun y ↦ Complex.exp (M y)) =
        fun y ↦ Complex.exp (M y) • prodPhaseMLM M m := funext ih
    have hexp := ((Complex.hasDerivAt_exp (M x)).hasFDerivAt.restrictScalars ℝ).comp x M.hasFDerivAt
    have hexp' : ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (M x))) ∘SL M =
        Complex.exp (M x) • M := by
      ext v; simp [_root_.mul_comm]
    rw [hexp'] at hexp
    have hfd := hexp.smul_const (prodPhaseMLM M m)
    change HasFDerivAt (fun y ↦ Complex.exp (M y) • prodPhaseMLM M m) _ x at hfd
    rw [hfun, hfd.fderiv]
    ext v
    simp only [continuousMultilinearCurryLeftEquiv_symm_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    rw [← prodPhaseMLM_succ M m v]
    ring

/-- Every Fourier box character `boxChar a b k` is of class `ContDiff ℝ N` for any order
`N : WithTop ℕ∞` (in particular real-analytic and `C^∞`). -/
theorem contDiff_boxChar (a b : Fin d → ℝ) (k : Fin d → ℤ) {N : WithTop ℕ∞} :
    ContDiff ℝ N (boxChar a b k) := by
  have heq : boxChar a b k =
      fun x ↦ Complex.exp (boxPhaseCLM (fun i ↦ b i - a i) k x -
        boxPhaseCLM (fun i ↦ b i - a i) k a) := by
    ext x
    have hsum : (∑ j : Fin d, freq (fun i ↦ b i - a i) k j * (x j - a j)) =
        (∑ j : Fin d, freq (fun i ↦ b i - a i) k j * x j) -
          (∑ j : Fin d, freq (fun i ↦ b i - a i) k j * a j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [boxChar_def, boxPhaseCLM_apply, boxPhaseCLM_apply, hsum, Complex.ofReal_sub,
      _root_.mul_sub]
  rw [heq]
  exact ((boxPhaseCLM (fun i ↦ b i - a i) k).contDiff (n := N).sub contDiff_const).cexp

/-- Exact `m`-th Fréchet derivative of `boxChar a b k`. -/
theorem iteratedFDeriv_boxChar_apply (a b : Fin d → ℝ) (k : Fin d → ℤ) (m : ℕ) (x : Fin d → ℝ)
    (v : Fin m → (Fin d → ℝ)) :
    iteratedFDeriv ℝ m (boxChar a b k) x v =
      (∏ r : Fin m,
        Complex.I * ((∑ j : Fin d, freq (fun i ↦ b i - a i) k j * v r j : ℝ) : ℂ)) *
        boxChar a b k x := by
  let L : Fin d → ℝ := fun i ↦ b i - a i
  have hfun : boxChar a b k =
      ((ContinuousLinearMap.mul ℝ ℂ (boxChar a b k 0)) ∘
        fun y ↦ Complex.exp (boxPhaseCLM L k y)) :=
    funext (boxChar_eq_mul_exp a b k)
  rw [hfun, (ContinuousLinearMap.mul ℝ ℂ (boxChar a b k 0)).iteratedFDeriv_comp_left
    ((boxPhaseCLM L k).contDiff (n := (m : ℕ∞)).cexp).contDiffAt (x := x) le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    iteratedFDeriv_exp_phase, smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
    prodPhaseMLM_apply]
  simp only [Function.comp_apply, ContinuousLinearMap.mul_apply', boxPhaseCLM_apply]
  dsimp only [L]
  ring

/-- Exact first Fréchet derivative of `boxChar a b k`. -/
theorem fderiv_boxChar_apply (a b : Fin d → ℝ) (k : Fin d → ℤ) (x v : Fin d → ℝ) :
    fderiv ℝ (boxChar a b k) x v =
      Complex.I * ((∑ j : Fin d, freq (fun i ↦ b i - a i) k j * v j : ℝ) : ℂ) *
        boxChar a b k x := by
  have h := iteratedFDeriv_boxChar_apply a b k 1 x (fun _ ↦ v)
  simpa [iteratedFDeriv_one_apply] using h

/-- Exact `j`-th coordinate partial derivative of `boxChar a b k`. -/
theorem fderiv_boxChar_single (a b : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) (j : Fin d) :
    fderiv ℝ (boxChar a b k) x (Pi.single j 1) =
      Complex.I * (freq (fun i ↦ b i - a i) k j : ℂ) * boxChar a b k x := by
  rw [fderiv_boxChar_apply]; simp [Pi.single_apply]

/-- Exact `j`-th coordinate second partial derivative of `boxChar a b k`. -/
theorem iteratedFDeriv_boxChar_two_single (a b : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ)
    (j : Fin d) :
    iteratedFDeriv ℝ 2 (boxChar a b k) x (fun _ ↦ Pi.single j 1) =
      -((freq (fun i ↦ b i - a i) k j : ℂ) ^ 2) * boxChar a b k x := by
  rw [iteratedFDeriv_boxChar_apply, Fin.prod_univ_two]
  simp [Pi.single_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Sum of pure second coordinate derivatives of `boxChar a b k`. -/
theorem sum_iteratedFDeriv_boxChar_two_single (a b : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    ∑ j : Fin d, iteratedFDeriv ℝ 2 (boxChar a b k) x (fun _ ↦ Pi.single j 1) =
      -((freqSq (fun i ↦ b i - a i) k : ℝ) : ℂ) * boxChar a b k x := by
  simp_rw [iteratedFDeriv_boxChar_two_single, ← Finset.sum_mul, Finset.sum_neg_distrib,
    freqSq_def, Complex.ofReal_sum]
  simp

/-- Identification of Mathlib's Euclidean Laplacian `Δ` on `EuclideanSpace ℝ (Fin d)` with the
coordinate sum of second Fréchet derivatives on `Fin d → ℝ`. -/
theorem laplacian_comp_euclideanEquiv (f : (Fin d → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (f ∘ EuclideanSpace.equiv (Fin d) ℝ) x =
      ∑ j : Fin d, iteratedFDeriv ℝ 2 f x.ofLp (fun _ ↦ Pi.single j 1) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← iteratedFDerivWithin_univ, ← Set.preimage_univ (f := e),
    e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (e x)) 2,
    iteratedFDerivWithin_univ, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [EuclideanSpace.basisFun_apply]
  congr 1; ext r i; fin_cases r <;> rfl

/-- Exact Euclidean Laplacian of `boxChar a b k` via `EuclideanSpace.equiv (Fin d) ℝ`. -/
theorem laplacian_boxChar_comp_equiv (a b : Fin d → ℝ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (boxChar a b k ∘ EuclideanSpace.equiv (Fin d) ℝ) x =
      -((freqSq (fun i ↦ b i - a i) k : ℝ) : ℂ) * boxChar a b k x.ofLp := by
  rw [laplacian_comp_euclideanEquiv, sum_iteratedFDeriv_boxChar_two_single]

/-- Sharp operator-norm bound for `iteratedFDeriv ℝ m (boxChar a b k) x` in terms of the `ℓ¹`
frequency sum. -/
theorem norm_iteratedFDeriv_boxChar_le (a b : Fin d → ℝ) (k : Fin d → ℤ) (m : ℕ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ m (boxChar a b k) x‖ ≤
      (∑ j : Fin d, |freq (fun i ↦ b i - a i) k j|) ^ m := by
  let L : Fin d → ℝ := fun i ↦ b i - a i
  refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) m) fun v ↦ ?_
  rw [iteratedFDeriv_boxChar_apply, norm_mul, norm_boxChar, mul_one, norm_prod]
  have hterm (r : Fin m) :
      ‖Complex.I * ((∑ j : Fin d, freq L k j * v r j : ℝ) : ℂ)‖ ≤
        (∑ j : Fin d, |freq L k j|) * ‖v r‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |∑ j : Fin d, freq L k j * v r j|
        ≤ ∑ j : Fin d, |freq L k j * v r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, |freq L k j| * ‖v r‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, ← Real.norm_eq_abs (v r j)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (v r) j) (abs_nonneg _)
      _ = (∑ j : Fin d, |freq L k j|) * ‖v r‖ := (Finset.sum_mul _ _ _).symm
  calc
    ∏ r : Fin m, ‖Complex.I * ((∑ j : Fin d, freq L k j * v r j : ℝ) : ℂ)‖
      ≤ ∏ r : Fin m, ((∑ j : Fin d, |freq L k j|) * ‖v r‖) := by
        gcongr with r _; exact hterm r
    _ = (∑ j : Fin d, |freq L k j|) ^ m * ∏ r : Fin m, ‖v r‖ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Cauchy–Schwarz bound `∑ j, |freq L k j| ≤ √d * sobolevWeight L 1 k`. -/
theorem sum_abs_freq_le (L : Fin d → ℝ) (k : Fin d → ℤ) :
    ∑ j : Fin d, |freq L k j| ≤ Real.sqrt d * sobolevWeight L 1 k := by
  have hsq : (∑ j : Fin d, |freq L k j|) ^ 2 ≤ (Real.sqrt d * sobolevWeight L 1 k) ^ 2 := by
    calc
      (∑ j : Fin d, |freq L k j|) ^ 2 = (∑ j : Fin d, (1 : ℝ) * |freq L k j|) ^ 2 := by simp
      _ ≤ (∑ _j : Fin d, (1 : ℝ) ^ 2) * ∑ j : Fin d, |freq L k j| ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (d : ℝ) * freqSq L k := by simp [freqSq_def]
      _ ≤ (d : ℝ) * (1 + freqSq L k) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg d)
      _ = (Real.sqrt d * sobolevWeight L 1 k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sobolevWeight_sq, Real.rpow_one]
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (sobolevWeight_nonneg L 1 k)) two_ne_zero).1 hsq

/-- Sobolev-weight norm bound:
`‖iteratedFDeriv ℝ m (boxChar a b k) x‖ ≤ (√d)^m * sobolevWeight (b - a) m k`. -/
theorem norm_iteratedFDeriv_boxChar_le_sobolevWeight (a b : Fin d → ℝ) (k : Fin d → ℤ) (m : ℕ)
    (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ m (boxChar a b k) x‖ ≤
      (Real.sqrt d) ^ m * sobolevWeight (fun i ↦ b i - a i) m k := by
  let L : Fin d → ℝ := fun i ↦ b i - a i
  refine (norm_iteratedFDeriv_boxChar_le a b k m x).trans ?_
  calc
    (∑ j : Fin d, |freq L k j|) ^ m
      ≤ (Real.sqrt d * sobolevWeight L 1 k) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sum_abs_freq_le L k) m
    _ = (Real.sqrt d) ^ m * sobolevWeight L 1 k ^ m := mul_pow _ _ _
    _ = (Real.sqrt d) ^ m * sobolevWeight L m k := by
      congr 1
      rw [sobolevWeight_def, sobolevWeight_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith [freqSq_nonneg L k])]
      congr 1; ring

end CharacterCalculus

/-! ### 2. Weighted `ℓ¹` Summability and `C^m` / `C^∞` Spatial Regularity -/

section SpatialRegularity

variable {d : ℕ}

private def weightShift (L : Fin d → ℝ) (s t : ℝ) (u : PeriodicBoxSobolev L s) :
    PeriodicBoxSobolev L (s - t) where
  coeff k := (sobolevWeight L t k : ℂ) * u.coeff k
  memℓp := by
    convert u.memℓp using 1
    ext k
    simp only [Complex.real_smul, normWeight_def, Complex.ofReal_mul]
    have h := sobolevWeight_add L (s - t) t k
    rw [sub_add_cancel] at h
    rw [h, Complex.ofReal_mul]
    ring

private theorem weightShift_coeff (L : Fin d → ℝ) (s t : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) : (weightShift L s t u).coeff k = (sobolevWeight L t k : ℂ) * u.coeff k :=
  rfl

private theorem norm_weightShift (L : Fin d → ℝ) (s t : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖weightShift L s t u‖ = ‖u‖ := by
  rw [← norm_toℓ2, ← norm_toℓ2]
  congr 1
  ext k
  simp only [toℓ2_apply, weightShift_coeff, normWeight_def, Complex.ofReal_mul]
  have h := sobolevWeight_add L (s - t) t k
  rw [sub_add_cancel] at h
  rw [h, Complex.ofReal_mul]
  ring

/-- For `(d : ℝ) / 2 + t < s`, the `t`-weighted Fourier coefficients of `u : PeriodicBoxSobolev L s`
are absolutely summable. -/
theorem summable_sobolevWeight_mul_norm_coeff {L : Fin d → ℝ} {s t : ℝ}
    (hts : (d : ℝ) / 2 + t < s) (u : PeriodicBoxSobolev L s) :
    Summable fun k : Fin d → ℤ ↦ sobolevWeight L t k * ‖u.coeff k‖ := by
  have hs' : (d : ℝ) / 2 < s - t := by linarith
  simpa only [weightShift_coeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_nonneg L t _)] using
    summable_norm_coeff hs' (weightShift L s t u)

/-- Quantitative weighted `ℓ¹` Fourier bound: for `(d : ℝ) / 2 + t < s`,
`∑' k, sobolevWeight L t k * ‖u.coeff k‖ ≤ embeddingConst L (s - t) * ‖u‖`. -/
theorem tsum_sobolevWeight_mul_norm_coeff_le {L : Fin d → ℝ} {s t : ℝ}
    (hts : (d : ℝ) / 2 + t < s) (u : PeriodicBoxSobolev L s) :
    ∑' k : Fin d → ℤ, sobolevWeight L t k * ‖u.coeff k‖ ≤ embeddingConst L (s - t) * ‖u‖ := by
  have hs' : (d : ℝ) / 2 < s - t := by linarith
  simpa only [weightShift_coeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_nonneg L t _), norm_weightShift] using
    tsum_norm_coeff_le hs' (weightShift L s t u)

private theorem summable_coeff_smul_iteratedFDeriv_boxChar (a b : Fin d → ℝ) {j : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + j < s) (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s)
    (x : Fin d → ℝ) :
    Summable fun k : Fin d → ℤ ↦ u.coeff k • iteratedFDeriv ℝ j (boxChar a b k) x := by
  refine .of_norm_bounded
    ((summable_sobolevWeight_mul_norm_coeff hs u).mul_left ((Real.sqrt d) ^ j)) fun k ↦ ?_
  rw [norm_smul]
  calc
    ‖u.coeff k‖ * ‖iteratedFDeriv ℝ j (boxChar a b k) x‖
      ≤ ‖u.coeff k‖ * ((Real.sqrt d) ^ j * sobolevWeight (fun i ↦ b i - a i) j k) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_boxChar_le_sobolevWeight a b k j x)
          (norm_nonneg _)
    _ = (Real.sqrt d) ^ j * (sobolevWeight (fun i ↦ b i - a i) j k * ‖u.coeff k‖) := by ring

private theorem norm_iteratedFDeriv_const_mul_boxChar_le (a b : Fin d → ℝ) (c : ℂ)
    (k : Fin d → ℤ) (j : ℕ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ j (fun y ↦ c * boxChar a b k y) x‖ ≤
      (Real.sqrt d) ^ j * (sobolevWeight (fun i ↦ b i - a i) j k * ‖c‖) := by
  have hsmul : (fun y ↦ c * boxChar a b k y) = c • boxChar a b k := rfl
  rw [hsmul, iteratedFDeriv_const_smul_apply ((contDiff_boxChar a b k).contDiffAt), norm_smul]
  calc
    ‖c‖ * ‖iteratedFDeriv ℝ j (boxChar a b k) x‖
      ≤ ‖c‖ * ((Real.sqrt d) ^ j * sobolevWeight (fun i ↦ b i - a i) j k) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_boxChar_le_sobolevWeight a b k j x)
          (norm_nonneg _)
    _ = (Real.sqrt d) ^ j * (sobolevWeight (fun i ↦ b i - a i) j k * ‖c‖) := by ring

/-- For `(d : ℝ) / 2 + m < s`, the Fourier synthesis `eval a b u` is globally of class
`ContDiff ℝ m` on `ℝᵈ`. -/
theorem contDiff_eval (a b : Fin d → ℝ) {m : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + m < s)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) : ContDiff ℝ m (eval a b u) := by
  have heq : eval a b u = fun x ↦ ∑' k : Fin d → ℤ, u.coeff k * boxChar a b k x :=
    funext (eval_def a b u)
  rw [heq]
  refine contDiff_tsum (f := fun k x ↦ u.coeff k * boxChar a b k x)
    (v := fun j k ↦ (Real.sqrt d) ^ j * (sobolevWeight (fun i ↦ b i - a i) j k * ‖u.coeff k‖))
    (fun k ↦ contDiff_const.mul (contDiff_boxChar a b k)) (fun j hj ↦ ?_) (fun j k x _ ↦ ?_)
  · have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    exact (summable_sobolevWeight_mul_norm_coeff (by linarith) u).mul_left ((Real.sqrt d) ^ j)
  · exact norm_iteratedFDeriv_const_mul_boxChar_le a b (u.coeff k) k j x

/-- Term-by-term `j`-th Fréchet differentiation of `eval a b u` for `j ≤ m` when
`(d : ℝ) / 2 + m < s`. -/
theorem iteratedFDeriv_eval (a b : Fin d → ℝ) {m : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + m < s)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s) {j : ℕ} (hj : j ≤ m) :
    iteratedFDeriv ℝ j (eval a b u) =
      fun x ↦ ∑' k : Fin d → ℤ, u.coeff k • iteratedFDeriv ℝ j (boxChar a b k) x := by
  have heq : eval a b u = fun x ↦ ∑' k : Fin d → ℤ, u.coeff k * boxChar a b k x :=
    funext (eval_def a b u)
  rw [heq, iteratedFDeriv_tsum (N := (m : ℕ∞))
    (f := fun k x ↦ u.coeff k * boxChar a b k x)
    (v := fun r k ↦ (Real.sqrt d) ^ r * (sobolevWeight (fun i ↦ b i - a i) r k * ‖u.coeff k‖))
    (fun k ↦ contDiff_const.mul (contDiff_boxChar a b k))
    (fun r hr ↦ by
      have hr' : (r : ℝ) ≤ m := by exact_mod_cast hr
      exact (summable_sobolevWeight_mul_norm_coeff (by linarith) u).mul_left ((Real.sqrt d) ^ r))
    (fun r k x _ ↦ norm_iteratedFDeriv_const_mul_boxChar_le a b (u.coeff k) k r x)
    (by exact_mod_cast hj)]
  ext1 x
  refine tsum_congr fun k ↦ ?_
  have hsmul : (fun y ↦ u.coeff k * boxChar a b k y) = u.coeff k • boxChar a b k := rfl
  rw [hsmul, iteratedFDeriv_const_smul_apply ((contDiff_boxChar a b k).contDiffAt)]

/-- Pointwise evaluation of `iteratedFDeriv ℝ j (eval a b u) x` on multilinear directions `v`
when `(d : ℝ) / 2 + j < s`. -/
theorem iteratedFDeriv_eval_apply (a b : Fin d → ℝ) {j : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + j < s) (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s) (x : Fin d → ℝ)
    (v : Fin j → (Fin d → ℝ)) :
    iteratedFDeriv ℝ j (eval a b u) x v =
      ∑' k : Fin d → ℤ, u.coeff k * iteratedFDeriv ℝ j (boxChar a b k) x v := by
  rw [iteratedFDeriv_eval a b hs u le_rfl]
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ (Fin d → ℝ)) ℂ v
  change ev (∑' k : Fin d → ℤ, u.coeff k • iteratedFDeriv ℝ j (boxChar a b k) x) = _
  rw [ev.map_tsum (summable_coeff_smul_iteratedFDeriv_boxChar a b hs u x)]
  refine tsum_congr fun k ↦ by simp [ev]

/-- Term-by-term first Fréchet derivative of `eval a b u` when `(d : ℝ) / 2 + 1 < s`. -/
theorem fderiv_eval_apply (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s) (x v : Fin d → ℝ) :
    fderiv ℝ (eval a b u) x v =
      ∑' k : Fin d → ℤ, u.coeff k * fderiv ℝ (boxChar a b k) x v := by
  have hs1 : (d : ℝ) / 2 + (1 : ℕ) < s := by simpa using hs
  have h := iteratedFDeriv_eval_apply a b hs1 u x (fun _ ↦ v)
  simpa only [iteratedFDeriv_one_apply] using h

/-- Quantitative `C^j` derivative bound for `eval a b u` when `(d : ℝ) / 2 + j < s`:
`‖iteratedFDeriv ℝ j (eval a b u) x‖ ≤ (√d)^j * embeddingConst (b - a) (s - j) * ‖u‖`. -/
theorem norm_iteratedFDeriv_eval_le (a b : Fin d → ℝ) {j : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + j < s) (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s)
    (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ j (eval a b u) x‖ ≤
      (Real.sqrt d) ^ j * embeddingConst (fun i ↦ b i - a i) (s - j) * ‖u‖ := by
  let L : Fin d → ℝ := fun i ↦ b i - a i
  rw [iteratedFDeriv_eval a b hs u le_rfl]
  have hbound : Summable fun k : Fin d → ℤ ↦
      (Real.sqrt d) ^ j * (sobolevWeight L j k * ‖u.coeff k‖) :=
    (summable_sobolevWeight_mul_norm_coeff hs u).mul_left ((Real.sqrt d) ^ j)
  calc
    ‖∑' k : Fin d → ℤ, u.coeff k • iteratedFDeriv ℝ j (boxChar a b k) x‖
      ≤ ∑' k : Fin d → ℤ, (Real.sqrt d) ^ j * (sobolevWeight L j k * ‖u.coeff k‖) :=
        tsum_of_norm_bounded hbound.hasSum fun k ↦ by
          rw [norm_smul]
          calc
            ‖u.coeff k‖ * ‖iteratedFDeriv ℝ j (boxChar a b k) x‖
              ≤ ‖u.coeff k‖ * ((Real.sqrt d) ^ j * sobolevWeight L j k) :=
                mul_le_mul_of_nonneg_left
                  (norm_iteratedFDeriv_boxChar_le_sobolevWeight a b k j x) (norm_nonneg _)
            _ = (Real.sqrt d) ^ j * (sobolevWeight L j k * ‖u.coeff k‖) := by ring
    _ = (Real.sqrt d) ^ j * ∑' k : Fin d → ℤ, sobolevWeight L j k * ‖u.coeff k‖ := tsum_mul_left
    _ ≤ (Real.sqrt d) ^ j * (embeddingConst L (s - j) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (tsum_sobolevWeight_mul_norm_coeff_le hs u)
          (pow_nonneg (Real.sqrt_nonneg _) j)
    _ = (Real.sqrt d) ^ j * embeddingConst L (s - j) * ‖u‖ := by ring

/-- Pointwise evaluation `u ↦ eval a b u x` as a continuous `ℂ`-linear map for `s > d / 2`. -/
def evalCLM (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : Fin d → ℝ) :
    PeriodicBoxSobolev (fun j ↦ b j - a j) s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ eval a b u x
      map_add' := fun u v ↦ eval_add a b hs u v x
      map_smul' := fun c u ↦ eval_smul a b c u x }
    (embeddingConst (fun j ↦ b j - a j) s)
    fun u ↦ norm_eval_le a b hs u x

theorem evalCLM_def (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : Fin d → ℝ)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) : evalCLM a b hs x u = eval a b u x := by rfl

@[simp] theorem evalCLM_apply (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : Fin d → ℝ)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) : evalCLM a b hs x u = eval a b u x := by rfl

/-- Operator-norm bound for pointwise evaluation `evalCLM a b hs x`. -/
theorem norm_evalCLM_le (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : Fin d → ℝ) :
    ‖evalCLM a b hs x‖ ≤ embeddingConst (fun j ↦ b j - a j) s :=
  LinearMap.mkContinuous_norm_le _ (embeddingConst_nonneg _ _) _

/-- Pointwise `j`-th spatial Fréchet derivative `u ↦ iteratedFDeriv ℝ j (eval a b u) x` as a
continuous `ℂ`-linear map for `(d : ℝ) / 2 + j < s`. -/
def iteratedFDerivEvalCLM (a b : Fin d → ℝ) {j : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + j < s)
    (x : Fin d → ℝ) :
    PeriodicBoxSobolev (fun i ↦ b i - a i) s →L[ℂ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin d → ℝ)) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ iteratedFDeriv ℝ j (eval a b u) x
      map_add' := fun u v ↦ by
        have hs0 : (d : ℝ) / 2 < s := by
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
        have hfun : eval a b (u + v) = eval a b u + eval a b v :=
          funext fun y ↦ eval_add a b hs0 u v y
        rw [hfun, iteratedFDeriv_add (contDiff_eval a b hs u) (contDiff_eval a b hs v)]
        rfl
      map_smul' := fun c u ↦ by
        have hfun : eval a b (c • u) = c • eval a b u := funext fun y ↦ eval_smul a b c u y
        rw [hfun, iteratedFDeriv_const_smul_apply (contDiff_eval a b hs u).contDiffAt,
          RingHom.id_apply] }
    ((Real.sqrt d) ^ j * embeddingConst (fun i ↦ b i - a i) (s - j))
    fun u ↦ norm_iteratedFDeriv_eval_le a b hs u x

theorem iteratedFDerivEvalCLM_def (a b : Fin d → ℝ) {j : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + j < s) (x : Fin d → ℝ)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s) :
    iteratedFDerivEvalCLM a b hs x u = iteratedFDeriv ℝ j (eval a b u) x := by rfl

@[simp] theorem iteratedFDerivEvalCLM_apply (a b : Fin d → ℝ) {j : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + j < s) (x : Fin d → ℝ)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s) :
    iteratedFDerivEvalCLM a b hs x u = iteratedFDeriv ℝ j (eval a b u) x := by rfl

/-- Operator-norm bound for `iteratedFDerivEvalCLM a b hs x`. -/
theorem norm_iteratedFDerivEvalCLM_le (a b : Fin d → ℝ) {j : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + j < s) (x : Fin d → ℝ) :
    ‖iteratedFDerivEvalCLM a b hs x‖ ≤
      (Real.sqrt d) ^ j * embeddingConst (fun i ↦ b i - a i) (s - j) :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) j) (embeddingConst_nonneg _ _)) _

/-- Any function represented by `eval a b u` in `PeriodicBoxSobolev (b - a) s` for arbitrarily
high Sobolev regularity `s > d / 2 + m` is globally `C^∞`. -/
theorem contDiff_infty_of_forall_eval (a b : Fin d → ℝ) {f : (Fin d → ℝ) → ℂ}
    (hreg : ∀ m : ℕ, ∃ s : ℝ, (d : ℝ) / 2 + m < s ∧
      ∃ u : PeriodicBoxSobolev (fun j ↦ b j - a j) s, eval a b u = f) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_infty]; intro m; obtain ⟨s, hs, u, hu⟩ := hreg m
  rw [← hu]; exact contDiff_eval a b hs u

/-- If the Fourier coefficients of `u₀` belong to `PeriodicBoxSobolev (b - a) s` for arbitrarily
high `s > d / 2 + m`, then `eval a b u₀` is globally `C^∞`. -/
theorem contDiff_infty_eval (a b : Fin d → ℝ) {s₀ : ℝ}
    (u₀ : PeriodicBoxSobolev (fun j ↦ b j - a j) s₀)
    (hreg : ∀ m : ℕ, ∃ s : ℝ, (d : ℝ) / 2 + m < s ∧
      ∃ u : PeriodicBoxSobolev (fun j ↦ b j - a j) s, u.coeff = u₀.coeff) :
    ContDiff ℝ ∞ (eval a b u₀) :=
  contDiff_infty_of_forall_eval a b fun m ↦ by
    obtain ⟨s, hs, u, hu⟩ := hreg m
    exact ⟨s, hs, u, funext fun x ↦ by simp only [eval_def, hu]⟩

/-- Every finite-mode spectral projection `projLift` defines a globally analytic (`ContDiff ℝ M` for
every `M : WithTop ℕ∞`) periodic function. -/
theorem contDiff_eval_projLift (a b : Fin d → ℝ) (s s' : ℝ) (N : ℕ)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) {M : WithTop ℕ∞} :
    ContDiff ℝ M (eval a b (projLift (fun j ↦ b j - a j) s s' N u)) := by
  have heq : eval a b (projLift (fun j ↦ b j - a j) s s' N u) =
      fun x ↦ ∑ k ∈ modeBox d N, u.coeff k * boxChar a b k x :=
    funext (eval_projLift a b s s' N u)
  rw [heq]; exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_boxChar a b k)

end SpatialRegularity

/-! ### 3. Classical Derivatives, Euclidean Laplacian, and Elliptic Regularity -/

section ClassicalLaplacian

variable {d : ℕ}

private theorem hasDerivAt_update (x : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Function.update x j τ) (Pi.single j 1) t := by
  have hfn : (fun τ : ℝ ↦ Function.update x j τ) =
      fun τ : ℝ ↦ Function.update x j 0 + τ • Pi.single j 1 := by
    ext τ i
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simp [hi]
  rw [hfn]
  simpa using ((hasDerivAt_id t).smul_const
    (Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ))).const_add (Function.update x j 0)

private theorem deriv_update_eq_fderiv_single {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin d) :
    deriv (fun t : ℝ ↦ f (Function.update x j t)) (x j) = fderiv ℝ f x (Pi.single j 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))).deriv

private theorem iteratedDeriv_two_update_eq_iteratedFDeriv_single {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) (j : Fin d) :
    iteratedDeriv 2 (fun t : ℝ ↦ f (Function.update x j t)) (x j) =
      iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single j 1) := by
  have h1 : (fun t : ℝ ↦ deriv (fun τ ↦ f (Function.update x j τ)) t) =
      fun t : ℝ ↦ fderiv ℝ f (Function.update x j t) (Pi.single j 1) := by
    ext t
    have hdiff : DifferentiableAt ℝ f (Function.update x j t) :=
      (hf.differentiable (by norm_num)).differentiableAt
    simpa only [Function.update_idem, Function.update_self] using
      deriv_update_eq_fderiv_single (x := Function.update x j t) hdiff j
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (Function.update x j t) (Pi.single j 1))
      ((fderiv ℝ (fderiv ℝ f) x (Pi.single j 1)) (Pi.single j 1)) (x j) := by
    have hc := (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).hasFDerivAt.comp
      (Function.update x j (x j))
      (by simpa only [Function.update_eq_self] using hdiff_fd.hasFDerivAt)
    have hres := hc.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))
    dsimp only [Function.comp_def] at hres
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hres
    exact hres
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (fun t : ℝ ↦ deriv (fun τ ↦ f (Function.update x j τ)) t) (x j) = _
  have hit := iteratedFDeriv_two_apply (𝕜 := ℝ) f x ![Pi.single j 1, Pi.single j 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hit
  rw [h1, h2.deriv, ← hit]
  congr 1; ext r; fin_cases r <;> rfl

/-- Exact `j`-th coordinate first partial derivative of `eval a b u` when `(d : ℝ) / 2 + 1 < s`. -/
theorem deriv_eval_update (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s) (x : Fin d → ℝ) (j : Fin d) :
    deriv (fun t : ℝ ↦ eval a b u (Function.update x j t)) (x j) =
      ∑' k : Fin d → ℤ,
        Complex.I * (freq (fun i ↦ b i - a i) k j : ℂ) * (u.coeff k * boxChar a b k x) := by
  have hs1 : (d : ℝ) / 2 + (1 : ℕ) < s := by simpa using hs
  have hdiff : DifferentiableAt ℝ (eval a b u) x :=
    ((contDiff_eval a b hs1 u).differentiable one_ne_zero).differentiableAt
  rw [deriv_update_eq_fderiv_single hdiff j, fderiv_eval_apply a b hs u x (Pi.single j 1)]
  refine tsum_congr fun k ↦ by rw [fderiv_boxChar_single]; ring

/-- Exact `j`-th coordinate second partial derivative of `eval a b u` when
`(d : ℝ) / 2 + 2 < s`. -/
theorem iteratedDeriv_two_eval_update (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 + 2 < s)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s) (x : Fin d → ℝ) (j : Fin d) :
    iteratedDeriv 2 (fun t : ℝ ↦ eval a b u (Function.update x j t)) (x j) =
      ∑' k : Fin d → ℤ,
        -((freq (fun i ↦ b i - a i) k j : ℂ) ^ 2) * (u.coeff k * boxChar a b k x) := by
  have hs2 : (d : ℝ) / 2 + (2 : ℕ) < s := by simpa using hs
  rw [iteratedDeriv_two_update_eq_iteratedFDeriv_single (contDiff_eval a b hs2 u) x j,
    iteratedFDeriv_eval_apply a b hs2 u x (fun _ ↦ Pi.single j 1)]
  refine tsum_congr fun k ↦ by rw [iteratedFDeriv_boxChar_two_single]; ring

/-- Sum of pure second partial derivatives of `eval a b u` when `(d : ℝ) / 2 + 2 < s`. -/
theorem sum_iteratedFDeriv_two_eval (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 + 2 < s)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) s) (x : Fin d → ℝ) :
    ∑ j : Fin d, iteratedFDeriv ℝ 2 (eval a b u) x (fun _ ↦ Pi.single j 1) =
      ∑' k : Fin d → ℤ,
        -((freqSq (fun i ↦ b i - a i) k : ℝ) : ℂ) * (u.coeff k * boxChar a b k x) := by
  let L : Fin d → ℝ := fun i ↦ b i - a i
  have hs2 : (d : ℝ) / 2 + (2 : ℕ) < s := by simpa using hs
  have hterm (j : Fin d) :
      iteratedFDeriv ℝ 2 (eval a b u) x (fun _ ↦ Pi.single j 1) =
        ∑' k : Fin d → ℤ, u.coeff k * iteratedFDeriv ℝ 2 (boxChar a b k) x
          (fun _ ↦ Pi.single j 1) :=
    iteratedFDeriv_eval_apply a b hs2 u x (fun _ ↦ Pi.single j 1)
  have hsum (j : Fin d) :
      Summable fun k : Fin d → ℤ ↦
        u.coeff k * iteratedFDeriv ℝ 2 (boxChar a b k) x (fun _ ↦ Pi.single j 1) := by
    refine .of_norm_bounded (summable_sobolevWeight_mul_norm_coeff hs2 u) fun k ↦ ?_
    rw [iteratedFDeriv_boxChar_two_single, norm_mul, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_boxChar, mul_one]
    calc
      ‖u.coeff k‖ * freq L k j ^ 2 = freq L k j ^ 2 * ‖u.coeff k‖ := _root_.mul_comm _ _
      _ ≤ sobolevWeight L (2 : ℕ) k * ‖u.coeff k‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hf : freq L k j ^ 2 ≤ freqSq L k := by
          rw [freqSq_def]
          exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i)) (Finset.mem_univ j)
        have hwt : 1 + freqSq L k = sobolevWeight L (2 : ℕ) k := by
          rw [sobolevWeight_def, Nat.cast_ofNat, div_self two_ne_zero, Real.rpow_one]
        linarith
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsum j)]
  refine tsum_congr fun k ↦ ?_
  rw [← Finset.mul_sum, sum_iteratedFDeriv_boxChar_two_single]; ring

/-- Compatibility of `negLaplacian` with the classical negative sum of coordinate second Fréchet
derivatives. -/
theorem eval_negLaplacian_eq_neg_sum_iteratedFDeriv (a b : Fin d → ℝ) {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (u : PeriodicBoxSobolev (fun i ↦ b i - a i) (r + 2))
    (x : Fin d → ℝ) :
    eval a b (negLaplacian (fun i ↦ b i - a i) r u) x =
      -∑ j : Fin d, iteratedFDeriv ℝ 2 (eval a b u) x (fun _ ↦ Pi.single j 1) := by
  have hr2 : (d : ℝ) / 2 + 2 < r + 2 := by linarith
  rw [sum_iteratedFDeriv_two_eval a b hr2 u x, eval_def, ← tsum_neg]
  refine tsum_congr fun k ↦ by rw [negLaplacian_coeff]; ring

/-- Compatibility of `negLaplacian` with the negative sum of coordinate second derivatives. -/
theorem eval_negLaplacian_eq_neg_sum_iteratedDeriv (a b : Fin d → ℝ) {r : ℝ}
    (hr : (d : ℝ) / 2 < r) (u : PeriodicBoxSobolev (fun i ↦ b i - a i) (r + 2))
    (x : Fin d → ℝ) :
    eval a b (negLaplacian (fun i ↦ b i - a i) r u) x =
      -∑ j : Fin d, iteratedDeriv 2 (fun t : ℝ ↦ eval a b u (Function.update x j t)) (x j) := by
  have hr2 : (d : ℝ) / 2 + (2 : ℕ) < r + 2 := by norm_num; linarith
  rw [eval_negLaplacian_eq_neg_sum_iteratedFDeriv a b hr u x]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    (iteratedDeriv_two_update_eq_iteratedFDeriv_single (contDiff_eval a b hr2 u) x j).symm

/-- Compatibility of `negLaplacian` with Mathlib's Euclidean Laplacian `Δ` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem eval_negLaplacian_eq_neg_laplacian (a b : Fin d → ℝ) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (u : PeriodicBoxSobolev (fun i ↦ b i - a i) (r + 2)) (x : Fin d → ℝ) :
    eval a b (negLaplacian (fun i ↦ b i - a i) r u) x =
      -Δ (eval a b u ∘ EuclideanSpace.equiv (Fin d) ℝ)
        ((EuclideanSpace.equiv (Fin d) ℝ).symm x) := by
  rw [laplacian_comp_euclideanEquiv, eval_negLaplacian_eq_neg_sum_iteratedFDeriv a b hr u x]
  rfl

/-- Evaluation of `ofNegLaplacian u w h` coincides pointwise with `eval a b u`. -/
@[simp] theorem eval_ofNegLaplacian (a b : Fin d → ℝ) {r : ℝ}
    (u w : PeriodicBoxSobolev (fun i ↦ b i - a i) r)
    (h : ∀ k, w.coeff k = (freqSq (fun i ↦ b i - a i) k : ℂ) * u.coeff k) (x : Fin d → ℝ) :
    eval a b (ofNegLaplacian u w h) x = eval a b u x := by
  simp [eval_def]

/-- Classical elliptic regularity: if `u, w ∈ H^r` (`r > d / 2`) satisfy `-Δ u = w` in Fourier
coordinates, then `eval a b u` is globally `C^2` and `-Δ (eval a b u) = eval a b w` everywhere. -/
theorem laplacian_eval_ofNegLaplacian (a b : Fin d → ℝ) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (u w : PeriodicBoxSobolev (fun i ↦ b i - a i) r)
    (h : ∀ k, w.coeff k = (freqSq (fun i ↦ b i - a i) k : ℂ) * u.coeff k) :
    ContDiff ℝ 2 (eval a b u) ∧
      ∀ x : Fin d → ℝ,
        -Δ (eval a b u ∘ EuclideanSpace.equiv (Fin d) ℝ)
          ((EuclideanSpace.equiv (Fin d) ℝ).symm x) = eval a b w x := by
  have hr2 : (d : ℝ) / 2 + (2 : ℕ) < r + 2 := by norm_num; linarith
  let u2 := ofNegLaplacian u w h
  have heq : eval a b u = eval a b u2 := funext fun x ↦ (eval_ofNegLaplacian a b u w h x).symm
  refine ⟨heq ▸ contDiff_eval a b hr2 u2, fun x ↦ ?_⟩
  rw [heq, ← eval_negLaplacian_eq_neg_laplacian a b hr u2 x, negLaplacian_ofNegLaplacian]

end ClassicalLaplacian

/-! ### 4. Smooth Periodic Converse (`C^m_per ↪ H^m_per` and `C^∞_per = ⋂_s H^s_per`) -/

section SmoothConverse

variable {d : ℕ}

private theorem memLp_boxDomain_of_continuous {a b : Fin d → ℝ} (hab : ∀ j, a j < b j)
    {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (boxDomain a b)) := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  let K : Set (Fin d → ℝ) := Set.univ.pi fun j ↦ Set.Icc (a j) (b j)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKne : K.Nonempty := ⟨fun j ↦ (a j + b j) / 2, fun j _ ↦
    ⟨by linarith [(hab j).le], by linarith [(hab j).le]⟩⟩
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hf.norm.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable ‖f x₀‖ ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxDomain a b)] with x hx
  exact hx₀ (fun j _ ↦ Set.Ioo_subset_Icc_self (mem_boxDomain.1 hx j))

private theorem fderiv_single_periodic {a b : Fin d → ℝ} {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) = f x)
    (j : Fin d) (x : Fin d → ℝ) (n : Fin d → ℤ) :
    fderiv ℝ f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) (Pi.single j 1) =
      fderiv ℝ f x (Pi.single j 1) := by
  let shift : Fin d → ℝ := fun i ↦ (n i : ℝ) * (b i - a i)
  have hdiff := (hf.differentiable one_ne_zero (x + shift)).hasFDerivAt
  have hd0 := hdiff.comp x ((hasFDerivAt_id x).add_const shift)
  rw [ContinuousLinearMap.comp_id] at hd0
  have hfun : (f ∘ fun y ↦ id y + shift) = f := funext fun y ↦ hper y n
  rw [hfun] at hd0
  exact DFunLike.congr_fun
    (hd0.fderiv.symm.trans (hf.differentiable one_ne_zero x).hasFDerivAt.fderiv) (Pi.single j 1)

private theorem hasDerivAt_insertNth {n : ℕ} (j : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) τ y) (Pi.single j 1) t := by
  have hfn : (fun τ : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) τ y) =
      fun τ : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) 0 y + τ • Pi.single j 1 := by
    ext τ i
    rcases eq_or_ne i j with rfl | hne
    · simp
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hne
      simp [Fin.succAbove_ne]
  rw [hfn]
  simpa using ((hasDerivAt_id t).smul_const
    (Pi.single (M := fun _ : Fin (n + 1) ↦ ℝ) j (1 : ℝ))).const_add
    (j.insertNth (α := fun _ ↦ ℝ) 0 y)

private theorem intervalIntegral_fderiv_mul_conj_boxChar {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i < b i) {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (m : Fin (n + 1) → ℤ), f (fun i ↦ x i + (m i : ℝ) * (b i - a i)) = f x)
    (j : Fin (n + 1)) (k : Fin (n + 1) → ℤ) (y : Fin n → ℝ) :
    ∫ t in Set.Ioo (a j) (b j),
        fderiv ℝ f (j.insertNth t y) (Pi.single j 1) *
          starRingEnd ℂ (boxChar a b k (j.insertNth t y)) =
      Complex.I * (freq (fun i ↦ b i - a i) k j : ℂ) *
        ∫ t in Set.Ioo (a j) (b j),
          f (j.insertNth t y) * starRingEnd ℂ (boxChar a b k (j.insertNth t y)) := by
  let L : Fin (n + 1) → ℝ := fun i ↦ b i - a i
  let g : ℝ → ℂ := fun t ↦ f (j.insertNth t y)
  let g' : ℝ → ℂ := fun t ↦ fderiv ℝ f (j.insertNth t y) (Pi.single j 1)
  let φ : ℝ → ℂ := fun t ↦ starRingEnd ℂ (boxChar a b k (j.insertNth t y))
  let φ' : ℝ → ℂ := fun t ↦ -(Complex.I * (freq L k j : ℂ)) * φ t
  have hins : Continuous fun t : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) t y :=
    continuous_pi fun i ↦ by
      rcases eq_or_ne i j with rfl | hne
      · simpa using continuous_id'
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hne
        simpa using continuous_const
  have hg : ∀ t ∈ Set.uIcc (a j) (b j), HasDerivAt g (g' t) t := fun t _ ↦
    (hf.differentiable one_ne_zero (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_insertNth j y t)
  have hφ : ∀ t ∈ Set.uIcc (a j) (b j), HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have hbc0 : HasDerivAt (fun τ ↦ boxChar a b k (j.insertNth τ y))
        (fderiv ℝ (boxChar a b k) (j.insertNth t y) (Pi.single j 1)) t :=
      ((contDiff_boxChar a b k).differentiable one_ne_zero
        (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth j y t)
    have hbc : HasDerivAt (fun τ ↦ boxChar a b k (j.insertNth τ y))
        (Complex.I * (freq L k j : ℂ) * boxChar a b k (j.insertNth t y)) t :=
      hbc0.congr_deriv (fderiv_boxChar_single a b k (j.insertNth t y) j)
    have hc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hbc
    refine hc.congr_deriv ?_
    dsimp only [φ, φ']
    change starRingEnd ℂ (Complex.I * (freq L k j : ℂ) * boxChar a b k (j.insertNth t y)) =
      -(Complex.I * (freq L k j : ℂ)) * starRingEnd ℂ (boxChar a b k (j.insertNth t y))
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hcont_g' : Continuous g' :=
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).continuous.comp
      ((hf.continuous_fderiv one_ne_zero).comp hins)
  have hcont_φ' : Continuous φ' :=
    continuous_const.mul (Complex.continuous_conj.comp ((continuous_boxChar a b k).comp hins))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ hg
    (hcont_φ'.intervalIntegrable _ _) (hcont_g'.intervalIntegrable _ _)
  have hshift : j.insertNth (α := fun _ ↦ ℝ) (b j) y =
      fun i ↦ j.insertNth (α := fun _ ↦ ℝ) (a j) y i +
        ((Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) i : ℝ) * (b i - a i) := by
    ext i
    rcases eq_or_ne i j with rfl | hne
    · simp
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hne
      simp [Fin.succAbove_ne]
  have hbd : φ (b j) * g (b j) - φ (a j) * g (a j) = 0 := by
    have hgb : g (b j) = g (a j) := by dsimp [g]; rw [hshift, hper]
    have hφb : φ (b j) = φ (a j) := by dsimp [φ]; rw [hshift, boxChar_periodic hab]
    rw [hgb, hφb, sub_self]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hab j).le,
    ← intervalIntegral.integral_of_le (hab j).le]
  calc
    ∫ t in (a j)..(b j), g' t * φ t = ∫ t in (a j)..(b j), φ t * g' t :=
      intervalIntegral.integral_congr fun t _ ↦ _root_.mul_comm _ _
    _ = -∫ t in (a j)..(b j), φ' t * g t := by rw [hibp, hbd, zero_sub]
    _ = ∫ t in (a j)..(b j), -(φ' t * g t) := (intervalIntegral.integral_neg).symm
    _ = ∫ t in (a j)..(b j), (Complex.I * (freq L k j : ℂ)) * (g t * φ t) :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp only [φ']; ring
    _ = Complex.I * (freq L k j : ℂ) * ∫ t in (a j)..(b j), g t * φ t :=
      intervalIntegral.integral_const_mul _ _

/-- Integration by parts on `boxDomain a b`: for `f` of class `C^1` and periodic on `boxDomain a b`,
`boxFourierCoeff a b (fun x ↦ fderiv ℝ f x (Pi.single j 1)) k =
Complex.I * freq (b - a) k j * boxFourierCoeff a b f k`. -/
theorem boxFourierCoeff_fderiv_single_of_periodic {a b : Fin d → ℝ} (hab : ∀ j, a j < b j)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) = f x)
    (j : Fin d) (k : Fin d → ℤ) :
    boxFourierCoeff a b (fun x ↦ fderiv ℝ f x (Pi.single j 1)) k =
      Complex.I * (freq (fun i ↦ b i - a i) k j : ℂ) * boxFourierCoeff a b f k := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
    have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
    let e : (Fin n → ℝ) × ℝ ≃ᵐ (Fin (n + 1) → ℝ) :=
      MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm
    have hem : MeasurePreserving e (volume.prod volume) volume :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm).comp
        Measure.measurePreserving_swap
    have he_val (y : Fin n → ℝ) (t : ℝ) : e (y, t) = j.insertNth t y := rfl
    have he_pre : e ⁻¹' boxDomain a b =
        boxDomain (a ∘ j.succAbove) (b ∘ j.succAbove) ×ˢ Set.Ioo (a j) (b j) := by
      ext ⟨y, t⟩
      simp only [Set.mem_preimage, he_val, mem_boxDomain, Set.mem_prod, Set.mem_Ioo,
        j.forall_iff_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Function.comp_apply]
      tauto
    have hsplit (g : (Fin (n + 1) → ℝ) → ℂ) (hg : Continuous g) :
        ∫ x in boxDomain a b, g x =
          ∫ y in boxDomain (a ∘ j.succAbove) (b ∘ j.succAbove),
            ∫ t in Set.Ioo (a j) (b j), g (j.insertNth t y) := by
      have hint : IntegrableOn g (boxDomain a b) volume :=
        (memLp_boxDomain_of_continuous hab hg).integrable one_le_two
      have hint_prod : IntegrableOn (fun p ↦ g (e p))
          (boxDomain (a ∘ j.succAbove) (b ∘ j.succAbove) ×ˢ Set.Ioo (a j) (b j))
          (volume.prod volume) := by
        rw [← he_pre]; exact (hem.integrableOn_comp_preimage e.measurableEmbedding).2 hint
      rw [← hem.setIntegral_preimage_emb e.measurableEmbedding g (boxDomain a b), he_pre,
        setIntegral_prod (fun p ↦ g (e p)) hint_prod]
      rfl
    have hcont_df : Continuous fun x ↦ fderiv ℝ f x (Pi.single j 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).continuous.comp
        (hf.continuous_fderiv one_ne_zero)
    rw [boxFourierCoeff_def, boxFourierCoeff_def,
      hsplit (fun x ↦ fderiv ℝ f x (Pi.single j 1) * starRingEnd ℂ (boxChar a b k x))
        (hcont_df.mul (Complex.continuous_conj.comp (continuous_boxChar a b k))),
      hsplit (fun x ↦ f x * starRingEnd ℂ (boxChar a b k x))
        (hf.continuous.mul (Complex.continuous_conj.comp (continuous_boxChar a b k)))]
    have hcongr :
        (∫ y in boxDomain (a ∘ j.succAbove) (b ∘ j.succAbove),
          ∫ t in Set.Ioo (a j) (b j),
            fderiv ℝ f (j.insertNth t y) (Pi.single j 1) *
              starRingEnd ℂ (boxChar a b k (j.insertNth t y))) =
          Complex.I * (freq (fun i ↦ b i - a i) k j : ℂ) *
            ∫ y in boxDomain (a ∘ j.succAbove) (b ∘ j.succAbove),
              ∫ t in Set.Ioo (a j) (b j),
                f (j.insertNth t y) * starRingEnd ℂ (boxChar a b k (j.insertNth t y)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_boxDomain _ _) fun y _ ↦
        intervalIntegral_fderiv_mul_conj_boxChar hab hf hper j k y
    rw [hcongr]; ring

private theorem weight_succ_identity (L : Fin d → ℝ) (m : ℕ) (k : Fin d → ℤ) (c : ℂ) :
    boxVol L * (1 + freqSq L k) ^ ((m + 1 : ℕ) : ℝ) * ‖c‖ ^ 2 =
      boxVol L * (1 + freqSq L k) ^ (m : ℝ) * ‖c‖ ^ 2 +
        ∑ j : Fin d, boxVol L * (1 + freqSq L k) ^ (m : ℝ) *
          ‖Complex.I * (freq L k j : ℂ) * c‖ ^ 2 := by
  have hpow : (1 + freqSq L k) ^ ((m + 1 : ℕ) : ℝ) =
      (1 + freqSq L k) ^ (m : ℝ) * (1 + freqSq L k) := by
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_add (by linarith [freqSq_nonneg L k]), Real.rpow_one]
  have hcj (j : Fin d) : ‖Complex.I * (freq L k j : ℂ) * c‖ ^ 2 = freq L k j ^ 2 * ‖c‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  rw [hpow, freqSq_def]
  simp only [hcj, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Recursive `ℓ²` Sobolev membership of `boxFourierCoeff a b f` for any `ContDiff ℝ m` periodic
function `f`. -/
theorem memℓp_boxFourierCoeff_of_contDiff {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) (m : ℕ)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ m f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) = f x) :
    Memℓp (fun k ↦ normWeight (fun i ↦ b i - a i) m k • boxFourierCoeff a b f k) 2 := by
  let L : Fin d → ℝ := fun i ↦ b i - a i
  induction m generalizing f with
  | zero =>
    have hf_lp := memLp_boxDomain_of_continuous hab hf.continuous
    let u0 : PeriodicBoxSobolev L 0 := (toL2 a b hab).symm (hf_lp.toLp f)
    have hcoeff (k : Fin d → ℤ) : u0.coeff k = boxFourierCoeff a b f k := by
      rw [toL2_symm_coeff, boxFourierCoeff_def, boxFourierCoeff_def]
      congr 1
      exact integral_congr_ae (hf_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    simpa only [Nat.cast_zero, hcoeff] using u0.memℓp
  | succ m ih =>
    have hm : ContDiff ℝ m f := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    have hbase := (memℓp_gen_iff (by norm_num)).1 (ih hm hper)
    have hder (j : Fin d) := (memℓp_gen_iff (by norm_num)).1 <| ih
      ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).contDiff (n := (m : ℕ∞)).comp
        (hf.fderiv_right (m := m) (by exact_mod_cast le_rfl)))
      (fun x n ↦ by
        simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
          fderiv_single_periodic h1 hper j x n)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (normWeight_nonneg _ _ _), mul_pow, normWeight_sq] at hbase hder
    have hsum_der (j : Fin d) : Summable fun k : Fin d → ℤ ↦
        boxVol L * (1 + freqSq L k) ^ (m : ℝ) * ‖Complex.I * (freq L k j : ℂ) *
          boxFourierCoeff a b f k‖ ^ 2 := by
      have hj := hder j
      simp only [Function.comp_def, ContinuousLinearMap.apply_apply,
        boxFourierCoeff_fderiv_single_of_periodic hab h1 hper j] at hj
      exact hj
    rw [memℓp_gen_iff (by norm_num)]
    refine (hbase.add (summable_sum (s := Finset.univ) fun j _ ↦ hsum_der j)).congr fun k ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (normWeight_nonneg _ _ _), mul_pow, normWeight_sq]
    dsimp only [L]
    exact (weight_succ_identity (fun i ↦ b i - a i) m k (boxFourierCoeff a b f k)).symm

/-- Canonical embedding of a `C^m` periodic function into `PeriodicBoxSobolev (b - a) m`. -/
def ofContDiffPeriodic (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (m : ℕ)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ m f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) = f x) :
    PeriodicBoxSobolev (fun j ↦ b j - a j) m where
  coeff := boxFourierCoeff a b f
  memℓp := memℓp_boxFourierCoeff_of_contDiff hab m hf hper

theorem ofContDiffPeriodic_def (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (m : ℕ)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ m f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) = f x) :
    (ofContDiffPeriodic a b hab m hf hper).coeff = boxFourierCoeff a b f := by rfl

@[simp] theorem ofContDiffPeriodic_coeff (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (m : ℕ)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ m f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) = f x)
    (k : Fin d → ℤ) :
    (ofContDiffPeriodic a b hab m hf hper).coeff k = boxFourierCoeff a b f k := by rfl

/-- Exact recursive Sobolev norm identity for `C^{m+1}` periodic functions:
`‖u‖_{H^{m+1}}² = ‖u‖_{H^m}² + ∑ j, ‖∂_j u‖_{H^m}²`. -/
theorem norm_sq_ofContDiffPeriodic_succ (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (m : ℕ)
    {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) = f x) :
    ‖ofContDiffPeriodic a b hab (m + 1) hf hper‖ ^ 2 =
      ‖ofContDiffPeriodic a b hab m (hf.of_le (by exact_mod_cast Nat.le_succ m)) hper‖ ^ 2 +
        ∑ j : Fin d, ‖ofContDiffPeriodic a b hab m
          ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).contDiff (n := (m : ℕ∞)).comp
            (hf.fderiv_right (m := m) (by exact_mod_cast le_rfl)))
          (fun x n ↦ by
            simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
              fderiv_single_periodic
                (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)))
                hper j x n)‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have hu := hasSum_norm_sq (ofContDiffPeriodic a b hab (m + 1) hf hper)
  have hu0 := hasSum_norm_sq
    (ofContDiffPeriodic a b hab m (hf.of_le (by exact_mod_cast Nat.le_succ m)) hper)
  have huj (j : Fin d) := hasSum_norm_sq (ofContDiffPeriodic a b hab m
    ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).contDiff (n := (m : ℕ∞)).comp
      (hf.fderiv_right (m := m) (by exact_mod_cast le_rfl)))
    (fun x n ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        fderiv_single_periodic h1 hper j x n))
  refine hu.unique ((hu0.add (hasSum_sum fun j _ ↦ huj j)).congr_fun fun k ↦ ?_)
  simp only [ofContDiffPeriodic_coeff, Function.comp_def, ContinuousLinearMap.apply_apply,
    boxFourierCoeff_fderiv_single_of_periodic hab h1 hper, ← weight_succ_identity]

/-- Fourier inversion for `C^m` periodic functions in supercritical regularity `(d : ℝ) / 2 < m`:
`eval a b (ofContDiffPeriodic a b hab m hf hper) x = f x` for every `x : ℝᵈ`. -/
theorem eval_ofContDiffPeriodic (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {m : ℕ}
    (hm : (d : ℝ) / 2 < m) {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ m f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) = f x) (x : Fin d → ℝ) :
    eval a b (ofContDiffPeriodic a b hab m hf hper) x = f x := by
  let u := ofContDiffPeriodic a b hab m hf hper
  have hf_lp := memLp_boxDomain_of_continuous hab hf.continuous
  have hL2_eq : toL2 a b hab (inclusion (nonneg_of_div_two_lt hm) u) = hf_lp.toLp f := by
    apply (toL2 a b hab).symm.injective
    ext k
    rw [LinearIsometryEquiv.symm_apply_apply, inclusion_coeff, ofContDiffPeriodic_coeff,
      toL2_symm_coeff, boxFourierCoeff_def, boxFourierCoeff_def]
    congr 1
    exact integral_congr_ae (hf_lp.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  have hae : eval a b u =ᵐ[volume.restrict (boxDomain a b)] f :=
    (toL2_inclusion_ae_eq_eval a b hab hm u).symm.trans (hL2_eq ▸ hf_lp.coeFn_toLp)
  have hopen : ∀ y ∈ boxDomain a b, eval a b u y = f y := by
    intro y hy; by_contra hne
    let U : Set (Fin d → ℝ) := boxDomain a b ∩ {z | eval a b u z ≠ f z}
    have hU_open : IsOpen U := (isOpen_boxDomain a b).inter
      (isOpen_ne_fun (continuous_eval a b hm u) hf.continuous)
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨y, hy, hne⟩
    have hU_zero : volume.restrict (boxDomain a b) U = 0 :=
      measure_mono_null (fun _ hz ↦ hz.2) (ae_iff.mp hae)
    rw [Measure.restrict_apply hU_open.measurableSet,
      Set.inter_eq_left.2 Set.inter_subset_left] at hU_zero
    exact hU_pos.ne' hU_zero
  have hcl : closure (boxDomain a b) = Set.univ.pi fun j ↦ Set.Icc (a j) (b j) := by
    rw [boxDomain_def, closure_pi_set]; simp [closure_Ioo (hab _).ne]
  let n : Fin d → ℤ := fun j ↦ -⌊(x j - a j) / (b j - a j)⌋
  let y : Fin d → ℝ := fun j ↦ x j + (n j : ℝ) * (b j - a j)
  have hy_mem : y ∈ closure (boxDomain a b) := by
    rw [hcl]; intro j _
    have hL : 0 < b j - a j := sub_pos.2 (hab j)
    have hy_eq : y j - a j = (b j - a j) * Int.fract ((x j - a j) / (b j - a j)) := by
      dsimp only [y, n]
      rw [Int.cast_neg, show Int.fract ((x j - a j) / (b j - a j)) =
        (x j - a j) / (b j - a j) - ⌊(x j - a j) / (b j - a j)⌋ from rfl]
      field_simp [hL.ne']; ring
    have h0 := Int.fract_nonneg ((x j - a j) / (b j - a j))
    have h1 := Int.fract_lt_one ((x j - a j) / (b j - a j))
    constructor <;> nlinarith
  have hxy :=
    (isClosed_eq (continuous_eval a b hm u) hf.continuous).closure_subset_iff.2 hopen hy_mem
  change eval a b u y = f y at hxy
  rwa [eval_periodic hab u x n, hper x n] at hxy

/-- Example: `ofContDiffPeriodic` recovers `single (b - a) m k c` from `x ↦ c * boxChar a b k x`. -/
theorem ofContDiffPeriodic_boxChar (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) (m : ℕ)
    (k : Fin d → ℤ) (c : ℂ) :
    ofContDiffPeriodic a b hab m ((contDiff_const (c := c)).mul (contDiff_boxChar a b k))
      (fun x n ↦ by rw [boxChar_periodic hab]) =
      single (fun j ↦ b j - a j) m k c := by
  ext m'
  rw [ofContDiffPeriodic_coeff, boxFourierCoeff_def]
  have hmul :
      ((boxVol (fun i ↦ b i - a i) : ℝ) : ℂ)⁻¹ *
        ∫ x in boxDomain a b, c * boxChar a b k x * starRingEnd ℂ (boxChar a b m' x) =
        c * boxFourierCoeff a b (boxChar a b k) m' := by
    have hfun : (fun x ↦ c * boxChar a b k x * starRingEnd ℂ (boxChar a b m' x)) =
        fun x ↦ c * (boxChar a b k x * starRingEnd ℂ (boxChar a b m' x)) :=
      funext fun x ↦ _root_.mul_assoc _ _ _
    rw [hfun, integral_const_mul, mul_left_comm, ← boxFourierCoeff_def]
  rw [hmul, boxFourierCoeff_boxChar a b hab k m', single_coeff]
  split_ifs <;> simp

/-- **Exact characterization of smooth periodic functions**: `f : ℝᵈ → ℂ` is globally `C^∞` and
periodic with respect to `∏ j, (b j - a j) ℤ` if and only if `f = eval a b u` for an element
`u ∈ PeriodicBoxSobolev (b - a) s` for every `s : ℝ`. -/
theorem contDiff_infty_periodic_iff (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (f : (Fin d → ℝ) → ℂ) :
    (ContDiff ℝ ∞ f ∧
      ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * (b i - a i)) = f x) ↔
      ∀ s : ℝ, ∃ u : PeriodicBoxSobolev (fun j ↦ b j - a j) s, eval a b u = f := by
  constructor
  · rintro ⟨hf, hper⟩ s
    obtain ⟨m, hm⟩ := exists_nat_gt (max s ((d : ℝ) / 2))
    have hms : s ≤ m := (le_max_left _ _).trans hm.le
    have hmd : (d : ℝ) / 2 < m := (le_max_right _ _).trans_lt hm
    refine ⟨inclusion hms (ofContDiffPeriodic a b hab m (hf.of_le (by simp)) hper),
      funext fun x ↦ ?_⟩
    rw [eval_inclusion, eval_ofContDiffPeriodic a b hab hmd (hf.of_le (by simp)) hper x]
  · intro hall
    refine ⟨contDiff_infty_of_forall_eval a b fun m ↦ ?_, fun x n ↦ ?_⟩
    · obtain ⟨u, hu⟩ := hall ((d : ℝ) / 2 + m + 1)
      exact ⟨(d : ℝ) / 2 + m + 1, by linarith, u, hu⟩
    · obtain ⟨u, hu⟩ := hall 0; rw [← hu]; exact eval_periodic hab u x n

end SmoothConverse

/-! ### 5. Space-Time Differentiability and Classical PDE Compatibility -/

section SpaceTimePDE

variable {d : ℕ}

/-- Pointwise time differentiation of `eval a b (u t) x` from `HasDerivAt` in
`PeriodicBoxSobolev (b - a) s` (`s > d / 2`). -/
theorem hasDerivAt_eval_of_hasDerivAt (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {u : ℝ → PeriodicBoxSobolev (fun j ↦ b j - a j) s}
    {u' : PeriodicBoxSobolev (fun j ↦ b j - a j) s} {t : ℝ} (hu : HasDerivAt u u' t)
    (x : Fin d → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ eval a b (u τ) x) (eval a b u' x) t := by
  have h := ((evalCLM a b hs x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', evalCLM_apply] using h

/-- Pointwise one-sided / restricted time differentiation of `eval a b (u t) x` from
`HasDerivWithinAt` in `PeriodicBoxSobolev (b - a) s` (`s > d / 2`). -/
theorem hasDerivWithinAt_eval_of_hasDerivWithinAt (a b : Fin d → ℝ) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {u : ℝ → PeriodicBoxSobolev (fun j ↦ b j - a j) s}
    {u' : PeriodicBoxSobolev (fun j ↦ b j - a j) s} {S : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' S t) (x : Fin d → ℝ) :
    HasDerivWithinAt (fun τ : ℝ ↦ eval a b (u τ) x) (eval a b u' x) S t := by
  have h := ((evalCLM a b hs x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', evalCLM_apply] using h

/-- Time differentiation commutes with spatial Fréchet derivatives of order `j` when
`(d : ℝ) / 2 + j < s`. -/
theorem hasDerivAt_iteratedFDeriv_eval (a b : Fin d → ℝ) {j : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + j < s) {u : ℝ → PeriodicBoxSobolev (fun i ↦ b i - a i) s}
    {u' : PeriodicBoxSobolev (fun i ↦ b i - a i) s} {t : ℝ} (hu : HasDerivAt u u' t)
    (x : Fin d → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ iteratedFDeriv ℝ j (eval a b (u τ)) x)
      (iteratedFDeriv ℝ j (eval a b u') x) t := by
  have h := ((iteratedFDerivEvalCLM a b hs x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    iteratedFDerivEvalCLM_apply] using h

/-- Joint space-time continuity of `(t, x) ↦ iteratedFDeriv ℝ j (eval a b (u t)) x` on `S ×ˢ univ`
for any `ContinuousOn u S` into `PeriodicBoxSobolev (b - a) s` with `(d : ℝ) / 2 + j < s`. -/
theorem continuousOn_iteratedFDeriv_eval (a b : Fin d → ℝ) {j : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + j < s) {u : ℝ → PeriodicBoxSobolev (fun i ↦ b i - a i) s}
    {S : Set ℝ} (hu : ContinuousOn u S) :
    ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ iteratedFDeriv ℝ j (eval a b (u p.1)) p.2)
      (S ×ˢ Set.univ) := by
  have hC_ex : ∃ C : ℝ, 0 < C ∧
      ∀ (w : PeriodicBoxSobolev (fun i ↦ b i - a i) s) (y : Fin d → ℝ),
        ‖iteratedFDeriv ℝ j (eval a b w) y‖ ≤ C * ‖w‖ :=
    ⟨(Real.sqrt d) ^ j * embeddingConst (fun i ↦ b i - a i) (s - j) + 1,
      add_pos_of_nonneg_of_pos
        (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) j) (embeddingConst_nonneg _ _)) one_pos,
      fun w y ↦ (norm_iteratedFDeriv_eval_le a b hs w y).trans
        (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg w))⟩
  obtain ⟨C, hC_pos, hC_bd⟩ := hC_ex
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩ ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousWithinAt_iff.1 (hu t₀ ht₀) (ε / (2 * C))
    (div_pos hε (mul_pos two_pos hC_pos))
  have hx_cont : Continuous fun x ↦ iteratedFDeriv ℝ j (eval a b (u t₀)) x :=
    (contDiff_eval a b hs (u t₀)).continuous_iteratedFDeriv (by exact_mod_cast le_rfl)
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.1 (hx_cont.continuousAt (x := x₀))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨t, x⟩ ⟨htS, _⟩ hp
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hpt : dist t t₀ < δ₁ := hp.1.trans_le (min_le_left _ _)
  have hpx : dist x x₀ < δ₂ := hp.2.trans_le (min_le_right _ _)
  have hsub : iteratedFDeriv ℝ j (eval a b (u t)) x - iteratedFDeriv ℝ j (eval a b (u t₀)) x =
      iteratedFDeriv ℝ j (eval a b (u t - u t₀)) x := by
    rw [← iteratedFDerivEvalCLM_apply a b hs x, ← iteratedFDerivEvalCLM_apply a b hs x,
      ← iteratedFDerivEvalCLM_apply a b hs x, map_sub]
  have h1 : dist (iteratedFDeriv ℝ j (eval a b (u t)) x)
      (iteratedFDeriv ℝ j (eval a b (u t₀)) x) < ε / 2 := by
    rw [dist_eq_norm, hsub]
    calc
      ‖iteratedFDeriv ℝ j (eval a b (u t - u t₀)) x‖ ≤ C * ‖u t - u t₀‖ := hC_bd _ x
      _ < C * (ε / (2 * C)) := by
        rw [← dist_eq_norm]
        exact mul_lt_mul_of_pos_left (hδ₁_bd htS hpt) hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
  calc
    dist (iteratedFDeriv ℝ j (eval a b (u t)) x) (iteratedFDeriv ℝ j (eval a b (u t₀)) x₀)
      ≤ dist (iteratedFDeriv ℝ j (eval a b (u t)) x) (iteratedFDeriv ℝ j (eval a b (u t₀)) x) +
          dist (iteratedFDeriv ℝ j (eval a b (u t₀)) x) (iteratedFDeriv ℝ j (eval a b (u t₀)) x₀) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (hδ₂_bd hpx)
    _ = ε := add_halves ε

/-- Joint space-time Fréchet differentiability of `(t, x) ↦ eval a b (u t) x` from continuity in
`H^s` (`s > d / 2 + 1`) and `HasDerivAt` in `H^r` (`r > d / 2`, `r ≤ s`). -/
theorem hasFDerivAt_uncurry_eval (a b : Fin d → ℝ) {r s : ℝ} (hr : (d : ℝ) / 2 < r)
    (hs : (d : ℝ) / 2 + 1 < s) (hrs : r ≤ s)
    {u : ℝ → PeriodicBoxSobolev (fun j ↦ b j - a j) s}
    {u' : PeriodicBoxSobolev (fun j ↦ b j - a j) r} {t : ℝ}
    (hu_cont : ContinuousAt u t) (hu_der : HasDerivAt (fun τ ↦ inclusion hrs (u τ)) u' t)
    (x : Fin d → ℝ) :
    HasFDerivAt (fun p : ℝ × (Fin d → ℝ) ↦ eval a b (u p.1) p.2)
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (eval a b u' x)).comp
        (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)) +
        (fderiv ℝ (eval a b (u t)) x).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)))
      (t, x) := by
  let L : Fin d → ℝ := fun j ↦ b j - a j
  let D := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (eval a b u' x)).comp
      (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)) +
    (fderiv ℝ (eval a b (u t)) x).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))
  let C₁ : ℝ := Real.sqrt d * embeddingConst L (s - 1)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (Real.sqrt_nonneg _) (embeddingConst_nonneg L _)
  have hs1 : (d : ℝ) / 2 + (1 : ℕ) < s := by simpa using hs
  have ht_deriv : HasDerivAt (fun τ ↦ eval a b (u τ) x) (eval a b u' x) t := by
    simpa only [eval_inclusion] using hasDerivAt_eval_of_hasDerivAt a b hr hu_der x
  have hx_fderiv : HasFDerivAt (eval a b (u t)) (fderiv ℝ (eval a b (u t)) x) x :=
    ((contDiff_eval a b hs1 (u t)).differentiable one_ne_zero x).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hc3 : 0 < c / 3 := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.eventually_nhds_iff.1
    ((Asymptotics.isLittleO_iff.1
      (hasFDerivAt_iff_isLittleO_nhds_zero.1 ht_deriv.hasFDerivAt)) hc3)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.1 hu_cont (c / (3 * (C₁ + 1)))
    (div_pos hc (by positivity))
  obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ := Metric.eventually_nhds_iff.1
    ((Asymptotics.isLittleO_iff.1
      (hasFDerivAt_iff_isLittleO_nhds_zero.1 hx_fderiv)) hc3)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun ⟨τ, h⟩ hnorm ↦ ?_⟩
  simp only [dist_zero_right] at hnorm
  have hτ_norm : ‖τ‖ ≤ ‖(τ, h)‖ := le_max_left _ _
  have hh_norm : ‖h‖ ≤ ‖(τ, h)‖ := le_max_right _ _
  have h1 : ‖eval a b (u (t + τ)) x - eval a b (u t) x - τ • eval a b u' x‖ ≤
      (c / 3) * ‖(τ, h)‖ := by
    have ht1 := hδ₁_spec (by
      rw [dist_zero_right]; exact hτ_norm.trans_lt (hnorm.trans_le (min_le_left _ _)))
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at ht1
    exact ht1.trans (mul_le_mul_of_nonneg_left hτ_norm hc3.le)
  have h2 : ‖eval a b (u (t + τ) - u t) (x + h) - eval a b (u (t + τ) - u t) x‖ ≤
      (c / 3) * ‖(τ, h)‖ := by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (contDiff_eval a b hs1 (u (t + τ) - u t)).differentiable one_ne_zero y)
      (fun y _ ↦ by
        rw [← norm_iteratedFDeriv_one]
        simpa only [pow_one, Nat.cast_one] using
          norm_iteratedFDeriv_eval_le a b hs1 (u (t + τ) - u t) y)
      (Set.mem_univ x) (Set.mem_univ (x + h))
    simp only [add_sub_cancel_left] at hmvt
    have hu_close : ‖u (t + τ) - u t‖ < c / (3 * (C₁ + 1)) := by
      simpa only [dist_eq_norm, add_sub_cancel_left] using hδ₂_spec (by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hτ_norm.trans_lt (hnorm.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    calc
      ‖eval a b (u (t + τ) - u t) (x + h) - eval a b (u (t + τ) - u t) x‖
        ≤ C₁ * ‖u (t + τ) - u t‖ * ‖h‖ := hmvt
      _ ≤ (C₁ + 1) * (c / (3 * (C₁ + 1))) * ‖(τ, h)‖ := by
        refine mul_le_mul ((mul_le_mul_of_nonneg_left hu_close.le hC₁_nn).trans ?_) hh_norm
          (norm_nonneg h) (by positivity)
        gcongr; linarith
      _ = (c / 3) * ‖(τ, h)‖ := by field_simp [show C₁ + 1 ≠ 0 by linarith]
  have h3 : ‖eval a b (u t) (x + h) - eval a b (u t) x - fderiv ℝ (eval a b (u t)) x h‖ ≤
      (c / 3) * ‖(τ, h)‖ :=
    (hδ₃_spec (by
      rw [dist_zero_right]
      exact hh_norm.trans_lt (hnorm.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).trans
      (mul_le_mul_of_nonneg_left hh_norm hc3.le)
  have hsplit : eval a b (u (t + τ)) (x + h) - eval a b (u t) x - D (τ, h) =
      (eval a b (u (t + τ)) x - eval a b (u t) x - τ • eval a b u' x) +
        (eval a b (u (t + τ) - u t) (x + h) - eval a b (u (t + τ) - u t) x) +
        (eval a b (u t) (x + h) - eval a b (u t) x - fderiv ℝ (eval a b (u t)) x h) := by
    have hhs0 : (d : ℝ) / 2 < s := by linarith
    rw [eval_sub a b hhs0 (u (t + τ)) (u t) (x + h), eval_sub a b hhs0 (u (t + τ)) (u t) x]
    simp only [D, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    ring
  calc
    ‖eval a b (u (t + τ)) (x + h) - eval a b (u t) x - D (τ, h)‖
      ≤ ‖eval a b (u (t + τ)) x - eval a b (u t) x - τ • eval a b u' x‖ +
          ‖eval a b (u (t + τ) - u t) (x + h) - eval a b (u (t + τ) - u t) x‖ +
          ‖eval a b (u t) (x + h) - eval a b (u t) x - fderiv ℝ (eval a b (u t)) x h‖ := by
        rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (c / 3) * ‖(τ, h)‖ + (c / 3) * ‖(τ, h)‖ + (c / 3) * ‖(τ, h)‖ :=
      add_le_add (add_le_add h1 h2) h3
    _ = c * ‖(τ, h)‖ := by ring

/-- Joint `ContDiff ℝ 1` space-time regularity of `(t, x) ↦ eval a b (u t) x` when `u` is
continuous in `H^s` (`s > d / 2 + 1`) and `inclusion hrs ∘ u` is `C^1` in `H^r` (`r > d / 2`). -/
theorem contDiff_one_uncurry_eval (a b : Fin d → ℝ) {r s : ℝ} (hr : (d : ℝ) / 2 < r)
    (hs : (d : ℝ) / 2 + 1 < s) (hrs : r ≤ s)
    {u : ℝ → PeriodicBoxSobolev (fun j ↦ b j - a j) s}
    {u' : ℝ → PeriodicBoxSobolev (fun j ↦ b j - a j) r}
    (hu_cont : Continuous u) (hu'_cont : Continuous u')
    (hu_der : ∀ t, HasDerivAt (fun τ ↦ inclusion hrs (u τ)) (u' t) t) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ eval a b (u p.1) p.2) := by
  let D : ℝ × (Fin d → ℝ) → (ℝ × (Fin d → ℝ)) →L[ℝ] ℂ := fun p ↦
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (eval a b (u' p.1) p.2)).comp
      (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)) +
      (fderiv ℝ (eval a b (u p.1)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))
  have hfd : ∀ p : ℝ × (Fin d → ℝ),
      HasFDerivAt (fun q : ℝ × (Fin d → ℝ) ↦ eval a b (u q.1) q.2) (D p) p :=
    fun p ↦ hasFDerivAt_uncurry_eval a b hr hs hrs hu_cont.continuousAt (hu_der p.1) p.2
  refine contDiff_one_iff_fderiv.2 ⟨fun p ↦ (hfd p).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun q : ℝ × (Fin d → ℝ) ↦ eval a b (u q.1) q.2) = D from
    funext fun p ↦ (hfd p).fderiv]
  have h1 : Continuous fun p : ℝ × (Fin d → ℝ) ↦
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (eval a b (u' p.1) p.2)).comp
        (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)) := by
    have hc := continuousOn_iteratedFDeriv_eval a b (j := 0) (by simpa using hr)
      (hu'_cont.continuousOn (s := Set.univ))
    rw [Set.univ_prod_univ, continuousOn_univ] at hc
    have heval : Continuous fun p : ℝ × (Fin d → ℝ) ↦ eval a b (u' p.1) p.2 := by
      have hev : (fun p : ℝ × (Fin d → ℝ) ↦ eval a b (u' p.1) p.2) =
          fun p ↦ (iteratedFDeriv ℝ 0 (eval a b (u' p.1)) p.2) Fin.elim0 := by ext p; simp
      rw [hev]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ (Fin d → ℝ)) ℂ
        Fin.elim0).continuous.comp hc
    exact (((ContinuousLinearMap.compL ℝ (ℝ × (Fin d → ℝ)) ℝ ℂ).flip
      (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ))).continuous.comp
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℂ
        (ContinuousLinearMap.id ℝ ℝ)).continuous).comp heval
  have h2 : Continuous fun p : ℝ × (Fin d → ℝ) ↦
      (fderiv ℝ (eval a b (u p.1)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)) := by
    have hc := continuousOn_iteratedFDeriv_eval a b (j := 1) (by simpa using hs)
      (hu_cont.continuousOn (s := Set.univ))
    rw [Set.univ_prod_univ, continuousOn_univ] at hc
    have hfd_cont : Continuous fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ (eval a b (u p.1)) p.2 := by
      have heq : (fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ (eval a b (u p.1)) p.2) =
          fun p ↦ (continuousMultilinearCurryFin1 ℝ (Fin d → ℝ) ℂ)
            (iteratedFDeriv ℝ 1 (eval a b (u p.1)) p.2) := by
        ext p v; simp [iteratedFDeriv_one_apply]
      rw [heq]; exact (continuousMultilinearCurryFin1 ℝ (Fin d → ℝ) ℂ).continuous.comp hc
    exact ((ContinuousLinearMap.compL ℝ (ℝ × (Fin d → ℝ)) (Fin d → ℝ) ℂ).flip
      (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))).continuous.comp hfd_cont
  exact h1.add h2

/-- Pointwise time differentiation of the free Schrödinger flow
`eval a b (schrodinger L (r + 2) t u₀) x` for `r > d / 2`. -/
theorem hasDerivAt_eval_schrodinger (a b : Fin d → ℝ) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (u₀ : PeriodicBoxSobolev (fun j ↦ b j - a j) (r + 2)) (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ eval a b (schrodinger (fun j ↦ b j - a j) (r + 2) τ u₀) x)
      (eval a b (-Complex.I • negLaplacian (fun j ↦ b j - a j) r
        (schrodinger (fun j ↦ b j - a j) (r + 2) t u₀)) x) t := by
  simpa only [eval_inclusion] using
    hasDerivAt_eval_of_hasDerivAt a b hr (hasDerivAt_inclusion_schrodinger t u₀) x

/-- Classical pointwise free Schrödinger equation: for `r > d / 2` and `u₀ ∈ H^{r + 2}`,
`ψ(t, x) = eval a b (e^{itΔ} u₀) x` satisfies `i ∂_t ψ + Δ ψ = 0` everywhere. -/
theorem schrodinger_classical_pde (a b : Fin d → ℝ) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (u₀ : PeriodicBoxSobolev (fun j ↦ b j - a j) (r + 2)) (t : ℝ) (x : Fin d → ℝ) :
    Complex.I * deriv (fun τ : ℝ ↦ eval a b (schrodinger (fun j ↦ b j - a j) (r + 2) τ u₀) x) t +
      Δ (eval a b (schrodinger (fun j ↦ b j - a j) (r + 2) t u₀) ∘
        EuclideanSpace.equiv (Fin d) ℝ) ((EuclideanSpace.equiv (Fin d) ℝ).symm x) = 0 := by
  rw [(hasDerivAt_eval_schrodinger a b hr u₀ t x).deriv, eval_smul,
    eval_negLaplacian_eq_neg_laplacian a b hr]
  ring_nf; rw [Complex.I_sq]; ring

/-- Joint `ContDiff ℝ 1` space-time regularity of the free Schrödinger evolution
`(t, x) ↦ eval a b (schrodinger (b - a) (r + 2) t u₀) x` when `r > d / 2`. -/
theorem contDiff_one_uncurry_eval_schrodinger (a b : Fin d → ℝ) {r : ℝ} (hr : (d : ℝ) / 2 < r)
    (u₀ : PeriodicBoxSobolev (fun j ↦ b j - a j) (r + 2)) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦
      eval a b (schrodinger (fun j ↦ b j - a j) (r + 2) p.1 u₀) p.2) := by
  let L : Fin d → ℝ := fun j ↦ b j - a j
  have hu_cont : Continuous fun t : ℝ ↦ schrodinger L (r + 2) t u₀ :=
    continuous_schrodinger_apply u₀
  have hu'_cont :
      Continuous fun t : ℝ ↦ -Complex.I • negLaplacian L r (schrodinger L (r + 2) t u₀) :=
    (continuous_const (y := (-Complex.I : ℂ))).fun_smul
      ((negLaplacian L r).continuous.comp hu_cont)
  exact contDiff_one_uncurry_eval a b hr (by linarith) (by linarith) hu_cont hu'_cont
    fun t ↦ hasDerivAt_inclusion_schrodinger t u₀

/-- Classical pointwise PDE compatibility for an abstract Sobolev evolution curve on `[0, T]`:
if `u : ℝ → H^{r + 2}` (`r > d / 2`) satisfies `i u'(t) = -Δ u(t) + f(t)` in `H^r` along
`[0, T]` (`T > 0`), then `eval a b (u t)` is `C^2` in space, `HasDerivWithinAt` in time, and solves
`i ∂_t (eval a b (u t) x) = -Δ (eval a b (u t)) x + eval a b (f t) x` pointwise on `[0, T] × ℝᵈ`. -/
theorem classical_pde_of_hasDerivWithinAt (a b : Fin d → ℝ) {r T : ℝ} (hr : (d : ℝ) / 2 < r)
    (hT : 0 < T) {u : ℝ → PeriodicBoxSobolev (fun j ↦ b j - a j) (r + 2)}
    {u' f : ℝ → PeriodicBoxSobolev (fun j ↦ b j - a j) r}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ inclusion (by linarith : r ≤ r + 2) (u τ)) (u' t)
        (Set.Icc 0 T) t)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Complex.I • u' t = negLaplacian (fun j ↦ b j - a j) r (u t) + f t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) :
    HasDerivWithinAt (fun τ : ℝ ↦ eval a b (u τ) x) (eval a b (u' t) x) (Set.Icc 0 T) t ∧
      ContDiff ℝ 2 (eval a b (u t)) ∧
      Complex.I * derivWithin (fun τ : ℝ ↦ eval a b (u τ) x) (Set.Icc 0 T) t =
        -Δ (eval a b (u t) ∘ EuclideanSpace.equiv (Fin d) ℝ)
          ((EuclideanSpace.equiv (Fin d) ℝ).symm x) + eval a b (f t) x := by
  have hr2 : (d : ℝ) / 2 + (2 : ℕ) < r + 2 := by norm_num; linarith
  have hdt : HasDerivWithinAt (fun τ : ℝ ↦ eval a b (u τ) x) (eval a b (u' t) x)
      (Set.Icc 0 T) t := by
    simpa only [eval_inclusion] using
      hasDerivWithinAt_eval_of_hasDerivWithinAt a b hr (hderiv t ht) x
  refine ⟨hdt, contDiff_eval a b hr2 (u t), ?_⟩
  rw [hdt.derivWithin ((uniqueDiffOn_Icc hT) t ht), ← eval_smul, heq t ht, eval_add a b hr,
    eval_negLaplacian_eq_neg_laplacian a b hr (u t) x]

/-- Classical inhomogeneous Schrödinger PDE for `C^1` forcing `g` in `H^r` (`r > d / 2`):
`w(t, x) = eval a b (duhamel (b - a) r g t) x` is `C^2` in space, `C^1` in time on `[0, T]`, and
solves `∂_t w(t, x) = i Δ w(t, x) + eval a b (g t) x` (equivalently
`i ∂_t w(t, x) = -Δ w(t, x) + i * eval a b (g t) x`) pointwise on `[0, T] × ℝᵈ`. -/
theorem duhamel_classical_pde (a b : Fin d → ℝ) {r T : ℝ} (hr : (d : ℝ) / 2 < r) (hT : 0 < T)
    {g g' : ℝ → PeriodicBoxSobolev (fun j ↦ b j - a j) r}
    (hg' : ContinuousOn g' (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt g (g' t) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) :
    HasDerivWithinAt (fun τ : ℝ ↦ eval a b (duhamel (fun j ↦ b j - a j) r g τ) x)
      (eval a b (schrodinger (fun j ↦ b j - a j) r t (g 0) +
        duhamel (fun j ↦ b j - a j) r g' t) x) (Set.Icc 0 T) t ∧
      ContDiff ℝ 2 (eval a b (duhamel (fun j ↦ b j - a j) r g t)) ∧
      derivWithin (fun τ : ℝ ↦ eval a b (duhamel (fun j ↦ b j - a j) r g τ) x)
          (Set.Icc 0 T) t =
        Complex.I * Δ (eval a b (duhamel (fun j ↦ b j - a j) r g t) ∘
            EuclideanSpace.equiv (Fin d) ℝ)
          ((EuclideanSpace.equiv (Fin d) ℝ).symm x) + eval a b (g t) x := by
  let L : Fin d → ℝ := fun j ↦ b j - a j
  let rhs : PeriodicBoxSobolev L r := schrodinger L r t (g 0) + duhamel L r g' t
  let v : PeriodicBoxSobolev L (r + 2) :=
    ofNegLaplacian (duhamel L r g t) (Complex.I • (rhs - g t))
      (fun k ↦ (freqSq_mul_duhamel_coeff hT.le hg' hderiv ht k).symm)
  have hdt : HasDerivWithinAt (fun τ ↦ eval a b (duhamel L r g τ) x) (eval a b rhs x)
      (Set.Icc 0 T) t :=
    hasDerivWithinAt_eval_of_hasDerivWithinAt a b hr
      (hasDerivWithinAt_duhamel hT.le hg' hderiv ht) x
  have hr2 : (d : ℝ) / 2 + (2 : ℕ) < r + 2 := by norm_num; linarith
  have heq_fn : eval a b (duhamel L r g t) = eval a b v :=
    funext fun y ↦ (eval_ofNegLaplacian a b _ _ _ y).symm
  have hlap :
      eval a b (Complex.I • (rhs - g t)) x =
        -Δ (eval a b (duhamel L r g t) ∘ EuclideanSpace.equiv (Fin d) ℝ)
          ((EuclideanSpace.equiv (Fin d) ℝ).symm x) := by
    rw [heq_fn, ← eval_negLaplacian_eq_neg_laplacian a b hr v x, negLaplacian_ofNegLaplacian]
  refine ⟨hdt, heq_fn ▸ contDiff_eval a b hr2 v, ?_⟩
  rw [hdt.derivWithin ((uniqueDiffOn_Icc hT) t ht)]
  have hmul : Complex.I * (eval a b rhs x - eval a b (g t) x) =
      -Δ (eval a b (duhamel L r g t) ∘ EuclideanSpace.equiv (Fin d) ℝ)
        ((EuclideanSpace.equiv (Fin d) ℝ).symm x) := by
    rw [← hlap, eval_smul, eval_sub a b hr]
  have hmul' := congrArg (-Complex.I * ·) hmul
  calc
    eval a b rhs x = (eval a b rhs x - eval a b (g t) x) + eval a b (g t) x := by ring
    _ = -Complex.I * (Complex.I * (eval a b rhs x - eval a b (g t) x)) + eval a b (g t) x := by
      ring_nf; rw [Complex.I_sq]; ring
    _ = Complex.I * Δ (eval a b (duhamel L r g t) ∘ EuclideanSpace.equiv (Fin d) ℝ)
          ((EuclideanSpace.equiv (Fin d) ℝ).symm x) + eval a b (g t) x := by
      rw [hmul']; ring

end SpaceTimePDE

end PeriodicBox
