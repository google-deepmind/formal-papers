module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeResolvent
public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Edge Spectral Counting Observable and Leave-One-Out Derivatives

Deterministic smooth edge-counting machinery for Lindeberg Green-function comparison at the
spectral edge, built on the canonical `smoothedCount` and `smoothEdgeCutoff` carriers from
`PaperLib.Probability.RandomMatrixUniversality.EdgeResolvent`:

* `gueEdgeCut`: `smoothEdgeCutoff (1 / 3) (2 / 3)` equal to `1` on `(-∞, 1/3]` and `0` on
  `[2/3, ∞)`, with uniformly bounded derivatives of all orders.
* `eigenvalues₀_zero_le_iff`, `edgeCutoff_smoothedCount_eq_one`, `edgeCutoff_smoothedCount_eq_zero`:
  sandwich bounds connecting `gueEdgeCut (smoothedCount A E₁ E₂ η)` to `λ_max(A)`.
* Exact leave-one-out difference identity `smoothedCount A - smoothedCount A⁽ⁱ⁾`, explicit
  `2 × 2` traces for elementary Hermitian perturbations, and Woodbury uniform bounds along rank-2
  perturbations.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped ContDiff Matrix Topology

namespace ProbabilityTheory

/-! ### Smooth `[0, 1]` cutoff function on `[1/3, 2/3]` -/

/-- Smooth nonincreasing cutoff equal to `1` on `(-∞, 1/3]` and `0` on `[2/3, ∞)`. -/
def gueEdgeCut (x : ℝ) : ℝ := smoothEdgeCutoff (1 / 3) (2 / 3) x

/-- Definitional expansion of `ProbabilityTheory.gueEdgeCut`. -/
theorem edgeCutoff_def (x : ℝ) : gueEdgeCut x = Real.smoothTransition (2 - 3 * x) := by
  rw [gueEdgeCut, smoothEdgeCutoff_def]
  ring_nf

/-- `gueEdgeCut` is `C^∞` on `ℝ`. -/
theorem contDiff_gueEdgeCut : ContDiff ℝ ∞ gueEdgeCut :=
  contDiff_smoothEdgeCutoff (1 / 3) (2 / 3)

/-- `gueEdgeCut` takes values in `[0, 1]`. -/
theorem edgeCutoff_mem_Icc (x : ℝ) : gueEdgeCut x ∈ Set.Icc (0 : ℝ) 1 :=
  smoothEdgeCutoff_mem_Icc (1 / 3) (2 / 3) x

/-- `gueEdgeCut x = 1` whenever `x ≤ 1 / 3`. -/
theorem edgeCutoff_eq_one {x : ℝ} (hx : x ≤ 1 / 3) : gueEdgeCut x = 1 :=
  smoothEdgeCutoff_eq_one (by norm_num) hx

/-- `gueEdgeCut x = 0` whenever `2 / 3 ≤ x`. -/
theorem edgeCutoff_eq_zero {x : ℝ} (hx : 2 / 3 ≤ x) : gueEdgeCut x = 0 :=
  smoothEdgeCutoff_eq_zero (by norm_num) hx

/-- `gueEdgeCut` is antitone on `ℝ`. -/
theorem antitone_gueEdgeCut : Antitone gueEdgeCut :=
  antitone_smoothEdgeCutoff (by norm_num)

/-- For every order `k ≥ 1`, `iteratedDeriv k gueEdgeCut` vanishes outside `[1/3, 2/3]`. -/
theorem iteratedDeriv_edgeCutoff_eq_zero_of_notMem {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∉ Set.Icc (1 / 3 : ℝ) (2 / 3)) : iteratedDeriv k gueEdgeCut x = 0 :=
  iteratedDeriv_smoothEdgeCutoff_eq_zero_of_notMem (by norm_num) hk hx

/-- Every derivative of `gueEdgeCut` is uniformly bounded on `ℝ`. -/
theorem exists_bound_iterDeriv_gueEdgeCut (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv k gueEdgeCut x| ≤ C :=
  exists_bound_iteratedDeriv_smoothEdgeCutoff (by norm_num) k

/-- Relation between `eigenvalues₀ ⟨0, _⟩` (largest eigenvalue) and `∀ k, eigenvalues k ≤ c`. -/
theorem eigenvalues₀_zero_le_iff {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (c : ℝ) :
    hA.eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ c ↔ ∀ k : Fin N, hA.eigenvalues k ≤ c := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  constructor
  · intro h k
    have hle : hA.eigenvalues₀ (e.symm k) ≤ hA.eigenvalues₀ ⟨0, by simpa using hN⟩ :=
      hA.eigenvalues₀_antitone (Nat.zero_le _)
    simpa [Matrix.IsHermitian.eigenvalues, e] using hle.trans h
  · intro h
    simpa [Matrix.IsHermitian.eigenvalues, e] using h (e ⟨0, by simpa using hN⟩)

/-- Sandwich lower bound: if `λ_max(A) ≤ E₁ - l` and the Poisson-tail quantity is `≤ 1/3`,
then `gueEdgeCut (smoothedCount A E₁ E₂ η) = 1`. -/
theorem edgeCutoff_smoothedCount_eq_one {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l w : ℝ}
    (hE : E₁ ≤ E₂) (hη : 0 < η) (hl : 0 < l) (hlw : l ≤ w)
    (hmax : hA.eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₁ - l)
    (htail : (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
      ((A - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹.trace).im ≤ 1 / 3) :
    gueEdgeCut (smoothedCount A E₁ E₂ η) = 1 := by
  refine edgeCutoff_eq_one ?_
  exact (smoothedCount_le_of_all_le hA hE hη hl hlw
    ((eigenvalues₀_zero_le_iff hN hA (E₁ - l)).mp hmax)).trans htail

/-- Sandwich upper bound: if `E₁ + l ≤ λ_max(A) ≤ E₂ - l` and `(2 / π) * (η / l) ≤ 1/3`,
then `gueEdgeCut (smoothedCount A E₁ E₂ η) = 0`. -/
theorem edgeCutoff_smoothedCount_eq_zero {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l : ℝ}
    (hη : 0 < η) (hl : 0 < l)
    (hlow : E₁ + l ≤ hA.eigenvalues₀ ⟨0, by simpa using hN⟩)
    (hhigh : hA.eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₂ - l)
    (hscale : (2 / Real.pi) * (η / l) ≤ 1 / 3) :
    gueEdgeCut (smoothedCount A E₁ E₂ η) = 0 := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hmem : ∃ k : Fin N, E₁ + l ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ E₂ - l :=
    ⟨e ⟨0, by simpa using hN⟩, by simpa [Matrix.IsHermitian.eigenvalues, e] using ⟨hlow, hhigh⟩⟩
  refine edgeCutoff_eq_zero ?_
  have hge := smoothedCount_ge_of_mem_Icc hA hη hl hmem
  linarith

/-! ### Exact leave-one-out identity for `smoothedCount` -/

private lemma resolvent_real_eq_perturbed {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) (η x : ℝ) :
    (B - ((x : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ))⁻¹ =
      Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) x := by
  rw [Matrix.perturbedResolvent_def]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.real_smul]; ring
  · simp [hij]

section MatrixCalculus

open scoped Matrix.Norms.L2Operator

/-- The real normed algebra structure on complex square matrices induced by the `L^2` operator norm.
-/
local instance instNormedAlgebraRealMatrixComplex (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

private lemma hasDerivAt_resolvent_real {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (B - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹)
      ((B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ * (B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) t)
      (-(Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) x * (-1) *
        Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) x)) x :=
    Matrix.hasDerivAt_perturbedResolvent hB Matrix.isHermitian_one.neg (by simp [hη]) x
  have heq : (fun t : ℝ ↦ (B - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹) =
      fun t : ℝ ↦ Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) t :=
    funext fun t ↦ resolvent_real_eq_perturbed B η t
  rw [heq, resolvent_real_eq_perturbed B η x]
  simpa using h0

private lemma continuous_im_trace_resolvent_real {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun x : ℝ ↦ ((B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im) := by
  have h1 := (Matrix.contDiff_perturbedResolvent hB Matrix.isHermitian_one.neg
    (z := (η : ℂ) * I) (by simp [hη])).continuous
  have h2 : (fun x : ℝ ↦ ((B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im) =
      fun x : ℝ ↦ (Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) x).trace.im :=
    funext fun x ↦ by rw [resolvent_real_eq_perturbed]
  rw [h2]
  exact Complex.continuous_im.comp
    ((Matrix.traceLinearMap m ℂ ℂ).toContinuousLinearMap.continuous.comp h1)

private lemma hasDerivAt_neg_inv_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {η : ℝ} (hη : η ≠ 0) (i : n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -((A - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i)⁻¹)
      (1 + star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
        ((((A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) -
            ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
          ((A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) -
            ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) *ᵥ
          fun a : {a // a ≠ i} ↦ A a i)) x := by
  let M : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := A.submatrix Subtype.val Subtype.val
  let v : {a // a ≠ i} → ℂ := fun a ↦ A a i
  have hM : M.IsHermitian := hA.submatrix Subtype.val
  have hfun : (fun t : ℝ ↦ -((A - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i)⁻¹) =
      fun t : ℝ ↦ ((t : ℂ) + (η : ℂ) * I) - A i i +
        star v ⬝ᵥ ((M - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ *ᵥ v) := by
    funext t
    have hz : RCLike.im ((t : ℂ) + (η : ℂ) * I) ≠ 0 := by simp [hη]
    rw [hA.inv_inv_sub_smul_one_apply_self hz i, Matrix.minorResolvent_def]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) + (η : ℂ) * I) - A i i) (1 : ℂ) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((η : ℂ) * I)).sub_const (A i i)
  have hres := hasDerivAt_resolvent_real hM hη x
  let L : Matrix {a // a ≠ i} {a // a ≠ i} ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun X ↦ star v ⬝ᵥ (X *ᵥ v)
      map_add' := fun X Y ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r X ↦ by
        simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
  have hquad : HasDerivAt (fun t : ℝ ↦ star v ⬝ᵥ ((M - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ *ᵥ v))
      (star v ⬝ᵥ (((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
        (M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) *ᵥ v)) x :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hres
  exact hlin.add hquad

private lemma hasDerivAt_arctan_div_of_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (him : 0 < (f x).im) :
    HasDerivAt (fun t ↦ Real.arctan ((f t).re / (f t).im)) (-(f' / f x).im) x := by
  have hre : HasDerivAt (fun t ↦ (f t).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have himd : HasDerivAt (fun t ↦ (f t).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hdiv : HasDerivAt (fun t ↦ (f t).re / (f t).im)
      ((f'.re * (f x).im - (f x).re * f'.im) / (f x).im ^ 2) x := hre.div himd him.ne'
  have hcomp := (Real.hasDerivAt_arctan ((f x).re / (f x).im)).comp x hdiv
  have hns_pos : 0 < (f x).re ^ 2 + (f x).im ^ 2 := by nlinarith [sq_nonneg (f x).re]
  have hval : 1 / (1 + ((f x).re / (f x).im) ^ 2) *
      ((f'.re * (f x).im - (f x).re * f'.im) / (f x).im ^ 2) = -(f' / f x).im := by
    rw [Complex.div_im, Complex.normSq_apply]
    field_simp [him.ne', hns_pos.ne']
    ring
  simpa only [Function.comp_def, hval] using hcomp

private lemma neg_inv_re_div_im (g : ℂ) (hg : g.im ≠ 0) :
    (-g⁻¹).re / (-g⁻¹).im = -(g.re / g.im) := by
  have hns : Complex.normSq g ≠ 0 := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg g.re, sq_pos_of_ne_zero hg]
  rw [Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im]
  field_simp [hg, hns]

/-- Exact Cauchy-interlacing leave-one-out formula for `smoothedCount`:
`smoothedCount A E₁ E₂ η - smoothedCount A⁽ⁱ⁾ E₁ E₂ η` equals the normalized change in
`arctan (-G_{ii}(x + i η).re / G_{ii}(x + i η).im)` from `E₁` to `E₂`. -/
theorem smoothedCount_sub_minor_eq_arctan {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (i : n) :
    smoothedCount A E₁ E₂ η -
        smoothedCount (A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ)
          E₁ E₂ η =
      (Real.pi)⁻¹ *
        (Real.arctan (-((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
            ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im) -
          Real.arctan (-((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
            ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)) := by
  let M : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := A.submatrix Subtype.val Subtype.val
  have hM : M.IsHermitian := hA.submatrix Subtype.val
  rw [smoothedCount_def, smoothedCount_def, ← mul_sub]
  congr 1
  have hcontA := continuous_im_trace_resolvent_real hA hη.ne'
  have hcontM := continuous_im_trace_resolvent_real hM hη.ne'
  rw [← intervalIntegral.integral_sub (hcontA.intervalIntegrable E₁ E₂)
    (hcontM.intervalIntegrable E₁ E₂)]
  let f : ℝ → ℂ := fun x ↦ -((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i)⁻¹
  have hf_im (x : ℝ) : 0 < (f x).im := by
    have h1 := hA.im_neg_inv_inv_sub_smul_one_apply_self (z := (x : ℂ) + (η : ℂ) * I)
      (by simp [hη.ne']) i
    change 0 < (-((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i)⁻¹).im
    rw [h1]
    have hsum : 0 ≤ ∑ j : {a // a ≠ i},
        ‖((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *ᵥ fun a : {a // a ≠ i} ↦ A a i) j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add]
    nlinarith
  have hderiv (x : ℝ) : HasDerivAt (fun t ↦ Real.arctan ((f t).re / (f t).im))
      (((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im -
        ((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im) x := by
    have hfd := hasDerivAt_neg_inv_diag hA hη.ne' i x
    have ha := hasDerivAt_arctan_div_of_complex hfd (hf_im x)
    have htr := hA.trace_inv_sub_smul_one_sub_minor (z := (x : ℂ) + (η : ℂ) * I)
      (by simp [hη.ne']) i
    have hquot :
        -((1 + star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
            (((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
              (M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) *ᵥ
              fun a : {a // a ≠ i} ↦ A a i)) / f x) =
        (A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace - (M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace := by
      rw [htr]
      dsimp only [f]
      rw [div_neg, neg_neg, div_inv_eq_mul, mul_comm]
    have him_eq : -((1 + star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
        (((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
          (M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) *ᵥ
          fun a : {a // a ≠ i} ↦ A a i)) / f x).im =
        ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im -
          ((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im := by
      rw [← Complex.neg_im, hquot, Complex.sub_im]
    rwa [him_eq] at ha
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hderiv x) ((hcontA.sub hcontM).intervalIntegrable E₁ E₂)
  rw [hftc]
  have hre_div (x : ℝ) :
      (f x).re / (f x).im =
        -((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
          ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im := by
    have him := hA.im_inv_sub_smul_one_apply_self_pos (z := (x : ℂ) + (η : ℂ) * I)
      (by simpa using hη) i
    exact (neg_inv_re_div_im ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i) him.ne').trans
      (neg_div _ _).symm
  rw [hre_div E₂, hre_div E₁]

/-- Universal rank-one interlacing bound: `|smoothedCount A - smoothedCount A⁽ⁱ⁾| ≤ 1`. -/
theorem abs_smoothedCount_sub_minor_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (i : n) :
    |smoothedCount A E₁ E₂ η -
        smoothedCount (A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ)
          E₁ E₂ η| ≤ 1 := by
  rw [smoothedCount_sub_minor_eq_arctan hA E₁ E₂ hη i, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have h1 := Real.arctan_lt_pi_div_two (-((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
    ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)
  have h2 := Real.neg_pi_div_two_lt_arctan (-((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
    ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)
  have h3 := Real.arctan_lt_pi_div_two (-((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
    ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)
  have h4 := Real.neg_pi_div_two_lt_arctan (-((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
    ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)
  have habs : |Real.arctan (-((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
      ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im) -
    Real.arctan (-((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
      ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)| ≤ Real.pi := by
    rw [abs_le]; constructor <;> linarith
  calc (Real.pi)⁻¹ * _ ≤ (Real.pi)⁻¹ * Real.pi :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr Real.pi_pos.le)
    _ = 1 := inv_mul_cancel₀ Real.pi_pos.ne'

/-- Sharp edge leave-one-out bound: when `Re G_{ii}(E₁ + i η) ≤ -1/2` and
`Re G_{ii}(E₂ + i η) ≤ -1/2`, the leave-one-out difference is bounded by
`(2 / π) * (Im G_{ii}(E₁ + i η) + Im G_{ii}(E₂ + i η))`. -/
theorem abs_smoothedCount_sub_minor_le_of_re_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (i : n)
    (hre₁ : ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re ≤ -(1 / 2))
    (hre₂ : ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re ≤ -(1 / 2)) :
    |smoothedCount A E₁ E₂ η -
        smoothedCount (A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ)
          E₁ E₂ η| ≤
      (2 / Real.pi) * (((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im +
        ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im) := by
  rw [smoothedCount_sub_minor_eq_arctan hA E₁ E₂ hη i, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  set g₁ := (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i
  set g₂ := (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i
  have him₁ : 0 < g₁.im := by
    simpa [g₁] using hA.im_inv_sub_smul_one_apply_self_pos (z := (E₁ : ℂ) + (η : ℂ) * I)
      (by simpa using hη) i
  have him₂ : 0 < g₂.im := by
    simpa [g₂] using hA.im_inv_sub_smul_one_apply_self_pos (z := (E₂ : ℂ) + (η : ℂ) * I)
      (by simpa using hη) i
  have hpos₁ : 0 < -g₁.re / g₁.im := div_pos (by linarith) him₁
  have hpos₂ : 0 < -g₂.re / g₂.im := div_pos (by linarith) him₂
  have hb₁ : Real.pi / 2 - 2 * g₁.im ≤ Real.arctan (-g₁.re / g₁.im) := by
    have h0 : Real.pi / 2 - (-g₁.re / g₁.im)⁻¹ ≤ Real.arctan (-g₁.re / g₁.im) := by
      have hinv := Real.arctan_inv_of_pos hpos₁
      have hle := Real.arctan_le_self (inv_nonneg.mpr hpos₁.le)
      linarith
    have hinv : (-g₁.re / g₁.im)⁻¹ ≤ 2 * g₁.im := by
      rw [inv_div, div_le_iff₀ (by linarith : 0 < -g₁.re)]; nlinarith
    linarith
  have hb₂ : Real.pi / 2 - 2 * g₂.im ≤ Real.arctan (-g₂.re / g₂.im) := by
    have h0 : Real.pi / 2 - (-g₂.re / g₂.im)⁻¹ ≤ Real.arctan (-g₂.re / g₂.im) := by
      have hinv := Real.arctan_inv_of_pos hpos₂
      have hle := Real.arctan_le_self (inv_nonneg.mpr hpos₂.le)
      linarith
    have hinv : (-g₂.re / g₂.im)⁻¹ ≤ 2 * g₂.im := by
      rw [inv_div, div_le_iff₀ (by linarith : 0 < -g₂.re)]; nlinarith
    linarith
  have hu₁ : Real.arctan (-g₁.re / g₁.im) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hu₂ : Real.arctan (-g₂.re / g₂.im) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hdiff : |Real.arctan (-g₂.re / g₂.im) - Real.arctan (-g₁.re / g₁.im)| ≤
      2 * (g₁.im + g₂.im) := by
    rw [abs_le]; constructor <;> linarith
  calc (Real.pi)⁻¹ * |Real.arctan (-g₂.re / g₂.im) - Real.arctan (-g₁.re / g₁.im)|
      ≤ (Real.pi)⁻¹ * (2 * (g₁.im + g₂.im)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr Real.pi_pos.le)
    _ = (2 / Real.pi) * (g₁.im + g₂.im) := by ring

end MatrixCalculus

/-! ### Explicit traces of powers of elementary Hermitian perturbations times a matrix -/

private lemma single_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (a b : n) (c : ℂ) (G : Matrix n n ℂ) (i j : n) :
    (Matrix.single a b c * G) i j = if i = a then c * G b j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i = a
  · subst hi
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro k _ hkb; simp [Matrix.single, Ne.symm hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, Ne.symm hi]

/-- `Tr ((symmElementary a a * G) ^ k) = (G a a) ^ k` for every `k ≥ 1`. -/
theorem trace_pow_symmElementary_self_mul {n : Type*} [Fintype n] [DecidableEq n]
    (a : n) (G : Matrix n n ℂ) (k : ℕ) :
    ((Matrix.symmElementary a a * G) ^ (k + 1)).trace = (G a a) ^ (k + 1) := by
  have hpow : ∀ m : ℕ, ∀ i j : n,
      ((Matrix.symmElementary a a * G) ^ (m + 1)) i j =
        if i = a then (G a a) ^ m * G a j else 0 := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [pow_one, Matrix.symmElementary_self, single_mul_apply]
      simp
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      by_cases hi : i = a
      · subst hi
        simp only [↓reduceIte]
        have hsum : ∀ x : n,
            ((Matrix.symmElementary i i * G) ^ (m + 1)) i x *
              (Matrix.symmElementary i i * G) x j =
            if x = i then (G i i) ^ m * G i i * G i j else 0 := by
          intro x
          rw [ih i x, Matrix.symmElementary_self, single_mul_apply]
          by_cases hx : x = i
          · subst hx; simp [mul_assoc]
          · simp [hx]
        simp_rw [hsum]
        rw [Finset.sum_eq_single i]
        · simp [pow_succ]
        · intro x _ hxi; simp [hxi]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ ↦ by rw [ih i x]; simp [hi]
  rw [Matrix.trace, Finset.sum_eq_single a]
  · change ((Matrix.symmElementary a a * G) ^ (k + 1)) a a = (G a a) ^ (k + 1)
    rw [hpow k a a]; simp [pow_succ]
  · intro x _ hxa
    change ((Matrix.symmElementary a a * G) ^ (k + 1)) x x = 0
    rw [hpow k x x]; simp [hxa]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Explicit `2 × 2` block trace formulas for `symmElementary a b * G` (`a ≠ b`) at orders `1..4`.
-/
theorem trace_symmElementary_mul_orders {n : Type*} [Fintype n] [DecidableEq n]
    {a b : n} (hab : a ≠ b) (G : Matrix n n ℂ) :
    (Matrix.symmElementary a b * G).trace = G b a + G a b ∧
    ((Matrix.symmElementary a b * G) ^ 2).trace =
      G b a ^ 2 + G a b ^ 2 + 2 * G a a * G b b ∧
    ((Matrix.symmElementary a b * G) ^ 3).trace =
      G b a ^ 3 + G a b ^ 3 + 3 * G a a * G b b * (G b a + G a b) ∧
    ((Matrix.symmElementary a b * G) ^ 4).trace =
      G b a ^ 4 + G a b ^ 4 + 4 * G a a * G b b * (G b a ^ 2 + G a b ^ 2 + G b a * G a b) +
        2 * G a a ^ 2 * G b b ^ 2 := by
  set X := Matrix.symmElementary a b * G
  have hX (i j : n) : X i j = (if i = a then G b j else 0) + (if i = b then G a j else 0) := by
    simp [X, Matrix.symmElementary_of_ne hab, add_mul, single_mul_apply]
  have hXa (j : n) : X a j = G b j := by simp [hX a j, hab]
  have hXb (j : n) : X b j = G a j := by simp [hX b j, hab.symm]
  have hXo {i : n} (ha : i ≠ a) (hb : i ≠ b) (j : n) : X i j = 0 := by simp [hX i j, ha, hb]
  have hsum_ab (f : n → ℂ) (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) :
      ∑ i : n, f i = f a + f b := by
    have hsub : ({a, b} : Finset n) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2), Finset.sum_pair hab]
  have hmul_ab (Y : Matrix n n ℂ) (i j : n) :
      (Y * X) i j = Y i a * G b j + Y i b * G a j := by
    rw [Matrix.mul_apply, hsum_ab _ (fun k hka hkb ↦ by rw [hXo hka hkb, mul_zero]), hXa, hXb]
  have htr_left (Y : Matrix n n ℂ) (hYo : ∀ i, i ≠ a → i ≠ b → ∀ j, Y i j = 0) :
      Y.trace = Y a a + Y b b :=
    hsum_ab _ (fun k hka hkb ↦ hYo k hka hkb k)
  have hX2_eq : X ^ 2 = X * X := pow_two X
  have hX3_eq : X ^ 3 = (X ^ 2) * X := pow_succ X 2
  have hX4_eq : X ^ 4 = (X ^ 3) * X := pow_succ X 3
  have hX2_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 2) i j = 0 := by
    rw [hX2_eq, hmul_ab, hXo ha hb, hXo ha hb]; ring
  have hX3_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 3) i j = 0 := by
    rw [hX3_eq, hmul_ab, hX2_o i ha hb, hX2_o i ha hb]; ring
  have hX4_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 4) i j = 0 := by
    rw [hX4_eq, hmul_ab, hX3_o i ha hb, hX3_o i ha hb]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htr_left X (fun i ha hb j ↦ hXo ha hb j), hXa, hXb]
  · rw [htr_left (X ^ 2) hX2_o, hX2_eq, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]; ring
  · rw [htr_left (X ^ 3) hX3_o, hX3_eq, hmul_ab, hmul_ab,
      hX2_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]; ring
  · rw [htr_left (X ^ 4) hX4_o, hX4_eq, hmul_ab, hmul_ab,
      hX3_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab,
      hX2_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]; ring

/-- Explicit `2 × 2` block trace formulas for `skewHermitianElementary a b * G` (`a ≠ b`)
at orders `1..4`. -/
theorem trace_skewHermitianElementary_mul_orders {n : Type*} [Fintype n] [DecidableEq n]
    {a b : n} (hab : a ≠ b) (G : Matrix n n ℂ) :
    (Matrix.skewHermitianElementary a b * G).trace = I * (G b a - G a b) ∧
    ((Matrix.skewHermitianElementary a b * G) ^ 2).trace =
      -(G b a ^ 2 + G a b ^ 2) + 2 * G a a * G b b ∧
    ((Matrix.skewHermitianElementary a b * G) ^ 3).trace =
      I * (-(G b a ^ 3 - G a b ^ 3) + 3 * G a a * G b b * (G b a - G a b)) ∧
    ((Matrix.skewHermitianElementary a b * G) ^ 4).trace =
      G b a ^ 4 + G a b ^ 4 + 4 * G a a * G b b * (-(G b a ^ 2) - G a b ^ 2 + G b a * G a b) +
        2 * G a a ^ 2 * G b b ^ 2 := by
  set X := Matrix.skewHermitianElementary a b * G
  have hX (i j : n) :
      X i j = I * ((if i = a then G b j else 0) - (if i = b then G a j else 0)) := by
    simp [X, Matrix.skewHermitianElementary_of_ne hab, sub_mul, single_mul_apply]
  have hXa (j : n) : X a j = I * G b j := by simp [hX a j, hab]
  have hXb (j : n) : X b j = -(I * G a j) := by simp [hX b j, hab.symm]
  have hXo {i : n} (ha : i ≠ a) (hb : i ≠ b) (j : n) : X i j = 0 := by simp [hX i j, ha, hb]
  have hsum_ab (f : n → ℂ) (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) :
      ∑ i : n, f i = f a + f b := by
    have hsub : ({a, b} : Finset n) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2), Finset.sum_pair hab]
  have hmul_ab (Y : Matrix n n ℂ) (i j : n) :
      (Y * X) i j = Y i a * (I * G b j) + Y i b * (-(I * G a j)) := by
    rw [Matrix.mul_apply, hsum_ab _ (fun k hka hkb ↦ by rw [hXo hka hkb, mul_zero]), hXa, hXb]
  have htr_left (Y : Matrix n n ℂ) (hYo : ∀ i, i ≠ a → i ≠ b → ∀ j, Y i j = 0) :
      Y.trace = Y a a + Y b b :=
    hsum_ab _ (fun k hka hkb ↦ hYo k hka hkb k)
  have hX2_eq : X ^ 2 = X * X := pow_two X
  have hX3_eq : X ^ 3 = (X ^ 2) * X := pow_succ X 2
  have hX4_eq : X ^ 4 = (X ^ 3) * X := pow_succ X 3
  have hX2_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 2) i j = 0 := by
    rw [hX2_eq, hmul_ab, hXo ha hb, hXo ha hb]; ring
  have hX3_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 3) i j = 0 := by
    rw [hX3_eq, hmul_ab, hX2_o i ha hb, hX2_o i ha hb]; ring
  have hX4_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 4) i j = 0 := by
    rw [hX4_eq, hmul_ab, hX3_o i ha hb, hX3_o i ha hb]; ring
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, hI2]; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by rw [pow_succ, hI3]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htr_left X (fun i ha hb j ↦ hXo ha hb j), hXa, hXb]; ring
  · rw [htr_left (X ^ 2) hX2_o, hX2_eq, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]
    linear_combination (G b a ^ 2 + G a b ^ 2 - 2 * G a a * G b b) * hI2
  · rw [htr_left (X ^ 3) hX3_o, hX3_eq, hmul_ab, hmul_ab,
      hX2_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]
    linear_combination (G b a ^ 3 - G a b ^ 3 - 3 * G a a * G b b * (G b a - G a b)) * hI3
  · rw [htr_left (X ^ 4) hX4_o, hX4_eq, hmul_ab, hmul_ab,
      hX3_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab,
      hX2_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]
    linear_combination (G b a ^ 4 + G a b ^ 4 -
      4 * G a a * G b b * (G b a ^ 2 + G a b ^ 2 - G b a * G a b) +
      2 * G a a ^ 2 * G b b ^ 2) * hI4

/-! ### Woodbury `2 × 2` stability and trace bounds for elementary perturbations -/

private lemma perturbedResolvent_second_identity {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (t : ℝ) :
    Matrix.perturbedResolvent A B z t =
      Matrix.perturbedResolvent A B z 0 -
        (t : ℂ) • (Matrix.perturbedResolvent A B z 0 * B * Matrix.perturbedResolvent A B z t) := by
  have hAt : (A + t • B).IsHermitian :=
    hA.add <| by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hB.eq]
  have hu0 : IsUnit (A - z • 1) := hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz)
  have hut : IsUnit (A + t • B - z • 1) :=
    hAt.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz)
  have hmul0 : Matrix.perturbedResolvent A B z 0 * (A - z • 1) = 1 := by
    rw [Matrix.perturbedResolvent_def, zero_smul, add_zero]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu0)
  have hmult : (A + t • B - z • 1) * Matrix.perturbedResolvent A B z t = 1 := by
    rw [Matrix.perturbedResolvent_def]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hut)
  have htB : t • B = (t : ℂ) • B := by ext i j; simp [Complex.real_smul]
  calc Matrix.perturbedResolvent A B z t
      = 1 * Matrix.perturbedResolvent A B z t := (Matrix.one_mul _).symm
    _ = Matrix.perturbedResolvent A B z 0 * (A - z • 1) * Matrix.perturbedResolvent A B z t := by
          rw [hmul0]
    _ = Matrix.perturbedResolvent A B z 0 * ((A + t • B - z • 1) - (t : ℂ) • B) *
          Matrix.perturbedResolvent A B z t := by congr 2; rw [htB]; abel
    _ = Matrix.perturbedResolvent A B z 0 *
          ((A + t • B - z • 1) * Matrix.perturbedResolvent A B z t) -
          (t : ℂ) • (Matrix.perturbedResolvent A B z 0 * B *
            Matrix.perturbedResolvent A B z t) := by
          simp [mul_sub, sub_mul, Matrix.mul_assoc]
    _ = Matrix.perturbedResolvent A B z 0 -
          (t : ℂ) • (Matrix.perturbedResolvent A B z 0 * B *
            Matrix.perturbedResolvent A B z t) := by
          rw [hmult, Matrix.mul_one]

/-- For any elementary perturbation supported on `{a, b}` with entries of norm `≤ 1`, if
`|t| ≤ 1 / 16` and `max_{i,j ∈ {a,b}} ‖G(0) i j‖ ≤ 2`, then the perturbed `2 × 2` block stays
bounded by `4`. -/
theorem norm_perturbedResolvent_block_le_of_elementary {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : n)
    (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0)
    (hG0 : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
      ‖Matrix.perturbedResolvent A B z 0 i j‖ ≤ 2)
    {t : ℝ} (ht : |t| ≤ 1 / 16) :
    ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
      ‖Matrix.perturbedResolvent A B z t i j‖ ≤ 4 := by
  set G0 := Matrix.perturbedResolvent A B z 0
  set Gt := Matrix.perturbedResolvent A B z t
  have hres : Gt = G0 - (t : ℂ) • (G0 * B * Gt) :=
    perturbedResolvent_second_identity hA hB hz t
  set S : Finset n := {a, b}
  have hcard : S.card ≤ 2 := Finset.card_le_two
  set M : ℝ := S.sup' ⟨a, by simp [S]⟩ fun i ↦ S.sup' ⟨a, by simp [S]⟩ fun j ↦ ‖Gt i j‖
  have hM_ge (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖Gt i j‖ ≤ M :=
    (Finset.le_sup' (fun j ↦ ‖Gt i j‖) hj).trans
      (Finset.le_sup' (fun i ↦ S.sup' ⟨a, by simp [S]⟩ fun j ↦ ‖Gt i j‖) hi)
  have hM_nonneg : 0 ≤ M := (norm_nonneg (Gt a a)).trans (hM_ge a (by simp [S]) a (by simp [S]))
  have hstep (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖Gt i j‖ ≤ 2 + |t| * (8 * M) := by
    have hentry := congrFun (congrFun hres i) j
    rw [hentry]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add (hG0 i hi j hj) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hrow : ∑ k : n, G0 i k * (B * Gt) k j = ∑ k ∈ S, G0 i k * (B * Gt) k j := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_).symm
      have hBk : (B * Gt) k j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by
          by_cases hBkl : B k l = 0
          · simp [hBkl]
          · exfalso; have := (hBsupp k l hBkl).1
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
            exact hk this
      rw [hBk, mul_zero]
    rw [hrow]
    refine (norm_sum_le S _).trans ?_
    calc ∑ k ∈ S, ‖G0 i k * (B * Gt) k j‖
        ≤ ∑ _k ∈ S, (2 * (2 * M)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul]
          refine mul_le_mul (hG0 i hi k hk) ?_ (norm_nonneg _) (by positivity)
          rw [Matrix.mul_apply]
          have hcol : ∑ l : n, B k l * Gt l j = ∑ l ∈ S, B k l * Gt l j := by
            refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
            by_cases hBkl : B k l = 0
            · simp [hBkl]
            · exfalso; have := (hBsupp k l hBkl).2
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
              exact hl this
          rw [hcol]
          refine (norm_sum_le S _).trans ?_
          calc ∑ l ∈ S, ‖B k l * Gt l j‖
              ≤ ∑ _l ∈ S, M := Finset.sum_le_sum fun l hl ↦ by
                rw [norm_mul]
                exact (mul_le_mul (hBnorm k l) (hM_ge l hl j hj) (norm_nonneg _) zero_le_one).trans
                  (by rw [one_mul])
            _ = (S.card : ℝ) * M := by simp
            _ ≤ 2 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM_nonneg
      _ = (S.card : ℝ) * (2 * (2 * M)) := by simp
      _ ≤ 2 * (2 * (2 * M)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 8 * M := by ring
  have hM_le : M ≤ 2 + |t| * (8 * M) := by
    refine Finset.sup'_le _ _ fun i hi ↦ Finset.sup'_le _ _ fun j hj ↦ hstep i hi j hj
  have hM4 : M ≤ 4 := by nlinarith
  intro i hi j hj
  exact (hM_ge i hi j hj).trans hM4

/-- Exact Sherman-Morrison imaginary-part bound for diagonal perturbation `symmElementary a a`:
when `‖G(0) a a‖ ≤ 2` and `|t| ≤ 1 / 4`, `‖G(t) a a‖ ≤ 4` and
`(G(t) a a).im ≤ 4 * (G(0) a a).im`. -/
theorem diag_perturbedResolvent_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (a : n) {z : ℂ} (hz : 0 < z.im)
    (hG0 : ‖Matrix.perturbedResolvent A (Matrix.symmElementary a a) z 0 a a‖ ≤ 2)
    {t : ℝ} (ht : |t| ≤ 1 / 4) :
    ‖Matrix.perturbedResolvent A (Matrix.symmElementary a a) z t a a‖ ≤ 4 ∧
      (Matrix.perturbedResolvent A (Matrix.symmElementary a a) z t a a).im ≤
        4 * (Matrix.perturbedResolvent A (Matrix.symmElementary a a) z 0 a a).im := by
  set B := Matrix.symmElementary a a
  set G0 := Matrix.perturbedResolvent A B z 0
  set Gt := Matrix.perturbedResolvent A B z t
  have hres : Gt = G0 - (t : ℂ) • (G0 * B * Gt) :=
    perturbedResolvent_second_identity hA (Matrix.isHermitian_symmElementary a a) hz.ne' t
  have hsm : (1 + (t : ℂ) * G0 a a) * Gt a a = G0 a a := by
    have h1 := congrFun (congrFun hres a) a
    have hmid : (G0 * B * Gt) a a = G0 a a * Gt a a := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single a]
      · simp [B, Matrix.symmElementary_self]
      · intro k _ hka; simp [B, Matrix.symmElementary_self, hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmid] at h1
    linear_combination h1
  have hden_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (t : ℂ) * G0 a a‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * G0 a a))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    nlinarith [abs_nonneg t, norm_nonneg (G0 a a)]
  have hden_ne : (1 : ℂ) + (t : ℂ) * G0 a a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden_ge; linarith
  have hGt_eq : Gt a a = G0 a a / (1 + (t : ℂ) * G0 a a) := by
    rw [eq_div_iff hden_ne, mul_comm]; exact hsm
  refine ⟨?_, ?_⟩
  · rw [hGt_eq, norm_div]
    rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [hGt_eq, Complex.div_im, ← sub_div]
    have hre : (1 + (t : ℂ) * G0 a a).re = 1 + t * (G0 a a).re := by simp
    have him : (1 + (t : ℂ) * G0 a a).im = t * (G0 a a).im := by simp
    have hnum : (G0 a a).im * (1 + (t : ℂ) * G0 a a).re -
        (G0 a a).re * (1 + (t : ℂ) * G0 a a).im = (G0 a a).im := by
      rw [hre, him]; ring
    rw [hnum]
    have hns : (1 / 4 : ℝ) ≤ Complex.normSq (1 + (t : ℂ) * G0 a a) := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith
    have him0_pos : 0 < (G0 a a).im := by
      have hG0_eq : G0 = (A - z • 1)⁻¹ := by simp [G0, Matrix.perturbedResolvent_def]
      rw [hG0_eq]
      exact hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) a
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- Trace bound `‖((B * G) ^ k).trace‖ ≤ 2 * (4 * R) ^ k` when `B` is supported on `{a, b}` with
entries of norm `≤ 1` and `G` has entries on `{a, b}` bounded by `R`. -/
theorem norm_trace_pow_elementary_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    (B G : Matrix n n ℂ) (a b : n)
    (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
    {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), ‖G i j‖ ≤ R) (k : ℕ) :
    ‖((B * G) ^ (k + 1)).trace‖ ≤ 2 * (4 * R) ^ (k + 1) := by
  set S : Finset n := {a, b}
  have hcard : S.card ≤ 2 := Finset.card_le_two
  have hBG_supp (i j : n) (hi : i ∉ S) : (B * G) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      by_cases hBil : B i l = 0
      · simp [hBil]
      · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
        exact hi (hBsupp i l hBil).1
  have hBG_norm (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖(B * G) i j‖ ≤ 2 * R := by
    rw [Matrix.mul_apply]
    have hsum : ∑ l : n, B i l * G l j = ∑ l ∈ S, B i l * G l j := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
      by_cases hBil : B i l = 0
      · simp [hBil]
      · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
        exact hl (hBsupp i l hBil).2
    rw [hsum]
    refine (norm_sum_le S _).trans ?_
    calc ∑ l ∈ S, ‖B i l * G l j‖
        ≤ ∑ _l ∈ S, R := Finset.sum_le_sum fun l hl ↦ by
          rw [norm_mul]
          exact (mul_le_mul (hBnorm i l) (hG l hl j hj) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul])
      _ = (S.card : ℝ) * R := by simp
      _ ≤ 2 * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hR
  have hpow : ∀ m : ℕ,
      (∀ i j : n, i ∉ S → ((B * G) ^ (m + 1)) i j = 0) ∧
      (∀ i ∈ S, ∀ j ∈ S, ‖((B * G) ^ (m + 1)) i j‖ ≤ (4 * R) ^ m * (2 * R)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i j hi ↦ by simpa [pow_one] using hBG_supp i j hi,
        fun i hi j hj ↦ by simpa [pow_one] using hBG_norm i hi j hj⟩
    | succ m ih =>
      refine ⟨fun i j hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [ih.1 i l hi, zero_mul]
      · rw [pow_succ, Matrix.mul_apply]
        have hsum : ∑ l : n, ((B * G) ^ (m + 1)) i l * (B * G) l j =
            ∑ l ∈ S, ((B * G) ^ (m + 1)) i l * (B * G) l j := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
          rw [hBG_supp l j hl, mul_zero]
        rw [hsum]
        refine (norm_sum_le S _).trans ?_
        calc ∑ l ∈ S, ‖((B * G) ^ (m + 1)) i l * (B * G) l j‖
            ≤ ∑ _l ∈ S, ((4 * R) ^ m * (2 * R) * (2 * R)) := Finset.sum_le_sum fun l hl ↦ by
              rw [norm_mul]
              exact mul_le_mul (ih.2 i hi l hl) (hBG_norm l hl j hj) (norm_nonneg _) (by positivity)
          _ = (S.card : ℝ) * ((4 * R) ^ m * (2 * R) * (2 * R)) := by simp
          _ ≤ 2 * ((4 * R) ^ m * (2 * R) * (2 * R)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = (4 * R) ^ (m + 1) * (2 * R) := by rw [pow_succ]; ring
  have htr : ((B * G) ^ (k + 1)).trace = ∑ i ∈ S, ((B * G) ^ (k + 1)) i i := by
    rw [Matrix.trace]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ (hpow k).1 i i hi).symm
  rw [htr]
  refine (norm_sum_le S _).trans ?_
  calc ∑ i ∈ S, ‖((B * G) ^ (k + 1)) i i‖
      ≤ ∑ _i ∈ S, ((4 * R) ^ k * (2 * R)) := Finset.sum_le_sum fun i hi ↦ (hpow k).2 i hi i hi
    _ = (S.card : ℝ) * ((4 * R) ^ k * (2 * R)) := by simp
    _ ≤ 2 * ((4 * R) ^ k * (2 * R)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ 2 * (4 * R) ^ (k + 1) := by
        rw [pow_succ]
        have : 0 ≤ (4 * R) ^ k := by positivity
        nlinarith

end ProbabilityTheory
end
end
