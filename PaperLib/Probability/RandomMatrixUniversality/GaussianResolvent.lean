module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Poincare
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Generalized Gaussian Profile Matrices, Poincaré & Stein Theory, and Distinct Eigenvalues

standard Lean axioms Gaussian random-matrix foundations for generalized Wigner variance
profiles
`a : Fin N → Fin N → ℝ`:

1. `gaussianProfileMatrix`, Hermiticity, GUE specialization, and the exact Gaussian-divisibility
   decomposition `gaussianProfileMatrix_add_gue_hasLaw`.
2. Real and complex Gaussian Poincaré inequalities on `Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`
   for `C¹` observables with uniformly bounded partial derivatives, plus coordinatewise Gaussian
   Stein integration by parts.
3. Almost-sure nonvanishing characteristic polynomial discriminant and strictly decreasing
   eigenvalues whenever all off-diagonal variances `a i j` (`i ≠ j`) are strictly positive.
4. Complex Hermitian matrix Stein integration by parts (`profileComplexDeriv`,
   `integral_gaussianProfileMatrix_mul_eq`) and diagonal sign-flip measure invariance.

Macroscopic operator-norm bounds and exterior resolvent concentration are developed in
`PaperLib.Probability.RandomMatrixUniversality.GaussianConcentration`.
-/

public section

noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Generalized Gaussian profile matrices and exact GUE decomposition -/

/-- Hermitian Gaussian matrix with variance profile `a : Fin N → Fin N → ℝ` built from a real
array `g : Fin N × Fin N → ℝ`. -/
def gaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ) (g : Fin N × Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i = j then ((Real.sqrt (a i i) * g (i, i) : ℝ) : ℂ)
    else if i < j then
      ((Real.sqrt (a i j / 2) : ℝ) : ℂ) * ((g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ))
    else
      ((Real.sqrt (a j i / 2) : ℝ) : ℂ) * ((g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ))

/-- Definitional expansion of `ProbabilityTheory.gaussianProfileMatrix`. -/
theorem gaussianProfileMatrix_def {N : ℕ} (a : Fin N → Fin N → ℝ) (g : Fin N × Fin N → ℝ) :
    gaussianProfileMatrix a g = Matrix.of fun i j ↦
      if i = j then ((Real.sqrt (a i i) * g (i, i) : ℝ) : ℂ)
      else if i < j then
        ((Real.sqrt (a i j / 2) : ℝ) : ℂ) * ((g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ))
      else
        ((Real.sqrt (a j i / 2) : ℝ) : ℂ) * ((g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ)) :=
  (rfl)

@[simp] theorem gaussianProfileMatrix_apply_self {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) (i : Fin N) :
    gaussianProfileMatrix a g i i = ((Real.sqrt (a i i) * g (i, i) : ℝ) : ℂ) := by
  simp [gaussianProfileMatrix_def]

@[simp] theorem gaussianProfileMatrix_apply_of_lt {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) {i j : Fin N} (h : i < j) :
    gaussianProfileMatrix a g i j =
      ((Real.sqrt (a i j / 2) : ℝ) : ℂ) * ((g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)) := by
  simp [gaussianProfileMatrix_def, h.ne, h]

@[simp] theorem gaussianProfileMatrix_apply_of_gt {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) {i j : Fin N} (h : j < i) :
    gaussianProfileMatrix a g i j =
      ((Real.sqrt (a j i / 2) : ℝ) : ℂ) * ((g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ)) := by
  simp [gaussianProfileMatrix_def, h.ne', h.not_gt]

/-- `gaussianProfileMatrix a g` is Hermitian for every profile `a` and array `g`. -/
theorem isHermitian_gaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) : (gaussianProfileMatrix a g).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, sub_eq_add_neg]
  · simp
  · simp [h, sub_eq_add_neg]

private def gaussianProfileLinearMap {N : ℕ} (a : Fin N → Fin N → ℝ) :
    (Fin N × Fin N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := gaussianProfileMatrix a
  map_add' g₁ g₂ := by
    ext i j; rcases lt_trichotomy i j with h | rfl | h
    · simp [h]; ring
    · simp; ring
    · simp [h]; ring
  map_smul' c g := by
    ext i j; rcases lt_trichotomy i j with h | rfl | h
    · simp [h, Complex.real_smul]; ring
    · simp [Complex.real_smul]; ring
    · simp [h, Complex.real_smul]; ring

@[fun_prop] theorem continuous_gaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ) :
    Continuous (gaussianProfileMatrix a) :=
  (gaussianProfileLinearMap a).continuous_of_finiteDimensional

@[fun_prop] theorem measurable_gaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ) :
    Measurable (gaussianProfileMatrix a) :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp_rw [gaussianProfileMatrix_apply_of_lt a _ h]; fun_prop
    · simp_rw [gaussianProfileMatrix_apply_self]; fun_prop
    · simp_rw [gaussianProfileMatrix_apply_of_gt a _ h]; fun_prop

/-- With constant profile `a i j = t / N` (`0 ≤ t`), `gaussianProfileMatrix a g` equals
`√t • gaussianEnsemble 2 N g`. -/
theorem gaussianProfileMatrix_const_eq_smul_gaussianEnsemble {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (g : Fin N × Fin N → ℝ) :
    gaussianProfileMatrix (fun _ _ ↦ t / (N : ℝ)) g =
      ((Real.sqrt t : ℝ) : ℂ) • gaussianEnsemble 2 N g := by
  ext i j
  have h2 : (2 : ℕ) ≠ 1 := by decide
  have h1 : Real.sqrt (t / (N : ℝ)) = Real.sqrt t * (Real.sqrt N)⁻¹ := by
    rw [Real.sqrt_div ht, div_eq_mul_inv]
  have h3 : Real.sqrt ((t / (N : ℝ)) / 2) = Real.sqrt t * (Real.sqrt N)⁻¹ * (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_div (div_nonneg ht (Nat.cast_nonneg N)), h1, div_eq_mul_inv]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [gaussianProfileMatrix_apply_of_lt _ g h, Matrix.smul_apply, smul_eq_mul,
      gaussianEnsemble_apply_of_lt_of_ne_one g h2 h, h3]; push_cast; ring
  · rw [gaussianProfileMatrix_apply_self, Matrix.smul_apply, smul_eq_mul,
      gaussianEnsemble_apply_self_of_ne_one g h2 i, h1]; push_cast; ring
  · rw [gaussianProfileMatrix_apply_of_gt _ g h, Matrix.smul_apply, smul_eq_mul,
      gaussianEnsemble_apply_of_gt_of_ne_one g h2 h, h3]; push_cast; ring

private def profileCoordVar {N : ℕ} (a : Fin N → Fin N → ℝ) (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then a p.1 p.1 else if p.1 < p.2 then a p.1 p.2 / 2 else a p.2 p.1 / 2

private def hermitianOfRealArray {N : ℕ} (x : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (x (i, i) : ℂ)
    else if i < j then (x (i, j) : ℂ) + Complex.I * (x (j, i) : ℂ)
    else (x (j, i) : ℂ) - Complex.I * (x (i, j) : ℂ)

private lemma gaussianProfileMatrix_eq_hermitianOfRealArray {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) :
    gaussianProfileMatrix a g =
      hermitianOfRealArray (fun p ↦ Real.sqrt (profileCoordVar a p) * g p) := by
  ext i j; unfold hermitianOfRealArray profileCoordVar
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.ne', h.not_gt]; ring
  · simp
  · simp [h, h.ne, h.ne', h.not_gt]; ring

private lemma map_sqrt_mul_add_sqrt_mul_gaussianReal {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ ↦ Real.sqrt u * q.1 + Real.sqrt v * q.2) =
      (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (u + v) * x) := by
  have hmul (w : ℝ) (hw : 0 ≤ w) :
      (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt w * x) = gaussianReal 0 w.toNNReal := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [Real.sq_sqrt hw, Real.coe_toNNReal w hw]
  have hprod : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun q : ℝ × ℝ ↦ Real.sqrt u * q.1 + Real.sqrt v * q.2) =
      ((gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt u * x)) ∗
        ((gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt v * x)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hprod, hmul u hu, hmul v hv, hmul (u + v) (add_nonneg hu hv),
    gaussianReal_conv_gaussianReal, zero_add, Real.toNNReal_add hu hv]

/-- **Exact additive convolution of independent Gaussian profile matrices.** -/
theorem gaussianProfileMatrix_add_map_eq {N : ℕ} {a b : Fin N → Fin N → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j) :
    ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map
        (fun p ↦ gaussianProfileMatrix a p.1 + gaussianProfileMatrix b p.2) =
      (gaussianMatrixMeasure N).map (gaussianProfileMatrix (fun i j ↦ a i j + b i j)) := by
  let f₁ : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) → (Fin N × Fin N → ℝ) :=
    fun q p ↦ Real.sqrt (profileCoordVar a p) * q.1 p + Real.sqrt (profileCoordVar b p) * q.2 p
  let f₂ : (Fin N × Fin N → ℝ) → (Fin N × Fin N → ℝ) :=
    fun g p ↦ Real.sqrt (profileCoordVar (fun i j ↦ a i j + b i j) p) * g p
  have hf₁ : Measurable f₁ := measurable_pi_iff.mpr fun p ↦
    (measurable_const.mul ((measurable_pi_apply p).comp measurable_fst)).add
      (measurable_const.mul ((measurable_pi_apply p).comp measurable_snd))
  have hf₂ : Measurable f₂ :=
    measurable_pi_iff.mpr fun p ↦ measurable_const.mul (measurable_pi_apply p)
  have hmeasH : Measurable (hermitianOfRealArray (N := N)) := Matrix.measurable_iff.mpr fun i j ↦ by
    unfold hermitianOfRealArray; simp only [Matrix.of_apply]; split_ifs <;> fun_prop
  have harray : ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map f₁ =
      (gaussianMatrixMeasure N).map f₂ := by
    rw [gaussianMatrixMeasure_def]
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N × Fin N)
    have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N × Fin N)
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)
    rw [← hmp.map_eq, Measure.map_map hf₁ e.measurable,
      show f₁ ∘ e = fun w p ↦ Real.sqrt (profileCoordVar a p) * (w p).1 +
        Real.sqrt (profileCoordVar b p) * (w p).2 from rfl,
      Measure.pi_map_pi (f := fun p (q : ℝ × ℝ) ↦
        Real.sqrt (profileCoordVar a p) * q.1 + Real.sqrt (profileCoordVar b p) * q.2)
        (fun _ ↦ by fun_prop),
      Measure.pi_map_pi (f := fun p (x : ℝ) ↦
        Real.sqrt (profileCoordVar (fun i j ↦ a i j + b i j) p) * x) (fun _ ↦ by fun_prop)]
    congr 1; funext p
    have hadd : profileCoordVar (fun i j ↦ a i j + b i j) p =
        profileCoordVar a p + profileCoordVar b p := by unfold profileCoordVar; split_ifs <;> ring
    have hnn (c : Fin N → Fin N → ℝ) (hc : ∀ i j, 0 ≤ c i j) : 0 ≤ profileCoordVar c p := by
      unfold profileCoordVar; split_ifs <;> linarith [hc p.1 p.1, hc p.1 p.2, hc p.2 p.1]
    rw [hadd]; exact map_sqrt_mul_add_sqrt_mul_gaussianReal (hnn a ha) (hnn b hb)
  have h1 : (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      gaussianProfileMatrix a p.1 + gaussianProfileMatrix b p.2) = hermitianOfRealArray ∘ f₁ := by
    funext p; rw [Function.comp_apply, gaussianProfileMatrix_eq_hermitianOfRealArray,
      gaussianProfileMatrix_eq_hermitianOfRealArray]
    ext i j; unfold hermitianOfRealArray; simp only [Matrix.add_apply, Matrix.of_apply, f₁]
    split_ifs <;> push_cast <;> ring
  have h2 : gaussianProfileMatrix (fun i j ↦ a i j + b i j) = hermitianOfRealArray ∘ f₂ :=
    funext (gaussianProfileMatrix_eq_hermitianOfRealArray _)
  rw [h1, h2, ← Measure.map_map hmeasH hf₁, ← Measure.map_map hmeasH hf₂, harray]

/-- **Exact GUE Gaussian-divisibility decomposition.** For `0 < N`, `0 < c₁`,
`t = min (c₁ / 2) (1 / 2)`, `0 ≤ s i i`, and `c₁ / N ≤ s i j` (`i ≠ j`), the sum
`gaussianProfileMatrix a g₁ + √t • gaussianEnsemble 2 N g₂` under
`(gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)` has the exact law of
`gaussianProfileMatrix s'` under `gaussianMatrixMeasure N`. -/
theorem gaussianProfileMatrix_add_gue_hasLaw {N : ℕ} (_hN : 0 < N) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (s : Fin N → Fin N → ℝ) (hdiag : ∀ i, 0 ≤ s i i)
    (hoff : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ s i j) :
    let t : ℝ := min (c₁ / 2) (1 / 2)
    let a : Fin N → Fin N → ℝ := fun i j ↦ if i = j then s i i else s i j - t / (N : ℝ)
    let s' : Fin N → Fin N → ℝ := fun i j ↦ if i = j then s i i + t / (N : ℝ) else s i j
    HasLaw
      (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        gaussianProfileMatrix a p.1 + ((Real.sqrt t : ℝ) : ℂ) • gaussianEnsemble 2 N p.2)
      ((gaussianMatrixMeasure N).map (gaussianProfileMatrix s'))
      ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) := by
  intro t a s'
  have ht_pos : 0 < t := lt_min (half_pos hc₁) (by norm_num)
  have ht_le : t ≤ c₁ := (min_le_left _ _).trans (by linarith)
  have ha_nn : ∀ i j, 0 ≤ a i j := fun i j ↦ by
    dsimp only [a]; split_ifs with h
    · subst h; exact hdiag i
    · linarith [div_le_div_of_nonneg_right ht_le (Nat.cast_nonneg N), hoff i j h]
  have hs_eq : (fun i j ↦ a i j + t / (N : ℝ)) = s' := by
    funext i j; dsimp only [a, s']; split_ifs <;> ring
  have hfun : (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      gaussianProfileMatrix a p.1 + ((Real.sqrt t : ℝ) : ℂ) • gaussianEnsemble 2 N p.2) =
      fun p ↦ gaussianProfileMatrix a p.1 + gaussianProfileMatrix (fun _ _ ↦ t / (N : ℝ)) p.2 :=
    funext fun p ↦ by rw [gaussianProfileMatrix_const_eq_smul_gaussianEnsemble ht_pos.le p.2]
  have hmeas : Measurable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      gaussianProfileMatrix a p.1 + ((Real.sqrt t : ℝ) : ℂ) • gaussianEnsemble 2 N p.2) := by
    rw [hfun]; exact ((measurable_gaussianProfileMatrix a).comp measurable_fst).add
      ((measurable_gaussianProfileMatrix _).comp measurable_snd)
  exact ⟨hmeas.aemeasurable, by
    rw [hfun, gaussianProfileMatrix_add_map_eq ha_nn
      (fun _ _ ↦ div_nonneg ht_pos.le (Nat.cast_nonneg N)), hs_eq]⟩

/-! ### Section 2: Gaussian Poincaré inequality (real & complex) and Stein integration by parts -/

section GaussianPoincareAndStein

local notation "γ" => gaussianReal 0 1

private lemma deriv_update_eq_fderiv_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ι → ℝ) → E}
    (hf : ContDiff ℝ 1 f) (x : ι → ℝ) (i : ι) :
    deriv (fun s ↦ f (Function.update x i s)) (x i) = fderiv ℝ f x (Pi.single i 1) := by
  have h := (hf.differentiable one_ne_zero (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt
    (x i) (hasDerivAt_update x i (x i))
  simpa [Function.comp_def, Function.update_eq_self] using h.deriv

private lemma memLp_two_of_bdd_partial_derivs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {B : ℝ} (hf : ContDiff ℝ 1 f)
    (hB : ∀ x i, |fderiv ℝ f x (Pi.single i 1)| ≤ B) :
    MemLp f 2 (Measure.pi fun _ : ι ↦ γ) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  let B' : ℝ := max B 0
  have hB' : ∀ x i, |fderiv ℝ f x (Pi.single i 1)| ≤ B' := fun x i ↦
    (hB x i).trans (le_max_left _ _)
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hnorm : ∀ y : ι → ℝ, ‖fderiv ℝ f y‖ ≤ (Fintype.card ι : ℝ) * B' := fun y ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, Real.norm_eq_abs]
    calc |∑ i : ι, fderiv ℝ f y (v i • Pi.single i 1)|
        ≤ ∑ i : ι, |v i| * |fderiv ℝ f y (Pi.single i 1)| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ by rw [map_smul, smul_eq_mul, abs_mul])
      _ ≤ ∑ i : ι, ‖v‖ * B' := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (norm_le_pi_norm v i) (hB' y i) (abs_nonneg _) (norm_nonneg _)
      _ = (Fintype.card ι : ℝ) * B' * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hcoord (i : ι) : MemLp (fun x : ι → ℝ ↦ |x i|) 2 μ := by
    have h0 : MemLp (fun y : ℝ ↦ |y|) 2 γ :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm
    exact h0.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ γ) i)
  have hsum : MemLp (fun x : ι → ℝ ↦ ∑ i : ι, |x i|) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hcoord i
  have hdom : MemLp (fun x : ι → ℝ ↦ |f 0| + (Fintype.card ι : ℝ) * B' * ∑ i : ι, |x i|) 2 μ :=
    (memLp_const |f 0|).add (hsum.const_mul ((Fintype.card ι : ℝ) * B'))
  refine hdom.mono' hf.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f) (s := Set.univ)
    (fun y _ ↦ hf.differentiable one_ne_zero y) (fun y _ ↦ hnorm y)
    convex_univ (mem_univ 0) (mem_univ x)
  rw [sub_zero, Real.norm_eq_abs] at hmv
  have hxn : ‖x‖ ≤ ∑ i : ι, |x i| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)).mpr fun i ↦
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  have hfx : |f x| ≤ |f 0| + |f x - f 0| := by linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  calc |f x| ≤ |f 0| + (Fintype.card ι : ℝ) * B' * ‖x‖ := by linarith
    _ ≤ |f 0| + (Fintype.card ι : ℝ) * B' * ∑ i : ι, |x i| := by gcongr

private lemma integrable_fderiv_single_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {M : ℝ} (hg : ContDiff ℝ 1 g) (i : ι)
    (hgb : ∀ x, |fderiv ℝ g x (Pi.single i 1)| ≤ M) :
    Integrable (fun x ↦ fderiv ℝ g x (Pi.single i 1) ^ 2) (Measure.pi fun _ : ι ↦ γ) :=
  Integrable.of_bound
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2).aestronglyMeasurable
    (M ^ 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb x) 2)

/-- **Real Gaussian Poincaré inequality on a finite product of standard Gaussians.** -/
theorem integral_sub_integral_sq_le_sum_deriv_sq_gaussianPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hdb : ∃ B, ∀ x i, |deriv (fun s ↦ f (Function.update x i s)) (x i)| ≤ B) :
    ∫ x, (f x - ∫ y, f y ∂(Measure.pi fun _ : ι ↦ γ)) ^ 2 ∂(Measure.pi fun _ : ι ↦ γ) ≤
      ∑ i : ι, ∫ x, (deriv (fun s ↦ f (Function.update x i s)) (x i)) ^ 2
        ∂(Measure.pi fun _ : ι ↦ γ) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  obtain ⟨B, hB⟩ := hdb
  have hB' : ∀ x i, |fderiv ℝ f x (Pi.single i 1)| ≤ B := fun x i ↦ by
    simpa only [deriv_update_eq_fderiv_single hf] using hB x i
  have hfL : MemLp f 2 μ := memLp_two_of_bdd_partial_derivs hf hB'
  let φ (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ) + 1) * Real.arctan (t / ((n : ℝ) + 1))
  have hφd (n : ℕ) (t : ℝ) : HasDerivAt (φ n) (1 + (t / ((n : ℝ) + 1)) ^ 2)⁻¹ t := by
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (((Real.hasDerivAt_arctan (t / ((n : ℝ) + 1))).comp t
      ((hasDerivAt_id t).div_const _)).const_mul ((n : ℝ) + 1)).congr_deriv (by field_simp [hR.ne'])
  have hφ_cd (n : ℕ) : ContDiff ℝ 1 (φ n) :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const _))
  have hφ_abs (n : ℕ) (t : ℝ) : |φ n t| ≤ |t| := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ n) (s := Set.univ)
      (fun s _ ↦ (hφd n s).differentiableAt)
      (fun s _ ↦ by
        rw [(hφd n s).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (s / ((n : ℝ) + 1))]))
      convex_univ (mem_univ 0) (mem_univ t)
    simpa [φ, Real.arctan_zero] using hmv
  have hφ_lim (t : ℝ) : Tendsto (fun n : ℕ ↦ φ n t) atTop (𝓝 t) := by
    by_cases ht : t = 0
    · simp [φ, ht]
    · have h2 := ((Real.hasDerivAt_arctan 0).tendsto_slope_zero).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1))
          (Eventually.of_forall fun n : ℕ ↦ div_ne_zero ht (by positivity)))
      have h3 : Tendsto
          (fun n : ℕ ↦ t * (((n : ℝ) + 1) / t * Real.arctan (t / ((n : ℝ) + 1)))) atTop (𝓝 t) := by
        simpa using h2.const_mul t
      exact h3.congr fun n ↦ by simp only [φ]; field_simp [ht]
  have hbound (n : ℕ) : variance (φ n ∘ f) μ ≤
      ∑ i : ι, ∫ x, fderiv ℝ f x (Pi.single i 1) ^ 2 ∂μ := by
    have hRn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfn_d (x : ι → ℝ) (i : ι) :
        fderiv ℝ (φ n ∘ f) x (Pi.single i 1) =
          (1 + (f x / ((n : ℝ) + 1)) ^ 2)⁻¹ * fderiv ℝ f x (Pi.single i 1) := by
      have h1 := (hφd n (f x)).comp_hasFDerivAt x (hf.differentiable one_ne_zero x).hasFDerivAt
      simp [h1.fderiv, smul_eq_mul]
    have hfac (t : ℝ) : |(1 + (t / ((n : ℝ) + 1)) ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (t / ((n : ℝ) + 1))])
    have hdb_n : ∀ x i, |fderiv ℝ (φ n ∘ f) x (Pi.single i 1)| ≤ max B 0 := fun x i ↦ by
      rw [hfn_d, abs_mul]
      simpa using mul_le_mul (hfac (f x)) ((hB' x i).trans (le_max_left _ _))
        (abs_nonneg _) zero_le_one
    have hpoinc := variance_le_sum_integral_fderiv_sq_pi ((hφ_cd n).comp hf)
      ⟨((n : ℝ) + 1) * (Real.pi / 2), fun x ↦ by
        change |((n : ℝ) + 1) * Real.arctan (f x / ((n : ℝ) + 1))| ≤ _
        rw [abs_mul, abs_of_pos hRn]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
          (Real.arctan_lt_pi_div_two _).le⟩) hRn.le⟩
      ⟨max B 0, hdb_n⟩
    refine hpoinc.trans (Finset.sum_le_sum fun i _ ↦ integral_mono
      (integrable_fderiv_single_sq ((hφ_cd n).comp hf) i (fun x ↦ hdb_n x i))
      (integrable_fderiv_single_sq hf i (fun x ↦ (hB' x i).trans (le_max_left B 0)))
      fun x ↦ by
        rw [hfn_d, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by
          rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hfac (f x)) 2))
  have hfnL (n : ℕ) : MemLp (φ n ∘ f) 2 μ :=
    hfL.mono ((hφ_cd n).comp hf).continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Function.comp_apply, Real.norm_eq_abs, Real.norm_eq_abs]; exact hφ_abs n (f x))
  have hmean := tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
    (fun n ↦ ((hφ_cd n).comp hf).continuous.aestronglyMeasurable) (hfL.integrable one_le_two).norm
    (fun n ↦ ae_of_all _ fun x ↦ by change |φ n (f x)| ≤ |f x|; exact hφ_abs n (f x))
    (ae_of_all _ fun x ↦ hφ_lim (f x))
  have hsq := tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
    (fun n ↦ (((hφ_cd n).comp hf).continuous.pow 2).aestronglyMeasurable) hfL.integrable_sq
    (fun n ↦ ae_of_all _ fun x ↦ by
      change |(φ n (f x)) ^ 2| ≤ f x ^ 2
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hφ_abs n (f x)) 2)
    (ae_of_all _ fun x ↦ (hφ_lim (f x)).pow 2)
  have hvar : Tendsto (fun n : ℕ ↦ variance (φ n ∘ f) μ) atTop (𝓝 (variance f μ)) := by
    simp_rw [variance_eq_sub (hfnL _), variance_eq_sub hfL]; exact hsq.sub (hmean.pow 2)
  rw [← variance_eq_integral hfL.aemeasurable]
  simpa only [deriv_update_eq_fderiv_single hf] using
    le_of_tendsto hvar (Eventually.of_forall hbound)

/-- **Complex Gaussian Poincaré inequality on a finite product of standard Gaussians.** -/
theorem integral_norm_sub_integral_sq_le_sum_deriv_sq_gaussianPi {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → ℝ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hdb : ∃ B, ∀ x i, ‖deriv (fun s ↦ f (Function.update x i s)) (x i)‖ ≤ B) :
    ∫ x, ‖f x - ∫ y, f y ∂(Measure.pi fun _ : ι ↦ γ)‖ ^ 2 ∂(Measure.pi fun _ : ι ↦ γ) ≤
      ∑ i : ι, ∫ x, ‖deriv (fun s ↦ f (Function.update x i s)) (x i)‖ ^ 2
        ∂(Measure.pi fun _ : ι ↦ γ) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  obtain ⟨B, hB⟩ := hdb
  have hre_cd : ContDiff ℝ 1 (fun x ↦ (f x).re) := Complex.reCLM.contDiff.comp hf
  have him_cd : ContDiff ℝ 1 (fun x ↦ (f x).im) := Complex.imCLM.contDiff.comp hf
  have hd_part (L : ℂ →L[ℝ] ℝ) (x : ι → ℝ) (i : ι) :
      deriv (fun s ↦ L (f (Function.update x i s))) (x i) =
        L (deriv (fun s ↦ f (Function.update x i s)) (x i)) := by
    have h1 :=
      (hf.differentiable one_ne_zero (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt
        (x i) (hasDerivAt_update x i (x i))
    have h2 : HasDerivAt (fun s ↦ L (f (Function.update x i s)))
        (L (fderiv ℝ f (Function.update x i (x i)) (Pi.single i 1))) (x i) :=
      L.hasFDerivAt.comp_hasDerivAt (x i) h1
    rw [h2.deriv, show (fun s ↦ f (Function.update x i s)) = f ∘ Function.update x i from rfl,
      h1.deriv]
  have hd_re (x : ι → ℝ) (i : ι) :
      deriv (fun s ↦ (f (Function.update x i s)).re) (x i) =
        (deriv (fun s ↦ f (Function.update x i s)) (x i)).re := hd_part Complex.reCLM x i
  have hd_im (x : ι → ℝ) (i : ι) :
      deriv (fun s ↦ (f (Function.update x i s)).im) (x i) =
        (deriv (fun s ↦ f (Function.update x i s)) (x i)).im := hd_part Complex.imCLM x i
  have hreL : MemLp (fun x ↦ (f x).re) 2 μ := memLp_two_of_bdd_partial_derivs hre_cd fun x i ↦ by
    rw [← deriv_update_eq_fderiv_single hre_cd, hd_re]
    exact (Complex.abs_re_le_norm _).trans (hB x i)
  have himL : MemLp (fun x ↦ (f x).im) 2 μ := memLp_two_of_bdd_partial_derivs him_cd fun x i ↦ by
    rw [← deriv_update_eq_fderiv_single him_cd, hd_im]
    exact (Complex.abs_im_le_norm _).trans (hB x i)
  have hf_int : Integrable f μ :=
    ((hreL.integrable one_le_two).ofReal.add
      ((himL.integrable one_le_two).ofReal.mul_const Complex.I)).congr
      (ae_of_all _ fun x ↦ Complex.re_add_im (f x))
  have hnorm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hlhs : ∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ =
      (∫ x, ((f x).re - ∫ y, (f y).re ∂μ) ^ 2 ∂μ) +
        (∫ x, ((f x).im - ∫ y, (f y).im ∂μ) ^ 2 ∂μ) := by
    have hre_eq : (∫ y, f y ∂μ).re = ∫ y, (f y).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hf_int).symm
    have him_eq : (∫ y, f y ∂μ).im = ∫ y, (f y).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hf_int).symm
    simp_rw [hnorm_sq, Complex.sub_re, Complex.sub_im, hre_eq, him_eq]
    exact integral_add (hreL.sub (memLp_const _)).integrable_sq
      (himL.sub (memLp_const _)).integrable_sq
  have hrhs_term (i : ι) :
      ∫ x, ‖deriv (fun s ↦ f (Function.update x i s)) (x i)‖ ^ 2 ∂μ =
        (∫ x, deriv (fun s ↦ (f (Function.update x i s)).re) (x i) ^ 2 ∂μ) +
          (∫ x, deriv (fun s ↦ (f (Function.update x i s)).im) (x i) ^ 2 ∂μ) := by
    simp_rw [hnorm_sq, ← hd_re, ← hd_im]
    have hre_int :
        Integrable (fun x ↦ deriv (fun s ↦ (f (Function.update x i s)).re) (x i) ^ 2) μ := by
      simp_rw [deriv_update_eq_fderiv_single hre_cd]
      exact integrable_fderiv_single_sq hre_cd i fun x ↦ by
        rw [← deriv_update_eq_fderiv_single hre_cd, hd_re]
        exact ((Complex.abs_re_le_norm _).trans (hB x i)).trans (le_max_left B 0)
    have him_int :
        Integrable (fun x ↦ deriv (fun s ↦ (f (Function.update x i s)).im) (x i) ^ 2) μ := by
      simp_rw [deriv_update_eq_fderiv_single him_cd]
      exact integrable_fderiv_single_sq him_cd i fun x ↦ by
        rw [← deriv_update_eq_fderiv_single him_cd, hd_im]
        exact ((Complex.abs_im_le_norm _).trans (hB x i)).trans (le_max_left B 0)
    exact integral_add hre_int him_int
  rw [hlhs, Finset.sum_congr rfl fun i _ ↦ hrhs_term i, Finset.sum_add_distrib]
  exact add_le_add
    (integral_sub_integral_sq_le_sum_deriv_sq_gaussianPi hre_cd
      ⟨B, fun x i ↦ by rw [hd_re]; exact (Complex.abs_re_le_norm _).trans (hB x i)⟩)
    (integral_sub_integral_sq_le_sum_deriv_sq_gaussianPi him_cd
      ⟨B, fun x i ↦ by rw [hd_im]; exact (Complex.abs_im_le_norm _).trans (hB x i)⟩)

/-- Specialization of the complex Gaussian Poincaré inequality to `gaussianMatrixMeasure N`. -/
theorem integral_norm_sub_integral_sq_le_sum_deriv_sq_gaussianMatrixMeasure {N : ℕ}
    {f : (Fin N × Fin N → ℝ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hdb : ∃ B, ∀ g p, ‖deriv (fun s ↦ f (Function.update g p s)) (g p)‖ ≤ B) :
    ∫ g, ‖f g - ∫ h, f h ∂gaussianMatrixMeasure N‖ ^ 2 ∂gaussianMatrixMeasure N ≤
      ∑ p : Fin N × Fin N,
        ∫ g, ‖deriv (fun s ↦ f (Function.update g p s)) (g p)‖ ^ 2 ∂gaussianMatrixMeasure N := by
  rw [gaussianMatrixMeasure_def]
  exact integral_norm_sub_integral_sq_le_sum_deriv_sq_gaussianPi hf hdb

/-- **Coordinatewise complex Gaussian Stein integration by parts.** -/
theorem integral_coord_mul_eq_integral_deriv_gaussianPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℂ} (i : ι) (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x ↦ (x i : ℂ) * f x) (Measure.pi fun _ : ι ↦ γ))
    (hdf : Integrable (fun x ↦ deriv (fun s ↦ f (Function.update x i s)) (x i))
      (Measure.pi fun _ : ι ↦ γ)) :
    ∫ x, (x i : ℂ) * f x ∂(Measure.pi fun _ : ι ↦ γ) =
      ∫ x, deriv (fun s ↦ f (Function.update x i s)) (x i) ∂(Measure.pi fun _ : ι ↦ γ) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  rw [← TauCeti.integral_integral_update_pi (fun _ : ι ↦ γ) i hxf,
    ← TauCeti.integral_integral_update_pi (fun _ : ι ↦ γ) i hdf]
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ γ) i
  have hxf_ae : ∀ᵐ x ∂μ, Integrable (fun y : ℝ ↦ (y : ℂ) * f (Function.update x i y)) γ := by
    filter_upwards [(hmp.integrable_comp_of_integrable hxf).prod_right_ae] with x hx
    simpa [Function.update_self] using hx
  have hdf_ae :
      ∀ᵐ x ∂μ, Integrable (fun y : ℝ ↦ deriv (fun s ↦ f (Function.update x i s)) y) γ := by
    filter_upwards [(hmp.integrable_comp_of_integrable hdf).prod_right_ae] with x hx
    simpa [Function.update_self, Function.update_idem] using hx
  refine integral_congr_ae ?_
  filter_upwards [hxf_ae, hdf_ae] with x hxi hdi
  have hstein := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
    (E := ℂ) 0 1 (fun y : ℝ ↦ f (Function.update x i y))
    (fun y ↦ (hf (Function.update x i y)).comp y (hasDerivAt_update x i y).differentiableAt)
    (by simpa [sub_zero, Complex.real_smul] using hxi) hdi
  simpa [sub_zero, Complex.real_smul, Function.update_self, Function.update_idem] using hstein

end GaussianPoincareAndStein

/-! ### Section 3: Almost-sure simple spectrum via tridiagonal witness and discriminant locus -/

section DistinctEigenvalues

private def pathMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℂ) else 0

private lemma isHermitian_pathMatrix (N : ℕ) : (pathMatrix N).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, pathMatrix, Matrix.of_apply]
  by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · simp [h, h.symm]
  · simp [h, show ¬(j.val + 1 = i.val ∨ i.val + 1 = j.val) from fun hx ↦ h hx.symm]

private lemma pathMatrix_mulVec_eq_zero_of_zero_head {N : ℕ} {lam : ℂ} {w : Fin N → ℂ}
    (hw : pathMatrix N *ᵥ w = lam • w) (h0 : ∀ h : 0 < N, w ⟨0, h⟩ = 0) : w = 0 := by
  ext ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact h0 hk
    | succ m =>
      have hm : m < N := Nat.lt_of_succ_lt hk
      have hrow := congrFun hw ⟨m, hm⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, pathMatrix,
        Matrix.of_apply] at hrow
      have hsum : (∑ j : Fin N,
          (if m + 1 = j.val ∨ j.val + 1 = m then (1 : ℂ) else 0) * w j) = w ⟨m + 1, hk⟩ := by
        rw [Finset.sum_eq_single ⟨m + 1, hk⟩]
        · simp
        · intro j _ hj
          have hne : j.val ≠ m + 1 := fun h ↦ hj (Fin.ext h)
          by_cases hp : j.val + 1 = m
          · simp [ih j.val (by omega) j.isLt]
          · simp [hne.symm, hp]
        · simp
      rw [hsum, ih m (Nat.lt_succ_self m) hm] at hrow; simpa using hrow

private lemma injective_eigenvalues_pathMatrix (N : ℕ) :
    Function.Injective (isHermitian_pathMatrix N).eigenvalues := by
  let hA := isHermitian_pathMatrix N
  intro i j hij; by_contra hne
  have hN : 0 < N := Fin.pos i
  let ei := hA.eigenvectorBasis i; let ej := hA.eigenvectorBasis j
  let c1 : ℂ := ej.ofLp ⟨0, hN⟩; let c2 : ℂ := -ei.ofLp ⟨0, hN⟩
  have hvi : pathMatrix N *ᵥ ei.ofLp = (hA.eigenvalues i : ℂ) • ei.ofLp := by
    simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
  have hvj : pathMatrix N *ᵥ ej.ofLp = (hA.eigenvalues i : ℂ) • ej.ofLp := by
    rw [hij]; simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
  have hw_eig : pathMatrix N *ᵥ (c1 • ei.ofLp + c2 • ej.ofLp) =
      (hA.eigenvalues i : ℂ) • (c1 • ei.ofLp + c2 • ej.ofLp) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hvi, hvj, smul_add,
      smul_comm c1, smul_comm c2]
  have hcomb : c1 • ei + c2 • ej = 0 := WithLp.ofLp_injective 2 <|
    pathMatrix_mulVec_eq_zero_of_zero_head hw_eig (fun _ ↦ by simp [c1, c2]; ring)
  have hne' : j ≠ i := Ne.symm hne
  have hsum : ∑ k : Fin N,
      (if k = i then c1 else if k = j then c2 else 0) • hA.eigenvectorBasis k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then c1 else if k = j then c2 else 0) • hA.eigenvectorBasis k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
    rw [hrest, add_zero]
    simpa [hne'] using hcomb
  have hzero := Fintype.linearIndependent_iff.mp
    hA.eigenvectorBasis.orthonormal.linearIndependent _ hsum
  have hei0 : ∀ h : 0 < N, ei.ofLp ⟨0, h⟩ = 0 := fun _ ↦
    neg_eq_zero.mp (by simpa [hne', c2] using hzero j)
  have hei_zero : ei = 0 :=
    WithLp.ofLp_injective 2 (pathMatrix_mulVec_eq_zero_of_zero_head hvi hei0)
  have hnorm := hA.eigenvectorBasis.orthonormal.1 i
  rw [show hA.eigenvectorBasis i = ei from rfl, hei_zero, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma exists_array_gaussianProfileMatrix_eq_pathMatrix {N : ℕ}
    (a : Fin N → Fin N → ℝ) (hoff : ∀ i j, i ≠ j → 0 < a i j) :
    ∃ g₀ : Fin N × Fin N → ℝ, gaussianProfileMatrix a g₀ = pathMatrix N := by
  refine ⟨fun p ↦ if p.1.val + 1 = p.2.val then (Real.sqrt (a p.1 p.2 / 2))⁻¹ else 0, ?_⟩
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [gaussianProfileMatrix_apply_of_lt a _ hij]; simp only [pathMatrix, Matrix.of_apply]
    have hji_ne : j.val + 1 ≠ i.val := by omega
    by_cases hadj : i.val + 1 = j.val
    · have hne := (Real.sqrt_pos.mpr (half_pos (hoff i j hij.ne))).ne'
      simp only [hadj, true_or, ↓reduceIte, hji_ne, Complex.ofReal_zero, mul_zero, add_zero]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one]
    · simp [hadj, hji_ne]
  · simp [pathMatrix]
  · rw [gaussianProfileMatrix_apply_of_gt a _ hji]; simp only [pathMatrix, Matrix.of_apply]
    have hij_ne : i.val + 1 ≠ j.val := by omega
    by_cases hadj : j.val + 1 = i.val
    · have hne := (Real.sqrt_pos.mpr (half_pos (hoff j i hji.ne))).ne'
      simp only [hij_ne, hadj, or_true, ↓reduceIte, Complex.ofReal_zero, mul_zero, sub_zero]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one]
    · simp [hij_ne, hadj]

private def gaussianProfilePolyMatrix {N : ℕ} (a : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ) :=
  Matrix.of fun i j ↦
    if i = j then MvPolynomial.C ((Real.sqrt (a i i) : ℝ) : ℂ) * MvPolynomial.X (i, i)
    else if i < j then MvPolynomial.C ((Real.sqrt (a i j / 2) : ℝ) : ℂ) *
      (MvPolynomial.X (i, j) + MvPolynomial.C Complex.I * MvPolynomial.X (j, i))
    else MvPolynomial.C ((Real.sqrt (a j i / 2) : ℝ) : ℂ) *
      (MvPolynomial.X (j, i) - MvPolynomial.C Complex.I * MvPolynomial.X (i, j))

private def partMvPoly {ι : Type*} (L : ℂ →L[ℝ] ℝ) (P : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (L (P.coeff m))

private lemma eval_partMvPoly {ι : Type*} (L : ℂ →L[ℝ] ℝ)
    (hL_mul : ∀ (z : ℂ) (r : ℝ), L (z * (r : ℂ)) = L z * r)
    (P : MvPolynomial ι ℂ) (g : ι → ℝ) :
    MvPolynomial.eval g (partMvPoly L P) = L (MvPolynomial.eval (fun p ↦ (g p : ℂ)) P) := by
  rw [partMvPoly, map_sum, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : (∏ i ∈ m.support, (g i : ℂ) ^ m i) = ((m.prod fun n e ↦ g n ^ e : ℝ) : ℂ) := by
    rw [Finsupp.prod]; push_cast; rfl
  rw [hprod, hL_mul]

private lemma charpoly_eq_prod_eigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    A.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ)) := by
  have h1 := (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (Matrix.charpoly_monic A) IsAlgClosed.card_roots_eq_natDegree).symm
  rw [hA.roots_charpoly_eq_eigenvalues] at h1
  rw [h1, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

/-- **Almost-sure nonvanishing of the characteristic polynomial discriminant.** -/
theorem ae_charpoly_discr_ne_zero_gaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ)
    (hoff : ∀ i j, i ≠ j → 0 < a i j) :
    ∀ᵐ g ∂gaussianMatrixMeasure N, (gaussianProfileMatrix a g).charpoly.discr ≠ 0 := by
  let P : MvPolynomial (Fin N × Fin N) ℂ := (gaussianProfilePolyMatrix a).charpoly.discr
  have hP_eval (g : Fin N × Fin N → ℝ) :
      MvPolynomial.eval (fun p ↦ (g p : ℂ)) P = (gaussianProfileMatrix a g).charpoly.discr := by
    let φ : MvPolynomial (Fin N × Fin N) ℂ →+* ℂ := MvPolynomial.eval (fun p ↦ (g p : ℂ))
    have hmap : (gaussianProfilePolyMatrix a).map φ = gaussianProfileMatrix a g := by
      ext i j; simp only [Matrix.map_apply, gaussianProfilePolyMatrix, gaussianProfileMatrix_def,
        Matrix.of_apply, φ]; split_ifs <;> simp
    have hchar : (gaussianProfilePolyMatrix a).charpoly.map φ =
        (gaussianProfileMatrix a g).charpoly := by rw [← Matrix.charpoly_map, hmap]
    rw [← hchar, ← (Matrix.charpoly_monic (gaussianProfilePolyMatrix a)).discr_map φ]
  obtain ⟨g₀, hg₀⟩ := exists_array_gaussianProfileMatrix_eq_pathMatrix a hoff
  have hP_ne : MvPolynomial.eval (fun p ↦ (g₀ p : ℂ)) P ≠ 0 := by
    rw [hP_eval, hg₀, charpoly_eq_prod_eigenvalues (isHermitian_pathMatrix N),
      Polynomial.discr_prod_X_sub_C]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact pow_ne_zero 2 (sub_ne_zero.mpr (Complex.ofReal_injective.ne
      ((injective_eigenvalues_pathMatrix N).ne (ne_of_lt (Finset.mem_Ioi.mp hj)))))
  have hre_or_im : partMvPoly Complex.reCLM P ≠ 0 ∨ partMvPoly Complex.imCLM P ≠ 0 := by
    by_contra h; push Not at h; apply hP_ne; apply Complex.ext
    · change Complex.reCLM _ = 0
      rw [← eval_partMvPoly Complex.reCLM Complex.re_mul_ofReal P g₀, h.1, map_zero]
    · change Complex.imCLM _ = 0
      rw [← eval_partMvPoly Complex.imCLM Complex.im_mul_ofReal P g₀, h.2, map_zero]
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hnull :
      gaussianMatrixMeasure N {g | (gaussianProfileMatrix a g).charpoly.discr = 0} = 0 := by
    rw [gaussianMatrixMeasure_def]
    rcases hre_or_im with hre | him
    · refine measure_mono_null (fun g hg ↦ ?_)
        (MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ gaussianReal 0 1) _ hre)
      simp only [mem_ofPred_eq] at hg ⊢
      rw [eval_partMvPoly Complex.reCLM Complex.re_mul_ofReal, hP_eval, hg, map_zero]
    · refine measure_mono_null (fun g hg ↦ ?_)
        (MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ gaussianReal 0 1) _ him)
      simp only [mem_ofPred_eq] at hg ⊢
      rw [eval_partMvPoly Complex.imCLM Complex.im_mul_ofReal, hP_eval, hg, map_zero]
  exact compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hnull)

/-- **Almost-sure distinct eigenvalues.** Whenever all off-diagonal variances are strictly positive,
the decreasing eigenvalues `eigenvalues₀` of `gaussianProfileMatrix a g` are almost surely
injective. -/
theorem ae_injective_eigenvalues₀_gaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ)
    (hoff : ∀ i j, i ≠ j → 0 < a i j) :
    ∀ᵐ g ∂gaussianMatrixMeasure N,
      Function.Injective (isHermitian_gaussianProfileMatrix a g).eigenvalues₀ := by
  filter_upwards [ae_charpoly_discr_ne_zero_gaussianProfileMatrix a hoff] with g hg
  let hA := isHermitian_gaussianProfileMatrix a g
  have hprod : (gaussianProfileMatrix a g).charpoly =
      ∏ i : Fin (Fintype.card (Fin N)), (Polynomial.X - Polynomial.C (hA.eigenvalues₀ i : ℂ)) := by
    rw [charpoly_eq_prod_eigenvalues hA]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    rw [← e.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.IsHermitian.eigenvalues, e]
  rw [hprod, Polynomial.discr_prod_X_sub_C] at hg
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    exact (Finset.prod_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp hg) i (Finset.mem_univ i)))
      j (Finset.mem_Ioi.mpr hlt) (by rw [hij, sub_self, zero_pow two_ne_zero])
  · rfl
  · exfalso
    exact (Finset.prod_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp hg) j (Finset.mem_univ j)))
      i (Finset.mem_Ioi.mpr hgt) (by rw [hij, sub_self, zero_pow two_ne_zero])

/-- Almost-sure strict decrease of `eigenvalues₀` for `gaussianProfileMatrix a`. -/
theorem ae_strictAnti_eigenvalues₀_gaussianProfileMatrix {N : ℕ} (a : Fin N → Fin N → ℝ)
    (hoff : ∀ i j, i ≠ j → 0 < a i j) :
    ∀ᵐ g ∂gaussianMatrixMeasure N,
      StrictAnti (isHermitian_gaussianProfileMatrix a g).eigenvalues₀ := by
  filter_upwards [ae_injective_eigenvalues₀_gaussianProfileMatrix a hoff] with g hinj
  exact (isHermitian_gaussianProfileMatrix a g).eigenvalues₀_antitone.strictAnti_of_injective hinj

end DistinctEigenvalues

/-! ### Section 4: Complex matrix Stein IBP and diagonal sign-flip invariance -/

section MatrixSteinIBP

/-- Basis matrix `gaussianProfileMatrix a (Pi.single p 1)` corresponding to coordinate `p`. -/
def profileBasis {N : ℕ} (a : Fin N → Fin N → ℝ) (p : Fin N × Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  gaussianProfileMatrix a (Pi.single p 1)

theorem gaussianProfileMatrix_update {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) (s : ℝ) :
    gaussianProfileMatrix a (Function.update g p s) =
      gaussianProfileMatrix a g + (s - g p) • profileBasis a p := by
  have hup : Function.update g p s = g + (s - g p) • Pi.single p (1 : ℝ) := by
    ext q; by_cases h : q = p <;> simp [h]
  change gaussianProfileLinearMap a (Function.update g p s) =
    gaussianProfileLinearMap a g + (s - g p) • gaussianProfileLinearMap a (Pi.single p 1)
  rw [hup, map_add, map_smul]

theorem hasDerivAt_gaussianProfileMatrix_update {N : ℕ} (a : Fin N → Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    HasDerivAt (fun s : ℝ ↦ gaussianProfileMatrix a (Function.update g p s))
      (profileBasis a p) (g p) := by
  simp_rw [gaussianProfileMatrix_update a g p]
  simpa using (((hasDerivAt_id (g p)).sub_const (g p)).smul_const (profileBasis a p)).const_add
    (gaussianProfileMatrix a g)

theorem profileBasis_apply_combo {N : ℕ} {a : Fin N → Fin N → ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v) (i j u v : Fin N) :
    (if i = j then ((Real.sqrt (a i i) : ℝ) : ℂ) * profileBasis a (i, i) u v
      else if i < j then
        ((Real.sqrt (a i j / 2) : ℝ) : ℂ) *
          (profileBasis a (i, j) u v + Complex.I * profileBasis a (j, i) u v)
      else
        ((Real.sqrt (a j i / 2) : ℝ) : ℂ) *
          (profileBasis a (j, i) u v - Complex.I * profileBasis a (i, j) u v)) =
      if u = j ∧ v = i then (a i j : ℂ) else 0 := by
  have hsq (x : ℝ) (hx : 0 ≤ x) :
      ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  have hI : (1 : ℂ) - Complex.I * Complex.I = 2 := by rw [Complex.I_mul_I]; ring
  unfold profileBasis
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte]
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hne : ¬(u = j ∧ v = i) := fun h ↦ absurd (h.1 ▸ h.2 ▸ huv) hij.not_gt
      have h3 : ¬(v = i ∧ u = j) := fun h ↦ absurd (h.1 ▸ h.2 ▸ huv) hij.not_gt
      simp only [gaussianProfileMatrix_apply_of_lt a _ huv, hne, ↓reduceIte, Pi.single_apply,
        Prod.mk.injEq, h3]
      by_cases h1 : u = i ∧ v = j
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc ((Real.sqrt (a u v / 2) : ℝ) : ℂ) * (((Real.sqrt (a u v / 2) : ℝ) : ℂ) *
                (1 + Complex.I * 0) + Complex.I * (((Real.sqrt (a u v / 2) : ℝ) : ℂ) *
                (0 + Complex.I * 1)))
            = ((Real.sqrt (a u v / 2) : ℝ) : ℂ) * ((Real.sqrt (a u v / 2) : ℝ) : ℂ) *
                (1 + Complex.I * Complex.I) := by ring
          _ = 0 := by rw [hI2]; ring
      · have h4 : ¬(v = j ∧ u = i) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp [h1, h4]
    · have hne : ¬(u = j ∧ u = i) := fun h ↦ hij.ne (h.2.symm.trans h.1)
      have h1 : (u, u) ≠ (i, j) := fun h ↦ hij.ne ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      have h2 : (u, u) ≠ (j, i) := fun h ↦ hij.ne ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
      simp [hne, h1, h2]
    · simp only [gaussianProfileMatrix_apply_of_gt a _ hvu, Pi.single_apply, Prod.mk.injEq]
      by_cases h1 : u = j ∧ v = i
      · rcases h1 with ⟨rfl, rfl⟩
        have h2 : ¬(v = u ∧ u = v) := fun h ↦ hij.ne h.1
        have h3 : ¬(u = v ∧ v = u) := fun h ↦ hij.ne h.2
        have hsq2 := hsq (a v u / 2) (div_nonneg (hnn v u) zero_le_two)
        simp only [and_self, ↓reduceIte, h2, h3, Complex.ofReal_one, Complex.ofReal_zero]
        calc ((Real.sqrt (a v u / 2) : ℝ) : ℂ) * (((Real.sqrt (a v u / 2) : ℝ) : ℂ) *
                (1 - Complex.I * 0) + Complex.I * (((Real.sqrt (a v u / 2) : ℝ) : ℂ) *
                (0 - Complex.I * 1)))
            = ((Real.sqrt (a v u / 2) : ℝ) : ℂ) * ((Real.sqrt (a v u / 2) : ℝ) : ℂ) *
                (1 - Complex.I * Complex.I) := by ring
          _ = (a v u : ℂ) := by rw [hsq2, hI]; push_cast; ring
      · have h2 : ¬(v = i ∧ u = j) := fun h ↦ h1 ⟨h.2, h.1⟩
        have h3 : ¬(v = j ∧ u = i) := fun h ↦ absurd (h.1 ▸ h.2 ▸ hvu) hij.not_gt
        have h4 : ¬(u = i ∧ v = j) := fun h ↦ h3 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]
  · simp only [↓reduceIte]
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have h1 : ¬(u = i ∧ v = i) := fun h ↦ huv.ne (h.1.trans h.2.symm)
      have h2 : ¬(v = i ∧ u = i) := fun h ↦ huv.ne (h.2.trans h.1.symm)
      simp [huv, h1, h2, Prod.mk.injEq]
    · by_cases hu : u = i
      · subst hu; simp [hsq _ (hnn u u)]
      · simp [hu]
    · have h1 : ¬(u = i ∧ v = i) := fun h ↦ hvu.ne' (h.1.trans h.2.symm)
      have h2 : ¬(v = i ∧ u = i) := fun h ↦ hvu.ne' (h.2.trans h.1.symm)
      simp [hvu, h1, h2, Prod.mk.injEq]
  · simp only [hji.ne', hji.not_gt, ↓reduceIte]
    rcases lt_trichotomy u v with huv | rfl | hvu
    · simp only [gaussianProfileMatrix_apply_of_lt a _ huv, Pi.single_apply, Prod.mk.injEq]
      by_cases h1 : u = j ∧ v = i
      · rcases h1 with ⟨rfl, rfl⟩
        have h2 : ¬(u = v ∧ v = u) := fun h ↦ huv.ne h.1
        have h3 : ¬(v = u ∧ u = v) := fun h ↦ huv.ne h.2
        have hsq2 := hsq (a u v / 2) (div_nonneg (hnn u v) zero_le_two)
        simp only [and_self, ↓reduceIte, h2, h3, Complex.ofReal_one, Complex.ofReal_zero]
        calc ((Real.sqrt (a u v / 2) : ℝ) : ℂ) * (((Real.sqrt (a u v / 2) : ℝ) : ℂ) *
                (1 + Complex.I * 0) - Complex.I * (((Real.sqrt (a u v / 2) : ℝ) : ℂ) *
                (0 + Complex.I * 1)))
            = ((Real.sqrt (a u v / 2) : ℝ) : ℂ) * ((Real.sqrt (a u v / 2) : ℝ) : ℂ) *
                (1 - Complex.I * Complex.I) := by ring
          _ = (a v u : ℂ) := by rw [hsq2, hI, hsym v u]; push_cast; ring
      · have h2 : ¬(v = j ∧ u = i) := fun h ↦ absurd (h.1 ▸ h.2 ▸ huv) hji.not_gt
        have h3 : ¬(u = i ∧ v = j) := fun h ↦ h2 ⟨h.2, h.1⟩
        have h4 : ¬(v = i ∧ u = j) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]
    · have hne : ¬(u = j ∧ u = i) := fun h ↦ hji.ne (h.1.symm.trans h.2)
      have h1 : (u, u) ≠ (j, i) := fun h ↦ hji.ne ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      have h2 : (u, u) ≠ (i, j) := fun h ↦ hji.ne ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
      simp [hne, h1, h2]
    · have hne : ¬(u = j ∧ v = i) := fun h ↦ absurd (h.1 ▸ h.2 ▸ hvu) hji.not_gt
      have h3 : ¬(v = i ∧ u = j) := fun h ↦ hne ⟨h.2, h.1⟩
      simp only [gaussianProfileMatrix_apply_of_gt a _ hvu, hne, ↓reduceIte, Pi.single_apply,
        Prod.mk.injEq, h3]
      by_cases h1 : v = j ∧ u = i
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc ((Real.sqrt (a v u / 2) : ℝ) : ℂ) * (((Real.sqrt (a v u / 2) : ℝ) : ℂ) *
                (1 - Complex.I * 0) - Complex.I * (((Real.sqrt (a v u / 2) : ℝ) : ℂ) *
                (0 - Complex.I * 1)))
            = ((Real.sqrt (a v u / 2) : ℝ) : ℂ) * ((Real.sqrt (a v u / 2) : ℝ) : ℂ) *
                (1 + Complex.I * Complex.I) := by ring
          _ = 0 := by rw [hI2]; ring
      · have h5 : ¬(u = i ∧ v = j) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp [h1, h5]

/-- Wirtinger-style complex directional derivative paired with `gaussianProfileMatrix a g i j`. -/
def profileComplexDeriv {N : ℕ} (a : Fin N → Fin N → ℝ)
    (F : (Fin N × Fin N → ℝ) → ℂ) (g : Fin N × Fin N → ℝ) (i j : Fin N) : ℂ :=
  if i = j then
    ((Real.sqrt (a i i) : ℝ) : ℂ) * deriv (fun s ↦ F (Function.update g (i, i) s)) (g (i, i))
  else if i < j then
    ((Real.sqrt (a i j / 2) : ℝ) : ℂ) *
      (deriv (fun s ↦ F (Function.update g (i, j) s)) (g (i, j)) +
        Complex.I * deriv (fun s ↦ F (Function.update g (j, i) s)) (g (j, i)))
  else
    ((Real.sqrt (a j i / 2) : ℝ) : ℂ) *
      (deriv (fun s ↦ F (Function.update g (j, i) s)) (g (j, i)) -
        Complex.I * deriv (fun s ↦ F (Function.update g (i, j) s)) (g (i, j)))

theorem profileComplexDeriv_def {N : ℕ} (a : Fin N → Fin N → ℝ)
    (F : (Fin N × Fin N → ℝ) → ℂ) (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    profileComplexDeriv a F g i j =
      if i = j then
        ((Real.sqrt (a i i) : ℝ) : ℂ) *
          deriv (fun s ↦ F (Function.update g (i, i) s)) (g (i, i))
      else if i < j then
        ((Real.sqrt (a i j / 2) : ℝ) : ℂ) *
          (deriv (fun s ↦ F (Function.update g (i, j) s)) (g (i, j)) +
            Complex.I * deriv (fun s ↦ F (Function.update g (j, i) s)) (g (j, i)))
      else
        ((Real.sqrt (a j i / 2) : ℝ) : ℂ) *
          (deriv (fun s ↦ F (Function.update g (j, i) s)) (g (j, i)) -
            Complex.I * deriv (fun s ↦ F (Function.update g (i, j) s)) (g (i, j))) := by
  unfold profileComplexDeriv; rfl

/-- **Complex Hermitian matrix Stein integration by parts.** -/
theorem integral_gaussianProfileMatrix_mul_eq {N : ℕ} (a : Fin N → Fin N → ℝ)
    {F : (Fin N × Fin N → ℝ) → ℂ} (i j : Fin N) (hF : Differentiable ℝ F)
    (hxf : ∀ p, Integrable (fun g ↦ (g p : ℂ) * F g) (gaussianMatrixMeasure N))
    (hdf : ∀ p, Integrable (fun g ↦ deriv (fun s ↦ F (Function.update g p s)) (g p))
      (gaussianMatrixMeasure N)) :
    ∫ g, gaussianProfileMatrix a g i j * F g ∂gaussianMatrixMeasure N =
      ∫ g, profileComplexDeriv a F g i j ∂gaussianMatrixMeasure N := by
  have hstein (p : Fin N × Fin N) :
      ∫ g, (g p : ℂ) * F g ∂gaussianMatrixMeasure N =
        ∫ g, deriv (fun s ↦ F (Function.update g p s)) (g p) ∂gaussianMatrixMeasure N := by
    rw [gaussianMatrixMeasure_def]
    exact integral_coord_mul_eq_integral_deriv_gaussianPi p hF
      (by simpa [gaussianMatrixMeasure_def] using hxf p)
      (by simpa [gaussianMatrixMeasure_def] using hdf p)
  unfold profileComplexDeriv
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte, gaussianProfileMatrix_apply_of_lt a _ hij]
    have hmul : (fun g ↦ ((Real.sqrt (a i j / 2) : ℝ) : ℂ) *
        ((g (i, j) : ℂ) + Complex.I * (g (j, i) : ℂ)) * F g) =
      fun g ↦ ((Real.sqrt (a i j / 2) : ℝ) : ℂ) *
        ((g (i, j) : ℂ) * F g + Complex.I * ((g (j, i) : ℂ) * F g)) := by ext g; ring
    rw [hmul, integral_const_mul, integral_const_mul,
      integral_add (hxf (i, j)) ((hxf (j, i)).const_mul Complex.I),
      integral_add (hdf (i, j)) ((hdf (j, i)).const_mul Complex.I),
      integral_const_mul, integral_const_mul, hstein (i, j), hstein (j, i)]
  · simp only [↓reduceIte, gaussianProfileMatrix_apply_self]
    have hmul : (fun g ↦ (((Real.sqrt (a i i) * g (i, i) : ℝ) : ℂ) * F g)) =
      fun g ↦ ((Real.sqrt (a i i) : ℝ) : ℂ) * ((g (i, i) : ℂ) * F g) := by
      ext g; push_cast; ring
    rw [hmul, integral_const_mul, integral_const_mul, hstein (i, i)]
  · simp only [hji.ne', hji.not_gt, ↓reduceIte, gaussianProfileMatrix_apply_of_gt a _ hji]
    have hmul : (fun g ↦ ((Real.sqrt (a j i / 2) : ℝ) : ℂ) *
        ((g (j, i) : ℂ) - Complex.I * (g (i, j) : ℂ)) * F g) =
      fun g ↦ ((Real.sqrt (a j i / 2) : ℝ) : ℂ) *
        ((g (j, i) : ℂ) * F g - Complex.I * ((g (i, j) : ℂ) * F g)) := by ext g; ring
    rw [hmul, integral_const_mul, integral_const_mul,
      integral_sub (hxf (j, i)) ((hxf (i, j)).const_mul Complex.I),
      integral_sub (hdf (j, i)) ((hdf (i, j)).const_mul Complex.I),
      integral_const_mul, integral_const_mul, hstein (j, i), hstein (i, j)]

theorem profileComplexDeriv_entry {N : ℕ} {a : Fin N → Fin N → ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (g : Fin N × Fin N → ℝ) (i j u v : Fin N) :
    profileComplexDeriv a (fun h ↦ gaussianProfileMatrix a h u v) g i j =
      if u = j ∧ v = i then (a i j : ℂ) else 0 := by
  have hd (p : Fin N × Fin N) :
      deriv (fun s ↦ gaussianProfileMatrix a (Function.update g p s) u v) (g p) =
        profileBasis a p u v := by
    let eUVL : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M ↦ M u v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eUV : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ := eUVL.toContinuousLinearMap
    exact (eUV.hasFDerivAt.comp_hasDerivAt (g p)
      (hasDerivAt_gaussianProfileMatrix_update a g p)).deriv
  unfold profileComplexDeriv; simp_rw [hd]; exact profileBasis_apply_combo hsym hnn i j u v

theorem profileComplexDeriv_finset_prod {N : ℕ} {ι : Type*} [DecidableEq ι]
    (a : Fin N → Fin N → ℝ) (s : Finset ι) (F : ι → (Fin N × Fin N → ℝ) → ℂ)
    (g : Fin N × Fin N → ℝ) (i j : Fin N) (hF : ∀ t ∈ s, DifferentiableAt ℝ (F t) g) :
    profileComplexDeriv a (fun h ↦ ∏ t ∈ s, F t h) g i j =
      ∑ t ∈ s, profileComplexDeriv a (F t) g i j * ∏ r ∈ s.erase t, F r g := by
  have hdp (p : Fin N × Fin N) :
      deriv (fun r ↦ ∏ t ∈ s, F t (Function.update g p r)) (g p) =
        ∑ t ∈ s, deriv (fun r ↦ F t (Function.update g p r)) (g p) * ∏ q ∈ s.erase t, F q g := by
    have hd1 (t : ι) (ht : t ∈ s) :
        DifferentiableAt ℝ (fun r ↦ F t (Function.update g p r)) (g p) := by
      have hFt : DifferentiableAt ℝ (F t) (Function.update g p (g p)) := by
        simpa [Function.update_eq_self] using hF t ht
      exact hFt.comp (g p) (hasDerivAt_update g p (g p)).differentiableAt
    have hprod := (HasDerivAt.fun_finsetProd fun t ht ↦ (hd1 t ht).hasDerivAt).deriv
    simpa [Function.update_eq_self, smul_eq_mul, mul_comm] using hprod
  unfold profileComplexDeriv; simp_rw [hdp]
  split_ifs <;> simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
    exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Moment integrability of `(1 + ‖g‖) ^ m` under `gaussianMatrixMeasure N`. -/
theorem integrable_norm_pow_gaussianMatrixMeasure {N : ℕ} (m : ℕ) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ (1 + ‖g‖) ^ m) (gaussianMatrixMeasure N) := by
  rw [gaussianMatrixMeasure_def]
  let μ : Measure (Fin N × Fin N → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hcoord (p : Fin N × Fin N) : MemLp (fun g : Fin N × Fin N → ℝ ↦ |g p|)
      (max 1 m : ℝ≥0∞) μ :=
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) (max 1 m) (by simp)).norm).comp_measurePreserving
      (measurePreserving_eval _ p)
  have h1 : MemLp (fun g : Fin N × Fin N → ℝ ↦ 1 + ∑ p : Fin N × Fin N, |g p|)
      (max 1 m : ℝ≥0∞) μ :=
    (memLp_const 1).add (memLp_finsetSum Finset.univ fun p _ ↦ hcoord p)
  have hpow : Integrable (fun g : Fin N × Fin N → ℝ ↦ (1 + ∑ p : Fin N × Fin N, |g p|) ^ m) μ := by
    cases m with
    | zero => simp
    | succ k =>
      have hm : (max 1 (k + 1 : ℕ) : ℝ≥0∞) = ((k + 1 : ℕ) : ℝ≥0∞) := by simp
      rw [hm] at h1
      exact (h1.integrable_norm_pow (Nat.succ_ne_zero k)).congr (ae_of_all _ fun g ↦ by
        simp [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ∑ p : Fin N × Fin N, |g p|)])
  refine hpow.mono' (by fun_prop) (ae_of_all _ fun g ↦ ?_)
  have hgn : ‖g‖ ≤ ∑ p : Fin N × Fin N, |g p| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun p ↦
      Finset.single_le_sum (fun q _ ↦ abs_nonneg (g q)) (Finset.mem_univ p)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by linarith) m

/-- Finite products of entries of `gaussianProfileMatrix a g` are integrable. -/
theorem integrable_prod_gaussianProfileMatrix {N : ℕ} {ι : Type*}
    (a : Fin N → Fin N → ℝ) (s : Finset ι) (u v : ι → Fin N) :
    Integrable (fun g ↦ ∏ t ∈ s, gaussianProfileMatrix a g (u t) (v t))
      (gaussianMatrixMeasure N) := by
  let L := (gaussianProfileLinearMap a).toContinuousLinearMap
  have hcont : Continuous (fun g ↦ ∏ t ∈ s, gaussianProfileMatrix a g (u t) (v t)) := by
    have hc (t : ι) : Continuous (fun g ↦ gaussianProfileMatrix a g (u t) (v t)) :=
      (continuous_apply_apply (u t) (v t)).comp (continuous_gaussianProfileMatrix a)
    fun_prop
  refine ((integrable_norm_pow_gaussianMatrixMeasure (N := N) s.card).const_mul
    (‖L‖ ^ s.card)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [norm_prod]
  calc ∏ t ∈ s, ‖gaussianProfileMatrix a g (u t) (v t)‖
      ≤ ∏ _t ∈ s, (‖L‖ * (1 + ‖g‖)) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦
        (Matrix.norm_apply_le_l2_opNorm _ _ _).trans <|
          (L.le_opNorm g).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    _ = ‖L‖ ^ s.card * (1 + ‖g‖) ^ s.card := by rw [Finset.prod_const, mul_pow]

/-- Diagonal sign-flip conjugation `D * A * D` (`D = diag(σ)` with `σ i ∈ {-1, 1}`) preserves
`gaussianMatrixMeasure N` via coordinatewise sign flips. -/
theorem measurePreserving_signFlip_gaussianMatrixMeasure {N : ℕ} (s : Fin N → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    MeasurePreserving (fun g : Fin N × Fin N → ℝ ↦ fun p ↦ s p.1 * s p.2 * g p)
      (gaussianMatrixMeasure N) (gaussianMatrixMeasure N) := by
  rw [gaussianMatrixMeasure_def]
  have h1 (p : Fin N × Fin N) :
      MeasurePreserving (fun x : ℝ ↦ s p.1 * s p.2 * x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; have hsq : (s p.1 * s p.2) ^ 2 = 1 := by
        rcases hs p.1 with h1 | h1 <;> rcases hs p.2 with h2 | h2 <;> simp [h1, h2]
      simp [hsq]
  simpa using MeasureTheory.measurePreserving_pi _ _ h1

theorem gaussianProfileMatrix_signFlip {N : ℕ} (a : Fin N → Fin N → ℝ) (s : Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) :
    gaussianProfileMatrix a (fun p ↦ s p.1 * s p.2 * g p) =
      Matrix.diagonal (fun i ↦ (s i : ℂ)) * gaussianProfileMatrix a g *
        Matrix.diagonal (fun i ↦ (s i : ℂ)) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [gaussianProfileMatrix_apply_of_lt a _ hij]; push_cast; ring
  · simp only [gaussianProfileMatrix_apply_self]; push_cast; ring
  · simp only [gaussianProfileMatrix_apply_of_gt a _ hji]; push_cast; ring

/-- Fixed-point-free involutions on `s ⊆ α`, represented as permutations fixing `sᶜ`. -/
def IsPairingPerm {α : Type} (s : Finset α) (π : Equiv.Perm α) : Prop :=
  (∀ t ∈ s, π t ∈ s ∧ π (π t) = t ∧ π t ≠ t) ∧ (∀ t ∉ s, π t = t)

theorem isPairingPerm_def {α : Type} (s : Finset α) (π : Equiv.Perm α) :
    IsPairingPerm s π ↔ (∀ t ∈ s, π t ∈ s ∧ π (π t) = t ∧ π t ≠ t) ∧ (∀ t ∉ s, π t = t) := by
  unfold IsPairingPerm; rfl

instance decIsPairingPerm {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (π : Equiv.Perm α) : Decidable (IsPairingPerm s π) :=
  decidable_of_iff' _ (isPairingPerm_def s π)

/-- Finset of all fixed-point-free involutions on `s ⊆ α`. -/
def pairingPerms {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) :
    Finset (Equiv.Perm α) :=
  Finset.univ.filter (IsPairingPerm s)

theorem mem_pairingPerms {α : Type} [Fintype α] [DecidableEq α] (s : Finset α)
    (π : Equiv.Perm α) : π ∈ pairingPerms s ↔ IsPairingPerm s π := by
  unfold pairingPerms; simp

/-- **Complex Gaussian Wick formula** for finite products of entries of
`gaussianProfileMatrix a`. -/
theorem integral_prod_gaussianProfileMatrix_eq_sum_pairings {N : ℕ} {α : Type}
    [Fintype α] [DecidableEq α] {a : Fin N → Fin N → ℝ}
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (u v : α → Fin N) (s : Finset α) :
    ∫ g, ∏ t ∈ s, gaussianProfileMatrix a g (u t) (v t) ∂gaussianMatrixMeasure N =
      ∑ π ∈ pairingPerms s,
        if ∀ t ∈ s, u t = v (π t) ∧ v t = u (π t)
        then ((∏ t ∈ s, Real.sqrt (a (u t) (v t)) : ℝ) : ℂ) else 0 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hs : s = ∅
    · subst hs
      have hp : pairingPerms (∅ : Finset α) = {1} := by
        ext π; simp [mem_pairingPerms, isPairingPerm_def, Equiv.ext_iff]
      simp [hp]
    · obtain ⟨t₀, ht₀⟩ := Finset.ne_empty_iff_nonempty.mp hs
      let s' : Finset α := s.erase t₀
      simp_rw [← Finset.mul_prod_erase s (fun t ↦ gaussianProfileMatrix a _ (u t) (v t)) ht₀]
      have hdiff_entry (t : α) :
          Differentiable ℝ (fun g ↦ gaussianProfileMatrix a g (u t) (v t)) := by
        let L : (Fin N × Fin N → ℝ) →ₗ[ℝ] ℂ :=
          { toFun := fun h ↦ gaussianProfileMatrix a h (u t) (v t)
            map_add' := fun h₁ h₂ ↦ by
              change (gaussianProfileLinearMap a (h₁ + h₂)) (u t) (v t) = _; rw [map_add]; rfl
            map_smul' := fun c h ↦ by
              change (gaussianProfileLinearMap a (c • h)) (u t) (v t) = _; rw [map_smul]; rfl }
        exact L.toContinuousLinearMap.differentiable
      have hF_diff : Differentiable ℝ (fun g ↦ ∏ t ∈ s', gaussianProfileMatrix a g (u t) (v t)) :=
        fun g ↦ (HasFDerivAt.finsetProd fun t _ ↦ (hdiff_entry t g).hasFDerivAt).differentiableAt
      have hxf (p : Fin N × Fin N) : Integrable
          (fun g ↦ (g p : ℂ) * ∏ t ∈ s', gaussianProfileMatrix a g (u t) (v t))
          (gaussianMatrixMeasure N) := by
        let L := (gaussianProfileLinearMap a).toContinuousLinearMap
        have hcont : Continuous
            (fun g ↦ (g p : ℂ) * ∏ t ∈ s', gaussianProfileMatrix a g (u t) (v t)) := by
          have hc (t : α) : Continuous (fun g ↦ gaussianProfileMatrix a g (u t) (v t)) :=
            (continuous_apply_apply (u t) (v t)).comp (continuous_gaussianProfileMatrix a)
          fun_prop
        refine ((integrable_norm_pow_gaussianMatrixMeasure (N := N) (s'.card + 1)).const_mul
            (‖L‖ ^ s'.card)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
        have hgp : |g p| ≤ 1 + ‖g‖ := by linarith [norm_le_pi_norm g p, Real.norm_eq_abs (g p)]
        have hpr : ∏ t ∈ s', ‖gaussianProfileMatrix a g (u t) (v t)‖ ≤
            ‖L‖ ^ s'.card * (1 + ‖g‖) ^ s'.card := by
          calc _ ≤ ∏ _t ∈ s', (‖L‖ * (1 + ‖g‖)) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun t _ ↦ (Matrix.norm_apply_le_l2_opNorm _ _ _).trans <|
                  (L.le_opNorm g).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
            _ = ‖L‖ ^ s'.card * (1 + ‖g‖) ^ s'.card := by rw [Finset.prod_const, mul_pow]
        calc |g p| * ∏ t ∈ s', ‖gaussianProfileMatrix a g (u t) (v t)‖
            ≤ (1 + ‖g‖) * (‖L‖ ^ s'.card * (1 + ‖g‖) ^ s'.card) :=
              mul_le_mul hgp hpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
          _ = ‖L‖ ^ s'.card * (1 + ‖g‖) ^ (s'.card + 1) := by rw [pow_succ]; ring
      have hdf (p : Fin N × Fin N) : Integrable (fun g ↦
          deriv (fun r ↦ ∏ t ∈ s', gaussianProfileMatrix a (Function.update g p r) (u t) (v t))
            (g p)) (gaussianMatrixMeasure N) := by
        have hder (g : Fin N × Fin N → ℝ) :
            deriv (fun r ↦ ∏ t ∈ s', gaussianProfileMatrix a (Function.update g p r) (u t) (v t))
              (g p) = ∑ t ∈ s', profileBasis a p (u t) (v t) *
                ∏ r ∈ s'.erase t, gaussianProfileMatrix a g (u r) (v r) := by
          have hd1 (t : α) : HasDerivAt
              (fun r : ℝ ↦ gaussianProfileMatrix a (Function.update g p r) (u t) (v t))
              (profileBasis a p (u t) (v t)) (g p) := by
            let eUV : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
              { toFun := fun M ↦ M (u t) (v t), map_add' := fun _ _ ↦ rfl,
                map_smul' := fun _ _ ↦ rfl }
            exact eUV.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (g p)
              (hasDerivAt_gaussianProfileMatrix_update a g p)
          have hp := (HasDerivAt.fun_finsetProd (u := s') fun t _ ↦ hd1 t).deriv
          simpa [Function.update_eq_self, smul_eq_mul, mul_comm] using hp
        simp_rw [hder]
        exact integrable_finsetSum s' fun t _ ↦
          (integrable_prod_gaussianProfileMatrix a (s'.erase t) u v).const_mul _
      rw [integral_gaussianProfileMatrix_mul_eq a (u t₀) (v t₀) hF_diff hxf hdf]
      have hcd (g : Fin N × Fin N → ℝ) :
          profileComplexDeriv a (fun h ↦ ∏ t ∈ s', gaussianProfileMatrix a h (u t) (v t)) g
              (u t₀) (v t₀) =
            ∑ b ∈ s', (if u t₀ = v b ∧ v t₀ = u b then (a (u t₀) (v t₀) : ℂ) else 0) *
              ∏ r ∈ s'.erase b, gaussianProfileMatrix a g (u r) (v r) := by
        rw [profileComplexDeriv_finset_prod a s' _ g (u t₀) (v t₀) (fun t _ ↦ hdiff_entry t g)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [profileComplexDeriv_entry hsym hnn g (u t₀) (v t₀) (u b) (v b)]
        have heq : (u b = v t₀ ∧ v b = u t₀) ↔ (u t₀ = v b ∧ v t₀ = u b) := by tauto
        simp [heq]
      simp_rw [hcd]
      rw [integral_finsetSum s' fun b _ ↦
        (integrable_prod_gaussianProfileMatrix a (s'.erase b) u v).const_mul _]
      simp_rw [integral_const_mul]
      have hcard_lt (b : α) (hb : b ∈ s') : (s'.erase b).card < n :=
        (Finset.card_erase_lt_of_mem hb).trans (hn ▸ Finset.card_erase_lt_of_mem ht₀)
      have hstep :
          (∑ b ∈ s', (if u t₀ = v b ∧ v t₀ = u b then (a (u t₀) (v t₀) : ℂ) else 0) *
            ∫ g, ∏ r ∈ s'.erase b, gaussianProfileMatrix a g (u r) (v r)
              ∂gaussianMatrixMeasure N) =
          ∑ b ∈ s', ∑ π' ∈ pairingPerms (s'.erase b),
            (if u t₀ = v b ∧ v t₀ = u b then (a (u t₀) (v t₀) : ℂ) else 0) *
              (if ∀ t ∈ s'.erase b, u t = v (π' t) ∧ v t = u (π' t)
                then ((∏ t ∈ s'.erase b, Real.sqrt (a (u t) (v t)) : ℝ) : ℂ) else 0) :=
        Finset.sum_congr rfl fun b hb ↦ by
          rw [ih _ (hcard_lt b hb) (s'.erase b) rfl, Finset.mul_sum]
      rw [hstep]
      refine Eq.trans (Finset.sum_sigma s' (fun b ↦ pairingPerms (s'.erase b))
        (fun p ↦ (if u t₀ = v p.1 ∧ v t₀ = u p.1 then (a (u t₀) (v t₀) : ℂ) else 0) *
          (if ∀ t ∈ s'.erase p.1, u t = v (p.2 t) ∧ v t = u (p.2 t)
            then ((∏ t ∈ s'.erase p.1, Real.sqrt (a (u t) (v t)) : ℝ) : ℂ) else 0))).symm ?_
      refine Finset.sum_bij (fun p _ ↦ Equiv.swap t₀ p.1 * p.2) ?_ ?_ ?_ ?_
      · rintro ⟨b, π'⟩ hp
        simp only [Finset.mem_sigma, mem_pairingPerms, isPairingPerm_def] at hp ⊢
        rcases hp with ⟨hb, hπ'1, hπ'2⟩
        have hbt₀ : b ≠ t₀ := (Finset.mem_erase.mp hb).1
        have hbs : b ∈ s := (Finset.mem_erase.mp hb).2
        have hfix_t₀ : π' t₀ = t₀ :=
          hπ'2 t₀ (fun h ↦ (Finset.notMem_erase t₀ s) (Finset.mem_erase.mp h).2)
        have hfix_b : π' b = b := hπ'2 b (Finset.notMem_erase b s')
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · by_cases htt₀ : t = t₀
          · subst htt₀; simp [hfix_t₀, hfix_b, hbs, hbt₀]
          · by_cases htb : t = b
            · subst htb; simp [hfix_b, hfix_t₀, ht₀, hbt₀.symm]
            · obtain ⟨h1, h2, h3⟩ := hπ'1 t
                (Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨htt₀, ht⟩⟩)
              have hptb : π' t ≠ b := (Finset.mem_erase.mp h1).1
              have hptt₀ : π' t ≠ t₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1
              simp only [Equiv.Perm.coe_mul, Function.comp_apply,
                Equiv.swap_apply_of_ne_of_ne hptt₀ hptb, h2,
                Equiv.swap_apply_of_ne_of_ne htt₀ htb]
              exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2, trivial, h3⟩
        · have htt₀ : t ≠ t₀ := fun h ↦ ht (h ▸ ht₀)
          have htb : t ≠ b := fun h ↦ ht (h ▸ hbs)
          have hft : π' t = t := hπ'2 t fun h ↦ ht (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
          simp [Equiv.Perm.coe_mul, hft, Equiv.swap_apply_of_ne_of_ne htt₀ htb]
      · rintro ⟨b₁, π₁⟩ hp₁ ⟨b₂, π₂⟩ hp₂ heq
        simp only [Finset.mem_sigma, mem_pairingPerms, isPairingPerm_def] at hp₁ hp₂
        have hf₁ : π₁ t₀ = t₀ :=
          hp₁.2.2 t₀ (fun h ↦ (Finset.notMem_erase t₀ s) (Finset.mem_erase.mp h).2)
        have hf₂ : π₂ t₀ = t₀ :=
          hp₂.2.2 t₀ (fun h ↦ (Finset.notMem_erase t₀ s) (Finset.mem_erase.mp h).2)
        have hb_eq : b₁ = b₂ := by
          have := Equiv.congr_fun heq t₀; simpa [Equiv.Perm.coe_mul, hf₁, hf₂] using this
        subst hb_eq
        exact Sigma.ext rfl (heq_of_eq (mul_left_cancel heq))
      · intro π hπ
        simp only [mem_pairingPerms, isPairingPerm_def] at hπ
        obtain ⟨hb_s, hπ2, hπne⟩ := hπ.1 t₀ ht₀
        let b : α := π t₀
        have hb : b ∈ s' := Finset.mem_erase.mpr ⟨hπne, hb_s⟩
        let π' : Equiv.Perm α := Equiv.swap t₀ b * π
        have hπ'_mem : π' ∈ pairingPerms (s'.erase b) := by
          simp only [mem_pairingPerms, isPairingPerm_def]
          refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · have htb := (Finset.mem_erase.mp ht).1
            have htt₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            obtain ⟨hm1, hm2, hm3⟩ := hπ.1 t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
            have hpb : π t ≠ b := fun h ↦ htt₀ (by rw [← hm2, h, show b = π t₀ from rfl, hπ2])
            have hpt₀ : π t ≠ t₀ := fun h ↦ htb (by rw [← hm2, h])
            have hstep' : π' t = π t := by simp [π', Equiv.swap_apply_of_ne_of_ne hpt₀ hpb]
            rw [hstep']
            refine ⟨Finset.mem_erase.mpr ⟨hpb, Finset.mem_erase.mpr ⟨hpt₀, hm1⟩⟩, ?_, hm3⟩
            simp [π', hm2, Equiv.swap_apply_of_ne_of_ne htt₀ htb]
          · by_cases htt₀ : t = t₀
            · subst htt₀; simp [π', b]
            · by_cases htb : t = b
              · subst htb; simp [π', b, hπ2]
              · have hts : t ∉ s :=
                  fun h ↦ ht (Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨htt₀, h⟩⟩)
                simp [π', hπ.2 t hts, Equiv.swap_apply_of_ne_of_ne htt₀ htb]
        refine ⟨⟨b, π'⟩, Finset.mem_sigma.mpr ⟨hb, hπ'_mem⟩, ?_⟩
        simp [π', ← mul_assoc]
      · rintro ⟨b, π'⟩ hp
        simp only [Finset.mem_sigma, mem_pairingPerms, isPairingPerm_def] at hp
        have hfix_t₀ : π' t₀ = t₀ :=
          hp.2.2 t₀ (fun h ↦ (Finset.notMem_erase t₀ s) (Finset.mem_erase.mp h).2)
        have hfix_b : π' b = b := hp.2.2 b (Finset.notMem_erase b s')
        let π := Equiv.swap t₀ b * π'
        have hπ_t₀ : π t₀ = b := by simp [π, hfix_t₀]
        have hπ_b : π b = t₀ := by simp [π, hfix_b]
        have hπ_rest (t : α) (ht : t ∈ s'.erase b) : π t = π' t := by
          obtain ⟨h1, _, _⟩ := hp.2.1 t ht
          simp [π, Equiv.swap_apply_of_ne_of_ne
            (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1 (Finset.mem_erase.mp h1).1]
        have hcond :
            (u t₀ = v b ∧ v t₀ = u b ∧ ∀ t ∈ s'.erase b, u t = v (π' t) ∧ v t = u (π' t)) ↔
              (∀ t ∈ s, u t = v (π t) ∧ v t = u (π t)) := by
          constructor
          · rintro ⟨h1, h2, hrest⟩ t ht
            by_cases htt₀ : t = t₀
            · subst htt₀; rw [hπ_t₀]; exact ⟨h1, h2⟩
            · by_cases htb : t = b
              · subst htb; rw [hπ_b]; exact ⟨h2.symm, h1.symm⟩
              · have htm := Finset.mem_erase.mpr ⟨htb, Finset.mem_erase.mpr ⟨htt₀, ht⟩⟩
                rw [hπ_rest t htm]; exact hrest t htm
          · intro hall
            have h0 := hall t₀ ht₀; rw [hπ_t₀] at h0
            refine ⟨h0.1, h0.2, fun t ht ↦ ?_⟩
            rw [← hπ_rest t ht]
            exact hall t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
        change (if u t₀ = v b ∧ v t₀ = u b then (a (u t₀) (v t₀) : ℂ) else 0) *
            (if ∀ t ∈ s'.erase b, u t = v (π' t) ∧ v t = u (π' t)
              then ((∏ t ∈ s'.erase b, Real.sqrt (a (u t) (v t)) : ℝ) : ℂ) else 0) =
            if ∀ t ∈ s, u t = v (π t) ∧ v t = u (π t)
            then ((∏ t ∈ s, Real.sqrt (a (u t) (v t)) : ℝ) : ℂ) else 0
        split_ifs with hA hB hC hC hB hC hC
        · rw [← Complex.ofReal_mul]; congr 1
          rw [← Finset.mul_prod_erase s _ ht₀, ← Finset.mul_prod_erase s' _ hp.1, ← mul_assoc]
          congr 1
          rw [hA.1, hA.2, hsym (u b) (v b), Real.mul_self_sqrt (hnn _ _)]
        · exact (hC (hcond.mp ⟨hA.1, hA.2, hB⟩)).elim
        · exact (hB (hcond.mpr hC).2.2).elim
        · simp
        · exact (hA ⟨(hcond.mpr hC).1, (hcond.mpr hC).2.1⟩).elim
        · simp
        · exact (hA ⟨(hcond.mpr hC).1, (hcond.mpr hC).2.1⟩).elim
        · simp

end MatrixSteinIBP

end ProbabilityTheory

