module

public import PaperLib.NumericalAnalysis.DeepOperator.RectDomainApproximation
public import TauCeti.Analysis.Calculus.ParametricFDeriv

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth Rectangular Ridge Closure and Single-Hidden-Layer Derivative Approximation

This module proves bivariate polynomial density in the $C^{1,1}([a, b] \times [c, d])$ closure
of zero-outer-bias single-hidden-layer neural networks (`DeepOperator.C11Closure2D`) under any
smooth non-polynomial activation $\sigma : \mathbb{R} \to \mathbb{R}$.

## Main declarations

- `DeepOperator.C11Closure2D`, `DeepOperator.C11Closure2D_def`
- `DeepOperator.polynomial_c11_mem`
- `DeepOperator.exists_singleHiddenLayerZeroBias_c11_poly_approx`

## References

* Maxence Lamarque, Luke Bhan, Rafael Vazquez, Miroslav Krstic, *Gain Scheduling with a Neural
  Operator for a Transport PDE with Nonlinear Recirculation*, arXiv:2401.02511 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace DeepOperator

private def pt2 (x ν : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, ν]

private lemma pt2_eq_vec (x ν : ℝ) : pt2 x ν = WithLp.toLp 2 ![x, ν] := rfl

private lemma contDiff_pt2 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

private lemma contDiff_iteratedDeriv_infty :
    ∀ (k : ℕ) {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ → ContDiff ℝ ∞ (iteratedDeriv k σ)
  | 0, σ, hσ => by simpa [iteratedDeriv_zero] using hσ
  | k + 1, σ, hσ => by
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_infty k (contDiff_infty_iff_deriv.mp hσ).2

private noncomputable def ridgeSet2D (σ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {h | ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ w₂ : Fin N → ℝ),
    h = (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl}

private lemma zero_mem_ridgeSet2D (σ : ℝ → ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∈ ridgeSet2D σ :=
  ⟨0, 0, 0, 0, funext fun x ↦ by
    rw [Pi.zero_apply, NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias]
    simp⟩

private lemma add_mem_ridgeSet2D {σ : ℝ → ℝ} {h₁ h₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh₁ : h₁ ∈ ridgeSet2D σ) (hh₂ : h₂ ∈ ridgeSet2D σ) : h₁ + h₂ ∈ ridgeSet2D σ := by
  rcases hh₁ with ⟨N₁, W₁, b₁, w₂, rfl⟩
  rcases hh₂ with ⟨N₂, W₁', b₁', w₂', rfl⟩
  let W : Matrix (Fin (N₁ + N₂)) (Fin 2) ℝ :=
    Matrix.of fun k j ↦ Fin.addCases (fun i ↦ W₁ i j) (fun i ↦ W₁' i j) k
  refine ⟨N₁ + N₂, W, Fin.addCases b₁ b₁', Fin.addCases w₂ w₂', funext fun x ↦ ?_⟩
  change (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl x +
    (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁' b₁' w₂').realizeEuclidScalar σ rfl rfl x = _
  rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
    NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
    NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias, Fin.sum_univ_add]
  have hl : ∀ i : Fin N₁, (W.mulVec x.ofLp) (Fin.castAdd N₂ i) = (W₁.mulVec x.ofLp) i :=
    fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
  have hr : ∀ i : Fin N₂, (W.mulVec x.ofLp) (Fin.natAdd N₁ i) = (W₁'.mulVec x.ofLp) i :=
    fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
  simp only [Fin.addCases_left, Fin.addCases_right, hl, hr]

private lemma smul_mem_ridgeSet2D {σ : ℝ → ℝ} (c : ℝ) {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : h ∈ ridgeSet2D σ) : c • h ∈ ridgeSet2D σ := by
  rcases hh with ⟨N, W₁, b₁, w₂, rfl⟩
  refine ⟨N, W₁, b₁, fun k ↦ c * w₂ k, funext fun x ↦ ?_⟩
  change c * (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar
    σ rfl rfl x = _
  rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
    NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma ridge2D_mem_of_weights (σ : ℝ → ℝ) (w₁ w₂ θ : ℝ) :
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ σ (w₁ * z 0 + w₂ * z 1 + θ)) ∈ ridgeSet2D σ := by
  let W₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then w₁ else w₂
  refine ⟨1, W₁, fun _ ↦ θ, fun _ ↦ 1, funext fun z ↦ ?_⟩
  rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias, Fin.sum_univ_one]
  have hmv : (W₁.mulVec z.ofLp) 0 = w₁ * z 0 + w₂ * z 1 := by
    simp [W₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmv, one_mul]

/-- $C^{1,1}$ closure predicate on `[a, b] × [c, d]` for 2D zero-outer-bias single-hidden-layer
neural networks with activation `σ`: `C11Closure2D a b c d σ g` asserts that `g` is uniformly
approximated simultaneously with $\partial_x g$, $\partial_\nu g$, $\partial_\nu \partial_x g$,
and $\partial_x \partial_\nu g$ on `[a, b] × [c, d]` by smooth `singleHiddenLayerZeroBias`
realizations. -/
def C11Closure2D (a b c d : ℝ) (σ : ℝ → ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ w₂ : Fin N → ℝ),
    let h := (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl
    ContDiff ℝ ∞ h ∧
    ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      |h (WithLp.toLp 2 ![x, ν]) - g x ν| < δ ∧
      |deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, ν])) x - deriv (fun ξ ↦ g ξ ν) x| < δ ∧
      |deriv (fun η ↦ h (WithLp.toLp 2 ![x, η])) ν - deriv (fun η ↦ g x η) ν| < δ ∧
      |deriv (fun η ↦ deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, η])) x) ν -
        deriv (fun η ↦ deriv (fun ξ ↦ g ξ η) x) ν| < δ ∧
      |deriv (fun ξ ↦ deriv (fun η ↦ h (WithLp.toLp 2 ![ξ, η])) ν) x -
        deriv (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) x| < δ

/-- Unfolding identity for `C11Closure2D`. -/
lemma C11Closure2D_def (a b c d : ℝ) (σ : ℝ → ℝ) (g : ℝ → ℝ → ℝ) :
    C11Closure2D a b c d σ g ↔
      ∀ δ > 0, ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ w₂ : Fin N → ℝ),
        let h :=
          (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl
        ContDiff ℝ ∞ h ∧
        ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
          |h (WithLp.toLp 2 ![x, ν]) - g x ν| < δ ∧
          |deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, ν])) x - deriv (fun ξ ↦ g ξ ν) x| < δ ∧
          |deriv (fun η ↦ h (WithLp.toLp 2 ![x, η])) ν - deriv (fun η ↦ g x η) ν| < δ ∧
          |deriv (fun η ↦ deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, η])) x) ν -
            deriv (fun η ↦ deriv (fun ξ ↦ g ξ η) x) ν| < δ ∧
          |deriv (fun ξ ↦ deriv (fun η ↦ h (WithLp.toLp 2 ![ξ, η])) ν) x -
            deriv (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) x| < δ := Iff.rfl

private lemma c11Closure2D_of_ridge {a b c d : ℝ} {σ : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (H : ∀ δ > 0, ∃ h ∈ ridgeSet2D σ, ContDiff ℝ ∞ h ∧
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |h (pt2 x ν) - g x ν| < δ ∧
        |deriv (fun ξ ↦ h (pt2 ξ ν)) x - deriv (fun ξ ↦ g ξ ν) x| < δ ∧
        |deriv (fun η ↦ h (pt2 x η)) ν - deriv (fun η ↦ g x η) ν| < δ ∧
        |deriv (fun η ↦ deriv (fun ξ ↦ h (pt2 ξ η)) x) ν -
          deriv (fun η ↦ deriv (fun ξ ↦ g ξ η) x) ν| < δ ∧
        |deriv (fun ξ ↦ deriv (fun η ↦ h (pt2 ξ η)) ν) x -
          deriv (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) x| < δ) :
    C11Closure2D a b c d σ g := fun δ hδ ↦ by
  obtain ⟨_, ⟨N, W₁, b₁, w₂, rfl⟩, hsm, hbd⟩ := H δ hδ
  exact ⟨N, W₁, b₁, w₂, hsm, hbd⟩

private lemma c11Closure2D_to_ridge {a b c d : ℝ} {σ : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hc : C11Closure2D a b c d σ g) :
    ∀ δ > 0, ∃ h ∈ ridgeSet2D σ, ContDiff ℝ ∞ h ∧
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |h (pt2 x ν) - g x ν| < δ ∧
        |deriv (fun ξ ↦ h (pt2 ξ ν)) x - deriv (fun ξ ↦ g ξ ν) x| < δ ∧
        |deriv (fun η ↦ h (pt2 x η)) ν - deriv (fun η ↦ g x η) ν| < δ ∧
        |deriv (fun η ↦ deriv (fun ξ ↦ h (pt2 ξ η)) x) ν -
          deriv (fun η ↦ deriv (fun ξ ↦ g ξ η) x) ν| < δ ∧
        |deriv (fun ξ ↦ deriv (fun η ↦ h (pt2 ξ η)) ν) x -
          deriv (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) x| < δ := fun δ hδ ↦ by
  obtain ⟨N, W₁, b₁, w₂, hsm, hbd⟩ := hc δ hδ
  exact ⟨_, ⟨N, W₁, b₁, w₂, rfl⟩, hsm, hbd⟩

private lemma differentiableAt_pt2_fst {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ ∞ h)
    (ξ η : ℝ) : DifferentiableAt ℝ (fun r ↦ h (pt2 r η)) ξ := by
  let H : ℝ × ℝ → ℝ := fun p ↦ h (pt2 p.1 p.2)
  have hH : ContDiff ℝ ∞ H := hh.comp contDiff_pt2
  change DifferentiableAt ℝ (H ∘ fun r ↦ (r, η)) ξ
  exact (hH.differentiable (by simp) (ξ, η)).comp ξ
    (differentiableAt_id.prodMk (differentiableAt_const η))

private lemma differentiableAt_pt2_snd {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ ∞ h)
    (ξ η : ℝ) : DifferentiableAt ℝ (fun r ↦ h (pt2 ξ r)) η := by
  let H : ℝ × ℝ → ℝ := fun p ↦ h (pt2 p.1 p.2)
  have hH : ContDiff ℝ ∞ H := hh.comp contDiff_pt2
  change DifferentiableAt ℝ (H ∘ fun r ↦ (ξ, r)) η
  exact (hH.differentiable (by simp) (ξ, η)).comp η
    ((differentiableAt_const ξ).prodMk differentiableAt_id)

private lemma differentiableAt_pt2_dx_snd {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ ∞ h)
    (x ν : ℝ) : DifferentiableAt ℝ (fun η ↦ deriv (fun ξ ↦ h (pt2 ξ η)) x) ν := by
  let H : ℝ × ℝ → ℝ := fun p ↦ h (pt2 p.1 p.2)
  have hH : ContDiff ℝ ∞ H := hh.comp contDiff_pt2
  have heq : (fun η ↦ deriv (fun ξ ↦ h (pt2 ξ η)) x) =
      fun η ↦ fderiv ℝ H (x, η) (1, 0) := funext fun η ↦
    (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun a b ↦ h (pt2 a b))
      (hH.differentiable (by simp) (x, η))).deriv
  rw [heq]
  have hd : DifferentiableAt ℝ (fun η ↦ fderiv ℝ H (x, η)) ν :=
    ((hH.fderiv_right (m := ∞) le_rfl).differentiable (by simp) (x, ν)).comp ν
      ((differentiableAt_const x).prodMk differentiableAt_id)
  exact hd.clm_apply (differentiableAt_const (1, 0))

private lemma differentiableAt_pt2_dy_fst {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ ∞ h)
    (x ν : ℝ) : DifferentiableAt ℝ (fun ξ ↦ deriv (fun η ↦ h (pt2 ξ η)) ν) x := by
  let H : ℝ × ℝ → ℝ := fun p ↦ h (pt2 p.1 p.2)
  have hH : ContDiff ℝ ∞ H := hh.comp contDiff_pt2
  have heq : (fun ξ ↦ deriv (fun η ↦ h (pt2 ξ η)) ν) =
      fun ξ ↦ fderiv ℝ H (ξ, ν) (0, 1) := funext fun ξ ↦
    (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun a b ↦ h (pt2 a b))
      (hH.differentiable (by simp) (ξ, ν))).deriv
  rw [heq]
  have hd : DifferentiableAt ℝ (fun ξ ↦ fderiv ℝ H (ξ, ν)) x :=
    ((hH.fderiv_right (m := ∞) le_rfl).differentiable (by simp) (x, ν)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const ν))
  exact hd.clm_apply (differentiableAt_const (0, 1))

private lemma differentiableAt_uncurry_fst {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (ξ η : ℝ) :
    DifferentiableAt ℝ (fun r ↦ g r η) ξ := by
  change DifferentiableAt ℝ ((Function.uncurry g) ∘ fun r ↦ (r, η)) ξ
  exact (hg.differentiable (by simp) (ξ, η)).comp ξ
    (differentiableAt_id.prodMk (differentiableAt_const η))

private lemma differentiableAt_uncurry_snd {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (ξ η : ℝ) :
    DifferentiableAt ℝ (fun r ↦ g ξ r) η := by
  change DifferentiableAt ℝ ((Function.uncurry g) ∘ fun r ↦ (ξ, r)) η
  exact (hg.differentiable (by simp) (ξ, η)).comp η
    ((differentiableAt_const ξ).prodMk differentiableAt_id)

private lemma differentiableAt_uncurry_dx_snd {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (x ν : ℝ) :
    DifferentiableAt ℝ (fun η ↦ deriv (fun ξ ↦ g ξ η) x) ν := by
  have heq : (fun η ↦ deriv (fun ξ ↦ g ξ η) x) =
      fun η ↦ fderiv ℝ (Function.uncurry g) (x, η) (1, 0) := funext fun η ↦
    (TauCeti.hasDerivAt_parameterCurve_uncurry (hg.differentiable (by simp) (x, η))).deriv
  rw [heq]
  have hd : DifferentiableAt ℝ (fun η ↦ fderiv ℝ (Function.uncurry g) (x, η)) ν :=
    ((hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp) (x, ν)).comp ν
      ((differentiableAt_const x).prodMk differentiableAt_id)
  exact hd.clm_apply (differentiableAt_const (1, 0))

private lemma differentiableAt_uncurry_dy_fst {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (x ν : ℝ) :
    DifferentiableAt ℝ (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) x := by
  have heq : (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) =
      fun ξ ↦ fderiv ℝ (Function.uncurry g) (ξ, ν) (0, 1) := funext fun ξ ↦
    (TauCeti.hasDerivAt_timeSlice_uncurry (hg.differentiable (by simp) (ξ, ν))).deriv
  rw [heq]
  have hd : DifferentiableAt ℝ (fun ξ ↦ fderiv ℝ (Function.uncurry g) (ξ, ν)) x :=
    ((hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp) (x, ν)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const ν))
  exact hd.clm_apply (differentiableAt_const (0, 1))

private lemma zero_mem_c11Closure2D (a b c d : ℝ) (σ : ℝ → ℝ) :
    C11Closure2D a b c d σ (fun _ _ ↦ 0) :=
  c11Closure2D_of_ridge fun δ hδ ↦
    ⟨0, zero_mem_ridgeSet2D σ, contDiff_const, fun _ _ _ _ ↦ by simpa using hδ⟩

private lemma add_half_lt {a₁ b₁ a₂ b₂ δ : ℝ}
    (h₁ : |a₁ - b₁| < δ / 2) (h₂ : |a₂ - b₂| < δ / 2) :
    |(a₁ + a₂) - (b₁ + b₂)| < δ := by
  calc |(a₁ + a₂) - (b₁ + b₂)|
      ≤ |a₁ - b₁| + |a₂ - b₂| := by
        simpa [add_sub_add_comm] using abs_add_le (a₁ - b₁) (a₂ - b₂)
    _ < δ / 2 + δ / 2 := add_lt_add h₁ h₂
    _ = δ := add_halves δ

private lemma add_mem_c11Closure2D {a b c d : ℝ} {σ : ℝ → ℝ}
    {g₁ g₂ : ℝ → ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ (Function.uncurry g₁))
    (hg₂ : ContDiff ℝ ∞ (Function.uncurry g₂))
    (hc₁ : C11Closure2D a b c d σ g₁) (hc₂ : C11Closure2D a b c d σ g₂) :
    C11Closure2D a b c d σ (fun x ν ↦ g₁ x ν + g₂ x ν) := c11Closure2D_of_ridge fun δ hδ ↦ by
  obtain ⟨h₁, hh₁, hh₁_sm, hb₁⟩ := c11Closure2D_to_ridge hc₁ (δ / 2) (half_pos hδ)
  obtain ⟨h₂, hh₂, hh₂_sm, hb₂⟩ := c11Closure2D_to_ridge hc₂ (δ / 2) (half_pos hδ)
  refine ⟨h₁ + h₂, add_mem_ridgeSet2D hh₁ hh₂, hh₁_sm.add hh₂_sm, fun x hx ν hν ↦ ?_⟩
  have h1x := hb₁ x hx ν hν
  have h2x := hb₂ x hx ν hν
  have hdx_sum : deriv (fun ξ ↦ (h₁ + h₂) (pt2 ξ ν)) x =
      deriv (fun ξ ↦ h₁ (pt2 ξ ν)) x + deriv (fun ξ ↦ h₂ (pt2 ξ ν)) x :=
    ((differentiableAt_pt2_fst hh₁_sm x ν).hasDerivAt.add
      (differentiableAt_pt2_fst hh₂_sm x ν).hasDerivAt).deriv
  have hdx_gs : deriv (fun ξ ↦ g₁ ξ ν + g₂ ξ ν) x =
      deriv (fun ξ ↦ g₁ ξ ν) x + deriv (fun ξ ↦ g₂ ξ ν) x :=
    ((differentiableAt_uncurry_fst hg₁ x ν).hasDerivAt.add
      (differentiableAt_uncurry_fst hg₂ x ν).hasDerivAt).deriv
  have hdy_sum : deriv (fun η ↦ (h₁ + h₂) (pt2 x η)) ν =
      deriv (fun η ↦ h₁ (pt2 x η)) ν + deriv (fun η ↦ h₂ (pt2 x η)) ν :=
    ((differentiableAt_pt2_snd hh₁_sm x ν).hasDerivAt.add
      (differentiableAt_pt2_snd hh₂_sm x ν).hasDerivAt).deriv
  have hdy_gs : deriv (fun η ↦ g₁ x η + g₂ x η) ν =
      deriv (fun η ↦ g₁ x η) ν + deriv (fun η ↦ g₂ x η) ν :=
    ((differentiableAt_uncurry_snd hg₁ x ν).hasDerivAt.add
      (differentiableAt_uncurry_snd hg₂ x ν).hasDerivAt).deriv
  have hxy_sum : deriv (fun η ↦ deriv (fun ξ ↦ (h₁ + h₂) (pt2 ξ η)) x) ν =
      deriv (fun η ↦ deriv (fun ξ ↦ h₁ (pt2 ξ η)) x) ν +
      deriv (fun η ↦ deriv (fun ξ ↦ h₂ (pt2 ξ η)) x) ν := by
    have heq : (fun η ↦ deriv (fun ξ ↦ (h₁ + h₂) (pt2 ξ η)) x) =
        fun η ↦ deriv (fun ξ ↦ h₁ (pt2 ξ η)) x + deriv (fun ξ ↦ h₂ (pt2 ξ η)) x :=
      funext fun η ↦ ((differentiableAt_pt2_fst hh₁_sm x η).hasDerivAt.add
        (differentiableAt_pt2_fst hh₂_sm x η).hasDerivAt).deriv
    rw [heq]
    exact ((differentiableAt_pt2_dx_snd hh₁_sm x ν).hasDerivAt.add
      (differentiableAt_pt2_dx_snd hh₂_sm x ν).hasDerivAt).deriv
  have hxy_gs : deriv (fun η ↦ deriv (fun ξ ↦ g₁ ξ η + g₂ ξ η) x) ν =
      deriv (fun η ↦ deriv (fun ξ ↦ g₁ ξ η) x) ν +
      deriv (fun η ↦ deriv (fun ξ ↦ g₂ ξ η) x) ν := by
    have heq : (fun η ↦ deriv (fun ξ ↦ g₁ ξ η + g₂ ξ η) x) =
        fun η ↦ deriv (fun ξ ↦ g₁ ξ η) x + deriv (fun ξ ↦ g₂ ξ η) x :=
      funext fun η ↦ ((differentiableAt_uncurry_fst hg₁ x η).hasDerivAt.add
        (differentiableAt_uncurry_fst hg₂ x η).hasDerivAt).deriv
    rw [heq]
    exact ((differentiableAt_uncurry_dx_snd hg₁ x ν).hasDerivAt.add
      (differentiableAt_uncurry_dx_snd hg₂ x ν).hasDerivAt).deriv
  have hyx_sum : deriv (fun ξ ↦ deriv (fun η ↦ (h₁ + h₂) (pt2 ξ η)) ν) x =
      deriv (fun ξ ↦ deriv (fun η ↦ h₁ (pt2 ξ η)) ν) x +
      deriv (fun ξ ↦ deriv (fun η ↦ h₂ (pt2 ξ η)) ν) x := by
    have heq : (fun ξ ↦ deriv (fun η ↦ (h₁ + h₂) (pt2 ξ η)) ν) =
        fun ξ ↦ deriv (fun η ↦ h₁ (pt2 ξ η)) ν + deriv (fun η ↦ h₂ (pt2 ξ η)) ν :=
      funext fun ξ ↦ ((differentiableAt_pt2_snd hh₁_sm ξ ν).hasDerivAt.add
        (differentiableAt_pt2_snd hh₂_sm ξ ν).hasDerivAt).deriv
    rw [heq]
    exact ((differentiableAt_pt2_dy_fst hh₁_sm x ν).hasDerivAt.add
      (differentiableAt_pt2_dy_fst hh₂_sm x ν).hasDerivAt).deriv
  have hyx_gs : deriv (fun ξ ↦ deriv (fun η ↦ g₁ ξ η + g₂ ξ η) ν) x =
      deriv (fun ξ ↦ deriv (fun η ↦ g₁ ξ η) ν) x +
      deriv (fun ξ ↦ deriv (fun η ↦ g₂ ξ η) ν) x := by
    have heq : (fun ξ ↦ deriv (fun η ↦ g₁ ξ η + g₂ ξ η) ν) =
        fun ξ ↦ deriv (fun η ↦ g₁ ξ η) ν + deriv (fun η ↦ g₂ ξ η) ν :=
      funext fun ξ ↦ ((differentiableAt_uncurry_snd hg₁ ξ ν).hasDerivAt.add
        (differentiableAt_uncurry_snd hg₂ ξ ν).hasDerivAt).deriv
    rw [heq]
    exact ((differentiableAt_uncurry_dy_fst hg₁ x ν).hasDerivAt.add
      (differentiableAt_uncurry_dy_fst hg₂ x ν).hasDerivAt).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact add_half_lt h1x.1 h2x.1
  · rw [hdx_sum, hdx_gs]; exact add_half_lt h1x.2.1 h2x.2.1
  · rw [hdy_sum, hdy_gs]; exact add_half_lt h1x.2.2.1 h2x.2.2.1
  · rw [hxy_sum, hxy_gs]; exact add_half_lt h1x.2.2.2.1 h2x.2.2.2.1
  · rw [hyx_sum, hyx_gs]; exact add_half_lt h1x.2.2.2.2 h2x.2.2.2.2

private lemma mul_abs_div_lt {κ a b δ : ℝ} (hκ : 0 < |κ|) (h : |a - b| < δ / |κ|) :
    |κ * a - κ * b| < δ := by
  rw [← mul_sub, abs_mul]
  exact (mul_lt_mul_of_pos_left h hκ).trans_eq (mul_div_cancel₀ δ hκ.ne')

private lemma smul_mem_c11Closure2D {a b c d : ℝ} {σ : ℝ → ℝ}
    (κ : ℝ) {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hc : C11Closure2D a b c d σ g) :
    C11Closure2D a b c d σ (fun x ν ↦ κ * g x ν) := c11Closure2D_of_ridge fun δ hδ ↦ by
  rcases eq_or_ne κ 0 with rfl | hne
  · simpa using c11Closure2D_to_ridge (zero_mem_c11Closure2D a b c d σ) δ hδ
  · have hκ_pos : 0 < |κ| := abs_pos.mpr hne
    obtain ⟨h, hh, hh_sm, hb⟩ := c11Closure2D_to_ridge hc (δ / |κ|) (div_pos hδ hκ_pos)
    refine ⟨κ • h, smul_mem_ridgeSet2D κ hh, contDiff_const.smul hh_sm, fun x hx ν hν ↦ ?_⟩
    have hxbd := hb x hx ν hν
    have hdx_h : deriv (fun ξ ↦ (κ • h) (pt2 ξ ν)) x = κ * deriv (fun ξ ↦ h (pt2 ξ ν)) x :=
      ((differentiableAt_pt2_fst hh_sm x ν).hasDerivAt.const_smul κ).deriv
    have hdx_g : deriv (fun ξ ↦ κ * g ξ ν) x = κ * deriv (fun ξ ↦ g ξ ν) x :=
      ((differentiableAt_uncurry_fst hg x ν).hasDerivAt.const_smul κ).deriv
    have hdy_h : deriv (fun η ↦ (κ • h) (pt2 x η)) ν = κ * deriv (fun η ↦ h (pt2 x η)) ν :=
      ((differentiableAt_pt2_snd hh_sm x ν).hasDerivAt.const_smul κ).deriv
    have hdy_g : deriv (fun η ↦ κ * g x η) ν = κ * deriv (fun η ↦ g x η) ν :=
      ((differentiableAt_uncurry_snd hg x ν).hasDerivAt.const_smul κ).deriv
    have hxy_h : deriv (fun η ↦ deriv (fun ξ ↦ (κ • h) (pt2 ξ η)) x) ν =
        κ * deriv (fun η ↦ deriv (fun ξ ↦ h (pt2 ξ η)) x) ν := by
      have heq : (fun η ↦ deriv (fun ξ ↦ (κ • h) (pt2 ξ η)) x) =
          fun η ↦ κ * deriv (fun ξ ↦ h (pt2 ξ η)) x :=
        funext fun η ↦ ((differentiableAt_pt2_fst hh_sm x η).hasDerivAt.const_smul κ).deriv
      rw [heq]
      exact ((differentiableAt_pt2_dx_snd hh_sm x ν).hasDerivAt.const_mul κ).deriv
    have hxy_g : deriv (fun η ↦ deriv (fun ξ ↦ κ * g ξ η) x) ν =
        κ * deriv (fun η ↦ deriv (fun ξ ↦ g ξ η) x) ν := by
      have heq : (fun η ↦ deriv (fun ξ ↦ κ * g ξ η) x) =
          fun η ↦ κ * deriv (fun ξ ↦ g ξ η) x :=
        funext fun η ↦ ((differentiableAt_uncurry_fst hg x η).hasDerivAt.const_smul κ).deriv
      rw [heq]
      exact ((differentiableAt_uncurry_dx_snd hg x ν).hasDerivAt.const_mul κ).deriv
    have hyx_h : deriv (fun ξ ↦ deriv (fun η ↦ (κ • h) (pt2 ξ η)) ν) x =
        κ * deriv (fun ξ ↦ deriv (fun η ↦ h (pt2 ξ η)) ν) x := by
      have heq : (fun ξ ↦ deriv (fun η ↦ (κ • h) (pt2 ξ η)) ν) =
          fun ξ ↦ κ * deriv (fun η ↦ h (pt2 ξ η)) ν :=
        funext fun ξ ↦ ((differentiableAt_pt2_snd hh_sm ξ ν).hasDerivAt.const_smul κ).deriv
      rw [heq]
      exact ((differentiableAt_pt2_dy_fst hh_sm x ν).hasDerivAt.const_mul κ).deriv
    have hyx_g : deriv (fun ξ ↦ deriv (fun η ↦ κ * g ξ η) ν) x =
        κ * deriv (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) x := by
      have heq : (fun ξ ↦ deriv (fun η ↦ κ * g ξ η) ν) =
          fun ξ ↦ κ * deriv (fun η ↦ g ξ η) ν :=
        funext fun ξ ↦ ((differentiableAt_uncurry_snd hg ξ ν).hasDerivAt.const_smul κ).deriv
      rw [heq]
      exact ((differentiableAt_uncurry_dy_fst hg x ν).hasDerivAt.const_mul κ).deriv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact mul_abs_div_lt hκ_pos hxbd.1
    · rw [hdx_h, hdx_g]; exact mul_abs_div_lt hκ_pos hxbd.2.1
    · rw [hdy_h, hdy_g]; exact mul_abs_div_lt hκ_pos hxbd.2.2.1
    · rw [hxy_h, hxy_g]; exact mul_abs_div_lt hκ_pos hxbd.2.2.2.1
    · rw [hyx_h, hyx_g]; exact mul_abs_div_lt hκ_pos hxbd.2.2.2.2

private lemma c11Closure2D_of_tendsto {a b c d : ℝ} {σ : ℝ → ℝ}
    {g_n : ℕ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg_n : ∀ n, C11Closure2D a b c d σ (g_n n))
    (hlim : ∀ δ > 0, ∃ n, ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      |g_n n x ν - g x ν| < δ ∧
      |deriv (fun ξ ↦ g_n n ξ ν) x - deriv (fun ξ ↦ g ξ ν) x| < δ ∧
      |deriv (fun η ↦ g_n n x η) ν - deriv (fun η ↦ g x η) ν| < δ ∧
      |deriv (fun η ↦ deriv (fun ξ ↦ g_n n ξ η) x) ν -
        deriv (fun η ↦ deriv (fun ξ ↦ g ξ η) x) ν| < δ ∧
      |deriv (fun ξ ↦ deriv (fun η ↦ g_n n ξ η) ν) x -
        deriv (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) x| < δ) :
    C11Closure2D a b c d σ g := c11Closure2D_of_ridge fun δ hδ ↦ by
  obtain ⟨n, hn⟩ := hlim (δ / 2) (half_pos hδ)
  obtain ⟨h, hh, hh_sm, hgn⟩ := c11Closure2D_to_ridge (hg_n n) (δ / 2) (half_pos hδ)
  refine ⟨h, hh, hh_sm, fun x hx ν hν ↦ ?_⟩
  have h1 := hgn x hx ν hν
  have h2 := hn x hx ν hν
  have htri : ∀ u v w : ℝ, |u - v| < δ / 2 → |v - w| < δ / 2 → |u - w| < δ :=
    fun u v w huv hvw ↦ by
      calc |u - w| ≤ |u - v| + |v - w| := by
            simpa [sub_add_sub_cancel] using abs_add_le (u - v) (v - w)
        _ < δ / 2 + δ / 2 := add_lt_add huv hvw
        _ = δ := add_halves δ
  exact ⟨htri _ _ _ h1.1 h2.1, htri _ _ _ h1.2.1 h2.2.1, htri _ _ _ h1.2.2.1 h2.2.2.1,
    htri _ _ _ h1.2.2.2.1 h2.2.2.2.1, htri _ _ _ h1.2.2.2.2 h2.2.2.2.2⟩

private lemma ridge2D_c11_mem {a b c d : ℝ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (w₁ w₂ θ : ℝ) :
    C11Closure2D a b c d σ (fun x ν ↦ σ (w₁ * x + w₂ * ν + θ)) :=
  c11Closure2D_of_ridge fun δ hδ ↦ by
    refine ⟨fun z ↦ σ (w₁ * z 0 + w₂ * z 1 + θ), ridge2D_mem_of_weights σ w₁ w₂ θ, ?_,
      fun x _ ν _ ↦ ?_⟩
    · exact hσ.comp (((contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
        (PiLp.contDiff_ofLp (p := 2)))).add (contDiff_const.mul
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp
        (PiLp.contDiff_ofLp (p := 2))))).add contDiff_const)
    · simp [pt2, hδ]

private lemma deriv_t_c11Closure2D {a b c d : ℝ} {σ : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2))
    (hF_mem : ∀ t : ℝ, C11Closure2D a b c d σ (F t)) (t₀ : ℝ) :
    C11Closure2D a b c d σ (fun x ν ↦ deriv (fun s ↦ F s x ν) t₀) := by
  by_cases hbad : b < a ∨ d < c
  · refine c11Closure2D_of_ridge fun δ _ ↦
      ⟨0, zero_mem_ridgeSet2D σ, contDiff_const, fun x hx ν hν ↦ ?_⟩
    rcases hbad with ha | hc
    · exact False.elim (ha.not_ge (hx.1.trans hx.2))
    · exact False.elim (hc.not_ge (hν.1.trans hν.2))
  · push Not at hbad
    let F_t : ℝ → ℝ → ℝ → ℝ := fun t x ν ↦ deriv (fun s ↦ F s x ν) t
    let F_x : ℝ → ℝ → ℝ → ℝ := fun t x ν ↦ deriv (fun ξ ↦ F t ξ ν) x
    let F_y : ℝ → ℝ → ℝ → ℝ := fun t x ν ↦ deriv (fun η ↦ F t x η) ν
    let F_xy : ℝ → ℝ → ℝ → ℝ := fun t x ν ↦ deriv (fun η ↦ F_x t x η) ν
    let F_yx : ℝ → ℝ → ℝ → ℝ := fun t x ν ↦ deriv (fun ξ ↦ F_y t ξ ν) x
    have hFt_eq : ∀ t x ν, F_t t x ν = fderiv ℝ (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2)
        (t, (x, ν)) (1, (0, 0)) := fun t x ν ↦ by
      have hc : HasDerivAt (fun s ↦ (s, (x, ν))) (1, (0, 0)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, ν))
      exact ((hF.differentiable (by simp) (t, (x, ν))).hasFDerivAt.comp_hasDerivAt t hc).deriv
    have hFx_eq : ∀ t x ν, F_x t x ν = fderiv ℝ (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2)
        (t, (x, ν)) (0, (1, 0)) := fun t x ν ↦ by
      have hc : HasDerivAt (fun ξ ↦ (t, (ξ, ν))) (0, (1, 0)) x :=
        (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x ν))
      exact ((hF.differentiable (by simp) (t, (x, ν))).hasFDerivAt.comp_hasDerivAt x hc).deriv
    have hFy_eq : ∀ t x ν, F_y t x ν = fderiv ℝ (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2)
        (t, (x, ν)) (0, (0, 1)) := fun t x ν ↦ by
      have hc : HasDerivAt (fun η ↦ (t, (x, η))) (0, (0, 1)) ν :=
        (hasDerivAt_const ν t).prodMk ((hasDerivAt_const ν x).prodMk (hasDerivAt_id ν))
      exact ((hF.differentiable (by simp) (t, (x, ν))).hasFDerivAt.comp_hasDerivAt ν hc).deriv
    have hFt_sm : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ F_t p.1 p.2.1 p.2.2) := by
      have heq : (fun p : ℝ × (ℝ × ℝ) ↦ F_t p.1 p.2.1 p.2.2) =
          fun p ↦ fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) p (1, (0, 0)) := by
        ext ⟨t, x, ν⟩; exact hFt_eq t x ν
      rw [heq]; exact (hF.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hFx_sm : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ F_x p.1 p.2.1 p.2.2) := by
      have heq : (fun p : ℝ × (ℝ × ℝ) ↦ F_x p.1 p.2.1 p.2.2) =
          fun p ↦ fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) p (0, (1, 0)) := by
        ext ⟨t, x, ν⟩; exact hFx_eq t x ν
      rw [heq]; exact (hF.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hFy_sm : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ F_y p.1 p.2.1 p.2.2) := by
      have heq : (fun p : ℝ × (ℝ × ℝ) ↦ F_y p.1 p.2.1 p.2.2) =
          fun p ↦ fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) p (0, (0, 1)) := by
        ext ⟨t, x, ν⟩; exact hFy_eq t x ν
      rw [heq]; exact (hF.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hFxy_sm : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ F_xy p.1 p.2.1 p.2.2) := by
      have heq : (fun p : ℝ × (ℝ × ℝ) ↦ F_xy p.1 p.2.1 p.2.2) =
          fun p ↦ fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F_x q.1 q.2.1 q.2.2) p (0, (0, 1)) := by
        ext ⟨t, x, ν⟩
        have hc : HasDerivAt (fun η ↦ (t, (x, η))) (0, (0, 1)) ν :=
          (hasDerivAt_const ν t).prodMk ((hasDerivAt_const ν x).prodMk (hasDerivAt_id ν))
        exact ((hFx_sm.differentiable (by simp) (t, (x, ν))).hasFDerivAt.comp_hasDerivAt ν hc).deriv
      rw [heq]; exact (hFx_sm.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hFyx_sm : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ F_yx p.1 p.2.1 p.2.2) := by
      have heq : (fun p : ℝ × (ℝ × ℝ) ↦ F_yx p.1 p.2.1 p.2.2) =
          fun p ↦ fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F_y q.1 q.2.1 q.2.2) p (0, (1, 0)) := by
        ext ⟨t, x, ν⟩
        have hc : HasDerivAt (fun ξ ↦ (t, (ξ, ν))) (0, (1, 0)) x :=
          (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x ν))
        exact ((hFy_sm.differentiable (by simp) (t, (x, ν))).hasFDerivAt.comp_hasDerivAt x hc).deriv
      rw [heq]; exact (hFy_sm.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hcomm_tx : ∀ s x ν, deriv (fun r ↦ F_x r x ν) s = deriv (fun ξ ↦ F_t s ξ ν) x := by
      intro s x ν
      have hs : ContDiffAt ℝ (minSmoothness ℝ 2) (fun q : ℝ × ℝ ↦ F q.1 q.2 ν) (s, x) := by
        have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ F q.1 q.2 ν) :=
          hF.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
        rw [minSmoothness_of_isRCLikeNormedField]
        exact hg.contDiffAt.of_le (by norm_num)
      exact deriv_deriv_comm hs
    have hcomm_ty : ∀ s x ν, deriv (fun r ↦ F_y r x ν) s = deriv (fun η ↦ F_t s x η) ν := by
      intro s x ν
      have hs : ContDiffAt ℝ (minSmoothness ℝ 2) (fun q : ℝ × ℝ ↦ F q.1 x q.2) (s, ν) := by
        have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ F q.1 x q.2) :=
          hF.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
        rw [minSmoothness_of_isRCLikeNormedField]
        exact hg.contDiffAt.of_le (by norm_num)
      exact deriv_deriv_comm hs
    have hcomm_txy : ∀ s x ν,
        deriv (fun r ↦ F_xy r x ν) s = deriv (fun η ↦ deriv (fun ξ ↦ F_t s ξ η) x) ν := by
      intro s x ν
      have hs : ContDiffAt ℝ (minSmoothness ℝ 2) (fun q : ℝ × ℝ ↦ F_x q.1 x q.2) (s, ν) := by
        have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ F_x q.1 x q.2) :=
          hFx_sm.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
        rw [minSmoothness_of_isRCLikeNormedField]
        exact hg.contDiffAt.of_le (by norm_num)
      have hc := deriv_deriv_comm hs
      have heq : (fun η ↦ deriv (fun r ↦ F_x r x η) s) =
          fun η ↦ deriv (fun ξ ↦ F_t s ξ η) x := funext fun η ↦ hcomm_tx s x η
      rw [hc, heq]
    have hcomm_tyx : ∀ s x ν,
        deriv (fun r ↦ F_yx r x ν) s = deriv (fun ξ ↦ deriv (fun η ↦ F_t s ξ η) ν) x := by
      intro s x ν
      have hs : ContDiffAt ℝ (minSmoothness ℝ 2) (fun q : ℝ × ℝ ↦ F_y q.1 q.2 ν) (s, x) := by
        have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ F_y q.1 q.2 ν) :=
          hFy_sm.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
        rw [minSmoothness_of_isRCLikeNormedField]
        exact hg.contDiffAt.of_le (by norm_num)
      have hc := deriv_deriv_comm hs
      have heq : (fun ξ ↦ deriv (fun r ↦ F_y r ξ ν) s) =
          fun ξ ↦ deriv (fun η ↦ F_t s ξ η) ν := funext fun ξ ↦ hcomm_ty s ξ ν
      rw [hc, heq]
    let K3 : Set (ℝ × (ℝ × ℝ)) := Icc t₀ (t₀ + 1) ×ˢ (Icc a b ×ˢ Icc c d)
    have hK3 : IsCompact K3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hdt_unif : ∀ (G : ℝ → ℝ → ℝ → ℝ),
        ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2.1 p.2.2) →
        UniformContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ deriv (fun s ↦ G s p.2.1 p.2.2) p.1) K3 :=
      fun G hG ↦ by
        have hGd : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ deriv (fun s ↦ G s p.2.1 p.2.2) p.1) := by
          have heq : (fun p : ℝ × (ℝ × ℝ) ↦ deriv (fun s ↦ G s p.2.1 p.2.2) p.1) =
              fun p ↦ fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ G q.1 q.2.1 q.2.2) p (1, (0, 0)) := by
            ext ⟨t, x, ν⟩
            have hc : HasDerivAt (fun s ↦ (s, (x, ν))) (1, (0, 0)) t :=
              (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, ν))
            exact ((hG.differentiable (by simp) (t, (x, ν))).hasFDerivAt.comp_hasDerivAt t hc).deriv
          rw [heq]; exact (hG.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
        exact hK3.uniformContinuousOn_of_continuous hGd.continuous.continuousOn
    let g_n : ℕ → ℝ → ℝ → ℝ := fun n x ν ↦
      ((n : ℝ) + 1) * (F (t₀ + 1 / ((n : ℝ) + 1)) x ν - F t₀ x ν)
    refine c11Closure2D_of_tendsto (g_n := g_n) (fun n ↦ ?_) fun δ hδ ↦ ?_
    · have hF_unc : ∀ s : ℝ, ContDiff ℝ ∞ (Function.uncurry (F s)) := fun s ↦
        hF.comp (contDiff_const.prodMk contDiff_id)
      let negF0 : ℝ → ℝ → ℝ := fun x ν ↦ (-1 : ℝ) * F t₀ x ν
      have hnegF0_sm : ContDiff ℝ ∞ (Function.uncurry negF0) :=
        contDiff_const.mul (hF_unc t₀)
      have hneg : C11Closure2D a b c d σ negF0 :=
        smul_mem_c11Closure2D (-1) (hF_unc t₀) (hF_mem t₀)
      have hadd := add_mem_c11Closure2D (hF_unc (t₀ + 1 / ((n : ℝ) + 1))) hnegF0_sm
        (hF_mem _) hneg
      have heq_sub : (fun x ν ↦ F (t₀ + 1 / ((n : ℝ) + 1)) x ν + negF0 x ν) =
          fun x ν ↦ F (t₀ + 1 / ((n : ℝ) + 1)) x ν - F t₀ x ν := by
        ext x ν; dsimp [negF0]; ring
      have hsub_sm : ContDiff ℝ ∞ (Function.uncurry (fun x ν ↦
          F (t₀ + 1 / ((n : ℝ) + 1)) x ν - F t₀ x ν)) :=
        (hF_unc (t₀ + 1 / ((n : ℝ) + 1))).sub (hF_unc t₀)
      exact smul_mem_c11Closure2D ((n : ℝ) + 1) hsub_sm (heq_sub ▸ hadd)
    · obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.uniformContinuousOn_iff.mp (hdt_unif F hF) δ hδ
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.uniformContinuousOn_iff.mp (hdt_unif F_x hFx_sm) δ hδ
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.uniformContinuousOn_iff.mp (hdt_unif F_y hFy_sm) δ hδ
      obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.uniformContinuousOn_iff.mp (hdt_unif F_xy hFxy_sm) δ hδ
      obtain ⟨r₄, hr₄_pos, hr₄⟩ := Metric.uniformContinuousOn_iff.mp (hdt_unif F_yx hFyx_sm) δ hδ
      let r : ℝ := min 1 (min r₀ (min r₁ (min r₂ (min r₃ r₄))))
      have hr_pos : 0 < r :=
        lt_min one_pos (lt_min hr₀_pos (lt_min hr₁_pos (lt_min hr₂_pos (lt_min hr₃_pos hr₄_pos))))
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
      let h : ℝ := 1 / ((n : ℝ) + 1)
      have hh_pos : 0 < h := by dsimp [h]; positivity
      have hh_lt_r : h < r := by
        dsimp [h]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn' : 1 < (n : ℝ) * r := (div_lt_iff₀ hr_pos).mp hn
        rw [div_lt_iff₀ hn_pos]; nlinarith [hr_pos]
      refine ⟨n, fun x hx ν hν ↦ ?_⟩
      have hscale : ∀ (a₁ a₀ : ℝ), ((n : ℝ) + 1) * (a₁ - a₀) = (a₁ - a₀) / h := fun a₁ a₀ ↦ by
        have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp [h]; field_simp [hn0]
      have hmvt_apply : ∀ (G : ℝ → ℝ → ℝ → ℝ)
          (hG : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2.1 p.2.2)) (r_G : ℝ)
          (hrG : h < r_G)
          (hunif : ∀ p ∈ K3, ∀ q ∈ K3, dist p q < r_G →
            dist (deriv (fun s ↦ G s p.2.1 p.2.2) p.1)
              (deriv (fun s ↦ G s q.2.1 q.2.2) q.1) < δ),
          |((n : ℝ) + 1) * (G (t₀ + h) x ν - G t₀ x ν) -
            deriv (fun s ↦ G s x ν) t₀| < δ := fun G hG r_G hrG hunif ↦ by
        have hdiff_s : Differentiable ℝ (fun s ↦ G s x ν) := fun s ↦ by
          change DifferentiableAt ℝ ((fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2.1 p.2.2) ∘
            fun s ↦ (s, (x, ν))) s
          exact (hG.differentiable (by simp) (s, (x, ν))).comp s
            (differentiableAt_id.prodMk (differentiableAt_const (x, ν)))
        obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope (fun s ↦ G s x ν)
          (by linarith : t₀ < t₀ + h) hdiff_s.continuous.continuousOn hdiff_s.differentiableOn
        have hval : ((n : ℝ) + 1) * (G (t₀ + h) x ν - G t₀ x ν) =
            deriv (fun s ↦ G s x ν) ξ := by
          have hsub : t₀ + h - t₀ = h := by ring
          calc ((n : ℝ) + 1) * (G (t₀ + h) x ν - G t₀ x ν)
              = (G (t₀ + h) x ν - G t₀ x ν) / h := hscale _ _
            _ = (G (t₀ + h) x ν - G t₀ x ν) / (t₀ + h - t₀) := by rw [hsub]
            _ = deriv (fun s ↦ G s x ν) ξ := hξ.symm
        have hξ_K3 : (ξ, (x, ν)) ∈ K3 :=
          ⟨⟨hξ_mem.1.le,
            hξ_mem.2.le.trans (by linarith [hh_lt_r.le.trans (min_le_left _ _)])⟩, hx, hν⟩
        have ht₀_K3 : (t₀, (x, ν)) ∈ K3 := ⟨⟨le_rfl, by linarith⟩, hx, hν⟩
        have hdist : dist (ξ, (x, ν)) (t₀, (x, ν)) < r_G := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ_mem.1.le)]
          exact max_lt ((by linarith [hξ_mem.2] : ξ - t₀ < h).trans hrG)
            (hh_pos.trans hrG)
        rw [hval]
        exact hunif (ξ, (x, ν)) hξ_K3 (t₀, (x, ν)) ht₀_K3 hdist
      have h0 : h < r₀ := hh_lt_r.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h1 : h < r₁ := hh_lt_r.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : h < r₂ := hh_lt_r.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      have h3 : h < r₃ := hh_lt_r.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have h4 : h < r₄ := hh_lt_r.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      have hg_dx : deriv (fun ξ ↦ g_n n ξ ν) x =
          ((n : ℝ) + 1) * (F_x (t₀ + h) x ν - F_x t₀ x ν) := by
        have hd1 : HasDerivAt (fun ξ ↦ F (t₀ + h) ξ ν) (F_x (t₀ + h) x ν) x := by
          have hc : HasDerivAt (fun ξ ↦ (t₀ + h, (ξ, ν))) (0, (1, 0)) x :=
            (hasDerivAt_const x (t₀ + h)).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x ν))
          have hd := (hF.differentiable (by simp) (t₀ + h, (x, ν))).hasFDerivAt.comp_hasDerivAt x hc
          rwa [← hFx_eq (t₀ + h) x ν] at hd
        have hd2 : HasDerivAt (fun ξ ↦ F t₀ ξ ν) (F_x t₀ x ν) x := by
          have hc : HasDerivAt (fun ξ ↦ (t₀, (ξ, ν))) (0, (1, 0)) x :=
            (hasDerivAt_const x t₀).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x ν))
          have hd := (hF.differentiable (by simp) (t₀, (x, ν))).hasFDerivAt.comp_hasDerivAt x hc
          rwa [← hFx_eq t₀ x ν] at hd
        change deriv (fun ξ ↦ ((n : ℝ) + 1) * (F (t₀ + h) ξ ν - F t₀ ξ ν)) x = _
        exact ((hd1.sub hd2).const_mul ((n : ℝ) + 1)).deriv
      have hg_dy : deriv (fun η ↦ g_n n x η) ν =
          ((n : ℝ) + 1) * (F_y (t₀ + h) x ν - F_y t₀ x ν) := by
        have hd1 : HasDerivAt (fun η ↦ F (t₀ + h) x η) (F_y (t₀ + h) x ν) ν := by
          have hc : HasDerivAt (fun η ↦ (t₀ + h, (x, η))) (0, (0, 1)) ν :=
            (hasDerivAt_const ν (t₀ + h)).prodMk ((hasDerivAt_const ν x).prodMk (hasDerivAt_id ν))
          have hd := (hF.differentiable (by simp) (t₀ + h, (x, ν))).hasFDerivAt.comp_hasDerivAt ν hc
          rwa [← hFy_eq (t₀ + h) x ν] at hd
        have hd2 : HasDerivAt (fun η ↦ F t₀ x η) (F_y t₀ x ν) ν := by
          have hc : HasDerivAt (fun η ↦ (t₀, (x, η))) (0, (0, 1)) ν :=
            (hasDerivAt_const ν t₀).prodMk ((hasDerivAt_const ν x).prodMk (hasDerivAt_id ν))
          have hd := (hF.differentiable (by simp) (t₀, (x, ν))).hasFDerivAt.comp_hasDerivAt ν hc
          rwa [← hFy_eq t₀ x ν] at hd
        change deriv (fun η ↦ ((n : ℝ) + 1) * (F (t₀ + h) x η - F t₀ x η)) ν = _
        exact ((hd1.sub hd2).const_mul ((n : ℝ) + 1)).deriv
      have hg_dxy : deriv (fun η ↦ deriv (fun ξ ↦ g_n n ξ η) x) ν =
          ((n : ℝ) + 1) * (F_xy (t₀ + h) x ν - F_xy t₀ x ν) := by
        have heq : (fun η ↦ deriv (fun ξ ↦ g_n n ξ η) x) =
            fun η ↦ ((n : ℝ) + 1) * (F_x (t₀ + h) x η - F_x t₀ x η) := funext fun η ↦ by
          have hd1 : HasDerivAt (fun ξ ↦ F (t₀ + h) ξ η) (F_x (t₀ + h) x η) x := by
            have hc : HasDerivAt (fun ξ ↦ (t₀ + h, (ξ, η))) (0, (1, 0)) x :=
              (hasDerivAt_const x (t₀ + h)).prodMk
                ((hasDerivAt_id x).prodMk (hasDerivAt_const x η))
            have hd :=
              (hF.differentiable (by simp) (t₀ + h, (x, η))).hasFDerivAt.comp_hasDerivAt x hc
            rwa [← hFx_eq (t₀ + h) x η] at hd
          have hd2 : HasDerivAt (fun ξ ↦ F t₀ ξ η) (F_x t₀ x η) x := by
            have hc : HasDerivAt (fun ξ ↦ (t₀, (ξ, η))) (0, (1, 0)) x :=
              (hasDerivAt_const x t₀).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x η))
            have hd := (hF.differentiable (by simp) (t₀, (x, η))).hasFDerivAt.comp_hasDerivAt x hc
            rwa [← hFx_eq t₀ x η] at hd
          change deriv (fun ξ ↦ ((n : ℝ) + 1) * (F (t₀ + h) ξ η - F t₀ ξ η)) x = _
          exact ((hd1.sub hd2).const_mul ((n : ℝ) + 1)).deriv
        rw [heq]
        have hd1 : HasDerivAt (fun η ↦ F_x (t₀ + h) x η) (F_xy (t₀ + h) x ν) ν := by
          let G := fun p : ℝ × (ℝ × ℝ) ↦ F_x p.1 p.2.1 p.2.2
          have hd : DifferentiableAt ℝ (G ∘ fun η ↦ (t₀ + h, (x, η))) ν :=
            (hFx_sm.differentiable (by simp) (t₀ + h, (x, ν))).comp ν
              ((differentiableAt_const (t₀ + h)).prodMk
                ((differentiableAt_const x).prodMk differentiableAt_id))
          exact hd.hasDerivAt
        have hd2 : HasDerivAt (fun η ↦ F_x t₀ x η) (F_xy t₀ x ν) ν := by
          let G := fun p : ℝ × (ℝ × ℝ) ↦ F_x p.1 p.2.1 p.2.2
          have hd : DifferentiableAt ℝ (G ∘ fun η ↦ (t₀, (x, η))) ν :=
            (hFx_sm.differentiable (by simp) (t₀, (x, ν))).comp ν
              ((differentiableAt_const t₀).prodMk
                ((differentiableAt_const x).prodMk differentiableAt_id))
          exact hd.hasDerivAt
        exact ((hd1.sub hd2).const_mul ((n : ℝ) + 1)).deriv
      have hg_dyx : deriv (fun ξ ↦ deriv (fun η ↦ g_n n ξ η) ν) x =
          ((n : ℝ) + 1) * (F_yx (t₀ + h) x ν - F_yx t₀ x ν) := by
        have heq : (fun ξ ↦ deriv (fun η ↦ g_n n ξ η) ν) =
            fun ξ ↦ ((n : ℝ) + 1) * (F_y (t₀ + h) ξ ν - F_y t₀ ξ ν) := funext fun ξ ↦ by
          have hd1 : HasDerivAt (fun η ↦ F (t₀ + h) ξ η) (F_y (t₀ + h) ξ ν) ν := by
            have hc : HasDerivAt (fun η ↦ (t₀ + h, (ξ, η))) (0, (0, 1)) ν :=
              (hasDerivAt_const ν (t₀ + h)).prodMk
                ((hasDerivAt_const ν ξ).prodMk (hasDerivAt_id ν))
            have hd :=
              (hF.differentiable (by simp) (t₀ + h, (ξ, ν))).hasFDerivAt.comp_hasDerivAt ν hc
            rwa [← hFy_eq (t₀ + h) ξ ν] at hd
          have hd2 : HasDerivAt (fun η ↦ F t₀ ξ η) (F_y t₀ ξ ν) ν := by
            have hc : HasDerivAt (fun η ↦ (t₀, (ξ, η))) (0, (0, 1)) ν :=
              (hasDerivAt_const ν t₀).prodMk ((hasDerivAt_const ν ξ).prodMk (hasDerivAt_id ν))
            have hd := (hF.differentiable (by simp) (t₀, (ξ, ν))).hasFDerivAt.comp_hasDerivAt ν hc
            rwa [← hFy_eq t₀ ξ ν] at hd
          change deriv (fun η ↦ ((n : ℝ) + 1) * (F (t₀ + h) ξ η - F t₀ ξ η)) ν = _
          exact ((hd1.sub hd2).const_mul ((n : ℝ) + 1)).deriv
        rw [heq]
        have hd1 : HasDerivAt (fun ξ ↦ F_y (t₀ + h) ξ ν) (F_yx (t₀ + h) x ν) x := by
          let G := fun p : ℝ × (ℝ × ℝ) ↦ F_y p.1 p.2.1 p.2.2
          have hd : DifferentiableAt ℝ (G ∘ fun ξ ↦ (t₀ + h, (ξ, ν))) x :=
            (hFy_sm.differentiable (by simp) (t₀ + h, (x, ν))).comp x
              ((differentiableAt_const (t₀ + h)).prodMk
                (differentiableAt_id.prodMk (differentiableAt_const ν)))
          exact hd.hasDerivAt
        have hd2 : HasDerivAt (fun ξ ↦ F_y t₀ ξ ν) (F_yx t₀ x ν) x := by
          let G := fun p : ℝ × (ℝ × ℝ) ↦ F_y p.1 p.2.1 p.2.2
          have hd : DifferentiableAt ℝ (G ∘ fun ξ ↦ (t₀, (ξ, ν))) x :=
            (hFy_sm.differentiable (by simp) (t₀, (x, ν))).comp x
              ((differentiableAt_const t₀).prodMk
                (differentiableAt_id.prodMk (differentiableAt_const ν)))
          exact hd.hasDerivAt
        exact ((hd1.sub hd2).const_mul ((n : ℝ) + 1)).deriv
      refine ⟨hmvt_apply F hF r₀ h0 hr₀, ?_, ?_, ?_, ?_⟩
      · rw [hg_dx, ← hcomm_tx t₀ x ν]
        exact hmvt_apply F_x hFx_sm r₁ h1 hr₁
      · rw [hg_dy, ← hcomm_ty t₀ x ν]
        exact hmvt_apply F_y hFy_sm r₂ h2 hr₂
      · rw [hg_dxy, ← hcomm_txy t₀ x ν]
        exact hmvt_apply F_xy hFxy_sm r₃ h3 hr₃
      · rw [hg_dyx, ← hcomm_tyx t₀ x ν]
        exact hmvt_apply F_yx hFyx_sm r₄ h4 hr₄

private lemma contDiff_iteratedDeriv_three_var {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (k : ℕ)
    (w₂ θ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ iteratedDeriv k σ (p.1 * p.2.1 + w₂ * p.2.2 + θ)) :=
  (contDiff_iteratedDeriv_infty k hσ).comp
    (((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).add contDiff_const)

private lemma xpow_iteratedDeriv_c11_mem (a b c d : ℝ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ∀ (m : ℕ) (w₁ w₂ θ : ℝ),
      C11Closure2D a b c d σ (fun x ν ↦ x ^ m * iteratedDeriv m σ (w₁ * x + w₂ * ν + θ))
  | 0, w₁, w₂, θ => by
    simpa only [pow_zero, one_mul, iteratedDeriv_zero] using ridge2D_c11_mem hσ w₁ w₂ θ
  | m + 1, w₁, w₂, θ => by
    let F : ℝ → ℝ → ℝ → ℝ := fun t x ν ↦ x ^ m * iteratedDeriv m σ (t * x + w₂ * ν + θ)
    have hF : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2) :=
      ((contDiff_fst.comp contDiff_snd).pow m).mul (contDiff_iteratedDeriv_three_var hσ m w₂ θ)
    have hstep :=
      deriv_t_c11Closure2D hF (fun t ↦ xpow_iteratedDeriv_c11_mem a b c d hσ m t w₂ θ) w₁
    have heq : (fun x ν ↦ deriv (fun s ↦ F s x ν) w₁) =
        fun x ν ↦ x ^ (m + 1) * iteratedDeriv (m + 1) σ (w₁ * x + w₂ * ν + θ) := by
      ext x ν
      have hd1 : HasDerivAt (iteratedDeriv m σ)
          (iteratedDeriv (m + 1) σ (w₁ * x + w₂ * ν + θ)) (w₁ * x + w₂ * ν + θ) := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_infty m hσ).differentiable (by simp) _).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ s * x + w₂ * ν + θ) x w₁ := by
        simpa using ((hasDerivAt_id w₁).mul_const x).add_const (w₂ * ν + θ)
      have hd := ((hd1.comp w₁ hd2).const_mul (x ^ m)).deriv
      change deriv (fun y ↦ x ^ m * (iteratedDeriv m σ ∘ fun s ↦ s * x + w₂ * ν + θ) y) w₁ = _
      rw [hd, pow_succ]; ring
    rwa [heq] at hstep

private lemma monomial2D_iteratedDeriv_c11_mem (a b c d : ℝ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (m : ℕ) : ∀ (n : ℕ) (w₁ w₂ θ : ℝ),
      C11Closure2D a b c d σ (fun x ν ↦
        x ^ m * ν ^ n * iteratedDeriv (m + n) σ (w₁ * x + w₂ * ν + θ))
  | 0, w₁, w₂, θ => by
    simpa only [pow_zero, mul_one, add_zero] using xpow_iteratedDeriv_c11_mem a b c d hσ m w₁ w₂ θ
  | n + 1, w₁, w₂, θ => by
    let F : ℝ → ℝ → ℝ → ℝ :=
      fun t x ν ↦ x ^ m * ν ^ n * iteratedDeriv (m + n) σ (w₁ * x + t * ν + θ)
    have hF : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2.1 p.2.2) := by
      have hm_sm : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 ^ m * p.2.2 ^ n) :=
        ((contDiff_fst.comp contDiff_snd).pow m).mul ((contDiff_snd.comp contDiff_snd).pow n)
      have harg : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦
          iteratedDeriv (m + n) σ (w₁ * p.2.1 + p.1 * p.2.2 + θ)) :=
        (contDiff_iteratedDeriv_infty (m + n) hσ).comp
          (((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add
            (contDiff_fst.mul (contDiff_snd.comp contDiff_snd))).add contDiff_const)
      exact hm_sm.mul harg
    have hstep := deriv_t_c11Closure2D hF
      (fun t ↦ monomial2D_iteratedDeriv_c11_mem a b c d hσ m n w₁ t θ) w₂
    have heq : (fun x ν ↦ deriv (fun s ↦ F s x ν) w₂) = fun x ν ↦
        x ^ m * ν ^ (n + 1) * iteratedDeriv (m + (n + 1)) σ (w₁ * x + w₂ * ν + θ) := by
      ext x ν
      have hd1 : HasDerivAt (iteratedDeriv (m + n) σ)
          (iteratedDeriv (m + n + 1) σ (w₁ * x + w₂ * ν + θ)) (w₁ * x + w₂ * ν + θ) := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_infty (m + n) hσ).differentiable (by simp) _).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ w₁ * x + s * ν + θ) ν w₂ := by
        have ha : HasDerivAt (fun s : ℝ ↦ s * ν) ν w₂ := by
          simpa using (hasDerivAt_id w₂).mul_const ν
        simpa [add_assoc, add_comm] using (ha.const_add (w₁ * x)).add_const θ
      have hd := ((hd1.comp w₂ hd2).const_mul (x ^ m * ν ^ n)).deriv
      change deriv (fun y ↦ x ^ m * ν ^ n *
        (iteratedDeriv (m + n) σ ∘ fun s ↦ w₁ * x + s * ν + θ) y) w₂ = _
      rw [hd, pow_succ, add_assoc]; ring
    rwa [heq] at hstep

private lemma monomial2D_c11_mem (a b c d : ℝ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hnp : ¬ NeuralNetwork.IsPolynomialFun σ) (m n : ℕ) :
    C11Closure2D a b c d σ (fun x ν ↦ x ^ m * ν ^ n) := by
  have hex : ∃ θ : ℝ, iteratedDeriv (m + n) σ θ ≠ 0 := by
    by_contra! hall
    exact hnp (NeuralNetwork.isPolynomialFun_of_iteratedDeriv_eq_zero hσ hall)
  obtain ⟨θ, hθ⟩ := hex
  let g₀ : ℝ → ℝ → ℝ := fun x ν ↦ x ^ m * ν ^ n * iteratedDeriv (m + n) σ (0 * x + 0 * ν + θ)
  have hg₀_mem : C11Closure2D a b c d σ g₀ := monomial2D_iteratedDeriv_c11_mem a b c d hσ m n 0 0 θ
  have hg₀_sm : ContDiff ℝ ∞ (Function.uncurry g₀) := by
    have heq : Function.uncurry g₀ = fun p : ℝ × ℝ ↦
        (p.1 ^ m * p.2 ^ n) * iteratedDeriv (m + n) σ θ := by
      ext ⟨x, ν⟩; simp [g₀]
    rw [heq]
    exact ((contDiff_fst.pow m).mul (contDiff_snd.pow n)).mul contDiff_const
  have hsm := smul_mem_c11Closure2D (iteratedDeriv (m + n) σ θ)⁻¹ hg₀_sm hg₀_mem
  have heq : (fun x ν ↦ (iteratedDeriv (m + n) σ θ)⁻¹ * g₀ x ν) = fun x ν ↦ x ^ m * ν ^ n := by
    ext x ν
    simp only [g₀, zero_mul, add_zero, zero_add]
    rw [mul_left_comm, inv_mul_cancel₀ hθ, mul_one]
  rwa [heq] at hsm

/-- Every bivariate polynomial lies in the $C^{1,1}([a, b] \times [c, d])$ closure of
zero-outer-bias single-hidden-layer neural networks with smooth non-polynomial activation `σ`. -/
theorem polynomial_c11_mem (a b c d : ℝ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hnp : ¬ NeuralNetwork.IsPolynomialFun σ)
    (N M : ℕ) (coeff : Fin N → Fin M → ℝ) :
    C11Closure2D a b c d σ
        (fun x ν ↦ ∑ m : Fin N, ∑ n : Fin M, coeff m n * x ^ m.val * ν ^ n.val) := by
  have hinner : ∀ m : Fin N, ∀ (S : Finset (Fin M)),
      C11Closure2D a b c d σ (fun x ν ↦ ∑ n ∈ S, coeff m n * x ^ m.val * ν ^ n.val) := by
    intro m S
    induction S using Finset.induction_on with
    | empty => simpa using zero_mem_c11Closure2D a b c d σ
    | @insert n S hn ih =>
      have hterm : C11Closure2D a b c d σ (fun x ν ↦ coeff m n * (x ^ m.val * ν ^ n.val)) :=
        smul_mem_c11Closure2D (coeff m n) ((contDiff_fst.pow m.val).mul (contDiff_snd.pow n.val))
          (monomial2D_c11_mem a b c d hσ hnp m.val n.val)
      have hterm_sm : ContDiff ℝ ∞
          (Function.uncurry fun x ν ↦ coeff m n * (x ^ m.val * ν ^ n.val)) :=
        contDiff_const.mul ((contDiff_fst.pow m.val).mul (contDiff_snd.pow n.val))
      have hih_sm : ContDiff ℝ ∞
          (Function.uncurry fun x ν ↦ ∑ j ∈ S, coeff m j * x ^ m.val * ν ^ j.val) :=
        ContDiff.sum fun j _ ↦
          (contDiff_const.mul (contDiff_fst.pow m.val)).mul (contDiff_snd.pow j.val)
      have hadd := add_mem_c11Closure2D hterm_sm hih_sm hterm ih
      have heq : (fun x ν ↦ coeff m n * (x ^ m.val * ν ^ n.val) +
          ∑ j ∈ S, coeff m j * x ^ m.val * ν ^ j.val) =
          fun x ν ↦ ∑ j ∈ insert n S, coeff m j * x ^ m.val * ν ^ j.val := by
        ext x ν; rw [Finset.sum_insert hn]; ring_nf
      rwa [heq] at hadd
  have houter : ∀ (S : Finset (Fin N)),
      C11Closure2D a b c d σ
          (fun x ν ↦ ∑ m ∈ S, ∑ n : Fin M, coeff m n * x ^ m.val * ν ^ n.val) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using zero_mem_c11Closure2D a b c d σ
    | @insert m S hm ih =>
      have hm_sm : ContDiff ℝ ∞
          (Function.uncurry fun x ν ↦ ∑ n : Fin M, coeff m n * x ^ m.val * ν ^ n.val) :=
        ContDiff.sum fun n _ ↦
          (contDiff_const.mul (contDiff_fst.pow m.val)).mul (contDiff_snd.pow n.val)
      have hih_sm : ContDiff ℝ ∞ (Function.uncurry
          fun x ν ↦ ∑ i ∈ S, ∑ n : Fin M, coeff i n * x ^ i.val * ν ^ n.val) :=
        ContDiff.sum fun i _ ↦ ContDiff.sum fun n _ ↦
          (contDiff_const.mul (contDiff_fst.pow i.val)).mul (contDiff_snd.pow n.val)
      have hadd := add_mem_c11Closure2D hm_sm hih_sm (hinner m Finset.univ) ih
      have heq : (fun x ν ↦ (∑ n : Fin M, coeff m n * x ^ m.val * ν ^ n.val) +
          ∑ i ∈ S, ∑ n : Fin M, coeff i n * x ^ i.val * ν ^ n.val) =
          fun x ν ↦ ∑ i ∈ insert m S, ∑ n : Fin M, coeff i n * x ^ i.val * ν ^ n.val := by
        ext x ν; rw [Finset.sum_insert hm]
      rwa [heq] at hadd
  exact houter Finset.univ

/-- Simultaneous $C^{1,1}$ approximation of any bivariate polynomial on `[a, b] × [c, d]` by a
zero-outer-bias single-hidden-layer neural network with smooth non-polynomial activation `σ`. -/
theorem exists_singleHiddenLayerZeroBias_c11_poly_approx {a b c d : ℝ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ)
    (N M : ℕ) (coeff : Fin N → Fin M → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let P : ℝ → ℝ → ℝ := fun x ν ↦ ∑ m : Fin N, ∑ n : Fin M, coeff m n * x ^ m.val * ν ^ n.val
    ∃ (K : ℕ) (W₁ : Matrix (Fin K) (Fin 2) ℝ) (b₁ w₂ : Fin K → ℝ),
      let h := (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |h (WithLp.toLp 2 ![x, ν]) - P x ν| < ε ∧
        |deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, ν])) x - deriv (fun ξ ↦ P ξ ν) x| < ε ∧
        |deriv (fun η ↦ h (WithLp.toLp 2 ![x, η])) ν - deriv (fun η ↦ P x η) ν| < ε ∧
        |deriv (fun η ↦ deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, η])) x) ν -
          deriv (fun η ↦ deriv (fun ξ ↦ P ξ η) x) ν| < ε ∧
        |deriv (fun ξ ↦ deriv (fun η ↦ h (WithLp.toLp 2 ![ξ, η])) ν) x -
          deriv (fun ξ ↦ deriv (fun η ↦ P ξ η) ν) x| < ε := by
  obtain ⟨K, W₁, b₁, w₂, _, hbd⟩ := polynomial_c11_mem a b c d hσ hσ_np N M coeff ε hε
  exact ⟨K, W₁, b₁, w₂, hbd⟩

end DeepOperator
