/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.NonsingularProps
public import PaperLib.Geometry.RetractRational.Rationality
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Real-Analytic Tubular Retractions, Relative Homotopy Stability, and Weierstrass Approximation

This module establishes three foundational real-analytic geometric tools on nonsingular real
affine algebraic sets under standard Lean axioms:

1. **Real-analytic closest-point tubular retraction**
   (`MvPolynomial.IsNonsingular.exists_analytic_closest_point_tubular_retraction`,
   `MvPolynomial.IsNonsingular.exists_analytic_tubular_retraction`): around any subset
   (in particular any compact subset `K ⊆ Y`) of a nonsingular real algebraic set `Y ⊆ σ → ℝ`,
   there exist an open neighborhood `Ω ⊆ σ → ℝ` and a real-analytic retraction
   `πY : (σ → ℝ) → (σ → ℝ)` onto `Y` fixing `Ω ∩ Y` such that `πY z` is the unique Euclidean
   `L²`-closest point on `Y` to `z` for every `z ∈ Ω`.
2. **Relative homotopy stability**
   (`MvPolynomial.IsNonsingular.exists_dist_lt_homotopicRel`,
   `MvPolynomial.IsNonsingular.exists_dist_lt_homotopicRel_of_compactSpace`,
   `MvPolynomial.IsNonsingular.exists_dist_lt_homotopic`,
   `MvPolynomial.IsNonsingular.exists_dist_lt_homotopic_of_compactSpace`): any continuous map
   `f : C(α, Y)` with precompact image into a nonsingular real algebraic set `Y` admits a uniform
   radius `δ > 0` within which any continuous map `g : C(α, Y)` matching `f` on `S ⊆ α` is
   homotopic to `f` relative to `S`.
3. **Real-analytic Weierstrass approximation**
   (`MvPolynomial.IsNonsingular.exists_analyticOnNhd_approx`): every continuous map `f : C(X, Ybar)`
   from a compact set `X ⊆ σ → ℝ` into a compact nonsingular real algebraic set `Ybar ⊆ τ → ℝ` can
   be uniformly `ε`-approximated on `X` by a real-analytic map `h : (σ → ℝ) → (τ → ℝ)` defined on
   an open neighborhood `W` of `X` with `h(W) ⊆ Ybar`.
4. **Domain-authentic witness on the unit circle**
   (`MvPolynomial.exists_analytic_tubular_retraction_and_approx_unitSphereLocus_one`): explicit
   real-analytic tubular retraction and real-analytic approximation witness on
   `TauCeti.unitSphereLocus 1`.

## Main declarations

- `MvPolynomial.IsNonsingular.exists_analytic_closest_point_tubular_retraction`
- `MvPolynomial.IsNonsingular.exists_analytic_tubular_retraction`
- `MvPolynomial.IsNonsingular.exists_dist_lt_homotopicRel`
- `MvPolynomial.IsNonsingular.exists_dist_lt_homotopicRel_of_compactSpace`
- `MvPolynomial.IsNonsingular.exists_dist_lt_homotopic`
- `MvPolynomial.IsNonsingular.exists_dist_lt_homotopic_of_compactSpace`
- `MvPolynomial.IsNonsingular.exists_analyticOnNhd_approx`
- `MvPolynomial.exists_analytic_tubular_retraction_and_approx_unitSphereLocus_one`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace MvPolynomial

/-! ### 1. Polynomial Fréchet derivatives and Lagrange-multiplier normal local inverse -/

section TubularRetraction

private lemma continuous_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun a : α ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a :=
      funext fun a ↦ Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasFDerivAt_eval_mvPolynomial {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (y : σ → ℝ) :
    HasFDerivAt (fun x : σ → ℝ ↦ eval x P)
      (∑ j : σ, eval y (pderiv j P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) y := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : (∑ j : σ, eval y (pderiv j (C c : MvPolynomial σ ℝ)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) = 0 := by simp
    simp_rw [eval_C, h0]
    exact hasFDerivAt_const c y
  | add p q hp hq =>
    have hadd : (∑ j : σ, eval y (pderiv j (p + q)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) =
        (∑ j : σ, eval y (pderiv j p) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) +
          (∑ j : σ, eval y (pderiv j q) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_add, map_add, add_smul]
    have hfun : (fun x : σ → ℝ ↦ eval x (p + q)) = fun x : σ → ℝ ↦ eval x p + eval x q := by
      ext x; exact map_add (eval x) p q
    rw [hfun, hadd]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have hmul := hp.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i).hasFDerivAt)
    have hfun : (fun x : σ → ℝ ↦ eval x (p * X i)) = fun x : σ → ℝ ↦ eval x p * x i := by
      ext x; simp
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Derivation.leibniz, pderiv_X, map_add, map_mul, eval_X, Pi.single_apply,
      apply_ite (eval y), map_one, map_zero]
    have hv : eval y p * v i = ∑ x : σ, (if i = x then eval y p else 0) * v x := by
      simp [ite_mul]
    rw [hv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring

private lemma hasFDerivAt_eval_pi {σ ι : Type*} [Fintype σ]
    (f : ι → MvPolynomial σ ℝ) (y : σ → ℝ) :
    HasFDerivAt (fun x : σ → ℝ ↦ fun i : ι ↦ eval x (f i))
      ((Matrix.mulVecLin (TauCeti.jacobiMatrixAt f y)).toContinuousLinearMap) y := by
  refine (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_eval_mvPolynomial (f i) y).congr_fderiv ?_
  ext v i
  simp [Matrix.mulVec, dotProduct]

private noncomputable def lagrangeNormalMap {σ : Type*} {k : ℕ}
    (f : Fin k → MvPolynomial σ ℝ) (p : (σ → ℝ) × (Fin k → ℝ)) :
    (σ → ℝ) × (Fin k → ℝ) :=
  (p.1 + (TauCeti.jacobiMatrixAt f p.1).transpose *ᵥ p.2, fun i ↦ eval p.1 (f i))

private lemma analyticAt_pi_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {g : E → ι → ℝ} {x : E}
    (hg : ∀ i : ι, AnalyticAt ℝ (fun z ↦ g z i) x) :
    AnalyticAt ℝ g x := by
  choose p hp using hg
  exact ⟨FormalMultilinearSeries.pi p, HasFPowerSeriesAt.pi hp⟩

private lemma analyticAt_prod_mk {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun z ↦ (f z, g z)) x := by
  have heq : (fun z ↦ (f z, g z)) = fun z ↦
      ContinuousLinearMap.inl ℝ F G (f z) + ContinuousLinearMap.inr ℝ F G (g z) := by
    ext z <;> simp
  rw [heq]
  exact (((ContinuousLinearMap.inl ℝ F G).analyticAt (f x)).comp hf).add
    (((ContinuousLinearMap.inr ℝ F G).analyticAt (g x)).comp hg)

private lemma analyticAt_lagrangeNormalMap {σ : Type*} [Fintype σ] {k : ℕ}
    (f : Fin k → MvPolynomial σ ℝ) (p₀ : (σ → ℝ) × (Fin k → ℝ)) :
    AnalyticAt ℝ (lagrangeNormalMap f) p₀ := by
  have hp1 : ∀ j : σ, AnalyticAt ℝ (fun p : (σ → ℝ) × (Fin k → ℝ) ↦ p.1 j) p₀ := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (σ → ℝ) (Fin k → ℝ))).analyticAt p₀
  have hp2 : ∀ i : Fin k, AnalyticAt ℝ (fun p : (σ → ℝ) × (Fin k → ℝ) ↦ p.2 i) p₀ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (σ → ℝ) (Fin k → ℝ))).analyticAt p₀
  have hfst : AnalyticAt ℝ (fun p : (σ → ℝ) × (Fin k → ℝ) ↦
      p.1 + (TauCeti.jacobiMatrixAt f p.1).transpose *ᵥ p.2) p₀ := by
    refine analyticAt_pi_fin fun j ↦ (hp1 j).add ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, TauCeti.jacobiMatrixAt_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      (AnalyticAt.aeval_mvPolynomial hp1 (pderiv j (f i))).mul (hp2 i)
  have hsnd : AnalyticAt ℝ (fun p : (σ → ℝ) × (Fin k → ℝ) ↦ fun i : Fin k ↦ eval p.1 (f i)) p₀ :=
    analyticAt_pi_fin fun i ↦ AnalyticAt.aeval_mvPolynomial hp1 (f i)
  exact analyticAt_prod_mk hfst hsnd

private noncomputable def lagrangeDerivLinearMap {σ : Type*} [Fintype σ] {k : ℕ}
    (J : Matrix (Fin k) σ ℝ) :
    ((σ → ℝ) × (Fin k → ℝ)) →L[ℝ] ((σ → ℝ) × (Fin k → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ (q.1 + J.transpose *ᵥ q.2, J *ᵥ q.1)
      map_add' := fun q₁ q₂ ↦ by simp [Matrix.mulVec_add, add_add_add_comm]
      map_smul' := fun c q ↦ by simp [Matrix.mulVec_smul, smul_add] }

private lemma hasFDerivAt_lagrangeNormalMap_zero {σ : Type*} [Fintype σ] {k : ℕ}
    (f : Fin k → MvPolynomial σ ℝ) (y : σ → ℝ) :
    HasFDerivAt (lagrangeNormalMap f)
      (lagrangeDerivLinearMap (TauCeti.jacobiMatrixAt f y)) (y, 0) := by
  have hfst_id : HasFDerivAt (fun p : (σ → ℝ) × (Fin k → ℝ) ↦ p.1)
      (ContinuousLinearMap.fst ℝ (σ → ℝ) (Fin k → ℝ)) (y, 0) :=
    (ContinuousLinearMap.fst ℝ (σ → ℝ) (Fin k → ℝ)).hasFDerivAt
  have hterm : ∀ i : Fin k, HasFDerivAt
      (fun p : (σ → ℝ) × (Fin k → ℝ) ↦
        p.2 i • (fun j : σ ↦ eval p.1 (pderiv j (f i))))
      (((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (σ → ℝ) (Fin k → ℝ))).smulRight
          (fun j : σ ↦ eval y (pderiv j (f i)))) (y, 0) := by
    intro i
    have hli : HasFDerivAt (fun p : (σ → ℝ) × (Fin k → ℝ) ↦ p.2 i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.snd ℝ (σ → ℝ) (Fin k → ℝ))) (y, 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (σ → ℝ) (Fin k → ℝ))).hasFDerivAt
    have hgi : DifferentiableAt ℝ (fun p : (σ → ℝ) × (Fin k → ℝ) ↦
        fun j : σ ↦ eval p.1 (pderiv j (f i))) (y, 0) :=
      (analyticAt_pi_fin fun j ↦ AnalyticAt.aeval_mvPolynomial
        (fun l ↦ ((ContinuousLinearMap.proj (R := ℝ) l).comp
          (ContinuousLinearMap.fst ℝ (σ → ℝ) (Fin k → ℝ))).analyticAt (y, 0))
        (pderiv j (f i))).differentiableAt
    simpa using hli.smul hgi.hasFDerivAt
  have hsum : HasFDerivAt
      (fun p : (σ → ℝ) × (Fin k → ℝ) ↦
        ∑ i : Fin k, p.2 i • (fun j : σ ↦ eval p.1 (pderiv j (f i))))
      (∑ i : Fin k, ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (σ → ℝ) (Fin k → ℝ))).smulRight
          (fun j : σ ↦ eval y (pderiv j (f i)))) (y, 0) :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hfst_eq : (fun p : (σ → ℝ) × (Fin k → ℝ) ↦
        p.1 + (TauCeti.jacobiMatrixAt f p.1).transpose *ᵥ p.2) =
      fun p ↦ p.1 + ∑ i : Fin k, p.2 i • (fun j : σ ↦ eval p.1 (pderiv j (f i))) := by
    ext p j
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hfst : HasFDerivAt (fun p : (σ → ℝ) × (Fin k → ℝ) ↦
      p.1 + (TauCeti.jacobiMatrixAt f p.1).transpose *ᵥ p.2)
      (ContinuousLinearMap.fst ℝ (σ → ℝ) (Fin k → ℝ) +
        ∑ i : Fin k, ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.snd ℝ (σ → ℝ) (Fin k → ℝ))).smulRight
            (fun j : σ ↦ eval y (pderiv j (f i)))) (y, 0) := by
    rw [hfst_eq]
    exact hfst_id.add hsum
  have hsnd : HasFDerivAt (fun p : (σ → ℝ) × (Fin k → ℝ) ↦ fun i : Fin k ↦ eval p.1 (f i))
      (((Matrix.mulVecLin (TauCeti.jacobiMatrixAt f y)).toContinuousLinearMap).comp
        (ContinuousLinearMap.fst ℝ (σ → ℝ) (Fin k → ℝ))) (y, 0) := by
    have hf_pi := hasFDerivAt_eval_pi f y
    exact hf_pi.comp (y, 0) hfst_id
  refine (hfst.prodMk hsnd).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q ↦ Prod.ext ?_ ?_
  · ext j; simp [lagrangeDerivLinearMap, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  · ext i; simp [lagrangeDerivLinearMap, Matrix.mulVec, dotProduct]

private lemma dotProduct_transpose_mulVec {σ : Type*} [Fintype σ] {k : ℕ}
    (J : Matrix (Fin k) σ ℝ) (v : σ → ℝ) (l : Fin k → ℝ) :
    v ⬝ᵥ (J.transpose *ᵥ l) = (J *ᵥ v) ⬝ᵥ l := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma eq_zero_of_dotProduct_self_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : v ⬝ᵥ v = 0) : v = 0 := by
  ext i
  have hsum : ∑ j : ι, v j * v j = 0 := hv
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp hsum
    i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp h0

private noncomputable def lagrangeDerivEquiv {σ : Type*} [Fintype σ] {k : ℕ}
    {J : Matrix (Fin k) σ ℝ} (hJ : Function.Surjective J.mulVec) :
    ((σ → ℝ) × (Fin k → ℝ)) ≃L[ℝ] ((σ → ℝ) × (Fin k → ℝ)) := by
  let L : ((σ → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ((σ → ℝ) × (Fin k → ℝ)) :=
    (lagrangeDerivLinearMap J).toLinearMap
  have hinj : Function.Injective L := by
    intro p₁ p₂ hp
    have h0 : L (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
    rcases hsub : p₁ - p₂ with ⟨δy, δl⟩
    rw [hsub] at h0
    have h1 : δy + J.transpose *ᵥ δl = 0 := by
      simpa [L, lagrangeDerivLinearMap] using congrArg Prod.fst h0
    have h2 : J *ᵥ δy = 0 := by
      simpa [L, lagrangeDerivLinearMap] using congrArg Prod.snd h0
    have hdot : δy ⬝ᵥ δy = 0 := by
      have hd := congrArg (δy ⬝ᵥ ·) h1
      rw [dotProduct_add, dotProduct_transpose_mulVec, h2, zero_dotProduct, add_zero,
        dotProduct_zero] at hd
      exact hd
    have hδy : δy = 0 := eq_zero_of_dotProduct_self_eq_zero hdot
    rw [hδy, zero_add] at h1
    obtain ⟨w, hw⟩ := hJ δl
    have hdl_dot : δl ⬝ᵥ δl = 0 := calc
      δl ⬝ᵥ δl = (J *ᵥ w) ⬝ᵥ δl := by rw [hw]
      _ = w ⬝ᵥ (J.transpose *ᵥ δl) := (dotProduct_transpose_mulVec J w δl).symm
      _ = 0 := by rw [h1, dotProduct_zero]
    have hδl : δl = 0 := eq_zero_of_dotProduct_self_eq_zero hdl_dot
    exact sub_eq_zero.mp (hsub.trans (Prod.ext hδy hδl))
  exact (LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv

private lemma coe_lagrangeDerivEquiv {σ : Type*} [Fintype σ] {k : ℕ}
    {J : Matrix (Fin k) σ ℝ} (hJ : Function.Surjective J.mulVec) :
    (lagrangeDerivEquiv hJ : ((σ → ℝ) × (Fin k → ℝ)) →L[ℝ] ((σ → ℝ) × (Fin k → ℝ))) =
      lagrangeDerivLinearMap J :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-! ### 2. Euclidean `L²` closest-point existence and local uniqueness -/

private noncomputable def euclidDist {σ : Type*} [Fintype σ] (a b : σ → ℝ) : ℝ :=
  Real.sqrt (∑ j : σ, (a j - b j) ^ 2)

private lemma norm_toLp_two_sub_eq_euclidDist {σ : Type*} [Fintype σ] (a b : σ → ℝ) :
    ‖WithLp.toLp 2 (a - b)‖ = euclidDist a b := by
  have hsq : ‖WithLp.toLp 2 (a - b)‖ ^ 2 = ∑ j : σ, (a j - b j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [euclidDist, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma euclidDist_self {σ : Type*} [Fintype σ] (a : σ → ℝ) : euclidDist a a = 0 := by
  simp [euclidDist]

private lemma euclidDist_comm {σ : Type*} [Fintype σ] (a b : σ → ℝ) :
    euclidDist a b = euclidDist b a := by
  simp only [euclidDist]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma euclidDist_nonneg {σ : Type*} [Fintype σ] (a b : σ → ℝ) : 0 ≤ euclidDist a b :=
  Real.sqrt_nonneg _

private lemma euclidDist_sq {σ : Type*} [Fintype σ] (a b : σ → ℝ) :
    euclidDist a b ^ 2 = ∑ j : σ, (a j - b j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j - b j))

private lemma euclidDist_triangle {σ : Type*} [Fintype σ] (a b c : σ → ℝ) :
    euclidDist a c ≤ euclidDist a b + euclidDist b c := by
  rw [← norm_toLp_two_sub_eq_euclidDist, ← norm_toLp_two_sub_eq_euclidDist,
    ← norm_toLp_two_sub_eq_euclidDist]
  have hsub : WithLp.toLp 2 (a - c) = WithLp.toLp 2 (a - b) + WithLp.toLp 2 (b - c) := by
    ext j; simp
  rw [hsub]
  exact norm_add_le _ _

private lemma continuous_euclidDist_left {σ : Type*} [Fintype σ] (b : σ → ℝ) :
    Continuous (fun a : σ → ℝ ↦ euclidDist a b) :=
  Real.continuous_sqrt.comp <|
    continuous_sum_real Finset.univ fun j _ ↦ ((continuous_apply j).sub continuous_const).pow 2

private lemma continuous_euclidDist_right {σ : Type*} [Fintype σ] (a : σ → ℝ) :
    Continuous (fun b : σ → ℝ ↦ euclidDist a b) :=
  Real.continuous_sqrt.comp <|
    continuous_sum_real Finset.univ fun j _ ↦ (continuous_const.sub (continuous_apply j)).pow 2

private lemma exists_euclidDist_minimizer {σ : Type*} [Fintype σ] {Y : Set (σ → ℝ)}
    (hY : IsClosed Y) {y₀ : σ → ℝ} (hy₀ : y₀ ∈ Y) (z : σ → ℝ) :
    ∃ y ∈ Y, ∀ y' ∈ Y, euclidDist z y ≤ euclidDist z y' := by
  let R := euclidDist z y₀
  let S : Set (σ → ℝ) := Y ∩ {y' : σ → ℝ | euclidDist z y' ≤ R}
  have hS_ne : S.Nonempty := ⟨y₀, hy₀, show euclidDist z y₀ ≤ R from le_rfl⟩
  have hS_closed : IsClosed S :=
    hY.inter (isClosed_le (continuous_euclidDist_right z) continuous_const)
  have hS_sub : S ⊆ Metric.closedBall z R := by
    intro y' ⟨_, hy'R⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff (euclidDist_nonneg z y₀)]
    intro j
    have hj_sq : (z j - y' j) ^ 2 ≤ R ^ 2 := calc
      (z j - y' j) ^ 2 ≤ ∑ i : σ, (z i - y' i) ^ 2 :=
        Finset.single_le_sum (f := fun i : σ ↦ (z i - y' i) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ = euclidDist z y' ^ 2 := (euclidDist_sq z y').symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (euclidDist_nonneg z y') hy'R 2
    rw [Real.dist_eq, abs_sub_comm]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hj_sq (euclidDist_nonneg z y₀))
  have hS_comp : IsCompact S := (ProperSpace.isCompact_closedBall z R).of_isClosed_subset
    hS_closed hS_sub
  obtain ⟨y, hyS, hy_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (continuous_euclidDist_right z).continuousOn
  refine ⟨y, hyS.1, fun y' hy' ↦ ?_⟩
  by_cases hy'R : euclidDist z y' ≤ R
  · exact hy_min ⟨hy', hy'R⟩
  · exact hyS.2.trans (le_of_not_ge hy'R)

private lemma exists_local_lagrange_chart {σ : Type*} [Fintype σ] {k : ℕ}
    {Y : Set (σ → ℝ)} (y₀ : Y) (f : Fin k → MvPolynomial σ ℝ) (g : MvPolynomial σ ℝ)
    (hf_van : ∀ y ∈ Y, ∀ i, eval y (f i) = 0) (hg₀ : eval y₀.val g ≠ 0)
    (hJ_surj : Function.Surjective (TauCeti.jacobiMatrixAt f y₀.val).mulVec)
    (hlocY : ∀ z : σ → ℝ, eval z g ≠ 0 → (z ∈ Y ↔ ∀ i, eval z (f i) = 0)) :
    ∃ (φ : OpenPartialHomeomorph ((σ → ℝ) × (Fin k → ℝ)) ((σ → ℝ) × (Fin k → ℝ)))
      (W₀ : Set ((σ → ℝ) × (Fin k → ℝ))) (U₂ : Set (σ → ℝ)) (r₀ : ℝ),
      (φ : ((σ → ℝ) × (Fin k → ℝ)) → ((σ → ℝ) × (Fin k → ℝ))) = lagrangeNormalMap f ∧
      IsOpen W₀ ∧ W₀ ⊆ φ.target ∧ AnalyticOnNhd ℝ φ.symm W₀ ∧
      IsOpen U₂ ∧ 0 < r₀ ∧
      (∀ u, euclidDist u y₀.val < 3 * r₀ → u ∈ U₂) ∧
      (∀ u ∈ U₂, (u, (0 : Fin k → ℝ)) ∈ W₀ ∧ (u, (0 : Fin k → ℝ)) ∈ φ.source ∧
        (φ.symm (u, 0)).1 ∈ Y) ∧
      (∀ y z : σ → ℝ, euclidDist y y₀.val < 3 * r₀ → euclidDist z y₀.val < 3 * r₀ →
        (y, (fderiv ℝ φ.symm (y, 0) (z - y, 0)).2) ∈ φ.source) := by
  let p₀ : (σ → ℝ) × (Fin k → ℝ) := (y₀.val, 0)
  have hH_base : lagrangeNormalMap f p₀ = p₀ :=
    Prod.ext (by simp [p₀, lagrangeNormalMap])
      (by ext i; simp [p₀, lagrangeNormalMap, hf_van y₀.val y₀.property])
  have hH_cd : ContDiffAt ℝ ω (lagrangeNormalMap f) p₀ :=
    (analyticAt_lagrangeNormalMap f p₀).contDiffAt
  have hH_fderiv : HasFDerivAt (lagrangeNormalMap f)
      (lagrangeDerivEquiv hJ_surj : ((σ → ℝ) × _) →L[ℝ] ((σ → ℝ) × _)) p₀ := by
    rw [coe_lagrangeDerivEquiv]
    exact hasFDerivAt_lagrangeNormalMap_zero f y₀.val
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let φ := hH_cd.toOpenPartialHomeomorph (lagrangeNormalMap f) hH_fderiv hn
  have hφ_coe : (φ : ((σ → ℝ) × (Fin k → ℝ)) → ((σ → ℝ) × (Fin k → ℝ))) =
      lagrangeNormalMap f := rfl
  have hmem_src : p₀ ∈ φ.source :=
    hH_cd.mem_toOpenPartialHomeomorph_source hH_fderiv hn
  have hsymm_cd : ContDiffAt ℝ ω φ.symm (lagrangeNormalMap f p₀) :=
    hH_cd.to_localInverse hH_fderiv hn
  rw [hH_base] at hsymm_cd
  obtain ⟨W₁, hW₁_nhds, hφ_an₁⟩ := hsymm_cd.analyticAt.exists_mem_nhds_analyticOnNhd
  obtain ⟨W₀, hW₀_sub, hW₀_open, hmem_W₀⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hW₁_nhds (φ.open_target.mem_nhds (hH_base ▸ φ.map_source hmem_src)))
  obtain ⟨hW₀_W₁, hW₀_tgt⟩ := Set.subset_inter_iff.mp hW₀_sub
  have hφ_an : AnalyticOnNhd ℝ φ.symm W₀ := hφ_an₁.mono hW₀_W₁
  have hsymm_base : φ.symm p₀ = p₀ := by
    have h := φ.left_inv hmem_src
    rwa [hφ_coe, hH_base] at h
  have hφ_cd2 : ContDiffOn ℝ (2 : ℕ) φ.symm W₀ := hφ_an.contDiffOn_of_completeSpace
  have hfderiv_cont : ContinuousOn (fderiv ℝ φ.symm) W₀ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : ℕ)) hW₀_open).mp hφ_cd2).2.2.continuousOn
  have hg_open : IsOpen {u : σ → ℝ | eval u g ≠ 0} := isOpen_ne.preimage (continuous_eval g)
  let U₁ : Set (σ → ℝ) :=
    {u | (u, (0 : Fin k → ℝ)) ∈ W₀} ∩ {u | (u, (0 : Fin k → ℝ)) ∈ φ.source}
  have hU₁_open : IsOpen U₁ :=
    (hW₀_open.preimage (continuous_id.prodMk continuous_const)).inter
      (φ.open_source.preimage (continuous_id.prodMk continuous_const))
  have hy₀_U₁ : y₀.val ∈ U₁ := ⟨hmem_W₀, hmem_src⟩
  have hπ₀_cont : ContinuousOn (fun z : σ → ℝ ↦ (φ.symm (z, 0)).1) U₁ :=
    (continuous_fst.comp_continuousOn hφ_an.continuousOn).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hu ↦ hu.1)
  have hπ₀_y₀ : (φ.symm p₀).1 = y₀.val := congrArg Prod.fst hsymm_base
  obtain ⟨U₂, hU₂_sub, hU₂_open, hy₀_U₂⟩ := mem_nhds_iff.mp <|
    Filter.inter_mem (hU₁_open.mem_nhds hy₀_U₁)
      ((hπ₀_cont.continuousAt (hU₁_open.mem_nhds hy₀_U₁)).preimage_mem_nhds
        (hg_open.mem_nhds (hπ₀_y₀.symm ▸ hg₀)))
  obtain ⟨hU₂_U₁, hU₂_g⟩ := Set.subset_inter_iff.mp hU₂_sub
  let μMap : (σ → ℝ) × (σ → ℝ) → (σ → ℝ) × (Fin k → ℝ) :=
    fun q ↦ (q.1, (fderiv ℝ φ.symm (q.1, 0) (q.2 - q.1, 0)).2)
  have hμ_cont : ContinuousAt μMap (y₀.val, y₀.val) := by
    have hq1 : ContinuousAt (fun q : (σ → ℝ) × (σ → ℝ) ↦ (q.1, (0 : Fin k → ℝ))) (y₀.val, y₀.val) :=
      (continuous_fst.prodMk continuous_const).continuousAt
    have hfd_at : ContinuousAt (fderiv ℝ φ.symm) p₀ :=
      hfderiv_cont.continuousAt (hW₀_open.mem_nhds hmem_W₀)
    have hfd : ContinuousAt (fun q : (σ → ℝ) × (σ → ℝ) ↦ fderiv ℝ φ.symm (q.1, 0))
        (y₀.val, y₀.val) := ContinuousAt.comp hfd_at hq1
    have hvec : ContinuousAt (fun q : (σ → ℝ) × (σ → ℝ) ↦ (q.2 - q.1, (0 : Fin k → ℝ)))
        (y₀.val, y₀.val) :=
      ((continuous_snd.sub continuous_fst).prodMk continuous_const).continuousAt
    have happ : ContinuousAt
        (fun q : (σ → ℝ) × (σ → ℝ) ↦ fderiv ℝ φ.symm (q.1, 0) (q.2 - q.1, 0)) (y₀.val, y₀.val) :=
      hfd.clm_apply hvec
    exact continuous_fst.continuousAt.prodMk (ContinuousAt.comp continuous_snd.continuousAt happ)
  have hμ_base : μMap (y₀.val, y₀.val) = p₀ := by
    refine Prod.ext rfl ?_
    change ((fderiv ℝ φ.symm p₀) ((y₀.val - y₀.val, 0))).2 = 0
    rw [sub_self, show ((0 : σ → ℝ), (0 : Fin k → ℝ)) = 0 from rfl, map_zero]
    rfl
  have hμ_nhds : μMap ⁻¹' φ.source ∈ 𝓝 (y₀.val, y₀.val) :=
    hμ_cont.preimage_mem_nhds (hμ_base.symm ▸ φ.open_source.mem_nhds hmem_src)
  rw [nhds_prod_eq] at hμ_nhds
  obtain ⟨V₁, hV₁, V₂, hV₂, hVV⟩ := Filter.mem_prod_iff.mp hμ_nhds
  obtain ⟨R₀, hR₀_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hU₂_open.mem_nhds hy₀_U₂) hV₁) hV₂)
  let r₀ : ℝ := R₀ / 3
  have hr₀_pos : 0 < r₀ := by positivity
  have hball_euclid : ∀ u : σ → ℝ, euclidDist u y₀.val < 3 * r₀ → u ∈ U₂ ∩ V₁ ∩ V₂ := by
    intro u hu
    have huR : euclidDist u y₀.val < R₀ := by linarith [show 3 * r₀ = R₀ by ring]
    refine hball_sub (Metric.mem_ball.mpr ?_)
    rw [dist_pi_lt_iff hR₀_pos]
    intro j
    have hj_sq : (u j - y₀.val j) ^ 2 ≤ euclidDist u y₀.val ^ 2 := by
      rw [euclidDist_sq]
      exact Finset.single_le_sum (f := fun i : σ ↦ (u i - y₀.val i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
    rw [Real.dist_eq]
    calc
      |u j - y₀.val j| = Real.sqrt ((u j - y₀.val j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (euclidDist u y₀.val ^ 2) := Real.sqrt_le_sqrt hj_sq
      _ = euclidDist u y₀.val := Real.sqrt_sq (euclidDist_nonneg u y₀.val)
      _ < R₀ := huR
  refine ⟨φ, W₀, U₂, r₀, hφ_coe, hW₀_open, hW₀_tgt, hφ_an, hU₂_open, hr₀_pos,
    fun u hu ↦ (hball_euclid u hu).1.1, fun u hu ↦ ?_,
    fun y z hy hz ↦ show μMap (y, z) ∈ φ.source from
      hVV ⟨(hball_euclid y hy).1.2, (hball_euclid z hz).2⟩⟩
  have hu₁ := hU₂_U₁ hu
  refine ⟨hu₁.1, hu₁.2, ?_⟩
  have hmap := φ.right_inv (hW₀_tgt hu₁.1)
  rw [hφ_coe] at hmap
  exact (hlocY (φ.symm (u, 0)).1 (hU₂_g hu)).mpr fun i ↦ congrFun (congrArg Prod.snd hmap) i

private lemma eq_symm_fst_of_isMin_euclidDist {σ : Type*} [Fintype σ] {k : ℕ}
    {Y : Set (σ → ℝ)} {f : Fin k → MvPolynomial σ ℝ}
    (hf_van : ∀ y ∈ Y, ∀ i, eval y (f i) = 0)
    {φ : OpenPartialHomeomorph ((σ → ℝ) × (Fin k → ℝ)) ((σ → ℝ) × (Fin k → ℝ))}
    (hφ_coe : (φ : ((σ → ℝ) × (Fin k → ℝ)) → ((σ → ℝ) × (Fin k → ℝ))) = lagrangeNormalMap f)
    {W₀ : Set ((σ → ℝ) × (Fin k → ℝ))} (hW₀_tgt : W₀ ⊆ φ.target)
    (hφ_an : AnalyticOnNhd ℝ φ.symm W₀)
    {U₂ : Set (σ → ℝ)} (hU₂_open : IsOpen U₂)
    (hU₂_mem : ∀ u ∈ U₂, (u, (0 : Fin k → ℝ)) ∈ W₀ ∧ (u, (0 : Fin k → ℝ)) ∈ φ.source ∧
      (φ.symm (u, 0)).1 ∈ Y)
    {y z : σ → ℝ} (hyY : y ∈ Y) (hyU₂ : y ∈ U₂) (hzU₂ : z ∈ U₂)
    (hμ_src : (y, (fderiv ℝ φ.symm (y, 0) (z - y, 0)).2) ∈ φ.source)
    (hy_min : ∀ y' ∈ Y, euclidDist z y ≤ euclidDist z y') :
    y = (φ.symm (z, 0)).1 := by
  let line : ℝ → (σ → ℝ) := fun t ↦ y + t • (z - y)
  let c : ℝ → (σ → ℝ) × (Fin k → ℝ) := fun t ↦ φ.symm (line t, 0)
  have hline0 : line 0 = y := by simp [line]
  have hHy0 : lagrangeNormalMap f (y, 0) = (y, 0) :=
    Prod.ext (by simp [lagrangeNormalMap]) (by ext i; simp [lagrangeNormalMap, hf_van y hyY])
  have hc0 : c 0 = (y, 0) := by
    change φ.symm (line 0, 0) = (y, 0)
    rw [hline0]
    have h := φ.left_inv (hU₂_mem y hyU₂).2.1
    rwa [hφ_coe, hHy0] at h
  have hline_d0 : HasDerivAt line (z - y) 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ (line t, (0 : Fin k → ℝ))) (z - y, 0) 0 :=
    hline_d0.prodMk (hasDerivAt_const 0 0)
  have hc_deriv : HasDerivAt c (fderiv ℝ φ.symm (y, 0) (z - y, 0)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt 0 ?_ hline_deriv
    simpa [hline0] using (hφ_an (y, 0) (hU₂_mem y hyU₂).1).differentiableAt.hasFDerivAt
  let w₀ : σ → ℝ := (fderiv ℝ φ.symm (y, 0) (z - y, 0)).1
  let μ₀ : Fin k → ℝ := (fderiv ℝ φ.symm (y, 0) (z - y, 0)).2
  have hline_ev : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ U₂ := by
    have hline_cont : Continuous line :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem_nhds : U₂ ∈ 𝓝 (line 0) := by rw [hline0]; exact hU₂_open.mem_nhds hyU₂
    exact hline_cont.continuousAt.preimage_mem_nhds hmem_nhds
  have hHc_ev : (lagrangeNormalMap f ∘ c) =ᶠ[𝓝 0] fun t : ℝ ↦ (line t, (0 : Fin k → ℝ)) := by
    filter_upwards [hline_ev] with t ht
    simpa [c, hφ_coe] using φ.right_inv (hW₀_tgt (hU₂_mem (line t) ht).1)
  have hHc_deriv₁ : HasDerivAt (lagrangeNormalMap f ∘ c)
      (lagrangeDerivLinearMap (TauCeti.jacobiMatrixAt f y) (w₀, μ₀)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt 0 ?_ hc_deriv
    simpa [hc0] using hasFDerivAt_lagrangeNormalMap_zero f y
  have hderiv_eq := hHc_deriv₁.unique (hline_deriv.congr_of_eventuallyEq hHc_ev)
  have hw_eq1 : w₀ + (TauCeti.jacobiMatrixAt f y).transpose *ᵥ μ₀ = z - y :=
    congrArg Prod.fst hderiv_eq
  have hw_eq2 : TauCeti.jacobiMatrixAt f y *ᵥ w₀ = 0 :=
    congrArg Prod.snd hderiv_eq
  have hloc_min : IsLocalMin (fun t : ℝ ↦ ∑ j : σ, (z j - (c t).1 j) ^ 2) 0 := by
    filter_upwards [hline_ev] with t ht
    have hle := hy_min (c t).1 (hU₂_mem (line t) ht).2.2
    have hc01 : (c 0).1 = y := congrArg Prod.fst hc0
    rw [hc01, ← euclidDist_sq z y, ← euclidDist_sq z (c t).1]
    exact pow_le_pow_left₀ (euclidDist_nonneg z y) hle 2
  have hsq_deriv : HasDerivAt (fun t : ℝ ↦ ∑ j : σ, (z j - (c t).1 j) ^ 2)
      (∑ j : σ, -(2 * (z j - y j) * w₀ j)) 0 := by
    have hc1_deriv : HasDerivAt (fun t : ℝ ↦ (c t).1) w₀ 0 :=
      (ContinuousLinearMap.fst ℝ (σ → ℝ) (Fin k → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hc_deriv
    have hc01 : (c 0).1 = y := congrArg Prod.fst hc0
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hcj : HasDerivAt (fun t : ℝ ↦ (c t).1 j) (w₀ j) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
        0 hc1_deriv
    have hsub : HasDerivAt (fun t : ℝ ↦ z j - (c t).1 j) (-w₀ j) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (z j)).fun_sub hcj
    refine (hsub.pow 2).congr_deriv ?_
    simp [hc01]
  have hfermat : (∑ j : σ, -(2 * (z j - y j) * w₀ j)) = 0 :=
    hloc_min.hasDerivAt_eq_zero hsq_deriv
  have horth : w₀ ⬝ᵥ (z - y) = 0 := by
    change ∑ j : σ, w₀ j * (z j - y j) = 0
    have h2 : (-2 : ℝ) * ∑ j : σ, w₀ j * (z j - y j) =
        ∑ j : σ, -(2 * (z j - y j) * w₀ j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hw0_dot : w₀ ⬝ᵥ w₀ = 0 := by
    have hd := congrArg (w₀ ⬝ᵥ ·) hw_eq1
    rw [dotProduct_add, dotProduct_transpose_mulVec, hw_eq2, zero_dotProduct, add_zero, horth] at hd
    exact hd
  have hw0 : w₀ = 0 := eq_zero_of_dotProduct_self_eq_zero hw0_dot
  rw [hw0, zero_add] at hw_eq1
  have hH_ymu : φ (y, μ₀) = (z, 0) := by
    rw [hφ_coe]
    refine Prod.ext ?_ ?_
    · ext j
      have hj : ((TauCeti.jacobiMatrixAt f y).transpose *ᵥ μ₀) j = z j - y j :=
        congrFun hw_eq1 j
      simp only [lagrangeNormalMap, Pi.add_apply]
      linarith
    · ext i; simp [lagrangeNormalMap, hf_van y hyY]
  have hz_tgt := hW₀_tgt (hU₂_mem z hzU₂).1
  have hinj := φ.injOn hμ_src (φ.map_target hz_tgt) (hH_ymu.trans (φ.right_inv hz_tgt).symm)
  exact congrArg Prod.fst hinj

private lemma exists_local_analytic_closest_point_ball {σ : Type*} [Fintype σ]
    {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y) (y₀ : Y) :
    ∃ (r₀ : ℝ) (π₀ : (σ → ℝ) → (σ → ℝ)),
      0 < r₀ ∧
      AnalyticOnNhd ℝ π₀ {z | euclidDist z y₀.val < r₀} ∧
      (∀ z, euclidDist z y₀.val < r₀ → π₀ z ∈ Y) ∧
      (∀ z, euclidDist z y₀.val < r₀ → ∀ y ∈ Y,
        (∀ y' ∈ Y, euclidDist z y ≤ euclidDist z y') ↔ y = π₀ z) := by
  obtain ⟨k, f, g, hfI, hg₀, hJ_surj, hlocY⟩ :
      ∃ (k : ℕ) (f : Fin k → MvPolynomial σ ℝ) (g : MvPolynomial σ ℝ),
        (∀ i, f i ∈ vanishingIdeal ℝ Y) ∧ eval y₀.val g ≠ 0 ∧
        Function.Surjective (TauCeti.jacobiMatrixAt f y₀.val).mulVec ∧
        (∀ z : σ → ℝ, eval z g ≠ 0 → (z ∈ Y ↔ ∀ i, eval z (f i) = 0)) := by
    obtain ⟨f, g, hfI, hg₀, hJ_surj, hlocY, -⟩ :=
      IsNonsingularAt.exists_local_defining_eqs hY (hYns y₀)
    exact ⟨_, f, g, hfI, hg₀, hJ_surj, hlocY⟩
  have hf_van : ∀ y ∈ Y, ∀ i, eval y (f i) = 0 := fun y hy i ↦ by
    simpa using mem_vanishingIdeal_iff.mp (hfI i) y hy
  obtain ⟨φ, W₀, U₂, r₀, hφ_coe, _, hW₀_tgt, hφ_an, hU₂_open, hr₀_pos,
      hball_U₂, hU₂_mem, hμ_src⟩ :=
    exists_local_lagrange_chart y₀ f g hf_van hg₀ hJ_surj hlocY
  let π₀ : (σ → ℝ) → (σ → ℝ) := fun z ↦ (φ.symm (z, 0)).1
  have hπ₀_an : AnalyticOnNhd ℝ π₀ {z | euclidDist z y₀.val < r₀} := fun z hz ↦ by
    have hz' : euclidDist z y₀.val < r₀ := hz
    have hzW₀ : (z, (0 : Fin k → ℝ)) ∈ W₀ := (hU₂_mem z (hball_U₂ z (by linarith))).1
    have h_inl : AnalyticAt ℝ (fun w : σ → ℝ ↦ (w, (0 : Fin k → ℝ))) z :=
      (ContinuousLinearMap.inl ℝ (σ → ℝ) (Fin k → ℝ)).analyticAt z
    have h_symm : AnalyticAt ℝ (fun w : σ → ℝ ↦ φ.symm (w, 0)) z :=
      AnalyticAt.comp (hφ_an (z, (0 : Fin k → ℝ)) hzW₀) h_inl
    exact AnalyticAt.comp ((ContinuousLinearMap.fst ℝ (σ → ℝ) (Fin k → ℝ)).analyticAt _) h_symm
  refine ⟨r₀, π₀, hr₀_pos, hπ₀_an,
    fun z hz ↦ (hU₂_mem z (hball_U₂ z (by linarith))).2.2, fun z hz ↦ ?_⟩
  have huniq : ∀ y ∈ Y, (∀ y' ∈ Y, euclidDist z y ≤ euclidDist z y') → y = π₀ z := by
    intro y hyY hy_min
    have hzy : euclidDist z y < r₀ := (hy_min y₀.val y₀.property).trans_lt hz
    have hy_ball : euclidDist y y₀.val < 3 * r₀ := by
      have htri := euclidDist_triangle y z y₀.val
      rw [euclidDist_comm y z] at htri
      linarith
    have hz_ball : euclidDist z y₀.val < 3 * r₀ := by linarith
    exact eq_symm_fst_of_isMin_euclidDist hf_van hφ_coe hW₀_tgt hφ_an hU₂_open hU₂_mem
      hyY (hball_U₂ y hy_ball) (hball_U₂ z hz_ball) (hμ_src y z hy_ball hz_ball) hy_min
  obtain ⟨y_min, hy_min_Y, hy_min_le⟩ := exists_euclidDist_minimizer hY.isClosed y₀.property z
  have hy_eq : y_min = π₀ z := huniq y_min hy_min_Y hy_min_le
  exact fun y hyY ↦ ⟨huniq y hyY, fun h ↦ h ▸ hy_eq ▸ hy_min_le⟩

private lemma exists_uniform_ball_subset_open {ι : Type*} [PseudoMetricSpace ι]
    {K Ω : Set ι} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ z : ι, dist z y < δ → z ∈ Ω := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hy ↦ hy.elim⟩
  have hrad : ∀ y : K, ∃ r : ℝ, 0 < r ∧ Metric.ball y.val (2 * r) ⊆ Ω := fun y ↦ by
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hΩ y.val (hKΩ y.property)
    exact ⟨R / 2, half_pos hR, by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hsub⟩
  choose r hr_pos hball using hrad
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun y : K ↦ Metric.ball y.val (r y))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos _)⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hKne
    obtain ⟨i, hi⟩ := mem_iUnion₂.mp (hs_cov hy₀)
    exact ⟨i, hi.1⟩
  obtain ⟨i_min, _, hi_min_le⟩ := s.exists_min_image r hs_ne
  refine ⟨r i_min, hr_pos i_min, fun y hyK z hzy ↦ ?_⟩
  obtain ⟨i, hi_s, hy_ball⟩ := mem_iUnion₂.mp (hs_cov hyK)
  refine hball i (Metric.mem_ball.mpr ?_)
  have h1 : dist z y < r i := hzy.trans_le (hi_min_le i hi_s)
  have h2 : dist y i.val < r i := Metric.mem_ball.mp hy_ball
  linarith [dist_triangle z y i.val]

/-- **Real-analytic closest-point tubular retraction**: for any nonsingular real algebraic set
`Y ⊆ σ → ℝ` and any subset `K ⊆ Y` (in particular any compact subset `K ⊆ Y`), there exist an open
neighborhood `Ω ⊆ σ → ℝ` of `K` and a real-analytic retraction `πY : (σ → ℝ) → (σ → ℝ)` onto `Y`
fixing `Ω ∩ Y` such that for every `z ∈ Ω`, `πY z` is the unique point of `Y` minimizing the
Euclidean `L²` distance `‖WithLp.toLp 2 (z - y)‖` over `y ∈ Y`. -/
theorem IsNonsingular.exists_analytic_closest_point_tubular_retraction {σ : Type*} [Fintype σ]
    {Y K : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y) (hKY : K ⊆ Y) :
    ∃ (Ω : Set (σ → ℝ)) (πY : (σ → ℝ) → (σ → ℝ)),
      IsOpen Ω ∧ K ⊆ Ω ∧ AnalyticOnNhd ℝ πY Ω ∧
      (∀ z ∈ Ω, πY z ∈ Y) ∧ (∀ y ∈ Ω ∩ Y, πY y = y) ∧
      (∀ z ∈ Ω, ∀ y ∈ Y,
        (∀ y' ∈ Y, ‖WithLp.toLp 2 (z - y)‖ ≤ ‖WithLp.toLp 2 (z - y')‖) ↔ y = πY z) := by
  classical
  choose r₀ π₀ hr₀_pos hπ₀_an hπ₀_Y hπ₀_uniq using
    fun y₀ : Y ↦ exists_local_analytic_closest_point_ball hY hYns y₀
  let B : Y → Set (σ → ℝ) := fun y₀ ↦ {z : σ → ℝ | euclidDist z y₀.val < r₀ y₀}
  have hB_open : ∀ y₀ : Y, IsOpen (B y₀) := fun y₀ ↦
    isOpen_lt (continuous_euclidDist_left y₀.val) continuous_const
  let Ω : Set (σ → ℝ) := ⋃ (y₀ : Y) (_ : y₀.val ∈ K), B y₀
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun y₀ ↦ isOpen_iUnion fun _ ↦ hB_open y₀
  have hKΩ : K ⊆ Ω := fun y hyK ↦
    mem_iUnion₂.mpr ⟨⟨y, hKY hyK⟩, hyK,
      show euclidDist y y < r₀ ⟨y, hKY hyK⟩ by rw [euclidDist_self]; exact hr₀_pos _⟩
  let πY : (σ → ℝ) → (σ → ℝ) := fun z ↦
    if h : ∃ y ∈ Y, ∀ y' ∈ Y, euclidDist z y ≤ euclidDist z y' then Classical.choose h else 0
  have hπY_eq : ∀ (y₀ : Y), ∀ z ∈ B y₀, πY z = π₀ y₀ z := by
    intro y₀ z hz
    have hex : ∃ y ∈ Y, ∀ y' ∈ Y, euclidDist z y ≤ euclidDist z y' :=
      ⟨π₀ y₀ z, hπ₀_Y y₀ z hz, (hπ₀_uniq y₀ z hz (π₀ y₀ z) (hπ₀_Y y₀ z hz)).mpr rfl⟩
    have hπ : πY z = Classical.choose hex := by simp only [πY, hex, ↓reduceDIte]
    rw [hπ]
    obtain ⟨hyY, hmin⟩ := Classical.choose_spec hex
    exact (hπ₀_uniq y₀ z hz _ hyY).mp hmin
  have hπY_an : AnalyticOnNhd ℝ πY Ω := by
    intro z hz
    obtain ⟨y₀, _, hzB⟩ := mem_iUnion₂.mp hz
    exact (hπ₀_an y₀ z hzB).congr <|
      Filter.eventuallyEq_of_mem ((hB_open y₀).mem_nhds hzB) fun w hw ↦ (hπY_eq y₀ w hw).symm
  have hπY_mem : ∀ z ∈ Ω, πY z ∈ Y := by
    intro z hz
    obtain ⟨y₀, _, hzB⟩ := mem_iUnion₂.mp hz
    rw [hπY_eq y₀ z hzB]
    exact hπ₀_Y y₀ z hzB
  have hπY_uniq : ∀ z ∈ Ω, ∀ y ∈ Y,
      (∀ y' ∈ Y, ‖WithLp.toLp 2 (z - y)‖ ≤ ‖WithLp.toLp 2 (z - y')‖) ↔ y = πY z := by
    intro z hz y hyY
    obtain ⟨y₀, _, hzB⟩ := mem_iUnion₂.mp hz
    simp_rw [norm_toLp_two_sub_eq_euclidDist]
    rw [hπY_eq y₀ z hzB]
    exact hπ₀_uniq y₀ z hzB y hyY
  have hπY_id : ∀ y ∈ Ω ∩ Y, πY y = y := by
    rintro y ⟨hyΩ, hyY⟩
    exact ((hπY_uniq y hyΩ y hyY).mp fun y' _ ↦ by simp).symm
  exact ⟨Ω, πY, hΩ_open, hKΩ, hπY_an, hπY_mem, hπY_id, hπY_uniq⟩

/-- **Real-analytic tubular retraction around compact subsets**: for any nonsingular real algebraic
set `Y ⊆ σ → ℝ` and any compact subset `K ⊆ Y`, there exist an open neighborhood `Ω ⊆ σ → ℝ` of `K`
and a real-analytic retraction `πY : (σ → ℝ) → (σ → ℝ)` onto `Y` fixing `Ω ∩ Y`. -/
theorem IsNonsingular.exists_analytic_tubular_retraction {σ : Type*} [Fintype σ]
    {Y K : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y)
    (hK : IsCompact K) (hKY : K ⊆ Y) :
    ∃ (Ω : Set (σ → ℝ)) (πY : (σ → ℝ) → (σ → ℝ)),
      IsOpen Ω ∧ K ⊆ Ω ∧ AnalyticOnNhd ℝ πY Ω ∧
      (∀ z ∈ Ω, πY z ∈ Y) ∧ (∀ y ∈ Ω ∩ Y, πY y = y) := by
  obtain ⟨Ω, πY, hΩ, hKΩ, han, hmem, hid, -⟩ :=
    IsNonsingular.exists_analytic_closest_point_tubular_retraction hY hYns hKY
  obtain ⟨δ, hδ, htube⟩ := exists_uniform_ball_subset_open hK hΩ hKΩ
  let Ω₀ : Set (σ → ℝ) := ⋃ y ∈ K, Metric.ball y δ
  have hsub : Ω₀ ⊆ Ω := fun z hz ↦ by
    obtain ⟨y, hyK, hzy⟩ := mem_iUnion₂.mp hz
    exact htube y hyK z (Metric.mem_ball.mp hzy)
  exact ⟨Ω₀, πY, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball,
    fun y hyK ↦ mem_biUnion hyK (Metric.mem_ball_self hδ),
    han.mono hsub, fun z hz ↦ hmem z (hsub hz), fun y hy ↦ hid y ⟨hsub hy.1, hy.2⟩⟩

end TubularRetraction

/-! ### 3. Relative homotopy stability and real-analytic Weierstrass approximation -/

section HomotopyAndApproximation

/-- **Relative homotopy stability for maps with precompact image**: if `Y ⊆ τ → ℝ` is a nonsingular
real algebraic set, `S ⊆ α` is any subset, and `f : C(α, Y)` has compact image closure in `τ → ℝ`,
then there exists `δ > 0` such that any `g : C(α, Y)` uniformly within `δ` of `f` and matching `f`
on `S` is homotopic to `f` relative to `S`. -/
theorem IsNonsingular.exists_dist_lt_homotopicRel {α τ : Type*} [TopologicalSpace α] [Fintype τ]
    {Y : Set (τ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y)
    (S : Set α) (f : C(α, Y)) (hcomp : IsCompact (closure (Subtype.val '' Set.range f))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : C(α, Y),
      (∀ a : α, dist (g a) (f a) < δ) → (∀ a ∈ S, g a = f a) → f.HomotopicRel g S := by
  let K : Set (τ → ℝ) := closure (Subtype.val '' Set.range f)
  have hKY : K ⊆ Y := closure_minimal
    (by rintro _ ⟨y, _, rfl⟩; exact y.property) hY.isClosed
  obtain ⟨Ω, πY, hΩ_open, hKΩ, hπY_an, hπY_mem, hπY_id⟩ :=
    IsNonsingular.exists_analytic_tubular_retraction hY hYns hcomp hKY
  obtain ⟨δ, hδ_pos, hδ_tube⟩ := exists_uniform_ball_subset_open hcomp hΩ_open hKΩ
  refine ⟨δ, hδ_pos, fun g hg_dist hg_eq ↦ ?_⟩
  let seg : unitInterval × α → (τ → ℝ) :=
    fun p ↦ (1 - (p.1 : ℝ)) • (f p.2).val + (p.1 : ℝ) • (g p.2).val
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp (f.continuous.comp continuous_snd))).add
      ((continuous_subtypeVal.comp continuous_fst).smul
        (continuous_subtypeVal.comp (g.continuous.comp continuous_snd)))
  have hseg_Ω : ∀ p : unitInterval × α, seg p ∈ Ω := by
    intro ⟨t, a⟩
    have hfa_K : (f a).val ∈ K := subset_closure ⟨f a, mem_range_self a, rfl⟩
    refine hδ_tube (f a).val hfa_K (seg (t, a)) ?_
    have hdiff : seg (t, a) - (f a).val = (t : ℝ) • ((g a).val - (f a).val) := by
      ext j; simp [seg]; ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    calc
      (t : ℝ) * ‖(g a).val - (f a).val‖ ≤ 1 * ‖(g a).val - (f a).val‖ :=
        mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)
      _ = dist (g a) (f a) := by rw [one_mul, Subtype.dist_eq, dist_eq_norm]
      _ < δ := hg_dist a
  have hH_cont : Continuous (fun p : unitInterval × α ↦
      (⟨πY (seg p), hπY_mem (seg p) (hseg_Ω p)⟩ : Y)) :=
    Continuous.subtype_mk (hπY_an.continuousOn.comp_continuous hseg_cont hseg_Ω) _
  refine ⟨{
    toHomotopy := {
      toContinuousMap := ⟨_, hH_cont⟩
      map_zero_left := fun a ↦ Subtype.ext <| by
        have h0 : seg (0, a) = (f a).val := by simp [seg]
        simpa [h0] using hπY_id (f a).val ⟨h0 ▸ hseg_Ω (0, a), (f a).property⟩
      map_one_left := fun a ↦ Subtype.ext <| by
        have h1 : seg (1, a) = (g a).val := by simp [seg]
        simpa [h1] using hπY_id (g a).val ⟨h1 ▸ hseg_Ω (1, a), (g a).property⟩ }
    prop' := fun t a haS ↦ Subtype.ext <| by
      have ht : seg (t, a) = (f a).val := by
        ext j
        have hgj : (g a).val j = (f a).val j := congrFun (congrArg Subtype.val (hg_eq a haS)) j
        simp [seg, hgj]; ring
      simpa [ht] using hπY_id (f a).val ⟨ht ▸ hseg_Ω (t, a), (f a).property⟩ }⟩

/-- **Relative homotopy stability on compact domains**: if `α` is compact and `Y ⊆ τ → ℝ` is a
nonsingular real algebraic set, then every `f : C(α, Y)` and `S ⊆ α` admit `δ > 0` such that any
`g : C(α, Y)` within `δ` of `f` matching `f` on `S` is homotopic to `f` relative to `S`. -/
theorem IsNonsingular.exists_dist_lt_homotopicRel_of_compactSpace {α τ : Type*}
    [TopologicalSpace α] [CompactSpace α] [Fintype τ] {Y : Set (τ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y) (S : Set α) (f : C(α, Y)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : C(α, Y),
      (∀ a : α, dist (g a) (f a) < δ) → (∀ a ∈ S, g a = f a) → f.HomotopicRel g S := by
  have hK : IsCompact (Subtype.val '' Set.range f) :=
    (isCompact_range f.continuous).image continuous_subtypeVal
  refine IsNonsingular.exists_dist_lt_homotopicRel hY hYns S f ?_
  rwa [hK.isClosed.closure_eq]

/-- **Homotopy stability for maps with precompact image**: non-relative specialization (`S = ∅`) of
`MvPolynomial.IsNonsingular.exists_dist_lt_homotopicRel`. -/
theorem IsNonsingular.exists_dist_lt_homotopic {α τ : Type*} [TopologicalSpace α] [Fintype τ]
    {Y : Set (τ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y)
    (f : C(α, Y)) (hcomp : IsCompact (closure (Subtype.val '' Set.range f))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : C(α, Y), (∀ a : α, dist (g a) (f a) < δ) → f.Homotopic g := by
  obtain ⟨δ, hδ, H⟩ := IsNonsingular.exists_dist_lt_homotopicRel hY hYns ∅ f hcomp
  exact ⟨δ, hδ, fun g hg ↦ (ContinuousMap.homotopicRel_empty).mp (H g hg fun _ h ↦ h.elim)⟩

/-- **Homotopy stability on compact domains**: non-relative specialization (`S = ∅`) of
`MvPolynomial.IsNonsingular.exists_dist_lt_homotopicRel_of_compactSpace`. -/
theorem IsNonsingular.exists_dist_lt_homotopic_of_compactSpace {α τ : Type*}
    [TopologicalSpace α] [CompactSpace α] [Fintype τ] {Y : Set (τ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y) (f : C(α, Y)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : C(α, Y), (∀ a : α, dist (g a) (f a) < δ) → f.Homotopic g := by
  obtain ⟨δ, hδ, H⟩ := IsNonsingular.exists_dist_lt_homotopicRel_of_compactSpace hY hYns ∅ f
  exact ⟨δ, hδ, fun g hg ↦ (ContinuousMap.homotopicRel_empty).mp (H g hg fun _ h ↦ h.elim)⟩

private lemma exists_mvPolynomial_approx_on_compact {σ : Type*} {X : Set (σ → ℝ)}
    (hX : IsCompact X) (g : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial σ ℝ, ∀ x : X, |eval x.val P - g x| < ε := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let evalAlgHom : MvPolynomial σ ℝ →ₐ[ℝ] C(X, ℝ) :=
    { toFun := fun P ↦ ⟨fun x : X ↦ eval x.val P, (continuous_eval P).comp continuous_subtypeVal⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      commutes' := fun _ ↦ by ext; simp }
  have hsep : evalAlgHom.range.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : σ, x.val i ≠ y.val i := by
      by_contra hall; push Not at hall; exact hxy (Subtype.ext (funext hall))
    exact ⟨fun z : X ↦ z.val i, ⟨evalAlgHom (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩,
      by ext z; simp [evalAlgHom]⟩, hi⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    evalAlgHom.range hsep
  have hg_mem : g ∈ closure (evalAlgHom.range : Set C(X, ℝ)) :=
    show g ∈ evalAlgHom.range.topologicalClosure by rw [hdense]; trivial
  obtain ⟨_, ⟨P, rfl⟩, hP_dist⟩ := Metric.mem_closure_iff.mp hg_mem ε hε
  refine ⟨P, fun x ↦ ?_⟩
  have hlt : dist (evalAlgHom P x) (g x) < ε :=
    (ContinuousMap.dist_apply_le_dist x).trans_lt (by simpa [dist_comm] using hP_dist)
  simpa [evalAlgHom, Real.dist_eq] using hlt

/-- **Real-analytic Weierstrass approximation**: for any compact subset `X ⊆ σ → ℝ`, any compact
nonsingular real algebraic set `Ybar ⊆ τ → ℝ`, any continuous map `f : C(X, Ybar)`, and any `ε > 0`,
there exist an open neighborhood `W ⊆ σ → ℝ` of `X` and a real-analytic map
`h : (σ → ℝ) → (τ → ℝ)` on `W` mapping `W` into `Ybar` such that `dist (h x.1) (f x).1 < ε` for
every `x : X`. -/
theorem IsNonsingular.exists_analyticOnNhd_approx {σ τ : Type*} [Fintype σ] [Fintype τ]
    {X : Set (σ → ℝ)} {Ybar : Set (τ → ℝ)} (hXcomp : IsCompact X)
    (hYbar : IsAlgebraicSet ℝ Ybar) (hYcomp : IsCompact Ybar)
    (hYns : IsNonsingular ℝ Ybar) (f : C(X, Ybar)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Set (σ → ℝ)) (h : (σ → ℝ) → (τ → ℝ)),
      IsOpen W ∧ X ⊆ W ∧ AnalyticOnNhd ℝ h W ∧ (∀ w ∈ W, h w ∈ Ybar) ∧
        ∀ x : X, dist (h x.val) (f x).val < ε := by
  rcases Ybar.eq_empty_or_nonempty with rfl | hYne
  · have hXempty : X = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ (f ⟨x, hx⟩).property
    subst hXempty
    exact ⟨∅, 0, isOpen_empty, Subset.rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun x ↦
        x.property.elim⟩
  obtain ⟨Ω, πY, hΩ_open, hYΩ, hπY_an, hπY_mem, hπY_id⟩ :=
    IsNonsingular.exists_analytic_tubular_retraction hYbar hYns hYcomp Subset.rfl
  obtain ⟨δ₀, hδ₀_pos, hδ₀_tube⟩ := exists_uniform_ball_subset_open hYcomp hΩ_open hYΩ
  let r : ℝ := δ₀ / 2
  have hr_pos : 0 < r := half_pos hδ₀_pos
  let T : Set (τ → ℝ) := (fun p : (τ → ℝ) × (τ → ℝ) ↦ p.1 + p.2) ''
    (Ybar ×ˢ Metric.closedBall 0 r)
  have hT_comp : IsCompact T :=
    (hYcomp.prod (ProperSpace.isCompact_closedBall (0 : τ → ℝ) r)).image
      (continuous_fst.add continuous_snd)
  have hT_Ω : T ⊆ Ω := by
    rintro _ ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩
    refine hδ₀_tube y hy (y + v) ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    have hvr : ‖v‖ ≤ δ₀ / 2 := by simpa [r, Metric.mem_closedBall, dist_zero_right] using hv
    linarith
  have hY_T : Ybar ⊆ T := fun y hy ↦
    ⟨(y, 0), ⟨hy, Metric.mem_closedBall_self hr_pos.le⟩, add_zero y⟩
  let Ur : Set (τ → ℝ) := ⋃ y ∈ Ybar, Metric.ball y r
  have hUr_open : IsOpen Ur := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hUr_T : Ur ⊆ T := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz
    refine ⟨(y, z - y), ⟨hy, ?_⟩, add_sub_cancel y z⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hzy).le
  have hπY_uc : UniformContinuousOn πY T :=
    hT_comp.uniformContinuousOn_of_continuous (hπY_an.continuousOn.mono hT_Ω)
  obtain ⟨η₀, hη₀_pos, hη₀_uc⟩ := Metric.uniformContinuousOn_iff.mp hπY_uc ε hε
  let η : ℝ := min r η₀
  have hη_pos : 0 < η := lt_min hr_pos hη₀_pos
  choose P hP using fun j : τ ↦ exists_mvPolynomial_approx_on_compact hXcomp
    ⟨fun x : X ↦ (f x).val j, (continuous_apply j).comp (continuous_subtypeVal.comp f.continuous)⟩
    hη_pos
  let Pmap : (σ → ℝ) → (τ → ℝ) := fun w j ↦ eval w (P j)
  have hP_an : AnalyticOnNhd ℝ Pmap univ := fun w _ ↦
    analyticAt_pi_fin fun j ↦ AnalyticOnNhd.eval_mvPolynomial (P j) w (mem_univ w)
  let W : Set (σ → ℝ) := Pmap ⁻¹' Ur
  have hP_cont : Continuous Pmap := continuous_pi fun j ↦ continuous_eval (P j)
  have hW_open : IsOpen W := hUr_open.preimage hP_cont
  have hP_dist : ∀ x : X, dist (Pmap x.val) (f x).val < η := fun x ↦ by
    rw [dist_pi_lt_iff hη_pos]
    intro j
    simpa [Pmap, Real.dist_eq] using hP j x
  have hXW : X ⊆ W := fun x hx ↦
    mem_biUnion (f ⟨x, hx⟩).property
      (Metric.mem_ball.mpr ((hP_dist ⟨x, hx⟩).trans_le (min_le_left r η₀)))
  have hW_Ω : ∀ w ∈ W, Pmap w ∈ Ω := fun w hw ↦ hT_Ω (hUr_T hw)
  have hh_an : AnalyticOnNhd ℝ (fun w ↦ πY (Pmap w)) W := fun w hw ↦
    (hπY_an (Pmap w) (hW_Ω w hw)).comp (hP_an w (mem_univ w))
  refine ⟨W, fun w ↦ πY (Pmap w), hW_open, hXW, hh_an,
    fun w hw ↦ hπY_mem (Pmap w) (hW_Ω w hw), fun x ↦ ?_⟩
  have hPx_T : Pmap x.val ∈ T := hUr_T (hXW x.property)
  have hfx_T : (f x).val ∈ T := hY_T (f x).property
  have hfx_id : πY (f x).val = (f x).val := hπY_id (f x).val ⟨hYΩ (f x).property, (f x).property⟩
  rw [← hfx_id]
  exact hη₀_uc (Pmap x.val) hPx_T (f x).val hfx_T ((hP_dist x).trans_le (min_le_right r η₀))

private lemma isCompact_unitSphereLocus (n : ℕ) : IsCompact (TauCeti.unitSphereLocus n) := by
  have hclosed : IsClosed (TauCeti.unitSphereLocus n) :=
    (isUniformlyRetractRational_unitSphereLocus n).isAlgebraicSet.isClosed
  refine (ProperSpace.isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1).of_isClosed_subset hclosed ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro j
  have hsum : ∑ i : Fin (n + 1), u i ^ 2 = 1 := TauCeti.mem_unitSphereLocus_iff.mp hu
  have hj : u j ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← hsum]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ j)
  simpa [Real.dist_eq] using abs_le.mpr (abs_le_of_sq_le_sq' hj zero_le_one)

/-- **Non-vacuity witness on the unit circle `S¹ = TauCeti.unitSphereLocus 1`**: the compact
nonsingular algebraic curve `S¹ ⊆ Fin 2 → ℝ` admits both an ambient real-analytic closest-point
tubular retraction and uniform real-analytic `ε`-approximations on ambient open neighborhoods for
every continuous self-map `f : C(S¹, S¹)` and `ε > 0`. -/
theorem exists_analytic_tubular_retraction_and_approx_unitSphereLocus_one
    (f : C(TauCeti.unitSphereLocus 1, TauCeti.unitSphereLocus 1)) {ε : ℝ} (hε : 0 < ε) :
    (∃ (Ω : Set (Fin 2 → ℝ)) (πS : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsOpen Ω ∧ TauCeti.unitSphereLocus 1 ⊆ Ω ∧ AnalyticOnNhd ℝ πS Ω ∧
      (∀ z ∈ Ω, πS z ∈ TauCeti.unitSphereLocus 1) ∧
      (∀ y ∈ Ω ∩ TauCeti.unitSphereLocus 1, πS y = y)) ∧
    (∃ (W : Set (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsOpen W ∧ TauCeti.unitSphereLocus 1 ⊆ W ∧ AnalyticOnNhd ℝ h W ∧
      (∀ w ∈ W, h w ∈ TauCeti.unitSphereLocus 1) ∧
      ∀ x : TauCeti.unitSphereLocus 1, dist (h x.val) (f x).val < ε) :=
  ⟨IsNonsingular.exists_analytic_tubular_retraction
      (isUniformlyRetractRational_unitSphereLocus 1).isAlgebraicSet
      (isNonsingular_unitSphereLocus 1) (isCompact_unitSphereLocus 1) Subset.rfl,
    IsNonsingular.exists_analyticOnNhd_approx (isCompact_unitSphereLocus 1)
      (isUniformlyRetractRational_unitSphereLocus 1).isAlgebraicSet
      (isCompact_unitSphereLocus 1) (isNonsingular_unitSphereLocus 1) f hε⟩

end HomotopyAndApproximation

end MvPolynomial
