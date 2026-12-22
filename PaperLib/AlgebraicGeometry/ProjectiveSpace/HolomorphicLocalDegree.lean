module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.JacobianCriterion
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousBezout

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.PerfectSpace
import PaperLib.AlgebraicGeometry.ProjectiveSpace.IsolatedZeroJacobian
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Local Holomorphic Degree and Persistence of Isolated Complex Polynomial Zeros

This module proves that every isolated complex zero `a : Fin R → ℂ` of a square complex polynomial
system `F : Fin R → MvPolynomial (Fin R) ℂ` persists inside any isolating Euclidean ball
`Metric.ball a ε` under sufficiently small smooth (in particular, polynomial) perturbations.

The proof uses Heinz's analytic degree integral in real coordinates `ℝ^{2R}` together with the
Piola identity:
1. For any `C²` map `u : ℝ^m → ℝ^m`, the columns of the adjugate Jacobian satisfy the Piola
   divergence-free identity `∑ k, ∂_k (adj(Du)_{k j}) = 0`, proved via `IsSymmSndFDerivAt.eq` and
   `Matrix.sum_fderiv_adjugate_eq_zero_of_comm`.
2. For any `C^∞` linear homotopy `H t x = (1 - t) • F_r x + t • G_r x` and smooth compactly
   supported test function `φ`,
   `∂_t (φ(H t x) · det(D_x H t x)) = div_x (φ(H t x) · adj(D_x H t x) · (G_r x - F_r x))`.
3. By `MeasureTheory.integral_divergence_eq_zero` and differentiation under the integral sign,
   `t ↦ ∫_{U} φ(H t x) · det(D_x H t x) dx` is constant on `[0, 1]` whenever `H t` avoids
   `tsupport φ` on `∂U`.
4. For the complex polynomial map `f`, `(fderiv ℝ f x).det = Complex.normSq (fderiv ℂ f x).det ≥ 0`
   everywhere (`LinearMap.det_restrictScalars_eq_normSq`), and by
   `det_jacobiMatrix_ne_zero_of_isIsolatedZero` the Jacobian determinant is nonzero arbitrarily
   close to `a`, forcing the integral at `t = 0` to be strictly positive. If a small perturbation
   `g` had no zero in `Metric.ball a ε`, choosing `φ` supported inside a ball disjoint from
   `g '' closedBall a ε` would make the integral vanish at `t = 1`, a contradiction.

## Main results

* `PaperLib.AlgebraicGeometry.contDiff_eval_mvPoly_system`: polynomial evaluation `Fin R → ℂ →
  Fin R → ℂ` is complex `C^∞`.
* `PaperLib.AlgebraicGeometry.fderiv_eval_mvPoly_system_eq_jacobiMatrix`: the complex Fréchet
  derivative of polynomial evaluation has matrix `jacobiMatrix F x`.
* `PaperLib.AlgebraicGeometry.exists_zero_in_ball_of_isIsolatedZero_of_norm_sub_lt`: persistence of
  an isolated complex zero under sufficiently small `C^∞` perturbations on `Metric.closedBall a ε`.
* `PaperLib.AlgebraicGeometry.exists_poly_zero_in_ball_of_isIsolatedZero_of_norm_sub_lt`:
  specialization to polynomial perturbations.

## References

* E. Heinz, *"An elementary analytic theory of the degree of mapping in n-dimensional space"*,
  Journal of Mathematics and Mechanics **8**(2) (1959), 231–247.
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965.
* A. J. Sommese and C. W. Wampler, *The Numerical Solution of Systems of Polynomials Arising in
  Engineering and Science*, World Scientific, 2005, Chapter 8.
* Karthik Sheshadri, *A short proof of a quadratic lower bound on the border determinantal
  complexity of $x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple human exposition*,
  arXiv:2606.11090 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace AlgebraicGeometry

open MvPolynomial Matrix MeasureTheory
open scoped Topology ContDiff

/-! ### 1. Complex smoothness and Jacobian matrix of polynomial evaluation -/

section PolynomialCalculus

/-- Complex polynomial evaluation `x ↦ (eval x (F i))_i` is complex `C^∞`. -/
theorem contDiff_eval_mvPoly_system {R : ℕ} (F : Fin R → MvPolynomial (Fin R) ℂ) :
    ContDiff ℂ ∞ (fun x : Fin R → ℂ ↦ fun i : Fin R ↦ eval x (F i)) :=
  (TauCeti.analyticOnNhd_eval_family F).contDiff

/-- The complex Fréchet derivative of polynomial evaluation `x ↦ (eval x (F i))_i` equals the
linear map associated to the evaluated Jacobian matrix `(jacobiMatrix F).map (eval x)`. -/
theorem fderiv_eval_mvPoly_system_eq_jacobiMatrix {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) ℂ) (x : Fin R → ℂ) :
    (fderiv ℂ (fun z : Fin R → ℂ ↦ fun i : Fin R ↦ eval z (F i)) x).toLinearMap =
      ((jacobiMatrix F).map (eval x)).mulVecLin := by
  rw [TauCeti.fderiv_eval_family]
  congr 1
  ext i j
  simp [TauCeti.jacobiMatrixAt_apply, jacobiMatrix_apply]

private lemma det_fderiv_real_eval_mvPoly_system {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) ℂ) (x : Fin R → ℂ) :
    (fderiv ℝ (fun z : Fin R → ℂ ↦ fun i : Fin R ↦ eval z (F i)) x).toLinearMap.det =
      Complex.normSq (eval x (jacobiMatrix F).det) := by
  have hres :
      fderiv ℝ (fun z : Fin R → ℂ ↦ fun i : Fin R ↦ eval z (F i)) x =
        (fderiv ℂ (fun z : Fin R → ℂ ↦ fun i : Fin R ↦ eval z (F i)) x).restrictScalars ℝ :=
    (((contDiff_eval_mvPoly_system F).differentiable (by simp) x).hasFDerivAt.restrictScalars
      ℝ).fderiv
  rw [hres]
  change
    ((fderiv ℂ (fun z : Fin R → ℂ ↦ fun i : Fin R ↦ eval z (F i)) x).toLinearMap.restrictScalars
      ℝ).det = _
  rw [LinearMap.det_restrictScalars_eq_normSq, fderiv_eval_mvPoly_system_eq_jacobiMatrix]
  have hmat :
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin R)) (Pi.basisFun ℂ (Fin R))
        ((jacobiMatrix F).map (eval x)).mulVecLin =
        (jacobiMatrix F).map (eval x) := by
    ext i j
    simp
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin R)), hmat]
  change Complex.normSq ((eval x).mapMatrix (jacobiMatrix F)).det = _
  rw [← RingHom.map_det]

end PolynomialCalculus

/-! ### 2. Real-coordinate Jacobi formula, Piola identity, and Heinz divergence identity -/

section HeinzPiola

private noncomputable def realJacMat {m : ℕ} (u : (Fin m → ℝ) → (Fin m → ℝ))
    (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ u x (Pi.single j 1) i

private lemma det_realJacMat_eq_det_fderiv {m : ℕ} (u : (Fin m → ℝ) → (Fin m → ℝ))
    (x : Fin m → ℝ) :
    (realJacMat u x).det = (fderiv ℝ u x).toLinearMap.det := by
  have hmat : realJacMat u x =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
        (fderiv ℝ u x).toLinearMap := by
    ext i j
    simp [realJacMat]
  rw [hmat, LinearMap.det_toMatrix]

private lemma contDiff_realJacMat_entry {m : ℕ} {n : ℕ∞ω} {u : (Fin m → ℝ) → (Fin m → ℝ)}
    (hu : ContDiff ℝ (n + 1) u) (i j : Fin m) :
    ContDiff ℝ n (fun x ↦ realJacMat u x i j) := by
  have h1 : ContDiff ℝ n (fderiv ℝ u) := hu.fderiv_right le_rfl
  have h2 : ContDiff ℝ n (fun x ↦ fderiv ℝ u x (Pi.single j 1)) :=
    h1.clm_apply contDiff_const
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).contDiff.comp h2

private lemma hasFDerivAt_realJacMat_entry {m : ℕ} {u : (Fin m → ℝ) → (Fin m → ℝ)}
    (hu : ContDiff ℝ 2 u) (x : Fin m → ℝ) (i j : Fin m) :
    HasFDerivAt (fun y ↦ realJacMat u y i j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        ((ContinuousLinearMap.apply ℝ (Fin m → ℝ) (Pi.single j 1)).comp
          (fderiv ℝ (fderiv ℝ u) x))) x := by
  have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have h2 := (ContinuousLinearMap.apply ℝ (Fin m → ℝ) (Pi.single j 1)).hasFDerivAt.comp x h1
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp x h2

private lemma contDiff_adjugate_realJacMat_entry {m : ℕ} {n : ℕ∞ω}
    {u : (Fin m → ℝ) → (Fin m → ℝ)} (hu : ContDiff ℝ (n + 1) u) (k j : Fin m) :
    ContDiff ℝ n (fun x ↦ (realJacMat u x).adjugate k j) :=
  ContDiff.matrix_adjugate (contDiff_realJacMat_entry hu) k j

/-- **Piola identity**: for every `C²` map `u : ℝ^m → ℝ^m` and every coordinate `j`, the
divergence of the `j`-th column of `adj(Du)` vanishes identically. -/
private lemma piola_identity {m : ℕ} {u : (Fin m → ℝ) → (Fin m → ℝ)}
    (hu : ContDiff ℝ 2 u) (x : Fin m → ℝ) (j : Fin m) :
    (∑ k : Fin m, fderiv ℝ (fun y ↦ (realJacMat u y).adjugate k j) x (Pi.single k 1)) = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ u x :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp)
  have hpiola := Matrix.sum_fderiv_adjugate_eq_zero_of_comm
    (fun y ↦ (realJacMat u y).transpose) (fun k ↦ Pi.single k (1 : ℝ)) x
    (fun k l ↦ (hasFDerivAt_realJacMat_entry hu x l k).differentiableAt)
    (fun i k l ↦ by
      simp only [Matrix.transpose_apply]
      rw [(hasFDerivAt_realJacMat_entry hu x l k).fderiv,
        (hasFDerivAt_realJacMat_entry hu x l i).fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.apply_apply]
      exact congrFun (hsymm.eq (Pi.single i 1) (Pi.single k 1)) l)
    j
  simpa only [← Matrix.adjugate_transpose, Matrix.transpose_apply] using hpiola

/-- **Heinz's divergence identity**: for any smooth linear homotopy
`H t x = (1 - t) • F x + t • G x` and smooth test function `φ`,
`∂_t (φ(H t x) det(D_x H t x)) = div_x (φ(H t x) adj(D_x H t x) (G x - F x))`. -/
private lemma heinz_divergence_identity {m : ℕ}
    {F G : (Fin m → ℝ) → (Fin m → ℝ)} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {φ : (Fin m → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (t : ℝ) (x : Fin m → ℝ) :
    let H : ℝ → (Fin m → ℝ) → (Fin m → ℝ) := fun s y ↦ (1 - s) • F y + s • G y
    let V : ℝ → (Fin m → ℝ) → (Fin m → ℝ) :=
      fun s y ↦ φ (H s y) • ((realJacMat (H s) y).adjugate *ᵥ (G y - F y))
    HasDerivAt (fun s ↦ φ (H s x) * (realJacMat (H s) x).det)
      (∑ k : Fin m, fderiv ℝ (V t) x (Pi.single k 1) k) t := by
  intro H V
  have hH_smooth : ∀ s : ℝ, ContDiff ℝ ∞ (H s) := fun s ↦
    (hF.const_smul (1 - s)).add (hG.const_smul s)
  have hH_fderiv : ∀ (s : ℝ) (y : Fin m → ℝ),
      fderiv ℝ (H s) y = (1 - s) • fderiv ℝ F y + s • fderiv ℝ G y := fun s y ↦ by
    have h1 := (hF.differentiable (by simp) y).hasFDerivAt.const_smul (1 - s)
    have h2 := (hG.differentiable (by simp) y).hasFDerivAt.const_smul s
    exact (h1.add h2).fderiv
  have hH_t : HasDerivAt (fun s ↦ H s x) (G x - F x) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (F x)
    have h2 := (hasDerivAt_id t).smul_const (G x)
    convert h1.add h2 using 1
    · ext s i
      simp [H]
    · ext i
      simp
      ring
  have hφH_t : HasDerivAt (fun s ↦ φ (H s x)) (fderiv ℝ φ (H t x) (G x - F x)) t :=
    (hφ.differentiable (by simp) (H t x)).hasFDerivAt.comp_hasDerivAt t hH_t
  have hJ_t : ∀ i j : Fin m,
      HasDerivAt (fun s ↦ realJacMat (H s) x i j)
        (realJacMat (fun y ↦ G y - F y) x i j) t := fun i j ↦ by
    have hfn : (fun s ↦ realJacMat (H s) x i j) =
        fun s ↦ (1 - s) * realJacMat F x i j + s * realJacMat G x i j := by
      ext s
      simp [realJacMat, hH_fderiv]
    rw [hfn]
    have hsub : realJacMat (fun y ↦ G y - F y) x i j =
        realJacMat G x i j - realJacMat F x i j := by
      have hd : fderiv ℝ (fun y ↦ G y - F y) x = fderiv ℝ G x - fderiv ℝ F x :=
        ((hG.differentiable (by simp) x).hasFDerivAt.sub
          (hF.differentiable (by simp) x).hasFDerivAt).fderiv
      simp [realJacMat, hd]
    rw [hsub]
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (realJacMat F x i j)
    have h2 := (hasDerivAt_id t).mul_const (realJacMat G x i j)
    convert h1.add h2 using 1
    · ext s
      simp
    · ring
  have hdet_t := Matrix.hasDerivAt_det_of_entries_adjugate hJ_t
  have hprod_t := hφH_t.mul hdet_t
  convert hprod_t using 1
  -- Expand the divergence `∑ k, fderiv ℝ (V t) x (e_k) k` using the product rule and Piola.
  have hHt2 : ContDiff ℝ 2 (H t) := (hH_smooth t).of_le (by simp)
  have hGF_diff : DifferentiableAt ℝ (fun y ↦ G y - F y) x :=
    (hG.differentiable (by simp) x).sub (hF.differentiable (by simp) x)
  have hdiv_k : ∀ k : Fin m,
      fderiv ℝ (V t) x (Pi.single k 1) k =
        (fderiv ℝ φ (H t x) (fderiv ℝ (H t) x (Pi.single k 1))) *
            ((realJacMat (H t) x).adjugate *ᵥ (G x - F x)) k +
          φ (H t x) *
            ∑ j : Fin m,
              (fderiv ℝ (fun y ↦ (realJacMat (H t) y).adjugate k j) x (Pi.single k 1) *
                  (G x - F x) j +
                (realJacMat (H t) x).adjugate k j *
                  realJacMat (fun y ↦ G y - F y) x j k) := fun k ↦ by
    have hVk : (fun y ↦ V t y k) =
        fun y ↦ φ (H t y) * ∑ j : Fin m, (realJacMat (H t) y).adjugate k j * (G y - F y) j := by
      ext y
      simp [V, mulVec, dotProduct]
    have hV_diff : DifferentiableAt ℝ (V t) x := by
      have hV_c1 : ContDiff ℝ 1 (V t) := by
        refine ((hφ.of_le (by simp)).comp ((hH_smooth t).of_le (by simp))).smul ?_
        refine contDiff_pi.mpr fun k' ↦ ?_
        change ContDiff ℝ 1 fun y ↦
          ∑ j' : Fin m, (realJacMat (H t) y).adjugate k' j' * (G y - F y) j'
        refine ContDiff.sum fun j' _ ↦ ?_
        refine (contDiff_adjugate_realJacMat_entry (n := 1) hHt2 k' j').mul ?_
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j').contDiff.comp
          ((hG.sub hF).of_le (by simp))
      exact hV_c1.differentiable one_ne_zero x
    have h1 : HasFDerivAt (fun y ↦ V t y k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).comp (fderiv ℝ (V t) x))
        x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt.comp x
        hV_diff.hasFDerivAt
    have hφ_x : HasFDerivAt (fun y ↦ φ (H t y))
        ((fderiv ℝ φ (H t x)).comp (fderiv ℝ (H t) x)) x :=
      (hφ.differentiable (by simp) (H t x)).hasFDerivAt.comp x
        ((hH_smooth t).differentiable (by simp) x).hasFDerivAt
    have hsum_x : HasFDerivAt
        (fun y ↦ ∑ j : Fin m, (realJacMat (H t) y).adjugate k j * (G y - F y) j)
        (∑ j : Fin m,
          ((realJacMat (H t) x).adjugate k j •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
                (fderiv ℝ (fun y ↦ G y - F y) x)) +
            (G x - F x) j • fderiv ℝ (fun y ↦ (realJacMat (H t) y).adjugate k j) x)) x := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have ha : HasFDerivAt (fun y ↦ (realJacMat (H t) y).adjugate k j)
          (fderiv ℝ (fun y ↦ (realJacMat (H t) y).adjugate k j) x) x :=
        ((contDiff_adjugate_realJacMat_entry (n := 1) hHt2 k j).differentiable one_ne_zero
          x).hasFDerivAt
      have hb : HasFDerivAt (fun y ↦ (G y - F y) j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
            (fderiv ℝ (fun y ↦ G y - F y) x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.comp x
          hGF_diff.hasFDerivAt
      exact ha.fun_mul hb
    have h2 : HasFDerivAt (fun y ↦ V t y k)
        (φ (H t x) • (∑ j : Fin m,
            ((realJacMat (H t) x).adjugate k j •
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
                  (fderiv ℝ (fun y ↦ G y - F y) x)) +
              (G x - F x) j • fderiv ℝ (fun y ↦ (realJacMat (H t) y).adjugate k j) x)) +
          ((realJacMat (H t) x).adjugate *ᵥ (G x - F x)) k •
            ((fderiv ℝ φ (H t x)).comp (fderiv ℝ (H t) x))) x := by
      rw [hVk]
      exact hφ_x.fun_mul hsum_x
    have heq := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1)) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      add_apply, smul_apply, sum_apply, smul_eq_mul] at heq
    rw [heq, add_comm]
    congr 1
    · ring
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [realJacMat, Matrix.of_apply]
      ring
  simp_rw [hdiv_k, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · -- First term: `∑ k, Dφ (D_x H (e_k)) * (adj(J) *ᵥ v)_k = Dφ(v) * det(J)`.
    have hlin :
        (∑ k : Fin m,
            ((realJacMat (H t) x).adjugate *ᵥ (G x - F x)) k •
              fderiv ℝ (H t) x (Pi.single k 1)) =
          (realJacMat (H t) x).det • (G x - F x) := by
      ext i
      have hvec :
          (∑ k : Fin m,
              ((realJacMat (H t) x).adjugate *ᵥ (G x - F x)) k *
                fderiv ℝ (H t) x (Pi.single k 1) i) =
            (realJacMat (H t) x *ᵥ ((realJacMat (H t) x).adjugate *ᵥ (G x - F x))) i := by
        simp only [mulVec, dotProduct, realJacMat, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hvec, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hmap := congrArg (fderiv ℝ φ (H t x)) hlin
    rw [map_sum, map_smul] at hmap
    simp only [map_smul, smul_eq_mul] at hmap
    calc
      (∑ k : Fin m,
          fderiv ℝ φ (H t x) (fderiv ℝ (H t) x (Pi.single k 1)) *
            ((realJacMat (H t) x).adjugate *ᵥ (G x - F x)) k) =
          ∑ k : Fin m,
            ((realJacMat (H t) x).adjugate *ᵥ (G x - F x)) k *
              fderiv ℝ φ (H t x) (fderiv ℝ (H t) x (Pi.single k 1)) :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = (realJacMat (H t) x).det * fderiv ℝ φ (H t x) (G x - F x) := hmap
      _ = fderiv ℝ φ (H t x) (G x - F x) * (realJacMat (H t) x).det := mul_comm _ _
  · -- Second term: Piola kills the `∂_k (adj)` sum; the remainder is `tr(adj * J(G - F))`.
    congr 1
    simp_rw [Finset.sum_add_distrib]
    have hpiola_sum :
        (∑ k : Fin m, ∑ j : Fin m,
            fderiv ℝ (fun y ↦ (realJacMat (H t) y).adjugate k j) x (Pi.single k 1) *
              (G x - F x) j) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul, piola_identity hHt2 x j, zero_mul]
    rw [hpiola_sum, zero_add]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

end HeinzPiola


/-! ### 3. Persistence of isolated complex zeros under small perturbations -/

section LocalDegreePersistence

private noncomputable def complexRealCoordEquivOfEq {R m : ℕ} (hm : 2 * R = m) :
    (Fin R → ℂ) ≃L[ℝ] (Fin m → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z k ↦
        if hk : k.val < R then (z ⟨k.val, hk⟩).re
        else (z ⟨k.val - R, by have := k.isLt; omega⟩).im
      invFun := fun x i ↦
        ⟨x ⟨i.val, by have := i.isLt; omega⟩, x ⟨R + i.val, by have := i.isLt; omega⟩⟩
      map_add' := fun z₁ z₂ ↦ by
        ext k
        by_cases hk : k.val < R <;> simp [hk]
      map_smul' := fun c z ↦ by
        ext k
        by_cases hk : k.val < R <;> simp [hk]
      left_inv := fun z ↦ by
        funext i
        apply Complex.ext
        · have hi : i.val < R := i.isLt
          simp [hi]
        · have hi : ¬(R + i.val < R) := by omega
          simp only [hi, ↓reduceDIte]
          congr 2
          ext
          dsimp
          omega
      right_inv := fun x ↦ by
        ext k
        by_cases hk : k.val < R
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          congr 1
          ext
          dsimp
          have := k.isLt
          omega }

/-- **Homotopy invariance of the Heinz degree integral**: if `F_r, G_r : ℝ^{n+1} → ℝ^{n+1}` are
smooth and the linear homotopy `H s x = (1 - s) • F_r x + s • G_r x` stays outside
`closedBall 0 ρ = tsupport φ` on `K_cl \ U` for all `s ∈ (-1/4, 5/4)`, then the cutoff degree
integrals at `s = 0` and `s = 1` agree. -/
private lemma integral_heinz_homotopy_eq {n : ℕ}
    {F_r G_r : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hFr_sm : ContDiff ℝ ∞ F_r) (hGr_sm : ContDiff ℝ ∞ G_r)
    {U K_cl : Set (Fin (n + 1) → ℝ)}
    (hU_open : IsOpen U) (hKcl_comp : IsCompact K_cl) (hU_sub_Kcl : U ⊆ K_cl)
    (φ : ContDiffBump (0 : Fin (n + 1) → ℝ))
    (hH_sep : ∀ s ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4), ∀ x ∈ K_cl, x ∉ U →
      (1 - s) • F_r x + s • G_r x ∉ Metric.closedBall (0 : Fin (n + 1) → ℝ) φ.rOut) :
    (∫ x, U.indicator (fun y ↦ φ (F_r y) * (realJacMat F_r y).det) x) =
      ∫ x, U.indicator (fun y ↦ φ (G_r y) * (realJacMat G_r y).det) x := by
  classical
  have hφ_sm : ContDiff ℝ ∞ φ := φ.contDiff
  let H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun s x ↦ (1 - s) • F_r x + s • G_r x
  let V : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun s x ↦ φ (H s x) • ((realJacMat (H s) x).adjugate *ᵥ (G_r x - F_r x))
  let I : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun s x ↦ U.indicator (fun y ↦ φ (H s y) * (realJacMat (H s) y).det) x
  let W : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun s x ↦ U.indicator (V s) x
  have hHs_sm : ∀ s : ℝ, ContDiff ℝ ∞ (H s) := fun s ↦
    (hFr_sm.const_smul (1 - s)).add (hGr_sm.const_smul s)
  -- For every `s ∈ (-1/4, 5/4)`, `W s` is globally `C¹` with compact support contained in `U`.
  have hW_props : ∀ s ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4),
      ContDiff ℝ 1 (W s) ∧ HasCompactSupport (W s) ∧
        ∀ x ∉ U, fderiv ℝ (W s) x = 0 := by
    intro s hs
    let K_s : Set (Fin (n + 1) → ℝ) :=
      K_cl ∩ (H s) ⁻¹' Metric.closedBall (0 : Fin (n + 1) → ℝ) φ.rOut
    have hKs_comp : IsCompact K_s :=
      hKcl_comp.inter_right (Metric.isClosed_closedBall.preimage (hHs_sm s).continuous)
    have hKs_sub_U : K_s ⊆ U := by
      rintro x ⟨hxK, hxB⟩
      by_contra hxU
      exact hH_sep s hs x hxK hxU hxB
    have hW_zero_compl : ∀ x ∈ K_sᶜ, W s x = 0 := by
      intro x hx
      by_cases hxU : x ∈ U
      · have hxB : H s x ∉ Metric.closedBall (0 : Fin (n + 1) → ℝ) φ.rOut :=
          fun hmem ↦ hx ⟨hU_sub_Kcl hxU, hmem⟩
        have hφ0 : φ (H s x) = 0 := image_eq_zero_of_notMem_tsupport (by rwa [φ.tsupport_eq])
        simp [W, Set.indicator_of_mem hxU, V, hφ0]
      · exact Set.indicator_of_notMem hxU _
    have hW_tsupp : tsupport (W s) ⊆ K_s :=
      closure_minimal (fun x hx ↦ by_contra fun hxc ↦ hx (hW_zero_compl x hxc)) hKs_comp.isClosed
    have hW_comp : HasCompactSupport (W s) :=
      hKs_comp.of_isClosed_subset (isClosed_tsupport _) hW_tsupp
    have hV_c1 : ContDiff ℝ 1 (V s) := by
      refine ((hφ_sm.of_le (by simp)).comp ((hHs_sm s).of_le (by simp))).smul ?_
      refine contDiff_pi.mpr fun k ↦ ?_
      change ContDiff ℝ 1 fun y ↦
        ∑ j : Fin (n + 1), (realJacMat (H s) y).adjugate k j * (G_r y - F_r y) j
      refine ContDiff.sum fun j _ ↦ ?_
      refine (contDiff_adjugate_realJacMat_entry (n := 1) ((hHs_sm s).of_le (by simp)) k j).mul ?_
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).contDiff.comp
        ((hGr_sm.sub hFr_sm).of_le (by simp))
    have hW_c1 : ContDiff ℝ 1 (W s) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxU : x ∈ U
      · refine (hV_c1.contDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [hU_open.mem_nhds hxU] with y hy
        exact Set.indicator_of_mem hy _
      · have hxKc : x ∈ K_sᶜ := fun hxK ↦ hxU (hKs_sub_U hxK)
        refine (contDiffAt_const (c := (0 : Fin (n + 1) → ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hKs_comp.isClosed.isOpen_compl.mem_nhds hxKc] with y hy
        exact hW_zero_compl y hy
    refine ⟨hW_c1, hW_comp, fun x hxU ↦ ?_⟩
    have hxKc : x ∈ K_sᶜ := fun hxK ↦ hxU (hKs_sub_U hxK)
    have hev : W s =ᶠ[𝓝 x] fun _ ↦ (0 : Fin (n + 1) → ℝ) := by
      filter_upwards [hKs_comp.isClosed.isOpen_compl.mem_nhds hxKc] with y hy
      exact hW_zero_compl y hy
    rw [hev.fderiv_eq, (hasFDerivAt_const (0 : Fin (n + 1) → ℝ) x).fderiv]
  -- Pointwise derivative `HasDerivAt (I · x) (div (W s) x) s` for `s ∈ (-1/4, 5/4)`.
  let D : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun s x ↦ ∑ k : Fin (n + 1), fderiv ℝ (W s) x (Pi.single k 1) k
  have hI_deriv : ∀ s ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4), ∀ x : Fin (n + 1) → ℝ,
      HasDerivAt (fun t ↦ I t x) (D s x) s := by
    intro s hs x
    by_cases hxU : x ∈ U
    · have hfn : (fun t ↦ I t x) = fun t ↦ φ (H t x) * (realJacMat (H t) x).det :=
        funext fun t ↦ Set.indicator_of_mem hxU _
      rw [hfn]
      have hev : W s =ᶠ[𝓝 x] V s := by
        filter_upwards [hU_open.mem_nhds hxU] with y hy
        exact Set.indicator_of_mem hy _
      have hDeq : D s x = ∑ k : Fin (n + 1), fderiv ℝ (V s) x (Pi.single k 1) k := by
        dsimp only [D]
        rw [hev.fderiv_eq]
      rw [hDeq]
      exact heinz_divergence_identity hFr_sm hGr_sm hφ_sm s x
    · have hfn : (fun t ↦ I t x) = fun _ ↦ (0 : ℝ) :=
        funext fun t ↦ Set.indicator_of_notMem hxU _
      rw [hfn]
      have hD0 : D s x = 0 := by
        dsimp only [D]
        rw [(hW_props s hs).2.2 x hxU]
        simp
      rw [hD0]
      exact hasDerivAt_const s (0 : ℝ)
  -- Express `div V` continuously via the left-hand side of Heinz's identity to dominate `D`.
  let D_rhs : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun p ↦
    fderiv ℝ φ (H p.1 p.2) (G_r p.2 - F_r p.2) * (realJacMat (H p.1) p.2).det +
      φ (H p.1 p.2) *
        ((realJacMat (H p.1) p.2).adjugate * realJacMat (fun y ↦ G_r y - F_r y) p.2).trace
  have hV_div_eq : ∀ s x,
      (∑ k : Fin (n + 1), fderiv ℝ (V s) x (Pi.single k 1) k) = D_rhs (s, x) := by
    intro s x
    have h1 := heinz_divergence_identity hFr_sm hGr_sm hφ_sm s x
    have hH_fderiv : ∀ t y, fderiv ℝ (H t) y = (1 - t) • fderiv ℝ F_r y + t • fderiv ℝ G_r y :=
      fun t y ↦ (((hFr_sm.differentiable (by simp) y).hasFDerivAt.const_smul (1 - t)).add
        ((hGr_sm.differentiable (by simp) y).hasFDerivAt.const_smul t)).fderiv
    have hH_t : HasDerivAt (fun t ↦ H t x) (G_r x - F_r x) s := by
      have ha := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const (F_r x)
      have hb := (hasDerivAt_id s).smul_const (G_r x)
      convert ha.add hb using 1
      · ext t i
        simp [H]
      · ext i
        simp
        ring
    have hφH_t : HasDerivAt (fun t ↦ φ (H t x)) (fderiv ℝ φ (H s x) (G_r x - F_r x)) s := by
      have h := ((hφ_sm.differentiable (by simp) (H s x)).hasFDerivAt).comp_hasDerivAt s hH_t
      exact h
    have hJ_t : ∀ i j : Fin (n + 1),
        HasDerivAt (fun t ↦ realJacMat (H t) x i j)
          (realJacMat (fun y ↦ G_r y - F_r y) x i j) s := fun i j ↦ by
      have hfn : (fun t ↦ realJacMat (H t) x i j) =
          fun t ↦ (1 - t) * realJacMat F_r x i j + t * realJacMat G_r x i j := by
        ext t
        simp [realJacMat, hH_fderiv]
      rw [hfn]
      have hsub : realJacMat (fun y ↦ G_r y - F_r y) x i j =
          realJacMat G_r x i j - realJacMat F_r x i j := by
        have hd : fderiv ℝ (fun y ↦ G_r y - F_r y) x = fderiv ℝ G_r x - fderiv ℝ F_r x :=
          ((hGr_sm.differentiable (by simp) x).hasFDerivAt.sub
            (hFr_sm.differentiable (by simp) x).hasFDerivAt).fderiv
        simp [realJacMat, hd]
      rw [hsub]
      convert (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const
        (realJacMat F_r x i j)).add ((hasDerivAt_id s).mul_const (realJacMat G_r x i j)) using 1
      · ext t
        simp
      · ring
    exact h1.unique (hφH_t.mul (Matrix.hasDerivAt_det_of_entries_adjugate hJ_t))
  have hD_rhs_cont : Continuous D_rhs := by
    have hH_cont : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ H p.1 p.2) :=
      ((continuous_const.sub continuous_fst).smul (hFr_sm.continuous.comp continuous_snd)).add
        (continuous_fst.smul (hGr_sm.continuous.comp continuous_snd))
    have hJ_cont : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ realJacMat (H p.1) p.2) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have hfn : (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ realJacMat (H p.1) p.2 i j) =
          fun p ↦ (1 - p.1) * realJacMat F_r p.2 i j + p.1 * realJacMat G_r p.2 i j := by
        ext ⟨s, x⟩
        have hfd : fderiv ℝ (H s) x = (1 - s) • fderiv ℝ F_r x + s • fderiv ℝ G_r x :=
          (((hFr_sm.differentiable (by simp) x).hasFDerivAt.const_smul (1 - s)).add
            ((hGr_sm.differentiable (by simp) x).hasFDerivAt.const_smul s)).fderiv
        simp [realJacMat, hfd]
      rw [hfn]
      exact ((continuous_const.sub continuous_fst).mul
          ((contDiff_realJacMat_entry (n := 0) (hFr_sm.of_le (by simp)) i j).continuous.comp
            continuous_snd)).add
        (continuous_fst.mul
          ((contDiff_realJacMat_entry (n := 0) (hGr_sm.of_le (by simp)) i j).continuous.comp
            continuous_snd))
    have hJdiff_cont : Continuous (fun x ↦ realJacMat (fun y ↦ G_r y - F_r y) x) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (contDiff_realJacMat_entry (n := 0) ((hGr_sm.sub hFr_sm).of_le (by simp)) i j).continuous
    have hdet_cont : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ (realJacMat (H p.1) p.2).det) :=
      Continuous.matrix_det hJ_cont
    have hadj_cont : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        (realJacMat (H p.1) p.2).adjugate) :=
      Continuous.matrix_adjugate hJ_cont
    have hDφ_cont : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        fderiv ℝ φ (H p.1 p.2) (G_r p.2 - F_r p.2)) :=
      ((hφ_sm.continuous_fderiv (by simp)).comp hH_cont).clm_apply
        ((hGr_sm.continuous.sub hFr_sm.continuous).comp continuous_snd)
    have htr_cont : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        ((realJacMat (H p.1) p.2).adjugate * realJacMat (fun y ↦ G_r y - F_r y) p.2).trace) := by
      have hcsum : ∀ (s : Finset (Fin (n + 1)))
          (g : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ),
          (∀ i ∈ s, Continuous (g i)) → Continuous fun p ↦ ∑ i ∈ s, g i p := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => intro g _; simpa using continuous_const
        | insert a s ha ih =>
          intro g hg
          have h1 := hg a (Finset.mem_insert_self a s)
          have h2 := ih g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
          have heq : (fun p ↦ ∑ i ∈ insert a s, g i p) = g a + fun p ↦ ∑ i ∈ s, g i p :=
            funext fun p ↦ Finset.sum_insert ha
          rw [heq]
          exact h1.add h2
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine hcsum _ _ fun i _ ↦ hcsum _ _ fun j _ ↦ ?_
      exact ((continuous_apply j).comp ((continuous_apply i).comp hadj_cont)).mul
        ((continuous_apply i).comp ((continuous_apply j).comp (hJdiff_cont.comp continuous_snd)))
    exact (hDφ_cont.mul hdet_cont).add ((hφ_sm.continuous.comp hH_cont).mul htr_cont)
  have hcomp_box : IsCompact (Set.Icc (-(1 / 8 : ℝ)) (9 / 8) ×ˢ K_cl) :=
    isCompact_Icc.prod hKcl_comp
  obtain ⟨B₀, hB₀⟩ := hcomp_box.exists_bound_of_continuousOn hD_rhs_cont.continuousOn
  let B : ℝ := max B₀ 0
  let bound : (Fin (n + 1) → ℝ) → ℝ := K_cl.indicator fun _ ↦ B
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := hKcl_comp.measure_lt_top.ne)).integrable_indicator
      hKcl_comp.isClosed.measurableSet
  -- Integrability of `I t` for every `t ∈ (-1/8, 9/8)`.
  have hI_int : ∀ t ∈ Set.Ioo (-(1 / 8 : ℝ)) (9 / 8), Integrable (I t) volume := fun t ht ↦ by
    have ht_big : t ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let K_t := K_cl ∩ (H t) ⁻¹' Metric.closedBall (0 : Fin (n + 1) → ℝ) φ.rOut
    have hKt_comp : IsCompact K_t :=
      hKcl_comp.inter_right (Metric.isClosed_closedBall.preimage (hHs_sm t).continuous)
    have hKt_sub : K_t ⊆ U := fun x hx ↦ by_contra fun hxU ↦ hH_sep t ht_big x hx.1 hxU hx.2
    have hI_zero_c : ∀ x ∈ K_tᶜ, I t x = 0 := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · have hxB : H t x ∉ Metric.closedBall (0 : Fin (n + 1) → ℝ) φ.rOut :=
          fun hmem ↦ hx ⟨hU_sub_Kcl hxU, hmem⟩
        have hφ0 : φ (H t x) = 0 := image_eq_zero_of_notMem_tsupport (by rwa [φ.tsupport_eq])
        simp [I, Set.indicator_of_mem hxU, hφ0]
      · exact Set.indicator_of_notMem hxU _
    have hI_cont : Continuous (I t) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxU : x ∈ U
      · have hc : Continuous (fun y ↦ φ (H t y) * (realJacMat (H t) y).det) :=
          (hφ_sm.continuous.comp (hHs_sm t).continuous).mul
            (Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
              (contDiff_realJacMat_entry (n := 0) ((hHs_sm t).of_le (by simp)) i j).continuous))
        refine hc.continuousAt.congr ?_
        filter_upwards [hU_open.mem_nhds hxU] with y hy
        exact (Set.indicator_of_mem hy (fun z ↦ φ (H t z) * (realJacMat (H t) z).det)).symm
      · have hxKc : x ∈ K_tᶜ := fun hxK ↦ hxU (hKt_sub hxK)
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hKt_comp.isClosed.isOpen_compl.mem_nhds hxKc] with y hy
        exact (hI_zero_c y hy).symm
    have hI_comp : HasCompactSupport (I t) :=
      hKt_comp.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx ↦ by_contra fun hxc ↦ hx (hI_zero_c x hxc)) hKt_comp.isClosed)
    exact hI_cont.integrable_of_hasCompactSupport hI_comp
  let J_int : ℝ → ℝ := fun s ↦ ∫ x, I s x
  have hJ_deriv_zero : ∀ s ∈ Set.Ioo (-(1 / 8 : ℝ)) (9 / 8), HasDerivAt J_int 0 s := by
    intro s hs
    have hs_big : s ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdiv_zero := MeasureTheory.integral_divergence_eq_zero (hW_props s hs_big).1
      (hW_props s hs_big).2.1
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := I) (F' := D) (bound := bound) (s := Set.Ioo (-(1 / 8 : ℝ)) (9 / 8)) (x₀ := s)
      (isOpen_Ioo.mem_nhds hs)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs)
        fun t ht ↦ (hI_int t ht).aestronglyMeasurable)
      (hI_int s hs)
      hdiv_zero.1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x t ht ↦ by
        have ht_big : t ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        by_cases hxU : x ∈ U
        · have hev : W t =ᶠ[𝓝 x] V t := by
            filter_upwards [hU_open.mem_nhds hxU] with y hy
            exact Set.indicator_of_mem hy _
          have hDeq : D t x = D_rhs (t, x) := by
            dsimp only [D]
            rw [hev.fderiv_eq, hV_div_eq]
          dsimp only [bound]
          rw [hDeq, Set.indicator_of_mem (hU_sub_Kcl hxU)]
          exact (hB₀ (t, x) ⟨⟨ht.1.le, ht.2.le⟩, hU_sub_Kcl hxU⟩).trans (le_max_left _ _)
        · have hD0 : D t x = 0 := by
            dsimp only [D]
            rw [(hW_props t ht_big).2.2 x hxU]
            simp
          rw [hD0, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) x)
      hbound_int
      (Filter.Eventually.of_forall fun x t ht ↦
        hI_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x)
    simpa [J_int, D, hdiv_zero.2] using hdom.2
  have hJ_eq : J_int 0 = J_int 1 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hJ_deriv_zero s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hJ_deriv_zero s hs).deriv)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hH0 : H 0 = F_r := by ext x i; simp [H]
  have hH1 : H 1 = G_r := by ext x i; simp [H]
  simp only [J_int, I, hH0, hH1] at hJ_eq
  exact hJ_eq

/-- **Persistence of isolated complex zeros under small smooth perturbations**: let
`F : Fin R → MvPolynomial (Fin R) ℂ` be a square polynomial system with an isolated complex zero
`a : Fin R → ℂ`, and let `ε > 0` be a radius such that `a` is the unique zero of `F` in
`Metric.closedBall a ε`. Then there exists `δ > 0` such that every real-`C^∞` map
`g : (Fin R → ℂ) → (Fin R → ℂ)` satisfying `‖g x - fun i ↦ eval x (F i)‖ < δ` on
`Metric.closedBall a ε` has at least one zero in `Metric.ball a ε`. -/
theorem exists_zero_in_ball_of_isIsolatedZero_of_norm_sub_lt {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) ℂ) {a : Fin R → ℂ} (ha : IsIsolatedZero F a)
    {ε : ℝ} (hε : 0 < ε)
    (huniq : ∀ x ∈ Metric.closedBall a ε, (∀ i, eval x (F i) = 0) → x = a) :
    ∃ δ > 0, ∀ g : (Fin R → ℂ) → (Fin R → ℂ), ContDiff ℝ ∞ g →
      (∀ x ∈ Metric.closedBall a ε, ‖g x - fun i ↦ eval x (F i)‖ < δ) →
      ∃ x ∈ Metric.ball a ε, g x = 0 := by
  classical
  by_cases hR0 : R = 0
  · subst hR0
    exact ⟨1, zero_lt_one, fun g _ _ ↦ ⟨a, Metric.mem_ball_self hε, Subsingleton.elim _ _⟩⟩
  have hR_pos : 0 < R := Nat.pos_of_ne_zero hR0
  let f : (Fin R → ℂ) → (Fin R → ℂ) := fun x i ↦ eval x (F i)
  have hf_smooth : ContDiff ℝ ∞ f := (contDiff_eval_mvPoly_system F).restrict_scalars ℝ
  -- Step 1: Uniform lower bound `m > 0` for `‖f x‖` on the compact sphere `sphere a ε`.
  have hne_sph : (Metric.sphere a ε).Nonempty := by
    let e₀ : Fin R → ℂ := Pi.single ⟨0, hR_pos⟩ (ε : ℂ)
    refine ⟨a + e₀, ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
    have hle : ‖e₀‖ ≤ ε := by
      rw [pi_norm_le_iff_of_nonneg hε.le]
      intro i
      by_cases hi : i = ⟨0, hR_pos⟩
      · subst hi
        simp [e₀, abs_of_pos hε]
      · simp [e₀, Pi.single_eq_of_ne hi, hε.le]
    have hge : ε ≤ ‖e₀‖ := by
      have h0 := norm_le_pi_norm e₀ ⟨0, hR_pos⟩
      simpa [e₀, abs_of_pos hε] using h0
    exact le_antisymm hle hge
  have hcomp_sph : IsCompact (Metric.sphere a ε) := isCompact_sphere a ε
  obtain ⟨xₘ, hxₘ_sph, hxₘ_min⟩ :=
    hcomp_sph.exists_isMinOn hne_sph hf_smooth.continuous.norm.continuousOn
  set m : ℝ := ‖f xₘ‖
  have hm_pos : 0 < m := by
    refine norm_pos_iff.mpr fun hf0 ↦ ?_
    have hx_eq : xₘ = a :=
      huniq xₘ (Metric.sphere_subset_closedBall hxₘ_sph) fun i ↦ congrFun hf0 i
    have hdist : dist xₘ a = ε := Metric.mem_sphere.mp hxₘ_sph
    rw [hx_eq, dist_self] at hdist
    linarith
  -- Choose `δ = m / 2 > 0`.
  refine ⟨m / 2, half_pos hm_pos, fun g hg_smooth hg_close ↦ ?_⟩
  by_contra hno_zero
  push Not at hno_zero
  have hg_nz_cl : ∀ x ∈ Metric.closedBall a ε, g x ≠ 0 := by
    intro x hx hgx0
    by_cases hxb : x ∈ Metric.ball a ε
    · exact hno_zero x hxb hgx0
    · have hxs : x ∈ Metric.sphere a ε := by
        rw [Metric.mem_sphere]
        rw [Metric.mem_closedBall] at hx
        rw [Metric.mem_ball, not_lt] at hxb
        exact le_antisymm hx hxb
      have h1 : m ≤ ‖f x‖ := hxₘ_min hxs
      have h2 : ‖g x - f x‖ < m / 2 := hg_close x hx
      rw [hgx0, zero_sub, norm_neg] at h2
      linarith
  obtain ⟨x₉, hx₉_cl, hx₉_min⟩ :=
    (isCompact_closedBall a ε).exists_isMinOn ⟨a, Metric.mem_closedBall_self hε.le⟩
      hg_smooth.continuous.norm.continuousOn
  set r₀ : ℝ := min (m / 4) ‖g x₉‖
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (norm_pos_iff.mpr (hg_nz_cl x₉ hx₉_cl))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * R = n + 1 := ⟨2 * R - 1, by omega⟩
  let eCoord : (Fin R → ℂ) ≃L[ℝ] (Fin (n + 1) → ℝ) := complexRealCoordEquivOfEq hn
  let F_r : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ eCoord (f (eCoord.symm x))
  let G_r : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ eCoord (g (eCoord.symm x))
  have hFr_sm : ContDiff ℝ ∞ F_r :=
    eCoord.contDiff.comp (hf_smooth.comp eCoord.symm.contDiff)
  have hGr_sm : ContDiff ℝ ∞ G_r :=
    eCoord.contDiff.comp (hg_smooth.comp eCoord.symm.contDiff)
  let U : Set (Fin (n + 1) → ℝ) := eCoord '' Metric.ball a ε
  let K_cl : Set (Fin (n + 1) → ℝ) := eCoord '' Metric.closedBall a ε
  have hU_open : IsOpen U := eCoord.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hKcl_comp : IsCompact K_cl := (isCompact_closedBall a ε).image eCoord.continuous
  have hU_sub_Kcl : U ⊆ K_cl := Set.image_mono Metric.ball_subset_closedBall
  let Ce : ℝ := ‖(eCoord.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin R → ℂ))‖ + 1
  have hCe_pos : 0 < Ce := by positivity
  let ρ : ℝ := r₀ / Ce
  have hρ_pos : 0 < ρ := div_pos hr₀_pos hCe_pos
  have hsymm_lt : ∀ y : Fin (n + 1) → ℝ, ‖y‖ ≤ ρ → ‖eCoord.symm y‖ < r₀ := fun y hy ↦ by
    have h1 : ‖eCoord.symm y‖ ≤
        ‖(eCoord.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin R → ℂ))‖ * ‖y‖ :=
      (eCoord.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin R → ℂ)).le_opNorm y
    have h2 : ‖(eCoord.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin R → ℂ))‖ * ‖y‖ ≤
        ‖(eCoord.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin R → ℂ))‖ * ρ :=
      mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    have h3 : ‖(eCoord.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin R → ℂ))‖ * ρ < Ce * ρ :=
      mul_lt_mul_of_pos_right (lt_add_one _) hρ_pos
    have h4 : Ce * ρ = r₀ := mul_div_cancel₀ r₀ hCe_pos.ne'
    linarith
  let φ : ContDiffBump (0 : Fin (n + 1) → ℝ) :=
    ⟨ρ / 2, ρ, half_pos hρ_pos, half_lt_self hρ_pos⟩
  have hH_sep : ∀ s ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4), ∀ x ∈ K_cl, x ∉ U →
      (1 - s) • F_r x + s • G_r x ∉ Metric.closedBall (0 : Fin (n + 1) → ℝ) φ.rOut := by
    intro s hs x hxK hxU hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    obtain ⟨z, hz_cl, rfl⟩ := hxK
    have hz_nb : z ∉ Metric.ball a ε := fun hzb ↦ hxU ⟨z, hzb, rfl⟩
    have hz_sph : z ∈ Metric.sphere a ε := by
      rw [Metric.mem_sphere]
      rw [Metric.mem_closedBall] at hz_cl
      rw [Metric.mem_ball, not_lt] at hz_nb
      exact le_antisymm hz_cl hz_nb
    have hlt := hsymm_lt ((1 - s) • F_r (eCoord z) + s • G_r (eCoord z)) hmem
    have hHs_eq : eCoord.symm ((1 - s) • F_r (eCoord z) + s • G_r (eCoord z)) =
        f z + s • (g z - f z) := by
      simp only [F_r, G_r, map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply]
      ext i
      simp [Complex.real_smul]
      ring
    rw [hHs_eq] at hlt
    have hfz : m ≤ ‖f z‖ := hxₘ_min hz_sph
    have hdiff : ‖g z - f z‖ < m / 2 := hg_close z hz_cl
    have habs : |s| < 5 / 4 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
    have htri : ‖f z‖ ≤ ‖f z + s • (g z - f z)‖ + ‖s • (g z - f z)‖ := by
      have h := norm_add_le (f z + s • (g z - f z)) (-(s • (g z - f z)))
      simpa only [add_neg_cancel_right, norm_neg] using h
    have hprod : ‖s • (g z - f z)‖ < (5 / 4) * (m / 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |s| * ‖g z - f z‖ ≤ (5 / 4) * ‖g z - f z‖ :=
        mul_le_mul_of_nonneg_right habs.le (norm_nonneg _)
      have h2 : (5 / 4 : ℝ) * ‖g z - f z‖ < (5 / 4) * (m / 2) :=
        mul_lt_mul_of_pos_left hdiff (by norm_num)
      linarith
    have hr₀_le : r₀ ≤ m / 4 := min_le_left _ _
    linarith
  have hJ_eq := integral_heinz_homotopy_eq hFr_sm hGr_sm hU_open hKcl_comp hU_sub_Kcl φ hH_sep
  -- The integral at `G_r` vanishes because `G_r '' K_cl` avoids `closedBall 0 ρ`.
  have hJ1_zero :
      (∫ x, U.indicator (fun y ↦ φ (G_r y) * (realJacMat G_r y).det) x) = 0 := by
    have hzero : U.indicator (fun y ↦ φ (G_r y) * (realJacMat G_r y).det) = 0 := by
      ext x
      simp only [Pi.zero_apply]
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU]
        obtain ⟨z, hzb, rfl⟩ := hxU
        have hgz_ge : r₀ ≤ ‖g z‖ :=
          (min_le_right _ _).trans (hx₉_min (Metric.ball_subset_closedBall hzb))
        have hnotB : G_r (eCoord z) ∉ Metric.closedBall (0 : Fin (n + 1) → ℝ) φ.rOut := by
          intro hmem
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          have hlt := hsymm_lt (G_r (eCoord z)) hmem
          simp only [G_r, ContinuousLinearEquiv.symm_apply_apply] at hlt
          linarith
        simp [image_eq_zero_of_notMem_tsupport (by rwa [φ.tsupport_eq])]
      · exact Set.indicator_of_notMem hxU _
    simp [hzero]
  -- At `F_r`, the integrand is nonnegative, integrable, continuous, and strictly positive near `a`.
  have hdet_Fr : ∀ x : Fin (n + 1) → ℝ,
      (realJacMat F_r x).det = Complex.normSq (eval (eCoord.symm x) (jacobiMatrix F).det) := by
    intro x
    rw [det_realJacMat_eq_det_fderiv]
    have hfd : fderiv ℝ F_r x =
        eCoord.toContinuousLinearMap.comp
          ((fderiv ℝ f (eCoord.symm x)).comp eCoord.symm.toContinuousLinearMap) := by
      have h1 := eCoord.hasFDerivAt.comp x
        ((hf_smooth.differentiable (by simp) (eCoord.symm x)).hasFDerivAt.comp x
          eCoord.symm.hasFDerivAt)
      exact h1.fderiv
    rw [hfd]
    have hconj :
        (eCoord.toContinuousLinearMap.comp
          ((fderiv ℝ f (eCoord.symm x)).comp eCoord.symm.toContinuousLinearMap)).toLinearMap =
          (eCoord.toLinearEquiv : (Fin R → ℂ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) ∘ₗ
            (fderiv ℝ f (eCoord.symm x)).toLinearMap ∘ₗ
            (eCoord.toLinearEquiv.symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin R → ℂ)) := rfl
    rw [hconj, LinearMap.det_conj, det_fderiv_real_eval_mvPoly_system]
  let I0 : (Fin (n + 1) → ℝ) → ℝ := U.indicator fun y ↦ φ (F_r y) * (realJacMat F_r y).det
  have hI0_nonneg : 0 ≤ I0 := by
    intro x
    by_cases hxU : x ∈ U
    · simp only [I0, Set.indicator_of_mem hxU]
      rw [hdet_Fr]
      exact mul_nonneg φ.nonneg (Complex.normSq_nonneg _)
    · simp [I0, Set.indicator_of_notMem hxU]
  let K_0 : Set (Fin (n + 1) → ℝ) :=
    K_cl ∩ F_r ⁻¹' Metric.closedBall (0 : Fin (n + 1) → ℝ) φ.rOut
  have hK0_comp : IsCompact K_0 :=
    hKcl_comp.inter_right (Metric.isClosed_closedBall.preimage hFr_sm.continuous)
  have hK0_sub : K_0 ⊆ U := fun x hx ↦ by_contra fun hxU ↦
    hH_sep 0 ⟨by norm_num, by norm_num⟩ x hx.1 hxU (by simpa using hx.2)
  have hI0_zero_c : ∀ x ∈ K_0ᶜ, I0 x = 0 := fun x hx ↦ by
    by_cases hxU : x ∈ U
    · have hxB : F_r x ∉ Metric.closedBall (0 : Fin (n + 1) → ℝ) φ.rOut :=
        fun hmem ↦ hx ⟨hU_sub_Kcl hxU, hmem⟩
      have hφ0 : φ (F_r x) = 0 := image_eq_zero_of_notMem_tsupport (by rwa [φ.tsupport_eq])
      simp [I0, Set.indicator_of_mem hxU, hφ0]
    · exact Set.indicator_of_notMem hxU _
  have hI0_cont : Continuous I0 := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ U
    · have hc : Continuous (fun y ↦ φ (F_r y) * (realJacMat F_r y).det) :=
        (φ.continuous.comp hFr_sm.continuous).mul
          (Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
            (contDiff_realJacMat_entry (n := 0) (hFr_sm.of_le (by simp)) i j).continuous))
      refine hc.continuousAt.congr ?_
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact (Set.indicator_of_mem hy (fun z ↦ φ (F_r z) * (realJacMat F_r z).det)).symm
    · have hxKc : x ∈ K_0ᶜ := fun hxK ↦ hxU (hK0_sub hxK)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK0_comp.isClosed.isOpen_compl.mem_nhds hxKc] with y hy
      exact (hI0_zero_c y hy).symm
  have hI0_int : Integrable I0 volume :=
    hI0_cont.integrable_of_hasCompactSupport
      (hK0_comp.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx ↦ by_contra fun hxc ↦ hx (hI0_zero_c x hxc)) hK0_comp.isClosed))
  have hW_open : IsOpen (Metric.ball a ε ∩ (fun z ↦ F_r (eCoord z)) ⁻¹' Metric.ball 0 (ρ / 2)) :=
    Metric.isOpen_ball.inter
      (Metric.isOpen_ball.preimage (hFr_sm.continuous.comp eCoord.continuous))
  have ha_mem_W : a ∈ Metric.ball a ε ∩ (fun z ↦ F_r (eCoord z)) ⁻¹' Metric.ball 0 (ρ / 2) := by
    refine ⟨Metric.mem_ball_self hε, ?_⟩
    have hfa : f a = 0 := funext fun i ↦ ha.eval_eq_zero i
    simp [F_r, hfa, half_pos hρ_pos]
  have hjac_ne : (jacobiMatrix F).det ≠ 0 := det_jacobiMatrix_ne_zero_of_isIsolatedZero F ha
  obtain ⟨z₀, hz₀W, hz₀_jac⟩ :=
    (MvPolynomial.dense_setOf_eval_ne_zero _ hjac_ne).inter_open_nonempty _ hW_open ⟨a, ha_mem_W⟩
  have hI0_pos : 0 < I0 (eCoord z₀) := by
    have hx₀U : eCoord z₀ ∈ U := ⟨z₀, hz₀W.1, rfl⟩
    have hφ1 : φ (F_r (eCoord z₀)) = 1 :=
      φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz₀W.2)
    dsimp only [I0]
    rw [Set.indicator_of_mem hx₀U, hφ1, one_mul, hdet_Fr, ContinuousLinearEquiv.symm_apply_apply]
    exact Complex.normSq_pos.mpr hz₀_jac
  have hJ0_pos : 0 < ∫ x, I0 x := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hI0_nonneg hI0_int]
    exact (isOpen_compl_singleton.preimage hI0_cont).measure_pos volume ⟨eCoord z₀, hI0_pos.ne'⟩
  have hJ0_eq : (∫ x, I0 x) = 0 := hJ_eq.trans hJ1_zero
  linarith

/-- **Persistence of isolated complex zeros under small polynomial perturbations**: specialization
of `exists_zero_in_ball_of_isIsolatedZero_of_norm_sub_lt` to polynomial systems `G`. -/
theorem exists_poly_zero_in_ball_of_isIsolatedZero_of_norm_sub_lt {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) ℂ) {a : Fin R → ℂ} (ha : IsIsolatedZero F a)
    {ε : ℝ} (hε : 0 < ε)
    (huniq : ∀ x ∈ Metric.closedBall a ε, (∀ i, eval x (F i) = 0) → x = a) :
    ∃ δ > 0, ∀ G : Fin R → MvPolynomial (Fin R) ℂ,
      (∀ x ∈ Metric.closedBall a ε, ∀ i, ‖eval x (G i) - eval x (F i)‖ < δ) →
      ∃ x ∈ Metric.ball a ε, ∀ i, eval x (G i) = 0 := by
  obtain ⟨δ, hδ, hpers⟩ := exists_zero_in_ball_of_isIsolatedZero_of_norm_sub_lt F ha hε huniq
  refine ⟨δ, hδ, fun G hG ↦ ?_⟩
  obtain ⟨x, hx_ball, hx_zero⟩ := hpers (fun z i ↦ eval z (G i))
    ((contDiff_eval_mvPoly_system G).restrict_scalars ℝ) fun x hx ↦ by
      rw [pi_norm_lt_iff hδ]
      intro i
      exact hG x hx i
  exact ⟨x, hx_ball, fun i ↦ congrFun hx_zero i⟩

end LocalDegreePersistence

end AlgebraicGeometry

end PaperLib
