module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.LanczosIdentity
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Four-Dimensional Lorentzian Product Spacetimes AdS₂(κ₁) × ℍ²(κ₂)

Explicit global geometry of the two-parameter family of smooth four-dimensional Lorentzian product
metrics
$$g_{a, b} = -e^{-2 a x_1}\, dx_0^2 + dx_1^2 + e^{-2 b x_3}\, dx_2^2 + dx_3^2$$
on $\mathbb{R}^4$ (`EuclideanSpace ℝ (Fin 4)`):

1. **Smooth Lorentzian metric and global pseudo-orthonormal frame**: `ads2H2Metric a b` is a
   globally smooth symmetric nondegenerate metric of Lorentzian signature `(1, 3)` (`lorentzSign4`)
   diagonalized by the smooth global frame `ads2H2Frame a b` (`ads2H2Basis a b`).
2. **Lie brackets and Levi-Civita connection**: exact frame brackets `[e₁, e₀] = a • e₀` and
   `[e₃, e₂] = b • e₂`, and closed-form Koszul evaluation of
   `(ads2H2Metric a b).leviCivitaConnection` on all `16` frame pairs (`ads2H2ConnFrame`).
3. **Curvature, Ricci, scalar, Schouten, Weyl, quadratic Weyl scalar, and Cotton tensors**: exact
   sectional/Riemann curvature (`Rm(e₀, e₁, e₁, e₀) = a ^ 2`, `Rm(e₂, e₃, e₃, e₂) = -b ^ 2`),
   block-diagonal Ricci splitting, constant scalar curvature `-2 * (a ^ 2 + b ^ 2)`, Schouten and
   Weyl frame formulas, constant quadratic Weyl scalar `(4 / 3) * (a ^ 2 + b ^ 2) ^ 2` via the
   four-dimensional Lanczos identity, and identically vanishing `∇Ric`, `∇P`, and `cottonTensor`.
4. **Einstein vs non-Einstein Lorentzian witnesses**: sharp characterization
   `(ads2H2Metric a b).IsEinstein ↔ a ^ 2 = b ^ 2`, curved Lorentzian Einstein witness
   `(a, b) = (1, 1)` (`Ric = -g`, `W · W = 16 / 3 ≠ 0`), and non-Einstein Cotton-flat witness
   `(a, b) = (2, 1)` (`TF_g(Ric) ≠ 0`, `W · W = 100 / 3 ≠ 0`, `Cot = 0`).

## Main declarations

- `Lorentzian.lorentzSign4`, `Lorentzian.ads2H2Metric`,
  `Lorentzian.ads2H2Frame`, `Lorentzian.ads2H2Basis`,
  `Lorentzian.ads2H2Metric_frame`.
- `Lorentzian.mlieBracket_ads2H2Frame`, `Lorentzian.ads2H2ConnFrame`,
  `Lorentzian.leviCivitaConnection_ads2H2Frame`.
- `Lorentzian.curvatureTensor_ads2H2Frame`, `Lorentzian.riemannTensor_ads2H2Frame`,
  `Lorentzian.ricciTensor_ads2H2Metric_apply`,
  `Lorentzian.scalarCurvature_ads2H2Metric`,
  `Lorentzian.schoutenTensor_ads2H2Frame`, `Lorentzian.weylTensor_ads2H2Frame`,
  `Lorentzian.weylQuadScalar_ads2H2Metric`,
  `Lorentzian.derivRicciTensor_ads2H2Metric_eq_zero`,
  `Lorentzian.derivSchoutenTensor_ads2H2Metric_eq_zero`,
  `Lorentzian.cottonTensor_ads2H2Metric_eq_zero`.
- `Lorentzian.isEinstein_ads2H2Metric_iff`,
  `Lorentzian.isEinsteinWith_ads2H2Metric_one_one`,
  `Lorentzian.isEinstein_ads2H2Metric_one_one`,
  `Lorentzian.weylQuadScalar_ads2H2Metric_one_one`,
  `Lorentzian.not_isEinstein_ads2H2Metric_two_one`,
  `Lorentzian.traceFreePart_ricci_ads2H2Metric_two_one_ne_zero`,
  `Lorentzian.weylQuadScalar_ads2H2Metric_two_one`.

## References

* Alfonso García-Parrado, *The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces*,
  arXiv:2409.17949 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative LinearMap.BilinForm Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Lorentzian

/-! ### 1. Smooth Lorentzian Product Metric and Global Pseudo-Orthonormal Frame -/

/-- Causal sign tuple `![-1, 1, 1, 1]` of Lorentzian signature `(1, 3)` on `ℝ⁴`. -/
def lorentzSign4 : Fin 4 → ℝ := ![-1, 1, 1, 1]

theorem lorentzSign4_def : lorentzSign4 = ![-1, 1, 1, 1] := by rfl

@[simp, grind =] theorem lorentzSign4_zero : lorentzSign4 0 = -1 := by rfl

@[simp, grind =] theorem lorentzSign4_one : lorentzSign4 1 = 1 := by rfl

@[simp, grind =] theorem lorentzSign4_two : lorentzSign4 2 = 1 := by rfl

@[simp, grind =] theorem lorentzSign4_three : lorentzSign4 3 = 1 := by rfl

/-- Every entry of `lorentzSign4` squares to `1`. -/
@[simp] theorem lorentzSign4_sq (i : Fin 4) : lorentzSign4 i ^ 2 = 1 := by
  fin_cases i <;> norm_num

/-- Every entry of `lorentzSign4` is nonzero. -/
theorem lorentzSign4_ne_zero (i : Fin 4) : lorentzSign4 i ≠ 0 := by
  fin_cases i <;> norm_num

private def projE4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma exp_ads2_cancel (c t : ℝ) :
    Real.exp (-(2 * c * t)) * (Real.exp (c * t) * Real.exp (c * t)) = 1 := by
  rw [← Real.exp_add, ← Real.exp_add]
  have h0 : -(2 * c * t) + (c * t + c * t) = 0 := by ring
  rw [h0, Real.exp_zero]

private def ads2H2BilinCLM (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (-Real.exp (-2 * a * x 1)) • (projE4 0).smulRight (projE4 0) +
    (projE4 1).smulRight (projE4 1) +
    Real.exp (-2 * b * x 3) • (projE4 2).smulRight (projE4 2) +
    (projE4 3).smulRight (projE4 3)

private lemma ads2H2BilinCLM_apply (a b : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    ads2H2BilinCLM a b x u v =
      -Real.exp (-2 * a * x 1) * (u 0 * v 0) + u 1 * v 1 +
        Real.exp (-2 * b * x 3) * (u 2 * v 2) + u 3 * v 3 := by
  simp only [ads2H2BilinCLM, _root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    projE4, EuclideanSpace.coe_proj, smul_eq_mul, neg_mul]

private lemma ads2H2BilinCLM_isSymm (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2BilinCLM a b x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, ads2H2BilinCLM_apply]; ring⟩

private lemma ads2H2BilinCLM_nondegenerate (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2BilinCLM a b x).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 4),
      (∀ v, (ads2H2BilinCLM a b x).toBilinForm u v = 0) → u = 0 := by
    intro u hu; ext i
    have hi := hu (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, ads2H2BilinCLM_apply] at hi
    fin_cases i
    · have h0 : -Real.exp (-2 * a * x 1) * u 0 = 0 := by
        simpa [PiLp.single_apply] using hi
      simpa [Real.exp_ne_zero] using h0
    · simpa [PiLp.single_apply] using hi
    · have h2 : Real.exp (-2 * b * x 3) * u 2 = 0 := by
        simpa [PiLp.single_apply] using hi
      simpa [Real.exp_ne_zero] using h2
    · simpa [PiLp.single_apply] using hi
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [(ads2H2BilinCLM_isSymm a b x).eq]; exact hv u⟩

private lemma contMDiff_ads2H2BilinCLM (a b : ℝ) :
    let A : (x : EuclideanSpace ℝ (Fin 4)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
      fun x ↦ ads2H2BilinCLM a b x
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x (A x)) := by
  intro A
  apply (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (W := fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ) A).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (W := Bundle.Trivial (EuclideanSpace ℝ (Fin 4)) ℝ)
    (fun y ↦ A y (X y))).2
  intro Y hY
  let X' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := X
  let Y' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := Y
  have hXd : ContDiff ℝ ∞ X' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
  have hYd : ContDiff ℝ ∞ Y' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hY
  have hcoordX (i : Fin 4) : ContDiff ℝ ∞ (fun x ↦ X' x i) := (projE4 i).contDiff.comp hXd
  have hcoordY (i : Fin 4) : ContDiff ℝ ∞ (fun x ↦ Y' x i) := (projE4 i).contDiff.comp hYd
  have hexp1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ -Real.exp (-2 * a * x 1)) :=
    ((contDiff_const.mul (projE4 1).contDiff).exp).neg
  have hexp3 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-2 * b * x 3)) :=
    (contDiff_const.mul (projE4 3).contDiff).exp
  have hf : ContDiff ℝ ∞ (fun x ↦ A x (X x) (Y x)) := by
    have heq : (fun x ↦ A x (X x) (Y x)) = fun x ↦
        -Real.exp (-2 * a * x 1) * (X' x 0 * Y' x 0) + X' x 1 * Y' x 1 +
          Real.exp (-2 * b * x 3) * (X' x 2 * Y' x 2) + X' x 3 * Y' x 3 :=
      funext fun x ↦ ads2H2BilinCLM_apply a b x (X' x) (Y' x)
    rw [heq]
    exact (((hexp1.mul ((hcoordX 0).mul (hcoordY 0))).add ((hcoordX 1).mul (hcoordY 1))).add
      (hexp3.mul ((hcoordX 2).mul (hcoordY 2)))).add ((hcoordX 3).mul (hcoordY 3))
  intro x; rw [contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_id, hf.contMDiff.contMDiffAt⟩

/-- Two-parameter smooth four-dimensional Lorentzian product metric
`g_{a, b} = -e^{-2 a x₁} dx₀² + dx₁² + e^{-2 b x₃} dx₂² + dx₃²` on `EuclideanSpace ℝ (Fin 4)`. -/
def ads2H2Metric (a b : ℝ) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) where
  toContMDiffSection := ⟨fun x ↦ ads2H2BilinCLM a b x, contMDiff_ads2H2BilinCLM a b⟩
  symm x := ads2H2BilinCLM_isSymm a b x
  nondegenerate x := ads2H2BilinCLM_nondegenerate a b x

theorem ads2H2Metric_def (a b : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    ads2H2Metric a b x u v =
      -Real.exp (-2 * a * x 1) * (u 0 * v 0) + u 1 * v 1 +
        Real.exp (-2 * b * x 3) * (u 2 * v 2) + u 3 * v 3 :=
  ads2H2BilinCLM_apply a b x u v

@[simp, grind =] theorem ads2H2Metric_apply (a b : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    ads2H2Metric a b x u v =
      -Real.exp (-2 * a * x 1) * (u 0 * v 0) + u 1 * v 1 +
        Real.exp (-2 * b * x 3) * (u 2 * v 2) + u 3 * v 3 :=
  ads2H2BilinCLM_apply a b x u v

private def ads2H2FrameVec (a b : ℝ) (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  match i with
  | 0 => Real.exp (a * x 1) • EuclideanSpace.single (0 : Fin 4) 1
  | 1 => EuclideanSpace.single (1 : Fin 4) 1
  | 2 => Real.exp (b * x 3) • EuclideanSpace.single (2 : Fin 4) 1
  | 3 => EuclideanSpace.single (3 : Fin 4) 1

/-- Global smooth pseudo-orthonormal frame `(e₀, e₁, e₂, e₃)` of `ads2H2Metric a b` on `ℝ⁴`, given
by `e₀ = e^{a x₁} ∂₀`, `e₁ = ∂₁`, `e₂ = e^{b x₃} ∂₂`, `e₃ = ∂₃`. -/
def ads2H2Frame (a b : ℝ) (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  ads2H2FrameVec a b i x

theorem ads2H2Frame_def (a b : ℝ) (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    ads2H2Frame a b i x =
      match i with
      | 0 => (Real.exp (a * x 1) • EuclideanSpace.single (0 : Fin 4) 1 : EuclideanSpace ℝ (Fin 4))
      | 1 => (EuclideanSpace.single (1 : Fin 4) 1 : EuclideanSpace ℝ (Fin 4))
      | 2 => (Real.exp (b * x 3) • EuclideanSpace.single (2 : Fin 4) 1 : EuclideanSpace ℝ (Fin 4))
      | 3 => (EuclideanSpace.single (3 : Fin 4) 1 : EuclideanSpace ℝ (Fin 4)) := by
  fin_cases i <;> rfl

theorem ads2H2Frame_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ads2H2Frame a b 0 x =
      (Real.exp (a * x 1) • EuclideanSpace.single (0 : Fin 4) 1 : EuclideanSpace ℝ (Fin 4)) := by
  rfl

theorem ads2H2Frame_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ads2H2Frame a b 1 x = (EuclideanSpace.single (1 : Fin 4) 1 : EuclideanSpace ℝ (Fin 4)) := by rfl

theorem ads2H2Frame_two (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ads2H2Frame a b 2 x =
      (Real.exp (b * x 3) • EuclideanSpace.single (2 : Fin 4) 1 : EuclideanSpace ℝ (Fin 4)) := by
  rfl

theorem ads2H2Frame_three (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ads2H2Frame a b 3 x = (EuclideanSpace.single (3 : Fin 4) 1 : EuclideanSpace ℝ (Fin 4)) := by rfl

/-- Each vector field `ads2H2Frame a b i` is globally `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contMDiff_ads2H2Frame (a b : ℝ) (i : Fin 4) :
    CMDiff ∞ (T% (ads2H2Frame a b i)) := by
  refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 ?_
  fin_cases i
  · exact ((contDiff_const.mul (projE4 1).contDiff).exp).smul contDiff_const
  · exact contDiff_const
  · exact ((contDiff_const.mul (projE4 3).contDiff).exp).smul contDiff_const
  · exact contDiff_const

/-- Each vector field `ads2H2Frame a b i` is differentiable at every point `x`. -/
theorem mdifferentiableAt_ads2H2Frame (a b : ℝ) (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    MDiffAt (T% (ads2H2Frame a b i)) x :=
  (contMDiff_ads2H2Frame a b i).mdifferentiableAt (by simp)

/-- Pseudo-orthonormality of `ads2H2Frame` with respect to `ads2H2Metric a b`:
`g(e_i, e_j) = lorentzSign4 i` on the diagonal and `0` off the diagonal (signature `(1, 3)`). -/
theorem ads2H2Metric_frame (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    ads2H2Metric a b x (ads2H2Frame a b i x) (ads2H2Frame a b j x) =
      if i = j then lorentzSign4 i else 0 := by
  change ads2H2BilinCLM a b x (ads2H2FrameVec a b i x) (ads2H2FrameVec a b j x) = _
  rw [ads2H2BilinCLM_apply]
  fin_cases i <;> fin_cases j <;> simp [ads2H2FrameVec, exp_ads2_cancel]

/-- Pointwise linear independence of `ads2H2Frame a b` at every `x ∈ ℝ⁴`. -/
theorem linearIndependent_ads2H2Frame (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    LinearIndependent ℝ (fun i : Fin 4 ↦ ads2H2Frame a b i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hj := congrArg (fun u ↦ ads2H2Metric a b x u (ads2H2Frame a b j x)) hc
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, ads2H2Metric_frame,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero,
    _root_.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_right (lorentzSign4_ne_zero j)

/-- Pointwise basis of `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x` formed by `ads2H2Frame`. -/
def ads2H2Basis (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_ads2H2Frame a b x)
    (by simp [TauCeti.finrank_tangentSpace])

theorem ads2H2Basis_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ads2H2Basis a b x =
      basisOfLinearIndependentOfCardEqFinrank (linearIndependent_ads2H2Frame a b x)
        (by simp [TauCeti.finrank_tangentSpace]) := by rfl

@[simp, grind =] theorem ads2H2Basis_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    ads2H2Basis a b x i = ads2H2Frame a b i x := by
  simp [ads2H2Basis_def]

/-- Metric pairing table of `ads2H2Metric a b` on `ads2H2Basis a b`. -/
theorem ads2H2Metric_basis (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    ads2H2Metric a b x (ads2H2Basis a b x i) (ads2H2Basis a b x j) =
      if i = j then lorentzSign4 i else 0 := by
  rw [ads2H2Basis_apply, ads2H2Basis_apply, ads2H2Metric_frame]

private lemma eq_of_forall_ads2H2Frame_eq (a b : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    {u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x}
    (h : ∀ k : Fin 4,
      ads2H2Metric a b x u (ads2H2Frame a b k x) = ads2H2Metric a b x v (ads2H2Frame a b k x)) :
    u = v := by
  rw [← sub_eq_zero]
  refine ((ads2H2Metric a b).nondegenerate x).1 _ fun w ↦ ?_
  rw [← (ads2H2Basis a b x).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, ads2H2Basis_apply, map_sub, LinearMap.sub_apply,
    ContinuousLinearMap.toBilinForm_apply, h, sub_self, mul_zero, Finset.sum_const_zero]

/-! ### 2. Lie Brackets and Exact Levi-Civita Connection on `ads2H2Frame` -/

private lemma fderiv_ads2H2FrameVec (a b : ℝ) (j : Fin 4) (x v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (ads2H2FrameVec a b j) x v =
      match j with
      | 0 => (a * v 1) • ads2H2FrameVec a b 0 x
      | 1 => 0
      | 2 => (b * v 3) • ads2H2FrameVec a b 2 x
      | 3 => 0 := by
  fin_cases j
  · have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ a * y 1)
        (a • projE4 1) x := (projE4 1).hasFDerivAt.const_mul a
    have hvec := hlin.exp.smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
      Real.exp (a * y 1) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) x v =
      (a * v 1) • ads2H2FrameVec a b 0 x
    rw [hvec.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, projE4,
      EuclideanSpace.coe_proj, smul_eq_mul, ads2H2FrameVec, smul_smul]
    congr 1; ring
  · change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦
      EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) x v = 0
    simp
  · have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ b * y 3)
        (b • projE4 3) x := (projE4 3).hasFDerivAt.const_mul b
    have hvec := hlin.exp.smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
      Real.exp (b * y 3) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) x v =
      (b * v 3) • ads2H2FrameVec a b 2 x
    rw [hvec.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, projE4,
      EuclideanSpace.coe_proj, smul_eq_mul, ads2H2FrameVec, smul_smul]
    congr 1; ring
  · change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦
      EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) x v = 0
    simp

/-- Closed-form Lie bracket table `[e_i, e_j]` on `ads2H2Frame a b`:
`[e₁, e₀] = a • e₀`, `[e₀, e₁] = -a • e₀`, `[e₃, e₂] = b • e₂`, `[e₂, e₃] = -b • e₂`, and `0`
for all other index pairs. -/
def ads2H2BracketFrame (a b : ℝ) (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  match i, j with
  | 1, 0 => a • ads2H2Frame a b 0 x
  | 0, 1 => (-a) • ads2H2Frame a b 0 x
  | 3, 2 => b • ads2H2Frame a b 2 x
  | 2, 3 => (-b) • ads2H2Frame a b 2 x
  | _, _ => 0

theorem ads2H2BracketFrame_def (a b : ℝ) (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    ads2H2BracketFrame a b i j x =
      match i, j with
      | 1, 0 => a • ads2H2Frame a b 0 x
      | 0, 1 => (-a) • ads2H2Frame a b 0 x
      | 3, 2 => b • ads2H2Frame a b 2 x
      | 2, 3 => (-b) • ads2H2Frame a b 2 x
      | _, _ => 0 := by rfl

/-- Exact manifold Lie brackets of all pairs of vector fields in `ads2H2Frame a b`. -/
@[simp] theorem mlieBracket_ads2H2Frame (a b : ℝ) (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (ads2H2Frame a b i) (ads2H2Frame a b j) x =
      ads2H2BracketFrame a b i j x := by
  apply (NormedSpace.fromTangentSpace x).injective
  have heq : NormedSpace.fromTangentSpace x
      (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (ads2H2Frame a b i) (ads2H2Frame a b j) x) =
      fderiv ℝ (ads2H2FrameVec a b j) x (ads2H2FrameVec a b i x) -
        fderiv ℝ (ads2H2FrameVec a b i) x (ads2H2FrameVec a b j x) := by
    rw [NormedSpace.fromTangentSpace_apply, mlieBracket_eq_lieBracket]; rfl
  rw [heq, fderiv_ads2H2FrameVec, fderiv_ads2H2FrameVec]
  fin_cases i <;> fin_cases j
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    ads2H2BracketFrame_def, map_smul, map_zero]
  all_goals simp [ads2H2Frame, ads2H2FrameVec]
  all_goals rfl

/-- Frame Lie bracket `[e₁, e₀] = a • e₀` on the Lorentzian `AdS₂` factor. -/
theorem mlieBracket_ads2H2Frame_one_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (ads2H2Frame a b 1) (ads2H2Frame a b 0) x =
      a • ads2H2Frame a b 0 x := by
  rw [mlieBracket_ads2H2Frame, ads2H2BracketFrame_def]; rfl

/-- Frame Lie bracket `[e₃, e₂] = b • e₂` on the hyperbolic `ℍ²` factor. -/
theorem mlieBracket_ads2H2Frame_three_two (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (ads2H2Frame a b 3) (ads2H2Frame a b 2) x =
      b • ads2H2Frame a b 2 x := by
  rw [mlieBracket_ads2H2Frame, ads2H2BracketFrame_def]; rfl

/-- Closed-form Levi-Civita covariant derivative table `∇_{e_i} e_j` on `ads2H2Frame a b`:
`∇_{e₀} e₀ = -a • e₁`, `∇_{e₀} e₁ = -a • e₀`, `∇_{e₂} e₂ = b • e₃`, `∇_{e₂} e₃ = -b • e₂`, and
`0` for all remaining `12` pairs. -/
def ads2H2ConnFrame (a b : ℝ) (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  match i, j with
  | 0, 0 => (-a) • ads2H2Frame a b 1 x
  | 0, 1 => (-a) • ads2H2Frame a b 0 x
  | 2, 2 => b • ads2H2Frame a b 3 x
  | 2, 3 => (-b) • ads2H2Frame a b 2 x
  | _, _ => 0

theorem ads2H2ConnFrame_def (a b : ℝ) (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    ads2H2ConnFrame a b i j x =
      match i, j with
      | 0, 0 => (-a) • ads2H2Frame a b 1 x
      | 0, 1 => (-a) • ads2H2Frame a b 0 x
      | 2, 2 => b • ads2H2Frame a b 3 x
      | 2, 3 => (-b) • ads2H2Frame a b 2 x
      | _, _ => 0 := by rfl

/-- Exact evaluation of `(ads2H2Metric a b).leviCivitaConnection` on all `16` frame pairs
`∇_{e_i} e_j` via Koszul's formula. -/
@[simp] theorem leviCivitaConnection_ads2H2Frame (a b : ℝ) (i j : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection (ads2H2Frame a b j) x (ads2H2Frame a b i x) =
      ads2H2ConnFrame a b i j x := by
  refine eq_of_forall_ads2H2Frame_eq a b fun k ↦ ?_
  have hkos := (ads2H2Metric a b).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_ads2H2Frame a b i x)
    (mdifferentiableAt_ads2H2Frame a b j x)
    (mdifferentiableAt_ads2H2Frame a b k x)
  have hconst (p q : Fin 4) :
      (fun y ↦ ads2H2Metric a b y (ads2H2Frame a b p y) (ads2H2Frame a b q y)) =
        fun _ ↦ if p = q then lorentzSign4 p else 0 :=
    funext fun y ↦ ads2H2Metric_frame a b y p q
  rw [ContMDiffNondegenerateMetric.koszul_apply, hconst j k, hconst k i, hconst i j] at hkos
  simp only [mvfderiv_const, _root_.zero_apply, add_zero, sub_zero, zero_add,
    mlieBracket_ads2H2Frame] at hkos
  suffices h2 :
      2 * ads2H2Metric a b x
          ((ads2H2Metric a b).leviCivitaConnection (ads2H2Frame a b j) x (ads2H2Frame a b i x))
          (ads2H2Frame a b k x) =
        2 * ads2H2Metric a b x (ads2H2ConnFrame a b i j x) (ads2H2Frame a b k x) by linarith
  rw [hkos]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ads2H2BracketFrame_def,
      ads2H2ConnFrame_def, Fin.isValue, map_smul, map_zero, smul_apply, _root_.zero_apply,
      smul_eq_mul, ads2H2Metric_frame, ↓reduceIte, Fin.reduceEq, lorentzSign4_zero,
      lorentzSign4_one, lorentzSign4_two, lorentzSign4_three] <;>
    ring

/-- Frame covariant derivative `∇_{e₀} e₀ = -a • e₁` on `ads2H2Metric a b`. -/
theorem leviCivitaConnection_ads2H2Frame_zero_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection (ads2H2Frame a b 0) x (ads2H2Frame a b 0 x) =
      (-a) • ads2H2Frame a b 1 x := by
  rw [leviCivitaConnection_ads2H2Frame, ads2H2ConnFrame_def]; rfl

/-- Frame covariant derivative `∇_{e₀} e₁ = -a • e₀` on `ads2H2Metric a b`. -/
theorem leviCivitaConnection_ads2H2Frame_zero_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection (ads2H2Frame a b 1) x (ads2H2Frame a b 0 x) =
      (-a) • ads2H2Frame a b 0 x := by
  rw [leviCivitaConnection_ads2H2Frame, ads2H2ConnFrame_def]; rfl

/-- Frame covariant derivative `∇_{e₂} e₂ = b • e₃` on `ads2H2Metric a b`. -/
theorem leviCivitaConnection_ads2H2Frame_two_two (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection (ads2H2Frame a b 2) x (ads2H2Frame a b 2 x) =
      b • ads2H2Frame a b 3 x := by
  rw [leviCivitaConnection_ads2H2Frame, ads2H2ConnFrame_def]; rfl

/-- Frame covariant derivative `∇_{e₂} e₃ = -b • e₂` on `ads2H2Metric a b`. -/
theorem leviCivitaConnection_ads2H2Frame_two_three (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection (ads2H2Frame a b 3) x (ads2H2Frame a b 2 x) =
      (-b) • ads2H2Frame a b 2 x := by
  rw [leviCivitaConnection_ads2H2Frame, ads2H2ConnFrame_def]; rfl

/-! ### 3. Curvature, Ricci, Scalar, Schouten, Weyl, Weyl Scalar, and Cotton Tensors -/

private lemma leviCivitaConnection_ads2H2ConnFrame (a b : ℝ) (p q i : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection (fun y ↦ ads2H2ConnFrame a b p q y) x
        (ads2H2Frame a b i x) =
      match p, q with
      | 0, 0 => (-a) • ads2H2ConnFrame a b i 1 x
      | 0, 1 => (-a) • ads2H2ConnFrame a b i 0 x
      | 2, 2 => b • ads2H2ConnFrame a b i 3 x
      | 2, 3 => (-b) • ads2H2ConnFrame a b i 2 x
      | _, _ => 0 := by
  let cov := (ads2H2Metric a b).leviCivitaConnection
  have hsmul (c : ℝ) (m : Fin 4) :
      cov (fun y ↦ c • ads2H2Frame a b m y) x (ads2H2Frame a b i x) =
        c • ads2H2ConnFrame a b i m x := by
    have hs := cov.isCovariantDerivativeOnUniv.smul_const c (mdifferentiableAt_ads2H2Frame a b m x)
    have hap : cov (c • ads2H2Frame a b m) x (ads2H2Frame a b i x) =
        (c • cov (ads2H2Frame a b m) x) (ads2H2Frame a b i x) :=
      congrArg (fun L ↦ L (ads2H2Frame a b i x)) hs
    exact hap.trans (by rw [smul_apply, leviCivitaConnection_ads2H2Frame])
  have hzero : cov (0 : Π y : EuclideanSpace ℝ (Fin 4),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) x (ads2H2Frame a b i x) = 0 := by
    rw [cov.zero]; rfl
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ads2H2ConnFrame_def, Fin.isValue] <;>
    first | exact hsmul _ _ | exact hzero

/-- Closed-form `(1, 3)` curvature table `R(e_i, e_j) e_k` on `ads2H2Frame a b`. -/
def ads2H2CurvFrame (a b : ℝ) (i j k : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  match i, j, k with
  | 0, 1, 0 => (-a ^ 2) • ads2H2Frame a b 1 x
  | 0, 1, 1 => (-a ^ 2) • ads2H2Frame a b 0 x
  | 1, 0, 0 => (a ^ 2) • ads2H2Frame a b 1 x
  | 1, 0, 1 => (a ^ 2) • ads2H2Frame a b 0 x
  | 2, 3, 2 => (b ^ 2) • ads2H2Frame a b 3 x
  | 2, 3, 3 => (-b ^ 2) • ads2H2Frame a b 2 x
  | 3, 2, 2 => (-b ^ 2) • ads2H2Frame a b 3 x
  | 3, 2, 3 => (b ^ 2) • ads2H2Frame a b 2 x
  | _, _, _ => 0

theorem ads2H2CurvFrame_def (a b : ℝ) (i j k : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    ads2H2CurvFrame a b i j k x =
      match i, j, k with
      | 0, 1, 0 => (-a ^ 2) • ads2H2Frame a b 1 x
      | 0, 1, 1 => (-a ^ 2) • ads2H2Frame a b 0 x
      | 1, 0, 0 => (a ^ 2) • ads2H2Frame a b 1 x
      | 1, 0, 1 => (a ^ 2) • ads2H2Frame a b 0 x
      | 2, 3, 2 => (b ^ 2) • ads2H2Frame a b 3 x
      | 2, 3, 3 => (-b ^ 2) • ads2H2Frame a b 2 x
      | 3, 2, 2 => (-b ^ 2) • ads2H2Frame a b 3 x
      | 3, 2, 3 => (b ^ 2) • ads2H2Frame a b 2 x
      | _, _, _ => 0 := by rfl

/-- Exact curvature operator `R(e_i, e_j) e_k` of `ads2H2Metric a b` on `ads2H2Frame`. -/
theorem curvatureOperator_ads2H2Frame (a b : ℝ) (i j k : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection.curvatureOperator
        (ads2H2Frame a b i) (ads2H2Frame a b j) (ads2H2Frame a b k) x =
      ads2H2CurvFrame a b i j k x := by
  have h1 : (fun y ↦ (ads2H2Metric a b).leviCivitaConnection (ads2H2Frame a b k) y
      (ads2H2Frame a b j y)) = fun y ↦ ads2H2ConnFrame a b j k y :=
    funext fun y ↦ leviCivitaConnection_ads2H2Frame a b j k y
  have h2 : (fun y ↦ (ads2H2Metric a b).leviCivitaConnection (ads2H2Frame a b k) y
      (ads2H2Frame a b i y)) = fun y ↦ ads2H2ConnFrame a b i k y :=
    funext fun y ↦ leviCivitaConnection_ads2H2Frame a b i k y
  rw [curvatureOperator_apply, h1, h2, leviCivitaConnection_ads2H2ConnFrame,
    leviCivitaConnection_ads2H2ConnFrame, mlieBracket_ads2H2Frame]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ads2H2BracketFrame_def, ads2H2ConnFrame_def, ads2H2CurvFrame_def, smul_smul] <;>
    ring_nf

/-- Exact `(1, 3)` curvature tensor of `ads2H2Metric a b` on `ads2H2Frame`. -/
@[simp] theorem curvatureTensor_ads2H2Frame (a b : ℝ) (i j k : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection.curvatureTensor x
        (ads2H2Frame a b i x) (ads2H2Frame a b j x) (ads2H2Frame a b k x) =
      ads2H2CurvFrame a b i j k x := by
  rw [(ads2H2Metric a b).leviCivitaConnection.curvatureTensor_apply x
      (contMDiff_ads2H2Frame a b i) (contMDiff_ads2H2Frame a b j) (contMDiff_ads2H2Frame a b k),
    curvatureOperator_ads2H2Frame]

/-- Closed-form lowered `(0, 4)` Riemann curvature components `Rm(e_i, e_j, e_k, e_l)` on
`ads2H2Frame a b`. -/
def ads2H2RiemannFrame (a b : ℝ) (i j k l : Fin 4) : ℝ :=
  match i, j, k, l with
  | 0, 1, 0, 1 => -a ^ 2
  | 0, 1, 1, 0 => a ^ 2
  | 1, 0, 0, 1 => a ^ 2
  | 1, 0, 1, 0 => -a ^ 2
  | 2, 3, 2, 3 => b ^ 2
  | 2, 3, 3, 2 => -b ^ 2
  | 3, 2, 2, 3 => -b ^ 2
  | 3, 2, 3, 2 => b ^ 2
  | _, _, _, _ => 0

theorem ads2H2RiemannFrame_def (a b : ℝ) (i j k l : Fin 4) :
    ads2H2RiemannFrame a b i j k l =
      match i, j, k, l with
      | 0, 1, 0, 1 => -a ^ 2
      | 0, 1, 1, 0 => a ^ 2
      | 1, 0, 0, 1 => a ^ 2
      | 1, 0, 1, 0 => -a ^ 2
      | 2, 3, 2, 3 => b ^ 2
      | 2, 3, 3, 2 => -b ^ 2
      | 3, 2, 2, 3 => -b ^ 2
      | 3, 2, 3, 2 => b ^ 2
      | _, _, _, _ => 0 := by rfl

/-- Exact lowered `(0, 4)` Riemann curvature tensor of `ads2H2Metric a b` on `ads2H2Frame`. -/
theorem riemannTensor_ads2H2Frame (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (i j k l : Fin 4) :
    (ads2H2Metric a b).riemannTensor (ads2H2Metric a b).leviCivitaConnection x
        (ads2H2Frame a b i x) (ads2H2Frame a b j x)
        (ads2H2Frame a b k x) (ads2H2Frame a b l x) =
      ads2H2RiemannFrame a b i j k l := by
  rw [ContMDiffNondegenerateMetric.riemannTensor_apply, curvatureTensor_ads2H2Frame]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ads2H2CurvFrame_def,
    ads2H2RiemannFrame_def, Fin.isValue, map_zero, _root_.zero_apply]
  all_goals
    fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, map_smul, smul_apply,
        smul_eq_mul, ads2H2Metric_frame, ↓reduceIte, Fin.reduceEq, lorentzSign4_zero,
        lorentzSign4_one, lorentzSign4_two, lorentzSign4_three] <;>
      ring

/-- Sectional Riemann component `Rm(e₀, e₁, e₁, e₀) = a ^ 2` on the `AdS₂` factor (corresponding
to constant Lorentzian sectional curvature `-a ^ 2`, since `g(e₀, e₀) g(e₁, e₁) = -1`). -/
theorem riemannTensor_ads2H2Frame_zero_one_one_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).riemannTensor (ads2H2Metric a b).leviCivitaConnection x
        (ads2H2Frame a b 0 x) (ads2H2Frame a b 1 x)
        (ads2H2Frame a b 1 x) (ads2H2Frame a b 0 x) = a ^ 2 := by
  rw [riemannTensor_ads2H2Frame, ads2H2RiemannFrame_def]; rfl

/-- Sectional Riemann component `Rm(e₂, e₃, e₃, e₂) = -b ^ 2` on the `ℍ²` factor (constant
hyperbolic sectional curvature `-b ^ 2`). -/
theorem riemannTensor_ads2H2Frame_two_three_three_two (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).riemannTensor (ads2H2Metric a b).leviCivitaConnection x
        (ads2H2Frame a b 2 x) (ads2H2Frame a b 3 x)
        (ads2H2Frame a b 3 x) (ads2H2Frame a b 2 x) = -b ^ 2 := by
  rw [riemannTensor_ads2H2Frame, ads2H2RiemannFrame_def]; rfl

/-- Closed-form diagonal Ricci eigenvalues of `ads2H2Metric a b` on `ads2H2Frame`:
`Ric(e₀, e₀) = a ^ 2`, `Ric(e₁, e₁) = -a ^ 2`, `Ric(e₂, e₂) = -b ^ 2`, `Ric(e₃, e₃) = -b ^ 2`. -/
def ads2H2RicciDiag (a b : ℝ) (i : Fin 4) : ℝ :=
  match i with
  | 0 => a ^ 2
  | 1 => -a ^ 2
  | 2 => -b ^ 2
  | 3 => -b ^ 2

theorem ads2H2RicciDiag_def (a b : ℝ) (i : Fin 4) :
    ads2H2RicciDiag a b i =
      match i with
      | 0 => a ^ 2
      | 1 => -a ^ 2
      | 2 => -b ^ 2
      | 3 => -b ^ 2 := by rfl

/-- Exact Ricci tensor of `ads2H2Metric a b` evaluated on `ads2H2Frame`. -/
theorem ricciTensor_ads2H2Frame (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    (ads2H2Metric a b).leviCivitaConnection.ricciTensor x
        (ads2H2Frame a b i x) (ads2H2Frame a b j x) =
      if i = j then ads2H2RicciDiag a b i else 0 := by
  rw [(ads2H2Metric a b).ricciTensor_eq_sum_pseudoOrthonormal
      (ads2H2Metric a b).leviCivitaConnection x (ads2H2Basis a b x) lorentzSign4
      lorentzSign4_sq (ads2H2Metric_basis a b x)]
  simp only [ads2H2Basis_apply, ← ContMDiffNondegenerateMetric.riemannTensor_apply,
    riemannTensor_ads2H2Frame, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [ads2H2RiemannFrame_def, ads2H2RicciDiag_def]

private def ads2H2RicciCLM (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (-a ^ 2) • ((-Real.exp (-2 * a * x 1)) • (projE4 0).smulRight (projE4 0) +
      (projE4 1).smulRight (projE4 1)) +
    (-b ^ 2) • (Real.exp (-2 * b * x 3) • (projE4 2).smulRight (projE4 2) +
      (projE4 3).smulRight (projE4 3))

private lemma ads2H2RicciCLM_apply (a b : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    ads2H2RicciCLM a b x u v =
      (-a ^ 2) * (-Real.exp (-2 * a * x 1) * (u 0 * v 0) + u 1 * v 1) +
        (-b ^ 2) * (Real.exp (-2 * b * x 3) * (u 2 * v 2) + u 3 * v 3) := by
  simp only [ads2H2RicciCLM, _root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    projE4, EuclideanSpace.coe_proj, smul_eq_mul, neg_mul]

/-- Global coordinate formula for the Ricci tensor of `ads2H2Metric a b`:
`Ric = (-a ^ 2) (-e^{-2 a x₁} dx₀² + dx₁²) + (-b ^ 2) (e^{-2 b x₃} dx₂² + dx₃²)`. -/
theorem ricciTensor_ads2H2Metric_apply (a b : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection.ricciTensor x u v =
      (-a ^ 2) * (-Real.exp (-2 * a * x 1) * (u 0 * v 0) + u 1 * v 1) +
        (-b ^ 2) * (Real.exp (-2 * b * x 3) * (u 2 * v 2) + u 3 * v 3) := by
  let Rrhs : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
    (ads2H2RicciCLM a b x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ).toBilinForm
  rw [← ads2H2RicciCLM_apply a b x u v]
  suffices heq : (ads2H2Metric a b).leviCivitaConnection.ricciTensor x = Rrhs from
    congr($heq u v)
  refine (ads2H2Basis a b x).ext fun i ↦ (ads2H2Basis a b x).ext fun j ↦ ?_
  rw [ads2H2Basis_apply, ads2H2Basis_apply, ricciTensor_ads2H2Frame]
  change (if i = j then ads2H2RicciDiag a b i else 0) =
    ads2H2RicciCLM a b x (ads2H2FrameVec a b i x) (ads2H2FrameVec a b j x)
  rw [ads2H2RicciCLM_apply]
  fin_cases i <;> fin_cases j <;> simp [ads2H2RicciDiag_def, ads2H2FrameVec, exp_ads2_cancel]

/-- The scalar curvature of `ads2H2Metric a b` is the constant `-2 * (a ^ 2 + b ^ 2)` everywhere
on `ℝ⁴`. -/
@[simp] theorem scalarCurvature_ads2H2Metric (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).scalarCurvature (ads2H2Metric a b).leviCivitaConnection x =
      -2 * (a ^ 2 + b ^ 2) := by
  rw [(ads2H2Metric a b).scalarCurvature_eq_sum_pseudoOrthonormal
      (ads2H2Metric a b).leviCivitaConnection x (ads2H2Basis a b x) lorentzSign4
      lorentzSign4_sq (ads2H2Metric_basis a b x)]
  simp only [ads2H2Basis_apply, ricciTensor_ads2H2Frame, ↓reduceIte, Fin.sum_univ_four,
    ads2H2RicciDiag_def, lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two, lorentzSign4_three]
  ring

/-- Closed-form diagonal Schouten entries of `ads2H2Metric a b` on `ads2H2Frame`:
`P₀₀ = (2 a² - b²) / 6`, `P₁₁ = (-2 a² + b²) / 6`, and `P₂₂ = P₃₃ = (a² - 2 b²) / 6`. -/
def ads2H2SchoutenDiag (a b : ℝ) (i : Fin 4) : ℝ :=
  match i with
  | 0 => (2 * a ^ 2 - b ^ 2) / 6
  | 1 => (-2 * a ^ 2 + b ^ 2) / 6
  | 2 => (a ^ 2 - 2 * b ^ 2) / 6
  | 3 => (a ^ 2 - 2 * b ^ 2) / 6

theorem ads2H2SchoutenDiag_def (a b : ℝ) (i : Fin 4) :
    ads2H2SchoutenDiag a b i =
      match i with
      | 0 => (2 * a ^ 2 - b ^ 2) / 6
      | 1 => (-2 * a ^ 2 + b ^ 2) / 6
      | 2 => (a ^ 2 - 2 * b ^ 2) / 6
      | 3 => (a ^ 2 - 2 * b ^ 2) / 6 := by rfl

/-- Exact Schouten tensor of `ads2H2Metric a b` evaluated on `ads2H2Frame`. -/
theorem schoutenTensor_ads2H2Frame (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (i j : Fin 4) :
    (ads2H2Metric a b).schoutenTensor (ads2H2Metric a b).leviCivitaConnection x
        (ads2H2Frame a b i x) (ads2H2Frame a b j x) =
      if i = j then ads2H2SchoutenDiag a b i else 0 := by
  rw [ContMDiffNondegenerateMetric.schoutenTensor_apply, TauCeti.finrank_tangentSpace,
    finrank_euclideanSpace_fin, ricciTensor_ads2H2Frame, scalarCurvature_ads2H2Metric,
    ads2H2Metric_frame]
  fin_cases i <;> fin_cases j <;> simp [ads2H2RicciDiag_def, ads2H2SchoutenDiag_def] <;> ring

/-- Exact lowered `(0, 4)` Weyl tensor of `ads2H2Metric a b` evaluated on `ads2H2Frame`. -/
theorem weylTensor_ads2H2Frame (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i j k l : Fin 4) :
    (ads2H2Metric a b).weylTensor (ads2H2Metric a b).leviCivitaConnection x
        (ads2H2Frame a b i x) (ads2H2Frame a b j x)
        (ads2H2Frame a b k x) (ads2H2Frame a b l x) =
      ads2H2RiemannFrame a b i j k l -
        ((if i = l then ads2H2SchoutenDiag a b i else 0) * (if j = k then lorentzSign4 j else 0) +
          (if j = k then ads2H2SchoutenDiag a b j else 0) * (if i = l then lorentzSign4 i else 0) -
          (if i = k then ads2H2SchoutenDiag a b i else 0) * (if j = l then lorentzSign4 j else 0) -
          (if j = l then ads2H2SchoutenDiag a b j else 0) *
            (if i = k then lorentzSign4 i else 0)) := by
  rw [ContMDiffNondegenerateMetric.weylTensor_apply, riemannTensor_ads2H2Frame,
    kulkarniNomizu_apply]
  simp only [ContinuousLinearMap.toBilinForm_apply, schoutenTensor_ads2H2Frame, ads2H2Metric_frame]

/-- Pure-plane Weyl component `W(e₀, e₁, e₀, e₁) = -(a ^ 2 + b ^ 2) / 3` on `ads2H2Metric a b`. -/
theorem weylTensor_ads2H2Frame_zero_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).weylTensor (ads2H2Metric a b).leviCivitaConnection x
        (ads2H2Frame a b 0 x) (ads2H2Frame a b 1 x)
        (ads2H2Frame a b 0 x) (ads2H2Frame a b 1 x) = -(a ^ 2 + b ^ 2) / 3 := by
  rw [weylTensor_ads2H2Frame]; simp [ads2H2RiemannFrame_def, ads2H2SchoutenDiag_def]; ring

/-- Pure-plane Weyl component `W(e₂, e₃, e₂, e₃) = (a ^ 2 + b ^ 2) / 3` on `ads2H2Metric a b`. -/
theorem weylTensor_ads2H2Frame_two_three (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).weylTensor (ads2H2Metric a b).leviCivitaConnection x
        (ads2H2Frame a b 2 x) (ads2H2Frame a b 3 x)
        (ads2H2Frame a b 2 x) (ads2H2Frame a b 3 x) = (a ^ 2 + b ^ 2) / 3 := by
  rw [weylTensor_ads2H2Frame]; simp [ads2H2RiemannFrame_def, ads2H2SchoutenDiag_def]; ring

/-- At every point `x ∈ ℝ⁴`, the Weyl tensor of `ads2H2Metric a b` is an algebraic Weyl tensor
with respect to `(ads2H2Metric a b) x`. -/
theorem isAlgebraicWeyl_weylTensor_ads2H2Metric (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ((ads2H2Metric a b) x).toBilinForm.IsAlgebraicWeyl ((ads2H2Metric a b).nondegenerate x)
      ((ads2H2Metric a b).weylTensor (ads2H2Metric a b).leviCivitaConnection x) := by
  have hlc := (ads2H2Metric a b).isLeviCivitaConnection_leviCivitaConnection
  rw [LinearMap.BilinForm.isAlgebraicWeyl_iff]
  exact ⟨(ads2H2Metric a b).weylTensor_antisymm_first _ x,
    hlc.isMetricCompatible.weylTensor_antisymm_last x,
    hlc.isMetricCompatible.weylTensor_swap_pairs hlc.torsion x,
    (ads2H2Metric a b).metricTrace_weylTensor_eq_zero _ x (by simp [TauCeti.finrank_tangentSpace])⟩

/-- **Constant quadratic Weyl scalar of `AdS₂ × ℍ²`**: at every `x ∈ ℝ⁴`,
`W ·_g W = (4 / 3) * (a ^ 2 + b ^ 2) ^ 2`. -/
theorem weylQuadScalar_ads2H2Metric (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ((ads2H2Metric a b) x).toBilinForm.weylQuadScalar ((ads2H2Metric a b).nondegenerate x)
        ((ads2H2Metric a b).weylTensor (ads2H2Metric a b).leviCivitaConnection x) =
      (4 / 3 : ℝ) * (a ^ 2 + b ^ 2) ^ 2 := by
  let gx := ((ads2H2Metric a b) x).toBilinForm
  let hnd := (ads2H2Metric a b).nondegenerate x
  let Wx := (ads2H2Metric a b).weylTensor (ads2H2Metric a b).leviCivitaConnection x
  let bx := ads2H2Basis a b x
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) = 4 := by
    simp [TauCeti.finrank_tangentSpace]
  have hlan := weylQuadContract_apply_eq_quarter_weylQuadScalar_mul
    ((ads2H2Metric a b).symm x) hnd hdim (isAlgebraicWeyl_weylTensor_ads2H2Metric a b x)
    (bx 1) (bx 1)
  have hb1 : gx (bx 1) (bx 1) = 1 := by
    simpa only [gx, bx, ContinuousLinearMap.toBilinForm_apply, ↓reduceIte, lorentzSign4_one] using
      ads2H2Metric_basis a b x 1 1
  have hhb : ∀ i j, gx (bx i) (bx j) = if i = j then lorentzSign4 i else 0 := fun i j ↦
    ads2H2Metric_basis a b x i j
  have hq1 : gx.weylQuadContract hnd Wx (bx 1) (bx 1) = (1 / 3 : ℝ) * (a ^ 2 + b ^ 2) ^ 2 := by
    rw [weylQuadContract_eq_sum_pseudoOrthonormal gx hnd Wx bx lorentzSign4 lorentzSign4_sq hhb]
    simp only [Fin.sum_univ_four, bx, ads2H2Basis_apply, Wx, weylTensor_ads2H2Frame,
      ads2H2RiemannFrame_def, ads2H2SchoutenDiag_def, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two, lorentzSign4_three]
    ring
  rw [hb1, hq1] at hlan
  change gx.weylQuadScalar hnd Wx = _
  linarith

/-- Whenever `a ≠ 0` or `b ≠ 0`, the quadratic Weyl scalar of `ads2H2Metric a b` is strictly
positive everywhere on `ℝ⁴`. -/
theorem weylQuadScalar_ads2H2Metric_pos {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 4)) :
    0 < ((ads2H2Metric a b) x).toBilinForm.weylQuadScalar ((ads2H2Metric a b).nondegenerate x)
        ((ads2H2Metric a b).weylTensor (ads2H2Metric a b).leviCivitaConnection x) := by
  rw [weylQuadScalar_ads2H2Metric]
  have hsum : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  positivity

private lemma clm3_eq_zero_of_basis4 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V)
    (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (hT : ∀ i j k, T (b i) (b j) (b k) = 0) : T = 0 := by
  ext u v w
  rw [← b.sum_repr u, ← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, hT, mul_zero,
    Finset.sum_const_zero, _root_.zero_apply]

/-- The Ricci tensor of `ads2H2Metric a b` is parallel (`∇Ric = 0`) for all `a, b ∈ ℝ`. -/
@[simp] theorem derivRicciTensor_ads2H2Metric_eq_zero (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).leviCivitaConnection.derivRicciTensor x = 0 := by
  refine clm3_eq_zero_of_basis4 (ads2H2Basis a b x) _ fun i j k ↦ ?_
  rw [ads2H2Basis_apply, ads2H2Basis_apply, ads2H2Basis_apply,
    (ads2H2Metric a b).leviCivitaConnection.derivRicciTensor_apply
      (mdifferentiableAt_ads2H2Frame a b i x) (mdifferentiableAt_ads2H2Frame a b j x)]
  have hconst : (fun y ↦ (ads2H2Metric a b).leviCivitaConnection.ricciTensor y
      (ads2H2Frame a b i y) (ads2H2Frame a b j y)) =
        fun _ ↦ if i = j then ads2H2RicciDiag a b i else 0 :=
    funext fun y ↦ ricciTensor_ads2H2Frame a b y i j
  rw [hconst, mvfderiv_const, _root_.zero_apply, leviCivitaConnection_ads2H2Frame,
    leviCivitaConnection_ads2H2Frame]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ads2H2ConnFrame_def, Fin.isValue,
      map_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      ricciTensor_ads2H2Frame, ↓reduceIte, Fin.reduceEq, ads2H2RicciDiag_def] <;>
    ring

/-- The Schouten tensor of `ads2H2Metric a b` is parallel (`∇P = 0`) for all `a, b ∈ ℝ`. -/
@[simp] theorem derivSchoutenTensor_ads2H2Metric_eq_zero (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).derivSchoutenTensor (ads2H2Metric a b).leviCivitaConnection x = 0 := by
  refine clm3_eq_zero_of_basis4 (ads2H2Basis a b x) _ fun i j k ↦ ?_
  rw [ads2H2Basis_apply, ads2H2Basis_apply, ads2H2Basis_apply,
    (ads2H2Metric a b).derivSchoutenTensor_apply (ads2H2Metric a b).leviCivitaConnection
      (mdifferentiableAt_ads2H2Frame a b i x) (mdifferentiableAt_ads2H2Frame a b j x)]
  have hconst : (fun y ↦ (ads2H2Metric a b).schoutenTensor
      (ads2H2Metric a b).leviCivitaConnection y (ads2H2Frame a b i y) (ads2H2Frame a b j y)) =
        fun _ ↦ if i = j then ads2H2SchoutenDiag a b i else 0 :=
    funext fun y ↦ schoutenTensor_ads2H2Frame a b y i j
  rw [hconst, mvfderiv_const, _root_.zero_apply, leviCivitaConnection_ads2H2Frame,
    leviCivitaConnection_ads2H2Frame]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ads2H2ConnFrame_def, Fin.isValue,
      map_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      schoutenTensor_ads2H2Frame, ↓reduceIte, Fin.reduceEq, ads2H2SchoutenDiag_def] <;>
    ring

/-- The Cotton tensor of `ads2H2Metric a b` vanishes identically for all `a, b ∈ ℝ`. -/
@[simp] theorem cottonTensor_ads2H2Metric_eq_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).cottonTensor (ads2H2Metric a b).leviCivitaConnection x = 0 := by
  ext u v w
  simp [ContMDiffNondegenerateMetric.cottonTensor_apply, derivSchoutenTensor_ads2H2Metric_eq_zero]

/-! ### 4. Einstein Characterization and Lorentzian Witnesses `(1, 1)` vs `(2, 1)` -/

/-- Whenever `a ^ 2 = b ^ 2`, `ads2H2Metric a b` is Einstein with Einstein constant `-a ^ 2`. -/
theorem isEinsteinWith_ads2H2Metric {a b : ℝ} (hab : a ^ 2 = b ^ 2) :
    (ads2H2Metric a b).IsEinsteinWith (ads2H2Metric a b).leviCivitaConnection (-a ^ 2) := by
  rw [ContMDiffNondegenerateMetric.isEinsteinWith_iff]; intro x; ext u v
  let u' : EuclideanSpace ℝ (Fin 4) := u
  let v' : EuclideanSpace ℝ (Fin 4) := v
  have h1 := ricciTensor_ads2H2Metric_apply a b x u' v'
  have h2 := ads2H2Metric_apply a b x u' v'
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
  change (ads2H2Metric a b).leviCivitaConnection.ricciTensor x u' v' =
    (-a ^ 2) * ads2H2Metric a b x u' v'
  rw [h1, h2, ← hab]; ring

/-- Sharp characterization of `IsEinsteinWith` for `ads2H2Metric a b`. -/
theorem isEinsteinWith_ads2H2Metric_iff (a b c : ℝ) :
    (ads2H2Metric a b).IsEinsteinWith (ads2H2Metric a b).leviCivitaConnection c ↔
      c = -a ^ 2 ∧ a ^ 2 = b ^ 2 := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · rw [ContMDiffNondegenerateMetric.isEinsteinWith_iff] at hc
    have h1 := congr($(hc 0) (ads2H2Frame a b 1 0) (ads2H2Frame a b 1 0))
    have h3 := congr($(hc 0) (ads2H2Frame a b 3 0) (ads2H2Frame a b 3 0))
    simp only [ricciTensor_ads2H2Frame, ↓reduceIte, ads2H2RicciDiag_def, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, ads2H2Metric_frame, lorentzSign4_one,
      lorentzSign4_three, smul_eq_mul, mul_one] at h1 h3
    exact ⟨h1.symm, by linarith⟩
  · rintro ⟨rfl, hab⟩; exact isEinsteinWith_ads2H2Metric hab

/-- **Sharp Einstein criterion for `AdS₂ × ℍ²`**: `(ads2H2Metric a b).IsEinstein ↔ a ^ 2 = b ^ 2`.
-/
theorem isEinstein_ads2H2Metric_iff (a b : ℝ) :
    (ads2H2Metric a b).IsEinstein ↔ a ^ 2 = b ^ 2 := by
  rw [ContMDiffNondegenerateMetric.isEinstein_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ((isEinsteinWith_ads2H2Metric_iff a b c).1 hc).2,
    fun hab ↦ ⟨-a ^ 2, isEinsteinWith_ads2H2Metric hab⟩⟩

/-- At any point `x ∈ ℝ⁴`, the trace-free Ricci tensor of `ads2H2Metric a b` vanishes if and only
if `a ^ 2 = b ^ 2`. -/
theorem traceFreePart_ricci_ads2H2Metric_eq_zero_iff (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ((ads2H2Metric a b) x).toBilinForm.traceFreePart ((ads2H2Metric a b).nondegenerate x)
        ((ads2H2Metric a b).leviCivitaConnection.ricciTensor x) = 0 ↔
      a ^ 2 = b ^ 2 := by
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) = 4 := by
    simp [TauCeti.finrank_tangentSpace]
  have hn : (Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) : ℝ) ≠ 0 := by
    rw [hdim]; norm_num
  refine ⟨fun htf ↦ ?_, fun hab ↦ ?_⟩
  · have h1 := congr($htf (ads2H2Frame a b 1 x) (ads2H2Frame a b 1 x))
    rw [traceFreePart_apply, ← ContMDiffNondegenerateMetric.scalarCurvature_def,
      scalarCurvature_ads2H2Metric, hdim] at h1
    simp only [Nat.cast_ofNat, ContinuousLinearMap.toBilinForm_apply, ricciTensor_ads2H2Frame,
      ads2H2Metric_frame, ↓reduceIte, ads2H2RicciDiag_def, lorentzSign4_one,
      LinearMap.zero_apply] at h1
    linarith
  · have he := (ContMDiffNondegenerateMetric.isEinsteinWith_iff _ _ _).1
      (isEinsteinWith_ads2H2Metric hab) x
    rw [he, traceFreePart_smul, traceFreePart_self _ _ hn, smul_zero]

/-- **Curved Lorentzian Einstein witness `(a, b) = (1, 1)`**: `ads2H2Metric 1 1` satisfies
`Ric = -g` everywhere on `ℝ⁴`. -/
theorem isEinsteinWith_ads2H2Metric_one_one :
    (ads2H2Metric 1 1).IsEinsteinWith (ads2H2Metric 1 1).leviCivitaConnection (-1) := by
  simpa using isEinsteinWith_ads2H2Metric (a := 1) (b := 1) rfl

/-- `ads2H2Metric 1 1` is a globally smooth four-dimensional Lorentzian Einstein spacetime. -/
theorem isEinstein_ads2H2Metric_one_one : (ads2H2Metric 1 1).IsEinstein :=
  isEinsteinWith_ads2H2Metric_one_one.isEinstein

/-- The quadratic Weyl scalar of `ads2H2Metric 1 1` equals `16 / 3` everywhere on `ℝ⁴`. -/
theorem weylQuadScalar_ads2H2Metric_one_one (x : EuclideanSpace ℝ (Fin 4)) :
    ((ads2H2Metric 1 1) x).toBilinForm.weylQuadScalar ((ads2H2Metric 1 1).nondegenerate x)
        ((ads2H2Metric 1 1).weylTensor (ads2H2Metric 1 1).leviCivitaConnection x) =
      16 / 3 := by
  rw [weylQuadScalar_ads2H2Metric]; norm_num

/-- Non-vacuity witness: `ads2H2Metric 1 1` is an Einstein Lorentzian spacetime with nowhere
vanishing quadratic Weyl scalar `W ·_g W ≠ 0`. -/
theorem weylQuadScalar_ads2H2Metric_one_one_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    ((ads2H2Metric 1 1) x).toBilinForm.weylQuadScalar ((ads2H2Metric 1 1).nondegenerate x)
        ((ads2H2Metric 1 1).weylTensor (ads2H2Metric 1 1).leviCivitaConnection x) ≠ 0 := by
  rw [weylQuadScalar_ads2H2Metric_one_one]; norm_num

/-- **Non-Einstein Lorentzian witness `(a, b) = (2, 1)`**: `ads2H2Metric 2 1` is not Einstein. -/
theorem not_isEinstein_ads2H2Metric_two_one : ¬ (ads2H2Metric 2 1).IsEinstein := by
  rw [isEinstein_ads2H2Metric_iff]; norm_num

/-- Everywhere on `ℝ⁴`, `ads2H2Metric 2 1` has nonvanishing trace-free Ricci tensor
`TF_g(Ric) ≠ 0`. -/
theorem traceFreePart_ricci_ads2H2Metric_two_one_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    ((ads2H2Metric 2 1) x).toBilinForm.traceFreePart ((ads2H2Metric 2 1).nondegenerate x)
        ((ads2H2Metric 2 1).leviCivitaConnection.ricciTensor x) ≠ 0 := by
  rw [ne_eq, traceFreePart_ricci_ads2H2Metric_eq_zero_iff]; norm_num

/-- The quadratic Weyl scalar of `ads2H2Metric 2 1` equals `100 / 3` everywhere on `ℝ⁴`. -/
theorem weylQuadScalar_ads2H2Metric_two_one (x : EuclideanSpace ℝ (Fin 4)) :
    ((ads2H2Metric 2 1) x).toBilinForm.weylQuadScalar ((ads2H2Metric 2 1).nondegenerate x)
        ((ads2H2Metric 2 1).weylTensor (ads2H2Metric 2 1).leviCivitaConnection x) =
      100 / 3 := by
  rw [weylQuadScalar_ads2H2Metric]; norm_num

/-- Everywhere on `ℝ⁴`, `ads2H2Metric 2 1` has nonvanishing quadratic Weyl scalar `W ·_g W ≠ 0`
despite having parallel Ricci and Schouten tensors (`cottonTensor = 0`) and `TF_g(Ric) ≠ 0`. -/
theorem weylQuadScalar_ads2H2Metric_two_one_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    ((ads2H2Metric 2 1) x).toBilinForm.weylQuadScalar ((ads2H2Metric 2 1).nondegenerate x)
        ((ads2H2Metric 2 1).weylTensor (ads2H2Metric 2 1).leviCivitaConnection x) ≠ 0 := by
  rw [weylQuadScalar_ads2H2Metric_two_one]; norm_num

end Lorentzian

end
